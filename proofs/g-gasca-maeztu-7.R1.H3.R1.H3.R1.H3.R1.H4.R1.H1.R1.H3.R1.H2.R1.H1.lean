import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
import Mathlib

/-!
# Core incidence bounds for five exterior sixes

Let U be the exterior union and q its incidences with the common core.
The antipodal chamber count gives 20 + q ≤ |U|. The core covers need at
least 60 external factors. Cover and interpolation bounds exclude |U| = 29
and then |U| = 28 with q = 8. Thus |U| ≤ 28 and q ≤ 7.

Interpolation, growth and user counts are adapted from the public proof
of g-gasca-maeztu-7.R1.H3.R1.H1 (lefttosolve2/open-math-agents, Apache-2.0),
including lemmas by @drdedge. Arrangement, face-count and rectangular rank
lemmas are adapted from @drdedge, lefttosolve2/open-math-agents PR #354602
(Apache-2.0). The original degree-seven statement is by @thatoneguy006.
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
private theorem partner_degree {u:Equation} (hu:proper u):(form u).totalDegree=1:=by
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

theorem partner_product {D:Finset (Finset Point)} {u:Finset Point→Equation}
    (good:∀L∈D,proper (u L)) :
    (∏ L∈D,form (u L)).totalDegree=D.card:=by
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
open Finset
open scoped Classical
noncomputable section
def traces (A:Finset Point):=A.powerset.filter (IsLine A)
def linesOf (A:Finset Point) (m:ℕ):=(traces A).filter (fun l=>l.card=m)

theorem trace_mem {A l:Finset Point}:l∈traces A↔IsLine A l:=by
  simp only [traces,mem_filter,mem_powerset]
  exact ⟨And.right,fun h=>⟨h.sub,h⟩⟩
def cost (l:Finset Point):ℕ :=
  (if l.card=3 then 2 else 0)+(if l.card=4 then 7 else 0) +
  (if l.card=5 then 13 else 0)+(if l.card=6 then 20 else 0)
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
def mulBy (G:Curve) (d:ℕ):DSpace d →ₗ[ℝ] Curve :=
  (LinearMap.mulLeft ℝ G).comp (DSpace d).subtype

theorem mulBy_inj {G:Curve} (nz:G≠0) (d:ℕ):Function.Injective (mulBy G d):=by
  intro a b e
  exact Subtype.ext (mul_left_cancel₀ nz e)

theorem deg_mem {d:ℕ} (w:DSpace d):w.val.totalDegree≤ d:=(mem_restrictTotalDegree _ _ _).mp w.2

theorem form_deg {u:Equation} (hu:proper u):(form u).totalDegree=1:=by
  simpa using partner_product (D:={∅}) (u:=fun _=>u) (fun _ _=>hu)

theorem deg_prime {f:Curve} (deg:f.totalDegree=1):Prime f:=by
  refine (irreducible_of_totalDegree_eq_one deg fun a ha=>isUnit_iff_ne_zero.mpr fun z=>?_).prime
  have hf:f=0:=by ext i; simpa [z] using ha i
  simp [hf] at deg

theorem form_prime {u:Equation} (hu:proper u):Prime (form u):=deg_prime (form_deg hu)

theorem split_dvd {F:Finset (Finset Point)} {f:Finset Point→Curve}
    (pr:∀t∈F,Prime (f t)) {c:Curve} (d:c∣∏ t∈F,f t) :
    ∃G⊆F,Associated c (∏ t∈G,f t):=by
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
open scoped Classical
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

theorem assoc_facts {F P:Curve} (nz:P≠0) (as:Associated F P) :
    F.totalDegree=P.totalDegree∧(∀p,valAt p F=0↔valAt p P=0):=by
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
      ∀t∈G,form (u t)∣F:=by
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
    ∀p∈A,p∉users A S L→valAt p (form (u L)*F)=0:=by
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

theorem line_dvd_zeros {u:Equation} (hu:proper u) {d:ℕ} {F:Curve}
    (dF:F.totalDegree≤ d) {R:Finset Point} (size:d<R.card) (on:∀p∈R,through u p)
    (zero:∀p∈R,valAt p F=0):form u∣F:=by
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
    have:coeff 0 F=0:=by simpa [valAt] using z
    rw [this,map_zero]
    exact dvd_zero _
  | succ d =>
  have sep (x) (hx:x∈R'):CanSep (d+1) R' x:=by
    choose! l dl zl nl using fun q (hq:q≠x)=>line_separates_two hq
    refine ⟨∏ q∈R'.erase x,l q,(totalDegree_finsetProd _ _).trans ?_,?_,?_⟩
    · have a:=sum_le_sum (s:=R'.erase x) (fun q hq=>dl q (mem_erase.mp hq).1)
      rw [sum_const,card_erase_of_mem hx,size'] at a
      simpa using a
    · rw [map_prod]
      exact prod_ne_zero_iff.mpr fun q hq=>nl q (mem_erase.mp hq).1
    intro y hy ne
    rw [map_prod]
    exact prod_eq_zero (mem_erase.mpr ⟨ne,hy⟩) (zl y ne)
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
  have dim:finrank ℝ (DSpace d)=finrank ℝ ↥(LinearMap.ker (samples R' (d+1))):=by
    rw [dim_space]
    have e:(d+1+2)*(d+1+1)=(d+2)*(d+1)+2*(d+2):=by ring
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

theorem poly_row_meets (d:DenseFamily X D) (e:DenseFamily X E)
    (se:Disjoint D E) (ld:l∈D) (full:(l∩E.biUnion id).card=5)
    (me:m∈E):(l∩m).card=1:=by
  have hit (t) (ht:t∈E):(l∩t).card≤1 :=
    (d.2.1 _ ld).overlap (e.2.1 _ ht) fun eq=>disjoint_left.mp se ld (eq.symm ▸ ht)
  have sub:l∩E.biUnion id⊆E.biUnion (fun t=>l∩t):=by
    intro p hp
    obtain ⟨pl,pe⟩:=mem_inter.mp hp
    obtain ⟨t,ht,pt⟩:=mem_biUnion.mp pe
    exact mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨pl,pt⟩⟩
  have cnt:=(card_le_card sub).trans card_biUnion_le
  rw [← add_sum_erase _ _ me] at cnt
  have rem:=sum_le_sum (s:=E.erase m) (g:=fun _=>1)
    (fun t ht=>hit t (mem_erase.mp ht).2)
  rw [sum_const,smul_eq_mul,card_erase_of_mem me,e.1] at rem
  have:=hit _ me
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}

theorem repeat_bound (cov:IsCover A x B)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6) :
    let u:=(B∩E).card
    (E.biUnion id).card≤6*u+1+(7 - u)*(5 - u):=by
  intro u
  let rem:=(B \ E).biUnion fun l=>(E \ B).biUnion fun t=>l∩t
  have cover:E.biUnion id⊆((B∩E).biUnion id∪{x})∪rem:=by
    intro p hp
    obtain ⟨t,te,pt⟩:=mem_biUnion.mp hp
    by_cases tb:t∈B
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨t,mem_inter.mpr ⟨tb,te⟩,pt⟩))
    by_cases px:p=x
    · exact mem_union_left _ (mem_union_right _ (mem_singleton.mpr px))
    have inB:p∈B.biUnion id:=by
      rw [cov.2.2]
      exact mem_erase.mpr ⟨px,(el t te).sub pt⟩
    obtain ⟨l,lb,pl⟩:=mem_biUnion.mp inB
    by_cases le:l∈E
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨l,mem_inter.mpr ⟨lb,le⟩,pl⟩))
    exact mem_union_right _ (mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨lb,le⟩,
      mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨te,tb⟩,mem_inter.mpr ⟨pl,pt⟩⟩⟩)
  have left:((B∩E).biUnion id).card≤6*u:=by
    have h:((B∩E).biUnion id).card≤∑ l∈B∩E,l.card:=card_biUnion_le
    have e (l) (hl:l∈B∩E):l.card=6:=sz l (mem_inter.mp hl).2
    rw [sum_congr rfl e,sum_const,smul_eq_mul,mul_comm] at h
    exact h
  have row (l) (hl:l∈B \ E) :
      ((E \ B).biUnion fun t=>l∩t).card≤5 - u:=by
    have hit (t) (ht:t∈E \ B):(l∩t).card≤1 :=
      (cov.2.1 l (mem_sdiff.mp hl).1).overlap (el t (mem_sdiff.mp ht).1)
        fun e=>(mem_sdiff.mp hl).2 (e.symm ▸ (mem_sdiff.mp ht).1)
    have h:=card_biUnion_le.trans (sum_le_sum hit)
    have n:=card_sdiff_add_card_inter E B
    rw [inter_comm,ne] at n
    rw [sum_const,smul_eq_mul,mul_one] at h
    exact h.trans (by unfold u; omega)
  have right:rem.card≤(7 - u)*(5 - u):=by
    have h:=card_biUnion_le.trans (sum_le_sum row)
    have n:=card_sdiff_add_card_inter B E
    rw [cov.1] at n
    have eq:(B \ E).card=7 - u:=by unfold u; omega
    rw [sum_const,smul_eq_mul,eq] at h
    exact h
  have L:=card_union_le ((B∩E).biUnion id) ({x}:Finset Point)
  rw [card_singleton] at L
  exact ((card_le_card cover).trans (card_union_le _ _)).trans
    (Nat.add_le_add (L.trans (Nat.add_le_add_right left _)) right)

theorem repeat_split (cov:IsCover A x B)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=29) :
    (B∩E).card≤1∨E⊆B:=by
  by_cases sub:E⊆B
  · exact Or.inr sub
  left
  have h:(B∩E).card<5:=by
    have ss:B∩E⊆E:=inter_subset_right
    by_contra! ge
    have eq:=eq_of_subset_of_card_le ss (ne.trans_le ge)
    exact sub (eq ▸ (show B∩E⊆B from inter_subset_left))
  have b:=repeat_bound cov ne el sz
  dsimp only at b
  rw [nu] at b
  generalize (B∩E).card=k at *
  interval_cases k <;> norm_num at *
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}

theorem repeat_weight (cap:Capped A 7)
    (sz:∀l∈E,l.card=6)
    (short:∀l,IsLine A l→l∉C→l∉E→l.card≤4)
    (cov:IsCover A x B) :
    (∑ l∈B,l.card)≤28+3*(B∩C).card+2*(B∩(E \ C)).card:=by
  have each (l) (hl:l∈B) :
      l.card≤4+3*(if l∈C then 1 else 0)+2*(if l∈E \ C then 1 else 0):=by
    have h:=(cov.2.1 l hl).le cap
    by_cases c:l∈C
    · simp only [if_pos c]
      omega
    by_cases e:l∈E
    · simp [c,e,sz l e]
    · simpa [c,e] using short l (cov.2.1 l hl) c e
  have agg:=sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,
    mul_one,cov.1] at agg
  exact agg

theorem repeat_losses (ab:a∈B) (bb:b∈B) (tb:t∈B)
    (ne:a≠b) (atn:a≠t) (btn:b≠t)
    (same:(a∩b).Nonempty) (cross:(t∩a).Nonempty) :
    (B.biUnion id).card+2≤∑ l∈B,l.card:=by
  have sub:B.biUnion id⊆a∪B.biUnion (fun l=>l \ a):=by
    intro y hy
    obtain ⟨l,hl,yl⟩:=mem_biUnion.mp hy
    by_cases ya:y∈a
    · exact mem_union_left _ ya
    · exact mem_union_right _ (mem_biUnion.mpr ⟨l,hl,mem_sdiff.mpr ⟨yl,ya⟩⟩)
  have size:=(card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  have one (l) (_:l∈B) :
      (l \ a).card+(if l=a then a.card else 0)+(if l=b then 1 else 0) +
        (if l=t then 1 else 0)≤ l.card:=by
    have eq:=card_sdiff_add_card_inter l a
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
  have agg:=sum_le_sum one
  simp only [sum_add_distrib,sum_ite_eq',if_pos ab,if_pos bb,if_pos tb] at agg
  omega

theorem repeat_small (gc:IsGC 7 A) (cap:Capped A 7)
    (sz:∀l∈E,l.card=6)
    (short:∀l,IsLine A l→l∉C→l∉E→l.card≤4)
    (xa:x∈A) (cov:IsCover A x B)
    (small:(B∩E).card≤1) (tiny:(B∩C).card≤2) :
    (B∩C).card=2 ∧
      ∃t∈B∩(E \ C),∀a∈B∩C,∀b∈B∩C,a≠b →
      (a∩b).Nonempty→¬ ((t∩a).Nonempty∨(t∩b).Nonempty):=by
  have weight:=repeat_weight cap sz short cov
  have full:(B.biUnion id).card=35:=by rw [cov.2.2,card_erase_of_mem xa,gc.1]
  have lo:(B.biUnion id).card≤∑ l∈B,l.card:=card_biUnion_le
  have uv:(B∩(E \ C)).card≤1 :=
    (card_le_card (inter_subset_inter Subset.rfl sdiff_subset)).trans small
  have pos:0<(B∩(E \ C)).card:=by omega
  obtain ⟨t,ht⟩:=card_pos.mp pos
  obtain ⟨tb,tc⟩:=mem_inter.mp ht
  refine ⟨by omega,t,ht,?_⟩
  intro a ha b hb ne same cross
  obtain ⟨ab,ac⟩:=mem_inter.mp ha
  obtain ⟨bb,bc⟩:=mem_inter.mp hb
  have atn:a≠t:=fun e=>(mem_sdiff.mp tc).2 (e ▸ ac)
  have btn:b≠t:=fun e=>(mem_sdiff.mp tc).2 (e ▸ bc)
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
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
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
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
namespace Demand
variable {A Z l:Finset Point} {S:Point→Finset (Finset Point)}
    {G:Finset (Finset (Finset Point))} {B C E F L:Finset (Finset Point)}

theorem five (gc:IsGC 7 A)
    (low:∀D:Finset (Finset Point),(∀t∈D,IsLine A t)→D.card≤4 →
      (D.biUnion id).card≤25)
    (fam:∀R,R∈G↔(∀t∈R,IsLine A t)∧R.card=5∧(R.biUnion id).card=30)
    (cov:∀x∈A,IsCover A x (S x)) (hl:IsLine A l) (sz:l.card=5)
    (out:l∉G.biUnion id):(users A S l).card≤4:=by
  by_contra! many
  obtain ⟨W,lw,full,sizes,_,_⟩:=short_caps gc cov hl (by omega)
    (Or.inr (Or.inl ⟨sz.le,many⟩))
  have v:=full.2
  rcases sizes with w | ⟨w,_⟩
  · have c:W.card=4:=by omega
    have n:=low W full.1 c.le
    rw [c] at v
    unfold tri at v
    omega
  · have c:W.card=5:=by omega
    rw [c] at v
    unfold tri at v
    exact out (mem_biUnion.mpr ⟨W,(fam W).mpr ⟨full.1,c,by omega⟩,lw⟩)

theorem count {k:ℕ} (bound:∀l∈B,(users A S l∩Z).card≤ k)
    (sub:Z⊆A):(∑ x∈Z,(S x∩B).card)≤ k*B.card:=by
  have eq (x):(S x∩B).card=∑ t∈B,if t∈S x then 1 else 0:=by
    rw [← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,smul_eq_mul,mul_one]
  rw [sum_congr rfl (fun x _=>eq x),sum_comm]
  have e (t):Z.filter (fun x=>t∈S x)=users A S t∩Z:=by
    ext x
    simp only [mem_filter,mem_inter,users]
    exact ⟨fun h=>⟨⟨sub h.1,h.2⟩,h.1⟩,fun h=>⟨h.2,h.1.2⟩⟩
  have inc (t) (ht:t∈B):(∑ x∈Z,if t∈S x then 1 else 0)≤ k:=by
    rw [← sum_filter,e,sum_const,smul_eq_mul,mul_one]
    exact bound t ht
  exact (sum_le_sum inc).trans (by rw [sum_const,smul_eq_mul,mul_comm])

theorem seven (gc:IsGC 7 A) (cap:Capped A 7)
    (cov:∀x∈A,IsCover A x (S x))
    (low:∀D:Finset (Finset Point),(∀t∈D,IsLine A t)→D.card≤4 →
      (D.biUnion id).card≤25)
    (flat:∀a b c,IsLine A a→IsLine A b→IsLine A c →
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    (line:IsLine A l) (sz:l.card=7) {M:Finset Point} (m:M.card=6)
    (miss:M⊆users A S l) (off:Disjoint M Z):(users A S l∩Z).card≤5:=by
  have hi:(users A S l).card≤11:=by
    by_contra! many
    have:=pencil_many gc cap cov low flat line sz (by omega)
    omega
  have inc:M∪(users A S l∩Z)⊆users A S l:=union_subset miss inter_subset_left
  have h:=card_le_card inc
  rw [card_union_of_disjoint (off.mono_right inter_subset_right),m] at h
  omega
end Demand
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
namespace OMA.S_g_gasca_maeztu_7.Demand
open Finset
open scoped Classical
variable {A Z a:Finset Point} {S:Point→Finset (Finset Point)}
    {G:Finset (Finset (Finset Point))} {B C E F L R:Finset (Finset Point)}

theorem overlap (ab:a∈B) (ar:a∈R)
    (hit:∀t∈B,t∈C→t∉R→(t∩a).Nonempty) :
    (B.biUnion id).card+(B∩C).card≤(∑ t∈B,t.card)+(B∩R).card:=by
  have sub:B.biUnion id⊆a∪B.biUnion (fun t=>t \ a):=by
    intro y hy
    obtain ⟨t,ht,yt⟩:=mem_biUnion.mp hy
    by_cases ya:y∈a
    · exact mem_union_left _ ya
    · exact mem_union_right _ (mem_biUnion.mpr ⟨t,ht,mem_sdiff.mpr ⟨yt,ya⟩⟩)
  have size:=(card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  have one (t) (ht:t∈B) :
      (t \ a).card+(if t∈C then 1 else 0)+(if t=a then a.card else 0) ≤
        t.card+(if t∈R then 1 else 0):=by
    by_cases ta:t=a
    · subst t
      simp [ar]
      split <;> omega
    have eq:=card_sdiff_add_card_inter t a
    have pos (c:t∈C) (r:t∉R):=card_pos.mpr (hit t ht c r)
    split_ifs <;> grind
  have agg:=sum_le_sum one
  simp only [sum_add_distrib,sum_ite_eq',if_pos ab,← sum_filter,filter_mem_eq_inter,
    sum_const,smul_eq_mul,mul_one] at agg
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
    (Z.filter fun x=>(S x∩R).card=2).card≤1:=by
  let W:=R.filter fun l=>l.card=7
  let P:=Z.filter fun x=>(S x∩R).card=2
  have eq (x) (hx:x∈P):S x∩R=W∧(W.biUnion id).card=14:=by
    obtain ⟨xz,n⟩:=mem_filter.mp hx
    have big:=(H1Cap.reuse cap low flat d.2.1 d.1 d.2.2 (zr xz) (cov x (zx xz))).2 n
    obtain ⟨a,b,_,ab⟩:=card_eq_two.mp n
    have sub:S x∩R⊆W:=by
      have ar:a∈R:=(mem_inter.mp (show a∈S x∩R by rw [ab]; simp)).2
      have br:b∈R:=(mem_inter.mp (show b∈S x∩R by rw [ab]; simp)).2
      have al:=(d.2.1 a ar).le cap
      have bl:=(d.2.1 b br).le cap
      have u:=card_union_le a b
      rw [ab,biUnion_insert,singleton_biUnion,id_eq,id_eq] at big
      rw [ab]
      intro l hl
      simp only [mem_insert,mem_singleton] at hl
      rcases hl with rfl|rfl
      · exact mem_filter.mpr ⟨ar,by omega⟩
      · exact mem_filter.mpr ⟨br,by omega⟩
    have e:=eq_of_subset_of_card_le sub (two.trans n.ge)
    exact ⟨e,e ▸ big⟩
  by_cases q:P.Nonempty
  · obtain ⟨x,hx⟩:=q
    have ww:=eq x hx
    have sz:W.card=2:=ww.1 ▸ (mem_filter.mp hx).2
    have miss:(A \ R.biUnion id).card=6:=by
      rw [card_sdiff_of_subset d.sub,d.2.2,gc.1]
    have bound:=poly_pair_unique gc cap cov flat d.2.1 d.1 priv miss force
      (show W⊆R from filter_subset _ _) sz ww.2
    refine le_trans (card_le_card ?_) bound
    intro y hy
    have yz:=(mem_filter.mp hy).1
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨zx yz,by rw [← (eq y hy).1]; exact inter_subset_left⟩,zr yz⟩
  · change P.card≤1
    rw [not_nonempty_iff_eq_empty.mp q,card_empty]
    decide
end OMA.S_g_gasca_maeztu_7.Demand
end

section
namespace OMA.S_g_gasca_maeztu_7.Demand
open Finset
open scoped Classical

theorem twice_paid {G:Finset (Finset (Finset Point))} {Z:Finset Point}
    {S:Point→Finset (Finset Point)}
    (dis:∀D∈G,∀E∈G,D≠E→Disjoint D E)
    (cap:∀D∈G,∀a∈D,a.card≤7)
    (paid:∀D∈G,(Z.filter fun x=>(S x∩D).card=2).card≤1)
    (thin:∀D∈G,∀x∈Z,(S x∩D).card=2→((S x∩D).biUnion id).card=14) :
    let P:=G.biUnion fun D=>Z.filter fun y=>(S y∩D).card=2
    let L:=(G.biUnion id).filter fun a=>a.card=7
    2*P.card≤ L.card:=by
  intro P L
  let A:=fun D:Finset (Finset Point)=>Z.filter fun x=>(S x∩D).card=2
  have cost (D) (hd:D∈G):2*(A D).card≤(D.filter fun a=>a.card=7).card:=by
    by_cases h:(A D).Nonempty
    · obtain ⟨x,hx⟩:=h
      obtain ⟨xz,two⟩:=mem_filter.mp hx
      have n:=thin D hd x xz two
      obtain ⟨a,b,ab,eq⟩:=card_eq_two.mp two
      have ad:=(mem_inter.mp (show a∈S x∩D by rw [eq];simp)).2
      have bd:=(mem_inter.mp (show b∈S x∩D by rw [eq];simp)).2
      rw [eq,biUnion_insert,singleton_biUnion,id_eq,id_eq] at n
      have ca:=cap D hd a ad
      have cb:=cap D hd b bd
      have:=card_union_le a b
      have large:1<(D.filter fun a=>a.card=7).card :=
        one_lt_card.mpr ⟨a,mem_filter.mpr ⟨ad,by omega⟩,b,mem_filter.mpr ⟨bd,by omega⟩,ab⟩
      have hi:(A D).card≤1:=paid D hd
      omega
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,mul_zero]
    exact Nat.zero_le _
  have num:(∑ D∈G,(D.filter fun a=>a.card=7).card)=L.card:=by
    unfold L
    rw [card_filter,sum_biUnion (show (G:Set (Finset (Finset Point))).PairwiseDisjoint id from dis)]
    exact sum_congr rfl fun D _=>card_filter ..
  have h:=sum_le_sum cost
  rw [num,← mul_sum] at h
  exact (Nat.mul_le_mul_left 2 (show P.card≤∑ D∈G,(A D).card from card_biUnion_le)).trans h
end OMA.S_g_gasca_maeztu_7.Demand
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}

theorem repeat_sizes (gc:IsGC 7 A) (cap:Capped A 7)
    (sz:∀l∈E,l.card=6)
    (short:∀l,IsLine A l→l∉C→l∉E→l.card≤4)
    (xa:x∈A) (cov:IsCover A x B) (small:(B∩E).card≤1)
    (eq:B∩C={a,b}) (ha:a∈B∩C) (hb:b∈B∩C)
    (ht:t∈B∩(E \ C)) (ab:a≠b) (hit:(a∩b).Nonempty) :
    a.card=7∧b.card=7:=by
  have sub:B.biUnion id⊆a∪B.biUnion (fun l=>l \ a):=by
    intro y hy
    obtain ⟨l,hl,yl⟩:=mem_biUnion.mp hy
    by_cases ya:y∈a
    · exact mem_union_left _ ya
    exact mem_union_right _ (mem_biUnion.mpr ⟨l,hl,mem_sdiff.mpr ⟨yl,ya⟩⟩)
  have size:=(card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  have aa:=(mem_inter.mp ha).1
  have bb:=(mem_inter.mp hb).1
  have tb:=(mem_inter.mp ht).1
  have te:=(mem_sdiff.mp (mem_inter.mp ht).2).1
  have tc:=(mem_sdiff.mp (mem_inter.mp ht).2).2
  have atn:a≠t:=fun e=>tc (e ▸ (mem_inter.mp ha).2)
  have btn:b≠t:=fun e=>tc (e ▸ (mem_inter.mp hb).2)
  have one (l) (hl:l∈B) :
      (l \ a).card+(if l=a then 4 else 0)+(if l=b then 5 else 0) ≤
        4+(if l=b then b.card else 0)+(if l=t then 2 else 0):=by
    have h:=card_sdiff_add_card_inter l a
    by_cases la:l=a
    · subst l
      simp [ab,atn]
    by_cases lb:l=b
    · subst l
      rw [inter_comm] at hit
      have:=card_pos.mpr hit
      simp only [if_neg la,if_true,if_neg btn]
      omega
    by_cases lt:l=t
    · subst l
      have:=sz t te
      simp only [if_neg la,if_neg lb,if_true]
      omega
    have lc:l∉C:=by
      intro mem
      have z:l∈B∩C:=mem_inter.mpr ⟨hl,mem⟩
      simp [eq,la,lb] at z
    have le:l∉E:=fun mem=>lt (card_le_one.mp small l (mem_inter.mpr ⟨hl,mem⟩) t
      (mem_inter.mpr ⟨tb,te⟩))
    have:=short l (cov.2.1 l hl) lc le
    simp only [if_neg la,if_neg lb,if_neg lt]
    omega
  have agg:=sum_le_sum one
  simp only [sum_add_distrib,sum_ite_eq',if_pos aa,if_pos bb,if_pos tb,sum_const,smul_eq_mul,cov.1] at agg
  rw [cov.2.2,card_erase_of_mem xa,gc.1] at size
  have ax:=(cov.2.1 a aa).le cap
  have bx:=(cov.2.1 b bb).le cap
  omega

theorem repeat_seven (gc:IsGC 7 A) (cap:Capped A 7)
    (fam:∀R∈G,DenseFamily A R)
    (sep:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core:∀R∈G,Z⊆R.biUnion id)
    (ne:E.card=5) (nu:(E.biUnion id).card=29)
    (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (short:∀l,IsLine A l→l∉G.biUnion id→l∉E→l.card≤4)
    (xa:x∈A) (xz:x∈Z) (cov:IsCover A x B) :
    3≤(B∩G.biUnion id).card ∨
      (2≤(B∩G.biUnion id).card∧∃R∈G,(B∩R).card=2)∨E⊆B ∨
      (2≤(B∩G.biUnion id).card∧∃t∈B∩E,∃a∈B∩G.biUnion id,
        ∃b∈B∩G.biUnion id,a≠b∧a.card=7∧b.card=7∧Disjoint a t∧Disjoint b t):=by
  rcases repeat_split cov ne el sz nu with small|all
  · by_cases large:3≤(B∩G.biUnion id).card
    · exact Or.inl large
    obtain ⟨two,t,ht,lack⟩:=repeat_small gc cap sz short xa cov small (by omega)
    right
    obtain ⟨a,b,ab,eq⟩:=card_eq_two.mp two
    have ha:a∈B∩G.biUnion id:=by rw [eq]; simp
    have hb:b∈B∩G.biUnion id:=by rw [eq]; simp
    obtain ⟨R,rg,ar⟩:=mem_biUnion.mp (mem_inter.mp ha).2
    obtain ⟨Q,qg,bq⟩:=mem_biUnion.mp (mem_inter.mp hb).2
    by_cases same:R=Q
    · left
      refine ⟨two.ge,?_⟩
      subst Q
      have sub:B∩R⊆B∩G.biUnion id:=by
        intro z hz
        obtain ⟨zb,zr⟩:=mem_inter.mp hz
        exact mem_inter.mpr ⟨zb,mem_biUnion.mpr ⟨R,rg,zr⟩⟩
      have sup:B∩G.biUnion id⊆B∩R:=by
        rw [eq]
        exact insert_subset (mem_inter.mpr ⟨(mem_inter.mp ha).1,ar⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hb).1,bq⟩))
      exact ⟨R,rg,by rw [Subset.antisymm sub sup,two]⟩
    obtain ⟨dis,off⟩:=sep R rg Q qg same
    have full:=poly_full_row gc (fam R rg) (fam Q qg) dis off ar (core R rg xz) (core Q qg xz)
      cov (mem_inter.mp ha).1
    have meet:(a∩b).Nonempty :=
      card_pos.mp (by rw [poly_row_meets (fam R rg) (fam Q qg) dis ar full.1 bq]; decide)
    obtain ⟨sa,sb⟩:=repeat_sizes gc cap sz short xa cov small eq ha hb ht ab meet
    have no:=lack a ha b hb ab meet
    have te:t∈B∩E :=
      mem_inter.mpr ⟨(mem_inter.mp ht).1,(mem_sdiff.mp (mem_inter.mp ht).2).1⟩
    refine Or.inr (Or.inr ⟨two.ge,t,te,a,ha,b,hb,ab,sa,sb,?_,?_⟩)
    · exact disjoint_left.mpr fun p pa pt=>no (Or.inl ⟨p,mem_inter.mpr ⟨pt,pa⟩⟩)
    · exact disjoint_left.mpr fun p pb pt=>no (Or.inr ⟨p,mem_inter.mpr ⟨pt,pb⟩⟩)
  · exact Or.inr (Or.inr (Or.inl all))
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical

theorem use_avoider {A a t:Finset Point} {B:Finset (Finset Point)} {x:Point}
    (al:IsLine A a) (sz:a.card=7) (dis:Disjoint a t)
    (tb:t∈B) (cov:IsCover A x B) (xa:x∉a):a∈B:=by
  by_contra no
  have sub:a⊆(B.erase t).biUnion (fun b=>a∩b):=by
    intro p hp
    have pb:p∈B.biUnion id:=by
      rw [cov.2.2]
      exact mem_erase.mpr ⟨fun e=>xa (e ▸ hp),al.sub hp⟩
    obtain ⟨b,bb,pb⟩:=mem_biUnion.mp pb
    have bt:b≠t:=fun e=>disjoint_left.mp dis hp (e ▸ pb)
    exact mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨bt,bb⟩,mem_inter.mpr ⟨hp,pb⟩⟩
  have lim (b) (hb:b∈B.erase t):(a∩b).card≤1 :=
    al.overlap (cov.2.1 b (mem_of_mem_erase hb)) (fun e=>no (e.symm ▸ mem_of_mem_erase hb))
  have h:=((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum lim)
  rw [sz,sum_const,smul_eq_mul,card_erase_of_mem tb,cov.1] at h
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
def TwiceMiss (C:Finset (Finset Point)) (t:Finset Point):Prop :=
  ∃a∈C,∃b∈C,a≠b∧a.card=7∧b.card=7∧Disjoint a t∧Disjoint b t
end OMA.S_g_gasca_maeztu_7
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

theorem ext_share_except {t:Finset Point} (tl:IsLine A t) (ts:t.card=7)
    (cov:∀x∈A,IsCover A x (S x))
    (dis:Disjoint t l):users A S l \ t⊆users A S t:=by
  intro x hx
  obtain ⟨xu,xt⟩:=mem_sdiff.mp hx
  obtain ⟨xa,xl⟩:=mem_filter.mp xu
  obtain ⟨size,ls,all⟩:=cov x xa
  refine mem_filter.mpr ⟨xa,?_⟩
  by_contra miss
  have bound:t⊆((S x).erase l).biUnion fun r=>t∩r:=by
    intro p hp
    have z:p∈(S x).biUnion id:=by
      rw [all]
      exact mem_erase.mpr ⟨fun e=>xt (e ▸ hp),tl.sub hp⟩
    obtain ⟨r,hr,pr⟩:=mem_biUnion.mp z
    have rl:r≠l:=by rintro rfl; exact disjoint_left.mp dis hp pr
    exact mem_biUnion.mpr ⟨r,mem_erase.mpr ⟨rl,hr⟩,mem_inter.mpr ⟨hp,pr⟩⟩
  have lim:∀r∈(S x).erase l,(t∩r).card≤1:=by
    intro r hr
    have h:=mem_of_mem_erase hr
    exact tl.overlap (ls r h) (fun e=>miss (e ▸ h))
  have u:=((card_le_card bound).trans card_biUnion_le).trans (sum_le_sum lim)
  rw [sum_const,smul_eq_mul,card_erase_of_mem xl,size] at u
  omega
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical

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
      ((users A S l).card=9∨(users A S l).card=11∧6≤ t.card)):=by
  intro V
  let K:=(users A S l \ (A \ R.biUnion id))∩users A S t
  let M:=A \ R.biUnion id
  obtain ⟨lines,count,_⟩:=families _ rg
  have miss:M.card=6:=gc.1
  have sub:V \ l⊆K:=by
    intro x hx
    obtain ⟨xv,xl⟩:=mem_sdiff.mp hx
    obtain ⟨xt,xz⟩:=mem_inter.mp xv
    have sh:=ext_share_except (lines _ hl) seven cov dis (mem_sdiff.mpr ⟨xt,xl⟩)
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨sh,fun q=>(mem_sdiff.mp q).2 (core xz)⟩,xt⟩
  have su:K⊆users A S l \ M:=inter_subset_left
  have u:M⊆users A S l:=fun x hx =>
    mem_filter.mpr ⟨(mem_sdiff.mp hx).1,force _ rg x hx hl⟩
  have high:=card_le_card su
  rw [card_sdiff_of_subset u,miss] at high
  have info:K.card≤3∧(3≤ K.card →
      (users A S l).card=9∨(users A S l).card=11∧6≤ t.card):=by
    by_cases big:10≤(users A S l).card
    · have eleven:=pencil_many h cap cov four three (lines _ hl) seven big
      obtain ⟨q,r⟩:=poly_joint_bound h cap cov four three g families apart force short all
        rg gc budget hl seven eleven out tl
      change K.card≤3 at q
      refine ⟨q,fun n=>Or.inr ⟨eleven,?_⟩⟩
      have two:2≤ K.card:=by omega
      have v:=(r two).1
      change K.card+3+(l∩t).card≤ t.card at v
      omega
    exact ⟨by omega,fun _=>Or.inl (by omega)⟩
  have v:=card_le_card sub
  have c:=card_sdiff_add_card_inter V l
  have b:(V∩l).card≤1:=by
    rw [inter_comm]
    exact (card_le_card (inter_subset_inter (Subset.refl _) inter_subset_right)).trans rare
  refine ⟨by omega,fun highV=>⟨by omega,by omega,sub.trans (su.trans sdiff_subset),?_⟩⟩
  exact info.2 (by omega)
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}

theorem two_bad (cost:((C ×ˢ E).filter fun p=>Disjoint p.1 p.2).card≤5)
    (te:t∈E) (tm:TwiceMiss C t) :
    ∃s∈E,TwiceMiss C s∧∀r∈E,TwiceMiss C r→t=r∨s=r:=by
  by_cases h:∃s∈E,TwiceMiss C s∧t≠s
  · obtain ⟨s,se,sm,ts⟩:=h
    refine ⟨s,se,sm,?_⟩
    intro r re rm
    by_contra! bad
    obtain ⟨u,v⟩:=bad
    obtain ⟨a,ac,b,bc,ab,_,_,at',bt⟩:=tm
    obtain ⟨c,cc,d,dc,cd,_,_,cs,ds⟩:=sm
    obtain ⟨e,ec,f,fc,ef,_,_,er,fr⟩:=rm
    have small:({(a,t),(b,t),(c,s),(d,s),(e,r),(f,r)}:Finset _).card≤5:=by
      refine (card_le_card ?_).trans cost
      simp only [insert_subset_iff,singleton_subset_iff,mem_filter,mem_product]
      exact ⟨⟨⟨ac,te⟩,at'⟩,⟨⟨bc,te⟩,bt⟩,⟨⟨cc,se⟩,cs⟩,⟨⟨dc,se⟩,ds⟩,⟨⟨ec,re⟩,er⟩,⟨⟨fc,re⟩,fr⟩⟩
    simp [ab,cd,ef,ts,u,v] at small
  · exact ⟨t,te,tm,fun r re rm=>Or.inl (Classical.byContradiction fun n=>h ⟨r,re,rm,n⟩)⟩

theorem all_exhaustion {S:Point→Finset (Finset Point)} (gc:IsGC 7 A) (cap:Capped A 7)
    (fam:∀R∈G,DenseFamily A R)
    (sep:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core:∀R∈G,Z⊆R.biUnion id)
    (priv:∀R∈G,∀t∈R,5≤(t \ (R.erase t).biUnion id).card)
    (force:∀R∈G,∀y∈A \ R.biUnion id,R⊆S y)
    (zx:Z⊆A) (zs:Z.card=12)
    (two:∀R∈G,(R.filter fun l=>l.card=7).card≤2)
    (few:((G.biUnion id).filter fun l=>l.card=7).card≤5)
    (cov:∀x∈A,IsCover A x (S x))
    (low:∀D:Finset (Finset Point),(∀t∈D,IsLine A t)→D.card≤4 →
      (D.biUnion id).card≤25)
    (flat:∀a b c,IsLine A a→IsLine A b→IsLine A c →
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    (ne:E.card=5) (nu:(E.biUnion id).card=29)
    (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (short:∀l,IsLine A l→l∉G.biUnion id→l∉E→l.card≤4)
    (cost:((G.biUnion id ×ˢ E).filter fun p=>Disjoint p.1 p.2).card≤5)
    (rare:∀l∈G.biUnion id,l.card=7→(l∩Z).card≤1)
    (use:∀t∈E,TwiceMiss (G.biUnion id) t→(Z.filter fun x=>t∈S x).card≤4)
    (lim:(Z.filter fun x=>E⊆S x).card≤3)
    (sixty:60≤∑ x∈Z,(S x \ G.biUnion id).card):False:=by
  let P:=G.biUnion fun D=>Z.filter fun y=>(S y∩D).card=2
  have paid (R) (hr:R∈G):=Demand.paid gc cap cov low flat (fam R hr) (priv R hr)
    (force R hr) zx (core R hr) (two R hr)
  have thin (R) (hr:R∈G) (x) (xz:x∈Z) :=
    (H1Cap.reuse cap low flat (fam R hr).2.1 (fam R hr).1 (fam R hr).2.2
      (core R hr xz) (cov x (zx xz))).2
  have twice:2*P.card≤((G.biUnion id).filter fun l=>l.card=7).card :=
    Demand.twice_paid (fun R hr Q hq d=>(sep R hr Q hq d).1)
      (fun R hr t ht=>((fam R hr).2.1 t ht).le cap) paid thin
  have cases (x) (hx:x∈Z) :
      3≤(S x∩G.biUnion id).card ∨
      (2≤(S x∩G.biUnion id).card∧x∈P)∨E⊆S x ∨
      (2≤(S x∩G.biUnion id).card∧∃t∈S x∩E,TwiceMiss (G.biUnion id) t):=by
    rcases repeat_seven gc cap fam sep core ne nu el sz short (zx hx) hx (cov x (zx hx)) with
      k|⟨k,R,hr,m⟩|k|⟨k,t,ht,a,ha,b,hb,j⟩
    · exact Or.inl k
    · exact Or.inr (Or.inl ⟨k,mem_biUnion.mpr ⟨R,hr,mem_filter.mpr ⟨hx,m⟩⟩⟩)
    · exact Or.inr (Or.inr (Or.inl k))
    · exact Or.inr (Or.inr (Or.inr ⟨k,t,ht,a,(mem_inter.mp ha).2,b,(mem_inter.mp hb).2,j⟩))
  by_cases yes:∃t∈E,TwiceMiss (G.biUnion id) t
  · obtain ⟨t,te,tm⟩:=yes
    obtain ⟨r,re,rm,uniq⟩:=two_bad cost te tm
    have ut:=use t te tm
    have ur:=use r re rm
    obtain ⟨a,ac,_,_,_,sa,_,da,_⟩:=tm
    have line (l) (hl:l∈G.biUnion id):IsLine A l:=by
      obtain ⟨R,hr,lr⟩:=mem_biUnion.mp hl
      exact (fam R hr).2.1 l lr
    have one (x) (hx:x∈Z) :
        (S x \ G.biUnion id).card≤4+(if x∈P then 1 else 0) +
          (if t∈S x then 1 else 0)+(if x∈a then 1 else 0)+(if r∈S x then 1 else 0):=by
      have c:=cov x (zx hx)
      have k:=card_sdiff_add_card_inter (S x) (G.biUnion id)
      rw [c.1] at k
      rcases cases x hx with j|⟨j,p⟩|u|⟨j,s,hs,ms⟩
      · omega
      · rw [if_pos p]; omega
      · rw [if_pos (u te),if_pos (u re)]
        by_cases xa:x∈a
        · rw [if_pos xa]; omega
        have f:=card_pos.mpr (show (S x∩G.biUnion id).Nonempty from
          ⟨a,mem_inter.mpr ⟨use_avoider (line a ac) sa da (u te) c xa,ac⟩⟩)
        omega
      · rcases uniq s (mem_inter.mp hs).2 ms with eq|eq
        · subst s
          rw [if_pos (mem_inter.mp hs).1]
          omega
        · subst s
          rw [if_pos (mem_inter.mp hs).1]
          omega
    have h:=sum_le_sum one
    simp only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,sum_const,
      smul_eq_mul,mul_one,zs] at h
    have lt:(Z∩P).card≤ P.card:=card_le_card inter_subset_right
    have la:=rare a ac sa
    rw [inter_comm] at la
    omega
  have one (x) (hx:x∈Z) :
      (S x \ G.biUnion id).card≤4+(if x∈P then 1 else 0) +
        3*(if E⊆S x then 1 else 0):=by
    have c:=cov x (zx hx)
    have k:=card_sdiff_add_card_inter (S x) (G.biUnion id)
    rw [c.1] at k
    rcases cases x hx with j|⟨j,p⟩|u|⟨_,s,hs,ms⟩
    · omega
    · rw [if_pos p]; omega
    · rw [if_pos u]; omega
    · exact (yes ⟨s,(mem_inter.mp hs).2,ms⟩).elim
  have h:=sum_le_sum one
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,sum_const,
    smul_eq_mul,mul_one,zs] at h
  have lt:(Z∩P).card≤ P.card:=card_le_card inter_subset_right
  omega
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
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset XMGascaArr XMGascaFaces XMGascaBudget
open scoped Classical
def NoQuad150:Prop :=
  ∀{A:Finset Point},IsGC 7 A→∀{T:Finset (Finset Point)},
    (∀l∈T,IsLine A l∧5≤ l.card)→23≤ T.card →
    T.card*T.card≤(∑ p∈A,weight (valency T p))+14+T.card →
    (∀p∈A,3≤ valency T p)→(∑ l∈T,l.card)=150→False

theorem inc_lower_strict (nq:NoQuad150) {A Z:Finset Point} (h:IsGC 7 A)
    {C E:Finset (Finset Point)} (car:∀l∈C,IsLine A l∧5≤ l.card)
    (many:C.card=20) (cost:∑ l∈C,l.card=120)
    (six:∀l∈E,IsLine A l∧l.card=6∧l∉C)
    (size:E.card=5) (za:Z⊆A)
    (base:∀p∈A,3≤ valency C p) (core:∀p∈Z,4≤ valency C p) :
    20+(∑ l∈E,(l∩Z).card)≤(E.biUnion id).card:=by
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
  have paid (p:Point) (hp:p∈A) :
      12*valency (C∪E) p+2*(4+if p∈Z then valency E p else 0) ≤
      34+weight (valency (C∪E) p)+2*valency C p+2*(if p∈U then 1 else 0):=by
    have k:=cap p hp
    rw [aux] at k ⊢
    refine inc_paid _ _ k (base p hp) _ _ (core p) ?_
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
  change 20+_≤ U.card
  by_contra! bad
  apply nq h good (by omega)
  · rw [sz]
    omega
  · intro p hp
    rw [aux]
    exact (base p hp).trans (Nat.le_add_right _ _)
  · rw [sum_union dis,ec,cost]

theorem inc_small_bound (nq:NoQuad150) {A:Finset Point} (gc:IsGC 7 A)
    {G:Finset (Finset (Finset Point))} (g:G.card=4)
    (good:∀R∈G,(∀l∈R,IsLine A l)∧R.card=5∧(R.biUnion id).card=30)
    (priv:∀R∈G,∀l∈R,5≤(l \ (R.erase l).biUnion id).card)
    (sep:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q)
    (apart:∀R∈G,∀Q∈G,R≠Q→Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (top:(∑ R∈G,∑ l∈R,l.card)≤123) :
    let Z:=A \ G.biUnion fun R=>A \ R.biUnion id
    let E:=linesOf A 6 \ G.biUnion id
    E.card=5→20+(∑ l∈E,(l∩Z).card)≤(E.biUnion id).card:=by
  intro Z E size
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
  exact inc_lower_strict nq gc car many cost (out 6) size (Z:=Z) sdiff_subset base core
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace XMGascaBudget
open Finset XMGascaArr XMGascaFaces OMA.S_g_gasca_maeztu_7.XM
open scoped Classical Matrix

theorem indexed_quad {ι:Type*} {I:Finset ι} {f:ι→Finset Vec} {V:Finset (Finset Vec)}
    (mem:∀i∈I,2≤(f i).card→f i∈V)
    (inj:∀i∈I,∀j∈I,2≤(f i).card→f i=f j→i=j)
    (three:∀i∈I,3≤(f i).card)
    (lim:∀S∈V,2≤ S.card∧S.card≤8) :
    (∑ i∈I,weight (f i).card)≤∑ S∈V,weight S.card ∧
    ((∑ i∈I,weight (f i).card)=∑ S∈V,weight S.card →
      V.card=I.card+(V.filter (·.card=2)).card ∧
      (∑ S∈V,S.card)=(∑ i∈I,(f i).card)+2*(V.filter (·.card=2)).card):=by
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
  have small:∑ S∈V \ I.image f,weight S.card=0:=by omega
  have all:∀S∈V \ I.image f,S.card=2:=by
    intro S hs
    have z:weight S.card=0:=(sum_eq_zero_iff_of_nonneg (fun _ _=>Nat.zero_le _)).mp small S hs
    obtain ⟨lo,hi⟩:=lim S (mem_sdiff.mp hs).1
    generalize S.card=n at lo hi z ⊢
    interval_cases n <;> first | rfl | contradiction
  have c:=sum_sdiff inc (f:=fun S=>S.card)
  rw [sum_image on,sum_congr rfl all,sum_const,smul_eq_mul] at c
  have d:V.filter (·.card=2)=V \ I.image f:=by
    ext S
    constructor
    · intro hS
      obtain ⟨hs,sz⟩:=mem_filter.mp hS
      refine mem_sdiff.mpr ⟨hs,?_⟩
      intro h
      obtain ⟨i,hi,rfl⟩:=mem_image.mp h
      have:=three i hi
      omega
    · intro hs
      exact mem_filter.mpr ⟨(mem_sdiff.mp hs).1,all S hs⟩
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
    (sat:∀p∈A,3≤ valency T p) (total:(∑ l∈T,l.card)=150):False:=by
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
      omega
  have w:=weighted_quad dis (by omega) cap
  have i:=indexed_quad (I:=A) (f:=fun p=>pencil (T.image v) (nodeForm p))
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
namespace XMGascaBudget
open Finset XMGascaArr XMGascaFaces OMA.S_g_gasca_maeztu_7.XM
open scoped Classical Matrix

theorem dual_quad {A:Finset Point} (h:OMA.S_g_gasca_maeztu_7.IsGC 7 A) {T:Finset (Finset Point)}
    (good:∀l∈T,IsLine A l∧5≤ l.card) (many:23≤ T.card)
    (paid:T.card*T.card≤(∑ p∈A,weight (valency T p))+14+T.card)
    (sat:∀p∈A,3≤ valency T p) (total:(∑ l∈T,l.card)=150):False:=by
  exact dual_quad_aux (fun d m c=>weighted_quad d m c) h good many paid sat total
end XMGascaBudget
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset
open scoped Classical

theorem inc_strict {A:Finset Point} (gc:IsGC 7 A)
    {G:Finset (Finset (Finset Point))} (g:G.card=4)
    (good:∀R∈G,(∀l∈R,IsLine A l)∧R.card=5∧(R.biUnion id).card=30)
    (priv:∀R∈G,∀l∈R,5≤(l \ (R.erase l).biUnion id).card)
    (sep:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q)
    (apart:∀R∈G,∀Q∈G,R≠Q→Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (top:(∑ R∈G,∑ l∈R,l.card)≤123) :
    let Z:=A \ G.biUnion fun R=>A \ R.biUnion id
    let E:=linesOf A 6 \ G.biUnion id
    E.card=5→20+(∑ l∈E,(l∩Z).card)≤(E.biUnion id).card:=by
  have nq:NoQuad150:=by
    intro X h T gd many paid sat total
    exact XMGascaBudget.dual_quad h gd many paid sat total
  exact inc_small_bound nq gc g good priv sep apart top
end OMA.S_g_gasca_maeztu_7.XM
end

section
section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset MvPolynomial Module
open scoped Classical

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
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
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
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset
open scoped Classical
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
end
end OMA.S_g_gasca_maeztu_7.XM
end
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Residual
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

theorem four_nonusers {Y:Finset Point} (size:7≤ Y.card) :
    4≤(Y.filter fun x=>¬ CanSep 2 Y x).card:=by
  obtain ⟨x,hx,nx⟩:=exists_nonuser (Y:=Y) (d:=2) size
  obtain ⟨a,ha,ax,na,_⟩:=second_nonuser hx nx (G:=1) (by simp) (by simp)
  obtain ⟨L,ld,la,lx⟩:=line_separates_two ax
  obtain ⟨b,hb,bx,nb,lb⟩:=second_nonuser hx nx (G:=L) (ld.trans (by decide)) lx
  have ba:b≠a:=by rintro rfl; exact lb la
  obtain ⟨M,md,mb,mx⟩:=line_separates_two bx
  obtain ⟨c,hc,cx,nc,pc⟩:=second_nonuser hx nx (G:=L*M)
    ((totalDegree_mul ..).trans (Nat.add_le_add ld md)) (by rw [map_mul]; exact mul_ne_zero lx mx)
  have ca:c≠a:=by rintro rfl; exact pc (by rw [map_mul,la,zero_mul])
  have cb:c≠b:=by rintro rfl; exact pc (by rw [map_mul,mb,mul_zero])
  have sub:({c,b,a,x}:Finset Point)⊆Y.filter fun p=>¬ CanSep 2 Y p:=by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact mem_filter.mpr ⟨hc,nc⟩
    · exact mem_filter.mpr ⟨hb,nb⟩
    · exact mem_filter.mpr ⟨ha,na⟩
    · exact mem_filter.mpr ⟨hx,nx⟩
  exact le_trans (by simp [ca,cb,cx,ba,bx,ax]) (card_le_card sub)

theorem quadratic_cap {V K:Finset Point} (size:7≤ V.card) (sub:K⊆V)
    (sep:∀x∈K,CanSep 2 V x):K.card≤3:=by
  by_contra! big
  obtain ⟨U,uk,nu⟩:=exists_subset_card_eq (show 4≤ K.card by omega)
  have uv:=uk.trans sub
  have room:3≤(V \ U).card:=by rw [card_sdiff_of_subset uv,nu]; omega
  obtain ⟨R,rv,nr⟩:=exists_subset_card_eq room
  have dis:Disjoint U R:=disjoint_left.mpr fun _ hu hr=>(mem_sdiff.mp (rv hr)).2 hu
  have many:=four_nonusers (Y:=U∪R) (by rw [card_union_of_disjoint dis,nu,nr])
  have few:((U∪R).filter fun x=>¬ CanSep 2 (U∪R) x)⊆R:=by
    intro x hx
    obtain ⟨m,n⟩:=mem_filter.mp hx
    rcases mem_union.mp m with hx|hx
    · obtain ⟨P,d,v,z⟩:=sep x (uk hx)
      exact (n ⟨P,d,v,fun y hy=>z y ((union_subset uv (rv.trans sdiff_subset)) hy)⟩).elim
    exact hx
  have h:=many.trans (card_le_card few)
  omega
end Residual

theorem residual_three_le {A Z:Finset Point} {E:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}
    (gc:IsGC 7 A) (el:∀l∈E,IsLine A l) (ne:E.card=5)
    (nu:(E.biUnion id).card≤29) (sub:Z⊆A) (cov:∀x∈Z,IsCover A x (S x)) :
    (Z.filter fun x=>E⊆S x).card≤3:=by
  let V:=A \ E.biUnion id
  let K:=Z.filter fun x=>E⊆S x
  have uv:E.biUnion id⊆A:=biUnion_subset.mpr fun t ht=>(el t ht).sub
  have size:7≤ V.card:=by
    unfold V
    rw [card_sdiff_of_subset uv,gc.1]
    omega
  have subK:K⊆V:=by
    intro x hx
    obtain ⟨xz,ex⟩:=mem_filter.mp hx
    refine mem_sdiff.mpr ⟨sub xz,?_⟩
    intro xu
    obtain ⟨l,le,xl⟩:=mem_biUnion.mp xu
    have h:x∈(S x).biUnion id:=mem_biUnion.mpr ⟨l,ex le,xl⟩
    rw [(cov x xz).2.2] at h
    exact notMem_erase _ _ h
  refine Residual.quadratic_cap size subK ?_
  obtain ⟨u,hu⟩:=eqs_exist A
  intro x hx
  obtain ⟨xz,ex⟩:=mem_filter.mp hx
  obtain ⟨sz,ls,full⟩:=cov x xz
  let D:=S x \ E
  have dl:∀t∈D,IsLine A t:=fun t ht=>ls t (mem_sdiff.mp ht).1
  refine ⟨lp u D,?_,?_,?_⟩
  · refine (totalDegree_finsetProd _ _).trans ?_
    have bound:=sum_le_sum (s:=D) fun t _=>form_degree (u t)
    simpa [D,card_sdiff_of_subset ex,sz,ne] using bound
  · intro z
    obtain ⟨t,td,xt⟩:=mem_biUnion.mp ((hu.zero dl (sub xz)).mp z)
    have h:x∈(S x).biUnion id:=mem_biUnion.mpr ⟨t,(mem_sdiff.mp td).1,xt⟩
    rw [full] at h
    exact notMem_erase _ _ h
  · intro y hy yx
    obtain ⟨ya,notE⟩:=mem_sdiff.mp hy
    have hy':y∈(S x).biUnion id:=full.symm ▸ mem_erase.mpr ⟨yx,ya⟩
    obtain ⟨t,ts,yt⟩:=mem_biUnion.mp hy'
    exact (hu.zero dl ya).mpr (mem_biUnion.mpr
      ⟨t,mem_sdiff.mpr ⟨ts,fun te=>notE (mem_biUnion.mpr ⟨t,te,yt⟩)⟩,yt⟩)

theorem residual_three {A Z:Finset Point} {E:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}
    (gc:IsGC 7 A) (el:∀l∈E,IsLine A l) (ne:E.card=5)
    (nu:(E.biUnion id).card=29) (sub:Z⊆A) (cov:∀x∈Z,IsCover A x (S x)) :
    (Z.filter fun x=>E⊆S x).card≤3 :=
  residual_three_le gc el ne nu.le sub cov
end
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical

theorem strict_union :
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
    20+(∑ t∈E 6,(t∩Z).card)≤((E 6).biUnion id).card ∧
    ((E 6).biUnion id).card≤28∧(∑ t∈E 6,(t∩Z).card)≤8:=by
  intro P X gc ln cap flat low M G g fam priv sep small Z zs lim pair total per L all few
    S n E e m h d budget geometry ne
  let B:=E 6
  have be:B=XM.linesOf X 6 \ G.biUnion id:=rfl
  have ge:e≤ h:=by unfold h; omega
  obtain ⟨_,_,_,_,b5,_⟩:=budget
  have empty:(E 5).card=0:=by
    have a:=b5 (by omega)
    unfold m at a
    omega
  have gg:∀R∈G,(∀l∈R,IsLine X l)∧R.card=5∧(R.biUnion id).card=30 :=
    fun R hr=>(fam R).mp hr
  have dis:=fun R hr Q hq hne=>(sep R hr Q hq hne).1
  have apart:=fun R hr Q hq hne=>(sep R hr Q hq hne).2
  have bound:20+(∑ t∈B,(t∩Z).card)≤(B.biUnion id).card :=
    XM.inc_strict gc g gg priv dis apart total ne
  have el (t) (ht:t∈B):IsLine X t:=(mem_filter.mp (mem_filter.mp (mem_sdiff.mp ht).1).1).2
  have sz (t) (ht:t∈B):t.card=6:=(mem_filter.mp (mem_sdiff.mp ht).1).2
  have nb:B.card=5:=ne
  have lt:(B.biUnion id).card≤29:=by
    have u:(B.biUnion id).card≤∑ t∈B,t.card:=card_biUnion_le
    rw [sum_congr rfl (g:=fun _=>6) sz,sum_const,smul_eq_mul,nb] at u
    by_contra! hi
    have bg:=(fam B).mpr ⟨el,nb,by omega⟩
    obtain ⟨t,ht⟩:=card_pos.mp (show 0<B.card by omega)
    exact (mem_sdiff.mp ht).2 (mem_biUnion.mpr ⟨B,bg,ht⟩)
  suffices no:(B.biUnion id).card≠29 by
    have le:(B.biUnion id).card≤28:=by omega
    have leq:(∑ t∈B,(t∩Z).card)≤8:=by omega
    exact ⟨bound,le,leq⟩
  intro nu
  have q:5≤∑ t∈B,(t∩Z).card:=by
    have sub:B.biUnion id⊆X:=biUnion_subset.mpr fun t ht=>(el t ht).sub
    have cover:B.biUnion id∩Z⊆B.biUnion (fun t=>t∩Z):=by
      intro x hx
      obtain ⟨hu,hz⟩:=mem_inter.mp hx
      obtain ⟨t,ht,xt⟩:=mem_biUnion.mp hu
      exact mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨xt,hz⟩⟩
    refine le_trans ?_ ((card_le_card cover).trans card_biUnion_le)
    have k:=card_union_add_card_inter (B.biUnion id) Z
    have hi:=card_le_card (union_subset sub (show Z⊆X from sdiff_subset))
    rw [gc.1] at hi
    omega
  have raw:=XM.ext_pairs_def g gg dis apart (show Z=_ from rfl) be nb
  have cost:((G.biUnion id ×ˢ B).filter fun p=>Disjoint p.1 p.2).card≤5:=by
    suffices k:((G.biUnion id ×ˢ B).filter fun p=>Disjoint p.1 p.2).card+5≤10 by omega
    exact le_trans (Nat.add_le_add_left q _) raw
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
  have thin (R) (hr:R∈G):(R.filter fun l=>l.card=7).card≤2:=by
    refine (card_le_card ?_).trans (geometry.2 R hr)
    intro l hl
    obtain ⟨lr,szl⟩:=mem_filter.mp hl
    exact mem_inter.mpr ⟨all l ((gg R hr).1 l lr) szl,lr⟩
  have sixty:=(grid_pressure_plus X gc cap flat low G g gg priv dis apart pair V cov force
    per zs lim few geometry.2).1
  have res:=XM.residual_three (S:=V) gc el nb nu sub (fun x hx=>cov x (sub hx))
  have use (t) (te:t∈B) (tm:TwiceMiss (G.biUnion id) t) :
      (Z.filter fun x=>t∈V x).card≤4:=by
    obtain ⟨a,ac,_,_,_,sa,_,da,_⟩:=tm
    obtain ⟨R,hr,ar⟩:=mem_biUnion.mp ac
    have out:t∉R:=fun tr=>(mem_sdiff.mp te).2 (mem_biUnion.mpr ⟨R,hr,tr⟩)
    have k:=(disjoint_external gc cc cov low flat g gg sep force (fun Q hq=>(small Q hq).2.1)
      (fun l hl c=>(mem_filter.mp (all l hl c)).1) hr (small R hr).1 (per R hr)
      ar sa (core R hr) (rare a (mem_biUnion.mpr ⟨R,hr,ar⟩) sa) out (el t te) da).1
    refine (card_le_card ?_).trans k
    intro x hx
    obtain ⟨xz,xt⟩:=mem_filter.mp hx
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨sub xz,xt⟩,xz⟩
  exact all_exhaustion gc cc (fun R hr=>⟨(gg R hr).2.1,(gg R hr).1,(gg R hr).2.2⟩)
    sep core priv force sub zs thin few cov low flat nb nu el sz short cost rare use res sixty
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {x:Point}
    {B C E:Finset (Finset Point)}

theorem tight_bi_sep {ι α:Type*} [DecidableEq α] {s:Finset ι} {f:ι→Finset α}
    (tight:∑ i∈s,(f i).card≤(s.biUnion f).card)
    {i j:ι} (hi:i∈s) (hj:j∈s) (ne:i≠j) :
    Disjoint (f i) (f j):=by
  refine disjoint_left.mpr fun y yi yj=>?_
  let g (k:ι):=if k=i then (f k).erase y else f k
  have sub:s.biUnion f⊆s.biUnion g:=by
    intro z hz
    obtain ⟨k,hk,zk⟩:=mem_biUnion.mp hz
    by_cases e:z=y
    · subst z
      exact mem_biUnion.mpr ⟨j,hj,by simpa [g,ne.symm] using yj⟩
    · exact mem_biUnion.mpr ⟨k,hk,by unfold g; split <;> simp [e,zk]⟩
  have small (k) (_:k∈s):(g k).card≤(f k).card:=by
    unfold g
    split
    · exact card_le_card (erase_subset ..)
    · exact le_rfl
  have lt:(g i).card<(f i).card:=by simpa [g] using card_erase_lt_of_mem yi
  exact (not_lt_of_ge (tight.trans ((card_le_card sub).trans card_biUnion_le)))
    (sum_lt_sum small ⟨i,hi,lt⟩)

theorem tight_cover (cov:IsCover A x B)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=28)
    (e:(B∩E).card=2∨(B∩E).card=4) :
    let S:=(B∩E).biUnion id∪{x}
    x∈E.biUnion id ∧
    (∀t∈E \ B,(t∩S).card+1=(B∩E).card) ∧
    (∀t∈E \ B,∀r∈E \ B,t≠r→Disjoint (t \ S) (r \ S)) ∧
    (∀t∈B∩E,∀r∈B∩E,t≠r→Disjoint t r):=by
  intro S
  let U:=E.biUnion id
  let u:=(B∩E).card
  let V:=(B∩E).biUnion id
  let f (t:Finset Point):=t \ S
  have sx:S=V∪{x}:=rfl
  have eq:(E \ B).biUnion f=U \ S:=by
    ext y
    constructor
    · intro hy
      obtain ⟨t,ht,yt⟩:=mem_biUnion.mp hy
      obtain ⟨m,n⟩:=mem_sdiff.mp yt
      exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨t,(mem_sdiff.mp ht).1,m⟩,n⟩
    · intro hy
      obtain ⟨m,n⟩:=mem_sdiff.mp hy
      obtain ⟨t,te,yt⟩:=mem_biUnion.mp m
      have tb:t∉B:=fun h=>n (mem_union_left _
        (mem_biUnion.mpr ⟨t,mem_inter.mpr ⟨h,te⟩,yt⟩))
      exact mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨te,tb⟩,mem_sdiff.mpr ⟨yt,n⟩⟩
  have left:∑ t∈B∩E,(id t).card=6*u:=by
    have h (t) (ht:t∈B∩E):(id t).card=6:=sz t (mem_inter.mp ht).2
    rw [sum_congr rfl h,sum_const,smul_eq_mul,mul_comm]
  have ne':(E \ B).card=5 - u:=by
    have h:=card_sdiff_add_card_inter E B
    rw [ne,inter_comm] at h
    unfold u
    omega
  have nb:(B \ E).card=7 - u:=by
    have h:=card_sdiff_add_card_inter B E
    rw [cov.1] at h
    unfold u
    omega
  have bound (t) (ht:t∈E \ B):(f t).card≤7 - u:=by
    obtain ⟨te,tb⟩:=mem_sdiff.mp ht
    have sub:f t⊆(B \ E).biUnion (fun l=>t∩l):=by
      intro p hp
      obtain ⟨pt,ps⟩:=mem_sdiff.mp hp
      have px:p≠x:=fun h=>ps (mem_union_right _ (mem_singleton.mpr h))
      have pb:p∈B.biUnion id:=by
        rw [cov.2.2]
        exact mem_erase.mpr ⟨px,(el t te).sub pt⟩
      obtain ⟨l,lb,pl⟩:=mem_biUnion.mp pb
      have le:l∉E:=fun m=>ps (mem_union_left _
        (mem_biUnion.mpr ⟨l,mem_inter.mpr ⟨lb,m⟩,pl⟩))
      exact mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨lb,le⟩,mem_inter.mpr ⟨pt,pl⟩⟩
    have hit (l) (hl:l∈B \ E):(t∩l).card≤1 :=
      (el t te).overlap (cov.2.1 l (mem_sdiff.mp hl).1)
        fun h=>tb (h.symm ▸ (mem_sdiff.mp hl).1)
    have h:=((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum hit)
    rw [sum_const,smul_eq_mul,mul_one,nb] at h
    exact h
  have vv:V.card≤∑ t∈B∩E,(id t).card:=card_biUnion_le
  have uu:(U \ S).card≤∑ t∈E \ B,(f t).card:=by rw [← eq]; exact card_biUnion_le
  have cap:=sum_le_sum bound
  rw [sum_const,smul_eq_mul,ne'] at cap
  have us:=card_sdiff_add_card_inter U S
  have su:(U∩S).card≤ S.card:=card_le_card inter_subset_right
  have sv:S.card≤ V.card+1:=by
    rw [sx,← card_singleton x]
    exact card_union_le _ _
  have m:(5-u)*(7-u)+6*u+1=28:=by
    unfold u
    rcases e with h|h <;> rw [h]
  change U.card=28 at nu
  have ux:S⊆U:=by
    have eq':U∩S=S:=eq_of_subset_of_card_le inter_subset_right (by omega)
    exact inter_eq_right.mp eq'
  refine ⟨ux (mem_union_right _ (mem_singleton.mpr rfl)),?_,?_,?_⟩
  · intro t ht
    have h:(f t).card=7-u:=by
      by_contra q
      have z:=sum_lt_sum bound ⟨t,ht,lt_of_le_of_ne (bound t ht) q⟩
      rw [sum_const,smul_eq_mul,ne'] at z
      omega
    change (t \ S).card=7-u at h
    have b:=card_sdiff_add_card_inter t S
    rw [sz t (mem_sdiff.mp ht).1] at b
    change (t∩S).card+1=u
    omega
  · intro t ht r hr tr
    apply tight_bi_sep (f:=f) _ ht hr tr
    rw [eq]
    omega
  · intro t ht r hr tr
    apply tight_bi_sep (f:=id) _ ht hr tr
    change _≤ V.card
    omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {x:Point}
    {B C E:Finset (Finset Point)}
noncomputable def doubles (E:Finset (Finset Point)) :=
  (E.biUnion id).filter fun p=>2≤(E.filter fun l=>p∈l).card

theorem doubles_mem {p:Point} (te:t∈E) (pt:p∈t) :
    p∈doubles E↔∃r∈E,r≠t∧p∈r:=by
  constructor
  · intro h
    obtain ⟨r,m,n⟩:=exists_mem_ne (show 1<(E.filter fun l=>p∈l).card from
      (mem_filter.mp h).2) t
    exact ⟨r,(mem_filter.mp m).1,n,(mem_filter.mp m).2⟩
  · rintro ⟨r,re,n,pr⟩
    refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨t,te,pt⟩,?_⟩
    exact one_lt_card.mpr ⟨r,mem_filter.mpr ⟨re,pr⟩,t,mem_filter.mpr ⟨te,pt⟩,n⟩

theorem doubles_size (ne:E.card=5) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=28)
    (cap:∀p∈E.biUnion id,(E.filter fun l=>p∈l).card≤2) :
    (doubles E).card=2:=by
  let U:=E.biUnion id
  have cnt (p) (hp:p∈U):(E.filter fun l=>p∈l).card =
      1+(if 2≤(E.filter fun l=>p∈l).card then 1 else 0):=by
    obtain ⟨t,te,pt⟩:=mem_biUnion.mp hp
    have low:=card_pos.mpr (show (E.filter fun l=>p∈l).Nonempty from
      ⟨t,mem_filter.mpr ⟨te,pt⟩⟩)
    have hi:=cap p hp
    split <;> omega
  have tot:(∑ p∈U,(E.filter fun l=>p∈l).card)=30:=by
    simp_rw [card_filter]
    rw [sum_comm]
    have row (t) (te:t∈E):(∑ p∈U,if p∈t then 1 else 0)=6:=by
      have sub:t⊆U:=fun p hp=>mem_biUnion.mpr ⟨t,te,hp⟩
      rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,sz t te]
    rw [sum_congr rfl row,sum_const,smul_eq_mul,ne]
  rw [sum_congr rfl cnt,sum_add_distrib,sum_const,smul_eq_mul,mul_one,← card_filter] at tot
  change U.card+(doubles E).card=30 at tot
  change U.card=28 at nu
  omega

theorem tight_two (cov:IsCover A x B)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=28) (u:(B∩E).card=2) :
    x∈E.biUnion id∧∀t∈E,x∈t→t∩doubles E⊆{x}:=by
  obtain ⟨xu,left,rem,_⟩:=tight_cover cov ne el sz nu (Or.inl u)
  refine ⟨xu,?_⟩
  intro t te xt p hp
  obtain ⟨pt,pd⟩:=mem_inter.mp hp
  obtain ⟨r,re,n,pr⟩:=(doubles_mem te pt).mp pd
  have tb:t∉B:=by
    intro h
    have xx:x∈B.biUnion id:=mem_biUnion.mpr ⟨t,h,xt⟩
    rw [cov.2.2] at xx
    exact (mem_erase.mp xx).1 rfl
  have m:=mem_sdiff.mpr ⟨te,tb⟩
  let S:=(B∩E).biUnion id∪{x}
  have ps:p∈S:=by
    by_contra miss
    have rb:r∉B:=fun h=>miss (mem_union_left _
      (mem_biUnion.mpr ⟨r,mem_inter.mpr ⟨h,re⟩,pr⟩))
    exact disjoint_left.mp (rem t m r (mem_sdiff.mpr ⟨re,rb⟩) n.symm)
      (mem_sdiff.mpr ⟨pt,miss⟩) (mem_sdiff.mpr ⟨pr,miss⟩)
  have lim:(t∩S).card≤1:=by
    have c:=left t m
    change (t∩S).card+1=_ at c
    omega
  exact mem_singleton.mpr (card_le_one.mp lim p (mem_inter.mpr ⟨pt,ps⟩) x
    (mem_inter.mpr ⟨xt,mem_union_right _ (mem_singleton.mpr rfl)⟩))
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {x:Point}
    {B C E:Finset (Finset Point)}
noncomputable def lonely (E:Finset (Finset Point)) :=
  E.filter fun l=>Disjoint l (doubles E)

theorem lonely_count (ne:E.card=5) (el:∀l∈E,IsLine A l)
    (size:(doubles E).card=2) :
    (lonely E).card≤2 ∧
      ((lonely E).card=2→∃l∈E,doubles E⊆l):=by
  obtain ⟨y,z,n,eq⟩:=card_eq_two.mp size
  have yd:y∈doubles E:=by rw [eq];simp
  have zd:z∈doubles E:=by rw [eq];simp
  let Y:=E.filter fun l=>y∈l
  let W:=E.filter fun l=>z∈l
  have yh:2≤ Y.card:=(mem_filter.mp yd).2
  have wh:2≤ W.card:=(mem_filter.mp zd).2
  have join (l) (hl:l∈Y∩W):l∈E∧doubles E⊆l:=by
    obtain ⟨h,k⟩:=mem_inter.mp hl
    refine ⟨(mem_filter.mp h).1,?_⟩
    rw [eq]
    exact insert_subset (mem_filter.mp h).2 (singleton_subset_iff.mpr (mem_filter.mp k).2)
  have small:(Y∩W).card≤1:=by
    apply card_le_one.mpr
    intro l hl m hm
    by_contra d
    have le:=(el l (join l hl).1).overlap (el m (join m hm).1) d
    have u:=(card_le_card (subset_inter (join l hl).2 (join m hm).2)).trans le
    omega
  have count:=card_union_add_card_inter Y W
  have cover:lonely E∪(Y∪W)⊆E:=by
    exact union_subset (filter_subset _ _) (union_subset (filter_subset _ _) (filter_subset _ _))
  have free:Disjoint (lonely E) (Y∪W):=by
    refine disjoint_left.mpr fun t h u=>?_
    have d:=(mem_filter.mp h).2
    rcases mem_union.mp u with a|b
    · exact disjoint_left.mp d (mem_filter.mp a).2 yd
    · exact disjoint_left.mp d (mem_filter.mp b).2 zd
  have b:=card_le_card cover
  rw [card_union_of_disjoint free] at b
  refine ⟨by omega,fun h=>?_⟩
  obtain ⟨l,hl⟩:=card_pos.mp (show 0<(Y∩W).card by omega)
  exact ⟨l,join l hl⟩

theorem tight_two_targets {S:Point→Finset (Finset Point)}
    (cov:∀x∈Z,IsCover A x (S x))
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=28) (size:(doubles E).card=2)
    (core:∀l∈E,(l∩Z).card≤2) :
    let P:=Z.filter fun x=>(S x∩E).card=2
    P.card≤4 ∧
    ((∃t∈E,doubles E⊆t)→P⊆(lonely E).biUnion id):=by
  intro P
  let J:=(lonely E).biUnion fun l=>l∩Z
  have small:J.card≤2*(lonely E).card:=by
    have h:=sum_le_sum (s:=lonely E) fun t ht=>core t (mem_filter.mp ht).1
    rw [sum_const,smul_eq_mul,mul_comm] at h
    exact card_biUnion_le.trans h
  have sel (x) (h:x∈P) :=
    tight_two (cov x (mem_filter.mp h).1) ne el sz nu (mem_filter.mp h).2
  have inj (x) (h:x∈P) (d:x∉doubles E):x∈J:=by
    obtain ⟨xu,q⟩:=sel x h
    obtain ⟨l,le,xl⟩:=mem_biUnion.mp xu
    have lone:Disjoint l (doubles E):=by
      refine disjoint_left.mpr fun p pl pd=>d ?_
      have e:=mem_singleton.mp (q l le xl (mem_inter.mpr ⟨pl,pd⟩))
      exact e ▸ pd
    exact mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨le,lone⟩,mem_inter.mpr ⟨xl,(mem_filter.mp h).1⟩⟩
  have st (h:∃t∈E,doubles E⊆t):P⊆J:=by
    obtain ⟨t,te,dt⟩:=h
    intro x hx
    apply inj x hx
    intro xd
    have sub:=subset_trans (subset_inter dt (Subset.refl (doubles E))) ((sel x hx).2 t te (dt xd))
    have bad:=card_le_card sub
    rw [size,card_singleton] at bad
    omega
  obtain ⟨lim,full⟩:=lonely_count ne el size
  constructor
  · by_cases two:(lonely E).card=2
    · have:=card_le_card (st (full two))
      omega
    · have sub:P⊆J∪doubles E:=by
        intro x hx
        by_cases xd:x∈doubles E
        · exact mem_union_right _ xd
        exact mem_union_left _ (inj x hx xd)
      have:=(card_le_card sub).trans (card_union_le _ _)
      omega
  · intro h x hx
    obtain ⟨l,hl,xl⟩:=mem_biUnion.mp (st h hx)
    exact mem_biUnion.mpr ⟨l,hl,(mem_inter.mp xl).1⟩
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset XMGascaArr XMGascaFaces XMGascaBudget
open scoped Classical

theorem inc_paid_mult (c b:ℕ) (cap:c+b≤8) (lo:3≤ c)
    (Z U:Prop) [Decidable Z] [Decidable U] (z:Z→4≤ c) (u:b≠0→U) :
    12*(c+b)+2*(4+if Z then b else 0)+2*(if 3≤ b then 1 else 0) ≤
      34+weight (c+b)+2*c+2*(if U then 1 else 0):=by
  by_cases m:3≤ b
  · rw [if_pos m,if_pos (u (by omega))]
    split
    · have high:4≤ c:=z (by assumption)
      have le:7≤ c+b:=by omega
      generalize e:c+b=d at le cap ⊢
      interval_cases d <;> norm_num [weight,penalty,indicator] <;> omega
    · have le:6≤ c+b:=by omega
      generalize e:c+b=d at le cap ⊢
      interval_cases d <;> norm_num [weight,penalty,indicator] <;> omega
  · rw [if_neg m,mul_zero,add_zero]
    exact inc_paid c b cap lo Z U z u

theorem inc_lower_mult (nq:NoQuad150) {A Z:Finset Point} (h:IsGC 7 A)
    {C E:Finset (Finset Point)} (car:∀l∈C,IsLine A l∧5≤ l.card)
    (many:C.card=20) (cost:∑ l∈C,l.card=120)
    (six:∀l∈E,IsLine A l∧l.card=6∧l∉C)
    (size:E.card=5) (za:Z⊆A)
    (base:∀p∈A,3≤ valency C p) (core:∀p∈Z,4≤ valency C p) :
    20+(∑ l∈E,(l∩Z).card)+(A.filter fun p=>3≤ valency E p).card≤(E.biUnion id).card:=by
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
  have paid (p:Point) (hp:p∈A) :
      12*valency (C∪E) p+2*(4+if p∈Z then valency E p else 0)+2*(if 3≤ valency E p then 1 else 0) ≤
      34+weight (valency (C∪E) p)+2*valency C p+2*(if p∈U then 1 else 0):=by
    have k:=cap p hp
    rw [aux] at k ⊢
    refine inc_paid_mult _ _ k (base p hp) _ _ (core p) ?_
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
  have vt:∑ x∈A,(if 3≤ valency E x then 1 else 0) =
      (A.filter fun p=>3≤ valency E p).card:=by rw [card_filter]
  have s:=sum_le_sum paid
  simp only [sum_add_distrib,← mul_sum,vz,vu,vt,sum_const,smul_eq_mul,h.1,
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

theorem inc_small_mult (nq:NoQuad150) {A:Finset Point} (gc:IsGC 7 A)
    {G:Finset (Finset (Finset Point))} (g:G.card=4)
    (good:∀R∈G,(∀l∈R,IsLine A l)∧R.card=5∧(R.biUnion id).card=30)
    (priv:∀R∈G,∀l∈R,5≤(l \ (R.erase l).biUnion id).card)
    (sep:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q)
    (apart:∀R∈G,∀Q∈G,R≠Q→Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (top:(∑ R∈G,∑ l∈R,l.card)≤123) :
    let Z:=A \ G.biUnion fun R=>A \ R.biUnion id
    let E:=linesOf A 6 \ G.biUnion id
    E.card=5→20+(∑ l∈E,(l∩Z).card)+(A.filter fun p=>3≤ valency E p).card≤(E.biUnion id).card:=by
  intro Z E size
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
  exact inc_lower_mult nq gc car many cost (out 6) size (Z:=Z) sdiff_subset base core

theorem small_targets {A:Finset Point} (gc:IsGC 7 A)
    {G:Finset (Finset (Finset Point))} (g:G.card=4)
    (good:∀R∈G,(∀l∈R,IsLine A l)∧R.card=5∧(R.biUnion id).card=30)
    (priv:∀R∈G,∀l∈R,5≤(l \ (R.erase l).biUnion id).card)
    (sep:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q)
    (apart:∀R∈G,∀Q∈G,R≠Q→Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (top:(∑ R∈G,∑ l∈R,l.card)≤123) :
    ∀{Z:Finset Point} {E:Finset (Finset Point)} {S:Point→Finset (Finset Point)},
    Z=A \ G.biUnion (fun R=>A \ R.biUnion id) →
    E=linesOf A 6 \ G.biUnion id →
    E.card=5→(E.biUnion id).card=28→8≤(∑ l∈E,(l∩Z).card) →
    (∀x∈Z,IsCover A x (S x)) →
    (∀l∈E,(l∩Z).card≤2) →
    (Z.filter fun x=>(S x∩E).card=2).card≤4:=by
  intro Z E S ez ee ne nu inc cov core
  have out (l) (hl:l∈E):IsLine A l∧l.card=6:=by
    rw [ee] at hl
    have h:=mem_filter.mp (mem_sdiff.mp hl).1
    exact ⟨trace_mem.mp h.1,h.2⟩
  have nq:NoQuad150:=by
    intro X h T gd many paid sat total
    exact XMGascaBudget.dual_quad h gd many paid sat total
  have bound:20+(∑ l∈E,(l∩Z).card)+(A.filter fun p=>3≤ valency E p).card ≤
      (E.biUnion id).card:=by
    subst E Z
    exact inc_small_mult nq gc g good priv sep apart top ne
  have hi (p) (hp:p∈E.biUnion id):(E.filter fun l=>p∈l).card≤2:=by
    by_contra! high
    obtain ⟨l,le,pl⟩:=mem_biUnion.mp hp
    have m:p∈A.filter (fun q=>3≤ valency E q) :=
      mem_filter.mpr ⟨(out l le).1.sub pl,high⟩
    have pos:=card_pos.mpr ⟨p,m⟩
    omega
  have sz:=fun l hl=>(out l hl).2
  have n:=doubles_size ne sz nu hi
  exact (tight_two_targets cov ne (fun l hl=>(out l hl).1) sz nu n core).1
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
open MvPolynomial
variable {W:Finset Point}

theorem repeat_drop {d:ℕ} (la:IsLine A a)
    (R:Finset Point) (ra:R⊆a) (size:d<R.card)
    (away:Disjoint W a) (sub:W⊆A) (_xw:x∈W)
    (H:Curve) (sep:Separates d W x H) (zero:∀p∈R,valAt p H=0) :
    CanSep (d - 1) W x:=by
  obtain ⟨u,hu,rfl⟩:=la
  obtain ⟨K,hk⟩:=line_dvd_zeros hu sep.1 size
    (fun p hp=>(mem_filter.mp (ra hp)).2) zero
  obtain ⟨deg,hx,h⟩:=sep
  rw [hk,map_mul] at hx
  have nz:K≠0:=fun e=>hx (by rw [e,map_zero,mul_zero])
  rw [hk,totalDegree_mul_of_isDomain (form_ne_zero hu) nz,form_deg hu] at deg
  refine ⟨K,by omega,fun e=>hx (by rw [e,mul_zero]),?_⟩
  intro p hp ne
  have z:=h p hp ne
  rw [hk,map_mul] at z
  exact (mul_eq_zero.mp z).resolve_left fun e =>
    disjoint_left.mp away hp (mem_filter.mpr ⟨sub hp,(form_through _ _).mp e⟩)

theorem repeat_grid_block (la:IsLine A a) (lb:IsLine A b) (lt:IsLine A t)
    (sa:a.card=6)
    (wa:(a∩W).card=5) (wb:(b∩W).card=5) (wt:(t∩W).card=5)
    (ab:Disjoint (a∩W) (b∩W))
    (atd:Disjoint (a∩W) (t∩W)) (bt:Disjoint (b∩W) (t∩W))
    (xt:x∈t∩W)
    (F:Curve) (degree:F.totalDegree≤5)
    (zero:∀p∈W,valAt p F=0)
    (other:∀p∈a,p∉W→valAt p F≠0) :
    ¬ CanSep 5 W x:=by
  rintro ⟨G,dg,nx,zeros⟩
  have non:(a \ W).Nonempty:=by
    have:=card_sdiff_add_card_inter a W
    exact card_pos.mp (by omega)
  obtain ⟨p,hp⟩:=non
  obtain ⟨pa,pw⟩:=mem_sdiff.mp hp
  let c:=valAt p G / valAt p F
  let H:=G - MvPolynomial.C c*F
  have dh:H.totalDegree≤5:=(totalDegree_sub ..).trans
    (max_le dg ((totalDegree_mul ..).trans (by simpa using degree)))
  have eq (q) (hq:q∈W):valAt q H=valAt q G:=by
    unfold H
    rw [map_sub,map_mul,zero q hq,mul_zero,sub_zero]
  have ha (q) (hq:q∈a):valAt q H=0:=by
    by_cases qw:q∈W
    · rw [eq q qw]
      exact zeros q qw (fun e=>disjoint_left.mp atd (mem_inter.mpr ⟨hq,qw⟩) (e.symm ▸ xt))
    have s:=card_sdiff_add_card_inter a W
    have e:=card_le_one.mp (show (a \ W).card≤1 from by omega) q (mem_sdiff.mpr ⟨hq,qw⟩) p hp
    subst q
    unfold H
    rw [map_sub,map_mul,show valAt p (MvPolynomial.C c)=c by simp [valAt]]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (other p pa pw)).symm
  let Y:=(b∩W)∪(t∩W)
  have yu:Y⊆A:=union_subset (inter_subset_left.trans lb.sub) (inter_subset_left.trans lt.sub)
  have yw:Y⊆W:=union_subset inter_subset_right inter_subset_right
  have ya:Disjoint Y a:=by
    apply disjoint_left.mpr
    intro q qy qa
    have aq:q∈a∩W:=mem_inter.mpr ⟨qa,yw qy⟩
    rcases mem_union.mp qy with qb|qt
    · exact disjoint_left.mp ab aq qb
    exact disjoint_left.mp atd aq qt
  have xy:x∈Y:=mem_union_right _ xt
  have sep:Separates 5 Y x H:=⟨dh,by rw [eq x (yw xy)]; exact nx,fun q qy ne =>
    (eq q (yw qy)).trans (zeros q (yw qy) ne)⟩
  obtain ⟨K,dk,kx,kz⟩:=repeat_drop la a Subset.rfl (by omega) ya yu xy H sep ha
  have away:Disjoint (t∩W) b:=by
    apply disjoint_left.mpr
    intro q qt qb
    exact disjoint_left.mp bt (mem_inter.mpr ⟨qb,(mem_inter.mp qt).2⟩) qt
  have ks:Separates 4 (t∩W) x K :=
    ⟨dk,kx,fun q qt ne=>kz q (mem_union_right _ qt) ne⟩
  obtain ⟨L,dl,lx,lz⟩:=repeat_drop lb (b∩W) inter_subset_left (by omega) away
    (inter_subset_left.trans lt.sub) xt K ks
    (fun q qb=>kz q (mem_union_left _ qb) (fun e=>disjoint_left.mp bt qb (e.symm ▸ xt)))
  obtain ⟨u,hu,rfl⟩:=lt
  have count:4 - 1<((lineSet A u∩W).erase x).card:=by
    rw [card_erase_of_mem xt,wt]
    decide
  obtain ⟨P,hp'⟩:=line_dvd_zeros hu dl count
    (fun q hq=>(mem_filter.mp (mem_inter.mp (mem_of_mem_erase hq)).1).2)
    (fun q hq=>lz q (mem_of_mem_erase hq) (mem_erase.mp hq).1)
  exact lx (by rw [hp',map_mul,(form_through _ _).mpr (mem_filter.mp (mem_inter.mp xt).1).2,zero_mul])
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}

theorem repeat_uniform {W:Finset Point} {n:ℕ}
    (cover:W⊆E.biUnion id) (big:E.card*n≤ W.card)
    (bound:∀t∈E,(t∩W).card≤ n) (te:t∈E) :
    (t∩W).card=n∧∀l∈E,t≠l→Disjoint (t∩W) (l∩W):=by
  let Y:=(E.erase t).biUnion fun l=>l∩W
  have sub:W⊆(t∩W)∪Y:=by
    intro p hp
    obtain ⟨l,hl,pl⟩:=mem_biUnion.mp (cover hp)
    by_cases eq:l=t
    · subst l
      exact mem_union_left _ (mem_inter.mpr ⟨pl,hp⟩)
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨l,mem_erase.mpr ⟨eq,hl⟩,mem_inter.mpr ⟨pl,hp⟩⟩)
  have small:Y.card≤(E.erase t).card*n:=by
    have le:=sum_le_sum (s:=E.erase t) (g:=fun _=>n)
      fun l hl=>bound l (mem_of_mem_erase hl)
    rw [sum_const,smul_eq_mul] at le
    exact card_biUnion_le.trans le
  rw [← card_erase_add_one te,add_mul,one_mul] at big
  have eq:=card_union_add_card_inter (t∩W) Y
  have w:=card_le_card sub
  have bn:=bound t te
  refine ⟨by omega,?_⟩
  intro l hl ne
  have zero:((t∩W)∩Y).card=0:=by omega
  have dj:=disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp zero)
  apply dj.mono_right
  intro p hp
  exact mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨ne.symm,hl⟩,hp⟩

theorem repeat_grid (cov:IsCover A x B)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=28) (mid:(B∩E).card=2∨(B∩E).card=4) :
    let U:=E.biUnion id
    let W:=(U \ (B∩E).biUnion id).erase x
    x∈U∧W⊆(E \ B).biUnion id ∧
      (∀t∈B∩E,∀l∈B∩E,t≠l→Disjoint t l) ∧
      ∀t∈E \ B,(t∩W).card=7 - (B∩E).card ∧
        t∩(B \ E).biUnion id=t∩W ∧
        ∀l∈E \ B,t≠l→Disjoint (t∩W) (l∩W):=by
  intro U W
  let u:=(B∩E).card
  let Y:=(B∩E).biUnion id
  have ub:(B \ E).card=7 - u:=by
    have h:=card_sdiff_add_card_inter B E
    rw [cov.1] at h
    unfold u
    omega
  have ue:(E \ B).card=5 - u:=by
    have h:=card_sdiff_add_card_inter E B
    rw [ne,inter_comm] at h
    unfold u
    omega
  have included:Y⊆U:=by
    intro p hp
    obtain ⟨t,ht,pt⟩:=mem_biUnion.mp hp
    exact mem_biUnion.mpr ⟨t,(mem_inter.mp ht).2,pt⟩
  have left:Y.card≤ u*6:=by
    have h:Y.card≤∑ l∈B∩E,l.card:=card_biUnion_le
    have e (l) (hl:l∈B∩E):l.card=6:=sz l (mem_inter.mp hl).2
    rw [sum_congr rfl e,sum_const,smul_eq_mul] at h
    exact h
  have wd:W⊆(E \ B).biUnion id:=by
    intro p hp
    obtain ⟨pu,py⟩:=mem_sdiff.mp (mem_erase.mp hp).2
    obtain ⟨t,te,pt⟩:=mem_biUnion.mp pu
    have tb:t∉B:=fun h=>py (mem_biUnion.mpr ⟨t,mem_inter.mpr ⟨h,te⟩,pt⟩)
    exact mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨te,tb⟩,pt⟩
  have wk:W⊆(B \ E).biUnion id:=by
    intro p hp
    obtain ⟨px,pp⟩:=mem_erase.mp hp
    obtain ⟨pu,py⟩:=mem_sdiff.mp pp
    have pa:p∈A:=(show U⊆A from biUnion_subset.mpr fun l hl=>(el l hl).sub) pu
    have pb:p∈B.biUnion id:=by rw [cov.2.2]; exact mem_erase.mpr ⟨px,pa⟩
    obtain ⟨t,tb,pt⟩:=mem_biUnion.mp pb
    have te:t∉E:=fun h=>py (mem_biUnion.mpr ⟨t,mem_inter.mpr ⟨tb,h⟩,pt⟩)
    exact mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨tb,te⟩,pt⟩
  have bound (t) (ht:t∈E \ B) :
      (t∩(B \ E).biUnion id).card≤7 - u:=by
    have hit (l) (hl:l∈B \ E):(t∩l).card≤1 :=
      (el t (mem_sdiff.mp ht).1).overlap (cov.2.1 l (mem_sdiff.mp hl).1)
        fun e=>(mem_sdiff.mp ht).2 (e.symm ▸ (mem_sdiff.mp hl).1)
    have sub:t∩(B \ E).biUnion id⊆(B \ E).biUnion fun l=>t∩l:=by
      intro p hp
      obtain ⟨pt,pp⟩:=mem_inter.mp hp
      obtain ⟨l,hl,pl⟩:=mem_biUnion.mp pp
      exact mem_biUnion.mpr ⟨l,hl,mem_inter.mpr ⟨pt,pl⟩⟩
    have h:=((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum hit)
    rw [sum_const,smul_eq_mul,mul_one,ub] at h
    exact h
  have bound' (t) (ht:t∈E \ B):(t∩W).card≤7 - u :=
    (card_le_card (inter_subset_inter Subset.rfl wk)).trans (bound t ht)
  have upper:W.card≤(E \ B).card*(7 - u):=by
    have sub:W⊆(E \ B).biUnion fun l=>l∩W:=by
      intro p hp
      obtain ⟨l,hl,pl⟩:=mem_biUnion.mp (wd hp)
      exact mem_biUnion.mpr ⟨l,hl,mem_inter.mpr ⟨pl,hp⟩⟩
    have h:=((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum bound')
    rw [sum_const,smul_eq_mul] at h
    exact h
  have num:(E \ B).card*(7 - u)+u*6=27:=by
    rw [ue]
    rcases mid with h|h <;> unfold u <;> rw [h]
  have rem:(U \ Y).card=28 - Y.card:=(card_sdiff_of_subset included).trans (by rw [show U.card=28 from nu])
  have xn:x∈U:=by
    by_contra bad
    have eq:W=U \ Y:=erase_eq_of_notMem (fun h=>bad (mem_sdiff.mp h).1)
    rw [eq] at upper
    omega
  have wle:(U \ Y).card≤ W.card+1:=by
    have sub:U \ Y⊆insert x W:=by
      intro p hp
      by_cases px:p=x
      · exact mem_insert.mpr (Or.inl px)
      exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨px,hp⟩))
    exact (card_le_card sub).trans (card_insert_le _ _)
  have m:(E \ B).card*(7 - u)≤ W.card:=by omega
  have y:(B∩E).card*6≤ Y.card:=by change u*6≤ Y.card; omega
  refine ⟨xn,wd,?_,?_⟩
  · intro t ht l hl d
    have k:=repeat_uniform (show Y⊆(B∩E).biUnion id from Subset.rfl)
      y (fun t h=>(card_le_card inter_subset_left).trans (sz t (mem_inter.mp h).2).le) ht
    have h:=k.2 l hl d
    have sub (a) (ha:a∈B∩E):a⊆Y:=by
      intro p hp
      exact mem_biUnion.mpr ⟨a,ha,hp⟩
    rwa [inter_eq_left.mpr (sub t ht),inter_eq_left.mpr (sub l hl)] at h
  intro t ht
  obtain ⟨size,dis⟩:=repeat_uniform wd m bound' ht
  exact ⟨size,(eq_of_subset_of_card_le (inter_subset_inter Subset.rfl wk)
    ((bound t ht).trans size.ge)).symm,dis⟩
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}

theorem repeat_grid_unique (cov:IsCover A x B)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=28) (mid:(B∩E).card=2)
    {y:Point} (yu:y∈E.biUnion id) (cov':IsCover A y C) (sub:B∩E⊆C) :
    y=x:=by
  by_contra yx
  let W:=(E.biUnion id \ (B∩E).biUnion id).erase x
  obtain ⟨_,wd,_,grid⟩:=repeat_grid cov ne el sz nu (Or.inl mid)
  have wa:W⊆A:=by
    intro p hp
    exact (biUnion_subset.mpr (fun t ht=>(el t ht).sub) :
      E.biUnion id⊆A) (mem_sdiff.mp (mem_erase.mp hp).2).1
  have yw:y∈W:=by
    refine mem_erase.mpr ⟨yx,mem_sdiff.mpr ⟨yu,?_⟩⟩
    intro h
    obtain ⟨t,ht,yt⟩:=mem_biUnion.mp h
    have z:y∈C.biUnion id:=mem_biUnion.mpr ⟨t,sub ht,yt⟩
    rw [cov'.2.2] at z
    exact notMem_erase _ _ z
  obtain ⟨t,ht,yt⟩:=mem_biUnion.mp (wd yw)
  have count:=card_sdiff_add_card_inter E B
  rw [inter_comm,mid,ne] at count
  have ct:((E \ B).erase t).card=2:=by rw [card_erase_of_mem ht]; omega
  obtain ⟨a,b,ab,eq⟩:=card_eq_two.mp ct
  obtain ⟨atn,ha⟩:=mem_erase.mp (show a∈(E \ B).erase t by rw [eq]; simp)
  obtain ⟨btn,hb⟩:=mem_erase.mp (show b∈(E \ B).erase t by rw [eq]; simp)
  have ln (l) (hl:l∈E \ B):=el l (mem_sdiff.mp hl).1
  have n (l) (hl:l∈E \ B):(l∩W).card=5:=by
    have h:=(grid l hl).1
    rw [mid] at h
    exact h
  obtain ⟨F,_,deg,z⟩:=rect_product (A:=A) (F:=B \ E)
    (fun l hl=>cov.2.1 l (mem_sdiff.mp hl).1)
  have count':=card_sdiff_add_card_inter B E
  rw [cov.1,mid] at count'
  have zw (p) (pw:p∈W):valAt p F=0:=by
    obtain ⟨l,hl,pl⟩:=mem_biUnion.mp (wd pw)
    exact (z p (wa pw)).mpr (mem_inter.mp (show p∈l∩(B \ E).biUnion id by
      rw [(grid l hl).2.1]
      exact mem_inter.mpr ⟨pl,pw⟩)).2
  have other (p) (pa:p∈a) (pw:p∉W):valAt p F≠0:=by
    intro h
    have ph:p∈a∩(B \ E).biUnion id :=
      mem_inter.mpr ⟨pa,(z p ((ln a ha).sub pa)).mp h⟩
    rw [(grid a ha).2.1] at ph
    exact pw (mem_inter.mp ph).2
  apply repeat_grid_block (ln a ha) (ln b hb) (ln t ht) (sz a (mem_sdiff.mp ha).1)
    (n a ha) (n b hb) (n t ht) ((grid a ha).2.2 b hb ab) ((grid a ha).2.2 t ht atn)
    ((grid b hb).2.2 t ht btn) (mem_inter.mpr ⟨yt,yw⟩) F (by omega) zw other
  obtain ⟨G,_,dg,gz⟩:=rect_product (A:=A) (F:=C \ (B∩E))
    (fun l hl=>cov'.2.1 l (mem_sdiff.mp hl).1)
  rw [card_sdiff_of_subset sub,cov'.1,mid] at dg
  refine ⟨G,dg,?_,?_⟩
  · intro h
    obtain ⟨l,hl,yl⟩:=mem_biUnion.mp ((gz y (wa yw)).mp h)
    have g:y∈C.biUnion id:=mem_biUnion.mpr ⟨l,(mem_sdiff.mp hl).1,yl⟩
    rw [cov'.2.2] at g
    exact notMem_erase _ _ g
  intro p pw py
  have pp:p∈C.biUnion id:=by rw [cov'.2.2]; exact mem_erase.mpr ⟨py,wa pw⟩
  obtain ⟨l,hl,pl⟩:=mem_biUnion.mp pp
  have out:l∉B∩E:=fun h =>
    (mem_sdiff.mp (mem_erase.mp pw).2).2 (mem_biUnion.mpr ⟨l,h,pl⟩)
  exact (gz p (wa pw)).mpr (mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨hl,out⟩,pl⟩)
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
variable {S:Point→Finset (Finset Point)}

theorem repeat_two_cost (gc:IsGC 7 A) (cap:Capped A 7)
    (sz:∀l∈E,l.card=6)
    (short:∀l,IsLine A l→l∉C→l∉E→l.card≤4)
    (xa:x∈A) (cov:IsCover A x B) (two:(B∩E).card=2) :
    1≤(B∩C).card∧((B∩C).card≤1 →
      ∀a∈B∩C,∀t∈B∩E,Disjoint a t):=by
  have le:=repeat_weight cap sz short cov
  have hi:(B∩(E \ C)).card≤2 :=
    (card_le_card (inter_subset_inter Subset.rfl sdiff_subset)).trans two.le
  have full:(B.biUnion id).card=35:=by rw [cov.2.2,card_erase_of_mem xa,gc.1]
  have lo:(B.biUnion id).card≤∑ l∈B,l.card:=card_biUnion_le
  refine ⟨by omega,?_⟩
  intro small a ha t ht
  have sub:B∩(E \ C)⊆B∩E:=inter_subset_inter Subset.rfl sdiff_subset
  have equal:=eq_of_subset_of_card_le sub (by omega)
  have tc:t∉C:=(mem_sdiff.mp (mem_inter.mp (show t∈B∩(E \ C) by rwa [equal])).2).2
  have ta:t≠a:=fun e=>tc (e.symm ▸ (mem_inter.mp ha).2)
  have ab:=(mem_inter.mp ha).1
  have tb:=(mem_inter.mp ht).1
  have ss:B.biUnion id⊆a∪B.biUnion (fun l=>l \ a):=by
    intro y hy
    obtain ⟨l,hl,yl⟩:=mem_biUnion.mp hy
    by_cases ya:y∈a
    · exact mem_union_left _ ya
    exact mem_union_right _ (mem_biUnion.mpr ⟨l,hl,mem_sdiff.mpr ⟨yl,ya⟩⟩)
  have size:=(card_le_card ss).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  have one (l) (_:l∈B) :
      (l \ a).card+(if l=a then a.card else 0)+(if l=t then (t∩a).card else 0) ≤
        l.card:=by
    have eq:=card_sdiff_add_card_inter l a
    by_cases la:l=a
    · subst l
      simp [ta.symm]
    by_cases lt:l=t
    · subst l
      simp only [if_neg ta,if_true]
      omega
    simp only [if_neg la,if_neg lt]
    omega
  have agg:=sum_le_sum one
  simp only [sum_add_distrib,sum_ite_eq',if_pos ab,if_pos tb] at agg
  exact (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp
    (show (t∩a).card=0 from by omega))).symm

theorem repeat_two_lows (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=28)
    (short:∀l,IsLine A l→l∉C→l∉E→l.card≤4)
    (few:((C ×ˢ E).filter fun p=>Disjoint p.1 p.2).card≤2)
    (sub:Z⊆A) (cov:∀x∈Z,IsCover A x (S x)) :
    (Z.filter fun x=>(S x∩E).card=2∧(S x∩C).card≤1).card≤1:=by
  let D:=(C ×ˢ E).filter fun p=>Disjoint p.1 p.2
  have key (x) (hx:x∈Z) (u:(S x∩E).card=2) (c:(S x∩C).card≤1) :
      D.image Prod.snd=S x∩E:=by
    obtain ⟨pos,all⟩:=repeat_two_cost gc cap sz short (sub hx) (cov x hx) u
    have ss:S x∩E⊆D.image Prod.snd:=by
      intro t ht
      obtain ⟨a,ha⟩:=card_pos.mp pos
      exact mem_image.mpr ⟨(a,t),mem_filter.mpr ⟨mem_product.mpr
        ⟨(mem_inter.mp ha).2,(mem_inter.mp ht).2⟩,all c a ha t ht⟩,rfl⟩
    exact (eq_of_subset_of_card_le ss (card_image_le.trans (few.trans u.ge))).symm
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨xz,ux,cx⟩:=mem_filter.mp hx
  obtain ⟨yz,uy,cy⟩:=mem_filter.mp hy
  have same:=(key y yz uy cy).symm.trans (key x xz ux cx)
  have xu:=(repeat_grid (cov x xz) ne el sz nu (Or.inl ux)).1
  exact repeat_grid_unique (cov y yz) ne el sz nu uy xu (cov x xz)
    (same.symm ▸ (show S x∩E⊆S x from inter_subset_left))
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
variable {S:Point→Finset (Finset Point)}

theorem repeat_few_free (cov:IsCover A x B)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=28) (four:(B∩E).card=4)
    (eq:E \ B={a}) :
    ((B∩E).filter fun t=>Disjoint a t).card≤2:=by
  obtain ⟨ae,ab⟩:=mem_sdiff.mp (show a∈E \ B by simp [eq])
  let D:=B∩E
  let Y:=D.biUnion id
  have dj:(D:Set (Finset Point)).PairwiseDisjoint id :=
    (repeat_grid cov ne el sz nu (Or.inr four)).2.2.1
  have cy:Y.card=24:=by
    unfold Y
    rw [card_biUnion dj]
    simp only [id_eq]
    rw [sum_congr rfl (g:=fun _=>6) (fun t h=>sz t (mem_inter.mp h).2),
      sum_const,smul_eq_mul,show D.card=4 from four]
  have un:E.biUnion id=a∪Y:=by
    ext p
    constructor
    · intro hp
      obtain ⟨t,te,pt⟩:=mem_biUnion.mp hp
      by_cases tb:t∈B
      · exact mem_union_right _ (mem_biUnion.mpr ⟨t,mem_inter.mpr ⟨tb,te⟩,pt⟩)
      have ta:t=a:=mem_singleton.mp (eq ▸ (show t∈E \ B from mem_sdiff.mpr ⟨te,tb⟩))
      exact mem_union_left _ (ta ▸ pt)
    intro hp
    rcases mem_union.mp hp with ha|hy
    · exact mem_biUnion.mpr ⟨a,ae,ha⟩
    obtain ⟨t,ht,pt⟩:=mem_biUnion.mp hy
    exact mem_biUnion.mpr ⟨t,(mem_inter.mp ht).2,pt⟩
  have k:=card_union_add_card_inter a Y
  rw [← un,nu,cy,sz a ae] at k
  have sub:a∩Y⊆D.biUnion fun t=>a∩t:=by
    intro p hp
    obtain ⟨pa,py⟩:=mem_inter.mp hp
    obtain ⟨t,ht,pt⟩:=mem_biUnion.mp py
    exact mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨pa,pt⟩⟩
  have cost (t) (ht:t∈D):(a∩t).card+(if Disjoint a t then 1 else 0)≤1:=by
    obtain ⟨tb,te⟩:=mem_inter.mp ht
    split
    · rename_i dis
      rw [disjoint_iff_inter_eq_empty.mp dis,card_empty]
    exact (el a ae).overlap (el t te) (fun e=>ab (e.symm ▸ tb))
  have h:=sum_le_sum cost
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    show D.card=4 from four] at h
  have u:=(card_le_card sub).trans card_biUnion_le
  change (D.filter fun t=>Disjoint a t).card≤2
  omega

theorem repeat_four_limits_two (cov:∀z∈Z,IsCover A z (S z))
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=28) (xz:x∈Z) (four:(S x∩E).card=4) :
    (Z.filter fun y=>(S y∩E).card=2).card≤2:=by
  let P:=Z.filter fun y=>(S y∩E).card=2
  have h:=card_sdiff_add_card_inter E (S x)
  rw [ne,inter_comm,four] at h
  obtain ⟨a,eq⟩:=card_eq_one.mp (show (E \ S x).card=1 by omega)
  have xu:=(repeat_grid (cov x xz) ne el sz nu (Or.inr four)).1
  have choose (y) (hy:y∈P):∃b,b∈S x∩E∧Disjoint a b∧S y∩E={a,b}:=by
    obtain ⟨yz,two⟩:=mem_filter.mp hy
    have f:¬ S y∩E⊆S x:=by
      intro sub
      have e:=repeat_grid_unique (cov y yz) ne el sz nu two xu (cov x xz) sub
      subst y
      omega
    have ay:a∈S y∩E:=by
      by_contra no
      apply f
      intro t ht
      by_contra bad
      have ta:t=a:=mem_singleton.mp (show t∈({a}:Finset (Finset Point)) by
        rw [← eq]; exact mem_sdiff.mpr ⟨(mem_inter.mp ht).2,bad⟩)
      exact no (ta ▸ ht)
    have n:((S y∩E).erase a).card=1:=by rw [card_erase_of_mem ay,two]
    obtain ⟨b,r⟩:=card_eq_one.mp n
    obtain ⟨ba,by'⟩:=mem_erase.mp (show b∈(S y∩E).erase a by simp [r])
    have be:=(mem_inter.mp by').2
    have bx:b∈S x:=by
      by_contra bad
      exact ba (mem_singleton.mp (show b∈({a}:Finset (Finset Point)) by
        rw [← eq]; exact mem_sdiff.mpr ⟨be,bad⟩))
    have dis:=(repeat_grid (cov y yz) ne el sz nu (Or.inl two)).2.2.1 a ay b by' ba.symm
    refine ⟨b,mem_inter.mpr ⟨bx,be⟩,dis,?_⟩
    rw [← r,insert_erase ay]
  choose! f hf using choose
  apply le_trans _ (repeat_few_free (cov x xz) ne el sz nu four eq)
  apply card_le_card_of_injOn f
  · exact fun y hy=>mem_filter.mpr ⟨(hf y hy).1,(hf y hy).2.1⟩
  intro y hy z hz eq'
  obtain ⟨yz,ty⟩:=mem_filter.mp hy
  obtain ⟨zz,tz⟩:=mem_filter.mp hz
  have yu:=(repeat_grid (cov y yz) ne el sz nu (Or.inl ty)).1
  have equal:S z∩E=S y∩E:=by rw [(hf z hz).2.2,(hf y hy).2.2,eq']
  exact repeat_grid_unique (cov z zz) ne el sz nu tz yu (cov y yz)
    (equal.symm ▸ (show S y∩E⊆S y from inter_subset_left))
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}

theorem repeat_exhaustion {S:Point→Finset (Finset Point)} (gc:IsGC 7 A) (cap:Capped A 7)
    (fam:∀R∈G,DenseFamily A R)
    (sep:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core:∀R∈G,Z⊆R.biUnion id)
    (priv:∀R∈G,∀t∈R,5≤(t \ (R.erase t).biUnion id).card)
    (force:∀R∈G,∀y∈A \ R.biUnion id,R⊆S y)
    (zx:Z⊆A) (zs:Z.card=12)
    (two:∀R∈G,(R.filter fun l=>l.card=7).card≤2)
    (few:((G.biUnion id).filter fun l=>l.card=7).card≤5)
    (cov:∀x∈A,IsCover A x (S x))
    (low:∀D:Finset (Finset Point),(∀t∈D,IsLine A t)→D.card≤4 →
      (D.biUnion id).card≤25)
    (flat:∀a b c,IsLine A a→IsLine A b→IsLine A c →
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    (ne:E.card=5) (nu:(E.biUnion id).card=28)
    (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (short:∀l,IsLine A l→l∉G.biUnion id→l∉E→l.card≤4)
    (sparse:∀x∈Z,(S x∩E).card≤1 →
      3≤(S x∩G.biUnion id).card ∨
      (2≤(S x∩G.biUnion id).card∧∃R∈G,(S x∩R).card=2))
    (pairs:((G.biUnion id ×ˢ E).filter fun p=>Disjoint p.1 p.2).card≤2)
    (tgt:(Z.filter fun x=>(S x∩E).card=2).card≤4)
    (star:(Z.filter fun x=>(S x∩E).card=4).card≤1)
    (lim:(Z.filter fun x=>E⊆S x).card≤1)
    (sixty:60≤∑ x∈Z,(S x \ G.biUnion id).card):False:=by
  let P:=G.biUnion fun D=>Z.filter fun y=>(S y∩D).card=2
  have paid (R) (hr:R∈G):=Demand.paid gc cap cov low flat (fam R hr) (priv R hr)
    (force R hr) zx (core R hr) (two R hr)
  have thin (R) (hr:R∈G) (x) (xz:x∈Z) :=
    (H1Cap.reuse cap low flat (fam R hr).2.1 (fam R hr).1 (fam R hr).2.2
      (core R hr xz) (cov x (zx xz))).2
  have twice:2*P.card≤((G.biUnion id).filter fun l=>l.card=7).card :=
    Demand.twice_paid (fun R hr Q hq d=>(sep R hr Q hq d).1)
      (fun R hr t ht=>((fam R hr).2.1 t ht).le cap) paid thin
  have cz (x) (hx:x∈Z):=cov x (zx hx)
  have lows:=repeat_two_lows gc cap ne el sz nu short pairs zx cz
  have sum:(Z.filter fun x=>(S x∩E).card=2).card +
      3*(Z.filter fun x=>(S x∩E).card=4).card≤5:=by
    by_cases h:(Z.filter fun x=>(S x∩E).card=4).Nonempty
    · obtain ⟨x,hx⟩:=h
      obtain ⟨xz,f⟩:=mem_filter.mp hx
      have:=repeat_four_limits_two cz ne el sz nu xz f
      omega
    · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
      omega
  have one (x) (hx:x∈Z) :
      (S x \ G.biUnion id).card≤4+(if x∈P then 1 else 0) +
        3*(if E⊆S x then 1 else 0) +
        (if (S x∩E).card=2 then 1 else 0) +
        (if (S x∩E).card=2∧(S x∩G.biUnion id).card≤1 then 1 else 0) +
        3*(if (S x∩E).card=4 then 1 else 0):=by
    have c:=cz x hx
    have k:=card_sdiff_add_card_inter (S x) (G.biUnion id)
    rw [c.1] at k
    by_cases small:(S x∩E).card≤1
    · rcases sparse x hx small with a | ⟨a,R,hr,b⟩
      · omega
      have xp:x∈P:=mem_biUnion.mpr ⟨R,hr,mem_filter.mpr ⟨hx,b⟩⟩
      rw [if_pos xp]
      omega
    by_cases mid:(S x∩E).card=2
    · have one':=(repeat_two_cost gc cap sz short (zx hx) c mid).1
      rw [if_pos mid]
      by_cases tiny:(S x∩G.biUnion id).card≤1
      · rw [if_pos (And.intro mid tiny)]
        omega
      omega
    by_cases four:(S x∩E).card=4
    · rw [if_pos four]
      omega
    by_cases all:E⊆S x
    · rw [if_pos all]
      omega
    have less:(S x∩E).card<5:=by
      by_contra! ge
      have eq:=eq_of_subset_of_card_le (show S x∩E⊆E from inter_subset_right) (ne.trans_le ge)
      exact all (eq ▸ (show S x∩E⊆S x from inter_subset_left))
    have three:(S x∩E).card=3:=by omega
    have b:=repeat_bound c ne el sz
    dsimp only at b
    rw [three,nu] at b
    norm_num at b
  have h:=sum_le_sum one
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,sum_const,
    smul_eq_mul,mul_one,zs] at h
  have lt:(Z∩P).card≤ P.card:=card_le_card inter_subset_right
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z t:Finset Point} {E B D:Finset (Finset Point)} {x y:Point}
    {S:Point→Finset (Finset Point)}

theorem star_missing (ne:E.card=5) (four:(B∩E).card=4) :
    (E \ B).card=1:=by
  have c:=card_sdiff_add_card_inter E B
  rw [ne,inter_comm,four] at c
  omega

theorem star_same (ne:E.card=5) (nu:(E.biUnion id).card=28)
    (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (bx:IsCover A x B) (dy:IsCover A y D)
    (four:(B∩E).card=4) (four':(D∩E).card=4)
    (te:t∈E \ B):t∈E \ D:=by
  have h:=(tight_cover bx ne el sz nu (Or.inr four)).2.1 t te
  have dj:=(tight_cover dy ne el sz nu (Or.inr four')).2.2.2
  obtain ⟨u,eu⟩:=card_eq_one.mp (star_missing ne four')
  have ue:u∈E \ D:=by rw [eu]; simp
  rw [four] at h
  obtain ⟨et,nt⟩:=mem_sdiff.mp te
  refine mem_sdiff.mpr ⟨et,?_⟩
  intro td
  have subt:t∩((B∩E).biUnion id∪{x})⊆(t∩u)∪{x}:=by
    intro p hp
    obtain ⟨pt,ps⟩:=mem_inter.mp hp
    rcases mem_union.mp ps with h1|h2
    · obtain ⟨l,hl,pl⟩:=mem_biUnion.mp h1
      obtain ⟨lb,le'⟩:=mem_inter.mp hl
      have ld:l∉D:=fun hd=>disjoint_left.mp
        (dj t (mem_inter.mpr ⟨td,et⟩) l (mem_inter.mpr ⟨hd,le'⟩) (fun eq=>nt (eq.symm ▸ lb))) pt pl
      have eq:l=u:=mem_singleton.mp (eu ▸ (show l∈E \ D from mem_sdiff.mpr ⟨le',ld⟩))
      exact mem_union_left _ (mem_inter.mpr ⟨pt,eq ▸ (show p∈l from pl)⟩)
    exact mem_union_right _ h2
  have small:=(card_le_card subt).trans (card_union_le _ _)
  have tu:=(el t et).overlap (el u (mem_sdiff.mp ue).1)
    (fun eq=>(mem_sdiff.mp ue).2 (eq ▸ td))
  rw [card_singleton] at small
  omega

theorem star_targets (ne:E.card=5) (nu:(E.biUnion id).card=28)
    (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (cov:∀x∈Z,IsCover A x (S x))
    (xz:x∈Z) (four:(S x∩E).card=4) (te:t∈E \ S x) :
    (Z.filter fun y=>(S y∩E).card=4)⊆t∩Z:=by
  intro y hy
  obtain ⟨yz,f⟩:=mem_filter.mp hy
  have k:=star_same ne nu el sz (cov x xz) (cov y yz) four f te
  obtain ⟨l,le,yl⟩:=mem_biUnion.mp (tight_cover (cov y yz) ne el sz nu (Or.inr f)).1
  have ld:l∉S y:=by
    intro h
    have ymem:y∈(S y).biUnion id:=mem_biUnion.mpr ⟨l,h,yl⟩
    rw [(cov y yz).2.2] at ymem
    exact notMem_erase _ _ ymem
  have lt:=card_le_one.mp (star_missing ne f).le l (mem_sdiff.mpr ⟨le,ld⟩) t k
  exact mem_inter.mpr ⟨lt ▸ (show y∈l from yl),yz⟩

theorem star_two (ne:E.card=5) (nu:(E.biUnion id).card=28)
    (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (cov:∀x∈Z,IsCover A x (S x)) (core:∀t∈E,(t∩Z).card≤2) :
    (Z.filter fun x=>(S x∩E).card=4).card≤2:=by
  by_contra! high
  obtain ⟨x,hx⟩:=card_pos.mp (lt_trans (by decide:0<2) high)
  obtain ⟨xz,f⟩:=mem_filter.mp hx
  obtain ⟨t,te⟩:=card_pos.mp (show 0<(E \ S x).card by rw [star_missing ne f]; decide)
  exact (not_lt_of_ge ((card_le_card (star_targets ne nu el sz cov xz f te)).trans
    (core t (mem_sdiff.mp te).1))) high
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z t:Finset Point} {E B D C:Finset (Finset Point)} {x y:Point}
    {S:Point→Finset (Finset Point)}

theorem star_common (gc:IsGC 7 A)
    (bx:IsCover A x B) (dy:IsCover A y D) :
    34≤(∑ l∈B∩D,l.card)+(B \ D).card*(D \ B).card:=by
  let F:=fun l:Finset Point=>(D \ B).biUnion fun t=>l∩t
  have bound (l) (hl:l∈B \ D):(F l).card≤(D \ B).card:=by
    have le (t) (ht:t∈D \ B):(l∩t).card≤1 :=
      (bx.2.1 l (mem_sdiff.mp hl).1).overlap (dy.2.1 t (mem_sdiff.mp ht).1)
        (fun e=>(mem_sdiff.mp ht).2 (e ▸ (mem_sdiff.mp hl).1))
    exact (card_biUnion_le_card_mul _ _ 1 le).trans (by rw [mul_one])
  have sub:A \ {x,y}⊆(B∩D).biUnion id∪(B \ D).biUnion F:=by
    intro p hp
    obtain ⟨pa,h⟩:=mem_sdiff.mp hp
    simp only [mem_insert,mem_singleton,not_or] at h
    have pb:p∈B.biUnion id:=by rw [bx.2.2]; exact mem_erase.mpr ⟨h.1,pa⟩
    have pd:p∈D.biUnion id:=by rw [dy.2.2]; exact mem_erase.mpr ⟨h.2,pa⟩
    obtain ⟨l,lb,pl⟩:=mem_biUnion.mp pb
    obtain ⟨t,td,pt⟩:=mem_biUnion.mp pd
    by_cases ld:l∈D
    · exact mem_union_left _ (mem_biUnion.mpr ⟨l,mem_inter.mpr ⟨lb,ld⟩,pl⟩)
    by_cases tb:t∈B
    · exact mem_union_left _ (mem_biUnion.mpr ⟨t,mem_inter.mpr ⟨tb,td⟩,pt⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨lb,ld⟩,mem_biUnion.mpr
      ⟨t,mem_sdiff.mpr ⟨td,tb⟩,mem_inter.mpr ⟨pl,pt⟩⟩⟩)
  have small:(A∩{x,y}).card≤2:=(card_le_card inter_subset_right).trans
    ((card_insert_le _ _).trans (by rw [card_singleton]))
  have k:=card_sdiff_add_card_inter A {x,y}
  rw [gc.1] at k
  exact (show 34≤(A \ {x,y}).card by omega).trans ((card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le (card_biUnion_le_card_mul _ _ _ bound))))

theorem star_paid (gc:IsGC 7 A)
    (ne:E.card=5) (nu:(E.biUnion id).card=28)
    (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (short:∀l,IsLine A l→l∉C→l∉E→l.card≤4)
    (bx:IsCover A x B) (dy:IsCover A y D) (xy:x≠y)
    (four:(B∩E).card=4) (four':(D∩E).card=4) :
    1≤(B∩C).card:=by
  by_contra! zero
  have xm:=(tight_cover bx ne el sz nu (Or.inr four)).1
  obtain ⟨t,ht,xt⟩:=mem_biUnion.mp xm
  have xa:=(el t ht).sub xt
  have low:B∩E⊆B∩D:=by
    intro l hl
    obtain ⟨lb,le'⟩:=mem_inter.mp hl
    refine mem_inter.mpr ⟨lb,?_⟩
    by_contra ld
    exact (mem_sdiff.mp (star_same ne nu el sz dy bx four' four
      (mem_sdiff.mpr ⟨le',ld⟩))).2 lb
  have lo:=card_le_card low
  rw [four] at lo
  have hi:(B∩D).card<7:=by
    by_contra! h
    have eq:=eq_of_subset_of_card_le (show B∩D⊆D from inter_subset_right)
      (by rw [dy.1]; exact h)
    have sub:D⊆B:=inter_eq_right.mp eq
    have xd:x∈D.biUnion id:=by rw [dy.2.2]; exact mem_erase.mpr ⟨xy,xa⟩
    obtain ⟨l,ld,xl⟩:=mem_biUnion.mp xd
    have xb:x∈B.biUnion id:=mem_biUnion.mpr ⟨l,sub ld,xl⟩
    rw [bx.2.2] at xb
    exact notMem_erase _ _ xb
  have le (l) (hl:l∈B∩D):l.card≤4+2*(if l∈E then 1 else 0):=by
    obtain ⟨lb,_⟩:=mem_inter.mp hl
    by_cases le:l∈E
    · simp [le,sz l le]
    have lc:l∉C:=fun h=>(not_lt_of_ge (card_pos.mpr
      ⟨l,mem_inter.mpr ⟨lb,h⟩⟩:1≤(B∩C).card)) zero
    simpa [le] using short l (bx.2.1 l lb) lc le
  have sum:=sum_le_sum le
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,
    mul_one] at sum
  have ic:((B∩D)∩E).card≤4 :=
    (card_le_card (inter_subset_inter inter_subset_left Subset.rfl)).trans four.le
  have total:=star_common gc bx dy
  have i:=card_sdiff_add_card_inter B D
  have j:=card_sdiff_add_card_inter D B
  rw [bx.1] at i
  rw [dy.1,inter_comm] at j
  have u:(B \ D).card=7 - (B∩D).card:=by omega
  have v:(D \ B).card=7 - (B∩D).card:=by omega
  rw [u,v] at total
  generalize (B∩D).card=k at lo hi sum total
  interval_cases k <;> norm_num at total <;> omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}

theorem sparse_inter_bound (t:Finset Point) (B:Finset (Finset Point)) :
    (t∩B.biUnion id).card≤∑ l∈B,(l∩t).card:=by
  refine le_trans (card_le_card ?_) (card_biUnion_le (s:=B) (t:=fun l=>l∩t))
  intro p hp
  obtain ⟨pt,pb⟩:=mem_inter.mp hp
  obtain ⟨l,hl,pl⟩:=mem_biUnion.mp pb
  exact mem_biUnion.mpr ⟨l,hl,mem_inter.mpr ⟨pl,pt⟩⟩

theorem sparse_inter_erase (ht:IsLine A t)
    (lines:∀l∈B,IsLine A l) (out:t∉B) (ab:a∈B) (dis:Disjoint t a) :
    (t∩B.biUnion id).card<B.card:=by
  have h:=sparse_inter_bound t B
  rw [← sum_erase_add _ _ ab,disjoint_iff_inter_eq_empty.mp dis.symm,card_empty,add_zero] at h
  have one (l) (hl:l∈B.erase a):(l∩t).card≤1 :=
    (lines l (mem_of_mem_erase hl)).overlap ht (fun e=>out (e ▸ mem_of_mem_erase hl))
  have s:=h.trans (sum_le_sum one)
  rw [sum_const,smul_eq_mul,mul_one] at s
  exact lt_of_le_of_lt s (card_erase_lt_of_mem ab)

theorem sparse_one_core (g:G.card=4)
    (fam:∀R∈G,DenseFamily A R)
    (sep:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core:∀R∈G,Z⊆R.biUnion id)
    (ht:IsLine A t) (sz:t.card=6) (out:t∉G.biUnion id)
    (rg:R∈G) (ar:a∈R) (dis:Disjoint t a):(t∩Z).card≤1:=by
  let W:=fun Q:Finset (Finset Point)=>t \ Q.biUnion id
  have off (Q) (hq:Q∈G):t∉Q:=fun m=>out (mem_biUnion.mpr ⟨Q,hq,m⟩)
  have one (Q) (hq:Q∈G):1≤(W Q).card:=by
    have hit (l) (hl:l∈Q):(l∩t).card≤1 :=
      ((fam Q hq).2.1 l hl).overlap ht (fun e=>off Q hq (e ▸ hl))
    have bound:=(sparse_inter_bound t Q).trans (sum_le_sum hit)
    rw [sum_const,smul_eq_mul,(fam Q hq).1] at bound
    have n:=card_sdiff_add_card_inter t (Q.biUnion id)
    unfold W
    omega
  have more:1<(W R).card:=by
    have d:=sparse_inter_erase ht (fam R rg).2.1 (off R rg) ar dis
    rw [(fam R rg).1] at d
    have n:=card_sdiff_add_card_inter t (R.biUnion id)
    unfold W
    omega
  have pd:(G:Set (Finset (Finset Point))).PairwiseDisjoint W:=by
    intro D hd Q hq ne
    exact (sep D hd Q hq ne).2.mono (sdiff_subset_sdiff ht.sub Subset.rfl)
      (sdiff_subset_sdiff ht.sub Subset.rfl)
  have low:=sum_lt_sum one ⟨R,rg,more⟩
  rw [sum_const,smul_eq_mul,g,← card_biUnion pd] at low
  have sub:G.biUnion W⊆t \ Z:=by
    intro y hy
    obtain ⟨Q,hq,yq⟩:=mem_biUnion.mp hy
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp yq).1,fun yz=>(mem_sdiff.mp yq).2 (core Q hq yz)⟩
  have k:=card_le_card sub
  have n:=card_sdiff_add_card_inter t Z
  omega

theorem sparse_sizes (gc:IsGC 7 A) (cap:Capped A 7)
    (sz:∀l∈E,l.card=6)
    (short:∀l,IsLine A l→l∉C→l∉E→l.card≤4)
    (xa:x∈A) (cov:IsCover A x B)
    (small:(B∩E).card≤1) (two:(B∩C).card=2)
    (ab:a∈B) (bb:b∈B) (ne:a≠b) (meet:(a∩b).Nonempty) :
    ∀l∈B,l.card=4+3*(if l∈C then 1 else 0)+2*(if l∈E \ C then 1 else 0):=by
  have sub:B.biUnion id⊆a∪B.biUnion (fun l=>l \ a):=by
    intro y hy
    obtain ⟨l,hl,yl⟩:=mem_biUnion.mp hy
    by_cases ya:y∈a
    · exact mem_union_left _ ya
    · exact mem_union_right _ (mem_biUnion.mpr ⟨l,hl,mem_sdiff.mpr ⟨yl,ya⟩⟩)
  have size:=(card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  rw [cov.2.2,card_erase_of_mem xa,gc.1] at size
  have loss (l) (_:l∈B) :
      (l \ a).card+(if l=a then a.card else 0)+(if l=b then 1 else 0)≤ l.card:=by
    have eq:=card_sdiff_add_card_inter l a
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
  have agg:=sum_le_sum loss
  simp only [sum_add_distrib,sum_ite_eq',if_pos ab,if_pos bb] at agg
  have each (l) (hl:l∈B) :
      l.card≤4+3*(if l∈C then 1 else 0)+2*(if l∈E \ C then 1 else 0):=by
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
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,
    mul_one,cov.1,two] at s
  have uv:(B∩(E \ C)).card≤1 :=
    (card_le_card (inter_subset_inter Subset.rfl sdiff_subset)).trans small
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}

theorem repeat_star_both {S:Point→Finset (Finset Point)} (gc:IsGC 7 A) (cap:Capped A 7)
    (g:G.card=4) (fam:∀R∈G,DenseFamily A R)
    (sep:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core:∀R∈G,Z⊆R.biUnion id)
    (ne:E.card=5) (nu:(E.biUnion id).card=28)
    (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (short:∀l,IsLine A l→l∉G.biUnion id→l∉E→l.card≤4)
    (out:∀t∈E,t∉G.biUnion id)
    (zx:Z⊆A) (cov:∀y∈Z,IsCover A y (S y))
    (high:1<(Z.filter fun x=>(S x∩E).card=4).card) :
    (Z.filter fun x=>(S x∩E).card=2).card≤2 ∧
    (∀y∈Z,(S y∩E).card=2→2≤(S y∩G.biUnion id).card) ∧
    (∀y∈Z,(S y∩E).card=4→1≤(S y∩G.biUnion id).card):=by
  let J:=Z.filter fun x=>(S x∩E).card=4
  obtain ⟨x,hx⟩:=card_pos.mp (show 0<J.card from lt_trans (by decide:0<1) high)
  obtain ⟨xz,f⟩:=mem_filter.mp hx
  refine ⟨repeat_four_limits_two cov ne el sz nu xz f,?_,?_⟩
  · intro y yz two
    by_contra! small
    obtain ⟨pos,dis⟩:=repeat_two_cost gc cap sz short (zx yz) (cov y yz) two
    obtain ⟨a,ha⟩:=card_pos.mp pos
    obtain ⟨R,rg,ar⟩:=mem_biUnion.mp (mem_inter.mp ha).2
    have k:¬ S y∩E⊆S x:=by
      intro h
      have xu:=(repeat_grid (cov x xz) ne el sz nu (Or.inr f)).1
      have eq:=repeat_grid_unique (cov y yz) ne el sz nu two xu (cov x xz) h
      subst y
      omega
    apply k
    intro t ht
    by_contra tb
    have te:=(mem_inter.mp ht).2
    have dj:=dis (by omega) a ha t ht
    have le:=sparse_one_core g fam sep core (el t te) (sz t te) (out t te) rg ar dj.symm
    have sub:=star_targets ne nu el sz cov xz f (mem_sdiff.mpr ⟨te,tb⟩)
    exact (not_lt_of_ge ((card_le_card sub).trans le)) high
  intro y yz four
  have occ:y∈J:=mem_filter.mpr ⟨yz,four⟩
  have positive:0<(J.erase y).card:=by
    rw [card_erase_of_mem occ]
    change 1<J.card at high
    omega
  obtain ⟨z,hz⟩:=card_pos.mp positive
  obtain ⟨zy,zj⟩:=mem_erase.mp hz
  obtain ⟨zz,zf⟩:=mem_filter.mp zj
  exact star_paid gc ne nu el sz short (cov y yz) (cov z zz) zy.symm four zf

theorem repeat_exhaustion_strong {S:Point→Finset (Finset Point)} (gc:IsGC 7 A) (cap:Capped A 7)
    (fam:∀R∈G,DenseFamily A R)
    (sep:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core:∀R∈G,Z⊆R.biUnion id)
    (priv:∀R∈G,∀t∈R,5≤(t \ (R.erase t).biUnion id).card)
    (force:∀R∈G,∀y∈A \ R.biUnion id,R⊆S y)
    (zx:Z⊆A) (zs:Z.card=12)
    (two:∀R∈G,(R.filter fun l=>l.card=7).card≤2)
    (few:((G.biUnion id).filter fun l=>l.card=7).card≤5)
    (cov:∀x∈A,IsCover A x (S x))
    (low:∀D:Finset (Finset Point),(∀t∈D,IsLine A t)→D.card≤4 →
      (D.biUnion id).card≤25)
    (flat:∀a b c,IsLine A a→IsLine A b→IsLine A c →
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    (ne:E.card=5) (nu:(E.biUnion id).card=28)
    (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (short:∀l,IsLine A l→l∉G.biUnion id→l∉E→l.card≤4)
    (sparse:∀x∈Z,(S x∩E).card≤1 →
      3≤(S x∩G.biUnion id).card ∨
      (2≤(S x∩G.biUnion id).card∧∃R∈G,(S x∩R).card=2))
    (pairs:((G.biUnion id ×ˢ E).filter fun p=>Disjoint p.1 p.2).card≤2)
    (tgt:(Z.filter fun x=>(S x∩E).card=2).card≤4)
    (g:G.card=4) (out:∀t∈E,t∉G.biUnion id)
    (corecap:∀t∈E,(t∩Z).card≤2)
    (lim:(Z.filter fun x=>E⊆S x).card≤1)
    (sixty:60≤∑ x∈Z,(S x \ G.biUnion id).card):False:=by
  let P:=G.biUnion fun D=>Z.filter fun y=>(S y∩D).card=2
  have paid (R) (hr:R∈G):=Demand.paid gc cap cov low flat (fam R hr) (priv R hr)
    (force R hr) zx (core R hr) (two R hr)
  have thin (R) (hr:R∈G) (x) (xz:x∈Z) :=
    (H1Cap.reuse cap low flat (fam R hr).2.1 (fam R hr).1 (fam R hr).2.2
      (core R hr xz) (cov x (zx xz))).2
  have twice:2*P.card≤((G.biUnion id).filter fun l=>l.card=7).card :=
    Demand.twice_paid (fun R hr Q hq d=>(sep R hr Q hq d).1)
      (fun R hr t ht=>((fam R hr).2.1 t ht).le cap) paid thin
  have cz (x) (hx:x∈Z):=cov x (zx hx)
  by_cases star:(Z.filter fun x=>(S x∩E).card=4).card≤1
  · exact repeat_exhaustion gc cap fam sep core priv force zx zs two few cov low flat ne nu el sz
      short sparse pairs tgt star lim sixty
  have s:=star_two ne nu el sz cz corecap
  obtain ⟨max2,lo2,lo4⟩:=repeat_star_both gc cap g fam sep core ne nu el sz short out zx cz
    (lt_of_not_ge star)
  have one (x) (hx:x∈Z) :
      (S x \ G.biUnion id).card≤4+(if x∈P then 1 else 0) +
        3*(if E⊆S x then 1 else 0) +
        (if (S x∩E).card=2 then 1 else 0) +
        2*(if (S x∩E).card=4 then 1 else 0):=by
    have c:=cz x hx
    have k:=card_sdiff_add_card_inter (S x) (G.biUnion id)
    rw [c.1] at k
    by_cases small:(S x∩E).card≤1
    · rcases sparse x hx small with a | ⟨a,R,hr,b⟩
      · omega
      have xp:x∈P:=mem_biUnion.mpr ⟨R,hr,mem_filter.mpr ⟨hx,b⟩⟩
      rw [if_pos xp]
      omega
    by_cases mid:(S x∩E).card=2
    · have:=lo2 x hx mid
      rw [if_pos mid]
      omega
    by_cases four:(S x∩E).card=4
    · have:=lo4 x hx four
      rw [if_pos four]
      omega
    by_cases all:E⊆S x
    · rw [if_pos all]
      omega
    have less:(S x∩E).card<5:=by
      by_contra! ge
      have eq:=eq_of_subset_of_card_le (show S x∩E⊆E from inter_subset_right) (ne.trans_le ge)
      exact all (eq ▸ (show S x∩E⊆S x from inter_subset_left))
    have three:(S x∩E).card=3:=by omega
    have b:=repeat_bound c ne el sz
    dsimp only at b
    rw [three,nu] at b
    norm_num at b
  have h:=sum_le_sum one
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,sum_const,
    smul_eq_mul,mul_one,zs] at h
  have lt:(Z∩P).card≤ P.card:=card_le_card inter_subset_right
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}

theorem sparse_seven (g:G.card=4) (fam:∀R∈G,DenseFamily A R)
    (sep:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (lim:∀l,IsLine A l→(l∩Z).card +
      (G.filter fun R=>l∉R).card*(l.card-5)≤ l.card)
    (ac:a∈G.biUnion id) (n:a.card=7):(a∩Z).card≤1:=by
  have small:(G.filter fun R=>a∈R).card≤1:=by
    refine card_le_one.mpr fun R hr Q hq=>?_
    by_contra ne
    obtain ⟨rg,ar⟩:=mem_filter.mp hr
    obtain ⟨qg,aq⟩:=mem_filter.mp hq
    exact disjoint_left.mp (sep R rg Q qg ne).1 ar aq
  have count:(G.filter fun R=>a∈R).card+(G.filter fun R=>a∉R).card=4 :=
    (card_filter_add_card_filter_not ..).trans g
  obtain ⟨R,rg,ar⟩:=mem_biUnion.mp ac
  have cost:=lim a ((fam R rg).2.1 a ar)
  rw [n] at cost
  omega

theorem sparse_cover_lower {W:Finset Point} (cov:IsCover A x B) (sub:W⊆A) :
    W.card≤(∑ l∈B,(l∩W).card)+1:=by
  have b:=sparse_inter_bound W B
  have ss:W.erase x⊆W∩B.biUnion id:=by
    rw [cov.2.2]
    exact fun y hy=>mem_inter.mpr ⟨mem_of_mem_erase hy,mem_erase.mpr
      ⟨(mem_erase.mp hy).1,sub (mem_of_mem_erase hy)⟩⟩
  have k:=(card_le_card ss).trans b
  by_cases m:x∈W
  · rw [card_erase_of_mem m] at k
    omega
  · rw [erase_eq_of_notMem m] at k
    omega

theorem sparse_exclusion (gc:IsGC 7 A) (cap:Capped A 7)
    (g:G.card=4) (fam:∀R∈G,DenseFamily A R)
    (sep:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core:∀R∈G,Z⊆R.biUnion id)
    (za:Z⊆A) (zs:Z.card=12)
    (lim:∀l,IsLine A l→(l∩Z).card +
      (G.filter fun R=>l∉R).card*(l.card-5)≤ l.card)
    (ne:E.card=5) (nu:(E.biUnion id).card=28)
    (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (short:∀l,IsLine A l→l∉G.biUnion id→l∉E→l.card≤4)
    (four:∀l,IsLine A l→l.card=4→(l∩Z).card+(∑ t∈E,(t∩l).card)≤5)
    (xa:x∈A) (cov:IsCover A x B)
    (small:(B∩E).card≤1) (two:(B∩G.biUnion id).card=2)
    (ha:a∈B∩G.biUnion id) (hb:b∈B∩G.biUnion id)
    (ab:a≠b) (meet:(a∩b).Nonempty) :
    False:=by
  obtain ⟨_,t,ht,lack⟩:=repeat_small gc cap sz short xa cov small two.le
  obtain ⟨tb,tc⟩:=mem_inter.mp ht
  obtain ⟨te,out⟩:=mem_sdiff.mp tc
  have eq:B∩G.biUnion id={a,b}:=by
    refine (eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb)) ?_).symm
    rw [two,card_pair ab]
  have miss (l) (hl:l∈B∩G.biUnion id):Disjoint t l:=by
    have d:=not_or.mp (lack a ha b hb ab meet)
    rw [eq] at hl
    rcases mem_insert.mp hl with rfl|hl
    · exact disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp d.1)
    rw [mem_singleton] at hl
    subst l
    exact disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp d.2)
  have sizes:=sparse_sizes gc cap sz short xa cov small two
    (mem_inter.mp ha).1 (mem_inter.mp hb).1 ab meet
  obtain ⟨R,rg,ar⟩:=mem_biUnion.mp (mem_inter.mp ha).2
  have tc1:=sparse_one_core g fam sep core (el t te) (sz t te) out rg ar (miss a ha)
  let U:=E.biUnion id
  have each (l) (lb:l∈B) :
      (l∩Z).card+(l∩U).card≤5+(if l=t then 2 else 0):=by
    have il:=cov.2.1 l lb
    have len:=sizes l lb
    by_cases le:l∈E
    · have lt:=card_le_one.mp small l (mem_inter.mpr ⟨lb,le⟩) t (mem_inter.mpr ⟨tb,te⟩)
      subst l
      have u:(t∩U).card≤ t.card:=card_le_card inter_subset_left
      rw [if_pos rfl]
      have:=sz t te
      omega
    rw [if_neg (show l≠t from fun e=>le (e.symm ▸ te))]
    have off:l∉E \ G.biUnion id:=fun h=>le (mem_sdiff.mp h).1
    rw [if_neg off] at len
    by_cases lc:l∈G.biUnion id
    · rw [if_pos lc] at len
      have z:=sparse_seven g fam sep lim lc len
      have u:=sparse_inter_erase il el le te (miss l (mem_inter.mpr ⟨lb,lc⟩)).symm
      change (l∩U).card<E.card at u
      omega
    rw [if_neg lc] at len
    have f:=four l il len
    exact (Nat.add_le_add_left (sparse_inter_bound l E) _).trans f
  have upper:=sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,cov.1,sum_ite_eq',if_pos tb] at upper
  have z:=sparse_cover_lower cov za
  have u:=sparse_cover_lower cov (W:=U) (biUnion_subset.mpr fun l hl=>(el l hl).sub)
  change U.card=28 at nu
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}

theorem sparse_cases (gc:IsGC 7 A) (cap:Capped A 7)
    (g:G.card=4) (fam:∀R∈G,DenseFamily A R)
    (sep:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core:∀R∈G,Z⊆R.biUnion id)
    (za:Z⊆A) (zs:Z.card=12)
    (lim:∀l,IsLine A l→(l∩Z).card +
      (G.filter fun R=>l∉R).card*(l.card-5)≤ l.card)
    (ne:E.card=5) (nu:(E.biUnion id).card=28)
    (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (short:∀l,IsLine A l→l∉G.biUnion id→l∉E→l.card≤4)
    (four:∀l,IsLine A l→l.card=4→(l∩Z).card+(∑ t∈E,(t∩l).card)≤5)
    (xa:x∈A) (xz:x∈Z) (cov:IsCover A x B) (small:(B∩E).card≤1) :
    3≤(B∩G.biUnion id).card ∨
      (2≤(B∩G.biUnion id).card∧∃R∈G,(B∩R).card=2):=by
  by_cases large:3≤(B∩G.biUnion id).card
  · exact Or.inl large
  obtain ⟨two,_⟩:=repeat_small gc cap sz short xa cov small (by omega)
  right
  refine ⟨two.ge,?_⟩
  obtain ⟨a,b,ab,eq⟩:=card_eq_two.mp two
  have ha:a∈B∩G.biUnion id:=by rw [eq]; simp
  have hb:b∈B∩G.biUnion id:=by rw [eq]; simp
  obtain ⟨R,rg,ar⟩:=mem_biUnion.mp (mem_inter.mp ha).2
  obtain ⟨Q,qg,bq⟩:=mem_biUnion.mp (mem_inter.mp hb).2
  by_cases same:R=Q
  · subst Q
    have sub:B∩R⊆B∩G.biUnion id:=by
      intro z hz
      obtain ⟨zb,zr⟩:=mem_inter.mp hz
      exact mem_inter.mpr ⟨zb,mem_biUnion.mpr ⟨R,rg,zr⟩⟩
    have sup:B∩G.biUnion id⊆B∩R:=by
      rw [eq]
      exact insert_subset (mem_inter.mpr ⟨(mem_inter.mp ha).1,ar⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hb).1,bq⟩))
    exact ⟨R,rg,by rw [Subset.antisymm sub sup,two]⟩
  obtain ⟨dis,off⟩:=sep R rg Q qg same
  have full:=poly_full_row gc (fam R rg) (fam Q qg) dis off ar (core R rg xz) (core Q qg xz)
    cov (mem_inter.mp ha).1
  have meet:(a∩b).Nonempty :=
    card_pos.mp (by rw [poly_row_meets (fam R rg) (fam Q qg) dis ar full.1 bq]; decide)
  exact (sparse_exclusion gc cap g fam sep core za zs lim ne nu el sz short four xa cov
    small two ha hb ab meet).elim
end OMA.S_g_gasca_maeztu_7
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

theorem missed_lower {l:Finset Point} (hl:IsLine A l)
    (lines:∀t∈R,IsLine A t) (outside:l∉R) :
    l.card≤(l∩(A \ R.biUnion id)).card+R.card:=by
  have bound:=row_bound hl lines outside
  rw [← inter_sdiff_assoc,inter_eq_left.mpr hl.sub]
  have eq:=card_sdiff_add_card_inter l (R.biUnion id)
  omega

theorem misses_six (gc:IsGC 7 A) (lines:∀t∈R,IsLine A t)
    (nr:(R.biUnion id).card=30):(A \ R.biUnion id).card=6:=by
  have sub:R.biUnion id⊆A:=biUnion_subset.mpr fun t ht=>(lines t ht).sub
  rw [card_sdiff_of_subset sub,nr,gc.1]

theorem trans_count {Y:Finset Point} {k:ℕ} (sub:Y⊆E.biUnion id)
    (lim:∀t∈E,(t∩Y).card≤ k) :
    Y.card≤ E.card*k:=by
  have hit:Y⊆E.biUnion (fun t=>t∩Y):=by
    intro p hp
    obtain ⟨t,te,pt⟩:=mem_biUnion.mp (sub hp)
    exact mem_biUnion.mpr ⟨t,te,mem_inter.mpr ⟨pt,hp⟩⟩
  simpa [smul_eq_mul] using ((card_le_card hit).trans card_biUnion_le).trans (sum_le_sum lim)

theorem cross_miss (gc:IsGC 7 A) (cap:Capped A 7)
    (r:(∀t∈R,IsLine A t)∧R.card=5∧(R.biUnion id).card=30)
    (q:(∀t∈Q,IsLine A t)∧Q.card=5∧(Q.biUnion id).card=30)
    (dis:Disjoint R Q) (apart:Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (ne:E.card=5) (el:∀t∈E,IsLine A t) (sz:∀t∈E,t.card=6)
    (out:∀t∈E,t∉R∧t∉Q) (kr:K∈R)
    (big:33≤(E.biUnion id∪K).card) :
    1≤(E.biUnion id∩K∩(A \ Q.biUnion id)).card:=by
  let U:=E.biUnion id
  let Y:=(U \ K)∩R.biUnion id
  let M:=A \ Q.biUnion id
  have ua:U⊆A:=biUnion_subset.mpr fun t ht=>(el t ht).sub
  have yu:Y⊆U:=inter_subset_left.trans sdiff_subset
  have yk:Disjoint Y K:=disjoint_left.mpr fun _ h=>(mem_sdiff.mp (mem_inter.mp h).1).2
  have budget (t) (te:t∈E):(t∩Y).card≤4:=by
    have h:t∩Y⊆t∩(R.erase K).biUnion id:=by
      intro p hp
      obtain ⟨pt,py⟩:=mem_inter.mp hp
      obtain ⟨a,ar,pa⟩:=mem_biUnion.mp (mem_inter.mp py).2
      have ak:a≠K:=by
        intro eq
        exact disjoint_left.mp yk py (eq ▸ pa)
      exact mem_inter.mpr ⟨pt,mem_biUnion.mpr ⟨a,mem_erase.mpr ⟨ak,ar⟩,pa⟩⟩
    have b:=row_bound (el t te) (R:=R.erase K)
      (fun a ha=>r.1 a (mem_of_mem_erase ha)) (fun e=>(out t te).1 (mem_of_mem_erase e))
    rw [card_erase_of_mem kr,r.2.1] at b
    exact (card_le_card h).trans b
  have sizes:K.card=7∧Y.card=20:=by
    have yl:=trans_count yu budget
    rw [ne] at yl
    have kl:=(r.1 K kr).le cap
    have mx:=misses_six gc r.1 r.2.2
    have lim:=card_le_card (show (U \ K) \ R.biUnion id⊆A \ R.biUnion id from
      sdiff_subset_sdiff (sdiff_subset.trans ua) Subset.rfl)
    have v:=card_sdiff_add_card_inter (U \ K) (R.biUnion id)
    have w:=card_sdiff_add_card_inter U K
    have z:=card_union_add_card_inter U K
    change 33≤(U∪K).card at big
    unfold Y at yl ⊢
    omega
  by_contra! no
  have small:(Y \ M).card≤15:=by
    have lim (t) (te:t∈E):(t∩(Y \ M)).card≤3:=by
      have eq:t∩(Y \ M)=(t∩Y) \ M:=by ext p; simp [and_assoc]
      have lo:=missed_lower (el t te) q.1 (out t te).2
      rw [sz t te,q.2.1] at lo
      obtain ⟨p,hp⟩:=card_pos.mp (show 0<(t∩M).card by unfold M; omega)
      obtain ⟨pt,pm⟩:=mem_inter.mp hp
      have pu:p∈U:=mem_biUnion.mpr ⟨t,te,pt⟩
      have pk:p∉K:=by
        intro h
        have pos:=card_pos.mpr (show (E.biUnion id∩K∩(A \ Q.biUnion id)).Nonempty from
          ⟨p,mem_inter.mpr ⟨mem_inter.mpr ⟨pu,h⟩,pm⟩⟩)
        omega
      have pr:p∈R.biUnion id:=by
        by_contra nr
        exact disjoint_left.mp apart (mem_sdiff.mpr ⟨ua pu,nr⟩) pm
      have py:p∈Y:=mem_inter.mpr ⟨mem_sdiff.mpr ⟨pu,pk⟩,pr⟩
      have pos:=card_pos.mpr (show (t∩Y∩M).Nonempty from
        ⟨p,mem_inter.mpr ⟨mem_inter.mpr ⟨pt,py⟩,pm⟩⟩)
      have v:=card_sdiff_add_card_inter (t∩Y) M
      have b:=budget t te
      rw [eq]
      omega
    have s:=trans_count (sdiff_subset.trans yu) lim
    rw [ne] at s
    exact s
  have large:(Y∩M).card≤4:=by
    have k:=missed_lower (r.1 K kr) q.1 (disjoint_left.mp dis kr)
    rw [sizes.1,q.2.1] at k
    have u:(Y∩M)∪(K∩M)⊆M:=union_subset inter_subset_right inter_subset_right
    have lim:=card_le_card u
    rw [card_union_of_disjoint (yk.mono inter_subset_left inter_subset_left)] at lim
    have m:M.card=6:=misses_six gc q.1 q.2.2
    change 7≤(K∩M).card+5 at k
    omega
  have v:=card_sdiff_add_card_inter Y M
  omega
end Residual

theorem residual_carrier_gap (gc:IsGC 7 A) (cap:Capped A 7) (g:G.card=4)
    (fam:∀R∈G,(∀l∈R,IsLine A l)∧R.card=5∧(R.biUnion id).card=30)
    (sep:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (ne:E.card=5) (nu:(E.biUnion id).card≤28) (el:∀l∈E,IsLine A l)
    (sz:∀l∈E,l.card=6) (out:∀t∈E,t∉G.biUnion id)
    (kg:K∈G.biUnion id):(E.biUnion id∪K).card≤32:=by
  by_contra! big
  obtain ⟨R,rg,kr⟩:=mem_biUnion.mp kg
  let B:=E.biUnion id∩K
  have small:B.card≤2:=by
    have b:=card_union_add_card_inter (E.biUnion id) K
    have k:=((fam R rg).1 K kr).le cap
    unfold B
    omega
  let f:=fun Q:Finset (Finset Point)=>B∩(A \ Q.biUnion id)
  have lim (Q) (hq:Q∈G.erase R):1≤(f Q).card:=by
    obtain ⟨qr,qg⟩:=mem_erase.mp hq
    obtain ⟨d,a⟩:=sep R rg Q qg qr.symm
    apply Residual.cross_miss gc cap (fam R rg) (fam Q qg) d a ne el sz _ kr big
    intro t te
    exact ⟨fun tr=>out t te (mem_biUnion.mpr ⟨R,rg,tr⟩),
      fun tq=>out t te (mem_biUnion.mpr ⟨Q,qg,tq⟩)⟩
  have dj:(G.erase R:Set (Finset (Finset Point))).PairwiseDisjoint f:=by
    intro Q hq P hp dif
    exact (sep Q (mem_of_mem_erase hq) P (mem_of_mem_erase hp) dif).2.mono
      inter_subset_right inter_subset_right
  have s:(G.erase R).biUnion f⊆B:=biUnion_subset.mpr fun _ _=>inter_subset_left
  have upper:=(card_le_card s).trans small
  rw [card_biUnion dj] at upper
  have lower:=sum_le_sum lim
  rw [sum_const,smul_eq_mul,card_erase_of_mem rg,g] at lower
  omega

theorem residual_gap (gc:IsGC 7 A) (cap:Capped A 7) (g:G.card=4)
    (fam:∀R∈G,(∀l∈R,IsLine A l)∧R.card=5∧(R.biUnion id).card=30)
    (sep:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (ne:E.card=5) (nu:(E.biUnion id).card≤28) (el:∀l∈E,IsLine A l)
    (sz:∀l∈E,l.card=6) (out:∀t∈E,t∉G.biUnion id)
    (short:∀l,IsLine A l→l∉G.biUnion id→l∉E→l.card≤4)
    (ld:IsLine A K):(E.biUnion id∪K).card≤32:=by
  by_cases kg:K∈G.biUnion id
  · exact residual_carrier_gap gc cap g fam sep ne nu el sz out kg
  by_cases ke:K∈E
  · have s:K⊆E.biUnion id:=fun _ h=>mem_biUnion.mpr ⟨K,ke,h⟩
    rw [union_eq_left.mpr s]
    omega
  have lim:=short K ld kg ke
  have b:=card_union_le (E.biUnion id) K
  omega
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

theorem shared_five (gc:IsGC 7 A) {x y:Point} (xa:x∈A) (ya:y∈A)
    (xy:x≠y) (cx:IsCover A x R) (cy:IsCover A y Q)
    (ne:E.card=5) (xr:E⊆R) (yr:E⊆Q) (nu:(E.biUnion id).card≤29) :
    ∃K∈R∩Q,K∉E∧33≤(E.biUnion id∪K).card:=by
  let T:=R∩Q
  have low:=intersection_cost gc xa ya xy cx cy
  change 34≤(T.biUnion id).card+(7 - T.card)*(7 - T.card) at low
  have et:E⊆T:=fun _ h=>mem_inter.mpr ⟨xr h,yr h⟩
  have many:6≤ T.card:=by
    by_contra! h
    have e:=eq_of_subset_of_card_le et (show T.card≤ E.card by omega)
    rw [← e,ne] at low
    omega
  have few:T.card≤6:=by
    by_contra! b
    have eq:=eq_of_subset_of_card_le (show T⊆R from inter_subset_left)
      (show R.card≤ T.card by rw [cx.1]; omega)
    have yr':y∈R.biUnion id:=by rw [cx.2.2]; exact mem_erase.mpr ⟨xy.symm,ya⟩
    rw [← eq] at yr'
    obtain ⟨l,hl,yl⟩:=mem_biUnion.mp yr'
    have h:y∈Q.biUnion id:=mem_biUnion.mpr ⟨l,(mem_inter.mp hl).2,yl⟩
    rw [cy.2.2] at h
    exact notMem_erase _ _ h
  obtain ⟨K,kt,ke⟩:=exists_mem_notMem_of_card_lt_card (show E.card<T.card by omega)
  have eq:=eq_of_subset_of_card_le (insert_subset kt et)
    (show T.card≤(insert K E).card by rw [card_insert_of_notMem ke]; omega)
  refine ⟨K,kt,ke,?_⟩
  have big:33≤(T.biUnion id).card:=by
    rw [show T.card=6 by omega] at low
    omega
  rw [← eq,biUnion_insert,id_eq,union_comm] at big
  exact big
end Residual

theorem residual_one (gc:IsGC 7 A) (cap:Capped A 7) (g:G.card=4)
    (fam:∀R∈G,(∀l∈R,IsLine A l)∧R.card=5∧(R.biUnion id).card=30)
    (sep:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (ne:E.card=5) (nu:(E.biUnion id).card≤28) (el:∀l∈E,IsLine A l)
    (sz:∀l∈E,l.card=6) (out:∀t∈E,t∉G.biUnion id)
    (short:∀l,IsLine A l→l∉G.biUnion id→l∉E→l.card≤4)
    (sub:Z⊆A) (cov:∀x∈Z,IsCover A x (S x)) :
    (Z.filter fun x=>E⊆S x).card≤1:=by
  apply card_le_one.mpr
  intro x hx y hy
  by_contra xy
  obtain ⟨xz,xs⟩:=mem_filter.mp hx
  obtain ⟨yz,ys⟩:=mem_filter.mp hy
  obtain ⟨K,kh,_,big⟩:=Residual.shared_five gc (sub xz) (sub yz) xy
    (cov x xz) (cov y yz) ne xs ys (by omega)
  have b:=residual_gap gc cap g fam sep ne nu el sz out short
    ((cov x xz).2.1 K (mem_inter.mp kh).1)
  omega
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace XMGascaBudget
open Finset XMGascaArr XMGascaFaces OMA.S_g_gasca_maeztu_7.XM
open scoped Classical Matrix

theorem dual_154 {A:Finset Point} (h:OMA.S_g_gasca_maeztu_7.IsGC 7 A) {T:Finset (Finset Point)}
    (good:∀l∈T,IsLine A l∧4≤ l.card)
    (except:∃r,∀l∈T,l≠r→5≤ l.card) (many:23≤ T.card)
    (paid:T.card*T.card≤(∑ p∈A,weight (valency T p))+14+T.card)
    (sat:∀p∈A,3≤ valency T p) (seven:∀p∈A,valency T p≤8)
    (total:(∑ l∈T,l.card)=154):False:=by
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
  have cap:∀x:Vec,x≠0→(pencil (T.image v) x).card≤8:=by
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
      obtain ⟨r,hr⟩:=except
      let P:=T.filter fun l=>v l ⬝ᵥ x=0
      have low:5*(P.erase r).card≤∑ l∈P.erase r,l.card:=by
        rw [mul_comm,← smul_eq_mul,← sum_const]
        exact sum_le_sum fun l hl=>hr l (mem_filter.mp (mem_erase.mp hl).2).1 (mem_erase.mp hl).1
      have sub:∑ l∈P.erase r,l.card≤∑ l∈P,l.card:=sum_le_sum_of_subset (erase_subset ..)
      simp only [id_eq] at c
      rw [pen]
      change P.card≤8
      change ∑l∈P,l.card≤36 at c
      by_cases rp:r∈P
      · rw [card_erase_of_mem rp] at low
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
  obtain ⟨wle,wm⟩:=w
  rw [size] at wle wm
  obtain ⟨vc,ic⟩:=im (by omega)
  obtain ⟨face,quad⟩:=wm (by omega)
  rw [h.1] at vc
  rw [b,total] at ic
  omega

theorem add_four {A l:Finset Point} (h:OMA.S_g_gasca_maeztu_7.IsGC 7 A) {T:Finset (Finset Point)}
    (good:∀t∈T,IsLine A t∧5≤ t.card)
    (size:T.card=25) (total:(∑ t∈T,t.card)=150)
    (cost:584≤∑ x∈A,weight (valency T x))
    (lo:∀x∈A,3≤ valency T x) (hi:∀x∈A,valency T x≤7)
    (hl:IsLine A l) (sz:l.card=4) :
    (∑ x∈l,valency T x)≤17:=by
  have outside:l∉T:=fun h=>by have:=(good l h).2; omega
  have val (x):valency (insert l T) x=valency T x+if x∈l then 1 else 0:=by
    unfold valency
    rw [filter_insert]
    split
    · rw [card_insert_of_notMem (fun m=>outside (mem_filter.mp m).1)]
    · omega
  have each (x) (hx:x∈A):weight (valency (insert l T) x) =
      weight (valency T x)+if x∈l then 2*valency T x+4 else 0:=by
    rw [val]
    split
    · have a:=lo x hx
      have b:=hi x hx
      generalize valency T x=k at *
      interval_cases k <;> decide
    · rfl
  have eq:=sum_congr (s₁:=A) rfl each
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hl.sub,
    sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,sz] at eq
  by_contra! high
  apply dual_154 h (T:=insert l T)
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
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset XMGascaArr XMGascaFaces XMGascaBudget
open scoped Classical

theorem inc_paid_extra (c b:ℕ) (cap:c+b≤8) (lo:3≤ c)
    (Z U:Prop) [Decidable Z] [Decidable U] (z:Z→4≤ c) (u:b≠0→U) :
    12*(c+b)+2*(4+if Z then b else 0)+(if 7≤ c+b then 2 else 0) ≤
      34+weight (c+b)+2*c+2*(if U then 1 else 0):=by
  by_cases big:7≤ c+b
  · rw [if_pos big]
    generalize hx:c+b=d at cap big ⊢
    interval_cases d <;> norm_num [weight,penalty,indicator] <;> split_ifs <;> grind
  · rw [if_neg big]
    exact inc_paid c b cap lo Z U z u

theorem dual_local {A Z:Finset Point} (h:OMA.S_g_gasca_maeztu_7.IsGC 7 A)
    {C E:Finset (Finset Point)} (car:∀l∈C,IsLine A l∧5≤ l.card)
    (many:C.card=20) (cost:∑ l∈C,l.card=120)
    (six:∀l∈E,IsLine A l∧l.card=6∧l∉C)
    (size:E.card=5) (za:Z⊆A)
    (base:∀p∈A,3≤ valency C p) (core:∀p∈Z,4≤ valency C p)
    (close:(E.biUnion id).card≤20+(∑ l∈E,(l∩Z).card)) :
    (∀p∈A,valency (C∪E) p≤6) ∧
    (∀l,IsLine A l→l.card=4→(∑ x∈l,valency (C∪E) x)≤17):=by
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
    refine inc_paid_extra _ _ k (base p hp) _ _ (core p) ?_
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
  change U.card≤20+_ at close
  have base' (p) (hp:p∈A):3≤ valency (C∪E) p:=by
    rw [aux]
    exact (base p hp).trans (Nat.le_add_right ..)
  have total:(∑ t∈C∪E,t.card)=150:=by rw [sum_union dis,ec,cost]
  have high:(∑ p∈A,weight (valency (C∪E) p))<586:=by
    by_contra! no
    apply dual_quad h good (by omega) _ base' total
    rw [sz]
    omega
  have lim (p) (hp:p∈A):valency (C∪E) p≤6:=by
    have small:bad p≤∑ x∈A,bad x:=single_le_sum (f:=bad) (fun _ _=>Nat.zero_le _) hp
    have ub:bad p<2:=by omega
    unfold bad at ub
    split at ub <;> omega
  exact ⟨lim,fun l hl sl=>add_four h good sz total (by omega) base'
    (fun p hp=>(lim p hp).trans (by decide)) hl sl⟩
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset
open scoped Classical

theorem inc_four_bound {A:Finset Point} (gc:OMA.S_g_gasca_maeztu_7.IsGC 7 A)
    {G:Finset (Finset (Finset Point))} (g:G.card=4)
    (good:∀R∈G,(∀l∈R,IsLine A l)∧R.card=5∧(R.biUnion id).card=30)
    (priv:∀R∈G,∀l∈R,5≤(l \ (R.erase l).biUnion id).card)
    (sep:∀R∈G,∀Q∈G,R≠Q→Disjoint R Q)
    (apart:∀R∈G,∀Q∈G,R≠Q→Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (top:(∑ R∈G,∑ l∈R,l.card)≤123) :
    let Z:=A \ G.biUnion fun R=>A \ R.biUnion id
    let E:=linesOf A 6 \ G.biUnion id
    E.card=5→(E.biUnion id).card≤20+(∑ l∈E,(l∩Z).card) →
      ∀l,IsLine A l→l.card=4→(l∩Z).card+(∑ t∈E,(t∩l).card)≤5:=by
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
  obtain ⟨_,bound⟩:=dual_local gc car many cost (out 6) size (Z:=Z) sdiff_subset base core close
  intro l hl sl
  have b:=bound l hl sl
  have dis:Disjoint (G.biUnion id) E:=disjoint_left.mpr fun t ht kt=>(out 6 t kt).2.2 ht
  have each (x) (hx:x∈l):3+(if x∈Z then 1 else 0)+valency E x ≤
      valency (G.biUnion id∪E) x:=by
    have e:valency (G.biUnion id∪E) x=valency (G.biUnion id) x+valency E x:=by
      unfold valency
      rw [filter_union,card_union_of_disjoint (dis.mono (filter_subset ..) (filter_subset ..))]
    rw [e]
    apply Nat.add_le_add_right
    split
    · exact core x ‹x∈Z›
    · exact base x (hl.sub hx)
  have s:=(sum_le_sum each).trans b
  have d:∑ x∈l,valency E x=∑ t∈E,(t∩l).card:=FourFam.occ E l
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,filter_mem_eq_inter,sum_const,
    sum_const,smul_eq_mul,smul_eq_mul,sl,d] at s
  omega
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical

theorem seven_bound :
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
    20+(∑ t∈E 6,(t∩Z).card)≤((E 6).biUnion id).card ∧
    ((E 6).biUnion id).card≤28∧(∑ t∈E 6,(t∩Z).card)≤7:=by
  intro P X gc ln cap flat low M G g fam priv sep small Z zs lim pair total per L all few
    S n E e m h d budget geometry ne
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
  obtain ⟨bd,lt,_⟩:=strict_union X gc cap flat low G g fam priv sep small zs lim pair total
    per all few old geometry ne
  have bound:20+(∑ t∈B,(t∩Z).card)≤(B.biUnion id).card:=bd
  have upper:(B.biUnion id).card≤28:=lt
  refine ⟨bound,upper,?_⟩
  by_contra! bad
  change 7<∑ t∈B,(t∩Z).card at bad
  have q:8≤∑ t∈B,(t∩Z).card:=bad
  have nu:(B.biUnion id).card=28:=by omega
  have close:(B.biUnion id).card≤20+(∑ t∈B,(t∩Z).card):=by omega
  have raw:=XM.ext_pairs_def g gg dis apart (show Z=_ from rfl) be nb
  have cost:((G.biUnion id ×ˢ B).filter fun p=>Disjoint p.1 p.2).card≤2:=by
    suffices k:((G.biUnion id ×ˢ B).filter fun p=>Disjoint p.1 p.2).card+8≤10 by omega
    exact le_trans (Nat.add_le_add_left q _) raw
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
  have thin (R) (hr:R∈G):(R.filter fun l=>l.card=7).card≤2:=by
    refine (card_le_card ?_).trans (geometry.2 R hr)
    intro l hl
    obtain ⟨lr,szl⟩:=mem_filter.mp hl
    exact mem_inter.mpr ⟨all l ((gg R hr).1 l lr) szl,lr⟩
  have sixty:=(grid_pressure_plus X gc cap flat low G g gg priv dis apart pair V cov force
    per zs lim few geometry.2).1
  have out (t) (ht:t∈B):t∉G.biUnion id:=(mem_sdiff.mp ht).2
  have corecap (t) (ht:t∈B):(t∩Z).card≤2:=by
    have eq:G.filter (fun R=>t∉R)=G:=filter_eq_self.mpr
      fun R hr tr=>out t ht (mem_biUnion.mpr ⟨R,hr,tr⟩)
    have h:=lim t (el t ht)
    rw [eq,g,sz t ht] at h
    omega
  have dense (R) (hr:R∈G):DenseFamily X R :=
    ⟨(gg R hr).2.1,(gg R hr).1,(gg R hr).2.2⟩
  have four:=XM.inc_four_bound gc g gg priv dis apart total ne close
  have sparse (x) (hx:x∈Z):=sparse_cases gc cc g dense sep core sub zs lim nb nu el sz
    short four (sub hx) hx (cov x (sub hx))
  have vc (x) (hx:x∈Z):=cov x (sub hx)
  have tgt:=XM.small_targets gc g gg priv dis apart total (S:=V)
    (show Z=_ from rfl) be nb nu q vc corecap
  have one:=residual_one gc cc g gg sep nb upper el sz out short sub vc
  exact repeat_exhaustion_strong gc cc dense sep core priv force sub zs thin few cov low flat
    nb nu el sz short sparse cost tgt g out corecap one sixty
end OMA.S_g_gasca_maeztu_7
end

theorem OMA.solution:OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 :=
  OMA.S_g_gasca_maeztu_7.seven_bound
