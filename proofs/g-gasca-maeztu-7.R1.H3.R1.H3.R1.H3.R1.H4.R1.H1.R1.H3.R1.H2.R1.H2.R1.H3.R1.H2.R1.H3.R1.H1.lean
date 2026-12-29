import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib

/-!
# Twenty-seven nodes and at most six core incidences

The five exterior sixes leave nine nodes outside their union. Counting
core cover factors first forces six distinct core hits and two or three
marked seven-node carriers, each missing one exterior six. We separate
one, two and three distinct missed exterior lines. In each case the
joint-user and intersection bounds force more carrier uses than the
four families can supply.

Interpolation, growth and user counts adapt the public proof of
g-gasca-maeztu-7.R1.H3.R1.H1 (lefttosolve2/open-math-agents, Apache-2.0),
including lemmas by @drdedge. Incidence and rank lemmas adapt material
by @drdedge in lefttosolve2/open-math-agents PR #354602 (Apache-2.0).
The original degree-seven statement is by @thatoneguy006.
-/

namespace OMA.S_g_gasca_maeztu_7
open scoped Classical
open Finset
section

section
abbrev Point:=ℝ × ℝ
abbrev Equation:=ℝ × ℝ × ℝ
def through (u:Equation) (p:Point):=u.1*p.1+u.2.1*p.2+u.2.2=0
noncomputable def lineSet (X:Finset Point) (u:Equation):=X.filter (through u)

theorem cover_eq {X:Finset Point} {x:Point} {L:Fin 7 → Equation}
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
end

noncomputable section
open MvPolynomial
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

noncomputable section
open MvPolynomial
def samples (A:Finset Point) (d:ℕ):DSpace d →ₗ[ℝ] (↥A → ℝ) where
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

theorem small_vanishing (d:ℕ) (A:Finset Point) (h:A.card < (d+2)*(d+1)/2) :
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

noncomputable section
open MvPolynomial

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
    {ι:Type} (s:Finset ι) (L:ι → Equation)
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
    {x:Point} (hx:x∈A) {L:Fin 7 → Equation}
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

noncomputable section
def proper (u:Equation):Prop:=u.1≠0∨u.2.1≠0
def IsLine (A S:Finset Point):Prop:=∃u:Equation,proper u∧S=lineSet A u
def Capped (A:Finset Point) (k:ℕ):Prop :=
  ∀u:Equation,proper u → (lineSet A u).card≤ k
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
    {L:Fin 7 → Equation} (good:∀i,proper (L i))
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
def users (A:Finset Point) (S:Point → Finset (Finset Point)) (l:Finset Point) :=
  A.filter fun y=>l∈S y
end

noncomputable section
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

noncomputable section
open MvPolynomial Module
def residualProduct (S:Point → Finset (Finset Point)) (l:Finset Point)
    (u:Finset Point → Equation) (y:Point):Curve :=
  ∏ t∈(S y).erase l,form (u t)

theorem residual_separator {A:Finset Point} {S:Point → Finset (Finset Point)}
    (cov:∀y∈A,IsCover A y (S y)) {l:Finset Point}
    {u:Finset Point → Equation} (line:∀t,IsLine A t → t=lineSet A (u t))
    {y:Point} (hy:y∈users A S l) :
    (residualProduct S l u y).totalDegree≤6∧valAt y (residualProduct S l u y)≠0 ∧
      ∀x∈A,x∉l → x≠y → valAt x (residualProduct S l u y)=0:=by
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

theorem user_product {A:Finset Point} {S:Point → Finset (Finset Point)}
    (cov:∀y∈A,IsCover A y (S y)) {l:Finset Point} (m b:ℝ)
    {u:Finset Point → Equation} (line:∀t,IsLine A t → t=lineSet A (u t))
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

noncomputable section
open Polynomial

theorem linear_coprime_of_sep {P Q:ℝ[X]} (deg:P.natDegree=1)
    (sep:∀r:ℝ,P.eval r=0 → Q.eval r≠0):IsCoprime P Q:=by
  have nz:P≠0:=ne_zero_of_natDegree_gt (show 0 < P.natDegree by omega)
  have d:P.degree=1:=by rw [degree_eq_natDegree nz,deg]; rfl
  apply ((Polynomial.irreducible_of_degree_eq_one d).isCoprime_or_dvd Q).resolve_right
  obtain ⟨r,hr⟩:=Polynomial.exists_root_of_degree_eq_one d
  rintro ⟨F,rfl⟩
  have e:P.eval r=0:=hr
  apply sep r e
  rw [eval_mul,e,zero_mul]

theorem common_dvd_prod_inter {α:Type*} [DecidableEq α]
    {B C:Finset α} {f:α → ℝ[X]}
    (co:∀u∈B,∀v∈C,u≠v → IsCoprime (f u) (f v))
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

noncomputable section
open Polynomial

theorem transverse_forms {A:Finset Point} (T:Finset (Finset Point))
    (u:Finset Point → Equation) (good:∀t∈T,proper (u t))
    (trace:∀t∈T,t=lineSet A (u t)) :
    ∃m b:ℝ,(∀p∈A,p.2≠m*p.1+b) ∧
      (∀t∈T,(restrictLine m b (form (u t))).natDegree=1) ∧
      (∀t∈T,∀w∈T,t≠w → ∀r:ℝ,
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

theorem ne_bot (V:Space K) (h:0 < finrank K V):V≠⊥:=by
  intro eq
  subst V
  simp at h

theorem strict (V:Space K) (h:0 < finrank K V)
    {d:ℕ} (bound:∀p∈V,p.natDegree≤ d):V < Up V:=by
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

theorem growth (V:Space K) [FiniteDimensional K V] (h:0 < finrank K V)
    {d:ℕ} (bound:∀p∈V,p.natDegree≤ d) :
    finrank K V+1≤ finrank K (Up V) :=
  Submodule.finrank_lt_finrank_of_lt (strict V h bound)

theorem equality (V:Space K) [FiniteDimensional K V] (h:0 < finrank K V)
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
  have pos:0 < finrank K (Down V):=by omega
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

noncomputable section
open Polynomial Module
def SliceData:Prop :=
  ∀(m b:ℝ) (R:Finset Point),(∀p∈R,p.2≠m*p.1+b) →
    (∀i,∀p∈V m b R i,p.natDegree≤ i) ∧
    (∀i,BinaryGrowth.Up (V m b R i)≤ V m b R (i+1)) ∧
    (∀i,finrank ℝ (V m b R (i+1))+finrank ℝ (I R i)=finrank ℝ (I R (i+1))) ∧
    finrank ℝ (V m b R 0)=finrank ℝ (I R 0)
end

noncomputable section
open MvPolynomial Module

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
  let x:Fin 2 → Polynomial ℝ:=![Polynomial.X,Polynomial.C m*Polynomial.X+Polynomial.C b]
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

section

theorem all_slices:SliceData:=by
  intro m b R avoid
  refine ⟨fun _ _ hp=>natDegree_mem_V hp,?_,fun d=>slice_dim m b R d avoid,
    slice_zero m b R⟩
  intro i
  unfold BinaryGrowth.Up
  refine sup_le (fun _ hp=>mem_V_succ hp) ?_
  rintro _ ⟨p,hp,rfl⟩
  exact mul_X_mem_V hp
end

noncomputable section
open MvPolynomial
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
    (g:ι → Curve) (hd:F∣∏ i∈s,g i):∃i∈s,F∣g i:=by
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
    {n:ℕ} {L:Fin n → Equation} (hL:∀j,¬ through (L j) x)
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

noncomputable section
open MvPolynomial

theorem gc_separator_multiple {X:Finset Point} {n:ℕ} (h:IsGC n X)
    {x:Point} {P F:Curve} (hp:P.totalDegree≤ n) (hf:F.totalDegree≤ n)
    (hn:F≠0) (zp:∀y∈X,y≠x → valAt y P=0)
    (zf:∀y∈X,y≠x → valAt y F=0):F∣P:=by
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

noncomputable section
open MvPolynomial
def Separates (d:ℕ) (Y:Finset Point) (x:Point) (G:Curve):Prop :=
  G.totalDegree≤ d∧valAt x G≠0∧∀y∈Y,y≠x → valAt y G=0
def CanSep (d:ℕ) (Y:Finset Point) (x:Point):Prop :=
  ∃G,Separates d Y x G

theorem interpolate_users {Y:Finset Point} {d:ℕ} (g:↥Y → ℝ)
    (h:∀x:↥Y,g x≠0 → CanSep d Y x.val) :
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
    (hcard:(d+2)*(d+1)/2 < Y.card):∃x∈Y,¬ CanSep d Y x:=by
  by_contra! hh
  have hs:Function.Surjective (samples Y d) :=
    fun g=>interpolate_users g (fun x _=>hh _ x.property)
  have:Module.Finite ℝ (DSpace d):=Module.finite_of_finrank_pos (by
    rw [dim_space]
    apply Nat.div_pos _ (by decide:0 < 2)
    nlinarith)
  have le:=LinearMap.finrank_le_finrank_of_surjective hs
  rw [dim_space,Module.finrank_pi,Fintype.card_coe] at le
  exact hcard.not_ge le

theorem second_nonuser {Y:Finset Point} {d:ℕ} {x:Point}
    (hx:x∈Y) (hn:¬ CanSep d Y x) {G:Curve} (hd:G.totalDegree≤ d)
    (hxG:valAt x G≠0) :
    ∃y∈Y,y≠x∧¬ CanSep d Y y∧valAt y G≠0:=by
  by_contra! hc
  let g:↥Y → ℝ:=fun y=>if y.val=x then 0 else valAt y.val G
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

noncomputable section
open MvPolynomial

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

noncomputable section
open MvPolynomial Module
private theorem user_away_gen {A:Finset Point} {S:Point → Finset (Finset Point)}
    (cov:∀y∈A,IsCover A y (S y)) {l:Finset Point} {y:Point}
    (hy:y∈users A S l):y∉l:=by
  obtain ⟨ha,hl⟩:=mem_filter.mp hy
  intro h
  have a:y∈(S y).biUnion id:=mem_biUnion.mpr ⟨l,hl,h⟩
  rw [(cov y ha).2.2] at a
  exact notMem_erase _ _ a
private theorem equations_for_gen (A:Finset Point) :
    ∃u:Finset Point → Equation,∀t,IsLine A t → t=lineSet A (u t):=by
  have e:∀t,IsLine A t → ∃v,t=lineSet A v:=by
    intro t h
    obtain ⟨v,_,hv⟩:=h
    exact ⟨v,hv⟩
  choose! u hu using e
  exact ⟨u,hu⟩
private theorem user_rank_six_gen {A:Finset Point} (h:IsGC 7 A)
    {S:Point → Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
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
    {S:Point → Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    {l:Finset Point} (hl:IsLine A l) :
    let U:=users A S l
    let R:=A \ (l∪U)
    finrank ℝ (I R 6)=U.card∧finrank ℝ (I R 7)=l.card+U.card:=by
  intro U R
  refine ⟨user_rank_six_gen h cov hl,?_⟩
  have sur:Function.Surjective (samples R 7):=by
    intro f
    let g:↥A → ℝ:=fun p=>if hp:p.val∈R then f ⟨p.val,hp⟩ else 0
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

noncomputable section
open Polynomial

theorem common_dvd_subfamily {α β:Type*} [DecidableEq β] (S:α → Finset β) (f:β → ℝ[X])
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
    (S:Point → Finset (Finset Point)) {l:Finset Point} (hl:∀x∈U,l∈S x)
    (f:Finset Point → ℝ[X])
    (deg:∀u∈U.biUnion S,(f u).natDegree=1)
    (sep:∀u∈U.biUnion S,∀v∈U.biUnion S,u≠v →
      ∀r:ℝ,(f u).eval r=0 → (f v).eval r≠0)
    {g:ℝ[X]} (dv:∀x∈U,g∣∏ u∈(S x).erase l,f u) :
    ∃W:Finset (Finset Point),l∈W∧g.natDegree+1≤ W.card ∧
      ∀x∈U,W⊆S x:=by
  let T (x:Point):=(S x).erase l
  have sub:U.biUnion T⊆U.biUnion S:=by
    intro t ht
    obtain ⟨x,hx,tx⟩:=mem_biUnion.mp ht
    exact mem_biUnion.mpr ⟨x,hx,(mem_erase.mp tx).2⟩
  have co:∀a∈U.biUnion T,∀b∈U.biUnion T,a≠b → IsCoprime (f a) (f b) :=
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
    exact ne_zero_of_natDegree_gt (show 0 < (f u).natDegree by rw [d u h]; decide)
  refine ⟨insert l W,mem_insert_self l W,?_,?_⟩
  · rw [card_insert_of_notMem nl]
    apply Nat.add_le_add_right
    refine (natDegree_le_of_dvd wd nz).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    rw [sum_congr rfl d,sum_const,smul_eq_mul,mul_one]
  · intro y hy
    exact insert_subset (hl y hy) ((ws y hy).trans (erase_subset ..))
end

section
open Module Polynomial
namespace BinaryGrowth
variable {K:Type*} [Field K]
def Excess (m u:ℕ):Prop :=
  (m≤6∧8≤ u)∨(m≤5∧5≤ u)∨(m≤4∧3≤ u)∨(m≤3∧2≤ u)

theorem strong_sextic (V:ℕ → Space K) [∀i,FiniteDimensional K (V i)]
    (bd:∀i,∀p∈V i,p.natDegree≤ i)
    (up:∀i,Up (V i)≤ V (i+1))
    (many:Excess (finrank K (V 7)) (∑ i∈Finset.range 7,finrank K (V i)))
    (six:∃p∈V 6,p.natDegree=6) :
    ∃g:K[X],8≤ g.natDegree+finrank K (V 7)∧∀p∈V 6,g∣p:=by
  have step (i:ℕ) (h:0 < finrank K (V i)) :
      finrank K (V i)+1≤ finrank K (V (i+1)) :=
    (growth (V i) h (bd i)).trans (Submodule.finrank_mono (up i))
  simp only [Finset.sum_range_succ,Finset.sum_range_zero] at many
  obtain ⟨p,hp,hp6⟩:=six
  unfold Excess at many
  have h0:0 < finrank K (V 0) → finrank K (V 0)+1≤ finrank K (V 1):=step 0
  have h1:0 < finrank K (V 1) → finrank K (V 1)+1≤ finrank K (V 2):=step 1
  have h2:0 < finrank K (V 2) → finrank K (V 2)+1≤ finrank K (V 3):=step 2
  have h3:0 < finrank K (V 3) → finrank K (V 3)+1≤ finrank K (V 4):=step 3
  have h4:0 < finrank K (V 4) → finrank K (V 4)+1≤ finrank K (V 5):=step 4
  have h5:0 < finrank K (V 5) → finrank K (V 5)+1≤ finrank K (V 6):=step 5
  have h6:0 < finrank K (V 6) → finrank K (V 6)+1≤ finrank K (V 7):=step 6
  have pos:0 < finrank K (V 6):=by
    by_contra! hn
    omega
  have last:=h6 pos
  have upper:finrank K (V 6)≤5:=by have:=h6 pos; omega
  by_cases hi:finrank K (V 7)≤ finrank K (V 6)+1
  · have small:finrank K (Up (V 6))≤ finrank K (V 7):=Submodule.finrank_mono (up 6)
    obtain ⟨g,_,hg⟩:=equality (V 6) pos (bd 6) (by omega)
    exact ⟨g,by have:=(hg p hp).2; omega,fun q hq=>(hg q hq).1⟩
  have five:0 < finrank K (V 5)∧finrank K (V 6)≤ finrank K (V 5)+1:=by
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
noncomputable section
open Polynomial Module

theorem strong_users {A:Finset Point} (h:IsGC 7 A)
    (S:Point → Finset (Finset Point)) (cov:∀y∈A,IsCover A y (S y))
    {l:Finset Point} (hl:IsLine A l)
    (excess:BinaryGrowth.Excess l.card (users A S l).card) :
    ∃W:Finset (Finset Point),9≤ W.card+l.card∧l∈W∧∀x∈users A S l,W⊆S x:=by
  let U:=users A S l
  have non:U.Nonempty:=card_pos.mp (by unfold U; unfold BinaryGrowth.Excess at excess; omega)
  obtain ⟨x,hx⟩:=non
  have base (y) (hy:y∈U):y∈A:=(mem_filter.mp hy).1
  have xl (y) (hy:y∈U):l∈S y:=(mem_filter.mp hy).2
  have ea:∀t,IsLine A t → ∃u,proper u∧t=lineSet A u:=fun _ ht=>ht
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
      ne_zero_of_natDegree_gt (show 0 < (f t).natDegree by rw [df t ht]; decide)
    rw [Polynomial.natDegree_prod _ _ nz,sum_congr rfl df,sum_const,smul_eq_mul,
      mul_one,card_erase_of_mem (xl x hx),(cov x (base x hx)).1]
  obtain ⟨g,big,dvd⟩:=BinaryGrowth.strong_sextic (V m b R) bd up many ⟨_,px x hx,six⟩
  rw [top] at big
  obtain ⟨W,lW,lo,co⟩:=all_users_common (U:=U) ⟨x,hx⟩ S xl f deg sep (g:=g) (fun y hy=>dvd _ (px y hy))
  exact ⟨W,by omega,lW,co⟩
end
end

noncomputable section
open MvPolynomial

theorem maximal_users_general {A:Finset Point} (h:IsGC 7 A)
    {S:Point → Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    {D:Finset (Finset Point)} (size:D.card≤7)
    (lines:∀l∈D,IsLine A l∧l.Nonempty)
    (rich:(A \ D.biUnion id).card=(7-D.card+2)*(7-D.card+1)/2)
    (x:Point) (hx:x∈A \ D.biUnion id):D⊆S x:=by
  obtain ⟨xa,avoid⟩:=mem_sdiff.mp hx
  have hs:=cov x xa
  have ea:∀t,IsLine A t → ∃u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  have lt (t) (ht:t∈D):=(hu t (lines t ht).1).2
  let e:=(Finset.equivFinOfCardEq hs.1).symm
  let L:Fin 7 → Equation:=fun i=>u (e i).val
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
  have small:((A \ D.biUnion id).erase x).card < (7-D.card+2)*(7-D.card+1)/2:=by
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
  have bz:∀y∈A,y≠x → valAt y (B*T)=0:=by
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
  have pz:∀y∈A,y≠x → valAt y (∏ i,form (L i))=0:=by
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

section
open Module Polynomial
namespace BinaryGrowth
variable {K:Type*} [Field K]
end BinaryGrowth
end

noncomputable section
open MvPolynomial Module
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

theorem partner_product {D:Finset (Finset Point)} {u:Finset Point → Equation}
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

section
variable {A:Finset Point} {S:Point → Finset (Finset Point)} {x:Point}
  {F:Finset (Finset Point)} {l:Finset Point}

theorem six_union_capacity (h:IsGC 7 A) (size:F.card=6)
    (lines:∀k∈F,IsLine A k):(F.biUnion id).card≤33:=by
  have ea:∀t,IsLine A t → ∃u,proper u∧t=lineSet A u:=fun _ ht=>ht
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
end

section
noncomputable section
open MvPolynomial Module

theorem deg_mem {d:ℕ} (w:DSpace d):w.val.totalDegree≤ d:=(mem_restrictTotalDegree _ _ _).mp w.2

theorem form_deg {u:Equation} (hu:proper u):(form u).totalDegree=1:=by
  simpa using partner_product (D:={∅}) (u:=fun _=>u) (fun _ _=>hu)

theorem deg_prime {f:Curve} (deg:f.totalDegree=1):Prime f:=by
  refine (irreducible_of_totalDegree_eq_one deg fun a ha=>isUnit_iff_ne_zero.mpr fun z=>?_).prime
  have hf:f=0:=by ext i; simpa [z] using ha i
  simp [hf] at deg

theorem form_prime {u:Equation} (hu:proper u):Prime (form u):=deg_prime (form_deg hu)

theorem split_dvd {F:Finset (Finset Point)} {f:Finset Point → Curve}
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
noncomputable section
open MvPolynomial Module
def Eqs (A:Finset Point) (u:Finset Point → Equation):Prop :=
  ∀t,IsLine A t → proper (u t)∧t=lineSet A (u t)
abbrev lp (u:Finset Point → Equation) (T:Finset (Finset Point)):Curve:=∏ t∈T,form (u t)
variable {A:Finset Point} {S:Point → Finset (Finset Point)} {u:Finset Point → Equation}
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
structure Quartic (A:Finset Point) (S:Point → Finset (Finset Point)) (L:Finset Point)
    (F:Curve):Prop where
  nz:F≠0
  deg:F.totalDegree=4
  zero:∀p∈A,p∉L → p∉users A S L → valAt p F=0
variable (h:IsGC 7 A) (c:Capped A 6) (cov:∀y∈A,IsCover A y (S y)) (hu:Eqs A u)
include h c cov
omit h c cov in

theorem Quartic.off {F:Curve} (q:Quartic A S L F) (hu:Eqs A u) (hl:IsLine A L) :
    ∀p∈A,p∉users A S L → valAt p (form (u L)*F)=0:=by
  intro p hp no
  rw [map_mul,mul_eq_zero,hu.mem hl hp]
  exact or_iff_not_imp_left.mpr fun a=>q.zero p hp a no
include hu
omit h c in
end
end

section
noncomputable section
open MvPolynomial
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

theorem pairing_separator (x:Point):∀(d:ℕ) (E:Finset Point),x∉E → E.card≤2*d →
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
        (sub:E'⊆E) (rest:∀y∈E,y∉E' → valAt y P=0) (c':E'.card≤2*d)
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
    have h5:0 < (E.filter (Aligned x w)).card:=card_pos.mpr ⟨w,mem_filter.mpr ⟨wE,ref w⟩⟩
    omega

theorem small_separator {x:Point} {d:ℕ} {E:Finset Point} (xE:x∉E) (c:E.card≤ d) :
    ∃G:Curve,G.totalDegree≤ d∧valAt x G≠0∧∀y∈E,valAt y G=0 :=
  pairing_separator x d E xE (by omega) (fun _ _=>(card_le_card (filter_subset ..)).trans c)

theorem collinear_of_dependent {D:Finset Point} {d:ℕ} (non:D.Nonempty)
    (dep:∀y∈D,¬ CanSep d D y)
    (few:∀E⊆D,(∀y∈E,CanSep d E y) → E.card≤2*d) :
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
        (∀y∈B,valAt y G=0)∧∀y,through u y → valAt y G=0:=by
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
noncomputable section
open MvPolynomial Module
abbrev tri (d:ℕ):ℕ:=(d+2)*(d+1)/2
def MaxUnion (A:Finset Point) (W:Finset (Finset Point)):Prop :=
  (∀t∈W,IsLine A t)∧(W.biUnion id).card+tri (7-W.card)=36

theorem rest_separates {A:Finset Point} {x:Point} (hx:x∈A) {F W:Finset (Finset Point)}
    (cov:IsCover A x F) (sub:W⊆F) {u:Finset Point → Equation}
    (line:∀t,IsLine A t → t=lineSet A (u t)) :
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
  have ea:∀t,IsLine A t → ∃u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  have lt (t) (ht:t∈W):=(hu t (lines t ht).1).2
  let e:=(Finset.equivFinOfCardEq cov.1).symm
  let L:Fin 7 → Equation:=fun i=>u (e i).val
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
  have bz:∀y∈A,y≠x → valAt y (B*T)=0:=by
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
  have pz:∀y∈A,y≠x → valAt y (∏ i,form (L i))=0:=by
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
  have ea:∀t,IsLine A t → ∃u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  have e:W.biUnion id=W.biUnion (fun t=>lineSet A (u t)) :=
    biUnion_congr rfl fun t ht=>(hu t (lines t ht)).2
  rw [e]
  exact union_capacity h W u (fun t ht=>(hu t (lines t ht)).1) size

theorem canSep_of_rest {Y Z:Finset Point} {d:ℕ} {y:Point} (hy:y∈Z)
    (rest:∀z∈Z,z∉Y → CanSep d Z z) (sep:CanSep d Y y):CanSep d Z y:=by
  by_contra no
  obtain ⟨G,dg,gy,gz⟩:=sep
  obtain ⟨z,hz,ne,nz,gn⟩:=second_nonuser hy no dg gy
  by_cases m:z∈Y
  · exact gn (gz z m ne)
  · exact nz (rest z hz m)

theorem fixed_dichotomy {A:Finset Point} (h:IsGC 7 A) {S:Point → Finset (Finset Point)}
    (cov:∀y∈A,IsCover A y (S y)) {W:Finset (Finset Point)} {d:ℕ} (pos:1≤ d)
    (size:W.card+d=7) (non:(A.filter fun x=>W⊆S x).Nonempty)
    (big:tri d < (A.filter fun x=>W⊆S x).card+2*d+1) :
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
  have ea:∀t,IsLine A t → ∃u,proper u∧t=lineSet A u:=fun _ ht=>ht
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
    change tri d < U.card+2*d+1 at big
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
namespace BinaryGrowth
open Polynomial Module
variable {K:Type*} [Field K]

theorem seven_profile (V:ℕ → Space K) [∀i,FiniteDimensional K (V i)]
    (bd:∀i,∀p∈V i,p.natDegree≤ i) (up:∀i,Up (V i)≤ V (i+1))
    (top:finrank K (V 7)=7) (many:10≤∑ i∈Finset.range 7,finrank K (V i))
    (six:∃p∈V 6,p.natDegree=6) :
    (∃g:K[X],1≤ g.natDegree∧∀p∈V 6,g∣p) ∨
    ((∑ i∈Finset.range 7,finrank K (V i))=11∧(∑ i∈Finset.range 4,finrank K (V i))=1 ∧
      (∑ i∈Finset.range 5,finrank K (V i))=3∧(∑ i∈Finset.range 6,finrank K (V i))=6) ∨
    ((∑ i∈Finset.range 7,finrank K (V i))=10∧(∑ i∈Finset.range 4,finrank K (V i))=0 ∧
      (∑ i∈Finset.range 5,finrank K (V i))=2∧(∑ i∈Finset.range 6,finrank K (V i))=5):=by
  have step (i:ℕ) (h:0 < finrank K (V i)) :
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
  have pos:0 < finrank K (V 6):=by by_contra! hn; omega
  have last:=h6 pos
  by_cases hi:finrank K (V 6)=6
  · have small:finrank K (Up (V 6))≤ finrank K (V 7):=Submodule.finrank_mono (up 6)
    obtain ⟨g,_,hg⟩:=equality (V 6) pos (bd 6) (by omega)
    exact Or.inl ⟨g,by have:=(hg p hp).2; omega,fun q hq=>(hg q hq).1⟩
  by_cases five:0 < finrank K (V 5)∧finrank K (V 6)≤ finrank K (V 5)+1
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
noncomputable section
open Polynomial Module

theorem users_growth {A:Finset Point} (h:IsGC 7 A)
    (S:Point → Finset (Finset Point)) (cov:∀y∈A,IsCover A y (S y))
    {l:Finset Point} (hl:IsLine A l) (non:(users A S l).Nonempty) :
    let R:=A \ (l∪users A S l)
    ∃m b:ℝ,(∀i,∀p∈V m b R i,p.natDegree≤ i) ∧
      (∀i,BinaryGrowth.Up (V m b R i)≤ V m b R (i+1))∧finrank ℝ (V m b R 7)=l.card ∧
      (∀d,∑ i∈range (d+1),finrank ℝ (V m b R i)=finrank ℝ (I R d)) ∧
      finrank ℝ (I R 6)=(users A S l).card∧(∃p∈V m b R 6,p.natDegree=6) ∧
      ∀g:ℝ[X],(∀p∈V m b R 6,g∣p) → ∃W:Finset (Finset Point),
        g.natDegree+1≤ W.card∧l∈W∧∀x∈users A S l,W⊆S x:=by
  let U:=users A S l
  obtain ⟨x,hx⟩:=non
  have base (y) (hy:y∈U):y∈A:=(mem_filter.mp hy).1
  have xl (y) (hy:y∈U):l∈S y:=(mem_filter.mp hy).2
  have ea:∀t,IsLine A t → ∃u,proper u∧t=lineSet A u:=fun _ ht=>ht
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
      ne_zero_of_natDegree_gt (show 0 < (f t).natDegree by rw [df t ht]; decide)
    rw [Polynomial.natDegree_prod _ _ nz,sum_congr rfl df,sum_const,smul_eq_mul,
      mul_one,card_erase_of_mem (xl x hx),(cov x (base x hx)).1]
  refine ⟨m,b,bd,up,top,fun d=>slice_sum m b R d av,ranks.1,⟨_,px x hx,six⟩,fun g dvd=>?_⟩
  obtain ⟨W,lW,lo,co⟩:=all_users_common (U:=U) ⟨x,hx⟩ S xl f deg sep (g:=g)
    (fun y hy=>dvd _ (px y hy))
  exact ⟨W,lo,lW,co⟩

theorem MaxUnion.off_users {A:Finset Point} (h:IsGC 7 A) {S:Point → Finset (Finset Point)}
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
  have:tri (7-W.card) < tri (7-(W.card-1)):=by
    generalize W.card=k at *
    interval_cases k <;> decide
  omega

theorem fixed_union {A:Finset Point} (h:IsGC 7 A) {S:Point → Finset (Finset Point)}
    (cov:∀y∈A,IsCover A y (S y)) {W:Finset (Finset Point)} (size:W.card≤6)
    (non:(A.filter fun x=>W⊆S x).Nonempty)
    (big:tri (7-W.card) < (A.filter fun x=>W⊆S x).card+2*(7-W.card)+1) :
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

theorem excess_union {A:Finset Point} (h:IsGC 7 A) {S:Point → Finset (Finset Point)}
    (cov:∀y∈A,IsCover A y (S y)) {l:Finset Point} (low:3≤ l.card) (high:l.card≤7)
    {W:Finset (Finset Point)} (lW:l∈W) (size:9≤ W.card+l.card)
    (common:∀x∈users A S l,W⊆S x) (two:2≤(users A S l).card)
    (big:tri (l.card-2) < (users A S l).card+2*(l.card-2)+1) :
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

theorem short_caps {A:Finset Point} (h:IsGC 7 A) {S:Point → Finset (Finset Point)}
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
    {S:Point → Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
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
      obtain ⟨N,hN,ne⟩:=exists_mem_ne (show 1 < W.card by omega) l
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
end

noncomputable section
open MvPolynomial Module
end

section
noncomputable section
open MvPolynomial

theorem common_rest {A:Finset Point} (h:IsGC 7 A) {S:Point → Finset (Finset Point)}
    (cov:∀y∈A,IsCover A y (S y)) {W:Finset (Finset Point)} {d:ℕ}
    (size:W.card+d=7) (non:(A.filter fun x=>W⊆S x).Nonempty) :
    let U:=A.filter fun x=>W⊆S x
    let D:=A \ (W.biUnion id∪U)
    (∀t∈W,IsLine A t)∧(∀y∈D,¬ CanSep d D y) ∧
    (∀E⊆D,(∀y∈E,CanSep d E y) → E.card+U.card≤ tri d) ∧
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
  have ea:∀t,IsLine A t → ∃u,proper u∧t=lineSet A u:=fun _ ht=>ht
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

theorem fixed_boundary {A:Finset Point} (h:IsGC 7 A) {S:Point → Finset (Finset Point)}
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
  change ∀E⊆D,(∀y∈E,CanSep d E y) → E.card+U.card≤ tri d at indep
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
noncomputable section
open MvPolynomial Module

theorem pairing_rank {D:Finset Point} {a b:ℕ} (dep:∀y∈D,¬ CanSep (a+b) D y) :
    tri a+tri b≤ D.card+finrank ℝ (I D a)+finrank ℝ (I D b):=by
  let M:=LinearMap.range (samples D (a+b))
  let e:↥D → (↥D → ℝ):=fun y=>Pi.single y 1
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
  let ψ:(↥D → ℝ) →ₗ[ℝ] ℝ:=φ.comp M.mkQ
  let B:(↥D → ℝ) →ₗ[ℝ] Module.Dual ℝ (↥D → ℝ):=(LinearMap.mul ℝ (↥D → ℝ)).compr₂ ψ
  have Bv (f g:↥D → ℝ):B f g=ψ (f*g):=rfl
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

theorem users_single (A:Finset Point) (S:Point → Finset (Finset Point)) (l:Finset Point) :
    (A.filter fun x=>{l}⊆S x)=users A S l:=by
  ext x; simp [users]

theorem line_rest {A:Finset Point} (h:IsGC 7 A) {S:Point → Finset (Finset Point)}
    (cov:∀y∈A,IsCover A y (S y)) {l:Finset Point} (non:(users A S l).Nonempty) :
    let D:=A \ (l∪users A S l)
    IsLine A l∧(∀y∈D,¬ CanSep 6 D y) ∧
    (∀E⊆D,(∀y∈E,CanSep 6 E y) → E.card+(users A S l).card≤28) ∧
    l.card+(users A S l).card+D.card=36:=by
  have k:=common_rest h cov (W:={l}) (d:=6) (by simp) (by rwa [users_single])
  rw [users_single,singleton_biUnion] at k
  exact ⟨k.1 l (mem_singleton_self l),k.2⟩

theorem ten_users {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point → Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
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
noncomputable section
open MvPolynomial Module

theorem private_count {A D:Finset Point} {d:ℕ} (sub:D⊆A) (dep:∀y∈D,¬ CanSep d D y)
    {G:Finset (Finset Point)} (lines:∀t∈G,IsLine A t) (few:G.card≤ d)
    (non:(D \ G.biUnion id).Nonempty):d+2≤(D \ G.biUnion id).card+G.card:=by
  by_contra! small
  obtain ⟨y,hy⟩:=non
  obtain ⟨yD,yn⟩:=mem_sdiff.mp hy
  have ea:∀t,IsLine A t → ∃u,proper u∧t=lineSet A u:=fun _ ht=>ht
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
    G.card*c≤ D.card∧(G.card*c=D.card → ∀t∈G,(t∩D).card=c):=by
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
  change _ < ∑ t∈G,(P t).card at this
  omega

theorem cover_rest {A:Finset Point} {S:Point → Finset (Finset Point)}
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
    {S:Point → Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    {l:Finset Point} (sz:l.card=7) (used:(users A S l).card=11) {x:Point}
    (hx:x∈users A S l) :
    let D:=A \ (l∪users A S l)
    (∀t∈S x,t≠l → (t∩D).card=3) ∨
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
end

noncomputable section

theorem pencil_rows {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point → Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    (four:∀D:Finset (Finset Point),(∀l∈D,IsLine A l) → D.card≤4 → (D.biUnion id).card≤25)
    {R:Finset (Finset Point)} (lines:∀t∈R,IsLine A t) (count:R.card=5)
    (miss:(A \ R.biUnion id).card=6) (force:∀y∈A \ R.biUnion id,R⊆S y)
    {l:Finset Point} (hl:l∈R) (sz:l.card=7) (used:(users A S l).card=11) :
    ∃F⊆R.erase l,F.card=3∧(insert l F).biUnion id=A \ users A S l ∧
      ∀t∈F,(t \ l).card=6:=by
  obtain ⟨x,hx⟩:=card_pos.mp (show 0 < (A \ R.biUnion id).card by omega)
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
    {S:Point → Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    (four:∀D:Finset (Finset Point),(∀l∈D,IsLine A l) → D.card≤4 → (D.biUnion id).card≤25)
    (three:∀a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card=7 → b.card=7 → c.card=7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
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
    {S:Point → Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    (four:∀D:Finset (Finset Point),(∀l∈D,IsLine A l) → D.card≤4 → (D.biUnion id).card≤25)
    (three:∀a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card=7 → b.card=7 → c.card=7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    {R:Finset (Finset Point)} (lines:∀t∈R,IsLine A t) (count:R.card=5)
    (miss:(A \ R.biUnion id).card=6) (force:∀y∈A \ R.biUnion id,R⊆S y)
    (budget:∑ t∈R,t.card≤31)
    {l:Finset Point} (hl:l∈R) (sz:l.card=7) (used:10≤(users A S l).card) :
    ∃r∈R.erase l,r.card≤6∧users A S l=A \ (R.erase r).biUnion id ∧
      ∀t∈R.erase l,t≠r → (t \ l).card=6:=by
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
  have sx:x∈users A S l → x∈A:=fun hx=>subU hx
  tauto

theorem pencil_pair_bound {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point → Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    (four:∀D:Finset (Finset Point),(∀l∈D,IsLine A l) → D.card≤4 → (D.biUnion id).card≤25)
    (three:∀a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card=7 → b.card=7 → c.card=7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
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
    {S:Point → Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    (four:∀D:Finset (Finset Point),(∀l∈D,IsLine A l) → D.card≤4 → (D.biUnion id).card≤25)
    (three:∀a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card=7 → b.card=7 → c.card=7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    {R:Finset (Finset Point)} (lines:∀t∈R,IsLine A t) (count:R.card=5)
    (miss:(A \ R.biUnion id).card=6) (force:∀y∈A \ R.biUnion id,R⊆S y)
    (budget:∑ t∈R,t.card≤31)
    {l:Finset Point} (hl:l∈R) (sz:l.card=7)
    {k:Finset Point} (hk:k∈R) (sk:k.card=7)
    (reuse:∀x∈R.biUnion id,(S x∩R).card≤2 ∧
      ((S x∩R).card=2 → ((S x∩R).biUnion id).card=14))
    (ul:10≤(users A S l).card) (uk:10≤(users A S k).card):k=l:=by
  by_contra ne
  obtain ⟨r,_,_,eq,six⟩:=pencil_exception h cap cov four three lines count miss force budget hl sz ul
  obtain ⟨s,_,_,eq',six'⟩:=pencil_exception h cap cov four three lines count miss force budget hk sk uk
  have small:∃t∈R,t.card < 6:=by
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
    {S:Point → Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    (four:∀D:Finset (Finset Point),(∀l∈D,IsLine A l) → D.card≤4 → (D.biUnion id).card≤25)
    (three:∀a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card=7 → b.card=7 → c.card=7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    {R:Finset (Finset Point)} (lines:∀t∈R,IsLine A t) (count:R.card=5)
    (miss:(A \ R.biUnion id).card=6) (force:∀y∈A \ R.biUnion id,R⊆S y)
    (budget:∑ t∈R,t.card≤31)
    {l:Finset Point} (hl:l∈R) (sz:l.card=7)
    {G:Finset (Finset (Finset Point))} (g:G.card=4) (rg:R∈G)
    (families:∀Q∈G,(∀t∈Q,IsLine A t)∧Q.card=5∧(Q.biUnion id).card=30)
    (apart:∀Q∈G,Q≠R → Disjoint R Q) (used:10≤(users A S l).card) :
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

noncomputable section

theorem pencil_triple {A:Finset Point}
    {S:Point → Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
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

noncomputable section

theorem pencil_nine {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point → Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    (four:∀D:Finset (Finset Point),(∀l∈D,IsLine A l) → D.card≤4 → (D.biUnion id).card≤25)
    (three:∀a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card=7 → b.card=7 → c.card=7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    {R:Finset (Finset Point)} (lines:∀t∈R,IsLine A t) (count:R.card=5)
    (miss:(A \ R.biUnion id).card=6) (force:∀y∈A \ R.biUnion id,R⊆S y)
    (budget:∑ t∈R,t.card≤31)
    {l:Finset Point} (hl:l∈R) (sz:l.card=7)
    {G:Finset (Finset (Finset Point))} (g:G.card=4) (rg:R∈G)
    (families:∀Q∈G,(∀t∈Q,IsLine A t)∧Q.card=5∧(Q.biUnion id).card=30)
    (apart:∀Q∈G,Q≠R → Disjoint R Q)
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
    {S:Point → Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    (four:∀D:Finset (Finset Point),(∀l∈D,IsLine A l) → D.card≤4 → (D.biUnion id).card≤25)
    (three:∀a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card=7 → b.card=7 → c.card=7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    {R:Finset (Finset Point)} (lines:∀t∈R,IsLine A t) (count:R.card=5)
    (miss:(A \ R.biUnion id).card=6) (force:∀y∈A \ R.biUnion id,R⊆S y)
    (budget:∑ t∈R,t.card≤31)
    {l:Finset Point} (hl:l∈R) (sz:l.card=7)
    {G:Finset (Finset (Finset Point))} (g:G.card=4) (rg:R∈G)
    (families:∀Q∈G,(∀t∈Q,IsLine A t)∧Q.card=5∧(Q.biUnion id).card=30)
    (apart:∀Q∈G,Q≠R → Disjoint R Q)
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
    have inc:x∈l → x∈A:=fun a=>(lines l hl).sub a
    tauto
  rw [eq]
  have z:=card_sdiff_add_card_inter l (Q.biUnion id)
  omega
end
end


noncomputable section
open MvPolynomial
def DenseFamily (A:Finset Point) (D:Finset (Finset Point)):Prop :=
  D.card=5∧(∀l∈D,IsLine A l)∧(D.biUnion id).card=30

theorem DenseFamily.sub {A:Finset Point} {D:Finset (Finset Point)}
    (d:DenseFamily A D):D.biUnion id⊆A :=
  biUnion_subset.mpr fun l hl=>(d.2.1 l hl).sub

theorem rect_product {A:Finset Point} {F:Finset (Finset Point)}
    (lines:∀l∈F,IsLine A l) :
    ∃f:Curve,f≠0∧f.totalDegree≤ F.card ∧
        ∀p∈A,valAt p f=0↔p∈F.biUnion id:=by
  have ea:∀t,IsLine A t → ∃u,proper u∧t=lineSet A u:=fun _ ht=>ht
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
  ∃q:DSpace 6,valAt x q.val=1∧∀y∈Z,y≠x → valAt y q.val=0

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


section
noncomputable section
open MvPolynomial Module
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

noncomputable section
open MvPolynomial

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
noncomputable section
open MvPolynomial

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
noncomputable section
open MvPolynomial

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
  exact (not_le_of_gt (show 19 < Z.card from size)) bound
end
noncomputable section
open MvPolynomial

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
section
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
end
end


section
variable {A Z a b t:Finset Point} {x:Point}
    {B C E:Finset (Finset Point)}
noncomputable def doubles (E:Finset (Finset Point)) :=
  (E.biUnion id).filter fun p=>2≤(E.filter fun l=>p∈l).card

theorem doubles_mem {p:Point} (te:t∈E) (pt:p∈t) :
    p∈doubles E↔∃r∈E,r≠t∧p∈r:=by
  constructor
  · intro h
    obtain ⟨r,m,n⟩:=exists_mem_ne (show 1 < (E.filter fun l=>p∈l).card from
      (mem_filter.mp h).2) t
    exact ⟨r,(mem_filter.mp m).1,n,(mem_filter.mp m).2⟩
  · rintro ⟨r,re,n,pr⟩
    refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨t,te,pt⟩,?_⟩
    exact one_lt_card.mpr ⟨r,mem_filter.mpr ⟨re,pr⟩,t,mem_filter.mpr ⟨te,pt⟩,n⟩
end


section
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}

theorem repeat_uniform {W:Finset Point} {n:ℕ}
    (cover:W⊆E.biUnion id) (big:E.card*n≤ W.card)
    (bound:∀t∈E,(t∩W).card≤ n) (te:t∈E) :
    (t∩W).card=n∧∀l∈E,t≠l → Disjoint (t∩W) (l∩W):=by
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
end


section
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}

theorem repeat_weight (cap:Capped A 7)
    (sz:∀l∈E,l.card=6)
    (short:∀l,IsLine A l → l∉C → l∉E → l.card≤4)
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
end


namespace Demand
variable {A Z l:Finset Point} {S:Point → Finset (Finset Point)}
    {G:Finset (Finset (Finset Point))} {B C E F L:Finset (Finset Point)}

theorem five (gc:IsGC 7 A)
    (low:∀D:Finset (Finset Point),(∀t∈D,IsLine A t) → D.card≤4 →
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
    (low:∀D:Finset (Finset Point),(∀t∈D,IsLine A t) → D.card≤4 →
      (D.biUnion id).card≤25)
    (flat:∀a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card=7 → b.card=7 → c.card=7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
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
    have pos:0 < (a∩Y).card:=card_pos.mpr ⟨p,mem_inter.mpr ⟨pa,py⟩⟩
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
    (thin:(S∩D).card≤2∧((S∩D).card=2 → ((S∩D).biUnion id).card=14))
    {a:Finset α} (ad:a∈D) (used:a∈S) (six:a.card=6) :
    ∀b∈D,b≠a → b∉S:=by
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
    (choice:∀a∈U,∃x∈Z,∀b∈K,Disjoint a b → x∈b)
    (distinct:∀b∈K,(U.filter fun a=>Disjoint a b).card≤1)
    (price:ℕ) (total:(∑ l∈D,l.card)≤(D.biUnion id).card+price) :
    (K.Nonempty → U.card≤1+price) ∧
    (U.Nonempty → K.card≤1+price) ∧
    (2≤ U.card → K.card≤ price):=by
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

theorem used_sixes {D:Finset (Finset α)} {X Z:Finset α} {S:α → Finset (Finset α)}
    (sub:∀l∈D,l⊆X)
    (cap:∀l∈D,l.card≤7)
    (small:∀b∈D,b.card=7 → (Z∩b).card≤1)
    (cov:∀x∈Z,(S x).card=7∧(S x).biUnion id=X.erase x)
    (meet:∀x∈Z,∀b∈D,∀l∈S x,b≠l → (b∩l).card≤1)
    (thin:∀x∈Z,((S x)∩D).card≤2 ∧
      (((S x)∩D).card=2 → (((S x)∩D).biUnion id).card=14))
    (price:ℕ) (low:price≤1)
    (total:(∑ l∈D,l.card)≤(D.biUnion id).card+price) :
    let U:=D.filter fun a=>a.card=6∧∃x∈Z,a∈S x
    let K:=D.filter fun b=>b.card=7
    (1≤ K.card → U.card≤1+price) ∧
    (2≤ K.card → U.card≤ price) ∧
    (3≤ K.card → U.card=0):=by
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
  have choose (a) (au:a∈U):∃x∈Z,∀b∈K,Disjoint a b → x∈b:=by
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
    have:=h₂ (card_pos.mp (by omega:0 < U.card))
    have:=h₃ (by omega:2≤ U.card)
    omega
  · intro h
    by_contra! large
    have:=h₂ (card_pos.mp (by omega:0 < U.card))
    omega

theorem seven_pair {D:Finset (Finset α)} {X Z:Finset α} {S:α → Finset (Finset α)}
    (zx:Z⊆X) (zd:Z⊆D.biUnion id)
    (sub:∀l∈D,l⊆X)
    (small:∀b∈D,b.card=7 → (Z∩b).card≤1)
    (cov:∀x∈Z,(S x).card=7∧(S x).biUnion id=X.erase x)
    (meet:∀x∈Z,∀b∈D,∀l∈S x,b≠l → (b∩l).card≤1)
    (unique:∀W⊆D,W.card=2 → (W.biUnion id).card=14 →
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


section
section
variable {A:Finset Point} {S:Point → Finset (Finset Point)} {R W:Finset (Finset Point)}

theorem poly_ten (h:IsGC 7 A) (cap:Capped A 7)
    (cov:∀y∈A,IsCover A y (S y))
    (three:∀a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card=7 → b.card=7 → c.card=7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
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
    (three:∀a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card=7 → b.card=7 → c.card=7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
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
end
section
variable {X Z:Finset Point} {S:Point → Finset (Finset Point)}
    {D:Finset (Finset Point)}

theorem grid_short (gc:IsGC 7 X) (cap:Capped X 7)
    (low:∀W:Finset (Finset Point),(∀t∈W,IsLine X t) → W.card≤4 →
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
    (flat:∀a b c,IsLine X a → IsLine X b → IsLine X c →
      a.card=7 → b.card=7 → c.card=7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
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
    (flat:∀a b c,IsLine X a → IsLine X b → IsLine X c →
      a.card=7 → b.card=7 → c.card=7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (low:∀W:Finset (Finset Point),(∀t∈W,IsLine X t) → W.card≤4 →
      (W.biUnion id).card≤25)
    (cov:∀x∈X,IsCover X x (S x)) (zx:Z⊆X) (zd:Z⊆D.biUnion id)
    (miss:(X \ D.biUnion id).card=6) (force:∀y∈X \ D.biUnion id,D⊆S y)
    {l:Finset Point} (hl:IsLine X l) (ld:l∈D) (min:5≤ l.card) :
    let f:=(Z.filter fun x=>l∈S x).card
    (l.card=5 → f=0)∧(l.card=6 → f≤1)∧(l.card=7 → f≤5):=by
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
end
section
end
end


namespace H1Cap

section
variable {A:Finset Point} {R:Finset (Finset Point)}

theorem reuse (cap:Capped A 7)
    (four:∀D:Finset (Finset Point),(∀l∈D,IsLine A l) → D.card≤4 → (D.biUnion id).card≤25)
    (three:∀a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card=7 → b.card=7 → c.card=7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (lines:∀t∈R,IsLine A t) (count:R.card=5)
    (big:(R.biUnion id).card=30)
    {x:Point} (hx:x∈R.biUnion id)
    {F:Finset (Finset Point)} (cover:IsCover A x F) :
    (F∩R).card≤2∧((F∩R).card=2 → ((F∩R).biUnion id).card=14):=by
  let I:=F∩R
  have iR:I⊆R:=inter_subset_right
  have iF:I⊆F:=inter_subset_left
  have lt:I.card < 5:=by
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
  change I.card≤2∧(I.card=2 → (I.biUnion id).card=14)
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
end H1Cap


namespace Demand
variable {A Z a:Finset Point} {S:Point → Finset (Finset Point)}
    {G:Finset (Finset (Finset Point))} {B C E F L R:Finset (Finset Point)}

theorem overlap (ab:a∈B) (ar:a∈R)
    (hit:∀t∈B,t∈C → t∉R → (t∩a).Nonempty) :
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
    (low:∀D:Finset (Finset Point),(∀t∈D,IsLine A t) → D.card≤4 →
      (D.biUnion id).card≤25)
    (flat:∀a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card=7 → b.card=7 → c.card=7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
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
end Demand


section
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
    (t∩B.biUnion id).card < B.card:=by
  have h:=sparse_inter_bound t B
  rw [← sum_erase_add _ _ ab,disjoint_iff_inter_eq_empty.mp dis.symm,card_empty,add_zero] at h
  have one (l) (hl:l∈B.erase a):(l∩t).card≤1 :=
    (lines l (mem_of_mem_erase hl)).overlap ht (fun e=>out (e ▸ mem_of_mem_erase hl))
  have s:=h.trans (sum_le_sum one)
  rw [sum_const,smul_eq_mul,mul_one] at s
  exact lt_of_le_of_lt s (card_erase_lt_of_mem ab)
end


namespace FourGrid
variable {α:Type} [DecidableEq α]
def FullRow (Z:Finset α) (D:Finset (Finset α)):Prop :=
  ∃l∈D,(l∩Z).card=5
def Fork (Z:Finset α) (D:Finset (Finset α)):Prop :=
  ∃a∈D,∃b∈D,a≠b∧a.card=7∧b.card=7 ∧
    ∃p∈Z,p∈a∧p∈b

theorem fork_forbids {D:Finset (Finset α)} {Z c:Finset α}
    (size:D.card=5) (cover:Z⊆D.biUnion id)
    (small:∀a∈D,a.card=7 → (Z∩a).card≤1)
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
  have two:1 < (E.filter fun l=>p∈l).card:=one_lt_card.mpr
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
    (∀c:Finset α,(∀a∈D,(c∩a).card≤1) → (c∩Z).card=5 → U.card≤3):=by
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
        have pos:0 < (l∩Z).card:=card_pos.mpr ⟨p,mem_inter.mpr ⟨pl,pz⟩⟩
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


section
open FourGrid
variable {X Z:Finset Point} {S:Point → Finset (Finset Point)} {D:Finset (Finset Point)}

theorem grid_cost_plus (gc:IsGC 7 X) (cap:Capped X 7)
    (flat:∀a b c,IsLine X a → IsLine X b → IsLine X c →
      a.card=7 → b.card=7 → c.card=7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (low:∀W:Finset (Finset Point),(∀t∈W,IsLine X t) → W.card≤4 →
      (W.biUnion id).card≤25)
    (cov:∀x∈X,IsCover X x (S x)) (zx:Z⊆X) (zd:Z⊆D.biUnion id)
    (lines:∀l∈D,IsLine X l) (size:D.card=5) (full:(D.biUnion id).card=30)
    (priv:∀t∈D,5≤(t \ (D.erase t).biUnion id).card)
    (force:∀y∈X \ D.biUnion id,D⊆S y)
    (small:∀l∈D,l.card=7 → (l∩Z).card≤1)
    (sixZ:∀l∈D,l.card=6 → (l∩Z).card≤3)
    (active:∀l∈D,l.card=6 → ∀x∈Z,l∈S x → (l∩Z).card=3)
    (zs:Z.card=12) (B:Prop) [Decidable B]
    (external:B → (D.filter fun l=>l.card=7).card=0 →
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
  have cost:(1≤ k → U.card≤1+e)∧(2≤ k → U.card≤ e) ∧
      (3≤ k → U.card=0) :=
    FourGrid.used_sixes sb (fun l hl=>(lines l hl).le cap) small' sc meet thin e ne total
  have min (l) (hl:l∈D):5≤ l.card:=(priv l hl).trans (card_le_card sdiff_subset)
  have fs (l) (hl:l∈D):(l.card=5 → f l=0)∧(l.card=6 → f l≤1) ∧
      (l.card=7 → f l≤5) :=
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
      have pos:0 < K.card:=card_pos.mpr ⟨a,mem_filter.mpr ⟨ad,by omega⟩⟩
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
  have fork:U.Nonempty → Fork Z D:=by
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
end


namespace FourGrid

theorem card_indicator {α:Type} [DecidableEq α] {G A:Finset α} (sub:A⊆G) :
    (∑ i∈G,if i∈A then 1 else 0)=A.card:=by
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,sum_const,smul_eq_mul,mul_one]

theorem global_budget {α:Type} [DecidableEq α] {G C R:Finset α} {k t:α → ℕ}
    (g:G.card=4) (few:(∑ D∈G,k D)≤5)
    (upper:∀D∈G,k D≤2) (cs:C⊆G) (rs:R⊆G) (rc:R.card≤1)
    (r2:∀D∈R,k D=2)
    (no:∀D∈R,∀E∈C,D=E)
    (one:∀D∈G,k D=2 → (C.erase D).card≤1)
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


namespace FourGrid

theorem at_most_three {α:Type} [DecidableEq α] {Z:Finset α}
    (zs:Z.card=12) {C:Finset (Finset (Finset α))} (four:C.card≤4)
    (own:∀D∈C,FullRow Z D)
    (meet:∀D∈C,∀E∈C,D≠E → ∀a∈D,∀b∈E,(a∩b).card≤1) :
    C.card≤3:=by
  by_contra! bad
  obtain ⟨D,d⟩:=card_pos.mp (show 0 < C.card by omega)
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

theorem global_refined {α:Type} [DecidableEq α] {G C R:Finset α} {k t:α → ℕ}
    (g:G.card=4) (few:(∑ D∈G,k D)≤5)
    (upper:∀D∈G,k D≤2) (cs:C⊆G) (tiny:C.card≤3) (rs:R⊆G) (rc:R.card≤1)
    (r2:∀D∈R,k D=2)
    (no:∀D∈R,∀E∈C,D=E)
    (one:∀D∈G,k D=2 → (C.erase D).card≤1)
    (weight:∀D∈G,t D+(if C.Nonempty∧k D=0 then 1 else 0) ≤
      4+k D+(if k D=2 then 1 else 0) +
      (if D∈C then 1 else 0)+(if D∈R then 1 else 0)) :
    (∑ D∈G,t D)≤16+2*(∑ D∈G,k D) ∧
    2*(∑ D∈G,t D)≤34+3*(∑ D∈G,k D) ∧
    ((∑ D∈G,k D)=1 → (∑ D∈G,t D)≤17):=by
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


section
open FourGrid

theorem grid_pressure_plus (X:Finset Point) (gc:IsGC 7 X)
    (cap:∀l,IsLine X l → l.card≤7)
    (flat:∀a b c,IsLine X a → IsLine X b → IsLine X c →
      a.card=7 → b.card=7 → c.card=7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (low:∀W:Finset (Finset Point),(∀t∈W,IsLine X t) → W.card≤4 →
      (W.biUnion id).card≤25)
    (G:Finset (Finset (Finset Point))) (g:G.card=4)
    (fam:∀R∈G,(∀l∈R,IsLine X l)∧R.card=5∧(R.biUnion id).card=30)
    (priv:∀R∈G,∀t∈R,5≤(t \ (R.erase t).biUnion id).card)
    (sep:∀R∈G,∀Q∈G,R≠Q → Disjoint R Q)
    (apart:∀R∈G,∀Q∈G,R≠Q → Disjoint (X \ R.biUnion id) (X \ Q.biUnion id))
    (pair:∀R∈G,∀Q∈G,R≠Q →
      (∑ x∈Q.biUnion id,((R.filter fun l=>x∈l).card-1)) +
      (∑ x∈R.biUnion id,((Q.filter fun l=>x∈l).card-1)) +
      ((R ×ˢ Q).filter fun p=>Disjoint p.1 p.2).card=1)
    (S:Point → Finset (Finset Point)) (cov:∀x∈X,IsCover X x (S x))
    (force:∀R∈G,∀y∈X \ R.biUnion id,R⊆S y)
    (per:∀R∈G,(∑ l∈R,l.card)≤31) :
    let Z:=X \ G.biUnion fun R=>X \ R.biUnion id
    let F:=G.biUnion id
    let L:=F.filter fun l=>l.card=7
    let T:=∑ x∈Z,(S x \ F).card
    let N:=∑ D∈G,∑ l∈D,l.card
    let U:=∑ x∈Z,(S x∩L).card
    Z.card=12 →
    (∀l,IsLine X l → (l∩Z).card+(G.filter fun R=>l∉R).card*(l.card - 5)≤ l.card) →
    L.card≤5 → (∀D∈G,(L∩D).card≤2) →
    60≤ T∧68≤ T+2*L.card∧134≤2*T+3*L.card ∧
      (L.card=1 → 67≤ T)∧65≤ T+L.card ∧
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
    have two:1 < k D:=one_lt_card.mpr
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
    ∑ l∈D.filter (fun l=>l.card=7),f l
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
          have pos:0 < k E:=card_pos.mpr ⟨b,mem_filter.mpr ⟨bd,by omega⟩⟩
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
end


section
section
open MvPolynomial
variable {A B D M Y K l m t:Finset Point} {F:Finset (Finset Point)}
    {S:Point → Finset (Finset Point)}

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
    (dis:∀r∈F,∀s∈F,r≠s → Disjoint (r \ (l∪t)) s)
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
end
section
open MvPolynomial
variable {A P M K l m t:Finset Point} {F:Finset (Finset Point)}
    {S:Point → Finset (Finset Point)}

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
    (dis:∀r∈F,∀s∈F,r≠s → Disjoint (r \ (l∪t)) s)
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
end
section
variable {A l t:Finset Point} {R F:Finset (Finset Point)}
    {S:Point → Finset (Finset Point)}

theorem poly_rich_transversal (h:IsGC 7 A) (cap:Capped A 7)
    (cov:∀y∈A,IsCover A y (S y))
    (lines:∀r∈R,IsLine A r) (sz:R.card=5)
    (gc:IsGC 2 (A \ R.biUnion id)) (force:∀p∈A \ R.biUnion id,R⊆S p)
    (reuse:∀x∈R.biUnion id,(S x∩R).card≤2 ∧
      ((S x∩R).card=2 → ((S x∩R).biUnion id).card=14))
    (hl:l∈R) (seven:l.card=7) (eleven:(users A S l).card=11)
    (sub:F⊆R.erase l) (szF:F.card=3)
    (eq:(insert l F).biUnion id=A \ users A S l)
    (rows:∀r∈F,(r \ l).card=6)
    (out:t∉R) (small:(t∩(A \ R.biUnion id)).card≤3) :
    let P:=users A S l \ (A \ R.biUnion id)
    let K:=P∩users A S t
    2≤ K.card → K.card+3+(l∩t).card≤ t.card ∧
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
  obtain ⟨x,hx⟩:=card_pos.mp (show 0 < K.card by omega)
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
    have positive:0 < ((r \ l)∩Q).card:=card_pos.mpr ⟨p,mem_inter.mpr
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
    obtain ⟨r,hr⟩:=card_pos.mp (show 0 < G.card by omega)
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
end
section

theorem poly_joint_bound {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point → Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    (four:∀D:Finset (Finset Point),(∀l∈D,IsLine A l) → D.card≤4 → (D.biUnion id).card≤25)
    (three:∀a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card=7 → b.card=7 → c.card=7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    {G:Finset (Finset (Finset Point))} (g:G.card=4)
    (families:∀Q∈G,(∀t∈Q,IsLine A t)∧Q.card=5∧(Q.biUnion id).card=30)
    (apart:∀R∈G,∀Q∈G,R≠Q → Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (force:∀Q∈G,∀y∈A \ Q.biUnion id,Q⊆S y)
    (short:∀Q∈G,∀v,IsLine A v → (v∩(A \ Q.biUnion id)).card≤3)
    (all:∀v,IsLine A v → v.card=7 → v∈G.biUnion id)
    {R:Finset (Finset Point)} (rg:R∈G)
    (gc:IsGC 2 (A \ R.biUnion id)) (budget:∑ t∈R,t.card≤31)
    {l:Finset Point} (hl:l∈R) (seven:l.card=7) (eleven:(users A S l).card=11)
    {t:Finset Point} (out:t∉R) (tl:IsLine A t) :
    let P:=users A S l \ (A \ R.biUnion id)
    let K:=P∩users A S t
    K.card≤3∧(2≤ K.card →
      K.card+3+(l∩t).card≤ t.card ∧
      K.card≤(t∩(A \ R.biUnion id)).card+1∧(P∩t).Nonempty ∧
      (t∈G.biUnion id → K.card+4≤ t.card)):=by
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
end
section
variable {A l:Finset Point} {S:Point → Finset (Finset Point)}
end
section
end
end


section
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point → Finset (Finset Point)}

theorem union_grid (cov:IsCover A x B)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27) (mid:(B∩E).card=3) :
    x∈E.biUnion id∧18≤((B∩E).biUnion id).card:=by
  let U:=E.biUnion id
  let Y:=(B∩E).biUnion id
  let W:=(U \ Y).erase x
  have ub:(B \ E).card=4:=by
    have h:=card_sdiff_add_card_inter B E
    rw [cov.1,mid] at h
    omega
  have ue:(E \ B).card=2:=by
    have h:=card_sdiff_add_card_inter E B
    rw [ne,inter_comm,mid] at h
    omega
  have left:Y.card≤18:=by
    have h:Y.card≤∑ l∈B∩E,l.card:=card_biUnion_le
    have e (l) (hl:l∈B∩E):l.card=6:=sz l (mem_inter.mp hl).2
    rw [sum_congr rfl e,sum_const,smul_eq_mul,mid] at h
    exact h
  let J:=fun t:Finset Point=>(B \ E).biUnion fun l=>t∩l
  have cover:W⊆(E \ B).biUnion J:=by
    intro p hp
    obtain ⟨px,pp⟩:=mem_erase.mp hp
    obtain ⟨pu,py⟩:=mem_sdiff.mp pp
    obtain ⟨t,te,pt⟩:=mem_biUnion.mp pu
    have tb:t∉B:=fun h=>py (mem_biUnion.mpr ⟨t,mem_inter.mpr ⟨h,te⟩,pt⟩)
    have pb:p∈B.biUnion id:=by rw [cov.2.2]; exact mem_erase.mpr ⟨px,(el t te).sub pt⟩
    obtain ⟨l,lb,pl⟩:=mem_biUnion.mp pb
    have le:l∉E:=fun h=>py (mem_biUnion.mpr ⟨l,mem_inter.mpr ⟨lb,h⟩,pl⟩)
    exact mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨te,tb⟩,mem_biUnion.mpr
      ⟨l,mem_sdiff.mpr ⟨lb,le⟩,mem_inter.mpr ⟨pt,pl⟩⟩⟩
  have bound (t) (ht:t∈E \ B):(J t).card≤4:=by
    have hit (l) (hl:l∈B \ E):(t∩l).card≤1 :=
      (el t (mem_sdiff.mp ht).1).overlap (cov.2.1 l (mem_sdiff.mp hl).1)
        fun e=>(mem_sdiff.mp ht).2 (e.symm ▸ (mem_sdiff.mp hl).1)
    exact (card_biUnion_le_card_mul _ _ 1 hit).trans (by rw [mul_one,ub])
  have lim:=(card_le_card cover).trans (card_biUnion_le_card_mul _ _ 4 bound)
  rw [ue] at lim
  have rem:=card_sdiff_add_card_inter U Y
  have yi:(U∩Y).card≤ Y.card:=card_le_card inter_subset_right
  change U.card=27 at nu
  have xu:x∈U \ Y:=by
    by_contra bad
    unfold W at lim
    rw [erase_eq_of_notMem bad] at lim
    omega
  unfold W at lim
  rw [card_erase_of_mem xu] at lim
  exact ⟨(mem_sdiff.mp xu).1,show 18≤ Y.card by omega⟩
end


section
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point → Finset (Finset Point)}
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

theorem holes_cost (gc:IsGC 7 A) (cap:Capped A 7)
    (sz:∀l∈E,l.card=6)
    (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l → l∉C → l∉E → l.card≤4)
    (xa:x∈A) (cov:IsCover A x B) {k:ℕ}
    (lo:(B∩E).card*5+k≤((B∩E).biUnion id).card) :
    35+k*(B∩C).card ≤
      ((B∩E).biUnion id).card+(B \ E).card*4+2*(B∩C).card +
      (B∩C.filter (fun l=>l.card=7)).card+∑ l∈B∩C,holes E l:=by
  let Y:=(B∩E).biUnion id
  have sub:B.biUnion id⊆Y∪(B \ E).biUnion (fun l=>l \ Y):=by
    intro p hp
    by_cases py:p∈Y
    · exact mem_union_left _ py
    obtain ⟨l,lb,pl⟩:=mem_biUnion.mp hp
    have le:l∉E:=fun h=>py (mem_biUnion.mpr ⟨l,mem_inter.mpr ⟨lb,h⟩,pl⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨lb,le⟩,mem_sdiff.mpr ⟨pl,py⟩⟩)
  have full:=(card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  rw [cov.2.2,card_erase_of_mem xa,gc.1] at full
  have per (l) (hl:l∈B \ E) :
      (l \ Y).card+k*(if l∈C then 1 else 0) ≤
        4+2*(if l∈C then 1 else 0) +
        (if l∈C.filter (fun t=>t.card=7) then 1 else 0) +
        (if l∈C then holes E l else 0):=by
    have il:=cov.2.1 l (mem_sdiff.mp hl).1
    by_cases lc:l∈C
    · have upper:=holes_ub sz (show B∩E⊆E from inter_subset_right) l
      have h:=card_sdiff_add_card_inter Y l
      rw [inter_comm] at h
      have h':=card_sdiff_add_card_inter l Y
      have m:=il.le cap
      change (Y \ l).card≤_ at upper
      change _≤ Y.card at lo
      simp [lc]
      split <;> omega
    · have size:=short l il lc (mem_sdiff.mp hl).2
      have hi:(l \ Y).card≤ l.card:=card_le_card sdiff_subset
      simp [lc]
      omega
  have ag:=sum_le_sum per
  have eq (D:Finset (Finset Point)) (h:D⊆C):(B \ E)∩D=B∩D:=by
    ext l
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun w=>⟨w.1.1,w.2⟩,fun w=>⟨⟨w.1,fun e=>out l e (h w.2)⟩,w.2⟩⟩
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,
    eq C Subset.rfl,eq _ (filter_subset (fun t=>t.card=7) C),sum_const,smul_eq_mul,mul_one] at ag
  change 35+_≤ Y.card+_+_+_+_
  omega
end


section
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point → Finset (Finset Point)}

theorem union_cost (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27)
    (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l → l∉C → l∉E → l.card≤4)
    (xa:x∈A) (cov:IsCover A x B) (small:(B∩E).card≤3) :
    let u:=(B∩E).card
    let c:=(B∩C).card
    let s:=(B∩C.filter (fun l=>l.card=7)).card
    let d:=∑ l∈B∩C,holes E l
    3≤ c+s+d∧(u=3 → c+1≤ s+d∧x∈E.biUnion id) ∧
      (u=2 → 3≤ s+d∨4≤ c+s+d):=by
  let Y:=(B∩E).biUnion id
  intro u c s d
  have size:=card_sdiff_add_card_inter B E
  rw [cov.1] at size
  change (B \ E).card+u=7 at size
  have ub:Y.card≤ u*6:=card_biUnion_le_card_mul _ _ _
    (fun t ht=>(sz t (mem_inter.mp ht).2).le)
  have lo (k:ℕ) (h:u*5+k≤ Y.card) :
      35+k*c≤ Y.card+(B \ E).card*4+2*c+s+d :=
    holes_cost gc cap sz out short xa cov h
  have pos:0 < c:=by
    have w:=repeat_weight cap sz short cov
    have le:(B∩(E \ C)).card≤3 :=
      (card_le_card (inter_subset_inter Subset.rfl sdiff_subset)).trans small
    have full:(B.biUnion id).card≤∑ l∈B,l.card:=card_biUnion_le
    rw [cov.2.2,card_erase_of_mem xa,gc.1] at full
    unfold c
    omega
  change u≤3 at small
  by_cases three:u=3
  · obtain ⟨xu,n⟩:=union_grid cov ne el sz nu three
    change 18≤ Y.card at n
    have h:=lo 3 (by omega)
    exact ⟨by omega,fun _=>⟨by omega,xu⟩,by omega⟩
  by_cases two:u=2
  · have y:11≤ Y.card:=by
      obtain ⟨a,b,ab,eq⟩:=card_eq_two.mp (show (B∩E).card=2 from two)
      have ae:a∈E:=(mem_inter.mp (show a∈B∩E by rw [eq]; simp)).2
      have be:b∈E:=(mem_inter.mp (show b∈B∩E by rw [eq]; simp)).2
      have hit:=(el a ae).overlap (el b be) ab
      have w:=card_union_add_card_inter a b
      rw [sz a ae,sz b be] at w
      change 11≤((B∩E).biUnion id).card
      rw [eq,biUnion_insert,singleton_biUnion,id_eq,id_eq]
      omega
    by_cases good:12≤ Y.card
    · have h:=lo 2 (by omega)
      exact ⟨by omega,by omega,by omega⟩
    have h:=lo 1 (by omega)
    exact ⟨by omega,by omega,by omega⟩
  have low:u*5≤ Y.card:=by
    by_cases zero:u=0
    · omega
    obtain ⟨t,ht⟩:=card_pos.mp (show 0 < (B∩E).card from Nat.pos_of_ne_zero zero)
    have sub:t⊆Y:=fun p hp=>mem_biUnion.mpr ⟨t,ht,hp⟩
    have y:=card_le_card sub
    rw [sz t (mem_inter.mp ht).2] at y
    omega
  have h:=lo 0 (by omega)
  exact ⟨by omega,by omega,by omega⟩
end


section
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point → Finset (Finset Point)}

theorem holes_sum_cap {k:ℕ} (pairs:((C ×ˢ E).filter fun p=>Disjoint p.1 p.2).card≤ k)
    (used:∀l∈C,0 < holes E l → (Z.filter fun x=>l∈S x).card≤1) :
    (∑ x∈Z,∑ l∈S x∩C,holes E l)≤ k:=by
  have eq (x):(∑ l∈S x∩C,holes E l) =
      ∑ l∈C,if l∈S x then holes E l else 0:=by
    rw [← sum_filter,filter_mem_eq_inter,inter_comm]
  simp_rw [eq]
  rw [sum_comm]
  have per (l) (hl:l∈C) :
      (∑ x∈Z,if l∈S x then holes E l else 0)≤ holes E l:=by
    rw [← sum_filter,sum_const,smul_eq_mul]
    by_cases pos:0 < holes E l
    · exact (Nat.mul_le_mul_right _ (used l hl pos)).trans (by rw [one_mul])
    rw [Nat.eq_zero_of_not_pos pos,mul_zero]
  apply (sum_le_sum per).trans
  rw [card_filter,sum_product] at pairs
  unfold holes
  simp_rw [card_filter]
  exact pairs
end


noncomputable section
variable {A Z K:Finset Point} {E R Q:Finset (Finset Point)}
    {G:Finset (Finset (Finset Point))} {S:Point → Finset (Finset Point)}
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
      obtain ⟨p,hp⟩:=card_pos.mp (show 0 < (t∩M).card by unfold M; omega)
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
    (sep:∀R∈G,∀Q∈G,R≠Q → Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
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
    (sep:∀R∈G,∀Q∈G,R≠Q → Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (ne:E.card=5) (nu:(E.biUnion id).card≤28) (el:∀l∈E,IsLine A l)
    (sz:∀l∈E,l.card=6) (out:∀t∈E,t∉G.biUnion id)
    (short:∀l,IsLine A l → l∉G.biUnion id → l∉E → l.card≤4)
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
  obtain ⟨K,kt,ke⟩:=exists_mem_notMem_of_card_lt_card (show E.card < T.card by omega)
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
    (sep:∀R∈G,∀Q∈G,R≠Q → Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (ne:E.card=5) (nu:(E.biUnion id).card≤28) (el:∀l∈E,IsLine A l)
    (sz:∀l∈E,l.card=6) (out:∀t∈E,t∉G.biUnion id)
    (short:∀l,IsLine A l → l∉G.biUnion id → l∉E → l.card≤4)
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


section
variable {A Z a b t:Finset Point} {x y:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D:Finset (Finset Point)}
    {S:Point → Finset (Finset Point)}

theorem four_share (gc:IsGC 7 A) (xa:x∈A) (ya:y∈A) (xy:x≠y)
    (cx:IsCover A x B) (cy:IsCover A y D)
    (fx:F=B∩E) (fy:F=D∩E) (nf:F.card=4)
    (ub:(F.biUnion id).card≤24) :
    ∃l∈B∩D,l∉E∧5≤(l \ F.biUnion id).card:=by
  have m:=Residual.intersection_cost gc xa ya xy cx cy
  let J:=B∩D
  have fj:F⊆J:=subset_inter (by rw [fx]; exact inter_subset_left) (by rw [fy]; exact inter_subset_left)
  have ge:4≤ J.card:=by rw [← nf]; exact card_le_card fj
  have hi:J.card≤6:=by
    by_contra! big
    have e:J=B:=eq_of_subset_of_card_le inter_subset_left (by rw [cx.1]; omega)
    have sub:B⊆D:=e ▸ (show J⊆D from inter_subset_right)
    have k:y∈B.biUnion id:=by rw [cx.2.2]; exact mem_erase.mpr ⟨xy.symm,ya⟩
    obtain ⟨l,lb,yl⟩:=mem_biUnion.mp k
    have bad:y∈D.biUnion id:=mem_biUnion.mpr ⟨l,sub lb,yl⟩
    rw [cy.2.2] at bad
    exact (mem_erase.mp bad).1 rfl
  by_contra! bad
  have bound (l) (hl:l∈J \ F):(l \ F.biUnion id).card≤4:=by
    obtain ⟨lj,lf⟩:=mem_sdiff.mp hl
    have h:=bad l lj (fun le=>lf (by rw [fx]; exact mem_inter.mpr ⟨(mem_inter.mp lj).1,le⟩))
    omega
  have sub:J.biUnion id⊆F.biUnion id∪(J \ F).biUnion (fun l=>l \ F.biUnion id):=by
    intro p hp
    obtain ⟨l,lj,pl⟩:=mem_biUnion.mp hp
    by_cases h:p∈F.biUnion id
    · exact mem_union_left _ h
    have lf:l∉F:=fun v=>h (mem_biUnion.mpr ⟨l,v,pl⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨lj,lf⟩,mem_sdiff.mpr ⟨pl,h⟩⟩)
  have cost:=(card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ub (card_biUnion_le.trans (sum_le_sum bound))))
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset fj,nf] at cost
  change 34≤(J.biUnion id).card+(7 - J.card)*(7 - J.card) at m
  generalize J.card=k at m cost ge hi
  interval_cases k <;> norm_num at m cost <;> omega
end


section
variable {A t:Finset Point} {x:Point} {B E:Finset (Finset Point)}

theorem four_loc (cov:IsCover A x B) (te:t∈E) (tl:IsLine A t)
    (sz:t.card=6) (eq:B∩E=E.erase t) (ne:E.card=5) :
    2≤(t∩doubles E).card∧((t∩doubles E).card=2 → x∈t):=by
  have tb:t∉B:=by
    intro h
    have tm:t∈B∩E:=mem_inter.mpr ⟨h,te⟩
    rw [eq] at tm
    exact notMem_erase _ _ tm
  have sub:(t \ doubles E).erase x⊆(B \ E).biUnion (fun l=>l∩t):=by
    intro p hp
    obtain ⟨px,pn⟩:=mem_erase.mp hp
    obtain ⟨pt,pd⟩:=mem_sdiff.mp pn
    have pu:p∈B.biUnion id:=by
      rw [cov.2.2]
      exact mem_erase.mpr ⟨px,tl.sub pt⟩
    obtain ⟨l,lb,pl⟩:=mem_biUnion.mp pu
    have le:l∉E:=fun h=>pd ((doubles_mem te pt).mpr
      ⟨l,h,fun e=>tb (e ▸ lb),pl⟩)
    exact mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨lb,le⟩,mem_inter.mpr ⟨pl,pt⟩⟩
  have row (l) (hl:l∈B \ E):(l∩t).card≤1:=by
    obtain ⟨lb,le⟩:=mem_sdiff.mp hl
    exact (cov.2.1 l lb).overlap tl (fun e=>le (e.symm ▸ te))
  have b:=(card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum row))
  rw [sum_const,smul_eq_mul,mul_one] at b
  have k:=card_sdiff_add_card_inter B E
  rw [cov.1,eq,card_erase_of_mem te,ne] at k
  have n:=card_sdiff_add_card_inter t (doubles E)
  by_cases hx:x∈t \ doubles E
  · rw [card_erase_of_mem hx] at b
    exact ⟨by omega,fun _=>(mem_sdiff.mp hx).1⟩
  rw [erase_eq_of_notMem hx] at b
  exact ⟨by omega,fun h=>by omega⟩

theorem four_size (te:t∈E) (nu:(E.biUnion id).card=27) (sz:t.card=6) :
    ((E.erase t).biUnion id).card=21+(t∩doubles E).card:=by
  have hits:t∩(E.erase t).biUnion id=t∩doubles E:=by
    ext p
    constructor
    · intro hp
      obtain ⟨pt,pu⟩:=mem_inter.mp hp
      obtain ⟨r,re,pr⟩:=mem_biUnion.mp pu
      obtain ⟨rt,hr⟩:=mem_erase.mp re
      exact mem_inter.mpr ⟨pt,(doubles_mem te pt).mpr ⟨r,hr,rt,pr⟩⟩
    intro hp
    obtain ⟨pt,pd⟩:=mem_inter.mp hp
    obtain ⟨r,re,rt,pr⟩:=(doubles_mem te pt).mp pd
    exact mem_inter.mpr ⟨pt,mem_biUnion.mpr ⟨r,mem_erase.mpr ⟨rt,re⟩,pr⟩⟩
  have both:t∪(E.erase t).biUnion id=E.biUnion id:=by
    calc
      _=(insert t (E.erase t)).biUnion id:=by rw [biUnion_insert,id_eq]
      _=_:=by rw [insert_erase te]
  have m:=card_union_add_card_inter t ((E.erase t).biUnion id)
  rw [hits,both,nu,sz] at m
  omega
end


section
variable {Z:Finset Point} {C E:Finset (Finset Point)}
    {S:Point → Finset (Finset Point)}

theorem collect_doubles :
    (∑ t∈E,(t∩doubles E).card)+2*(E.biUnion id).card ≤
      2*∑ t∈E,t.card:=by
  let U:=E.biUnion id
  have mass:(∑ p∈U,(E.filter fun l=>p∈l).card)=∑ t∈E,t.card:=by
    simp_rw [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro t te
    have sub:t⊆U:=fun p hp=>mem_biUnion.mpr ⟨t,te,hp⟩
    rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
  have bad:(∑ p∈doubles E,(E.filter fun l=>p∈l).card) =
      ∑ t∈E,(t∩doubles E).card:=by
    simp_rw [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    rw [← card_filter,filter_mem_eq_inter,inter_comm]
  have row (p) (hp:p∈U) :
      (if p∈doubles E then (E.filter fun l=>p∈l).card else 0)+2 ≤
      2*(E.filter fun l=>p∈l).card:=by
    obtain ⟨l,le,pl⟩:=mem_biUnion.mp hp
    have m:=card_pos.mpr (show (E.filter fun t=>p∈t).Nonempty from
      ⟨l,mem_filter.mpr ⟨le,pl⟩⟩)
    split
    · rename_i d
      have:=(mem_filter.mp d).2
      omega
    omega
  have b:=sum_le_sum row
  have du:doubles E⊆U:=filter_subset _ _
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr du,
    bad,sum_const,smul_eq_mul,mul_comm U.card,← mul_sum,mass] at b
  exact b
end


section
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point → Finset (Finset Point)}

theorem union_full_clean (gc:IsGC 7 A)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27)
    (short:∀l,IsLine A l → l∉C → l∉E → l.card≤4)
    (zx:Z⊆A) (cov:∀x∈Z,IsCover A x (S x))
    (unique:∀l∈C,l.card≠7 → (Z.filter fun x=>l∈S x).card≤1)
    (clean:∀x∈Z,∀l∈S x∩C,l.card=7 → holes E l=0)
    {y:Point} (xz:x∈Z) (yz:y∈Z)
    (te:t∈E) (fx:S x∩E=E.erase t) (fy:E.erase t⊆S y):x=y:=by
  by_contra xy
  let F:=E.erase t
  have fx':F=S x∩F:=(inter_eq_right.mpr (show F⊆S x by
    unfold F
    rw [← fx]
    exact inter_subset_left)).symm
  have fy':F=S y∩F:=(inter_eq_right.mpr fy).symm
  have nf:F.card=4:=by unfold F; rw [card_erase_of_mem te,ne]
  have ub:(F.biUnion id).card≤24:=(card_biUnion_le_card_mul F id 6
    (fun l hl=>(sz l (mem_erase.mp hl).2).le)).trans (by rw [nf])
  obtain ⟨l,hl,lf,big⟩:=four_share gc (zx xz) (zx yz) xy (cov x xz) (cov y yz)
    fx' fy' nf ub
  obtain ⟨lx,ly⟩:=mem_inter.mp hl
  have le:l∉E:=fun e=>lf (by unfold F; rw [← fx]; exact mem_inter.mpr ⟨lx,e⟩)
  have lc:l∈C:=by
    by_contra bad
    have k:=(card_le_card (show l \ F.biUnion id⊆l from sdiff_subset)).trans
      (short l ((cov x xz).2.1 l lx) bad le)
    omega
  have seven:l.card=7:=by
    by_contra bad
    exact xy (card_le_one.mp (unique l lc bad) x (mem_filter.mpr ⟨xz,lx⟩)
      y (mem_filter.mpr ⟨yz,ly⟩))
  have cost:=holes_ub sz (show F⊆E from erase_subset ..) l
  rw [nf,clean x xz l (mem_inter.mpr ⟨lx,lc⟩) seven] at cost
  have degree:=(four_loc (cov x xz) te (el t te) (sz t te) fx ne).1
  have size:=four_size te nu (sz t te)
  change (F.biUnion id).card=_ at size
  have d:=card_sdiff_add_card_inter (F.biUnion id) l
  rw [inter_comm] at d
  have d':=card_sdiff_add_card_inter l (F.biUnion id)
  omega
end


section
variable {A Z a b t s:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point → Finset (Finset Point)}

theorem sparse_marked_geo {y:Point}
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27)
    (cx:IsCover A x B) (cy:IsCover A y C) (te:t∈E) (se:s∈E)
    (ts:t≠s) (fx:B∩E=E.erase t) (fy:C∩E=E.erase s):x∈t:=by
  let D:=(E.erase t).erase s
  have de:D⊆E:=(erase_subset ..).trans (erase_subset ..)
  have dn:D.card=3:=by
    unfold D
    rw [card_erase_of_mem (mem_erase.mpr ⟨ts.symm,se⟩),card_erase_of_mem te,ne]
  have ub:(D.biUnion id).card≤18:=(card_biUnion_le_card_mul D id 6
    (fun l hl=>(sz l (de hl)).le)).trans (by rw [dn])
  let X:=(E.erase t).biUnion id
  let Y:=(E.erase s).biUnion id
  have sub:X∩Y⊆D.biUnion id∪(t∩s):=by
    intro p hp
    obtain ⟨px,py⟩:=mem_inter.mp hp
    obtain ⟨i,hi,pi⟩:=mem_biUnion.mp px
    obtain ⟨j,hj,pj⟩:=mem_biUnion.mp py
    by_cases his:i=s
    · by_cases jt:j=t
      · exact mem_union_right _ (mem_inter.mpr ⟨jt ▸ pj,his ▸ pi⟩)
      exact mem_union_left _ (mem_biUnion.mpr ⟨j,mem_erase.mpr
        ⟨(mem_erase.mp hj).1,mem_erase.mpr ⟨jt,mem_of_mem_erase hj⟩⟩,pj⟩)
    exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_erase.mpr ⟨his,hi⟩,pi⟩)
  have m:=(card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ub ((el t te).overlap (el s se) ts)))
  have u:(X∪Y).card≤27:=by
    refine (card_le_card (union_subset ?_ ?_)).trans nu.le
    · exact biUnion_subset.mpr fun l hl p hp=>mem_biUnion.mpr ⟨l,mem_of_mem_erase hl,hp⟩
    · exact biUnion_subset.mpr fun l hl p hp=>mem_biUnion.mpr ⟨l,mem_of_mem_erase hl,hp⟩
  have v:=card_union_add_card_inter X Y
  have nx:X.card=21+(t∩doubles E).card:=four_size te nu (sz t te)
  have ny:Y.card=21+(s∩doubles E).card:=four_size se nu (sz s se)
  have lx:=four_loc cx te (el t te) (sz t te) fx ne
  have ly:=(four_loc cy se (el s se) (sz s se) fy ne).1
  exact lx.2 (by omega)
end


section
variable {A a b t r:Finset Point} {x:Point}
    {B E:Finset (Finset Point)}

theorem clean_one (sa:a.card=7) (sb:b.card=7) (st:t.card=6) (sr:r.card=6)
    (at':¬ Disjoint a t) (bt:¬ Disjoint b t)
    (ar:¬ Disjoint a r) (br:¬ Disjoint b r)
    (big:23≤(a∪(b∪(t∪r))).card) :
    ∃p∈a∩b,p∈r:=by
  have ub:(b∪t).card≤12:=by
    have h:=card_union_add_card_inter b t
    have n:=card_pos.mpr (not_disjoint_iff_nonempty_inter.mp bt)
    omega
  have ua:(a∪(b∪t)).card≤18:=by
    have h:=card_union_add_card_inter a (b∪t)
    have n:=card_pos.mpr (not_disjoint_iff_nonempty_inter.mp at')
    have k:(a∩t).card≤(a∩(b∪t)).card :=
      card_le_card (inter_subset_inter Subset.rfl subset_union_right)
    omega
  have small:((a∪(b∪t))∩r).card≤1:=by
    have h:=card_union_add_card_inter (a∪(b∪t)) r
    rw [union_assoc,union_assoc] at h
    omega
  obtain ⟨p,hp⟩:=not_disjoint_iff_nonempty_inter.mp ar
  obtain ⟨q,hq⟩:=not_disjoint_iff_nonempty_inter.mp br
  obtain ⟨pa,pr⟩:=mem_inter.mp hp
  obtain ⟨qb,qr⟩:=mem_inter.mp hq
  have same:p=q:=card_le_one.mp small p (mem_inter.mpr ⟨mem_union_left _ pa,pr⟩)
    q (mem_inter.mpr ⟨mem_union_right _ (mem_union_left _ qb),qr⟩)
  exact ⟨p,mem_inter.mpr ⟨pa,same.symm ▸ qb⟩,pr⟩

theorem clean_meet (gc:IsGC 7 A) (xa:x∈A) (cov:IsCover A x B)
    (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (two:(B∩E).card=2) (ha:a∈B) (hb:b∈B) (ab:a≠b)
    (sa:a.card=7) (sb:b.card=7)
    (hit:∀l∈E,¬ Disjoint a l∧¬ Disjoint b l)
    (short:∀l∈B,l∉insert a (insert b (B∩E)) → l.card≤4) :
    ∃p∈a∩b,∀l∈B∩E,p∈l:=by
  let F:=insert a (insert b (B∩E))
  have fb:F⊆B:=insert_subset ha (insert_subset hb inter_subset_left)
  have ne (l) (s:l.card=7):l∉B∩E:=by
    intro h
    have:=sz l (mem_inter.mp h).2
    omega
  have n:F.card=4:=by
    unfold F
    rw [card_insert_of_notMem (by simp only [mem_insert,ab,ne a sa,or_self,not_false_eq_true]),
      card_insert_of_notMem (ne b sb),two]
  have part:B.biUnion id⊆F.biUnion id∪(B \ F).biUnion id:=by
    intro p hp
    obtain ⟨l,lb,pl⟩:=mem_biUnion.mp hp
    by_cases lf:l∈F
    · exact mem_union_left _ (mem_biUnion.mpr ⟨l,lf,pl⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨lb,lf⟩,pl⟩)
  have cost:=(card_le_card part).trans (card_union_le _ _)
  rw [cov.2.2,card_erase_of_mem xa,gc.1] at cost
  have few:((B \ F).biUnion id).card≤(B \ F).card*4 :=
    card_biUnion_le_card_mul _ _ _ (fun l hl=>short l (mem_sdiff.mp hl).1 (mem_sdiff.mp hl).2)
  rw [card_sdiff_of_subset fb,cov.1,n] at few
  have big:23≤(F.biUnion id).card:=by omega
  obtain ⟨t,r,tr,eq⟩:=card_eq_two.mp two
  have te:t∈E:=(mem_inter.mp (show t∈B∩E by rw [eq]; simp)).2
  have re:r∈E:=(mem_inter.mp (show r∈B∩E by rw [eq]; simp)).2
  have tl:=el t te
  have rl:=el r re
  have overlap:=tl.overlap rl tr
  unfold F at big
  rw [eq,biUnion_insert,biUnion_insert,biUnion_insert,singleton_biUnion] at big
  simp only [id_eq] at big
  obtain ⟨p,hp,pr⟩:=clean_one sa sb (sz t te) (sz r re) (hit t te).1 (hit t te).2
    (hit r re).1 (hit r re).2 big
  rw [union_comm t r] at big
  obtain ⟨q,hq,qt⟩:=clean_one sa sb (sz r re) (sz t te) (hit r re).1 (hit r re).2
    (hit t te).1 (hit t te).2 big
  have same:=card_le_one.mp ((cov.2.1 a ha).overlap (cov.2.1 b hb) ab) p hp q hq
  subst q
  refine ⟨p,hp,?_⟩
  rw [eq]
  simp [qt,pr]
end


section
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
end


section
variable {A Z a b t:Finset Point} {x:Point}
    {B C E:Finset (Finset Point)}
    {S:Point → Finset (Finset Point)}

theorem clean_none (gc:IsGC 7 A) (ne:E.card=5)
    (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (short:∀l,IsLine A l → l∉C → l∉E → l.card≤4)
    (zx:Z⊆A) (zs:Z.card=12) (cov:∀x∈Z,IsCover A x (S x))
    (clean:∀l∈C,l.card=7 → holes E l=0)
    (rare:∀l∈C,l.card=7 → (l∩Z).card≤1)
    (slack:20+(∑ t∈E,(t∩Z).card) < (E.biUnion id).card) :
    (Z.filter fun x=>(S x∩E).card=2∧(S x∩C).card=2 ∧
      (S x∩C.filter (fun l=>l.card=7)).card=2).card=0:=by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨xz,xe,xc,xl⟩:=mem_filter.mp hx
  let L:=C.filter fun l=>l.card=7
  have eq:S x∩L=S x∩C :=
    eq_of_subset_of_card_le (inter_subset_inter Subset.rfl (filter_subset ..)) (xc.trans_le xl.ge)
  obtain ⟨a,b,ab,h⟩:=card_eq_two.mp xc
  have la:a∈S x∩L:=by rw [eq,h]; simp
  have lb:b∈S x∩L:=by rw [eq,h]; simp
  obtain ⟨ha,al⟩:=mem_inter.mp la
  obtain ⟨hb,bl⟩:=mem_inter.mp lb
  obtain ⟨ac,sa⟩:=mem_filter.mp al
  obtain ⟨bc,sb⟩:=mem_filter.mp bl
  have hit (l) (hl:l∈L) (t) (te:t∈E):¬ Disjoint l t:=by
    intro d
    have zero:=clean l (mem_filter.mp hl).1 (mem_filter.mp hl).2
    have pos:0 < holes E l:=card_pos.mpr ⟨t,mem_filter.mpr ⟨te,d⟩⟩
    omega
  have sm (l) (hl:l∈S x) (no:l∉insert a (insert b (S x∩E))):l.card≤4:=by
    refine short l ((cov x xz).2.1 l hl) ?_ ?_
    · intro lc
      have m:=mem_inter.mpr ⟨hl,lc⟩
      rw [h] at m
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl <;> exact no (by simp)
    · exact fun le=>no (mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hl,le⟩)))
  obtain ⟨p,pa,common⟩:=clean_meet gc (zx xz) (cov x xz) el sz xe ha hb ab sa sb
    (fun t te=>⟨hit a al t te,hit b bl t te⟩) sm
  have tight:=clean_tight gc ne el sz zx zs ((cov x xz).2.1 a ha) ((cov x xz).2.1 b hb)
    ab sa sb (rare a ac sa) (rare b bc sb) inter_subset_right xe pa common
  omega
end


section
namespace XM
noncomputable section
def valency (L:Finset (Finset Point)) (x:Point):ℕ :=
  (L.filter fun l=>x∈l).card
end
end XM
namespace XM

theorem inc_family_bound {A U:Finset Point}
    {G:Finset (Finset (Finset Point))} (g:G.card=4)
    (sep:∀R∈G,∀Q∈G,R≠Q → Disjoint R Q)
    (apart:∀R∈G,∀Q∈G,R≠Q → Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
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
end XM
end


namespace XM
variable {A Z:Finset Point} {G:Finset (Finset (Finset Point))}
    {E:Finset (Finset Point)}

theorem ext_pairs_def (g:G.card=4)
    (good:∀R∈G,(∀l∈R,IsLine A l)∧R.card=5∧(R.biUnion id).card=30)
    (sep:∀R∈G,∀Q∈G,R≠Q → Disjoint R Q)
    (apart:∀R∈G,∀Q∈G,R≠Q → Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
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
end XM


namespace LowFive
variable {A Z a b t:Finset Point} {S:Point → Finset (Finset Point)} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
noncomputable def gap (E:Finset (Finset Point)) (a:Finset Point):ℕ :=
  (E.filter fun t=>Disjoint a t).card
end LowFive


namespace LowFive
variable {A Z a b t:Finset Point} {S:Point → Finset (Finset Point)} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}

theorem normal {l:Finset Point} (gc:IsGC 7 A) (cap:Capped A 7)
    (low:∀D:Finset (Finset Point),(∀t∈D,IsLine A t) → D.card≤4 →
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
    (low:∀D:Finset (Finset Point),(∀t∈D,IsLine A t) → D.card≤4 →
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
end LowFive


namespace LowFive
variable {A Z a b t:Finset Point} {S:Point → Finset (Finset Point)} {x:Point}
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
end LowFive


namespace LowFive
variable {A Z Y a b t:Finset Point} {x:Point} {S:Point → Finset (Finset Point)}
    {B C E F L:Finset (Finset Point)}

theorem selected_rest (el:∀t∈E,IsLine A t) (out:a∉E) (al:IsLine A a)
    (rare:(a∩Z).card≤1) :
    (a \ F.biUnion id).card≤(A \ (E.biUnion id∪Z)).card+1+(E \ F).card:=by
  let W:=(E \ F).biUnion fun t=>a∩t
  let Y:=A \ (E.biUnion id∪Z)
  have k:a \ F.biUnion id⊆Y∪(a∩Z)∪W:=by
    intro p hp
    obtain ⟨pa,no⟩:=mem_sdiff.mp hp
    by_cases pz:p∈Z
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨pa,pz⟩))
    by_cases pu:p∈E.biUnion id
    · obtain ⟨t,te,pt⟩:=mem_biUnion.mp pu
      have tf:t∉F:=fun h=>no (mem_biUnion.mpr ⟨t,h,pt⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨te,tf⟩,mem_inter.mpr ⟨pa,pt⟩⟩)
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨al.sub pa,fun h =>
      (mem_union.mp h).elim pu pz⟩))
  have w:W.card≤(E \ F).card:=by
    have b (t) (ht:t∈E \ F):(a∩t).card≤1 :=
      al.overlap (el t (mem_sdiff.mp ht).1) (fun h=>out (h.symm ▸ (mem_sdiff.mp ht).1))
    have u:=card_biUnion_le.trans (sum_le_sum b)
    rw [sum_const,smul_eq_mul,mul_one] at u
    exact u
  exact ((card_le_card k).trans (card_union_le _ _)).trans
    (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add_left rare _)) w)
end LowFive


namespace LowFive
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point → Finset (Finset Point)}

theorem tiny_full (gc:IsGC 7 A)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (short:∀l,IsLine A l → l∉C → l∉E → l.card≤4)
    (zx:Z⊆A) (cov:∀x∈Z,IsCover A x (S x))
    (unique:∀l∈C,l.card≠7 → (Z.filter fun x=>l∈S x).card≤1)
    (rare:∀l∈C,l.card=7 → (l∩Z).card≤1)
    (tiny:(A \ (E.biUnion id∪Z)).card≤2)
    {y:Point} (xz:x∈Z) (yz:y∈Z)
    (te:t∈E) (fx:S x∩E=E.erase t) (fy:E.erase t⊆S y):x=y:=by
  by_contra xy
  let F:=E.erase t
  have fx':F=S x∩F:=(inter_eq_right.mpr (show F⊆S x by
    unfold F
    rw [← fx]
    exact inter_subset_left)).symm
  have fy':F=S y∩F:=(inter_eq_right.mpr fy).symm
  have nf:F.card=4:=by unfold F; rw [card_erase_of_mem te,ne]
  have ub:(F.biUnion id).card≤24:=(card_biUnion_le_card_mul F id 6
    (fun l hl=>(sz l (mem_erase.mp hl).2).le)).trans (by rw [nf])
  obtain ⟨l,hl,lf,big⟩:=four_share gc (zx xz) (zx yz) xy (cov x xz) (cov y yz)
    fx' fy' nf ub
  obtain ⟨lx,ly⟩:=mem_inter.mp hl
  have le:l∉E:=fun e=>lf (by unfold F; rw [← fx]; exact mem_inter.mpr ⟨lx,e⟩)
  have lc:l∈C:=by
    by_contra bad
    have k:=(card_le_card (show l \ F.biUnion id⊆l from sdiff_subset)).trans
      (short l ((cov x xz).2.1 l lx) bad le)
    omega
  have seven:l.card=7:=by
    by_contra bad
    exact xy (card_le_one.mp (unique l lc bad) x (mem_filter.mpr ⟨xz,lx⟩)
      y (mem_filter.mpr ⟨yz,ly⟩))
  have cost:=selected_rest (F:=F) el le ((cov x xz).2.1 _ lx) (rare l lc seven)
  rw [card_sdiff_of_subset (show F⊆E from erase_subset ..),nf,ne] at cost
  omega

theorem mark_away (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (ne:E.card=5) (tiny:(A \ (E.biUnion id∪Z)).card≤2)
    (al:IsLine A a) (sa:a.card=7) (rare:(a∩Z).card≤1)
    (te:t∈E) (dis:Disjoint a t) (xz:x∈Z) (xa:x∈a) :
    x∉E.biUnion id:=by
  intro xu
  have sub:a⊆a∩E.biUnion id∪(A \ (E.biUnion id∪Z)):=by
    intro p hp
    by_cases pu:p∈E.biUnion id
    · exact mem_union_left _ (mem_inter.mpr ⟨hp,pu⟩)
    apply mem_union_right
    refine mem_sdiff.mpr ⟨al.sub hp,fun h=>?_⟩
    have pz:=(mem_union.mp h).resolve_left pu
    exact pu ((card_le_one.mp rare x (mem_inter.mpr ⟨xa,xz⟩) p (mem_inter.mpr ⟨hp,pz⟩)) ▸ xu)
  have sub':a∩E.biUnion id⊆(E.erase t).biUnion (fun l=>a∩l):=by
    intro p hp
    obtain ⟨pa,pu⟩:=mem_inter.mp hp
    obtain ⟨l,le,pl⟩:=mem_biUnion.mp pu
    exact mem_biUnion.mpr ⟨l,mem_erase.mpr
      ⟨fun e=>disjoint_left.mp dis pa (e ▸ pl),le⟩,mem_inter.mpr ⟨pa,pl⟩⟩
  have h (l) (hl:l∈E.erase t):(a∩l).card≤1:=by
    have le:=mem_of_mem_erase hl
    have:=sz l le
    exact al.overlap (el l le) (by intro e; subst l; omega)
  have b:=(card_le_card sub').trans (card_biUnion_le_card_mul _ _ _ h)
  rw [card_erase_of_mem te,ne] at b
  have k:=(card_le_card sub).trans (card_union_le _ _)
  omega

theorem H_not_paid (gc:IsGC 7 A)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27)
    (short:∀l,IsLine A l → l∉C → l∉E → l.card≤4)
    (zx:Z⊆A) (cov:∀x∈Z,IsCover A x (S x))
    (unique:∀l∈C,l.card≠7 → (Z.filter fun x=>l∈S x).card≤1)
    (rare:∀l∈C,l.card=7 → (l∩Z).card≤1)
    (tiny:(A \ (E.biUnion id∪Z)).card≤2)
    (lim:(Z.filter fun x=>E⊆S x).card≤1)
    (al:IsLine A a) (ac:a∈C) (sa:a.card=7) (te:t∈E) (dis:Disjoint a t) :
    (Z.filter fun x=>4≤(S x∩E).card∧¬ (a∈S x∧t∈S x)).card≤1:=by
  let H:=Z.filter fun x=>4≤(S x∩E).card∧¬ (a∈S x∧t∈S x)
  have group (x) (hx:x∈H) (n:¬ E⊆S x) :
      ∃r∈E,S x∩E=E.erase r:=by
    obtain ⟨r,re,rs⟩:=not_subset.mp n
    refine ⟨r,re,eq_of_subset_of_card_le ?_ ?_⟩
    · intro l hl
      obtain ⟨ls,le⟩:=mem_inter.mp hl
      exact mem_erase.mpr ⟨fun e=>rs (e ▸ ls),le⟩
    rw [card_erase_of_mem re,ne]
    exact (mem_filter.mp hx).2.1
  have miss (x) (hx:x∈H) (xu:x∈E.biUnion id):t∉S x:=by
    intro tx
    obtain ⟨xz,_,no⟩:=mem_filter.mp hx
    have ax:a∉S x:=fun h=>no ⟨h,tx⟩
    have top:=sparse_inter_erase al (cov x xz).2.1 ax tx dis
    rw [(cov x xz).1,(cov x xz).2.2] at top
    refine mark_away el sz ne tiny al sa (rare a ac sa) te dis xz ?_ xu
    by_contra bad
    have sub:a⊆A.erase x:=fun z hz=>mem_erase.mpr
      ⟨fun e=>bad (e ▸ hz),al.sub hz⟩
    rw [inter_eq_left.mpr sub] at top
    omega
  apply card_le_one.mpr
  intro x hx y hy
  have xz:=(mem_filter.mp hx).1
  have yz:=(mem_filter.mp hy).1
  have uniq:=fun {x y} (xz:x∈Z) (yz:y∈Z) {l} (le:l∈E) =>
    tiny_full gc ne el sz short zx cov unique rare tiny xz yz le
  by_cases ex:E⊆S x
  · by_cases ey:E⊆S y
    · exact card_le_one.mp lim x (mem_filter.mpr ⟨xz,ex⟩) y (mem_filter.mpr ⟨yz,ey⟩)
    obtain ⟨r,re,fy⟩:=group y hy ey
    exact (uniq yz xz re fy ((erase_subset ..).trans ex)).symm
  obtain ⟨r,re,fx⟩:=group x hx ex
  by_cases ey:E⊆S y
  · exact uniq xz yz re fx ((erase_subset ..).trans ey)
  obtain ⟨s,se,fy⟩:=group y hy ey
  by_cases rs:r=s
  · subst s
    exact uniq xz yz re fx (by rw [← fy]; exact inter_subset_left)
  have xr:=sparse_marked_geo ne el sz nu (cov x xz) (cov y yz) re se rs fx fy
  have ys:=sparse_marked_geo ne el sz nu (cov y yz) (cov x xz) se re (Ne.symm rs) fy fx
  have tr:t=r:=by
    by_contra h
    apply miss x hx (mem_biUnion.mpr ⟨r,re,xr⟩)
    exact (mem_inter.mp (show t∈S x∩E by rw [fx]; exact mem_erase.mpr ⟨h,te⟩)).1
  subst r
  exact (miss y hy (mem_biUnion.mpr ⟨s,se,ys⟩)
    (mem_inter.mp (show t∈S y∩E by rw [fy]; exact mem_erase.mpr ⟨rs,te⟩)).1).elim
end LowFive


namespace LowFive
variable {A Z Y a b t:Finset Point} {x:Point} {S:Point → Finset (Finset Point)}
    {B C E F L:Finset (Finset Point)}

theorem selected_holes (gc:IsGC 7 A) (cap:Capped A 7)
    (sz:∀l∈E,l.card=6)
    (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l → l∉C → l∉E → l.card≤4)
    (xa:x∈A) (cov:IsCover A x B) {k:ℕ}
    (lo:(B∩E).card*5+k≤((B∩E).biUnion id).card) :
    35+k*(B∩C).card ≤
      ((B∩E).biUnion id).card+(B \ E).card*4+2*(B∩C).card +
      (B∩C.filter (fun l=>l.card=7)).card+∑ l∈B∩C,holes (B∩E) l:=by
  let Y:=(B∩E).biUnion id
  have sub:B.biUnion id⊆Y∪(B \ E).biUnion (fun l=>l \ Y):=by
    intro p hp
    by_cases py:p∈Y
    · exact mem_union_left _ py
    obtain ⟨l,lb,pl⟩:=mem_biUnion.mp hp
    have le:l∉E:=fun h=>py (mem_biUnion.mpr ⟨l,mem_inter.mpr ⟨lb,h⟩,pl⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨lb,le⟩,mem_sdiff.mpr ⟨pl,py⟩⟩)
  have full:=(card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  rw [cov.2.2,card_erase_of_mem xa,gc.1] at full
  have per (l) (hl:l∈B \ E) :
      (l \ Y).card+k*(if l∈C then 1 else 0) ≤
        4+2*(if l∈C then 1 else 0) +
        (if l∈C.filter (fun t=>t.card=7) then 1 else 0) +
        (if l∈C then holes (B∩E) l else 0):=by
    have il:=cov.2.1 l (mem_sdiff.mp hl).1
    by_cases lc:l∈C
    · have upper:=holes_ub (fun t (ht:t∈B∩E)=>sz _ (mem_inter.mp ht).2) Subset.rfl l
      have h:=card_sdiff_add_card_inter Y l
      rw [inter_comm] at h
      have h':=card_sdiff_add_card_inter l Y
      have m:=il.le cap
      change (Y \ l).card≤_ at upper
      change _≤ Y.card at lo
      simp [lc]
      split <;> omega
    · have size:=short l il lc (mem_sdiff.mp hl).2
      have hi:(l \ Y).card≤ l.card:=card_le_card sdiff_subset
      simp [lc]
      omega
  have ag:=sum_le_sum per
  have eq (D:Finset (Finset Point)) (h:D⊆C):(B \ E)∩D=B∩D:=by
    ext l
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun w=>⟨w.1.1,w.2⟩,fun w=>⟨⟨w.1,fun e=>out l e (h w.2)⟩,w.2⟩⟩
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,
    eq C Subset.rfl,eq _ (filter_subset (fun t=>t.card=7) C),sum_const,smul_eq_mul,mul_one] at ag
  change 35+_≤ Y.card+_+_+_+_
  omega

theorem selected_k (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27)
    (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l → l∉C → l∉E → l.card≤4)
    (xa:x∈A) (cov:IsCover A x B) (small:(B∩E).card≤3) :
    let u:=(B∩E).card
    let c:=(B∩C).card
    let s:=(B∩C.filter (fun l=>l.card=7)).card
    let d:=∑ l∈B∩C,holes (B∩E) l
    3≤ c+s+d∧(u=3 → c+1≤ s+d∧x∈E.biUnion id) ∧
      (u=2 → 3≤ s+d∨4≤ c+s+d):=by
  let Y:=(B∩E).biUnion id
  intro u c s d
  have size:=card_sdiff_add_card_inter B E
  rw [cov.1] at size
  change (B \ E).card+u=7 at size
  have ub:Y.card≤ u*6:=card_biUnion_le_card_mul _ _ _
    (fun t ht=>(sz t (mem_inter.mp ht).2).le)
  have lo (k:ℕ) (h:u*5+k≤ Y.card) :
      35+k*c≤ Y.card+(B \ E).card*4+2*c+s+d :=
    selected_holes gc cap sz out short xa cov h
  have pos:0 < c:=by
    have w:=repeat_weight cap sz short cov
    have le:(B∩(E \ C)).card≤3 :=
      (card_le_card (inter_subset_inter Subset.rfl sdiff_subset)).trans small
    have full:(B.biUnion id).card≤∑ l∈B,l.card:=card_biUnion_le
    rw [cov.2.2,card_erase_of_mem xa,gc.1] at full
    unfold c
    omega
  change u≤3 at small
  by_cases three:u=3
  · obtain ⟨xu,n⟩:=union_grid cov ne el sz nu three
    change 18≤ Y.card at n
    have h:=lo 3 (by omega)
    exact ⟨by omega,fun _=>⟨by omega,xu⟩,by omega⟩
  by_cases two:u=2
  · have y:11≤ Y.card:=by
      obtain ⟨a,b,ab,eq⟩:=card_eq_two.mp (show (B∩E).card=2 from two)
      have ae:a∈E:=(mem_inter.mp (show a∈B∩E by rw [eq]; simp)).2
      have be:b∈E:=(mem_inter.mp (show b∈B∩E by rw [eq]; simp)).2
      have hit:=(el a ae).overlap (el b be) ab
      have w:=card_union_add_card_inter a b
      rw [sz a ae,sz b be] at w
      change 11≤((B∩E).biUnion id).card
      rw [eq,biUnion_insert,singleton_biUnion,id_eq,id_eq]
      omega
    by_cases good:12≤ Y.card
    · have h:=lo 2 (by omega)
      exact ⟨by omega,by omega,by omega⟩
    have h:=lo 1 (by omega)
    exact ⟨by omega,by omega,by omega⟩
  have low:u*5≤ Y.card:=by
    by_cases zero:u=0
    · omega
    obtain ⟨t,ht⟩:=card_pos.mp (show 0 < (B∩E).card from Nat.pos_of_ne_zero zero)
    have sub:t⊆Y:=fun p hp=>mem_biUnion.mpr ⟨t,ht,hp⟩
    have y:=card_le_card sub
    rw [sz t (mem_inter.mp ht).2] at y
    omega
  have h:=lo 0 (by omega)
  exact ⟨by omega,by omega,by omega⟩
end LowFive


section
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point → Finset (Finset Point)}

theorem union_cross_grid (cov:IsCover A x B)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (size:((B∩E).biUnion id).card≤11)
    (nu:(E.biUnion id).card=27) (mid:(B∩E).card=2) :
    let U:=E.biUnion id
    let W:=(U \ (B∩E).biUnion id).erase x
    x∈U∧W⊆(E \ B).biUnion id ∧
      ∀t∈E \ B,(t∩W).card=7 - (B∩E).card ∧
        t∩(B \ E).biUnion id=t∩W ∧
        ∀l∈E \ B,t≠l → Disjoint (t∩W) (l∩W):=by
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
  change Y.card≤11 at size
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
  have num:(E \ B).card*(7 - u)=15:=by
    rw [ue]
    unfold u; rw [mid]
  have rem:(U \ Y).card=27 - Y.card:=(card_sdiff_of_subset included).trans (by rw [show U.card=27 from nu])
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
  refine ⟨xn,wd,?_⟩
  intro t ht
  obtain ⟨size,dis⟩:=repeat_uniform wd m bound' ht
  exact ⟨size,(eq_of_subset_of_card_le (inter_subset_inter Subset.rfl wk)
    ((bound t ht).trans size.ge)).symm,dis⟩
end


section
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point → Finset (Finset Point)}

theorem union_local_all (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27)
    (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l → l∉C → l∉E → l.card≤4)
    (clean:∀l∈C,l.card=7 → holes E l=0)
    (xa:x∈A) (cov:IsCover A x B)
    (small:(B∩E).card≤3)
    (cheap:(∑ l∈B∩C,holes E l) < 2) :
    3≤(B∩C).card∨(2≤(B∩C).card∧(B∩E).card=2 ∧
      ((B∩E).biUnion id).card≤11):=by
  let L:=C.filter (fun l=>l.card=7)
  let c:=(B∩C).card
  let s:=(B∩L).card
  let d:=∑ l∈B∩C,holes E l
  have sub:B∩L⊆B∩C:=inter_subset_inter Subset.rfl (filter_subset ..)
  have sc:s≤ c:=card_le_card sub
  have dd:d≤1:=Nat.le_of_lt_succ cheap
  have sat (e:s=c):d=0:=by
    have eq:=eq_of_subset_of_card_le sub e.ge
    unfold d
    rw [← eq]
    exact sum_eq_zero (fun l hl=>clean l (mem_filter.mp (mem_inter.mp hl).2).1
      (mem_filter.mp (mem_inter.mp hl).2).2)
  have bound:=union_cost gc cap ne el sz nu out short xa cov small
  have low:3≤ c+s+d:=bound.1
  by_cases big:3≤ c
  · exact Or.inl big
  have two:c=2:=by
    by_cases e:s=c
    · have:=sat e
      omega
    omega
  have w:s+d≤2:=by
    by_cases e:s=c
    · have:=sat e
      omega
    omega
  have middle:2≤(B∩E).card:=by
    by_contra! bad
    by_cases zero:(B∩E).card=0
    · have full:(B.biUnion id).card≤∑ l∈B,l.card:=card_biUnion_le
      rw [cov.2.2,card_erase_of_mem xa,gc.1] at full
      have weight:=repeat_weight cap sz short cov
      have le:(B∩(E \ C)).card≤(B∩E).card :=
        card_le_card (inter_subset_inter Subset.rfl sdiff_subset)
      change _≤28+3*c+_ at weight
      omega
    have one:(B∩E).card=1:=by omega
    have hi:((B∩E).biUnion id).card=6:=by
      obtain ⟨t,eq⟩:=card_eq_one.mp one
      have te:t∈E:=(mem_inter.mp (show t∈B∩E by rw [eq]; simp)).2
      rw [eq,singleton_biUnion,id_eq,sz t te]
    have k:=holes_cost gc cap sz out short xa cov (k:=1) (by omega)
    have b:=card_sdiff_add_card_inter B E
    rw [cov.1] at b
    change 35+1*c≤_+_+2*c+s+d at k
    omega
  have u:(B∩E).card=2:=by
    by_contra no
    have k:c+1≤ s+d:=(bound.2.1 (by omega)).1
    omega
  refine Or.inr ⟨two.ge,u,?_⟩
  by_contra! large
  have k:=holes_cost gc cap sz out short xa cov (k:=2) (by omega)
  have hi:((B∩E).biUnion id).card≤12 :=
    (card_biUnion_le_card_mul _ _ 6 (fun t ht=>(sz t (mem_inter.mp ht).2).le)).trans (by rw [u])
  have b:=card_sdiff_add_card_inter B E
  rw [cov.1] at b
  change 35+2*c≤_+_+2*c+s+d at k
  omega
end


namespace LowFive
variable {A Z Y a b t:Finset Point} {x:Point} {S:Point → Finset (Finset Point)}
    {B C E F L:Finset (Finset Point)}

theorem selected_sparse (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27) (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l → l∉C → l∉E → l.card≤4)
    (xa:x∈A) (cov:IsCover A x B)
    (clean:∀l∈B∩C,l.card=7 → holes (B∩E) l=0)
    (no:(B∩E).card=2 → (B∩C).card=2 →
      (B∩C.filter (fun l=>l.card=7)).card≠2)
    (low:(B∩E).card≤3) :
    let d:=∑ l∈B∩C,holes (B∩E) l
    let c:=(B∩C).card
    3≤ c+d∧1≤ c∧(c=1 → (B∩E).card=3):=by
  intro d c
  let L:=C.filter fun l=>l.card=7
  let s:=(B∩L).card
  let u:=(B∩E).card
  have sub:B∩L⊆B∩C:=inter_subset_inter Subset.rfl (filter_subset ..)
  have sc:s≤ c:=card_le_card sub
  have eq (h:s=c):d=0:=by
    have t:=eq_of_subset_of_card_le sub h.ge
    unfold d
    rw [← t]
    exact sum_eq_zero fun l hl=>clean l (sub hl)
      (mem_filter.mp (mem_inter.mp hl).2).2
  have k:=selected_k gc cap ne el sz nu out short xa cov low
  change 3≤ c+s+d∧(u=3 → c+1≤ s+d∧x∈E.biUnion id) ∧
    (u=2 → 3≤ s+d∨4≤ c+s+d) at k
  change u≤3 at low
  by_cases three:u=3
  · obtain ⟨b,xu⟩:=k.2.1 three
    change _∧_∧(c=1 → u=3)
    by_cases h:s=c
    · have:=eq h
      omega
    omega
  have mass (t) (ht:t∈B):t.card≤4+2*(if t∈C then 1 else 0) +
      2*(if t∈E then 1 else 0)+(if t∈L then 1 else 0):=by
    have h:=cov.2.1 t ht
    have:=h.le cap
    have he:=sz t
    have hs:=short t h
    simp only [L,mem_filter]
    split_ifs <;> grind
  have agg:=sum_le_sum mass
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,
    sum_const,smul_eq_mul,mul_one,cov.1] at agg
  have n:(B.biUnion id).card=35:=by rw [cov.2.2,card_erase_of_mem xa,gc.1]
  have total:(B.biUnion id).card≤∑ t∈B,t.card:=card_biUnion_le
  have e:7≤2*c+2*u+s:=by
    change _≤28+2*c+2*u+s at agg
    omega
  have c2:2≤ c:=by
    by_cases same:s=c
    · have:=eq same
      omega
    omega
  change _∧_∧(c=1 → u=3)
  have one (h:u=1):5≤ c+s+d:=by
    obtain ⟨a,ha⟩:=card_eq_one.mp h
    have m:((B∩E).biUnion id).card=6:=by
      rw [ha,singleton_biUnion,id_eq]
      exact sz a (mem_inter.mp (show a∈B∩E by rw [ha]; simp)).2
    have r:=card_sdiff_add_card_inter B E
    rw [cov.1] at r
    change _+u=_ at r
    have v:=selected_holes gc cap sz out short xa cov (k:=1)
      (by rw [m]; change u*5+1≤6; omega)
    rw [m] at v
    change 35+1*c≤6+_*4+2*c+s+d at v
    omega
  have nt:u=2 → c=2 → s≠2:=no
  omega
end LowFive


namespace LowFive
variable {A Z Y a b t:Finset Point} {x:Point} {S:Point → Finset (Finset Point)}
    {B C E F L:Finset (Finset Point)}

theorem selected_none (gc:IsGC 7 A) (ne:E.card=5)
    (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (short:∀l,IsLine A l → l∉C → l∉E → l.card≤4)
    (zx:Z⊆A) (zs:Z.card=12) (cov:∀x∈Z,IsCover A x (S x))
    (xz:x∈Z) (clean:∀l∈S x∩C,l.card=7 → holes (S x∩E) l=0)
    (rare:∀l∈C,l.card=7 → (l∩Z).card≤1)
    (slack:20+(∑ t∈E,(t∩Z).card) < (E.biUnion id).card) :
    (S x∩E).card=2 → (S x∩C).card=2 →
    (S x∩C.filter (fun l=>l.card=7)).card≠2:=by
  intro xe xc xl
  let L:=C.filter fun l=>l.card=7
  have eq:S x∩L=S x∩C :=
    eq_of_subset_of_card_le (inter_subset_inter Subset.rfl (filter_subset ..)) (xc.trans_le xl.ge)
  obtain ⟨a,b,ab,h⟩:=card_eq_two.mp xc
  have la:a∈S x∩L:=by rw [eq,h]; simp
  have lb:b∈S x∩L:=by rw [eq,h]; simp
  obtain ⟨ha,al⟩:=mem_inter.mp la
  obtain ⟨hb,bl⟩:=mem_inter.mp lb
  obtain ⟨ac,sa⟩:=mem_filter.mp al
  obtain ⟨bc,sb⟩:=mem_filter.mp bl
  have hit (l) (ls:l∈S x) (hl:l∈L) (t) (te:t∈S x∩E):¬ Disjoint l t:=by
    intro d
    have zero:=clean l (mem_inter.mpr ⟨ls,(mem_filter.mp hl).1⟩) (mem_filter.mp hl).2
    have pos:0 < holes (S x∩E) l:=card_pos.mpr ⟨t,mem_filter.mpr ⟨te,d⟩⟩
    omega
  have sm (l) (hl:l∈S x) (no:l∉insert a (insert b (S x∩E))):l.card≤4:=by
    refine short l ((cov x xz).2.1 l hl) ?_ ?_
    · intro lc
      have m:=mem_inter.mpr ⟨hl,lc⟩
      rw [h] at m
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl <;> exact no (by simp)
    · exact fun le=>no (mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hl,le⟩)))
  have same:S x∩(S x∩E)=S x∩E:=inter_eq_right.mpr inter_subset_left
  obtain ⟨p,pa,common⟩:=clean_meet gc (zx xz) (cov x xz)
    (fun t (ht:t∈S x∩E)=>el t (mem_inter.mp ht).2)
    (fun t ht=>sz t (mem_inter.mp ht).2) (by rw [same,xe]) ha hb ab sa sb
    (fun t te=>⟨hit a ha al t te,hit b hb bl t te⟩) (by rw [same]; exact sm)
  rw [same] at common
  have tight:=clean_tight gc ne el sz zx zs ((cov x xz).2.1 a ha) ((cov x xz).2.1 b hb)
    ab sa sb (rare a ac sa) (rare b bc sb) inter_subset_right xe pa common
  omega
end LowFive


namespace LowFive
variable {A Z Y a b t:Finset Point} {x:Point} {S:Point → Finset (Finset Point)}
    {B C E F L:Finset (Finset Point)}

theorem two_tax
    (ne:E.card=5) (q:(∑ r∈E,(r∩Z).card)=6)
    (six:(E.biUnion id∩Z).card=6)
    (al:IsLine A a) (bl:IsLine A b) (ab:a≠b)
    (az:a⊆Z) (bz:b⊆Z) (ac:a∈C) (bc:b∈C)
    (few:((C ×ˢ E).filter fun p=>Disjoint p.1 p.2).card≤2):False:=by
  let W:=E.biUnion id∩Z
  have ub (l:Finset Point) (lz:l⊆Z) :
      5≤(l∩W).card+holes E l:=by
    have per (r) (re:r∈E):1≤(r∩(l∩W)).card+(if Disjoint l r then 1 else 0):=by
      split
      · omega
      rename_i n
      obtain ⟨x,h⟩:=not_disjoint_iff_nonempty_inter.mp n
      obtain ⟨xl,xr⟩:=mem_inter.mp h
      exact Nat.le_add_right_of_le (card_pos.mpr ⟨x,mem_inter.mpr ⟨xr,mem_inter.mpr
        ⟨xl,mem_inter.mpr ⟨mem_biUnion.mpr ⟨r,re,xr⟩,lz xl⟩⟩⟩⟩)
    have c:=sum_le_sum per
    rw [sum_const,smul_eq_mul,mul_one,ne,sum_add_distrib,← card_filter] at c
    have each (r) (re:r∈E) :
        (r∩(l∩W)).card+(r∩(W \ l)).card≤(r∩Z).card:=by
      rw [← card_union_of_disjoint (disjoint_left.mpr (fun x hx hy =>
        (mem_sdiff.mp (mem_inter.mp hy).2).2 (mem_inter.mp (mem_inter.mp hx).2).1))]
      apply card_le_card
      exact union_subset (inter_subset_inter Subset.rfl (inter_subset_left.trans lz))
        (inter_subset_inter Subset.rfl (sdiff_subset.trans inter_subset_right))
    have h:=sum_le_sum each
    rw [sum_add_distrib,q] at h
    have k:(W \ l).card≤∑ r∈E,(r∩(W \ l)).card:=by
      refine (card_le_card ?_).trans card_biUnion_le
      intro x hx
      obtain ⟨r,re,xr⟩:=mem_biUnion.mp (mem_inter.mp (mem_sdiff.mp hx).1).1
      exact mem_biUnion.mpr ⟨r,re,mem_inter.mpr ⟨xr,hx⟩⟩
    have m:=card_sdiff_add_card_inter W l
    rw [inter_comm] at m
    change W.card=6 at six
    unfold holes
    omega
  let D:=fun l:Finset Point=>({l}:Finset _) ×ˢ (E.filter fun t=>Disjoint l t)
  have sub (l) (lc:l∈C):D l⊆(C ×ˢ E).filter fun p=>Disjoint p.1 p.2:=by
    rintro ⟨r,t⟩ h
    obtain ⟨rl,te⟩:=mem_product.mp h
    obtain rfl:=mem_singleton.mp rl
    exact mem_filter.mpr ⟨mem_product.mpr ⟨lc,(mem_filter.mp te).1⟩,(mem_filter.mp te).2⟩
  have dj:Disjoint (D a) (D b):=disjoint_left.mpr fun x ha hb =>
    ab ((mem_singleton.mp (mem_product.mp ha).1).symm.trans (mem_singleton.mp (mem_product.mp hb).1))
  have n:=(card_le_card (union_subset (sub a ac) (sub b bc))).trans few
  rw [card_union_of_disjoint dj] at n
  simp only [D,card_product,card_singleton,one_mul] at n
  have u:=ub a az
  have v:=ub b bz
  unfold holes at u v
  have m:=card_union_add_card_inter (a∩W) (b∩W)
  have p:=card_le_card (union_subset (show a∩W⊆W from inter_subset_right)
    (show b∩W⊆W from inter_subset_right))
  have o:=(card_le_card (inter_subset_inter (show a∩W⊆a from inter_subset_left)
    (show b∩W⊆b from inter_subset_left))).trans (al.overlap bl ab)
  change W.card=6 at six
  omega
end LowFive


namespace LowFive
variable {A Z Y a b t:Finset Point} {x:Point} {S:Point → Finset (Finset Point)}
    {B C E F L:Finset (Finset Point)}

theorem double_tight (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27) (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l → l∉C → l∉E → l.card≤4)
    (zx:Z⊆A) (zs:Z.card=12) (cov:∀x∈Z,IsCover A x (S x))
    (pairs:((C ×ˢ E).filter fun p=>Disjoint p.1 p.2).card+(∑ t∈E,(t∩Z).card)≤10)
    (unique:∀l∈C,l.card≠7 → (Z.filter fun x=>l∈S x).card≤1)
    (rare:∀l∈C,l.card=7 → (l∩Z).card≤1)
    (q:(∑ r∈E,(r∩Z).card)=6)
    (ac:a∈C) (sa:a.card=7) (te:t∈E) (dj:Disjoint a t)
    (al:IsLine A a) (be:b∈E) (db:Disjoint a b) (bt:b≠t)
    (sole:∀l∈C,l.card=7 → ∀r∈E,Disjoint l r → l=a)
    (price:(Z.filter fun x=>a∈S x).card≤5) :
    (((C.erase a) ×ˢ E).filter fun p=>Disjoint p.1 p.2).card≤2 ∧
    21≤(∑ x∈Z,(S x∩C).card) ∧
    ((∑ x∈Z,(S x∩C).card)≤21 → (Z.filter fun x=>a∈S x).card=5 ∧
      ∀x∈Z,a∈S x → (S x∩C).card≤1):=by
  let H:=a∩Z
  let J:=Z.filter fun x=>a∈S x
  let F:=C.erase a
  have subsid:((F ×ˢ E).filter fun p=>Disjoint p.1 p.2).card≤2:=by
    let R:=(C ×ˢ E).filter fun p=>Disjoint p.1 p.2
    have ss:((F ×ˢ E).filter fun p=>Disjoint p.1 p.2)⊆(R.erase (a,t)).erase (a,b):=by
      rintro ⟨l,u⟩ h
      obtain ⟨hl,d⟩:=mem_filter.mp h
      obtain ⟨lf,ue⟩:=mem_product.mp hl
      obtain ⟨n,lc⟩:=mem_erase.mp lf
      refine mem_erase.mpr ⟨fun e=>n (congrArg Prod.fst e),?_⟩
      exact mem_erase.mpr ⟨fun e=>n (congrArg Prod.fst e),
        mem_filter.mpr ⟨mem_product.mpr ⟨lc,ue⟩,d⟩⟩
    have k:=card_le_card ss
    have r:R.card≤4:=by unfold R; omega
    have h:(a,b)∈R.erase (a,t):=mem_erase.mpr ⟨fun e=>bt (congrArg Prod.snd e),mem_filter.mpr ⟨mem_product.mpr ⟨ac,be⟩,db⟩⟩
    rw [card_erase_of_mem h,card_erase_of_mem (mem_filter.mpr ⟨mem_product.mpr ⟨ac,te⟩,dj⟩)] at k
    unfold R at r
    omega
  have budget:=holes_sum_cap subsid (Z:=Z) (S:=S) (by
    intro l lf h
    obtain ⟨n,lc⟩:=mem_erase.mp lf
    obtain ⟨u,hu⟩:=card_pos.mp h
    exact unique l lc (fun seven=>n (sole l lc seven u (mem_filter.mp hu).1
      (mem_filter.mp hu).2)))
  let D:=Z.filter fun x=>a∈S x∧2≤(S x∩C).card
  have each (x) (hx:x∈Z) :
      3+(if x∈D then 1 else 0)≤(S x∩C).card+(∑ l∈S x∩F,holes E l) +
        2*(if x∈J then 1 else 0)+3*(if x∈H then 1 else 0):=by
    by_cases p:a∈S x
    · have pos:0 < (S x∩C).card:=card_pos.mpr ⟨a,mem_inter.mpr ⟨p,ac⟩⟩
      rw [if_pos (show x∈J from mem_filter.mpr ⟨hx,p⟩)]
      split
      · rename_i h; have z:=(mem_filter.mp h).2.2; omega
      omega
    rw [if_neg (show x∉D from fun h=>p (mem_filter.mp h).2.1)]
    by_cases large:4≤(S x∩E).card
    · have both:t∈S x∨b∈S x:=by
        by_contra! no
        have sub:S x∩E⊆(E.erase t).erase b:=by
          intro l hl
          obtain ⟨ls,le⟩:=mem_inter.mp hl
          exact mem_erase.mpr ⟨fun e=>no.2 (e ▸ ls),mem_erase.mpr ⟨fun e=>no.1 (e ▸ ls),le⟩⟩
        have k:=card_le_card sub
        rw [card_erase_of_mem (mem_erase.mpr ⟨bt,be⟩),card_erase_of_mem te,ne] at k
        omega
      have xa:x∈a:=by
        by_contra bad
        have apply' (r) (rs:r∈S x) (d:Disjoint a r):False:=by
          have top:=sparse_inter_erase al (cov x hx).2.1 p rs d
          rw [(cov x hx).1,(cov x hx).2.2] at top
          have sub:a⊆A.erase x:=fun z hz=>mem_erase.mpr
            ⟨fun e=>bad (e ▸ hz),al.sub hz⟩
          rw [inter_eq_left.mpr sub] at top
          omega
        exact both.elim (fun h=>apply' _ h dj) (fun h=>apply' _ h db)
      rw [if_pos (show x∈H from mem_inter.mpr ⟨xa,hx⟩)]
      omega
    have clean (l) (hl:l∈S x∩C) (s:l.card=7):holes (S x∩E) l=0:=by
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro r hr
      obtain ⟨rm,d⟩:=mem_filter.mp hr
      have la:=sole l (mem_inter.mp hl).2 s r (mem_inter.mp rm).2 d
      exact p (la ▸ (mem_inter.mp hl).1)
    have n:=selected_none gc ne el sz short zx zs cov hx clean rare (by omega)
    have k:=(selected_sparse gc cap ne el sz nu out short (zx hx) (cov x hx) clean n
      (by omega)).1
    have sub:S x∩F⊆S x∩C:=inter_subset_inter Subset.rfl (erase_subset ..)
    have h:(∑ l∈S x∩F,holes (S x∩E) l)=∑ l∈S x∩C,holes (S x∩E) l:=by
      apply sum_subset sub
      intro l hl no
      have la:l=a:=by
        by_contra bad
        exact no (mem_inter.mpr ⟨(mem_inter.mp hl).1,mem_erase.mpr ⟨bad,(mem_inter.mp hl).2⟩⟩)
      exact clean l hl (la.symm ▸ sa)
    have hi:(∑ l∈S x∩F,holes (S x∩E) l)≤∑ l∈S x∩F,holes E l :=
      sum_le_sum fun l _=>card_le_card (filter_subset_filter _ inter_subset_right)
    rw [h] at hi
    exact ((k.trans (Nat.add_le_add_left hi _)).trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..)
  have agg:=sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,sum_const,
    smul_eq_mul,zs,mul_one] at agg
  have ub (W:Finset Point):(Z∩W).card≤ W.card:=card_le_card inter_subset_right
  have pj:=(ub J).trans price
  have ph:=(ub H).trans (rare a ac sa)
  refine ⟨subsid,by omega,?_⟩
  intro cap
  have u:=ub J
  change J.card≤5 at price
  refine ⟨show J.card=5 by omega,?_⟩
  intro x xz ax
  by_contra! big
  have m:0 < (Z∩D).card:=card_pos.mpr ⟨x,mem_inter.mpr ⟨xz,mem_filter.mpr ⟨xz,ax,big⟩⟩⟩
  omega
end LowFive


namespace LowFive
variable {A Z Y a b t:Finset Point} {x:Point} {S:Point → Finset (Finset Point)}
    {B C E F L:Finset (Finset Point)}

theorem double_agg {G:Finset (Finset (Finset Point))}
    (g:G.card=4) (zs:Z.card=12)
    (fam:∀R∈G,∀l∈R,IsLine A l)
    (dis:∀R∈G,∀Q∈G,R≠Q → Disjoint R Q)
    (ac:a∈G.biUnion id) (sa:a.card=7) (ne:E.card=5)
    (q:(∑ r∈E,(r∩Z).card)=6) (six:(E.biUnion id∩Z).card=6)
    (few:(((G.biUnion id).erase a ×ˢ E).filter fun p=>Disjoint p.1 p.2).card≤2)
    (big:21≤∑ x∈Z,(S x∩G.biUnion id).card)
    (tight:(∑ x∈Z,(S x∩G.biUnion id).card)≤21 → (Z.filter fun x=>a∈S x).card=5 ∧
      ∀x∈Z,a∈S x → (S x∩G.biUnion id).card≤1)
    (row:∀D∈G,
      let k:=(D.filter fun l=>l.card=7).card
      let f:=fun l:Finset Point=>(Z.filter fun x=>l∈S x).card
      let t:=∑ l∈D,f l
      t≤6∧(5≤ t → k=1∧∃b∈D,∃l∈D,b.card=5∧l.card=7 ∧
        t≤ f l+1∧(Z.filter fun x=>l∈S x)⊆b)):False:=by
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
  have all (D) (hd:D∈G):t D≤6:=(row D hd).1
  have full (D) (hd:D∈P):∃b∈D,b⊆Z∧b∈(G.biUnion id).erase a:=by
    obtain ⟨dg,v⟩:=mem_filter.mp hd
    obtain ⟨_,b,bd,l,_,sb,_,cost,sub⟩:=(row D dg).2 (by change 5≤ t D; omega)
    have e:Z.filter (fun x=>l∈S x)=b :=
      eq_of_subset_of_card_le sub (by change t D≤ f l+1 at cost; change b.card≤ f l; omega)
    exact ⟨b,bd,by rw [← e]; exact filter_subset _ _,mem_erase.mpr ⟨fun h=>by rw [h,sa] at sb; contradiction,
      mem_biUnion.mpr ⟨D,dg,bd⟩⟩⟩
  have tax:P.card≤1:=by
    apply card_le_one.mpr
    intro D hd Q hq
    by_contra n
    obtain ⟨b,bd,bz,bc⟩:=full D hd
    obtain ⟨c,cq,cz,cc⟩:=full Q hq
    have d:=(mem_filter.mp hd).1
    have u:=(mem_filter.mp hq).1
    exact two_tax ne q six (fam D d b bd) (fam Q u c cq)
      (fun e=>disjoint_left.mp (dis D d Q u n) bd (e.symm ▸ cq)) bz cz bc cc few
  have high:(∑ x∈Z,(S x∩G.biUnion id).card)≤21∧∀D∈G,5≤ t D:=by
    have per (D) (hd:D∈G):t D≤5+(if t D=6 then 1 else 0):=by
      have:=all D hd
      split <;> omega
    have h:=sum_le_sum per
    rw [sum_add_distrib,sum_const,smul_eq_mul,g,← card_filter,eq] at h
    change (G.filter fun D=>t D=6).card≤1 at tax
    refine ⟨by omega,?_⟩
    intro D hd
    by_contra! small
    have m:=sum_lt_sum per ⟨D,hd,by omega⟩
    rw [sum_add_distrib,sum_const,smul_eq_mul,g,← card_filter,eq] at m
    omega
  obtain ⟨price,solo⟩:=tight high.1
  obtain ⟨N,ng,an⟩:=mem_biUnion.mp ac
  let H:=G.erase N
  have pick (D) (hd:D∈H):∃b∈D,∃l∈D,
      4≤ f l∧(Z.filter fun x=>l∈S x)⊆b:=by
    have d:=(mem_erase.mp hd).2
    have k:=high.2 D d
    obtain ⟨_,b,bd,l,ld,_,_,w,s⟩:=(row D d).2 k
    change t D≤ f l+1 at w
    exact ⟨b,bd,l,ld,by omega,s⟩
  choose! b bd l ld size inc using pick
  let V:=fun D=>Z.filter fun x=>l D∈S x
  have pair (D) (hd:D∈H) (Q) (hq:Q∈H) (n:D≠Q) :
      (V D∩V Q).card≤1 :=
    (card_le_card (inter_subset_inter (inc D hd) (inc Q hq))).trans
      ((fam D (mem_erase.mp hd).2 _ (bd D hd)).overlap
        (fam Q (mem_erase.mp hq).2 _ (bd Q hq))
        (fun e=>disjoint_left.mp (dis D (mem_erase.mp hd).2 Q (mem_erase.mp hq).2 n)
          (bd D hd) (e.symm ▸ bd Q hq)))
  obtain ⟨R,r⟩:=card_pos.mp (show 0 < H.card by unfold H; rw [card_erase_of_mem ng,g]; decide)
  have low':1 < (H.erase R).card:=by rw [card_erase_of_mem r]; unfold H; rw [card_erase_of_mem ng,g]; decide
  obtain ⟨Q,q',D,d',qd⟩:=one_lt_card.mp low'
  obtain ⟨qr,q⟩:=mem_erase.mp q'
  obtain ⟨dr,d⟩:=mem_erase.mp d'
  have rq:=qr.symm
  have rd:=dr.symm
  have ov:(V R∩(V Q∪V D)).card≤2:=by
    rw [inter_union_distrib_left]
    exact (card_union_le ..).trans (Nat.add_le_add (pair R r Q q rq) (pair R r D d rd))
  let J:=Z.filter fun x=>a∈S x
  have sub (F) (hf:F∈H):V F⊆Z \ J:=by
    intro x hx
    obtain ⟨xz,lx⟩:=mem_filter.mp hx
    obtain ⟨fnn,fg⟩:=mem_erase.mp hf
    refine mem_sdiff.mpr ⟨xz,fun xj=>?_⟩
    have ax:=(mem_filter.mp xj).2
    have e:=card_le_one.mp (solo x xz ax) a (mem_inter.mpr ⟨ax,ac⟩) (l F)
      (mem_inter.mpr ⟨lx,mem_biUnion.mpr ⟨F,fg,ld F hf⟩⟩)
    exact disjoint_left.mp (dis F fg N ng fnn) (ld F hf) (e ▸ an)
  have u:=card_le_card (union_subset (sub R r) (union_subset (sub Q q) (sub D d)))
  rw [card_sdiff_of_subset (show J⊆Z from filter_subset ..),zs] at u
  change J.card=5 at price
  have m:=pair Q q D d qd
  have i:=card_union_add_card_inter (V Q) (V D)
  have c:=card_union_add_card_inter (V R) (V Q∪V D)
  have vr:4≤(V R).card:=size R r
  have vq:4≤(V Q).card:=size Q q
  have vd:4≤(V D).card:=size D d
  omega
end LowFive


namespace LowFive
open FourGrid
variable {X Z:Finset Point} {S:Point → Finset (Finset Point)} {D:Finset (Finset Point)}

theorem selected_row (gc:IsGC 7 X) (cap:Capped X 7)
    (flat:∀a b c,IsLine X a → IsLine X b → IsLine X c →
      a.card=7 → b.card=7 → c.card=7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (low:∀W:Finset (Finset Point),(∀t∈W,IsLine X t) → W.card≤4 →
      (W.biUnion id).card≤25)
    (cov:∀x∈X,IsCover X x (S x)) (zx:Z⊆X) (zd:Z⊆D.biUnion id)
    (lines:∀l∈D,IsLine X l) (size:D.card=5) (full:(D.biUnion id).card=30)
    (priv:∀t∈D,5≤(t \ (D.erase t).biUnion id).card)
    (force:∀y∈X \ D.biUnion id,D⊆S y)
    (small:∀l∈D,l.card=7 → (l∩Z).card≤1)
    (mass:(∑ l∈D,l.card)≤30) :
    let k:=(D.filter fun l=>l.card=7).card
    let f:=fun l:Finset Point=>(Z.filter fun x=>l∈S x).card
    let t:=∑ l∈D,f l
    k≤2 →
    t≤6∧(t=6 → ∃b∈D,∃l∈D,f l=5∧(Z.filter fun x=>l∈S x)⊆b):=by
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
  have cost:(1≤ k → U.card≤1+e)∧(2≤ k → U.card≤ e) ∧
      (3≤ k → U.card=0) :=
    FourGrid.used_sixes sb (fun l hl=>(lines l hl).le cap) small' sc meet thin e ne total
  have min (l) (hl:l∈D):5≤ l.card:=(priv l hl).trans (card_le_card sdiff_subset)
  have fs (l) (hl:l∈D):(l.card=5 → f l=0)∧(l.card=6 → f l≤1) ∧
      (l.card=7 → f l≤5) :=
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
end LowFive


namespace LowFive
variable {A Z Y a b t:Finset Point} {x:Point} {S:Point → Finset (Finset Point)}
    {B C E F L:Finset (Finset Point)}

theorem full_force {G:Finset (Finset (Finset Point))}
    (g:G.card=4) (zs:Z.card=12)
    (fam:∀R∈G,∀l∈R,IsLine A l)
    (dis:∀R∈G,∀Q∈G,R≠Q → Disjoint R Q)
    (big:23≤∑ x∈Z,(S x∩G.biUnion id).card)
    (row:∀D∈G,
      let f:=fun l:Finset Point=>(Z.filter fun x=>l∈S x).card
      let t:=∑ l∈D,f l
      t≤6∧(t=6 → ∃b∈D,∃l∈D,f l=5∧(Z.filter fun x=>l∈S x)⊆b)) :
    ∀x∈Z,1≤(S x∩G.biUnion id).card:=by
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
    (row D (mem_filter.mp hd).1).2 (mem_filter.mp hd).2
  choose! b bd l ld size inc using pick
  let V:=fun D=>Z.filter fun x=>l D∈S x
  have pair (D) (hd:D∈P) (Q) (hq:Q∈P) (n:D≠Q) :
      (V D∩V Q).card≤1 :=
    (card_le_card (inter_subset_inter (inc D hd) (inc Q hq))).trans
      ((fam D (mem_filter.mp hd).1 _ (bd D hd)).overlap
        (fam Q (mem_filter.mp hq).1 _ (bd Q hq))
        (fun e=>disjoint_left.mp (dis D (mem_filter.mp hd).1 Q (mem_filter.mp hq).1 n)
          (bd D hd) (e.symm ▸ bd Q hq)))
  obtain ⟨R,r⟩:=card_pos.mp (show 0 < P.card by omega)
  have low':1 < (P.erase R).card:=by rw [card_erase_of_mem r]; omega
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
  intro x xz
  have get (F) (h:F∈P) (xs:x∈V F):1≤(S x∩G.biUnion id).card :=
    card_pos.mpr ⟨l F,mem_inter.mpr ⟨(mem_filter.mp xs).2,
      mem_biUnion.mpr ⟨F,(mem_filter.mp h).1,ld F h⟩⟩⟩
  rw [← cover] at xz
  rcases mem_union.mp xz with h | h
  · exact get R r h
  rcases mem_union.mp h with k | k
  · exact get Q q k
  exact get D d k
end LowFive


namespace LowFive
variable {A Z Y a b t:Finset Point} {x:Point} {S:Point → Finset (Finset Point)}
    {B C E F L:Finset (Finset Point)}

theorem selected_positive (gc:IsGC 7 A) (cap:Capped A 7)
    (flat:∀a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card=7 → b.card=7 → c.card=7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (low:∀W:Finset (Finset Point),(∀t∈W,IsLine A t) → W.card≤4 →
      (W.biUnion id).card≤25)
    {G:Finset (Finset (Finset Point))} (g:G.card=4) (zs:Z.card=12)
    (fam:∀R∈G,DenseFamily A R)
    (dis:∀R∈G,∀Q∈G,R≠Q → Disjoint R Q)
    (priv:∀R∈G,∀t∈R,5≤(t \ (R.erase t).biUnion id).card)
    (cov:∀x∈A,IsCover A x (S x)) (zx:Z⊆A)
    (core:∀D∈G,Z⊆D.biUnion id)
    (force:∀D∈G,∀x∈A \ D.biUnion id,D⊆S x)
    (rare:∀l∈G.biUnion id,l.card=7 → (l∩Z).card≤1)
    (mass:(∑ D∈G,∑ l∈D,l.card)≤120)
    (two:∀D∈G,(((G.biUnion id).filter (fun l=>l.card=7))∩D).card≤2)
    (big:23≤∑ x∈Z,(S x∩G.biUnion id).card) :
    ∀x∈Z,1≤(S x∩G.biUnion id).card:=by
  refine full_force g zs (fun D hd=>(fam D hd).2.1) dis big ?_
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
  exact selected_row gc cap flat low cov zx (core D hd) line size full (priv D hd)
    (force D hd) (fun l hl=>rare l (mem_biUnion.mpr ⟨D,hd,hl⟩)) per tiny
end LowFive


namespace LowFive
variable {A Z Y a b t:Finset Point} {x:Point} {S:Point → Finset (Finset Point)}
    {B C E F L:Finset (Finset Point)}

theorem full_upper {G:Finset (Finset (Finset Point))}
    (g:G.card=4) (zs:Z.card=12)
    (fam:∀R∈G,∀l∈R,IsLine A l)
    (dis:∀R∈G,∀Q∈G,R≠Q → Disjoint R Q)
    (row:∀D∈G,
      let f:=fun l:Finset Point=>(Z.filter fun x=>l∈S x).card
      let t:=∑ l∈D,f l
      t≤6∧(t=6 → ∃b∈D,∃l∈D,f l=5∧(Z.filter fun x=>l∈S x)⊆b)) :
    (∑ x∈Z,(S x∩G.biUnion id).card)≤23:=by
  by_contra! big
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
  have low:4≤ P.card:=by
    have b (D) (hd:D∈G):t D≤5+(if t D=6 then 1 else 0):=by
      have k:t D≤6:=(row D hd).1
      split <;> omega
    have k:=sum_le_sum b
    rw [sum_add_distrib,sum_const,smul_eq_mul,g,← card_filter,eq] at k
    unfold P
    omega
  have pick (D) (hd:D∈P):∃b∈D,∃l∈D,
      f l=5∧(Z.filter fun x=>l∈S x)⊆b :=
    (row D (mem_filter.mp hd).1).2 (mem_filter.mp hd).2
  choose! b bd l ld size inc using pick
  let V:=fun D=>Z.filter fun x=>l D∈S x
  have pair (D) (hd:D∈P) (Q) (hq:Q∈P) (n:D≠Q) :
      (V D∩V Q).card≤1 :=
    (card_le_card (inter_subset_inter (inc D hd) (inc Q hq))).trans
      ((fam D (mem_filter.mp hd).1 _ (bd D hd)).overlap
        (fam Q (mem_filter.mp hq).1 _ (bd Q hq))
        (fun e=>disjoint_left.mp (dis D (mem_filter.mp hd).1 Q (mem_filter.mp hq).1 n)
          (bd D hd) (e.symm ▸ bd Q hq)))
  obtain ⟨R,r⟩:=card_pos.mp (show 0 < P.card by omega)
  have low':1 < (P.erase R).card:=by rw [card_erase_of_mem r]; omega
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
  have miss:¬ P⊆({R,Q,D}:Finset _):=by
    intro ss
    have n:=card_le_card ss
    have h:({R,Q,D}:Finset _).card=3:=by simp [rq,rd,qd]
    omega
  obtain ⟨N,np,no⟩:=not_subset.mp miss
  simp only [mem_insert,mem_singleton,not_or] at no
  have z:V N∩(V R∪(V Q∪V D))=V N:=by
    rw [cover,inter_eq_left.mpr (show V N⊆Z from filter_subset ..)]
  have m:(V N∩(V R∪(V Q∪V D))).card≤3:=by
    rw [inter_union_distrib_left,inter_union_distrib_left]
    exact (card_union_le ..).trans (Nat.add_le_add (pair N np R r no.1) ((card_union_le ..).trans
      (Nat.add_le_add (pair N np Q q no.2.1) (pair N np D d no.2.2))))
  rw [z] at m
  have e:(V N).card=5:=size N np
  omega

theorem selected_upper (gc:IsGC 7 A) (cap:Capped A 7)
    (flat:∀a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card=7 → b.card=7 → c.card=7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (low:∀W:Finset (Finset Point),(∀t∈W,IsLine A t) → W.card≤4 →
      (W.biUnion id).card≤25)
    {G:Finset (Finset (Finset Point))} (g:G.card=4) (zs:Z.card=12)
    (fam:∀R∈G,DenseFamily A R)
    (dis:∀R∈G,∀Q∈G,R≠Q → Disjoint R Q)
    (priv:∀R∈G,∀t∈R,5≤(t \ (R.erase t).biUnion id).card)
    (cov:∀x∈A,IsCover A x (S x)) (zx:Z⊆A)
    (core:∀D∈G,Z⊆D.biUnion id)
    (force:∀D∈G,∀x∈A \ D.biUnion id,D⊆S x)
    (rare:∀l∈G.biUnion id,l.card=7 → (l∩Z).card≤1)
    (mass:(∑ D∈G,∑ l∈D,l.card)≤120)
    (two:∀D∈G,(((G.biUnion id).filter (fun l=>l.card=7))∩D).card≤2)
   :(∑ x∈Z,(S x∩G.biUnion id).card)≤23:=by
  refine full_upper g zs (fun D hd=>(fam D hd).2.1) dis ?_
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
  exact selected_row gc cap flat low cov zx (core D hd) line size full (priv D hd)
    (force D hd) (fun l hl=>rare l (mem_biUnion.mpr ⟨D,hd,hl⟩)) per tiny
end LowFive


namespace LowFive
open FourGrid
variable {X Z:Finset Point} {S:Point → Finset (Finset Point)} {D:Finset (Finset Point)}

theorem selected_heavy (gc:IsGC 7 X) (cap:Capped X 7)
    (flat:∀a b c,IsLine X a → IsLine X b → IsLine X c →
      a.card=7 → b.card=7 → c.card=7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (low:∀W:Finset (Finset Point),(∀t∈W,IsLine X t) → W.card≤4 →
      (W.biUnion id).card≤25)
    (cov:∀x∈X,IsCover X x (S x)) (zx:Z⊆X) (zd:Z⊆D.biUnion id)
    (lines:∀l∈D,IsLine X l) (size:D.card=5) (full:(D.biUnion id).card=30)
    (priv:∀t∈D,5≤(t \ (D.erase t).biUnion id).card)
    (force:∀y∈X \ D.biUnion id,D⊆S y)
    (small:∀l∈D,l.card=7 → (l∩Z).card≤1)
    (mass:(∑ l∈D,l.card)≤30)
    (zs:Z.card=12) (active:∀l∈D,l.card=6 → ∀x∈Z,l∈S x → (l∩Z).card=3) :
    let k:=(D.filter fun l=>l.card=7).card
    let f:=fun l:Finset Point=>(Z.filter fun x=>l∈S x).card
    let t:=∑ l∈D,f l
    k≤2 →
    t≤6∧(5≤ t → k=1∧∃b∈D,∃l∈D,b.card=5∧l.card=7∧t≤ f l+1∧(Z.filter fun x=>l∈S x)⊆b):=by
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
  have cost:(1≤ k → U.card≤1+e)∧(2≤ k → U.card≤ e) ∧
      (3≤ k → U.card=0) :=
    FourGrid.used_sixes sb (fun l hl=>(lines l hl).le cap) small' sc meet thin e ne total
  have min (l) (hl:l∈D):5≤ l.card:=(priv l hl).trans (card_le_card sdiff_subset)
  have fs (l) (hl:l∈D):(l.card=5 → f l=0)∧(l.card=6 → f l≤1) ∧
      (l.card=7 → f l≤5) :=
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
      have pos:0 < K.card:=card_pos.mpr ⟨a,mem_filter.mpr ⟨ad,by omega⟩⟩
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
end LowFive


namespace LowFive
variable {A Z Y a b t:Finset Point} {x:Point} {S:Point → Finset (Finset Point)}
    {B C E F L:Finset (Finset Point)}

theorem selected_rows (gc:IsGC 7 A) (cap:Capped A 7)
    (flat:∀a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card=7 → b.card=7 → c.card=7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (low:∀W:Finset (Finset Point),(∀t∈W,IsLine A t) → W.card≤4 →
      (W.biUnion id).card≤25)
    {G:Finset (Finset (Finset Point))} (g:G.card=4) (zs:Z.card=12)
    (fam:∀R∈G,DenseFamily A R)
    (dis:∀R∈G,∀Q∈G,R≠Q → Disjoint R Q)
    (priv:∀R∈G,∀t∈R,5≤(t \ (R.erase t).biUnion id).card)
    (cov:∀x∈A,IsCover A x (S x)) (zx:Z⊆A)
    (core:∀D∈G,Z⊆D.biUnion id)
    (force:∀D∈G,∀x∈A \ D.biUnion id,D⊆S x)
    (rare:∀l∈G.biUnion id,l.card=7 → (l∩Z).card≤1)
    (mass:(∑ D∈G,∑ l∈D,l.card)≤120)
    (two:∀D∈G,(((G.biUnion id).filter (fun l=>l.card=7))∩D).card≤2)
    (apart:∀R∈G,∀Q∈G,R≠Q → Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (lim:∀l,IsLine A l → (l∩Z).card+(G.filter fun R=>l∉R).card*(l.card - 5)≤ l.card)
    (ze:Z=A \ G.biUnion (fun R=>A \ R.biUnion id)) :
    ∀D∈G,
    let k:=(D.filter fun l=>l.card=7).card
    let f:=fun l:Finset Point=>(Z.filter fun x=>l∈S x).card
    let t:=∑ l∈D,f l
    t≤6∧(5≤ t → k=1∧∃b∈D,∃l∈D,b.card=5∧l.card=7∧t≤ f l+1∧(Z.filter fun x=>l∈S x)⊆b):=by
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
end LowFive


namespace Mark
variable {A Z a b l t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F H L R:Finset (Finset Point)}
    {S:Point → Finset (Finset Point)}

theorem joint {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point → Finset (Finset Point)} (cov:∀y∈A,IsCover A y (S y))
    (four:∀D:Finset (Finset Point),(∀l∈D,IsLine A l) → D.card≤4 → (D.biUnion id).card≤25)
    (three:∀a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card=7 → b.card=7 → c.card=7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    {G:Finset (Finset (Finset Point))} (g:G.card=4)
    (families:∀Q∈G,(∀t∈Q,IsLine A t)∧Q.card=5∧(Q.biUnion id).card=30)
    (apart:∀R∈G,∀Q∈G,R≠Q → Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (force:∀Q∈G,∀y∈A \ Q.biUnion id,Q⊆S y)
    (short:∀Q∈G,∀v,IsLine A v → (v∩(A \ Q.biUnion id)).card≤3)
    (all:∀v,IsLine A v → v.card=7 → v∈G.biUnion id)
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
end Mark


namespace LowFive
variable {A Z Y:Finset Point} {E L:Finset (Finset Point)}

theorem residual_pairs (line:∀a∈L,IsLine A a)
    (need:∀a∈L,1+gap E a≤(a∩Y).card) :
    (∑ a∈L,(1+gap E a)*gap E a)≤ Y.card*(Y.card - 1):=by
  let F:=fun a:Finset Point=>(a∩Y).offDiag
  have d:(L:Set (Finset Point)).PairwiseDisjoint F:=by
    intro a ha b hb ab
    refine disjoint_left.mpr fun p pa pb=>?_
    obtain ⟨xa,ya,xy⟩:=mem_offDiag.mp pa
    obtain ⟨xb,yb,_⟩:=mem_offDiag.mp pb
    exact xy (card_le_one.mp ((line a ha).overlap (line b hb) ab)
      p.1 (mem_inter.mpr ⟨(mem_inter.mp xa).1,(mem_inter.mp xb).1⟩)
      p.2 (mem_inter.mpr ⟨(mem_inter.mp ya).1,(mem_inter.mp yb).1⟩))
  have sub:L.biUnion F⊆Y.offDiag:=by
    intro p hp
    obtain ⟨a,_,h⟩:=mem_biUnion.mp hp
    obtain ⟨x,y,xy⟩:=mem_offDiag.mp h
    exact mem_offDiag.mpr ⟨(mem_inter.mp x).2,(mem_inter.mp y).2,xy⟩
  have c:=card_le_card sub
  rw [card_biUnion d,offDiag_card] at c
  rw [Nat.mul_sub_left_distrib,mul_one]
  refine le_trans ?_ c
  apply sum_le_sum
  intro a ha
  have k:=need a ha
  have m:gap E a≤(a∩Y).card - 1:=by omega
  unfold F
  rw [offDiag_card]
  simpa only [Nat.mul_sub_left_distrib,mul_one] using Nat.mul_le_mul k m
end LowFive


namespace LowFive
variable {A Y:Finset Point} {E L:Finset (Finset Point)}

theorem marked_range (line:∀a∈L,IsLine A a)
    (need:∀a∈L,1+gap E a≤(a∩Y).card)
    (small:Y.card≤3) (single:∀a∈L,gap E a≤1)
    (many:2≤∑ a∈L,gap E a) :
    let n:=(L.filter fun a=>gap E a=1).card
    Y.card=3∧(n=2∨n=3):=by
  intro n
  have h:=residual_pairs line need
  have eq:n=∑ a∈L,gap E a:=by
    unfold n
    rw [card_filter]
    refine sum_congr rfl fun a ha=>?_
    have:=single a ha
    split <;> omega
  have w:(∑ a∈L,(1+gap E a)*gap E a)=2*∑ a∈L,gap E a:=by
    rw [mul_sum]
    refine sum_congr rfl fun a ha=>?_
    have:=single a ha
    rcases (show gap E a=0∨gap E a=1 by omega) with z|z <;> simp [z]
  rw [w] at h
  have k:=Nat.mul_le_mul_right (Y.card - 1) small
  omega
end LowFive


namespace LowFive
variable {A Z Y a b t:Finset Point} {x:Point} {S:Point → Finset (Finset Point)}
    {B C E F L:Finset (Finset Point)}

theorem selected_low_all (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27) (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l → l∉C → l∉E → l.card≤4)
    (xa:x∈A) (cov:IsCover A x B)
    (clean:∀l∈C,l.card=7 → holes E l=0)
    (no:(B∩E).card=2 → (B∩C).card=2 →
      (B∩C.filter (fun l=>l.card=7)).card≠2)
    (low:(B∩E).card≤3) :
    let d:=∑ l∈B∩C,holes E l
    let c:=(B∩C).card
    9≤3*c+2*d+2*(if x∈E.biUnion id then 1 else 0) ∧
      3≤ c+d∧1≤ c∧(c=1 → (B∩E).card=3):=by
  intro d c
  let L:=C.filter fun l=>l.card=7
  let s:=(B∩L).card
  let u:=(B∩E).card
  have sub:B∩L⊆B∩C:=inter_subset_inter Subset.rfl (filter_subset ..)
  have sc:s≤ c:=card_le_card sub
  have eq (h:s=c):d=0:=by
    have t:=eq_of_subset_of_card_le sub h.ge
    unfold d
    rw [← t]
    exact sum_eq_zero fun l hl=>clean l (mem_filter.mp (mem_inter.mp hl).2).1
      (mem_filter.mp (mem_inter.mp hl).2).2
  have k:=union_cost gc cap ne el sz nu out short xa cov low
  change 3≤ c+s+d∧(u=3 → c+1≤ s+d∧x∈E.biUnion id) ∧
    (u=2 → 3≤ s+d∨4≤ c+s+d) at k
  change u≤3 at low
  by_cases three:u=3
  · obtain ⟨b,xu⟩:=k.2.1 three
    rw [if_pos xu]
    change _∧_∧_∧(c=1 → u=3)
    by_cases h:s=c
    · have:=eq h
      omega
    omega
  have mass (t) (ht:t∈B):t.card≤4+2*(if t∈C then 1 else 0) +
      2*(if t∈E then 1 else 0)+(if t∈L then 1 else 0):=by
    have h:=cov.2.1 t ht
    have:=h.le cap
    have he:=sz t
    have hs:=short t h
    simp only [L,mem_filter]
    split_ifs <;> grind
  have agg:=sum_le_sum mass
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,
    sum_const,smul_eq_mul,mul_one,cov.1] at agg
  have n:(B.biUnion id).card=35:=by rw [cov.2.2,card_erase_of_mem xa,gc.1]
  have total:(B.biUnion id).card≤∑ t∈B,t.card:=card_biUnion_le
  have e:7≤2*c+2*u+s:=by
    change _≤28+2*c+2*u+s at agg
    omega
  have c2:2≤ c:=by
    by_cases same:s=c
    · have:=eq same
      omega
    omega
  change _∧_∧_∧(c=1 → u=3)
  by_cases high:2≤ d
  · omega
  by_cases many:3≤ c
  · omega
  obtain h|⟨_,two,sm⟩:=union_local_all gc cap ne el sz nu out short clean xa cov low
    (show d < 2 by omega)
  · exact (many h).elim
  have xu:=(union_cross_grid cov ne el sm nu two).1
  rw [if_pos xu]
  have nottwo:s≠2:=no two (show c=2 by omega)
  have b:=k.2.2 two
  omega
end LowFive


namespace LowFive
variable {A Z Y a b t:Finset Point} {x:Point} {S:Point → Finset (Finset Point)}
    {B C E F L:Finset (Finset Point)}

theorem selected_high (gc:IsGC 7 A)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27)
    (short:∀l,IsLine A l → l∉C → l∉E → l.card≤4)
    (zx:Z⊆A) (cov:∀x∈Z,IsCover A x (S x))
    (unique:∀l∈C,l.card≠7 → (Z.filter fun x=>l∈S x).card≤1)
    (clean:∀x∈Z,∀l∈S x∩C,l.card=7 → holes E l=0)
    (lim:(Z.filter fun x=>E⊆S x).card≤1) :
    let U:=E.biUnion id
    let H:=Z.filter fun x=>4≤(S x∩E).card
    2*H.card+(H \ U).card≤6:=by
  intro U H
  let J:=fun t=>Z.filter fun x=>S x∩E=E.erase t
  have group (x) (hx:x∈H) (n:¬ E⊆S x):∃t∈E,x∈J t:=by
    obtain ⟨xz,high⟩:=mem_filter.mp hx
    obtain ⟨t,te,ts⟩:=not_subset.mp n
    refine ⟨t,te,mem_filter.mpr ⟨xz,?_⟩⟩
    apply eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨rs,re⟩:=mem_inter.mp hr
      exact mem_erase.mpr ⟨fun e=>ts (e ▸ rs),re⟩
    rw [card_erase_of_mem te,ne]
    exact high
  have uniq:=fun {x y t} (xz:x∈Z) (yz:y∈Z) (te:t∈E) =>
    union_full_clean gc ne el sz nu short zx cov unique clean xz yz te
  by_cases yes:∃y∈Z,E⊆S y
  · obtain ⟨y,yz,hu⟩:=yes
    have sub:H⊆Z.filter fun x=>E⊆S x:=by
      intro x hx
      have xz:=(mem_filter.mp hx).1
      refine mem_filter.mpr ⟨xz,?_⟩
      by_contra bad
      obtain ⟨t,te,xt⟩:=group x hx bad
      have xy:=uniq xz yz te (mem_filter.mp xt).2 ((erase_subset ..).trans hu)
      exact bad (xy.symm ▸ hu)
    have e:=(card_le_card sub).trans lim
    have m:(H \ U).card≤ H.card:=card_le_card sdiff_subset
    omega
  have sub:H⊆E.biUnion J:=fun x hx=>mem_biUnion.mpr
    (group x hx (fun h=>yes ⟨x,(mem_filter.mp hx).1,h⟩))
  have rem:H \ U⊆E.biUnion (fun t=>J t \ U):=by
    intro p hp
    obtain ⟨t,te,pt⟩:=mem_biUnion.mp (sub (mem_sdiff.mp hp).1)
    exact mem_biUnion.mpr ⟨t,te,mem_sdiff.mpr ⟨pt,(mem_sdiff.mp hp).2⟩⟩
  have per (t) (te:t∈E):2*(J t).card+(J t \ U).card≤(t∩doubles E).card:=by
    have extra:(J t \ U).card≤(J t).card:=card_le_card sdiff_subset
    have one:(J t).card≤1:=by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨xz,fx⟩:=mem_filter.mp hx
      obtain ⟨yz,fy⟩:=mem_filter.mp hy
      exact uniq xz yz te fx (by rw [← fy]; exact inter_subset_left)
    by_cases some:0 < (J t \ U).card
    · obtain ⟨x,hx⟩:=card_pos.mp some
      obtain ⟨xj,xu⟩:=mem_sdiff.mp hx
      obtain ⟨xz,fx⟩:=mem_filter.mp xj
      obtain ⟨deg,hit⟩:=four_loc (cov x xz) te (el t te) (sz t te) fx ne
      have far:(t∩doubles E).card≠2:=fun h=>xu (mem_biUnion.mpr ⟨t,te,hit h⟩)
      omega
    by_cases used:0 < (J t).card
    · obtain ⟨x,hx⟩:=card_pos.mp used
      obtain ⟨xz,fx⟩:=mem_filter.mp hx
      have deg:=(four_loc (cov x xz) te (el t te) (sz t te) fx ne).1
      omega
    omega
  have h:=collect_doubles (E:=E)
  rw [nu,sum_congr rfl sz,sum_const,smul_eq_mul,ne] at h
  have k:=sum_le_sum per
  rw [sum_add_distrib,← mul_sum] at k
  have z:=(card_le_card sub).trans card_biUnion_le
  have m:=(card_le_card rem).trans card_biUnion_le
  omega
end LowFive


namespace LowFive
variable {A Z Y a b t:Finset Point} {x:Point} {S:Point → Finset (Finset Point)}
    {B C E F L:Finset (Finset Point)}

theorem selected_total (gc:IsGC 7 A) (cap:Capped A 7) (ne:E.card=5)
    (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27) (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l → l∉C → l∉E → l.card≤4)
    (zx:Z⊆A) (zs:Z.card=12) (cov:∀x∈Z,IsCover A x (S x))
    (pairs:((C ×ˢ E).filter fun p=>Disjoint p.1 p.2).card+(∑ t∈E,(t∩Z).card)≤10)
    (unique:∀l∈C,l.card≠7 → (Z.filter fun x=>l∈S x).card≤1)
    (clean:∀l∈C,l.card=7 → holes E l=0)
    (rare:∀l∈C,l.card=7 → (l∩Z).card≤1)
    (lim:(Z.filter fun x=>E⊆S x).card≤1)
    (upper:(∑ t∈E,(t∩Z).card)≤6) :
    23≤(∑ x∈Z,(S x∩C).card) ∧
    ((∀x∈Z,1≤(S x∩C).card) → 25≤(∑ x∈Z,(S x∩C).card)):=by
  let U:=E.biUnion id
  let H:=Z.filter fun x=>4≤(S x∩E).card
  have few:2*H.card+(H \ U).card≤6 :=
    selected_high gc ne el sz nu short zx cov unique
      (fun _ _ l hl=>clean l (mem_inter.mp hl).2) lim
  have used:=fun l (lc:l∈C) (p:0 < holes E l) =>
    unique l lc (fun seven=>Nat.ne_of_gt p (clean l lc seven))
  have cost:=holes_sum_cap (le_refl ((C ×ˢ E).filter fun p=>Disjoint p.1 p.2).card) used
  have zero:=clean_none gc ne el sz short zx zs cov clean rare (by omega)
  have per (r:ℕ) (hr:r≤1) (pr:∀x∈Z,r≤(S x∩C).card) (x) (hx:x∈Z) :
      9≤3*(S x∩C).card+2*(∑ l∈S x∩C,holes E l) +
      2*(if x∈U then 1 else 0)+(7-3*r)*(if x∈H then 1 else 0) +
      2*(if x∈H \ U then 1 else 0):=by
    by_cases m:4≤(S x∩E).card
    · have:=pr x hx
      have xh:x∈H:=mem_filter.mpr ⟨hx,m⟩
      rw [if_pos xh]
      by_cases xu:x∈U
      · rw [if_pos xu]
        omega
      rw [if_pos (show x∈H \ U from mem_sdiff.mpr ⟨xh,xu⟩)]
      omega
    have b:=(selected_low_all gc cap ne el sz nu out short (zx hx) (cov x hx) clean
      (fun u c s=>(Nat.ne_of_gt (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,u,c,s⟩⟩)) zero)
      (by omega)).1
    exact (b.trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..)
  have ub (W:Finset Point):(Z∩W).card≤ W.card:=card_le_card inter_subset_right
  have b:=ub H
  have c:=ub (H \ U)
  have n:(Z∩U).card≤∑ t∈E,(t∩Z).card:=by
    refine (card_le_card ?_).trans card_biUnion_le
    intro p hp
    obtain ⟨pz,pu⟩:=mem_inter.mp hp
    obtain ⟨t,te,pt⟩:=mem_biUnion.mp pu
    exact mem_biUnion.mpr ⟨t,te,mem_inter.mpr ⟨pt,pz⟩⟩
  constructor
  · have total:=sum_le_sum (per 0 (by decide) (fun _ _=>Nat.zero_le _))
    simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,sum_const,
      smul_eq_mul,zs,mul_one] at total
    omega
  intro all
  have total:=sum_le_sum (per 1 le_rfl all)
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,sum_const,
    smul_eq_mul,zs,mul_one] at total
  omega
end LowFive


namespace LowFive
variable {A Z Y a b t:Finset Point} {x:Point} {S:Point → Finset (Finset Point)}
    {B C E F L:Finset (Finset Point)}

theorem conc_single {D:Finset (Finset Point)} {y:Point}
    (gc:IsGC 7 A) (sz:∀l∈E,l.card=6)
    (short:∀l,IsLine A l → l∉C → l∉E → l.card≤4)
    (xa:x∈A) (ya:y∈A) (xy:x≠y)
    (cx:IsCover A x B) (cy:IsCover A y D)
    (ab:a∈B) (ad:a∈D) (ac:a∈C) (sa:a.card=7)
    (hit:∀l∈E,Disjoint a l → l=t)
    (one:(B∩C).card=1)
    (ge:3≤((B∩D)∩E).card)
    (lt:((B∩D)∩E).card≤4):False:=by
  let J:=B∩D
  let K:=J.erase a
  have aj:a∈J:=mem_inter.mpr ⟨ab,ad⟩
  have ae:a∉E:=fun h=>(by have:=sz a h; omega)
  have eq:K∩E=J∩E:=by
    refine Subset.antisymm (inter_subset_inter (erase_subset ..) Subset.rfl) ?_
    intro l hl
    obtain ⟨lj,le⟩:=mem_inter.mp hl
    exact mem_inter.mpr ⟨mem_erase.mpr ⟨fun h=>ae (h ▸ le),lj⟩,le⟩
  have sub:J.biUnion id⊆a∪K.biUnion (fun l=>l \ a):=by
    intro p hp
    obtain ⟨l,lj,pl⟩:=mem_biUnion.mp hp
    by_cases pa:p∈a
    · exact mem_union_left _ pa
    exact mem_union_right _ (mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨fun h=>pa (h ▸ pl),lj⟩,
      mem_sdiff.mpr ⟨pl,pa⟩⟩)
  have per (l) (hl:l∈K) :
      (l \ a).card≤4+(if l∈E then 1 else 0)+(if l=t then 1 else 0):=by
    obtain ⟨la,lj⟩:=mem_erase.mp hl
    have lb:=(mem_inter.mp lj).1
    have u:(l \ a).card≤ l.card:=card_le_card sdiff_subset
    by_cases le:l∈E
    · rw [if_pos le]
      have s:=sz l le
      split
      · omega
      rename_i n
      have p:=card_pos.mpr (not_disjoint_iff_nonempty_inter.mp
        (show ¬ Disjoint a l from fun h=>n (hit l le h)))
      have h:=card_sdiff_add_card_inter l a
      rw [inter_comm] at h
      omega
    have lc:l∉C:=fun h=>la (card_le_one.mp one.le l (mem_inter.mpr ⟨lb,h⟩)
      a (mem_inter.mpr ⟨ab,ac⟩))
    have h:=short l (cx.2.1 l lb) lc le
    omega
  have n:=(card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum per)) _))
  rw [sa,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← card_filter,
    filter_mem_eq_inter,eq] at n
  have top:(∑ l∈K,if l=t then 1 else 0)≤1:=by
    rw [sum_ite_eq']
    split <;> omega
  have k:K.card+1=J.card:=card_erase_add_one aj
  have kj:(J∩E).card≤ K.card:=by rw [← eq]; exact card_le_card inter_subset_left
  change 3≤(J∩E).card at ge
  change (J∩E).card≤4 at lt
  have lo:4≤ J.card:=by omega
  have hi:J.card≤6:=by
    by_contra! big
    have e:J=B:=eq_of_subset_of_card_le inter_subset_left (by rw [cx.1]; omega)
    have sub:B⊆D:=e ▸ (show J⊆D from inter_subset_right)
    have k:y∈B.biUnion id:=by rw [cx.2.2]; exact mem_erase.mpr ⟨xy.symm,ya⟩
    obtain ⟨l,lb,yl⟩:=mem_biUnion.mp k
    have bad:y∈D.biUnion id:=mem_biUnion.mpr ⟨l,sub lb,yl⟩
    rw [cy.2.2] at bad
    exact (mem_erase.mp bad).1 rfl
  have m:=Residual.intersection_cost gc xa ya xy cx cy
  change 34≤(J.biUnion id).card+(7 - J.card)*(7 - J.card) at m
  generalize J.card=w at m k lo hi
  interval_cases w <;> norm_num at m <;> omega
end LowFive


namespace LowFive
variable {A Z Y a b t:Finset Point} {x:Point} {S:Point → Finset (Finset Point)}
    {B C E F L:Finset (Finset Point)}

theorem conc_loss (sz:∀l∈E,l.card=6)
    (sub:F⊆E) (tf:t∈F) (bound:5*F.card+3≤(F.biUnion id).card) :
    3+(t∩(F.erase t).biUnion id).card≤ F.card:=by
  have eq:t∪(F.erase t).biUnion id=F.biUnion id:=by
    rw [← show (insert t (F.erase t)).biUnion id=t∪(F.erase t).biUnion id by
      rw [biUnion_insert,id_eq],insert_erase tf]
  have k:=card_union_add_card_inter t ((F.erase t).biUnion id)
  rw [eq,sz t (sub tf)] at k
  have u:=card_biUnion_le_card_mul (F.erase t) id 6
    (fun l hl=>(sz l (sub (mem_of_mem_erase hl))).le)
  rw [card_erase_of_mem tf] at u
  have nz:=card_pos.mpr ⟨t,tf⟩
  omega

theorem conc_bound (ne:E.card=5) (el:∀l∈E,IsLine A l)
    (sz:∀l∈E,l.card=6) (nu:(E.biUnion id).card=27)
    (cov:IsCover A x B) (low:3≤(B∩E).card) (n:¬ E⊆B) :
    5*(B∩E).card+3≤((B∩E).biUnion id).card:=by
  obtain ⟨r,re,rb⟩:=not_subset.mp n
  have sub:B∩E⊆E.erase r:=fun l hl=>mem_erase.mpr
    ⟨fun h=>rb (h ▸ (mem_inter.mp hl).1),(mem_inter.mp hl).2⟩
  by_cases m:(B∩E).card=3
  · rw [m]
    exact (union_grid cov ne el sz nu m).2
  have e:=eq_of_subset_of_card_le sub (by rw [card_erase_of_mem re,ne]; omega)
  have h:=(four_loc cov re (el r re) (sz r re) e ne).1
  rw [e,card_erase_of_mem re,ne,four_size re nu (sz r re)]
  omega

theorem conc_overlap {D:Finset (Finset Point)} {y:Point}
    (ne:E.card=5) (el:∀l∈E,IsLine A l)
    (sz:∀l∈E,l.card=6) (nu:(E.biUnion id).card=27)
    (bx:IsCover A x B) (dy:IsCover A y D)
    (te:t∈E) (tb:t∈B) (td:t∈D) (deg:2≤(t∩doubles E).card)
    (ub:3≤(B∩E).card) (ud:3≤(D∩E).card) :
    3≤((B∩D)∩E).card:=by
  let I:=B∩E
  let J:=D∩E
  have eq:(B∩D)∩E=I∩J:=by ext; simp [I,J]
  rw [eq]
  by_cases eb:E⊆B
  · have e:J⊆I:=subset_inter (inter_subset_right.trans eb) inter_subset_right
    rw [inter_eq_right.mpr e]
    exact ud
  by_cases ed:E⊆D
  · have e:I⊆J:=subset_inter (inter_subset_right.trans ed) inter_subset_right
    rw [inter_eq_left.mpr e]
    exact ub
  have i:=conc_loss sz inter_subset_right (mem_inter.mpr ⟨tb,te⟩)
    (conc_bound ne el sz nu bx ub eb)
  have j:=conc_loss sz inter_subset_right (mem_inter.mpr ⟨td,te⟩)
    (conc_bound ne el sz nu dy ud ed)
  let R:=E \ (I∪J)
  have sub:t∩doubles E⊆(t∩(I.erase t).biUnion id∪t∩(J.erase t).biUnion id) ∪
      R.biUnion (fun l=>t∩l):=by
    intro p hp
    obtain ⟨pt,pd⟩:=mem_inter.mp hp
    obtain ⟨r,re,n,pr⟩:=(doubles_mem te pt).mp pd
    by_cases ri:r∈I
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr
        ⟨pt,mem_biUnion.mpr ⟨r,mem_erase.mpr ⟨n,ri⟩,pr⟩⟩))
    by_cases rj:r∈J
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr
        ⟨pt,mem_biUnion.mpr ⟨r,mem_erase.mpr ⟨n,rj⟩,pr⟩⟩))
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨r,mem_sdiff.mpr ⟨re,fun h=>(mem_union.mp h).elim ri rj⟩,mem_inter.mpr ⟨pt,pr⟩⟩)
  have per (r) (hr:r∈R):(t∩r).card≤1 :=
    (el t te).overlap (el r (mem_sdiff.mp hr).1) (fun e=>(mem_sdiff.mp hr).2
      (mem_union_left _ (e ▸ (show t∈I from mem_inter.mpr ⟨tb,te⟩))))
  have k:=(card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_union_le ..) (card_biUnion_le.trans (sum_le_sum per))))
  have u:I∪J⊆E:=union_subset inter_subset_right inter_subset_right
  unfold R at k
  rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset u,ne] at k
  have f:=card_union_add_card_inter I J
  have h:=card_le_card u
  unfold I J at *
  omega
end LowFive


namespace LowFive
variable {A Z Y a b t:Finset Point} {x:Point} {S:Point → Finset (Finset Point)}
    {B C E F L:Finset (Finset Point)}

theorem conc_c1 (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27) (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l → l∉C → l∉E → l.card≤4)
    (xa:x∈A) (cx:IsCover A x B) (ac:a∈C)
    (hit:∀l∈E,Disjoint a l → l=t)
    (ab:a∈B) (one:(B∩C).card=1) :
    3≤(B∩E).card:=by
  have weight:=repeat_weight cap sz short cx
  have full:(B.biUnion id).card≤∑ l∈B,l.card:=card_biUnion_le
  rw [cx.2.2,card_erase_of_mem xa,gc.1] at full
  have sub:(B∩(E \ C)).card≤(B∩E).card :=
    card_le_card (inter_subset_inter Subset.rfl sdiff_subset)
  by_contra! small
  have two:(B∩E).card=2:=by omega
  have eq:B∩C={a}:=(eq_of_subset_of_card_le
    (singleton_subset_iff.mpr (mem_inter.mpr ⟨ab,ac⟩)) (by rw [one,card_singleton])).symm
  have h:=(union_cost gc cap ne el sz nu out short xa cx (by omega)).2.2 two
  have hh:holes E a≤1:=by
    apply card_le_one.mpr
    intro l hl r hr
    exact (hit l (mem_filter.mp hl).1 (mem_filter.mp hl).2).trans
      (hit r (mem_filter.mp hr).1 (mem_filter.mp hr).2).symm
  have w:(B∩C.filter (fun l=>l.card=7)).card≤1 :=
    (card_le_card (inter_subset_inter Subset.rfl (filter_subset ..))).trans one.le
  rw [eq,sum_singleton,card_singleton] at h
  omega

theorem conc_once (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27) (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l → l∉C → l∉E → l.card≤4)
    (zx:Z⊆A) (cov:∀x∈Z,IsCover A x (S x))
    (ac:a∈C) (sa:a.card=7) (te:t∈E)
    (hit:∀l∈E,Disjoint a l → l=t)
    (lim:(Z.filter fun x=>E⊆S x).card≤1)
    (deg:2≤(t∩doubles E).card) :
    (Z.filter fun x=>a∈S x∧t∈S x∧(S x∩C).card=1).card≤1:=by
  refine card_le_one.mpr ?_
  intro x hx y hy
  obtain ⟨xz,ax,tx,one⟩:=mem_filter.mp hx
  obtain ⟨yz,ay,ty,two⟩:=mem_filter.mp hy
  by_contra xy
  have cx:=cov x xz
  have cy:=cov y yz
  have lx:=conc_c1 gc cap ne el sz nu out short (zx xz) cx ac hit ax one
  have ly:=conc_c1 gc cap ne el sz nu out short (zx yz) cy ac hit ay two
  have lo:=conc_overlap ne el sz nu cx cy te tx ty deg lx ly
  refine conc_single gc sz short (zx xz) (zx yz) xy cx cy ax ay ac sa hit one lo ?_
  by_contra! big
  have eq:=eq_of_subset_of_card_le (show (S x∩S y)∩E⊆E from inter_subset_right)
    (ne.trans_le big)
  have sub:=inter_eq_right.mp eq
  exact xy (card_le_one.mp lim x (mem_filter.mpr ⟨xz,sub.trans inter_subset_left⟩)
    y (mem_filter.mpr ⟨yz,sub.trans inter_subset_right⟩))
end LowFive


namespace LowFive
variable {A Z Y a b t:Finset Point} {x:Point} {S:Point → Finset (Finset Point)}
    {B C E F L:Finset (Finset Point)}

theorem conc_uniq (gc:IsGC 7 A)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27)
    (short:∀l,IsLine A l → l∉C → l∉E → l.card≤4)
    (zx:Z⊆A) (cov:∀x∈Z,IsCover A x (S x))
    (unique:∀l∈C,l.card≠7 → (Z.filter fun x=>l∈S x).card≤1)
    (clean:∀l∈C,l.card=7 → ∀r∈E,Disjoint l r → r=t)
    {y:Point} (xz:x∈Z) (yz:y∈Z)
    (te:t∈E) (fx:S x∩E=E.erase t) (fy:E.erase t⊆S y):x=y:=by
  by_contra xy
  let F:=E.erase t
  have fx':F=S x∩F:=(inter_eq_right.mpr (show F⊆S x by
    unfold F
    rw [← fx]
    exact inter_subset_left)).symm
  have fy':F=S y∩F:=(inter_eq_right.mpr fy).symm
  have nf:F.card=4:=by unfold F; rw [card_erase_of_mem te,ne]
  have ub:(F.biUnion id).card≤24:=(card_biUnion_le_card_mul F id 6
    (fun l hl=>(sz l (mem_erase.mp hl).2).le)).trans (by rw [nf])
  obtain ⟨l,hl,lf,big⟩:=four_share gc (zx xz) (zx yz) xy (cov x xz) (cov y yz)
    fx' fy' nf ub
  obtain ⟨lx,ly⟩:=mem_inter.mp hl
  have le:l∉E:=fun e=>lf (by unfold F; rw [← fx]; exact mem_inter.mpr ⟨lx,e⟩)
  have lc:l∈C:=by
    by_contra bad
    have k:=(card_le_card (show l \ F.biUnion id⊆l from sdiff_subset)).trans
      (short l ((cov x xz).2.1 l lx) bad le)
    omega
  have seven:l.card=7:=by
    by_contra bad
    exact xy (card_le_one.mp (unique l lc bad) x (mem_filter.mpr ⟨xz,lx⟩)
      y (mem_filter.mpr ⟨yz,ly⟩))
  have cost:=holes_ub (fun r (hr:r∈F)=>sz _ (mem_of_mem_erase hr)) Subset.rfl l
  have zero:holes F l=0:=by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro r hr
    obtain ⟨rf,d⟩:=mem_filter.mp hr
    exact (mem_erase.mp rf).1 (clean l lc seven r (mem_erase.mp rf).2 d)
  rw [nf,zero] at cost
  have degree:=(four_loc (cov x xz) te (el t te) (sz t te) fx ne).1
  have size:=four_size te nu (sz t te)
  change (F.biUnion id).card=_ at size
  have d:=card_sdiff_add_card_inter (F.biUnion id) l
  rw [inter_comm] at d
  have d':=card_sdiff_add_card_inter l (F.biUnion id)
  omega

theorem conc_anchor (gc:IsGC 7 A)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27)
    (short:∀l,IsLine A l → l∉C → l∉E → l.card≤4)
    (zx:Z⊆A) (cov:∀x∈Z,IsCover A x (S x))
    (unique:∀l∈C,l.card≠7 → (Z.filter fun x=>l∈S x).card≤1)
    (rare:∀l∈C,l.card=7 → (l∩Z).card≤1)
    (al:IsLine A a) (ac:a∈C) (sa:a.card=7)
    (te:t∈E) (dj:Disjoint a t)
    (clean:∀l∈C,l.card=7 → ∀r∈E,Disjoint l r → r=t) :
    let H:=Z.filter fun x=>4≤(S x∩E).card∧¬ (a∈S x∧t∈S x)
    H.card≤2∧(2≤ H.card → 2≤(t∩doubles E).card):=by
  intro H
  let N:=H.filter fun x=>t∉S x
  have miss (x) (hx:x∈N):S x∩E=E.erase t:=by
    obtain ⟨h,tx⟩:=mem_filter.mp hx
    apply eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨rs,re⟩:=mem_inter.mp hr
      exact mem_erase.mpr ⟨fun e=>tx (e ▸ rs),re⟩
    rw [card_erase_of_mem te,ne]
    exact (mem_filter.mp h).2.1
  have one:N.card≤1:=by
    refine card_le_one.mpr fun x hx y hy=>?_
    exact conc_uniq gc ne el sz nu short zx cov unique clean
      (mem_filter.mp (mem_filter.mp hx).1).1 (mem_filter.mp (mem_filter.mp hy).1).1
      te (miss x hx) (by rw [← miss y hy]; exact inter_subset_left)
  have sub:H⊆N∪(a∩Z):=by
    intro x hx
    by_cases tx:t∈S x
    · obtain ⟨xz,_,no⟩:=mem_filter.mp hx
      have ax:a∉S x:=fun h=>no ⟨h,tx⟩
      have h:=sparse_inter_erase al (cov x xz).2.1 ax tx dj
      rw [(cov x xz).1,(cov x xz).2.2] at h
      refine mem_union_right _ (mem_inter.mpr ⟨?_,xz⟩)
      by_contra bad
      have sub:a⊆A.erase x:=fun z hz=>mem_erase.mpr ⟨fun e=>bad (e ▸ hz),al.sub hz⟩
      rw [inter_eq_left.mpr sub] at h
      omega
    exact mem_union_left _ (mem_filter.mpr ⟨hx,tx⟩)
  have hi:=(card_le_card sub).trans (card_union_le ..)
  have k:=rare a ac sa
  refine ⟨by omega,?_⟩
  intro two
  obtain ⟨x,hx⟩:=card_pos.mp (show 0 < N.card by omega)
  exact (four_loc (cov x (mem_filter.mp (mem_filter.mp hx).1).1) te
    (el t te) (sz t te) (miss x hx) ne).1
end LowFive


namespace LowFive
variable {A Z Y a b t:Finset Point} {x:Point} {S:Point → Finset (Finset Point)}
    {B C E F L:Finset (Finset Point)}

theorem selected_pay_six (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27) (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l → l∉C → l∉E → l.card≤4)
    (zx:Z⊆A) (zs:Z.card=12) (cov:∀x∈Z,IsCover A x (S x))
    (pairs:((C ×ˢ E).filter fun p=>Disjoint p.1 p.2).card+(∑ t∈E,(t∩Z).card)≤10)
    (unique:∀l∈C,l.card≠7 → (Z.filter fun x=>l∈S x).card≤1)
    (rare:∀l∈C,l.card=7 → (l∩Z).card≤1)
    (q:(∑ r∈E,(r∩Z).card)=6)
    (ac:a∈C) (sa:a.card=7) (te:t∈E) (dj:Disjoint a t)
    (sole:∀l∈C,l.card=7 → ∀r∈E,Disjoint l r → l=a∧r=t)
    (joint:(Z.filter fun x=>a∈S x∧t∈S x).card≤3)
    (al:IsLine A a) (lim:(Z.filter fun x=>E⊆S x).card≤1)
    {m:ℕ} (mm:m≤1) (floor:∀x∈Z,m≤(S x∩C).card) :
    23+m≤∑ x∈Z,(S x∩C).card:=by
  let H:=Z.filter fun x=>4≤(S x∩E).card∧¬(a∈S x∧t∈S x)
  let J:=Z.filter fun x=>a∈S x∧t∈S x
  let D:=Z.filter fun x=>a∈S x∧t∈S x∧(S x∩C).card=1
  have dn:D⊆J:=fun x hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1,(mem_filter.mp hx).2.2.1⟩
  have few:J.card≤3:=joint
  have d3:=(card_le_card dn).trans few
  obtain ⟨unpaid,deg⟩:=conc_anchor gc ne el sz nu short zx cov unique rare al ac sa te dj
    (fun l lc s r re dr=>(sole l lc s r re dr).2)
  have h2:H.card≤2:=unpaid
  have d1 (h:2≤ H.card):D.card≤1:=conc_once gc cap ne el sz nu out short zx cov ac sa te
    (fun r re dr=>(sole a ac sa r re dr).2) lim (deg h)
  let F:=C.erase a
  have subsid:((F ×ˢ E).filter fun p=>Disjoint p.1 p.2).card≤3:=by
    let R:=(C ×ˢ E).filter fun p=>Disjoint p.1 p.2
    have ss:((F ×ˢ E).filter fun p=>Disjoint p.1 p.2)⊆R.erase (a,t):=by
      rintro ⟨l,u⟩ h
      obtain ⟨hl,d⟩:=mem_filter.mp h
      obtain ⟨lf,ue⟩:=mem_product.mp hl
      obtain ⟨n,lc⟩:=mem_erase.mp lf
      exact mem_erase.mpr ⟨fun e=>n (congrArg Prod.fst e),
        mem_filter.mpr ⟨mem_product.mpr ⟨lc,ue⟩,d⟩⟩
    have k:=card_le_card ss
    have r:R.card≤4:=by unfold R; omega
    rw [card_erase_of_mem (mem_filter.mpr ⟨mem_product.mpr ⟨ac,te⟩,dj⟩)] at k
    unfold R at r
    omega
  have budget:=holes_sum_cap subsid (Z:=Z) (S:=S) (by
    intro l lf h
    obtain ⟨n,lc⟩:=mem_erase.mp lf
    obtain ⟨u,hu⟩:=card_pos.mp h
    exact unique l lc (fun seven=>n (sole l lc seven u (mem_filter.mp hu).1
      (mem_filter.mp hu).2).1))
  have each (x) (hx:x∈Z) :
      3≤(S x∩C).card+(∑ l∈S x∩F,holes E l) +
        (if x∈J then 1 else 0)+(if x∈D then 1 else 0)+(3-m)*(if x∈H then 1 else 0):=by
    by_cases p:a∈S x∧t∈S x
    · have pos:0 < (S x∩C).card:=card_pos.mpr ⟨a,mem_inter.mpr ⟨p.1,ac⟩⟩
      rw [if_pos (show x∈J from mem_filter.mpr ⟨hx,p⟩)]
      by_cases one:(S x∩C).card=1
      · rw [if_pos (show x∈D from mem_filter.mpr ⟨hx,p.1,p.2,one⟩)]
        omega
      omega
    by_cases large:4≤(S x∩E).card
    · have k:=floor x hx
      rw [if_pos (show x∈H from mem_filter.mpr ⟨hx,large,p⟩)]
      omega
    have clean (l) (hl:l∈S x∩C) (s:l.card=7):holes (S x∩E) l=0:=by
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro r hr
      obtain ⟨rm,d⟩:=mem_filter.mp hr
      obtain ⟨la,rt⟩:=sole l (mem_inter.mp hl).2 s r (mem_inter.mp rm).2 d
      exact p ⟨la ▸ (mem_inter.mp hl).1,rt ▸ (mem_inter.mp rm).1⟩
    have n:=selected_none gc ne el sz short zx zs cov hx clean rare (by omega)
    have k:=(selected_sparse gc cap ne el sz nu out short (zx hx) (cov x hx) clean n
      (by omega)).1
    have sub:S x∩F⊆S x∩C:=inter_subset_inter Subset.rfl (erase_subset ..)
    have h:(∑ l∈S x∩F,holes (S x∩E) l)=∑ l∈S x∩C,holes (S x∩E) l:=by
      apply sum_subset sub
      intro l hl no
      have la:l=a:=by
        by_contra bad
        exact no (mem_inter.mpr ⟨(mem_inter.mp hl).1,mem_erase.mpr ⟨bad,(mem_inter.mp hl).2⟩⟩)
      exact clean l hl (la.symm ▸ sa)
    have hi:(∑ l∈S x∩F,holes (S x∩E) l)≤∑ l∈S x∩F,holes E l :=
      sum_le_sum fun l _=>card_le_card (filter_subset_filter _ inter_subset_right)
    rw [h] at hi
    have kl:=k.trans (Nat.add_le_add_left hi _)
    omega
  have agg:=sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,sum_const,
    smul_eq_mul,zs,mul_one] at agg
  have ub (W:Finset Point):(Z∩W).card≤ W.card:=card_le_card inter_subset_right
  have pj:=ub J
  have ph:=ub H
  have pd:=ub D
  by_cases h:2≤ H.card
  · have k:=d1 h
    have v:=Nat.mul_le_mul_left (3-m) (ph.trans h2)
    omega
  have v:=Nat.mul_le_mul_left (3-m) (ph.trans (show H.card≤1 by omega))
  omega
end LowFive


namespace LowFive
variable {A Z Y a b t s:Finset Point} {x:Point} {S:Point → Finset (Finset Point)}
    {B C E F L R Q:Finset (Finset Point)}

theorem sparse_tax (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27) (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l → l∉C → l∉E → l.card≤4)
    (zx:Z⊆A) (zs:Z.card=12) (cov:∀x∈Z,IsCover A x (S x))
    (rare:∀l∈C,l.card=7 → (l∩Z).card≤1)
    (q:(∑ r∈E,(r∩Z).card)=6)
    (xz:x∈Z) (lo:(S x∩E).card≤3)
    (clean:∀l∈S x∩C,l.card=7 → holes (S x∩E) l=0) :
    3≤(S x∩C).card+∑ l∈S x∩(C.filter fun l=>l.card≠7),holes E l:=by
  have n:=selected_none gc ne el sz short zx zs cov xz clean rare (by omega)
  have k:=(selected_sparse gc cap ne el sz nu out short (zx xz) (cov x xz) clean n lo).1
  let F:=C.filter fun l=>l.card≠7
  have sub:S x∩F⊆S x∩C:=inter_subset_inter Subset.rfl (filter_subset ..)
  have h:(∑ l∈S x∩F,holes (S x∩E) l)=∑ l∈S x∩C,holes (S x∩E) l:=by
    apply sum_subset sub
    intro l hl no
    exact clean l hl (by
      by_contra bad
      exact no (mem_inter.mpr ⟨(mem_inter.mp hl).1,mem_filter.mpr ⟨(mem_inter.mp hl).2,bad⟩⟩))
  have hi:(∑ l∈S x∩F,holes (S x∩E) l)≤∑ l∈S x∩F,holes E l :=
    sum_le_sum fun l _=>card_le_card (filter_subset_filter _ inter_subset_right)
  rw [h] at hi
  exact k.trans (Nat.add_le_add_left hi _)

theorem select_or_on (al:IsLine A a) (sa:a.card=7)
    (cov:IsCover A x B) (tx:t∈B) (dj:Disjoint a t) :
    a∈B∨x∈a:=by
  by_cases ax:a∈B
  · exact Or.inl ax
  refine Or.inr ?_
  have h:=sparse_inter_erase al cov.2.1 ax tx dj
  rw [cov.1,cov.2.2] at h
  by_contra bad
  have sub:a⊆A.erase x:=fun z hz=>mem_erase.mpr ⟨fun e=>bad (e ▸ hz),al.sub hz⟩
  rw [inter_eq_left.mpr sub] at h
  omega

theorem normal_tax (pairs:((C ×ˢ E).filter fun p=>Disjoint p.1 p.2).card≤4)
    (unique:∀l∈C,l.card≠7 → (Z.filter fun x=>l∈S x).card≤1)
    (many:2≤∑ l∈C.filter (fun l=>l.card=7),gap E l) :
    (∑ x∈Z,∑ l∈S x∩(C.filter fun l=>l.card≠7),holes E l)≤2:=by
  let F:=C.filter fun l=>l.card≠7
  have eq:(∑ l∈C,holes E l)≤4:=by
    rw [card_filter,sum_product] at pairs
    unfold holes
    simp_rw [card_filter]
    exact pairs
  have add:=sum_filter_add_sum_filter_not C (fun l=>l.card=7) (holes E)
  change 2≤∑ l∈C.filter (fun l=>l.card=7),holes E l at many
  have cost:(∑ l∈F,holes E l)≤2:=by unfold F; simp only [ne_eq]; omega
  apply holes_sum_cap
  · rw [card_filter,sum_product]
    unfold holes at cost
    simp_rw [card_filter] at cost
    exact cost
  intro l lf _
  exact unique l (mem_filter.mp lf).1 (mem_filter.mp lf).2
end LowFive


namespace LowFive
variable {A Z a b c t u v:Finset Point} {x:Point} {S:Point → Finset (Finset Point)}
    {B C E:Finset (Finset Point)}

theorem triple_one (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27) (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l → l∉C → l∉E → l.card≤4)
    (zx:Z⊆A) (cov:∀x∈Z,IsCover A x (S x))
    (ac:a∈C) (sa:a.card=7) (hit:∀l∈E,Disjoint a l → l=t)
    (bl:IsLine A b) (bc:b∈C) (sb:b.card=7)
    (cl:IsLine A c) (cc:c∈C) (sc:c.card=7)
    (ab:a≠b) (ca:a≠c)
    (ue:u∈E) (ve:v∈E) (uv:u≠v)
    (bu:Disjoint b u) (cv:Disjoint c v)
    (offb:∀x∈Z,x∈b → x∉E.biUnion id)
    (offc:∀x∈Z,x∈c → x∉E.biUnion id)
    (dj:∀x∈Z,x∈b → x∉c) :
    (Z.filter fun x=>a∈S x∧(S x∩C).card=1).card≤1:=by
  let F:=(E.erase u).erase v
  have size:F.card=3:=by
    unfold F
    rw [card_erase_of_mem (mem_erase.mpr ⟨uv.symm,ve⟩),card_erase_of_mem ue,ne]
  let D:=Z.filter fun x=>a∈S x∧(S x∩C).card=1
  have sub (x) (hx:x∈D):F⊆S x∩E∧(S x∩E).card≤4:=by
    obtain ⟨xz,ax,one⟩:=mem_filter.mp hx
    have p:=conc_c1 gc cap ne el sz nu out short (zx xz) (cov x xz) ac hit ax one
    have xb (h:u∈S x):x∈b :=
      (select_or_on bl sb (cov x xz) h bu).resolve_left fun k =>
        ab (card_le_one.mp one.le a (mem_inter.mpr ⟨ax,ac⟩) b (mem_inter.mpr ⟨k,bc⟩))
    have xc (h:v∈S x):x∈c :=
      (select_or_on cl sc (cov x xz) h cv).resolve_left fun k =>
        ca (card_le_one.mp one.le a (mem_inter.mpr ⟨ax,ac⟩) c (mem_inter.mpr ⟨k,cc⟩))
    have m (l) (le:l∈E) (no:l∉S x):S x∩E⊆E.erase l:=by
      intro r hr
      exact mem_erase.mpr ⟨fun e=>no (e ▸ (mem_inter.mp hr).1),(mem_inter.mp hr).2⟩
    by_cases small:(S x∩E).card=3
    · have xu:=(union_grid (cov x xz) ne el sz nu small).1
      have ru:=m u ue (fun h=>offb x xz (xb h) xu)
      have rv:=m v ve (fun h=>offc x xz (xc h) xu)
      have q:S x∩E⊆F:=fun l hl=>mem_erase.mpr ⟨(mem_erase.mp (rv hl)).1,ru hl⟩
      exact ⟨(eq_of_subset_of_card_le q (size.trans small.symm).le).ge,by omega⟩
    have k (l) (le:l∈E) (no:l∉S x) (inc:F⊆E.erase l) :
        F⊆S x∩E∧(S x∩E).card≤4:=by
      have n:(E.erase l).card=4:=by rw [card_erase_of_mem le,ne]
      rw [eq_of_subset_of_card_le (m l le no) (by omega)]
      exact ⟨inc,n.le⟩
    by_cases h:u∈S x
    · exact k v ve (fun j=>dj x xz (xb h) (xc j))
        (fun l hl=>mem_erase.mpr ⟨(mem_erase.mp hl).1,(mem_erase.mp (mem_erase.mp hl).2).2⟩)
    exact k u ue h (erase_subset ..)
  refine card_le_one.mpr fun x hx y hy=>?_
  by_contra diff
  obtain ⟨xz,ax,one⟩:=mem_filter.mp hx
  obtain ⟨yz,ay,_⟩:=mem_filter.mp hy
  have inc:F⊆S x∩S y∩E:=by
    intro l hl
    obtain ⟨lx,le⟩:=mem_inter.mp ((sub x hx).1 hl)
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨lx,(mem_inter.mp ((sub y hy).1 hl)).1⟩,le⟩
  exact conc_single gc sz short (zx xz) (zx yz) diff (cov x xz) (cov y yz) ax ay ac sa hit one
    (size.ge.trans (card_le_card inc))
    ((card_le_card (inter_subset_inter inter_subset_left Subset.rfl)).trans (sub x hx).2)
end LowFive


namespace LowFive
variable {A Z a b c t u v:Finset Point} {x:Point} {S:Point → Finset (Finset Point)}
    {B C E:Finset (Finset Point)}

theorem no_triple (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27) (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l → l∉C → l∉E → l.card≤4)
    (zx:Z⊆A) (cov:∀x∈Z,IsCover A x (S x))
    (zs:Z.card=12)
    (rare:∀l∈C,l.card=7 → (l∩Z).card≤1)
    (q:(∑ r∈E,(r∩Z).card)=6)
    (unique:∀l∈C,l.card≠7 → (Z.filter fun x=>l∈S x).card≤1)
    (pairs:((C ×ˢ E).filter fun p=>Disjoint p.1 p.2).card≤4)
    (many:2≤∑ l∈C.filter (fun l=>l.card=7),gap E l)
    (upper:(∑ x∈Z,(S x∩C).card)≤21)
    (al:IsLine A a) (ac:a∈C) (sa:a.card=7)
    (bl:IsLine A b) (bc:b∈C) (sb:b.card=7)
    (cl:IsLine A c) (cc:c∈C) (sc:c.card=7)
    (ab:a≠b) (ca:a≠c) (cb:b≠c)
    (te:t∈E) (ue:u∈E) (ve:v∈E)
    (tu:t≠u) (tv:t≠v) (uv:u≠v)
    (at':Disjoint a t) (bu:Disjoint b u) (cv:Disjoint c v)
    (offa:∀x∈Z,x∈a → x∉E.biUnion id)
    (offb:∀x∈Z,x∈b → x∉E.biUnion id)
    (offc:∀x∈Z,x∈c → x∉E.biUnion id)
    (dab:∀x∈Z,x∈a → x∉b)
    (dac:∀x∈Z,x∈a → x∉c)
    (dbc:∀x∈Z,x∈b → x∉c)
    (ja:(Z.filter fun x=>a∈S x∧t∈S x).card≤3)
    (jb:(Z.filter fun x=>b∈S x∧u∈S x).card≤3)
    (jc:(Z.filter fun x=>c∈S x∧v∈S x).card≤3)
    (sole:∀l∈C,l.card=7 → ∀r∈E,Disjoint l r →
      (l=a∧r=t)∨(l=b∧r=u)∨(l=c∧r=v)):False:=by
  have ha (l) (le:l∈E) (d:Disjoint a l):l=t:=by
    rcases sole a ac sa l le d with h|h|h
    · exact h.2
    · exact absurd h.1 ab
    exact absurd h.1 ca
  have hb (l) (le:l∈E) (d:Disjoint b l):l=u:=by
    rcases sole b bc sb l le d with h|h|h
    · exact absurd h.1 ab.symm
    · exact h.2
    exact absurd h.1 cb
  have hc (l) (le:l∈E) (d:Disjoint c l):l=v:=by
    rcases sole c cc sc l le d with h|h|h
    · exact absurd h.1 ca.symm
    · exact absurd h.1 cb.symm
    exact h.2
  let J:=fun l r=>Z.filter fun x=>l∈S x∧r∈S x
  let D:=fun l=>Z.filter fun x=>l∈S x∧(S x∩C).card=1
  have oa:(D a).card≤1:=triple_one gc cap ne el sz nu out short zx cov ac sa ha
    bl bc sb cl cc sc ab ca ue ve uv bu cv offb offc dbc
  have ob:(D b).card≤1:=triple_one gc cap ne el sz nu out short zx cov bc sb hb
    al ac sa cl cc sc ab.symm cb te ve tv at' cv offa offc dac
  have oc:(D c).card≤1:=triple_one gc cap ne el sz nu out short zx cov cc sc hc
    al ac sa bl bc sb ca.symm cb.symm te ue tu at' bu offa offb dab
  let W:=J a t∪(J b u∪J c v)
  let R:=D a∪(D b∪D c)
  let F:=C.filter fun l=>l.card≠7
  have w:W.card≤9 :=
    (card_union_le ..).trans (Nat.add_le_add ja ((card_union_le ..).trans (Nat.add_le_add jb jc)))
  have r:R.card≤3 :=
    (card_union_le ..).trans (Nat.add_le_add oa ((card_union_le ..).trans (Nat.add_le_add ob oc)))
  have each (x) (hx:x∈Z) :
      3≤(S x∩C).card+(∑ l∈S x∩F,holes E l) +
        (if x∈W then 1 else 0)+(if x∈R then 1 else 0):=by
    by_cases xw:x∈W
    · rw [if_pos xw]
      have pay (l) (lc:l∈C) (lx:l∈S x) (p:D l⊆R) :
          2≤(S x∩C).card+(if x∈R then 1 else 0):=by
        have pos:0 < (S x∩C).card:=card_pos.mpr ⟨l,mem_inter.mpr ⟨lx,lc⟩⟩
        split
        · omega
        rename_i h
        have neq:(S x∩C).card≠1:=fun e=>h (p (mem_filter.mpr ⟨hx,lx,e⟩))
        omega
      have hi:2≤(S x∩C).card+(if x∈R then 1 else 0):=by
        rcases mem_union.mp xw with h|h
        · exact pay a ac (mem_filter.mp h).2.1 subset_union_left
        rcases mem_union.mp h with i|i
        · exact pay b bc (mem_filter.mp i).2.1 (subset_union_left.trans subset_union_right)
        exact pay c cc (mem_filter.mp i).2.1 (subset_union_right.trans subset_union_right)
      omega
    have xa (tx:t∈S x):x∈a :=
      (select_or_on al sa (cov x hx) tx at').resolve_left fun ax =>
        xw (mem_union_left _ (mem_filter.mpr ⟨hx,ax,tx⟩))
    have xb (ux:u∈S x):x∈b :=
      (select_or_on bl sb (cov x hx) ux bu).resolve_left fun bx =>
        xw (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hx,bx,ux⟩)))
    have xc (vx:v∈S x):x∈c :=
      (select_or_on cl sc (cov x hx) vx cv).resolve_left fun cx =>
        xw (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hx,cx,vx⟩)))
    have small (i j) (ie:i∈E) (je:j∈E) (ij:i≠j) (ix:i∉S x) (jx:j∉S x) :
        (S x∩E).card≤3:=by
      have sub:S x∩E⊆(E.erase i).erase j:=by
        intro l hl
        obtain ⟨lx,le⟩:=mem_inter.mp hl
        exact mem_erase.mpr ⟨fun e=>jx (e ▸ lx),mem_erase.mpr ⟨fun e=>ix (e ▸ lx),le⟩⟩
      have h:=card_le_card sub
      rw [card_erase_of_mem (mem_erase.mpr ⟨ij.symm,je⟩),card_erase_of_mem ie,ne] at h
      exact h
    have lo:(S x∩E).card≤3:=by
      by_cases ht:t∈S x
      · exact small u v ue ve uv (fun h=>dab x hx (xa ht) (xb h)) (fun h=>dac x hx (xa ht) (xc h))
      by_cases hu:u∈S x
      · exact small t v te ve tv ht (fun h=>dbc x hx (xb hu) (xc h))
      exact small t u te ue tu ht hu
    have clean (l) (hl:l∈S x∩C) (sev:l.card=7):holes (S x∩E) l=0:=by
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨mi,d⟩:=mem_filter.mp hi
      obtain ⟨ix,ie⟩:=mem_inter.mp mi
      obtain ⟨lx,lc⟩:=mem_inter.mp hl
      rcases sole l lc sev i ie d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact xw (mem_union_left _ (mem_filter.mpr ⟨hx,lx,ix⟩))
      · exact xw (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hx,lx,ix⟩)))
      exact xw (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hx,lx,ix⟩)))
    have k:=sparse_tax gc cap ne el sz nu out short zx zs cov rare q hx lo clean
    unfold F
    omega
  have agg:=sum_le_sum each
  simp only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,sum_const,
    smul_eq_mul,zs,mul_one] at agg
  have wi:(Z∩W).card≤9:=(card_le_card inter_subset_right).trans w
  have ri:(Z∩R).card≤3:=(card_le_card inter_subset_right).trans r
  have k:=normal_tax pairs unique many
  unfold F at agg
  omega
end LowFive


namespace LowFive
variable {A Z Y a b t s:Finset Point} {x:Point} {S:Point → Finset (Finset Point)}
    {B C E F L R Q:Finset (Finset Point)}

theorem mark_disjoint (al:IsLine A a) (bl:IsLine A b) (ab:a≠b)
    (sub:Disjoint Y Z) (small:Y.card≤3)
    (ma:2≤(a∩Y).card) (mb:2≤(b∩Y).card)
    (xz:x∈Z) (xa:x∈a) (xb:x∈b):False:=by
  have n:((a∩Y)∪(b∩Y)).card≤ Y.card :=
    card_le_card (union_subset inter_subset_right inter_subset_right)
  have u:=card_union_add_card_inter (a∩Y) (b∩Y)
  obtain ⟨y,hy⟩:=card_pos.mp (show 0 < ((a∩Y)∩(b∩Y)).card by omega)
  obtain ⟨ha,hb⟩:=mem_inter.mp hy
  have xy:=card_le_one.mp (al.overlap bl ab) x (mem_inter.mpr ⟨xa,xb⟩) y
    (mem_inter.mpr ⟨(mem_inter.mp ha).1,(mem_inter.mp hb).1⟩)
  exact disjoint_left.mp sub (mem_inter.mp ha).2 (xy ▸ xz)

theorem mark_off (el:∀t∈E,IsLine A t)
    (sz:∀t∈E,t.card=6) (ne:E.card=5)
    (al:IsLine A a) (sa:a.card=7) (rare:(a∩Z).card≤1)
    (bl:IsLine A b) (ab:a≠b) (ga:gap E a=1)
    (small:(A \ (E.biUnion id∪Z)).card≤3)
    (mb:2≤(b∩(A \ (E.biUnion id∪Z))).card)
    (xz:x∈Z) (xa:x∈a):x∉E.biUnion id:=by
  intro xu
  let Y:=A \ (E.biUnion id∪Z)
  have n:((a∩Y)∪(b∩Y)).card≤ Y.card :=
    card_le_card (union_subset inter_subset_right inter_subset_right)
  have u:=card_union_add_card_inter (a∩Y) (b∩Y)
  have v:((a∩Y)∩(b∩Y)).card≤1 :=
    (card_le_card (inter_subset_inter inter_subset_left inter_subset_left)).trans (al.overlap bl ab)
  change Y.card≤3 at small
  change 2≤(b∩Y).card at mb
  have bound:(a∩Y).card≤2:=by omega
  have sub':a∩Z⊆a∩E.biUnion id:=by
    intro y hy
    have eq:=card_le_one.mp rare y hy x (mem_inter.mpr ⟨xa,xz⟩)
    exact eq.symm ▸ (show x∈a∩E.biUnion id from mem_inter.mpr ⟨xa,xu⟩)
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
  have nn:=(card_le_card sub).trans card_biUnion_le
  unfold Y at bound
  rw [← inter_sdiff_assoc,inter_eq_left.mpr al.sub] at bound
  have r:=card_sdiff_add_card_inter a (E.biUnion id∪Z)
  rw [inter_union_distrib_left,union_eq_left.mpr sub'] at r
  unfold gap at ga
  omega
end LowFive


section
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}

theorem few_bound (cov:IsCover A x B)
    (ne:E.card=4) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6) :
    let u:=(B∩E).card
    (E.biUnion id).card≤6*u+1+(7 - u)*(4 - u):=by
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
      ((E \ B).biUnion fun t=>l∩t).card≤4 - u:=by
    have hit (t) (ht:t∈E \ B):(l∩t).card≤1 :=
      (cov.2.1 l (mem_sdiff.mp hl).1).overlap (el t (mem_sdiff.mp ht).1)
        fun e=>(mem_sdiff.mp hl).2 (e.symm ▸ (mem_sdiff.mp ht).1)
    have h:=card_biUnion_le.trans (sum_le_sum hit)
    have n:=card_sdiff_add_card_inter E B
    rw [inter_comm,ne] at n
    rw [sum_const,smul_eq_mul,mul_one] at h
    exact h.trans (by unfold u; omega)
  have right:rem.card≤(7 - u)*(4 - u):=by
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

theorem few_split (cov:IsCover A x B)
    (ne:E.card=4) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=24) :
    (B∩E).card≤1∨E⊆B:=by
  by_cases sub:E⊆B
  · exact Or.inr sub
  left
  have h:(B∩E).card < 4:=by
    have ss:B∩E⊆E:=inter_subset_right
    by_contra! ge
    have eq:=eq_of_subset_of_card_le ss (ne.trans_le ge)
    exact sub (eq ▸ (show B∩E⊆B from inter_subset_left))
  have b:=few_bound cov ne el sz
  dsimp only at b
  rw [nu] at b
  generalize (B∩E).card=k at *
  interval_cases k <;> norm_num at *
end


namespace LowFive
variable {A Z Y a b t s:Finset Point} {x:Point} {S:Point → Finset (Finset Point)}
    {B C E F L R Q:Finset (Finset Point)}

theorem star_forced (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27) (cx:IsCover A x B)
    (off:x∉E.biUnion id) (hi:3≤(B∩E).card) (no:¬ E⊆B) :
    ∃r∈E,((E.erase r).biUnion id).card=24:=by
  obtain ⟨r,re,rb⟩:=not_subset.mp no
  have sm:(B∩E).card≠3:=fun e=>off (union_grid cx ne el sz nu e).1
  have eq:B∩E=E.erase r:=by
    have sub:B∩E⊆E.erase r:=fun l hl =>
      mem_erase.mpr ⟨fun h=>rb (h ▸ (mem_inter.mp hl).1),(mem_inter.mp hl).2⟩
    exact eq_of_subset_of_card_le sub (by rw [card_erase_of_mem re,ne]; omega)
  have k:=four_loc cx re (el r re) (sz r re) eq ne
  have n:(t:Finset Point) → t∈E → x∉t:=fun t te xt=>off (mem_biUnion.mpr ⟨t,te,xt⟩)
  have h:=four_size re nu (sz r re)
  have u:=card_biUnion_le_card_mul (E.erase r) id 6
    (fun l hl=>(sz l (mem_of_mem_erase hl)).le)
  rw [card_erase_of_mem re,ne] at u
  have m:(r∩doubles E).card≠2:=fun e=>n r re (k.2 e)
  exact ⟨r,re,by omega⟩

theorem star_forces (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (te:t∈E) (full:((E.erase t).biUnion id).card=24)
    (cx:IsCover A x B) (hi:3≤(B∩E).card) :
    E.erase t⊆B:=by
  have c:=few_split cx (show (E.erase t).card=4 by rw [card_erase_of_mem te,ne])
    (fun l m=>el l (mem_of_mem_erase m)) (fun l m=>sz l (mem_of_mem_erase m)) full
  rcases c with bad|yes
  · have sub:B∩E⊆insert t (B∩E.erase t):=by
      intro l hl
      by_cases e:l=t
      · exact mem_insert.mpr (Or.inl e)
      exact mem_insert_of_mem (mem_inter.mpr ⟨(mem_inter.mp hl).1,mem_erase.mpr ⟨e,(mem_inter.mp hl).2⟩⟩)
    have k:=(card_le_card sub).trans (card_insert_le ..)
    omega
  exact yes

theorem star_unique (gc:IsGC 7 A) (ne:E.card=5)
    (sz:∀l∈E,l.card=6)
    (short:∀l,IsLine A l → l∉C → l∉E → l.card≤4)
    (zx:Z⊆A) (cov:∀x∈Z,IsCover A x (S x))
    (ac:a∈C) (sa:a.card=7)
    (hit:∀l∈E,Disjoint a l → l=t)
    (lim:(Z.filter fun x=>E⊆S x).card≤1)
    (nf:F.card=4) (sub:F⊆E) :
    (Z.filter fun x=>a∈S x∧(S x∩C).card=1∧F⊆S x).card≤1:=by
  refine card_le_one.mpr ?_
  intro x hx y hy
  obtain ⟨xz,ax,one,fx⟩:=mem_filter.mp hx
  obtain ⟨yz,ay,_,fy⟩:=mem_filter.mp hy
  by_contra n
  have h:=card_le_card (subset_inter (subset_inter fx fy) sub)
  refine conc_single gc sz short (zx xz) (zx yz) n (cov x xz) (cov y yz) ax ay ac sa hit one
    (by omega) ?_
  by_contra! big
  have eq:=eq_of_subset_of_card_le (show (S x∩S y)∩E⊆E from inter_subset_right)
    (ne.trans_le big)
  have m:=inter_eq_right.mp eq
  exact n (card_le_one.mp lim x (mem_filter.mpr ⟨xz,m.trans inter_subset_left⟩)
    y (mem_filter.mpr ⟨yz,m.trans inter_subset_right⟩))
end LowFive


namespace LowFive
variable {A Z Y a b t s:Finset Point} {x:Point} {S:Point → Finset (Finset Point)}
    {B C E F L R Q:Finset (Finset Point)}
noncomputable def jointMarked (Z:Finset Point) (S:Point → Finset (Finset Point)) (E L:Finset (Finset Point)) :=
  Z.filter fun x=>∃l∈L,l∈S x∧∃r∈E,r∈S x∧Disjoint l r

theorem one_col (gl:gap E a=1) (te:t∈E) (at':Disjoint a t)
    (r) (re:r∈E) (d:Disjoint a r):r=t :=
  card_le_one.mp gl.le r (mem_filter.mpr ⟨re,d⟩) t (mem_filter.mpr ⟨te,at'⟩)

theorem joint_price (cov:∀x∈Z,IsCover A x (S x))
    (al:IsLine A a) (sa:a.card=7) (ra:(a∩Z).card≤1)
    (bl:IsLine A b) (sb:b.card=7) (rb:(b∩Z).card≤1)
    (ab:a≠b) (te:t∈E) (at':Disjoint a t) (se:s∈E) (bs:Disjoint b s)
    (am:a∈L) (bm:b∈L)
    (single:∀l∈L,gap E l=1)
    (sole:∀l∈L,∀r∈E,Disjoint l r → r=t∨r=s)
    (ja:(Z.filter fun x=>a∈S x∧t∈S x).card≤3)
    (jb:(Z.filter fun x=>b∈S x∧s∈S x).card≤3) :
    (jointMarked Z S E L).card≤4+L.card:=by
  let Ja:=Z.filter fun x=>a∈S x∧t∈S x
  let Jb:=Z.filter fun x=>b∈S x∧s∈S x
  let R:=(L.erase a).erase b
  let V:=fun l=>Z.filter fun x=>x∉Ja∪Jb∧∃r∈E,r∈S x∧Disjoint l r
  have sub:jointMarked Z S E L⊆Ja∪Jb∪R.biUnion V:=by
    intro x hx
    obtain ⟨xz,l,lm,lx,r,re,rx,d⟩:=mem_filter.mp hx
    by_cases h:x∈Ja∪Jb
    · exact mem_union_left _ h
    have la:l≠a:=by
      rintro rfl
      obtain rfl:=one_col (single l lm) te at' r re d
      exact h (mem_union_left _ (mem_filter.mpr ⟨xz,lx,rx⟩))
    have lb:l≠b:=by
      rintro rfl
      obtain rfl:=one_col (single l lm) se bs r re d
      exact h (mem_union_right _ (mem_filter.mpr ⟨xz,lx,rx⟩))
    exact mem_union_right _ (mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨lb,mem_erase.mpr ⟨la,lm⟩⟩,
      mem_filter.mpr ⟨xz,h,r,re,rx,d⟩⟩)
  have per (l) (lr:l∈R):(V l).card≤1:=by
    have lm:l∈L:=mem_of_mem_erase (mem_of_mem_erase lr)
    obtain ⟨r,hr⟩:=card_pos.mp (show 0 < (E.filter fun r=>Disjoint l r).card from
      (show 0 < gap E l by rw [single l lm]; decide))
    obtain ⟨re,d⟩:=mem_filter.mp hr
    rcases sole l lm r re d with rfl|rfl
    · refine (card_le_card ?_).trans ra
      intro x hx
      obtain ⟨xz,no,u,ue,ux,du⟩:=mem_filter.mp hx
      obtain rfl:=one_col (single l lm) re d u ue du
      rcases select_or_on al sa (cov x xz) ux at' with ax|xa
      · exact False.elim (no (mem_union_left _ (mem_filter.mpr ⟨xz,ax,ux⟩)))
      exact mem_inter.mpr ⟨xa,xz⟩
    refine (card_le_card ?_).trans rb
    intro x hx
    obtain ⟨xz,no,u,ue,ux,du⟩:=mem_filter.mp hx
    obtain rfl:=one_col (single l lm) re d u ue du
    rcases select_or_on bl sb (cov x xz) ux bs with bx|xb
    · exact False.elim (no (mem_union_right _ (mem_filter.mpr ⟨xz,bx,ux⟩)))
    exact mem_inter.mpr ⟨xb,xz⟩
  have p:=(card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_union_le ..) (card_biUnion_le.trans (sum_le_sum per))))
  rw [sum_const,smul_eq_mul,mul_one] at p
  have h:R.card+2=L.card:=by
    have n:=card_erase_add_one (mem_erase.mpr ⟨ab.symm,bm⟩)
    have k:=card_erase_add_one am
    unfold R
    omega
  change Ja.card≤3 at ja
  change Jb.card≤3 at jb
  omega
end LowFive


namespace LowFive
variable {A Z Y a b t s:Finset Point} {x:Point} {S:Point → Finset (Finset Point)}
    {B C E F L R Q:Finset (Finset Point)}

theorem nonstar_limit (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27) (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l → l∉C → l∉E → l.card≤4)
    (zx:Z⊆A) (cov:∀x∈Z,IsCover A x (S x))
    (marks:∀l∈L,l∈C∧l.card=7)
    (al:IsLine A a) (sa:a.card=7)
    (bl:IsLine A b) (sb:b.card=7)
    (ts:t≠s) (te:t∈E) (at':Disjoint a t) (se:s∈E) (bs:Disjoint b s)
    (am:a∈L) (bm:b∈L)
    (single:∀l∈L,gap E l=1)
    (offa:∀x∈Z,x∈a → x∉E.biUnion id)
    (offb:∀x∈Z,x∈b → x∉E.biUnion id)
    (dab:∀x∈Z,x∈a → x∉b)
    (sole:∀l∈L,∀r∈E,Disjoint l r → r=t∨r=s)
    (ja:(Z.filter fun x=>a∈S x∧t∈S x).card≤3)
    (jb:(Z.filter fun x=>b∈S x∧s∈S x).card≤3)
    (star:¬ ∃r∈E,((E.erase r).biUnion id).card=24) :
    let J:=jointMarked Z S E L
    let D:=J.filter fun x=>(S x∩C).card=1
    let H:=Z.filter fun x=>4≤(S x∩E).card∧x∉J
    D.card+3*H.card≤6:=by
  intro J D H
  let Ja:=Z.filter fun x=>a∈S x∧t∈S x
  let Jb:=Z.filter fun x=>b∈S x∧s∈S x
  have force (x) (xz:x∈Z) (large:3≤(S x∩E).card) (chosen:t∈S x∨s∈S x) :
      x∈Ja∪Jb:=by
    by_contra n
    have onA (tx:t∈S x):x∈a:=by
      rcases select_or_on al sa (cov x xz) tx at' with ax|xa
      · exact False.elim (n (mem_union_left _ (mem_filter.mpr ⟨xz,ax,tx⟩)))
      exact xa
    have onB (sx:s∈S x):x∈b:=by
      rcases select_or_on bl sb (cov x xz) sx bs with bx|xb
      · exact False.elim (n (mem_union_right _ (mem_filter.mpr ⟨xz,bx,sx⟩)))
      exact xb
    have off:=chosen.elim (fun tx=>offa x xz (onA tx)) (fun sx=>offb x xz (onB sx))
    have no:¬ E⊆S x:=fun u=>dab x xz (onA (u te)) (onB (u se))
    exact star (star_forced ne el sz nu (cov x xz) off large no)
  have sub:D⊆Ja∪Jb:=by
    intro x hx
    obtain ⟨xj,c⟩:=mem_filter.mp hx
    obtain ⟨xz,l,lm,lx,u,ue,ux,du⟩:=mem_filter.mp xj
    have many:=conc_c1 gc cap ne el sz nu out short (zx xz) (cov x xz)
      (marks l lm).1 (one_col (single l lm) ue du) lx c
    apply force x xz many
    rcases sole l lm u ue du with rfl|rfl
    · exact Or.inl ux
    exact Or.inr ux
  have zero:H.card=0:=by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨xz,large,no⟩:=mem_filter.mp hx
    have chosen:t∈S x∨s∈S x:=by
      by_contra! h
      have k:({t,s}:Finset _)⊆E \ S x :=
        insert_subset (mem_sdiff.mpr ⟨te,h.1⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨se,h.2⟩))
      have m:=card_le_card k
      rw [card_pair ts] at m
      have p:=card_sdiff_add_card_inter E (S x)
      rw [inter_comm,ne] at p
      omega
    rcases mem_union.mp (force x xz (by omega) chosen) with xa|xb
    · obtain ⟨_,ax,tx⟩:=mem_filter.mp xa
      exact no (mem_filter.mpr ⟨xz,a,am,ax,t,te,tx,at'⟩)
    obtain ⟨_,bx,sx⟩:=mem_filter.mp xb
    exact no (mem_filter.mpr ⟨xz,b,bm,bx,s,se,sx,bs⟩)
  have sum:=(card_le_card sub).trans (card_union_le ..)
  change Ja.card≤3 at ja
  change Jb.card≤3 at jb
  omega
end LowFive


namespace LowFive
variable {A Z Y a b t s:Finset Point} {x:Point} {S:Point → Finset (Finset Point)}
    {B C E F L R Q:Finset (Finset Point)}

theorem star_limit (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27) (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l → l∉C → l∉E → l.card≤4)
    (zx:Z⊆A) (cov:∀x∈Z,IsCover A x (S x))
    (marks:∀l∈L,l∈C∧l.card=7)
    (al:IsLine A a) (sa:a.card=7)
    (bl:IsLine A b) (sb:b.card=7)
    (ts:t≠s) (te:t∈E) (at':Disjoint a t) (se:s∈E) (bs:Disjoint b s)
    (am:a∈L) (bm:b∈L)
    (single:∀l∈L,gap E l=1)
    (ra:(a∩Z).card≤1) (rb:(b∩Z).card≤1)
    (lim:(Z.filter fun x=>E⊆S x).card≤1)
    (few:L.card≤3)
    (star:∃r∈E,((E.erase r).biUnion id).card=24) :
    let J:=jointMarked Z S E L
    let D:=J.filter fun x=>(S x∩C).card=1
    let H:=Z.filter fun x=>4≤(S x∩E).card∧x∉J
    D.card+3*H.card≤6:=by
  intro J D H
  obtain ⟨r,re,n⟩:=star
  let F:=E.erase r
  have own (x) (xz:x∈Z) (large:3≤(S x∩E).card):F⊆S x :=
    star_forces ne el sz re n (cov x xz) large
  have one:H.card≤1:=by
    by_cases rt:t=r
    · have sf:s∈F:=mem_erase.mpr ⟨fun e=>ts (rt.trans e.symm),se⟩
      refine (card_le_card ?_).trans rb
      intro x hx
      obtain ⟨xz,large,no⟩:=mem_filter.mp hx
      have sx:=own x xz (by omega) sf
      rcases select_or_on bl sb (cov x xz) sx bs with bx|xb
      · exact False.elim (no (mem_filter.mpr ⟨xz,b,bm,bx,s,se,sx,bs⟩))
      exact mem_inter.mpr ⟨xb,xz⟩
    have tf:t∈F:=mem_erase.mpr ⟨rt,te⟩
    refine (card_le_card ?_).trans ra
    intro x hx
    obtain ⟨xz,large,no⟩:=mem_filter.mp hx
    have tx:=own x xz (by omega) tf
    rcases select_or_on al sa (cov x xz) tx at' with ax|xa
    · exact False.elim (no (mem_filter.mpr ⟨xz,a,am,ax,t,te,tx,at'⟩))
    exact mem_inter.mpr ⟨xa,xz⟩
  let V:=fun l=>Z.filter fun x=>l∈S x∧(S x∩C).card=1∧F⊆S x
  have sub:D⊆L.biUnion V:=by
    intro x hx
    obtain ⟨xj,c⟩:=mem_filter.mp hx
    obtain ⟨xz,l,lm,lx,u,ue,_,du⟩:=mem_filter.mp xj
    have many:=conc_c1 gc cap ne el sz nu out short (zx xz) (cov x xz)
      (marks l lm).1 (one_col (single l lm) ue du) lx c
    exact mem_biUnion.mpr ⟨l,lm,mem_filter.mpr ⟨xz,lx,c,own x xz many⟩⟩
  have per (l) (lm:l∈L):(V l).card≤1:=by
    obtain ⟨u,hu⟩:=card_pos.mp (show 0 < (E.filter fun u=>Disjoint l u).card from
      (show 0 < gap E l by rw [single l lm]; decide))
    obtain ⟨ue,du⟩:=mem_filter.mp hu
    exact star_unique gc ne sz short zx cov (marks l lm).1 (marks l lm).2
      (one_col (single l lm) ue du) lim (by unfold F; rw [card_erase_of_mem re,ne]) (erase_subset ..)
  have z:=(card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum per))
  rw [sum_const,smul_eq_mul,mul_one] at z
  omega
end LowFive


namespace LowFive
variable {A Z Y a b t:Finset Point} {x:Point} {S:Point → Finset (Finset Point)}
    {B C E F L:Finset (Finset Point)}

theorem two_upper {G:Finset (Finset (Finset Point))}
    (g:G.card=4)
    (fam:∀R∈G,∀l∈R,IsLine A l)
    (dis:∀R∈G,∀Q∈G,R≠Q → Disjoint R Q)
    (ne:E.card=5)
    (q:(∑ r∈E,(r∩Z).card)=6) (six:(E.biUnion id∩Z).card=6)
    (few:(((G.biUnion id).filter (fun l=>l.card≠7) ×ˢ E).filter fun p=>Disjoint p.1 p.2).card≤2)
    (row:∀D∈G,
      let k:=(D.filter fun l=>l.card=7).card
      let f:=fun l:Finset Point=>(Z.filter fun x=>l∈S x).card
      let t:=∑ l∈D,f l
      t≤6∧(5≤ t → k=1∧∃b∈D,∃l∈D,b.card=5∧l.card=7 ∧
        t≤ f l+1∧(Z.filter fun x=>l∈S x)⊆b)):(∑ x∈Z,(S x∩G.biUnion id).card)≤21:=by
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
  have all (D) (hd:D∈G):t D≤6:=(row D hd).1
  have full (D) (hd:D∈P):∃b∈D,b⊆Z∧b∈(G.biUnion id).filter (fun l=>l.card≠7):=by
    obtain ⟨dg,v⟩:=mem_filter.mp hd
    obtain ⟨_,b,bd,l,_,sb,_,cost,sub⟩:=(row D dg).2 (by change 5≤ t D; omega)
    have e:Z.filter (fun x=>l∈S x)=b :=
      eq_of_subset_of_card_le sub (by change t D≤ f l+1 at cost; change b.card≤ f l; omega)
    exact ⟨b,bd,by rw [← e]; exact filter_subset _ _,mem_filter.mpr ⟨mem_biUnion.mpr ⟨D,dg,bd⟩,by omega⟩⟩
  have tax:P.card≤1:=by
    apply card_le_one.mpr
    intro D hd Q hq
    by_contra n
    obtain ⟨b,bd,bz,bc⟩:=full D hd
    obtain ⟨c,cq,cz,cc⟩:=full Q hq
    have d:=(mem_filter.mp hd).1
    have u:=(mem_filter.mp hq).1
    exact two_tax ne q six (fam D d b bd) (fam Q u c cq)
      (fun e=>disjoint_left.mp (dis D d Q u n) bd (e.symm ▸ cq)) bz cz bc cc few
  have per (D) (hd:D∈G):t D≤5+(if t D=6 then 1 else 0):=by
    have:=all D hd
    split <;> omega
  have h:=sum_le_sum per
  rw [sum_add_distrib,sum_const,smul_eq_mul,g,← card_filter,eq] at h
  change (G.filter fun D=>t D=6).card≤1 at tax
  omega

theorem tax_number (pairs:((C ×ˢ E).filter fun p=>Disjoint p.1 p.2).card≤4) :
    (((C.filter fun l=>l.card≠7) ×ˢ E).filter fun p=>Disjoint p.1 p.2).card +
      (∑ l∈C.filter (fun l=>l.card=7),gap E l)≤4:=by
  have add:=sum_filter_add_sum_filter_not C (fun l=>l.card=7) (gap E)
  have eq (B:Finset (Finset Point)):((B ×ˢ E).filter fun p=>Disjoint p.1 p.2).card =
      ∑ l∈B,gap E l:=by
    rw [card_filter,sum_product]
    unfold gap
    simp_rw [card_filter]
  rw [eq] at pairs ⊢
  simp only [ne_eq]
  rw [add_comm,add]
  exact pairs
end LowFive


namespace LowFive
variable {A Z Y a b t s:Finset Point} {x:Point} {S:Point → Finset (Finset Point)}
    {B C E F L R Q:Finset (Finset Point)}

theorem no_two_cols (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27) (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l → l∉C → l∉E → l.card≤4)
    (zx:Z⊆A) (zs:Z.card=12) (cov:∀x∈Z,IsCover A x (S x))
    (rare:∀l∈C,l.card=7 → (l∩Z).card≤1)
    (q:(∑ r∈E,(r∩Z).card)=6)
    (marks:∀l∈L,l∈C∧l.card=7)
    (al:IsLine A a) (sa:a.card=7)
    (bl:IsLine A b) (sb:b.card=7)
    (ts:t≠s) (te:t∈E) (at':Disjoint a t) (se:s∈E) (bs:Disjoint b s)
    (am:a∈L) (bm:b∈L)
    (single:∀l∈L,gap E l=1)
    (offa:∀x∈Z,x∈a → x∉E.biUnion id)
    (offb:∀x∈Z,x∈b → x∉E.biUnion id)
    (dab:∀x∈Z,x∈a → x∉b)
    (sole:∀l∈L,∀r∈E,Disjoint l r → r=t∨r=s)
    (ja:(Z.filter fun x=>a∈S x∧t∈S x).card≤3)
    (jb:(Z.filter fun x=>b∈S x∧s∈S x).card≤3)
    (lim:(Z.filter fun x=>E⊆S x).card≤1)
    (few:L.card≤3)
    (unique:∀l∈C,l.card≠7 → (Z.filter fun x=>l∈S x).card≤1)
    (pairs:(((C.filter fun l=>l.card≠7) ×ˢ E).filter fun p=>Disjoint p.1 p.2).card+L.card≤4)
    (upper:(∑ x∈Z,(S x∩C).card)≤21)
    (complete:∀l∈C,l.card=7 → ∀r∈E,Disjoint l r → l∈L):False:=by
  let J:=jointMarked Z S E L
  let D:=J.filter fun x=>(S x∩C).card=1
  let H:=Z.filter fun x=>4≤(S x∩E).card∧x∉J
  let F:=C.filter fun l=>l.card≠7
  have ra:=rare a (marks a am).1 sa
  have rb:=rare b (marks b bm).1 sb
  have ab:a≠b:=by
    rintro rfl
    exact ts (one_col (single a am) se bs t te at')
  have limJ:J.card≤4+L.card:=joint_price cov al sa ra bl sb rb ab te at' se bs am bm single sole ja jb
  have bonus:D.card+3*H.card≤6:=by
    by_cases star:∃r∈E,((E.erase r).biUnion id).card=24
    · exact star_limit gc cap ne el sz nu out short zx cov marks al sa bl sb ts te at' se bs am bm
        single ra rb lim few star
    exact nonstar_limit gc cap ne el sz nu out short zx cov marks al sa bl sb ts te at' se bs am bm
      single offa offb dab sole ja jb star
  have cost:(∑ x∈Z,∑ l∈S x∩F,holes E l)≤4 - L.card:=by
    apply holes_sum_cap
    · unfold F
      omega
    intro l lf _
    exact unique l (mem_filter.mp lf).1 (mem_filter.mp lf).2
  have each (x) (hx:x∈Z) :
      3≤(S x∩C).card+(∑ l∈S x∩F,holes E l)+(if x∈J then 1 else 0) +
        (if x∈D then 1 else 0)+3*(if x∈H then 1 else 0):=by
    by_cases j:x∈J
    · rw [if_pos j]
      by_cases one:(S x∩C).card=1
      · rw [if_pos (show x∈D from mem_filter.mpr ⟨j,one⟩)]
        omega
      obtain ⟨_,l,lm,lx,_⟩:=mem_filter.mp j
      have pos:0 < (S x∩C).card:=card_pos.mpr ⟨l,mem_inter.mpr ⟨lx,(marks l lm).1⟩⟩
      omega
    by_cases large:4≤(S x∩E).card
    · rw [if_pos (show x∈H from mem_filter.mpr ⟨hx,large,j⟩)]
      omega
    have clean (l) (hl:l∈S x∩C) (sev:l.card=7):holes (S x∩E) l=0:=by
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro r hr
      obtain ⟨rm,d⟩:=mem_filter.mp hr
      obtain ⟨rx,re⟩:=mem_inter.mp rm
      obtain ⟨lx,lc⟩:=mem_inter.mp hl
      exact j (mem_filter.mpr ⟨hx,l,complete l lc sev r re d,lx,r,re,rx,d⟩)
    have k:=sparse_tax gc cap ne el sz nu out short zx zs cov rare q hx (by omega) clean
    unfold F
    omega
  have agg:=sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,sum_const,
    smul_eq_mul,zs,mul_one] at agg
  have hi:(Z∩H).card≤ H.card:=card_le_card inter_subset_right
  have ji:(Z∩J).card≤ J.card:=card_le_card inter_subset_right
  have di:(Z∩D).card≤ D.card:=card_le_card inter_subset_right
  omega
end LowFive


namespace LowFive
variable {A Z Y a b t s:Finset Point} {x:Point} {S:Point → Finset (Finset Point)}
    {B C E F L R Q:Finset (Finset Point)}

theorem no_shared (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27) (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l → l∉C → l∉E → l.card≤4)
    (zx:Z⊆A) (zs:Z.card=12) (cov:∀x∈Z,IsCover A x (S x))
    (rare:∀l∈C,l.card=7 → (l∩Z).card≤1)
    (q:(∑ r∈E,(r∩Z).card)=6)
    (unique:∀l∈C,l.card≠7 → (Z.filter fun x=>l∈S x).card≤1)
    (pairs:((C ×ˢ E).filter fun p=>Disjoint p.1 p.2).card≤4)
    (many:2≤∑ l∈C.filter (fun l=>l.card=7),gap E l)
    (upper:(∑ x∈Z,(S x∩C).card)≤23)
    (al:IsLine A a) (ac:a∈C) (sa:a.card=7)
    (bl:IsLine A b) (bc:b∈C) (sb:b.card=7)
    (ab:a≠b) (te:t∈E) (at':Disjoint a t) (bt:Disjoint b t)
    (joint:(Z.filter fun x=>a∈S x∧t∈S x).card≤3)
    (sole:∀l∈C,l.card=7 → ∀r∈E,Disjoint l r → r=t):False:=by
  let H:=Z.filter fun x=>4≤(S x∩E).card∧t∉S x
  let J:=Z.filter fun x=>a∈S x∧t∈S x
  let F:=C.filter fun l=>l.card≠7
  have one:H.card≤1:=by
    have miss (x) (hx:x∈H):S x∩E=E.erase t:=by
      apply eq_of_subset_of_card_le
      · intro r hr
        obtain ⟨rs,re⟩:=mem_inter.mp hr
        exact mem_erase.mpr ⟨fun e=>(mem_filter.mp hx).2.2 (e ▸ rs),re⟩
      rw [card_erase_of_mem te,ne]
      exact (mem_filter.mp hx).2.1
    refine card_le_one.mpr fun x hx y hy=>?_
    exact conc_uniq gc ne el sz nu short zx cov unique sole
      (mem_filter.mp hx).1 (mem_filter.mp hy).1 te (miss x hx) (by rw [← miss y hy]; exact inter_subset_left)
  have each (x) (hx:x∈Z) :
      3≤(S x∩C).card+(∑ l∈S x∩F,holes E l) +
        (if x∈J then 1 else 0)+2*(if x∈a then 1 else 0) +
        (if x∈b then 1 else 0)+3*(if x∈H then 1 else 0):=by
    by_cases tx:t∈S x
    · rcases select_or_on al sa (cov x hx) tx at' with ax|xa
      · rw [if_pos (show x∈J from mem_filter.mpr ⟨hx,ax,tx⟩)]
        rcases select_or_on bl sb (cov x hx) tx bt with bx|xb
        · have p:1 < (S x∩C).card:=one_lt_card.mpr
            ⟨a,mem_inter.mpr ⟨ax,ac⟩,b,mem_inter.mpr ⟨bx,bc⟩,ab⟩
          omega
        rw [if_pos xb]
        have p:0 < (S x∩C).card:=card_pos.mpr ⟨a,mem_inter.mpr ⟨ax,ac⟩⟩
        omega
      rw [if_pos xa]
      rcases select_or_on bl sb (cov x hx) tx bt with bx|xb
      · have p:0 < (S x∩C).card:=card_pos.mpr ⟨b,mem_inter.mpr ⟨bx,bc⟩⟩
        omega
      rw [if_pos xb]
      omega
    by_cases large:4≤(S x∩E).card
    · rw [if_pos (show x∈H from mem_filter.mpr ⟨hx,large,tx⟩)]
      omega
    have clean (l) (hl:l∈S x∩C) (sev:l.card=7):holes (S x∩E) l=0:=by
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro r hr
      obtain ⟨rm,d⟩:=mem_filter.mp hr
      exact tx (sole l (mem_inter.mp hl).2 sev r (mem_inter.mp rm).2 d ▸ (mem_inter.mp rm).1)
    have k:=sparse_tax gc cap ne el sz nu out short zx zs cov rare q hx (by omega) clean
    unfold F
    omega
  have agg:=sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,sum_const,
    smul_eq_mul,zs,mul_one] at agg
  have hi:(Z∩H).card≤ H.card:=card_le_card inter_subset_right
  have ji:(Z∩J).card≤3:=(card_le_card inter_subset_right).trans joint
  have aa:=rare a ac sa
  have bb:=rare b bc sb
  rw [inter_comm] at aa bb
  have k:=normal_tax pairs unique many
  unfold F at agg
  omega
end LowFive


namespace LowFive
variable {A Z Y a b t s:Finset Point} {x:Point} {S:Point → Finset (Finset Point)}
    {B C E F L R Q:Finset (Finset Point)}
set_option maxHeartbeats 900000 in

theorem no_marks (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27) (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l → l∉C → l∉E → l.card≤4)
    (zx:Z⊆A) (zs:Z.card=12) (cov:∀x∈Z,IsCover A x (S x))
    (rare:∀l∈C,l.card=7 → (l∩Z).card≤1)
    (q:(∑ r∈E,(r∩Z).card)=6)
    (unique:∀l∈C,l.card≠7 → (Z.filter fun x=>l∈S x).card≤1)
    (pairs:((C ×ˢ E).filter fun p=>Disjoint p.1 p.2).card≤4)
    (many:2≤∑ l∈C.filter (fun l=>l.card=7),gap E l)
    (upper:(∑ x∈Z,(S x∩C).card)≤21)
    (lim:(Z.filter fun x=>E⊆S x).card≤1)
    (line:∀l∈C,IsLine A l)
    (one:∀l∈C,l.card=7 → gap E l≤1)
    (joint:∀l∈C,l.card=7 → ∀r∈E,(Z.filter fun x=>l∈S x∧r∈S x).card≤3) :
    False:=by
  let K:=C.filter fun l=>l.card=7
  let L:=K.filter fun l=>gap E l=1
  let Y:=A \ (E.biUnion id∪Z)
  have small:Y.card≤3:=by
    have m:=residual_budget gc el zx zs
    unfold Y
    omega
  have marks (l) (lm:l∈L):l∈C∧l.card=7 :=
    mem_filter.mp (mem_filter.mp lm).1
  have single (l) (lm:l∈L):gap E l=1:=(mem_filter.mp lm).2
  have complete (l) (lc:l∈C) (s:l.card=7) (r) (re:r∈E) (d:Disjoint l r):l∈L:=by
    have pos:0 < gap E l:=card_pos.mpr ⟨r,mem_filter.mpr ⟨re,d⟩⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨lc,s⟩,le_antisymm (one l lc s) pos⟩
  have eq:L.card=∑ l∈K,gap E l:=by
    unfold L
    rw [card_filter]
    refine sum_congr rfl fun l hl=>?_
    have:=one l (mem_filter.mp hl).1 (mem_filter.mp hl).2
    split <;> omega
  have kl (l) (lk:l∈K):=line l (mem_filter.mp lk).1
  have need (l) (lk:l∈K):1+gap E l≤(l∩Y).card :=
    residual_need el sz ne (kl _ lk) (mem_filter.mp lk).2
      (rare l (mem_filter.mp lk).1 (mem_filter.mp lk).2)
  have hi:L.card=2∨L.card=3 :=
    (marked_range kl need small
      (fun l lk=>one l (mem_filter.mp lk).1 (mem_filter.mp lk).2) many).2
  have need' (l) (lm:l∈L):2≤(l∩Y).card:=by
    have m:=need l (mem_filter.mp lm).1
    rw [single l lm] at m
    exact m
  have ll (l) (lm:l∈L):=line l (marks l lm).1
  have off (l) (lm:l∈L) (r) (rm:r∈L) (d:l≠r) (x) (xz:x∈Z) (xl:x∈l) :=
    mark_off el sz ne (ll l lm) (marks l lm).2 (rare l (marks l lm).1 (marks l lm).2)
      (ll r rm) d (single l lm) small (need' r rm) xz xl
  have dab (l) (lm:l∈L) (r) (rm:r∈L) (d:l≠r) (x) (xz:x∈Z) (xl:x∈l) :
      x∉r:=fun xr=>mark_disjoint (ll l lm) (ll r rm) d
        (show Disjoint Y Z from disjoint_left.mpr fun _ y z =>
          (mem_sdiff.mp y).2 (mem_union_right _ z)) small (need' l lm) (need' r rm) xz xl xr
  have pick (l) (lm:l∈L):∃r∈E,Disjoint l r:=by
    obtain ⟨r,hr⟩:=card_pos.mp (show 0 < (E.filter fun r=>Disjoint l r).card from
      (show 0 < gap E l by rw [single l lm]; decide))
    exact ⟨r,mem_filter.mp hr⟩
  obtain ⟨a,am,d,dm,ad⟩:=one_lt_card.mp (show 1 < L.card by omega)
  obtain ⟨ac,sa⟩:=marks a am
  obtain ⟨t,te,at'⟩:=pick a am
  have jt:=joint a ac sa t te
  by_cases sole:∀l∈L,∀r∈E,Disjoint l r → r=t
  · obtain ⟨u,ue,du⟩:=pick d dm
    have dt:Disjoint d t:=sole d dm u ue du ▸ du
    obtain ⟨dc,sd⟩:=marks d dm
    exact no_shared gc cap ne el sz nu out short zx zs cov rare q unique pairs many (by omega)
      (ll a am) ac sa (ll d dm) dc sd ad te at' dt jt
      (fun l lc s r re dj=>sole l (complete l lc s r re dj) r re dj)
  push Not at sole
  obtain ⟨b,bm,s,se,bs,st⟩:=sole
  obtain ⟨bc,sb⟩:=marks b bm
  have js:=joint b bc sb s se
  have ab:a≠b:=by
    intro e
    exact st (one_col (single a am) te at' s se (e.symm ▸ bs))
  by_cases two:∀l∈L,∀r∈E,Disjoint l r → r=t∨r=s
  · have bound:=tax_number pairs
    change _+(∑ l∈K,gap E l)≤4 at bound
    rw [← eq] at bound
    exact no_two_cols gc cap ne el sz nu out short zx zs cov rare q marks
      (ll a am) sa (ll b bm) sb st.symm te at' se bs am bm single
      (off a am b bm ab) (off b bm a am ab.symm) (dab a am b bm ab)
      two jt js lim (by omega) unique bound upper complete
  push Not at two
  obtain ⟨c,cm,v,ve,cv,vt,vs⟩:=two
  obtain ⟨cc,sc⟩:=marks c cm
  have n:a≠c:=by
    intro e
    exact vt (one_col (single a am) te at' v ve (e.symm ▸ cv))
  have m:b≠c:=by
    intro e
    exact vs (one_col (single b bm) se bs v ve (e.symm ▸ cv))
  refine no_triple gc cap ne el sz nu out short zx cov zs rare q unique pairs many upper
    (ll a am) ac sa (ll b bm) bc sb (ll c cm) cc sc ab n m te se ve st.symm vt.symm vs.symm
    at' bs cv (off a am b bm ab) (off b bm a am ab.symm) (off c cm a am n.symm)
    (dab a am b bm ab) (dab a am c cm n) (dab b bm c cm m) jt js (joint c cc sc v ve) ?_
  have all:({a,b,c}:Finset _)=L:=by
    refine eq_of_subset_of_card_le (insert_subset am (insert_subset bm (singleton_subset_iff.mpr cm))) ?_
    have p:({a,b,c}:Finset _).card=3:=by simp [ab,n,m]
    omega
  intro l lc sev r re dj
  have lm:=complete l lc sev r re dj
  rw [← all] at lm
  simp only [mem_insert,mem_singleton] at lm
  rcases lm with rfl|rfl|rfl
  · exact Or.inl ⟨rfl,one_col (single _ am) te at' r re dj⟩
  · exact Or.inr (Or.inl ⟨rfl,one_col (single _ bm) se bs r re dj⟩)
  exact Or.inr (Or.inr ⟨rfl,one_col (single _ cm) ve cv r re dj⟩)
end LowFive


section
namespace LowFive
variable {A Z Y a b t:Finset Point} {x:Point} {S:Point → Finset (Finset Point)}
    {B C E F L:Finset (Finset Point)}

theorem selected_pay_core (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=5) (el:∀l∈E,IsLine A l) (sz:∀l∈E,l.card=6)
    (nu:(E.biUnion id).card=27) (out:∀l∈E,l∉C)
    (short:∀l,IsLine A l → l∉C → l∉E → l.card≤4)
    (zx:Z⊆A) (zs:Z.card=12) (cov:∀x∈Z,IsCover A x (S x))
    (pairs:((C ×ˢ E).filter fun p=>Disjoint p.1 p.2).card+(∑ t∈E,(t∩Z).card)≤10)
    (unique:∀l∈C,l.card≠7 → (Z.filter fun x=>l∈S x).card≤1)
    (rare:∀l∈C,l.card=7 → (l∩Z).card≤1)
    (q:5≤(∑ r∈E,(r∩Z).card)) (top:(∑ r∈E,(r∩Z).card)≤6)
    (ac:a∈C) (sa:a.card=7) (te:t∈E) (dj:Disjoint a t)
    (sole:∀l∈C,l.card=7 → ∀r∈E,Disjoint l r → l=a∧r=t)
    (joint:(Z.filter fun x=>a∈S x∧t∈S x).card≤3)
    (unpaid:(Z.filter fun x=>4≤(S x∩E).card∧¬(a∈S x∧t∈S x)).card≤1)
    {m:ℕ} (mm:m≤1) (floor:∀x∈Z,m≤(S x∩C).card) :
    23+m≤∑ x∈Z,(S x∩C).card:=by
  let H:=Z.filter fun x=>4≤(S x∩E).card∧¬(a∈S x∧t∈S x)
  let J:=Z.filter fun x=>a∈S x∧t∈S x
  let F:=C.erase a
  have subsid:((F ×ˢ E).filter fun p=>Disjoint p.1 p.2).card≤4:=by
    let R:=(C ×ˢ E).filter fun p=>Disjoint p.1 p.2
    have ss:((F ×ˢ E).filter fun p=>Disjoint p.1 p.2)⊆R.erase (a,t):=by
      rintro ⟨l,u⟩ h
      obtain ⟨hl,d⟩:=mem_filter.mp h
      obtain ⟨lf,ue⟩:=mem_product.mp hl
      obtain ⟨n,lc⟩:=mem_erase.mp lf
      exact mem_erase.mpr ⟨fun e=>n (congrArg Prod.fst e),
        mem_filter.mpr ⟨mem_product.mpr ⟨lc,ue⟩,d⟩⟩
    have k:=card_le_card ss
    have r:R.card≤5:=by unfold R; omega
    rw [card_erase_of_mem (mem_filter.mpr ⟨mem_product.mpr ⟨ac,te⟩,dj⟩)] at k
    unfold R at r
    omega
  have budget:=holes_sum_cap subsid (Z:=Z) (S:=S) (by
    intro l lf h
    obtain ⟨n,lc⟩:=mem_erase.mp lf
    obtain ⟨u,hu⟩:=card_pos.mp h
    exact unique l lc (fun seven=>n (sole l lc seven u (mem_filter.mp hu).1
      (mem_filter.mp hu).2).1))
  have each (x) (hx:x∈Z) :
      3≤(S x∩C).card+(∑ l∈S x∩F,holes E l) +
        2*(if x∈J then 1 else 0)+(3-m)*(if x∈H then 1 else 0):=by
    by_cases p:a∈S x∧t∈S x
    · have pos:0 < (S x∩C).card:=card_pos.mpr ⟨a,mem_inter.mpr ⟨p.1,ac⟩⟩
      rw [if_pos (show x∈J from mem_filter.mpr ⟨hx,p⟩)]
      omega
    by_cases large:4≤(S x∩E).card
    · have k:=floor x hx
      rw [if_pos (show x∈H from mem_filter.mpr ⟨hx,large,p⟩)]
      omega
    have clean (l) (hl:l∈S x∩C) (s:l.card=7):holes (S x∩E) l=0:=by
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro r hr
      obtain ⟨rm,d⟩:=mem_filter.mp hr
      obtain ⟨la,rt⟩:=sole l (mem_inter.mp hl).2 s r (mem_inter.mp rm).2 d
      exact p ⟨la ▸ (mem_inter.mp hl).1,rt ▸ (mem_inter.mp rm).1⟩
    have n:=selected_none gc ne el sz short zx zs cov hx clean rare (by omega)
    have k:=(selected_sparse gc cap ne el sz nu out short (zx hx) (cov x hx) clean n
      (by omega)).1
    have sub:S x∩F⊆S x∩C:=inter_subset_inter Subset.rfl (erase_subset ..)
    have h:(∑ l∈S x∩F,holes (S x∩E) l)=∑ l∈S x∩C,holes (S x∩E) l:=by
      apply sum_subset sub
      intro l hl no
      have la:l=a:=by
        by_contra bad
        exact no (mem_inter.mpr ⟨(mem_inter.mp hl).1,mem_erase.mpr ⟨bad,(mem_inter.mp hl).2⟩⟩)
      exact clean l hl (la.symm ▸ sa)
    have hi:(∑ l∈S x∩F,holes (S x∩E) l)≤∑ l∈S x∩F,holes E l :=
      sum_le_sum fun l _=>card_le_card (filter_subset_filter _ inter_subset_right)
    rw [h] at hi
    exact ((k.trans (Nat.add_le_add_left hi _)).trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..)
  have agg:=sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,sum_const,
    smul_eq_mul,zs,mul_one] at agg
  have ub (W:Finset Point):(Z∩W).card≤ W.card:=card_le_card inter_subset_right
  have pj:=(ub J).trans joint
  have ph:=(ub H).trans unpaid
  have v:=Nat.mul_le_mul_left (3-m) ph
  omega
end LowFive
namespace LowFive
variable {A Z a b t:Finset Point} {S:Point → Finset (Finset Point)} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
set_option maxHeartbeats 1200000 in

theorem no_six :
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
    ((∀y∈Z,(L.filter fun t=>y∈t).card≤2)∧(∀R∈G,(L∩R).card≤2)) → e=5 →
    let U:=(E 6).biUnion id
    let q:=∑ t∈E 6,(t∩Z).card
    U.card=27 → q≤6 → False:=by
  intro P X gc ln cap flat low M G g fam priv sep small Z zs lim pair total per L all few
    S n E e m h d budget geometry ne U q nu qle
  let B:=E 6
  have be:B=linesOf X 6 \ G.biUnion id:=rfl
  have ge:e≤ h:=by unfold h; omega
  have mass:(∑ R∈G,∑ l∈R,l.card)≤120:=by
    have b:6≤ h → m≤4:=budget.2.2.2.1
    unfold m h at b
    omega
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
  have covers (x):∃V,x∈X → IsCover X x V:=by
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
  let Y:=X \ (U∪Z)
  have ys:Y.card+U.card≤24+q:=residual_budget gc el sub zs
  have line (l) (hl:l∈L):IsLine X l:=by
    obtain ⟨R,hr,lr⟩:=mem_biUnion.mp (mem_filter.mp hl).1
    exact (gg R hr).1 l lr
  have row (a) (ha:a∈L):1+gap B a≤(a∩Y).card :=
    residual_need el sz nb (line a ha) (mem_filter.mp ha).2
      (rare a (mem_filter.mp ha).1 (mem_filter.mp ha).2)
  have unique (a) (ha:a∈C) (n:a.card≠7):(Z.filter fun x=>a∈V x).card≤1:=by
    refine (card_le_card ?_).trans (normal_core gc cc low cov dense priv force core ha n)
    intro x hx
    obtain ⟨xz,u⟩:=mem_filter.mp hx
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨sub xz,u⟩,xz⟩
  have out (t) (ht:t∈B):t∉C:=(mem_sdiff.mp ht).2
  have upper:(B.biUnion id).card≤28:=show U.card≤28 by omega
  have one:=residual_one gc cc g gg sep nb upper el sz out short sub (fun x hx=>cov x (sub hx))
  have marked:∃a∈L,∃t∈E 6,Disjoint a t:=by
    by_contra! bad
    have clean (l) (lc:l∈C) (s:l.card=7):holes B l=0 :=
      card_eq_zero.mpr (eq_empty_of_forall_notMem fun t ht =>
        bad l (mem_filter.mpr ⟨lc,s⟩) t (mem_filter.mp ht).1 (mem_filter.mp ht).2)
    obtain ⟨demand,more⟩:=selected_total gc cc nb el sz nu out short sub zs
      (fun x hx=>cov x (sub hx)) raw unique clean rare one qle
    have paid:=more (selected_positive gc cc flat low g zs dense dis priv cov sub core force
      rare mass geometry.2 demand)
    have hi:60≤(∑ x∈Z,(V x \ C).card):=grid.1
    exact (by decide:¬ 60+25≤84) ((Nat.add_le_add hi paid).trans balance.le)
  have yy:3≤ Y.card:=by
    by_contra! neq
    obtain ⟨a,al,t,te,dj⟩:=marked
    obtain ⟨ac,sa⟩:=mem_filter.mp al
    have both (l) (hl:l∈L) (r) (hr:r∈L) (diff:l≠r) :
        1+gap B l+gap B r≤ Y.card :=
      residual_pair (line l hl) (line r hr) diff (row l hl) (row r hr)
    have tiny:Y.card≤2:=by omega
    have pos:0 < gap B a:=card_pos.mpr ⟨t,mem_filter.mpr ⟨te,dj⟩⟩
    have arow:1+gap B a≤ Y.card:=(row a al).trans (card_le_card inter_subset_right)
    have eq:5≤ q:=by omega
    have sole (l) (lc:l∈C) (s:l.card=7) (r) (re:r∈B) (dr:Disjoint l r) :
        l=a∧r=t:=by
      by_cases la:l=a
      · subst l
        exact ⟨rfl,card_le_one.mp (show (B.filter fun i=>Disjoint a i).card≤1 from
          (show gap B a≤1 by omega)) r (mem_filter.mpr ⟨re,dr⟩) t (mem_filter.mpr ⟨te,dj⟩)⟩
      have pos':0 < gap B l:=card_pos.mpr ⟨r,mem_filter.mpr ⟨re,dr⟩⟩
      have m:1+gap B l+gap B a≤ Y.card:=both l (mem_filter.mpr ⟨lc,s⟩) a al la
      omega
    obtain ⟨R,hr,ar⟩:=mem_biUnion.mp ac
    have tout:t∉R:=fun tr=>out t te (mem_biUnion.mpr ⟨R,hr,tr⟩)
    have joint:=Mark.joint gc cc cov low flat g gg sep force (fun Q hq=>(small Q hq).2.1)
      (fun l hl c=>(mem_filter.mp (all l hl c)).1) hr (small R hr).1 (per R hr)
      ar sa (core R hr) tout (el t te)
    have zcov:=fun x (hx:x∈Z)=>cov x (sub hx)
    have unpaid:=H_not_paid gc nb el sz nu short sub zcov unique rare tiny one
      ((gg R hr).1 a ar) ac sa te dj
    have pay:=selected_pay_core gc cc nb el sz nu out short sub zs zcov raw unique rare eq qle ac sa te
      dj sole joint unpaid (m:=0) (by decide) (fun _ _=>Nat.zero_le _)
    have floor:=selected_positive gc cc flat low g zs dense dis priv cov sub core force
      rare mass geometry.2 pay
    have bound:=selected_upper gc cc flat low g zs dense dis priv cov sub core force rare mass geometry.2
    have more:=selected_pay_core gc cc nb el sz nu out short sub zs zcov raw unique rare eq qle ac sa te
      dj sole joint unpaid (m:=1) le_rfl floor
    exact (by decide:¬23+1≤23) (more.trans bound)
  have inc:U∪Z⊆X :=
    union_subset (biUnion_subset.mpr fun l le=>(el l le).sub) sub
  have w:=card_union_add_card_inter U Z
  have k:=card_le_card inc
  rw [gc.1] at k
  have ny:Y.card=36 - (U∪Z).card:=by
    unfold Y
    rw [card_sdiff_of_subset inc,gc.1]
  have eq:q=6:=by omega
  have six:(U∩Z).card=6:=by omega
  have single (a) (al:a∈L):gap B a≤1:=by
    by_contra! bad
    obtain ⟨ac,sa⟩:=mem_filter.mp al
    have both (l) (hl:l∈L) (r) (hr:r∈L) (diff:l≠r) :
        1+gap B l+gap B r≤ Y.card :=
      residual_pair (line l hl) (line r hr) diff (row l hl) (row r hr)
    change 1 < (B.filter fun i=>Disjoint a i).card at bad
    obtain ⟨b,hb,t,ht,bt⟩:=one_lt_card.mp bad
    obtain ⟨be',db⟩:=mem_filter.mp hb
    obtain ⟨te,dj⟩:=mem_filter.mp ht
    have sole (l) (lc:l∈C) (s:l.card=7) (r) (re:r∈B) (dr:Disjoint l r) :
        l=a:=by
      by_contra la
      have pos':0 < gap B l:=card_pos.mpr ⟨r,mem_filter.mpr ⟨re,dr⟩⟩
      have pos:1 < gap B a:=bad
      have m:1+gap B l+gap B a≤ Y.card:=both l (mem_filter.mpr ⟨lc,s⟩) a al la
      omega
    obtain ⟨R,hr,ar⟩:=mem_biUnion.mp ac
    have miss:(X \ R.biUnion id).card=6:=by
      have ds:R.biUnion id⊆X:=by
        intro p hp
        obtain ⟨l,hl,pl⟩:=mem_biUnion.mp hp
        exact ((gg R hr).1 l hl).sub pl
      rw [card_sdiff_of_subset ds,gc.1,(gg R hr).2.2]
    have price:=(grid_cap gc cc flat low cov sub (core R hr) miss (force R hr)
      ((gg R hr).1 a ar) ar (by omega)).2.2 sa
    have zcov:=fun x (hx:x∈Z)=>cov x (sub hx)
    obtain ⟨fee,big,tight⟩:=double_tight gc cc nb el sz nu out short sub zs zcov raw unique rare
      eq ac sa te dj ((gg R hr).1 a ar) be' db bt sole price
    have rows:=selected_rows gc cc flat low g zs dense dis priv cov sub core force rare mass
      geometry.2 apart lim rfl
    exact double_agg g zs (fun R hr=>(gg R hr).1) dis ac sa nb eq six fee big tight rows
  have many:2≤∑ l∈L,gap B l:=by
    by_contra! bad
    obtain ⟨a,al,t,te,dj⟩:=marked
    obtain ⟨ac,sa⟩:=mem_filter.mp al
    have pos:0 < gap B a:=card_pos.mpr ⟨t,mem_filter.mpr ⟨te,dj⟩⟩
    change (∑ l∈L,gap B l) < 2 at bad
    have upperA:gap B a≤1 :=
      (single_le_sum (s:=L) (fun l _=>Nat.zero_le (gap B l)) al).trans (by omega)
    have sole (l) (lc:l∈C) (s:l.card=7) (r) (re:r∈B) (dr:Disjoint l r) :
        l=a∧r=t:=by
      by_cases la:l=a
      · subst l
        exact ⟨rfl,card_le_one.mp (show (B.filter fun i=>Disjoint a i).card≤1 from upperA)
          r (mem_filter.mpr ⟨re,dr⟩) t (mem_filter.mpr ⟨te,dj⟩)⟩
      have pos':0 < gap B l:=card_pos.mpr ⟨r,mem_filter.mpr ⟨re,dr⟩⟩
      have sub:({l,a}:Finset _)⊆L :=
        insert_subset (mem_filter.mpr ⟨lc,s⟩) (singleton_subset_iff.mpr al)
      have h:=sum_le_sum_of_subset (f:=fun l=>gap B l) sub
      rw [sum_pair la] at h
      have k:gap B l+gap B a < 2:=h.trans_lt bad
      omega
    obtain ⟨R,hr,ar⟩:=mem_biUnion.mp ac
    have tout:t∉R:=fun tr=>out t te (mem_biUnion.mpr ⟨R,hr,tr⟩)
    have joint:=Mark.joint gc cc cov low flat g gg sep force (fun Q hq=>(small Q hq).2.1)
      (fun l hl c=>(mem_filter.mp (all l hl c)).1) hr (small R hr).1 (per R hr)
      ar sa (core R hr) tout (el t te)
    have zcov:=fun x (hx:x∈Z)=>cov x (sub hx)
    have pay:=selected_pay_six gc cc nb el sz nu out short sub zs zcov raw unique rare eq ac sa te
      dj sole joint ((gg R hr).1 a ar) one (m:=0) (by decide) (fun _ _=>Nat.zero_le _)
    have floor:=selected_positive gc cc flat low g zs dense dis priv cov sub core force
      rare mass geometry.2 pay
    have bound:=selected_upper gc cc flat low g zs dense dis priv cov sub core force rare mass geometry.2
    have more:=selected_pay_six gc cc nb el sz nu out short sub zs zcov raw unique rare eq ac sa te
      dj sole joint ((gg R hr).1 a ar) one (m:=1) le_rfl floor
    exact (by decide:¬23+1≤23) (more.trans bound)
  have rows:=selected_rows gc cc flat low g zs dense dis priv cov sub core force rare mass
    geometry.2 apart lim rfl
  have cost:((C ×ˢ B).filter fun p=>Disjoint p.1 p.2).card≤4:=by
    change ((C ×ˢ B).filter fun p=>Disjoint p.1 p.2).card+q≤10 at raw
    omega
  have tax:=tax_number cost
  have fee:(((C.filter fun l=>l.card≠7) ×ˢ B).filter fun p=>Disjoint p.1 p.2).card≤2 :=
    Nat.le_of_add_le_add_right ((Nat.add_le_add_left many _).trans tax)
  have upper:=two_upper g (fun R hr=>(gg R hr).1) dis nb eq six fee rows
  have zcov:=fun x (hx:x∈Z)=>cov x (sub hx)
  have cl (a) (ac:a∈C):IsLine X a:=by
    obtain ⟨R,hr,ar⟩:=mem_biUnion.mp ac
    exact (gg R hr).1 a ar
  refine no_marks gc cc nb el sz nu out short sub zs zcov rare eq unique cost many upper one cl
    (fun a ac sa=>single a (mem_filter.mpr ⟨ac,sa⟩)) ?_
  intro a ac sa t te
  obtain ⟨R,hr,ar⟩:=mem_biUnion.mp ac
  have tout:t∉R:=fun tr=>out t te (mem_biUnion.mpr ⟨R,hr,tr⟩)
  exact Mark.joint gc cc cov low flat g gg sep force (fun Q hq=>(small Q hq).2.1)
    (fun l hl c=>(mem_filter.mp (all l hl c)).1) hr (small R hr).1 (per R hr)
    ar sa (core R hr) tout (el t te)
end LowFive
end

end OMA.S_g_gasca_maeztu_7

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro X gc ln cap flat low M G g fam priv sep small Z zs lim pair total per L all few S n E e base geometry ne u q hu hq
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
  exact OMA.S_g_gasca_maeztu_7.LowFive.no_six X gc cap flat low G g fam priv sep small zs lim pair total per all few budget geometry ne hu hq
