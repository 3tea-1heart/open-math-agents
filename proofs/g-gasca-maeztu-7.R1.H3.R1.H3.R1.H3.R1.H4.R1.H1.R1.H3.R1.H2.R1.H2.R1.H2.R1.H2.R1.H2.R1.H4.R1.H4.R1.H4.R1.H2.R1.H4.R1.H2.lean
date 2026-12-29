import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1
import Mathlib

/-!
# Exclude two exterior sixes and four exterior fives with four or more sevens.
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
abbrev Point:= ℝ × ℝ
abbrev Equation:= ℝ × ℝ × ℝ
def through (u:Equation) (p:Point):= u.1 * p.1 + u.2.1 * p.2 + u.2.2 = 0
noncomputable def lineSet (X:Finset Point) (u:Equation):= X.filter (through u)
theorem cover_eq {X:Finset Point} {x:Point} {L:Fin 7 → Equation}
    (cover:∀ p∈X,(∃ i,through (L i) p) ↔ p ≠ x) :
    (univ.biUnion fun i => lineSet X (L i)) = X.erase x:= by
  ext p
  simp only [mem_biUnion,mem_univ,true_and,lineSet,mem_filter,mem_erase]
  constructor
  · rintro ⟨i,hp,hi⟩
    exact ⟨(cover p hp).mp ⟨i,hi⟩,hp⟩
  · rintro ⟨hne,hp⟩
    obtain ⟨i,hi⟩:= (cover p hp).mpr hne
    exact ⟨i,hp,hi⟩
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
abbrev Curve:= MvPolynomial (Fin 2) ℝ
abbrev DSpace (d:ℕ):= MvPolynomial.restrictTotalDegree (Fin 2) ℝ d
def valAt (p:Point):Curve →ₐ[ℝ] ℝ:= MvPolynomial.aeval ![p.1,p.2]
def form (u:Equation):Curve :=
  C u.1 * X 0 + C u.2.1 * X 1 + C u.2.2
theorem form_through (u:Equation) (p:Point) :
    valAt p (form u) = 0 ↔ through u p:= by
  simp [valAt,form,through]
theorem form_degree (u:Equation):(form u).totalDegree ≤ 1:= by
  unfold form
  apply (totalDegree_add _ _).trans
  refine max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by simp)
  · simp
private def exps (d:ℕ):Set (Fin 2 →₀ ℕ) :=
  {m | m.sum (fun _ e => e) ≤ d}
private theorem exps_iff (d:ℕ) (m:Fin 2 →₀ ℕ) :
    m∈exps d ↔ m 0 + m 1 ≤ d:= by
  simp only [exps,Set.mem_ofPred_eq]
  rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two]
private def expEquiv (d:ℕ):↥(exps d) ≃ (Σ i:Fin (d+1),Fin (i.val+1)) where
  toFun m:= ⟨⟨m.1 0 + m.1 1,Nat.lt_succ_of_le ((exps_iff _ _).mp m.2)⟩,
    ⟨m.1 0,Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
  invFun ij:= ⟨Finsupp.equivFunOnFinite.symm ![ij.2.val,ij.1.val - ij.2.val],by
    rw [exps_iff]
    change ij.2.val + (ij.1.val - ij.2.val) ≤ d
    have:= ij.2.isLt
    have:= ij.1.isLt
    omega⟩
  left_inv m:= by
    ext i
    fin_cases i <;> simp
  right_inv ij:= by
    rcases ij with ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    have e:j + (i - j) = i:= by simp only at hj; omega
    simp [e]
    exact (Fin.heq_ext_iff (by simp [e])).mpr rfl
theorem dim_space (d:ℕ):Module.finrank ℝ (DSpace d) = (d+2)*(d+1)/2:= by
  let E:= expEquiv d
  let:Fintype ↥(exps d):= Fintype.ofEquiv _ E.symm
  change Module.finrank ℝ (restrictSupport ℝ (exps d)) = _
  rw [Module.finrank_eq_card_basis (basisRestrictSupport ℝ (exps d)),
    Fintype.card_congr E,Fintype.card_sigma]
  simp only [Fintype.card_fin,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i => i),sum_range_id]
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
def samples (A:Finset Point) (d:ℕ):DSpace d →ₗ[ℝ] (↥A → ℝ) where
  toFun f p:= valAt p.val f.val
  map_add' f g:= by
    ext p
    change valAt p.val (f.val + g.val) = _
    exact map_add _ _ _
  map_smul' a f:= by
    ext p
    change valAt p.val (a • f.val) = a • valAt p.val f.val
    exact map_smul _ _ _
theorem interpolation_sep {n:ℕ} {A:Finset Point} (h:IsGC n A) (x:↥A) :
    ∃ q:DSpace n,∀ y:↥A,samples A n q y = if y = x then 1 else 0:= by
  obtain ⟨L,_,cov⟩:= h.2 x.val x.property
  let F:= ∏ i:Fin n,form (L i)
  have degree:F.totalDegree ≤ n:= by
    refine (totalDegree_finsetProd univ (fun i => form (L i))).trans ?_
    simpa using (sum_le_sum (s:= (univ:Finset (Fin n)))
      (fun i _ => form_degree (L i)))
  have hx:valAt x.val F ≠ 0:= by
    unfold F
    rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro i _
    exact fun e => (cov x.val x.property).mp ⟨i,(form_through _ _).mp e⟩ rfl
  refine ⟨⟨(valAt x.val F)⁻¹ • F,(mem_restrictTotalDegree _ _ _).mpr
    ((totalDegree_smul_le _ _).trans degree)⟩,?_⟩
  intro y
  change valAt y.val ((valAt x.val F)⁻¹ • F) = _
  rw [map_smul,smul_eq_mul]
  split_ifs with e
  · subst y
    exact inv_mul_cancel₀ hx
  · obtain ⟨i,hi⟩:= (cov y.val y.property).mpr (fun he => e (Subtype.ext he))
    have z:valAt y.val F = 0:= by
      unfold F
      rw [map_prod]
      exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr hi)
    rw [z,mul_zero]
theorem interpolation_onto {n:ℕ} {A:Finset Point} (h:IsGC n A) :
    Function.Surjective (samples A n):= by
  choose q hq using interpolation_sep h
  intro g
  refine ⟨∑ x:↥A,g x • q x,?_⟩
  rw [map_sum]
  ext y
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,hq,smul_eq_mul]
  simp
theorem interpolation_inj {n:ℕ} {A:Finset Point} (h:IsGC n A) :
    Function.Injective (samples A n):= by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr
    (interpolation_onto h)
  rw [dim_space,Module.finrank_pi,Fintype.card_coe,h.1]
theorem vanishing_zero {n:ℕ} {A:Finset Point} (h:IsGC n A) (f:Curve)
    (hd:f.totalDegree ≤ n) (hv:∀ p∈A,valAt p f = 0):f = 0:= by
  let g:DSpace n:= ⟨f,(mem_restrictTotalDegree _ _ _).mpr hd⟩
  have z:g = 0:= by
    apply interpolation_inj h
    rw [map_zero]
    exact funext fun p => hv p.val p.property
  exact congrArg Subtype.val z
theorem small_vanishing (d:ℕ) (A:Finset Point) (h:A.card < (d+2)*(d+1)/2) :
    ∃ f:Curve,f ≠ 0∧f.totalDegree ≤ d∧∀ p∈A,valAt p f = 0:= by
  by_contra hh
  have hinj:Function.Injective (samples A d):= by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    by_contra hn
    apply hh
    refine ⟨f.val,fun e => hn (Subtype.ext e),(mem_restrictTotalDegree _ _ _).mp
      f.property,?_⟩
    exact fun p hp => congrFun hf ⟨p,hp⟩
  have m:= LinearMap.finrank_le_finrank_of_injective hinj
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
    (hd:d ≤ n) {f:Curve} (hf:f ≠ 0) (deg:f.totalDegree ≤ d) :
    (n-d+2)*(n-d+1)/2 ≤ (A.filter fun p => valAt p f ≠ 0).card:= by
  by_contra! small
  obtain ⟨g,ng,dg,zeros⟩:= small_vanishing _ _ small
  apply mul_ne_zero hf ng
  apply vanishing_zero h
  · exact (totalDegree_mul _ _).trans ((Nat.add_le_add deg dg).trans (by omega))
  intro p hp
  rw [map_mul]
  by_cases z:valAt p f = 0
  · rw [z,zero_mul]
  · rw [zeros p (mem_filter.mpr ⟨hp,z⟩),mul_zero]
theorem curve_capacity {n d:ℕ} {A:Finset Point} (h:IsGC n A)
    (hd:d ≤ n) {f:Curve} (hf:f ≠ 0) (deg:f.totalDegree ≤ d) :
    (A.filter fun p => valAt p f = 0).card + (n-d+2)*(n-d+1)/2 ≤ (n+2)*(n+1)/2:= by
  rw [← h.1,← card_filter_add_card_filter_not (s:= A) (fun p => valAt p f = 0)]
  exact Nat.add_le_add_left (off_curve h hd hf deg) _
theorem form_ne_zero {u:Equation} (hu:u.1 ≠ 0 ∨ u.2.1 ≠ 0):form u ≠ 0:= by
  intro z
  have hv (p:Point):through u p:= (form_through u p).mp (by rw [z,map_zero])
  have c:= hv (0,0)
  have a:= hv (1,0)
  have b:= hv (0,1)
  simp [through] at a b c
  rcases hu with ha | hb
  · apply ha
    linarith
  · apply hb
    linarith
theorem union_capacity {n:ℕ} {A:Finset Point} (h:IsGC n A)
    {ι:Type} (s:Finset ι) (L:ι → Equation)
    (good:∀ i∈s,(L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0) (e:s.card ≤ n) :
    (s.biUnion fun i => lineSet A (L i)).card +
      (n-s.card+2)*(n-s.card+1)/2 ≤ (n+2)*(n+1)/2:= by
  let f:= ∏ i∈s,form (L i)
  have nn:f ≠ 0:= prod_ne_zero_iff.mpr fun i hi => form_ne_zero (good i hi)
  have degree:f.totalDegree ≤ s.card:= by
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using sum_le_sum (s:= s) (fun i _ => form_degree (L i))
  refine le_trans (Nat.add_le_add_right (card_le_card ?_) _) (curve_capacity h e nn degree)
  intro p hp
  obtain ⟨i,hi,hpi⟩:= mem_biUnion.mp hp
  obtain ⟨ha,z⟩:= mem_filter.mp hpi
  refine mem_filter.mpr ⟨ha,?_⟩
  unfold f
  rw [map_prod]
  exact prod_eq_zero hi ((form_through _ _).mpr z)
theorem exclusive_nodes {A:Finset Point} (h:IsGC 7 A)
    {x:Point} (hx:x∈A) {L:Fin 7 → Equation}
    (good:∀ i,(L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0)
    (cov:∀ y∈A,(∃ i,through (L i) y) ↔ y ≠ x)
    (i:Fin 7) :
    2 ≤ ((lineSet A (L i)) \ ((univ.erase i).biUnion fun j => lineSet A (L j))).card:= by
  let B:= (univ.erase i).biUnion fun j => lineSet A (L j)
  have en:(univ.erase i).card = 6:= by simp
  have p:= union_capacity h (univ.erase i) L (fun j _ => good j) (by omega)
  rw [en] at p
  have b:B.card ≤ 33:= by unfold B; omega
  have ss:B ⊆ A.erase x:= by
    rw [← cover_eq cov]
    exact biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _)
  have q:(A.erase x) \ B ⊆ lineSet A (L i) \ B:= by
    intro y hy
    obtain ⟨he,no⟩:= mem_sdiff.mp hy
    obtain ⟨ne,ha⟩:= mem_erase.mp he
    obtain ⟨j,z⟩:= (cov y ha).mpr ne
    have ji:j = i:= by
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
def proper (u:Equation):Prop:= u.1 ≠ 0 ∨ u.2.1 ≠ 0
def IsLine (A S:Finset Point):Prop:= ∃ u:Equation,proper u∧S = lineSet A u
def Capped (A:Finset Point) (k:ℕ):Prop :=
  ∀ u:Equation,proper u → (lineSet A u).card ≤ k
lemma IsLine.sub {A S:Finset Point} (h:IsLine A S):S ⊆ A:= by
  obtain ⟨u,_,rfl⟩:= h
  exact filter_subset _ _
lemma IsLine.le {A S:Finset Point} (h:IsLine A S) {k:ℕ} (cap:Capped A k) :
    S.card ≤ k:= by
  obtain ⟨u,g,rfl⟩:= h
  exact cap u g
private theorem same_direction {u v:Equation} {x y:Point} (ne:x ≠ y)
    (hx:through u x) (hy:through u y) (gx:through v x) (gy:through v y) :
    u.1 * v.2.1 - u.2.1 * v.1 = 0:= by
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
theorem through_of_shared {u v:Equation} {x y z:Point} (g:proper u) (ne:x ≠ y)
    (hx:through u x) (hy:through u y) (gx:through v x) (gy:through v y)
    (hz:through u z):through v z:= by
  have d:= same_direction ne hx hy gx gy
  unfold through at *
  rcases g with a | b
  · apply (mul_eq_zero.mp (show u.1*(v.1*z.1+v.2.1*z.2+v.2.2) = 0 by
      linear_combination u.1 * gx + v.1 * hz - v.1 * hx + (z.2-x.2) * d)).resolve_left a
  · apply (mul_eq_zero.mp (show u.2.1*(v.1*z.1+v.2.1*z.2+v.2.2) = 0 by
      linear_combination u.2.1 * gx + v.2.1 * hz - v.2.1 * hx - (z.1-x.1) * d)).resolve_left b
theorem IsLine.overlap {A S T:Finset Point} (h:IsLine A S) (g:IsLine A T)
    (ne:S ≠ T):(S∩T).card ≤ 1:= by
  obtain ⟨u,hu,rfl⟩:= h
  obtain ⟨v,hv,rfl⟩:= g
  apply card_le_one.mpr
  intro x hx y hy
  by_contra dif
  simp only [lineSet,mem_inter,mem_filter] at hx hy
  apply ne
  ext z
  simp only [lineSet,mem_filter]
  exact and_congr_right fun _ => ⟨through_of_shared hu dif hx.1.2 hy.1.2 hx.2.2 hy.2.2,
    through_of_shared hv dif hx.2.2 hy.2.2 hx.1.2 hy.1.2⟩
def IsCover (A:Finset Point) (x:Point) (S:Finset (Finset Point)):Prop :=
  S.card = 7∧(∀ l∈S,IsLine A l)∧S.biUnion id = A.erase x
theorem cover_as_sets {A:Finset Point} (h:IsGC 7 A) {x:Point} (hx:x∈A)
    {L:Fin 7 → Equation} (good:∀ i,proper (L i))
    (cov:∀ p∈A,(∃ i,through (L i) p) ↔ p ≠ x) :
    IsCover A x (univ.image (fun i => lineSet A (L i))):= by
  have inj:Function.Injective (fun i => lineSet A (L i)):= by
    intro i j eq
    change lineSet A (L i) = lineSet A (L j) at eq
    by_contra diff
    have cap:= exclusive_nodes h hx good cov i
    have sub:lineSet A (L i) ⊆ ((univ.erase i).biUnion fun k => lineSet A (L k)):= by
      exact fun a ha => mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨Ne.symm diff,mem_univ j⟩,eq ▸ ha⟩
    rw [sdiff_eq_empty_iff_subset.mpr sub,card_empty] at cap
    omega
  refine ⟨by rw [card_image_of_injective _ inj]; simp,?_,?_⟩
  · intro l hl
    obtain ⟨i,_,rfl⟩:= mem_image.mp hl
    exact ⟨L i,good i,rfl⟩
  · rw [image_biUnion]
    exact cover_eq cov
theorem obtain_cover {A:Finset Point} (h:IsGC 7 A) {x:Point} (hx:x∈A) :
    ∃ S,IsCover A x S:= by
  obtain ⟨L,good,cov⟩:= h.2 x hx
  exact ⟨_,cover_as_sets (L:= L) h hx good cov⟩
def users (A:Finset Point) (S:Point → Finset (Finset Point)) (l:Finset Point) :=
  A.filter fun y => l∈S y
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
def restrictLine (m b:ℝ):Curve →ₐ[ℝ] Polynomial ℝ :=
  MvPolynomial.aeval ![Polynomial.X,Polynomial.C m * Polynomial.X + Polynomial.C b]
def I (R:Finset Point) (d:ℕ):Submodule ℝ (DSpace d) :=
  LinearMap.ker (samples R d)
def V (m b:ℝ) (R:Finset Point) (d:ℕ):Submodule ℝ (Polynomial ℝ) :=
  (I R d).map ((restrictLine m b).toLinearMap.comp (DSpace d).subtype)
theorem mem_I {R:Finset Point} {d:ℕ} {f:DSpace d} :
    f∈I R d ↔ ∀ p∈R,valAt p f.val = 0:= by
  rw [I,LinearMap.mem_ker]
  exact ⟨fun h p hp => congrFun h ⟨p,hp⟩,fun h => funext fun p => h p.val p.property⟩
theorem mem_V {m b:ℝ} {R:Finset Point} {d:ℕ} {p:Polynomial ℝ} :
    p∈V m b R d ↔ ∃ f:Curve,f.totalDegree ≤ d ∧
      (∀ x∈R,valAt x f = 0)∧restrictLine m b f = p:= by
  constructor
  · rintro ⟨f,hf,e⟩
    exact ⟨f.val,(MvPolynomial.mem_restrictTotalDegree _ _ _).mp f.property,mem_I.mp hf,e⟩
  · rintro ⟨f,hf,z,e⟩
    exact ⟨⟨f,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hf⟩,mem_I.mpr z,e⟩
instance V_finite (m b:ℝ) (R:Finset Point) (d:ℕ) :
    Module.Finite ℝ (V m b R d):= by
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
def residualProduct (S:Point → Finset (Finset Point)) (l:Finset Point)
    (u:Finset Point → Equation) (y:Point):Curve :=
  ∏ t∈(S y).erase l,form (u t)
theorem residual_separator {A:Finset Point} {S:Point → Finset (Finset Point)}
    (cov:∀ y∈A,IsCover A y (S y)) {l:Finset Point}
    {u:Finset Point → Equation} (line:∀ t,IsLine A t → t = lineSet A (u t))
    {y:Point} (hy:y∈users A S l) :
    (residualProduct S l u y).totalDegree ≤ 6∧valAt y (residualProduct S l u y) ≠ 0 ∧
      ∀ x∈A,x ∉ l → x ≠ y → valAt x (residualProduct S l u y) = 0:= by
  obtain ⟨ha,hl⟩:= mem_filter.mp hy
  have hh:= cov y ha
  unfold residualProduct
  refine ⟨?_,?_,?_⟩
  · refine (totalDegree_finsetProd _ _).trans ?_
    have b:= sum_le_sum (s:= (S y).erase l) (fun t _ => form_degree (u t))
    simpa [card_erase_of_mem hl,hh.1] using b
  · rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro t ht he
    have k:= (mem_erase.mp ht).2
    have a:y∈t:= by
      rw [line t (hh.2.1 t k)]
      exact mem_filter.mpr ⟨ha,(form_through _ _).mp he⟩
    have b:y∈(S y).biUnion id:= mem_biUnion.mpr ⟨t,k,a⟩
    rw [hh.2.2] at b
    exact notMem_erase _ _ b
  · intro x hx hn ne
    have a:x∈(S y).biUnion id:= by rw [hh.2.2]; exact mem_erase.mpr ⟨ne,hx⟩
    obtain ⟨t,ht,hxt⟩:= mem_biUnion.mp a
    change x∈t at hxt
    have neq:t ≠ l:= fun e => hn (e ▸ hxt)
    rw [map_prod]
    refine prod_eq_zero (mem_erase.mpr ⟨neq,ht⟩) ((form_through _ _).mpr ?_)
    rw [line t (hh.2.1 t ht)] at hxt
    exact (mem_filter.mp hxt).2
theorem user_product {A:Finset Point} {S:Point → Finset (Finset Point)}
    (cov:∀ y∈A,IsCover A y (S y)) {l:Finset Point} (m b:ℝ)
    {u:Finset Point → Equation} (line:∀ t,IsLine A t → t = lineSet A (u t))
    {y:Point} (hy:y∈users A S l) :
    (∏ t∈(S y).erase l,restrictLine m b (form (u t)))∈V m b (A \ (l ∪ users A S l)) 6:= by
  obtain ⟨hf,_,z⟩:= residual_separator cov line hy
  refine mem_V.mpr ⟨_,hf,?_,?_⟩
  · intro x hx
    obtain ⟨xa,xn⟩:= mem_sdiff.mp hx
    exact z x xa (fun a => xn (mem_union_left _ a))
      (fun e => xn (mem_union_right _ (e.symm ▸ hy)))
  · exact map_prod _ _ _
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
theorem common_factor_count {A:Finset Point}
    {x y:Point} (hx:x∈A) (ne:x ≠ y) {S T:Finset (Finset Point)}
    (hs:IsCover A x S) (ht:IsCover A y T):(S∩T).card ≤ 6:= by
  have sub:S∩T ⊆ S:= inter_subset_left
  have sub':S∩T ⊆ T:= inter_subset_right
  by_contra! gt
  have es:= eq_of_subset_of_card_le sub (by rw [hs.1]; omega)
  have et:= eq_of_subset_of_card_le sub' (by rw [ht.1]; omega)
  have eq:A.erase x = A.erase y:= by
    rw [← hs.2.2,← ht.2.2,es.symm.trans et]
  have m:x∈A.erase y:= mem_erase.mpr ⟨ne,hx⟩
  rw [← eq] at m
  exact notMem_erase _ _ m
open Polynomial
theorem linear_coprime_of_sep {P Q:ℝ[X]} (deg:P.natDegree = 1)
    (sep:∀ r:ℝ,P.eval r = 0 → Q.eval r ≠ 0):IsCoprime P Q:= by
  have nz:P ≠ 0:= ne_zero_of_natDegree_gt (show 0 < P.natDegree by omega)
  have d:P.degree = 1:= by rw [degree_eq_natDegree nz,deg]; rfl
  apply ((Polynomial.irreducible_of_degree_eq_one d).isCoprime_or_dvd Q).resolve_right
  obtain ⟨r,hr⟩:= Polynomial.exists_root_of_degree_eq_one d
  rintro ⟨F,rfl⟩
  have e:P.eval r = 0:= hr
  apply sep r e
  rw [eval_mul,e,zero_mul]
theorem common_dvd_prod_inter {α:Type*} [DecidableEq α]
    {B C:Finset α} {f:α → ℝ[X]}
    (co:∀ u∈B,∀ v∈C,u ≠ v → IsCoprime (f u) (f v))
    {g:ℝ[X]} (hB:g ∣ ∏ u∈B,f u) (hC:g ∣ ∏ u∈C,f u) :
    g ∣ ∏ u∈B∩C,f u:= by
  have cop:IsCoprime (∏ u∈B,f u) (∏ v∈C \ (B∩C),f v):= by
    apply IsCoprime.prod_left
    intro u hu
    apply IsCoprime.prod_right
    intro v hv
    obtain ⟨hvc,hn⟩:= mem_sdiff.mp hv
    exact co u hu v hvc fun e => hn (mem_inter.mpr ⟨e ▸ hu,hvc⟩)
  apply (cop.of_isCoprime_of_dvd_left hB).dvd_of_dvd_mul_left
  rw [prod_sdiff (show B∩C ⊆ C from inter_subset_right)]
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
    (u:Finset Point → Equation) (good:∀ t∈T,proper (u t))
    (trace:∀ t∈T,t = lineSet A (u t)) :
    ∃ m b:ℝ,(∀ p∈A,p.2 ≠ m*p.1+b) ∧
      (∀ t∈T,(restrictLine m b (form (u t))).natDegree = 1) ∧
      (∀ t∈T,∀ w∈T,t ≠ w → ∀ r:ℝ,
        (restrictLine m b (form (u t))).eval r = 0 →
        (restrictLine m b (form (u w))).eval r ≠ 0):= by
  let slopes:= T.image fun t => -(u t).1 / (u t).2.1
  obtain ⟨m,hm⟩:= slopes.exists_notMem
  have nz (t) (ht:t∈T):(u t).1 + (u t).2.1*m ≠ 0:= by
    intro e
    by_cases c:(u t).2.1 = 0
    · exact (good t ht).elim (fun h => h (by simpa [c] using e)) (fun h => h c)
    apply hm
    exact mem_image.mpr ⟨t,ht,(div_eq_iff c).mpr (by linarith)⟩
  let bad (i:↥(T ×ˢ T)):Set ℝ :=
    {b | i.val.1 ≠ i.val.2∧∃ r:ℝ,through (u i.val.1) (r,m*r+b) ∧
      through (u i.val.2) (r,m*r+b)}
  have fin (i:↥(T ×ˢ T)):(bad i).Finite:= by
    apply Set.Subsingleton.finite
    rintro b ⟨ne,r,hr,hr'⟩ c ⟨_,s,hs,hs'⟩
    have ht:= (mem_product.mp i.property).1
    have hw:= (mem_product.mp i.property).2
    by_contra bc
    have diff:(r,m*r+b) ≠ (s,m*s+c):= by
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
  let pts:= A.image fun p => p.2 - m*p.1
  obtain ⟨b,hb⟩:= (pts.finite_toSet.union (Set.finite_iUnion fin)).exists_notMem
  have val (t):restrictLine m b (form (u t)) =
      C ((u t).1+(u t).2.1*m) * X + C ((u t).2.1*b+(u t).2.2):= by
    simp [restrictLine,form,Polynomial.algebraMap_eq]
    ring
  have root (t) (r:ℝ) (h:(restrictLine m b (form (u t))).eval r = 0) :
      through (u t) (r,m*r+b):= by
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
noncomputable def timesX:K[X] →ₗ[K] K[X]:= LinearMap.mulLeft K X
abbrev Space (K:Type*) [Field K]:= Submodule K K[X]
noncomputable def Up (V:Space K):= V ⊔ V.map timesX
noncomputable def Down (V:Space K):= V ⊓ V.comap timesX
theorem injX:Function.Injective (timesX (K:= K)):= by
  intro f g h
  exact mul_left_cancel₀ X_ne_zero h
theorem map_dim (V:Space K) :
    finrank K (V.map timesX) = finrank K V :=
  (Submodule.equivMapOfInjective (timesX (K:= K)) (injX (K:= K)) V).finrank_eq.symm
theorem conservation (V:Space K) [FiniteDimensional K V] :
    finrank K (Up V) + finrank K (Down V) = 2 * finrank K V:= by
  have h:(Down V).map timesX = V ⊓ V.map timesX:= by
    ext q
    constructor
    · rintro ⟨p,⟨hp,hx⟩,rfl⟩
      exact ⟨hx,p,hp,rfl⟩
    · rintro ⟨hq,p,hp,rfl⟩
      exact ⟨p,⟨hp,hq⟩,rfl⟩
  rw [← map_dim (Down V),h]
  unfold Up
  rw [Submodule.finrank_sup_add_finrank_inf_eq,map_dim,two_mul]
theorem ne_bot (V:Space K) (h:0 < finrank K V):V ≠ ⊥:= by
  intro eq
  subst V
  simp at h
theorem strict (V:Space K) (h:0 < finrank K V)
    {d:ℕ} (bound:∀ p∈V,p.natDegree ≤ d):V < Up V:= by
  refine lt_of_le_not_ge le_sup_left ?_
  intro incl
  obtain ⟨p,hp,hn⟩:= Submodule.exists_mem_ne_zero_of_ne_bot (ne_bot V h)
  have aux (i:ℕ):∃ q∈V,q ≠ 0∧i ≤ q.natDegree:= by
    induction i with
    | zero => exact ⟨p,hp,hn,Nat.zero_le _⟩
    | succ i ih =>
      obtain ⟨q,hq,nz,deg⟩:= ih
      refine ⟨X*q,incl ((show V.map timesX ≤ Up V from le_sup_right) (show timesX q∈V.map timesX from ⟨q,hq,rfl⟩)),
        mul_ne_zero X_ne_zero nz,?_⟩
      rw [natDegree_X_mul nz]
      exact Nat.succ_le_succ deg
  obtain ⟨q,hq,_,deg⟩:= aux (d+1)
  exact Nat.not_succ_le_self d (deg.trans (bound q hq))
instance finiteUp (V:Space K) [FiniteDimensional K V]:FiniteDimensional K (Up V):= by
  unfold Up
  infer_instance
theorem growth (V:Space K) [FiniteDimensional K V] (h:0 < finrank K V)
    {d:ℕ} (bound:∀ p∈V,p.natDegree ≤ d) :
    finrank K V + 1 ≤ finrank K (Up V) :=
  Submodule.finrank_lt_finrank_of_lt (strict V h bound)
theorem equality (V:Space K) [FiniteDimensional K V] (h:0 < finrank K V)
    {d:ℕ} (bound:∀ p∈V,p.natDegree ≤ d)
    (small:finrank K (Up V) ≤ finrank K V + 1) :
    ∃ g:K[X],g ≠ 0∧∀ p∈V,g ∣ p∧p.natDegree + 1 ≤ g.natDegree + finrank K V:= by
  by_cases one:finrank K V = 1
  · obtain ⟨g,hg,nz⟩:= Submodule.exists_mem_ne_zero_of_ne_bot (ne_bot V h)
    have e:(K ∙ g) = V:= Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hg)) ((finrank_span_singleton nz).trans one.symm)
    refine ⟨g,nz,?_⟩
    intro p hp
    rw [← e] at hp
    obtain ⟨a,rfl⟩:= Submodule.mem_span_singleton.mp hp
    rw [one]
    exact ⟨by rw [smul_eq_C_mul]; exact dvd_mul_left _ _,Nat.add_le_add_right (natDegree_smul_le a g) _⟩
  have hd:Down V ≤ V:= inf_le_left
  let _:FiniteDimensional K (Down V):= Submodule.finiteDimensional_of_le hd
  have size:finrank K (Down V) + 1 = finrank K V:= by
    have:= conservation V
    have:= growth V h bound
    omega
  have pos:0 < finrank K (Down V):= by omega
  have bd:∀ p∈Down V,p.natDegree ≤ d:= fun p hp => bound p (hd hp)
  have le:Up (Down V) ≤ V:= by
    refine sup_le hd ?_
    rintro _ ⟨p,hp,rfl⟩
    exact hp.2
  have eq:= Submodule.eq_of_le_of_finrank_eq le
    (le_antisymm (Submodule.finrank_mono le) (size ▸ growth (Down V) pos bd))
  obtain ⟨g,gn,H⟩:= equality (Down V) pos bd (by rw [eq,size])
  refine ⟨g,gn,?_⟩
  intro p hp
  rw [←eq] at hp
  obtain ⟨a,ha,b,⟨c,hc,rfl⟩,rfl⟩:= Submodule.mem_sup.mp hp
  change g ∣ a + X*c∧(a + X*c).natDegree + 1 ≤ _
  refine ⟨dvd_add (H a ha).1 (dvd_mul_of_dvd_right (H c hc).1 _),?_⟩
  have d1:= (H a ha).2
  have d2:= (H c hc).2
  have:= natDegree_add_le a (X*c)
  have hm:= natDegree_mul_le (p:= (X:K[X])) (q:= c)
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
  ∀ (m b:ℝ) (R:Finset Point),(∀ p∈R,p.2 ≠ m*p.1+b) →
    (∀ i,∀ p∈V m b R i,p.natDegree ≤ i) ∧
    (∀ i,BinaryGrowth.Up (V m b R i) ≤ V m b R (i+1)) ∧
    (∀ i,finrank ℝ (V m b R (i+1)) + finrank ℝ (I R i) = finrank ℝ (I R (i+1))) ∧
    finrank ℝ (V m b R 0) = finrank ℝ (I R 0)
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
theorem mem_V_succ {m b:ℝ} {R:Finset Point} {d:ℕ} {p:Polynomial ℝ}
    (hp:p∈V m b R d):p∈V m b R (d+1):= by
  obtain ⟨f,h,z,e⟩:= mem_V.mp hp
  exact mem_V.mpr ⟨f,h.trans (Nat.le_succ _),z,e⟩
theorem mul_X_mem_V {m b:ℝ} {R:Finset Point} {d:ℕ} {p:Polynomial ℝ}
    (hp:p∈V m b R d):Polynomial.X * p∈V m b R (d+1):= by
  obtain ⟨f,h,z,rfl⟩:= mem_V.mp hp
  refine mem_V.mpr ⟨X 0 * f,?_,?_,?_⟩
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega)
  · intro x hx
    rw [map_mul,z x hx,mul_zero]
  · rw [map_mul]
    simp [restrictLine]
theorem natDegree_mem_V {m b:ℝ} {R:Finset Point} {d:ℕ} {p:Polynomial ℝ}
    (hp:p∈V m b R d):p.natDegree ≤ d:= by
  obtain ⟨f,h,_,rfl⟩:= mem_V.mp hp
  let x:Fin 2 → Polynomial ℝ:= ![Polynomial.X,Polynomial.C m * Polynomial.X + Polynomial.C b]
  have dx (i:Fin 2):(x i).natDegree ≤ 1:= by
    fin_cases i
    · exact le_of_eq Polynomial.natDegree_X
    · change (Polynomial.C m * Polynomial.X + Polynomial.C b).natDegree ≤ 1
      exact (Polynomial.natDegree_add_le _ _).trans (max_le
        (Polynomial.natDegree_mul_le.trans (by simp)) (by simp))
  change (aeval x f).natDegree ≤ d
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
private def axis (m b:ℝ):Curve:= X 1 - (C m * X 0 + C b)
private theorem axis_val (m b:ℝ) (p:Point) :
    valAt p (axis m b) = p.2 - (m*p.1 + b):= by
  simp [valAt,axis]
private theorem axis_ne (m b:ℝ):axis m b ≠ 0:= by
  intro e
  have a:= axis_val m b (0,b+1)
  simp [e] at a
private theorem axis_degree (m b:ℝ):(axis m b).totalDegree = 1:= by
  have h:(axis m b).totalDegree ≤ 1:= by
    unfold axis
    exact (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_add _ _).trans
      (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))))
  by_contra ne
  have e:= (totalDegree_eq_zero_iff_eq_C (p:= axis m b)).mp (by omega)
  have a:= axis_val m b (0,b)
  have c:= axis_val m b (0,b+1)
  rw [e] at a c
  simp [valAt] at a c
  linarith
private theorem restrict_axis (m b:ℝ):restrictLine m b (axis m b) = 0:= by
  simp [restrictLine,axis]
private theorem axis_dvd (m b:ℝ) {f:Curve} (h:restrictLine m b f = 0) :
    axis m b ∣ f:= by
  let g:Curve →ₐ[ℝ] Curve :=
    (Polynomial.aeval (R:= ℝ) (X 0:Curve)).comp (restrictLine m b)
  have d (p:Curve):axis m b ∣ p - g p:= by
    induction p using MvPolynomial.induction_on with
    | C a =>
      have eq:g (C a) = C a:= g.commutes a
      rw [eq,sub_self]
      exact dvd_zero _
    | add p q hp hq =>
      rw [map_add,add_sub_add_comm]
      exact dvd_add hp hq
    | mul_X p i hp =>
      have hi:axis m b ∣ (X i:Curve) - g (X i):= by
        fin_cases i
        · simp [g,restrictLine]
        · have eg:g (X 1) = C m * X 0 + C b:= by
            simp [g,restrictLine,algebraMap_eq]
          change axis m b ∣ X 1 - g (X 1)
          rw [eg]
          exact dvd_refl _
      rw [map_mul,show p * X i - g p * g (X i) = (p-g p)*X i + g p*(X i-g (X i)) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hi _)
  have e:g f = 0:= by simp only [g,AlgHom.comp_apply,h,map_zero]
  simpa only [e,sub_zero] using d f
private def axisMul (m b:ℝ) (R:Finset Point) (d:ℕ) :
    ↥(I R d) →ₗ[ℝ] ↥(I R (d+1)) where
  toFun p:= ⟨⟨axis m b * p.val.val,by
    rw [mem_restrictTotalDegree]
    have pd:= (mem_restrictTotalDegree _ _ _).mp p.val.property
    exact (totalDegree_mul _ _).trans (by rw [axis_degree]; omega)⟩,by
      apply mem_I.mpr
      intro x hx
      change valAt x (axis m b * p.val.val) = 0
      rw [map_mul,mem_I.mp p.property x hx,mul_zero]⟩
  map_add' p q:= Subtype.ext (Subtype.ext (mul_add _ _ _))
  map_smul' a p:= Subtype.ext (Subtype.ext (mul_smul_comm _ _ _))
private def proj (m b:ℝ) (R:Finset Point) (d:ℕ) :
    ↥(I R d) →ₗ[ℝ] Polynomial ℝ :=
  ((restrictLine m b).toLinearMap.comp (DSpace d).subtype).comp (I R d).subtype
private theorem proj_range (m b:ℝ) (R:Finset Point) (d:ℕ) :
    LinearMap.range (proj m b R d) = V m b R d:= by
  unfold proj V
  rw [LinearMap.range_comp,Submodule.range_subtype]
private theorem proj_ker (m b:ℝ) (R:Finset Point) (d:ℕ)
    (avoid:∀ p∈R,p.2 ≠ m*p.1+b) :
    LinearMap.ker (proj m b R (d+1)) = LinearMap.range (axisMul m b R d):= by
  ext p
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  change restrictLine m b p.val.val = 0 ↔ _
  constructor
  · intro h
    obtain ⟨g,e⟩:= axis_dvd m b h
    have dg:g.totalDegree ≤ d:= by
      by_cases z:g = 0
      · simp [z]
      have t:= (mem_restrictTotalDegree _ _ _).mp p.val.property
      rw [e,totalDegree_mul_of_isDomain (axis_ne m b) z,axis_degree] at t
      omega
    let q:DSpace d:= ⟨g,(mem_restrictTotalDegree _ _ _).mpr dg⟩
    have qz:q∈I R d:= by
      apply mem_I.mpr
      intro x hx
      have a:= mem_I.mp p.property x hx
      rw [e,map_mul,axis_val] at a
      exact (mul_eq_zero.mp a).resolve_left (sub_ne_zero.mpr (avoid x hx))
    exact ⟨⟨q,qz⟩,Subtype.ext (Subtype.ext e.symm)⟩
  · rintro ⟨q,rfl⟩
    change restrictLine m b (axis m b * q.val.val) = 0
    rw [map_mul,restrict_axis,zero_mul]
private theorem rank_restriction {E F G:Type} [AddCommGroup E] [AddCommGroup F]
    [AddCommGroup G] [Module ℝ E] [Module ℝ F] [Module ℝ G] [FiniteDimensional ℝ E]
    (f:E →ₗ[ℝ] F) (g:G →ₗ[ℝ] E) (W:Submodule ℝ F)
    (inj:Function.Injective g) (hr:LinearMap.range f = W)
    (hk:LinearMap.ker f = LinearMap.range g) :
    finrank ℝ W + finrank ℝ G = finrank ℝ E:= by
  have t:= f.finrank_range_add_finrank_ker
  rw [hr,hk,← (LinearEquiv.ofInjective g inj).finrank_eq] at t
  exact t
private theorem rank_restriction_real {E G:Type} [AddCommGroup E]
    [AddCommGroup G] [Module ℝ E] [Module ℝ G] [FiniteDimensional ℝ E]
    (f:E →ₗ[ℝ] Polynomial ℝ) (g:G →ₗ[ℝ] E) (W:Submodule ℝ (Polynomial ℝ))
    (inj:Function.Injective g) (hr:LinearMap.range f = W)
    (hk:LinearMap.ker f = LinearMap.range g) :
    finrank ℝ W + finrank ℝ G = finrank ℝ E :=
  rank_restriction (F:= Polynomial ℝ) f g W inj hr hk
theorem slice_dim (m b:ℝ) (R:Finset Point) (d:ℕ)
    (avoid:∀ p∈R,p.2 ≠ m*p.1+b) :
    finrank ℝ (V m b R (d+1)) + finrank ℝ (I R d) = finrank ℝ (I R (d+1)):= by
  have inj:Function.Injective (axisMul m b R d):= by
    intro p q e
    exact Subtype.ext (Subtype.ext (mul_left_cancel₀ (axis_ne m b)
      (congrArg (fun x:↥(I R (d+1)) => x.val.val) e)))
  have q:= rank_restriction_real (E:= ↥(I R (d+1))) (G:= ↥(I R d)) (proj m b R (d+1)) (axisMul m b R d)
    (V m b R (d+1)) inj (proj_range m b R (d+1)) (proj_ker m b R d avoid)
  exact q
theorem slice_zero (m b:ℝ) (R:Finset Point) :
    finrank ℝ (V m b R 0) = finrank ℝ (I R 0):= by
  have inj:Function.Injective (proj m b R 0):= by
    apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    have d:= (mem_restrictTotalDegree _ _ _).mp p.val.property
    have e:= totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero d)
    change restrictLine m b p.val.val = 0 at hp
    rw [e] at hp
    simp [restrictLine] at hp
    apply Subtype.ext
    apply Subtype.ext
    change p.val.val = 0
    exact e.trans (by rw [hp,map_zero])
  rw [← proj_range,← (LinearEquiv.ofInjective (proj m b R 0) inj).finrank_eq]
theorem slice_sum (m b:ℝ) (R:Finset Point) (d:ℕ)
    (avoid:∀ p∈R,p.2 ≠ m*p.1+b) :
    (∑ i∈range (d+1),finrank ℝ (V m b R i)) = finrank ℝ (I R d):= by
  induction d with
  | zero => simpa using slice_zero m b R
  | succ d ih =>
    rw [sum_range_succ,ih,add_comm,slice_dim m b R d avoid]
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open scoped Classical
theorem all_slices:SliceData:= by
  intro m b R avoid
  refine ⟨fun _ _ hp => natDegree_mem_V hp,?_,fun d => slice_dim m b R d avoid,
    slice_zero m b R⟩
  intro i
  unfold BinaryGrowth.Up
  refine sup_le (fun _ hp => mem_V_succ hp) ?_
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
    (hp:through u p) (hq:¬ through u q):Irreducible (form u):= by
  have e:(form u).totalDegree = 1:= by
    have a:= (form_through _ _).mpr hp
    have b:= mt (form_through _ _).mp hq
    have d:= form_degree u
    by_contra hn
    have c:= (totalDegree_eq_zero_iff_eq_C (p:= form u)).mp (by omega)
    apply b
    rw [c] at a ⊢
    simpa only [valAt,aeval_C] using a
  apply irreducible_of_totalDegree_eq_one e
  intro a ha
  apply isUnit_iff_ne_zero.mpr
  intro z
  have f:form u = 0:= by ext i; simpa [z] using ha i
  simp [f] at e
private theorem cp_factor {F:Curve} (hp:Prime F) {ι:Type} (s:Finset ι)
    (g:ι → Curve) (hd:F ∣ ∏ i∈s,g i):∃ i∈s,F ∣ g i:= by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty] at hd
    exact (hp.not_isUnit (isUnit_of_dvd_one hd)).elim
  | @insert a s ha ih =>
    rw [prod_insert ha,hp.dvd_mul] at hd
    rcases hd with h | h
    · exact ⟨a,mem_insert_self ..,h⟩
    obtain ⟨j,hj,h⟩:= ih h
    exact ⟨j,mem_insert_of_mem hj,h⟩
private theorem cp_through {u v:Equation} (d:form u ∣ form v) {p:Point}
    (h:through u p):through v p:= by
  have a:= (form_through _ _).mpr h
  have b:= map_dvd (valAt p) d
  rw [a,zero_dvd_iff] at b
  exact (form_through _ _).mp b
theorem trace_factor {X:Finset Point} {u:Equation} {x:Point}
    (hu:(lineSet X u).Nonempty) (hx:¬ through u x)
    {n:ℕ} {L:Fin n → Equation} (hL:∀ j,¬ through (L j) x)
    (d:form u ∣ ∏ j,form (L j)) :
    ∃ j,lineSet X (L j) = lineSet X u:= by
  obtain ⟨y,hy⟩:= hu
  have hy':= (mem_filter.mp hy).2
  have hu':= irreducible_crossing hy' hx
  obtain ⟨i,_,hi⟩:= cp_factor hu'.prime univ (fun j => form (L j)) d
  have hr:= hu'.dvd_symm (irreducible_crossing (cp_through hi hy') (hL i)) hi
  refine ⟨i,?_⟩
  ext z
  simp only [lineSet,mem_filter]
  exact and_congr_right fun _ => ⟨cp_through hr,cp_through hi⟩
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
theorem gc_separator_multiple {X:Finset Point} {n:ℕ} (h:IsGC n X)
    {x:Point} {P F:Curve} (hp:P.totalDegree ≤ n) (hf:F.totalDegree ≤ n)
    (hn:F ≠ 0) (zp:∀ y∈X,y ≠ x → valAt y P = 0)
    (zf:∀ y∈X,y ≠ x → valAt y F = 0):F ∣ P:= by
  have nz:valAt x F ≠ 0:= by
    intro hx
    apply hn
    apply vanishing_zero h F hf
    intro y hy
    by_cases e:y = x
    · subst y; exact hx
    exact zf y hy e
  let c:= valAt x P / valAt x F
  refine ⟨C c,sub_eq_zero.mp (vanishing_zero h _ ?_ ?_)⟩
  · refine (totalDegree_sub ..).trans (max_le hp ?_)
    exact (totalDegree_mul ..).trans (by simpa using hf)
  · intro y hy
    rw [map_sub,map_mul,show valAt y (C c) = c by simp [valAt]]
    by_cases e:y = x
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
  G.totalDegree ≤ d∧valAt x G ≠ 0∧∀ y∈Y,y ≠ x → valAt y G = 0
def CanSep (d:ℕ) (Y:Finset Point) (x:Point):Prop :=
  ∃ G,Separates d Y x G
theorem interpolate_users {Y:Finset Point} {d:ℕ} (g:↥Y → ℝ)
    (h:∀ x:↥Y,g x ≠ 0 → CanSep d Y x.val) :
    ∃ G:DSpace d,samples Y d G = g:= by
  have step (x:↥Y):∃ G:DSpace d,∀ y:↥Y,
      samples Y d G y = if y = x then g x else 0:= by
    by_cases e:g x = 0
    · exact ⟨0,fun y => by simp [e]⟩
    obtain ⟨P,hp,hx,hz⟩:= h x e
    refine ⟨⟨(g x / valAt x.val P) • P,(mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_smul_le _ _).trans hp)⟩,?_⟩
    intro y
    change valAt y.val ((g x / valAt x.val P) • P) = _
    rw [map_smul,smul_eq_mul]
    split_ifs with he
    · subst y
      exact div_mul_cancel₀ _ hx
    · rw [hz y.val y.property (fun ee => he (Subtype.ext ee)),mul_zero]
  choose G hG using step
  refine ⟨∑ x,G x,?_⟩
  rw [map_sum]
  ext y
  simp only [Finset.sum_apply,hG]
  simp
theorem exists_nonuser {Y:Finset Point} {d:ℕ}
    (hcard:(d+2)*(d+1)/2 < Y.card):∃ x∈Y,¬ CanSep d Y x:= by
  by_contra! hh
  have hs:Function.Surjective (samples Y d) :=
    fun g => interpolate_users g (fun x _ => hh _ x.property)
  have:Module.Finite ℝ (DSpace d):= Module.finite_of_finrank_pos (by
    rw [dim_space]
    apply Nat.div_pos _ (by decide:0 < 2)
    nlinarith)
  have le:= LinearMap.finrank_le_finrank_of_surjective hs
  rw [dim_space,Module.finrank_pi,Fintype.card_coe] at le
  exact hcard.not_ge le
theorem second_nonuser {Y:Finset Point} {d:ℕ} {x:Point}
    (hx:x∈Y) (hn:¬ CanSep d Y x) {G:Curve} (hd:G.totalDegree ≤ d)
    (hxG:valAt x G ≠ 0) :
    ∃ y∈Y,y ≠ x∧¬ CanSep d Y y∧valAt y G ≠ 0:= by
  by_contra! hc
  let g:↥Y → ℝ:= fun y => if y.val = x then 0 else valAt y.val G
  have hc' (y:↥Y) (hy:g y ≠ 0):CanSep d Y y.val:= by
    by_cases he:y.val = x
    · exact (hy (if_pos he)).elim
    by_contra hu
    apply hy
    exact (if_neg he).trans (hc y.val y.property he hu)
  obtain ⟨F,hF⟩:= interpolate_users g hc'
  have e (y:Point) (hy:y∈Y):valAt y F.val = if y = x then 0 else valAt y G :=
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
theorem line_separates_two {p q:Point} (ne:q ≠ p) :
    ∃ L:Curve,L.totalDegree ≤ 1∧valAt q L = 0∧valAt p L ≠ 0:= by
  by_cases eq:q.1 = p.1
  · have e:p.2 ≠ q.2:= fun h => ne (Prod.ext eq h.symm)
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
private theorem user_away_gen {A:Finset Point} {S:Point → Finset (Finset Point)}
    (cov:∀ y∈A,IsCover A y (S y)) {l:Finset Point} {y:Point}
    (hy:y∈users A S l):y ∉ l:= by
  obtain ⟨ha,hl⟩:= mem_filter.mp hy
  intro h
  have a:y∈(S y).biUnion id:= mem_biUnion.mpr ⟨l,hl,h⟩
  rw [(cov y ha).2.2] at a
  exact notMem_erase _ _ a
private theorem equations_for_gen (A:Finset Point) :
    ∃ u:Finset Point → Equation,∀ t,IsLine A t → t = lineSet A (u t):= by
  have e:∀ t,IsLine A t → ∃ v,t = lineSet A v:= by
    intro t h
    obtain ⟨v,_,hv⟩:= h
    exact ⟨v,hv⟩
  choose! u hu using e
  exact ⟨u,hu⟩
private theorem user_rank_six_gen {A:Finset Point} (h:IsGC 7 A)
    {S:Point → Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    {l:Finset Point} (hl:IsLine A l) :
    let U:= users A S l
    let R:= A \ (l ∪ U)
    finrank ℝ (I R 6) = U.card:= by
  intro U R
  let ev:= (samples U 6).comp (I R 6).subtype
  have inj:Function.Injective ev:= by
    apply (injective_iff_map_eq_zero _).mpr
    intro f z
    obtain ⟨v,gv,el⟩:= hl
    have d:f.val.val.totalDegree ≤ 6:= (mem_restrictTotalDegree _ _ _).mp f.val.property
    have zero:form v * f.val.val = 0:= by
      apply vanishing_zero h
      · exact (totalDegree_mul _ _).trans (Nat.add_le_add (form_degree v) d)
      intro x hx
      rw [map_mul]
      by_cases xl:x∈l
      · rw [el] at xl
        rw [(form_through _ _).mpr (mem_filter.mp xl).2,zero_mul]
      by_cases xu:x∈U
      · have z':valAt x f.val.val = 0:= congrFun z ⟨x,xu⟩
        rw [z',mul_zero]
      have xr:x∈R:= mem_sdiff.mpr ⟨hx,fun a => (mem_union.mp a).elim xl xu⟩
      rw [mem_I.mp f.property x xr,mul_zero]
    exact Subtype.ext (Subtype.ext ((mul_eq_zero.mp zero).resolve_left (form_ne_zero gv)))
  have sur:Function.Surjective ev:= by
    obtain ⟨u,line⟩:= equations_for_gen A
    have sep:∀ y:↥U,∃ q:↥(I R 6),∀ x:↥U,ev q x = if x = y then 1 else 0:= by
      intro y
      obtain ⟨d,nz,z⟩:= residual_separator cov line y.property
      let g:DSpace 6:= ⟨residualProduct S l u y.val,(mem_restrictTotalDegree _ _ _).mpr d⟩
      have mem:g∈I R 6:= by
        apply mem_I.mpr
        intro x hx
        obtain ⟨xa,xn⟩:= mem_sdiff.mp hx
        exact z x xa (fun a => xn (mem_union_left _ a))
          (fun e => xn (mem_union_right _ (e.symm ▸ y.property)))
      let t:↥(I R 6):= ⟨g,mem⟩
      refine ⟨(valAt y.val g.val)⁻¹ • t,?_⟩
      intro x
      rw [map_smul,Pi.smul_apply,smul_eq_mul]
      change (valAt y.val g.val)⁻¹ * valAt x.val g.val = _
      split_ifs with ex
      · subst x
        exact inv_mul_cancel₀ nz
      · have e:valAt x.val g.val = 0:= z _ (mem_filter.mp x.property).1
          (user_away_gen cov x.property) (fun a => ex (Subtype.ext a))
        rw [e,mul_zero]
    choose q hq using sep
    intro g
    refine ⟨∑ y:↥U,g y • q y,?_⟩
    rw [map_sum]
    ext x
    simp only [Finset.sum_apply,map_smul,Pi.smul_apply,hq,smul_eq_mul]
    simp
  have e:= (LinearEquiv.ofBijective ev ⟨inj,sur⟩).finrank_eq
  simpa only [Module.finrank_pi,Fintype.card_coe] using e
theorem user_ranks_general {A:Finset Point} (h:IsGC 7 A)
    {S:Point → Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    {l:Finset Point} (hl:IsLine A l) :
    let U:= users A S l
    let R:= A \ (l ∪ U)
    finrank ℝ (I R 6) = U.card∧finrank ℝ (I R 7) = l.card + U.card:= by
  intro U R
  refine ⟨user_rank_six_gen h cov hl,?_⟩
  have sur:Function.Surjective (samples R 7):= by
    intro f
    let g:↥A → ℝ:= fun p => if hp:p.val∈R then f ⟨p.val,hp⟩ else 0
    obtain ⟨q,hq⟩:= interpolation_onto h g
    refine ⟨q,?_⟩
    ext x
    have ax:= (mem_sdiff.mp x.property).1
    have z:= congrFun hq (⟨x.val,ax⟩:↥A)
    change valAt x.val q.val = _
    simpa [g,x.property,samples] using z
  have dim:= (samples R 7).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_pi,Fintype.card_coe,dim_space] at dim
  have sub:l ∪ U ⊆ A:= union_subset hl.sub (filter_subset _ _)
  have dis:Disjoint l U:= disjoint_left.mpr (fun _ hl hu => user_away_gen cov hu hl)
  have a:= card_le_card sub
  rw [card_union_of_disjoint dis,h.1] at a
  have c:R.card = (7+2)*(7+1)/2 - (l.card+U.card):= by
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
theorem common_dvd_subfamily {α β:Type*} [DecidableEq β] (S:α → Finset β) (f:β → ℝ[X])
    {U:Finset α} (co:∀ a∈U.biUnion S,∀ b∈U.biUnion S,a ≠ b →
      IsCoprime (f a) (f b))
    {g:ℝ[X]} (dv:∀ x∈U,g ∣ ∏ u∈S x,f u)
    (V:Finset α) (sub:V ⊆ U) (hne:V.Nonempty) :
    ∃ W:Finset β,(∀ x∈V,W ⊆ S x)∧g ∣ ∏ u∈W,f u:= by
  induction V using Finset.induction_on with
  | empty => simp at hne
  | @insert x V _ ih =>
    have xu:x∈U:= sub (mem_insert_self x V)
    have vu:V ⊆ U:= (subset_insert x V).trans sub
    by_cases hv:V.Nonempty
    · obtain ⟨W,ws,wd⟩:= ih vu hv
      refine ⟨W∩S x,?_,common_dvd_prod_inter ?_ wd (dv x xu)⟩
      · intro y hy
        rcases mem_insert.mp hy with rfl | h
        · exact inter_subset_right
        · exact inter_subset_left.trans (ws y h)
      · intro a ha b hb ne
        obtain ⟨y,hy⟩:= hv
        exact co a (mem_biUnion.mpr ⟨y,vu hy,ws y hy ha⟩)
          b (mem_biUnion.mpr ⟨x,xu,hb⟩) ne
    · refine ⟨S x,?_,dv x xu⟩
      intro y hy
      rcases mem_insert.mp hy with rfl | h
      · exact Subset.rfl
      · exact (hv ⟨y,h⟩).elim
theorem all_users_common {U:Finset Point} (hu:U.Nonempty)
    (S:Point → Finset (Finset Point)) {l:Finset Point} (hl:∀ x∈U,l∈S x)
    (f:Finset Point → ℝ[X])
    (deg:∀ u∈U.biUnion S,(f u).natDegree = 1)
    (sep:∀ u∈U.biUnion S,∀ v∈U.biUnion S,u ≠ v →
      ∀ r:ℝ,(f u).eval r = 0 → (f v).eval r ≠ 0)
    {g:ℝ[X]} (dv:∀ x∈U,g ∣ ∏ u∈(S x).erase l,f u) :
    ∃ W:Finset (Finset Point),l∈W∧g.natDegree + 1 ≤ W.card ∧
      ∀ x∈U,W ⊆ S x:= by
  let T (x:Point):= (S x).erase l
  have sub:U.biUnion T ⊆ U.biUnion S:= by
    intro t ht
    obtain ⟨x,hx,tx⟩:= mem_biUnion.mp ht
    exact mem_biUnion.mpr ⟨x,hx,(mem_erase.mp tx).2⟩
  have co:∀ a∈U.biUnion T,∀ b∈U.biUnion T,a ≠ b → IsCoprime (f a) (f b) :=
    fun a ha b hb ne => linear_coprime_of_sep (deg a (sub ha))
      (sep a (sub ha) b (sub hb) ne)
  obtain ⟨W,ws,wd⟩:= common_dvd_subfamily T f co dv U Subset.rfl hu
  obtain ⟨x,hx⟩:= hu
  have nl:l ∉ W:= fun hw => notMem_erase _ _ (ws x hx hw)
  have d:∀ u∈W,(f u).natDegree = 1 :=
    fun u h => deg u (sub (mem_biUnion.mpr ⟨x,hx,ws x hx h⟩))
  have nz:(∏ u∈W,f u) ≠ 0:= by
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
end OMA.S_g_gasca_maeztu_7
end
section
open Module Polynomial
namespace BinaryGrowth
variable {K:Type*} [Field K]
def Excess (m u:ℕ):Prop :=
  (m ≤ 6∧8 ≤ u) ∨ (m ≤ 5∧5 ≤ u) ∨ (m ≤ 4∧3 ≤ u) ∨ (m ≤ 3∧2 ≤ u)
theorem strong_sextic (V:ℕ → Space K) [∀ i,FiniteDimensional K (V i)]
    (bd:∀ i,∀ p∈V i,p.natDegree ≤ i)
    (up:∀ i,Up (V i) ≤ V (i+1))
    (many:Excess (finrank K (V 7)) (∑ i∈Finset.range 7,finrank K (V i)))
    (six:∃ p∈V 6,p.natDegree = 6) :
    ∃ g:K[X],8 ≤ g.natDegree + finrank K (V 7)∧∀ p∈V 6,g ∣ p:= by
  have step (i:ℕ) (h:0 < finrank K (V i)) :
      finrank K (V i) + 1 ≤ finrank K (V (i+1)) :=
    (growth (V i) h (bd i)).trans (Submodule.finrank_mono (up i))
  simp only [Finset.sum_range_succ,Finset.sum_range_zero] at many
  obtain ⟨p,hp,hp6⟩:= six
  unfold Excess at many
  have h0:0 < finrank K (V 0) → finrank K (V 0) + 1 ≤ finrank K (V 1):= step 0
  have h1:0 < finrank K (V 1) → finrank K (V 1) + 1 ≤ finrank K (V 2):= step 1
  have h2:0 < finrank K (V 2) → finrank K (V 2) + 1 ≤ finrank K (V 3):= step 2
  have h3:0 < finrank K (V 3) → finrank K (V 3) + 1 ≤ finrank K (V 4):= step 3
  have h4:0 < finrank K (V 4) → finrank K (V 4) + 1 ≤ finrank K (V 5):= step 4
  have h5:0 < finrank K (V 5) → finrank K (V 5) + 1 ≤ finrank K (V 6):= step 5
  have h6:0 < finrank K (V 6) → finrank K (V 6) + 1 ≤ finrank K (V 7):= step 6
  have pos:0 < finrank K (V 6):= by
    by_contra! hn
    omega
  have last:= h6 pos
  have upper:finrank K (V 6) ≤ 5:= by have:= h6 pos; omega
  by_cases hi:finrank K (V 7) ≤ finrank K (V 6) + 1
  · have small:finrank K (Up (V 6)) ≤ finrank K (V 7):= Submodule.finrank_mono (up 6)
    obtain ⟨g,_,hg⟩:= equality (V 6) pos (bd 6) (by omega)
    exact ⟨g,by have:= (hg p hp).2; omega,fun q hq => (hg q hq).1⟩
  have five:0 < finrank K (V 5)∧finrank K (V 6) ≤ finrank K (V 5) + 1:= by
    omega
  have s:finrank K (V 5) + 1 ≤ finrank K (V 6):= step 5 (by omega)
  have small:finrank K (Up (V 5)) ≤ finrank K (V 6):= Submodule.finrank_mono (up 5)
  have eq:Up (V 5) = V 6 :=
    Submodule.eq_of_le_of_finrank_eq (up 5) (by
      have:= growth (V 5) (by omega) (bd 5)
      omega)
  obtain ⟨g,_,hg⟩:= equality (V 5) (by omega) (bd 5) (by omega)
  have aux (q:K[X]) (hq:q∈V 6):g ∣ q ∧
      q.natDegree ≤ g.natDegree + finrank K (V 5):= by
    rw [←eq] at hq
    obtain ⟨a,ha,b,⟨c,hc,rfl⟩,rfl⟩:= Submodule.mem_sup.mp hq
    change g ∣ a + X*c∧(a + X*c).natDegree ≤ _
    refine ⟨dvd_add (hg a ha).1 (dvd_mul_of_dvd_right (hg c hc).1 _),?_⟩
    have d1:= (hg a ha).2
    have d2:= (hg c hc).2
    have:= natDegree_add_le a (X*c)
    have hm:= natDegree_mul_le (p:= (X:K[X])) (q:= c)
    rw [natDegree_X] at hm
    omega
  exact ⟨g,by have:= (aux p hp).2; omega,fun q hq => (aux q hq).1⟩
end BinaryGrowth
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial Module
open scoped Classical
theorem strong_users {A:Finset Point} (h:IsGC 7 A)
    (S:Point → Finset (Finset Point)) (cov:∀ y∈A,IsCover A y (S y))
    {l:Finset Point} (hl:IsLine A l)
    (excess:BinaryGrowth.Excess l.card (users A S l).card) :
    ∃ W:Finset (Finset Point),9 ≤ W.card + l.card∧l∈W∧∀ x∈users A S l,W ⊆ S x:= by
  let U:= users A S l
  have non:U.Nonempty:= card_pos.mp (by unfold U; unfold BinaryGrowth.Excess at excess; omega)
  obtain ⟨x,hx⟩:= non
  have base (y) (hy:y∈U):y∈A:= (mem_filter.mp hy).1
  have xl (y) (hy:y∈U):l∈S y:= (mem_filter.mp hy).2
  have ea:∀ t,IsLine A t → ∃ u,proper u∧t = lineSet A u:= fun _ ht => ht
  choose! u hu using ea
  have line (t) (ht:IsLine A t):= (hu t ht).2
  have all (t) (ht:t∈U.biUnion S):IsLine A t:= by
    obtain ⟨y,hy,ht⟩:= mem_biUnion.mp ht
    exact (cov _ (base y hy)).2.1 t ht
  obtain ⟨m,b,avoid,deg,sep⟩:= transverse_forms (A:= A) (U.biUnion S) u
    (fun t ht => (hu t (all t ht)).1) (fun t ht => line t (all t ht))
  let R:= A \ (l ∪ U)
  let f:= fun t => restrictLine m b (form (u t))
  have px (y) (hy:y∈U):(∏ t∈(S y).erase l,f t)∈V m b R 6 :=
    user_product cov m b line hy
  have av:∀ p∈R,p.2 ≠ m*p.1+b:= fun p hp => avoid p (mem_sdiff.mp hp).1
  obtain ⟨bd,up,step,_⟩:= all_slices m b R av
  have ranks:finrank ℝ (I R 6) = U.card∧finrank ℝ (I R 7) = l.card + U.card :=
    user_ranks_general h cov hl
  have top:finrank ℝ (V m b R 7) = l.card:= by
    have s:finrank ℝ (V m b R 7) + finrank ℝ (I R 6) = finrank ℝ (I R 7):= step 6
    rw [ranks.1,ranks.2] at s
    exact Nat.add_right_cancel s
  have many:BinaryGrowth.Excess (finrank ℝ (V m b R 7))
      (∑ i∈range 7,finrank ℝ (V m b R i)):= by
    rw [top,show (∑ i∈range 7,finrank ℝ (V m b R i)) = finrank ℝ (I R 6) from
      slice_sum m b R 6 av,ranks.1]
    exact excess
  have df (t) (ht:t∈(S x).erase l):(f t).natDegree = 1 :=
    deg t (mem_biUnion.mpr ⟨x,hx,(mem_erase.mp ht).2⟩)
  have six:(∏ t∈(S x).erase l,f t).natDegree = 6:= by
    have nz (t) (ht:t∈(S x).erase l):f t ≠ 0 :=
      ne_zero_of_natDegree_gt (show 0 < (f t).natDegree by rw [df t ht]; decide)
    rw [Polynomial.natDegree_prod _ _ nz,sum_congr rfl df,sum_const,smul_eq_mul,
      mul_one,card_erase_of_mem (xl x hx),(cov x (base x hx)).1]
  obtain ⟨g,big,dvd⟩:= BinaryGrowth.strong_sextic (V m b R) bd up many ⟨_,px x hx,six⟩
  rw [top] at big
  obtain ⟨W,lW,lo,co⟩:= all_users_common (U:= U) ⟨x,hx⟩ S xl f deg sep (g:= g) (fun y hy => dvd _ (px y hy))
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
    {S:Point → Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    {D:Finset (Finset Point)} (size:D.card ≤ 7)
    (lines:∀ l∈D,IsLine A l∧l.Nonempty)
    (rich:(A \ D.biUnion id).card = (7-D.card+2)*(7-D.card+1)/2)
    (x:Point) (hx:x∈A \ D.biUnion id):D ⊆ S x:= by
  obtain ⟨xa,avoid⟩:= mem_sdiff.mp hx
  have hs:= cov x xa
  have ea:∀ t,IsLine A t → ∃ u,proper u∧t = lineSet A u:= fun _ ht => ht
  choose! u hu using ea
  have lt (t) (ht:t∈D):= (hu t (lines t ht).1).2
  let e:= (Finset.equivFinOfCardEq hs.1).symm
  let L:Fin 7 → Equation:= fun i => u (e i).val
  have ls (i:Fin 7):(e i).val = lineSet A (L i) :=
    (hu _ (hs.2.1 _ (e i).property)).2
  have av (t) (ht:t∈D):¬ through (u t) x:= by
    intro m
    have hit:x∈t:= by rw [lt t ht]; exact mem_filter.mpr ⟨xa,m⟩
    exact avoid (mem_biUnion.mpr ⟨t,ht,hit⟩)
  have al (i:Fin 7):¬ through (L i) x:= by
    intro m
    have hit:x∈(e i).val:= by rw [ls i]; exact mem_filter.mpr ⟨xa,m⟩
    have bad:x∈(S x).biUnion id:= mem_biUnion.mpr ⟨_,(e i).property,hit⟩
    rw [hs.2.2] at bad
    exact notMem_erase _ _ bad
  have small:((A \ D.biUnion id).erase x).card < (7-D.card+2)*(7-D.card+1)/2:= by
    rw [← rich]
    exact card_erase_lt_of_mem hx
  obtain ⟨T,tn,td,tz⟩:= small_vanishing (7-D.card) _ small
  let B:= ∏ t∈D,form (u t)
  have bn:B ≠ 0:= by
    apply prod_ne_zero_iff.mpr
    intro t ht he
    exact av t ht ((form_through _ _).mp (by rw [he,map_zero]))
  have bd:(B*T).totalDegree ≤ 7:= by
    have b:B.totalDegree ≤ D.card:= by
      refine (totalDegree_finsetProd _ _).trans ?_
      simpa using (sum_le_sum (s:= D) (fun t _ => form_degree (u t)))
    exact (totalDegree_mul ..).trans ((Nat.add_le_add b td).trans (by omega))
  have bz:∀ y∈A,y ≠ x → valAt y (B*T) = 0:= by
    intro y hy ne
    rw [map_mul]
    by_cases hit:y∈D.biUnion id
    · apply mul_eq_zero_of_left
      obtain ⟨t,ht,yt⟩:= mem_biUnion.mp hit
      change y∈t at yt
      rw [lt t ht] at yt
      unfold B
      rw [map_prod]
      exact prod_eq_zero ht ((form_through _ _).mpr (mem_filter.mp yt).2)
    exact mul_eq_zero_of_right _ (tz _ (mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨hy,hit⟩⟩))
  have pd:(∏ i,form (L i)).totalDegree ≤ 7:= by
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using (sum_le_sum (s:= (univ:Finset (Fin 7))) (fun i _ => form_degree (L i)))
  have pz:∀ y∈A,y ≠ x → valAt y (∏ i,form (L i)) = 0:= by
    intro y hy ne
    have hit:y∈(S x).biUnion id:= by rw [hs.2.2]; exact mem_erase.mpr ⟨ne,hy⟩
    obtain ⟨t,ht,yt⟩:= mem_biUnion.mp hit
    obtain ⟨i,hi⟩:= e.surjective ⟨t,ht⟩
    have m:y∈(e i).val:= by rw [hi]; exact yt
    rw [ls i] at m
    rw [map_prod]
    exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr (mem_filter.mp m).2)
  have dv:= gc_separator_multiple h pd bd (mul_ne_zero bn tn) pz bz
  intro t ht
  have di:form (u t) ∣ B:= dvd_prod_of_mem (fun j => form (u j)) ht
  have nt:(lineSet A (u t)).Nonempty:= by rw [← lt t ht]; exact (lines t ht).2
  obtain ⟨i,eq⟩:= trace_factor nt (av t ht) al ((dvd_mul_of_dvd_left di T).trans dv)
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
private theorem partner_degree {u:Equation} (hu:proper u):(form u).totalDegree = 1:= by
  have d:= form_degree u
  by_contra no
  have e:= (totalDegree_eq_zero_iff_eq_C (p:= form u)).mp (by omega)
  have eq (p:Point):valAt p (form u) = valAt (0,0) (form u):= by
    rw [e]
    simp [valAt]
  have a:= eq (1,0)
  have b:= eq (0,1)
  simp [form,valAt] at a b
  exact hu.elim (fun ha => ha a) (fun hb => hb b)
theorem partner_product {D:Finset (Finset Point)} {u:Finset Point → Equation}
    (good:∀ L∈D,proper (u L)) :
    (∏ L∈D,form (u L)).totalDegree = D.card:= by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have g:= good a (mem_insert_self ..)
    have gs:∀ L∈s,proper (u L):= fun L hl => good L (mem_insert_of_mem hl)
    have nz:(∏ L∈s,form (u L)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun L hl => form_ne_zero (gs L hl)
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
def cost (l:Finset Point):ℕ :=
  (if l.card = 3 then 2 else 0) + (if l.card = 4 then 7 else 0) +
  (if l.card = 5 then 13 else 0) + (if l.card = 6 then 20 else 0)
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A:Finset Point} {S:Point → Finset (Finset Point)} {x:Point}
  {F:Finset (Finset Point)} {l:Finset Point}
theorem six_union_capacity (h:IsGC 7 A) (size:F.card = 6)
    (lines:∀ k∈F,IsLine A k):(F.biUnion id).card ≤ 33:= by
  have ea:∀ t,IsLine A t → ∃ u,proper u∧t = lineSet A u:= fun _ ht => ht
  choose! u hu using ea
  have e:F.biUnion id = F.biUnion (fun t => lineSet A (u t)):= by
    ext p
    simp only [mem_biUnion,id_eq]
    constructor
    · rintro ⟨t,ht,hp⟩
      exact ⟨t,ht,(hu t (lines t ht)).2 ▸ hp⟩
    · rintro ⟨t,ht,hp⟩
      exact ⟨t,ht,(hu t (lines t ht)).2.symm ▸ hp⟩
  have a:= union_capacity h F u (fun t ht => (hu t (lines t ht)).1) (by omega)
  rw [← e,size] at a
  norm_num at a
  omega
theorem IsCover.erase_bound (h:IsGC 7 A) (hx:x∈A) (hs:IsCover A x F)
    (hl:l∈F) :
    ((F.erase l).biUnion id).card ≤ 33∧35 ≤ l.card + ((F.erase l).biUnion id).card:= by
  have e:F.biUnion id = l ∪ (F.erase l).biUnion id:= by
    conv_lhs => rw [← insert_erase hl]
    rw [biUnion_insert]
    rfl
  have b:= card_union_le l ((F.erase l).biUnion id)
  rw [← e,hs.2.2,card_erase_of_mem hx,h.1] at b
  exact ⟨six_union_capacity h (by rw [card_erase_of_mem hl,hs.1])
    (fun k hk => hs.2.1 k (mem_erase.mp hk).2),b⟩
theorem IsCover.line_lower (h:IsGC 7 A) (hx:x∈A) (hs:IsCover A x F)
    (hl:l∈F):2 ≤ l.card:= by
  obtain ⟨u,v⟩:= IsCover.erase_bound h hx hs hl
  omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
theorem family_range {n:ℕ} {A Y:Finset Point} (h:IsGC n A) {V:Type}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (f:V →ₗ[ℝ] Curve)
    (deg:∀ v,(f v).totalDegree ≤ n) (van:∀ v,∀ p∈A,p ∉ Y → valAt p (f v) = 0) :
    (Y.card < finrank ℝ V → ∃ v ≠ 0,f v = 0) ∧
    (Function.Injective f → finrank ℝ V = Y.card → ∀ P:Curve,P.totalDegree ≤ n →
      (∀ p∈A,p ∉ Y → valAt p P = 0) → ∃ v,f v = P):= by
  let g:V →ₗ[ℝ] (↥Y → ℝ):= LinearMap.pi fun y => (valAt y.val).toLinearMap.comp f
  have ker (v:V) (w:Curve) (dw:w.totalDegree ≤ n) (zw:∀ p∈A,p ∉ Y → valAt p w = 0)
      (e:∀ y:↥Y,valAt y.val (f v) = valAt y.val w):f v = w:= by
    rw [← sub_eq_zero]
    apply vanishing_zero h
    · exact (totalDegree_sub _ _).trans (max_le (deg v) dw)
    intro p hp
    rw [map_sub,sub_eq_zero]
    by_cases py:p∈Y
    · exact e ⟨p,py⟩
    rw [van v p hp py,zw p hp py]
  have dimY:finrank ℝ (↥Y → ℝ) = Y.card:= by rw [finrank_fintype_fun_eq_card,Fintype.card_coe]
  constructor
  · intro lt
    have ni:¬ Function.Injective g:= fun i => by
      have:= LinearMap.finrank_le_finrank_of_injective i
      omega
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff] at ni
    push Not at ni
    obtain ⟨v,hv,nz⟩:= ni
    refine ⟨v,nz,ker v 0 (by simp) (by simp) fun y => ?_⟩
    simpa [g] using congrFun (LinearMap.mem_ker.mp hv) y
  intro inj e P dP zP
  have gi:Function.Injective g:= by
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    intro v hv
    refine (map_eq_zero_iff f inj).mp (ker v 0 (by simp) (by simp) fun y => ?_)
    simpa [g] using congrFun (LinearMap.mem_ker.mp hv) y
  obtain ⟨v,hv⟩:= (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (e.trans dimY.symm)).mp gi
    (fun y => valAt y.val P)
  exact ⟨v,ker v P dP zP fun y => congrFun hv y⟩
def mulBy (G:Curve) (d:ℕ):DSpace d →ₗ[ℝ] Curve :=
  (LinearMap.mulLeft ℝ G).comp (DSpace d).subtype
theorem mulBy_inj {G:Curve} (nz:G ≠ 0) (d:ℕ):Function.Injective (mulBy G d):= by
  intro a b e
  exact Subtype.ext (mul_left_cancel₀ nz e)
theorem deg_mem {d:ℕ} (w:DSpace d):w.val.totalDegree ≤ d:= (mem_restrictTotalDegree _ _ _).mp w.2
theorem tight_dvd {n d e:ℕ} {A Y:Finset Point} (h:IsGC n A) {G:Curve} (nz:G ≠ 0)
    (dg:G.totalDegree ≤ e) (le:e + d ≤ n) (zero:∀ p∈A,p ∉ Y → valAt p G = 0)
    (size:Y.card = (d+2)*(d+1)/2) {P:Curve} (dP:P.totalDegree ≤ n)
    (zP:∀ p∈A,p ∉ Y → valAt p P = 0):G ∣ P:= by
  obtain ⟨v,hv⟩:= (family_range h (mulBy G d)
    (fun v => (totalDegree_mul _ _).trans ((Nat.add_le_add dg (deg_mem v)).trans le))
    (fun v p hp py => by
      change valAt p (G * v.val) = 0
      rw [map_mul,zero p hp py,zero_mul])).2 (mulBy_inj nz d)
      ((dim_space d).trans size.symm) P dP zP
  exact ⟨v.val,hv.symm⟩
theorem form_deg {u:Equation} (hu:proper u):(form u).totalDegree = 1:= by
  simpa using partner_product (D:= {∅}) (u:= fun _ => u) (fun _ _ => hu)
theorem deg_prime {f:Curve} (deg:f.totalDegree = 1):Prime f:= by
  refine (irreducible_of_totalDegree_eq_one deg fun a ha => isUnit_iff_ne_zero.mpr fun z => ?_).prime
  have hf:f = 0:= by ext i; simpa [z] using ha i
  simp [hf] at deg
theorem form_prime {u:Equation} (hu:proper u):Prime (form u):= deg_prime (form_deg hu)
theorem linear_form {p:Curve} (hp:p.totalDegree ≤ 1):∃ u,p = form u:= by
  let g:Equation →ₗ[ℝ] DSpace 1 :=
    { toFun:= fun u => ⟨form u,(mem_restrictTotalDegree _ _ _).mpr (form_degree u)⟩
      map_add':= fun u v => Subtype.ext (by simp [form]; ring)
      map_smul':= fun a v => Subtype.ext (by simp [form,smul_eq_C_mul]; ring) }
  have inj:Function.Injective g:= by
    intro u v e
    have q (z:Point):valAt z (form u) = valAt z (form v) :=
      congrArg (fun w:DSpace 1 => valAt z w.val) e
    have a:= q (0,0)
    have b:= q (1,0)
    have d:= q (0,1)
    simp [form,valAt] at a b d
    ext <;> linarith
  have dim:finrank ℝ Equation = finrank ℝ (DSpace 1):= by rw [dim_space]; simp
  obtain ⟨u,hu⟩:= (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
    ⟨p,(mem_restrictTotalDegree _ _ _).mpr hp⟩
  exact ⟨u,(congrArg Subtype.val hu).symm⟩
theorem split_dvd {F:Finset (Finset Point)} {f:Finset Point → Curve}
    (pr:∀ t∈F,Prime (f t)) {c:Curve} (d:c ∣ ∏ t∈F,f t) :
    ∃ G ⊆ F,Associated c (∏ t∈G,f t):= by
  induction F using Finset.induction_on generalizing c with
  | empty =>
    rw [prod_empty] at d
    exact ⟨∅,Subset.rfl,by rw [prod_empty]; exact associated_one_iff_isUnit.mpr (isUnit_of_dvd_one d)⟩
  | @insert a s ha ih =>
    rw [prod_insert ha] at d
    obtain ⟨c₁,c₂,h₁,h₂,rfl⟩:= exists_dvd_and_dvd_of_dvd_mul d
    obtain ⟨G,sub,as⟩:= ih (fun t ht => pr t (mem_insert_of_mem ht)) h₂
    rcases (pr a (mem_insert_self ..)).irreducible.dvd_iff.mp h₁ with un | eq
    · exact ⟨G,sub.trans (subset_insert ..),((associated_isUnit_mul_left_iff un).mpr (Associated.refl _)).trans as⟩
    refine ⟨insert a G,insert_subset_insert _ sub,?_⟩
    rw [prod_insert (fun m => ha (sub m))]
    exact eq.symm.mul_mul as
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
def Eqs (A:Finset Point) (u:Finset Point → Equation):Prop :=
  ∀ t,IsLine A t → proper (u t)∧t = lineSet A (u t)
theorem eqs_exist (A:Finset Point):∃ u,Eqs A u:= by
  have ea:∀ t,IsLine A t → ∃ u,proper u∧t = lineSet A u:= fun _ ht => ht
  choose! u hu using ea
  exact ⟨u,hu⟩
abbrev lp (u:Finset Point → Equation) (T:Finset (Finset Point)):Curve:= ∏ t∈T,form (u t)
variable {A:Finset Point} {S:Point → Finset (Finset Point)} {u:Finset Point → Equation}
  {T:Finset (Finset Point)} {L M:Finset Point}
theorem Eqs.mem (hu:Eqs A u) {t:Finset Point} (ht:IsLine A t) {p:Point} (hp:p∈A) :
    valAt p (form (u t)) = 0 ↔ p∈t:= by
  rw [form_through]
  conv_rhs => rw [(hu t ht).2]
  simp [lineSet,hp]
theorem Eqs.zero (hu:Eqs A u) (lines:∀ t∈T,IsLine A t) {p:Point} (hp:p∈A) :
    valAt p (lp u T) = 0 ↔ p∈T.biUnion id:= by
  rw [map_prod,prod_eq_zero_iff,mem_biUnion]
  exact exists_congr fun t => and_congr_right fun ht => hu.mem (lines t ht) hp
theorem Eqs.same (hu:Eqs A u) (hl:IsLine A L) (hm:IsLine A M)
    (d:form (u L) ∣ form (u M)):L = M:= by
  have e:= (form_prime (hu L hl).1).irreducible.dvd_symm (form_prime (hu M hm).1).irreducible d
  ext p
  constructor
  · intro hp
    have pa:= hl.sub hp
    exact (hu.mem hm pa).mp (by
      obtain ⟨w,hw⟩:= d
      rw [hw,map_mul,(hu.mem hl pa).mpr hp,zero_mul])
  · intro hp
    have pa:= hm.sub hp
    exact (hu.mem hl pa).mp (by
      obtain ⟨w,hw⟩:= e
      rw [hw,map_mul,(hu.mem hm pa).mpr hp,zero_mul])
theorem Eqs.dvd (hu:Eqs A u) (lines:∀ t∈T,IsLine A t) (hl:IsLine A L)
    (d:form (u L) ∣ lp u T):L∈T:= by
  obtain ⟨t,ht,e⟩:= (form_prime (hu L hl).1).exists_mem_finset_dvd d
  exact hu.same hl (lines t ht) e ▸ ht
theorem assoc_facts {F P:Curve} (nz:P ≠ 0) (as:Associated F P) :
    F.totalDegree = P.totalDegree∧(∀ p,valAt p F = 0 ↔ valAt p P = 0):= by
  obtain ⟨w,hw⟩:= as.dvd
  obtain ⟨v,hv⟩:= as.symm.dvd
  have nF:F ≠ 0:= fun e => nz (by rw [hw,e,zero_mul])
  have nw:w ≠ 0:= fun e => nz (by rw [hw,e,mul_zero])
  have nv:v ≠ 0:= fun e => nF (by rw [hv,e,mul_zero])
  have a:= (congrArg totalDegree hw).trans (totalDegree_mul_of_isDomain nF nw)
  have b:= (congrArg totalDegree hv).trans (totalDegree_mul_of_isDomain nz nv)
  exact ⟨by omega,fun p => ⟨fun z => by rw [hw,map_mul,z,zero_mul],
    fun z => by rw [hv,map_mul,z,zero_mul]⟩⟩
theorem Eqs.split (hu:Eqs A u) (lines:∀ t∈T,IsLine A t) {F:Curve} (d:F ∣ lp u T) :
    ∃ G ⊆ T,G.card = F.totalDegree∧(∀ p∈A,valAt p F = 0 ↔ p∈G.biUnion id) ∧
      ∀ t∈G,form (u t) ∣ F:= by
  obtain ⟨G,sub,as⟩:= split_dvd (F:= T) (f:= fun t => form (u t)) (c:= F)
    (fun t ht => form_prime (hu t (lines t ht)).1) d
  have good:∀ t∈G,proper (u t):= fun t ht => (hu t (lines t (sub ht))).1
  have nz:lp u G ≠ 0:= prod_ne_zero_iff.mpr fun t ht => form_ne_zero (good t ht)
  obtain ⟨a,b⟩:= assoc_facts (P:= lp u G) nz as
  have n:(lp u G).totalDegree = G.card:= partner_product good
  refine ⟨G,sub,n.symm.trans a.symm,?_,?_⟩
  · intro p hp
    exact (b p).trans (hu.zero (fun t ht => lines t (sub ht)) hp)
  intro t ht
  have one:form (u t) ∣ lp u G:= dvd_prod_of_mem _ ht
  exact one.trans as.symm.dvd
theorem cover_product (cov:∀ y∈A,IsCover A y (S y)) (hu:Eqs A u) {y:Point} (hy:y∈A) :
    (lp u (S y)).totalDegree ≤ 7∧∀ p∈A,valAt p (lp u (S y)) = 0 ↔ p ≠ y:= by
  obtain ⟨n,lines,eq⟩:= cov y hy
  refine ⟨(partner_product fun t ht => (hu t (lines t ht)).1).le.trans n.le,fun p hp => ?_⟩
  rw [hu.zero lines hp,eq,mem_erase]
  exact ⟨And.left,fun e => ⟨e,hp⟩⟩
structure Quartic (A:Finset Point) (S:Point → Finset (Finset Point)) (L:Finset Point)
    (F:Curve):Prop where
  nz:F ≠ 0
  deg:F.totalDegree = 4
  zero:∀ p∈A,p ∉ L → p ∉ users A S L → valAt p F = 0
variable (h:IsGC 7 A) (c:Capped A 6) (cov:∀ y∈A,IsCover A y (S y)) (hu:Eqs A u)
include h c cov
omit h c cov in
theorem Quartic.off {F:Curve} (q:Quartic A S L F) (hu:Eqs A u) (hl:IsLine A L) :
    ∀ p∈A,p ∉ users A S L → valAt p (form (u L) * F) = 0:= by
  intro p hp no
  rw [map_mul,mul_eq_zero,hu.mem hl hp]
  exact or_iff_not_imp_left.mpr fun a => q.zero p hp a no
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
  (y.1-x.1)*(z.2-x.2) = (y.2-x.2)*(z.1-x.1)
theorem Aligned.symm {x y z:Point} (h:Aligned x y z):Aligned x z y:= by
  unfold Aligned at *; linarith
theorem Aligned.trans {x y z w:Point} (ne:y ≠ x) (h:Aligned x y z) (g:Aligned x y w) :
    Aligned x z w:= by
  unfold Aligned at *
  by_cases a:y.1 - x.1 = 0
  · have b:y.2 - x.2 ≠ 0:= fun b => ne (Prod.ext (sub_eq_zero.mp a) (sub_eq_zero.mp b))
    apply mul_left_cancel₀ b
    linear_combination (z.2-x.2)*g - (w.2-x.2)*h
  · apply mul_left_cancel₀ a
    linear_combination (z.1-x.1)*g - (w.1-x.1)*h
def join (y z:Point):Equation:= (y.2-z.2,z.1-y.1,y.1*z.2-z.1*y.2)
theorem join_proper {y z:Point} (ne:y ≠ z):proper (join y z):= by
  unfold proper join
  by_contra! h
  exact ne (Prod.ext (sub_eq_zero.mp h.2).symm (sub_eq_zero.mp h.1))
theorem join_left (y z:Point):through (join y z) y:= by unfold through join; ring
theorem join_right (y z:Point):through (join y z) z:= by unfold through join; ring
theorem join_through {x y z:Point}:through (join y z) x ↔ Aligned x y z:= by
  unfold through join Aligned
  constructor <;> intro h <;> linarith
theorem pairing_separator (x:Point):∀ (d:ℕ) (E:Finset Point),x ∉ E → E.card ≤ 2*d →
    (∀ y∈E,(E.filter (Aligned x y)).card ≤ d) →
    ∃ G:Curve,G.totalDegree ≤ d∧valAt x G ≠ 0∧∀ y∈E,valAt y G = 0:= by
  intro d
  induction d with
  | zero =>
    intro E _ c _
    have:E = ∅:= card_eq_zero.mp (by omega)
    subst this
    exact ⟨1,by simp,by simp,by simp⟩
  | succ d ih =>
    intro E xE c g
    rcases E.eq_empty_or_nonempty with rfl | non
    · exact ⟨1,by simp,by simp,by simp⟩
    have ref (y:Point):Aligned x y y:= by unfold Aligned; ring
    have ext (P:Curve) (E':Finset Point) (dp:P.totalDegree ≤ 1) (xp:valAt x P ≠ 0)
        (sub:E' ⊆ E) (rest:∀ y∈E,y ∉ E' → valAt y P = 0) (c':E'.card ≤ 2*d)
        (g':∀ y∈E',(E'.filter (Aligned x y)).card ≤ d) :
        ∃ G:Curve,G.totalDegree ≤ d+1∧valAt x G ≠ 0∧∀ y∈E,valAt y G = 0:= by
      obtain ⟨G,dg,xg,zg⟩:= ih E' (fun h => xE (sub h)) c' g'
      refine ⟨P*G,(totalDegree_mul ..).trans (by omega),by rw [map_mul]; exact mul_ne_zero xp xg,?_⟩
      intro y hy
      rw [map_mul]
      by_cases m:y∈E'
      · rw [zg y m,mul_zero]
      · rw [rest y hy m,zero_mul]
    obtain ⟨y,hy,my⟩:= exists_max_image E (fun y => (E.filter (Aligned x y)).card) non
    have yx:y ≠ x:= fun e => xE (e ▸ hy)
    by_cases all:∀ z∈E,Aligned x y z
    · have eq:E.filter (Aligned x y) = E:= filter_true_of_mem all
      have b:= g y hy
      rw [eq] at b
      obtain ⟨P,dp,zp,xp⟩:= line_separates_two yx
      have k:(E.erase y).card ≤ d:= by rw [card_erase_of_mem hy]; omega
      refine ext P (E.erase y) dp xp (erase_subset ..) ?_ (by omega)
        (fun w _ => (card_le_card (filter_subset ..)).trans k)
      intro w hw nw
      have:w = y:= by by_contra q; exact nw (mem_erase.mpr ⟨q,hw⟩)
      exact this ▸ zp
    push Not at all
    obtain ⟨z₀,hz₀,nz₀⟩:= all
    obtain ⟨z,hz,mz⟩:= exists_max_image (E.filter fun z => ¬ Aligned x y z)
      (fun y => (E.filter (Aligned x y)).card) ⟨z₀,mem_filter.mpr ⟨hz₀,nz₀⟩⟩
    obtain ⟨zE,nz⟩:= mem_filter.mp hz
    have yz:y ≠ z:= fun e => nz (e ▸ ref y)
    refine ext (form (join y z)) ((E.erase y).erase z) (form_degree _)
      (fun e => nz (join_through.mp ((form_through _ _).mp e)))
      ((erase_subset ..).trans (erase_subset ..)) ?_ ?_ ?_
    · intro w hw nw
      apply (form_through _ _).mpr
      by_cases q:w = y
      · exact q ▸ join_left y z
      · have:w = z:= by by_contra r; exact nw (mem_erase.mpr ⟨r,mem_erase.mpr ⟨q,hw⟩⟩)
        exact this ▸ join_right y z
    · rw [card_erase_of_mem (mem_erase.mpr ⟨yz.symm,zE⟩),card_erase_of_mem hy]; omega
    intro w hw
    have wE:w∈E:= mem_of_mem_erase (mem_of_mem_erase hw)
    have mono:((E.erase y).erase z).filter (Aligned x w) ⊆ E.filter (Aligned x w) :=
      filter_subset_filter _ ((erase_subset ..).trans (erase_subset ..))
    have drop (v:Point) (hv:v∈E) (a:Aligned x w v)
        (out:v ∉ (E.erase y).erase z) :
        (((E.erase y).erase z).filter (Aligned x w)).card ≤ d:= by
      have lt:= card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mono,fun e => by
        have m:v∈E.filter (Aligned x w):= mem_filter.mpr ⟨hv,a⟩
        rw [← e] at m
        exact out (mem_filter.mp m).1⟩)
      have:= g w wE
      omega
    by_cases a:Aligned x w y
    · exact drop y hy a (by simp)
    by_cases b:Aligned x w z
    · exact drop z zE b (by simp)
    have dis {p q:Point} (n:¬ Aligned x p q) :
        Disjoint (E.filter (Aligned x p)) (E.filter (Aligned x q)):= by
      refine disjoint_left.mpr fun v hv hv' => n ?_
      have a1:= (mem_filter.mp hv).2
      have a2:= (mem_filter.mp hv').2
      exact Aligned.trans (fun e => xE (e ▸ (mem_filter.mp hv).1)) a1.symm a2.symm
    have three:= card_le_card (union_subset (union_subset
      (filter_subset (Aligned x w) E) (filter_subset (Aligned x y) E)) (filter_subset (Aligned x z) E))
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dis b,dis nz⟩),
      card_union_of_disjoint (dis a)] at three
    have h1:= my w wE
    have h2:= mz w (mem_filter.mpr ⟨wE,fun e => a e.symm⟩)
    have h3:= my z zE
    have h4:= card_le_card mono
    have h5:0 < (E.filter (Aligned x w)).card:= card_pos.mpr ⟨w,mem_filter.mpr ⟨wE,ref w⟩⟩
    omega
theorem small_separator {x:Point} {d:ℕ} {E:Finset Point} (xE:x ∉ E) (c:E.card ≤ d) :
    ∃ G:Curve,G.totalDegree ≤ d∧valAt x G ≠ 0∧∀ y∈E,valAt y G = 0 :=
  pairing_separator x d E xE (by omega) (fun _ _ => (card_le_card (filter_subset ..)).trans c)
theorem collinear_of_dependent {D:Finset Point} {d:ℕ} (non:D.Nonempty)
    (dep:∀ y∈D,¬ CanSep d D y)
    (few:∀ E ⊆ D,(∀ y∈E,CanSep d E y) → E.card ≤ 2*d) :
    ∃ u:Equation,proper u∧(∀ y∈D,through u y)∧d+2 ≤ D.card:= by
  have bad:(D.powerset.filter fun E => ∃ y∈E,¬ CanSep d E y).Nonempty:= by
    obtain ⟨y,hy⟩:= non
    exact ⟨D,mem_filter.mpr ⟨mem_powerset_self D,y,hy,dep y hy⟩⟩
  obtain ⟨E,hE,least⟩:= exists_min_image _ card bad
  obtain ⟨ED,x,hx,nx⟩:= mem_filter.mp hE
  rw [mem_powerset] at ED
  have sep:∀ y∈E.erase x,CanSep d (E.erase x) y:= by
    by_contra! h
    have:= least _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset x E).trans ED),h⟩)
    rw [card_erase_of_mem hx] at this
    have:= card_pos.mpr ⟨x,hx⟩
    omega
  have c:= few _ ((erase_subset x E).trans ED) sep
  obtain ⟨y,hy,big⟩:∃ y∈E.erase x,d+1 ≤ ((E.erase x).filter (Aligned x y)).card:= by
    by_contra! h
    obtain ⟨G,a,b,z⟩:= pairing_separator x d (E.erase x) (notMem_erase _ _) c
      (fun y hy => by have:= h y hy; omega)
    exact nx ⟨G,a,b,fun y hy ne => z y (mem_erase.mpr ⟨ne,hy⟩)⟩
  have xy:x ≠ y:= (ne_of_mem_erase hy).symm
  let u:= join x y
  have pu:proper u:= join_proper xy
  let P:= D.filter (through u)
  have xP:x∈P:= mem_filter.mpr ⟨ED hx,join_left x y⟩
  have onu {v:Point} (a:Aligned x y v):through u v :=
    join_through.mpr (by unfold Aligned at *; linarith)
  have bigP:d+1 ≤ (P.erase x).card:= big.trans (card_le_card fun v hv => by
    obtain ⟨m,a⟩:= mem_filter.mp hv
    obtain ⟨n,e⟩:= mem_erase.mp m
    exact mem_erase.mpr ⟨n,mem_filter.mpr ⟨ED e,onu a⟩⟩)
  rw [card_erase_of_mem xP] at bigP
  refine ⟨u,pu,?_,(show d+2 ≤ P.card by omega).trans (card_le_card (filter_subset ..))⟩
  by_contra! h
  obtain ⟨w,hw,nw⟩:= h
  let Q:= D.filter fun v => ¬ through u v
  have mQ {v:Point}:v∈Q ↔ v∈D∧¬ through u v:= mem_filter
  have off (B:Finset Point) (w:Point) (nw:¬ through u w) (wB:w ∉ B) (c:B.card+1 ≤ d) :
      ∃ G:Curve,G.totalDegree ≤ d∧valAt w G ≠ 0 ∧
        (∀ y∈B,valAt y G = 0)∧∀ y,through u y → valAt y G = 0:= by
    obtain ⟨G,dg,wg,zg⟩:= small_separator wB (le_refl B.card)
    refine ⟨form u * G,(totalDegree_mul ..).trans (by have:= form_degree u; omega),?_,?_,?_⟩
    · rw [map_mul]; exact mul_ne_zero (fun e => nw ((form_through ..).mp e)) wg
    · intro y hy; rw [map_mul,zg y hy,mul_zero]
    · intro y hy; rw [map_mul,(form_through ..).mpr hy,zero_mul]
  by_cases many:d ≤ Q.card
  · obtain ⟨T,TQ,Tc⟩:= exists_subset_card_eq many
    obtain ⟨R,RP,Rc⟩:= exists_subset_card_eq (show d+1 ≤ P.card by omega)
    have dis:Disjoint T R:= disjoint_left.mpr fun v a b =>
      (mQ.mp (TQ a)).2 (mem_filter.mp (RP b)).2
    have:= few (T ∪ R) (union_subset (TQ.trans (filter_subset ..)) (RP.trans (filter_subset ..))) (by
      intro v hv
      rcases mem_union.mp hv with vT | vR
      · obtain ⟨G,a,b,z,z'⟩:= off (T.erase v) v (mQ.mp (TQ vT)).2 (notMem_erase _ _)
          (by rw [card_erase_of_mem vT]; have:= card_pos.mpr ⟨v,vT⟩; omega)
        refine ⟨G,a,b,fun y hy ne => ?_⟩
        rcases mem_union.mp hy with yT | yR
        · exact z y (mem_erase.mpr ⟨ne,yT⟩)
        · exact z' y (mem_filter.mp (RP yR)).2
      · have vu:through u v:= (mem_filter.mp (RP vR)).2
        have vT:v ∉ T:= fun a => disjoint_left.mp dis a vR
        have dis':Disjoint T (R.erase v):= dis.mono_right (erase_subset ..)
        have rc:(R.erase v).card = d:= by rw [card_erase_of_mem vR]; omega
        have col {p q:Point} (pv:p ≠ v) (hp:through u p) (hq:Aligned v p q) :
            through u q :=
          through_of_shared (join_proper pv.symm) pv.symm (join_left v p) (join_right v p)
            vu hp (join_through.mpr (by unfold Aligned at *; linarith))
        obtain ⟨G,a,b,z⟩:= pairing_separator v d (T ∪ R.erase v)
          (fun e => (mem_union.mp e).elim vT (notMem_erase v R))
          (by rw [card_union_of_disjoint dis']; omega) (by
            intro p hp
            rcases mem_union.mp hp with pT | pR
            · refine (card_le_card (fun q hq => ?_)).trans Tc.le
              obtain ⟨m,a⟩:= mem_filter.mp hq
              rcases mem_union.mp m with qT | qR
              · exact qT
              · exact ((mQ.mp (TQ pT)).2 (col (ne_of_mem_erase qR)
                  (mem_filter.mp (RP (mem_of_mem_erase qR))).2 a.symm)).elim
            · refine (card_le_card (fun q hq => ?_)).trans rc.le
              obtain ⟨m,a⟩:= mem_filter.mp hq
              rcases mem_union.mp m with qT | qR
              · exact ((mQ.mp (TQ qT)).2 (col (ne_of_mem_erase pR)
                  (mem_filter.mp (RP (mem_of_mem_erase pR))).2 a)).elim
              · exact qR)
        refine ⟨G,a,b,fun y hy ne => z y ?_⟩
        rcases mem_union.mp hy with yT | yR
        · exact mem_union_left _ yT
        · exact mem_union_right _ (mem_erase.mpr ⟨ne,yR⟩))
    rw [card_union_of_disjoint dis] at this
    omega
  · have wQ:w∈Q:= mQ.mpr ⟨hw,nw⟩
    obtain ⟨G,a,b,z,z'⟩:= off (Q.erase w) w nw (notMem_erase _ _)
      (by rw [card_erase_of_mem wQ]; have:= card_pos.mpr ⟨w,wQ⟩; omega)
    refine dep w hw ⟨G,a,b,fun y hy ne => ?_⟩
    by_cases t:through u y
    · exact z' y t
    · exact z y (mem_erase.mpr ⟨ne,mQ.mpr ⟨hy,t⟩⟩)
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
abbrev tri (d:ℕ):ℕ:= (d+2)*(d+1)/2
def MaxUnion (A:Finset Point) (W:Finset (Finset Point)):Prop :=
  (∀ t∈W,IsLine A t)∧(W.biUnion id).card + tri (7-W.card) = 36
theorem rest_separates {A:Finset Point} {x:Point} (hx:x∈A) {F W:Finset (Finset Point)}
    (cov:IsCover A x F) (sub:W ⊆ F) {u:Finset Point → Equation}
    (line:∀ t,IsLine A t → t = lineSet A (u t)) :
    Separates (7-W.card) (A \ W.biUnion id) x (∏ t∈F \ W,form (u t)):= by
  refine ⟨?_,?_,?_⟩
  · refine (totalDegree_finsetProd _ _).trans ?_
    have b:= sum_le_sum (s:= F \ W) (fun t _ => form_degree (u t))
    simpa [card_sdiff_of_subset sub,cov.1] using b
  · rw [map_prod]
    refine prod_ne_zero_iff.mpr fun t ht e => ?_
    have k:= (mem_sdiff.mp ht).1
    have b:x∈F.biUnion id:= mem_biUnion.mpr ⟨t,k,by
      change x∈t
      rw [line t (cov.2.1 t k)]
      exact mem_filter.mpr ⟨hx,(form_through _ _).mp e⟩⟩
    rw [cov.2.2] at b
    exact notMem_erase _ _ b
  · intro y hy ne
    obtain ⟨ya,out⟩:= mem_sdiff.mp hy
    have a:y∈F.biUnion id:= by rw [cov.2.2]; exact mem_erase.mpr ⟨ne,ya⟩
    obtain ⟨t,ht,yt⟩:= mem_biUnion.mp a
    change y∈t at yt
    rw [map_prod]
    refine prod_eq_zero (mem_sdiff.mpr ⟨ht,fun w => out (mem_biUnion.mpr ⟨t,w,yt⟩)⟩)
      ((form_through _ _).mpr ?_)
    rw [line t (cov.2.1 t ht)] at yt
    exact (mem_filter.mp yt).2
theorem uses_of_separator {A:Finset Point} (h:IsGC 7 A) {x:Point}
    {F W:Finset (Finset Point)} (cov:IsCover A x F) (size:W.card ≤ 7)
    (lines:∀ t∈W,IsLine A t∧t.Nonempty) (hx:x∈A \ W.biUnion id)
    (sep:CanSep (7-W.card) (A \ W.biUnion id) x):W ⊆ F:= by
  obtain ⟨xa,avoid⟩:= mem_sdiff.mp hx
  have ea:∀ t,IsLine A t → ∃ u,proper u∧t = lineSet A u:= fun _ ht => ht
  choose! u hu using ea
  have lt (t) (ht:t∈W):= (hu t (lines t ht).1).2
  let e:= (Finset.equivFinOfCardEq cov.1).symm
  let L:Fin 7 → Equation:= fun i => u (e i).val
  have ls (i:Fin 7):(e i).val = lineSet A (L i):= (hu _ (cov.2.1 _ (e i).property)).2
  have av (t) (ht:t∈W):¬ through (u t) x:= fun m =>
    avoid (mem_biUnion.mpr ⟨t,ht,by rw [lt t ht]; exact mem_filter.mpr ⟨xa,m⟩⟩)
  have al (i:Fin 7):¬ through (L i) x:= by
    intro m
    have bad:x∈F.biUnion id:= mem_biUnion.mpr ⟨_,(e i).property,by
      rw [ls i]; exact mem_filter.mpr ⟨xa,m⟩⟩
    rw [cov.2.2] at bad
    exact notMem_erase _ _ bad
  obtain ⟨T,td,tn,tz⟩:= sep
  let B:= ∏ t∈W,form (u t)
  have bn:valAt x B ≠ 0:= by
    rw [map_prod]
    exact prod_ne_zero_iff.mpr fun t ht he => av t ht ((form_through _ _).mp he)
  have bd:(B*T).totalDegree ≤ 7:= by
    have b:B.totalDegree ≤ W.card:= by
      refine (totalDegree_finsetProd _ _).trans ?_
      simpa using (sum_le_sum (s:= W) (fun t _ => form_degree (u t)))
    exact (totalDegree_mul ..).trans ((Nat.add_le_add b td).trans (by omega))
  have bz:∀ y∈A,y ≠ x → valAt y (B*T) = 0:= by
    intro y hy ne
    rw [map_mul]
    by_cases hit:y∈W.biUnion id
    · obtain ⟨t,ht,yt⟩:= mem_biUnion.mp hit
      change y∈t at yt
      rw [lt t ht] at yt
      rw [map_prod]
      exact mul_eq_zero_of_left (prod_eq_zero ht ((form_through _ _).mpr (mem_filter.mp yt).2)) _
    exact mul_eq_zero_of_right _ (tz _ (mem_sdiff.mpr ⟨hy,hit⟩) ne)
  have pd:(∏ i,form (L i)).totalDegree ≤ 7:= by
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using (sum_le_sum (s:= (univ:Finset (Fin 7))) (fun i _ => form_degree (L i)))
  have pz:∀ y∈A,y ≠ x → valAt y (∏ i,form (L i)) = 0:= by
    intro y hy ne
    have hit:y∈F.biUnion id:= by rw [cov.2.2]; exact mem_erase.mpr ⟨ne,hy⟩
    obtain ⟨t,ht,yt⟩:= mem_biUnion.mp hit
    obtain ⟨i,hi⟩:= e.surjective ⟨t,ht⟩
    have m:y∈(e i).val:= by rw [hi]; exact yt
    rw [ls i] at m
    rw [map_prod]
    exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr (mem_filter.mp m).2)
  have dv:= gc_separator_multiple h pd bd (fun e => mul_ne_zero bn tn
    (by rw [← map_mul,e,map_zero])) pz bz
  intro t ht
  have di:form (u t) ∣ B:= dvd_prod_of_mem (fun j => form (u j)) ht
  have nt:(lineSet A (u t)).Nonempty:= by rw [← lt t ht]; exact (lines t ht).2
  obtain ⟨i,eq⟩:= trace_factor nt (av t ht) al ((dvd_mul_of_dvd_left di T).trans dv)
  rw [lt t ht,← eq,← ls i]
  exact (e i).property
theorem union_lines_capacity {A:Finset Point} (h:IsGC 7 A) {W:Finset (Finset Point)}
    (size:W.card ≤ 7) (lines:∀ t∈W,IsLine A t) :
    (W.biUnion id).card + tri (7-W.card) ≤ 36:= by
  have ea:∀ t,IsLine A t → ∃ u,proper u∧t = lineSet A u:= fun _ ht => ht
  choose! u hu using ea
  have e:W.biUnion id = W.biUnion (fun t => lineSet A (u t)) :=
    biUnion_congr rfl fun t ht => (hu t (lines t ht)).2
  rw [e]
  exact union_capacity h W u (fun t ht => (hu t (lines t ht)).1) size
theorem canSep_of_rest {Y Z:Finset Point} {d:ℕ} {y:Point} (hy:y∈Z)
    (rest:∀ z∈Z,z ∉ Y → CanSep d Z z) (sep:CanSep d Y y):CanSep d Z y:= by
  by_contra no
  obtain ⟨G,dg,gy,gz⟩:= sep
  obtain ⟨z,hz,ne,nz,gn⟩:= second_nonuser hy no dg gy
  by_cases m:z∈Y
  · exact gn (gz z m ne)
  · exact nz (rest z hz m)
theorem fixed_dichotomy {A:Finset Point} (h:IsGC 7 A) {S:Point → Finset (Finset Point)}
    (cov:∀ y∈A,IsCover A y (S y)) {W:Finset (Finset Point)} {d:ℕ} (pos:1 ≤ d)
    (size:W.card + d = 7) (non:(A.filter fun x => W ⊆ S x).Nonempty)
    (big:tri d < (A.filter fun x => W ⊆ S x).card + 2*d + 1) :
    (MaxUnion A W∧(A.filter fun x => W ⊆ S x).card = tri d) ∨
    ∃ N,N ∉ W∧MaxUnion A (insert N W)∧(A.filter fun x => W ⊆ S x).card + (d+1) = tri d:= by
  let U:= A.filter fun x => W ⊆ S x
  let Z:= W.biUnion id
  let D:= A \ (Z ∪ U)
  obtain ⟨x₀,hx₀⟩:= non
  have ua {x} (hx:x∈U):x∈A:= (mem_filter.mp hx).1
  have common (x) (hx:x∈U):W ⊆ S x:= (mem_filter.mp hx).2
  have lines (t) (ht:t∈W):IsLine A t:= (cov x₀ (ua hx₀)).2.1 t (common x₀ hx₀ ht)
  have nonempty (t) (ht:t∈W):IsLine A t∧t.Nonempty:= ⟨lines t ht,card_pos.mp (by
    have:= IsCover.line_lower h (ua hx₀) (cov x₀ (ua hx₀)) (common x₀ hx₀ ht); omega)⟩
  have ZA:Z ⊆ A:= by
    intro y hy
    obtain ⟨t,ht,yt⟩:= mem_biUnion.mp hy
    exact (lines t ht).sub yt
  have away {x} (hx:x∈U):x ∉ Z:= by
    intro m
    obtain ⟨t,ht,xt⟩:= mem_biUnion.mp m
    have a:x∈(S x).biUnion id:= mem_biUnion.mpr ⟨t,common x hx ht,xt⟩
    rw [(cov x (ua hx)).2.2] at a
    exact notMem_erase _ _ a
  have ed:7 - W.card = d:= by omega
  have ea:∀ t,IsLine A t → ∃ u,proper u∧t = lineSet A u:= fun _ ht => ht
  choose! u hu using ea
  have us (x) (hx:x∈U):CanSep d (A \ Z) x :=
    ⟨_,ed ▸ rest_separates (ua hx) (cov x (ua hx)) (common x hx) (fun t ht => (hu t ht).2)⟩
  have DY:D ⊆ A \ Z:= fun y hy => mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,
    fun z => (mem_sdiff.mp hy).2 (mem_union_left _ z)⟩
  have UY:U ⊆ A \ Z:= fun y hy => mem_sdiff.mpr ⟨ua hy,away hy⟩
  have dep:∀ y∈D,¬ CanSep d D y:= by
    intro y hy sep
    have rest (z) (hz:z∈A \ Z) (nd:z ∉ D):CanSep d (A \ Z) z:= by
      refine us z ?_
      by_contra nu
      exact nd (mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,fun e =>
        (mem_union.mp e).elim (mem_sdiff.mp hz).2 nu⟩)
    have s:= canSep_of_rest (DY hy) rest sep
    have ya:= (mem_sdiff.mp hy).1
    have use:= uses_of_separator h (cov y ya) (by omega) nonempty (DY hy) (by rw [ed]; exact s)
    exact (mem_sdiff.mp hy).2 (mem_union_right _ (mem_filter.mpr ⟨ya,use⟩))
  have indep (E) (ED:E ⊆ D) (sep:∀ y∈E,CanSep d E y):E.card + U.card ≤ tri d:= by
    have dis:Disjoint E U:= disjoint_left.mpr fun y a b =>
      (mem_sdiff.mp (ED a)).2 (mem_union_right _ b)
    rw [← card_union_of_disjoint dis]
    by_contra! c
    obtain ⟨y,hy,ny⟩:= exists_nonuser c
    have mono {z} (s:CanSep d (A \ Z) z):CanSep d (E ∪ U) z:= by
      obtain ⟨G,a,b,c⟩:= s
      exact ⟨G,a,b,fun y hy => c y (union_subset (ED.trans DY) UY hy)⟩
    rcases mem_union.mp hy with yE | yU
    · exact ny (canSep_of_rest hy (fun z hz nz =>
        mono (us z ((mem_union.mp hz).resolve_left nz))) (sep y yE))
    · exact ny (mono (us y yU))
  have count:Z.card + U.card + D.card = 36:= by
    have dis:Disjoint Z U:= disjoint_left.mpr fun y a b => away b a
    have a:= card_sdiff_add_card_inter A (Z ∪ U)
    rw [inter_eq_right.mpr (union_subset ZA (fun y hy => ua hy)),card_union_of_disjoint dis,h.1] at a
    change D.card + _ = 36 at a
    omega
  have up:U.card ≤ tri d:= by simpa using indep ∅ (empty_subset _) (by simp)
  have capW:= union_lines_capacity h (by omega:W.card ≤ 7) lines
  rw [ed] at capW
  change Z.card + tri d ≤ 36 at capW
  rcases D.eq_empty_or_nonempty with e | nonD
  · left
    rw [e,card_empty] at count
    exact ⟨⟨lines,by rw [ed]; change Z.card + _ = 36; omega⟩,by change U.card = _; omega⟩
  right
  obtain ⟨v,pv,on,long⟩:= collinear_of_dependent nonD dep (fun E ED sep => by
    have:= indep E ED sep
    change tri d < U.card + 2*d+1 at big
    omega)
  let N:= lineSet A v
  have DN:D ⊆ N:= fun y hy => mem_filter.mpr ⟨(mem_sdiff.mp hy).1,on y hy⟩
  have nW:N ∉ W:= by
    intro m
    obtain ⟨y,hy⟩:= nonD
    exact (mem_sdiff.mp (DY hy)).2 (mem_biUnion.mpr ⟨N,m,DN hy⟩)
  have linesN:∀ t∈insert N W,IsLine A t:= by
    intro t ht
    rcases mem_insert.mp ht with rfl | m
    · exact ⟨v,pv,rfl⟩
    · exact lines t m
  have szN:(insert N W).card = W.card + 1:= card_insert_of_notMem nW
  have capN:= union_lines_capacity h (by omega:(insert N W).card ≤ 7) linesN
  have cover:Z.card + D.card ≤ ((insert N W).biUnion id).card:= by
    rw [← card_union_of_disjoint (disjoint_left.mpr fun y a b => (mem_sdiff.mp (DY b)).2 a)]
    refine card_le_card fun y hy => ?_
    rcases mem_union.mp hy with a | b
    · obtain ⟨t,ht,yt⟩:= mem_biUnion.mp a
      exact mem_biUnion.mpr ⟨t,mem_insert_of_mem ht,yt⟩
    · exact mem_biUnion.mpr ⟨N,mem_insert_self ..,DN b⟩
  obtain ⟨E,ED,Ec⟩:= exists_subset_card_eq (show d+1 ≤ D.card by omega)
  have ind:= indep E ED (fun y hy => by
    obtain ⟨G,a,b,c⟩:= small_separator (d:= d) (notMem_erase y E)
      (by rw [card_erase_of_mem hy]; omega)
    exact ⟨G,a,b,fun z hz ne => c z (mem_erase.mpr ⟨ne,hz⟩)⟩)
  have e:tri (7-(insert N W).card) + (d+1) = tri d:= by
    rw [szN,show 7-(W.card+1) = d-1 by omega]
    obtain ⟨k,rfl⟩:∃ k,d = k+1:= ⟨d-1,by omega⟩
    have a:(k+1+2)*(k+1+1) = (k+2)*(k+1) + 2*(k+2):= by ring
    simp only [tri,Nat.add_sub_cancel]
    rw [a,Nat.add_mul_div_left _ _ (by decide)]
  refine ⟨N,nW,⟨linesN,?_⟩,?_⟩
  · change Z.card + U.card + D.card = 36 at count
    omega
  · change U.card + (d+1) = tri d
    omega
end
end OMA.S_g_gasca_maeztu_7
namespace BinaryGrowth
open Polynomial Module
variable {K:Type*} [Field K]
theorem seven_profile (V:ℕ → Space K) [∀ i,FiniteDimensional K (V i)]
    (bd:∀ i,∀ p∈V i,p.natDegree ≤ i) (up:∀ i,Up (V i) ≤ V (i+1))
    (top:finrank K (V 7) = 7) (many:10 ≤ ∑ i∈Finset.range 7,finrank K (V i))
    (six:∃ p∈V 6,p.natDegree = 6) :
    (∃ g:K[X],1 ≤ g.natDegree∧∀ p∈V 6,g ∣ p) ∨
    ((∑ i∈Finset.range 7,finrank K (V i)) = 11∧(∑ i∈Finset.range 4,finrank K (V i)) = 1 ∧
      (∑ i∈Finset.range 5,finrank K (V i)) = 3∧(∑ i∈Finset.range 6,finrank K (V i)) = 6) ∨
    ((∑ i∈Finset.range 7,finrank K (V i)) = 10∧(∑ i∈Finset.range 4,finrank K (V i)) = 0 ∧
      (∑ i∈Finset.range 5,finrank K (V i)) = 2∧(∑ i∈Finset.range 6,finrank K (V i)) = 5):= by
  have step (i:ℕ) (h:0 < finrank K (V i)) :
      finrank K (V i) + 1 ≤ finrank K (V (i+1)) :=
    (growth (V i) h (bd i)).trans (Submodule.finrank_mono (up i))
  simp only [Finset.sum_range_succ,Finset.sum_range_zero] at many ⊢
  obtain ⟨p,hp,hp6⟩:= six
  have h0:= step 0
  have h1:= step 1
  have h2:= step 2
  have h3:= step 3
  have h4:= step 4
  have h5:= step 5
  have h6:= step 6
  simp only [Nat.reduceAdd] at h0 h1 h2 h3 h4 h5 h6
  have pos:0 < finrank K (V 6):= by by_contra! hn; omega
  have last:= h6 pos
  by_cases hi:finrank K (V 6) = 6
  · have small:finrank K (Up (V 6)) ≤ finrank K (V 7):= Submodule.finrank_mono (up 6)
    obtain ⟨g,_,hg⟩:= equality (V 6) pos (bd 6) (by omega)
    exact Or.inl ⟨g,by have:= (hg p hp).2; omega,fun q hq => (hg q hq).1⟩
  by_cases five:0 < finrank K (V 5)∧finrank K (V 6) ≤ finrank K (V 5) + 1
  · have small:finrank K (Up (V 5)) ≤ finrank K (V 6):= Submodule.finrank_mono (up 5)
    have eq:Up (V 5) = V 6:= Submodule.eq_of_le_of_finrank_eq (up 5) (by
      have:= growth (V 5) five.1 (bd 5); omega)
    obtain ⟨g,_,hg⟩:= equality (V 5) five.1 (bd 5) (by omega)
    have aux (q:K[X]) (hq:q∈V 6):g ∣ q∧q.natDegree ≤ g.natDegree + finrank K (V 5):= by
      rw [←eq] at hq
      obtain ⟨a,ha,b,⟨c,hc,rfl⟩,rfl⟩:= Submodule.mem_sup.mp hq
      change g ∣ a + X*c∧(a + X*c).natDegree ≤ _
      refine ⟨dvd_add (hg a ha).1 (dvd_mul_of_dvd_right (hg c hc).1 _),?_⟩
      have d1:= (hg a ha).2
      have d2:= (hg c hc).2
      have:= natDegree_add_le a (X*c)
      have hm:= natDegree_mul_le (p:= (X:K[X])) (q:= c)
      rw [natDegree_X] at hm
      omega
    exact Or.inl ⟨g,by have:= (aux p hp).2; omega,fun q hq => (aux q hq).1⟩
  right
  omega
end BinaryGrowth
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial Module
open scoped Classical
theorem users_growth {A:Finset Point} (h:IsGC 7 A)
    (S:Point → Finset (Finset Point)) (cov:∀ y∈A,IsCover A y (S y))
    {l:Finset Point} (hl:IsLine A l) (non:(users A S l).Nonempty) :
    let R:= A \ (l ∪ users A S l)
    ∃ m b:ℝ,(∀ i,∀ p∈V m b R i,p.natDegree ≤ i) ∧
      (∀ i,BinaryGrowth.Up (V m b R i) ≤ V m b R (i+1))∧finrank ℝ (V m b R 7) = l.card ∧
      (∀ d,∑ i∈range (d+1),finrank ℝ (V m b R i) = finrank ℝ (I R d)) ∧
      finrank ℝ (I R 6) = (users A S l).card∧(∃ p∈V m b R 6,p.natDegree = 6) ∧
      ∀ g:ℝ[X],(∀ p∈V m b R 6,g ∣ p) → ∃ W:Finset (Finset Point),
        g.natDegree + 1 ≤ W.card∧l∈W∧∀ x∈users A S l,W ⊆ S x:= by
  let U:= users A S l
  obtain ⟨x,hx⟩:= non
  have base (y) (hy:y∈U):y∈A:= (mem_filter.mp hy).1
  have xl (y) (hy:y∈U):l∈S y:= (mem_filter.mp hy).2
  have ea:∀ t,IsLine A t → ∃ u,proper u∧t = lineSet A u:= fun _ ht => ht
  choose! u hu using ea
  have line (t) (ht:IsLine A t):= (hu t ht).2
  have all (t) (ht:t∈U.biUnion S):IsLine A t:= by
    obtain ⟨y,hy,ht⟩:= mem_biUnion.mp ht
    exact (cov _ (base y hy)).2.1 t ht
  obtain ⟨m,b,avoid,deg,sep⟩:= transverse_forms (A:= A) (U.biUnion S) u
    (fun t ht => (hu t (all t ht)).1) (fun t ht => line t (all t ht))
  let R:= A \ (l ∪ U)
  let f:= fun t => restrictLine m b (form (u t))
  have px (y) (hy:y∈U):(∏ t∈(S y).erase l,f t)∈V m b R 6:= user_product cov m b line hy
  have av:∀ p∈R,p.2 ≠ m*p.1+b:= fun p hp => avoid p (mem_sdiff.mp hp).1
  obtain ⟨bd,up,step,_⟩:= all_slices m b R av
  have ranks:finrank ℝ (I R 6) = U.card∧finrank ℝ (I R 7) = l.card + U.card :=
    user_ranks_general h cov hl
  have top:finrank ℝ (V m b R 7) = l.card:= by
    have s:finrank ℝ (V m b R 7) + finrank ℝ (I R 6) = finrank ℝ (I R 7):= step 6
    rw [ranks.1,ranks.2] at s
    exact Nat.add_right_cancel s
  have df (t) (ht:t∈(S x).erase l):(f t).natDegree = 1 :=
    deg t (mem_biUnion.mpr ⟨x,hx,(mem_erase.mp ht).2⟩)
  have six:(∏ t∈(S x).erase l,f t).natDegree = 6:= by
    have nz (t) (ht:t∈(S x).erase l):f t ≠ 0 :=
      ne_zero_of_natDegree_gt (show 0 < (f t).natDegree by rw [df t ht]; decide)
    rw [Polynomial.natDegree_prod _ _ nz,sum_congr rfl df,sum_const,smul_eq_mul,
      mul_one,card_erase_of_mem (xl x hx),(cov x (base x hx)).1]
  refine ⟨m,b,bd,up,top,fun d => slice_sum m b R d av,ranks.1,⟨_,px x hx,six⟩,fun g dvd => ?_⟩
  obtain ⟨W,lW,lo,co⟩:= all_users_common (U:= U) ⟨x,hx⟩ S xl f deg sep (g:= g)
    (fun y hy => dvd _ (px y hy))
  exact ⟨W,lo,lW,co⟩
theorem MaxUnion.off_users {A:Finset Point} (h:IsGC 7 A) {S:Point → Finset (Finset Point)}
    (cov:∀ y∈A,IsCover A y (S y)) {W:Finset (Finset Point)} (m:MaxUnion A W)
    (size:W.card ≤ 7):(A \ W.biUnion id).card = tri (7-W.card) ∧
      ∀ x∈A \ W.biUnion id,W ⊆ S x:= by
  have sub:W.biUnion id ⊆ A:= by
    intro y hy
    obtain ⟨t,ht,yt⟩:= mem_biUnion.mp hy
    exact (m.1 t ht).sub yt
  have c:(A \ W.biUnion id).card = tri (7-W.card):= by
    have:= m.2
    rw [card_sdiff_of_subset sub,h.1]
    omega
  refine ⟨c,maximal_users_general h cov (by omega) (fun t ht => ⟨m.1 t ht,?_⟩) c⟩
  rw [nonempty_iff_ne_empty]
  rintro rfl
  have e:W.biUnion id = (W.erase ∅).biUnion id:= by
    ext y; simp only [mem_biUnion,id_eq,mem_erase]
    exact ⟨fun ⟨t,a,b⟩ => ⟨t,⟨ne_empty_of_mem b,a⟩,b⟩,fun ⟨t,a,b⟩ => ⟨t,a.2,b⟩⟩
  have cap:= union_lines_capacity h (W:= W.erase ∅) ((card_erase_le).trans (by omega))
    (fun t ht => m.1 t (mem_of_mem_erase ht))
  have p:= card_pos.mpr ⟨_,ht⟩
  have q:= m.2
  rw [← e,card_erase_of_mem ht] at cap
  have:tri (7-W.card) < tri (7-(W.card-1)):= by
    generalize W.card = k at *
    interval_cases k <;> decide
  omega
theorem fixed_union {A:Finset Point} (h:IsGC 7 A) {S:Point → Finset (Finset Point)}
    (cov:∀ y∈A,IsCover A y (S y)) {W:Finset (Finset Point)} (size:W.card ≤ 6)
    (non:(A.filter fun x => W ⊆ S x).Nonempty)
    (big:tri (7-W.card) < (A.filter fun x => W ⊆ S x).card + 2*(7-W.card) + 1) :
    ∃ E,W ⊆ E∧E.card ≤ W.card + 1∧MaxUnion A E ∧
      (A.filter fun x => W ⊆ S x) = A \ E.biUnion id ∧
      (A.filter fun x => W ⊆ S x).card = tri (7-E.card):= by
  have finish {E:Finset (Finset Point)} (WE:W ⊆ E) (m:MaxUnion A E) (k:E.card ≤ 7)
      (u:(A.filter fun x => W ⊆ S x).card = tri (7-E.card)) :
      (A.filter fun x => W ⊆ S x) = A \ E.biUnion id:= by
    obtain ⟨c,use⟩:= m.off_users h cov k
    exact (eq_of_subset_of_card_le (fun x hx => mem_filter.mpr
      ⟨(mem_sdiff.mp hx).1,WE.trans (use x hx)⟩) (by rw [c]; exact u.le)).symm
  rcases fixed_dichotomy h cov (d:= 7-W.card) (by omega) (by omega) non big with
    ⟨m,u⟩ | ⟨N,nW,m,u⟩
  · exact ⟨W,Subset.rfl,by omega,m,finish Subset.rfl m (by omega) u,u⟩
  · have cN:= card_insert_of_notMem nW
    have e:(A.filter fun x => W ⊆ S x).card = tri (7-(insert N W).card):= by
      rw [cN]
      generalize W.card = k at *
      interval_cases k <;> simp only [tri] at u ⊢ <;> omega
    exact ⟨insert N W,subset_insert ..,by omega,m,finish (subset_insert ..) m (by omega) e,e⟩
theorem excess_union {A:Finset Point} (h:IsGC 7 A) {S:Point → Finset (Finset Point)}
    (cov:∀ y∈A,IsCover A y (S y)) {l:Finset Point} (low:3 ≤ l.card) (high:l.card ≤ 7)
    {W:Finset (Finset Point)} (lW:l∈W) (size:9 ≤ W.card + l.card)
    (common:∀ x∈users A S l,W ⊆ S x) (two:2 ≤ (users A S l).card)
    (big:tri (l.card-2) < (users A S l).card + 2*(l.card-2) + 1) :
    ∃ W,l∈W∧MaxUnion A W∧(W.card + l.card = 9 ∨ W.card + l.card = 10∧4 ≤ l.card) ∧
      users A S l = A \ W.biUnion id∧(users A S l).card = tri (7-W.card):= by
  obtain ⟨W',lW',W'W,sz⟩:= exists_subsuperset_card_eq (s:= {l}) (t:= W) (n:= 9-l.card)
    (singleton_subset_iff.mpr lW) (by simp; omega) (by omega)
  have lm:l∈W':= singleton_subset_iff.mp lW'
  have eq:users A S l = A.filter fun x => W' ⊆ S x:= by
    ext x
    exact ⟨fun hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,W'W.trans (common x hx)⟩,
      fun hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2 lm⟩⟩
  rw [eq] at two big ⊢
  obtain ⟨E,WE,c,m,off,u⟩:= fixed_union h cov (W:= W') (by omega) (card_pos.mp (by omega))
    (by rw [sz,show 7-(9-l.card) = l.card-2 by omega]; exact big)
  refine ⟨E,WE lm,m,?_,off,u⟩
  have:= card_le_card WE
  by_cases s:E.card + l.card = 9
  · exact Or.inl s
  refine Or.inr ⟨by omega,?_⟩
  by_contra! three
  have:7-E.card = 0:= by omega
  rw [u,this] at two
  exact absurd two (by decide)
theorem short_caps {A:Finset Point} (h:IsGC 7 A) {S:Point → Finset (Finset Point)}
    (cov:∀ y∈A,IsCover A y (S y)) {l:Finset Point} (hl:IsLine A l)
    (low:3 ≤ l.card) (ex:BinaryGrowth.Excess l.card (users A S l).card) :
    ∃ W,l∈W∧MaxUnion A W∧(W.card + l.card = 9 ∨ W.card + l.card = 10∧4 ≤ l.card) ∧
      users A S l = A \ W.biUnion id∧(users A S l).card = tri (7-W.card):= by
  obtain ⟨W,sz,lW,co⟩:= strong_users h S cov hl ex
  unfold BinaryGrowth.Excess at ex
  refine excess_union h cov low (by omega) lW sz co (by omega) ?_
  generalize l.card = k at *
  have:k ≤ 6:= by omega
  interval_cases k <;> simp only [tri] <;> omega
theorem seven_caps {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point → Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    {l:Finset Point} (hl:IsLine A l) (sz:l.card = 7) (many:10 ≤ (users A S l).card) :
    let R:= A \ (l ∪ users A S l)
    (∃ W,l∈W∧W.card = 3∧MaxUnion A W∧users A S l = A \ W.biUnion id ∧
      (users A S l).card = 15) ∨
    ((users A S l).card = 11∧finrank ℝ (I R 3) = 1∧finrank ℝ (I R 4) = 3 ∧
      finrank ℝ (I R 5) = 6) ∨
    ((users A S l).card = 10∧(finrank ℝ (I R 3) = 0∧finrank ℝ (I R 4) = 2 ∧
      finrank ℝ (I R 5) = 5 ∨ ∃ N ≠ l,∀ x∈users A S l,N∈S x)):= by
  intro R
  have non:(users A S l).Nonempty:= card_pos.mp (by omega)
  obtain ⟨m,b,bd,up,top,sum,six,poly,fac⟩:= users_growth h S cov hl non
  have s6:= sum 6
  rcases BinaryGrowth.seven_profile _ bd up (top.trans sz) (by rw [s6,six]; exact many) poly with
    ⟨g,dg,dv⟩ | p | p
  · obtain ⟨W,c,lW,co⟩:= fac g dv
    by_cases ten:(users A S l).card = 10
    · right; right
      obtain ⟨N,hN,ne⟩:= exists_mem_ne (show 1 < W.card by omega) l
      exact ⟨ten,Or.inr ⟨N,ne,fun x hx => co x hx hN⟩⟩
    left
    obtain ⟨E,lE,mE,cE,eq,u⟩:= excess_union h cov (by omega) (by omega) lW (by omega) co
      (by omega) (by rw [sz]; simp [tri]; omega)
    have c3:E.card = 3:= by
      rcases cE with e | e
      · exfalso
        have k:E.card = 2:= by omega
        have a:= mE.2
        have b:= (card_biUnion_le (s:= E) (t:= id)).trans
          (sum_le_sum fun t ht => (mE.1 t ht).le cap)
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
    (dF:F.totalDegree ≤ d) {R:Finset Point} (size:d < R.card) (on:∀ p∈R,through u p)
    (zero:∀ p∈R,valAt p F = 0):form u ∣ F:= by
  obtain ⟨R',sub,size'⟩:= exists_subset_card_eq (show d+1 ≤ R.card from size)
  replace on:∀ p∈R',through u p:= fun p hp => on p (sub hp)
  replace zero:∀ p∈R',valAt p F = 0:= fun p hp => zero p (sub hp)
  clear sub size
  cases d with
  | zero =>
    have e:= (totalDegree_eq_zero_iff_eq_C (p:= F)).mp (by omega)
    obtain ⟨p,hp⟩:= card_pos.mp (show 0 < R'.card by omega)
    have z:= zero p hp
    rw [e] at z ⊢
    have:coeff 0 F = 0:= by simpa [valAt] using z
    rw [this,map_zero]
    exact dvd_zero _
  | succ d =>
  have sep (x) (hx:x∈R'):CanSep (d+1) R' x:= by
    choose! l dl zl nl using fun q (hq:q ≠ x) => line_separates_two hq
    refine ⟨∏ q∈R'.erase x,l q,(totalDegree_finsetProd _ _).trans ?_,?_,?_⟩
    · have a:= sum_le_sum (s:= R'.erase x) (fun q hq => dl q (mem_erase.mp hq).1)
      rw [sum_const,card_erase_of_mem hx,size'] at a
      simpa using a
    · rw [map_prod]
      exact prod_ne_zero_iff.mpr fun q hq => nl q (mem_erase.mp hq).1
    intro y hy ne
    rw [map_prod]
    exact prod_eq_zero (mem_erase.mpr ⟨ne,hy⟩) (zl y ne)
  have sur:Function.Surjective (samples R' (d+1)):= fun g => interpolate_users g fun x _ => sep x x.2
  have rk:= LinearMap.finrank_range_add_finrank_ker (samples R' (d+1))
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fintype_fun_eq_card,Fintype.card_coe,size',
    dim_space] at rk
  let g:DSpace d →ₗ[ℝ] ↥(LinearMap.ker (samples R' (d+1))) :=
    LinearMap.codRestrict _ ((mulBy (form u) d).codRestrict (DSpace (d+1)) fun v =>
      (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul _ _).trans
        ((Nat.add_le_add (form_degree u) (deg_mem v)).trans (by omega)))) (fun v => mem_I.mpr fun p hp => by
        change valAt p (form u * v.val) = 0
        rw [map_mul,(form_through _ _).mpr (on p hp),zero_mul])
  have inj:Function.Injective g:= fun a b e => mulBy_inj (form_ne_zero hu) d
    (congrArg (fun w:↥(LinearMap.ker (samples R' (d+1))) => w.val.val) e)
  have dim:finrank ℝ (DSpace d) = finrank ℝ ↥(LinearMap.ker (samples R' (d+1))):= by
    rw [dim_space]
    have e:(d+1+2)*(d+1+1) = (d+2)*(d+1) + 2*(d+2):= by ring
    rw [e,Nat.add_mul_div_left _ _ (by decide)] at rk
    omega
  let z:↥(LinearMap.ker (samples R' (d+1))) :=
    ⟨⟨F,(mem_restrictTotalDegree _ _ _).mpr dF⟩,mem_I.mpr zero⟩
  obtain ⟨v,hv⟩:= (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj z
  exact ⟨v.val,(congrArg (fun w:↥(LinearMap.ker (samples R' (d+1))) => w.val.val) hv).symm⟩
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
theorem common_rest {A:Finset Point} (h:IsGC 7 A) {S:Point → Finset (Finset Point)}
    (cov:∀ y∈A,IsCover A y (S y)) {W:Finset (Finset Point)} {d:ℕ}
    (size:W.card + d = 7) (non:(A.filter fun x => W ⊆ S x).Nonempty) :
    let U:= A.filter fun x => W ⊆ S x
    let D:= A \ (W.biUnion id ∪ U)
    (∀ t∈W,IsLine A t)∧(∀ y∈D,¬ CanSep d D y) ∧
    (∀ E ⊆ D,(∀ y∈E,CanSep d E y) → E.card + U.card ≤ tri d) ∧
    (W.biUnion id).card + U.card + D.card = 36:= by
  intro U D
  let Z:= W.biUnion id
  obtain ⟨x₀,hx₀⟩:= non
  have ua {x} (hx:x∈U):x∈A:= (mem_filter.mp hx).1
  have common (x) (hx:x∈U):W ⊆ S x:= (mem_filter.mp hx).2
  have lines (t) (ht:t∈W):IsLine A t:= (cov x₀ (ua hx₀)).2.1 t (common x₀ hx₀ ht)
  have nonempty (t) (ht:t∈W):IsLine A t∧t.Nonempty:= ⟨lines t ht,card_pos.mp (by
    have:= IsCover.line_lower h (ua hx₀) (cov x₀ (ua hx₀)) (common x₀ hx₀ ht); omega)⟩
  have ZA:Z ⊆ A:= by
    intro y hy
    obtain ⟨t,ht,yt⟩:= mem_biUnion.mp hy
    exact (lines t ht).sub yt
  have away {x} (hx:x∈U):x ∉ Z:= by
    intro m
    obtain ⟨t,ht,xt⟩:= mem_biUnion.mp m
    have a:x∈(S x).biUnion id:= mem_biUnion.mpr ⟨t,common x hx ht,xt⟩
    rw [(cov x (ua hx)).2.2] at a
    exact notMem_erase _ _ a
  have ed:7 - W.card = d:= by omega
  have ea:∀ t,IsLine A t → ∃ u,proper u∧t = lineSet A u:= fun _ ht => ht
  choose! u hu using ea
  have us (x) (hx:x∈U):CanSep d (A \ Z) x :=
    ⟨_,ed ▸ rest_separates (ua hx) (cov x (ua hx)) (common x hx) (fun t ht => (hu t ht).2)⟩
  have DY:D ⊆ A \ Z:= fun y hy => mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,
    fun z => (mem_sdiff.mp hy).2 (mem_union_left _ z)⟩
  have UY:U ⊆ A \ Z:= fun y hy => mem_sdiff.mpr ⟨ua hy,away hy⟩
  refine ⟨lines,fun y hy sep => ?_,fun E ED sep => ?_,?_⟩
  · have rest (z) (hz:z∈A \ Z) (nd:z ∉ D):CanSep d (A \ Z) z:= by
      refine us z ?_
      by_contra nu
      exact nd (mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,fun e =>
        (mem_union.mp e).elim (mem_sdiff.mp hz).2 nu⟩)
    have s:= canSep_of_rest (DY hy) rest sep
    have ya:= (mem_sdiff.mp hy).1
    have use:= uses_of_separator h (cov y ya) (by omega) nonempty (DY hy) (by rw [ed]; exact s)
    exact (mem_sdiff.mp hy).2 (mem_union_right _ (mem_filter.mpr ⟨ya,use⟩))
  · have dis:Disjoint E U:= disjoint_left.mpr fun y a b =>
      (mem_sdiff.mp (ED a)).2 (mem_union_right _ b)
    rw [← card_union_of_disjoint dis]
    by_contra! c
    obtain ⟨y,hy,ny⟩:= exists_nonuser c
    have mono {z} (s:CanSep d (A \ Z) z):CanSep d (E ∪ U) z:= by
      obtain ⟨G,a,b,c⟩:= s
      exact ⟨G,a,b,fun y hy => c y (union_subset (ED.trans DY) UY hy)⟩
    rcases mem_union.mp hy with yE | yU
    · exact ny (canSep_of_rest hy (fun z hz nz =>
        mono (us z ((mem_union.mp hz).resolve_left nz))) (sep y yE))
    · exact ny (mono (us y yU))
  · have dis:Disjoint Z U:= disjoint_left.mpr fun y a b => away b a
    have a:= card_sdiff_add_card_inter A (Z ∪ U)
    rw [inter_eq_right.mpr (union_subset ZA (fun y hy => ua hy)),card_union_of_disjoint dis,h.1] at a
    change D.card + _ = 36 at a
    change Z.card + U.card + D.card = 36
    omega
theorem peel_dep {D:Finset Point} {d:ℕ} (dep:∀ y∈D,¬ CanSep (d+1) D y) (v:Equation) :
    ∀ y∈D.filter (fun p => ¬ through v p),¬ CanSep d (D.filter fun p => ¬ through v p) y:= by
  rintro y hy ⟨G,dg,yg,zg⟩
  obtain ⟨yD,yv⟩:= mem_filter.mp hy
  refine dep y yD ⟨form v * G,(totalDegree_mul ..).trans (by have:= form_degree v; omega),?_,?_⟩
  · rw [map_mul]; exact mul_ne_zero (fun e => yv ((form_through ..).mp e)) yg
  · intro z hz ne
    rw [map_mul]
    by_cases t:through v z
    · rw [(form_through ..).mpr t,zero_mul]
    · rw [zg z (mem_filter.mpr ⟨hz,t⟩) ne,mul_zero]
theorem peel_sep {E T:Finset Point} {d:ℕ} {v:Equation} (off:∀ y∈E,¬ through v y)
    (on:∀ y∈T,through v y) (sep:∀ y∈E,CanSep d E y) (few:T.card ≤ d+2) :
    ∀ y∈E ∪ T,CanSep (d+1) (E ∪ T) y:= by
  have a (y) (hy:y∈E):CanSep (d+1) (E ∪ T) y:= by
    obtain ⟨G,dg,yg,zg⟩:= sep y hy
    refine ⟨form v * G,(totalDegree_mul ..).trans (by have:= form_degree v; omega),?_,?_⟩
    · rw [map_mul]; exact mul_ne_zero (fun e => off y hy ((form_through ..).mp e)) yg
    · intro z hz ne
      rw [map_mul]
      rcases mem_union.mp hz with t | t
      · rw [zg z t ne,mul_zero]
      · rw [(form_through ..).mpr (on z t),zero_mul]
  intro y hy
  rcases mem_union.mp hy with t | t
  · exact a y t
  refine canSep_of_rest hy (Y:= T) (fun z hz nz => a z ((mem_union.mp hz).resolve_right nz)) ?_
  obtain ⟨G,p,q,r⟩:= small_separator (d:= d+1) (notMem_erase y T)
    (by rw [card_erase_of_mem t]; omega)
  exact ⟨G,p,q,fun z hz ne => r z (mem_erase.mpr ⟨ne,hz⟩)⟩
theorem fixed_boundary {A:Finset Point} (h:IsGC 7 A) {S:Point → Finset (Finset Point)}
    (cov:∀ y∈A,IsCover A y (S y)) {W:Finset (Finset Point)} {d:ℕ} (two:2 ≤ d)
    (size:W.card + d = 7) (non:(A.filter fun x => W ⊆ S x).Nonempty)
    (big:(A.filter fun x => W ⊆ S x).card + 2*d + 1 = tri d) :
    ∃ E,W ⊆ E∧E.card = W.card + 2∧MaxUnion A E ∧
      (A.filter fun x => W ⊆ S x) = A \ E.biUnion id:= by
  obtain ⟨lines,dep,indep,count⟩:= common_rest h cov size non
  let U:= A.filter fun x => W ⊆ S x
  let Z:= W.biUnion id
  let D:= A \ (Z ∪ U)
  change ∀ y∈D,¬ CanSep d D y at dep
  change ∀ E ⊆ D,(∀ y∈E,CanSep d E y) → E.card + U.card ≤ tri d at indep
  change Z.card + U.card + D.card = 36 at count
  change U.card + 2*d + 1 = tri d at big
  have capW:= union_lines_capacity h (by omega:W.card ≤ 7) lines
  rw [show 7-W.card = d by omega] at capW
  change Z.card + tri d ≤ 36 at capW
  obtain ⟨x,hx⟩:= non
  obtain ⟨xa,xW⟩:= mem_filter.mp hx
  obtain ⟨c7,ls,eq⟩:= cov x xa
  obtain ⟨t,ht,three⟩:∃ t∈S x \ W,3 ≤ (t∩D).card:= by
    by_contra! few
    have sub:D ⊆ (S x \ W).biUnion fun t => t∩D:= by
      intro y hy
      obtain ⟨ya,yn⟩:= mem_sdiff.mp hy
      have:y∈(S x).biUnion id:= by
        rw [eq]
        exact mem_erase.mpr ⟨fun e => yn (mem_union_right _ (e ▸ hx)),ya⟩
      obtain ⟨t,ht,yt⟩:= mem_biUnion.mp this
      exact mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨ht,fun tW => yn (mem_union_left _
        (mem_biUnion.mpr ⟨t,tW,yt⟩))⟩,mem_inter.mpr ⟨yt,hy⟩⟩
    have a:= (card_le_card sub).trans (card_biUnion_le_card_mul _ _ 2 fun t ht => by
      have:= few t ht; omega)
    rw [card_sdiff_of_subset xW,c7,show 7-W.card = d by omega] at a
    omega
  obtain ⟨tS,tW⟩:= mem_sdiff.mp ht
  obtain ⟨v,pv,tv⟩:= ls t tS
  obtain ⟨e,rfl⟩:∃ e,d = e+1:= ⟨d-1,by omega⟩
  let D':= D.filter fun p => ¬ through v p
  have onv {p} (hp:p∈t):through v p:= by rw [tv] at hp; exact (mem_filter.mp hp).2
  obtain ⟨T,TD,Tc⟩:= exists_subset_card_eq three
  have few (E) (ED:E ⊆ D') (sep:∀ y∈E,CanSep e E y):E.card ≤ 2*e:= by
    have off (y) (hy:y∈E):¬ through v y:= (mem_filter.mp (ED hy)).2
    have on (y) (hy:y∈T):through v y:= onv (mem_inter.mp (TD hy)).1
    have s:= indep (E ∪ T) (union_subset (ED.trans (filter_subset ..))
      (TD.trans inter_subset_right)) (peel_sep off on sep (by omega))
    rw [card_union_of_disjoint (disjoint_left.mpr fun y a b => off y a (on y b))] at s
    omega
  have tl:IsLine A t:= ls t tS
  have step:tri e + (e+2) = tri (e+1):= by
    have a:(e+1+2)*(e+1+1) = (e+2)*(e+1) + 2*(e+2):= by ring
    simp only [tri]
    rw [a,Nat.add_mul_div_left _ _ (by decide)]
  have dZ:Disjoint Z D:= disjoint_left.mpr fun y a b =>
    (mem_sdiff.mp b).2 (mem_union_left _ a)
  rcases D'.eq_empty_or_nonempty with em | nonD
  · exfalso
    have cap:= union_lines_capacity h (W:= insert t W)
      (by rw [card_insert_of_notMem tW]; omega) (fun s hs => by
        rcases mem_insert.mp hs with rfl | m
        exacts [tl,lines s m])
    rw [card_insert_of_notMem tW,show 7-(W.card+1) = e by omega] at cap
    have sub:Z ∪ D ⊆ (insert t W).biUnion id:= by
      intro y hy
      rw [biUnion_insert]
      rcases mem_union.mp hy with a | a
      · exact mem_union_right _ a
      · refine mem_union_left _ (?_:y∈t)
        rw [tv]
        refine mem_filter.mpr ⟨(mem_sdiff.mp a).1,?_⟩
        by_contra n
        exact notMem_empty y (em ▸ mem_filter.mpr ⟨a,n⟩)
    have:= card_le_card sub
    rw [card_union_of_disjoint dZ] at this
    omega
  obtain ⟨w,pw,on,_⟩:= collinear_of_dependent nonD (peel_dep dep v) few
  let N:= lineSet A w
  have DA:D ⊆ A:= sdiff_subset
  have DN:D' ⊆ N:= fun y hy => mem_filter.mpr ⟨DA (mem_filter.mp hy).1,on y hy⟩
  obtain ⟨y,hy⟩:= nonD
  obtain ⟨yD,yv⟩:= mem_filter.mp hy
  have nt:N ∉ insert t W:= by
    intro m
    rcases mem_insert.mp m with e | m
    · exact yv (onv (e ▸ DN hy))
    · exact disjoint_left.mp dZ (mem_biUnion.mpr ⟨N,m,DN hy⟩) yD
  have cE:(insert N (insert t W)).card = W.card + 2:= by
    rw [card_insert_of_notMem nt,card_insert_of_notMem tW]
  have lE (s) (hs:s∈insert N (insert t W)):IsLine A s:= by
    rcases mem_insert.mp hs with rfl | m
    · exact ⟨w,pw,rfl⟩
    rcases mem_insert.mp m with rfl | m
    exacts [tl,lines s m]
  have cap:= union_lines_capacity h (by omega) lE
  have sub:Z ∪ D ⊆ (insert N (insert t W)).biUnion id:= by
    intro y hy
    rw [biUnion_insert,biUnion_insert]
    rcases mem_union.mp hy with a | a
    · exact mem_union_right _ (mem_union_right _ a)
    by_cases n:through v y
    · refine mem_union_right _ (mem_union_left _ (?_:y∈t))
      rw [tv]
      exact mem_filter.mpr ⟨DA a,n⟩
    · exact mem_union_left _ (DN (mem_filter.mpr ⟨a,n⟩))
  have low:= card_le_card sub
  rw [card_union_of_disjoint dZ] at low
  obtain ⟨f,rfl⟩:∃ f,e = f+1:= ⟨e-1,by omega⟩
  have step':tri f + (f+2) = tri (f+1):= by
    have a:(f+1+2)*(f+1+1) = (f+2)*(f+1) + 2*(f+2):= by ring
    simp only [tri]
    rw [a,Nat.add_mul_div_left _ _ (by decide)]
  rw [cE,show 7-(W.card+2) = f by omega] at cap
  have m:MaxUnion A (insert N (insert t W)) :=
    ⟨lE,by rw [cE,show 7-(W.card+2) = f by omega]; omega⟩
  have WE:W ⊆ insert N (insert t W):= (subset_insert ..).trans (subset_insert ..)
  refine ⟨_,WE,cE,m,?_⟩
  obtain ⟨c,use⟩:= m.off_users h cov (by omega)
  refine (eq_of_subset_of_card_le (fun x hx => mem_filter.mpr
    ⟨(mem_sdiff.mp hx).1,WE.trans (use x hx)⟩) ?_).symm
  rw [c,cE,show 7-(W.card+2) = f by omega]
  change U.card ≤ _
  omega
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
theorem pairing_rank {D:Finset Point} {a b:ℕ} (dep:∀ y∈D,¬ CanSep (a+b) D y) :
    tri a + tri b ≤ D.card + finrank ℝ (I D a) + finrank ℝ (I D b):= by
  let M:= LinearMap.range (samples D (a+b))
  let e:↥D → (↥D → ℝ):= fun y => Pi.single y 1
  have ne (y:↥D):M.mkQ (e y) ≠ 0:= by
    intro z
    obtain ⟨G,hG⟩:= (Submodule.Quotient.mk_eq_zero M).mp z
    refine dep y.val y.property ⟨G.val,(mem_restrictTotalDegree _ _ _).mp G.property,?_,?_⟩
    · have:= congrFun hG y
      change valAt y.val G.val = _ at this
      rw [this]
      simp [e]
    · intro w hw nw
      have:= congrFun hG ⟨w,hw⟩
      change valAt w G.val = _ at this
      rw [this]
      exact Pi.single_eq_of_ne (fun q => nw (congrArg Subtype.val q)) _
  obtain ⟨φ,hφ⟩:= Module.exists_dual_forall_apply_ne_zero (K:= ℝ) (fun y => M.mkQ (e y)) ne
  let ψ:(↥D → ℝ) →ₗ[ℝ] ℝ:= φ.comp M.mkQ
  let B:(↥D → ℝ) →ₗ[ℝ] Module.Dual ℝ (↥D → ℝ):= (LinearMap.mul ℝ (↥D → ℝ)).compr₂ ψ
  have Bv (f g:↥D → ℝ):B f g = ψ (f*g):= rfl
  have inj:Function.Injective B:= by
    rw [injective_iff_map_eq_zero]
    intro f hf
    ext y
    have z:B f (e y) = 0:= by rw [hf]; rfl
    have s:f * e y = f y • e y:= by
      ext w
      by_cases q:w = y
      · subst q; simp [e]
      · simp [e,q]
    rw [Bv,s,map_smul,smul_eq_mul] at z
    exact (mul_eq_zero.mp z).resolve_right (hφ y)
  have sub:(LinearMap.range (samples D a)).map B ≤
      (LinearMap.range (samples D b)).dualAnnihilator:= by
    rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨q,rfl⟩
    rw [Bv]
    have m:samples D a p * samples D b q∈M :=
      ⟨⟨p.val*q.val,(mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul ..).trans (Nat.add_le_add
        ((mem_restrictTotalDegree _ _ _).mp p.property)
        ((mem_restrictTotalDegree _ _ _).mp q.property)))⟩,by
          ext w; exact map_mul (valAt w.val) p.val q.val⟩
    change φ (M.mkQ _) = 0
    rw [show M.mkQ _ = 0 from (Submodule.Quotient.mk_eq_zero M).mpr m,map_zero]
  have r:= Submodule.finrank_mono sub
  rw [← (Submodule.equivMapOfInjective B inj _).finrank_eq] at r
  have s:= Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range (samples D b))
  rw [finrank_pi,Fintype.card_coe] at s
  have na:= (samples D a).finrank_range_add_finrank_ker
  have nb:= (samples D b).finrank_range_add_finrank_ker
  rw [dim_space] at na nb
  change _ + finrank ℝ (I D a) = tri a at na
  change _ + finrank ℝ (I D b) = tri b at nb
  omega
theorem users_single (A:Finset Point) (S:Point → Finset (Finset Point)) (l:Finset Point) :
    (A.filter fun x => {l} ⊆ S x) = users A S l:= by
  ext x; simp [users]
theorem line_rest {A:Finset Point} (h:IsGC 7 A) {S:Point → Finset (Finset Point)}
    (cov:∀ y∈A,IsCover A y (S y)) {l:Finset Point} (non:(users A S l).Nonempty) :
    let D:= A \ (l ∪ users A S l)
    IsLine A l∧(∀ y∈D,¬ CanSep 6 D y) ∧
    (∀ E ⊆ D,(∀ y∈E,CanSep 6 E y) → E.card + (users A S l).card ≤ 28) ∧
    l.card + (users A S l).card + D.card = 36:= by
  have k:= common_rest h cov (W:= {l}) (d:= 6) (by simp) (by rwa [users_single])
  rw [users_single,singleton_biUnion] at k
  exact ⟨k.1 l (mem_singleton_self l),k.2⟩
theorem ten_users {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point → Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    {l:Finset Point} (hl:IsLine A l) (sz:l.card = 7) (ten:(users A S l).card = 10) :
    ∃ E,l∈E∧E.card = 4∧MaxUnion A E∧users A S l = A \ E.biUnion id:= by
  rcases seven_caps h cap cov hl sz ten.ge with ⟨_,_,_,_,_,p⟩ | p | ⟨_,p | ⟨N,ne,co⟩⟩
  · omega
  · omega
  · obtain ⟨_,dep,_,count⟩:= line_rest h cov (l:= l) (card_pos.mp (by omega))
    have:= pairing_rank (a:= 3) (b:= 3) dep
    rw [p.1] at this
    simp only [tri] at this
    omega
  · have eq:(A.filter fun x => {l,N} ⊆ S x) = users A S l:= by
      ext x
      refine ⟨fun hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2 (by simp)⟩,
        fun hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,fun t ht => ?_⟩⟩
      rcases mem_insert.mp ht with rfl | ht
      · exact (mem_filter.mp hx).2
      · rw [mem_singleton.mp ht]; exact co x hx
    have two:({l,N}:Finset (Finset Point)).card = 2:= card_pair ne.symm
    obtain ⟨E,WE,c,m,off⟩:= fixed_boundary h cov (W:= {l,N}) (d:= 5) (by omega) (by omega)
      (by rw [eq]; exact card_pos.mp (by omega)) (by rw [eq,ten])
    exact ⟨E,WE (by simp),by omega,m,eq ▸ off⟩
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
theorem private_count {A D:Finset Point} {d:ℕ} (sub:D ⊆ A) (dep:∀ y∈D,¬ CanSep d D y)
    {G:Finset (Finset Point)} (lines:∀ t∈G,IsLine A t) (few:G.card ≤ d)
    (non:(D \ G.biUnion id).Nonempty):d + 2 ≤ (D \ G.biUnion id).card + G.card:= by
  by_contra! small
  obtain ⟨y,hy⟩:= non
  obtain ⟨yD,yn⟩:= mem_sdiff.mp hy
  have ea:∀ t,IsLine A t → ∃ u,proper u∧t = lineSet A u:= fun _ ht => ht
  choose! u hu using ea
  have on (t) (ht:t∈G) {p:Point} (hp:p∈A):p∈t ↔ through (u t) p:= by
    conv_lhs => rw [(hu t (lines t ht)).2]
    simp [lineSet,hp]
  obtain ⟨T,dT,yT,zT⟩:= small_separator (d:= d-G.card) (notMem_erase y (D \ G.biUnion id))
    (by rw [card_erase_of_mem hy]; omega)
  refine dep y yD ⟨(∏ t∈G,form (u t)) * T,?_,?_,?_⟩
  · have b:(∏ t∈G,form (u t)).totalDegree ≤ G.card:= by
      refine (totalDegree_finsetProd _ _).trans ?_
      simpa using (sum_le_sum (s:= G) (fun t _ => form_degree (u t)))
    exact (totalDegree_mul ..).trans (by omega)
  · rw [map_mul,map_prod]
    refine mul_ne_zero (prod_ne_zero_iff.mpr fun t ht e => yn ?_) yT
    exact mem_biUnion.mpr ⟨t,ht,(on t ht (sub yD)).mpr ((form_through ..).mp e)⟩
  · intro z hz ne
    rw [map_mul]
    by_cases m:z∈G.biUnion id
    · obtain ⟨t,ht,zt⟩:= mem_biUnion.mp m
      rw [map_prod,prod_eq_zero ht ((form_through ..).mpr ((on t ht (sub hz)).mp zt)),zero_mul]
    · rw [zT z (mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨hz,m⟩⟩),mul_zero]
theorem least_cover {D:Finset Point} {F:Finset (Finset Point)} (cover:D ⊆ F.biUnion id) :
    ∃ G ⊆ F,D ⊆ G.biUnion id∧∀ t∈G,(D \ (G.erase t).biUnion id).Nonempty:= by
  obtain ⟨G,hG,least⟩:= exists_min_image (F.powerset.filter fun G => D ⊆ G.biUnion id) card
    ⟨F,mem_filter.mpr ⟨mem_powerset_self F,cover⟩⟩
  obtain ⟨GF,GD⟩:= mem_filter.mp hG
  rw [mem_powerset] at GF
  refine ⟨G,GF,GD,fun t ht => ?_⟩
  by_contra em
  rw [not_nonempty_iff_eq_empty,sdiff_eq_empty_iff_subset] at em
  have:= least _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset t G).trans GF),em⟩)
  rw [card_erase_of_mem ht] at this
  have:= card_pos.mpr ⟨t,ht⟩
  omega
theorem private_sum {D:Finset Point} {G:Finset (Finset Point)} {c:ℕ}
    (cover:D ⊆ G.biUnion id) (big:∀ t∈G,c ≤ (D \ (G.erase t).biUnion id).card) :
    G.card*c ≤ D.card∧(G.card*c = D.card → ∀ t∈G,(t∩D).card = c):= by
  let P:= fun t => D \ (G.erase t).biUnion id
  have PD (t):P t ⊆ D:= sdiff_subset
  have own {t y} (ht:t∈G) (hy:y∈P t) {s} (hs:s∈G) (ys:y∈s):s = t:= by
    by_contra ne
    exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨s,mem_erase.mpr ⟨ne,hs⟩,ys⟩)
  have Pt {t} (ht:t∈G):P t ⊆ t:= fun y hy => by
    obtain ⟨s,hs,ys⟩:= mem_biUnion.mp (cover (PD t hy))
    exact own ht hy hs ys ▸ ys
  have dis:(G:Set (Finset Point)).PairwiseDisjoint P:= fun s hs t ht ne =>
    disjoint_left.mpr fun y a b => ne (own ht b hs (Pt hs a))
  have sum:= card_biUnion dis
  have sub:G.biUnion P ⊆ D:= biUnion_subset.mpr fun t _ => PD t
  have le:= card_le_card sub
  have low:= sum_le_sum big
  rw [sum_const,smul_eq_mul] at low
  change _ ≤ ∑ t∈G,(P t).card at low
  refine ⟨by omega,fun eq t ht => ?_⟩
  have all:= eq_of_subset_of_card_le sub (by omega)
  have e:t∩D = P t:= by
    ext y
    refine ⟨fun hy => ?_,fun hy => mem_inter.mpr ⟨Pt ht hy,PD t hy⟩⟩
    obtain ⟨yt,yD⟩:= mem_inter.mp hy
    rw [← all] at yD
    obtain ⟨s,hs,ys⟩:= mem_biUnion.mp yD
    exact own hs ys ht yt ▸ ys
  rw [e]
  refine le_antisymm ?_ (big t ht)
  by_contra! gt
  have:= sum_lt_sum big ⟨t,ht,gt⟩
  rw [sum_const,smul_eq_mul] at this
  change _ < ∑ t∈G,(P t).card at this
  omega
theorem cover_rest {A:Finset Point} {S:Point → Finset (Finset Point)}
    (cov:∀ y∈A,IsCover A y (S y)) {l:Finset Point} {x:Point} (hx:x∈users A S l) :
    (∀ t∈(S x).erase l,IsLine A t)∧((S x).erase l).card = 6 ∧
      A \ (l ∪ users A S l) ⊆ ((S x).erase l).biUnion id:= by
  obtain ⟨xa,xl⟩:= mem_filter.mp hx
  obtain ⟨c,lines,eq⟩:= cov x xa
  refine ⟨fun t ht => lines t (mem_of_mem_erase ht),by rw [card_erase_of_mem xl,c],fun y hy => ?_⟩
  obtain ⟨ya,yn⟩:= mem_sdiff.mp hy
  have:y∈(S x).biUnion id:= by
    rw [eq]; exact mem_erase.mpr ⟨fun e => yn (mem_union_right _ (e ▸ hx)),ya⟩
  obtain ⟨t,ht,yt⟩:= mem_biUnion.mp this
  exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨fun e => yn (mem_union_left _ (e ▸ yt)),ht⟩,yt⟩
theorem eleven_cover {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point → Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    {l:Finset Point} (sz:l.card = 7) (used:(users A S l).card = 11) {x:Point}
    (hx:x∈users A S l) :
    let D:= A \ (l ∪ users A S l)
    (∀ t∈S x,t ≠ l → (t∩D).card = 3) ∨
    ∃ F ⊆ (S x).erase l,F.card = 3∧D ⊆ F.biUnion id∧∀ t∈F,(t∩D).card = 6:= by
  intro D
  obtain ⟨_,dep,_,count⟩:= line_rest h cov (l:= l) ⟨x,hx⟩
  have cD:D.card = 18:= by change _ + _ + D.card = 36 at count; omega
  obtain ⟨lines,six,cover⟩:= cover_rest cov hx
  obtain ⟨G,sub,GD,non⟩:= least_cover cover
  have le:= card_le_card sub
  have lG (t) (ht:t∈G):= lines t (sub ht)
  have big (t) (ht:t∈G):9 - G.card ≤ (D \ (G.erase t).biUnion id).card:= by
    have p:= card_pos.mpr ⟨t,ht⟩
    have:= private_count (A:= A) sdiff_subset dep (G:= G.erase t)
      (fun s hs => lG s (mem_of_mem_erase hs)) (by rw [card_erase_of_mem ht]; omega) (non t ht)
    rw [card_erase_of_mem ht] at this
    change _ ≤ (D \ _).card + _ at this
    omega
  obtain ⟨a,b⟩:= private_sum GD big
  have up:= (card_le_card GD).trans (card_biUnion_le.trans
    (sum_le_sum fun t ht => (lG t ht).le cap))
  rw [sum_const,smul_eq_mul] at up
  rw [six] at le
  rw [cD] at a b up
  have:G.card = 3 ∨ G.card = 6:= by
    generalize G.card = g at *
    interval_cases g <;> omega
  rcases this with g | g
  · rw [g] at b
    exact Or.inr ⟨G,sub,g,GD,b rfl⟩
  · rw [g] at b
    have e:= eq_of_subset_of_card_le sub (by omega)
    exact Or.inl fun t ht ne => b rfl t (e ▸ mem_erase.mpr ⟨ne,ht⟩)
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
theorem pencil_rows {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point → Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    (four:∀ D:Finset (Finset Point),(∀ l∈D,IsLine A l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25)
    {R:Finset (Finset Point)} (lines:∀ t∈R,IsLine A t) (count:R.card = 5)
    (miss:(A \ R.biUnion id).card = 6) (force:∀ y∈A \ R.biUnion id,R ⊆ S y)
    {l:Finset Point} (hl:l∈R) (sz:l.card = 7) (used:(users A S l).card = 11) :
    ∃ F ⊆ R.erase l,F.card = 3∧(insert l F).biUnion id = A \ users A S l ∧
      ∀ t∈F,(t \ l).card = 6:= by
  obtain ⟨x,hx⟩:= card_pos.mp (show 0 < (A \ R.biUnion id).card by omega)
  have hxA:= (mem_sdiff.mp hx).1
  have hxU:x∈users A S l:= mem_filter.mpr ⟨hxA,force x hx hl⟩
  let Z:= A \ (l ∪ users A S l)
  obtain ⟨_,_,_,tot⟩:= line_rest h cov (l:= l) ⟨x,hxU⟩
  have z:Z.card = 18:= by change _ + _ + Z.card = 36 at tot; omega
  have allZ:Z ⊆ (R.erase l).biUnion id:= by
    intro y hy
    obtain ⟨ya,off⟩:= mem_sdiff.mp hy
    have yr:y∈R.biUnion id:= by
      by_contra no
      exact off (mem_union_right _ (show y∈users A S l from
        mem_filter.mpr ⟨ya,force y (mem_sdiff.mpr ⟨ya,no⟩) hl⟩))
    obtain ⟨t,ht,yt⟩:= mem_biUnion.mp yr
    exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨by
      rintro rfl
      exact off (mem_union_left _ yt),ht⟩,yt⟩
  have re:(R.erase l).card = 4:= by rw [card_erase_of_mem hl,count]
  have bound (B:Finset Point) (inc:B ⊆ Z) (n:ℕ)
      (small:∀ t∈R.erase l,(t∩B).card ≤ n):B.card ≤ 4*n:= by
    have sub:B ⊆ (R.erase l).biUnion (fun t => t∩B):= by
      intro y hy
      obtain ⟨t,ht,yt⟩:= mem_biUnion.mp (allZ (inc hy))
      exact mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨yt,hy⟩⟩
    exact (card_le_card sub).trans (card_biUnion_le.trans
      ((sum_le_sum small).trans (by simp [re])))
  rcases eleven_cover h cap cov sz used hxU with ordinary | ⟨F,sub,cF,cover,hits⟩
  · have bad:= bound Z (Subset.refl _) 3 (fun t ht =>
      (ordinary t (force x hx (mem_erase.mp ht).2) (mem_erase.mp ht).1).le)
    omega
  have subR:F ⊆ R.erase l:= by
    intro t ht
    by_contra no
    have tl:= (cov x hxA).2.1 t (mem_erase.mp (sub ht)).2
    have small:= bound (t∩Z) inter_subset_right 1 (fun r hr =>
      (card_le_card (inter_subset_inter (Subset.refl r) inter_subset_left)).trans
        ((lines r (mem_erase.mp hr).2).overlap tl (by rintro rfl; contradiction)))
    have six:(t∩Z).card = 6:= hits t ht
    omega
  have nF:l ∉ F:= fun a => notMem_erase _ _ (subR a)
  have top:= four (insert l F) (by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact lines t hl
    · exact lines t (mem_erase.mp (subR ht)).2) (by rw [card_insert_of_notMem nF,cF])
  have inc:l ∪ Z ⊆ (insert l F).biUnion id:= by
    rw [biUnion_insert]
    exact union_subset_union (Subset.refl _) cover
  have eq:l ∪ Z = (insert l F).biUnion id:= by
    apply eq_of_subset_of_card_le inc
    have dis:Disjoint l Z:= disjoint_left.mpr fun _ yl yz =>
      (mem_sdiff.mp yz).2 (mem_union_left _ yl)
    rw [card_union_of_disjoint dis,z,sz]
    exact top
  refine ⟨F,subR,cF,?_,?_⟩
  · rw [← eq]
    ext y
    simp only [mem_union,Z,mem_sdiff]
    have aux (yl:y∈l):y∈A∧y ∉ users A S l:= by
      refine ⟨(lines l hl).sub yl,fun hy => ?_⟩
      have a:y∈(S y).biUnion id:= mem_biUnion.mpr ⟨l,(mem_filter.mp hy).2,yl⟩
      rw [(cov y (mem_filter.mp hy).1).2.2] at a
      exact notMem_erase _ _ a
    tauto
  · intro t ht
    have et:t \ l = t∩Z:= by
      ext y
      constructor
      · intro hy
        obtain ⟨yt,yn⟩:= mem_sdiff.mp hy
        have p:y∈(insert l F).biUnion id:= mem_biUnion.mpr ⟨t,mem_insert_of_mem ht,yt⟩
        rw [← eq] at p
        exact mem_inter.mpr ⟨yt,(mem_union.mp p).resolve_left yn⟩
      · intro hy
        obtain ⟨yt,yz⟩:= mem_inter.mp hy
        exact mem_sdiff.mpr ⟨yt,fun a => (mem_sdiff.mp yz).2 (mem_union_left _ a)⟩
    rw [et]
    exact hits t ht
theorem pencil_many {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point → Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    (four:∀ D:Finset (Finset Point),(∀ l∈D,IsLine A l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25)
    (three:∀ a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    {l:Finset Point} (hl:IsLine A l) (sz:l.card = 7) (used:10 ≤ (users A S l).card) :
    (users A S l).card = 11:= by
  rcases seven_caps h cap cov hl sz used with ⟨W,_,cW,m,_,_⟩ | p | ⟨ten,_⟩
  · obtain ⟨a,b,c,ab,ac,bc,rfl⟩:= card_eq_three.mp cW
    have la:= m.1 a (by simp)
    have lb:= m.1 b (by simp)
    have lc:= m.1 c (by simp)
    have ca:= la.le cap
    have cb:= lb.le cap
    have cc:= lc.le cap
    have total:= m.2
    rw [cW] at total
    have eq:(a ∪ (b ∪ c)).card + 15 = 36:= by
      simpa only [biUnion_insert,singleton_biUnion,id_eq] using total
    have x:= card_union_add_card_inter a (b ∪ c)
    have y:= card_union_add_card_inter b c
    have dis:Disjoint a (b ∪ c):= disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    obtain ⟨u,v⟩:= disjoint_union_right.mp dis
    exact (three a b c la lb lc (by omega) (by omega) (by omega) u v
      (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)))).elim
  · exact p.1
  · obtain ⟨E,_,size,m,_⟩:= ten_users h cap cov hl sz ten
    have low:= m.2
    rw [size] at low
    have bad:= four E m.1 size.le
    change _ + 10 = 36 at low
    omega
theorem pencil_exception {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point → Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    (four:∀ D:Finset (Finset Point),(∀ l∈D,IsLine A l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25)
    (three:∀ a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    {R:Finset (Finset Point)} (lines:∀ t∈R,IsLine A t) (count:R.card = 5)
    (miss:(A \ R.biUnion id).card = 6) (force:∀ y∈A \ R.biUnion id,R ⊆ S y)
    (budget:∑ t∈R,t.card ≤ 31)
    {l:Finset Point} (hl:l∈R) (sz:l.card = 7) (used:10 ≤ (users A S l).card) :
    ∃ r∈R.erase l,r.card ≤ 6∧users A S l = A \ (R.erase r).biUnion id ∧
      ∀ t∈R.erase l,t ≠ r → (t \ l).card = 6:= by
  have eleven:= pencil_many h cap cov four three (lines l hl) sz used
  obtain ⟨F,sub,cF,eq,six⟩:= pencil_rows h cap cov four lines count miss force hl sz eleven
  have diff:(R.erase l \ F).card = 1:= by
    rw [card_sdiff_of_subset sub,card_erase_of_mem hl,count,cF]
  obtain ⟨r,er⟩:= card_eq_one.mp diff
  have hr:r∈R.erase l \ F:= by rw [er]; exact mem_singleton_self _
  obtain ⟨hr',rn⟩:= mem_sdiff.mp hr
  obtain ⟨ne,hrR⟩:= mem_erase.mp hr'
  have rest (t) (ht:t∈R.erase l) (tr:t ≠ r):t∈F:= by
    by_contra no
    have p:= mem_sdiff.mpr ⟨ht,no⟩
    rw [er] at p
    exact tr (mem_singleton.mp p)
  have shape:R.erase r = insert l F:= by
    ext t
    constructor
    · intro ht
      obtain ⟨tr,tR⟩:= mem_erase.mp ht
      by_cases tl:t = l
      · exact mem_insert.mpr (.inl tl)
      exact mem_insert_of_mem (rest t (mem_erase.mpr ⟨tl,tR⟩) tr)
    · intro ht
      rcases mem_insert.mp ht with rfl | ht
      · exact mem_erase.mpr ⟨ne.symm,hl⟩
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,(mem_erase.mp (sub ht)).2⟩
  have br:r.card ≤ 6:= by
    have low:(A \ users A S l).card = 25:= by
      rw [card_sdiff_of_subset (show users A S l ⊆ A from filter_subset _ _),eleven]
      have size:A.card = 36:= h.1
      omega
    rw [← eq,← shape] at low
    have b:25 ≤ ∑ t∈R.erase r,t.card:= by
      rw [← low]
      exact card_biUnion_le (s:= R.erase r) (t:= id)
    have a:= sum_erase_add _ (fun t:Finset Point => t.card) hrR
    omega
  refine ⟨r,hr',br,?_,fun t ht tr => six t (rest t ht tr)⟩
  rw [shape,eq]
  ext x
  have subU:users A S l ⊆ A:= filter_subset _ _
  simp only [mem_sdiff]
  have sx:x∈users A S l → x∈A:= fun hx => subU hx
  tauto
theorem pencil_pair_bound {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point → Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    (four:∀ D:Finset (Finset Point),(∀ l∈D,IsLine A l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25)
    (three:∀ a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    {R:Finset (Finset Point)} (lines:∀ t∈R,IsLine A t) (count:R.card = 5)
    (miss:(A \ R.biUnion id).card = 6) (force:∀ y∈A \ R.biUnion id,R ⊆ S y)
    (budget:∑ t∈R,t.card ≤ 31)
    {l:Finset Point} (hl:l∈R) (sz:l.card = 7)
    {k:Finset Point} (hk:k∈R) (sk:k.card = 7) (dis:Disjoint k l) :
    (users A S l).card ≤ 9:= by
  by_contra! many
  obtain ⟨r,_,br,_,six⟩:= pencil_exception h cap cov four three lines count miss force budget hl sz many
  have ne:k ≠ l:= by
    intro eq
    rw [eq] at dis
    have a:= card_union_of_disjoint dis
    rw [union_idempotent] at a
    omega
  have kr:k ≠ r:= by intro eq; rw [eq] at sk; omega
  have sixk:= six k (mem_erase.mpr ⟨ne,hk⟩) kr
  rw [sdiff_eq_self_of_disjoint dis] at sixk
  omega
theorem pencil_unique {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point → Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    (four:∀ D:Finset (Finset Point),(∀ l∈D,IsLine A l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25)
    (three:∀ a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    {R:Finset (Finset Point)} (lines:∀ t∈R,IsLine A t) (count:R.card = 5)
    (miss:(A \ R.biUnion id).card = 6) (force:∀ y∈A \ R.biUnion id,R ⊆ S y)
    (budget:∑ t∈R,t.card ≤ 31)
    {l:Finset Point} (hl:l∈R) (sz:l.card = 7)
    {k:Finset Point} (hk:k∈R) (sk:k.card = 7)
    (reuse:∀ x∈R.biUnion id,(S x∩R).card ≤ 2 ∧
      ((S x∩R).card = 2 → ((S x∩R).biUnion id).card = 14))
    (ul:10 ≤ (users A S l).card) (uk:10 ≤ (users A S k).card):k = l:= by
  by_contra ne
  obtain ⟨r,_,_,eq,six⟩:= pencil_exception h cap cov four three lines count miss force budget hl sz ul
  obtain ⟨s,_,_,eq',six'⟩:= pencil_exception h cap cov four three lines count miss force budget hk sk uk
  have small:∃ t∈R,t.card < 6:= by
    by_contra! large
    have kr:= mem_erase.mpr ⟨ne,hk⟩
    have low:18 ≤ ∑ t∈(R.erase l).erase k,t.card:= by
      have a:= sum_le_sum (s:= (R.erase l).erase k) (f:= fun _ => 6)
        (g:= fun t => t.card) fun t ht => large t (mem_erase.mp (mem_erase.mp ht).2).2
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem kr,card_erase_of_mem hl,count] at a
      exact a
    have a:= sum_erase_add _ (fun t:Finset Point => t.card) kr
    have b:= sum_erase_add _ (fun t:Finset Point => t.card) hl
    omega
  obtain ⟨t,ht,st⟩:= small
  have tr:t = r:= by
    by_contra no
    have tl:t ≠ l:= by intro eq; rw [eq] at st; omega
    have e:= six t (mem_erase.mpr ⟨tl,ht⟩) no
    have bnd:(t \ l).card ≤ t.card:= card_le_card sdiff_subset
    omega
  have ts:t = s:= by
    by_contra no
    have tk:t ≠ k:= by intro eq; rw [eq] at st; omega
    have e:= six' t (mem_erase.mpr ⟨tk,ht⟩) no
    have bnd:(t \ k).card ≤ t.card:= card_le_card sdiff_subset
    omega
  have same:users A S l = users A S k:= by rw [eq,eq',← tr,← ts]
  obtain ⟨x,hx,xR⟩:∃ x∈users A S l,x∈R.biUnion id:= by
    by_contra! off
    have b:= card_le_card (show users A S l ⊆ A \ R.biUnion id from
      fun x hx => mem_sdiff.mpr ⟨(mem_filter.mp hx).1,off x hx⟩)
    omega
  have xl:= (mem_filter.mp hx).2
  rw [same] at hx
  have xk:= (mem_filter.mp hx).2
  have sub:({k,l}:Finset (Finset Point)) ⊆ S x∩R:= by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact mem_inter.mpr ⟨xk,hk⟩
    · rw [mem_singleton.mp hy]
      exact mem_inter.mpr ⟨xl,hl⟩
  have shape:= eq_of_subset_of_card_le sub ((reuse x xR).1.trans_eq (card_pair ne).symm)
  have big:= (reuse x xR).2 (by rw [← shape,card_pair ne])
  rw [← shape,biUnion_insert,singleton_biUnion] at big
  change (k ∪ l).card = 14 at big
  have d:= card_union_add_card_inter k l
  have dis:Disjoint k l:= disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have bad:= pencil_pair_bound h cap cov four three lines count miss force budget hl sz hk sk dis
  omega
theorem pencil_cross_bound {A:Finset Point} {R Q:Finset (Finset Point)}
    (lines:∀ t∈R,IsLine A t) (lines':∀ t∈Q,IsLine A t)
    (apart:Disjoint R Q) :
    (R.biUnion id∩Q.biUnion id).card ≤ R.card * Q.card:= by
  let f:= fun p:Finset Point × Finset Point => p.1∩p.2
  have sub:R.biUnion id∩Q.biUnion id ⊆ (R ×ˢ Q).biUnion f:= by
    intro x hx
    obtain ⟨xr,xq⟩:= mem_inter.mp hx
    obtain ⟨r,hr,xr⟩:= mem_biUnion.mp xr
    obtain ⟨q,hq,xq⟩:= mem_biUnion.mp xq
    exact mem_biUnion.mpr ⟨(r,q),mem_product.mpr ⟨hr,hq⟩,mem_inter.mpr ⟨xr,xq⟩⟩
  have one:∀ p∈R ×ˢ Q,(f p).card ≤ 1:= by
    rintro ⟨r,q⟩ hp
    obtain ⟨hr,hq⟩:= mem_product.mp hp
    exact (lines _ hr).overlap (lines' _ hq)
      (fun e => disjoint_left.mp apart hr (e.symm ▸ hq))
  exact (card_le_card sub).trans (card_biUnion_le.trans
    ((sum_le_sum one).trans (by simp)))
theorem pencil_core {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point → Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    (four:∀ D:Finset (Finset Point),(∀ l∈D,IsLine A l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25)
    (three:∀ a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    {R:Finset (Finset Point)} (lines:∀ t∈R,IsLine A t) (count:R.card = 5)
    (miss:(A \ R.biUnion id).card = 6) (force:∀ y∈A \ R.biUnion id,R ⊆ S y)
    (budget:∑ t∈R,t.card ≤ 31)
    {l:Finset Point} (hl:l∈R) (sz:l.card = 7)
    {G:Finset (Finset (Finset Point))} (g:G.card = 4) (rg:R∈G)
    (families:∀ Q∈G,(∀ t∈Q,IsLine A t)∧Q.card = 5∧(Q.biUnion id).card = 30)
    (apart:∀ Q∈G,Q ≠ R → Disjoint R Q) (used:10 ≤ (users A S l).card) :
    let M:= fun Q:Finset (Finset Point) => A \ Q.biUnion id
    2 ≤ (users A S l \ G.biUnion M).card ∧
      ∀ Q∈G.erase R,(users A S l∩M Q).card ≤ 1:= by
  intro M
  have eleven:= pencil_many h cap cov four three (lines l hl) sz used
  obtain ⟨r,hr,_,eq,_⟩:= pencil_exception h cap cov four three lines count miss force budget hl sz used
  let U:= users A S l
  have size:U.card = 11:= eleven
  have bound (Q) (hq:Q∈G.erase R):(U∩M Q).card ≤ 1:= by
    obtain ⟨ne,q⟩:= mem_erase.mp hq
    obtain ⟨lq,cq,nq⟩:= families Q q
    have c:= pencil_cross_bound (R:= R.erase r) (fun t ht => lines t (mem_erase.mp ht).2)
      lq (Disjoint.mono_left (erase_subset ..) (apart Q q ne))
    rw [card_erase_of_mem (mem_erase.mp hr).2,count,cq] at c
    have lo:Q.biUnion id ⊆ (R.erase r).biUnion id∩Q.biUnion id ∪ (U∩Q.biUnion id):= by
      intro x hx
      by_cases yes:x∈(R.erase r).biUnion id
      · exact mem_union_left _ (mem_inter.mpr ⟨yes,hx⟩)
      obtain ⟨t,ht,xt⟩:= mem_biUnion.mp hx
      have xu:x∈U:= by
        unfold U
        rw [eq]
        exact mem_sdiff.mpr ⟨(lq t ht).sub xt,yes⟩
      exact mem_union_right _ (mem_inter.mpr ⟨xu,hx⟩)
    have big:= (card_le_card lo).trans (card_union_le _ _)
    have e:U∩M Q ⊆ U \ Q.biUnion id:= fun _ hx =>
      mem_sdiff.mpr ⟨(mem_inter.mp hx).1,(mem_sdiff.mp (mem_inter.mp hx).2).2⟩
    have a:= card_le_card e
    have b:= card_sdiff_add_card_inter U (Q.biUnion id)
    omega
  refine ⟨?_,bound⟩
  have ub:(U∩G.biUnion M).card ≤ 9:= by
    have sub:U∩G.biUnion M ⊆ M R ∪ (G.erase R).biUnion (fun Q => U∩M Q):= by
      intro x hx
      obtain ⟨xu,xg⟩:= mem_inter.mp hx
      obtain ⟨q,hq,xq⟩:= mem_biUnion.mp xg
      by_cases e:q = R
      · subst q; exact mem_union_left _ xq
      exact mem_union_right _ (mem_biUnion.mpr ⟨q,mem_erase.mpr ⟨e,hq⟩,mem_inter.mpr ⟨xu,xq⟩⟩)
    have a:= (card_le_card sub).trans (card_union_le _ _)
    have b:((G.erase R).biUnion (fun Q => U∩M Q)).card ≤ 3:= by
      exact card_biUnion_le.trans ((sum_le_sum bound).trans (by simp [card_erase_of_mem rg,g]))
    change (M R).card = 6 at miss
    omega
  change 2 ≤ (U \ G.biUnion M).card
  have e:= card_sdiff_add_card_inter U (G.biUnion M)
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
    {S:Point → Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    {Q:Finset (Finset Point)} (count:Q.card = 5)
    (force:∀ y∈A \ Q.biUnion id,Q ⊆ S y)
    {l:Finset Point} (line:IsLine A l) (hits:3 ≤ (l∩(A \ Q.biUnion id)).card) :
    (A \ Q.biUnion id) \ l ⊆ users A S l:= by
  intro y hy
  obtain ⟨ym,yl⟩:= mem_sdiff.mp hy
  have ya:= (mem_sdiff.mp ym).1
  have cy:= cov y ya
  refine mem_filter.mpr ⟨ya,?_⟩
  by_contra no
  have sub:l∩(A \ Q.biUnion id) ⊆ (S y \ Q).biUnion (fun t => t∩l):= by
    intro x hx
    obtain ⟨xl,xm⟩:= mem_inter.mp hx
    obtain ⟨xa,xq⟩:= mem_sdiff.mp xm
    have xs:x∈(S y).biUnion id:= by
      rw [cy.2.2]
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,xa⟩
    obtain ⟨t,ht,xt⟩:= mem_biUnion.mp xs
    have off:t ∉ Q:= fun tq => xq (mem_biUnion.mpr ⟨t,tq,xt⟩)
    exact mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨ht,off⟩,mem_inter.mpr ⟨xt,xl⟩⟩
  have small (t) (ht:t∈S y \ Q):(t∩l).card ≤ 1 :=
    (cy.2.1 t (mem_sdiff.mp ht).1).overlap line (by
      intro e
      exact no (e ▸ (mem_sdiff.mp ht).1))
  have bad:= (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum small))
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset (force y ym),count,cy.1] at bad
  omega
theorem pencil_two {A:Finset Point} (h:IsGC 7 A)
    {S:Point → Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    {Q:Finset (Finset Point)} (lines:∀ t∈Q,IsLine A t) (count:Q.card = 5)
    (size:(Q.biUnion id).card = 30) (force:∀ y∈A \ Q.biUnion id,Q ⊆ S y)
    {l:Finset Point} (line:IsLine A l) (sz:l.card = 7) (out:l ∉ Q)
    (short:(l∩(A \ Q.biUnion id)).card ≤ 3)
    (few:(users A S l∩(A \ Q.biUnion id)).card ≤ 1) :
    (l∩(A \ Q.biUnion id)).card = 2∧(l∩Q.biUnion id).card = 5:= by
  let M:= A \ Q.biUnion id
  have n:M.card = 6:= by
    have sub:Q.biUnion id ⊆ A:= by
      intro x hx
      obtain ⟨t,ht,xt⟩:= mem_biUnion.mp hx
      exact (lines t ht).sub xt
    unfold M
    rw [card_sdiff_of_subset sub,size]
    have szA:A.card = 36:= h.1
    omega
  have lo:(l∩M).card < 3:= by
    by_contra! many
    have inc:= pencil_triple cov count force line many
    have sub:M \ l ⊆ users A S l∩M:= fun _ hx => mem_inter.mpr ⟨inc hx,(mem_sdiff.mp hx).1⟩
    have low:= (card_le_card sub).trans few
    have c:= card_sdiff_add_card_inter M l
    rw [inter_comm M l] at c
    change (l∩M).card ≤ 3 at short
    omega
  have n5:= pencil_cross_bound (R:= {l}) (fun t ht => by rw [mem_singleton.mp ht]; exact line)
    lines (disjoint_singleton_left.mpr out)
  rw [singleton_biUnion,card_singleton,count] at n5
  change (l∩Q.biUnion id).card ≤ 1 * 5 at n5
  have eq:l∩M = l \ Q.biUnion id:= by
    ext x
    simp only [M,mem_inter,mem_sdiff]
    have inc:x∈l → x∈A:= fun a => line.sub a
    tauto
  change (l∩M).card = 2∧_
  rw [eq] at lo ⊢
  have z:= card_sdiff_add_card_inter l (Q.biUnion id)
  omega
theorem pencil_global {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point → Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    (four:∀ D:Finset (Finset Point),(∀ l∈D,IsLine A l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25)
    (three:∀ a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    {R:Finset (Finset Point)} (lines:∀ t∈R,IsLine A t) (count:R.card = 5)
    (miss:(A \ R.biUnion id).card = 6) (force:∀ y∈A \ R.biUnion id,R ⊆ S y)
    (budget:∑ t∈R,t.card ≤ 31)
    {l:Finset Point} (hl:l∈R) (sz:l.card = 7)
    {G:Finset (Finset (Finset Point))} (g:G.card = 4) (rg:R∈G)
    (families:∀ Q∈G,(∀ t∈Q,IsLine A t)∧Q.card = 5∧(Q.biUnion id).card = 30)
    (apart:∀ Q∈G,Q ≠ R → Disjoint R Q)
    (force':∀ Q∈G,∀ y∈A \ Q.biUnion id,Q ⊆ S y)
    (short:∀ Q∈G,(l∩(A \ Q.biUnion id)).card ≤ 3)
    (used:10 ≤ (users A S l).card) :
    ∀ Q∈G,∀ k∈Q,(Q = R → k.card = 7) → ¬ Disjoint k l:= by
  intro Q q k hk sk dis
  by_cases e:Q = R
  · subst Q
    have bad:= pencil_pair_bound h cap cov four three lines count miss force budget hl sz hk (sk rfl) dis
    omega
  have few:= (pencil_core h cap cov four three lines count miss force budget hl sz g rg families
    apart used).2 Q (mem_erase.mpr ⟨e,q⟩)
  obtain ⟨lq,cq,uq⟩:= families Q q
  have out:l ∉ Q:= fun a => disjoint_left.mp (apart Q q e) hl a
  have hit:= (pencil_two h cov lq cq uq (force' Q q) (lines l hl) sz out (short Q q) few).2
  have sub:l∩Q.biUnion id ⊆ l∩(Q.erase k).biUnion id:= by
    intro x hx
    obtain ⟨xl,xq⟩:= mem_inter.mp hx
    obtain ⟨t,ht,xt⟩:= mem_biUnion.mp xq
    have tk:t ≠ k:= by
      intro e
      subst t
      exact disjoint_left.mp dis xt xl
    exact mem_inter.mpr ⟨xl,mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨tk,ht⟩,xt⟩⟩
  have n:= pencil_cross_bound (R:= {l}) (fun t ht => by rw [mem_singleton.mp ht]; exact lines l hl)
    (Q:= Q.erase k) (fun t ht => lq _ (mem_erase.mp ht).2)
    (disjoint_singleton_left.mpr (fun h => out (mem_erase.mp h).2))
  rw [singleton_biUnion,card_singleton,card_erase_of_mem hk,cq] at n
  have low:= (card_le_card sub).trans n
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
    {S:Point → Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    (four:∀ D:Finset (Finset Point),(∀ l∈D,IsLine A l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25)
    (three:∀ a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    {R:Finset (Finset Point)} (lines:∀ t∈R,IsLine A t) (count:R.card = 5)
    (miss:(A \ R.biUnion id).card = 6) (force:∀ y∈A \ R.biUnion id,R ⊆ S y)
    (budget:∑ t∈R,t.card ≤ 31)
    {l:Finset Point} (hl:l∈R) (sz:l.card = 7)
    {G:Finset (Finset (Finset Point))} (g:G.card = 4) (rg:R∈G)
    (families:∀ Q∈G,(∀ t∈Q,IsLine A t)∧Q.card = 5∧(Q.biUnion id).card = 30)
    (apart:∀ Q∈G,Q ≠ R → Disjoint R Q)
    (force':∀ Q∈G,∀ y∈A \ Q.biUnion id,Q ⊆ S y)
    (short:∀ Q∈G,(l∩(A \ Q.biUnion id)).card ≤ 3)
    {Q:Finset (Finset Point)} (q:Q∈G) (ne:Q ≠ R) (sep:Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (hits:3 ≤ (l∩(A \ Q.biUnion id)).card) :
    (users A S l).card = 9∧users A S l = (A \ R.biUnion id) ∪ ((A \ Q.biUnion id) \ l):= by
  let M:= A \ Q.biUnion id
  let B:= A \ R.biUnion id
  obtain ⟨lq,cq,uq⟩:= families Q q
  have n:M.card = 6:= by
    have sub:Q.biUnion id ⊆ A:= by
      intro x hx
      obtain ⟨t,ht,xt⟩:= mem_biUnion.mp hx
      exact (lq t ht).sub xt
    unfold M
    rw [card_sdiff_of_subset sub,uq]
    have szA:A.card = 36:= h.1
    omega
  have e:(M \ l).card = 3:= by
    have d:= card_sdiff_add_card_inter M l
    rw [inter_comm M l] at d
    have a:= short Q q
    change 3 ≤ (l∩M).card at hits
    change (l∩M).card ≤ 3 at a
    omega
  have inc:= pencil_triple cov cq (force' Q q) (lines l hl) hits
  have good:B ∪ (M \ l) ⊆ users A S l:= by
    refine union_subset (fun y hy => ?_) inc
    exact mem_filter.mpr ⟨(mem_sdiff.mp hy).1,force y hy hl⟩
  have total:(B ∪ (M \ l)).card = 9:= by
    have d:Disjoint B (M \ l):= Disjoint.mono_right sdiff_subset sep
    rw [card_union_of_disjoint d,e]
    change B.card = 6 at miss
    omega
  have upper:(users A S l).card ≤ 9:= by
    by_contra! many
    have few:= (pencil_core h cap cov four three lines count miss force budget hl sz g rg families
      apart many).2 Q (mem_erase.mpr ⟨ne,q⟩)
    have sub:M \ l ⊆ users A S l∩M:= fun _ hx =>
      mem_inter.mpr ⟨inc hx,(mem_sdiff.mp hx).1⟩
    have a:= (card_le_card sub).trans few
    omega
  have eq:= eq_of_subset_of_card_le good (upper.trans_eq total.symm)
  exact ⟨eq ▸ total,eq.symm⟩
theorem pencil_disjoint {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point → Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    (four:∀ D:Finset (Finset Point),(∀ l∈D,IsLine A l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25)
    (three:∀ a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    {R:Finset (Finset Point)} (lines:∀ t∈R,IsLine A t) (count:R.card = 5)
    (miss:(A \ R.biUnion id).card = 6) (force:∀ y∈A \ R.biUnion id,R ⊆ S y)
    (budget:∑ t∈R,t.card ≤ 31)
    {l:Finset Point} (hl:l∈R) (sz:l.card = 7)
    {G:Finset (Finset (Finset Point))} (g:G.card = 4) (rg:R∈G)
    (families:∀ Q∈G,(∀ t∈Q,IsLine A t)∧Q.card = 5∧(Q.biUnion id).card = 30)
    (apart:∀ Q∈G,Q ≠ R → Disjoint R Q)
    (force':∀ Q∈G,∀ y∈A \ Q.biUnion id,Q ⊆ S y)
    (short:∀ Q∈G,(l∩(A \ Q.biUnion id)).card ≤ 3)
    {Q:Finset (Finset Point)} (q:Q∈G) (ne:Q ≠ R) (sep:Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    {k:Finset Point} (hk:k∈Q) (dis:Disjoint k l) :
    (users A S l).card = 9∧users A S l = (A \ R.biUnion id) ∪ ((A \ Q.biUnion id) \ l):= by
  apply pencil_nine h cap cov four three lines count miss force budget hl sz g rg families apart force' short q ne sep
  obtain ⟨lq,cq,_⟩:= families Q q
  have out:l ∉ Q:= fun a => disjoint_left.mp (apart Q q ne) hl a
  have sub:l∩Q.biUnion id ⊆ l∩(Q.erase k).biUnion id:= by
    intro x hx
    obtain ⟨xl,xq⟩:= mem_inter.mp hx
    obtain ⟨t,ht,xt⟩:= mem_biUnion.mp xq
    have tk:t ≠ k:= by
      intro e
      subst t
      exact disjoint_left.mp dis xt xl
    exact mem_inter.mpr ⟨xl,mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨tk,ht⟩,xt⟩⟩
  have n:= pencil_cross_bound (R:= {l}) (fun t ht => by rw [mem_singleton.mp ht]; exact lines l hl)
    (Q:= Q.erase k) (fun t ht => lq _ (mem_erase.mp ht).2)
    (disjoint_singleton_left.mpr (fun h => out (mem_erase.mp h).2))
  rw [singleton_biUnion,card_singleton,card_erase_of_mem hk,cq] at n
  have low:= (card_le_card sub).trans n
  have eq:l∩(A \ Q.biUnion id) = l \ Q.biUnion id:= by
    ext x
    simp only [mem_inter,mem_sdiff]
    have inc:x∈l → x∈A:= fun a => (lines l hl).sub a
    tauto
  rw [eq]
  have z:= card_sdiff_add_card_inter l (Q.biUnion id)
  omega
end
end OMA.S_g_gasca_maeztu_7
end
end
section
namespace OMA.S_g_gasca_maeztu_7.H1Cap
open Finset
open scoped Classical
section
variable {A:Finset Point} {R:Finset (Finset Point)}
theorem reuse (cap:Capped A 7)
    (four:∀ D:Finset (Finset Point),(∀ l∈D,IsLine A l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25)
    (three:∀ a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (lines:∀ t∈R,IsLine A t) (count:R.card = 5)
    (big:(R.biUnion id).card = 30)
    {x:Point} (hx:x∈R.biUnion id)
    {F:Finset (Finset Point)} (cover:IsCover A x F) :
    (F∩R).card ≤ 2∧((F∩R).card = 2 → ((F∩R).biUnion id).card = 14):= by
  let I:= F∩R
  have iR:I ⊆ R:= inter_subset_right
  have iF:I ⊆ F:= inter_subset_left
  have lt:I.card < 5:= by
    rw [← count]
    refine card_lt_card ⟨iR,?_⟩
    intro hi
    obtain ⟨l,hl,xl⟩:= mem_biUnion.mp hx
    have:x∈F.biUnion id:= mem_biUnion.mpr ⟨l,iF (hi hl),xl⟩
    rw [cover.2.2] at this
    exact notMem_erase _ _ this
  have dis:Disjoint (F \ I) (R \ I):= by
    apply disjoint_left.mpr
    intro t ht hr
    exact (mem_sdiff.mp ht).2 (mem_inter.mpr ⟨(mem_sdiff.mp ht).1,(mem_sdiff.mp hr).1⟩)
  have cross:= pencil_cross_bound (fun t ht => cover.2.1 t (mem_sdiff.mp ht).1)
    (fun t ht => lines t (mem_sdiff.mp ht).1) dis
  rw [card_sdiff_of_subset iF,card_sdiff_of_subset iR,cover.1,count] at cross
  have inc:(R.biUnion id).erase x ⊆ I.biUnion id ∪
      ((F \ I).biUnion id∩(R \ I).biUnion id):= by
    intro p hp
    obtain ⟨ne,pr⟩:= mem_erase.mp hp
    by_cases pi:p∈I.biUnion id
    · exact mem_union_left _ pi
    obtain ⟨l,hl,pl⟩:= mem_biUnion.mp pr
    have pf:p∈F.biUnion id:= by
      rw [cover.2.2]
      exact mem_erase.mpr ⟨ne,(lines l hl).sub pl⟩
    obtain ⟨t,ht,pt⟩:= mem_biUnion.mp pf
    exact mem_union_right _ (mem_inter.mpr
      ⟨mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨ht,fun z => pi (mem_biUnion.mpr ⟨t,z,pt⟩)⟩,pt⟩,
       mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨hl,fun z => pi (mem_biUnion.mpr ⟨l,z,pl⟩)⟩,pl⟩⟩)
  have low:= (card_le_card inc).trans (card_union_le ..)
  rw [card_erase_of_mem hx,big] at low
  have il:∀ t∈I,IsLine A t:= fun t ht => lines t (iR ht)
  have max:= four I il (by omega)
  have upper:(I.biUnion id).card ≤ I.card * 7:= by
    apply card_biUnion_le.trans
    simpa using (sum_le_sum (s:= I) (f:= fun t => t.card) (g:= fun _ => 7)
      (fun t ht => (il t ht).le cap))
  change I.card ≤ 2∧(I.card = 2 → (I.biUnion id).card = 14)
  have not3:I.card ≠ 3:= by
    intro n
    have u:(I.biUnion id).card = 21:= by rw [n] at cross upper; omega
    obtain ⟨a,b,c,ab,ac,bc,e⟩:= card_eq_three.mp n
    rw [e] at u il
    simp only [biUnion_insert,singleton_biUnion,id_eq] at u
    have la:= il a (by simp)
    have lb:= il b (by simp)
    have lc:= il c (by simp)
    have ca:= la.le cap
    have cb:= lb.le cap
    have cc:= lc.le cap
    have h1:= card_union_add_card_inter a (b ∪ c)
    have h2:= card_union_add_card_inter b c
    have split:Disjoint a (b ∪ c):= disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    obtain ⟨u1,u2⟩:= disjoint_union_right.mp split
    exact three a b c la lb lc (by omega) (by omega) (by omega) u1 u2
      (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)))
  have not4:I.card ≠ 4:= by intro n; rw [n] at cross; omega
  refine ⟨by omega,?_⟩
  intro n
  rw [n] at cross upper
  omega
end
section
variable {A Z:Finset Point} {G:Finset (Finset (Finset Point))}
theorem ray_meets (g:G.card = 4)
    (families:∀ R∈G,(∀ l∈R,IsLine A l)∧R.card = 5∧(R.biUnion id).card = 30)
    (apart:∀ R∈G,∀ Q∈G,R ≠ Q → Disjoint R Q ∧
      Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core:∀ R∈G,Z ⊆ R.biUnion id)
    {y:Point} (yz:y∈Z)
    {t:Finset Point} (lt':IsLine A t) (ts:t.card = 7) (yt:y∈t)
    (own:t∈G.biUnion id) {R:Finset (Finset Point)}
    (rg:R∈G) (out:t ∉ R) (r:Finset Point) (hr:r∈R) :
    (t∩r).Nonempty:= by
  obtain ⟨Q,qg,tq⟩:= mem_biUnion.mp own
  have rq:R∈G.erase Q:= mem_erase.mpr ⟨fun e => out (e.symm ▸ tq),rg⟩
  let P:= fun D:Finset (Finset Point) => t \ D.biUnion id
  have small {D:Finset (Finset Point)} (ld:∀ a∈D,IsLine A a) (td:t ∉ D) :
      (t∩D.biUnion id).card ≤ D.card:= by
    have s:= pencil_cross_bound (R:= {t}) (fun l h => (mem_singleton.mp h).symm ▸ lt')
      ld (disjoint_singleton_left.mpr td)
    simpa using s
  have low (D) (hd:D∈G.erase Q):2 ≤ (P D).card:= by
    obtain ⟨ne,dg⟩:= mem_erase.mp hd
    have td:t ∉ D:= fun h => disjoint_left.mp (apart D dg Q qg ne).1 h tq
    obtain ⟨ld,c,_⟩:= families D dg
    have s:= small ld td
    have e:= card_sdiff_add_card_inter t (D.biUnion id)
    unfold P
    omega
  have dis:(↑(G.erase Q):Set (Finset (Finset Point))).PairwiseDisjoint P:= by
    intro D hd E he ne
    apply disjoint_left.mpr
    intro p hp hp'
    obtain ⟨pt,pd⟩:= mem_sdiff.mp hp
    exact disjoint_left.mp (apart D (mem_of_mem_erase hd) E (mem_of_mem_erase he) ne).2
      (mem_sdiff.mpr ⟨lt'.sub pt,pd⟩) (mem_sdiff.mpr ⟨lt'.sub pt,(mem_sdiff.mp hp').2⟩)
  have sub:(G.erase Q).biUnion P ⊆ t.erase y:= by
    intro p hp
    obtain ⟨D,hd,hp⟩:= mem_biUnion.mp hp
    obtain ⟨pt,pd⟩:= mem_sdiff.mp hp
    exact mem_erase.mpr ⟨fun e => pd (e.symm ▸ core D (mem_of_mem_erase hd) yz),pt⟩
  have big:= card_le_card sub
  rw [card_biUnion dis,card_erase_of_mem yt,ts] at big
  have rest:= sum_le_sum (s:= (G.erase Q).erase R) (f:= fun _ => 2)
    (g:= fun D => (P D).card) (fun D hd => low D (mem_of_mem_erase hd))
  rw [sum_const,smul_eq_mul,card_erase_of_mem rq,card_erase_of_mem qg,g] at rest
  have eq:= add_sum_erase (G.erase Q) (fun D => (P D).card) rq
  have le:(t \ R.biUnion id).card ≤ 2:= by change (P R).card ≤ 2; omega
  by_contra no
  have inc:t∩R.biUnion id ⊆ t∩(R.erase r).biUnion id:= by
    intro p hp
    obtain ⟨pt,pr⟩:= mem_inter.mp hp
    obtain ⟨a,ha,pa⟩:= mem_biUnion.mp pr
    have ne:a ≠ r:= fun e => no ⟨p,mem_inter.mpr ⟨pt,e ▸ pa⟩⟩
    exact mem_inter.mpr ⟨pt,mem_biUnion.mpr ⟨a,mem_erase.mpr ⟨ne,ha⟩,pa⟩⟩
  obtain ⟨lr,c,_⟩:= families R rg
  have hi:= (card_le_card inc).trans (small (fun a ha => lr a (mem_of_mem_erase ha))
    (fun ht => out (mem_of_mem_erase ht)))
  rw [card_erase_of_mem hr,c] at hi
  have:= card_sdiff_add_card_inter t (R.biUnion id)
  omega
theorem count_other (g:G.card = 4) (apart:∀ R∈G,∀ Q∈G,R ≠ Q →
    Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    {l:Finset Point} (own:l∈G.biUnion id) :
    (G.filter fun R => l ∉ R).card = 3:= by
  obtain ⟨Q,qg,lq⟩:= mem_biUnion.mp own
  have eq:(G.filter fun R => l ∉ R) = G.erase Q:= by
    ext R
    rw [mem_filter,mem_erase]
    constructor
    · rintro ⟨rg,no⟩
      exact ⟨fun e => no (e.symm ▸ lq),rg⟩
    · rintro ⟨ne,rg⟩
      exact ⟨rg,fun lr => disjoint_left.mp (apart R rg Q qg ne).1 lr lq⟩
  rw [eq,card_erase_of_mem qg,g]
end
theorem exceptional
    {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point → Finset (Finset Point)} (cov:∀ x∈A,IsCover A x (S x))
    (four:∀ D:Finset (Finset Point),(∀ l∈D,IsLine A l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25)
    (three:∀ a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    {G:Finset (Finset (Finset Point))} (g:G.card = 4)
    (families:∀ R∈G,(∀ l∈R,IsLine A l)∧R.card = 5∧(R.biUnion id).card = 30)
    (apart:∀ R∈G,∀ Q∈G,R ≠ Q → Disjoint R Q ∧
      Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (force:∀ R∈G,∀ x∈A \ R.biUnion id,R ⊆ S x)
    (priv:∀ R∈G,∀ l∈R,5 ≤ (l \ (R.erase l).biUnion id).card)
    (budget:∀ R∈G,(∑ t∈R,t.card) ≤ 31)
    {Z:Finset Point} (core:∀ R∈G,Z ⊆ R.biUnion id)
    (lim:∀ l,IsLine A l → (l∩Z).card +
      (G.filter fun R => l ∉ R).card * (l.card - 5) ≤ l.card)
    {T:Finset (Finset Point)}
    {y:Point} (yz:y∈Z)
    (rays:∀ l∈T,IsLine A l∧l.card = 7∧y∈l∧l∈G.biUnion id)
    {R:Finset (Finset Point)} (rg:R∈G)
    {l:Finset Point} (lt':l∈T) (lr:l∈R)
    (large:4 ≤ (users A S l∩Z).card) :
    10 ≤ (users A S l).card∧(users A S l∩Z).card + (T \ R).card ≤ 5:= by
  obtain ⟨lines,count,big⟩:= families R rg
  have sub:R.biUnion id ⊆ A:= biUnion_subset.mpr fun t ht => (lines t ht).sub
  have miss:(A \ R.biUnion id).card = 6:= by rw [card_sdiff_of_subset sub,h.1,big]
  have many:10 ≤ (users A S l).card:= by
    have inc:A \ R.biUnion id ∪ (users A S l∩Z) ⊆ users A S l:= by
      intro x hx
      rcases mem_union.mp hx with hx|hx
      · exact mem_filter.mpr ⟨(mem_sdiff.mp hx).1,force R rg x hx lr⟩
      exact (mem_inter.mp hx).1
    have dj:Disjoint (A \ R.biUnion id) (users A S l∩Z) :=
      disjoint_left.mpr fun _ hx hz => (mem_sdiff.mp hx).2 (core R rg (mem_inter.mp hz).2)
    have b:= card_le_card inc
    rw [card_union_of_disjoint dj] at b
    omega
  refine ⟨many,?_⟩
  obtain ⟨r,hr,six,eq,_⟩:= pencil_exception h cap cov four three lines count miss (force R rg)
    (budget R rg) lr (rays l lt').2.1 many
  obtain ⟨ne,rr⟩:= mem_erase.mp hr
  have inc:users A S l∩Z ⊆ r∩Z:= by
    intro x hx
    obtain ⟨xu,xz⟩:= mem_inter.mp hx
    rw [eq] at xu
    obtain ⟨t,ht,xt⟩:= mem_biUnion.mp (core R rg xz)
    have tr:t = r:= by
      by_contra no
      exact (mem_sdiff.mp xu).2 (mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨no,ht⟩,xt⟩)
    exact mem_inter.mpr ⟨tr ▸ xt,xz⟩
  have sz:= card_le_card inc
  have limr:= lim r (lines r rr)
  rw [count_other g apart (mem_biUnion.mpr ⟨R,rg,rr⟩)] at limr
  have five:r.card ≤ 5:= by omega
  have yr:y ∉ r:= by
    intro yr
    have yu:y∈(R.erase r).biUnion id :=
      mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨ne.symm,lr⟩,(rays l lt').2.2.1⟩
    have pos:= card_pos.mpr (show (r∩(R.erase r).biUnion id).Nonempty from
      ⟨y,mem_inter.mpr ⟨yr,yu⟩⟩)
    have:= card_sdiff_add_card_inter r ((R.erase r).biUnion id)
    have:= priv R rg r rr
    omega
  have each (t) (ht:t∈T \ R):∃ p,p∈t∧p∈r \ Z:= by
    obtain ⟨tt,no⟩:= mem_sdiff.mp ht
    obtain ⟨tl,ts,yt,own⟩:= rays t tt
    obtain ⟨p,hp⟩:= ray_meets g families apart core yz tl ts yt own rg no r rr
    obtain ⟨pt,pr⟩:= mem_inter.mp hp
    have limt:= lim t tl
    rw [count_other g apart own,ts] at limt
    have one:(t∩Z).card ≤ 1:= by omega
    refine ⟨p,pt,mem_sdiff.mpr ⟨pr,?_⟩⟩
    intro pz
    have py:= card_le_one.mp one p (mem_inter.mpr ⟨pt,pz⟩) y (mem_inter.mpr ⟨yt,yz⟩)
    exact yr (py ▸ pr)
  choose! f hf using each
  have inj:Set.InjOn f ↑(T \ R):= by
    intro t ht u hu same
    by_contra tu
    obtain ⟨tl,_,yt,_⟩:= rays t (mem_sdiff.mp ht).1
    obtain ⟨ul,_,yu,_⟩:= rays u (mem_sdiff.mp hu).1
    have ptu:f t∈t∩u:= mem_inter.mpr ⟨(hf t ht).1,same.symm ▸ (hf u hu).1⟩
    have py:= card_le_one.mp (tl.overlap ul tu) _ ptu y (mem_inter.mpr ⟨yt,yu⟩)
    exact (mem_sdiff.mp (hf t ht).2).2 (py.symm ▸ yz)
  have size:(T \ R).card ≤ (r \ Z).card:= by
    rw [← card_image_of_injOn inj]
    exact card_le_card (image_subset_iff.mpr fun t ht => (hf t ht).2)
  have:= card_sdiff_add_card_inter r Z
  omega
end OMA.S_g_gasca_maeztu_7.H1Cap
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
def DenseFamily (A:Finset Point) (D:Finset (Finset Point)):Prop :=
  D.card = 5∧(∀ l∈D,IsLine A l)∧(D.biUnion id).card = 30
theorem DenseFamily.sub {A:Finset Point} {D:Finset (Finset Point)}
    (d:DenseFamily A D):D.biUnion id ⊆ A :=
  biUnion_subset.mpr fun l hl => (d.2.1 l hl).sub
theorem rect_product {A:Finset Point} {F:Finset (Finset Point)}
    (lines:∀ l∈F,IsLine A l) :
    ∃ f:Curve,f ≠ 0∧f.totalDegree ≤ F.card ∧
        ∀ p∈A,valAt p f = 0 ↔ p∈F.biUnion id:= by
  have ea:∀ t,IsLine A t → ∃ u,proper u∧t = lineSet A u:= fun _ ht => ht
  choose! u hu using ea
  refine ⟨∏ t∈F,form (u t),
    prod_ne_zero_iff.mpr (fun t ht => form_ne_zero (hu t (lines t ht)).1),?_,?_⟩
  · refine (totalDegree_finsetProd _ _).trans ?_
    simpa using (sum_le_sum (s:= F) (fun t _ => form_degree (u t)))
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
  ∃ q:DSpace 6,valAt x q.val = 1∧∀ y∈Z,y ≠ x → valAt y q.val = 0
theorem row_unique {A Z:Finset Point} {R C:Finset (Finset Point)}
    (rl:∀ a∈R,IsLine A a) (cl:∀ b∈C,IsLine A b)
    (se:Disjoint R C) (zr:Z ⊆ R.biUnion id) (zc:Z ⊆ C.biUnion id)
    (size:R.card * C.card ≤ Z.card) {y:Point} (hy:y∈Z)
    {r t:Finset Point} (hr:r∈R) (ht:t∈R) (yr:y∈r) (yt:y∈t) :
    r = t:= by
  by_contra ne
  obtain ⟨b,hb,yb⟩:= mem_biUnion.mp (zc hy)
  let V:= (R ×ˢ C).erase (r,b)
  let f:= fun z:Finset Point × Finset Point => z.1∩z.2
  have uniq (a) (ha:a∈R) (c) (hc:c∈C):(a∩c).card ≤ 1 :=
    (rl a ha).overlap (cl c hc) (fun eq => disjoint_left.mp se ha (eq.symm ▸ hc))
  have sub:Z ⊆ V.biUnion f:= by
    intro p hp
    by_cases eq:p = y
    · subst p
      exact mem_biUnion.mpr ⟨(t,b),mem_erase.mpr
        ⟨fun e => ne (Prod.mk.inj e).1.symm,mem_product.mpr ⟨ht,hb⟩⟩,mem_inter.mpr ⟨yt,yb⟩⟩
    obtain ⟨a,ha,pa⟩:= mem_biUnion.mp (zr hp)
    obtain ⟨c,hc,pc⟩:= mem_biUnion.mp (zc hp)
    have diff:(a,c) ≠ (r,b):= by
      intro same
      obtain ⟨rfl,rfl⟩:= Prod.mk.inj same
      exact eq (card_le_one.mp (uniq a ha c hc) p (mem_inter.mpr ⟨pa,pc⟩)
        y (mem_inter.mpr ⟨yr,yb⟩))
    exact mem_biUnion.mpr ⟨(a,c),mem_erase.mpr ⟨diff,mem_product.mpr ⟨ha,hc⟩⟩,
      mem_inter.mpr ⟨pa,pc⟩⟩
  have upper (p) (hp:p∈V):(f p).card ≤ 1:= by
    obtain ⟨a,c⟩:= mem_product.mp (mem_erase.mp hp).2
    exact uniq _ a _ c
  have step:= ((size.trans (card_le_card sub)).trans card_biUnion_le).trans
    (sum_le_sum (s:= V) upper)
  rw [sum_const,smul_eq_mul,mul_one] at step
  have pos:= card_pos.mpr (show (R ×ˢ C).Nonempty from ⟨(r,b),mem_product.mpr ⟨hr,hb⟩⟩)
  unfold V at step
  rw [card_erase_of_mem (mem_product.mpr ⟨hr,hb⟩),card_product] at step
  rw [card_product] at pos
  omega
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace FourFam
open Finset
def pattern:Fin 7 → Finset (Fin 6) :=
  ![{0,5},{1,4},{2,3},{3,4},{3,5},{4,5},{0,1,3}]
end FourFam
end
section
namespace FourFam
open Finset
variable {α:Type} [DecidableEq α]
theorem triangle {M a b c:Finset α} (size:M.card = 6)
    (am:a ⊆ M) (bm:b ⊆ M) (cm:c ⊆ M)
    (sa:a.card = 3) (sb:b.card = 3) (sc:c.card = 3)
    (ab:(a∩b).card ≤ 1) (ac:(a∩c).card ≤ 1) (bc:(b∩c).card ≤ 1) :
    (a∩b).card = 1∧(a∩c).card = 1∧(b∩c).card = 1 ∧
    (a∩b∩c).card = 0∧a ∪ b ∪ c = M:= by
  have t:= card_union_add_card_inter a b
  have u:= card_union_add_card_inter (a ∪ b) c
  rw [union_inter_distrib_right] at u
  have v:= card_union_add_card_inter (a∩c) (b∩c)
  have eq:(a∩c)∩(b∩c) = a∩b∩c:= by
    ext x
    simp only [mem_inter]
    tauto
  rw [eq] at v
  have sub:= union_subset (union_subset am bm) cm
  have bound:= card_le_card sub
  exact ⟨by omega,by omega,by omega,by omega,eq_of_subset_of_card_le sub (by omega)⟩
end FourFam
namespace FourFam
end FourFam
namespace FourFam
end FourFam
end
section
namespace FourFam
open Finset
variable {α:Type} [DecidableEq α]
private theorem third_node {a:Finset α} (sa:a.card = 3)
    {x y:α} (hx:x∈a) (hy:y∈a) (ne:x ≠ y) :
    ∃ z,a = {x,y,z}:= by
  have h:y∈a.erase x:= mem_erase.mpr ⟨ne.symm,hy⟩
  obtain ⟨z,e⟩:= card_eq_one.mp (show ((a.erase x).erase y).card = 1 by
    rw [card_erase_of_mem h,card_erase_of_mem hx,sa])
  refine ⟨z,?_⟩
  rw [← e,insert_erase h,insert_erase hx]
theorem label_triangle {M a b c:Finset α} (size:M.card = 6)
    (am:a ⊆ M) (bm:b ⊆ M) (cm:c ⊆ M)
    (sa:a.card = 3) (sb:b.card = 3) (sc:c.card = 3)
    (ab:(a∩b).card ≤ 1) (ac:(a∩c).card ≤ 1) (bc:(b∩c).card ≤ 1) :
    ∃ p:Fin 6 → α,Function.Injective p∧univ.image p = M ∧
      a = ({0,1,3}:Finset (Fin 6)).image p ∧
      b = ({0,2,4}:Finset (Fin 6)).image p ∧
      c = ({1,2,5}:Finset (Fin 6)).image p:= by
  obtain ⟨cab,cac,cbc,empty,cover⟩:= triangle size am bm cm sa sb sc ab ac bc
  obtain ⟨i,hi⟩:= card_pos.mp (show 0 < (a∩b).card by omega)
  obtain ⟨j,hj⟩:= card_pos.mp (show 0 < (a∩c).card by omega)
  obtain ⟨k,hk⟩:= card_pos.mp (show 0 < (b∩c).card by omega)
  obtain ⟨ia,ib⟩:= mem_inter.mp hi
  obtain ⟨ja,jc⟩:= mem_inter.mp hj
  obtain ⟨kb,kc⟩:= mem_inter.mp hk
  have off (x:α) (xa:x∈a) (xb:x∈b) (xc:x∈c):False:= by
    have h:= card_pos.mpr (show (a∩b∩c).Nonempty from
      ⟨x,mem_inter.mpr ⟨mem_inter.mpr ⟨xa,xb⟩,xc⟩⟩)
    omega
  obtain ⟨u,ea⟩:= third_node sa ia ja (fun e => off i ia ib (e.symm ▸ jc))
  obtain ⟨v,eb⟩:= third_node sb ib kb (fun e => off i ia ib (e.symm ▸ kc))
  obtain ⟨w,ec⟩:= third_node sc jc kc (fun e => off j ja (e.symm ▸ kb) jc)
  let p:Fin 6 → α:= ![i,j,k,u,v,w]
  have e:univ.image p = M:= by
    rw [← cover,ea,eb,ec,show (univ:Finset (Fin 6)) = {0,1,2,3,4,5} by decide]
    ext x
    simp only [image_insert,image_singleton,mem_insert,mem_singleton,mem_union]
    change (x = i ∨ x = j ∨ x = k ∨ x = u ∨ x = v ∨ x = w) ↔ _
    tauto
  have inj:Function.Injective p:= by
    have eq:(univ.image p).card = (univ:Finset (Fin 6)).card:= by rw [e,size]; decide
    exact fun _ _ h => card_image_iff.mp eq (mem_univ _) (mem_univ _) h
  refine ⟨p,inj,e,?_,?_,?_⟩
  · rw [ea,image_insert,image_insert,image_singleton]; rfl
  · rw [eb,image_insert,image_insert,image_singleton]; rfl
  · rw [ec,image_insert,image_insert,image_singleton]; rfl
theorem pair_pattern:∀ i j:Fin 6,i ≠ j →
    ¬ ({i,j}:Finset (Fin 6)) ⊆ {0,1,3} →
    ¬ ({i,j}:Finset (Fin 6)) ⊆ {0,2,4} →
    ¬ ({i,j}:Finset (Fin 6)) ⊆ {1,2,5} →
    ∃ k:Fin 7,{i,j} = pattern k∧(3 ≤ k →
      Disjoint (pattern k) {0,1,3} ∨ Disjoint (pattern k) {0,2,4} ∨
      Disjoint (pattern k) {1,2,5}):= by
  decide +kernel
private theorem preserve_node_disjoint {p:Fin 6 → α} (inj:Function.Injective p)
    {u v:Finset (Fin 6)} (d:Disjoint u v) :
    Disjoint (u.image p) (v.image p):= by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,ei⟩:= mem_image.mp hx
  obtain ⟨j,hj,ej⟩:= mem_image.mp hy
  exact disjoint_left.mp d hi ((inj (ei.trans ej.symm)).symm ▸ hj)
theorem ordinary_node {p:Fin 6 → α} (inj:Function.Injective p)
    {M t:Finset α} (all:univ.image p = M) (sz:(t∩M).card = 2)
    (noA:¬ (t∩M) ⊆ ({0,1,3}:Finset (Fin 6)).image p)
    (noB:¬ (t∩M) ⊆ ({0,2,4}:Finset (Fin 6)).image p)
    (noC:¬ (t∩M) ⊆ ({1,2,5}:Finset (Fin 6)).image p) :
    ∃ k:Fin 7,t∩M = (pattern k).image p ∧
      (3 ≤ k → Disjoint (t∩M) (({0,1,3}:Finset (Fin 6)).image p) ∨
        Disjoint (t∩M) (({0,2,4}:Finset (Fin 6)).image p) ∨
        Disjoint (t∩M) (({1,2,5}:Finset (Fin 6)).image p)):= by
  obtain ⟨x,y,ne,e⟩:= card_eq_two.mp sz
  have lift (z) (hz:z∈t∩M):∃ i,p i = z:= by
    have h:= (mem_inter.mp hz).2
    rw [← all] at h
    obtain ⟨i,_,eq⟩:= mem_image.mp h
    exact ⟨i,eq⟩
  obtain ⟨i,ei⟩:= lift x (by rw [e]; simp)
  obtain ⟨j,ej⟩:= lift y (by rw [e]; simp)
  have ij:i ≠ j:= fun eq => ne (ei.symm.trans ((congrArg p eq).trans ej))
  have shape:t∩M = ({i,j}:Finset (Fin 6)).image p:= by
    rw [image_insert,image_singleton,ei,ej,e]
  rw [shape] at noA noB noC
  obtain ⟨k,hk,dis⟩:= pair_pattern i j ij (fun h => noA (image_subset_image h))
    (fun h => noB (image_subset_image h)) (fun h => noC (image_subset_image h))
  rw [hk] at shape
  refine ⟨k,shape,?_⟩
  intro big
  rw [shape]
  rcases dis big with d | d | d
  · exact .inl (preserve_node_disjoint inj d)
  · exact .inr (.inl (preserve_node_disjoint inj d))
  · exact .inr (.inr (preserve_node_disjoint inj d))
theorem normalize_nodes {M:Finset α} {L S:Finset (Finset α)} {active:Finset α → Prop}
    (size:M.card = 6) (many:3 ≤ S.card)
    (sides:∀ s∈S,s ⊆ M∧s.card = 3)
    (different:∀ s∈S,∀ t∈S,s ≠ t → (s∩t).card ≤ 1)
    (distinct:∀ s∈L,∀ t∈L,s ≠ t → (s∩t).card ≤ 1)
    (sizes:∀ t∈L,(t∩M).card = 2 ∨ (t∩M).card = 3)
    (rich:∀ t∈L,(t∩M).card = 3 → t∩M∈S ∧
      ∀ u∈L,u ≠ t → (u∩M).card = 2)
    (avoid:∀ t∈L,(t∩M).card = 2 → ∀ s∈S,¬ (t∩M) ⊆ s)
    (active_pair:∀ t∈L,(t∩M).card = 2 → ∀ s∈S,Disjoint (t∩M) s → active t)
    (active_triple:∀ t∈L,(t∩M).card = 3 → active t) :
    ∃ p:Fin 6 → α,Function.Injective p∧univ.image p = M ∧
      ∃ k:Finset α → Fin 7,Set.InjOn k ↑L ∧
        ∀ t∈L,t∩M = (pattern (k t)).image p∧(3 ≤ k t → active t):= by
  have choose_first:∃ a∈S,∀ t∈L,(t∩M).card = 3 → t∩M = a:= by
    by_cases some:∃ t∈L,(t∩M).card = 3
    · obtain ⟨t,ht,e⟩:= some
      obtain ⟨inS,other⟩:= rich t ht e
      refine ⟨t∩M,inS,?_⟩
      intro u hu sz
      by_cases ut:u = t
      · rw [ut]
      have:= other u hu ut
      omega
    obtain ⟨a,ha⟩:= card_pos.mp (show 0 < S.card by omega)
    exact ⟨a,ha,fun t ht e => (some ⟨t,ht,e⟩).elim⟩
  obtain ⟨a,ha,first⟩:= choose_first
  obtain ⟨b,hb'⟩:= card_pos.mp (show 0 < (S.erase a).card by
    rw [card_erase_of_mem ha]; omega)
  obtain ⟨ba,hb⟩:= mem_erase.mp hb'
  obtain ⟨c,hc'⟩:= card_pos.mp (show 0 < ((S.erase a).erase b).card by
    rw [card_erase_of_mem hb',card_erase_of_mem ha]; omega)
  obtain ⟨cb,hc''⟩:= mem_erase.mp hc'
  obtain ⟨ca,hc⟩:= mem_erase.mp hc''
  obtain ⟨am,sa⟩:= sides a ha
  obtain ⟨bm,sb⟩:= sides b hb
  obtain ⟨cm,sc⟩:= sides c hc
  obtain ⟨p,inj,all,eA,eB,eC⟩:= label_triangle size am bm cm sa sb sc
    (different a ha b hb ba.symm) (different a ha c hc ca.symm) (different b hb c hc cb.symm)
  have code (t) (ht:t∈L) :
      ∃ k:Fin 7,t∩M = (pattern k).image p∧(3 ≤ k → active t):= by
    rcases sizes t ht with pair | triple
    · have notA:= avoid t ht pair a ha
      have notB:= avoid t ht pair b hb
      have notC:= avoid t ht pair c hc
      rw [eA] at notA
      rw [eB] at notB
      rw [eC] at notC
      obtain ⟨k,hk,dis⟩:= ordinary_node inj all pair notA notB notC
      refine ⟨k,hk,?_⟩
      intro big
      rcases dis big with d | d | d
      · exact active_pair t ht pair a ha (by rw [eA]; exact d)
      · exact active_pair t ht pair b hb (by rw [eB]; exact d)
      · exact active_pair t ht pair c hc (by rw [eC]; exact d)
    · refine ⟨6,?_,fun _ => active_triple t ht triple⟩
      rw [first t ht triple,eA]
      rfl
  choose! k hk using code
  refine ⟨p,inj,all,k,?_,hk⟩
  intro u hu v hv eq
  by_contra ne
  have same:u∩M = v∩M:= by rw [(hk u hu).1,eq,(hk v hv).1]
  have sub:u∩M ⊆ u∩v:= by
    intro x hx
    have h:= (mem_inter.mp hx).1
    rw [same] at hx
    exact mem_inter.mpr ⟨h,(mem_inter.mp hx).1⟩
  have bad:= (card_le_card sub).trans (distinct u hu v hv ne)
  rcases sizes u hu with h | h <;> omega
end FourFam
end
section
namespace OMA.S_g_gasca_maeztu_7
open FourFam Finset
open scoped Classical
theorem side_forces_pair {X M:Finset Point} {K:Finset (Finset Point)}
    (gc:IsGC 7 X) (k:DenseFamily X K) (m:M = X \ K.biUnion id)
    {S:Point → Finset (Finset Point)} (cov:∀ x∈X,IsCover X x (S x))
    (force:∀ x∈M,K ⊆ S x)
    {a b:Finset Point} (line:IsLine X a)
    (pair:(a∩M).card = 2) (side:IsLine M b) (three:b.card = 3)
    (dis:Disjoint (a∩M) b):(users X S a∩M).Nonempty:= by
  subst M
  let M:= X \ K.biUnion id
  have sub:M ⊆ X:= sdiff_subset
  have six:M.card = 6:= by unfold M; rw [card_sdiff_of_subset k.sub,gc.1,k.2.2]
  have small:(a∩M ∪ b).card = 5:= by rw [card_union_of_disjoint dis,pair,three]
  obtain ⟨x,hx⟩:= card_pos.mp (show 0 < (M \ (a∩M ∪ b)).card by
    rw [card_sdiff_of_subset (union_subset inter_subset_right side.sub),six,small]; decide)
  obtain ⟨xm,off⟩:= mem_sdiff.mp hx
  obtain ⟨u,hu,eu⟩:= side
  let t:= lineSet X u
  have lineT:IsLine X t:= ⟨u,hu,rfl⟩
  have tb:t∩M = b:= by
    rw [eu]
    ext z
    simp only [t,lineSet,mem_inter,mem_filter]
    have h:z∈M → z∈X:= fun h => sub h
    change (z∈X∧through u z)∧z∈M ↔ z∈M∧through u z
    tauto
  have use:= pencil_triple cov k.1 force lineT (by rw [tb,three])
  have tx:x ∉ t:= fun xt => off (mem_union_right _ (tb ▸ mem_inter.mpr ⟨xt,xm⟩))
  have ts:= (mem_filter.mp (use (mem_sdiff.mpr ⟨xm,tx⟩))).2
  have tk:t ∉ K:= by
    intro h
    have emp:t∩M = ∅:= eq_empty_iff_forall_notMem.mpr fun p hp =>
      (mem_sdiff.mp (mem_inter.mp hp).2).2 (mem_biUnion.mpr ⟨t,h,(mem_inter.mp hp).1⟩)
    rw [tb] at emp
    rw [emp] at three
    contradiction
  have one:(S x \ insert t K).card = 1:= by
    rw [card_sdiff_of_subset (insert_subset ts (force x xm)),card_insert_of_notMem tk,
      k.1,(cov x (sub xm)).1]
  obtain ⟨r,er⟩:= card_eq_one.mp one
  have rs:r∈S x:= (mem_sdiff.mp (show r∈S x \ insert t K by
    rw [er]; exact mem_singleton_self _)).1
  have inc:a∩M ⊆ a∩r:= by
    intro z hz
    obtain ⟨za,zm⟩:= mem_inter.mp hz
    have zs:z∈(S x).biUnion id:= by
      rw [(cov x (sub xm)).2.2]
      exact mem_erase.mpr ⟨fun h => off (mem_union_left _ (h ▸ hz)),sub zm⟩
    obtain ⟨l,hl,zl⟩:= mem_biUnion.mp zs
    have n:l ∉ insert t K:= by
      intro h
      rcases mem_insert.mp h with eq | lk
      · subst l
        exact disjoint_left.mp dis hz (tb ▸ mem_inter.mpr ⟨zl,zm⟩)
      exact (mem_sdiff.mp zm).2 (mem_biUnion.mpr ⟨l,lk,zl⟩)
    have e:= mem_sdiff.mpr ⟨hl,n⟩
    rw [er] at e
    exact mem_inter.mpr ⟨za,mem_singleton.mp e ▸ zl⟩
  have ar:a = r:= by
    by_contra ne
    have bad:= (card_le_card inc).trans (line.overlap ((cov x (sub xm)).2.1 r rs) ne)
    change (a∩M).card = 2 at pair
    omega
  exact ⟨x,mem_inter.mpr ⟨mem_filter.mpr ⟨sub xm,ar.symm ▸ rs⟩,xm⟩⟩
theorem first_three_matching:∀ i j:Fin 7,i < 3 → j < 3 → i ≠ j →
    Disjoint (pattern i) (pattern j):= by decide +kernel
theorem quiet_matching {X M:Finset Point} {K L:Finset (Finset Point)}
    (gc:IsGC 7 X) (k:DenseFamily X K) (m:M = X \ K.biUnion id)
    (many:3 ≤ (M.powerset.filter fun s => IsLine M s∧s.card = 3).card)
    (lines:∀ t∈L,IsLine X t)
    {U:Point → Finset (Finset Point)} (cov:∀ x∈X,IsCover X x (U x))
    (force:∀ x∈M,K ⊆ U x)
    (short:∀ t∈L,(t∩M).card ≤ 3)
    (inactive:∀ t∈L,t.card = 7∧t ∉ K∧¬ (users X U t∩M).Nonempty) :
    L.card ≤ 3∧∀ a∈L,∀ b∈L,a ≠ b → Disjoint (a∩M) (b∩M):= by
  let S:= M.powerset.filter fun s => IsLine M s∧s.card = 3
  have card:M.card = 6:= by rw [m,card_sdiff_of_subset k.sub,gc.1,k.2.2]
  have sub:M ⊆ X:= by rw [m]; exact sdiff_subset
  have sides:∀ s∈S,IsLine M s∧s.card = 3 :=
    fun _ hs => (mem_filter.mp hs).2
  have restrict (t:Finset Point) (ht:t∈L):IsLine M (t∩M):= by
    obtain ⟨u,hu,rfl⟩:= lines t ht
    refine ⟨u,hu,?_⟩
    ext x
    rw [mem_inter,lineSet,lineSet,mem_filter,mem_filter]
    exact ⟨fun a => ⟨a.2,a.1.2⟩,fun a => ⟨⟨sub a.1,a.2⟩,a.1⟩⟩
  have sizes (t) (ht:t∈L):(t∩M).card = 2:= by
    obtain ⟨n,o,z⟩:= inactive t ht
    have h:= short t ht
    have few:(users X U t∩M).card ≤ 1:= by
      rw [not_nonempty_iff_eq_empty.mp z]; decide
    rw [m] at force h few ⊢
    exact (pencil_two gc cov k.2.1 k.1 k.2.2 force (lines t ht) n o h few).1
  have avoid:∀ t∈L,(t∩M).card = 2 → ∀ s∈S,¬ (t∩M) ⊆ s:= by
    intro t ht h s hs incl
    have vs:= sides s hs
    have ne:t∩M ≠ s:= by
      intro eq
      rw [eq,vs.2] at h
      contradiction
    have count:= (restrict t ht).overlap vs.1 ne
    rw [inter_eq_left.mpr incl,h] at count
    contradiction
  obtain ⟨p,hp,_,f,inj,pat⟩:= normalize_nodes (active:= fun t => (users X U t∩M).Nonempty) (S:= S) card many
    (fun s hs => ⟨(sides s hs).1.sub,(sides s hs).2⟩)
    (fun s hs t ht => (sides s hs).1.overlap (sides t ht).1)
    (fun s hs t ht => (lines s hs).overlap (lines t ht))
    (fun t ht => Or.inl (sizes t ht))
    (fun t ht h => by have:= sizes t ht; omega)
    avoid (fun t ht pair s hs d => side_forces_pair gc k m cov force (lines t ht) pair
      (sides s hs).1 (sides s hs).2 d) (fun t ht h => by have:= sizes t ht; omega)
  have lt (t) (ht:t∈L):f t < 3 :=
    lt_of_not_ge fun big => (inactive t ht).2.2 ((pat t ht).2 big)
  constructor
  · have inc:L.image f ⊆ (univ.filter fun i:Fin 7 => i < 3):= by
      intro i hi
      obtain ⟨t,ht,rfl⟩:= mem_image.mp hi
      exact mem_filter.mpr ⟨mem_univ _,lt t ht⟩
    have le:= card_le_card inc
    rw [card_image_of_injOn inj] at le
    exact le.trans (by decide)
  intro a ha b hb ne
  have d:= first_three_matching _ _ (lt a ha) (lt b hb) (fun eq => ne (inj ha hb eq))
  rw [(pat a ha).1,(pat b hb).1]
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,ei⟩:= mem_image.mp hx
  obtain ⟨j,hj,ej⟩:= mem_image.mp hy
  exact disjoint_left.mp d hi ((hp (ei.trans ej.symm)).symm ▸ hj)
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7.H1Cap
open Finset
open scoped Classical
theorem quiet_avoid {X M:Finset Point} {K:Finset (Finset Point)}
    (gc:IsGC 7 X) (k:DenseFamily X K) (m:M = X \ K.biUnion id)
    {S:Point → Finset (Finset Point)} (cov:∀ x∈X,IsCover X x (S x))
    (force:∀ x∈M,K ⊆ S x)
    (short:∀ u,IsLine X u → (u∩M).card ≤ 3)
    {l t:Finset Point} (line:IsLine X l) (lp:(l∩M).card = 2)
    (tp:(t∩M).card = 2) (quiet:¬ (users X S l∩M).Nonempty)
    {p:Point} (pm:p∈M) (pl:p∈l) (pt:p∈t)
    {q:Point} (qm:q∈M) (qu:q∈users X S t):q ∉ l:= by
  intro ql
  obtain ⟨qx,ts⟩:= mem_filter.mp qu
  have cs:= cov q qx
  have off (u) (us:u∈S q):q ∉ u:= by
    intro qu
    have:q∈(S q).biUnion id:= mem_biUnion.mpr ⟨u,us,qu⟩
    rw [cs.2.2] at this
    exact notMem_erase _ _ this
  have sub:M ⊆ X:= by rw [m]; exact sdiff_subset
  have six:M.card = 6:= by rw [m,card_sdiff_of_subset k.sub,gc.1,k.2.2]
  have tk:t ∉ K:= by
    intro h
    rw [m] at pm
    exact (mem_sdiff.mp pm).2 (mem_biUnion.mpr ⟨t,h,pt⟩)
  have one:(S q \ insert t K).card = 1:= by
    rw [card_sdiff_of_subset (insert_subset ts (force q qm)),card_insert_of_notMem tk,k.1,cs.1]
  obtain ⟨r,er⟩:= card_eq_one.mp one
  have rs:r∈S q:= (mem_sdiff.mp (show r∈S q \ insert t K by
    rw [er]; exact mem_singleton_self _)).1
  have inc:M.erase q ⊆ (t∩M) ∪ (r∩M):= by
    intro x hx
    obtain ⟨ne,xm⟩:= mem_erase.mp hx
    by_cases xt:x∈t
    · exact mem_union_left _ (mem_inter.mpr ⟨xt,xm⟩)
    have xs:x∈(S q).biUnion id:= by
      rw [cs.2.2]
      exact mem_erase.mpr ⟨ne,sub xm⟩
    obtain ⟨b,bs,xb⟩:= mem_biUnion.mp xs
    have bk:b ∉ K:= by
      intro h
      rw [m] at xm
      exact (mem_sdiff.mp xm).2 (mem_biUnion.mpr ⟨b,h,xb⟩)
    have br:b∈S q \ insert t K:= mem_sdiff.mpr ⟨bs,fun h =>
      (mem_insert.mp h).elim (fun e => xt (e ▸ xb)) bk⟩
    rw [er] at br
    exact mem_union_right _ (mem_inter.mpr ⟨(mem_singleton.mp br) ▸ xb,xm⟩)
  have size:= card_le_card inc
  rw [card_erase_of_mem qm,six] at size
  have eq:= card_union_add_card_inter (t∩M) (r∩M)
  have lineR:= cs.2.1 r rs
  have small:= short r lineR
  have exact3:(r∩M).card = 3:= by omega
  have dj:Disjoint (t∩M) (r∩M):= disjoint_iff_inter_eq_empty.mpr
    (card_eq_zero.mp (by omega))
  have dis:Disjoint (l∩M) (r∩M):= by
    have pq:p ≠ q:= fun e => off t ts (e ▸ pt)
    have pairs:({p,q}:Finset Point) = l∩M:= by
      apply eq_of_subset_of_card_le
      · exact insert_subset (mem_inter.mpr ⟨pl,pm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨ql,qm⟩))
      simp [lp,pq]
    rw [← pairs]
    apply disjoint_left.mpr
    intro x hx hr
    rcases mem_insert.mp hx with e | e
    · subst x
      exact disjoint_left.mp dj (mem_inter.mpr ⟨pt,pm⟩) hr
    rw [mem_singleton.mp e] at hr
    exact off r rs (mem_inter.mp hr).1
  have side:IsLine M (r∩M):= by
    obtain ⟨u,hu,rfl⟩:= lineR
    refine ⟨u,hu,?_⟩
    ext x
    rw [mem_inter,lineSet,lineSet,mem_filter,mem_filter]
    exact ⟨fun a => ⟨a.2,a.1.2⟩,fun a => ⟨⟨sub a.1,a.2⟩,a.1⟩⟩
  exact quiet (side_forces_pair gc k m cov force line lp side exact3 dis)
end OMA.S_g_gasca_maeztu_7.H1Cap
end
section
namespace OMA.S_g_gasca_maeztu_7.H1Cap
open Finset
open scoped Classical
theorem quiet_block {X M Z:Finset Point} {K R:Finset (Finset Point)}
    (gc:IsGC 7 X) (k:DenseFamily X K) (m:M = X \ K.biUnion id)
    {S:Point → Finset (Finset Point)} (cov:∀ x∈X,IsCover X x (S x))
    (force:∀ x∈M,K ⊆ S x)
    (short:∀ u,IsLine X u → (u∩M).card ≤ 3)
    (rr:DenseFamily X R)
    {l u t r:Finset Point} {y q:Point}
    (ne:l ≠ u) (lr:l∈R) (ur:u∈R)
    (lp:(l∩M).card = 2)
    (tp:(t∩M).card = 2)
    (la:¬ (users X S l∩M).Nonempty)
    (lt':(l∩M∩t).Nonempty)
    (yl:y∈l) (yu:y∈u) (yz:y∈Z)
    (lc:(l∩Z).card ≤ 1)
    (qm:q∈M) (qu:q∈users X S t)
    (line:IsLine X r) (size:r.card = 5) (out:r ∉ R)
    (sub:r ⊆ insert q Z) (cover:r ⊆ R.biUnion id):False:= by
  have ly:∀ x∈r,x∈l → x = y:= by
    intro x xr xl
    rcases mem_insert.mp (sub xr) with e|xz
    · obtain ⟨p,hp⟩:= lt'
      obtain ⟨plm,pt⟩:= mem_inter.mp hp
      obtain ⟨pl,pm⟩:= mem_inter.mp plm
      exact (quiet_avoid gc k m cov force short (rr.2.1 l lr) lp tp la pm pl pt qm qu (e ▸ xl)).elim
    exact card_le_one.mp lc x (mem_inter.mpr ⟨xl,xz⟩) y (mem_inter.mpr ⟨yl,yz⟩)
  have sub':r ⊆ (R.erase l).biUnion id:= by
    intro x hx
    obtain ⟨a,ha,xa⟩:= mem_biUnion.mp (cover hx)
    by_cases e:a = l
    · have xy:= ly x hx (e ▸ xa)
      exact mem_biUnion.mpr ⟨u,mem_erase.mpr ⟨ne.symm,ur⟩,xy.symm ▸ yu⟩
    exact mem_biUnion.mpr ⟨a,mem_erase.mpr ⟨e,ha⟩,xa⟩
  have b:= pencil_cross_bound (R:= {r}) (fun v hv => (mem_singleton.mp hv).symm ▸ line)
    (Q:= R.erase l) (fun a ha => rr.2.1 _ (mem_erase.mp ha).2)
    (disjoint_singleton_left.mpr (fun hr => out (mem_erase.mp hr).2))
  rw [singleton_biUnion,card_singleton,card_erase_of_mem lr,rr.1,id_eq,
    inter_eq_left.mpr sub',size] at b
  omega
end OMA.S_g_gasca_maeztu_7.H1Cap
end
section
namespace OMA.S_g_gasca_maeztu_7.H1Cap
open Finset
open scoped Classical
section
variable {A Z:Finset Point} {G:Finset (Finset (Finset Point))}
theorem outside_simple (g:G.card = 4)
    (families:∀ R∈G,(∀ l∈R,IsLine A l)∧R.card = 5∧(R.biUnion id).card = 30)
    (apart:∀ R∈G,∀ Q∈G,R ≠ Q → Disjoint R Q ∧
      Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core:∀ R∈G,Z ⊆ R.biUnion id)
    {y:Point} (yz:y∈Z)
    {t:Finset Point} (lt':IsLine A t) (ts:t.card = 7) (yt:y∈t)
    (own:t∈G.biUnion id) {R:Finset (Finset Point)}
    (rg:R∈G) (out:t ∉ R) (l:Finset Point) (hl:l∈R) (yl:y∈l)
    (k:Finset Point) (hk:k∈R) (yk:y∈k):l = k:= by
  obtain ⟨Q,qg,tq⟩:= mem_biUnion.mp own
  have rq:R∈G.erase Q:= mem_erase.mpr ⟨fun e => out (e.symm ▸ tq),rg⟩
  let P:= fun D:Finset (Finset Point) => t \ D.biUnion id
  have small {D:Finset (Finset Point)} (ld:∀ a∈D,IsLine A a) (td:t ∉ D) :
      (t∩D.biUnion id).card ≤ D.card:= by
    have s:= pencil_cross_bound (R:= {t}) (fun l h => (mem_singleton.mp h).symm ▸ lt')
      ld (disjoint_singleton_left.mpr td)
    simpa using s
  have low (D) (hd:D∈G.erase Q):2 ≤ (P D).card:= by
    obtain ⟨ne,dg⟩:= mem_erase.mp hd
    have td:t ∉ D:= fun h => disjoint_left.mp (apart D dg Q qg ne).1 h tq
    obtain ⟨ld,c,_⟩:= families D dg
    have s:= small ld td
    have e:= card_sdiff_add_card_inter t (D.biUnion id)
    unfold P
    omega
  have dis:(↑(G.erase Q):Set (Finset (Finset Point))).PairwiseDisjoint P:= by
    intro D hd E he ne
    apply disjoint_left.mpr
    intro p hp hp'
    obtain ⟨pt,pd⟩:= mem_sdiff.mp hp
    exact disjoint_left.mp (apart D (mem_of_mem_erase hd) E (mem_of_mem_erase he) ne).2
      (mem_sdiff.mpr ⟨lt'.sub pt,pd⟩) (mem_sdiff.mpr ⟨lt'.sub pt,(mem_sdiff.mp hp').2⟩)
  have sub:(G.erase Q).biUnion P ⊆ t.erase y:= by
    intro p hp
    obtain ⟨D,hd,hp⟩:= mem_biUnion.mp hp
    obtain ⟨pt,pd⟩:= mem_sdiff.mp hp
    exact mem_erase.mpr ⟨fun e => pd (e.symm ▸ core D (mem_of_mem_erase hd) yz),pt⟩
  have big:= card_le_card sub
  rw [card_biUnion dis,card_erase_of_mem yt,ts] at big
  have rest:= sum_le_sum (s:= (G.erase Q).erase R) (f:= fun _ => 2)
    (g:= fun D => (P D).card) (fun D hd => low D (mem_of_mem_erase hd))
  rw [sum_const,smul_eq_mul,card_erase_of_mem rq,card_erase_of_mem qg,g] at rest
  have eq:= add_sum_erase (G.erase Q) (fun D => (P D).card) rq
  have le:(t \ R.biUnion id).card ≤ 2:= by change (P R).card ≤ 2; omega
  by_contra no
  have inc:t∩R.biUnion id ⊆ t∩(R.erase l).biUnion id:= by
    intro p hp
    obtain ⟨pt,pr⟩:= mem_inter.mp hp
    obtain ⟨a,ha,pa⟩:= mem_biUnion.mp pr
    by_cases al:a = l
    · subst a
      have one:= lt'.overlap ((families R rg).1 l hl) (fun e => out (e.symm ▸ hl))
      have py:= card_le_one.mp one p (mem_inter.mpr ⟨pt,pa⟩) y (mem_inter.mpr ⟨yt,yl⟩)
      exact mem_inter.mpr ⟨pt,mem_biUnion.mpr ⟨k,mem_erase.mpr ⟨fun e => no e.symm,hk⟩,py.symm ▸ yk⟩⟩
    exact mem_inter.mpr ⟨pt,mem_biUnion.mpr ⟨a,mem_erase.mpr ⟨al,ha⟩,pa⟩⟩
  obtain ⟨lr,c,_⟩:= families R rg
  have hi:= (card_le_card inc).trans (small (fun a ha => lr a (mem_of_mem_erase ha))
    (fun ht => out (mem_of_mem_erase ht)))
  rw [card_erase_of_mem hl,c] at hi
  have:= card_sdiff_add_card_inter t (R.biUnion id)
  omega
end
end OMA.S_g_gasca_maeztu_7.H1Cap
end
section
namespace OMA.S_g_gasca_maeztu_7.H3Cap
open Finset H1Cap
open scoped Classical
abbrev Row:= Finset Point
abbrev Family:= Finset Row
structure Frame (A Z:Row) (G:Finset Family) (T:Family) (S:Point → Family):Prop where
  gc:IsGC 7 A
  cap:Capped A 7
  cov:∀ x∈A,IsCover A x (S x)
  four:∀ D:Family,(∀ l∈D,IsLine A l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25
  three:∀ a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c
  g:G.card = 4
  fam:∀ R∈G,DenseFamily A R
  apart:∀ R∈G,∀ Q∈G,R ≠ Q → Disjoint R Q ∧
      Disjoint (A \ R.biUnion id) (A \ Q.biUnion id)
  force:∀ R∈G,∀ x∈A \ R.biUnion id,R ⊆ S x
  priv:∀ R∈G,∀ l∈R,5 ≤ (l \ (R.erase l).biUnion id).card
  budget:∀ R∈G,(∑ t∈R,t.card) ≤ 31
  core:∀ R∈G,Z ⊆ R.biUnion id
  lim:∀ l,IsLine A l → (l∩Z).card +
      (G.filter fun R => l ∉ R).card * (l.card - 5) ≤ l.card
  seven:∀ l∈T,IsLine A l∧l.card = 7∧l∈G.biUnion id
  complete:∀ x∈A,(∀ R∈G,x∈R.biUnion id) → x∈Z
  sides:∀ R∈G,3 ≤ ((A \ R.biUnion id).powerset.filter
      fun s => IsLine (A \ R.biUnion id) s∧s.card = 3).card
  short:∀ R∈G,∀ t,IsLine A t → (t∩(A \ R.biUnion id)).card ≤ 3
noncomputable def cost (A Z:Row) (S:Point → Family) (l:Row):ℕ :=
  (users A S l∩Z).card
def quiet (A:Row) (G:Finset Family) (S:Point → Family) (l:Row):Prop :=
  ∀ R∈G,l ∉ R → ¬ (users A S l∩(A \ R.biUnion id)).Nonempty
variable {A Z:Row} {G:Finset Family} {T:Family} {S:Point → Family}
    {l t u:Row} {R Q:Family}
namespace Frame
variable (d:Frame A Z G T S)
include d
theorem families (R) (rg:R∈G) :
    (∀ l∈R,IsLine A l)∧R.card = 5∧(R.biUnion id).card = 30:= by
  obtain ⟨count,lines,big⟩:= d.fam R rg
  exact ⟨lines,count,big⟩
theorem miss (R) (rg:R∈G):(A \ R.biUnion id).card = 6:= by
  rw [card_sdiff_of_subset (d.fam R rg).sub,d.gc.1,(d.fam R rg).2.2]
theorem thin (lt':l∈T):(l∩Z).card ≤ 1:= by
  obtain ⟨ll,ls,lg⟩:= d.seven l lt'
  have:= d.lim l ll
  rw [count_other d.g d.apart lg,ls] at this
  omega
theorem union_users (rg:R∈G) (lr:l∈R) :
    (A \ R.biUnion id) ∪ (users A S l∩Z) ⊆ users A S l ∧
    ((A \ R.biUnion id) ∪ (users A S l∩Z)).card = cost A Z S l + 6:= by
  have dj:Disjoint (A \ R.biUnion id) (users A S l∩Z) :=
    disjoint_left.mpr fun _ hx hz => (mem_sdiff.mp hx).2 (d.core R rg (mem_inter.mp hz).2)
  refine ⟨?_,by rw [card_union_of_disjoint dj,d.miss R rg];exact add_comm ..⟩
  intro x hx
  rcases mem_union.mp hx with hx|hx
  · exact mem_filter.mpr ⟨(mem_sdiff.mp hx).1,d.force R rg x hx lr⟩
  exact (mem_inter.mp hx).1
theorem major (rg:R∈G) (lr:l∈R) :
    cost A Z S l + 6 ≤ (users A S l).card:= by
  rw [← (d.union_users rg lr).2]
  exact card_le_card (d.union_users rg lr).1
theorem cost_le (lt':l∈T):cost A Z S l ≤ 5:= by
  obtain ⟨ll,ls,lg⟩:= d.seven l lt'
  obtain ⟨R,rg,lr⟩:= mem_biUnion.mp lg
  have b:= d.major rg lr
  by_contra! ge
  have:= pencil_many d.gc d.cap d.cov d.four d.three ll ls (by omega)
  omega
theorem full_quiet (lt':l∈T)
    (full:(users A S l).card ≤ cost A Z S l + 6):quiet A G S l:= by
  obtain ⟨R,rg,lr⟩:= mem_biUnion.mp (d.seven l lt').2.2
  obtain ⟨sub,eq⟩:= d.union_users rg lr
  have e:= eq_of_subset_of_card_le sub (by rw [eq]; exact full)
  intro Q qg lq
  rintro ⟨x,hx⟩
  obtain ⟨xu,xq⟩:= mem_inter.mp hx
  rw [← e] at xu
  rcases mem_union.mp xu with xr|xz
  · exact disjoint_left.mp (d.apart R rg Q qg (fun e => lq (e ▸ lr))).2 xr xq
  exact (mem_sdiff.mp xq).2 (d.core Q qg (mem_inter.mp xz).2)
theorem five_quiet (lt':l∈T) (five:5 ≤ cost A Z S l):quiet A G S l:= by
  obtain ⟨ll,ls,lg⟩:= d.seven l lt'
  obtain ⟨R,rg,lr⟩:= mem_biUnion.mp lg
  have b:= d.major rg lr
  have:= pencil_many d.gc d.cap d.cov d.four d.three ll ls (by omega)
  exact d.full_quiet lt' (by omega)
theorem heavy_meets (lt':l∈T) (ge:4 ≤ cost A Z S l)
    (tt:t∈T):(l∩t).Nonempty:= by
  obtain ⟨ll,ls,lg⟩:= d.seven l lt'
  obtain ⟨R,rg,lr⟩:= mem_biUnion.mp lg
  obtain ⟨Q,qg,tq⟩:= mem_biUnion.mp (d.seven t tt).2.2
  obtain ⟨count,lines,_⟩:= d.fam R rg
  have b:= d.major rg lr
  have hit:= pencil_global d.gc d.cap d.cov d.four d.three lines count (d.miss R rg)
    (d.force R rg) (d.budget R rg) lr ls d.g rg d.families
    (fun E eg er => (d.apart R rg E eg er.symm).1) d.force
    (fun E eg => d.short E eg l ll) (by omega) Q qg t tq (fun _ => (d.seven t tt).2.1)
  obtain ⟨p,pt,pl⟩:= not_disjoint_iff.mp hit
  exact ⟨p,mem_inter.mpr ⟨pl,pt⟩⟩
theorem quiet_at (lt':l∈T) (no:quiet A G S l) (tt:t∈T) (ne:l ≠ t)
    {p:Point} (pl:p∈l) (pt:p∈t)
    (qg:Q∈G) (pm:p∈A \ Q.biUnion id) :
    (users A S t∩(A \ Q.biUnion id)).Nonempty:= by
  by_contra no'
  have lq:l ∉ Q:= fun h => (mem_sdiff.mp pm).2 (mem_biUnion.mpr ⟨l,h,pl⟩)
  have tq:t ∉ Q:= fun h => (mem_sdiff.mp pm).2 (mem_biUnion.mpr ⟨t,h,pt⟩)
  let V:Family:= {l,t}
  have sub:V ⊆ T:= insert_subset lt' (singleton_subset_iff.mpr tt)
  have quietV (a) (av:a∈V):a.card = 7∧a ∉ Q ∧
      ¬ (users A S a∩(A \ Q.biUnion id)).Nonempty:= by
    refine ⟨(d.seven a (sub av)).2.1,?_⟩
    rcases mem_insert.mp av with e|e
    · subst a; exact ⟨lq,no Q qg lq⟩
    · rw [mem_singleton.mp e]; exact ⟨tq,no'⟩
  have matchQ:= quiet_matching (L:= V) d.gc (d.fam Q qg) rfl (d.sides Q qg)
    (fun a av => (d.seven a (sub av)).1) d.cov (d.force Q qg)
    (fun a av => d.short Q qg a (d.seven a (sub av)).1) quietV
  exact disjoint_left.mp (matchQ.2 l (by simp [V]) t (by simp [V]) ne)
    (mem_inter.mpr ⟨pl,pm⟩) (mem_inter.mpr ⟨pt,pm⟩)
theorem quiet_hit (lt':l∈T) (no:quiet A G S l) (tt:t∈T)
    (no':quiet A G S t) (ne:l ≠ t)
    {p:Point} (pl:p∈l) (pt:p∈t):p∈Z:= by
  have pa:= (d.seven l lt').1.sub pl
  refine d.complete p pa ?_
  intro Q qg
  by_contra miss
  exact no' Q qg (fun tq => miss (mem_biUnion.mpr ⟨t,tq,pt⟩))
    (d.quiet_at lt' no tt ne pl pt qg (mem_sdiff.mpr ⟨pa,miss⟩))
end Frame
end OMA.S_g_gasca_maeztu_7.H3Cap
end
section
namespace OMA.S_g_gasca_maeztu_7.H3Cap
open Finset H1Cap
open scoped Classical
variable {A Z:Row} {G:Finset Family} {T:Family} {S:Point → Family}
    {l t u:Row} {R Q:Family}
namespace Frame
variable (d:Frame A Z G T S)
include d
theorem large_unique (lt':l∈T) (la:10 ≤ (users A S l).card)
    (tt:t∈T) (ta:10 ≤ (users A S t).card)
    (rg:R∈G) (lr:l∈R) (tr:t∈R):l = t:= by
  obtain ⟨lines,count,big⟩:= d.families R rg
  exact (pencil_unique d.gc d.cap d.cov d.four d.three lines count (d.miss R rg)
    (d.force R rg) (d.budget R rg) lr (d.seven l lt').2.1 tr (d.seven t tt).2.1
    (fun x hx => reuse d.cap d.four d.three lines count big hx (d.cov x ((d.fam R rg).sub hx)))
    la ta).symm
theorem five_no_ray (lt':l∈T) (large:5 ≤ cost A Z S l)
    (rg:R∈G) (lr:l∈R) (tt:t∈T) (out:t ∉ R)
    {y:Point} (yz:y∈Z) (yl:y∈l) (yt:y∈t):False:= by
  let V:Family:= {l,t}
  have ray (k) (kv:k∈V):IsLine A k∧k.card = 7∧y∈k∧k∈G.biUnion id:= by
    rcases mem_insert.mp kv with e | e
    · subst k
      have s:= d.seven l lt'
      exact ⟨s.1,s.2.1,yl,s.2.2⟩
    · rw [mem_singleton.mp e]
      have s:= d.seven t tt
      exact ⟨s.1,s.2.1,yt,s.2.2⟩
  have lo:= card_pos.mpr (show (V \ R).Nonempty from ⟨t,mem_sdiff.mpr ⟨by simp [V],out⟩⟩)
  unfold cost at large
  have:= (exceptional d.gc d.cap d.cov d.four d.three d.g d.families d.apart
    d.force d.priv d.budget d.core d.lim yz ray rg (by simp [V]:l∈V) lr (by omega)).2
  omega
theorem quiet_sibling (lt':l∈T) (five:5 ≤ cost A Z S l)
    (rg:R∈G) (lr:l∈R) (tt:t∈T) (ne:l ≠ t)
    (no:quiet A G S t):t∈R∧∃ y∈Z,y∈l∧y∈t:= by
  obtain ⟨y,hy⟩:= d.heavy_meets lt' (by omega) tt
  obtain ⟨yl,yt⟩:= mem_inter.mp hy
  have yz:= d.quiet_hit lt' (d.five_quiet lt' five) tt no ne yl yt
  exact ⟨Classical.byContradiction fun out => d.five_no_ray lt' five rg lr tt out yz yl yt,y,yz,yl,yt⟩
theorem private_row (tt:t∈T) (ge:4 ≤ cost A Z S t) (qg:Q∈G) (tq:t∈Q)
    {q:Point} (qu:q∈users A S t) (qc:q∈Q.biUnion id) (qz:q ∉ Z) :
    ∃ r∈Q,r.card = 5∧r = insert q (users A S t∩Z):= by
  obtain ⟨lines,count,_⟩:= d.families Q qg
  have low:= d.major qg tq
  obtain ⟨r,hr,six,eq,_⟩:= pencil_exception d.gc d.cap d.cov d.four d.three lines count
    (d.miss Q qg) (d.force Q qg) (d.budget Q qg) tq (d.seven t tt).2.1 (by omega)
  have rr:= (mem_erase.mp hr).2
  have inc (x) (xu:x∈users A S t) (xc:x∈Q.biUnion id):x∈r:= by
    rw [eq] at xu
    obtain ⟨s,hs,xs⟩:= mem_biUnion.mp xc
    have sr:s = r:= by
      by_contra no
      exact (mem_sdiff.mp xu).2 (mem_biUnion.mpr ⟨s,mem_erase.mpr ⟨no,hs⟩,xs⟩)
    exact sr ▸ xs
  have sub:users A S t∩Z ⊆ r∩Z:= by
    intro x hx
    obtain ⟨xu,xz⟩:= mem_inter.mp hx
    exact mem_inter.mpr ⟨inc x xu (d.core Q qg xz),xz⟩
  have sz:= card_le_card sub
  have limr:= d.lim r (lines r rr)
  rw [count_other d.g d.apart (mem_biUnion.mpr ⟨Q,qg,rr⟩)] at limr
  unfold cost at ge
  have five:r.card ≤ 5:= by omega
  have cover:insert q (users A S t∩Z) ⊆ r :=
    insert_subset (inc q qu qc) (sub.trans inter_subset_left)
  have card:5 ≤ (insert q (users A S t∩Z)).card:= by
    rw [card_insert_of_notMem (fun h => qz (mem_inter.mp h).2)]
    omega
  have:= card_le_card cover
  exact ⟨r,rr,by omega,(eq_of_subset_of_card_le cover (by omega)).symm⟩
theorem thin_trace (lt':l∈T) (rg:R∈G) (no:l ∉ R)
    (few:(users A S l∩(A \ R.biUnion id)).card ≤ 1) :
    (l∩(A \ R.biUnion id)).card = 2:= by
  obtain ⟨lines,count,big⟩:= d.families R rg
  obtain ⟨ll,ls,_⟩:= d.seven l lt'
  exact (pencil_two d.gc d.cov lines count big (d.force R rg) ll ls no
    (d.short R rg l ll) few).1
theorem far_user (tt:t∈T) (ge:4 ≤ cost A Z S t) (qg:Q∈G) (out:t ∉ Q) :
    (users A S t∩(A \ Q.biUnion id)).card ≤ 1:= by
  obtain ⟨tl,ts,own⟩:= d.seven t tt
  obtain ⟨R,rg,tr⟩:= mem_biUnion.mp own
  have low:= d.major rg tr
  have p:= (pencil_core d.gc d.cap d.cov d.four d.three (d.fam R rg).2.1
    (d.fam R rg).1 (d.miss R rg) (d.force R rg) (d.budget R rg) tr ts d.g rg
    d.families (fun E eg er => (d.apart R rg E eg er.symm).1) (by omega)).2
  exact p Q (mem_erase.mpr ⟨fun e => out (e.symm ▸ tr),qg⟩)
theorem blocked (lt':l∈T) (no:quiet A G S l) (rg:R∈G) (lr:l∈R)
    (ur:u∈R) (ne:l ≠ u) {y:Point} (yz:y∈Z) (yl:y∈l) (yu:y∈u)
    (tt:t∈T) (out:t ∉ R):cost A Z S t ≤ 3:= by
  by_contra! ge
  obtain ⟨tl,ts,own⟩:= d.seven t tt
  obtain ⟨D,dg,td⟩:= mem_biUnion.mp own
  obtain ⟨p,hp⟩:= d.heavy_meets tt ge lt'
  obtain ⟨pt,pl⟩:= mem_inter.mp hp
  have pa:= tl.sub pt
  have pz:p ∉ Z:= by
    intro pz
    have py:= card_le_one.mp (d.thin lt') _ (mem_inter.mpr ⟨pl,pz⟩) y (mem_inter.mpr ⟨yl,yz⟩)
    exact ne (outside_simple d.g d.families d.apart d.core yz tl ts (py ▸ pt) own rg out l lr yl u ur yu)
  obtain ⟨Q,qg,pm⟩:∃ Q∈G,p∈A \ Q.biUnion id:= by
    by_contra! none
    exact pz (d.complete p pa fun Q qg => by
      by_contra no
      exact none Q qg (mem_sdiff.mpr ⟨pa,no⟩))
  have lq:l ∉ Q:= fun h => (mem_sdiff.mp pm).2 (mem_biUnion.mpr ⟨l,h,pl⟩)
  have tq:t ∉ Q:= fun h => (mem_sdiff.mp pm).2 (mem_biUnion.mpr ⟨t,h,pt⟩)
  obtain ⟨q,hq⟩:= d.quiet_at lt' no tt (fun e => out (e ▸ lr)) pl pt qg pm
  obtain ⟨qu,qm⟩:= mem_inter.mp hq
  have qz:q ∉ Z:= fun h => (mem_sdiff.mp qm).2 (d.core Q qg h)
  have covered (E) (eg:E∈G) (neq:E ≠ Q):q∈E.biUnion id:= by
    by_contra miss
    exact disjoint_left.mp (d.apart E eg Q qg neq).2
      (mem_sdiff.mpr ⟨(mem_sdiff.mp qm).1,miss⟩) qm
  have qc:= covered D dg (fun e => tq (e ▸ td))
  have qr:= covered R rg (fun e => lq (e ▸ lr))
  obtain ⟨r,rd,rs,eq⟩:= d.private_row tt ge dg td qu qc qz
  have re:r ∉ R:= fun h => disjoint_left.mp
    (d.apart D dg R rg (fun e => out (e ▸ td))).1 rd h
  have inc:r ⊆ insert q Z:= by rw [eq]; exact insert_subset_insert q inter_subset_right
  have pair:= d.thin_trace lt' qg lq (by
    rw [not_nonempty_iff_eq_empty.mp (no Q qg lq)]
    decide)
  have pair':= d.thin_trace tt qg tq (d.far_user tt ge qg tq)
  exact quiet_block d.gc (d.fam Q qg) rfl d.cov (d.force Q qg) (d.short Q qg) (d.fam R rg)
    ne lr ur pair pair' (no Q qg lq) ⟨p,mem_inter.mpr ⟨mem_inter.mpr ⟨pl,pm⟩,pt⟩⟩
    yl yu yz (d.thin lt') qm qu ((d.fam D dg).2.1 _ rd) rs re inc
    (inc.trans (insert_subset qr (d.core R rg)))
end Frame
end OMA.S_g_gasca_maeztu_7.H3Cap
end
section
namespace OMA.S_g_gasca_maeztu_7.H3Cap
open Finset H1Cap
open scoped Classical
variable {A Z:Row} {G:Finset Family} {T:Family} {S:Point → Family}
    {l t u:Row} {R Q:Family}
namespace Frame
variable (d:Frame A Z G T S)
include d
theorem large_bound:(T.filter fun l => 10 ≤ (users A S l).card).card ≤ min T.card 4:= by
  let B:= T.filter fun l => 10 ≤ (users A S l).card
  have single (R) (rg:R∈G):(B∩R).card ≤ 1:= by
    apply card_le_one.mpr
    intro l hl k hk
    obtain ⟨bl,lr⟩:= mem_inter.mp hl
    obtain ⟨bk,kr⟩:= mem_inter.mp hk
    obtain ⟨lt',cl⟩:= mem_filter.mp bl
    obtain ⟨kt,ck⟩:= mem_filter.mp bk
    exact d.large_unique lt' cl kt ck rg lr kr
  refine le_min (card_le_card (filter_subset _ _)) ?_
  have inc:B ⊆ G.biUnion (fun R => B∩R):= by
    intro l bl
    obtain ⟨R,rg,lr⟩:= mem_biUnion.mp (d.seven l (mem_filter.mp bl).1).2.2
    exact mem_biUnion.mpr ⟨R,rg,mem_inter.mpr ⟨bl,lr⟩⟩
  exact (card_le_card inc).trans (card_biUnion_le.trans
    ((sum_le_sum single).trans (by simp [d.g])))
theorem high (lt':l∈T) (ge:4 ≤ cost A Z S l):10 ≤ (users A S l).card:= by
  obtain ⟨R,rg,lr⟩:= mem_biUnion.mp (d.seven l lt').2.2
  have:= d.major rg lr
  omega
theorem pair_cost (lt':l∈T) (five:5 ≤ cost A Z S l)
    (ut:u∈T) (ne:l ≠ u) (no:quiet A G S u)
    (tt:t∈T) (diff:l ≠ t):cost A Z S t ≤ 3:= by
  obtain ⟨R,rg,lr⟩:= mem_biUnion.mp (d.seven l lt').2.2
  obtain ⟨ur,y,yz,yl,yu⟩:= d.quiet_sibling lt' five rg lr ut ne no
  by_cases tr:t∈R
  · by_contra! ge
    exact diff (d.large_unique lt' (d.high lt' (by omega)) tt (d.high tt ge) rg lr tr)
  exact d.blocked lt' (d.five_quiet lt' five) rg lr ur ne yz yl yu tt tr
theorem aggregate :
    (∑ l∈T,cost A Z S l) ≤ 3 * T.card + min T.card 4 ∨
    (∑ l∈T,cost A Z S l) ≤ 3 * T.card + 2 ∨
    (∑ l∈T,cost A Z S l) ≤ 2 * T.card + 2 * min T.card 4 + 1:= by
  let U:= fun l => 10 ≤ (users A S l).card
  have large:(T.filter fun l => U l).card ≤ min T.card 4:= d.large_bound
  by_cases big:∃ l∈T,5 ≤ cost A Z S l
  · obtain ⟨a,at',five⟩:= big
    have first:= d.cost_le at'
    have hi:U a:= d.high at' (by omega)
    have ext (b) (hb:b∈T.erase a):a ≠ b:= (mem_erase.mp hb).1.symm
    have eq:= add_sum_erase T (cost A Z S) at'
    have n:= card_pos.mpr (show T.Nonempty from ⟨a,at'⟩)
    right
    by_cases other:∃ u∈T.erase a,quiet A G S u
    · left
      obtain ⟨u,hu,no⟩:= other
      have low (b) (hb:b∈T.erase a):= d.pair_cost at' five (mem_of_mem_erase hu) (ext u hu) no (mem_of_mem_erase hb) (ext b hb)
      have sum:= sum_le_sum (s:= T.erase a) (f:= cost A Z S) (g:= fun _ => 3)
        low
      rw [sum_const,smul_eq_mul,card_erase_of_mem at'] at sum
      omega
    right
    have le (b) (hb:b∈T.erase a) :
        cost A Z S b ≤ 2 + (if U b then 2 else 0):= by
      have bt:= mem_of_mem_erase hb
      have nq:¬ quiet A G S b:= fun h => other ⟨b,hb,h⟩
      have small:cost A Z S b < 5:= lt_of_not_ge (fun ge => nq (d.five_quiet bt ge))
      by_cases ub:U b
      · rw [if_pos ub]; omega
      rw [if_neg ub]
      have heavy:cost A Z S b + 6 < (users A S b).card :=
        lt_of_not_ge (fun le => nq (d.full_quiet bt le))
      change ¬ 10 ≤ (users A S b).card at ub
      omega
    have sum:= sum_le_sum le
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
      card_erase_of_mem at',filter_erase,card_erase_of_mem (mem_filter.mpr ⟨at',hi⟩)] at sum
    change (∑ b∈T.erase a,cost A Z S b) ≤ (T.card - 1) * 2 + ((T.filter fun l => U l).card - 1) * 2 at sum
    have pc:= card_pos.mpr (show (T.filter fun l => U l).Nonempty from ⟨a,mem_filter.mpr ⟨at',hi⟩⟩)
    omega
  left
  have le (l) (lt':l∈T):cost A Z S l ≤ 3 + (if U l then 1 else 0):= by
    have sm:cost A Z S l < 5:= lt_of_not_ge (fun h => big ⟨l,lt',h⟩)
    by_cases ge:4 ≤ cost A Z S l
    · rw [if_pos (show U l from d.high lt' ge)]
      omega
    omega
  have sum:= sum_le_sum le
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at sum
  change (∑ l∈T,cost A Z S l) ≤ T.card * 3 + (T.filter fun l => U l).card * 1 at sum
  omega
end Frame
end OMA.S_g_gasca_maeztu_7.H3Cap
end
section
namespace OMA.S_g_gasca_maeztu_7.H3Cap
open Finset H1Cap
open scoped Classical
variable {A Z:Row} {G:Finset Family} {T:Family} {S:Point → Family}
    {l t u:Row} {R Q:Family}
namespace Frame
variable (d:Frame A Z G T S)
include d
theorem covered_meets (rg:R∈G) (lr:l∈R)
    {r:Row} (line:IsLine A r) (size:r.card = 5) (out:r ∉ R)
    (cover:r ⊆ R.biUnion id):(l∩r).Nonempty:= by
  by_contra no
  have sub:r ⊆ (R.erase l).biUnion id:= by
    intro x hx
    obtain ⟨a,ha,xa⟩:= mem_biUnion.mp (cover hx)
    exact mem_biUnion.mpr ⟨a,mem_erase.mpr ⟨fun e => no ⟨x,mem_inter.mpr ⟨e ▸ xa,hx⟩⟩,ha⟩,xa⟩
  have b:= pencil_cross_bound (R:= {r}) (fun v hv => (mem_singleton.mp hv).symm ▸ line)
    (Q:= R.erase l) (fun a ha => (d.fam R rg).2.1 _ (mem_erase.mp ha).2)
    (disjoint_singleton_left.mpr (fun hr => out (mem_erase.mp hr).2))
  rw [singleton_biUnion,card_singleton,card_erase_of_mem lr,(d.fam R rg).1,id_eq,
    inter_eq_left.mpr sub,size] at b
  omega
theorem secondary_hit (lt':l∈T) (five:5 ≤ cost A Z S l)
    (rg:R∈G) (lr:l∈R) (tt:t∈T) (out:t ∉ R)
    (ge:4 ≤ cost A Z S t) :
    ∃ y∈Z,y∈l∧y∈users A S t:= by
  have no:= d.five_quiet lt' five
  obtain ⟨tl,ts,own⟩:= d.seven t tt
  obtain ⟨D,dg,td⟩:= mem_biUnion.mp own
  obtain ⟨p,hp⟩:= d.heavy_meets tt ge lt'
  obtain ⟨pt,pl⟩:= mem_inter.mp hp
  have pa:= tl.sub pt
  have pz:p ∉ Z:= fun h => d.five_no_ray lt' five rg lr tt out h pl pt
  obtain ⟨Q,qg,pm⟩:∃ Q∈G,p∈A \ Q.biUnion id:= by
    by_contra! none
    exact pz (d.complete p pa fun Q qg => by
      by_contra no
      exact none Q qg (mem_sdiff.mpr ⟨pa,no⟩))
  have lq:l ∉ Q:= fun h => (mem_sdiff.mp pm).2 (mem_biUnion.mpr ⟨l,h,pl⟩)
  have tq:t ∉ Q:= fun h => (mem_sdiff.mp pm).2 (mem_biUnion.mpr ⟨t,h,pt⟩)
  obtain ⟨q,hq⟩:= d.quiet_at lt' no tt (fun e => out (e ▸ lr)) pl pt qg pm
  obtain ⟨qu,qm⟩:= mem_inter.mp hq
  have qz:q ∉ Z:= fun h => (mem_sdiff.mp qm).2 (d.core Q qg h)
  have covered (E) (eg:E∈G) (neq:E ≠ Q):q∈E.biUnion id:= by
    by_contra miss
    exact disjoint_left.mp (d.apart E eg Q qg neq).2
      (mem_sdiff.mpr ⟨(mem_sdiff.mp qm).1,miss⟩) qm
  have qc:= covered D dg (fun e => tq (e ▸ td))
  have qr:= covered R rg (fun e => lq (e ▸ lr))
  obtain ⟨r,rd,rs,eq⟩:= d.private_row tt ge dg td qu qc qz
  have re:r ∉ R:= fun h => disjoint_left.mp
    (d.apart D dg R rg (fun e => out (e ▸ td))).1 rd h
  have inc:r ⊆ insert q Z:= by rw [eq]; exact insert_subset_insert q inter_subset_right
  have pair:= d.thin_trace lt' qg lq (by
    rw [not_nonempty_iff_eq_empty.mp (no Q qg lq)]
    decide)
  have pair':= d.thin_trace tt qg tq (d.far_user tt ge qg tq)
  obtain ⟨y,hy⟩:= d.covered_meets rg lr ((d.fam D dg).2.1 _ rd) rs re
    (inc.trans (insert_subset qr (d.core R rg)))
  rw [eq] at hy
  obtain ⟨yl,yr⟩:= mem_inter.mp hy
  have ql:= quiet_avoid d.gc (d.fam Q qg) rfl d.cov (d.force Q qg) (d.short Q qg)
    (d.seven l lt').1 pair pair' (no Q qg lq) pm pl pt qm qu
  have yu:= mem_inter.mp ((mem_insert.mp yr).resolve_left (fun e => ql (e ▸ yl)))
  exact ⟨y,yu.2,yl,yu.1⟩
theorem shared_centre (lt':l∈T) (five:5 ≤ cost A Z S l)
    (tt:t∈T) (ne:l ≠ t) (ge:4 ≤ cost A Z S t) :
    ∃ y∈Z,y∈l∧∀ u∈T,l ≠ u → 4 ≤ cost A Z S u → y∈users A S u:= by
  obtain ⟨R,rg,lr⟩:= mem_biUnion.mp (d.seven l lt').2.2
  have each (v) (vt:v∈T) (lv:l ≠ v) (gv:4 ≤ cost A Z S v) :
      ∃ y∈Z,y∈l∧y∈users A S v :=
    d.secondary_hit lt' five rg lr vt
      (fun vr => lv (d.large_unique lt' (d.high lt' (by omega)) vt (d.high vt gv) rg lr vr)) gv
  obtain ⟨y,yz,yl,_⟩:= each t tt ne ge
  refine ⟨y,yz,yl,?_⟩
  intro u ut lu gu
  obtain ⟨p,pz,pl,pu⟩:= each u ut lu gu
  have py:= card_le_one.mp (d.thin lt') p (mem_inter.mpr ⟨pl,pz⟩) y (mem_inter.mpr ⟨yl,yz⟩)
  exact py ▸ pu
end Frame
end OMA.S_g_gasca_maeztu_7.H3Cap
end
section
namespace OMA.S_g_gasca_maeztu_7.H3Cap
open Finset H1Cap
open scoped Classical
structure Arm (A Z:Row) (G:Finset Family) (T:Family) (S:Point → Family)
    (R:Family) (y:Point) (t:Row) where
  D:Family
  Q:Family
  q:Point
  r:Row
  dg:D∈G
  qg:Q∈G
  td:t∈D
  tt:t∈T
  heavy:4 ≤ cost A Z S t
  out:t ∉ R
  tq:t ∉ Q
  rq:R ≠ Q
  qm:q∈A \ Q.biUnion id
  qu:q∈users A S t
  rd:r∈D
  rowEq:r = insert q (users A S t∩Z)
  yr:y∈r
  yt:y ∉ t
variable {A Z:Row} {G:Finset Family} {T:Family} {S:Point → Family}
    {l t u:Row} {R Q:Family}
namespace Frame
variable (d:Frame A Z G T S)
include d
theorem user_off {p:Point} (hu:p∈users A S l):p ∉ l:= by
  intro pl
  obtain ⟨pa,ls⟩:= mem_filter.mp hu
  have us:p∈(S p).biUnion id:= mem_biUnion.mpr ⟨l,ls,pl⟩
  rw [(d.cov p pa).2.2] at us
  exact notMem_erase _ _ us
theorem make_arm (lt':l∈T) (five:5 ≤ cost A Z S l)
    (rg:R∈G) (lr:l∈R) (tt:t∈T) (out:t ∉ R)
    (ge:4 ≤ cost A Z S t)
    {y:Point} (yz:y∈Z) (yu:y∈users A S t) :
    Nonempty (Arm A Z G T S R y t):= by
  have no:= d.five_quiet lt' five
  obtain ⟨tl,ts,own⟩:= d.seven t tt
  obtain ⟨D,dg,td⟩:= mem_biUnion.mp own
  obtain ⟨p,hp⟩:= d.heavy_meets tt ge lt'
  obtain ⟨pt,pl⟩:= mem_inter.mp hp
  have pa:= tl.sub pt
  have pz:p ∉ Z:= fun h => d.five_no_ray lt' five rg lr tt out h pl pt
  obtain ⟨Q,qg,pm⟩:∃ Q∈G,p∈A \ Q.biUnion id:= by
    by_contra! none
    exact pz (d.complete p pa fun Q qg => by
      by_contra no
      exact none Q qg (mem_sdiff.mpr ⟨pa,no⟩))
  have lq:l ∉ Q:= fun h => (mem_sdiff.mp pm).2 (mem_biUnion.mpr ⟨l,h,pl⟩)
  have tq:t ∉ Q:= fun h => (mem_sdiff.mp pm).2 (mem_biUnion.mpr ⟨t,h,pt⟩)
  obtain ⟨q,hq⟩:= d.quiet_at lt' no tt (fun e => out (e ▸ lr)) pl pt qg pm
  obtain ⟨qu,qm⟩:= mem_inter.mp hq
  have qz:q ∉ Z:= fun h => (mem_sdiff.mp qm).2 (d.core Q qg h)
  have covered (E) (eg:E∈G) (neq:E ≠ Q):q∈E.biUnion id:= by
    by_contra miss
    exact disjoint_left.mp (d.apart E eg Q qg neq).2
      (mem_sdiff.mpr ⟨(mem_sdiff.mp qm).1,miss⟩) qm
  have qc:= covered D dg (fun e => tq (e ▸ td))
  obtain ⟨r,rd,rs,eq⟩:= d.private_row tt ge dg td qu qc qz
  have yr:y∈r:= by
    rw [eq]
    exact mem_insert_of_mem (mem_inter.mpr ⟨yu,yz⟩)
  exact ⟨⟨D,Q,q,r,dg,qg,td,tt,ge,out,tq,fun e => lq (e ▸ lr),qm,qu,rd,eq,yr,d.user_off yu⟩⟩
variable {y:Point} {v:Row}
theorem arm_diff (a:Arm A Z G T S R y t) (b:Arm A Z G T S R y u) (ne:t ≠ u) :
    a.D ≠ b.D:= by
  intro e
  exact ne (d.large_unique a.tt (d.high a.tt a.heavy) b.tt (d.high b.tt b.heavy) a.dg a.td (e.symm ▸ b.td))
theorem arm_hit (a:Arm A Z G T S R y t) (b:Arm A Z G T S R y u) (ne:t ≠ u) :
    (t∩b.r).Nonempty:= by
  obtain ⟨n,lines,_⟩:= d.fam a.D a.dg
  obtain ⟨tl,ts,_⟩:= d.seven _ a.tt
  have hit:= pencil_global d.gc d.cap d.cov d.four d.three lines n (d.miss a.D a.dg)
    (d.force a.D a.dg) (d.budget a.D a.dg) a.td ts d.g a.dg d.families
    (fun E eg er => (d.apart a.D a.dg E eg er.symm).1) d.force
    (fun E eg => d.short E eg t tl) (d.high a.tt a.heavy)
    b.D b.dg b.r b.rd (fun e => ((d.arm_diff a b ne) e.symm).elim)
  obtain ⟨p,pr,pt⟩:= not_disjoint_iff.mp hit
  exact ⟨p,mem_inter.mpr ⟨pt,pr⟩⟩
theorem arm_user (a:Arm A Z G T S R y t) (b:Arm A Z G T S R y u) (ne:t ≠ u)
    (off:b.q ∉ t):∃ p∈Z,p∈t∧p∈b.r∧p∈users A S u:= by
  obtain ⟨p,hp⟩:= d.arm_hit a b ne
  obtain ⟨pt,pr⟩:= mem_inter.mp hp
  have h:= pr
  rw [b.rowEq] at h
  have pu:= mem_inter.mp ((mem_insert.mp h).resolve_left (fun e => off (e ▸ pt)))
  exact ⟨p,pu.2,pt,pr,pu.1⟩
theorem arm_choice (a:Arm A Z G T S R y t) (b:Arm A Z G T S R y u)
    (c:Arm A Z G T S R y v) (ab:t ≠ u) (ac:t ≠ v) (bc:u ≠ v) :
    b.q∈t ∨ c.q∈t:= by
  by_contra! bad
  obtain ⟨p,pz,pt,pb,_⟩:= d.arm_user a b ab bad.1
  obtain ⟨w,wz,wt,wc,_⟩:= d.arm_user a c ac bad.2
  have wp:= card_le_one.mp (d.thin a.tt) w (mem_inter.mpr ⟨wt,wz⟩) p (mem_inter.mpr ⟨pt,pz⟩)
  subst w
  have sep:= (d.apart _ b.dg _ c.dg (d.arm_diff b c bc)).1
  have ne:b.r ≠ c.r:= fun h => disjoint_left.mp sep b.rd (h.symm ▸ c.rd)
  have one:= ((d.fam _ b.dg).2.1 _ b.rd).overlap ((d.fam _ c.dg).2.1 _ c.rd) ne
  have py:= card_le_one.mp one p (mem_inter.mpr ⟨pb,wc⟩) y (mem_inter.mpr ⟨b.yr,c.yr⟩)
  exact a.yt (py ▸ pt)
end Frame
end OMA.S_g_gasca_maeztu_7.H3Cap
end
section
namespace OMA.S_g_gasca_maeztu_7.H3Cap
open Finset H1Cap
open scoped Classical
variable {A Z:Row} {G:Finset Family} {T:Family} {S:Point → Family}
    {l t u:Row} {R Q:Family}
namespace Frame
variable (d:Frame A Z G T S)
include d
variable {y:Point} {v:Row}
theorem arm_quiet (a:Arm A Z G T S R y t)
    (qg:Q∈G) (no:t ∉ Q) (ne:a.Q ≠ Q) :
    ¬ (users A S t∩(A \ Q.biUnion id)).Nonempty:= by
  have dq:a.D ≠ Q:= fun e => no (e ▸ a.td)
  have de:a.D ≠ a.Q:= fun e => a.tq (e ▸ a.td)
  have qa:= (mem_sdiff.mp a.qm).1
  have qc:a.q∈a.D.biUnion id:= by
    by_contra miss
    exact disjoint_left.mp (d.apart _ a.dg _ a.qg de).2 (mem_sdiff.mpr ⟨qa,miss⟩) a.qm
  have qz:a.q ∉ Z:= fun h => (mem_sdiff.mp a.qm).2 (d.core _ a.qg h)
  have all:users A S t = insert a.q ((A \ a.D.biUnion id) ∪ (users A S t∩Z)):= by
    obtain ⟨sub,eq⟩:= d.union_users a.dg a.td
    apply Eq.symm
    apply eq_of_subset_of_card_le (insert_subset a.qu sub)
    have away:a.q ∉ (A \ a.D.biUnion id) ∪ (users A S t∩Z):= fun hx =>
      (mem_union.mp hx).elim (fun h => (mem_sdiff.mp h).2 qc) (fun h => qz (mem_inter.mp h).2)
    obtain ⟨tl,ts,_⟩:= d.seven _ a.tt
    have n:= pencil_many d.gc d.cap d.cov d.four d.three tl ts (d.high a.tt a.heavy)
    rw [card_insert_of_notMem away,eq,n]
    have:= a.heavy
    omega
  rintro ⟨p,hp⟩
  obtain ⟨pu,pm⟩:= mem_inter.mp hp
  rw [all] at pu
  rcases mem_insert.mp pu with e|u
  · subst p
    exact disjoint_left.mp (d.apart _ a.qg _ qg ne).2 a.qm pm
  rcases mem_union.mp u with h|h
  · exact disjoint_left.mp (d.apart _ a.dg _ qg dq).2 h pm
  exact (mem_sdiff.mp pm).2 (d.core _ qg (mem_inter.mp h).2)
theorem arm_meeting (a:Arm A Z G T S R y t) (b:Arm A Z G T S R y u)
    (ne:t ≠ u) (off:b.q ∉ t) :
    ∃ Q∈G,∃ p∈A \ Q.biUnion id,p∈t∧p∈u:= by
  obtain ⟨z,zz,zt,_,zu⟩:= d.arm_user a b ne off
  obtain ⟨p,hp⟩:= d.heavy_meets a.tt a.heavy b.tt
  obtain ⟨pt,pu⟩:= mem_inter.mp hp
  have pa:= (d.seven _ a.tt).1.sub pt
  by_contra! no
  have pz:p∈Z:= by
    refine d.complete p pa ?_
    intro Q qg
    by_contra miss
    exact no Q qg p (mem_sdiff.mpr ⟨pa,miss⟩) pt pu
  have pz':= card_le_one.mp (d.thin a.tt) p (mem_inter.mpr ⟨pt,pz⟩) z (mem_inter.mpr ⟨zt,zz⟩)
  exact d.user_off zu (pz' ▸ pu)
theorem local_quiet_at (lt':l∈T) (no:¬ (users A S l∩(A \ Q.biUnion id)).Nonempty) (tt:t∈T) (ne:l ≠ t)
    {p:Point} (pl:p∈l) (pt:p∈t)
    (qg:Q∈G) (pm:p∈A \ Q.biUnion id) :
    (users A S t∩(A \ Q.biUnion id)).Nonempty:= by
  by_contra no'
  have lq:l ∉ Q:= fun h => (mem_sdiff.mp pm).2 (mem_biUnion.mpr ⟨l,h,pl⟩)
  have tq:t ∉ Q:= fun h => (mem_sdiff.mp pm).2 (mem_biUnion.mpr ⟨t,h,pt⟩)
  let V:Family:= {l,t}
  have sub:V ⊆ T:= insert_subset lt' (singleton_subset_iff.mpr tt)
  have quietV (a) (av:a∈V):a.card = 7∧a ∉ Q ∧
      ¬ (users A S a∩(A \ Q.biUnion id)).Nonempty:= by
    refine ⟨(d.seven a (sub av)).2.1,?_⟩
    rcases mem_insert.mp av with e|e
    · subst a; exact ⟨lq,no⟩
    · rw [mem_singleton.mp e]; exact ⟨tq,no'⟩
  have matchQ:= quiet_matching (L:= V) d.gc (d.fam Q qg) rfl (d.sides Q qg)
    (fun a av => (d.seven a (sub av)).1) d.cov (d.force Q qg)
    (fun a av => d.short Q qg a (d.seven a (sub av)).1) quietV
  exact disjoint_left.mp (matchQ.2 l (by simp [V]) t (by simp [V]) ne)
    (mem_inter.mpr ⟨pl,pm⟩) (mem_inter.mpr ⟨pt,pm⟩)
theorem arm_not_owner (a:Arm A Z G T S R y t) (b:Arm A Z G T S R y u)
    (ne:t ≠ u) (hit:a.q∈u) (off:b.q ∉ t):b.Q ≠ a.D:= by
  intro owner
  obtain ⟨Q,qg,p,pm,pt,pu⟩:= d.arm_meeting a b ne off
  have tq:t ∉ Q:= fun h => (mem_sdiff.mp pm).2 (mem_biUnion.mpr ⟨t,h,pt⟩)
  have uq:u ∉ Q:= fun h => (mem_sdiff.mp pm).2 (mem_biUnion.mpr ⟨u,h,pu⟩)
  have bq:b.Q ≠ Q:= fun e => tq ((owner.symm.trans e) ▸ a.td)
  have qbu:= d.arm_quiet b qg uq bq
  have use:= d.local_quiet_at b.tt qbu a.tt ne.symm pu pt qg pm
  have eq:a.Q = Q:= by
    by_contra diff
    exact d.arm_quiet a qg tq diff use
  have few:(users A S u∩(A \ Q.biUnion id)).card ≤ 1:= by
    rw [not_nonempty_iff_eq_empty.mp qbu]
    decide
  have up:= d.thin_trace b.tt qg uq few
  have tp:= d.thin_trace a.tt qg tq (d.far_user a.tt a.heavy qg tq)
  have aq:a.q∈A \ Q.biUnion id:= by rw [← eq]; exact a.qm
  exact quiet_avoid d.gc (d.fam Q qg) rfl d.cov (d.force Q qg) (d.short Q qg)
    (d.seven _ b.tt).1 up tp qbu pm pu pt aq a.qu hit
theorem arm_owner (rg:R∈G)
    (a:Arm A Z G T S R y t) (b:Arm A Z G T S R y u)
    (c:Arm A Z G T S R y v) (ab:t ≠ u) (ac:t ≠ v) (bc:u ≠ v)
    (hit:b.q∈v):b.Q = a.D:= by
  have rd (x:Row) (e:Arm A Z G T S R y x):R ≠ e.D :=
    fun he => e.out (he.symm ▸ e.td)
  have da:= d.arm_diff a b ab
  have db:= d.arm_diff a c ac
  have dc:= d.arm_diff b c bc
  have card:({R,a.D,b.D,c.D}:Finset Family).card = 4:= by
    simp [rd t a,rd u b,rd v c,da,db,dc]
  have sub:({R,a.D,b.D,c.D}:Finset Family) ⊆ G:= by
    exact insert_subset rg (insert_subset a.dg (insert_subset b.dg (singleton_subset_iff.mpr c.dg)))
  have eq:= eq_of_subset_of_card_le sub (by rw [d.g,card])
  have mem:b.Q∈({R,a.D,b.D,c.D}:Finset Family):= eq.symm.subset b.qg
  simp only [mem_insert,mem_singleton] at mem
  rcases mem with e|e|e|e
  · exact (b.rq e.symm).elim
  · exact e
  · exact (b.tq (e.symm ▸ b.td)).elim
  · exact ((mem_sdiff.mp b.qm).2 (mem_biUnion.mpr ⟨v,e.symm ▸ c.td,hit⟩)).elim
theorem no_arm_path (rg:R∈G)
    (a:Arm A Z G T S R y t) (b:Arm A Z G T S R y u)
    (c:Arm A Z G T S R y v) (ab:t ≠ u) (ac:t ≠ v) (bc:u ≠ v)
    (hit:a.q∈u) (second:b.q∈v):False:= by
  have eq:= d.arm_owner rg a b c ab ac bc second
  have off:b.q ∉ t:= fun h => (mem_sdiff.mp b.qm).2
    (mem_biUnion.mpr ⟨t,eq.symm ▸ a.td,h⟩)
  exact d.arm_not_owner a b ab hit off eq
theorem no_arms (rg:R∈G)
    (a:Arm A Z G T S R y t) (b:Arm A Z G T S R y u)
    (c:Arm A Z G T S R y v) (ab:t ≠ u) (ac:t ≠ v) (bc:u ≠ v):False:= by
  have one:= d.arm_choice a b c ab ac bc
  have two:= d.arm_choice b a c ab.symm bc ac
  have three:= d.arm_choice c a b ac.symm bc.symm ab
  have abc:= d.no_arm_path rg a b c ab ac bc
  have acb:= d.no_arm_path rg a c b ac ab bc.symm
  have bac:= d.no_arm_path rg b a c ab.symm bc ac
  have bca:= d.no_arm_path rg b c a bc ab.symm ac.symm
  have cab:= d.no_arm_path rg c a b ac.symm bc.symm ab
  have cba:= d.no_arm_path rg c b a bc.symm ac.symm ab.symm
  rcases one with ba | ca
  · rcases two with ab' | cb
    · rcases three with ac' | bc'
      · exact bac ba ac'
      · exact abc ab' bc'
    · exact cba cb ba
  · rcases three with ac' | bc'
    · rcases two with ab' | cb
      · exact cab ca ab'
      · exact acb ac' cb
    · exact bca bc' ca
theorem with_five (lt':l∈T) (five:5 ≤ cost A Z S l) :
    ((T.erase l).filter (fun t => 4 ≤ cost A Z S t)).card ≤ 2:= by
  by_contra! n
  obtain ⟨V,sub,size⟩:= exists_subset_card_eq (show
    3 ≤ ((T.erase l).filter (fun t => 4 ≤ cost A Z S t)).card by omega)
  obtain ⟨a,b,c,ab,ac,bc,e⟩:= card_eq_three.mp size
  rw [e] at sub
  have av:a∈((T.erase l).filter (fun t => 4 ≤ cost A Z S t)):= sub (by simp)
  obtain ⟨al,ga⟩:= mem_filter.mp av
  obtain ⟨ne,at'⟩:= mem_erase.mp al
  obtain ⟨y,yz,_,all⟩:= d.shared_centre lt' five at' ne.symm ga
  obtain ⟨R,rg,lr⟩:= mem_biUnion.mp (d.seven l lt').2.2
  have arm (u) (hu:u∈({a,b,c}:Family)):Nonempty (Arm A Z G T S R y u):= by
    obtain ⟨ul,gu⟩:= mem_filter.mp (sub hu)
    obtain ⟨une,ut⟩:= mem_erase.mp ul
    have out:u ∉ R:= fun ur => une (d.large_unique ut (d.high ut gu) lt'
      (d.high lt' (by omega)) rg ur lr)
    exact d.make_arm lt' five rg lr ut out gu yz (all u ut une.symm gu)
  obtain ⟨aa⟩:= arm a (by simp)
  obtain ⟨bb⟩:= arm b (by simp)
  obtain ⟨cc⟩:= arm c (by simp)
  exact d.no_arms rg aa bb cc ab ac bc
end Frame
end OMA.S_g_gasca_maeztu_7.H3Cap
end
section
namespace OMA.S_g_gasca_maeztu_7.H3Cap
open Finset H1Cap
open scoped Classical
variable {A Z:Row} {G:Finset Family} {T:Family} {S:Point → Family}
    {l t u:Row} {R Q:Family}
namespace Frame
variable (d:Frame A Z G T S)
include d
theorem low_five_drop (lt':l∈T) (five:5 ≤ cost A Z S l) (few:T.card = 4) :
    (∑ t∈T,cost A Z S t) ≤ 16:= by
  have up:= d.cost_le lt'
  have eq:= add_sum_erase T (cost A Z S) lt'
  have n:(T.erase l).card = 3:= by rw [card_erase_of_mem lt']; omega
  by_cases other:∃ u∈T.erase l,quiet A G S u
  · obtain ⟨u,hu,no⟩:= other
    obtain ⟨ne,ut⟩:= mem_erase.mp hu
    have le (b) (hb:b∈T.erase l):cost A Z S b ≤ 3 :=
      d.pair_cost lt' five ut ne.symm no (mem_of_mem_erase hb) (mem_erase.mp hb).1.symm
    have sum:= sum_le_sum le
    rw [sum_const,smul_eq_mul] at sum
    omega
  have le (t) (ht:t∈T.erase l) :
      cost A Z S t ≤ 2 + (if 10 ≤ (users A S t).card then 1 else 0) +
        (if 4 ≤ cost A Z S t then 1 else 0):= by
    have tt:= mem_of_mem_erase ht
    have nq:¬ quiet A G S t:= fun q => other ⟨t,ht,q⟩
    have small:cost A Z S t < 5:= lt_of_not_ge (fun ge => nq (d.five_quiet tt ge))
    have hi:cost A Z S t + 6 < (users A S t).card :=
      lt_of_not_ge (fun le => nq (d.full_quiet tt le))
    split_ifs <;> omega
  have sum:= sum_le_sum le
  have ge:= d.high lt' (by omega)
  have a:= d.with_five lt' five
  have b:(T.filter fun a => 10 ≤ (users A S a).card).card ≤ min T.card 4:= d.large_bound
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,
    sum_const,sum_const,sum_const,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    filter_erase,card_erase_of_mem (mem_filter.mpr ⟨lt',ge⟩)] at sum
  change (∑ a∈T.erase l,cost A Z S a) ≤ (T.erase l).card * 2 +
    ((T.filter fun a => 10 ≤ (users A S a).card).card - 1) * 1 +
    ((T.erase l).filter fun a => 4 ≤ cost A Z S a).card * 1 at sum
  omega
theorem low_total (few:T.card ≤ 5) :
    let U:= ∑ t∈T,cost A Z S t
    U ≤ 19∧U ≤ 4*T.card+1∧(T.card = 4 → U ≤ 16):= by
  intro U
  have max:U ≤ T.card * 5:= by
    have u:= sum_le_sum (s:= T) (f:= cost A Z S) (g:= fun _ => 5)
      (fun _ ht => d.cost_le ht)
    rw [sum_const,smul_eq_mul] at u
    exact u
  have a:= d.aggregate
  change U ≤ _ ∨ U ≤ _ ∨ U ≤ _ at a
  refine ⟨by omega,by omega,?_⟩
  intro k
  by_cases high:∃ l∈T,5 ≤ cost A Z S l
  · obtain ⟨l,lt',c⟩:= high
    exact d.low_five_drop lt' c k
  push Not at high
  have h:= sum_le_sum (s:= T) (f:= cost A Z S) (g:= fun _ => 4)
    (fun l hl => Nat.le_of_lt_succ (high l hl))
  rw [sum_const,smul_eq_mul,k] at h
  exact h
end Frame
end OMA.S_g_gasca_maeztu_7.H3Cap
namespace OMA.S_g_gasca_maeztu_7.H3Cap
open Finset
open scoped Classical
theorem low_use_bound :
  let P:=Finset (ℝ × ℝ)
  ∀ X:P,IsGC 7 X →
    let line:=fun Y l:P => ∃ u:ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0)∧l=Y.filter fun p => u.1*p.1+u.2.1*p.2+u.2.2=0
    (∀ l,line X l→l.card≤7) →
    (∀ a b c,line X a→line X b→line X c→a.card=7→b.card=7→c.card=7 →
      Disjoint a b→Disjoint a c→¬ Disjoint b c) →
    (∀ D:Finset P,(∀ l∈D,line X l)→D.card≤4→(D.biUnion id).card≤25) →
    let M:=fun R:Finset P => X \ R.biUnion id
    ∀ G:Finset (Finset P),G.card=4 →
    (∀ R,R∈G ↔ (∀ l∈R,line X l)∧R.card=5∧(R.biUnion id).card=30) →
    (∀ R∈G,∀ l∈R,5≤(l \ (R.erase l).biUnion id).card) →
    (∀ R∈G,∀ Q∈G,R ≠ Q→Disjoint R Q∧Disjoint (M R) (M Q)) →
    (∀ R∈G,IsGC 2 (M R)∧(∀ l,line X l→(l∩M R).card≤3) ∧
        (let T:=(M R).powerset.filter fun l => line (M R) l∧l.card=3
         3≤T.card∧T.card≤4) ∧
        ∀ x∈M R,∀ S:Finset P,S.card=7 →
          (∀ l∈S,line X l)→S.biUnion id=X.erase x→R ⊆ S) →
    let Z:=X \ G.biUnion M
    Z.card=12 →
    (∀ l,line X l→(l∩Z).card+(G.filter fun R => l∉R).card * (l.card-5)≤l.card) →
    (∀ R∈G,∀ Q∈G,R ≠ Q →
        (∑ x∈Q.biUnion id,((R.filter fun l => x∈l).card-1)) +
        (∑ x∈R.biUnion id,((Q.filter fun l => x∈l).card-1)) +
        ((R ×ˢ Q).filter fun p => Disjoint p.1 p.2).card=1) →
      (∑ R∈G,∑ l∈R,l.card)≤123 →
    (∀ R∈G,(∑ l∈R,l.card)≤31)→let L:=(G.biUnion id).filter fun l => l.card=7
    (∀ l,line X l→l.card=7→l∈L) →
    L.card≤5 →
    ∀ S:Point → Family,(∀ x∈X,IsCover X x (S x)) →
      let U:= ∑ l∈L,(users X S l∩Z).card
      U ≤ 19∧U ≤ 4*L.card+1∧(L.card = 4 → U ≤ 16):= by
  intro P X gc line cap flat low M G g fam priv sep small Z zs lim pair total per L all few S cov
  have d:Frame X Z G L S:= by
    refine ⟨gc,fun u hu => cap _ ⟨u,hu,rfl⟩,cov,low,flat,g,?_,sep,?_,priv,per,?_,lim,?_,?_,?_,?_⟩
    · intro R rg
      obtain ⟨lines,count,big⟩:= (fam R).mp rg
      exact ⟨count,lines,big⟩
    · intro R rg x hx
      have c:= cov x (mem_sdiff.mp hx).1
      exact (small R rg).2.2.2 x hx (S x) c.1 c.2.1 c.2.2
    · intro R rg x hx
      by_contra no
      exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨R,rg,mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,no⟩⟩)
    · intro l hl
      obtain ⟨lg,size⟩:= mem_filter.mp hl
      obtain ⟨R,rg,lr⟩:= mem_biUnion.mp lg
      exact ⟨((fam R).mp rg).1 l lr,size,lg⟩
    · intro x hx covered
      apply mem_sdiff.mpr
      refine ⟨hx,?_⟩
      intro xm
      obtain ⟨R,rg,xr⟩:= mem_biUnion.mp xm
      exact (mem_sdiff.mp xr).2 (covered R rg)
    · exact fun R rg => (small R rg).2.2.1.1
    · exact fun R rg => (small R rg).2.1
  exact d.low_total few
end OMA.S_g_gasca_maeztu_7.H3Cap
end
section
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
private def rect_lin {Z:Finset Point} (F G:Curve)
    (f:F.totalDegree ≤ 4) (g:G.totalDegree ≤ 5)
    (fz:∀ p∈Z,valAt p F = 0) (gz:∀ p∈Z,valAt p G = 0) :
    (DSpace 2 × DSpace 1) →ₗ[ℝ] ↥(I Z 6) where
  toFun q:= ⟨⟨F*q.1.val+G*q.2.val,by
    rw [mem_restrictTotalDegree]
    have d1:= (mem_restrictTotalDegree _ _ _).mp q.1.property
    have d2:= (mem_restrictTotalDegree _ _ _).mp q.2.property
    exact (totalDegree_add ..).trans (max_le
      ((totalDegree_mul ..).trans (Nat.add_le_add f d1))
      ((totalDegree_mul ..).trans (Nat.add_le_add g d2)))⟩,by
    apply mem_I.mpr
    intro x hx
    change valAt x (F*q.1.val+G*q.2.val) = 0
    rw [map_add,map_mul,map_mul,fz x hx,gz x hx,zero_mul,zero_mul,zero_add]⟩
  map_add' p q:= by
    apply Subtype.ext
    apply Subtype.ext
    change F*(p.1.val+q.1.val)+G*(p.2.val+q.2.val) =
      (F*p.1.val+G*p.2.val)+(F*q.1.val+G*q.2.val)
    ring
  map_smul' a p:= by
    apply Subtype.ext
    apply Subtype.ext
    change F*(a • p.1.val)+G*(a • p.2.val) = a • (F*p.1.val+G*p.2.val)
    rw [mul_smul_comm,mul_smul_comm,smul_add]
theorem rect_rank {A Z:Finset Point} (h:IsGC 7 A)
    {D E:Finset (Finset Point)} (d:DenseFamily A D) (e:DenseFamily A E)
    (apart:Disjoint (A \ D.biUnion id) (A \ E.biUnion id))
    {l:Finset Point} (ld:l∈D)
    (zd:Z ⊆ (D.erase l).biUnion id) (ze:Z ⊆ E.biUnion id)
    (all:∀ x∈Z,RectSep Z x):Z.card ≤ 19:= by
  obtain ⟨F,nf,df,ef⟩:= rect_product (A:= A) (F:= D.erase l)
    (fun t ht => (d.2.1 t (mem_erase.mp ht).2))
  obtain ⟨G,ng,dg,eg⟩:= rect_product (A:= A) (F:= E) (fun t ht => (e.2.1 t ht))
  rw [card_erase_of_mem ld,d.1] at df
  rw [e.1] at dg
  have fz (p) (hp:p∈Z):= (ef p (e.sub (ze hp))).mpr (zd hp)
  have gz (p) (hp:p∈Z):= (eg p (e.sub (ze hp))).mpr (ze hp)
  let M:= rect_lin F G df dg fz gz
  have inj:Function.Injective M:= by
    apply (injective_iff_map_eq_zero _).mpr
    intro q eq
    have z:F*q.1.val + G*q.2.val = 0 :=
      congrArg (fun z:↥(I Z 6) => z.val.val) eq
    obtain ⟨T,nt,dt,et⟩:= rect_product (A:= A) (F:= D) (fun t ht => (d.2.1 t ht))
    rw [d.1] at dt
    have zq:T*q.1.val = 0:= by
      apply vanishing_zero h
      · exact (totalDegree_mul ..).trans (Nat.add_le_add dt
          ((mem_restrictTotalDegree _ _ _).mp q.1.property))
      intro p hp
      rw [map_mul]
      by_cases pd:p∈D.biUnion id
      · rw [(et p hp).mpr pd,zero_mul]
      have pe:p∈E.biUnion id:= by
        by_contra pn
        exact disjoint_left.mp apart (mem_sdiff.mpr ⟨hp,pd⟩) (mem_sdiff.mpr ⟨hp,pn⟩)
      have nz:valAt p F ≠ 0:= by
        intro pf
        obtain ⟨t,ht,pt⟩:= mem_biUnion.mp ((ef p hp).mp pf)
        exact pd (mem_biUnion.mpr ⟨t,(mem_erase.mp ht).2,pt⟩)
      have zz:= congrArg (valAt p) z
      rw [map_add,map_mul,map_mul,(eg p hp).mpr pe,zero_mul,add_zero,map_zero] at zz
      rw [(mul_eq_zero.mp zz).resolve_left nz,mul_zero]
    have a:= (mul_eq_zero.mp zq).resolve_left nt
    rw [a,mul_zero,zero_add] at z
    exact Prod.ext (Subtype.ext a) (Subtype.ext ((mul_eq_zero.mp z).resolve_left ng))
  have big:= LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_prod,dim_space,dim_space] at big
  have sur:Function.Surjective (samples Z 6):= by
    have sep:∀ x:↥Z,∃ q:DSpace 6,∀ y:↥Z,
        samples Z 6 q y = if y = x then 1 else 0:= by
      intro x
      obtain ⟨q,val,zero⟩:= all x.val x.property
      refine ⟨q,?_⟩
      intro y
      split_ifs with eq
      · subst y;exact val
      · exact zero y.val y.property (fun e => eq (Subtype.ext e))
    choose q hq using sep
    intro f
    refine ⟨∑ x:↥Z,f x • q x,?_⟩
    rw [map_sum]
    ext y
    simp only [Finset.sum_apply,map_smul,Pi.smul_apply,hq,smul_eq_mul]
    simp
  have r:= LinearMap.finrank_range_add_finrank_ker (samples Z 6)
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
    (rd:R ⊆ D) (n:R.card = 4)
    (size:20 ≤ (R.biUnion id∩E.biUnion id).card)
    {r t:Finset Point} (hr:r∈R) (ht:t∈E):(r∩t).Nonempty:= by
  by_contra empty
  let V:= (R ×ˢ E).erase (r,t)
  let funs:= fun z:Finset Point × Finset Point => z.1∩z.2
  have sub:R.biUnion id∩E.biUnion id ⊆ V.biUnion funs:= by
    intro p hp
    obtain ⟨a,ha,pa⟩:= mem_biUnion.mp (mem_inter.mp hp).1
    obtain ⟨b,hb,pb⟩:= mem_biUnion.mp (mem_inter.mp hp).2
    have ne:(a,b) ≠ (r,t):= by
      intro eq
      obtain ⟨rfl,rfl⟩:= Prod.mk.inj eq
      exact empty ⟨p,mem_inter.mpr ⟨pa,pb⟩⟩
    exact mem_biUnion.mpr ⟨(a,b),mem_erase.mpr ⟨ne,mem_product.mpr ⟨ha,hb⟩⟩,
      mem_inter.mpr ⟨pa,pb⟩⟩
  have upper (p) (hp:p∈V):(funs p).card ≤ 1:= by
    obtain ⟨a,b⟩:= mem_product.mp (mem_erase.mp hp).2
    exact (d.2.1 _ (rd a)).overlap (e.2.1 _ b)
      (fun eq => disjoint_left.mp se (rd a) (eq.symm ▸ b))
  have b:= ((size.trans (card_le_card sub)).trans card_biUnion_le).trans
    (sum_le_sum (s:= V) upper)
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
    (se:Disjoint D E) (rd:R ⊆ D) (ce:C ⊆ E)
    (size:R.card * C.card ≤ Z.card) (count:R.card+C.card = 9) (zr:Z ⊆ R.biUnion id) (zc:Z ⊆ C.biUnion id)
    {x y:Point} (hx:x∈Z) (hy:y∈Z) (sx:RectSep Z x)
    {r:Finset Point} (hr:r∈R) (xr:x∈r) (yr:y∈r):RectSep Z y:= by
  by_cases xy:x = y
  · exact xy ▸ sx
  obtain ⟨b,hb,xb⟩:= mem_biUnion.mp (zc hx)
  obtain ⟨c,hc,yc⟩:= mem_biUnion.mp (zc hy)
  change x∈b at xb
  change y∈c at yc
  have uniq (t) (ht:t∈C):(r∩t).card ≤ 1 :=
    (d.2.1 r (rd hr)).overlap (e.2.1 t (ce ht))
      (fun eq => disjoint_left.mp se (rd hr) (eq.symm ▸ ce ht))
  have bc:c ≠ b:= by
    intro eq
    subst c
    exact xy (card_le_one.mp (uniq b hb) x (mem_inter.mpr ⟨xr,xb⟩)
      y (mem_inter.mpr ⟨yr,yc⟩))
  let T:= R.erase r ∪ (C.erase b).erase c
  have bound:T.card ≤ 6:= by
    refine (card_union_le _ _).trans ?_
    rw [card_erase_of_mem hr,card_erase_of_mem (mem_erase.mpr ⟨bc,hc⟩),
      card_erase_of_mem hb]
    have h1:= card_pos.mpr (show R.Nonempty from ⟨r,hr⟩)
    have h2:= card_pos.mpr (show (C.erase b).Nonempty from ⟨c,mem_erase.mpr ⟨bc,hc⟩⟩)
    rw [card_erase_of_mem hb] at h2
    omega
  have lines (t) (ht:t∈T):IsLine A t:= by
    rcases mem_union.mp ht with a | a
    · exact (d.2.1 t (rd (mem_erase.mp a).2))
    · exact (e.2.1 t (ce (mem_erase.mp (mem_erase.mp a).2).2))
  obtain ⟨q,_,dq,eq⟩:= rect_product lines
  have az:Z ⊆ A:= by
    intro p hp
    obtain ⟨t,ht,pt⟩:= mem_biUnion.mp (zr hp)
    exact (d.2.1 t (rd ht)).sub pt
  have nz:valAt y q ≠ 0:= by
    intro yy
    obtain ⟨t,ht,yt⟩:= mem_biUnion.mp ((eq y (az hy)).mp yy)
    rcases mem_union.mp ht with a | a
    · exact (mem_erase.mp a).1 (row_unique (fun i hi => d.2.1 i (rd hi))
        (fun j hj => e.2.1 j (ce hj)) (se.mono rd ce) zr zc size hy
        (mem_erase.mp a).2 hr yt yr)
    · rw [mul_comm] at size
      exact (mem_erase.mp a).1 (row_unique (fun i hi => e.2.1 i (ce hi))
        (fun j hj => d.2.1 j (rd hj)) (se.symm.mono ce rd) zc zr size hy
        (mem_erase.mp (mem_erase.mp a).2).2 hc yt yc)
  have zeros (p) (hp:p∈Z) (px:p ≠ x) (py:p ≠ y):valAt p q = 0:= by
    apply (eq p (az hp)).mpr
    obtain ⟨t,ht,pt⟩:= mem_biUnion.mp (zr hp)
    by_cases ne:t ≠ r
    · exact mem_biUnion.mpr ⟨t,mem_union_left _ (mem_erase.mpr ⟨ne,ht⟩),pt⟩
    have eqtr:t = r:= not_not.mp ne
    subst t
    obtain ⟨v,hv,pv⟩:= mem_biUnion.mp (zc hp)
    have nb:v ≠ b:= by
      intro right
      subst v
      exact px (card_le_one.mp (uniq b hb) p (mem_inter.mpr ⟨pt,pv⟩)
        x (mem_inter.mpr ⟨xr,xb⟩))
    have nc:v ≠ c:= by
      intro right
      subst v
      exact py (card_le_one.mp (uniq c hc) p (mem_inter.mpr ⟨pt,pv⟩)
        y (mem_inter.mpr ⟨yr,yc⟩))
    exact mem_biUnion.mpr ⟨v,mem_union_right _ (mem_erase.mpr ⟨nc,mem_erase.mpr ⟨nb,hv⟩⟩),pv⟩
  obtain ⟨p,px,others⟩:= sx
  let z:DSpace 6:= ⟨q,(mem_restrictTotalDegree _ _ _).mpr (dq.trans bound)⟩
  refine ⟨(valAt y q)⁻¹ • (z - valAt x q • p),?_,?_⟩
  · change valAt y ((valAt y q)⁻¹ • (q - valAt x q • p.val)) = 1
    rw [map_smul,map_sub,map_smul,others y hy (Ne.symm xy),smul_zero,sub_zero,
      smul_eq_mul,inv_mul_cancel₀ nz]
  · intro t ht ne
    change valAt t ((valAt y q)⁻¹ • (q - valAt x q • p.val)) = 0
    rw [map_smul,map_sub,map_smul]
    by_cases tx:t = x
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
    (size:20 ≤ ((D.erase l).biUnion id∩E.biUnion id).card)
    (extra:∀ p∈(D.erase l).biUnion id∩E.biUnion id,p∈l →
      p∈(S.erase l).biUnion id):l ∉ S:= by
  intro use
  let R:= D.erase l
  let Z:= R.biUnion id∩E.biUnion id
  have n:R.card = 4:= by unfold R;rw [card_erase_of_mem ld,d.1]
  have rd:R ⊆ D:= erase_subset ..
  have cnt:R.card + E.card = 9:= by rw [n,e.1]
  have union:D.biUnion id = l ∪ R.biUnion id:= by
    conv_lhs => rw [← insert_erase ld]
    rw [biUnion_insert]
    rfl
  have xa:= d.sub xd
  have xl:x ∉ l:= by
    intro px
    have b:x∈S.biUnion id:= mem_biUnion.mpr ⟨l,use,px⟩
    rw [cov.2.2] at b
    exact notMem_erase _ _ b
  have prod:R.card * E.card ≤ Z.card:= by rw [n,e.1]; exact size
  rw [union] at xd
  have xr:x∈R.biUnion id:= (mem_union.mp xd).resolve_left xl
  have xz:x∈Z:= mem_inter.mpr ⟨xr,xe⟩
  have sx:RectSep Z x:= by
    obtain ⟨q,_,dq,eq⟩:= rect_product (A:= A) (F:= S.erase l)
      (fun t ht => cov.2.1 _ (mem_erase.mp ht).2)
    rw [card_erase_of_mem use,cov.1] at dq
    have nz:valAt x q ≠ 0:= by
      intro z
      obtain ⟨t,ht,tx⟩:= mem_biUnion.mp ((eq _ xa).mp z)
      have xx:x∈S.biUnion id:= mem_biUnion.mpr ⟨t,(mem_erase.mp ht).2,tx⟩
      rw [cov.2.2] at xx
      exact notMem_erase _ _ xx
    refine ⟨⟨(valAt x q)⁻¹ • q,(mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_smul_le _ _).trans dq)⟩,?_,?_⟩
    · change valAt x ((valAt x q)⁻¹ • q) = 1
      rw [map_smul,smul_eq_mul,inv_mul_cancel₀ nz]
    · intro t ht neq
      have ta:= e.sub (mem_inter.mp ht).2
      have z:valAt t q = 0:= by
        apply (eq _ ta).mpr
        by_cases onA:t∈l
        · exact extra t ht onA
        have tt:t∈S.biUnion id:= by rw [cov.2.2]; exact mem_erase.mpr ⟨neq,ta⟩
        obtain ⟨v,hv,tv⟩:= mem_biUnion.mp tt
        exact mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨by rintro rfl; exact onA tv,hv⟩,tv⟩
      change valAt t ((valAt x q)⁻¹ • q) = 0
      rw [map_smul,z,smul_zero]
  have zr:Z ⊆ R.biUnion id:= inter_subset_left
  have ze:Z ⊆ E.biUnion id:= inter_subset_right
  have all:∀ y∈Z,RectSep Z y:= by
    intro y hy
    obtain ⟨r,hr,rx⟩:= mem_biUnion.mp xr
    obtain ⟨t,ht,ty⟩:= mem_biUnion.mp (ze hy)
    obtain ⟨p,hp⟩:= rect_nonempty d e se rd n size hr ht
    obtain ⟨pr,pt⟩:= mem_inter.mp hp
    have pz:p∈Z:= mem_inter.mpr
      ⟨mem_biUnion.mpr ⟨r,hr,pr⟩,mem_biUnion.mpr ⟨t,ht,pt⟩⟩
    have sp:= rect_transfer d e se rd Subset.rfl prod cnt zr ze xz pz sx hr rx pr
    exact rect_transfer e d se.symm Subset.rfl rd (by rw [mul_comm]; exact prod) (by rw [add_comm];exact cnt)
      ze zr pz hy sp ht pt ty
  have bound:= rect_rank h d e apart ld zr ze all
  exact (not_le_of_gt (show 19 < Z.card from size)) bound
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
theorem carrier_size {A:Finset Point} (h:IsGC 7 A)
    {D E:Finset (Finset Point)} (d:DenseFamily A D) (e:DenseFamily A E)
    (se:Disjoint D E) {a:Finset Point} (ad:a∈D) :
    let B:= a∩E.biUnion id
    let Z:= (D.erase a).biUnion id∩E.biUnion id
    B.card ≤ 5∧Z.card ≤ 20∧24 + (B∩Z).card ≤ B.card + Z.card:= by
  intro B Z
  have hit (l) (hl:l∈D):(l∩E.biUnion id).card ≤ 5:= by
    have cover:l∩E.biUnion id ⊆ E.biUnion (fun t => l∩t):= by
      intro p hp
      obtain ⟨pl,pe⟩:= mem_inter.mp hp
      obtain ⟨t,ht,pt⟩:= mem_biUnion.mp pe
      exact mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨pl,pt⟩⟩
    calc
      _ ≤ _:= card_le_card cover
      _ ≤ ∑ t∈E,(l∩t).card:= card_biUnion_le
      _ ≤ ∑ _t∈E,1:= sum_le_sum fun t ht =>
        (d.2.1 l hl).overlap (e.2.1 t ht) (fun eq => disjoint_left.mp se hl (eq.symm ▸ ht))
      _ = 5:= by simp [e.1]
  refine ⟨hit a ad,?_,?_⟩
  · have cov:Z ⊆ (D.erase a).biUnion (fun l => l∩E.biUnion id):= by
      intro p hp
      obtain ⟨pd,pe⟩:= mem_inter.mp hp
      obtain ⟨l,hl,pl⟩:= mem_biUnion.mp pd
      exact mem_biUnion.mpr ⟨l,hl,mem_inter.mpr ⟨pl,pe⟩⟩
    calc
      _ ≤ _:= card_le_card cov
      _ ≤ ∑ l∈D.erase a,(l∩E.biUnion id).card:= card_biUnion_le
      _ ≤ ∑ _l∈D.erase a,5:= sum_le_sum fun l hl => hit _ (mem_erase.mp hl).2
      _ = 20:= by rw [sum_const,smul_eq_mul,card_erase_of_mem ad,d.1]
  · have dd:D.biUnion id = a ∪ (D.erase a).biUnion id:= by
      conv_lhs => rw [← insert_erase ad]
      rw [biUnion_insert]
      rfl
    have eq:B ∪ Z = D.biUnion id∩E.biUnion id:= by
      rw [dd,union_inter_distrib_right]
    have q:= card_union_add_card_inter (D.biUnion id) (E.biUnion id)
    have n:= card_le_card (union_subset d.sub e.sub)
    rw [← eq,d.2.2,e.2.2] at q
    rw [h.1] at n
    have:= card_union_add_card_inter B Z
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
    (l∩E.biUnion id).card = 5∧(l∩(X \ E.biUnion id)).card + 5 = l.card:= by
  obtain ⟨small,z,all⟩:= carrier_size gc d e se ld
  have sz:(l∩E.biUnion id).card = 5:= by
    by_contra bad
    refine grid_forbid gc d e se apart ld xd xe cov (by omega) ?_ used
    intro p hp pl
    have pos:= card_pos.mpr (show ((l∩E.biUnion id) ∩
        ((D.erase l).biUnion id∩E.biUnion id)).Nonempty from
        ⟨p,mem_inter.mpr ⟨mem_inter.mpr ⟨pl,(mem_inter.mp hp).2⟩,hp⟩⟩)
    omega
  refine ⟨sz,?_⟩
  have eq:l∩(X \ E.biUnion id) = l \ E.biUnion id:= by
    ext p
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun hp => ⟨hp.1,hp.2.2⟩,fun hp => ⟨hp.1,(d.2.1 _ ld).sub hp.1,hp.2⟩⟩
  rw [eq,← sz,card_sdiff_add_card_inter]
theorem poly_row_meets (d:DenseFamily X D) (e:DenseFamily X E)
    (se:Disjoint D E) (ld:l∈D) (full:(l∩E.biUnion id).card = 5)
    (me:m∈E):(l∩m).card = 1:= by
  have hit (t) (ht:t∈E):(l∩t).card ≤ 1 :=
    (d.2.1 _ ld).overlap (e.2.1 _ ht) fun eq => disjoint_left.mp se ld (eq.symm ▸ ht)
  have sub:l∩E.biUnion id ⊆ E.biUnion (fun t => l∩t):= by
    intro p hp
    obtain ⟨pl,pe⟩:= mem_inter.mp hp
    obtain ⟨t,ht,pt⟩:= mem_biUnion.mp pe
    exact mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨pl,pt⟩⟩
  have cnt:= (card_le_card sub).trans card_biUnion_le
  rw [← add_sum_erase _ _ me] at cnt
  have rem:= sum_le_sum (s:= E.erase m) (g:= fun _ => 1)
    (fun t ht => hit t (mem_erase.mp ht).2)
  rw [sum_const,smul_eq_mul,card_erase_of_mem me,e.1] at rem
  have:= hit _ me
  omega
end OMA.S_g_gasca_maeztu_7
end
section
open Finset
open scoped Classical
namespace FourGrid
variable {α:Type} [DecidableEq α]
theorem bound_on_lines {C:Finset α} {D:Finset (Finset α)}
    (sub:C ⊆ D.biUnion id) (one:∀ a∈D,(C∩a).card ≤ 1) :
    C.card ≤ D.card:= by
  have sb:C ⊆ D.biUnion (fun a => C∩a):= by
    intro x hx
    obtain ⟨a,ha,xa⟩:= mem_biUnion.mp (sub hx)
    exact mem_biUnion.mpr ⟨a,ha,mem_inter.mpr ⟨hx,xa⟩⟩
  calc
    _ ≤ _:= card_le_card sb
    _ ≤ ∑ a∈D,(C∩a).card:= card_biUnion_le
    _ ≤ ∑ _a∈D,1:= sum_le_sum one
    _ = D.card:= by simp
theorem forced {D:Finset (Finset α)} {Z:Finset α}
    (size:D.card = 5) (cover:Z ⊆ D.biUnion id)
    {K:Finset (Finset α)} (kd:K ⊆ D)
    (small:∀ a∈K,(Z∩a).card ≤ 1) :
    let P:= Z∩K.biUnion id
    P.card ≤ K.card ∧
    ∀ C:Finset α,(∀ a∈D,(C∩a).card ≤ 1) →
      (C∩Z).card + K.card ≤ 5 + (C∩P).card:= by
  intro P
  constructor
  · apply bound_on_lines (show P ⊆ K.biUnion id from inter_subset_right)
    intro a ha
    exact (card_le_card (inter_subset_inter_right (show P ⊆ Z from inter_subset_left))).trans
      (small a ha)
  intro C hc
  let B:= (C∩Z) \ (C∩P)
  have sub:B ⊆ (D \ K).biUnion id:= by
    intro x hx
    obtain ⟨xz,np⟩:= mem_sdiff.mp hx
    obtain ⟨xc,xz⟩:= mem_inter.mp xz
    obtain ⟨a,ha,xa⟩:= mem_biUnion.mp (cover xz)
    refine mem_biUnion.mpr ⟨a,mem_sdiff.mpr ⟨ha,fun ak => np ?_⟩,xa⟩
    exact mem_inter.mpr ⟨xc,mem_inter.mpr ⟨xz,mem_biUnion.mpr ⟨a,ak,xa⟩⟩⟩
  have bd:= bound_on_lines sub (by
    intro a ha
    have bs:B ⊆ C:= sdiff_subset.trans inter_subset_left
    exact (card_le_card (inter_subset_inter_right bs)).trans (hc a (mem_sdiff.mp ha).1))
  have sz:B.card + (C∩P).card = (C∩Z).card :=
    card_sdiff_add_card_eq_card (inter_subset_inter_left (show P ⊆ Z from inter_subset_left))
  have:= card_sdiff_add_card_eq_card kd
  omega
theorem pair {D:Finset (Finset α)} {Z:Finset α}
    (size:D.card = 5) (cover:Z ⊆ D.biUnion id)
    {K:Finset (Finset α)} (kd:K ⊆ D)
    (small:∀ a∈K,(Z∩a).card ≤ 1)
    {C E:Finset α}
    (hc:∀ a∈D,(C∩a).card ≤ 1)
    (he:∀ a∈D,(E∩a).card ≤ 1)
    (one:(C∩E).card ≤ 1) :
    (C∩Z).card + (E∩Z).card + K.card ≤ 11:= by
  let P:= Z∩K.biUnion id
  obtain ⟨p,h⟩:= forced size cover kd small
  have c:= h C hc
  have e:= h E he
  have u:((C∩P) ∪ (E∩P)).card ≤ K.card :=
    (card_le_card (union_subset inter_subset_right inter_subset_right)).trans p
  have v:((C∩P)∩(E∩P)).card ≤ 1 :=
    (card_le_card (inter_subset_inter inter_subset_left inter_subset_left)).trans one
  have:= card_union_add_card_inter (C∩P) (E∩P)
  change (C∩Z).card + K.card ≤ 5 + (C∩P).card at c
  change (E∩Z).card + K.card ≤ 5 + (E∩P).card at e
  omega
theorem charges {D A:Finset (Finset α)} (ad:A ⊆ D)
    (meet:∀ a∈A,∃ b∈D,b ∉ A∧¬ Disjoint a b) :
    (D.biUnion id).card + A.card ≤ ∑ l∈D,l.card:= by
  let B:= D \ A
  let Y:= B.biUnion id
  have occ:∀ a∈A,(a \ Y).card + 1 ≤ a.card:= by
    intro a ha
    obtain ⟨b,hb,bn,ne⟩:= meet a ha
    obtain ⟨p,pa,pb⟩:= not_disjoint_iff.mp ne
    have py:p∈Y:= mem_biUnion.mpr ⟨b,mem_sdiff.mpr ⟨hb,bn⟩,pb⟩
    have pos:0 < (a∩Y).card:= card_pos.mpr ⟨p,mem_inter.mpr ⟨pa,py⟩⟩
    have:= card_sdiff_add_card_inter a Y
    omega
  have sub:D.biUnion id ⊆ Y ∪ A.biUnion (fun a => a \ Y):= by
    intro p hp
    by_cases py:p∈Y
    · exact mem_union_left _ py
    obtain ⟨a,ha,pa⟩:= mem_biUnion.mp hp
    have aa:a∈A:= by
      by_contra no
      exact py (mem_biUnion.mpr ⟨a,mem_sdiff.mpr ⟨ha,no⟩,pa⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨a,aa,mem_sdiff.mpr ⟨pa,py⟩⟩)
  have size:(D.biUnion id).card ≤ (∑ l∈B,l.card) + ∑ l∈A,(l \ Y).card :=
    (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add card_biUnion_le card_biUnion_le))
  have sum:= sum_le_sum occ
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at sum
  rw [← sum_sdiff ad]
  unfold B at size
  omega
theorem avoid_seven {X a b:Finset α} {S:Finset (Finset α)} {x:α}
    (sub:b ⊆ X) (seven:b.card = 7) (s:S.card = 7)
    (cov:S.biUnion id = X.erase x) (used:a∈S)
    (meet:∀ l∈S,(b∩l).card ≤ 1) (dj:Disjoint a b):x∈b:= by
  by_contra n
  have sb:b ⊆ (S.erase a).biUnion id:= by
    intro p pb
    have px:p∈S.biUnion id:= by
      rw [cov]
      exact mem_erase.mpr ⟨by rintro rfl; exact n pb,sub pb⟩
    obtain ⟨l,hl,pl⟩:= mem_biUnion.mp px
    refine mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨?_,hl⟩,pl⟩
    rintro rfl
    exact disjoint_left.mp dj pl pb
  have u:= bound_on_lines sb (fun l hl => meet l (mem_erase.mp hl).2)
  rw [seven,card_erase_of_mem used,s] at u
  omega
theorem six_alone {D S:Finset (Finset α)}
    (cap:∀ l∈D,l.card ≤ 7)
    (thin:(S∩D).card ≤ 2∧((S∩D).card = 2 → ((S∩D).biUnion id).card = 14))
    {a:Finset α} (ad:a∈D) (used:a∈S) (six:a.card = 6) :
    ∀ b∈D,b ≠ a → b ∉ S:= by
  intro b bd ba bs
  have sub:({b,a}:Finset (Finset α)) ⊆ S∩D:= by
    exact insert_subset (mem_inter.mpr ⟨bs,bd⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨used,ad⟩))
  have eq:= eq_of_subset_of_card_le sub ((show (S∩D).card ≤ 2 from thin.1).trans
    (by simp [ba]))
  have h:= thin.2 (by rw [← eq]; simp [ba])
  rw [← eq,biUnion_insert,singleton_biUnion,id_eq,id_eq] at h
  have:= card_union_le b a
  have:= cap b bd
  omega
theorem six_cost {D U K:Finset (Finset α)} {Z:Finset α}
    (ud:U ⊆ D) (kd:K ⊆ D) (uk:Disjoint U K)
    (choice:∀ a∈U,∃ x∈Z,∀ b∈K,Disjoint a b → x∈b)
    (distinct:∀ b∈K,(U.filter fun a => Disjoint a b).card ≤ 1)
    (price:ℕ) (total:(∑ l∈D,l.card) ≤ (D.biUnion id).card + price) :
    (K.Nonempty → U.card ≤ 1 + price) ∧
    (U.Nonempty → K.card ≤ 1 + price) ∧
    (2 ≤ U.card → K.card ≤ price):= by
  have charge (A:Finset (Finset α)) (ad:A ⊆ D)
      (meet:∀ a∈A,∃ b∈D,b ∉ A∧¬ Disjoint a b):A.card ≤ price:= by
    have h:= charges ad meet
    omega
  have many (h:2 ≤ U.card) (b:Finset α) (hb:b∈K):∃ a∈U,¬ Disjoint a b:= by
    by_contra! all
    have e:= distinct b hb
    rw [filter_true_of_mem all] at e
    omega
  refine ⟨?_,?_,?_⟩
  · rintro ⟨b,hb⟩
    let A:= U.filter fun a => ¬ Disjoint a b
    have t:A.card ≤ price:= by
      apply charge _ ((filter_subset _ _).trans ud)
      intro a ha
      exact ⟨b,kd hb,fun h => disjoint_left.mp uk (mem_filter.mp h).1 hb,(mem_filter.mp ha).2⟩
    have h:= distinct b hb
    have e:= card_filter_add_card_filter_not (s:= U) (fun a => Disjoint a b)
    unfold A at t
    omega
  · rintro ⟨a,ha⟩
    obtain ⟨x,_,hx⟩:= choice a ha
    have na:a ∉ K:= disjoint_left.mp uk ha
    by_cases has:∃ t∈K,x∈t
    · obtain ⟨t,ht,xt⟩:= has
      have e:(K.erase t).card ≤ price:= by
        apply charge _ ((erase_subset ..).trans kd)
        intro b hb
        obtain ⟨_,bk⟩:= mem_erase.mp hb
        by_cases ab:Disjoint a b
        · exact ⟨t,kd ht,notMem_erase _ _,fun dj => disjoint_left.mp dj (hx b bk ab) xt⟩
        exact ⟨a,ud ha,fun e => na (mem_erase.mp e).2,fun dj => ab dj.symm⟩
      rw [card_erase_of_mem ht] at e
      omega
    · have e:K.card ≤ price:= by
        apply charge K kd
        intro b hb
        exact ⟨a,ud ha,na,fun dj => has ⟨b,hb,hx b hb dj.symm⟩⟩
      omega
  · intro h
    apply charge K kd
    intro b hb
    obtain ⟨a,ha,ab⟩:= many h b hb
    exact ⟨a,ud ha,disjoint_left.mp uk ha,fun dj => ab dj.symm⟩
theorem used_sixes {D:Finset (Finset α)} {X Z:Finset α} {S:α → Finset (Finset α)}
    (sub:∀ l∈D,l ⊆ X)
    (cap:∀ l∈D,l.card ≤ 7)
    (small:∀ b∈D,b.card = 7 → (Z∩b).card ≤ 1)
    (cov:∀ x∈Z,(S x).card = 7∧(S x).biUnion id = X.erase x)
    (meet:∀ x∈Z,∀ b∈D,∀ l∈S x,b ≠ l → (b∩l).card ≤ 1)
    (thin:∀ x∈Z,((S x)∩D).card ≤ 2 ∧
      (((S x)∩D).card = 2 → (((S x)∩D).biUnion id).card = 14))
    (price:ℕ) (low:price ≤ 1)
    (total:(∑ l∈D,l.card) ≤ (D.biUnion id).card + price) :
    let U:= D.filter fun a => a.card = 6∧∃ x∈Z,a∈S x
    let K:= D.filter fun b => b.card = 7
    (1 ≤ K.card → U.card ≤ 1 + price) ∧
    (2 ≤ K.card → U.card ≤ price) ∧
    (3 ≤ K.card → U.card = 0):= by
  intro U K
  have uk:Disjoint U K:= by
    refine disjoint_left.mpr fun a u k => ?_
    have six:= (mem_filter.mp u).2.1
    have seven:= (mem_filter.mp k).2
    omega
  have disj (a) (au:a∈U) (x) (xz:x∈Z) (used:a∈S x)
      (b) (bk:b∈K) (dj:Disjoint a b):x∈b:= by
    obtain ⟨bd,seven⟩:= mem_filter.mp bk
    obtain ⟨ad,six,_⟩:= mem_filter.mp au
    have ba:b ≠ a:= by rintro rfl; omega
    have n:= six_alone cap (thin x xz) ad used six b bd ba
    exact avoid_seven (sub b bd) seven (cov x xz).1 (cov x xz).2 used
      (fun l hl => meet x xz b bd l hl (fun e => n (e.symm ▸ hl))) dj
  have choose (a) (au:a∈U):∃ x∈Z,∀ b∈K,Disjoint a b → x∈b:= by
    obtain ⟨x,hx,u⟩:= (mem_filter.mp au).2.2
    exact ⟨x,hx,disj a au x hx u⟩
  have distinct (b) (bk:b∈K):(U.filter fun a => Disjoint a b).card ≤ 1:= by
    apply card_le_one.mpr
    intro a ha c hc
    obtain ⟨au,ab⟩:= mem_filter.mp ha
    obtain ⟨cu,cb⟩:= mem_filter.mp hc
    obtain ⟨ad,six,x,hx,u⟩:= mem_filter.mp au
    obtain ⟨cd,_,y,hy,v⟩:= mem_filter.mp cu
    have xy:= card_le_one.mp (small b (mem_filter.mp bk).1 (mem_filter.mp bk).2)
      x (mem_inter.mpr ⟨hx,disj a au x hx u b bk ab⟩)
      y (mem_inter.mpr ⟨hy,disj c cu y hy v b bk cb⟩)
    subst y
    by_contra ne
    exact six_alone cap (thin x hx) ad u six c cd (Ne.symm ne) v
  obtain ⟨h₁,h₂,h₃⟩:= six_cost (U:= U) (K:= K) (filter_subset _ _) (filter_subset _ _) uk choose distinct price total
  refine ⟨fun h => h₁ (card_pos.mp h),?_,?_⟩
  · intro h
    by_contra! large
    have:= h₂ (card_pos.mp (by omega:0 < U.card))
    have:= h₃ (by omega:2 ≤ U.card)
    omega
  · intro h
    by_contra! large
    have:= h₂ (card_pos.mp (by omega:0 < U.card))
    omega
theorem seven_pair {D:Finset (Finset α)} {X Z:Finset α} {S:α → Finset (Finset α)}
    (zx:Z ⊆ X) (zd:Z ⊆ D.biUnion id)
    (sub:∀ l∈D,l ⊆ X)
    (small:∀ b∈D,b.card = 7 → (Z∩b).card ≤ 1)
    (cov:∀ x∈Z,(S x).card = 7∧(S x).biUnion id = X.erase x)
    (meet:∀ x∈Z,∀ b∈D,∀ l∈S x,b ≠ l → (b∩l).card ≤ 1)
    (unique:∀ W ⊆ D,W.card = 2 → (W.biUnion id).card = 14 →
      ((X.filter fun x => W ⊆ S x)∩D.biUnion id).card ≤ 1)
    {a b:Finset α} (ad:a∈D) (bd:b∈D)
    (sa:a.card = 7) (sb:b.card = 7) (ab:Disjoint a b) :
    let J:= (X.filter fun x => ({a,b}:Finset (Finset α)) ⊆ S x)∩D.biUnion id
    J.card ≤ 1∧(Z.filter fun x => a∈S x) ⊆ J ∪ (Z∩b) ∧
    (Z.filter fun x => a∈S x).card ≤ 2:= by
  intro J
  have ne:a ≠ b:= by
    rintro rfl
    have:= disjoint_self.mp ab
    simp [this] at sa
  have cj:J.card ≤ 1:= by
    apply unique _ (insert_subset ad (singleton_subset_iff.mpr bd)) (by simp [ne])
    rw [biUnion_insert,singleton_biUnion,id_eq,id_eq,card_union_of_disjoint ab,sa,sb]
  have incl:(Z.filter fun x => a∈S x) ⊆ J ∪ (Z∩b):= by
    intro x hx
    obtain ⟨xz,u⟩:= mem_filter.mp hx
    by_cases v:b∈S x
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_filter.mpr ⟨zx xz,
        insert_subset u (singleton_subset_iff.mpr v)⟩,zd xz⟩)
    have xb:= avoid_seven (sub b bd) sb (cov x xz).1 (cov x xz).2 u
      (fun l hl => meet x xz b bd l hl (fun e => v (e.symm ▸ hl))) ab
    exact mem_union_right _ (mem_inter.mpr ⟨xz,xb⟩)
  exact ⟨cj,incl,(card_le_card incl).trans ((card_union_le ..).trans
    (Nat.add_le_add cj (small b bd sb)))⟩
theorem isolated {D:Finset (Finset α)}
    (total:(∑ l∈D,l.card) ≤ (D.biUnion id).card + 1)
    {a b c:Finset α} (ad:a∈D) (bd:b∈D) (cd:c∈D)
    (ab:a ≠ b) (ac:a ≠ c) (bc:b ≠ c) (hit:¬ Disjoint a b) :
    Disjoint a c:= by
  by_contra bad
  have s:({b,c}:Finset (Finset α)) ⊆ D:= insert_subset bd (singleton_subset_iff.mpr cd)
  have n:a ∉ ({b,c}:Finset (Finset α)):= by simp [ab,ac]
  have h:= charges s (by
    intro t ht
    refine ⟨a,ad,n,?_⟩
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact fun dj => hit dj.symm
    · exact fun dj => bad dj.symm)
  rw [card_insert_of_notMem (by simp [bc]),card_singleton] at h
  omega
end FourGrid
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A:Finset Point} {S:Point → Finset (Finset Point)} {R W:Finset (Finset Point)}
theorem poly_ten (h:IsGC 7 A) (cap:Capped A 7)
    (cov:∀ y∈A,IsCover A y (S y))
    (three:∀ a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (pair:W.card = 2):(A.filter fun x => W ⊆ S x).card ≤ 10:= by
  by_contra! big
  obtain ⟨E,sub,sz,m,_⟩:= fixed_union h cov (W:= W) (by omega)
    (card_pos.mp (by omega)) (by rw [pair]; norm_num [tri]; omega)
  have lo:= card_le_card sub
  have total:= m.2
  by_cases eq:E.card = 2
  · rw [eq] at total
    have le:= calc
      (E.biUnion id).card ≤ ∑ t∈E,t.card:= card_biUnion_le
      _ ≤ ∑ _t∈E,7:= sum_le_sum fun t ht => (m.1 t ht).le cap
      _ = 14:= by rw [sum_const,smul_eq_mul,eq]
    change _ + 21 = 36 at total
    omega
  have cW:E.card = 3:= by omega
  obtain ⟨a,b,c,_,_,_,rfl⟩:= card_eq_three.mp cW
  have la:= m.1 a (by simp)
  have lb:= m.1 b (by simp)
  have lc:= m.1 c (by simp)
  have ca:= la.le cap
  have cb:= lb.le cap
  have cc:= lc.le cap
  rw [cW] at total
  have exactSize:(a ∪ (b ∪ c)).card + 15 = 36:= by
    simpa only [biUnion_insert,singleton_biUnion,id_eq] using total
  have x:= card_union_add_card_inter a (b ∪ c)
  have y:= card_union_add_card_inter b c
  have dis:Disjoint a (b ∪ c):= disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  obtain ⟨u,v⟩:= disjoint_union_right.mp dis
  exact three a b c la lb lc (by omega) (by omega) (by omega) u v
    (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)))
theorem poly_pair_unique (h:IsGC 7 A) (cap:Capped A 7)
    (cov:∀ y∈A,IsCover A y (S y))
    (three:∀ a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (lines:∀ t∈R,IsLine A t) (count:R.card = 5)
    (priv:∀ t∈R,5 ≤ (t \ (R.erase t).biUnion id).card)
    (miss:(A \ R.biUnion id).card = 6) (force:∀ y∈A \ R.biUnion id,R ⊆ S y)
    (inside:W ⊆ R) (pair:W.card = 2) (large:(W.biUnion id).card = 14) :
    ((A.filter fun x => W ⊆ S x)∩R.biUnion id).card ≤ 1:= by
  let U:= A.filter fun x => W ⊆ S x
  let D:= A \ (W.biUnion id ∪ U)
  let F:= R \ W
  have mu:A \ R.biUnion id ⊆ U :=
    fun p hp => mem_filter.mpr ⟨(mem_sdiff.mp hp).1,inside.trans (force p hp)⟩
  have low:= card_le_card mu
  have non:U.Nonempty:= card_pos.mp (by omega)
  have high:U.card ≤ 10:= poly_ten h cap cov three pair
  obtain ⟨_,dep,_,size⟩:= common_rest h cov (W:= W) (d:= 5) (by omega) non
  change (W.biUnion id).card + U.card + D.card = 36 at size
  have f:F.card = 3:= by unfold F; rw [card_sdiff_of_subset inside,count,pair]
  have dr:D ⊆ F.biUnion id:= by
    intro p hp
    obtain ⟨pa,pn⟩:= mem_sdiff.mp hp
    have pr:p∈R.biUnion id:= by
      by_contra no
      exact pn (mem_union_right _ (mu (mem_sdiff.mpr ⟨pa,no⟩)))
    obtain ⟨t,ht,pt⟩:= mem_biUnion.mp pr
    exact mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨ht,fun tw =>
      pn (mem_union_left _ (mem_biUnion.mpr ⟨t,tw,pt⟩))⟩,pt⟩
  have big (t) (ht:t∈F):5 ≤ (D \ (F.erase t).biUnion id).card:= by
    obtain ⟨tr,tw⟩:= mem_sdiff.mp ht
    have pnon:(D \ (F.erase t).biUnion id).Nonempty:= by
      by_contra no
      have psub:t \ (R.erase t).biUnion id ⊆ U \ (A \ R.biUnion id):= by
        intro p hp
        obtain ⟨pt,other⟩:= mem_sdiff.mp hp
        refine mem_sdiff.mpr ⟨?_,fun q => (mem_sdiff.mp q).2 (mem_biUnion.mpr ⟨t,tr,pt⟩)⟩
        by_contra pu
        apply no
        refine ⟨p,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(lines _ tr).sub pt,?_⟩,?_⟩⟩
        · intro q
          obtain ⟨v,hv,pv⟩:= mem_biUnion.mp ((mem_union.mp q).resolve_right pu)
          exact other (mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨fun eq => tw (eq ▸ hv),inside hv⟩,pv⟩)
        · intro q
          obtain ⟨v,hv,pv⟩:= mem_biUnion.mp q
          obtain ⟨ne,vf⟩:= mem_erase.mp hv
          exact other (mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨ne,(mem_sdiff.mp vf).1⟩,pv⟩)
      have v:= (priv _ tr).trans (card_le_card psub)
      rw [card_sdiff_of_subset mu,miss] at v
      omega
    have sz:(F.erase t).card = 2:= by rw [card_erase_of_mem ht,f]
    have v:= private_count (A:= A) (D:= D) sdiff_subset dep (G:= F.erase t)
      (fun v hv => lines _ (mem_sdiff.mp (mem_erase.mp hv).2).1) (by omega) pnon
    omega
  have v:= (private_sum dr big).1
  have rest:U \ R.biUnion id = A \ R.biUnion id:= by
    apply Subset.antisymm
    · exact sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _)
    · exact fun p hp => mem_sdiff.mpr ⟨mu hp,(mem_sdiff.mp hp).2⟩
  have cc:= card_sdiff_add_card_inter U (R.biUnion id)
  rw [rest,miss] at cc
  change (U∩R.biUnion id).card ≤ 1
  omega
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {X Z:Finset Point} {S:Point → Finset (Finset Point)}
    {D:Finset (Finset Point)}
theorem grid_short (gc:IsGC 7 X) (cap:Capped X 7)
    (low:∀ W:Finset (Finset Point),(∀ t∈W,IsLine X t) → W.card ≤ 4 →
      (W.biUnion id).card ≤ 25)
    (cov:∀ x∈X,IsCover X x (S x))
    {l:Finset Point} (hl:IsLine X l) (len:l.card = 5 ∨ l.card = 6) :
    (users X S l).card ≤ l.card + 1:= by
  by_contra! big
  obtain ⟨W,lw,m,sz,_,u⟩:= short_caps gc cov hl (by omega) (by
    unfold BinaryGrowth.Excess
    omega)
  have count:= m.2
  by_cases k:W.card = 3
  · have all:= calc
      (W.biUnion id).card ≤ ∑ t∈W,t.card:= card_biUnion_le
      _ = l.card + ∑ t∈W.erase l,t.card:= (add_sum_erase W (fun t => t.card) lw).symm
      _ ≤ l.card + ∑ _t∈W.erase l,7:= Nat.add_le_add_left
        (sum_le_sum fun t ht => (m.1 t (mem_erase.mp ht).2).le cap) _
      _ = l.card + 14:= by rw [sum_const,smul_eq_mul,card_erase_of_mem lw,k]
    rw [k] at count
    change (W.biUnion id).card + 15 = 36 at count
    omega
  by_cases k':W.card = 4
  · have t:= low W m.1 k'.le
    rw [k'] at count
    change (W.biUnion id).card + 10 = 36 at count
    omega
  rw [show W.card = 5 by omega] at u
  change (users X S l).card = 6 at u
  omega
theorem grid_seven (gc:IsGC 7 X) (cap:Capped X 7)
    (flat:∀ a b c,IsLine X a → IsLine X b → IsLine X c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (cov:∀ x∈X,IsCover X x (S x))
    {l:Finset Point} (hl:IsLine X l) (len:l.card = 7) :
    (users X S l).card ≤ 11:= by
  by_contra! big
  rcases seven_caps gc cap cov hl len (by omega) with ⟨W,_,s,m,_⟩|⟨h,_⟩|⟨h,_⟩
  · obtain ⟨a,b,c,_,_,_,rfl⟩:= card_eq_three.mp s
    have la:= m.1 a (by simp)
    have lb:= m.1 b (by simp)
    have lc:= m.1 c (by simp)
    have ca:= la.le cap
    have cb:= lb.le cap
    have cc:= lc.le cap
    have total:= m.2
    rw [s] at total
    have exactSize:(a ∪ (b ∪ c)).card + 15 = 36:= by
      simpa only [biUnion_insert,singleton_biUnion,id_eq] using total
    have x:= card_union_add_card_inter a (b ∪ c)
    have y:= card_union_add_card_inter b c
    have dis:Disjoint a (b ∪ c):= disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    obtain ⟨u,v⟩:= disjoint_union_right.mp dis
    exact flat a b c la lb lc (by omega) (by omega) (by omega) u v
      (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)))
  · omega
  · omega
theorem grid_cap (gc:IsGC 7 X) (cap:Capped X 7)
    (flat:∀ a b c,IsLine X a → IsLine X b → IsLine X c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (low:∀ W:Finset (Finset Point),(∀ t∈W,IsLine X t) → W.card ≤ 4 →
      (W.biUnion id).card ≤ 25)
    (cov:∀ x∈X,IsCover X x (S x)) (zx:Z ⊆ X) (zd:Z ⊆ D.biUnion id)
    (miss:(X \ D.biUnion id).card = 6) (force:∀ y∈X \ D.biUnion id,D ⊆ S y)
    {l:Finset Point} (hl:IsLine X l) (ld:l∈D) (min:5 ≤ l.card) :
    let f:= (Z.filter fun x => l∈S x).card
    (l.card = 5 → f = 0)∧(l.card = 6 → f ≤ 1)∧(l.card = 7 → f ≤ 5):= by
  intro f
  have sub:(X \ D.biUnion id) ∪ (Z.filter fun x => l∈S x) ⊆ users X S l:= by
    refine union_subset ?_ ?_
    · exact fun y hy => mem_filter.mpr ⟨(mem_sdiff.mp hy).1,force y hy ld⟩
    · exact fun y hy => mem_filter.mpr ⟨zx (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
  have n:= card_le_card sub
  rw [card_union_of_disjoint (disjoint_left.mpr
    (fun x hx hz => (mem_sdiff.mp hx).2 (zd (mem_filter.mp hz).1))),miss] at n
  change 6 + f ≤ (users X S l).card at n
  by_cases seven:l.card = 7
  · have:= grid_seven gc cap flat cov hl seven
    omega
  have lim:= hl.le cap
  have:= grid_short gc cap low cov hl (by omega)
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
  ∃ l∈D,(l∩Z).card = 5
theorem no_sevens {D U:Finset (Finset α)} {Z:Finset α}
    (size:D.card = 5) (full:(D.biUnion id).card = 30)
    (cover:Z ⊆ D.biUnion id) (zs:Z.card = 12)
    (cap:∀ l∈D,l.card ≤ 6)
    (ud:U ⊆ D) (active:∀ l∈U,(l∩Z).card = 3) :
    U.card ≤ 4 ∧
    (∀ c:Finset α,(∀ a∈D,(c∩a).card ≤ 1) → (c∩Z).card = 5 → U.card ≤ 3):= by
  have tot:(∑ l∈D,l.card) ≤ 30:= by
    have s:= sum_le_sum cap
    rw [sum_const,smul_eq_mul,size] at s
    exact s
  have dis:(D:Set (Finset α)).PairwiseDisjoint id:= by
    intro a ha b hb ne
    by_contra n
    have h:= charges (singleton_subset_iff.mpr ha) (by
      intro t ht
      obtain rfl:= mem_singleton.mp ht
      exact ⟨b,hb,by simp [Ne.symm ne],n⟩)
    rw [card_singleton] at h
    omega
  have sum:(∑ l∈D,(l∩Z).card) = 12:= by
    have eq:D.biUnion (fun l => l∩Z) = Z:= by
      ext x
      constructor
      · intro hx
        obtain ⟨l,_,h⟩:= mem_biUnion.mp hx
        exact (mem_inter.mp h).2
      intro hx
      obtain ⟨l,hl,xl⟩:= mem_biUnion.mp (cover hx)
      exact mem_biUnion.mpr ⟨l,hl,mem_inter.mpr ⟨xl,hx⟩⟩
    rw [← card_biUnion (show (D:Set (Finset α)).PairwiseDisjoint
      (fun l => l∩Z) from fun a ha b hb ne =>
        (dis ha hb ne).mono inter_subset_left inter_subset_left),eq,zs]
  have val:(∑ l∈U,(l∩Z).card) = U.card * 3:= by
    rw [sum_congr rfl active,sum_const,smul_eq_mul]
  have le:= sum_le_sum_of_subset (f:= fun l => (l∩Z).card) ud
  refine ⟨by omega,?_⟩
  intro c meet five
  have single (a) (ha:a∈D):1 ≤ (a∩Z).card:= by
    by_contra! bad
    have alt:c∩Z ⊆ (D.erase a).biUnion id:= by
      intro p hp
      obtain ⟨_,pz⟩:= mem_inter.mp hp
      obtain ⟨l,hl,pl⟩:= mem_biUnion.mp (cover pz)
      have n:l ≠ a:= by
        rintro rfl
        have pos:0 < (l∩Z).card:= card_pos.mpr ⟨p,mem_inter.mpr ⟨pl,pz⟩⟩
        omega
      exact mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨n,hl⟩,pl⟩
    have w:= bound_on_lines alt (by
      intro l hl
      exact (card_le_card (inter_subset_inter_right (show c∩Z ⊆ c from inter_subset_left))).trans
        (meet _ (mem_erase.mp hl).2))
    rw [card_erase_of_mem ha,size,five] at w
    omega
  have rem:= sum_le_sum (s:= D \ U) (fun l hl => single l (mem_sdiff.mp hl).1)
  rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset ud,size] at rem
  rw [← sum_sdiff ud,val] at sum
  omega
end FourGrid
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
namespace Demand
variable {A Z l:Finset Point} {S:Point → Finset (Finset Point)}
    {G:Finset (Finset (Finset Point))} {B C E F L:Finset (Finset Point)}
theorem five (gc:IsGC 7 A)
    (low:∀ D:Finset (Finset Point),(∀ t∈D,IsLine A t) → D.card ≤ 4 →
      (D.biUnion id).card ≤ 25)
    (fam:∀ R,R∈G ↔ (∀ t∈R,IsLine A t)∧R.card = 5∧(R.biUnion id).card = 30)
    (cov:∀ x∈A,IsCover A x (S x)) (hl:IsLine A l) (sz:l.card = 5)
    (out:l ∉ G.biUnion id):(users A S l).card ≤ 4:= by
  by_contra! many
  obtain ⟨W,lw,full,sizes,_,_⟩:= short_caps gc cov hl (by omega)
    (Or.inr (Or.inl ⟨sz.le,many⟩))
  have v:= full.2
  rcases sizes with w | ⟨w,_⟩
  · have c:W.card = 4:= by omega
    have n:= low W full.1 c.le
    rw [c] at v
    unfold tri at v
    omega
  · have c:W.card = 5:= by omega
    rw [c] at v
    unfold tri at v
    exact out (mem_biUnion.mpr ⟨W,(fam W).mpr ⟨full.1,c,by omega⟩,lw⟩)
theorem ext_six_cap (gc:IsGC 7 A) (cap:Capped A 7)
    (low:∀ D:Finset (Finset Point),(∀ t∈D,IsLine A t) → D.card ≤ 4 →
      (D.biUnion id).card ≤ 25)
    (cov:∀ x∈A,IsCover A x (S x)) (hl:IsLine A l) (sz:l.card = 6) :
    (users A S l).card ≤ 7:= by
  by_contra! many
  obtain ⟨W,lw,full,sizes,_,_⟩:= short_caps gc cov hl (by omega) (Or.inl ⟨sz.le,many⟩)
  have v:= full.2
  rcases sizes with w | ⟨w,_⟩
  · have c:W.card = 3:= by omega
    have n:= sum_le_sum (s:= W.erase l) (g:= fun _ => 7)
      (fun a ha => (full.1 a (mem_erase.mp ha).2).le cap)
    rw [sum_const,smul_eq_mul,card_erase_of_mem lw,c] at n
    have u:(W.biUnion id).card ≤ ∑ t∈W,t.card:= card_biUnion_le
    rw [← sum_erase_add _ _ lw] at u
    rw [c] at v
    unfold tri at v
    omega
  · have c:W.card = 4:= by omega
    have n:= low W full.1 c.le
    rw [c] at v
    unfold tri at v
    omega
theorem count {k:ℕ} (bound:∀ l∈B,(users A S l∩Z).card ≤ k)
    (sub:Z ⊆ A):(∑ x∈Z,(S x∩B).card) ≤ k * B.card:= by
  have eq (x):(S x∩B).card = ∑ t∈B,if t∈S x then 1 else 0:= by
    rw [← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,smul_eq_mul,mul_one]
  rw [sum_congr rfl (fun x _ => eq x),sum_comm]
  have e (t):Z.filter (fun x => t∈S x) = users A S t∩Z:= by
    ext x
    simp only [mem_filter,mem_inter,users]
    exact ⟨fun h => ⟨⟨sub h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  have inc (t) (ht:t∈B):(∑ x∈Z,if t∈S x then 1 else 0) ≤ k:= by
    rw [← sum_filter,e,sum_const,smul_eq_mul,mul_one]
    exact bound t ht
  exact (sum_le_sum inc).trans (by rw [sum_const,smul_eq_mul,mul_comm])
theorem seven (gc:IsGC 7 A) (cap:Capped A 7)
    (cov:∀ x∈A,IsCover A x (S x))
    (low:∀ D:Finset (Finset Point),(∀ t∈D,IsLine A t) → D.card ≤ 4 →
      (D.biUnion id).card ≤ 25)
    (flat:∀ a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (line:IsLine A l) (sz:l.card = 7) {M:Finset Point} (m:M.card = 6)
    (miss:M ⊆ users A S l) (off:Disjoint M Z):(users A S l∩Z).card ≤ 5:= by
  have hi:(users A S l).card ≤ 11:= by
    by_contra! many
    have:= pencil_many gc cap cov low flat line sz (by omega)
    omega
  have inc:M ∪ (users A S l∩Z) ⊆ users A S l:= union_subset miss inter_subset_left
  have h:= card_le_card inc
  rw [card_union_of_disjoint (off.mono_right inter_subset_right),m] at h
  omega
end Demand
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7.Demand
open Finset
open scoped Classical
variable {A Z a:Finset Point} {S:Point → Finset (Finset Point)}
    {G:Finset (Finset (Finset Point))} {B C E F L R:Finset (Finset Point)}
theorem overlap (ab:a∈B) (ar:a∈R)
    (hit:∀ t∈B,t∈C → t ∉ R → (t∩a).Nonempty) :
    (B.biUnion id).card + (B∩C).card ≤ (∑ t∈B,t.card) + (B∩R).card:= by
  have sub:B.biUnion id ⊆ a ∪ B.biUnion (fun t => t \ a):= by
    intro y hy
    obtain ⟨t,ht,yt⟩:= mem_biUnion.mp hy
    by_cases ya:y∈a
    · exact mem_union_left _ ya
    · exact mem_union_right _ (mem_biUnion.mpr ⟨t,ht,mem_sdiff.mpr ⟨yt,ya⟩⟩)
  have size:= (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  have one (t) (ht:t∈B) :
      (t \ a).card + (if t∈C then 1 else 0) + (if t = a then a.card else 0) ≤
        t.card + (if t∈R then 1 else 0):= by
    by_cases ta:t = a
    · subst t
      simp [ar]
      split <;> omega
    have eq:= card_sdiff_add_card_inter t a
    have pos (c:t∈C) (r:t ∉ R):= card_pos.mpr (hit t ht c r)
    split_ifs <;> grind
  have agg:= sum_le_sum one
  simp only [sum_add_distrib,sum_ite_eq',if_pos ab,← sum_filter,filter_mem_eq_inter,
    sum_const,smul_eq_mul,mul_one] at agg
  omega
theorem paid (gc:IsGC 7 A) (cap:Capped A 7)
    (cov:∀ x∈A,IsCover A x (S x))
    (low:∀ D:Finset (Finset Point),(∀ t∈D,IsLine A t) → D.card ≤ 4 →
      (D.biUnion id).card ≤ 25)
    (flat:∀ a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (d:DenseFamily A R)
    (priv:∀ t∈R,5 ≤ (t \ (R.erase t).biUnion id).card)
    (force:∀ y∈A \ R.biUnion id,R ⊆ S y)
    (zx:Z ⊆ A) (zr:Z ⊆ R.biUnion id)
    (two:(R.filter fun l => l.card = 7).card ≤ 2) :
    (Z.filter fun x => (S x∩R).card = 2).card ≤ 1:= by
  let W:= R.filter fun l => l.card = 7
  let P:= Z.filter fun x => (S x∩R).card = 2
  have eq (x) (hx:x∈P):S x∩R = W∧(W.biUnion id).card = 14:= by
    obtain ⟨xz,n⟩:= mem_filter.mp hx
    have big:= (H1Cap.reuse cap low flat d.2.1 d.1 d.2.2 (zr xz) (cov x (zx xz))).2 n
    obtain ⟨a,b,_,ab⟩:= card_eq_two.mp n
    have sub:S x∩R ⊆ W:= by
      have ar:a∈R:= (mem_inter.mp (show a∈S x∩R by rw [ab]; simp)).2
      have br:b∈R:= (mem_inter.mp (show b∈S x∩R by rw [ab]; simp)).2
      have al:= (d.2.1 a ar).le cap
      have bl:= (d.2.1 b br).le cap
      have u:= card_union_le a b
      rw [ab,biUnion_insert,singleton_biUnion,id_eq,id_eq] at big
      rw [ab]
      intro l hl
      simp only [mem_insert,mem_singleton] at hl
      rcases hl with rfl|rfl
      · exact mem_filter.mpr ⟨ar,by omega⟩
      · exact mem_filter.mpr ⟨br,by omega⟩
    have e:= eq_of_subset_of_card_le sub (two.trans n.ge)
    exact ⟨e,e ▸ big⟩
  by_cases q:P.Nonempty
  · obtain ⟨x,hx⟩:= q
    have ww:= eq x hx
    have sz:W.card = 2:= ww.1 ▸ (mem_filter.mp hx).2
    have miss:(A \ R.biUnion id).card = 6:= by
      rw [card_sdiff_of_subset d.sub,d.2.2,gc.1]
    have bound:= poly_pair_unique gc cap cov flat d.2.1 d.1 priv miss force
      (show W ⊆ R from filter_subset _ _) sz ww.2
    refine le_trans (card_le_card ?_) bound
    intro y hy
    have yz:= (mem_filter.mp hy).1
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨zx yz,by rw [← (eq y hy).1]; exact inter_subset_left⟩,zr yz⟩
  · change P.card ≤ 1
    rw [not_nonempty_iff_eq_empty.mp q,card_empty]
    decide
end OMA.S_g_gasca_maeztu_7.Demand
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset MvPolynomial
open scoped Classical
variable {A B D M Y K l m t:Finset Point} {F:Finset (Finset Point)}
    {S:Point → Finset (Finset Point)}
theorem poly_add_row {d k:ℕ} (line:IsLine A t) (sub:B ⊆ A)
    (off:Disjoint B t) (sep:∀ x∈B,CanSep d B x)
    (on:Y ⊆ t) (few:Y.card ≤ d + 2) (n:Y.card = k) :
    (B ∪ Y).card = B.card + k∧∀ x∈B ∪ Y,CanSep (d + 1) (B ∪ Y) x:= by
  refine ⟨by rw [card_union_of_disjoint (off.mono_right on),n],?_⟩
  obtain ⟨v,_,rfl⟩:= line
  exact peel_sep (v:= v) (fun p hp h => disjoint_left.mp off hp (mem_filter.mpr ⟨sub hp,h⟩))
    (fun p hp => (mem_filter.mp (on hp)).2) sep few
theorem poly_miss_three (gc:IsGC 2 M) (ma:M ⊆ A) (tl:IsLine A t) (small:(M∩t).card ≤ 3) :
    ∃ B ⊆ M \ t,B.card = 3∧∀ p∈B,CanSep 1 B p:= by
  have cnt:M.card = 6:= gc.1
  have n:= card_sdiff_add_card_inter M t
  obtain ⟨Y,sub,sz⟩:= exists_subset_card_eq (show 2 ≤ (M \ t).card by omega)
  obtain ⟨y,z,ne,rfl⟩:= card_eq_two.mp sz
  let v:= join y z
  have pv:proper v:= join_proper ne
  have extra:∃ x∈M \ t,¬through v x:= by
    by_contra! no
    obtain ⟨w,pw,rfl⟩:= tl
    apply mul_ne_zero (form_ne_zero pv) (form_ne_zero pw)
    apply vanishing_zero gc
    · exact (totalDegree_mul ..).trans (Nat.add_le_add (form_degree _) (form_degree _))
    intro p hp
    rw [map_mul]
    by_cases on:through w p
    · rw [(form_through ..).mpr on,mul_zero]
    · have off:= no p (mem_sdiff.mpr ⟨hp,fun q => on (mem_filter.mp q).2⟩)
      rw [(form_through ..).mpr off,zero_mul]
  obtain ⟨x,hx,off⟩:= extra
  let T:= lineSet A v
  have on:({y,z}:Finset Point) ⊆ T:= by
    intro p hp
    refine mem_filter.mpr ⟨ma (mem_sdiff.mp (sub hp)).1,?_⟩
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact join_left _ _
    · exact join_right _ _
  have one:∀ p∈({x}:Finset Point),CanSep 0 {x} p:= by
    intro p hp
    rw [mem_singleton] at hp
    subst p
    exact ⟨1,by simp,by simp,by simp⟩
  obtain ⟨st,sp⟩:= poly_add_row (t:= T) (B:= {x}) ⟨v,pv,rfl⟩
    (singleton_subset_iff.mpr (ma (mem_sdiff.mp hx).1))
    (disjoint_singleton_left.mpr fun h => off (mem_filter.mp h).2) one on sz.le sz
  exact ⟨_,union_subset (singleton_subset_iff.mpr hx) sub,by rw [st,card_singleton],sp⟩
theorem poly_rank_users (h:IsGC 7 A) (cov:∀ y∈A,IsCover A y (S y))
    (ne:l ≠ t) (sub:Y ⊆ A \ (l ∪ t)) (sep:∀ p∈Y,CanSep 5 Y p)
    (usersK:K ⊆ users A S l∩users A S t) (dis:Disjoint Y K) (non:K.Nonempty) :
    Y.card + K.card ≤ 21:= by
  let W:Finset (Finset Point):= {l,t}
  let U:= A.filter fun x => W ⊆ S x
  have k:K ⊆ U:= by
    intro p hp
    obtain ⟨p1,p2⟩:= mem_inter.mp (usersK hp)
    exact mem_filter.mpr ⟨(mem_filter.mp p1).1,insert_subset (mem_filter.mp p1).2
      (singleton_subset_iff.mpr (mem_filter.mp p2).2)⟩
  obtain ⟨_,_,ind,_⟩:= common_rest h cov (W:= W) (d:= 5)
    (by simp [W,ne]) (non.mono k)
  have q:Y \ U ⊆ A \ (W.biUnion id ∪ U):= by
    intro p hp
    obtain ⟨py,pu⟩:= mem_sdiff.mp hp
    obtain ⟨pa,pl⟩:= mem_sdiff.mp (sub py)
    exact mem_sdiff.mpr ⟨pa,fun e => pl (by
      simpa only [W,biUnion_insert,singleton_biUnion,id_eq] using (mem_union.mp e).resolve_right pu)⟩
  have b:= ind _ q fun p hp => by
    obtain ⟨G,d,n,z⟩:= sep p (mem_sdiff.mp hp).1
    exact ⟨G,d,n,fun w hw => z w (mem_sdiff.mp hw).1⟩
  change (Y \ U).card + U.card ≤ 21 at b
  have v:(Y∩U) ∪ K ⊆ U:= union_subset inter_subset_right k
  have w:= card_le_card v
  rw [card_union_of_disjoint (dis.mono_left inter_subset_left)] at w
  have:= card_sdiff_add_card_inter Y U
  omega
theorem poly_budget (h:IsGC 7 A) (cov:∀ y∈A,IsCover A y (S y))
    (ne:l ≠ t) (lines:∀ r∈F,IsLine A r) (sz:F.card = 3)
    (large:∀ r∈F,5 ≤ (r \ (l ∪ t)).card)
    (dis:∀ r∈F,∀ s∈F,r ≠ s → Disjoint (r \ (l ∪ t)) s)
    (sub:B ⊆ A \ (l ∪ t)) (sep:∀ p∈B,CanSep 2 B p)
    (off:Disjoint (B ∪ K) (F.biUnion id))
    (usersK:K ⊆ users A S l∩users A S t) (bk:Disjoint B K) (non:K.Nonempty) :
    B.card + K.card ≤ 7:= by
  have ex (r) (hr:r∈F) (k:ℕ) (hk:k ≤ 5) :
      ∃ T ⊆ r \ (l ∪ t),T.card = k:= exists_subset_card_eq (hk.trans (large r hr))
  have ofr (r) (hr:r∈F):Disjoint B r∧Disjoint K r:= by
    apply disjoint_union_left.mp
    exact off.mono_right (fun p hp => mem_biUnion.mpr ⟨r,hr,hp⟩)
  have su (r) (hr:r∈F):r \ (l ∪ t) ⊆ A \ (l ∪ t) :=
    sdiff_subset_sdiff (lines _ hr).sub (Subset.refl _)
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩:= card_eq_three.mp sz
  have ha:a∈({a,b,c}:Finset (Finset Point)):= by simp
  have hb:b∈({a,b,c}:Finset (Finset Point)):= by simp
  have hc:c∈({a,b,c}:Finset (Finset Point)):= by simp
  obtain ⟨P,pa,np⟩:= ex a ha 4 (by decide)
  obtain ⟨Q,qb,nq⟩:= ex b hb 5 (by decide)
  obtain ⟨R,rc,nr⟩:= ex c hc 5 (by decide)
  have ps:P ⊆ a:= pa.trans sdiff_subset
  have qs:Q ⊆ b:= qb.trans sdiff_subset
  have rs:R ⊆ c:= rc.trans sdiff_subset
  obtain ⟨n1,s1⟩:= poly_add_row (lines a ha) (sub.trans sdiff_subset) (ofr a ha).1 sep ps np.le np
  have sub1:= union_subset sub (pa.trans (su a ha))
  obtain ⟨n2,s2⟩:= poly_add_row (lines b hb) (sub1.trans sdiff_subset)
    (disjoint_union_left.mpr ⟨(ofr b hb).1,(dis a ha b hb ab).mono_left pa⟩) s1 qs nq.le nq
  have sub2:= union_subset sub1 (qb.trans (su b hb))
  obtain ⟨n3,s3⟩:= poly_add_row (lines c hc) (sub2.trans sdiff_subset)
    (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨(ofr c hc).1,(dis a ha c hc ac).mono_left pa⟩,
      (dis b hb c hc bc).mono_left qb⟩) s2 rs (by omega) nr
  have d:= disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨bk,(ofr a ha).2.symm.mono_left ps⟩,(ofr b hb).2.symm.mono_left qs⟩,
    (ofr c hc).2.symm.mono_left rs⟩
  have v:= poly_rank_users h cov ne (union_subset sub2 (rc.trans (su c hc))) s3 usersK d non
  omega
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset MvPolynomial
open scoped Classical
variable {A P M K l m t:Finset Point} {F:Finset (Finset Point)}
    {S:Point → Finset (Finset Point)}
theorem poly_gc_sep (gc:IsGC 2 M) (B:Finset Point) (sub:B ⊆ M) :
    ∀ p∈B,CanSep 2 B p:= by
  intro p hp
  obtain ⟨Q,eq⟩:= interpolation_sep gc ⟨p,sub hp⟩
  refine ⟨Q.val,deg_mem _,?_,?_⟩
  · have e:= eq ⟨p,sub hp⟩
    change valAt p Q.val = _ at e
    simp only [if_true] at e
    rw [e]
    exact one_ne_zero
  intro q hq ne
  have e:= eq ⟨q,sub hq⟩
  change valAt q Q.val = _ at e
  exact e.trans (if_neg (fun h => ne (congrArg Subtype.val h)))
theorem poly_transversal (h:IsGC 7 A) (cov:∀ y∈A,IsCover A y (S y))
    (ne:l ≠ t) (lines:∀ r∈F,IsLine A r) (sz:F.card = 3)
    (large:∀ r∈F,5 ≤ (r \ (l ∪ t)).card)
    (dis:∀ r∈F,∀ s∈F,r ≠ s → Disjoint (r \ (l ∪ t)) s)
    (gc:IsGC 2 M) (sub:M ∪ P ⊆ A \ l) (off:Disjoint (M ∪ P) (F.biUnion id))
    (miss:Disjoint M m) (ml:IsLine A m) (pm:P ⊆ m) (five:P.card = 5)
    (tl:IsLine A t) (small:(M∩t).card ≤ 3)
    (usersK:K ⊆ users A S l∩users A S t) (kp:K ⊆ P) (many:2 ≤ K.card) :
    K.card ≤ (M∩t).card + 1∧(P∩t).Nonempty:= by
  have ma:M ⊆ A:= (subset_union_left.trans sub).trans sdiff_subset
  have ms:M \ t ⊆ A \ (l ∪ t):= by
    intro p hp
    obtain ⟨q,r⟩:= mem_sdiff.mp hp
    obtain ⟨a,b⟩:= mem_sdiff.mp (sub (mem_union_left _ q))
    exact mem_sdiff.mpr ⟨a,fun e => (mem_union.mp e).elim b r⟩
  have bk:Disjoint (M \ t) K:= (miss.mono_right (kp.trans pm)).mono_left sdiff_subset
  have boff:Disjoint ((M \ t) ∪ K) (F.biUnion id) :=
    off.mono_left (union_subset_union sdiff_subset kp)
  constructor
  · have v:= poly_budget h cov ne lines sz large dis ms (poly_gc_sep gc _ sdiff_subset)
      boff usersK bk (card_pos.mp (by omega))
    have cnt:M.card = 6:= gc.1
    have:= card_sdiff_add_card_inter M t
    omega
  by_contra no
  obtain ⟨J,jk,nj⟩:= exists_subset_card_eq many
  obtain ⟨B,bm,nb,sp⟩:= poly_miss_three gc ma tl small
  have jp:= jk.trans kp
  have nn:(P \ J).card = 3:= by rw [card_sdiff_of_subset jp,five,nj]
  have ba:= bm.trans sdiff_subset
  obtain ⟨sum,sep⟩:= poly_add_row ml (ba.trans ma) (miss.mono_left ba) sp
    (sdiff_subset.trans pm:P \ J ⊆ m) nn.le nn
  have ss:P \ J ⊆ A \ (l ∪ t):= by
    intro p hp
    obtain ⟨q,_⟩:= mem_sdiff.mp hp
    obtain ⟨a,b⟩:= mem_sdiff.mp (sub (mem_union_right _ q))
    exact mem_sdiff.mpr ⟨a,fun e => (mem_union.mp e).elim b
      (fun g => no ⟨p,mem_inter.mpr ⟨q,g⟩⟩)⟩
  have os:Disjoint (B ∪ (P \ J) ∪ J) (F.biUnion id) :=
    off.mono_left (union_subset (union_subset_union ba sdiff_subset) (jp.trans subset_union_right))
  have bj:Disjoint (B ∪ (P \ J)) J :=
    disjoint_union_left.mpr ⟨(bk.mono_left bm).mono_right jk,
      disjoint_left.mpr fun p hp q => (mem_sdiff.mp hp).2 q⟩
  have v:= poly_budget h cov ne lines sz large dis (union_subset (bm.trans ms) ss)
    sep os (jk.trans usersK) bj (card_pos.mp (by omega))
  omega
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A l t:Finset Point} {R F:Finset (Finset Point)}
    {S:Point → Finset (Finset Point)}
theorem poly_rich_transversal (h:IsGC 7 A) (cap:Capped A 7)
    (cov:∀ y∈A,IsCover A y (S y))
    (lines:∀ r∈R,IsLine A r) (sz:R.card = 5)
    (gc:IsGC 2 (A \ R.biUnion id)) (force:∀ p∈A \ R.biUnion id,R ⊆ S p)
    (reuse:∀ x∈R.biUnion id,(S x∩R).card ≤ 2 ∧
      ((S x∩R).card = 2 → ((S x∩R).biUnion id).card = 14))
    (hl:l∈R) (seven:l.card = 7) (eleven:(users A S l).card = 11)
    (sub:F ⊆ R.erase l) (szF:F.card = 3)
    (eq:(insert l F).biUnion id = A \ users A S l)
    (rows:∀ r∈F,(r \ l).card = 6)
    (out:t ∉ R) (small:(t∩(A \ R.biUnion id)).card ≤ 3) :
    let P:= users A S l \ (A \ R.biUnion id)
    let K:= P∩users A S t
    2 ≤ K.card → K.card + 3 + (l∩t).card ≤ t.card ∧
      K.card ≤ (t∩(A \ R.biUnion id)).card + 1∧(P∩t).Nonempty:= by
  intro P K many
  let M:= A \ R.biUnion id
  let U:= users A S l
  let D:= A \ (l ∪ U)
  have mu:M ⊆ U:= fun p hp => mem_filter.mpr ⟨(mem_sdiff.mp hp).1,force p hp hl⟩
  have mm:M.card = 6:= gc.1
  have uu:U.card = 11:= eleven
  have five:P.card = 5:= by change (U \ M).card = 5; rw [card_sdiff_of_subset mu,uu,mm]
  have kp:K ⊆ P:= inter_subset_left
  have ku:K ⊆ users A S l∩users A S t :=
    inter_subset_inter sdiff_subset (Subset.refl _)
  obtain ⟨x,hx⟩:= card_pos.mp (show 0 < K.card by omega)
  obtain ⟨xl,xt⟩:= mem_inter.mp (ku hx)
  obtain ⟨xa,lx⟩:= mem_filter.mp xl
  have tx:= (mem_filter.mp xt).2
  have tl:= (cov x xa).2.1 _ tx
  have ne:l ≠ t:= fun e => out (e ▸ hl)
  have linesF (r) (hr:r∈F):= lines _ (mem_erase.mp (sub hr)).2
  have large (r) (hr:r∈F):5 ≤ (r \ (l ∪ t)).card:= by
    have cross:= (linesF _ hr).overlap tl (fun e => out (e ▸ (mem_erase.mp (sub hr)).2))
    have v:= card_sdiff_add_card_inter (r \ l) t
    have same:(r \ l) \ t = r \ (l ∪ t):= by
      ext p
      simp only [mem_sdiff,mem_union]
      tauto
    rw [same,rows _ hr] at v
    have q:= card_le_card (inter_subset_inter (sdiff_subset:r \ l ⊆ r) (Subset.refl t))
    omega
  have dcard:D.card = 18:= by
    obtain ⟨_,_,_,e⟩:= line_rest h cov (l:= l) ⟨x,xl⟩
    change l.card + U.card + D.card = 36 at e
    omega
  rw [biUnion_insert,id_eq] at eq
  have ds:D ⊆ F.biUnion id:= by
    intro p hp
    obtain ⟨pa,pn⟩:= mem_sdiff.mp hp
    have q:p∈l ∪ F.biUnion id:= by
      rw [eq]
      exact mem_sdiff.mpr ⟨pa,fun k => pn (mem_union_right _ k)⟩
    exact (mem_union.mp q).resolve_left fun k => pn (mem_union_left _ k)
  have dis (r) (hr:r∈F) (s) (hs:s∈F) (dif:r ≠ s) :
      Disjoint (r \ (l ∪ t)) s:= by
    let Q:= (F.erase r).biUnion fun v => v \ l
    have smallQ:Q.card ≤ 12:= calc
      Q.card ≤ ∑ v∈F.erase r,(v \ l).card:= card_biUnion_le
      _ ≤ ∑ _v∈F.erase r,6:= sum_le_sum fun v hv => (rows _ (mem_erase.mp hv).2).le
      _ = 12:= by rw [sum_const,smul_eq_mul,card_erase_of_mem hr,szF]
    have all:D ⊆ (r \ l) ∪ Q:= by
      intro p hp
      obtain ⟨v,hv,pv⟩:= mem_biUnion.mp (ds hp)
      have pl:p ∉ l:= fun q => (mem_sdiff.mp hp).2 (mem_union_left _ q)
      by_cases vr:v = r
      · exact mem_union_left _ (mem_sdiff.mpr ⟨vr ▸ pv,pl⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨vr,hv⟩,mem_sdiff.mpr ⟨pv,pl⟩⟩)
    have v:= card_le_card all
    have q:= card_union_add_card_inter (r \ l) Q
    rw [rows _ hr] at q
    refine disjoint_left.mpr fun p hp ps => ?_
    obtain ⟨pr,pn⟩:= mem_sdiff.mp hp
    have pl:p ∉ l:= fun e => pn (mem_union_left _ e)
    have positive:0 < ((r \ l)∩Q).card:= card_pos.mpr ⟨p,mem_inter.mpr
      ⟨mem_sdiff.mpr ⟨pr,pl⟩,mem_biUnion.mpr ⟨s,mem_erase.mpr ⟨dif.symm,hs⟩,
      mem_sdiff.mpr ⟨ps,pl⟩⟩⟩⟩
    omega
  have rem:(R.erase l \ F).card = 1:= by
    rw [card_sdiff_of_subset sub,card_erase_of_mem hl,sz,szF]
  obtain ⟨m,me⟩:= card_eq_one.mp rem
  have mr:m∈R:= (mem_erase.mp (mem_sdiff.mp (show m∈R.erase l \ F by
    rw [me]; exact mem_singleton_self _)).1).2
  have miss:Disjoint M m:= disjoint_left.mpr fun p hp pm =>
    (mem_sdiff.mp hp).2 (mem_biUnion.mpr ⟨m,mr,pm⟩)
  have ua:U ⊆ A:= filter_subset _ _
  have avoid (p) (hp:p∈U):p ∉ l ∪ F.biUnion id:= by
    rw [eq]
    exact fun q => (mem_sdiff.mp q).2 hp
  have prg (p) (hp:p∈P):p∈R.biUnion id:= by
    obtain ⟨pu,pn⟩:= mem_sdiff.mp hp
    by_contra q
    exact pn (mem_sdiff.mpr ⟨ua pu,q⟩)
  have pm:P ⊆ m:= by
    intro p hp
    obtain ⟨s,hs,ps⟩:= mem_biUnion.mp (prg p hp)
    have no:= avoid _ (mem_sdiff.mp hp).1
    have q:s∈R.erase l \ F:= mem_sdiff.mpr
      ⟨mem_erase.mpr ⟨fun e => no (mem_union_left _ (e ▸ ps)),hs⟩,
      fun e => no (mem_union_right _ (mem_biUnion.mpr ⟨s,e,ps⟩))⟩
    rw [me,mem_singleton] at q
    exact q ▸ ps
  have up:M ∪ P ⊆ U:= union_subset mu sdiff_subset
  have sb:M ∪ P ⊆ A \ l:= fun p hp =>
    mem_sdiff.mpr ⟨ua (up hp),fun q => avoid _ (up hp) (mem_union_left _ q)⟩
  have ofr:Disjoint (M ∪ P) (F.biUnion id):= disjoint_left.mpr
    fun p hp q => avoid _ (up hp) (mem_union_right _ q)
  have sm:(M∩t).card ≤ 3:= by rw [inter_comm]; exact small
  obtain ⟨num,hit⟩:= poly_transversal h cov ne linesF szF large dis gc sb ofr miss
    (lines _ mr) pm five tl sm ku kp many
  refine ⟨?_,by rw [inter_comm]; exact num,hit⟩
  have nf:∀ r∈S x,r ∉ F:= by
    intro r rs rf
    obtain ⟨rl,rr⟩:= mem_erase.mp (sub rf)
    have si:({r,l}:Finset (Finset Point)) ⊆ S x∩R :=
      insert_subset (mem_inter.mpr ⟨rs,rr⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨lx,hl⟩))
    have e:= reuse x (prg _ (kp hx))
    have same:= eq_of_subset_of_card_le si (by rw [card_pair rl]; exact e.1)
    have cnt:= e.2 (by rw [← same,card_pair rl])
    rw [← same,biUnion_insert,id_eq,singleton_biUnion,id_eq] at cnt
    have q:= card_union_add_card_inter r l
    have v:= card_sdiff_add_card_inter r l
    rw [rows _ rf] at v
    omega
  have dt:(t∩D).card = 3:= by
    rcases eleven_cover h cap cov seven eleven xl with a|⟨G,g,z,_,hits⟩
    · exact a _ tx ne.symm
    obtain ⟨r,hr⟩:= card_pos.mp (show 0 < G.card by omega)
    have rs:= (mem_erase.mp (g hr)).2
    have b:r∩D ⊆ F.biUnion (fun v => r∩v):= by
      intro p hp
      obtain ⟨pr,pd⟩:= mem_inter.mp hp
      obtain ⟨v,hv,pv⟩:= mem_biUnion.mp (ds pd)
      exact mem_biUnion.mpr ⟨v,hv,mem_inter.mpr ⟨pr,pv⟩⟩
    have v:= (card_le_card b).trans (card_biUnion_le.trans
      (sum_le_sum (g:= fun _ => 1) (fun v hv =>
        ((cov x xa).2.1 r rs).overlap (linesF v hv) (fun q => nf r rs (q.symm ▸ hv)))))
    rw [sum_const,smul_eq_mul,szF] at v
    have bad:(r∩D).card = 6:= hits r hr
    omega
  have cv:((M∩t) ∪ (P∩t)) ∪ (l∩t) ∪ (t∩D) ⊆ t :=
    union_subset (union_subset (union_subset inter_subset_right inter_subset_right)
      inter_subset_right) inter_subset_left
  have dj1:Disjoint (M∩t) (P∩t):= ((miss.mono_right pm).mono_left inter_subset_left).mono_right inter_subset_left
  have sp:(M∩t) ∪ (P∩t) ⊆ M ∪ P:= union_subset_union inter_subset_left inter_subset_left
  have dj2:Disjoint ((M∩t) ∪ (P∩t)) (l∩t) :=
    disjoint_left.mpr fun p hp q => (mem_sdiff.mp (sb (sp hp))).2 (mem_inter.mp q).1
  have dj3:Disjoint ((M∩t) ∪ (P∩t) ∪ (l∩t)) (t∩D):= by
    refine disjoint_left.mpr fun p hp q => (mem_sdiff.mp (mem_inter.mp q).2).2 ?_
    exact (mem_union.mp hp).elim (fun a => mem_union_right _ (up (sp a)))
      (fun a => mem_union_left _ (mem_inter.mp a).1)
  have v:= card_le_card cv
  rw [card_union_of_disjoint dj3,card_union_of_disjoint dj2,card_union_of_disjoint dj1] at v
  change K.card ≤ (M∩t).card + 1 at num
  have:= card_pos.mpr hit
  omega
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
theorem poly_joint_bound {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point → Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    (four:∀ D:Finset (Finset Point),(∀ l∈D,IsLine A l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25)
    (three:∀ a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    {G:Finset (Finset (Finset Point))} (g:G.card = 4)
    (families:∀ Q∈G,(∀ t∈Q,IsLine A t)∧Q.card = 5∧(Q.biUnion id).card = 30)
    (apart:∀ R∈G,∀ Q∈G,R ≠ Q → Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (force:∀ Q∈G,∀ y∈A \ Q.biUnion id,Q ⊆ S y)
    (short:∀ Q∈G,∀ v,IsLine A v → (v∩(A \ Q.biUnion id)).card ≤ 3)
    (all:∀ v,IsLine A v → v.card = 7 → v∈G.biUnion id)
    {R:Finset (Finset Point)} (rg:R∈G)
    (gc:IsGC 2 (A \ R.biUnion id)) (budget:∑ t∈R,t.card ≤ 31)
    {l:Finset Point} (hl:l∈R) (seven:l.card = 7) (eleven:(users A S l).card = 11)
    {t:Finset Point} (out:t ∉ R) (tl:IsLine A t) :
    let P:= users A S l \ (A \ R.biUnion id)
    let K:= P∩users A S t
    K.card ≤ 3∧(2 ≤ K.card →
      K.card + 3 + (l∩t).card ≤ t.card ∧
      K.card ≤ (t∩(A \ R.biUnion id)).card + 1∧(P∩t).Nonempty ∧
      (t∈G.biUnion id → K.card + 4 ≤ t.card)):= by
  intro P K
  by_cases many:2 ≤ K.card
  · obtain ⟨lines,count,big⟩:= families _ rg
    have miss:(A \ R.biUnion id).card = 6:= gc.1
    obtain ⟨F,sub,szF,eq,rows⟩:= pencil_rows h cap cov four lines count miss
      (force _ rg) hl seven eleven
    have reuse (x) (hx:x∈R.biUnion id):= H1Cap.reuse cap four three lines count big hx
      (cov x (by
        obtain ⟨v,hv,xv⟩:= mem_biUnion.mp hx
        exact (lines _ hv).sub xv))
    obtain ⟨limit,hits,meet⟩:= poly_rich_transversal h cap cov lines count gc
      (force _ rg) reuse hl seven eleven sub szF eq rows out (short _ rg _ tl) many
    change K.card + 3 + (l∩t).card ≤ t.card at limit
    have other (own:t∈G.biUnion id):K.card + 4 ≤ t.card:= by
      obtain ⟨Q,qg,tq⟩:= mem_biUnion.mp own
      have qr:Q ≠ R:= fun e => out (e ▸ tq)
      by_contra! bad
      have dis:Disjoint t l:= (disjoint_iff_inter_eq_empty.mpr
        (card_eq_zero.mp (show (l∩t).card = 0 by omega))).symm
      have v:= pencil_disjoint h cap cov four three lines count miss (force _ rg) budget hl
        seven g rg families (fun E eg er => (apart _ rg _ eg er.symm).1)
        force (fun E eg => short _ eg _ (lines _ hl)) qg qr (apart _ rg _ qg qr.symm).2 tq dis
      omega
    refine ⟨?_,fun _ => ⟨limit,hits,meet,other⟩⟩
    by_cases top:t.card = 7
    · have:= other (all t tl top)
      omega
    have:= tl.le cap
    omega
  · exact ⟨by omega,fun hm => (many hm).elim⟩
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A l:Finset Point} {S:Point → Finset (Finset Point)}
theorem ext_share_except {t:Finset Point} (tl:IsLine A t) (ts:t.card = 7)
    (cov:∀ x∈A,IsCover A x (S x))
    (dis:Disjoint t l):users A S l \ t ⊆ users A S t:= by
  intro x hx
  obtain ⟨xu,xt⟩:= mem_sdiff.mp hx
  obtain ⟨xa,xl⟩:= mem_filter.mp xu
  obtain ⟨size,ls,all⟩:= cov x xa
  refine mem_filter.mpr ⟨xa,?_⟩
  by_contra miss
  have bound:t ⊆ ((S x).erase l).biUnion fun r => t∩r:= by
    intro p hp
    have z:p∈(S x).biUnion id:= by
      rw [all]
      exact mem_erase.mpr ⟨fun e => xt (e ▸ hp),tl.sub hp⟩
    obtain ⟨r,hr,pr⟩:= mem_biUnion.mp z
    have rl:r ≠ l:= by rintro rfl; exact disjoint_left.mp dis hp pr
    exact mem_biUnion.mpr ⟨r,mem_erase.mpr ⟨rl,hr⟩,mem_inter.mpr ⟨hp,pr⟩⟩
  have lim:∀ r∈(S x).erase l,(t∩r).card ≤ 1:= by
    intro r hr
    have h:= mem_of_mem_erase hr
    exact tl.overlap (ls r h) (fun e => miss (e ▸ h))
  have u:= ((card_le_card bound).trans card_biUnion_le).trans (sum_le_sum lim)
  rw [sum_const,smul_eq_mul,card_erase_of_mem xl,size] at u
  omega
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
theorem disjoint_external {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point → Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    (four:∀ D:Finset (Finset Point),(∀ l∈D,IsLine A l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25)
    (three:∀ a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    {G:Finset (Finset (Finset Point))} (g:G.card = 4)
    (families:∀ Q∈G,(∀ t∈Q,IsLine A t)∧Q.card = 5∧(Q.biUnion id).card = 30)
    (apart:∀ R∈G,∀ Q∈G,R ≠ Q → Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (force:∀ Q∈G,∀ y∈A \ Q.biUnion id,Q ⊆ S y)
    (short:∀ Q∈G,∀ v,IsLine A v → (v∩(A \ Q.biUnion id)).card ≤ 3)
    (all:∀ v,IsLine A v → v.card = 7 → v∈G.biUnion id)
    {R:Finset (Finset Point)} (rg:R∈G)
    (gc:IsGC 2 (A \ R.biUnion id)) (budget:∑ t∈R,t.card ≤ 31)
    {l:Finset Point} (hl:l∈R) (seven:l.card = 7)
    {Z:Finset Point} (core:Z ⊆ R.biUnion id) (rare:(l∩Z).card ≤ 1)
    {t:Finset Point} (out:t ∉ R) (tl:IsLine A t) (dis:Disjoint l t) :
    let V:= users A S t∩Z
    V.card ≤ 4∧(4 ≤ V.card →
      (V∩l).card = 1∧(V \ l).card = 3 ∧
      (V \ l) ⊆ users A S l ∧
      ((users A S l).card = 9 ∨ (users A S l).card = 11∧6 ≤ t.card)):= by
  intro V
  let K:= (users A S l \ (A \ R.biUnion id))∩users A S t
  let M:= A \ R.biUnion id
  obtain ⟨lines,count,_⟩:= families _ rg
  have miss:M.card = 6:= gc.1
  have sub:V \ l ⊆ K:= by
    intro x hx
    obtain ⟨xv,xl⟩:= mem_sdiff.mp hx
    obtain ⟨xt,xz⟩:= mem_inter.mp xv
    have sh:= ext_share_except (lines _ hl) seven cov dis (mem_sdiff.mpr ⟨xt,xl⟩)
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨sh,fun q => (mem_sdiff.mp q).2 (core xz)⟩,xt⟩
  have su:K ⊆ users A S l \ M:= inter_subset_left
  have u:M ⊆ users A S l:= fun x hx =>
    mem_filter.mpr ⟨(mem_sdiff.mp hx).1,force _ rg x hx hl⟩
  have high:= card_le_card su
  rw [card_sdiff_of_subset u,miss] at high
  have info:K.card ≤ 3∧(3 ≤ K.card →
      (users A S l).card = 9 ∨ (users A S l).card = 11∧6 ≤ t.card):= by
    by_cases big:10 ≤ (users A S l).card
    · have eleven:= pencil_many h cap cov four three (lines _ hl) seven big
      obtain ⟨q,r⟩:= poly_joint_bound h cap cov four three g families apart force short all
        rg gc budget hl seven eleven out tl
      change K.card ≤ 3 at q
      refine ⟨q,fun n => Or.inr ⟨eleven,?_⟩⟩
      have two:2 ≤ K.card:= by omega
      have v:= (r two).1
      change K.card + 3 + (l∩t).card ≤ t.card at v
      omega
    exact ⟨by omega,fun _ => Or.inl (by omega)⟩
  have v:= card_le_card sub
  have c:= card_sdiff_add_card_inter V l
  have b:(V∩l).card ≤ 1:= by
    rw [inter_comm]
    exact (card_le_card (inter_subset_inter (Subset.refl _) inter_subset_right)).trans rare
  refine ⟨by omega,fun highV => ⟨by omega,by omega,sub.trans (su.trans sdiff_subset),?_⟩⟩
  exact info.2 (by omega)
end OMA.S_g_gasca_maeztu_7
end
section
namespace BinaryGrowth
open Polynomial Module
variable {K:Type*} [Field K]
theorem five_four_profile (V:ℕ → Space K) [∀ i,FiniteDimensional K (V i)]
    (bd:∀ i,∀ p∈V i,p.natDegree ≤ i) (up:∀ i,Up (V i) ≤ V (i+1))
    (top:finrank K (V 7)  = 5) (many:4 = ∑ i∈Finset.range 7,finrank K (V i))
    (six:∃ p∈V 6,p.natDegree = 6) :
    (∃ g:K[X],3 ≤ g.natDegree∧∀ p∈V 6,g ∣ p) ∨
    0 < ∑ i∈Finset.range 6,finrank K (V i):= by
  have step (i:ℕ) (h:0 < finrank K (V i)) :
      finrank K (V i) + 1 ≤ finrank K (V (i+1)) :=
    (growth (V i) h (bd i)).trans (Submodule.finrank_mono (up i))
  simp only [Finset.sum_range_succ,Finset.sum_range_zero] at many ⊢
  obtain ⟨p,hp,hp6⟩:= six
  have h0:= step 0
  have h1:= step 1
  have h2:= step 2
  have h3:= step 3
  have h4:= step 4
  have h5:= step 5
  have h6:= step 6
  simp only [Nat.reduceAdd] at h0 h1 h2 h3 h4 h5 h6
  have pos:0 < finrank K (V 6):= by by_contra! hn; omega
  have last:= h6 pos
  by_cases hi:finrank K (V 6) = 4
  · have small:finrank K (Up (V 6)) ≤ finrank K (V 7):= Submodule.finrank_mono (up 6)
    obtain ⟨g,_,hg⟩:= equality (V 6) pos (bd 6) (by omega)
    exact Or.inl ⟨g,by have:= (hg p hp).2; omega,fun q hq => (hg q hq).1⟩
  right
  omega
end BinaryGrowth
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial Module
open scoped Classical
theorem five_four_quintic {A:Finset Point} (h:IsGC 7 A)
    {S:Point → Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    {l:Finset Point} (hl:IsLine A l) (sz:l.card = 5) (many:(users A S l).card = 4) :
    ∃ F:Curve,F ≠ 0∧F.totalDegree ≤ 5 ∧
    ∀ p∈A \ (l ∪ users A S l),valAt p F = 0:= by
  have non:(users A S l).Nonempty:= card_pos.mp (by omega)
  obtain ⟨m,b,bd,up,top,sum,six,poly,fac⟩:= users_growth h S cov hl non
  have s6:= sum 6
  rcases BinaryGrowth.five_four_profile _ bd up (top.trans sz)
      (by rw [s6,six,many]) poly with ⟨g,dg,dv⟩ | p
  · obtain ⟨W,c,lW,co⟩:= fac g dv
    obtain ⟨E,_,_,size,_,u⟩:= excess_union h cov (by omega) (by omega) lW (by omega) co
      (by omega) (by rw [sz,many]; decide)
    have:E.card = 4 ∨ E.card = 5:= by omega
    rcases this with e|e <;> rw [many,e] at u <;> contradiction
  · rw [sum 5] at p
    have:Nontrivial (I (A \ (l ∪ users A S l)) 5):= Module.finrank_pos_iff.mp p
    obtain ⟨v,nz⟩:= exists_ne (0:I (A \ (l ∪ users A S l)) 5)
    refine ⟨v.val.val,?_,deg_mem v.val,mem_I.mp v.property⟩
    exact fun e => nz (Subtype.ext (Subtype.ext e))
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset MvPolynomial
open scoped Classical
variable {A t U Y:Finset Point} {T:Finset (Finset Point)} {S:Point → Finset (Finset Point)}
theorem poly_six_fixed (h:IsGC 7 A) (cov:∀ y∈A,IsCover A y (S y))
    {F:Curve} (nz:F ≠ 0) (deg:F.totalDegree ≤ 6)
    (sub:Y ⊆ A) (size:Y.card = 3)
    (zero:∀ p∈A,p ∉ Y → valAt p F = 0) :
    ∃ W,W.card = 6∧MaxUnion A W∧Y = A \ W.biUnion id∧∀ x∈Y,W ⊆ S x:= by
  obtain ⟨u,hu⟩:= eqs_exist A
  have dvd (x) (hx:x∈Y):F ∣ lp u (S x):= by
    obtain ⟨d,e⟩:= cover_product cov hu (sub hx)
    exact tight_dvd (d:= 1) h nz deg (by decide) zero size d
      (fun p hp py => (e p hp).mpr fun q => py (q.symm ▸ hx))
  obtain ⟨x,hx⟩:= card_pos.mp (show 0 < Y.card by omega)
  obtain ⟨W,ws,sz,on,fac⟩:= hu.split (cov _ (sub hx)).2.1 (dvd _ hx)
  have lines (r) (hr:r∈W):= (cov _ (sub hx)).2.1 _ (ws hr)
  have shared (p) (hp:p∈Y):W ⊆ S p:= fun r hr =>
    hu.dvd (cov _ (sub hp)).2.1 (lines r hr) ((fac _ hr).trans (dvd _ hp))
  have eq:Y = A \ W.biUnion id:= by
    ext p
    constructor
    · intro hp
      refine mem_sdiff.mpr ⟨sub hp,?_⟩
      intro q
      obtain ⟨r,hr,pr⟩:= mem_biUnion.mp q
      have a:p∈(S p).biUnion id:= mem_biUnion.mpr ⟨r,shared p hp hr,pr⟩
      rw [(cov _ (sub hp)).2.2] at a
      exact notMem_erase _ _ a
    · intro hp
      obtain ⟨pa,pw⟩:= mem_sdiff.mp hp
      by_contra no
      exact pw ((on _ pa).mp (zero _ pa no))
  have six:W.card = 6:= by
    by_contra low
    have df:F.totalDegree ≤ 5:= by omega
    have n:= off_curve h (by decide:5 ≤ 7) nz df
    have s:(A.filter fun p => valAt p F ≠ 0) ⊆ Y:= by
      intro p hp
      obtain ⟨pa,pf⟩:= mem_filter.mp hp
      by_contra no
      exact pf (zero _ pa no)
    have v:= n.trans (card_le_card s)
    change 6 ≤ Y.card at v
    omega
  refine ⟨W,six,⟨lines,?_⟩,eq,shared⟩
  have wa:W.biUnion id ⊆ A:= by
    intro p hp
    obtain ⟨r,hr,pr⟩:= mem_biUnion.mp hp
    exact (lines _ hr).sub pr
  rw [eq,card_sdiff_of_subset wa,h.1] at size
  rw [six]
  change _ + 3 = 36
  omega
theorem poly_five_pencil (h:IsGC 7 A) (cov:∀ y∈A,IsCover A y (S y))
    (tl:IsLine A t) (five:t.card = 5) (eu:U = users A S t)
    (four:U.card = 4) (nt:T.Nonempty)
    (good:∀ l∈T,IsLine A l∧l.card = 7∧Disjoint l t∧(U∩l).card = 1) :
    ∃ x∈U,(∀ l∈T,x∈l) ∧
      ∃ W,W.card = 6∧MaxUnion A W∧U.erase x = A \ W.biUnion id ∧
        ∀ y∈U.erase x,W ⊆ S y:= by
  obtain ⟨Q,nq,dq,zero⟩:= five_four_quintic h cov tl five (by rwa [← eu])
  rw [← eu] at zero
  have ua:U ⊆ A:= by rw [eu]; exact filter_subset _ _
  obtain ⟨u,hu⟩:= eqs_exist A
  let F:= form (u t) * Q
  have nz:F ≠ 0:= mul_ne_zero (form_ne_zero (hu _ tl).1) nq
  have deg:F.totalDegree ≤ 6 :=
    (totalDegree_mul ..).trans (Nat.add_le_add (form_degree _) dq)
  have van (p) (hp:p∈A) (no:p ∉ U):valAt p F = 0:= by
    unfold F
    rw [map_mul]
    by_cases pt:p∈t
    · rw [(hu.mem tl hp).mpr pt,zero_mul]
    · rw [zero _ (mem_sdiff.mpr ⟨hp,fun q => (mem_union.mp q).elim pt no⟩),mul_zero]
  have throughAll (l) (hl:l∈T) (p) (hp:p∈l):valAt p F = 0:= by
    obtain ⟨ll,seven,dis,one⟩:= good l hl
    have q:= card_sdiff_add_card_inter l U
    rw [inter_comm,one,seven] at q
    have factor:form (u l) ∣ Q:= by
      apply line_dvd_zeros (hu _ ll).1 dq (show 5 < (l \ U).card by omega)
      · intro z hz
        have zl:= (mem_sdiff.mp hz).1
        exact (form_through ..).mp ((hu.mem ll (ll.sub zl)).mpr zl)
      · intro z hz
        obtain ⟨zl,zu⟩:= mem_sdiff.mp hz
        exact zero _ (mem_sdiff.mpr ⟨ll.sub zl,fun e =>
          (mem_union.mp e).elim (disjoint_left.mp dis zl) zu⟩)
    obtain ⟨R,r⟩:= factor
    unfold F
    rw [r,map_mul,map_mul,(hu.mem ll (ll.sub hp)).mpr hp,zero_mul,mul_zero]
  obtain ⟨l,hl⟩:= nt
  obtain ⟨x,hx⟩:= card_pos.mp (show 0 < (U∩l).card by rw [(good _ hl).2.2.2]; decide)
  obtain ⟨xu,xl⟩:= mem_inter.mp hx
  have vx:= throughAll _ hl _ xl
  have all (p) (pa:p∈A) (no:p ∉ U.erase x):valAt p F = 0:= by
    by_cases eq:p = x
    · exact eq.symm ▸ vx
    exact van _ pa (fun pu => no (mem_erase.mpr ⟨eq,pu⟩))
  have sz:(U.erase x).card = 3:= by rw [card_erase_of_mem xu,four]
  have sub:= (erase_subset x U).trans ua
  refine ⟨x,xu,?_,poly_six_fixed h cov nz deg sub sz all⟩
  have only:A.filter (fun p => valAt p F ≠ 0) = U.erase x:= by
    have low:= off_curve h (by decide:6 ≤ 7) nz deg
    change 3 ≤ _ at low
    apply eq_of_subset_of_card_le _ (sz.le.trans low)
    intro p hp
    obtain ⟨pa,pf⟩:= mem_filter.mp hp
    by_contra no
    exact pf (all _ pa no)
  intro r hr
  obtain ⟨p,hp⟩:= card_pos.mp (show 0 < (U∩r).card by rw [(good _ hr).2.2.2]; decide)
  obtain ⟨pu,pr⟩:= mem_inter.mp hp
  by_contra xr
  have px:p ≠ x:= fun e => xr (e ▸ pr)
  have v:= mem_erase.mpr ⟨px,pu⟩
  rw [← only] at v
  exact (mem_filter.mp v).2 (throughAll _ hr _ pr)
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
section
variable {A l:Finset Point} {S:Point → Finset (Finset Point)}
    {G:Finset (Finset (Finset Point))}
theorem poly_ext_five_cap (gc:IsGC 7 A)
    (low:∀ D:Finset (Finset Point),(∀ t∈D,IsLine A t) → D.card ≤ 4 →
      (D.biUnion id).card ≤ 25)
    (fam:∀ R,R∈G ↔ (∀ t∈R,IsLine A t)∧R.card = 5∧(R.biUnion id).card = 30)
    (cov:∀ x∈A,IsCover A x (S x)) (hl:IsLine A l) (sz:l.card = 5)
    (out:l ∉ G.biUnion id):(users A S l).card ≤ 4:= by
  by_contra! many
  obtain ⟨W,lw,full,sizes,_,_⟩:= short_caps gc cov hl (by omega)
    (Or.inr (Or.inl ⟨sz.le,many⟩))
  have v:= full.2
  rcases sizes with w | ⟨w,_⟩
  · have c:W.card = 4:= by omega
    have n:= low W full.1 c.le
    rw [c] at v
    unfold tri at v
    omega
  · have c:W.card = 5:= by omega
    rw [c] at v
    unfold tri at v
    exact out (mem_biUnion.mpr ⟨W,(fam W).mpr ⟨full.1,c,by omega⟩,lw⟩)
end
theorem poly_external_five {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point → Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    (four:∀ D:Finset (Finset Point),(∀ l∈D,IsLine A l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25)
    (three:∀ a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    {G:Finset (Finset (Finset Point))} (g:G.card = 4)
    (families:∀ Q∈G,(∀ t∈Q,IsLine A t)∧Q.card = 5∧(Q.biUnion id).card = 30)
    (apart:∀ R∈G,∀ Q∈G,R ≠ Q → Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (force:∀ Q∈G,∀ y∈A \ Q.biUnion id,Q ⊆ S y)
    (short:∀ Q∈G,∀ v,IsLine A v → (v∩(A \ Q.biUnion id)).card ≤ 3)
    (all:∀ v,IsLine A v → v.card = 7 → v∈G.biUnion id)
    (complete:∀ Q,(∀ v∈Q,IsLine A v) → Q.card = 5 → (Q.biUnion id).card = 30 → Q∈G)
    (gc:∀ R∈G,IsGC 2 (A \ R.biUnion id)) (budget:∀ R∈G,(∑ r∈R,r.card) ≤ 31)
    {Z:Finset Point} (core:∀ R∈G,Z ⊆ R.biUnion id)
    {T:Finset (Finset Point)} (rare:∀ l∈T,(l∩Z).card ≤ 1)
    (pencil:∀ x∈Z,(T.filter (fun l => x∈l)).card ≤ 2)
    {t:Finset Point} (out:t ∉ G.biUnion id) (tl:IsLine A t) (five:t.card = 5)
    (many:4 ≤ (users A S t∩Z).card) (nt:T.Nonempty)
    (lines:∀ l∈T,IsLine A l∧l.card = 7∧Disjoint l t) :
    T.card ≤ 2∧(∀ l∈T,(users A S l).card = 9) ∧
      ∃ x∈users A S t∩Z,(∀ l∈T,x∈l) ∧
        ∃ W,W.card = 6∧MaxUnion A W∧(users A S t).erase x = A \ W.biUnion id ∧
          ∀ y∈(users A S t).erase x,W ⊆ S y:= by
  have bound:= poly_ext_five_cap h four (G:= G) (fun Q =>
    ⟨families Q,fun q => complete Q q.1 q.2.1 q.2.2⟩) cov tl five out
  have eq:users A S t∩Z = users A S t :=
    eq_of_subset_of_card_le inter_subset_left (bound.trans many)
  have u4:(users A S t).card = 4:= bound.antisymm (by rwa [eq] at many)
  have info (l) (hl:l∈T):(users A S t∩l).card = 1∧(users A S l).card = 9:= by
    obtain ⟨ll,sz,ds⟩:= lines _ hl
    obtain ⟨R,rg,lr⟩:= mem_biUnion.mp (all _ ll sz)
    have v:= (disjoint_external h cap cov four three g families apart force short all rg
      (gc _ rg) (budget _ rg) lr sz (core _ rg) (rare _ hl)
      (fun q => out (mem_biUnion.mpr ⟨R,rg,q⟩)) tl ds).2 many
    have y:= v.1
    rw [eq] at y
    exact ⟨y,v.2.2.2.resolve_right fun e => by omega⟩
  obtain ⟨x,hx,throughAll,w⟩:= poly_five_pencil h cov tl five rfl u4 nt
    (fun l hl => ⟨(lines _ hl).1,(lines _ hl).2.1,(lines _ hl).2.2,(info _ hl).1⟩)
  have xz:x∈users A S t∩Z:= by rwa [eq]
  have v:= pencil x (mem_inter.mp xz).2
  rw [filter_true_of_mem throughAll] at v
  exact ⟨v,fun l hl => (info _ hl).2,x,xz,throughAll,w⟩
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z K a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point → Finset (Finset Point)}
variable {f:Finset Point}
def FewCharge (B C:Finset (Finset Point)) (f:Finset Point):Prop :=
  f∈B∧∃ a∈B∩C,a.card = 7∧Disjoint a f
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z K a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point → Finset (Finset Point)}
theorem few_plain (gc:IsGC 7 A) (cap:Capped A 7)
    (sz:∀ l∈E,l.card = 6) (nf:∀ l∈F,l.card = 5)
    (short:∀ l,IsLine A l → l ∉ C → l ∉ E → l ∉ F → l.card ≤ 4)
    (xa:x∈A) (cov:IsCover A x B)
    (no:¬ ∃ a∈B∩C,a.card = 7) :
    7 ≤ 2 * (B∩C).card + 2 * (B∩E).card + (B∩F).card:= by
  have each (l) (hl:l∈B) :
      l.card ≤ 4 + 2 * (if l∈C then 1 else 0) + 2 * (if l∈E then 1 else 0)
        + (if l∈F then 1 else 0):= by
    have h:= (cov.2.1 l hl).le cap
    by_cases c:l∈C
    · have v:l.card ≠ 7:= fun z => no ⟨l,mem_inter.mpr ⟨hl,c⟩,z⟩
      rw [if_pos c]; omega
    by_cases e:l∈E
    · rw [if_pos e,sz l e]; omega
    by_cases w:l∈F
    · rw [if_pos w,nf l w]; omega
    exact le_trans (short l (cov.2.1 l hl) c e w) (by omega)
  have agg:= sum_le_sum each
  have z:(B.biUnion id).card ≤ ∑ l∈B,l.card:= card_biUnion_le
  rw [cov.2.2,card_erase_of_mem xa,gc.1] at z
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,
    mul_one,cov.1] at agg
  omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
def few_free (C:Finset (Finset Point)) (t:Finset Point):Prop :=
  ¬ ∃ a∈C,a.card = 7∧Disjoint a t
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
theorem sparse_inter_bound (t:Finset Point) (B:Finset (Finset Point)) :
    (t∩B.biUnion id).card ≤ ∑ l∈B,(l∩t).card:= by
  refine le_trans (card_le_card ?_) (card_biUnion_le (s:= B) (t:= fun l => l∩t))
  intro p hp
  obtain ⟨pt,pb⟩:= mem_inter.mp hp
  obtain ⟨l,hl,pl⟩:= mem_biUnion.mp pb
  exact mem_biUnion.mpr ⟨l,hl,mem_inter.mpr ⟨pl,pt⟩⟩
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
theorem union_miss (g:G.card = 4)
    (fam:∀ R∈G,DenseFamily A R)
    (sep:∀ R∈G,∀ Q∈G,R ≠ Q → Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core:∀ R∈G,Z ⊆ R.biUnion id)
    (ht:IsLine A t) (sz:t.card = 6) (out:t ∉ G.biUnion id) :
    ((G.biUnion id).filter fun l => Disjoint t l).card + (t∩Z).card ≤ 2:= by
  let W:= fun R:Finset (Finset Point) => t \ R.biUnion id
  have bound (R) (hr:R∈G) :
      1 + (R.filter fun l => Disjoint t l).card ≤ (W R).card:= by
    have per (l) (hl:l∈R):(l∩t).card + (if Disjoint t l then 1 else 0) ≤ 1:= by
      split
      · rename_i d
        rw [disjoint_iff_inter_eq_empty.mp d.symm,card_empty]
      · exact ((fam R hr).2.1 l hl).overlap ht (fun e => out (mem_biUnion.mpr ⟨R,hr,e ▸ hl⟩))
    have k:= sum_le_sum per
    rw [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,(fam R hr).1] at k
    have v:= sparse_inter_bound t R
    have n:= card_sdiff_add_card_inter t (R.biUnion id)
    unfold W
    omega
  have pd:(G:Set _).PairwiseDisjoint W:= by
    intro R hr Q hq ne
    exact (sep R hr Q hq ne).2.mono (sdiff_subset_sdiff ht.sub Subset.rfl)
      (sdiff_subset_sdiff ht.sub Subset.rfl)
  have sub:G.biUnion W ⊆ t \ Z:= by
    intro y hy
    obtain ⟨Q,hq,yq⟩:= mem_biUnion.mp hy
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp yq).1,fun yz => (mem_sdiff.mp yq).2 (core Q hq yz)⟩
  have ub:(G.biUnion W).card ≤ (t \ Z).card:= card_le_card sub
  have pd':(G:Set _).PairwiseDisjoint id:= fun R hr Q hq ne => (sep R hr Q hq ne).1
  have mask:((G.biUnion id).filter fun l => Disjoint t l).card =
      ∑ R∈G,(R.filter fun l => Disjoint t l).card:= by
    simp_rw [card_filter]
    rw [sum_biUnion pd']
    rfl
  have low:= sum_le_sum bound
  rw [sum_add_distrib,sum_const,smul_eq_mul,g,← card_biUnion pd,← mask] at low
  have n:= card_sdiff_add_card_inter t Z
  omega
end OMA.S_g_gasca_maeztu_7
end
section
section
namespace OMA.S_g_gasca_maeztu_7.XM
open scoped Classical
open Finset
abbrev Point:= ℝ × ℝ
abbrev Equation:= ℝ × ℝ × ℝ
def through (u:Equation) (p:Point):= u.1 * p.1 + u.2.1 * p.2 + u.2.2 = 0
noncomputable def lineSet (X:Finset Point) (u:Equation):= X.filter (through u)
def proper (u:Equation):Prop:= u.1 ≠ 0 ∨ u.2.1 ≠ 0
def IsLine (A S:Finset Point):Prop:= ∃ u:Equation,proper u∧S = lineSet A u
def Capped (A:Finset Point) (k:ℕ):Prop :=
  ∀ u:Equation,proper u → (lineSet A u).card ≤ k
lemma IsLine.sub {A S:Finset Point} (h:IsLine A S):S ⊆ A:= by
  obtain ⟨u,_,rfl⟩:= h
  exact filter_subset _ _
lemma IsLine.le {A S:Finset Point} (h:IsLine A S) {k:ℕ} (cap:Capped A k) :
    S.card ≤ k:= by
  obtain ⟨u,g,rfl⟩:= h
  exact cap u g
private theorem same_direction {u v:Equation} {x y:Point} (ne:x ≠ y)
    (hx:through u x) (hy:through u y) (gx:through v x) (gy:through v y) :
    u.1 * v.2.1 - u.2.1 * v.1 = 0:= by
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
theorem through_of_shared {u v:Equation} {x y z:Point} (g:proper u) (ne:x ≠ y)
    (hx:through u x) (hy:through u y) (gx:through v x) (gy:through v y)
    (hz:through u z):through v z:= by
  have d:= same_direction ne hx hy gx gy
  unfold through at *
  rcases g with a | b
  · apply (mul_eq_zero.mp (show u.1*(v.1*z.1+v.2.1*z.2+v.2.2) = 0 by
      linear_combination u.1 * gx + v.1 * hz - v.1 * hx + (z.2-x.2) * d)).resolve_left a
  · apply (mul_eq_zero.mp (show u.2.1*(v.1*z.1+v.2.1*z.2+v.2.2) = 0 by
      linear_combination u.2.1 * gx + v.2.1 * hz - v.2.1 * hx - (z.1-x.1) * d)).resolve_left b
theorem IsLine.overlap {A S T:Finset Point} (h:IsLine A S) (g:IsLine A T)
    (ne:S ≠ T):(S∩T).card ≤ 1:= by
  obtain ⟨u,hu,rfl⟩:= h
  obtain ⟨v,hv,rfl⟩:= g
  apply card_le_one.mpr
  intro x hx y hy
  by_contra dif
  simp only [lineSet,mem_inter,mem_filter] at hx hy
  apply ne
  ext z
  simp only [lineSet,mem_filter]
  exact and_congr_right fun _ => ⟨through_of_shared hu dif hx.1.2 hy.1.2 hx.2.2 hy.2.2,
    through_of_shared hv dif hx.2.2 hy.2.2 hx.1.2 hy.1.2⟩
end OMA.S_g_gasca_maeztu_7.XM
end
section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset MvPolynomial
open scoped Classical
abbrev Curve:= MvPolynomial (Fin 2) ℝ
abbrev DSpace (d:ℕ):= MvPolynomial.restrictTotalDegree (Fin 2) ℝ d
def valAt (p:Point):Curve →ₐ[ℝ] ℝ:= MvPolynomial.aeval ![p.1,p.2]
def form (u:Equation):Curve :=
  C u.1 * X 0 + C u.2.1 * X 1 + C u.2.2
theorem form_through (u:Equation) (p:Point) :
    valAt p (form u) = 0 ↔ through u p:= by
  simp [valAt,form,through]
theorem form_degree (u:Equation):(form u).totalDegree ≤ 1:= by
  unfold form
  apply (totalDegree_add _ _).trans
  refine max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by simp)
  · simp
private def exps (d:ℕ):Set (Fin 2 →₀ ℕ) :=
  {m | m.sum (fun _ e => e) ≤ d}
private theorem exps_iff (d:ℕ) (m:Fin 2 →₀ ℕ) :
    m∈exps d ↔ m 0 + m 1 ≤ d:= by
  simp only [exps,Set.mem_ofPred_eq]
  rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two]
private def expEquiv (d:ℕ):↥(exps d) ≃ (Σ i:Fin (d+1),Fin (i.val+1)) where
  toFun m:= ⟨⟨m.1 0 + m.1 1,Nat.lt_succ_of_le ((exps_iff _ _).mp m.2)⟩,
    ⟨m.1 0,Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
  invFun ij:= ⟨Finsupp.equivFunOnFinite.symm ![ij.2.val,ij.1.val - ij.2.val],by
    rw [exps_iff]
    change ij.2.val + (ij.1.val - ij.2.val) ≤ d
    have:= ij.2.isLt
    have:= ij.1.isLt
    omega⟩
  left_inv m:= by
    ext i
    fin_cases i <;> simp
  right_inv ij:= by
    rcases ij with ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    have e:j + (i - j) = i:= by simp only at hj; omega
    simp [e]
    exact (Fin.heq_ext_iff (by simp [e])).mpr rfl
theorem dim_space (d:ℕ):Module.finrank ℝ (DSpace d) = (d+2)*(d+1)/2:= by
  let E:= expEquiv d
  let:Fintype ↥(exps d):= Fintype.ofEquiv _ E.symm
  change Module.finrank ℝ (restrictSupport ℝ (exps d)) = _
  rw [Module.finrank_eq_card_basis (basisRestrictSupport ℝ (exps d)),
    Fintype.card_congr E,Fintype.card_sigma]
  simp only [Fintype.card_fin,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i => i),sum_range_id]
  simp only [Nat.add_sub_cancel]
  rw [show (d+2)*(d+1) = (d+1)*d + 2*(d+1) by ring]
  omega
def samples (A:Finset Point) (d:ℕ):DSpace d →ₗ[ℝ] (↥A → ℝ) where
  toFun f p:= valAt p.val f.val
  map_add' f g:= by
    ext p
    change valAt p.val (f.val + g.val) = _
    exact map_add _ _ _
  map_smul' a f:= by
    ext p
    change valAt p.val (a • f.val) = a • valAt p.val f.val
    exact map_smul _ _ _
theorem interpolation_sep {n:ℕ} {A:Finset Point} (h:IsGC n A) (x:↥A) :
    ∃ q:DSpace n,∀ y:↥A,samples A n q y = if y = x then 1 else 0:= by
  obtain ⟨L,_,cov⟩:= h.2 x.val x.property
  let F:= ∏ i:Fin n,form (L i)
  have degree:F.totalDegree ≤ n:= by
    refine (totalDegree_finsetProd univ (fun i => form (L i))).trans ?_
    simpa using (sum_le_sum (s:= (univ:Finset (Fin n)))
      (fun i _ => form_degree (L i)))
  have hx:valAt x.val F ≠ 0:= by
    unfold F
    rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro i _
    exact fun e => (cov x.val x.property).mp ⟨i,(form_through _ _).mp e⟩ rfl
  refine ⟨⟨(valAt x.val F)⁻¹ • F,(mem_restrictTotalDegree _ _ _).mpr
    ((totalDegree_smul_le _ _).trans degree)⟩,?_⟩
  intro y
  change valAt y.val ((valAt x.val F)⁻¹ • F) = _
  rw [map_smul,smul_eq_mul]
  split_ifs with e
  · subst y
    exact inv_mul_cancel₀ hx
  · obtain ⟨i,hi⟩:= (cov y.val y.property).mpr (fun he => e (Subtype.ext he))
    have z:valAt y.val F = 0:= by
      unfold F
      rw [map_prod]
      exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr hi)
    rw [z,mul_zero]
theorem interpolation_onto {n:ℕ} {A:Finset Point} (h:IsGC n A) :
    Function.Surjective (samples A n):= by
  choose q hq using interpolation_sep h
  intro g
  refine ⟨∑ x:↥A,g x • q x,?_⟩
  rw [map_sum]
  ext y
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,hq,smul_eq_mul]
  simp
theorem form_ne_zero {u:Equation} (hu:u.1 ≠ 0 ∨ u.2.1 ≠ 0):form u ≠ 0:= by
  intro z
  have hv (p:Point):through u p:= (form_through u p).mp (by rw [z,map_zero])
  have c:= hv (0,0)
  have a:= hv (1,0)
  have b:= hv (0,1)
  simp [through] at a b c
  rcases hu with ha | hb
  · apply ha
    linarith
  · apply hb
    linarith
def I (R:Finset Point) (d:ℕ):Submodule ℝ (DSpace d) :=
  LinearMap.ker (samples R d)
theorem mem_I {R:Finset Point} {d:ℕ} {f:DSpace d} :
    f∈I R d ↔ ∀ p∈R,valAt p f.val = 0:= by
  rw [I,LinearMap.mem_ker]
  exact ⟨fun h p hp => congrFun h ⟨p,hp⟩,fun h => funext fun p => h p.val p.property⟩
end
end OMA.S_g_gasca_maeztu_7.XM
end
section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
theorem form_deg {u:Equation} (hu:proper u):(form u).totalDegree = 1:= by
  have d:= form_degree u
  by_contra no
  have e:= (totalDegree_eq_zero_iff_eq_C (p:= form u)).mp (by omega)
  have eq (p:Point):valAt p (form u) = valAt (0,0) (form u):= by
    rw [e]
    simp [valAt]
  have a:= eq (1,0)
  have b:= eq (0,1)
  simp [form,valAt] at a b
  exact hu.elim (fun ha => ha a) (fun hb => hb b)
theorem deg_prime {f:Curve} (deg:f.totalDegree = 1):Prime f:= by
  refine (irreducible_of_totalDegree_eq_one deg fun a ha => isUnit_iff_ne_zero.mpr fun z => ?_).prime
  have hf:f = 0:= by ext i; simpa [z] using ha i
  simp [hf] at deg
theorem form_prime {u:Equation} (hu:proper u):Prime (form u):= deg_prime (form_deg hu)
def Eqs (A:Finset Point) (u:Finset Point → Equation):Prop :=
  ∀ t,IsLine A t → proper (u t)∧t = lineSet A (u t)
theorem eqs_exist (A:Finset Point):∃ u,Eqs A u:= by
  have ea:∀ t,IsLine A t → ∃ u,proper u∧t = lineSet A u:= fun _ ht => ht
  choose! u hu using ea
  exact ⟨u,hu⟩
abbrev lp (u:Finset Point → Equation) (T:Finset (Finset Point)):Curve:= ∏ t∈T,form (u t)
variable {A:Finset Point} {S:Point → Finset (Finset Point)} {u:Finset Point → Equation}
  {T:Finset (Finset Point)} {L M:Finset Point}
theorem Eqs.mem (hu:Eqs A u) {t:Finset Point} (ht:IsLine A t) {p:Point} (hp:p∈A) :
    valAt p (form (u t)) = 0 ↔ p∈t:= by
  rw [form_through]
  conv_rhs => rw [(hu t ht).2]
  simp [lineSet,hp]
theorem Eqs.zero (hu:Eqs A u) (lines:∀ t∈T,IsLine A t) {p:Point} (hp:p∈A) :
    valAt p (lp u T) = 0 ↔ p∈T.biUnion id:= by
  rw [map_prod,prod_eq_zero_iff,mem_biUnion]
  exact exists_congr fun t => and_congr_right fun ht => hu.mem (lines t ht) hp
theorem Eqs.same (hu:Eqs A u) (hl:IsLine A L) (hm:IsLine A M)
    (d:form (u L) ∣ form (u M)):L = M:= by
  have e:= (form_prime (hu L hl).1).irreducible.dvd_symm (form_prime (hu M hm).1).irreducible d
  ext p
  constructor
  · intro hp
    have pa:= hl.sub hp
    exact (hu.mem hm pa).mp (by
      obtain ⟨w,hw⟩:= d
      rw [hw,map_mul,(hu.mem hl pa).mpr hp,zero_mul])
  · intro hp
    have pa:= hm.sub hp
    exact (hu.mem hl pa).mp (by
      obtain ⟨w,hw⟩:= e
      rw [hw,map_mul,(hu.mem hm pa).mpr hp,zero_mul])
end
end OMA.S_g_gasca_maeztu_7.XM
end
section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
end
end OMA.S_g_gasca_maeztu_7.XM
end
end
section
section
namespace XMGascaFaces
open Finset
def indicator (i r:ℕ):ℕ:= if r = i then 1 else 0
def penalty (r:ℕ):ℕ :=
  4*indicator 3 r + 14*indicator 4 r + 26*indicator 5 r +
    40*indicator 6 r + 56*indicator 7 r
variable {β:Type*} (X:Finset β) (r:β → ℕ)
end XMGascaFaces
end
section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset
open scoped Classical
end
end OMA.S_g_gasca_maeztu_7.XM
end
section
namespace XMGascaArr
open Finset
open scoped Classical Matrix
abbrev Vec:= Fin 3 → ℝ
noncomputable def pencil (L:Finset Vec) (x:Vec):Finset Vec :=
  L.filter fun l => l ⬝ᵥ x = 0
noncomputable def vertices (L:Finset Vec):Finset (Finset Vec) :=
  L.powerset.filter fun S => 2 ≤ S.card∧∃ x:Vec,x ≠ 0∧S = pencil L x
structure Arrangement (L:Finset Vec):Prop where
  nonempty:L.Nonempty
  ne_zero:∀ l∈L,l ≠ 0
  distinct:∀ l∈L,∀ m∈L,l ≠ m → LinearIndependent ℝ ![l,m]
  four:∀ l∈L,4 ≤ ((vertices L).filter fun S => l∈S).card
end XMGascaArr
end
section
namespace XMGascaArr
namespace Face
open Finset
open scoped Classical Matrix
def Good (L:Finset Vec):Prop :=
  (∀ l∈L,l ≠ 0)∧∀ l∈L,∀ m∈L,l ≠ m → LinearIndependent ℝ ![l,m]
lemma Good.mono {L M:Finset Vec} (h:Good M) (s:L ⊆ M):Good L :=
  ⟨fun l hl => h.1 l (s hl),fun l hl m hm => h.2 l (s hl) m (s hm)⟩
def K (l:Vec):Submodule ℝ Vec where
  carrier:= {x | l ⬝ᵥ x = 0}
  add_mem':= by intro a b ha hb; simp_all [dotProduct_add]
  zero_mem':= by simp
  smul_mem':= by intro c x hx; simp_all [dotProduct_smul]
abbrev cr (l m:Vec):Vec:= crossProduct l m
lemma cr_ne {l m:Vec} (h:LinearIndependent ℝ ![l,m]):cr l m ≠ 0 :=
  crossProduct_ne_zero_iff_linearIndependent.2 h
lemma left_cr (l m:Vec):l ⬝ᵥ cr l m = 0:= by
  simp [cr,cross_apply,dotProduct,Fin.sum_univ_three]; ring
lemma right_cr (l m:Vec):m ⬝ᵥ cr l m = 0:= dot_cross_self l m
lemma sq_pos {w:Vec} (h:w ≠ 0):w ⬝ᵥ w ≠ 0:= fun e => h (dotProduct_self_eq_zero.1 e)
lemma para {l m x:Vec} (h:LinearIndependent ℝ ![l,m]) (hl:l ⬝ᵥ x = 0) (hm:m ⬝ᵥ x = 0) :
    ∃ c:ℝ,x = c • cr l m:= by
  have w:= sq_pos (cr_ne h)
  refine ⟨(cr l m ⬝ᵥ x) / (cr l m ⬝ᵥ cr l m),?_⟩
  have key:(cr l m ⬝ᵥ cr l m) • x = (cr l m ⬝ᵥ x) • cr l m:= by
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
    ∃ v:Vec,l ⬝ᵥ v = a∧m ⬝ᵥ v = b:= by
  have w:= sq_pos (cr_ne h)
  refine ⟨(cr l m ⬝ᵥ cr l m)⁻¹ • (a • cr m (cr l m) + b • cr (cr l m) l),?_,?_⟩ <;>
  · rw [dotProduct_smul,smul_eq_mul,inv_mul_eq_iff_eq_mul₀ w]
    simp [cr,cross_apply,dotProduct,Fin.sum_univ_three]
    ring
lemma same {l m x y:Vec} (h:LinearIndependent ℝ ![l,m]) (hx:x ≠ 0)
    (lx:l ⬝ᵥ x = 0) (mx:m ⬝ᵥ x = 0) (ly:l ⬝ᵥ y = 0) (my:m ⬝ᵥ y = 0) :
    ∃ c:ℝ,y = c • x:= by
  obtain ⟨a,rfl⟩:= para h lx mx
  obtain ⟨b,rfl⟩:= para h ly my
  have ha:a ≠ 0:= by rintro rfl; simp at hx
  exact ⟨b / a,by rw [smul_smul,div_mul_cancel₀ _ ha]⟩
lemma nudge (L:Finset Vec) (p v:Vec) :
    ∃ e:ℝ,0 < e∧∀ l∈L,∀ s:ℝ,0 < s * (l ⬝ᵥ p) → 0 < s * (l ⬝ᵥ (p + e • v)):= by
  have h:∀ l∈L,∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0),
      l ⬝ᵥ p ≠ 0 → 0 < (l ⬝ᵥ p) * (l ⬝ᵥ p + e * (l ⬝ᵥ v)):= by
    intro l _
    by_cases z:l ⬝ᵥ p = 0
    · simp [z]
    have c:Continuous fun e:ℝ => (l ⬝ᵥ p) * (l ⬝ᵥ p + e * (l ⬝ᵥ v)):= by fun_prop
    have t:= (c.tendsto 0).eventually (lt_mem_nhds (a:= (0:ℝ)) (by
      simpa using mul_self_pos.2 z))
    exact (t.filter_mono nhdsWithin_le_nhds).mono fun _ q _ => q
  obtain ⟨e,he,pos⟩:= (((Filter.eventually_all_finset L).2 h).and self_mem_nhdsWithin).exists
  refine ⟨e,pos,fun l hl s hs => ?_⟩
  have z:l ⬝ᵥ p ≠ 0:= by rintro z; simp [z] at hs
  have q:= mul_pos hs (he l hl z)
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul]
  have sq:0 < (l ⬝ᵥ p) * (l ⬝ᵥ p):= mul_self_pos.2 z
  by_contra n
  nlinarith
noncomputable def sg (C:Finset Vec) (l:Vec):ℝ:= if l∈C then 1 else -1
lemma sg_congr {C D:Finset Vec} {l:Vec} (h:l∈C ↔ l∈D):sg C l = sg D l:= by
  simp [sg,h]
lemma sg_mem {C:Finset Vec} {l:Vec} (h:l∈C):sg C l = 1:= if_pos h
lemma sg_not {C:Finset Vec} {l:Vec} (h:l ∉ C):sg C l = -1:= if_neg h
lemma sg_or (C:Finset Vec) (l:Vec):sg C l = 1 ∨ sg C l = -1:= by
  unfold sg; split <;> simp
noncomputable def topes (L:Finset Vec) (U:Submodule ℝ Vec):Finset (Finset Vec) :=
  L.powerset.filter fun C => ∃ x∈U,∀ l∈L,0 < sg C l * (l ⬝ᵥ x)
lemma mem_topes {L:Finset Vec} {U:Submodule ℝ Vec} {C:Finset Vec} :
    C∈topes L U ↔ C ⊆ L∧∃ x∈U,∀ l∈L,0 < sg C l * (l ⬝ᵥ x):= by
  simp [topes]
lemma mem_pencil {L:Finset Vec} {x k:Vec}:k∈pencil L x ↔ k∈L∧k ⬝ᵥ x = 0:= by
  simp [pencil]
noncomputable def pts (L:Finset Vec) (U:Submodule ℝ Vec) (c:ℕ):Finset (Finset Vec) :=
  L.powerset.filter fun S => c ≤ S.card∧∃ x∈U,x ≠ 0∧S = pencil L x
lemma mem_pts {L:Finset Vec} {U:Submodule ℝ Vec} {c:ℕ} {S:Finset Vec} :
    S∈pts L U c ↔ c ≤ S.card∧∃ x∈U,x ≠ 0∧S = pencil L x:= by
  simp only [pts,mem_filter,mem_powerset,and_iff_right_iff_imp]
  rintro ⟨_,x,_,_,rfl⟩
  exact filter_subset _ _
lemma vertices_eq (L:Finset Vec):vertices L = pts L ⊤ 2:= by
  ext S; simp [vertices,pts]
lemma mem_vertices {L S:Finset Vec} :
    S∈vertices L ↔ 2 ≤ S.card∧∃ x:Vec,x ≠ 0∧S = pencil L x:= by
  simp [vertices_eq,mem_pts]
lemma pencil_eq {l k x y:Vec} (h:LinearIndependent ℝ ![l,k]) (hx:x ≠ 0) (hy:y ≠ 0)
    (lx:l ⬝ᵥ x = 0) (kx:k ⬝ᵥ x = 0) (ly:l ⬝ᵥ y = 0) (ky:k ⬝ᵥ y = 0) (M:Finset Vec) :
    pencil M x = pencil M y:= by
  obtain ⟨c,rfl⟩:= same h hx lx kx ly ky
  have hc:c ≠ 0:= by rintro rfl; simp at hy
  ext j; simp [mem_pencil,hc]
noncomputable def fl (C:Finset Vec) (l:Vec):Finset Vec:= symmDiff C {l}
lemma mem_fl {C:Finset Vec} {l k:Vec}:k∈fl C l ↔ (k∈C∧k ≠ l) ∨ (k = l∧k ∉ C):= by
  simp [fl,mem_symmDiff]
lemma fl_fl (C:Finset Vec) (l:Vec):fl (fl C l) l = C:= by
  simp [fl]
lemma sg_fl (C:Finset Vec) (l:Vec):sg (fl C l) l = -sg C l:= by
  by_cases h:l∈C <;> simp [sg,mem_fl,h]
lemma sg_fl_ne (C:Finset Vec) {l k:Vec} (h:k ≠ l):sg (fl C l) k = sg C k :=
  sg_congr (by simp [mem_fl,h])
lemma sg_sq (C:Finset Vec) (l:Vec):sg C l * sg C l = 1:= by
  rcases sg_or C l with h | h <;> simp [h]
lemma fl_sub {L C:Finset Vec} {l:Vec} (h:C ⊆ L) (hl:l∈L):fl C l ⊆ L:= by
  intro k hk
  rcases mem_fl.1 hk with h' | h'
  · exact h h'.1
  · exact h'.1 ▸ hl
noncomputable abbrev T (L:Finset Vec):Finset (Finset Vec):= topes L ⊤
lemma mem_T {L C:Finset Vec}:C∈T L ↔ C ⊆ L∧∃ x:Vec,∀ l∈L,0 < sg C l * (l ⬝ᵥ x):= by
  simp [T,mem_topes]
noncomputable def walls (L C:Finset Vec):Finset Vec:= L.filter fun l => fl C l∈T L
lemma mem_walls {L C:Finset Vec} {l:Vec}:l∈walls L C ↔ l∈L∧fl C l∈T L:= by
  simp [walls]
theorem walls_suffice {L C:Finset Vec} (good:Good L) (hC:C∈T L) {z:Vec}
    (hz:∀ l∈walls L C,0 < sg C l * (l ⬝ᵥ z)):∀ l∈L,0 < sg C l * (l ⬝ᵥ z):= by
  obtain ⟨sub,x,hx⟩:= mem_T.1 hC
  let P:Finset (Finset Vec):= L.powerset.filter fun W =>
    ∀ y:Vec,(∀ l∈W,0 < sg C l * (l ⬝ᵥ y)) → ∀ l∈L,0 < sg C l * (l ⬝ᵥ y)
  obtain ⟨W,hW,min⟩:= P.exists_min_image card ⟨L,by simp [P]⟩
  obtain ⟨WL,suff⟩:= mem_filter.1 hW
  rw [mem_powerset] at WL
  refine suff z fun n hn => hz n (mem_walls.2 ⟨WL hn,?_⟩)
  have bad:W.erase n ∉ P:= fun h => by
    have:= min _ h
    rw [card_erase_of_mem hn] at this
    have:= card_pos.2 ⟨n,hn⟩
    omega
  simp only [P,mem_filter,mem_powerset,(erase_subset n W).trans WL,true_and,not_forall] at bad
  obtain ⟨y,hy,k,hk,nk⟩:= bad
  have ny:sg C n * (n ⬝ᵥ y) ≤ 0:= by
    by_contra q
    refine nk (suff y (fun l hl => ?_) k hk)
    by_cases e:l = n
    · subst e; exact not_le.1 q
    · exact hy l (mem_erase.2 ⟨e,hl⟩)
  have nx:= hx n (WL hn)
  have ns:= sg_sq C n
  set p:Vec:= (-(sg C n * (n ⬝ᵥ y))) • x + (sg C n * (n ⬝ᵥ x)) • y with hp
  have np:n ⬝ᵥ p = 0:= by
    simp only [hp,dotProduct_add,dotProduct_smul,smul_eq_mul]; ring
  have wp:∀ l∈W,l ≠ n → 0 < sg C l * (l ⬝ᵥ p):= by
    intro l hl e
    simp only [hp,dotProduct_add,dotProduct_smul,smul_eq_mul]
    have a:= mul_nonneg (neg_nonneg.2 ny) (hx l (WL hl)).le
    have b:= mul_pos nx (hy l (mem_erase.2 ⟨e,hl⟩))
    linarith
  have lp:∀ l∈L,l ≠ n → 0 < sg C l * (l ⬝ᵥ p):= by
    intro l hl e
    by_contra q
    obtain ⟨v,v1,v2⟩:= solve (good.2 n (WL hn) l hl e.symm) (sg C n) (-sg C l)
    obtain ⟨t,pos,ht⟩:= nudge W p v
    have:= suff (p + t • v) (fun j hj => ?_) l hl
    · rw [dotProduct_add,dotProduct_smul,v2,smul_eq_mul] at this
      have:= sg_sq C l
      nlinarith
    · by_cases e:j = n
      · subst e
        rw [dotProduct_add,dotProduct_smul,v1,np,smul_eq_mul]
        nlinarith
      · exact ht j hj _ (wp j hj e)
  obtain ⟨t,pos,ht⟩:= nudge L p (-x)
  refine mem_T.2 ⟨fl_sub sub (WL hn),p + t • (-x),fun l hl => ?_⟩
  by_cases e:l = n
  · subst e
    rw [sg_fl,dotProduct_add,dotProduct_smul,dotProduct_neg,np,smul_eq_mul]
    nlinarith [mul_pos pos nx]
  · rw [sg_fl_ne C e]; exact ht l hl _ (lp l hl e)
lemma common_zero {B:Finset Vec} (h:B.card ≤ 2):∃ u:Vec,u ≠ 0∧∀ b∈B,b ⬝ᵥ u = 0:= by
  let f:Vec →ₗ[ℝ] (B → ℝ):= (Matrix.of fun b:B => (b:Vec)).mulVecLin
  have:LinearMap.ker f ≠ ⊥:= LinearMap.ker_ne_bot_of_finrank_lt (by simp; omega)
  obtain ⟨u,hu,u0⟩:= (Submodule.ne_bot_iff _).1 this
  exact ⟨u,u0,fun b hb => congrFun (LinearMap.mem_ker.1 hu) ⟨b,hb⟩⟩
lemma _root_.XMGascaArr.Arrangement.good {L:Finset Vec} (h:Arrangement L):Good L:= ⟨h.ne_zero,h.distinct⟩
theorem blocked {L C A B:Finset Vec} (arr:Arrangement L) (hC:C∈T L)
    (cA:A.card ≤ 2) (cB:B.card ≤ 2) (hW:∀ l∈walls L C,l∈A ∨ l∈B)
    (hA:∀ a∈A,a∈walls L C∧∀ l∈walls L (fl C a),l = a ∨ l∈B):False:= by
  have good:= arr.good
  obtain ⟨sub,x,hx⟩:= mem_T.1 hC
  obtain ⟨u,u0,hu⟩:= common_zero cB
  have conc:∀ k∈L,k ∉ A → k ⬝ᵥ u = 0:= by
    intro k hk kA
    by_contra ku
    obtain ⟨t,pos,ht⟩:= nudge L ((-(sg C k * (k ⬝ᵥ u))) • u) x
    set z:= (-(sg C k * (k ⬝ᵥ u))) • u + t • x with hz
    have kz:0 < -sg C k * (k ⬝ᵥ z):= by
      refine ht k hk _ ?_
      rw [dotProduct_smul,smul_eq_mul]
      nlinarith [sg_sq C k,mul_self_pos.2 ku]
    have van:∀ l∈L,l ⬝ᵥ u = 0 → 0 < sg C l * (l ⬝ᵥ z):= by
      intro l hl e
      rw [hz,dotProduct_add,dotProduct_smul,dotProduct_smul,e,smul_zero,zero_add,smul_eq_mul]
      nlinarith [mul_pos pos (hx l hl)]
    have nz:∀ l∈L,l ⬝ᵥ z ≠ 0:= by
      intro l hl e
      by_cases q:l ⬝ᵥ u = 0
      · have:= van l hl q; simp [e] at this
      · have:= ht l hl (l ⬝ᵥ ((-(sg C k * (k ⬝ᵥ u))) • u)) (mul_self_pos.2 (by
          rw [dotProduct_smul,smul_eq_mul]
          have:sg C k ≠ 0:= fun h => by have:= sg_sq C k; simp [h] at this
          exact mul_ne_zero (neg_ne_zero.2 (mul_ne_zero this ku)) q))
        rw [e] at this; simp at this
    by_cases all:∀ a∈A,0 < sg C a * (a ⬝ᵥ z)
    · have:= walls_suffice good hC (z:= z) (fun l hl => (hW l hl).elim (all l)
        fun b => van l (mem_walls.1 hl).1 (hu l b)) k hk
      linarith
    · push Not at all
      obtain ⟨a,ha,na⟩:= all
      obtain ⟨wa,h⟩:= hA a ha
      obtain ⟨aL,aT⟩:= mem_walls.1 wa
      have na':0 < sg (fl C a) a * (a ⬝ᵥ z):= by
        rw [sg_fl]
        have:sg C a * (a ⬝ᵥ z) ≠ 0:= mul_ne_zero
          (fun h => by have:= sg_sq C a; simp [h] at this) (nz a aL)
        have:= lt_of_le_of_ne na this
        linarith
      have:= walls_suffice good aT (z:= z) (fun l hl => ?_) k hk
      · rw [sg_fl_ne C (fun e:k = a => kA (e.symm ▸ ha))] at this; linarith
      · by_cases e:l = a
        · rw [e]; exact na'
        · rw [sg_fl_ne C e]
          exact van l (mem_walls.1 hl).1 (hu l ((h l hl).resolve_left e))
  obtain ⟨m,hm,mA⟩:∃ m∈L,m∈A → L ⊆ A:= by
    by_cases h:L ⊆ A
    · obtain ⟨m,hm⟩:= arr.nonempty; exact ⟨m,hm,fun _ => h⟩
    · obtain ⟨m,hm,n⟩:= not_subset.1 h; exact ⟨m,hm,fun q => absurd q n⟩
  have cover:(vertices L).filter (m∈·) ⊆
      insert (pencil L u) (A.image fun k => pencil L (cr m k)):= by
    intro S hS
    obtain ⟨hS,mS⟩:= mem_filter.1 hS
    obtain ⟨n,y,y0,rfl⟩:= mem_vertices.1 hS
    obtain ⟨k,kS,km⟩:= exists_mem_ne (Nat.lt_of_succ_le n) m
    rw [mem_pencil] at mS kS
    have ind:= good.2 m hm k kS.1 km.symm
    by_cases kA:k∈A
    · exact mem_insert_of_mem (mem_image.2 ⟨k,kA,
        pencil_eq ind (cr_ne ind) y0 (left_cr _ _) (right_cr _ _) mS.2 kS.2 _⟩)
    · rw [mem_insert]; left
      exact pencil_eq ind y0 u0 mS.2 kS.2 (conc m hm fun h => kA (mA h kS.1)) (conc k kS.1 kA) _
  have:= arr.four m hm
  have:= card_le_card cover
  have:= card_insert_le (pencil L u) (A.image fun k => pencil L (cr m k))
  have:= card_image_le (s:= A) (f:= fun k => pencil L (cr m k))
  omega
noncomputable def dbl (L C:Finset Vec):Finset (Finset Vec) :=
  (vertices L).filter fun S => S.card = 2 ∧
    ∃ x:Vec,x ≠ 0∧S = pencil L x∧∀ k∈L,0 ≤ sg C k * (k ⬝ᵥ x)
lemma mem_dbl {L C S:Finset Vec}:S∈dbl L C ↔ S.card = 2 ∧
    ∃ x:Vec,x ≠ 0∧S = pencil L x∧∀ k∈L,0 ≤ sg C k * (k ⬝ᵥ x):= by
  simp only [dbl,mem_filter,mem_vertices,and_iff_right_iff_imp]
  rintro ⟨h,x,x0,e,_⟩
  exact ⟨h.ge,x,x0,e⟩
lemma dbl_tope {L C S:Finset Vec} (good:Good L) (sub:C ⊆ L) (h:S∈dbl L C):C∈T L:= by
  obtain ⟨c,x,x0,rfl,w⟩:= mem_dbl.1 h
  obtain ⟨l,m,lm,e⟩:= card_eq_two.1 c
  have hl:l∈pencil L x:= by simp [e]
  have hm:m∈pencil L x:= by simp [e]
  rw [mem_pencil] at hl hm
  obtain ⟨v,v1,v2⟩:= solve (good.2 l hl.1 m hm.1 lm) (sg C l) (sg C m)
  obtain ⟨t,pos,ht⟩:= nudge L x v
  refine mem_T.2 ⟨sub,x + t • v,fun k hk => ?_⟩
  by_cases z:k ⬝ᵥ x = 0
  · have:k∈({l,m}:Finset Vec):= e ▸ mem_pencil.2 ⟨hk,z⟩
    rw [mem_insert,mem_singleton] at this
    rw [dotProduct_add,dotProduct_smul,z,smul_eq_mul]
    have:= sg_sq C k
    rcases this with _
    rcases ‹k = l ∨ k = m› with rfl | rfl
    · rw [v1]; nlinarith
    · rw [v2]; nlinarith
  · refine ht k hk _ (lt_of_le_of_ne (w k hk) (Ne.symm (mul_ne_zero ?_ z)))
    intro h; have:= sg_sq C k; simp [h] at this
lemma dbl_fl {L C S:Finset Vec} {l:Vec} (h:S∈dbl L C) (hl:l∈S):S∈dbl L (fl C l):= by
  obtain ⟨c,x,x0,rfl,w⟩:= mem_dbl.1 h
  refine mem_dbl.2 ⟨c,x,x0,rfl,fun k hk => ?_⟩
  by_cases e:k = l
  · subst e; rw [(mem_pencil.1 hl).2]; simp
  · rw [sg_fl_ne C e]; exact w k hk
lemma dbl_sub {L C S:Finset Vec} (h:S∈dbl L C):S ⊆ L:= by
  obtain ⟨_,x,_,rfl,_⟩:= mem_dbl.1 h
  exact filter_subset _ _
lemma dbl_walls {L C S:Finset Vec} (good:Good L) (hC:C∈T L) (h:S∈dbl L C) :
    S ⊆ walls L C:= fun _ hl => mem_walls.2 ⟨dbl_sub h hl,
  dbl_tope good (fl_sub (mem_T.1 hC).1 (dbl_sub h hl)) (dbl_fl h hl)⟩
noncomputable def deg (L C:Finset Vec) (l:Vec):ℕ:= ((dbl L C).filter (l∈·)).card
lemma deg_fl (L C:Finset Vec) (l:Vec):deg L (fl C l) l = deg L C l:= by
  unfold deg
  congr 1
  ext S
  simp only [mem_filter,and_congr_left_iff]
  exact fun hl => ⟨fun h => fl_fl C l ▸ dbl_fl h hl,fun h => dbl_fl h hl⟩
lemma dep {l x y z:Vec} (l0:l ≠ 0) (hx:l ⬝ᵥ x = 0) (hy:l ⬝ᵥ y = 0) (hz:l ⬝ᵥ z = 0) :
    ∃ a b c:ℝ,(a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)∧∀ m:Vec,
      a * (m ⬝ᵥ x) + b * (m ⬝ᵥ y) + c * (m ⬝ᵥ z) = 0:= by
  let M:Matrix (Fin 3) (Fin 3) ℝ:= Matrix.of ![x,y,z]
  have d:M.det = 0:= Matrix.exists_mulVec_eq_zero_iff.1 ⟨l,l0,by
    ext i; fin_cases i <;> simpa [M,Matrix.mulVec,dotProduct_comm] using by assumption⟩
  obtain ⟨v,v0,hv⟩:= Matrix.exists_vecMul_eq_zero_iff.2 d
  refine ⟨v 0,v 1,v 2,?_,fun m => ?_⟩
  · by_contra n
    push Not at n
    exact v0 (by ext i; fin_cases i <;> simp [n])
  · have h i:= congrFun hv i
    simp only [M,Matrix.vecMul,dotProduct,Fin.sum_univ_three,Matrix.of_apply,Pi.zero_apply,
      Matrix.cons_val] at h
    simp only [dotProduct,Fin.sum_univ_three]
    linear_combination m 0 * h 0 + m 1 * h 1 + m 2 * h 2
lemma deg_le {L:Finset Vec} (good:Good L) (C:Finset Vec) {l:Vec} (hl:l∈L) :
    deg L C l ≤ 2:= by
  by_contra n
  obtain ⟨S₁,h₁,S₂,h₂,S₃,h₃,n₁₂,n₁₃,n₂₃⟩:= two_lt_card.1 (not_le.1 n)
  have get:∀ S∈(dbl L C).filter (l∈·),∃ (m x:Vec),m∈L∧l ⬝ᵥ x = 0∧m ⬝ᵥ x = 0 ∧
      (∀ k∈L,0 ≤ sg C k * (k ⬝ᵥ x))∧S = pencil L x∧S = {l,m}:= by
    intro S h
    obtain ⟨h,lS⟩:= mem_filter.1 h
    obtain ⟨c,x,x0,rfl,w⟩:= mem_dbl.1 h
    obtain ⟨m,hm⟩:= card_eq_one.1 (by rw [card_erase_of_mem lS,c]:((pencil L x).erase l).card = 1)
    have mS:= mem_pencil.1 (mem_of_mem_erase (hm ▸ mem_singleton_self m))
    exact ⟨m,x,mS.1,(mem_pencil.1 lS).2,mS.2,w,rfl,by rw [← hm,insert_erase lS]⟩
  obtain ⟨a,x,aL,lx,ax,wx,ex,e₁⟩:= get _ h₁
  obtain ⟨b,y,bL,ly,hby,wy,ey,e₂⟩:= get _ h₂
  obtain ⟨c,z,cL,lz,cz,wz,ez,e₃⟩:= get _ h₃
  have str:∀ {S R:Finset Vec} {m w:Vec},S ≠ R → S = {l,m} → R.card = 2 → S.card = 2 →
      l∈R → R = pencil L w → m∈L → (∀ k∈L,0 ≤ sg C k * (k ⬝ᵥ w)) →
      0 < sg C m * (m ⬝ᵥ w):= by
    intro S R m w ne e cR cS lR eR mL h
    refine lt_of_le_of_ne (h m mL) (Ne.symm (mul_ne_zero ?_ fun q => ne ?_))
    · intro h; have:= sg_sq C m; simp [h] at this
    · refine eq_of_subset_of_card_le ?_ (by omega)
      rw [e,insert_subset_iff,singleton_subset_iff]
      exact ⟨lR,eR ▸ mem_pencil.2 ⟨mL,q⟩⟩
  have c₁:= (mem_dbl.1 (mem_filter.1 h₁).1).1
  have c₂:= (mem_dbl.1 (mem_filter.1 h₂).1).1
  have c₃:= (mem_dbl.1 (mem_filter.1 h₃).1).1
  have l₁:= (mem_filter.1 h₁).2
  have l₂:= (mem_filter.1 h₂).2
  have l₃:= (mem_filter.1 h₃).2
  have ay:= str n₁₂ e₁ c₂ c₁ l₂ ey aL wy
  have az:= str n₁₃ e₁ c₃ c₁ l₃ ez aL wz
  have bx:= str n₁₂.symm e₂ c₁ c₂ l₁ ex bL wx
  have bz:= str n₂₃ e₂ c₃ c₂ l₃ ez bL wz
  have cx:= str n₁₃.symm e₃ c₁ c₃ l₁ ex cL wx
  have cy:= str n₂₃.symm e₃ c₂ c₃ l₂ ey cL wy
  obtain ⟨p,q,r,nz,rel⟩:= dep (good.1 l hl) lx ly lz
  have ra:q * (sg C a * (a ⬝ᵥ y)) + r * (sg C a * (a ⬝ᵥ z)) = 0:= by
    linear_combination sg C a * rel a - sg C a * p * ax
  have rb:p * (sg C b * (b ⬝ᵥ x)) + r * (sg C b * (b ⬝ᵥ z)) = 0:= by
    linear_combination sg C b * rel b - sg C b * q * hby
  have rc:p * (sg C c * (c ⬝ᵥ x)) + q * (sg C c * (c ⬝ᵥ y)) = 0:= by
    linear_combination sg C c * rel c - sg C c * r * cz
  have two:∀ {s t u v:ℝ},0 < u → 0 < v → s * u + t * v = 0 →
      (0 < s → t < 0)∧(s < 0 → 0 < t)∧(s = 0 → t = 0):= by
    intro s t u v hu hv h
    refine ⟨fun hs => ?_,fun hs => ?_,fun hs => ?_⟩
    · by_contra n; nlinarith [mul_pos hs hu,mul_nonneg (not_lt.1 n) hv.le]
    · by_contra n; nlinarith [mul_pos (neg_pos.2 hs) hu,mul_nonneg (neg_nonneg.2 (not_lt.1 n)) hv.le]
    · subst hs; simpa [hv.ne'] using h
  have A:= two ay az ra
  have B:= two bx bz rb
  have D:= two cx cy rc
  rcases lt_trichotomy p 0 with h | h | h
  · linarith [B.2.1 h,A.1 (D.2.1 h)]
  · simp [h,D.2.2 h,B.2.2 h] at nz
  · linarith [B.1 h,A.2.1 (D.1 h)]
lemma eight {L S:Finset Vec} (arr:Arrangement L) (hS:S∈vertices L) (c:S.card = 2) :
    8 ≤ ((T L).filter (S∈dbl L ·)).card:= by
  have good:= arr.good
  obtain ⟨_,x,x0,e⟩:= mem_vertices.1 hS
  obtain ⟨k,kL,kx⟩:∃ k∈L,k ⬝ᵥ x ≠ 0:= by
    by_contra n
    push Not at n
    have eq:S = L:= by rw [e]; exact filter_true_of_mem n
    obtain ⟨l,hl⟩:= arr.nonempty
    have h:(vertices L).filter (l∈·) ⊆ {S}:= by
      intro R hR
      obtain ⟨n,y,_,rfl⟩:= mem_vertices.1 (mem_filter.1 hR).1
      rw [mem_singleton]
      exact eq_of_subset_of_card_le (eq ▸ filter_subset _ _) (by omega)
    have:= card_le_card h
    have:= arr.four l hl
    simp at *; omega
  let F:Vec → Finset (Finset Vec):= fun y =>
    S.powerset.image fun R => (L.filter fun j => 0 < j ⬝ᵥ y) ∪ R
  have hF:∀ y:Vec,y ≠ 0 → S = pencil L y →
      (F y).card = 4∧F y ⊆ (T L).filter (S∈dbl L ·):= by
    intro y y0 ey
    constructor
    · rw [card_image_of_injOn,card_powerset,c]
      · rfl
      intro R hR Q hQ eq
      have key:∀ R∈S.powerset,((L.filter fun j => 0 < j ⬝ᵥ y) ∪ R)∩S = R:= by
        intro R hR
        ext j
        simp only [mem_inter,mem_union,mem_filter]
        constructor
        · rintro ⟨h | h,jS⟩
          · rw [ey,mem_pencil] at jS; linarith [h.2,jS.2]
          · exact h
        · exact fun h => ⟨Or.inr h,mem_powerset.1 hR h⟩
      rw [← key R hR,← key Q hQ]
      exact congrArg (·∩S) eq
    · intro C hC
      obtain ⟨R,hR,rfl⟩:= mem_image.1 hC
      rw [mem_powerset] at hR
      have sub:(L.filter fun j => 0 < j ⬝ᵥ y) ∪ R ⊆ L :=
        union_subset (filter_subset _ _) (hR.trans (ey ▸ filter_subset _ _))
      have d:S∈dbl L ((L.filter fun j => 0 < j ⬝ᵥ y) ∪ R):= by
        refine mem_dbl.2 ⟨c,y,y0,ey,fun j hj => ?_⟩
        by_cases h:j∈(L.filter fun j => 0 < j ⬝ᵥ y) ∪ R
        · rw [sg_mem h]
          rcases mem_union.1 h with h | h
          · linarith [(mem_filter.1 h).2]
          · have:= hR h; rw [ey,mem_pencil] at this; simp [this.2]
        · rw [sg_not h]
          have:¬ 0 < j ⬝ᵥ y:= fun q => h (mem_union_left _ (mem_filter.2 ⟨hj,q⟩))
          linarith
      exact mem_filter.2 ⟨dbl_tope good sub d,d⟩
  obtain ⟨a₁,b₁⟩:= hF x x0 e
  obtain ⟨a₂,b₂⟩:= hF (-x) (neg_ne_zero.2 x0) (by rw [e]; ext j; simp [mem_pencil])
  have dis:Disjoint (F x) (F (-x)):= by
    rw [disjoint_left]
    intro C h h'
    obtain ⟨R,hR,rfl⟩:= mem_image.1 h
    obtain ⟨Q,hQ,eq⟩:= mem_image.1 h'
    have kS:∀ R∈S.powerset,k ∉ R:= fun R hR h => by
      have:= mem_powerset.1 hR h; rw [e,mem_pencil] at this; exact kx this.2
    have:= congrArg (k∈·) eq
    simp only [mem_union,mem_filter,kL,true_and,kS R hR,kS Q hQ,or_false,dotProduct_neg,
      eq_iff_iff] at this
    rcases lt_or_gt_of_ne kx with q | q
    · linarith [this.1 (by linarith)]
    · linarith [this.2 q]
  have:= card_le_card (union_subset b₁ b₂)
  rw [card_union_of_disjoint dis,a₁,a₂] at this
  exact this
noncomputable def send (L C:Finset Vec) (l:Vec):ℕ :=
  if (walls L C).card = 3∧deg L C l = 2 then 1 else 0
lemma handshake {L C:Finset Vec} (good:Good L) (hC:C∈T L) :
    ∑ l∈walls L C,deg L C l = 2 * (dbl L C).card:= by
  simp only [deg,card_filter]
  rw [sum_comm,mul_comm,← smul_eq_mul,← sum_const]
  refine sum_congr rfl fun S hS => ?_
  rw [← card_filter,filter_mem_eq_inter,inter_eq_right.2 (dbl_walls good hC hS)]
  exact (mem_dbl.1 hS).1
lemma nbrs {L C:Finset Vec} {l:Vec} (h:deg L C l = 2) :
    ∃ m n,l ≠ m∧l ≠ n∧m ≠ n∧{l,m}∈dbl L C∧{l,n}∈dbl L C:= by
  obtain ⟨S,R,ne,e⟩:= card_eq_two.1 h
  have get:∀ S∈(dbl L C).filter (l∈·),∃ m,l ≠ m∧S = {l,m}∧{l,m}∈dbl L C:= by
    intro S h
    obtain ⟨h,lS⟩:= mem_filter.1 h
    obtain ⟨m,hm⟩:= card_eq_one.1
      (by rw [card_erase_of_mem lS,(mem_dbl.1 h).1]:(S.erase l).card = 1)
    have eS:S = {l,m}:= by rw [← hm,insert_erase lS]
    exact ⟨m,(mem_erase.1 (hm ▸ mem_singleton_self m)).1.symm,eS,eS ▸ h⟩
  obtain ⟨m,lm,eS,hm⟩:= get S (by rw [e]; simp)
  obtain ⟨n,ln,eR,hn⟩:= get R (by rw [e]; simp)
  exact ⟨m,n,lm,ln,fun q => ne (by rw [eS,eR,q]),hm,hn⟩
lemma across {L C:Finset Vec} (good:Good L) (hC:C∈T L) {l:Vec} (hl:l∈walls L C)
    (h:send L (fl C l) l = 1) :
    ∃ m n,l ≠ m∧l ≠ n∧m ≠ n∧{l,m}∈dbl L C∧{l,n}∈dbl L C ∧
      m∈walls L C∧n∈walls L C∧walls L (fl C l) = {l,m,n}:= by
  have q:(walls L (fl C l)).card = 3∧deg L (fl C l) l = 2:= by
    by_contra n; simp [send,n] at h
  obtain ⟨m,n,lm,ln,mn,hm,hn⟩:= nbrs (deg_fl L C l ▸ q.2)
  have hD:= (mem_walls.1 hl).2
  refine ⟨m,n,lm,ln,mn,hm,hn,dbl_walls good hC hm (by simp),dbl_walls good hC hn (by simp),
    (eq_of_subset_of_card_le ?_ ?_).symm⟩
  · have a:= dbl_walls good hD (dbl_fl hm (by simp:l∈({l,m}:Finset Vec)))
    have b:= dbl_walls good hD (dbl_fl hn (by simp:l∈({l,n}:Finset Vec)))
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact a (by simp)
    · exact a (by simp)
    · exact b (by simp)
  · rw [q.1,card_eq_three.2 ⟨l,m,n,lm,ln,mn,rfl⟩]
lemma adjacent {L C:Finset Vec} (arr:Arrangement L) (hC:C∈T L) (four:(walls L C).card = 4)
    {a c:Vec} (ha:a∈walls L C) (hc:c∈walls L C) (ac:a ≠ c)
    (sa:send L (fl C a) a = 1) (sc:send L (fl C c) c = 1):{a,c}∈dbl L C:= by
  by_contra no
  have cB:(((walls L C).erase a).erase c).card = 2:= by
    rw [card_erase_of_mem (mem_erase.2 ⟨ac.symm,hc⟩),card_erase_of_mem ha,four]
  refine blocked (A:= {a,c}) (B:= ((walls L C).erase a).erase c) arr hC card_le_two cB.le
    (fun l hl => ?_) fun b hb => ?_
  · simp only [mem_insert,mem_singleton,mem_erase]; tauto
  · have go:∀ {a c:Vec},a∈walls L C → send L (fl C a) a = 1 → {a,c} ∉ dbl L C →
        ∀ l∈walls L (fl C a),l = a ∨ (l ≠ a∧l ≠ c∧l∈walls L C):= by
      intro a c ha sa no l hl
      obtain ⟨m,n,am,an,_,hm,hn,wm,wn,e⟩:= across arr.good hC ha sa
      rw [e] at hl
      simp only [mem_insert,mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨am.symm,fun q => no (q ▸ hm),wm⟩
      · exact Or.inr ⟨an.symm,fun q => no (q ▸ hn),wn⟩
    simp only [mem_insert,mem_singleton] at hb
    rcases hb with rfl | rfl
    · refine ⟨ha,fun l hl => (go ha sa no l hl).imp_right fun h => ?_⟩
      simp only [mem_erase]; tauto
    · refine ⟨hc,fun l hl => (go hc sc (pair_comm a b ▸ no) l hl).imp_right fun h => ?_⟩
      simp only [mem_erase]; tauto
end Face
open Finset Face
open scoped Classical Matrix
end XMGascaArr
end
section
namespace XMGascaBudget
open Finset XMGascaArr XMGascaFaces
open scoped Classical Matrix
def Distinct (L:Finset Vec):Prop :=
  ∀ l∈L,∀ m∈L,l ≠ m → LinearIndependent ℝ ![l,m]
theorem zero_iff_cross {l m x:Vec} (ind:LinearIndependent ℝ ![l,m]) (nx:x ≠ 0)
    (hl:l ⬝ᵥ x = 0) (hm:m ⬝ᵥ x = 0) (k:Vec):k ⬝ᵥ x = 0 ↔ k ⬝ᵥ (l ⨯₃ m) = 0:= by
  have nc:= crossProduct_ne_zero_iff_linearIndependent.mpr ind
  have z:x ⨯₃ (l ⨯₃ m) = 0:= by
    rw [cross_cross_eq_smul_sub_smul',dotProduct_comm x m,hl,hm,zero_smul,zero_smul,
      sub_zero]
  have e:= cross_cross_eq_smul_sub_smul' k x (l ⨯₃ m)
  rw [z,map_zero,dotProduct_comm x k] at e
  have e:= (sub_eq_zero.mp e.symm)
  constructor <;> intro h <;> rw [h,zero_smul] at e
  · exact (smul_eq_zero.mp e).resolve_right nx
  · exact (smul_eq_zero.mp e.symm).resolve_right nc
theorem pencil_unique {L:Finset Vec} (dis:Distinct L) {x y l m:Vec} (nx:x ≠ 0)
    (ny:y ≠ 0) (ne:l ≠ m) (lx:l∈pencil L x) (mx:m∈pencil L x)
    (ly:l∈pencil L y) (my:m∈pencil L y):pencil L x = pencil L y:= by
  simp only [pencil,mem_filter] at lx mx ly my
  have ind:= dis l lx.1 m mx.1 ne
  exact filter_congr fun k _ => (zero_iff_cross ind nx lx.2 mx.2 k).trans
    (zero_iff_cross ind ny ly.2 my.2 k).symm
end XMGascaBudget
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset XMGascaArr XMGascaFaces XMGascaBudget
open scoped Classical Matrix
end
end OMA.S_g_gasca_maeztu_7.XM
end
section
namespace XMGascaBudget
open Finset XMGascaArr XMGascaFaces
open scoped Classical Matrix
def weight (r:ℕ):= penalty r + 74 * indicator 8 r
end XMGascaBudget
end
section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset XMGascaArr XMGascaFaces XMGascaBudget
open scoped Classical Matrix
end OMA.S_g_gasca_maeztu_7.XM
end
section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset XMGascaArr XMGascaFaces XMGascaBudget
open scoped Classical
end OMA.S_g_gasca_maeztu_7.XM
end
section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset XMGascaArr XMGascaFaces XMGascaBudget
open scoped Classical
end OMA.S_g_gasca_maeztu_7.XM
end
section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset
open scoped Classical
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
section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C:Finset Vec}
noncomputable def busy (L C:Finset Vec) :=
  (walls L C).filter fun a => send L (fl C a) a = 1
noncomputable def quiet (L C:Finset Vec) :=
  (walls L C).filter fun a => send L (fl C a) a ≠ 1
theorem busy_sum (L C:Finset Vec) :
    ∑ l∈walls L C,send L (fl C l) l = (busy L C).card:= by
  unfold busy
  rw [card_filter]
  refine sum_congr rfl fun l _ => ?_
  unfold send
  split <;> simp
theorem no_three_receivers (arr:Arrangement L) (hc:C∈T L)
    (four:(walls L C).card = 4):(busy L C).card ≤ 2:= by
  by_contra! big
  obtain ⟨a,ha,b,hb,c,hcc,ab,ac,bc⟩:= two_lt_card.mp big
  obtain ⟨ha,sa⟩:= mem_filter.mp ha
  obtain ⟨hb,sb⟩:= mem_filter.mp hb
  obtain ⟨hc',sc⟩:= mem_filter.mp hcc
  have mab:= adjacent arr hc four ha hb ab sa sb
  have mac:= adjacent arr hc four ha hc' ac sa sc
  have mbc:= adjacent arr hc four hb hc' bc sb sc
  have less:({a,b,c}:Finset Vec).card < (walls L C).card:= by
    rw [four]
    exact lt_of_le_of_lt (card_le_three ..) (by decide)
  obtain ⟨k,hk,miss⟩:= exists_mem_notMem_of_card_lt_card less
  simp only [mem_insert,mem_singleton,not_or] at miss
  obtain ⟨ka,kb,kc⟩:= miss
  change k ≠ a at ka
  change k ≠ b at kb
  change k ≠ c at kc
  have ga:= (mem_walls.mp ha).2
  have al:= (mem_walls.mp ha).1
  have bl:= (mem_walls.mp hb).1
  have cl:= (mem_walls.mp hc').1
  obtain ⟨kl,gk⟩:= mem_walls.mp hk
  obtain ⟨_,z,hz⟩:= mem_T.mp gk
  obtain ⟨_,y,_,ey,hy⟩:= mem_dbl.mp mbc
  have by0:b ⬝ᵥ y = 0:= (mem_pencil.mp (ey ▸ (show b∈({b,c}:Finset Vec) by simp))).2
  have cy0:c ⬝ᵥ y = 0:= (mem_pencil.mp (ey ▸ (show c∈({b,c}:Finset Vec) by simp))).2
  have az:= hz a al
  rw [sg_fl_ne C ka.symm] at az
  have ay:0 < sg C a * (a ⬝ᵥ y):= by
    refine lt_of_le_of_ne (hy a al) (Ne.symm (mul_ne_zero ?_ ?_))
    · intro n
      have:= sg_sq C a
      simp [n] at this
    intro n
    have m:a∈pencil L y:= mem_pencil.mpr ⟨al,n⟩
    simp [← ey,ab,ac] at m
  have cab:= dbl_walls arr.good ga (dbl_fl mab (by simp:a∈({a,b}:Finset Vec)))
  have cac:= dbl_walls arr.good ga (dbl_fl mac (by simp:a∈({a,c}:Finset Vec)))
  have eq:walls L (fl C a) = {a,b,c}:= by
    apply Eq.symm
    refine eq_of_subset_of_card_le ?_ ?_
    · simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨cab (by simp),cab (by simp),cac (by simp)⟩
    · unfold send at sa
      split at sa
      · rename_i tmp
        rw [tmp.1,card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩]
      contradiction
  let t:= (sg C a * (a ⬝ᵥ z) + 1) / (sg C a * (a ⬝ᵥ y))
  have pos:0 < t:= div_pos (by linarith) ay
  have s:t * (sg C a * (a ⬝ᵥ y)) = sg C a * (a ⬝ᵥ z) + 1 :=
    div_mul_cancel₀ _ ay.ne'
  have w:= walls_suffice arr.good ga (z:= z - t • y) (by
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
  have kz:= hz k kl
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
  (dbl L C).card + ∑ l∈walls L C,send L (fl C l) l + 14 =
    5 * (walls L C).card + ∑ l∈walls L C,send L C l
theorem shape (arr:Arrangement L) (hC:C∈T L) (eq:tight L C) :
    ((walls L C).card = 3∧(∑ l∈walls L C,send L C l) ≤ 1) ∨
    ((walls L C).card = 4∧(busy L C).card = 2 ∧
      ∀ l∈walls L C,deg L C l = 2):= by
  unfold tight at eq
  have good:= arr.good
  have three:3 ≤ (walls L C).card:= by
    by_contra n
    exact blocked (A:= ∅) (B:= walls L C) arr hC (by simp) (by omega) (fun _ h => Or.inr h)
      (by simp)
  have H:= handshake good hC
  have dl:∀ l∈walls L C,deg L C l ≤ 2:= fun l hl => deg_le good C (mem_walls.1 hl).1
  have recv:∀ l,send L (fl C l) l ≤ if deg L C l = 2 then 1 else 0:= by
    intro l; unfold send; rw [deg_fl]; split_ifs <;> simp_all
  have R:= sum_le_sum (s:= walls L C) fun l _ => recv l
  have E₁:∑ l∈walls L C,deg L C l ≤
      ∑ l∈walls L C,(1 + if deg L C l = 2 then 1 else 0) :=
    sum_le_sum fun l hl => by have:= dl l hl; split_ifs <;> omega
  have E₂:∑ l∈walls L C,2 * (if deg L C l = 2 then 1 else 0) ≤ ∑ l∈walls L C,deg L C l :=
    sum_le_sum fun l _ => by split_ifs <;> omega
  have E₃:∑ l∈walls L C,(if deg L C l = 2 then 1 else 0) ≤ ∑ _l∈walls L C,1 :=
    sum_le_sum fun l _ => by split_ifs <;> omega
  rw [sum_add_distrib,← card_eq_sum_ones] at E₁
  rw [← mul_sum] at E₂
  rw [← card_eq_sum_ones] at E₃
  have E₄:= sum_le_card_nsmul _ _ 2 dl
  rw [smul_eq_mul] at E₄
  by_cases tri:(walls L C).card = 3
  · have s:∑ l∈walls L C,send L C l = ∑ l∈walls L C,if deg L C l = 2 then 1 else 0 :=
      sum_congr rfl fun l _ => by simp [send,tri]
    have r:∑ l∈walls L C,send L (fl C l) l = 0:= by
      refine sum_eq_zero fun l hl => ?_
      by_contra n
      have one:send L (fl C l) l = 1:= by
        have:= recv l; split_ifs at this <;> omega
      obtain ⟨m,k,lm,lk,mk,_,_,wm,wk,e⟩:= across good hC hl one
      refine blocked (A:= {l}) (B:= (walls L C).erase l) arr hC (by simp)
        (by rw [card_erase_of_mem hl,tri]) (fun j hj => ?_) fun a ha => ?_
      · simp only [mem_singleton,mem_erase]; tauto
      · rw [mem_singleton] at ha
        subst ha
        refine ⟨hl,fun j hj => ?_⟩
        rw [e] at hj
        simp only [mem_insert,mem_singleton] at hj
        rcases hj with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (mem_erase.2 ⟨lm.symm,wm⟩)
        · exact Or.inr (mem_erase.2 ⟨lk.symm,wk⟩)
    exact Or.inl ⟨tri,by omega⟩
  right
  have four:(walls L C).card = 4:= by omega
  have lim:= no_three_receivers arr hC four
  rw [busy_sum] at eq
  refine ⟨four,by omega,?_⟩
  intro l hl
  by_contra ne
  have s:= sum_lt_sum dl ⟨l,hl,lt_of_le_of_ne (dl l hl) ne⟩
  rw [sum_const,smul_eq_mul] at s
  omega
end XMGascaArr.Face
end
section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C:Finset Vec}
end XMGascaArr.Face
end
section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C:Finset Vec}
theorem diff (C:Finset Vec) {a b:Vec} (ne:a ≠ b):fl C a ≠ fl C b:= by
  intro eq
  have t:= congrArg (a∈·) eq
  simp [mem_fl,ne] at t
end XMGascaArr.Face
end
end
section
section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
theorem cover_eq {X:Finset Point} {x:Point} {L:Fin 7 → Equation}
    (cover:∀ p∈X,(∃ i,through (L i) p) ↔ p ≠ x) :
    (univ.biUnion fun i => lineSet X (L i)) = X.erase x:= by
  ext p
  simp only [mem_biUnion,mem_univ,true_and,lineSet,mem_filter,mem_erase]
  constructor
  · rintro ⟨i,hp,hi⟩
    exact ⟨(cover p hp).mp ⟨i,hi⟩,hp⟩
  · rintro ⟨hne,hp⟩
    obtain ⟨i,hi⟩:= (cover p hp).mpr hne
    exact ⟨i,hp,hi⟩
theorem interpolation_inj {n:ℕ} {A:Finset Point} (h:IsGC n A) :
    Function.Injective (samples A n):= by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr
    (interpolation_onto h)
  rw [dim_space,Module.finrank_pi,Fintype.card_coe,h.1]
theorem vanishing_zero {n:ℕ} {A:Finset Point} (h:IsGC n A) (f:Curve)
    (hd:f.totalDegree ≤ n) (hv:∀ p∈A,valAt p f = 0):f = 0:= by
  let g:DSpace n:= ⟨f,(mem_restrictTotalDegree _ _ _).mpr hd⟩
  have z:g = 0:= by
    apply interpolation_inj h
    rw [map_zero]
    exact funext fun p => hv p.val p.property
  exact congrArg Subtype.val z
theorem small_vanishing (d:ℕ) (A:Finset Point) (h:A.card < (d+2)*(d+1)/2) :
    ∃ f:Curve,f ≠ 0∧f.totalDegree ≤ d∧∀ p∈A,valAt p f = 0:= by
  by_contra hh
  have hinj:Function.Injective (samples A d):= by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    by_contra hn
    apply hh
    refine ⟨f.val,fun e => hn (Subtype.ext e),(mem_restrictTotalDegree _ _ _).mp
      f.property,?_⟩
    exact fun p hp => congrFun hf ⟨p,hp⟩
  have m:= LinearMap.finrank_le_finrank_of_injective hinj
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
    (hd:d ≤ n) {f:Curve} (hf:f ≠ 0) (deg:f.totalDegree ≤ d) :
    (n-d+2)*(n-d+1)/2 ≤ (A.filter fun p => valAt p f ≠ 0).card:= by
  by_contra! small
  obtain ⟨g,ng,dg,zeros⟩:= small_vanishing _ _ small
  apply mul_ne_zero hf ng
  apply vanishing_zero h
  · exact (totalDegree_mul _ _).trans ((Nat.add_le_add deg dg).trans (by omega))
  intro p hp
  rw [map_mul]
  by_cases z:valAt p f = 0
  · rw [z,zero_mul]
  · rw [zeros p (mem_filter.mpr ⟨hp,z⟩),mul_zero]
theorem curve_capacity {n d:ℕ} {A:Finset Point} (h:IsGC n A)
    (hd:d ≤ n) {f:Curve} (hf:f ≠ 0) (deg:f.totalDegree ≤ d) :
    (A.filter fun p => valAt p f = 0).card + (n-d+2)*(n-d+1)/2 ≤ (n+2)*(n+1)/2:= by
  rw [← h.1,← card_filter_add_card_filter_not (s:= A) (fun p => valAt p f = 0)]
  exact Nat.add_le_add_left (off_curve h hd hf deg) _
theorem union_capacity {n:ℕ} {A:Finset Point} (h:IsGC n A)
    {ι:Type} (s:Finset ι) (L:ι → Equation)
    (good:∀ i∈s,(L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0) (e:s.card ≤ n) :
    (s.biUnion fun i => lineSet A (L i)).card +
      (n-s.card+2)*(n-s.card+1)/2 ≤ (n+2)*(n+1)/2:= by
  let f:= ∏ i∈s,form (L i)
  have nn:f ≠ 0:= prod_ne_zero_iff.mpr fun i hi => form_ne_zero (good i hi)
  have degree:f.totalDegree ≤ s.card:= by
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using sum_le_sum (s:= s) (fun i _ => form_degree (L i))
  refine le_trans (Nat.add_le_add_right (card_le_card ?_) _) (curve_capacity h e nn degree)
  intro p hp
  obtain ⟨i,hi,hpi⟩:= mem_biUnion.mp hp
  obtain ⟨ha,z⟩:= mem_filter.mp hpi
  refine mem_filter.mpr ⟨ha,?_⟩
  unfold f
  rw [map_prod]
  exact prod_eq_zero hi ((form_through _ _).mpr z)
theorem exclusive_nodes {A:Finset Point} (h:IsGC 7 A)
    {x:Point} (hx:x∈A) {L:Fin 7 → Equation}
    (good:∀ i,(L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0)
    (cov:∀ y∈A,(∃ i,through (L i) y) ↔ y ≠ x)
    (i:Fin 7) :
    2 ≤ ((lineSet A (L i)) \ ((univ.erase i).biUnion fun j => lineSet A (L j))).card:= by
  let B:= (univ.erase i).biUnion fun j => lineSet A (L j)
  have en:(univ.erase i).card = 6:= by simp
  have p:= union_capacity h (univ.erase i) L (fun j _ => good j) (by omega)
  rw [en] at p
  have b:B.card ≤ 33:= by unfold B; omega
  have ss:B ⊆ A.erase x:= by
    rw [← cover_eq cov]
    exact biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _)
  have q:(A.erase x) \ B ⊆ lineSet A (L i) \ B:= by
    intro y hy
    obtain ⟨he,no⟩:= mem_sdiff.mp hy
    obtain ⟨ne,ha⟩:= mem_erase.mp he
    obtain ⟨j,z⟩:= (cov y ha).mpr ne
    have ji:j = i:= by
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
  S.card = 7∧(∀ l∈S,IsLine A l)∧S.biUnion id = A.erase x
theorem cover_as_sets {A:Finset Point} (h:IsGC 7 A) {x:Point} (hx:x∈A)
    {L:Fin 7 → Equation} (good:∀ i,proper (L i))
    (cov:∀ p∈A,(∃ i,through (L i) p) ↔ p ≠ x) :
    IsCover A x (univ.image (fun i => lineSet A (L i))):= by
  have inj:Function.Injective (fun i => lineSet A (L i)):= by
    intro i j eq
    change lineSet A (L i) = lineSet A (L j) at eq
    by_contra diff
    have cap:= exclusive_nodes h hx good cov i
    have sub:lineSet A (L i) ⊆ ((univ.erase i).biUnion fun k => lineSet A (L k)):= by
      exact fun a ha => mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨Ne.symm diff,mem_univ j⟩,eq ▸ ha⟩
    rw [sdiff_eq_empty_iff_subset.mpr sub,card_empty] at cap
    omega
  refine ⟨by rw [card_image_of_injective _ inj]; simp,?_,?_⟩
  · intro l hl
    obtain ⟨i,_,rfl⟩:= mem_image.mp hl
    exact ⟨L i,good i,rfl⟩
  · rw [image_biUnion]
    exact cover_eq cov
theorem obtain_cover {A:Finset Point} (h:IsGC 7 A) {x:Point} (hx:x∈A) :
    ∃ S,IsCover A x S:= by
  obtain ⟨L,good,cov⟩:= h.2 x hx
  exact ⟨_,cover_as_sets (L:= L) h hx good cov⟩
end
end OMA.S_g_gasca_maeztu_7.XM
end
end
section
namespace OMA.S_g_gasca_maeztu_7.LowFive
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {S:Point → Finset (Finset Point)} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
noncomputable def gap (E:Finset (Finset Point)) (a:Finset Point):ℕ :=
  (E.filter fun t => Disjoint a t).card
theorem weight (gc:IsGC 7 A) (cap:Capped A 7)
    (sev:∀ t,IsLine A t → t.card = 7 → t∈L)
    (short:∀ l,IsLine A l → l ∉ C → l ∉ E → l.card ≤ 4)
    (xa:x∈A) (cov:IsCover A x B)
    (dis:Disjoint C E)
    (meet:∀ a∈B∩C,∀ b∈B∩C,a ≠ b → (b∩a).Nonempty) :
    let d:= (B∩C).card + (B∩E).card
    let r:= (B∩L).card
    7 ≤ 2*d+r∧∀ a∈B∩C,6 ≤ d+r+gap (B∩E) a:= by
  intro d r
  have mass (t) (ht:t∈B):t.card ≤ 4 + 2 * (if t∈C then 1 else 0) +
      2 * (if t∈E then 1 else 0) + (if t∈L then 1 else 0):= by
    have h:= cov.2.1 t ht
    have:= h.le cap
    have:= sev t h
    have:= short t h
    split_ifs <;> grind
  have agg:= sum_le_sum mass
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,
    sum_const,smul_eq_mul,mul_one,cov.1] at agg
  have n:(B.biUnion id).card = 35:= by rw [cov.2.2,card_erase_of_mem xa,gc.1]
  have total:(B.biUnion id).card ≤ ∑ t∈B,t.card:= card_biUnion_le
  constructor
  · unfold d r
    omega
  intro a ha
  let D:= (B∩E).filter fun t => Disjoint a t
  have hit (t) (tb:t∈B) (tc:t∈C ∪ E) (out:t ∉ insert a D):(t∩a).Nonempty:= by
    rcases mem_union.mp tc with c|e
    · exact meet a ha t (mem_inter.mpr ⟨tb,c⟩) (fun eq => out (mem_insert.mpr (Or.inl eq.symm)))
    rw [← not_disjoint_iff_nonempty_inter,disjoint_comm]
    exact fun h => out (mem_insert_of_mem (mem_filter.mpr ⟨mem_inter.mpr ⟨tb,e⟩,h⟩))
  have p:= Demand.overlap (mem_inter.mp ha).1 (mem_insert_self _ _) hit
  rw [inter_union_distrib_left,card_union_of_disjoint
    ((dis.mono_left inter_subset_right).mono_right inter_subset_right)] at p
  have le:(B∩insert a D).card ≤ gap (B∩E) a + 1 :=
    (card_le_card inter_subset_right).trans (card_insert_le ..)
  unfold d r
  omega
theorem pay (sub:Z ⊆ A) (bound:∀ a∈C,(users A S a∩Z).card ≤ 1) :
    (∑ x∈Z,∑ a∈S x∩C,gap E a) ≤ ∑ a∈C,gap E a:= by
  have eq (x):(∑ a∈S x∩C,gap E a) = ∑ a∈C,if a∈S x then gap E a else 0:= by
    rw [← sum_filter,filter_mem_eq_inter,inter_comm]
  rw [sum_congr rfl (fun x _ => eq x),sum_comm]
  refine sum_le_sum fun a ha => ?_
  rw [← sum_filter,sum_const,smul_eq_mul]
  have inc:Z.filter (fun x => a∈S x) ⊆ users A S a∩Z:= by
    intro x hx
    obtain ⟨xz,xt⟩:= mem_filter.mp hx
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨sub xz,xt⟩,xz⟩
  exact (Nat.mul_le_mul_right _ ((card_le_card inc).trans (bound a ha))).trans (by rw [one_mul])
theorem charge
    (big:7 ≤ 2*((B∩C).card+(B∩E).card))
    (miss:∀ a∈B∩C,6 ≤ (B∩C).card+(B∩E).card+gap (B∩E) a) :
    2*(B∩C).card+24 ≤ 6*((B∩C).card+(B∩E).card) + ∑ a∈B∩C,gap E a:= by
  have h (a) (ha:a∈B∩C):6 ≤ (B∩C).card+(B∩E).card+gap E a :=
    (miss a ha).trans (Nat.add_le_add_left (card_le_card (filter_subset_filter _ inter_subset_right)) _)
  have p:= sum_le_sum h
  rw [sum_const,sum_add_distrib,sum_const,smul_eq_mul,smul_eq_mul] at p
  by_cases u:(B∩C).card + (B∩E).card = 4
  · rw [u] at p; omega
  by_cases v:(B∩C).card + (B∩E).card = 5
  · rw [v] at p; omega
  omega
end OMA.S_g_gasca_maeztu_7.LowFive
end
section
namespace OMA.S_g_gasca_maeztu_7.LowFive
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {S:Point → Finset (Finset Point)} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
theorem normal {l:Finset Point} (gc:IsGC 7 A) (cap:Capped A 7)
    (low:∀ D:Finset (Finset Point),(∀ t∈D,IsLine A t) → D.card ≤ 4 →
      (D.biUnion id).card ≤ 25)
    (cov:∀ x∈A,IsCover A x (S x)) (hl:IsLine A l) (lo:5 ≤ l.card) (sz:l.card ≤ 6) :
    (users A S l).card ≤ 7:= by
  by_contra! many
  obtain ⟨W,lw,full,sizes,_,n⟩:= short_caps gc cov hl (by omega) (Or.inl ⟨sz,many⟩)
  have v:= full.2
  have size:l.card = 6:= by
    by_contra k
    have two:W.card = 4 ∨ W.card = 5:= by omega
    rcases two with c|c
    · have z:= low W full.1 c.le
      rw [c] at v
      unfold tri at v
      omega
    · rw [c] at n
      unfold tri at n
      omega
  rcases sizes with w | ⟨w,_⟩
  · have c:W.card = 3:= by omega
    have n:= sum_le_sum (s:= W.erase l) (g:= fun _ => 7)
      (fun a ha => (full.1 a (mem_erase.mp ha).2).le cap)
    rw [sum_const,smul_eq_mul,card_erase_of_mem lw,c] at n
    have u:(W.biUnion id).card ≤ ∑ t∈W,t.card:= card_biUnion_le
    rw [← sum_erase_add _ _ lw] at u
    rw [c] at v
    unfold tri at v
    omega
  · have c:W.card = 4:= by omega
    have n:= low W full.1 c.le
    rw [c] at v
    unfold tri at v
    omega
theorem normal_core (gc:IsGC 7 A) (cap:Capped A 7)
    (low:∀ D:Finset (Finset Point),(∀ t∈D,IsLine A t) → D.card ≤ 4 →
      (D.biUnion id).card ≤ 25)
    (cov:∀ x∈A,IsCover A x (S x))
    (fam:∀ R∈G,DenseFamily A R)
    (priv:∀ R∈G,∀ t∈R,5 ≤ (t \ (R.erase t).biUnion id).card)
    (force:∀ R∈G,∀ y∈A \ R.biUnion id,R ⊆ S y)
    (core:∀ R∈G,Z ⊆ R.biUnion id)
    (ac:a∈G.biUnion id) (size:a.card ≠ 7):(users A S a∩Z).card ≤ 1:= by
  obtain ⟨R,hr,ar⟩:= mem_biUnion.mp ac
  have line:= (fam R hr).2.1 a ar
  have c:= line.le cap
  have s:= normal gc cap low cov line ((priv R hr a ar).trans (card_le_card sdiff_subset)) (by omega)
  have six:(A \ R.biUnion id).card = 6:= by
    rw [card_sdiff_of_subset (fam R hr).sub,(fam R hr).2.2,gc.1]
  have inc:A \ R.biUnion id ⊆ users A S a :=
    fun y hy => mem_filter.mpr ⟨(mem_sdiff.mp hy).1,force R hr y hy ar⟩
  have dis:Disjoint (A \ R.biUnion id) (users A S a∩Z) :=
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 (core R hr (mem_inter.mp k).2)
  have:= card_le_card (union_subset inc (show users A S a∩Z ⊆ users A S a from inter_subset_left))
  rw [card_union_of_disjoint dis,six] at this
  omega
theorem geometry (gc:IsGC 7 A) (cap:Capped A 7)
    (low:∀ D:Finset (Finset Point),(∀ t∈D,IsLine A t) → D.card ≤ 4 →
      (D.biUnion id).card ≤ 25)
    (flat:∀ a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (fam:∀ R∈G,DenseFamily A R)
    (sep:∀ R∈G,∀ Q∈G,R ≠ Q → Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core:∀ R∈G,Z ⊆ R.biUnion id)
    (sev:∀ t,IsLine A t → t.card = 7 → t∈L)
    (one:L.card ≤ 1) (xz:x∈Z) (cov:IsCover A x B) :
    ∀ a∈B∩G.biUnion id,∀ b∈B∩G.biUnion id,a ≠ b → (b∩a).Nonempty:= by
  intro a ha b hb ab
  obtain ⟨R,hr,ar⟩:= mem_biUnion.mp (mem_inter.mp ha).2
  obtain ⟨Q,hq,bq⟩:= mem_biUnion.mp (mem_inter.mp hb).2
  by_cases same:R = Q
  · subst Q
    have d:= fam R hr
    have p:= H1Cap.reuse cap low flat d.2.1 d.1 d.2.2 (core R hr xz) cov
    have aa:= mem_inter.mpr ⟨(mem_inter.mp ha).1,ar⟩
    have bb:= mem_inter.mpr ⟨(mem_inter.mp hb).1,bq⟩
    have hi:1 < (B∩R).card:= one_lt_card.mpr ⟨a,aa,b,bb,ab⟩
    have two:= le_antisymm p.1 hi
    have eq:({a,b}:Finset (Finset Point)) = B∩R:= eq_of_subset_of_card_le
      (insert_subset aa (singleton_subset_iff.mpr bb)) (by rw [two,card_pair ab])
    have big:= p.2 two
    rw [← eq,biUnion_insert,singleton_biUnion,id_eq,id_eq] at big
    have al:= (d.2.1 a ar).le cap
    have bl:= (d.2.1 b bq).le cap
    have u:= card_union_le a b
    exact False.elim (ab (card_le_one.mp one _ (sev _ (d.2.1 a ar) (by omega))
      _ (sev _ (d.2.1 b bq) (by omega))))
  obtain ⟨dis,off⟩:= sep R hr Q hq same
  have full:= poly_full_row gc (fam R hr) (fam Q hq) dis off ar (core R hr xz) (core Q hq xz)
    cov (mem_inter.mp ha).1
  exact card_pos.mp (by rw [inter_comm,poly_row_meets (fam R hr) (fam Q hq) dis ar full.1 bq]; decide)
end OMA.S_g_gasca_maeztu_7.LowFive
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z K a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point → Finset (Finset Point)}
def LowMiss (B C:Finset (Finset Point)) (t:Finset Point):Prop :=
  t∈B∧∃ a∈B∩C,Disjoint a t
noncomputable def low_miss (B C E:Finset (Finset Point)) :=
  (E.filter (LowMiss B C)).card
theorem low_anchor (gc:IsGC 7 A) (cap:Capped A 7)
    (sz:∀ l∈E,l.card = 6) (nf:∀ l∈F,l.card = 5)
    (short:∀ l,IsLine A l → l ∉ C → l ∉ E → l ∉ F → l.card ≤ 4)
    (xa:x∈A) (cov:IsCover A x B)
    (ha:a∈B∩C) (ar:a∈R) (sub:R ⊆ C)
    (meet:∀ b∈B∩C,b ∉ R → (a∩b).Nonempty) :
    7 ≤ (B∩C).card + (B∩R).card + (B∩C.filter (fun l => l.card = 7)).card +
      (B∩E).card + low_miss B C E + (B∩F).card:= by
  let D:= E.filter (LowMiss B C)
  have hsub:B.biUnion id ⊆ a ∪ B.biUnion (fun l => l \ a):= by
    intro y hy
    obtain ⟨l,hl,yl⟩:= mem_biUnion.mp hy
    by_cases ya:y∈a
    · exact mem_union_left _ ya
    · exact mem_union_right _ (mem_biUnion.mpr ⟨l,hl,mem_sdiff.mpr ⟨yl,ya⟩⟩)
  have size:= (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  rw [cov.2.2,card_erase_of_mem xa,gc.1] at size
  have each (l) (hl:l∈B) :
      (l \ a).card + (if l = a then a.card else 0) ≤
      4 + (if l∈C then 1 else 0) + (if l∈R then 1 else 0) +
        (if l∈C.filter (fun t => t.card = 7) then 1 else 0) +
        (if l∈E then 1 else 0) + (if l∈D then 1 else 0) + (if l∈F then 1 else 0):= by
    have top:= (cov.2.1 l hl).le cap
    have v:= card_sdiff_add_card_inter l a
    by_cases c:l∈C
    · simp only [mem_filter,c,true_and,if_true]
      have weight:l.card ≤ 6 + (if l.card = 7 then 1 else 0):= by split <;> omega
      by_cases la:l = a
      · subst l
        rw [sdiff_eq_empty_iff_subset.mpr (Subset.refl a),card_empty,if_pos rfl,if_pos ar]
        omega
      rw [if_neg la]
      by_cases lr:l∈R
      · rw [if_pos lr]; omega
      rw [if_neg lr]
      have k:= card_pos.mpr (meet l (mem_inter.mpr ⟨hl,c⟩) lr)
      rw [inter_comm] at v
      omega
    have la:l ≠ a:= fun h => c (h.symm ▸ sub ar)
    rw [if_neg la]
    by_cases e:l∈E
    · rw [if_pos e]
      rw [sz l e] at v
      by_cases d:Disjoint a l
      · rw [if_pos (show l∈D from mem_filter.mpr ⟨e,hl,a,ha,d⟩)]; omega
      have k:= card_pos.mpr (not_disjoint_iff_nonempty_inter.mp d)
      rw [inter_comm] at v
      omega
    by_cases w:l∈F
    · rw [if_pos w]; rw [nf l w] at v; omega
    have:= short l (cov.2.1 l hl) c e w
    omega
  have agg:= sum_le_sum each
  simp only [sum_add_distrib,sum_ite_eq',if_pos (mem_inter.mp ha).1,← sum_filter,
    filter_mem_eq_inter,sum_const,smul_eq_mul,mul_one,cov.1] at agg
  have d:(B∩D).card ≤ low_miss B C E:= card_le_card inter_subset_right
  omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
variable {A Z K:Finset Point} {E R Q:Finset (Finset Point)}
    {G:Finset (Finset (Finset Point))} {S:Point → Finset (Finset Point)}
namespace Residual
theorem row_bound {l:Finset Point} (hl:IsLine A l)
    (lines:∀ t∈R,IsLine A t) (outside:l ∉ R) :
    (l∩R.biUnion id).card ≤ R.card:= by
  have sub:l∩R.biUnion id ⊆ R.biUnion (fun t => l∩t):= by
    intro p hp
    obtain ⟨pl,pr⟩:= mem_inter.mp hp
    obtain ⟨a,ha,pa⟩:= mem_biUnion.mp pr
    exact mem_biUnion.mpr ⟨a,ha,mem_inter.mpr ⟨pl,pa⟩⟩
  have le (a) (ha:a∈R):(l∩a).card ≤ 1 :=
    hl.overlap (lines a ha) (fun e => outside (e.symm ▸ ha))
  simpa using ((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum le)
theorem trans_count {Y:Finset Point} {k:ℕ} (sub:Y ⊆ E.biUnion id)
    (lim:∀ t∈E,(t∩Y).card ≤ k) :
    Y.card ≤ E.card * k:= by
  have hit:Y ⊆ E.biUnion (fun t => t∩Y):= by
    intro p hp
    obtain ⟨t,te,pt⟩:= mem_biUnion.mp (sub hp)
    exact mem_biUnion.mpr ⟨t,te,mem_inter.mpr ⟨pt,hp⟩⟩
  simpa [smul_eq_mul] using ((card_le_card hit).trans card_biUnion_le).trans (sum_le_sum lim)
end Residual
namespace Residual
theorem intersection_cost (gc:IsGC 7 A) {x y:Point} (xa:x∈A) (ya:y∈A)
    (xy:x ≠ y) (cx:IsCover A x R) (cy:IsCover A y Q) :
    34 ≤ ((R∩Q).biUnion id).card + (7 - (R∩Q).card) * (7 - (R∩Q).card):= by
  let T:= R∩Q
  let L:= R \ T
  let D:= Q \ T
  have nd:D.card = 7 - T.card:= by
    unfold D
    rw [card_sdiff_of_subset (show T ⊆ Q from inter_subset_right),cy.1]
  have nl:L.card = 7 - T.card:= by
    unfold L
    rw [card_sdiff_of_subset (show T ⊆ R from inter_subset_left),cx.1]
  have rem:(A.erase x).erase y ⊆ T.biUnion id ∪ (L.biUnion id∩D.biUnion id):= by
    intro p hp
    obtain ⟨py,px⟩:= mem_erase.mp hp
    by_cases h:p∈T.biUnion id
    · exact mem_union_left _ h
    have p1:p∈R.biUnion id:= by rw [cx.2.2]; exact px
    have p2:p∈Q.biUnion id:= by rw [cy.2.2]; exact mem_erase.mpr ⟨py,(mem_erase.mp px).2⟩
    obtain ⟨r,hr,pr⟩:= mem_biUnion.mp p1
    obtain ⟨q,hq,pq⟩:= mem_biUnion.mp p2
    have rn:r ∉ T:= fun rt => h (mem_biUnion.mpr ⟨r,rt,pr⟩)
    have qn:q ∉ T:= fun qt => h (mem_biUnion.mpr ⟨q,qt,pq⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨mem_biUnion.mpr ⟨r,mem_sdiff.mpr ⟨hr,rn⟩,pr⟩,
      mem_biUnion.mpr ⟨q,mem_sdiff.mpr ⟨hq,qn⟩,pq⟩⟩)
  have upper:(L.biUnion id∩D.biUnion id).card ≤ L.card * D.card:= by
    refine trans_count inter_subset_left ?_
    intro t ht
    have q:t ∉ D:= by
      intro td
      exact (mem_sdiff.mp ht).2 (mem_inter.mpr ⟨(mem_sdiff.mp ht).1,(mem_sdiff.mp td).1⟩)
    have u:= row_bound (cx.2.1 t (mem_sdiff.mp ht).1)
      (fun l hl => cy.2.1 l (mem_sdiff.mp hl).1) q
    exact (card_le_card (inter_subset_inter Subset.rfl inter_subset_right)).trans u
  have a:= (card_le_card rem).trans (card_union_le _ _)
  rw [card_erase_of_mem (mem_erase.mpr ⟨xy.symm,ya⟩),card_erase_of_mem xa,gc.1] at a
  rw [nl,nd] at upper
  exact a.trans (Nat.add_le_add_left upper _)
end Residual
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point → Finset (Finset Point)}
noncomputable def holes (E:Finset (Finset Point)) (a:Finset Point) :=
  (E.filter fun t => Disjoint a t).card
theorem holes_ub (sz:∀ l∈E,l.card = 6) (sub:F ⊆ E) (a:Finset Point) :
    (F.biUnion id \ a).card ≤ F.card * 5 + holes E a:= by
  have cover:F.biUnion id \ a ⊆ F.biUnion fun t => t \ a:= by
    intro p hp
    obtain ⟨m,pa⟩:= mem_sdiff.mp hp
    obtain ⟨t,tf,pt⟩:= mem_biUnion.mp m
    exact mem_biUnion.mpr ⟨t,tf,mem_sdiff.mpr ⟨pt,pa⟩⟩
  have bound (t) (ht:t∈F):(t \ a).card ≤ 5 + (if Disjoint a t then 1 else 0):= by
    have h:= card_sdiff_add_card_inter t a
    rw [sz t (sub ht),inter_comm] at h
    split
    · omega
    · rename_i nd
      have i:(a∩t).card ≠ 0:= fun e => nd (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp e))
      omega
  have b:= ((card_le_card cover).trans card_biUnion_le).trans (sum_le_sum bound)
  rw [sum_add_distrib,sum_const,smul_eq_mul,← card_filter] at b
  exact b.trans (Nat.add_le_add_left (card_le_card (filter_subset_filter _ sub)) _)
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z K a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point → Finset (Finset Point)}
open Residual
variable {y:Point} {D:Finset (Finset Point)}
theorem low_cover_plus (cy:IsCover A y B) (W:Finset Point)
    (dsub:D ⊆ B) (dc:Disjoint D C)
    (short:∀ a∈B \ D,a ∉ C → a.card ≤ 4 + (if a∈F then 1 else 0))
    (dk:D.card ≤ 2)
    (res:∀ a∈B \ D,a∈C → (a \ W).card + D.card ≤ 7) :
    ((B \ D).biUnion (fun l => l \ W)).card ≤
    4 * (7 - D.card) + (3 - D.card) * (B∩C).card + (B∩F).card:= by
  have row (a) (ha:a∈B \ D) :
      (a \ W).card ≤ 4 + (3 - D.card) * (if a∈C then 1 else 0) + (if a∈F then 1 else 0):= by
    by_cases ac:a∈C
    · rw [if_pos ac,mul_one]
      have:= res a ha ac
      omega
    rw [if_neg ac,mul_zero,add_zero]
    exact (card_le_card sdiff_subset).trans (short a ha ac)
  have cnt:= card_biUnion_le.trans (sum_le_sum row)
  have eq:(B \ D)∩C = B∩C:= by
    ext a
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun d => disjoint_left.mp dc d h.2⟩,h.2⟩⟩
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,eq,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,mul_one,card_sdiff_of_subset dsub,cy.1,mul_comm (7-D.card)] at cnt
  rw [← card_filter,filter_mem_eq_inter] at cnt
  exact cnt.trans (Nat.add_le_add_left (card_le_card (inter_subset_inter sdiff_subset Subset.rfl)) _)
theorem low_shared_plus (gc:IsGC 7 A) (cap:Capped A 7)
    (sz:∀ l∈E,l.card = 6) (two:E.card ≤ 2)
    (xa:x∈A) (ya:y∈A) (xy:x ≠ y)
    (cx:IsCover A x R) (cy:IsCover A y B)
    (none:Disjoint R C)
    (sizes:∀ l∈R,l ∉ E → l.card ≤ 5)
    (short:∀ l∈B,l ∉ R → l ∉ C → l.card ≤ 4 + (if l∈F then 1 else 0)) :
    2 ≤ (B∩C).card + (B∩F).card∧(2 = (B∩C).card + (B∩F).card → ∃ t∈E,LowMiss B C t):= by
  let D:= R∩B
  have DB:D ⊆ B:= inter_subset_right
  have DR:D ⊆ R:= inter_subset_left
  have dc:Disjoint D C:= none.mono_left DR
  have hshort (l) (hl:l∈B \ D) (lc:l ∉ C):l.card ≤ 4 + (if l∈F then 1 else 0) :=
    short l (mem_sdiff.mp hl).1 (fun lr => (mem_sdiff.mp hl).2
      (mem_inter.mpr ⟨lr,(mem_sdiff.mp hl).1⟩)) lc
  have row (l) (hl:l∈D):l.card ≤ 5 + (if l∈E then 1 else 0):= by
    split
    · rename_i h; rw [sz l h]
    · rename_i h; exact sizes l (DR hl) h
  have upper:(D.biUnion id).card ≤ D.card * 5 + (D∩E).card:= by
    have s:= sum_le_sum row
    rw [sum_add_distrib,sum_const,smul_eq_mul,← card_filter,filter_mem_eq_inter] at s
    exact card_biUnion_le.trans s
  have funion:= intersection_cost gc xa ya xy cx cy
  change 34 ≤ (D.biUnion id).card + (7-D.card)*(7-D.card) at funion
  have nd:D.card ≤ 6:= common_factor_count xa xy cx cy
  have ed:(D∩E).card ≤ D.card:= card_le_card inter_subset_left
  have ez:(D∩E).card ≤ 2:= (card_le_card inter_subset_right).trans two
  have small:D.card ≤ 2:= by
    generalize D.card = d at funion upper nd ⊢
    interval_cases d <;> omega
  have charge (W:Finset Point) (sub:D.biUnion id ⊆ W)
      (bound:∀ a∈B \ D,a∈C → (a \ W).card + D.card ≤ 7) :
      35 ≤ W.card + (4 * (7 - D.card) + (3-D.card)*(B∩C).card + (B∩F).card):= by
    have incl:B.biUnion id ⊆ W ∪ (B \ D).biUnion (fun l => l \ W):= by
      intro p hp
      obtain ⟨l,lb,pl⟩:= mem_biUnion.mp hp
      by_cases h:p∈W
      · exact mem_union_left _ h
      exact mem_union_right _ (mem_biUnion.mpr ⟨l,mem_sdiff.mpr
        ⟨lb,fun ld => h (sub (mem_biUnion.mpr ⟨l,ld,pl⟩))⟩,mem_sdiff.mpr ⟨pl,h⟩⟩)
    have co:= (card_le_card incl).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (low_cover_plus cy W DB dc hshort small bound) _))
    rw [cy.2.2,card_erase_of_mem ya,gc.1] at co
    exact co
  have core (a) (ha:a∈B \ D) (_:a∈C) :
      (a \ insert x (D.biUnion id)).card + D.card ≤ 7:= by
    have ab:= (mem_sdiff.mp ha).1
    have lim:= row_bound (cy.2.1 a ab) (R:= R \ D)
      (fun l hl => cx.2.1 l (mem_sdiff.mp hl).1)
      (fun m => (mem_sdiff.mp ha).2 (mem_inter.mpr ⟨(mem_sdiff.mp m).1,ab⟩))
    rw [card_sdiff_of_subset DR,cx.1] at lim
    have inc:a \ insert x (D.biUnion id) ⊆ a∩(R \ D).biUnion id:= by
      intro p hp
      obtain ⟨pa,n⟩:= mem_sdiff.mp hp
      have pr:p∈R.biUnion id:= by
        rw [cx.2.2]
        exact mem_erase.mpr ⟨fun eq => n (mem_insert.mpr (Or.inl eq)),(cy.2.1 a ab).sub pa⟩
      obtain ⟨l,lr,pl⟩:= mem_biUnion.mp pr
      exact mem_inter.mpr ⟨pa,mem_biUnion.mpr ⟨l,mem_sdiff.mpr
        ⟨lr,fun ld => n (mem_insert_of_mem (mem_biUnion.mpr ⟨l,ld,pl⟩))⟩,pl⟩⟩
    have:= card_le_card inc
    omega
  have main:= charge _ (subset_insert _ _) core
  have ii:= card_insert_le x (D.biUnion id)
  have consequence:2 ≤ (B∩C).card + (B∩F).card ∧
      (2 = (B∩C).card + (B∩F).card → (D∩E).card = D.card∧(D.biUnion id).card = D.card*6):= by
    generalize D.card = d at main small ed upper ⊢
    interval_cases d <;> simp only [Nat.reduceSub] at main <;> omega
  refine ⟨consequence.1,?_⟩
  intro pair
  obtain ⟨de,du⟩:= consequence.2 pair
  have sub:D ⊆ E:= inter_eq_left.mp
    (eq_of_subset_of_card_le inter_subset_left de.ge)
  by_contra! no
  have final (a) (ha:a∈B \ D) (ac:a∈C) :
      (a \ D.biUnion id).card + D.card ≤ 7:= by
    have zero:holes D a = 0:= by
      apply card_eq_zero.mpr
      refine eq_empty_of_forall_notMem ?_
      intro t ht
      obtain ⟨td,dis⟩:= mem_filter.mp ht
      exact no t (sub td) ⟨DB td,a,mem_inter.mpr ⟨(mem_sdiff.mp ha).1,ac⟩,dis⟩
    have ub:= holes_ub (E:= D) (fun t ht => sz t (sub ht)) (Subset.refl D) a
    have r:= card_sdiff_add_card_inter (D.biUnion id) a
    rw [inter_comm] at r
    have:= card_sdiff_add_card_inter a (D.biUnion id)
    have:= (cy.2.1 a (mem_sdiff.mp ha).1).le cap
    omega
  have done:= charge _ (Subset.refl _) final
  generalize D.card = d at done small du
  interval_cases d <;> simp only [Nat.reduceSub] at done <;> omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z K a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point → Finset (Finset Point)}
theorem low_no_zero_plus (gc:IsGC 7 A) (cap:Capped A 7)
    (g:G.card = 4) (fam:∀ R∈G,DenseFamily A R)
    (sep:∀ R∈G,∀ Q∈G,R ≠ Q → Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core:∀ R∈G,Z ⊆ R.biUnion id)
    (el:∀ l∈E,IsLine A l) (sz:∀ l∈E,l.card = 6)
    (out:∀ l∈E,l ∉ G.biUnion id)
    (use:∀ t∈E,¬few_free (G.biUnion id) t → (Z.filter fun x => t∈S x).card ≤ 4)
    (unique:∀ l∈G.biUnion id,l.card ≠ 7 → (Z.filter fun x => l∈S x).card ≤ 1)
    (short:∀ l,IsLine A l → l ∉ G.biUnion id → l ∉ E → l ∉ F → l.card ≤ 4)
    (nf:∀ l∈F,l.card = 5) (sub:Z ⊆ A) (zs:Z.card = 12)
    (cov:∀ y∈A,IsCover A y (S y)) (cost:(∑ y∈Z,(S y∩G.biUnion id).card) ≤ 22)
    (two:E.card ≤ 2) (small:2*E.card + F.card ≤ 8)
    (usef:∀ t∈F,(users A S t∩Z).card ≤ 4) (xz:x∈Z) :
    (S x∩G.biUnion id).Nonempty:= by
  let C:= G.biUnion id
  by_contra none
  have n:(S x∩C).card = 0:= card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp none)
  have plain:= few_plain gc cap sz nf short (sub xz) (cov x (sub xz))
    (fun ⟨l,hl,_⟩ => none ⟨l,hl⟩)
  have ne:(S x∩E).card ≤ E.card:= card_le_card inter_subset_right
  have nt:(S x∩F).card ≤ F.card:= card_le_card inter_subset_right
  change 7 ≤ 2 * (S x∩C).card + _ + _ at plain
  have es:E ⊆ S x:= inter_eq_right.mp
    (eq_of_subset_of_card_le inter_subset_right (by omega))
  let O:= F \ S x
  have fo:O.card ≤ 1:= by
    have:= card_sdiff_add_card_inter F (S x)
    rw [inter_comm] at this
    unfold O
    omega
  have dis:Disjoint (S x) C:= disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp n)
  have sizes (l) (hl:l∈S x) (le:l ∉ E):l.card ≤ 5:= by
    by_cases lf:l∈F
    · exact (nf l lf).le
    exact (short l ((cov x (sub xz)).2.1 l hl) (disjoint_left.mp dis hl) le lf).trans (by decide)
  let U:= fun t => (Z.erase x).filter fun y => t∈S y
  let V:= fun t => (Z.erase x).filter fun y => LowMiss (S y) C t
  have k (t) (te:t∈E):(V t).card ≤ 3:= by
    by_cases free:few_free C t
    · let N:= C.filter fun l => Disjoint t l
      have bound:= union_miss g fam sep core (el t te) (sz t te) (out t te)
      change N.card + (t∩Z).card ≤ 2 at bound
      have inc:V t ⊆ N.biUnion U:= by
        intro y hy
        obtain ⟨yz,_,l,hl,d⟩:= mem_filter.mp hy
        exact mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨(mem_inter.mp hl).2,d.symm⟩,
          mem_filter.mpr ⟨yz,(mem_inter.mp hl).1⟩⟩
      have each (l) (hl:l∈N):(U l).card ≤ 1 :=
        (card_le_card (filter_subset_filter _ (erase_subset x Z))).trans
          (unique l (mem_filter.mp hl).1 (fun a => free ⟨l,(mem_filter.mp hl).1,a,(mem_filter.mp hl).2.symm⟩))
      have h:= (card_le_card inc).trans (card_biUnion_le.trans (sum_le_sum each))
      rw [sum_const,smul_eq_mul,mul_one] at h
      omega
    have inc:V t ⊂ Z.filter fun y => t∈S y:= by
      constructor
      · intro y hy
        obtain ⟨yz,u,_⟩:= mem_filter.mp hy
        exact mem_filter.mpr ⟨(mem_erase.mp yz).2,u⟩
      · exact fun h => notMem_erase x Z (mem_filter.mp (h (mem_filter.mpr ⟨xz,es te⟩))).1
    have:= card_lt_card inc
    have:= use t te free
    omega
  have agg (y) (hy:y∈Z.erase x) :
      3 ≤ (S y∩C).card + (S y∩O).card + (if y∈E.biUnion V then 1 else 0):= by
    obtain ⟨yx,yz⟩:= mem_erase.mp hy
    have sh (l) (hl:l∈S y) (no:l ∉ S x) (lc:l ∉ C) :
        l.card ≤ 4 + (if l∈O then 1 else 0):= by
      by_cases lf:l∈F
      · rw [if_pos (show l∈O from mem_sdiff.mpr ⟨lf,no⟩),nf l lf]
      exact (short l ((cov y (sub yz)).2.1 l hl) lc (fun a => no (es a)) lf).trans (by omega)
    obtain ⟨lo,high⟩:= low_shared_plus (F:= O) gc cap sz two (sub xz) (sub yz) yx.symm (cov x (sub xz))
      (cov y (sub yz)) dis sizes sh
    by_cases eq:2 = (S y∩C).card + (S y∩O).card
    · obtain ⟨t,te,h⟩:= high eq
      rw [if_pos (show y∈E.biUnion V from mem_biUnion.mpr ⟨t,te,mem_filter.mpr ⟨hy,h⟩⟩)]
      omega
    omega
  have price:= sum_le_sum agg
  rw [sum_const,smul_eq_mul,card_erase_of_mem xz,zs,sum_add_distrib,sum_add_distrib,
    ← card_filter,filter_mem_eq_inter] at price
  have charged:= (card_le_card (show Z.erase x∩E.biUnion V ⊆ E.biUnion V from inter_subset_right)).trans
    (card_biUnion_le.trans (sum_le_sum k))
  rw [sum_const,smul_eq_mul] at charged
  have total:(∑ y∈Z.erase x,(S y∩C).card) ≤ 22 :=
    (sum_le_sum_of_subset (erase_subset x Z)).trans cost
  have extra:(∑ y∈Z.erase x,(S y∩O).card) ≤ 4 * O.card:= by
    refine Demand.count ?_ ((erase_subset x Z).trans sub)
    intro t ht
    exact (card_le_card (inter_subset_inter Subset.rfl (erase_subset x Z))).trans
      (usef t (mem_sdiff.mp ht).1)
  omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7.H3Cap
open Finset H1Cap
open scoped Classical
variable {A Z:Row} {G:Finset Family} {T:Family} {S:Point → Family}
    {l t u:Row} {R Q:Family}
namespace Frame
variable (d:Frame A Z G T S)
include d
omit d in
def expensive15 (A Z:Row) (G:Finset Family) (T:Family) (S:Point → Family) (R:Family):Prop :=
  ∃ l∈T,l∈R∧0 < cost A Z S l∧quiet A G S l ∧
    ∃ u∈T,u∈R∧4 ≤ cost A Z S u
omit d in
def fork15 (A Z:Row) (G:Finset Family) (T:Family) (S:Point → Family) (R:Family):Prop :=
  ∃ l∈T,l∈R∧0 < cost A Z S l∧quiet A G S l ∧
    ∃ u∈T,u∈R∧l ≠ u∧∃ y∈Z,y∈l∧y∈u
theorem secondary15 (lt':l∈T) (no:quiet A G S l)
    (rg:R∈G) (lr:l∈R) (tt:t∈T) (out:t ∉ R)
    (ge:4 ≤ cost A Z S t) (away:∀ x∈Z,x∈l → x ∉ t) :
    ∃ y∈Z,y∈l∧y∈users A S t:= by
  obtain ⟨tl,ts,own⟩:= d.seven t tt
  obtain ⟨D,dg,td⟩:= mem_biUnion.mp own
  obtain ⟨p,hp⟩:= d.heavy_meets tt ge lt'
  obtain ⟨pt,pl⟩:= mem_inter.mp hp
  have pa:= tl.sub pt
  have pz:p ∉ Z:= fun h => away p h pl pt
  obtain ⟨Q,qg,pm⟩:∃ Q∈G,p∈A \ Q.biUnion id:= by
    by_contra! none
    exact pz (d.complete p pa fun Q qg => by
      by_contra no
      exact none Q qg (mem_sdiff.mpr ⟨pa,no⟩))
  have lq:l ∉ Q:= fun h => (mem_sdiff.mp pm).2 (mem_biUnion.mpr ⟨l,h,pl⟩)
  have tq:t ∉ Q:= fun h => (mem_sdiff.mp pm).2 (mem_biUnion.mpr ⟨t,h,pt⟩)
  obtain ⟨q,hq⟩:= d.quiet_at lt' no tt (fun e => out (e ▸ lr)) pl pt qg pm
  obtain ⟨qu,qm⟩:= mem_inter.mp hq
  have qz:q ∉ Z:= fun h => (mem_sdiff.mp qm).2 (d.core Q qg h)
  have covered (E) (eg:E∈G) (neq:E ≠ Q):q∈E.biUnion id:= by
    by_contra miss
    exact disjoint_left.mp (d.apart E eg Q qg neq).2
      (mem_sdiff.mpr ⟨(mem_sdiff.mp qm).1,miss⟩) qm
  have qc:= covered D dg (fun e => tq (e ▸ td))
  have qr:= covered R rg (fun e => lq (e ▸ lr))
  obtain ⟨r,rd,rs,eq⟩:= d.private_row tt ge dg td qu qc qz
  have re:r ∉ R:= fun h => disjoint_left.mp
    (d.apart D dg R rg (fun e => out (e ▸ td))).1 rd h
  have inc:r ⊆ insert q Z:= by rw [eq]; exact insert_subset_insert q inter_subset_right
  have pair:= d.thin_trace lt' qg lq (by
    rw [not_nonempty_iff_eq_empty.mp (no Q qg lq)]
    decide)
  have pair':= d.thin_trace tt qg tq (d.far_user tt ge qg tq)
  obtain ⟨y,hy⟩:= d.covered_meets rg lr ((d.fam D dg).2.1 _ rd) rs re
    (inc.trans (insert_subset qr (d.core R rg)))
  rw [eq] at hy
  obtain ⟨yl,yr⟩:= mem_inter.mp hy
  have ql:= quiet_avoid d.gc (d.fam Q qg) rfl d.cov (d.force Q qg) (d.short Q qg)
    (d.seven l lt').1 pair pair' (no Q qg lq) pm pl pt qm qu
  have yu:= mem_inter.mp ((mem_insert.mp yr).resolve_left (fun e => ql (e ▸ yl)))
  exact ⟨y,yu.2,yl,yu.1⟩
theorem activeQuiet15 (lt':l∈T) (lr:l∈R) (rg:R∈G)
    (pos:0 < cost A Z S l) (no:quiet A G S l) (tt:t∈T)
    (out:t ∉ R) (nt:quiet A G S t) :
    ∃ y∈Z,y∈l∧y∈t:= by
  obtain ⟨Q,qg,tq⟩:= mem_biUnion.mp (d.seven t tt).2.2
  obtain ⟨x,hx⟩:= card_pos.mp pos
  obtain ⟨xu,xz⟩:= mem_inter.mp hx
  have rq:R ≠ Q:= fun e => out (e.symm ▸ tq)
  obtain ⟨ds,dj⟩:= d.apart R rg Q qg rq
  have full:= poly_full_row d.gc (d.fam R rg) (d.fam Q qg) ds dj lr
    (d.core R rg xz) (d.core Q qg xz) (d.cov x (mem_filter.mp xu).1) (mem_filter.mp xu).2
  obtain ⟨y,hy⟩:= card_pos.mp (show 0 < (l∩t).card by
    rw [poly_row_meets (d.fam R rg) (d.fam Q qg) ds lr full.1 tq];decide)
  obtain ⟨yl,yt⟩:= mem_inter.mp hy
  exact ⟨y,d.quiet_hit lt' no tt nt (fun e => out (e ▸ lr)) yl yt,yl,yt⟩
theorem block15 (rg:R∈G) (high:expensive15 A Z G T S R)
    (tt:t∈T) (out:t ∉ R) (nt:quiet A G S t):False:= by
  obtain ⟨l,lt',lr,pos,no,u,ut,ur,ge⟩:= high
  obtain ⟨y,yz,yl,yt⟩:= d.activeQuiet15 lt' lr rg pos no tt out nt
  obtain ⟨tl,ts,own⟩:= d.seven t tt
  by_cases lu:l = u
  · subst u
    have hi:= d.high lt' ge
    have full:5 ≤ cost A Z S l:= by
      have dom:users A S l ⊆ (A \ R.biUnion id) ∪ (users A S l∩Z):= by
        intro x hx
        by_cases c:x∈Z
        · exact mem_union_right _ (mem_inter.mpr ⟨hx,c⟩)
        refine mem_union_left _ (mem_sdiff.mpr ⟨(mem_filter.mp hx).1,fun m => c ?_⟩)
        refine d.complete x (mem_filter.mp hx).1 ?_
        intro Q qg
        by_cases e:R = Q
        · exact e ▸ m
        by_contra off
        exact no Q qg (fun lq => disjoint_left.mp (d.apart R rg Q qg e).1 lr lq)
          ⟨x,mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨(mem_filter.mp hx).1,off⟩⟩⟩
      have w:= card_le_card dom
      rw [(d.union_users rg lr).2] at w
      have:= pencil_many d.gc d.cap d.cov d.four d.three (d.seven l lt').1 (d.seven l lt').2.1 hi
      omega
    exact d.five_no_ray lt' full rg lr tt out yz yl yt
  obtain ⟨Q,qg,tq⟩:= mem_biUnion.mp own
  have uq:u ∉ Q:= fun h =>
    disjoint_left.mp (d.apart R rg Q qg (fun e => out (e.symm ▸ tq))).1 ur h
  have away (x) (xz:x∈Z) (xt:x∈t) (xu:x∈u):False:= by
    have xy:= card_le_one.mp (d.thin tt) x (mem_inter.mpr ⟨xt,xz⟩) y (mem_inter.mpr ⟨yt,yz⟩)
    subst x
    exact lu (outside_simple d.g d.families d.apart d.core yz tl ts yt own rg out l lr yl u ur xu)
  obtain ⟨x,xz,xt,xu⟩:= d.secondary15 tt nt qg tq ut uq ge away
  have xy:= card_le_one.mp (d.thin tt) x (mem_inter.mpr ⟨xt,xz⟩) y (mem_inter.mpr ⟨yt,yz⟩)
  subst x
  obtain ⟨lines,count,_⟩:= d.families R rg
  obtain ⟨b,_,small,eq,_⟩:= pencil_exception d.gc d.cap d.cov d.four d.three
    lines count (d.miss R rg) (d.force R rg) (d.budget R rg) ur (d.seven u ut).2.1 (d.high ut ge)
  have lb:l ≠ b:= by rintro rfl; have:= (d.seven l lt').2.1; omega
  rw [eq] at xu
  exact (mem_sdiff.mp xu).2 (mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨lb,lr⟩,yl⟩)
end Frame
end OMA.S_g_gasca_maeztu_7.H3Cap
end
section
namespace OMA.S_g_gasca_maeztu_7.H3Cap.Frame
open Finset H1Cap
open scoped Classical
variable {A Z:Row} {G:Finset Family} {T:Family} {S:Point → Family}
    {l t u:Row} {R Q:Family}
variable (d:Frame A Z G T S)
include d
theorem forkblock15 (rg:R∈G) (high:fork15 A Z G T S R)
    (tt:t∈T) (out:t ∉ R) :
    cost A Z S t ≤ 3∧¬ quiet A G S t:= by
  obtain ⟨l,lt',lr,pos,no,u,_,ur,lu,y,yz,yl,yu⟩:= high
  refine ⟨d.blocked lt' no rg lr ur lu yz yl yu tt out,fun nt => ?_⟩
  obtain ⟨x,xz,xl,xt⟩:= d.activeQuiet15 lt' lr rg pos no tt out nt
  have xy:= card_le_one.mp (d.thin lt') x (mem_inter.mpr ⟨xl,xz⟩) y (mem_inter.mpr ⟨yl,yz⟩)
  subst x
  obtain ⟨tl,ts,own⟩:= d.seven t tt
  exact lu (outside_simple d.g d.families d.apart d.core yz tl ts xt own rg out l lr yl u ur yu)
theorem forkheavy15 (zs:Z.card = 12) (rg:R∈G)
    (lt':l∈T) (lr:l∈R) (ut:u∈T) (ur:u∈R) (lu:l ≠ u)
    (hit:∃ y∈Z,y∈l∧y∈u)
    (large:4 ≤ cost A Z S l):fork15 A Z G T S R:= by
  obtain ⟨y,yz,yl,yu⟩:= hit
  refine ⟨l,lt',lr,by omega,?_,u,ut,ur,lu,y,yz,yl,yu⟩
  intro Q qg lq
  rintro ⟨q,hq⟩
  obtain ⟨qu,qm⟩:= mem_inter.mp hq
  have qc:q∈R.biUnion id:= by
    by_contra no
    exact disjoint_left.mp (d.apart R rg Q qg (fun e => lq (e ▸ lr))).2
      (mem_sdiff.mpr ⟨(mem_sdiff.mp qm).1,no⟩) qm
  have qz:q ∉ Z:= fun h => (mem_sdiff.mp qm).2 (d.core Q qg h)
  obtain ⟨r,rd,rs,eq⟩:= d.private_row lt' large rg lr qu qc qz
  obtain ⟨lines,count,_⟩:= d.families R rg
  obtain ⟨ll,ls,_⟩:= d.seven l lt'
  obtain ⟨ul,us,_⟩:= d.seven u ut
  have rl:r ≠ l:= by rintro rfl; omega
  have ru:r ≠ u:= by rintro rfl; omega
  let B:= ((R.erase l).erase u).erase r
  have uid:= mem_erase.mpr ⟨lu.symm,ur⟩
  have rid:= mem_erase.mpr ⟨ru,mem_erase.mpr ⟨rl,rd⟩⟩
  have bs:B.card = 2:= by unfold B;rw [card_erase_of_mem rid,card_erase_of_mem uid,card_erase_of_mem lr,count]
  have plus:= FourGrid.charges (singleton_subset_iff.mpr lr) (by
    intro a ha
    obtain rfl:= mem_singleton.mp ha
    exact ⟨u,ur,by simp [lu.symm],not_disjoint_iff.mpr ⟨y,yl,yu⟩⟩)
  rw [card_singleton,(d.fam R rg).2.2,← add_sum_erase _ _ lr,← add_sum_erase _ _ uid,
    ← add_sum_erase _ _ rid] at plus
  have lo:12 ≤ ∑ t∈B,t.card:= by unfold B; omega
  have bound (b) (hb:b∈B):(b∩Z).card + 2*b.card ≤ 15:= by
    have bd:= (mem_erase.mp (mem_erase.mp (mem_erase.mp hb).2).2).2
    have bl:= d.lim b (lines b bd)
    rw [count_other d.g d.apart (mem_biUnion.mpr ⟨R,rg,bd⟩)] at bl
    omega
  have ub:= sum_le_sum bound
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,bs] at ub
  have lone (a) (ha:a∈T) (ya:y∈a) (x) (xa:x∈a) (xz:x∈Z):x = y :=
    card_le_one.mp (d.thin ha) x (mem_inter.mpr ⟨xa,xz⟩) y (mem_inter.mpr ⟨ya,yz⟩)
  have inc:Z ⊆ insert y ((r∩Z) ∪ B.biUnion fun b => b∩Z):= by
    intro x xz
    obtain ⟨t,ht,xt⟩:= mem_biUnion.mp (d.core R rg xz)
    by_cases tl:t = l
    · exact mem_insert.mpr (Or.inl (lone l lt' yl x (tl ▸ xt) xz))
    by_cases tu:t = u
    · exact mem_insert.mpr (Or.inl (lone u ut yu x (tu ▸ xt) xz))
    apply mem_insert_of_mem
    by_cases tr:t = r
    · exact mem_union_left _ (mem_inter.mpr ⟨tr ▸ xt,xz⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨tr,mem_erase.mpr ⟨tu,mem_erase.mpr ⟨tl,ht⟩⟩⟩,
      mem_inter.mpr ⟨xt,xz⟩⟩)
  have cnt:= (card_le_card inc).trans (card_insert_le ..)
  have val:= (card_union_le (r∩Z) (B.biUnion fun b => b∩Z)).trans
    (Nat.add_le_add_left (card_biUnion_le (s:= B) (t:= fun b => b∩Z)) _)
  have rr:(r∩Z).card ≤ 4:= by
    have ne:q ∉ r∩Z:= fun h => qz (mem_inter.mp h).2
    have hi:insert q (r∩Z) ⊆ r:= insert_subset (by rw [eq]; simp) inter_subset_left
    have cc:= card_le_card hi
    rw [card_insert_of_notMem ne] at cc
    omega
  omega
end OMA.S_g_gasca_maeztu_7.H3Cap.Frame
end
section
namespace OMA.S_g_gasca_maeztu_7.H3Cap.Frame
open Finset H1Cap
open scoped Classical
variable {A Z:Row} {G:Finset Family} {T:Family} {S:Point → Family}
    {l t u:Row} {R Q:Family}
variable (d:Frame A Z G T S)
include d
theorem forkNine15 (rg:R∈G)
    (lt':l∈T) (lr:l∈R) (ut:u∈T) (ur:u∈R) (lu:l ≠ u)
    (hit:∃ y∈Z,y∈l∧y∈u)
    (nine:(users A S l).card ≤ 9):cost A Z S l ≤ 2:= by
  by_contra! ge
  have low:= d.major rg lr
  obtain ⟨y,yz,yl,yu⟩:= hit
  let U:= users A S l
  let D:= A \ (l ∪ U)
  let F:= R.erase l
  obtain ⟨lines,count,_⟩:= d.families R rg
  have priv:= d.priv R rg
  have miss:= d.miss R rg
  have mu:A \ R.biUnion id ⊆ U:= (union_subset_iff.mp (d.union_users rg lr).1).1
  have eq:= eq_of_subset_of_card_le (d.union_users rg lr).1 (by rw [(d.union_users rg lr).2];omega)
  obtain ⟨_,dep,_,size⟩:= line_rest d.gc d.cov (l:= l) (card_pos.mp (by omega))
  change l.card + U.card + D.card = 36 at size
  have ls:= (d.seven l lt').2.1
  have us:= (d.seven u ut).2.1
  have high:U.card ≤ 9:= nine
  have dd:D.card = 20:= by unfold U at size;omega
  have f:F.card = 4:= by unfold F; rw [card_erase_of_mem lr,count]
  have dr:D ⊆ F.biUnion id:= by
    intro p hp
    obtain ⟨pa,pn⟩:= mem_sdiff.mp hp
    have pr:p∈R.biUnion id:= by
      by_contra no
      exact pn (mem_union_right _ (mu (mem_sdiff.mpr ⟨pa,no⟩)))
    obtain ⟨t,ht,pt⟩:= mem_biUnion.mp pr
    exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨fun e => pn (mem_union_left _ (e ▸ pt)),ht⟩,pt⟩
  have big (t) (ht:t∈F):5 ≤ (D \ (F.erase t).biUnion id).card:= by
    obtain ⟨tw,tr⟩:= mem_erase.mp ht
    have pnon:(D \ (F.erase t).biUnion id).Nonempty:= by
      by_contra no
      have psub:t \ (R.erase t).biUnion id ⊆ U \ (A \ R.biUnion id):= by
        intro p hp
        obtain ⟨pt,other⟩:= mem_sdiff.mp hp
        refine mem_sdiff.mpr ⟨?_,fun q => (mem_sdiff.mp q).2 (mem_biUnion.mpr ⟨t,tr,pt⟩)⟩
        by_contra pu
        apply no
        refine ⟨p,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(lines _ tr).sub pt,?_⟩,?_⟩⟩
        · intro q
          exact other (mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨tw.symm,lr⟩,(mem_union.mp q).resolve_right pu⟩)
        · intro q
          obtain ⟨v,hv,pv⟩:= mem_biUnion.mp q
          obtain ⟨ne,vf⟩:= mem_erase.mp hv
          exact other (mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨ne,(mem_erase.mp vf).2⟩,pv⟩)
      have v:= (priv _ tr).trans (card_le_card psub)
      rw [card_sdiff_of_subset mu,miss] at v
      omega
    have sz:(F.erase t).card = 3:= by rw [card_erase_of_mem ht,f]
    have v:= private_count (A:= A) (D:= D) sdiff_subset dep (G:= F.erase t)
      (fun v hv => lines _ (mem_erase.mp (mem_erase.mp hv).2).2) (by omega) pnon
    omega
  have v:= (private_sum dr big).2 (by omega) u (mem_erase.mpr ⟨lu.symm,ur⟩)
  have sub:u \ l ⊆ u∩D:= by
    intro x hx
    obtain ⟨xu,xl⟩:= mem_sdiff.mp hx
    refine mem_inter.mpr ⟨xu,mem_sdiff.mpr ⟨(lines u ur).sub xu,fun h => ?_⟩⟩
    have xU:x∈users A S l:= (mem_union.mp h).resolve_left xl
    rw [← eq] at xU
    have xz:= (mem_inter.mp ((mem_union.mp xU).resolve_left (fun off =>
      (mem_sdiff.mp off).2 (mem_biUnion.mpr ⟨u,ur,xu⟩)))).2
    have xy:= card_le_one.mp (d.thin ut) x (mem_inter.mpr ⟨xu,xz⟩) y (mem_inter.mpr ⟨yu,yz⟩)
    exact xl (xy.symm ▸ yl)
  have:= card_le_card sub
  have:= card_sdiff_add_card_inter u l
  have:= (lines u ur).overlap (lines l lr) lu.symm
  omega
end OMA.S_g_gasca_maeztu_7.H3Cap.Frame
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset FourGrid H3Cap H3Cap.Frame
open scoped Classical
variable {X Z:Finset Point} {S:Point → Finset (Finset Point)} {D:Finset (Finset Point)}
set_option maxHeartbeats 3500000 in
theorem row15 {G:Finset Family} {L:Family}
    (d:Frame X Z G L S) (dg:D∈G) (topL:∀ l∈D,l.card = 7 → l∈L) (gc:IsGC 7 X) (cap:Capped X 7)
    (flat:∀ a b c,IsLine X a → IsLine X b → IsLine X c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (low:∀ W:Finset (Finset Point),(∀ t∈W,IsLine X t) → W.card ≤ 4 →
      (W.biUnion id).card ≤ 25)
    (cov:∀ x∈X,IsCover X x (S x)) (zx:Z ⊆ X) (zd:Z ⊆ D.biUnion id)
    (lines:∀ l∈D,IsLine X l) (size:D.card = 5) (full:(D.biUnion id).card = 30)
    (priv:∀ t∈D,5 ≤ (t \ (D.erase t).biUnion id).card)
    (force:∀ y∈X \ D.biUnion id,D ⊆ S y)
    (small:∀ l∈D,l.card = 7 → (l∩Z).card ≤ 1)
    (sixZ:∀ l∈D,l.card = 6 → (l∩Z).card ≤ 3)
    (active:∀ l∈D,l.card = 6 → ∀ x∈Z,l∈S x → (l∩Z).card = 3)
    (zs:Z.card = 12) (B:Prop) [Decidable B]
    (external:B → (D.filter fun l => l.card = 7).card = 0 →
      ∃ c:Finset Point,(∀ a∈D,(c∩a).card ≤ 1)∧(c∩Z).card = 5)
    (per:(∑ l∈D,l.card) ≤ 31) :
    let k:= (D.filter fun l => l.card = 7).card
    let f:= fun l:Finset Point => (Z.filter fun x => l∈S x).card
    let t:= ∑ l∈D,f l
    let w:= t + (Z.filter fun x => (S x∩D).card = 2).card
    let n:= (∑ l∈D,l.card) - 30
    k ≤ 2 →
    w ≤ 7 + (if FullRow Z D then 1 else 0) ∧
    (¬fork15 X Z G L S D → w ≤ 4+k+(if expensive15 X Z G L S D then 1 else 0)) ∧
    ((∀ l∈D,l.card = 7 → H3Cap.cost X Z S l ≤ 3∧¬ quiet X G S l) →
       w + (if B∧k = 0 then 1 else 0) ≤ 4+n+(if k = 2 then 1 else 0)):= by
  intro k f t w n k2
  unfold w n
  have eqf (l):H3Cap.cost X Z S l = f l:= by
    unfold H3Cap.cost f
    congr 1
    ext x
    simp only [users,mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨zx h.1,h.2⟩,h.1⟩⟩
  have exp5 (l) (ld:l∈D) (seven:l.card = 7) (big:5 ≤ f l) :
      expensive15 X Z G L S D:= by
    rw [←eqf] at big
    exact ⟨l,topL l ld seven,ld,by omega,d.five_quiet (topL l ld seven) big,
      l,topL l ld seven,ld,by omega⟩
  let e:= (∑ l∈D,l.card) - 30
  have ds:D.biUnion id ⊆ X:= by
    intro p hp
    obtain ⟨l,hl,pl⟩:= mem_biUnion.mp hp
    exact (lines l hl).sub pl
  have miss:(X \ D.biUnion id).card = 6:= by
    rw [card_sdiff_of_subset ds,gc.1,full]
  have thinAll (x) (hx:x∈D.biUnion id):= by
    obtain ⟨s,sl,sc⟩:= cov x (ds hx)
    exact OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1.restriction size full hx
      s sc (fun l hl => (lines l hl).le cap)
      (fun W wd => low W (fun l hl => lines l (wd hl)))
      (fun a ha b hb c hc => flat a b c (lines a ha) (lines b hb) (lines c hc))
      (fun l hl u hu => (lines l hl).overlap (sl u hu)) ds
  have thin (x) (hx:x∈Z):= thinAll x (zd hx)
  have small' (l) (hl:l∈D) (n:l.card = 7):(Z∩l).card ≤ 1:= by
    rw [inter_comm]
    exact small l hl n
  have sc (x) (hx:x∈Z):= And.intro (cov x (zx hx)).1 (cov x (zx hx)).2.2
  have meet (x) (hx:x∈Z) (l) (hl:l∈D) (u) (hu:u∈S x) :=
    (lines l hl).overlap ((cov x (zx hx)).2.1 u hu)
  have sb (l) (hl:l∈D):= (lines l hl).sub
  have qsmall:(if FullRow Z D then 1 else 0) ≤ 1:= by split_ifs <;> omega
  have ne:e ≤ 1:= by unfold e; omega
  have total:(∑ l∈D,l.card) ≤ (D.biUnion id).card + e:= by
    rw [full]; unfold e; omega
  let U:= D.filter fun a => a.card = 6∧∃ x∈Z,a∈S x
  let K:= D.filter fun b => b.card = 7
  have cost:(1 ≤ k → U.card ≤ 1 + e)∧(2 ≤ k → U.card ≤ e) ∧
      (3 ≤ k → U.card = 0) :=
    FourGrid.used_sixes sb (fun l hl => (lines l hl).le cap) small' sc meet thin e ne total
  have min (l) (hl:l∈D):5 ≤ l.card:= (priv l hl).trans (card_le_card sdiff_subset)
  have fs (l) (hl:l∈D):(l.card = 5 → f l = 0)∧(l.card = 6 → f l ≤ 1) ∧
      (l.card = 7 → f l ≤ 5) :=
    grid_cap gc cap flat low cov zx zd miss force (lines l hl) hl (min l hl)
  have kd:K ⊆ D:= filter_subset _ _
  have ud:U ⊆ D:= filter_subset _ _
  have kc:K.card = k:= rfl
  have short (l) (hl:l∈D) :
      f l ≤ (if l∈U then 1 else 0) + (if l∈K then f l else 0):= by
    by_cases seven:l∈K
    · simp [seven]
    rw [if_neg seven,add_zero]
    have c:= (lines l hl).le cap
    have n:= min l hl
    have six:l.card ≠ 7:= fun eq => seven (mem_filter.mpr ⟨hl,eq⟩)
    by_cases five:l.card = 5
    · rw [(fs l hl).1 five]
      exact Nat.zero_le _
    have s:l.card = 6:= by omega
    split_ifs with h
    · exact (fs l hl).2.1 s
    exact Nat.le_zero.mpr (card_eq_zero.mpr (eq_empty_of_forall_notMem fun x hx =>
      h (mem_filter.mpr ⟨hl,s,x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)))
  have totalUses:t ≤ U.card + ∑ l∈K,f l:= by
    have s:= sum_le_sum short
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ud,
      sum_const,smul_eq_mul,mul_one,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr kd] at s
    exact s
  have bound:(∑ l∈K,f l) ≤ k * 5:= by
    have s:= sum_le_sum (s:= K) (g:= fun _ => 5)
      (fun l hl => (fs l (mem_filter.mp hl).1).2.2 (mem_filter.mp hl).2)
    rwa [sum_const,smul_eq_mul,kc] at s
  have usersLower (l) (ld:l∈D):6 + f l ≤ (users X S l).card:= by
    have sub:(X \ D.biUnion id) ∪ (Z.filter fun x => l∈S x) ⊆ users X S l :=
      union_subset (fun y hy => mem_filter.mpr ⟨(mem_sdiff.mp hy).1,force y hy ld⟩)
        (fun y hy => mem_filter.mpr ⟨zx (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩)
    have n:= card_le_card sub
    rw [card_union_of_disjoint (disjoint_left.mpr
      (fun x hx hz => (mem_sdiff.mp hx).2 (zd (mem_filter.mp hz).1))),miss] at n
    exact n
  have row (l) (ld:l∈D) (seven:l.card = 7) (many:4 ≤ f l) :
      ∃ b∈D,b.card = 5∧f l ≤ (b∩Z).card:= by
    have ll:= usersLower l ld
    obtain ⟨b,hb,sb,eq,_⟩:= pencil_exception gc cap cov low flat lines size miss force per
      ld seven (by omega)
    have incl:(Z.filter fun x => l∈S x) ⊆ b∩Z:= by
      intro x hx
      obtain ⟨xz,u⟩:= mem_filter.mp hx
      have xu:x∈users X S l:= mem_filter.mpr ⟨zx xz,u⟩
      rw [eq] at xu
      obtain ⟨c,hc,xc⟩:= mem_biUnion.mp (zd xz)
      have same:c = b:= by
        by_contra n
        exact (mem_sdiff.mp xu).2 (mem_biUnion.mpr ⟨c,mem_erase.mpr ⟨n,hc⟩,xc⟩)
      subst c
      exact mem_inter.mpr ⟨xc,xz⟩
    have sz:f l ≤ (b∩Z).card:= card_le_card incl
    have bd:= (mem_erase.mp hb).2
    have lo:= min b bd
    have no:b.card ≠ 6:= fun h => (show ¬ 4 ≤ 3 by decide)
      (many.trans (sz.trans (sixZ b bd h)))
    exact ⟨b,bd,by omega,sz⟩
  have top (l) (ld:l∈D) (seven:l.card = 7) :
      f l ≤ 4 + (if FullRow Z D then 1 else 0):= by
    have hi:= (fs l ld).2.2 seven
    by_cases h:FullRow Z D
    · rw [if_pos h]; exact hi
    rw [if_neg h]
    by_contra! big
    obtain ⟨b,bd,five,n⟩:= row l ld seven (by omega)
    have:= card_le_card (show b∩Z ⊆ b from inter_subset_left)
    exact h ⟨b,bd,by omega⟩
  have paid:= Demand.paid gc cap cov low flat ⟨size,lines,full⟩ priv force zx zd k2
  have sibling (yes:0 < (Z.filter fun x => (S x∩D).card = 2).card) :
      k = 2∧(K.biUnion id).card = 14:= by
    obtain ⟨x,hx⟩:= card_pos.mp yes
    obtain ⟨xz,n⟩:= mem_filter.mp hx
    have big:= (thin x xz).2 n
    obtain ⟨a,b,_,ab⟩:= card_eq_two.mp n
    have sub:S x∩D ⊆ K:= by
      have ar:a∈D:= (mem_inter.mp (show a∈S x∩D by rw [ab]; simp)).2
      have br:b∈D:= (mem_inter.mp (show b∈S x∩D by rw [ab]; simp)).2
      have al:= (lines a ar).le cap
      have bl:= (lines b br).le cap
      have u:= card_union_le a b
      rw [ab,biUnion_insert,singleton_biUnion,id_eq,id_eq] at big
      rw [ab]
      intro l hl
      simp only [mem_insert,mem_singleton] at hl
      rcases hl with rfl|rfl
      · exact mem_filter.mpr ⟨ar,by omega⟩
      · exact mem_filter.mpr ⟨br,by omega⟩
    have e:= eq_of_subset_of_card_le sub (k2.trans n.ge)
    rw [e] at n big
    exact ⟨n,big⟩
  have sk:k < 2 → (Z.filter fun x => (S x∩D).card = 2).card = 0:= by
    intro lt
    by_contra! pos
    have:= (sibling (by omega)).1
    omega
  by_cases zero:k = 0
  · have pr:= sk (by omega)
    have upper (a) (ad:a∈D):a.card ≤ 6:= by
      have hi:= (lines a ad).le cap
      by_contra! n
      have pos:0 < K.card:= card_pos.mpr ⟨a,mem_filter.mpr ⟨ad,by omega⟩⟩
      omega
    have sm:= sum_le_sum upper
    rw [sum_const,smul_eq_mul,size] at sm
    have z:(∑ l∈D.filter (fun l => l.card = 7),f l) ≤ 0:= by
      change (∑ l∈K,f l) ≤ 0
      omega
    have use (l) (hl:l∈U):(l∩Z).card = 3:= by
      obtain ⟨ld,six,x,xz,u⟩:= mem_filter.mp hl
      exact active l ld six x xz u
    obtain ⟨a,b⟩:= no_sevens size full zd zs upper ud use
    by_cases v:B
    · obtain ⟨c,hc,sc⟩:= external v zero
      have:= b c hc sc
      rw [if_pos (And.intro v zero)]
      omega
    rw [if_neg (show ¬ (B∧k = 0) from fun h => v h.1)]
    omega
  rw [if_neg (show ¬ (B∧k = 0) from fun h => zero h.2),add_zero]
  by_cases one:k = 1
  · have pr:= sk (by omega)
    obtain ⟨a,eq⟩:= card_eq_one.mp (kc.trans one)
    obtain ⟨ad,sa⟩:= mem_filter.mp (show a∈K by rw [eq];simp)
    have fa:= top a ad sa
    have u:= cost.1 one.ge
    have ka:(∑ l∈D.filter (fun l => l.card = 7),f l) = f a:= by
      change (∑ l∈K,f l) = _
      rw [eq,sum_singleton]
    have lg:f a ≤ 4 + (if expensive15 X Z G L S D then 1 else 0):= by
      split
      · exact (fs a ad).2.2 sa
      by_contra! n
      exact ‹¬ expensive15 X Z G L S D› (exp5 a ad sa n)
    have weak:(∀ l∈D,l.card = 7 → H3Cap.cost X Z S l ≤ 3∧¬ quiet X G S l) → f a ≤ 3:= by
      intro h; rw [← eqf];exact (h a ad sa).1
    rw [if_neg (show ¬ k = 2 by omega)]
    rw [eq,sum_singleton] at totalUses
    by_cases many:4 ≤ f a
    · obtain ⟨b,bd,five,_⟩:= row a ad sa many
      have ba:b ≠ a:= by rintro rfl; omega
      have be:= mem_erase.mpr ⟨ba,bd⟩
      have rest (l) (hl:l∈(D.erase a).erase b):l.card ≤ 6:= by
        obtain ⟨la,ld⟩:= mem_erase.mp (mem_erase.mp hl).2
        have c:= (lines l ld).le cap
        by_contra! high
        have lk:l∈K:= mem_filter.mpr ⟨ld,by omega⟩
        rw [eq] at lk
        exact la (mem_singleton.mp lk)
      have sz:= sum_le_sum rest
      rw [sum_const,smul_eq_mul,card_erase_of_mem be,card_erase_of_mem ad,size] at sz
      have p:= add_sum_erase D (fun l => l.card) ad
      have q:= add_sum_erase (D.erase a) (fun l => l.card) be
      unfold e at *
      refine ⟨by omega,fun _ => by omega,fun h => ?_⟩
      have:= weak h
      omega
    omega
  have two:k = 2:= by omega
  obtain ⟨a,b,ab,eq⟩:= card_eq_two.mp (kc.trans two)
  obtain ⟨ad,sa⟩:= mem_filter.mp (show a∈K by rw [eq];simp)
  obtain ⟨bd,sb'⟩:= mem_filter.mp (show b∈K by rw [eq];simp)
  have aa:= usersLower a ad
  have bb:= usersLower b bd
  have fa:= top a ad sa
  have fb:= top b bd sb'
  have oneSmall:f a ≤ 3 ∨ f b ≤ 3:= by
    by_contra! n
    exact ab (pencil_unique gc cap cov low flat lines size miss force per bd sb' ad sa
      thinAll (by omega) (by omega))
  have u:= cost.2.1 two.ge
  have kab:(∑ l∈D.filter (fun l => l.card = 7),f l) = f a + f b:= by
    change (∑ l∈K,f l) = _
    rw [eq,sum_insert (by simp [ab]),sum_singleton]
  have al:= topL a ad sa
  have bl:= topL b bd sb'
  have uq:10 ≤ (users X S a).card → (users X S b).card ≤ 9:= by
    intro ha
    by_contra! hb
    exact ab (d.large_unique al ha bl hb dg ad bd)
  have qa:3 ≤ f a → (users X S a).card ≤ 9 → quiet X G S a:= by
    intro hi lo; exact d.full_quiet al (by rw [eqf];omega)
  have qb:3 ≤ f b → (users X S b).card ≤ 9 → quiet X G S b:= by
    intro hi lo; exact d.full_quiet bl (by rw [eqf];omega)
  have weak:(∀ l∈D,l.card = 7 → H3Cap.cost X Z S l ≤ 3∧¬ quiet X G S l) → f a + f b ≤ 5:= by
    intro h
    obtain ⟨aa',na⟩:= h a ad sa
    obtain ⟨bb',nb⟩:= h b bd sb'
    rw [eqf] at aa' bb'
    by_contra! bad
    exact nb (qb (by omega) (uq (by by_contra! lo;exact na (qa (by omega) (by omega)))))
  rw [if_pos two]
  rw [eq,sum_insert (by simp [ab]),sum_singleton] at totalUses
  by_cases dj:Disjoint a b
  · have fa':f a ≤ 2:= (seven_pair zx zd sb small' sc meet
      (fun _ => poly_pair_unique gc cap cov flat lines size priv miss force) ad bd sa sb' dj).2.2
    have fb':f b ≤ 2:= (seven_pair zx zd sb small' sc meet
      (fun _ => poly_pair_unique gc cap cov flat lines size priv miss force) bd ad sb' sa dj.symm).2.2
    unfold e at *
    omega
  have pn:(Z.filter fun x => (S x∩D).card = 2).card = 0:= by
    by_contra! pp
    have szK:= (sibling (by omega)).2
    rw [eq,biUnion_insert,singleton_biUnion,id_eq,id_eq] at szK
    have:= card_union_add_card_inter a b
    exact dj (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)))
  have fork:U.Nonempty → ∃ y∈Z,y∈a∧y∈b:= by
    rintro ⟨l,hl⟩
    obtain ⟨ld,six,x,xz,used⟩:= mem_filter.mp hl
    have al:a ≠ l:= by rintro rfl; omega
    have bl:b ≠ l:= by rintro rfl; omega
    have sub:= six_alone (fun l hl => (lines l hl).le cap) (thin x xz) ld used six
    have upper:(∑ l∈D,l.card) ≤ (D.biUnion id).card + 1:= by omega
    have ap:= isolated upper ad bd ld ab al bl dj
    have bp:= isolated upper bd ad ld ab.symm bl al (fun h => dj h.symm)
    have xa:= avoid_seven (sb a ad) sa (sc x xz).1 (sc x xz).2 used
      (fun l' hl' => meet x xz a ad l' hl' (fun h => sub a ad al (h.symm ▸ hl'))) ap.symm
    have xb:= avoid_seven (sb b bd) sb' (sc x xz).1 (sc x xz).2 used
      (fun l' hl' => meet x xz b bd l' hl' (fun h => sub b bd bl (h.symm ▸ hl'))) bp.symm
    exact ⟨x,xz,xa,xb⟩
  have un:U.card ≤ 1:= u.trans ne
  have ge:1 ≤ e:= by
    have h:= FourGrid.charges (singleton_subset_iff.mpr ad) (by
      intro l hl
      obtain rfl:= mem_singleton.mp hl
      exact ⟨b,bd,by simp [ab.symm],dj⟩)
    rw [card_singleton,full] at h
    unfold e
    omega
  have first:f a + f b + U.card ≤ 7 + (if FullRow Z D then 1 else 0):= by
    by_cases yes:U.Nonempty
    · obtain ⟨y,yz,ya,yb⟩:= fork yes
      have ax:(users X S a).card ≤ 9 → f a ≤ 2:= fun h => by
        rw [←eqf];exact d.forkNine15 dg al ad bl bd ab ⟨y,yz,ya,yb⟩ h
      have bx:(users X S b).card ≤ 9 → f b ≤ 2:= fun h => by
        rw [←eqf];exact d.forkNine15 dg bl bd al ad ab.symm ⟨y,yz,yb,ya⟩ h
      omega
    have:= card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp yes)
    omega
  refine ⟨by omega,?_,fun h => ?_⟩
  · intro no
    by_cases yes:U.Nonempty
    · obtain ⟨y,yz,ya,yb⟩:= fork yes
      have ax:f a ≤ 3:= by
        by_contra! hi
        exact no (d.forkheavy15 zs dg al ad bl bd ab ⟨y,yz,ya,yb⟩ (by rw [eqf]; omega))
      have bx:f b ≤ 3:= by
        by_contra! hi
        exact no (d.forkheavy15 zs dg bl bd al ad ab.symm ⟨y,yz,yb,ya⟩ (by rw [eqf]; omega))
      have m:f a + f b ≤ 5:= by
        by_contra! hi
        have highA:10 ≤ (users X S a).card:= by
          by_contra! lowA
          have:= d.forkNine15 dg al ad bl bd ab ⟨y,yz,ya,yb⟩ (by omega)
          rw [eqf] at this; omega
        have:= d.forkNine15 dg bl bd al ad ab.symm ⟨y,yz,yb,ya⟩ (uq highA)
        rw [eqf] at this; omega
      omega
    have zz:= card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp yes)
    have ex:7 ≤ f a + f b → expensive15 X Z G L S D:= by
      intro high
      by_cases h:5 ≤ f a
      · exact exp5 a ad sa h
      by_cases j:5 ≤ f b
      · exact exp5 b bd sb' j
      by_cases m:4 ≤ f a
      · exact ⟨b,bl,bd,by rw [eqf];omega,qb (by omega) (by omega),a,al,ad,by rw [eqf];omega⟩
      exact ⟨a,al,ad,by rw [eqf];omega,qa (by omega) (by omega),b,bl,bd,by rw [eqf];omega⟩
    have seven:f a + f b ≤ 7:= by
      by_contra! many
      by_cases am:5 ≤ f a
      · have high:= d.five_quiet al (by rw [eqf];omega)
        obtain ⟨_,hit⟩:= d.quiet_sibling al (by rw [eqf];omega) dg ad bl ab (qb (by omega) (by omega))
        exact no ⟨a,al,ad,by rw [eqf];omega,high,b,bl,bd,ab,hit⟩
      have high:= d.five_quiet bl (by rw [eqf];omega)
      obtain ⟨_,hit⟩:= d.quiet_sibling bl (by rw [eqf];omega) dg bd al ab.symm (qa (by omega) (by omega))
      exact no ⟨b,bl,bd,by rw [eqf];omega,high,a,al,ad,ab.symm,hit⟩
    split
    · omega
    by_contra! m
    exact ‹¬ expensive15 X Z G L S D› (ex (by omega))
  · have:= weak h
    unfold e at *
    omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
theorem weightAgg15 {α:Type} {G:Finset α} {k n w:α → ℕ} {B:Prop} [Decidable B]
    {F E:α → Prop}
    (g:G.card = 4) (few:(∑ D∈G,k D) ≤ 5)
    (mass:(∑ D∈G,n D) ≤ 3)
    (one:∀ D∈G,E D → ∀ Q∈G,E Q → D = Q)
    (normal:∀ D∈G,¬F D → w D ≤ 4 + k D + (if E D then 1 else 0))
    (special:∀ D∈G,F D → 2 ≤ k D∧1 ≤ n D∧w D ≤ 7+(if B then 1 else 0) ∧
      ∀ Q∈G,Q ≠ D → w Q + (if B∧k Q = 0 then 1 else 0) ≤
        4 + n Q + (if k Q = 2 then 1 else 0)) :
    (∑ D∈G,w D) ≤ 22:= by
  by_cases f:∃ D∈G,F D
  · obtain ⟨D,hd,hf⟩:= f
    obtain ⟨kk,nn,ww,rest⟩:= special D hd hf
    have sz:(G.erase D).card = 3:= by rw [card_erase_of_mem hd,g]
    rw [← add_sum_erase _ _ hd] at few mass ⊢
    by_cases b:B
    · have step (Q) (hq:Q∈G.erase D):w Q ≤ 3 + n Q + k Q:= by
        obtain ⟨ne,qg⟩:= mem_erase.mp hq
        have:= rest Q qg ne
        simp only [b,true_and] at this
        split_ifs at this <;> omega
      have:= sum_le_sum step
      rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,sz] at this
      rw [if_pos b] at ww
      omega
    have step (Q) (hq:Q∈G.erase D):2 * w Q ≤ 8 + 2*n Q + k Q:= by
      obtain ⟨ne,qg⟩:= mem_erase.mp hq
      have:= rest Q qg ne
      simp only [b,false_and,if_false] at this
      split at this <;> omega
    have:= sum_le_sum step
    rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,sz,←mul_sum,←mul_sum] at this
    rw [if_neg b] at ww
    omega
  have lim:(G.filter E).card ≤ 1:= by
    apply card_le_one.mpr
    intro D hd Q hq
    exact one D (mem_filter.mp hd).1 (mem_filter.mp hd).2 Q (mem_filter.mp hq).1 (mem_filter.mp hq).2
  have:= sum_le_sum fun D hd => normal D hd (fun h => f ⟨D,hd,h⟩)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,g,←card_filter] at this
  change (∑ D∈G,w D) ≤ 4*4 + (∑ D∈G,k D) + (G.filter E).card at this
  omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset FourGrid H3Cap H3Cap.Frame
open scoped Classical
set_option maxHeartbeats 2400000 in
theorem weight22 {X:Row} {G:Finset Family} {S:Point → Family} :
    let Z:= X \ G.biUnion fun R => X \ R.biUnion id
    let F:= G.biUnion id
    let L:= F.filter fun l => l.card = 7
    Frame X Z G L S →
    (∑ D∈G,∑ l∈D,l.card) ≤ 123 →
    Z.card = 12 → L.card ≤ 5 → (∀ D∈G,(L∩D).card ≤ 2) →
    let P:= G.biUnion fun D => Z.filter fun x => (S x∩D).card = 2
    (∑ x∈Z,(S x∩F).card) + P.card ≤ 22:= by
  intro Z F L d mass zs lm upper P
  have fam:= d.families
  have gc:= d.gc
  have cov:= d.cov
  have g:= d.g
  have lim:= d.lim
  have sep:= fun D hd Q hq ne => (d.apart D hd Q hq ne).1
  have apart:= fun D hd Q hq ne => (d.apart D hd Q hq ne).2
  have cap:= fun l (h:IsLine X l) => h.le d.cap
  let f:= fun l:Finset Point => (Z.filter fun x => l∈S x).card
  let k:= fun D:Finset (Finset Point) => (D.filter fun l => l.card = 7).card
  let t:= fun D:Finset (Finset Point) => ∑ l∈D,f l
  let J:= fun D:Finset (Finset Point) => Z.filter fun x => (S x∩D).card = 2
  let C:= G.filter (FullRow Z)
  have zx:Z ⊆ X:= sdiff_subset
  have zd (D) (hd:D∈G):Z ⊆ D.biUnion id:= by
    intro x hx
    by_contra no
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨D,hd,mem_sdiff.mpr ⟨zx hx,no⟩⟩)
  have small (D) (hd:D∈G) (l) (hl:l∈D) (s:l.card = 7):(l∩Z).card ≤ 1:= by
    have sub:G.erase D ⊆ G.filter fun Q => l ∉ Q:= by
      intro Q hq
      obtain ⟨ne,m⟩:= mem_erase.mp hq
      exact mem_filter.mpr ⟨m,fun h => disjoint_left.mp (sep Q m D hd ne) h hl⟩
    have r:= card_le_card sub
    rw [card_erase_of_mem hd,g] at r
    have b:= lim l ((fam D hd).1 l hl)
    rw [s] at b
    change (l∩Z).card + (G.filter fun R => l ∉ R).card * 2 ≤ 7 at b
    omega
  have capped:Capped X 7:= fun u hu => cap _ ⟨u,hu,rfl⟩
  have sixZ (D) (hd:D∈G) (l) (hl:l∈D) (s:l.card = 6):(l∩Z).card ≤ 3:= by
    have sub:G.erase D ⊆ G.filter fun Q => l ∉ Q:= by
      intro Q hq
      obtain ⟨ne,m⟩:= mem_erase.mp hq
      exact mem_filter.mpr ⟨m,fun h => disjoint_left.mp (sep Q m D hd ne) h hl⟩
    have r:= card_le_card sub
    rw [card_erase_of_mem hd,g] at r
    have b:= lim l ((fam D hd).1 l hl)
    rw [s] at b
    change (l∩Z).card + (G.filter fun R => l ∉ R).card * 1 ≤ 6 at b
    omega
  have active (D) (hd:D∈G) (l) (hl:l∈D) (six:l.card = 6)
      (x) (hx:x∈Z) (used:l∈S x):(l∩Z).card = 3:= by
    have dense (Q) (hq:Q∈G):DenseFamily X Q :=
      ⟨(fam Q hq).2.1,(fam Q hq).1,(fam Q hq).2.2⟩
    let M:= fun Q:Finset (Finset Point) => X \ Q.biUnion id
    have each (Q) (hq:Q∈G.erase D):(l∩M Q).card ≤ 1:= by
      obtain ⟨ne,qg⟩:= mem_erase.mp hq
      have pay:= (poly_full_row gc (dense D hd) (dense Q qg)
        (sep D hd Q qg ne.symm) (apart D hd Q qg ne.symm)
        hl (zd D hd hx) (zd Q qg hx) (cov x (zx hx)) used).2
      change (l∩M Q).card + 5 = l.card at pay
      omega
    have sub:l \ Z ⊆ (G.erase D).biUnion fun Q => l∩M Q:= by
      intro y hy
      obtain ⟨yl,no⟩:= mem_sdiff.mp hy
      have mx:y∈G.biUnion M:= by
        by_contra n
        exact no (mem_sdiff.mpr ⟨((fam D hd).1 l hl).sub yl,n⟩)
      obtain ⟨Q,qg,yq⟩:= mem_biUnion.mp mx
      have ne:Q ≠ D:= by
        rintro rfl
        exact (mem_sdiff.mp yq).2 (mem_biUnion.mpr ⟨l,hl,yl⟩)
      exact mem_biUnion.mpr ⟨Q,mem_erase.mpr ⟨ne,qg⟩,mem_inter.mpr ⟨yl,yq⟩⟩
    have h:= (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum each))
    rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hd,g] at h
    have:= card_sdiff_add_card_inter l Z
    have:= sixZ D hd l hl six
    omega
  have dis:(G:Set (Finset (Finset Point))).PairwiseDisjoint id:= sep
  have kl:(∑ D∈G,k D) = L.card:= by
    unfold L F
    rw [card_filter,sum_biUnion dis]
    exact sum_congr rfl fun D _ => card_filter ..
  have smallK (D) (hd:D∈G):k D ≤ 2:= by
    have sub:D.filter (fun l => l.card = 7) ⊆ L∩D:= by
      intro l h
      obtain ⟨hl,s⟩:= mem_filter.mp h
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_biUnion.mpr ⟨D,hd,hl⟩,s⟩,hl⟩
    exact (card_le_card sub).trans (upper D hd)
  have other (E) (he:E∈C) (D) (hd:D∈G) (ne:E ≠ D) :
      ∃ c∈E,(∀ a∈D,(c∩a).card ≤ 1)∧(c∩Z).card = 5:= by
    obtain ⟨eg,c,ce,five⟩:= mem_filter.mp he
    exact ⟨c,ce,fun a ad => ((fam E eg).1 c ce).overlap ((fam D hd).1 a ad)
      (fun e => disjoint_left.mp (sep E eg D hd ne) ce (e.symm ▸ ad)),five⟩
  let n:= fun D:Family => (∑ l∈D,l.card) - 30
  let w:= fun D => t D + (J D).card
  let e:= expensive15 X Z G L S
  let r:= fork15 X Z G L S
  have topL (D) (hd:D∈G) (l) (hl:l∈D) (sz:l.card = 7):l∈L :=
    mem_filter.mpr ⟨mem_biUnion.mpr ⟨D,hd,hl⟩,sz⟩
  have row (D) (hd:D∈G) :
      w D ≤ 7 + (if FullRow Z D then 1 else 0) ∧
      (¬r D → w D ≤ 4+k D+(if e D then 1 else 0)) ∧
      ((∀ l∈D,l.card = 7 → H3Cap.cost X Z S l ≤ 3∧¬ quiet X G S l) →
        w D + (if C.Nonempty∧k D = 0 then 1 else 0) ≤ 4 + n D + (if k D = 2 then 1 else 0)):= by
    obtain ⟨lines,size,full⟩:= fam D hd
    have ext (yes:C.Nonempty) (zero:k D = 0) :
        ∃ c:Finset Point,(∀ a∈D,(c∩a).card ≤ 1)∧(c∩Z).card = 5:= by
      obtain ⟨E,he⟩:= yes
      have ne:E ≠ D:= by
        rintro rfl
        obtain ⟨_,a,ad,five⟩:= mem_filter.mp he
        have cap6 (b) (bd:b∈E):b.card ≤ 6:= by
          have:= cap b (lines b bd)
          by_contra! n
          have pos:0 < k E:= card_pos.mpr ⟨b,mem_filter.mpr ⟨bd,by omega⟩⟩
          omega
        have siz:a.card = 5:= by
          have hi:= cap6 a ad
          have lo:= card_le_card (show a∩Z ⊆ a from inter_subset_left)
          have no6:= sixZ E hd a ad
          omega
        have rest:= sum_le_sum (s:= E.erase a) (fun b hb => cap6 b (mem_erase.mp hb).2)
        rw [sum_const,smul_eq_mul,card_erase_of_mem ad,size] at rest
        have w:= add_sum_erase E (fun b => b.card) ad
        have le:(E.biUnion id).card ≤ ∑ l∈E,l.card:= card_biUnion_le
        omega
      obtain ⟨c,_,m,n⟩:= other E he D hd ne
      exact ⟨c,m,n⟩
    exact row15 d hd (topL D hd) gc capped d.three d.four cov zx (zd D hd) lines size full
      (d.priv D hd) (d.force D hd) (small D hd) (sixZ D hd) (active D hd) zs
      C.Nonempty ext (d.budget D hd) (smallK D hd)
  have nx (D) (hd:D∈G):n D + 30 = ∑ l∈D,l.card :=
    Nat.sub_add_cancel ((fam D hd).2.2.ge.trans card_biUnion_le)
  have alln:(∑ D∈G,n D) ≤ 3:= by
    have:= sum_congr (s₁:= G) rfl nx
    rw [sum_add_distrib,sum_const,smul_eq_mul,g] at this
    omega
  have single (D) (hd:D∈G) (ed:e D) (Q) (hq:Q∈G) (eq:e Q):D = Q:= by
    obtain ⟨t,tt,tq,_,qt,_⟩:= eq
    by_contra ne
    exact d.block15 hd ed tt (fun td => disjoint_left.mp (sep D hd Q hq ne) td tq) qt
  have agg:(∑ D∈G,w D) ≤ 22:= by
    refine weightAgg15 (B:= C.Nonempty) (F:= r) g (kl.le.trans lm) alln single
      (fun D hd => (row D hd).2.1) ?_
    intro D hd rd
    have shape:= rd
    obtain ⟨l,lt',ld,_,_,u,ut,ud,lu,y,_,yl,yu⟩:= shape
    have two:1 < k D:= one_lt_card.mpr
      ⟨l,mem_filter.mpr ⟨ld,(d.seven l lt').2.1⟩,u,mem_filter.mpr ⟨ud,(d.seven u ut).2.1⟩,lu⟩
    refine ⟨two,?_,?_,?_⟩
    · have charge:= FourGrid.charges (singleton_subset_iff.mpr ld) (by
        intro a ha
        obtain rfl:= mem_singleton.mp ha
        exact ⟨u,ud,by simp [lu.symm],not_disjoint_iff.mpr ⟨y,yl,yu⟩⟩)
      rw [card_singleton,(fam D hd).2.2] at charge
      exact (Nat.le_sub_of_add_le (by simpa using charge))
    · have bound:= (row D hd).1
      by_cases z:FullRow Z D
      · have ce:C.Nonempty:= ⟨D,mem_filter.mpr ⟨hd,z⟩⟩
        rw [if_pos ce]
        rwa [if_pos z] at bound
      rw [if_neg z] at bound
      omega
    intro Q hq ne
    apply (row Q hq).2.2
    intro t tq st
    exact d.forkblock15 hd rd (topL Q hq t tq st)
      (fun td => disjoint_left.mp (sep Q hq D hd ne) tq td)
  have js:P.card ≤ ∑ D∈G,(J D).card:= card_biUnion_le
  have eq:(∑ D∈G,t D) = ∑ x∈Z,(S x∩F).card:= by
    change (∑ D∈G,∑ l∈id D,f l) = _
    rw [← sum_biUnion dis]
    change (∑ l∈F,f l) = _
    unfold f
    simp_rw [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,smul_eq_mul,mul_one]
  unfold w at agg
  rw [sum_add_distrib,eq] at agg
  omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7.H3Cap
open Finset
open scoped Classical
theorem weight22_top :
  let P:=Finset (ℝ × ℝ)
  ∀ X:P,IsGC 7 X →
    let line:=fun Y l:P => ∃ u:ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0)∧l=Y.filter fun p => u.1*p.1+u.2.1*p.2+u.2.2=0
    (∀ l,line X l→l.card≤7) →
    (∀ a b c,line X a→line X b→line X c→a.card=7→b.card=7→c.card=7 →
      Disjoint a b→Disjoint a c→¬ Disjoint b c) →
    (∀ D:Finset P,(∀ l∈D,line X l)→D.card≤4→(D.biUnion id).card≤25) →
    let M:=fun R:Finset P => X \ R.biUnion id
    ∀ G:Finset (Finset P),G.card=4 →
    (∀ R,R∈G ↔ (∀ l∈R,line X l)∧R.card=5∧(R.biUnion id).card=30) →
    (∀ R∈G,∀ l∈R,5≤(l \ (R.erase l).biUnion id).card) →
    (∀ R∈G,∀ Q∈G,R ≠ Q→Disjoint R Q∧Disjoint (M R) (M Q)) →
    (∀ R∈G,IsGC 2 (M R)∧(∀ l,line X l→(l∩M R).card≤3) ∧
        (let T:=(M R).powerset.filter fun l => line (M R) l∧l.card=3
         3≤T.card∧T.card≤4) ∧
        ∀ x∈M R,∀ S:Finset P,S.card=7 →
          (∀ l∈S,line X l)→S.biUnion id=X.erase x→R ⊆ S) →
    let Z:=X \ G.biUnion M
    Z.card=12 →
    (∀ l,line X l→(l∩Z).card+(G.filter fun R => l∉R).card * (l.card-5)≤l.card) →
    (∀ R∈G,∀ Q∈G,R ≠ Q →
        (∑ x∈Q.biUnion id,((R.filter fun l => x∈l).card-1)) +
        (∑ x∈R.biUnion id,((Q.filter fun l => x∈l).card-1)) +
        ((R ×ˢ Q).filter fun p => Disjoint p.1 p.2).card=1) →
      (∑ R∈G,∑ l∈R,l.card)≤123 →
    (∀ R∈G,(∑ l∈R,l.card)≤31)→let L:=(G.biUnion id).filter fun l => l.card=7
    (∀ l,line X l→l.card=7→l∈L) →
    L.card≤5 → (∀ D∈G,(L∩D).card ≤ 2) →
    ∀ S:Point → Family,(∀ x∈X,IsCover X x (S x)) →
      (∑ x∈Z,(S x∩G.biUnion id).card) +
        (G.biUnion fun D => Z.filter fun x => (S x∩D).card = 2).card ≤ 22:= by
  intro P X gc line cap flat low M G g fam priv sep small Z zs lim pair total per L all few upper S cov
  have d:Frame X Z G L S:= by
    refine ⟨gc,fun u hu => cap _ ⟨u,hu,rfl⟩,cov,low,flat,g,?_,sep,?_,priv,per,?_,lim,?_,?_,?_,?_⟩
    · intro R rg
      obtain ⟨lines,count,big⟩:= (fam R).mp rg
      exact ⟨count,lines,big⟩
    · intro R rg x hx
      have c:= cov x (mem_sdiff.mp hx).1
      exact (small R rg).2.2.2 x hx (S x) c.1 c.2.1 c.2.2
    · intro R rg x hx
      by_contra no
      exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨R,rg,mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,no⟩⟩)
    · intro l hl
      obtain ⟨lg,size⟩:= mem_filter.mp hl
      obtain ⟨R,rg,lr⟩:= mem_biUnion.mp lg
      exact ⟨((fam R).mp rg).1 l lr,size,lg⟩
    · intro x hx covered
      apply mem_sdiff.mpr
      refine ⟨hx,?_⟩
      intro xm
      obtain ⟨R,rg,xr⟩:= mem_biUnion.mp xm
      exact (mem_sdiff.mp xr).2 (covered R rg)
    · exact fun R rg => (small R rg).2.2.1.1
    · exact fun R rg => (small R rg).2.1
  exact weight22 d total zs few upper
end OMA.S_g_gasca_maeztu_7.H3Cap
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z K a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point → Finset (Finset Point)}
theorem low_active (gc:IsGC 7 A) (cap:Capped A 7)
    (fam:∀ R∈G,DenseFamily A R)
    (sep:∀ R∈G,∀ Q∈G,R ≠ Q → Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core:∀ R∈G,Z ⊆ R.biUnion id)
    (sz:∀ l∈E,l.card = 6) (nf:∀ l∈F,l.card = 5)
    (short:∀ l,IsLine A l → l ∉ G.biUnion id → l ∉ E → l ∉ F → l.card ≤ 4)
    (xa:x∈A) (xz:x∈Z) (cov:IsCover A x B)
    (thin:∀ R∈G,(B∩R).card ≤ 2)
    (little:E.card ≤ 1 ∨ (B∩G.biUnion id).Nonempty) :
    let C:= G.biUnion id
    6 ≤ (B∩C).card + (if ∃ R∈G,(B∩R).card = 2 then 1 else 0) +
      (B∩C.filter (fun l => l.card = 7)).card +
      (B∩E).card + low_miss B C E + (B∩F).card:= by
  intro C
  by_cases some:(B∩C).Nonempty
  · obtain ⟨a,ha⟩:= some
    obtain ⟨R,hr,ar⟩:= mem_biUnion.mp (mem_inter.mp ha).2
    have sub:R ⊆ C:= fun l hl => mem_biUnion.mpr ⟨R,hr,hl⟩
    have meet (b) (hb:b∈B∩C) (br:b ∉ R):(a∩b).Nonempty:= by
      obtain ⟨Q,hq,bq⟩:= mem_biUnion.mp (mem_inter.mp hb).2
      have ne:R ≠ Q:= fun h => br (h.symm ▸ bq)
      obtain ⟨dis,off⟩:= sep R hr Q hq ne
      have full:= poly_full_row gc (fam R hr) (fam Q hq) dis off ar (core R hr xz) (core Q hq xz)
        cov (mem_inter.mp ha).1
      exact card_pos.mp (by rw [poly_row_meets (fam R hr) (fam Q hq) dis ar full.1 bq]; decide)
    have price:= low_anchor (R:= R) (C:= C) gc cap sz nf short xa cov ha ar sub meet
    have:= thin R hr
    split
    · omega
    · rename_i n
      have no:(B∩R).card ≠ 2:= fun h => n ⟨R,hr,h⟩
      omega
  have z:= card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp some)
  have plain:= few_plain gc cap sz nf short xa cov (fun ⟨l,hl,_⟩ => some ⟨l,hl⟩)
  have e:(B∩E).card ≤ E.card:= card_le_card inter_subset_right
  have:= little.resolve_right some
  unfold C at z
  omega
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
end OMA.S_g_gasca_maeztu_7
end
section
namespace BinaryGrowth
open Polynomial Module
variable {K:Type*} [Field K]
theorem six_seven_profile (V:ℕ → Space K) [∀ i,FiniteDimensional K (V i)]
    (bd:∀ i,∀ p∈V i,p.natDegree ≤ i) (up:∀ i,Up (V i) ≤ V (i+1))
    (top:finrank K (V 7)  = 6) (many:7 = ∑ i∈Finset.range 7,finrank K (V i))
    (six:∃ p∈V 6,p.natDegree = 6) :
    (∃ g:K[X],2 ≤ g.natDegree∧∀ p∈V 6,g ∣ p) ∨
    0 < ∑ i∈Finset.range 5,finrank K (V i):= by
  have step (i:ℕ) (h:0 < finrank K (V i)) :
      finrank K (V i) + 1 ≤ finrank K (V (i+1)) :=
    (growth (V i) h (bd i)).trans (Submodule.finrank_mono (up i))
  simp only [Finset.sum_range_succ,Finset.sum_range_zero] at many ⊢
  obtain ⟨p,hp,hp6⟩:= six
  have h0:= step 0
  have h1:= step 1
  have h2:= step 2
  have h3:= step 3
  have h4:= step 4
  have h5:= step 5
  have h6:= step 6
  simp only [Nat.reduceAdd] at h0 h1 h2 h3 h4 h5 h6
  have pos:0 < finrank K (V 6):= by by_contra! hn; omega
  have last:= h6 pos
  by_cases hi:finrank K (V 6) = 5
  · have small:finrank K (Up (V 6)) ≤ finrank K (V 7):= Submodule.finrank_mono (up 6)
    obtain ⟨g,_,hg⟩:= equality (V 6) pos (bd 6) (by omega)
    exact Or.inl ⟨g,by have:= (hg p hp).2; omega,fun q hq => (hg q hq).1⟩
  by_cases five:0 < finrank K (V 5)∧finrank K (V 6) ≤ finrank K (V 5) + 1
  · have small:finrank K (Up (V 5)) ≤ finrank K (V 6):= Submodule.finrank_mono (up 5)
    have eq:Up (V 5) = V 6:= Submodule.eq_of_le_of_finrank_eq (up 5) (by
      have:= growth (V 5) five.1 (bd 5); omega)
    obtain ⟨g,_,hg⟩:= equality (V 5) five.1 (bd 5) (by omega)
    have aux (q:K[X]) (hq:q∈V 6):g ∣ q∧q.natDegree ≤ g.natDegree + finrank K (V 5):= by
      rw [←eq] at hq
      obtain ⟨a,ha,b,⟨c,hc,rfl⟩,rfl⟩:= Submodule.mem_sup.mp hq
      change g ∣ a + X*c∧(a + X*c).natDegree ≤ _
      refine ⟨dvd_add (hg a ha).1 (dvd_mul_of_dvd_right (hg c hc).1 _),?_⟩
      have d1:= (hg a ha).2
      have d2:= (hg c hc).2
      have:= natDegree_add_le a (X*c)
      have hm:= natDegree_mul_le (p:= (X:K[X])) (q:= c)
      rw [natDegree_X] at hm
      omega
    exact Or.inl ⟨g,by have:= (aux p hp).2; omega,fun q hq => (aux q hq).1⟩
  right
  omega
end BinaryGrowth
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial Module
open scoped Classical
theorem six_seven_quartic {A:Finset Point} (h:IsGC 7 A)
    {S:Point → Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    {l:Finset Point} (hl:IsLine A l) (sz:l.card = 6) (many:(users A S l).card = 7) :
    ∃ F:Curve,F ≠ 0∧F.totalDegree ≤ 4 ∧
    ∀ p∈A \ (l ∪ users A S l),valAt p F = 0:= by
  have non:(users A S l).Nonempty:= card_pos.mp (by omega)
  obtain ⟨m,b,bd,up,top,sum,six,poly,fac⟩:= users_growth h S cov hl non
  have s6:= sum 6
  rcases BinaryGrowth.six_seven_profile _ bd up (top.trans sz)
      (by rw [s6,six,many]) poly with ⟨g,dg,dv⟩ | p
  · obtain ⟨W,c,lW,co⟩:= fac g dv
    obtain ⟨E,_,_,size,_,u⟩:= excess_union h cov (by omega) (by omega) lW (by omega) co
      (by omega) (by rw [sz,many]; decide)
    have:E.card = 3 ∨ E.card = 4:= by omega
    rcases this with e|e <;> rw [many,e] at u <;> contradiction
  · rw [sum 4] at p
    have:Nontrivial (I (A \ (l ∪ users A S l)) 4):= Module.finrank_pos_iff.mp p
    obtain ⟨v,nz⟩:= exists_ne (0:I (A \ (l ∪ users A S l)) 4)
    refine ⟨v.val.val,?_,deg_mem v.val,mem_I.mp v.property⟩
    exact fun e => nz (Subtype.ext (Subtype.ext e))
end
end OMA.S_g_gasca_maeztu_7
section
namespace OMA.S_g_gasca_maeztu_7
open Finset MvPolynomial
open scoped Classical
theorem distinct_dvd {A:Finset Point} {u:Finset Point → Equation} (hu:Eqs A u)
    {T:Finset (Finset Point)} (lines:∀ t∈T,IsLine A t)
    {F:Curve} (factors:∀ t∈T,form (u t) ∣ F):lp u T ∣ F:= by
  induction T using Finset.induction_on generalizing F with
  | empty => simp [lp]
  | @insert a s ha ih =>
    have aLine:= lines a (mem_insert_self a s)
    obtain ⟨P,rfl⟩:= factors a (mem_insert_self a s)
    unfold lp
    rw [prod_insert ha]
    apply mul_dvd_mul_left
    refine ih (fun t ht => lines t (mem_insert_of_mem ht)) ?_
    intro t ht
    have h:t∈insert a s:= mem_insert_of_mem ht
    exact ((form_prime (hu t (lines t h)).1).dvd_or_dvd (factors t h)).resolve_left
      fun d => ha ((hu.same (lines t h) aLine d) ▸ ht)
end OMA.S_g_gasca_maeztu_7
end
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z U l:Finset Point} {T:Finset (Finset Point)}
    {G:Finset (Finset (Finset Point))}
    {S:Point → Finset (Finset Point)}
theorem ext_trio_outside {a b m:Finset Point}
    (gc:IsGC 7 A) (three:T.card = 3)
    (lines:∀ t∈T,IsLine A t∧t.card = 7)
    (zs:Z.card = 12)
    (four:∀ t,IsLine A t → (T.biUnion id ∪ t).card ≤ 25)
    (ne:l ≠ m) (hl:IsLine A l) (hm:IsLine A m)
    (sl:l.card = 6) (sm:m.card = 6)
    (ha:IsLine A a) (hb:IsLine A b)
    (ea:A ⊆ T.biUnion id ∪ a ∪ l ∪ U)
    {V:Finset Point} (eb:A ⊆ T.biUnion id ∪ b ∪ m ∪ V)
    (u:U.card = 7) (v:V.card = 7) (us:U ⊆ Z) (vs:V ⊆ Z)
    (few:(l∩Z).card ≤ 2)
    (lh:∀ t∈T,(t∩l).Nonempty) (mh:∀ t∈T,(t∩m).Nonempty)
    (am:a ≠ m) (bl:b ≠ l) (ab:a ≠ b):False:= by
  let P:= T.biUnion id
  have high (r s W:Finset Point) (hr:IsLine A r) (hs:s.card = 6)
      (ws:W.card = 7) (e:A ⊆ P ∪ r ∪ s ∪ W) :
      4 ≤ (s \ P).card∧(P∩s).card ≤ 2:= by
    have c:= four r hr
    change (P ∪ r).card ≤ 25 at c
    have incl:A ⊆ P ∪ r ∪ (s \ P) ∪ W:= by
      intro x hx
      have y:= e hx
      simp only [mem_union,mem_sdiff] at y ⊢
      tauto
    have t:= (card_le_card incl).trans (card_union_le _ _)
    have q:= card_union_le (P ∪ r) (s \ P)
    have z:= card_sdiff_add_card_inter s P
    rw [inter_comm] at z
    have n:= gc.1
    omega
  obtain ⟨lo,up⟩:= high a l U ha sl u ea
  have up':= (high b m V hb sm v eb).2
  have outer:20 ≤ P.card:= by
    have cover:A ⊆ P ∪ Z ∪ ((a∩b ∪ a∩m) ∪ (l∩b ∪ l∩m)):= by
      intro p hp
      have f:= ea hp
      have g:= eb hp
      have e:p∈U → p∈Z:= fun h => us h
      have d:p∈V → p∈Z:= fun h => vs h
      simp only [P,mem_union,mem_inter] at f g ⊢
      tauto
    have c:= (card_le_card cover).trans (card_union_le _ _)
    have z:= card_union_le P Z
    have c1:= card_union_le (a∩b ∪ a∩m) (l∩b ∪ l∩m)
    have c2:= card_union_le (a∩b) (a∩m)
    have c3:= card_union_le (l∩b) (l∩m)
    have d1:= ha.overlap hb ab
    have d2:= ha.overlap hm am
    have d3:= hl.overlap hb bl.symm
    have d4:= hl.overlap hm ne
    rw [gc.1] at c
    omega
  have clear:Disjoint (P∩l) m:= by
    by_contra wrong
    obtain ⟨p,hp,pm⟩:= not_disjoint_iff.mp wrong
    obtain ⟨pp,pl⟩:= mem_inter.mp hp
    have incl:l \ P ⊆ (l∩b) ∪ (l∩Z):= by
      intro x hx
      obtain ⟨xl,xp⟩:= mem_sdiff.mp hx
      have xm:x ∉ m:= by
        intro z
        have eq:= card_le_one.mp (hl.overlap hm ne) p (mem_inter.mpr ⟨pl,pm⟩)
          x (mem_inter.mpr ⟨xl,z⟩)
        exact xp (eq ▸ pp)
      have h:= eb (hl.sub xl)
      have e:x∈V → x∈Z:= fun hx' => vs hx'
      unfold P at xp
      simp only [mem_union,mem_inter] at h ⊢
      tauto
    have c:= (card_le_card incl).trans (card_union_le _ _)
    have n:= hl.overlap hb bl.symm
    omega
  have small (t) (ht:t∈T):(t \ (l ∪ m)).card ≤ 5:= by
    obtain ⟨p,hp⟩:= lh t ht
    obtain ⟨q,hq⟩:= mh t ht
    obtain ⟨pt,pl⟩:= mem_inter.mp hp
    obtain ⟨qt,qm⟩:= mem_inter.mp hq
    have pp:p∈P:= mem_biUnion.mpr ⟨t,ht,pt⟩
    have pq:p ≠ q:= fun eq =>
      disjoint_left.mp clear (mem_inter.mpr ⟨pp,pl⟩) (eq.symm ▸ qm)
    have two:1 < (t∩(l ∪ m)).card:= one_lt_card.mpr
      ⟨p,mem_inter.mpr ⟨pt,mem_union_left _ pl⟩,
       q,mem_inter.mpr ⟨qt,mem_union_right _ qm⟩,pq⟩
    have cnt:= card_sdiff_add_card_inter t (l ∪ m)
    have s:= (lines t ht).2
    omega
  have n:= (card_biUnion_le (s:= T) (t:= fun t => t \ (l ∪ m))).trans (sum_le_sum small)
  rw [sum_const,smul_eq_mul,three] at n
  have incl:P ⊆ (T.biUnion fun t => t \ (l ∪ m)) ∪ (P∩l ∪ P∩m):= by
    intro x hx
    by_cases h:x∈l ∪ m
    · rw [← inter_union_distrib_left]
      exact mem_union_right _ (mem_inter.mpr ⟨hx,h⟩)
    obtain ⟨t,ht,xt⟩:= mem_biUnion.mp hx
    exact mem_union_left _ (mem_biUnion.mpr ⟨t,ht,mem_sdiff.mpr ⟨xt,h⟩⟩)
  have c:= (card_le_card incl).trans (card_union_le _ _)
  have d:= card_union_le (P∩l) (P∩m)
  omega
end OMA.S_g_gasca_maeztu_7
end
section
section
namespace OMA.S_g_gasca_maeztu_7
open Finset MvPolynomial
open scoped Classical
theorem trio_extra {A:Finset Point} (h:IsGC 7 A)
    {S:Point → Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    {T:Finset (Finset Point)} (lines:∀ t∈T,IsLine A t∧t.card = 7)
    (three:T.card = 3) {Z:Finset Point} (rare:∀ t∈T,(t∩Z).card ≤ 1)
    {l:Finset Point} (hl:IsLine A l) (sz:l.card = 6) (many:(users A S l).card = 7)
    (sub:users A S l ⊆ Z) :
    ∃ m,IsLine A m∧A ⊆ T.biUnion id ∪ m ∪ l ∪ users A S l:= by
  obtain ⟨F,nz,dF,zero⟩:= six_seven_quartic h cov hl sz many
  obtain ⟨u,hu⟩:= eqs_exist A
  have factors (t) (ht:t∈T):form (u t) ∣ F:= by
    obtain ⟨tLine,ts⟩:= lines t ht
    have cross:= tLine.overlap hl (by intro e; rw [e,sz] at ts; contradiction)
    have upper:t ⊆ (t∩(A \ (l ∪ users A S l))) ∪ (t∩l ∪ t∩Z):= by
      intro p hp
      simp only [mem_union,mem_inter,mem_sdiff,hp,tLine.sub hp,true_and]
      have:p∈users A S l → p∈Z:= fun v => sub v
      tauto
    have total:= (card_le_card upper).trans (card_union_le _ _)
    have parts:= card_union_le (t∩l) (t∩Z)
    have:= rare t ht
    have many':4 < (t∩(A \ (l ∪ users A S l))).card:= by omega
    obtain ⟨good,e⟩:= hu t tLine
    apply line_dvd_zeros good dF many'
    · intro p hp
      have hp':= (mem_inter.mp hp).1
      rw [e] at hp'
      exact (mem_filter.mp hp').2
    · exact fun p hp => zero p (mem_inter.mp hp).2
  obtain ⟨P,e⟩:= distinct_dvd hu (fun t ht => (lines t ht).1) factors
  rw [e] at dF nz
  have n1:lp u T ≠ 0:= left_ne_zero_of_mul nz
  have n2:P ≠ 0:= right_ne_zero_of_mul nz
  rw [totalDegree_mul_of_isDomain n1 n2,lp,
    partner_product (fun t ht => (hu t (lines t ht).1).1)] at dF
  obtain ⟨v,hv⟩:= linear_form (show P.totalDegree ≤ 1 by omega)
  have choose:∃ w,proper w∧∀ x,valAt x P = 0 → through w x:= by
    by_cases g:proper v
    · exact ⟨v,g,fun x z => (form_through ..).mp (by rwa [← hv])⟩
    refine ⟨(1,0,0),Or.inl one_ne_zero,?_⟩
    intro p z
    exfalso
    unfold proper at g
    push Not at g
    rw [hv,form_through] at z
    simp [through,g.1,g.2] at z
    exact n2 (by rw [hv]; simp [form,g.1,g.2,z])
  obtain ⟨w,gw,reach⟩:= choose
  refine ⟨lineSet A w,⟨w,gw,rfl⟩,?_⟩
  intro x hx
  simp only [mem_union]
  by_cases a:x∈users A S l
  · exact Or.inr a
  by_cases b:x∈l
  · exact Or.inl (Or.inr b)
  have z:= zero x (mem_sdiff.mpr ⟨hx,fun e' => (mem_union.mp e').elim b a⟩)
  rw [e,map_mul] at z
  left; left
  rcases mul_eq_zero.mp z with z|z
  · exact Or.inl ((hu.zero (fun t ht => (lines t ht).1) hx).mp z)
  · exact Or.inr (mem_filter.mpr ⟨hx,reach x z⟩)
theorem ext_trio_pair {A:Finset Point} (h:IsGC 7 A)
    {S:Point → Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    {T:Finset (Finset Point)} (lines:∀ t∈T,IsLine A t∧t.card = 7)
    (three:T.card = 3) {Z:Finset Point} (rare:∀ t∈T,(t∩Z).card ≤ 1)
    (four:∀ t,IsLine A t → (T.biUnion id ∪ t).card ≤ 25)
    (zs:Z.card = 12)
    {l m:Finset Point} (ne:l ≠ m)
    (hl:IsLine A l) (sz:l.card = 6) (many:(users A S l).card = 7)
    (sub:users A S l ⊆ Z) (few:(l∩Z).card ≤ 2)
    (hm:IsLine A m) (sz':m.card = 6) (many':(users A S m).card = 7)
    (sub':users A S m ⊆ Z) (few':(m∩Z).card ≤ 2)
    (lh:∀ t∈T,(t∩l).Nonempty) (mh:∀ t∈T,(t∩m).Nonempty)
    : (T.biUnion id ∪ l ∪ m).card ≤ 29 → False:= by
  intro max
  obtain ⟨a,ha,ca⟩:= trio_extra h cov lines three rare hl sz many sub
  obtain ⟨b,hb,cb⟩:= trio_extra h cov lines three rare hm sz' many' sub'
  have rest {r s d U V:Finset Point} (hd:IsLine A d)
      (q:A ⊆ T.biUnion id ∪ d ∪ r ∪ U)
      (q':A ⊆ T.biUnion id ∪ d ∪ s ∪ V)
      (hr:IsLine A r) (hs:IsLine A s)
      (u:U.card = 7) (v:V ⊆ Z) (small:(r∩Z).card ≤ 2):r = s:= by
    by_contra dif
    have meet:= hr.overlap hs dif
    have c:= four d hd
    have all:A ⊆ T.biUnion id ∪ d ∪ (r∩s) ∪ (r∩Z) ∪ U:= by
      intro p hp
      have f:= q hp
      have g:= q' hp
      have k:p∈V → p∈Z:= fun z => v z
      simp only [mem_union,mem_inter] at f g ⊢
      tauto
    have c1:= (card_le_card all).trans (card_union_le _ _)
    have c2:= card_union_le (T.biUnion id ∪ d ∪ (r∩s)) (r∩Z)
    have c3:= card_union_le (T.biUnion id ∪ d) (r∩s)
    rw [h.1] at c1
    omega
  have ab:a ≠ b:= by
    intro e
    subst b
    exact ne (rest ha ca cb hl hm many sub' few)
  have casesplit:a = m ∨ b = l:= by
    by_contra! no
    exact ext_trio_outside h three lines zs four ne hl hm sz sz' ha hb ca cb many many'
      sub sub' few lh mh no.1 no.2 ab
  have bm:b = l:= by
    rcases casesplit with e|e
    · subst a
      rw [union_right_comm (T.biUnion id) b m] at cb
      exact (rest hm ca cb hl hb many sub' few).symm
    · exact e
  subst b
  rw [union_right_comm (T.biUnion id) a l] at ca
  have am:= (rest hl cb ca hm ha many' sub few').symm
  subst a
  let D:= T.biUnion id ∪ l ∪ m
  have full {U:Finset Point} (eq:A ⊆ D ∪ U) (size:U.card = 7) :
      U = A \ D:= by
    have use:A \ D ⊆ U:= by
      intro x hx
      obtain ⟨xa,xd⟩:= mem_sdiff.mp hx
      exact (mem_union.mp (eq xa)).resolve_left xd
    have s:= card_sdiff_add_card_inter A D
    have t:= card_le_card (inter_subset_right:A∩D ⊆ D)
    apply Eq.symm
    apply eq_of_subset_of_card_le use
    change D.card ≤ 29 at max
    rw [h.1] at s
    omega
  have el:= full ca many
  have em:= full cb many'
  have total:= (card_le_card ca).trans (card_union_le _ _)
  rw [h.1] at total
  have large:∃ t∈T,6 ≤ (t \ (l ∪ m)).card:= by
    by_contra! small
    have top:∀ t∈T,(t \ (l ∪ m)).card ≤ 5:= fun t ht => Nat.le_of_lt_succ (small t ht)
    have low:= (card_biUnion_le (s:= T) (t:= fun t => t \ (l ∪ m))).trans (sum_le_sum top)
    rw [sum_const,smul_eq_mul,three] at low
    have bound:D ⊆ (T.biUnion fun t => t \ (l ∪ m)) ∪ (l ∪ m):= by
      intro p hp
      by_cases o:p∈l ∪ m
      · exact mem_union_right _ o
      have v:p∈T.biUnion id:= by
        unfold D at hp
        simp only [mem_union] at o hp
        tauto
      obtain ⟨t,ht,pt⟩:= mem_biUnion.mp v
      exact mem_union_left _ (mem_biUnion.mpr ⟨t,ht,mem_sdiff.mpr ⟨pt,o⟩⟩)
    have z:= (card_le_card bound).trans (card_union_le _ _)
    have u:= card_union_le l m
    unfold D at z
    omega
  obtain ⟨t,ht,rich⟩:= large
  obtain ⟨tl,ts⟩:= lines t ht
  have nt:t ≠ l:= by intro e; rw [e,sz] at ts; contradiction
  have nm:t ≠ m:= by intro e; rw [e,sz'] at ts; contradiction
  have shared:∀ x∈users A S l,({t,l,m}:Finset _) ⊆ S x:= by
    intro x hx
    obtain ⟨xa,xl⟩:= mem_filter.mp hx
    have xm:= (mem_filter.mp (show x∈users A S m by rwa [em,← el])).2
    have xd:= (mem_sdiff.mp (show x∈A \ D by rwa [← el])).2
    have xt:x ∉ t:= fun e => xd (mem_union_left _ (mem_union_left _
      (mem_biUnion.mpr ⟨t,ht,e⟩)))
    obtain ⟨card,linesX,cover⟩:= cov x xa
    have xt':t∈S x:= by
      by_contra miss
      let F:= ((S x).erase l).erase m
      have count:F.card = 5:= by
        unfold F
        rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ne,xm⟩),card_erase_of_mem xl,card]
      have bound:t \ (l ∪ m) ⊆ F.biUnion fun r => t∩r:= by
        intro p hp
        obtain ⟨pt,o⟩:= mem_sdiff.mp hp
        have z:p∈(S x).biUnion id:= by
          rw [cover]
          exact mem_erase.mpr ⟨fun e => xt (e ▸ pt),tl.sub pt⟩
        obtain ⟨r,hr,pr⟩:= mem_biUnion.mp z
        have rm:r ≠ m:= by rintro rfl; exact o (mem_union_right _ pr)
        have rl:r ≠ l:= by rintro rfl; exact o (mem_union_left _ pr)
        exact mem_biUnion.mpr ⟨r,mem_erase.mpr ⟨rm,mem_erase.mpr ⟨rl,hr⟩⟩,mem_inter.mpr ⟨pt,pr⟩⟩
      have lim:∀ r∈F,(t∩r).card ≤ 1:= by
        intro r hr
        have h':= mem_of_mem_erase (mem_of_mem_erase hr)
        exact tl.overlap (linesX r h') (fun e => miss (e ▸ h'))
      have u:= ((card_le_card bound).trans card_biUnion_le).trans (sum_le_sum lim)
      rw [sum_const,smul_eq_mul,count] at u
      omega
    exact insert_subset_iff.mpr ⟨xt',insert_subset_iff.mpr ⟨xl,singleton_subset_iff.mpr xm⟩⟩
  obtain ⟨W,_,_,sizes,_,u⟩:= excess_union h cov (by omega) (by omega)
    (show l∈({t,l,m}:Finset _) by simp) (by simp [nt,nm,ne,sz]) shared
    (by omega) (by rw [sz,many]; decide)
  have:W.card = 3 ∨ W.card = 4:= by omega
  rcases this with e|e <;> rw [many,e] at u <;> contradiction
end OMA.S_g_gasca_maeztu_7
end
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z U l:Finset Point} {T:Finset (Finset Point)}
    {G:Finset (Finset (Finset Point))}
    {S:Point → Finset (Finset Point)}
theorem ext_three (g:G.card = 4)
    (sep:∀ D∈G,∀ E∈G,D ≠ E → Disjoint D E)
    (member:l∈G.biUnion id):(G.filter fun R => l ∉ R).card = 3:= by
  obtain ⟨R,hr,lr⟩:= mem_biUnion.mp member
  have eq:G.filter (fun Q => l ∉ Q) = G.erase R:= by
    ext Q
    simp only [mem_filter,mem_erase]
    constructor
    · rintro ⟨h,n⟩
      exact ⟨by rintro rfl;exact n lr,h⟩
    · rintro ⟨ne,h⟩
      exact ⟨h,fun hl => disjoint_left.mp (sep Q h R hr ne) hl lr⟩
  rw [eq,card_erase_of_mem hr,g]
theorem ext_core_unique (gc:IsGC 7 A) (cap:Capped A 7)
    (flat:∀ a b c,IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (low:∀ D:Finset (Finset Point),(∀ t∈D,IsLine A t) → D.card ≤ 4 →
      (D.biUnion id).card ≤ 25)
    (cov:∀ x∈A,IsCover A x (S x))
    (g:G.card = 4)
    (fam:∀ R,R∈G ↔ (∀ a∈R,IsLine A a)∧R.card = 5∧(R.biUnion id).card = 30)
    (sep:∀ D∈G,∀ E∈G,D ≠ E →
      Disjoint D E∧Disjoint (A \ D.biUnion id) (A \ E.biUnion id))
    (force:∀ D∈G,∀ x∈A \ D.biUnion id,D ⊆ S x)
    (core:Z = A \ G.biUnion (fun R => A \ R.biUnion id)) (zs:Z.card = 12)
    (lim:∀ t,IsLine A t → (t∩Z).card +
      (G.filter fun R => t ∉ R).card * (t.card - 5) ≤ t.card)
    (incl:T ⊆ G.biUnion id)
    (lines:∀ t∈T,IsLine A t∧t.card = 7) (three:T.card = 3)
    {E:Finset (Finset Point)}
    (extra:∀ l∈E,IsLine A l∧l.card = 6∧l ∉ G.biUnion id∧7 ≤ (users A S l∩Z).card) :
    E.card ≤ 1:= by
  have rare (t) (ht:t∈T):(t∩Z).card ≤ 1:= by
    have n:= lim t (lines t ht).1
    rw [ext_three g (fun R hr Q hq ne => (sep R hr Q hq ne).1) (incl ht),(lines t ht).2] at n
    omega
  have all (l) (he:l∈E) :
      (users A S l).card = 7∧users A S l ⊆ Z∧(l∩Z).card ≤ 2 ∧
      ∀ t∈T,(t∩l).Nonempty:= by
    obtain ⟨hl,sz,out,many⟩:= extra l he
    have max:= Demand.ext_six_cap gc cap low cov hl sz
    have hi:= card_le_card (inter_subset_left:users A S l∩Z ⊆ users A S l)
    have us:(users A S l).card = 7:= by omega
    have uz:users A S l ⊆ Z:= inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (by omega))
    refine ⟨us,uz,?_,?_⟩
    · have no (R) (hr:R∈G):l ∉ R:= fun h => out (mem_biUnion.mpr ⟨R,hr,h⟩)
      have n:= lim l hl
      rw [filter_eq_self.mpr no,g,sz] at n
      omega
    intro t ht
    by_contra no
    have dis:Disjoint t l:= disjoint_left.mpr fun x xt xl => no ⟨x,mem_inter.mpr ⟨xt,xl⟩⟩
    obtain ⟨tl,ts⟩:= lines t ht
    have shared:= ext_share_except tl ts cov dis
    obtain ⟨R,hr,tr⟩:= mem_biUnion.mp (incl ht)
    have use:A \ R.biUnion id ⊆ users A S t:= fun x hx =>
      mem_filter.mpr ⟨(mem_sdiff.mp hx).1,force R hr x hx tr⟩
    have dj:Disjoint (A \ R.biUnion id) (users A S l \ t):= by
      apply disjoint_left.mpr
      intro x hx xu
      have z:= uz (mem_sdiff.mp xu).1
      rw [core] at z
      exact (mem_sdiff.mp z).2 (mem_biUnion.mpr ⟨R,hr,hx⟩)
    have top:= card_le_card (union_subset use shared)
    have sub:R.biUnion id ⊆ A:= biUnion_subset.mpr fun r h => (((fam R).mp hr).1 r h).sub
    rw [card_union_of_disjoint dj,card_sdiff_of_subset sub,gc.1,((fam R).mp hr).2.2] at top
    have rt:= (card_le_card (inter_subset_inter (Subset.refl t) uz)).trans (rare t ht)
    rw [inter_comm] at rt
    have count:= card_sdiff_add_card_inter (users A S l) t
    have cap':= grid_seven gc cap flat cov tl ts
    omega
  have four (t) (ht:IsLine A t):(T.biUnion id ∪ t).card ≤ 25:= by
    have n:= card_insert_le t T
    have z:= low (insert t T) (by
      intro r hr
      rcases mem_insert.mp hr with rfl|hr
      · exact ht
      exact (lines r hr).1) (by omega)
    rwa [biUnion_insert,id_eq,union_comm] at z
  apply card_le_one.mpr
  intro l he m hm
  by_contra ne
  obtain ⟨ll,ls,lo,_⟩:= extra l he
  obtain ⟨ml,ms,mo,_⟩:= extra m hm
  obtain ⟨lu,lz,lf,lh⟩:= all l he
  obtain ⟨mu,mz,mf,mh⟩:= all m hm
  refine ext_trio_pair gc cov lines three rare four zs ne ll ls lu lz lf ml ms mu mz mf lh mh ?_
  let D:= insert m (insert l T)
  have count:D.card = 5:= by
    have lt:l ∉ T:= fun h => lo (incl h)
    have mt:m ∉ T:= fun h => mo (incl h)
    unfold D
    rw [card_insert_of_notMem (show m ∉ insert l T by simp [Ne.symm ne,mt]),
      card_insert_of_notMem lt,three]
  have dl (t) (ht:t∈D):IsLine A t:= by
    rcases mem_insert.mp ht with rfl|ht
    · exact ml
    rcases mem_insert.mp ht with rfl|ht
    · exact ll
    exact (lines t ht).1
  have notfull:(D.biUnion id).card ≠ 30:= by
    intro eq
    exact mo (mem_biUnion.mpr ⟨D,(fam D).mpr ⟨dl,count,eq⟩,mem_insert_self ..⟩)
  have n:= union_lines_capacity gc (by omega:D.card ≤ 7) dl
  rw [count] at n
  unfold tri at n
  have le:(D.biUnion id).card ≤ 29:= by omega
  have eq:D.biUnion id = T.biUnion id ∪ l ∪ m:= by
    unfold D
    rw [biUnion_insert,biUnion_insert,id_eq,id_eq,union_comm m,union_comm l]
  rwa [eq] at le
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point → Finset (Finset Point)}
noncomputable def w15_sc (Z:Finset Point) (S:Point → Finset (Finset Point))
    (C:Finset (Finset Point)) (t:Finset Point) :=
  (Z.filter fun x => t∈S x).card + (Z.filter fun x => LowMiss (S x) C t).card
theorem w15_single (ct:(C.filter fun l => Disjoint t l).card + (t∩Z).card ≤ 2)
    (unique:∀ l∈C,l.card ≠ 7 → (Z.filter fun x => l∈S x).card ≤ 1)
    (quiet:∀ l∈C,l.card = 5 → (Z.filter fun x => l∈S x).card = 0)
    (use:¬few_free C t → (Z.filter fun x => t∈S x).card ≤ 4)
    (six:(Z.filter fun x => t∈S x).card ≤ 7) :
    let e:= if 7 ≤ (Z.filter fun x => t∈S x).card then 1 else 0
    w15_sc Z S C t ≤ 8 + e ∧
    (∀ b∈C,b.card = 5 → b ⊆ Z → w15_sc Z S C t ≤ 8) ∧
    ((∃ x∈Z,(S x∩C).card = 0∧t∈S x) →
      ∀ b∈C,b.card = 5 → w15_sc Z S C t ≤ 7 + e + (t∩(b \ Z)).card):= by
  intro e
  let N:= C.filter fun l => Disjoint t l
  let M:= Z.filter fun x => LowMiss (S x) C t
  let V:= Z.filter fun x => t∈S x
  change N.card + (t∩Z).card ≤ 2 at ct
  change V.card ≤ 7 at six
  have hi:V.card ≤ 6 + e:= by unfold e; unfold V at *;split <;>omega
  by_cases ft:few_free C t
  · have pay (l) (hl:l∈N):(Z.filter fun x => l∈S x).card ≤ 1 :=
      unique l (mem_filter.mp hl).1 (fun seven => ft ⟨l,(mem_filter.mp hl).1,seven,(mem_filter.mp hl).2.symm⟩)
    have sub:M ⊆ N.biUnion (fun l => Z.filter fun x => l∈S x):= by
      intro x hx
      obtain ⟨xz,_,l,hl,dis⟩:= mem_filter.mp hx
      exact mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨(mem_inter.mp hl).2,dis.symm⟩,
        mem_filter.mpr ⟨xz,(mem_inter.mp hl).1⟩⟩
    have bound:= (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum pay))
    rw [sum_const,smul_eq_mul,mul_one] at bound
    have c (b) (bc:b∈C) (sb:b.card = 5):M.card ≤ 1 + (t∩(b \ Z)).card:= by
      by_cases d:Disjoint t b
      · have inc:M ⊆ (N.erase b).biUnion (fun l => Z.filter fun x => l∈S x):= by
          intro x hx
          obtain ⟨l,ln,lx⟩:= mem_biUnion.mp (sub hx)
          have n:l ≠ b:= by
            rintro rfl
            have:= card_pos.mpr ⟨x,lx⟩
            have:= quiet l bc sb
            omega
          exact mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨n,ln⟩,lx⟩
        have u:= (card_le_card inc).trans (card_biUnion_le.trans (sum_le_sum (fun l h => pay l (mem_of_mem_erase h))))
        rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem (show b∈N from mem_filter.mpr ⟨bc,d⟩)] at u
        omega
      obtain ⟨p,hp⟩:= not_disjoint_iff_nonempty_inter.mp d
      obtain ⟨pt,pb⟩:= mem_inter.mp hp
      by_cases pz:p∈Z
      · have:0 < (t∩Z).card:= card_pos.mpr ⟨p,mem_inter.mpr ⟨pt,pz⟩⟩
        omega
      have:0 < (t∩(b \ Z)).card:= card_pos.mpr ⟨p,mem_inter.mpr ⟨pt,mem_sdiff.mpr ⟨pb,pz⟩⟩⟩
      omega
    have eq:w15_sc Z S C t = V.card + M.card:= rfl
    refine ⟨by omega,?_,?_⟩
    · intro b bc sb bz
      have:= c b bc sb
      rw [sdiff_eq_empty_iff_subset.mpr bz,inter_empty,card_empty] at this
      omega
    intro _ b bc sb
    have:= c b bc sb
    omega
  have sub:M ⊆ V:= fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩
  have le:= card_le_card sub
  have u:V.card ≤ 4:= use ft
  have eq:w15_sc Z S C t = V.card + M.card:= rfl
  refine ⟨by omega,fun _ _ _ _ => by omega,?_⟩
  rintro ⟨x,xz,c,tx⟩ b _ _
  have hx:x∈V:= mem_filter.mpr ⟨xz,tx⟩
  have n:x ∉ M:= by
    intro xm
    obtain ⟨_,a,ha,_⟩:= (mem_filter.mp xm).2
    have:= card_pos.mpr ⟨a,ha⟩
    omega
  have:= card_lt_card (show M ⊂ V from ⟨sub,fun m => n (m hx)⟩)
  omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z K a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point → Finset (Finset Point)}
def w16_charge (B C:Finset (Finset Point)) (flag:Prop) (t:Finset Point):Prop :=
  t∈B∧(flag ∨ FewCharge B C t)
theorem w16_anchor (cap:Capped A 7)
    (sz:∀ l∈E,l.card = 6) (nf:∀ l∈F,l.card = 5)
    (short:∀ l,IsLine A l → l ∉ C → l ∉ E → l ∉ F → l.card ≤ 4)
    (lines:∀ l∈B,IsLine A l) {flag:Prop} (seven:flag ∨ a.card = 7)
    (ha:a∈B∩C) (ar:a∈R) (sub:R ⊆ C)
    (meet:∀ b∈B∩C,b ∉ R → (a∩b).Nonempty) :
    (B.biUnion id).card ≤ 4 * B.card + (B∩C).card + (B∩R).card + (B∩C.filter (fun l => l.card = 7)).card +
      (B∩E).card + low_miss B C E + (F.filter (w16_charge B C flag)).card:= by
  let H:= F.filter (w16_charge B C flag)
  let D:= E.filter (LowMiss B C)
  have hsub:B.biUnion id ⊆ a ∪ B.biUnion (fun l => l \ a):= by
    intro y hy
    obtain ⟨l,hl,yl⟩:= mem_biUnion.mp hy
    by_cases ya:y∈a
    · exact mem_union_left _ ya
    · exact mem_union_right _ (mem_biUnion.mpr ⟨l,hl,mem_sdiff.mpr ⟨yl,ya⟩⟩)
  have size:= (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  have each (l) (hl:l∈B) :
      (l \ a).card + (if l = a then a.card else 0) ≤
      4 + (if l∈C then 1 else 0) + (if l∈R then 1 else 0) +
        (if l∈C.filter (fun t => t.card = 7) then 1 else 0) +
        (if l∈E then 1 else 0) + (if l∈D then 1 else 0) + (if l∈H then 1 else 0):= by
    have top:= (lines l hl).le cap
    have v:= card_sdiff_add_card_inter l a
    by_cases c:l∈C
    · simp only [mem_filter,c,true_and,if_true]
      have weight:l.card ≤ 6 + (if l.card = 7 then 1 else 0):= by split <;> omega
      by_cases la:l = a
      · subst l
        rw [sdiff_eq_empty_iff_subset.mpr (Subset.refl a),card_empty,if_pos rfl,if_pos ar]
        omega
      rw [if_neg la]
      by_cases lr:l∈R
      · rw [if_pos lr]; omega
      rw [if_neg lr]
      have k:= card_pos.mpr (meet l (mem_inter.mpr ⟨hl,c⟩) lr)
      rw [inter_comm] at v
      omega
    have la:l ≠ a:= fun h => c (h.symm ▸ sub ar)
    rw [if_neg la]
    by_cases e:l∈E
    · rw [if_pos e]
      rw [sz l e] at v
      by_cases d:Disjoint a l
      · rw [if_pos (show l∈D from mem_filter.mpr ⟨e,hl,a,ha,d⟩)]; omega
      have k:= card_pos.mpr (not_disjoint_iff_nonempty_inter.mp d)
      rw [inter_comm] at v
      omega
    by_cases w:l∈F
    · rw [nf l w] at v
      by_cases d:Disjoint a l
      · have k:l∈H:= mem_filter.mpr ⟨w,hl,seven.imp_right (fun sa => ⟨hl,a,ha,sa,d⟩)⟩
        rw [if_pos k]; omega
      have k:= card_pos.mpr (not_disjoint_iff_nonempty_inter.mp d)
      rw [inter_comm] at v
      omega
    have:= short l (lines l hl) c e w
    omega
  have agg:= sum_le_sum each
  simp only [sum_add_distrib,sum_ite_eq',if_pos (mem_inter.mp ha).1,← sum_filter,
    filter_mem_eq_inter,sum_const,smul_eq_mul,mul_one] at agg
  have d:(B∩D).card ≤ low_miss B C E:= card_le_card inter_subset_right
  have e:(B∩H).card ≤ (F.filter (w16_charge B C flag)).card:= card_le_card inter_subset_right
  omega
theorem w16_active (gc:IsGC 7 A) (cap:Capped A 7)
    (fam:∀ R∈G,DenseFamily A R)
    (sep:∀ R∈G,∀ Q∈G,R ≠ Q → Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core:∀ R∈G,Z ⊆ R.biUnion id)
    (sz:∀ l∈E,l.card = 6) (nf:∀ l∈F,l.card = 5)
    (short:∀ l,IsLine A l → l ∉ G.biUnion id → l ∉ E → l ∉ F → l.card ≤ 4)
    (xz:x∈Z) (cov:IsCover A x B)
    (thin:∀ R∈G,(B∩R).card ≤ 2)
    {W:Finset (Finset Point)} (wb:W ⊆ B)
    {flag:Prop} (yes:∃ a∈W∩G.biUnion id,flag ∨ a.card = 7) :
    let C:= G.biUnion id
    (W.biUnion id).card ≤ 4 * W.card + 1 +
      (B∩C).card + (if ∃ R∈G,(B∩R).card = 2 then 1 else 0) +
      (B∩C.filter (fun l => l.card = 7)).card +
      (B∩E).card + low_miss B C E + (F.filter (w16_charge B C flag)).card:= by
  intro C
  obtain ⟨a,ha,n⟩:= yes
  obtain ⟨R,hr,ar⟩:= mem_biUnion.mp (mem_inter.mp ha).2
  have sub:R ⊆ C:= fun l hl => mem_biUnion.mpr ⟨R,hr,hl⟩
  have meet (b) (hb:b∈W∩C) (br:b ∉ R):(a∩b).Nonempty:= by
    obtain ⟨Q,hq,bq⟩:= mem_biUnion.mp (mem_inter.mp hb).2
    have ne:R ≠ Q:= fun h => br (h.symm ▸ bq)
    obtain ⟨dis,off⟩:= sep R hr Q hq ne
    have full:= poly_full_row gc (fam R hr) (fam Q hq) dis off ar (core R hr xz) (core Q hq xz)
      cov (wb (mem_inter.mp ha).1)
    exact card_pos.mp (by rw [poly_row_meets (fam R hr) (fam Q hq) dis ar full.1 bq]; decide)
  have p:= w16_anchor cap sz nf short (fun l h => cov.2.1 l (wb h)) n ha ar sub meet
  have mon (Q:Finset (Finset Point)):(W∩Q).card ≤ (B∩Q).card :=
    card_le_card (inter_subset_inter wb Subset.rfl)
  have hC:= mon C
  have hE:= mon E
  have hL:= mon (C.filter fun l => l.card = 7)
  have hR:= mon R
  have hM:low_miss W C E ≤ low_miss B C E:= by
    refine card_le_card ?_
    intro t ht
    obtain ⟨te,tw,l,hl,d⟩:= mem_filter.mp ht
    exact mem_filter.mpr ⟨te,wb tw,l,inter_subset_inter wb Subset.rfl hl,d⟩
  have hF:(F.filter (w16_charge W C flag)).card ≤ (F.filter (w16_charge B C flag)).card:= by
    refine card_le_card ?_
    intro t ht
    obtain ⟨tf,tw,fl⟩:= mem_filter.mp ht
    refine mem_filter.mpr ⟨tf,wb tw,fl.imp_right ?_⟩
    rintro ⟨_,l,hl,k,d⟩
    exact ⟨wb tw,l,inter_subset_inter wb Subset.rfl hl,k,d⟩
  have:= thin R hr
  change (W.biUnion id).card ≤ 4 * W.card + (W∩C).card + (W∩R).card +
    (W∩C.filter (fun l => l.card = 7)).card +
    (W∩E).card + low_miss W C E + (F.filter (w16_charge W C flag)).card at p
  split
  · omega
  · rename_i no
    have:(B∩R).card ≠ 2:= fun eq => no ⟨R,hr,eq⟩
    omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F:Finset (Finset Point)}
theorem w16_fixed (gc:IsGC 7 A) (cap:Capped A 7)
    (fam:∀ R∈G,DenseFamily A R)
    (sep:∀ R∈G,∀ Q∈G,R ≠ Q → Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core:∀ R∈G,Z ⊆ R.biUnion id)
    (sz:∀ l∈E,l.card = 6) (nf:∀ l∈F,l.card = 5)
    (short:∀ l,IsLine A l → l ∉ G.biUnion id → l ∉ E → l ∉ F → l.card ≤ 4)
    (xz:x∈Z) (cov:IsCover A x B)
    (thin:∀ R∈G,(B∩R).card ≤ 2)
    {W:Finset (Finset Point)} (wb:W ⊆ B) (mx:MaxUnion A W) (n:W.card = 6)
    (small:2*E.card + F.card ≤ 8) :
    let C:= G.biUnion id
    8 ≤ (B∩C).card + (if ∃ R∈G,(B∩R).card = 2 then 1 else 0) +
      (B∩C.filter (fun l => l.card = 7)).card +
      (B∩E).card + low_miss B C E + (B∩F).card:= by
  intro C
  have h:(W.biUnion id).card = 33:= by
    have h:= mx.2
    rw [n] at h
    unfold tri at h
    omega
  by_cases some:(W∩C).Nonempty
  · obtain ⟨a,ha⟩:= some
    have price:= w16_active gc cap fam sep core sz nf short xz cov thin wb ⟨a,ha,Or.inl trivial⟩
    change (W.biUnion id).card ≤ 4 * W.card + 1 +
      (B∩C).card + (if ∃ R∈G,(B∩R).card = 2 then 1 else 0) +
      (B∩C.filter (fun l => l.card = 7)).card +
      (B∩E).card + low_miss B C E + (F.filter (w16_charge B C True)).card at price
    have u:(F.filter (w16_charge B C True)).card ≤ (B∩F).card:= by
      refine card_le_card ?_
      intro l hl
      exact mem_inter.mpr ⟨(mem_filter.mp hl).2.1,(mem_filter.mp hl).1⟩
    omega
  have row (l) (hl:l∈W) :
      l.card ≤ 4 + 2*(if l∈E then 1 else 0) + (if l∈F then 1 else 0):= by
    by_cases k:l∈E
    · rw [sz l k,if_pos k]; omega
    by_cases j:l∈F
    · rw [nf l j,if_pos j]; omega
    have out:l ∉ C:= fun lc => some ⟨l,mem_inter.mpr ⟨hl,lc⟩⟩
    have:= short l (mx.1 l hl) out k j
    omega
  have n':= card_biUnion_le.trans (sum_le_sum row)
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,mul_one,n] at n'
  change (W.biUnion id).card ≤ 6 * 4 + 2 * (W∩E).card + (W∩F).card at n'
  have i:(W∩E).card ≤ E.card:= card_le_card inter_subset_right
  have j:(W∩F).card ≤ F.card:= card_le_card inter_subset_right
  omega
open Residual
theorem w16_pair {y:Point} {R:Finset (Finset Point)}
    (gc:IsGC 7 A) (sz:∀ l∈E,l.card = 6) (two:E.card ≤ 2)
    (xa:x∈A) (ya:y∈A) (xy:x ≠ y)
    (cx:IsCover A x R) (cy:IsCover A y B)
    (sizes:∀ l∈R∩B,l ∉ E → l.card ≤ 5) :
    (R∩B).card ≤ 2:= by
  let D:= R∩B
  have row (l) (hl:l∈D):l.card ≤ 5 + (if l∈E then 1 else 0):= by
    split
    · rename_i h; rw [sz l h]
    · rename_i h; exact sizes l hl h
  have upper:(D.biUnion id).card ≤ D.card * 5 + (D∩E).card:= by
    have s:= sum_le_sum row
    rw [sum_add_distrib,sum_const,smul_eq_mul,← card_filter,filter_mem_eq_inter] at s
    exact card_biUnion_le.trans s
  have funion:= intersection_cost gc xa ya xy cx cy
  change 34 ≤ (D.biUnion id).card + (7-D.card)*(7-D.card) at funion
  have nd:D.card ≤ 6:= common_factor_count xa xy cx cy
  have ez:(D∩E).card ≤ 2:= (card_le_card inter_subset_right).trans two
  change D.card ≤ 2
  generalize D.card = d at funion upper nd ⊢
  interval_cases d <;> omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F:Finset (Finset Point)}
    {S:Point → Finset (Finset Point)}
theorem w16_point (gc:IsGC 7 A) (cap:Capped A 7)
    (fam:∀ R∈G,DenseFamily A R)
    (sep:∀ R∈G,∀ Q∈G,R ≠ Q → Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core:∀ R∈G,Z ⊆ R.biUnion id)
    (sz:∀ l∈E,l.card = 6) (nf:∀ l∈F,l.card = 5)
    (short:∀ l,IsLine A l → l ∉ G.biUnion id → l ∉ E → l ∉ F → l.card ≤ 4)
    (xa:x∈A) (xz:x∈Z) (cov:IsCover A x B)
    (thin:∀ R∈G,(B∩R).card ≤ 2)
    (act:(B∩G.biUnion id).Nonempty) :
    let C:= G.biUnion id
    let L:= C.filter fun t => t.card = 7
    6 ≤ (B∩C).card + (if ∃ R∈G,(B∩R).card = 2 then 1 else 0) +
      (B∩L).card + (B∩E).card + low_miss B C E +
      (F.filter (w16_charge B C ((B∩L).card = 0))).card:= by
  intro C L
  have yes:∃ t∈B∩C,(B∩L).card = 0 ∨ t.card = 7:= by
    rcases eq_zero_or_pos (B∩L).card with z|nz
    · obtain ⟨a,ha⟩:= act
      exact ⟨a,ha,Or.inl z⟩
    obtain ⟨a,ha⟩:= card_pos.mp nz
    obtain ⟨ab,al⟩:= mem_inter.mp ha
    exact ⟨a,mem_inter.mpr ⟨ab,(mem_filter.mp al).1⟩,Or.inr (mem_filter.mp al).2⟩
  have k:= w16_active gc cap fam sep core sz nf short xz cov thin (Subset.refl B) yes
  change (B.biUnion id).card ≤ 4 * B.card + 1 + (B∩C).card +
    (if ∃ R∈G,(B∩R).card = 2 then 1 else 0) + (B∩L).card + (B∩E).card +
    low_miss B C E + (F.filter (w16_charge B C ((B∩L).card = 0))).card at k
  rw [cov.2.2,card_erase_of_mem xa,gc.1,cov.1] at k
  omega
theorem w16_scores
    (ne:E.card = 2)
    (fee:∀ t∈E,(C.filter fun l => Disjoint t l).card + (t∩Z).card ≤ 2)
    (unique:∀ l∈C,l.card ≠ 7 → (Z.filter fun x => l∈S x).card ≤ 1)
    (quiet:∀ l∈C,l.card = 5 → (Z.filter fun x => l∈S x).card = 0)
    (use:∀ t∈E,¬few_free C t → (Z.filter fun x => t∈S x).card ≤ 4)
    (six:∀ t∈E,(Z.filter fun x => t∈S x).card ≤ 7)
    (high:(E.filter fun t => 7 ≤ (Z.filter fun x => t∈S x).card).card ≤ 1) :
    (∑ x∈Z,(S x∩E).card) + (∑ x∈Z,low_miss (S x) C E) ≤ 17:= by
  have eq:(∑ x∈Z,(S x∩E).card) + (∑ x∈Z,low_miss (S x) C E) = ∑ t∈E,w15_sc Z S C t:= by
    have eq' (x):(S x∩E).card = ∑ t∈E,if t∈S x then 1 else 0:= by
      rw [← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,smul_eq_mul,mul_one]
    unfold w15_sc low_miss
    rw [sum_congr rfl (fun x _ => eq' x),sum_comm,sum_add_distrib]
    simp only [card_filter]
    rw [sum_comm (s:= Z) (t:= E)]
  rw [eq]
  have row (t) (ht:t∈E):= w15_single (fee t ht) unique quiet (use t ht) (six t ht)
  have p:= sum_le_sum (fun t ht => (row t ht).1)
  rw [sum_add_distrib,sum_const,smul_eq_mul,ne,←card_filter] at p
  omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z:Finset Point} {C E F:Finset (Finset Point)}
    {S:Point → Finset (Finset Point)}
theorem w16_triple (Y:Finset Point)
    (small:Y.card ≤ 5)
    (full:∀ t∈F,4 ≤ (Y.filter fun x => t∈S x).card)
    (pair:∀ x∈Y,∀ y∈Y,x ≠ y → (S x∩S y).card ≤ 2) :
    F.card ≤ 2:= by
  by_contra! n
  obtain ⟨D,df,k⟩:= exists_subset_card_eq (show 3 ≤ F.card by omega)
  let M:= fun t => Y \ Y.filter (fun x => t∈S x)
  have row (t) (ht:t∈D):(M t).card + 4 ≤ Y.card:= by
    unfold M
    rw [card_sdiff_of_subset (filter_subset ..)]
    have:= full t (df ht)
    have:(Y.filter fun x => t∈S x).card ≤ Y.card:= card_le_card (filter_subset ..)
    omega
  have con:= sum_le_sum row
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,k] at con
  have count:(D.biUnion M).card ≤ ∑ t∈D,(M t).card:= card_biUnion_le
  have loss:= card_sdiff_add_card_inter Y (D.biUnion M)
  have lost:(Y∩D.biUnion M).card ≤ (D.biUnion M).card:= card_le_card inter_subset_right
  have two:1 < (Y \ D.biUnion M).card:= by omega
  obtain ⟨x,hx,y,hy,xy⟩:= one_lt_card.mp two
  have hit (z) (hz:z∈Y \ D.biUnion M) (t) (ht:t∈D):t∈S z:= by
    obtain ⟨zy,n⟩:= mem_sdiff.mp hz
    by_contra miss
    exact n (mem_biUnion.mpr ⟨t,ht,mem_sdiff.mpr ⟨zy,fun h => miss (mem_filter.mp h).2⟩⟩)
  have all:D ⊆ S x∩S y:= fun t ht => mem_inter.mpr ⟨hit x hx t ht,hit y hy t ht⟩
  have:= (card_le_card all).trans (pair x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 xy)
  omega
theorem w16_total (Y:Finset Point)
    (sz:F.card = 4)
    (p:Y.card ≤ 5)
    (pair:∀ x∈Y,∀ y∈Y,x ≠ y → (S x∩S y).card ≤ 2)
    (r:Finset Point → ℕ)
    (cost:∀ t∈F,r t ≤ 4∧(4 ≤ r t → 4 ≤ (Y.filter fun x => t∈S x).card)) :
    (∑ t∈F,r t) ≤ 14∧(13 ≤ ∑ t∈F,r t → 4 ≤ Y.card):= by
  let K:= F.filter (fun t => 4 ≤ r t)
  have h (t) (ht:t∈K):= (cost t (mem_filter.mp ht).1).2 (mem_filter.mp ht).2
  have k:= w16_triple Y p h pair
  have row (t) (ht:t∈F):r t ≤ 3 + if 4 ≤ r t then 1 else 0:= by
    have:= (cost t ht).1
    split <;> omega
  have s:= sum_le_sum row
  rw [sum_add_distrib,sum_const,smul_eq_mul,sz,← card_filter] at s
  change (∑ t∈F,r t) ≤ 4*3 + K.card at s
  refine ⟨by omega,?_⟩
  intro high
  obtain ⟨t,ht⟩:= card_pos.mp (show 0 < K.card by omega)
  exact (h t ht).trans (card_le_card (filter_subset ..))
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
set_option maxHeartbeats 4200000 in
theorem w16_no_two_four :
  let P:=Finset (ℝ × ℝ)
  ∀ X:P,IsGC 7 X →
    let ln:=fun Y l:P => ∃ u:ℝ × ℝ × ℝ,
      (u.1≠0 ∨ u.2.1≠0)∧l=Y.filter fun p => u.1*p.1+u.2.1*p.2+u.2.2=0
    (∀ l,ln X l→l.card≤7) →
    (∀ a b c,ln X a→ln X b→ln X c→a.card=7→b.card=7→c.card=7 →
      Disjoint a b→Disjoint a c→¬ Disjoint b c) →
    (∀ D:Finset P,(∀ l∈D,ln X l)→D.card≤4→(D.biUnion id).card≤25) →
    let M:=fun R:Finset P => X \ R.biUnion id
    ∀ G:Finset (Finset P),G.card=4 →
    (∀ R,R∈G ↔ (∀ l∈R,ln X l)∧R.card=5∧(R.biUnion id).card=30) →
    (∀ R∈G,∀ l∈R,5≤(l \ (R.erase l).biUnion id).card) →
    (∀ R∈G,∀ Q∈G,R≠Q→Disjoint R Q∧Disjoint (M R) (M Q)) →
    (∀ R∈G,IsGC 2 (M R)∧(∀ l,ln X l→(l∩M R).card≤3)∧
      (let T:=(M R).powerset.filter fun l => ln (M R) l∧l.card=3
       3≤T.card∧T.card≤4)∧
      ∀ x∈M R,∀ S:Finset P,S.card=7 →
        (∀ l∈S,ln X l)→S.biUnion id=X.erase x→R ⊆ S) →
    let Z:=X \ G.biUnion M
    Z.card=12 →
    (∀ l,ln X l→(l∩Z).card+(G.filter fun R => l∉R).card * (l.card-5)≤l.card) →
    (∀ R∈G,∀ Q∈G,R≠Q →
      (∑ x∈Q.biUnion id,((R.filter fun l => x∈l).card-1)) +
      (∑ x∈R.biUnion id,((Q.filter fun l => x∈l).card-1)) +
      ((R ×ˢ Q).filter fun p => Disjoint p.1 p.2).card=1) →
      (∑ R∈G,∑ l∈R,l.card)≤123 →
    (∀ R∈G,(∑ l∈R,l.card)≤31)→let L:=(G.biUnion id).filter fun l => l.card=7
    (∀ l,ln X l→l.card=7→l∈L) →
    L.card≤5 →
    let S:=fun k => (X.powerset.filter (ln X)).filter fun l => l.card=k
    let E:=fun k => S k \ G.biUnion id
    let e:=(E 6).card
    ((∀ y∈Z,(L.filter fun t => y∈t).card≤2)∧(∀ R∈G,(L∩R).card≤2)) →
    let f:= (E 5).card
    e = 2 → f = 4 → 4 ≤ L.card → False:= by
  intro P X gc ln cap flat low M G g fam priv sep small Z zs lim pair total per L all few
    S E e geometry f zero eight nc
  have hard:= H3Cap.weight22_top X gc cap flat low G g fam priv sep small zs lim pair total per all few geometry.2
  let B:= E 6
  have gg:∀ R∈G,(∀ l∈R,IsLine X l)∧R.card = 5∧(R.biUnion id).card = 30 :=
    fun R hr => (fam R).mp hr
  have dis:= fun R hr Q hq hne => (sep R hr Q hq hne).1
  have apart:= fun R hr Q hq hne => (sep R hr Q hq hne).2
  have el (t) (ht:t∈B):IsLine X t:= (mem_filter.mp (mem_filter.mp (mem_sdiff.mp ht).1).1).2
  have sz (t) (ht:t∈B):t.card = 6:= (mem_filter.mp (mem_sdiff.mp ht).1).2
  have rare (l) (hl:l∈G.biUnion id) (sev:l.card = 7):(l∩Z).card ≤ 1:= by
    obtain ⟨R,hr,lr⟩:= mem_biUnion.mp hl
    have geq:G.filter (fun Q => l ∉ Q) = G.erase R:= by
      ext Q
      rw [mem_filter,mem_erase]
      exact ⟨fun ⟨hq,n⟩ => ⟨fun e => n (e.symm ▸ lr),hq⟩,
        fun ⟨n,hq⟩ => ⟨hq,fun lq => disjoint_left.mp (dis Q hq R hr n) lq lr⟩⟩
    have ub:= lim l ((gg R hr).1 l lr)
    rw [geq,card_erase_of_mem hr,g,sev] at ub
    omega
  have cc:Capped X 7:= fun u p => cap _ ⟨u,p,rfl⟩
  have nf (f) (fe:f∈E 5):f.card = 5:= (mem_filter.mp (mem_sdiff.mp fe).1).2
  have fl (f) (fe:f∈E 5):IsLine X f:= (mem_filter.mp (mem_filter.mp (mem_sdiff.mp fe).1).1).2
  have short (l) (hl:IsLine X l) (hg:l ∉ G.biUnion id) (he:l ∉ B) (no:l ∉ E 5):l.card ≤ 4:= by
    have mem (k) (eq:l.card = k):l∈E k :=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hl.sub,hl⟩,eq⟩,hg⟩
    have n7:l.card ≠ 7:= fun eq => hg (mem_filter.mp (all l hl eq)).1
    have n6:l.card ≠ 6:= fun eq => he (mem 6 eq)
    have n5:l.card ≠ 5:= fun eq => no (mem 5 eq)
    have:= cap l hl
    omega
  have covers (x):∃ V,x∈X → IsCover X x V:= by
    by_cases hx:x∈X
    · obtain ⟨V,hv⟩:= obtain_cover gc hx
      exact ⟨V,fun _ => hv⟩
    exact ⟨∅,fun k => absurd k hx⟩
  choose V cov using covers
  have force (R) (hr:R∈G) (x) (hx:x∈M R):R ⊆ V x:= by
    obtain ⟨s,l,c⟩:= cov x (mem_sdiff.mp hx).1
    exact (small R hr).2.2.2 x hx (V x) s l c
  have sub:Z ⊆ X:= sdiff_subset
  have core (R) (hr:R∈G):Z ⊆ R.biUnion id:= by
    intro x hx
    by_contra n
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨R,hr,mem_sdiff.mpr ⟨sub hx,n⟩⟩)
  have dense (R) (hr:R∈G):DenseFamily X R :=
    ⟨(gg R hr).2.1,(gg R hr).1,(gg R hr).2.2⟩
  have use (t) (te:t∈B) (tm:¬few_free (G.biUnion id) t) :
      (Z.filter fun x => t∈V x).card ≤ 4:= by
    obtain ⟨a,ac,sa,da⟩:= not_not.mp tm
    obtain ⟨R,hr,ar⟩:= mem_biUnion.mp ac
    have out:t ∉ R:= fun tr => (mem_sdiff.mp te).2 (mem_biUnion.mpr ⟨R,hr,tr⟩)
    have k:= (disjoint_external gc cc cov low flat g gg sep force (fun Q hq => (small Q hq).2.1)
      (fun l hl c => (mem_filter.mp (all l hl c)).1) hr (small R hr).1 (per R hr)
      ar sa (core R hr) (rare a (mem_biUnion.mpr ⟨R,hr,ar⟩) sa) out (el t te) da).1
    refine (card_le_card ?_).trans k
    intro x hx
    obtain ⟨xz,xt⟩:= mem_filter.mp hx
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨sub xz,xt⟩,xz⟩
  have transfer (t):(Z.filter fun x => t∈V x) ⊆ users X V t:= by
    intro x hx
    obtain ⟨xz,xt⟩:= mem_filter.mp hx
    exact mem_filter.mpr ⟨sub xz,xt⟩
  have six (t) (te:t∈B):= (card_le_card (transfer t)).trans
    (Demand.ext_six_cap gc cc low cov (el t te) (sz t te))
  have unique (l) (hl:l∈G.biUnion id) (ns:l.card ≠ 7) :
      (Z.filter fun x => l∈V x).card ≤ 1:= by
    refine le_trans (card_le_card ?_) (LowFive.normal_core gc cc low cov dense priv force core hl ns)
    exact fun x hx => mem_inter.mpr ⟨transfer l hx,(mem_filter.mp hx).1⟩
  have bound:= (H3Cap.low_use_bound X gc cap flat low G g fam priv sep small zs lim pair total per all few V cov)
  let C:= G.biUnion id
  let Y:= G.biUnion fun R => Z.filter fun x => (V x∩R).card = 2
  have cost:= hard V cov
  have capF (t) (ht:t∈E 5):(users X V t∩Z).card ≤ 4 :=
    (card_le_card inter_subset_left).trans (Demand.five gc low fam cov (fl t ht) (nf t ht) (mem_sdiff.mp ht).2)
  have no (x) (hx:x∈Z):(V x∩C).Nonempty :=
    low_no_zero_plus gc cc g dense sep core el sz (fun t ht => (mem_sdiff.mp ht).2)
      use unique short nf sub zs cov ((Nat.le_add_right _ _).trans cost)
      (show B.card ≤ 2 from zero.le.trans (by decide))
      (show 2*e + f ≤ 8 by omega) capF hx
  have thin (x) (hx:x∈Z) (R) (hr:R∈G) :=
    (H1Cap.reuse cc low flat (dense R hr).2.1 (dense R hr).1 (dense R hr).2.2
      (core R hr hx) (cov x (sub hx))).1
  have iffP (x) (hx:x∈Z):(∃ R∈G,(V x∩R).card = 2) ↔ x∈Y:= by
    simp only [Y,mem_biUnion,mem_filter,hx,true_and]
  let w:= fun x => (V x∩C).card + (if x∈Y then 1 else 0) + (V x∩L).card + (V x∩B).card + low_miss (V x) C B + (V x∩E 5).card
  have basic (x) (hx:x∈Z):6 ≤ w x:= by
    have z:= low_active gc cc dense sep core sz nf short (sub hx) hx (cov x (sub hx)) (thin x hx)
      (Or.inr (no x hx))
    dsimp only at z
    unfold w
    split
    · rename_i hy
      rw [if_pos ((iffP x hx).mpr hy)] at z
      exact z
    · rename_i hy
      rw [if_neg (mt (iffP x hx).mp hy)] at z
      exact z
  have agg:= sum_le_sum basic
  rw [sum_const,smul_eq_mul,zs] at agg
  have py:(Z∩Y).card ≤ Y.card:= card_le_card inter_subset_right
  have aggF:(∑ x∈Z,(V x∩E 5).card) ≤ 4 * f:= Demand.count capF sub
  have eq:(∑ l∈L,(users X V l∩Z).card) = ∑ x∈Z,(V x∩L).card:= by
    have h (l):users X V l∩Z = Z.filter fun x => l∈V x:= by
      ext x
      simp only [mem_filter,mem_inter,users]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨sub h.1,h.2⟩,h.1⟩⟩
    simp_rw [h,card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,smul_eq_mul,mul_one]
  change (∑ l∈L,(users X V l∩Z).card) ≤ 19 ∧
    (∑ l∈L,(users X V l∩Z).card) ≤ 4*L.card+1 ∧
     (L.card = 4 → (∑ l∈L,(users X V l∩Z).card) ≤ 16) at bound
  rw [eq] at bound
  change (∑ x∈Z,(V x∩C).card) + Y.card ≤ 22 at cost
  have weight:(∑ x∈Z,w x) = (∑ x∈Z,(V x∩C).card) + (Z∩Y).card +
      (∑ x∈Z,(V x∩L).card) + (∑ x∈Z,(V x∩B).card) + (∑ x∈Z,low_miss (V x) C B) + (∑ x∈Z,(V x∩E 5).card):= by
    unfold w
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,← card_filter,filter_mem_eq_inter]
  have nl:3 ≤ L.card:= by
    have lo:4 ≤ L.card:= nc
    omega
  obtain ⟨D,dl,nd⟩:= exists_subset_card_eq nl
  have lines (l) (ld:l∈D):IsLine X l∧l.card = 7:= by
    obtain ⟨lc,sl⟩:= mem_filter.mp (dl ld)
    obtain ⟨R,hr,lr⟩:= mem_biUnion.mp lc
    exact ⟨(gg R hr).1 l lr,sl⟩
  have high:(B.filter fun t => 7 ≤ (Z.filter fun x => t∈V x).card).card ≤ 1:= by
    refine ext_core_unique gc cc flat low cov g fam sep force rfl zs lim
      (dl.trans (filter_subset ..)) lines nd ?_
    intro t ht
    obtain ⟨te,big⟩:= mem_filter.mp ht
    refine ⟨el t te,sz t te,(mem_sdiff.mp te).2,big.trans (card_le_card ?_)⟩
    intro x hx
    exact mem_inter.mpr ⟨transfer t hx,(mem_filter.mp hx).1⟩
  have quiet (l) (lc:l∈C) (sl:l.card = 5):(Z.filter fun x => l∈V x).card = 0:= by
    obtain ⟨R,hr,lr⟩:= mem_biUnion.mp lc
    have m:5 ≤ l.card:= (priv R hr l lr).trans (card_le_card sdiff_subset)
    exact (grid_cap gc cc flat low cov sub (core R hr) ((small R hr).1.1)
      (force R hr) ((gg R hr).1 l lr) lr m).1 sl
  have fee (t) (te:t∈B):= union_miss g dense sep core (el t te) (sz t te) (mem_sdiff.mp te).2
  have ne:B.card = 2:= zero
  have charge:= w16_scores ne fee unique quiet use six high
  change (∑ x∈Z,(V x∩B).card) + (∑ x∈Z,low_miss (V x) C B) ≤ 17 at charge
  have limit:(∑ x∈Z,w x) ≤ 74:= by omega
  have nocharge (t) (te:t∈E 5) (four:4 ≤ (users X V t∩Z).card) (p)
      (charged:FewCharge (V p) C t):False:= by
    obtain ⟨_,a,ha,sa,d⟩:= charged
    have ac:= (mem_inter.mp ha).2
    obtain ⟨Q,hq,aq⟩:= mem_biUnion.mp ac
    have al:= (gg Q hq).1 a aq
    let T:= ({a}:Finset (Finset Point))
    have rr (l) (hl:l∈T):(l∩Z).card ≤ 1:= by
      obtain rfl:= mem_singleton.mp hl
      exact rare _ ac sa
    have pp (_x) (_hx:_x∈Z):(T.filter fun l => _x∈l).card ≤ 2 :=
      (card_le_card (filter_subset _ _)).trans (by simp [T])
    have ls (l) (hl:l∈T):IsLine X l∧l.card = 7∧Disjoint l t:= by
      obtain rfl:= mem_singleton.mp hl
      exact ⟨al,sa,d⟩
    obtain ⟨_,_,b,hb,_,W,nw,mx,_,allW⟩:= poly_external_five gc cc cov low flat g gg sep force
      (fun R hr => (small R hr).2.1)
      (fun l hl c => (mem_filter.mp (all l hl c)).1) (fun R k n v => (fam R).mpr ⟨k,n,v⟩)
      (fun R hr => (small R hr).1) per core rr pp (mem_sdiff.mp te).2 (fl t te) (nf t te)
      four (singleton_nonempty a) ls
    let M':= (users X V t∩Z).erase b
    have many:3 ≤ M'.card:= by
      unfold M'
      rw [card_erase_of_mem hb]
      omega
    have mz:M' ⊆ Z:= (erase_subset _ _).trans inter_subset_right
    have high (x) (hx:x∈M'):8 ≤ w x:= by
      have xz:= mz hx
      have wx:= allW x (mem_erase.mpr ⟨(mem_erase.mp hx).1,(mem_inter.mp (mem_erase.mp hx).2).1⟩)
      have z:= w16_fixed gc cc dense sep core sz nf short xz (cov x (sub xz)) (thin x xz)
        wx mx nw (show 2*e + f ≤ 8 by omega)
      dsimp only at z
      unfold w
      split
      · rename_i hy
        rw [if_pos ((iffP x xz).mpr hy)] at z
        exact z
      · rename_i hy
        rw [if_neg (mt (iffP x xz).mp hy)] at z
        exact z
    have sc (x) (hx:x∈Z):6 + 2*(if x∈M' then 1 else 0) ≤ w x:= by
      split
      · rename_i xm; exact high x xm
      exact basic x hx
    have debt:= sum_le_sum sc
    rw [sum_add_distrib,sum_const,smul_eq_mul,zs,← mul_sum,← card_filter,filter_mem_eq_inter,inter_eq_right.mpr mz] at debt
    omega
  let N:= Z.filter fun x => (V x∩L).card = 0
  have pcount:N.card + (∑ x∈Z,(V x∩L).card) ≤ (∑ x∈Z,(V x∩C).card):= by
    have m (x) (hx:x∈Z) :
        (if (V x∩L).card = 0 then 1 else 0) + (V x∩L).card ≤ (V x∩C).card:= by
      have:= card_pos.mpr (no x hx)
      have h:(V x∩L).card ≤ (V x∩C).card:= card_le_card (inter_subset_inter Subset.rfl (filter_subset ..))
      split <;> omega
    have a:= sum_le_sum m
    rw [sum_add_distrib,← card_filter] at a
    exact a
  have ps:N.card ≤ 5:= by omega
  have small (x) (hx:x∈N) (y) (hy:y∈N) (xy:x ≠ y):(V x∩V y).card ≤ 2:= by
    obtain ⟨xz,x0⟩:= mem_filter.mp hx
    obtain ⟨yz,_⟩:= mem_filter.mp hy
    refine w16_pair gc sz ne.le (sub xz) (sub yz) xy (cov x (sub xz)) (cov y (sub yz)) ?_
    intro l hl out
    obtain ⟨lx,ly⟩:= mem_inter.mp hl
    by_cases lc:l∈C
    · have ns:l.card ≠ 7:= by
        intro k
        have pos:0 < (V x∩L).card:= card_pos.mpr ⟨l,mem_inter.mpr ⟨lx,mem_filter.mpr ⟨lc,k⟩⟩⟩
        omega
      exact (xy (card_le_one.mp (unique l lc ns) _ (mem_filter.mpr ⟨xz,lx⟩) _ (mem_filter.mpr ⟨yz,ly⟩))).elim
    by_cases five:l∈E 5
    · exact (nf l five).le
    exact (short l ((cov x (sub xz)).2.1 l lx) lc out five).trans (by decide)
  let Pay:= fun x => w16_charge (V x) C ((V x∩L).card = 0)
  let r:= fun t => (Z.filter fun x => Pay x t).card
  have col (t) (ht:t∈E 5):r t ≤ 4∧(4 ≤ r t → 4 ≤ (N.filter fun x => t∈V x).card):= by
    have inc:Z.filter (fun x => Pay x t) ⊆ users X V t∩Z:= by
      intro x hx
      obtain ⟨xz,tx,_⟩:= mem_filter.mp hx
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨sub xz,tx⟩,xz⟩
    have ub:= card_le_card inc
    refine ⟨ub.trans (capF t ht),?_⟩
    intro k
    refine k.trans (card_le_card ?_)
    intro x hx
    obtain ⟨xz,tx,fl⟩:= mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨xz,fl.resolve_right (nocharge t ht (k.trans ub) x)⟩,tx⟩
  have paid:= w16_total N eight ps small r col
  have tax (x) (hx:x∈Z) :
      6 ≤ (V x∩C).card + (if x∈Y then 1 else 0) + (V x∩L).card +
      (V x∩B).card + low_miss (V x) C B + ((E 5).filter (Pay x)).card:= by
    have z:= w16_point gc cc dense sep core sz nf short (sub hx) hx (cov x (sub hx)) (thin x hx) (no x hx)
    dsimp only at z
    split
    · rename_i hy
      rw [if_pos ((iffP x hx).mpr hy)] at z
      exact z
    · rename_i hy
      rw [if_neg (mt (iffP x hx).mp hy)] at z
      exact z
  have debit:= sum_le_sum tax
  have sw:(∑ x∈Z,((E 5).filter (Pay x)).card) = ∑ t∈E 5,r t:= by
    unfold r
    simp only [card_filter]
    rw [sum_comm]
  rw [sum_const,smul_eq_mul,zs,sum_add_distrib,sw,sum_add_distrib,sum_add_distrib,
    sum_add_distrib,sum_add_distrib,← card_filter,filter_mem_eq_inter] at debit
  change (∑ t∈E 5,r t) ≤ 14∧(13 ≤ ∑ t∈E 5,r t → 4 ≤ N.card) at paid
  clear sw
  omega
end OMA.S_g_gasca_maeztu_7
end

open OMA.S_g_gasca_maeztu_7 Finset
open scoped Classical
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1.H2 := by
  exact w16_no_two_four
