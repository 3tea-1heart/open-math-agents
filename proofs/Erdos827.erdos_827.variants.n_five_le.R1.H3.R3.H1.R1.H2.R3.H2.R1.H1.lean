import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R3_H2_R1
import Mathlib
-- Credit: @cubeysoft
/- Refine @samuelmichelich's capped case. For every prescribed pair, H1
counts at least 199 rainbow quartets and finds nine whose exterior pairs
are disjoint. The direction classes have size at most 22 off the pair.
In a maximum matching of size m, failure of a two-edge augmentation
leaves 35-m vertices with at most m(m+1) ordered edges. For m ≤ 8 the
direction count gives at least 85, exceeding 72. H2 asks for the fifth
point conclusion with this local information for every pair. -/
namespace Star53
open EuclideanGeometry Erdos827
open scoped Classical ComplexConjugate
noncomputable section

def dir (z : ℂ) := z / conj z

theorem nz {z : ℂ} (h : z ≠ 0) : dir z ≠ 0 :=
  div_ne_zero h ((map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr h)
def ray (A B x : ℂ) := dir (A-x) / dir (B-x)

theorem expand {A B x k : ℂ} (ax : A ≠ x) (bx : B ≠ x) (h : ray A B x = k) :
    (A-x)*conj (B-x) = k*((B-x)*conj (A-x)) := by
  rw [ray,div_eq_iff (nz (sub_ne_zero.mpr bx)),dir,dir,← mul_div_assoc] at h
  have a : conj (A-x) ≠ 0 := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr
    (sub_ne_zero.mpr ax)
  have b : conj (B-x) ≠ 0 := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr
    (sub_ne_zero.mpr bx)
  rw [div_eq_div_iff a b] at h
  rw [h,mul_assoc]

theorem locus {A B x k : ℂ} (ax : A ≠ x) (bx : B ≠ x)
    (h : ray A B x = k) (hk : k ≠ 1) :
    let o := (A-k*B)/(1-k)
    ‖x-o‖ = ‖A-o‖ ∧ ‖B-o‖ = ‖A-o‖ := by
  intro o
  have ne : 1-k ≠ 0 := sub_ne_zero.mpr hk.symm
  have hk' : k*conj k = 1 := by
    rw [← h,ray,dir,dir,map_div₀,map_div₀,map_div₀,starRingEnd_self_apply,starRingEnd_self_apply]
    have a := sub_ne_zero.mpr ax
    have b := sub_ne_zero.mpr bx
    have c : conj (A-x) ≠ 0 := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr a
    have d : conj (B-x) ≠ 0 := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr b
    field_simp
  have co : (1-k)*o = A-k*B := by unfold o; field_simp
  have cc : (1-k)*conj o = conj B-k*conj A := by
    have g := congrArg (fun z : ℂ => conj z) co
    simp only [map_mul,map_sub,map_one] at g
    linear_combination -k*g - (conj o - conj B)*hk'
  have same (y : ℂ) (e : (A-y)*conj (B-y) = k*((B-y)*conj (A-y))) :
      ‖y-o‖ = ‖A-o‖ := by
    have g : (y-o)*conj (y-o) = (A-o)*conj (A-o) := by
      apply mul_left_cancel₀ ne
      simp only [map_sub] at e ⊢
      linear_combination e + (conj A - conj y)*co + (A-y)*cc
    rw [Complex.mul_conj',Complex.mul_conj'] at g
    have t : ‖y-o‖^2 = ‖A-o‖^2 := by exact_mod_cast g
    nlinarith [norm_nonneg (y-o), norm_nonneg (A-o)]
  exact ⟨same x (expand ax bx h),same B (by simp)⟩

abbrev Pt := EuclideanSpace ℝ (Fin 2)
def q := Complex.orthonormalBasisOneI.repr.symm

theorem nontrivial {P : Finset Pt} (gp : InGeneralPosition (P : Set Pt))
    {a b x : Pt} (ha : a ∈ P) (hb : b ∈ P) (hx : x ∈ P)
    (ab : a ≠ b) (ax : a ≠ x) (bx : b ≠ x) :
    ray (q a) (q b) (q x) ≠ 1 := by
  intro h
  have e := expand (q.injective.ne ax) (q.injective.ne bx) h
  rw [one_mul] at e
  have b0 : q b - q x ≠ 0 := sub_ne_zero.mpr (q.injective.ne bx)
  have real : conj ((q a-q x)/(q b-q x)) = (q a-q x)/(q b-q x) := by
    rw [map_div₀, div_eq_div_iff ((map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr b0) b0]
    rw [mul_comm,e]
  obtain ⟨t,ht⟩ := Complex.conj_eq_iff_real.mp real
  have line : AffineMap.lineMap x b t = a := by
    apply q.injective
    rw [AffineMap.lineMap_apply_module,map_add,map_smul,map_smul,Complex.real_smul,
      Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one]
    rw [div_eq_iff b0] at ht
    linear_combination -ht
  apply gp.1 ha hx hb ax bx.symm ab
  apply collinear_insert_of_mem_affineSpan_pair
  rw [← line]
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

theorem injective {P : Finset Pt} (gp : InGeneralPosition (P : Set Pt))
    {a b x y : Pt} (ha : a ∈ P) (hb : b ∈ P) (hx : x ∈ P) (hy : y ∈ P)
    (ab : a ≠ b) (ax : a ≠ x) (bx : b ≠ x) (ay : a ≠ y) (by' : b ≠ y)
    (e : ray (q a) (q b) (q x) = ray (q a) (q b) (q y)) : x=y := by
  by_contra xy
  let k := ray (q a) (q b) (q x)
  have hk : k ≠ 1 := nontrivial gp ha hb hx ab ax bx
  let o := (q a-k*q b)/(1-k)
  have hv : ‖q x-o‖ = ‖q a-o‖ ∧ ‖q b-o‖ = ‖q a-o‖ :=
    locus (q.injective.ne ax) (q.injective.ne bx) rfl hk
  have hy' : ‖q y-o‖ = ‖q a-o‖ :=
    (locus (q.injective.ne ay) (q.injective.ne by') e.symm hk).1
  apply gp.2 (↑({a,b,x,y} : Finset Pt) : Set Pt)
  · intro z hz
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> assumption
  · rw [Set.ncard_coe_finset]
    simp [ab,ax,bx,ay,by',xy]
  · refine ⟨q.symm o, ‖q a-o‖, ?_⟩
    intro z hz
    rw [← q.dist_map,q.apply_symm_apply,dist_eq_norm]
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · rfl
    · exact hv.2
    · exact hv.1
    · exact hy'

end
end Star53
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cacd2343e37760bfb074c0b070f0ba5b748613c1/reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.lean (via LTS Wiki)
-- Fixed-chord argument from @ivillar and @Genbox. Reuse of FanChord63.
open EuclideanGeometry Erdos827 Finset
open scoped Classical
namespace FanChord63
open EuclideanGeometry Erdos827 Finset
open scoped Classical

private theorem reflected_dist (p q x : ℝ²) :
    dist (p + q - x) p = dist x q := by
  rw [dist_comm x q, dist_eq_norm, dist_eq_norm]
  congr 1
  abel

/-- Two distinct intersections of two distinct circles of the same radius are
interchanged by the central reflection that interchanges the centers. -/
theorem chord_sum {a b p q : ℝ²} {r : ℝ} (hab : a ≠ b) (hpq : p ≠ q)
    (hap : dist a p = r) (haq : dist a q = r)
    (hbp : dist b p = r) (hbq : dist b q = r) : a + b = p + q := by
  have swap (x : ℝ²) (hx : dist x p = r) (hy : dist x q = r) :
      p + q - x = a ∨ p + q - x = b := by
    apply eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hpq hab hap hbp
      ((reflected_dist p q x).trans hy) haq hbq
    rw [add_comm p q, reflected_dist, hx]
  rcases swap a hap haq with h | h
  · rcases swap b hbp hbq with k | k
    · exact (hab (by rw [← sub_right_inj (a := p+q)]; exact h.trans k.symm)).elim
    · exfalso
      apply hab
      ext i
      have H := congrArg (fun z : ℝ² => z i) h
      have K := congrArg (fun z : ℝ² => z i) k
      change p i + q i - a i = a i at H
      change p i + q i - b i = b i at K
      linarith
  · rw [sub_eq_iff_eq_add] at h
    rw [h, add_comm]

end FanChord63

namespace Hex53
open Star53 EuclideanGeometry Erdos827
open scoped Classical ComplexConjugate
noncomputable section

def meets (x a b p : Pt) (r : ℝ) := dist x p = r ∧ dist a p = r ∧ dist b p = r

theorem choose (x a b : Pt) (r : ℝ) (h : OnCircleOfRadius {x,a,b} r) :
    ∃ p, meets x a b p r := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,hp x (by simp),hp a (by simp),hp b (by simp)⟩

theorem spoke {P : Finset Pt} (gp : InGeneralPosition (P : Set Pt))
    {x a b c p t : Pt} {r : ℝ}
    (hx : x ∈ P) (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (h : meets x a b p r) (k : meets x a c t r) :
    q a-q x = (q p-q x)+(q t-q x) := by
  have diff : p ≠ t := by
    rintro rfl
    apply gp.2 (↑({x,a,b,c} : Finset Pt) : Set Pt)
    · intro y hy
      simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl|rfl|rfl|rfl <;> assumption
    · rw [Set.ncard_coe_finset]
      simp [xa,xb,xc,ab,ac,bc]
    · refine ⟨p,r,?_⟩
      intro y hy
      simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl|rfl|rfl|rfl
      · exact h.1
      · exact h.2.1
      · exact h.2.2
      · exact k.2.2
  have e := congrArg q (FanChord63.chord_sum xa diff h.1 k.1 h.2.1 k.2.1)
  rw [map_add,map_add] at e
  linear_combination e
end
end Hex53
namespace Square54
open Star53 EuclideanGeometry Erdos827
open scoped Classical ComplexConjugate
noncomputable section
theorem support {x a b : Pt} {o : ℂ} {r : ℝ}
    (hx : ‖q x-o‖ = r) (ha : ‖q a-o‖ = r) (hb : ‖q b-o‖ = r) :
    OnCircleOfRadius {x,a,b} r := by
  refine ⟨q.symm o,?_⟩
  intro z hz
  rw [← q.dist_map,q.apply_symm_apply,dist_eq_norm]
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl|rfl <;> assumption
end
end Square54
namespace Mirror57
open Star53 Square54 EuclideanGeometry Erdos827
open scoped Classical
noncomputable section

variable {P : Finset Pt} {x a b c d : Pt} {r : ℝ}

def paired (x a c b : Pt) (r : ℝ) :=
  OnCircleOfRadius {x,a,b} r ∧ OnCircleOfRadius {x,c,b} r
end
end Mirror57
namespace Viewer58
open Finset Star53 Mirror57 EuclideanGeometry Erdos827
open scoped ComplexConjugate Classical
noncomputable section
variable {P X S : Finset Pt} {x y z a b c o p : Pt} {r s : ℝ}

def chord (a b : Pt) := dir (q a - q b)

theorem dn {a b : Pt} (ab : a ≠ b) : q a - q b ≠ 0 :=
  sub_ne_zero.mpr (q.injective.ne ab)

theorem cn {a b : Pt} (ab : a ≠ b) : conj (q a - q b) ≠ 0 := by
  exact fun h => dn ab ((starRingEnd ℂ).injective (h.trans (map_zero _).symm))

theorem nonzero {a b : Pt} (ab : a ≠ b) : chord a b ≠ 0 := div_ne_zero (dn ab) (cn ab)

theorem chordSymm (a b : Pt) : chord a b = chord b a := by
  unfold chord dir
  rw [← neg_sub (q a) (q b),map_neg,neg_div_neg_eq]

theorem basic {a b o : Pt} {r : ℝ} (ab : a ≠ b)
    (ha : dist a o = r) (hb : dist b o = r) :
    chord a b * conj (q b - q o) = -(q a - q o) := by
  have e : ‖q a - q o‖ = ‖q b - q o‖ := by
    rw [← dist_eq_norm,← dist_eq_norm,q.isometry.dist_eq,q.isometry.dist_eq,ha,hb]
  have n : (q a-q o)*conj (q a-q o) = (q b-q o)*conj (q b-q o) := by
    rw [Complex.mul_conj',Complex.mul_conj',e]
  unfold chord dir
  rw [div_mul_eq_mul_div,(div_eq_iff (cn ab))]
  simp only [map_sub] at n ⊢
  linear_combination n

theorem radius_ne {a b o : Pt} {r : ℝ} (ab : a ≠ b)
    (ha : dist a o = r) (hb : dist b o = r) : a ≠ o := by
  rintro rfl
  rw [dist_self] at ha
  exact ab (dist_eq_zero.mp (hb.trans ha.symm)).symm

theorem ratio {i j a o : Pt} {r : ℝ} (ia : i ≠ a) (ja : j ≠ a)
    (hi : dist i o = r) (hj : dist j o = r) (ha : dist a o = r) :
    chord i a * (q j-q o) = chord j a * (q i-q o) := by
  have u := basic ia hi ha
  have v := basic ja hj ha
  linear_combination (chord i a)*v - (chord j a)*u

theorem cross {i j a b o p : Pt} {r s : ℝ} (ia : i ≠ a) (ja : j ≠ a)
    (ib : i ≠ b) (jb : j ≠ b)
    (hi : dist i o = r) (hj : dist j o = r) (ha : dist a o = r)
    (ki : dist i p = s) (kj : dist j p = s) (kb : dist b p = s) :
    chord i a * chord i b * ((q j-q o)*(q j-q p)) =
    chord j a * chord j b * ((q i-q o)*(q i-q p)) := by
  have e := congrArg₂ (fun x y : ℂ => x*y) (ratio ia ja hi hj ha) (ratio ib jb ki kj kb)
  linear_combination e


theorem equal_iff {P : Finset Pt} (gp : InGeneralPosition (P : Set Pt))
    {i j a b o p : Pt} {r s : ℝ} (mi : i ∈ P) (mj : j ∈ P) (ma : a ∈ P) (mb : b ∈ P)
    (ij : i ≠ j) (ia : i ≠ a) (ib : i ≠ b) (ja : j ≠ a) (jb : j ≠ b) (ab : a ≠ b)
    (hi : dist i o = r) (hj : dist j o = r) (ha : dist a o = r)
    (ki : dist i p = s) (kj : dist j p = s) (kb : dist b p = s) :
    r = s ↔ chord i a * chord i b = chord j a * chord j b := by
  have e := cross ia ja ib jb hi hj ha ki kj kb
  constructor
  · rintro rfl
    have m := Hex53.spoke gp mi mj ma mb ij ia ib ja jb ab
      (show Hex53.meets i j a o r from ⟨hi,hj,ha⟩)
      (show Hex53.meets i j b p r from ⟨ki,kj,kb⟩)
    have c : q i + q j = q o + q p := by linear_combination m
    have l : (q i-q o)*(q i-q p) = (q j-q o)*(q j-q p) := by
      linear_combination (q i-q j)*c
    rw [l] at e
    exact mul_right_cancel₀ (mul_ne_zero (dn (radius_ne ij.symm hj hi))
      (dn (radius_ne ij.symm kj ki))) e
  · intro h
    rw [h] at e
    have v := mul_left_cancel₀ (mul_ne_zero (nonzero ja) (nonzero jb)) e
    have u0 : (q j-q i)*(q i+q j-(q o+q p)) = 0 := by linear_combination v
    have l := sub_eq_zero.mp ((mul_eq_zero.mp u0).resolve_left (dn ij.symm))
    have m : i + j = o + p := q.injective (by rw [map_add,map_add,l])
    have u : i - o = -(j - p) := by
      rw [neg_sub,sub_eq_sub_iff_add_eq_add]
      exact m.trans (add_comm _ _)
    rw [← hi,← kj,dist_eq_norm,dist_eq_norm,u,norm_neg]

def mid (a c : Pt) : ℂ := (q a + q c)/2
def sq (a c x : Pt) : ℂ := (q x - mid a c)^2
def slope (a c x : Pt) : ℂ := dir (sq a c x - sq a c a)

theorem factor (a c x : Pt) : sq a c x - sq a c a = (q x-q a)*(q x-q c) := by
  unfold sq mid
  ring

theorem product (a c x : Pt) : slope a c x = chord x a * chord x c := by
  rw [slope,factor]
  unfold chord dir
  rw [map_mul,mul_div_mul_comm]

theorem existsCircle (gp : InGeneralPosition (P : Set Pt))
    (hx : x ∈ P) (ha : a ∈ P) (hy : y ∈ P) (xa : x ≠ a) (xy : x ≠ y) (ay : a ≠ y) :
    ∃ r : ℝ, OnCircleOfRadius {x,a,y} r := by
  let k := ray (q a) (q y) (q x)
  let o := (q a-k*q y)/(1-k)
  have nk : k ≠ 1 := nontrivial gp ha hy hx ay xa.symm xy.symm
  have circ : ‖q x-o‖ = ‖q a-o‖ ∧ ‖q y-o‖ = ‖q a-o‖ :=
    locus (q.injective.ne xa.symm) (q.injective.ne xy.symm) rfl nk
  exact ⟨_,Square54.support circ.1 rfl circ.2⟩

theorem slope_iff (gp : InGeneralPosition (P : Set Pt))
    (hx : x ∈ P) (hy : y ∈ P) (ha : a ∈ P) (hc : c ∈ P)
    (xy : x ≠ y) (xa : x ≠ a) (xc : x ≠ c) (ya : y ≠ a) (yc : y ≠ c) (ac : a ≠ c) :
    (∃ r : ℝ, paired x a c y r) ↔ slope a c x = slope a c y := by
  have criterion {r s} (u : OnCircleOfRadius {x,a,y} r) (v : OnCircleOfRadius {x,c,y} s) :
      r = s ↔ slope a c x = slope a c y := by
    obtain ⟨o,i,j,k⟩ := Hex53.choose _ _ _ _ u
    obtain ⟨p,f,g,l⟩ := Hex53.choose _ _ _ _ v
    rw [product,product]
    exact equal_iff gp hx hy ha hc xy xa xc ya yc ac i k j f l g
  constructor
  · rintro ⟨r,h⟩
    exact (criterion h.1 h.2).mp rfl
  · intro m
    obtain ⟨r,u⟩ := existsCircle gp hx ha hy xa xy ya.symm
    obtain ⟨s,v⟩ := existsCircle gp hx hc hy xc xy yc.symm
    exact ⟨r,u,(criterion u v).mpr m ▸ v⟩

def moved (u m : ℂ) (x : Pt) := u*(q x-m)
def level (u m : ℂ) (x : Pt) := (moved u m x).re * (moved u m x).im
theorem quotient {A B : ℂ} (a0 : A ≠ 0) (b0 : B ≠ 0) (d : dir A = dir B) :
    (A/B).im = 0 := by
  have ca := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr a0
  have cb := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr b0
  rw [dir,dir,div_eq_div_iff ca cb] at d
  apply Complex.conj_eq_iff_im.mp
  rw [map_div₀,div_eq_div_iff cb b0,mul_comm]
  exact d.symm

theorem levelOfSlope (xa : x ≠ a) (xc : x ≠ c) :
    ∃ u : ℂ, u ≠ 0 ∧ ∀ y, y ≠ a → y ≠ c → slope a c y = slope a c x →
      level u (mid a c) y = level u (mid a c) a := by
  let B := sq a c x - sq a c a
  have b0 : B ≠ 0 := by unfold B; rw [factor]; exact mul_ne_zero (dn xa) (dn xc)
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq B⁻¹ (show 0 < 2 by decide)
  have nu : u ≠ 0 := by
    intro z
    apply inv_ne_zero b0
    rw [← hu,z]
    norm_num
  refine ⟨u,nu,?_⟩
  intro y ya yc d
  have a0 : sq a c y - sq a c a ≠ 0 := by rw [factor]; exact mul_ne_zero (dn ya) (dn yc)
  have e := quotient a0 b0 d
  have v : (sq a c y - sq a c a) / B =
      (moved u (mid a c) y)^2 - (moved u (mid a c) a)^2 := by
    unfold moved sq
    rw [div_eq_mul_inv,← hu]
    ring
  rw [v,Complex.sub_im,pow_two,pow_two,Complex.mul_im,Complex.mul_im] at e
  unfold level
  linarith

/-- The chosen viewers belong to the ambient set but are excluded from X. -/
def Viewers (P X : Finset Pt) (a c : Pt) : Prop :=
  X ⊆ P ∧ a ∈ P ∧ c ∈ P ∧ a ≠ c ∧ a ∉ X ∧ c ∉ X

theorem point (v : Viewers P X a c) (hx : x ∈ X) : x ∈ P ∧ x ≠ a ∧ x ≠ c :=
  ⟨v.1 hx,fun e => v.2.2.2.2.1 (e ▸ hx),fun e => v.2.2.2.2.2 (e ▸ hx)⟩
end
end Viewer58
/- Local clean quartet bound under the conic cap. -/
namespace Rank62
open Finset Star53 Mirror57 Viewer58 EuclideanGeometry Erdos827
open scoped Classical
noncomputable section
variable {P X : Finset Pt} {a c x y z : Pt}
def Cap (P : Finset Pt) : Prop :=
  ∀ (c : Pt) (α β γ : ℝ), α ^ 2 + β ^ 2 ≠ 0 →
    (P.filter (fun x =>
      α * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) +
        2 * β * (x 0 - c 0) * (x 1 - c 1) = γ)).card ≤ 24

theorem capLevel (h : Cap P) (u m : ℂ) (l : ℝ) (hu : u ≠ 0) :
    (P.filter (fun x => level u m x = l)).card ≤ 24 := by
  have nz : u.re ^ 2 + u.im ^ 2 ≠ 0 := by
    rw [pow_two,pow_two,← Complex.normSq_apply]
    exact fun he => hu (Complex.normSq_eq_zero.mp he)
  have hh := h (q.symm m) (u.re*u.im) ((u.re^2-u.im^2)/2) l (by
    have sq := pow_ne_zero 2 nz
    intro e
    apply sq
    linear_combination 4 * e)
  have eq (x : Pt) : (q x).re = x 0 ∧ (q x).im = x 1 := by
    simp [q,Complex.orthonormalBasisOneI_repr_symm_apply]
  have t := eq (q.symm m)
  rw [q.apply_symm_apply] at t
  apply le_trans (card_le_card ?_) hh
  intro x hx
  obtain ⟨xp,e⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨xp,?_⟩
  rw [← e,← t.1,← t.2]
  simp only [level,moved,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    (eq x).1,(eq x).2]
  ring

theorem slopeCap (h : Cap P) (v : Viewers P X a c) (hx : x ∈ X) :
    (X.filter (fun y => slope a c y = slope a c x)).card ≤ 22 := by
  obtain ⟨_,xa,xc⟩ := point v hx
  obtain ⟨u,nu,e⟩ := levelOfSlope xa xc
  let S := X.filter (fun y => slope a c y = slope a c x)
  have ca : level u (mid a c) c = level u (mid a c) a := by
    have t : moved u (mid a c) c = -moved u (mid a c) a := by unfold moved mid; ring
    rw [level,level,t,Complex.neg_re,Complex.neg_im,neg_mul_neg]
  have z : (insert a (insert c S)).card ≤ 24 := by
    apply le_trans (card_le_card ?_) (capLevel h u (mid a c) (level u (mid a c) a) nu)
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact mem_filter.mpr ⟨v.2.1,rfl⟩
    rcases mem_insert.mp hy with rfl | hy
    · exact mem_filter.mpr ⟨v.2.2.1,ca⟩
    obtain ⟨hy,m⟩ := mem_filter.mp hy
    obtain ⟨py,ya,yc⟩ := point v hy
    exact mem_filter.mpr ⟨py,e y ya yc m⟩
  have na : a ∉ S := fun f => v.2.2.2.2.1 (mem_filter.mp f).1
  have nc : c ∉ S := fun f => v.2.2.2.2.2 (mem_filter.mp f).1
  rw [card_insert_of_notMem (by simp [v.2.2.2.1,na]),card_insert_of_notMem nc] at z
  change S.card ≤ 22
  omega

def Mark (a c x y : Pt) := slope x y a = slope x y c

theorem uniq (gp : InGeneralPosition (P : Set Pt))
    (ha : a ∈ P) (hc : c ∈ P) (hy : y ∈ P) (hz : z ∈ P)
    (ac : a ≠ c) (ax : a ≠ x) (_cx : c ≠ x)
    (ay : a ≠ y) (cy : c ≠ y) (az : a ≠ z) (cz : c ≠ z)
    (m : Mark a c x y) (n : Mark a c x z) : y = z := by
  have fix {w} (cw : c ≠ w) (e : Mark a c x w) :
      ray (q a) (q c) (q w) = chord c x / chord a x := by
    rw [Mark,product,product] at e
    change chord a w / chord c w = _
    rw [div_eq_div_iff (nonzero cw) (nonzero ax),mul_comm (chord a w)]
    exact e
  exact Star53.injective gp ha hc hy hz ac ay cy az cz ((fix cy m).trans (fix cz n).symm)

def Clean (a c x y : Pt) := ¬ Mark x y a c ∧ ¬ Mark a c x y ∧
  ¬ Mark a x c y ∧ ¬ Mark c x a y ∧ ¬ Mark a y c x ∧ ¬ Mark c y a x

def tally (X : Finset Pt) (f : Pt → Pt → Prop) :=
  ∑ x ∈ X, ∑ y ∈ X, if f x y then 1 else (0 : ℕ)

theorem flipCount (X : Finset Pt) (f : Pt → Pt → Prop) :
    tally X (fun x y => f y x) = tally X f := by
  unfold tally
  rw [sum_comm]

theorem functional (X : Finset Pt) (f : Pt → Pt → Prop)
    (h : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, f x y → f x z → y = z) :
    tally X f ≤ X.card := by
  unfold tally
  apply le_trans (b := ∑ _ ∈ X, (1 : ℕ)) _ (by simp)
  apply sum_le_sum
  intro x hx
  rw [← sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  exact card_le_one.mpr (fun y hy z hz =>
    h x hx y (mem_filter.mp hy).1 z (mem_filter.mp hz).1 (mem_filter.mp hy).2 (mem_filter.mp hz).2)

theorem crossBudget (gp : InGeneralPosition (P : Set Pt)) (v : Viewers P X a c) :
    tally X (fun x y => slope a c x ≠ slope a c y) ≤
      tally X (Clean a c) + 5 * X.card := by
  let f := fun x y => Mark a c x y
  let g := fun x y => x ≠ y ∧ Mark a x c y
  let j := fun x y => x ≠ y ∧ Mark c x a y
  have F : tally X f ≤ X.card := by
    apply functional
    intro x hx y hy z hz
    exact uniq gp v.2.1 v.2.2.1 (v.1 hy) (v.1 hz) v.2.2.2.1
      (point v hx).2.1.symm (point v hx).2.2.symm (point v hy).2.1.symm
      (point v hy).2.2.symm (point v hz).2.1.symm (point v hz).2.2.symm
  have G : tally X g ≤ X.card := by
    apply functional
    intro x hx y hy z hz p t
    exact uniq gp v.2.1 (v.1 hx) (v.1 hy) (v.1 hz) (point v hx).2.1.symm v.2.2.2.1
      (point v hx).2.2 (point v hy).2.1.symm p.1 (point v hz).2.1.symm t.1 p.2 t.2
  have J : tally X j ≤ X.card := by
    apply functional
    intro x hx y hy z hz p t
    exact uniq gp v.2.2.1 (v.1 hx) (v.1 hy) (v.1 hz) (point v hx).2.2.symm v.2.2.2.1.symm
      (point v hx).2.1 (point v hy).2.2.symm p.1 (point v hz).2.2.symm t.1 p.2 t.2
  apply le_trans (b := tally X (Clean a c) + tally X f + tally X g + tally X j +
      tally X (fun x y => g y x) + tally X (fun x y => j y x))
  · unfold tally
    simp only [← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    apply sum_le_sum
    intro y hy
    by_cases m : slope a c x = slope a c y
    · simp [m]
    have xy : x ≠ y := fun h => m (h ▸ rfl)
    simp only [Clean, f, g, j, xy, xy.symm, true_and, show ¬Mark x y a c from m,
      not_false_eq_true, ne_eq, m]
    split_ifs <;> first | omega | tauto
  · rw [flipCount X g,flipCount X j]
    omega

theorem cleanBound (h : Cap P) (gp : InGeneralPosition (P : Set Pt)) (v : Viewers P X a c)
    (lo : 25 ≤ X.card) (hi : X.card ≤ 35) :
    44 * (X.card - 22) ≤ tally X (Clean a c) + 5 * X.card := by
  apply le_trans _ (crossBudget gp v)
  let s := slope a c
  let row := fun x => (X.filter (fun y => s y = s x)).card
  have eq : tally X (fun x y => slope a c x ≠ slope a c y) =
      ∑ x ∈ X, (X.card - row x) := by
    apply sum_congr rfl
    intro x hx
    have re (f : Pt → Prop) : (∑ y ∈ X, if f y then 1 else (0 : ℕ)) =
        (X.filter f).card := by rw [← sum_filter]; simp
    rw [re (fun y => s x ≠ s y)]
    have rev (f g : Pt → Prop) (eq : f = g) :
        (X.filter f).card = (X.filter g).card := by subst g; rfl
    refine (rev (fun y => s x ≠ s y) (fun y => ¬s y = s x)
      (funext fun y => propext ne_comm)).trans ?_
    have aux (f : Pt → Prop) :
        (X.filter (fun y => ¬ f y)).card = X.card - (X.filter f).card := by
      have z := card_filter_add_card_filter_not (s := X) f
      omega
    convert aux (fun y => s y = s x) using 1
    congr 3
  rw [eq]
  by_cases big : ∃ x ∈ X, 13 ≤ row x
  · obtain ⟨x,hx,m⟩ := big
    have cap : row x ≤ 22 := slopeCap h v hx
    let p := fun y => s y = s x
    have sizes := card_filter_add_card_filter_not (s := X) p
    have k : (X.filter p).card = row x := rfl
    have l : (X.filter (fun y => ¬p y)).card = X.card - row x := by omega
    rw [← sum_filter_add_sum_filter_not X p]
    apply le_trans (b := (∑ _ ∈ X.filter p, (X.card - row x)) +
      ∑ _ ∈ X.filter (fun y => ¬p y), row x)
    · simp only [sum_const,smul_eq_mul,k,l]
      have z : 22 + row x ≥ X.card := by omega
      have w : row x ≤ X.card := by omega
      have u : 22 ≤ X.card := by omega
      zify [u,w] at *
      nlinarith
    apply Nat.add_le_add
    · apply sum_le_sum
      intro y hy
      have e : s y = s x := (mem_filter.mp hy).2
      simp [row,e]
    · apply sum_le_sum
      intro y hy
      have e : s y ≠ s x := (mem_filter.mp hy).2
      have d : row y ≤ (X.filter (fun y => ¬p y)).card := by
        apply card_le_card
        intro z hz
        obtain ⟨hz,t⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨hz,fun u => e (t.symm.trans u)⟩
      omega
  · push Not at big
    apply le_trans (b := ∑ _ ∈ X, (X.card - 12))
    · simp only [sum_const,smul_eq_mul]
      have w : 22 ≤ X.card := by omega
      have t : 12 ≤ X.card := by omega
      zify [w,t]
      nlinarith [sq_nonneg ((X.card : ℤ) - 28)]
    apply sum_le_sum
    intro x hx
    specialize big x hx
    omega

theorem markIff (gp : InGeneralPosition (P : Set Pt))
    (ha : a ∈ P) (hc : c ∈ P) (hx : x ∈ P) (hy : y ∈ P)
    (ac : a ≠ c) (ax : a ≠ x) (ay : a ≠ y) (cx : c ≠ x) (cy : c ≠ y) (xy : x ≠ y) :
    Mark a c x y ↔ ∃ r : ℝ, OnCircleOfRadius {a,x,c} r ∧ OnCircleOfRadius {a,y,c} r :=
  (slope_iff gp ha hc hx hy ac ax ay cx cy xy).symm

theorem allLeaves (h : Cap P) (gp : InGeneralPosition (P : Set Pt))
    (size : P.card = 37) (ha : a ∈ P) (hc : c ∈ P) (ac : a ≠ c) :
    397 ≤ tally ((P.erase a).erase c) (Clean a c) := by
  have v : Viewers P ((P.erase a).erase c) a c :=
    ⟨(erase_subset _ _).trans (erase_subset _ _),ha,hc,ac,by simp,by simp⟩
  have n : ((P.erase a).erase c).card = 35 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ac.symm,hc⟩),card_erase_of_mem ha,size]
  have t := cleanBound h gp v (by omega) (by omega)
  omega
end
end Rank62
/- Rank 2. Turn clean ordered pairs into actual four-point sets.
The four_faces lemma and final case split are from Density59. -/
namespace Rank62
open Finset Star53 Mirror57 Viewer58 EuclideanGeometry Erdos827
open scoped Classical
noncomputable section
private theorem four_faces {α : Type*} [DecidableEq α] {a b x y : α}
    (hab : a ≠ b) (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y) (hxy : x ≠ y)
    {T : Finset α} (sub : T ⊆ {a,b,x,y}) (tc : T.card = 3) :
    T = {a,b,x} ∨ T = {a,b,y} ∨ T = {a,x,y} ∨ T = {b,x,y} := by
  have hc : ({a,b,x,y} : Finset α).card = 4 := by simp [hab,hax,hay,hbx,hby,hxy]
  have strict := Finset.ssubset_iff_subset_ne.mpr
    ⟨sub, fun eq => by rw [eq,hc] at tc; omega⟩
  obtain ⟨w,hw,sw⟩ := Finset.ssubset_iff_exists_subset_erase.mp strict
  have eq := Finset.eq_of_subset_of_card_le sw (by rw [Finset.card_erase_of_mem hw,hc,tc])
  rcases (show w=a ∨ w=b ∨ w=x ∨ w=y by simpa using hw) with rfl | rfl | rfl | rfl
  · right; right; right; refine eq.trans ?_; ext z; simp; grind
  · right; right; left; refine eq.trans ?_; ext z; simp; grind
  · right; left; refine eq.trans ?_; ext z; simp; grind
  · left; refine eq.trans ?_; ext z; simp; grind

variable {P : Finset Pt} {a b x y : Pt}
theorem valid (gp : InGeneralPosition (P : Set Pt)) (ha : a ∈ P) (hb : b ∈ P)
    (hx : x ∈ P) (hy : y ∈ P) (hab : a ≠ b)
    (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y)
    (h : Clean a b x y) : HasDistinctCircumradii {a,b,x,y} := by
  have hxy : x ≠ y := by intro e; subst y; exact h.1 rfl
  obtain ⟨p23,p01,p02,p03,p12,p13⟩ := h
  have avoid {u v w z : Pt} (hu : u ∈ P) (hv : v ∈ P) (hw : w ∈ P) (hz : z ∈ P)
      (uv : u ≠ v) (uw : u ≠ w) (uz : u ≠ z) (vw : v ≠ w) (vz : v ≠ z)
      (wz : w ≠ z) (no : ¬ Mark u v w z) :
      ∀ r, OnCircleOfRadius {u,w,v} r → ¬ OnCircleOfRadius {u,z,v} r :=
    fun r t s => no ((markIff gp hu hv hw hz uv uw uz vw vz wz).mpr ⟨r,t,s⟩)
  have n01 : ∀ r, OnCircleOfRadius {a,b,x} r → ¬ OnCircleOfRadius {a,b,y} r := by
    simpa only [Finset.insert_eq,Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using
      avoid ha hb hx hy hab hax hay hbx hby hxy p01
  have n02 : ∀ r, OnCircleOfRadius {a,b,x} r → ¬ OnCircleOfRadius {a,x,y} r := by
    simpa only [Finset.insert_eq,Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using
      avoid ha hx hb hy hax hab hay hbx.symm hxy hby p02
  have n03 : ∀ r, OnCircleOfRadius {a,b,x} r → ¬ OnCircleOfRadius {b,x,y} r := by
    simpa only [Finset.insert_eq,Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using
      avoid hb hx ha hy hbx hab.symm hby hax.symm hxy hay p03
  have n12 : ∀ r, OnCircleOfRadius {a,b,y} r → ¬ OnCircleOfRadius {a,x,y} r := by
    simpa only [Finset.insert_eq,Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using
      avoid ha hy hb hx hay hab hax hby.symm hxy.symm hbx p12
  have n13 : ∀ r, OnCircleOfRadius {a,b,y} r → ¬ OnCircleOfRadius {b,x,y} r := by
    simpa only [Finset.insert_eq,Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using
      avoid hb hy ha hx hby hab.symm hbx hay.symm hxy.symm hax p13
  have n23 : ∀ r, OnCircleOfRadius {a,x,y} r → ¬ OnCircleOfRadius {b,x,y} r := by
    simpa only [Finset.insert_eq,Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using
      avoid hx hy ha hb hxy hax.symm hbx.symm hay.symm hby.symm hab p23
  intro T ts U us tc uc ne r ht hu
  rcases four_faces hab hax hay hbx hby hxy ts tc with rfl | rfl | rfl | rfl <;>
    rcases four_faces hab hax hay hbx hby hxy us uc with rfl | rfl | rfl | rfl
  · exact ne rfl
  · exact n01 r ht hu
  · exact n02 r ht hu
  · exact n03 r ht hu
  · exact n01 r hu ht
  · exact ne rfl
  · exact n12 r ht hu
  · exact n13 r ht hu
  · exact n02 r hu ht
  · exact n12 r hu ht
  · exact ne rfl
  · exact n23 r ht hu
  · exact n03 r hu ht
  · exact n13 r hu ht
  · exact n23 r hu ht
  · exact ne rfl

theorem through_pair (h : Cap P) (gp : InGeneralPosition (P : Set Pt))
    (size : P.card = 37) (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b) :
    199 ≤ ((P.powersetCard 4).filter fun Q =>
      a ∈ Q ∧ b ∈ Q ∧ HasDistinctCircumradii Q).card := by
  let X := (P.erase a).erase b
  let E := (X ×ˢ X).filter fun p => Clean a b p.1 p.2
  let F : Pt × Pt → Finset Pt := fun p => {a,b,p.1,p.2}
  have big : 397 ≤ E.card := by
    have t := allLeaves h gp size ha hb hab
    change 397 ≤ tally X (Clean a b) at t
    have e : E.card = ∑ _p ∈ E, (1 : ℕ) := by simp
    rw [e]
    unfold E
    rw [sum_filter, sum_product]
    exact t
  have info {x y} (e : (x,y) ∈ E) :
      x ∈ P ∧ y ∈ P ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x ≠ y ∧ Clean a b x y := by
    obtain ⟨u,v⟩ := mem_filter.mp e
    obtain ⟨w,z⟩ := mem_product.mp u
    obtain ⟨bx,ax,hx⟩ := (show x ≠ b ∧ x ≠ a ∧ x ∈ P by simpa [X] using w)
    obtain ⟨by',ay,hy⟩ := (show y ≠ b ∧ y ≠ a ∧ y ∈ P by simpa [X] using z)
    exact ⟨hx,hy,ax.symm,ay.symm,bx.symm,by'.symm,by intro g; subst y; exact v.1 rfl,v⟩
  have small : E.card ≤ 2 * (E.image F).card := by
    apply card_le_mul_card_image
    intro Q hQ
    obtain ⟨⟨x,y⟩,e,rfl⟩ := mem_image.mp hQ
    apply le_trans (b := ({(x,y),(y,x)} : Finset (Pt × Pt)).card)
    · apply card_le_card
      rintro ⟨u,v⟩ h'
      obtain ⟨g,t⟩ := mem_filter.mp h'
      obtain ⟨_,_,au,av,bu,bv,uv,_⟩ := info g
      have hu : u ∈ F (x,y) := t ▸ (by simp [F] : u ∈ F (u,v))
      have hv : v ∈ F (x,y) := t ▸ (by simp [F] : v ∈ F (u,v))
      simp [F,au.symm,av.symm,bu.symm,bv.symm] at hu hv
      simp only [mem_insert,mem_singleton,Prod.mk.injEq]
      grind
    · exact card_le_two
  have sub : E.image F ⊆ ((P.powersetCard 4).filter fun Q =>
      a ∈ Q ∧ b ∈ Q ∧ HasDistinctCircumradii Q) := by
    intro Q hQ
    obtain ⟨⟨x,y⟩,e,rfl⟩ := mem_image.mp hQ
    obtain ⟨hx,hy,ax,ay,bx,by',xy,cl⟩ := info e
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩, by simp [F], by simp [F],
      valid gp ha hb hx hy hab ax ay bx by' cl⟩
    · simp [F,Finset.insert_subset_iff,ha,hb,hx,hy]
    · simp [F,hab,ax,ay,bx,by',xy]
  exact le_trans (by omega : 199 ≤ (E.image F).card) (card_le_card sub)
end
end Rank62
/- Sparse subsets forced by failure to augment a matching. -/
namespace Matching63
open Finset Star53 Mirror57 Viewer58 EuclideanGeometry Erdos827 Rank62
open scoped Classical
noncomputable section
variable {P X Y R : Finset Pt} {a b x y : Pt}

def Packing (a b : Pt) (X : Finset Pt) (M : Finset (Finset Pt)) : Prop :=
  (∀ e ∈ M, e ⊆ X ∧ e.card = 2 ∧ HasDistinctCircumradii (insert a (insert b e))) ∧
  (M : Set (Finset Pt)).Pairwise Disjoint

def Adj (a b x y : Pt) := x ≠ y ∧ HasDistinctCircumradii {a,b,x,y}

theorem rev (p : Adj a b x y) : Adj a b y x :=
  ⟨p.1.symm,by rw [show ({a,b,y,x} : Finset Pt) = {a,b,x,y} by ext; simp; tauto]; exact p.2⟩

def Has (a b : Pt) (X : Finset Pt) (k : ℕ) := ∃ M, Packing a b X M ∧ M.card = k

theorem grow {k} (m : Has a b Y k) (sub : Y ⊆ X)
    (hx : x ∈ X) (hy : y ∈ X) (nx : x ∉ Y) (ny : y ∉ Y)
    (g : Adj a b x y) : Has a b X (k+1) := by
  obtain ⟨M,⟨edges,pair⟩,count⟩ := m
  have disj (e) (he : e ∈ M) : Disjoint ({x,y} : Finset Pt) e := by
    have xe : x ∉ e := fun hx => nx ((edges e he).1 hx)
    have ye : y ∉ e := fun hy => ny ((edges e he).1 hy)
    simp [disjoint_insert_left,xe,ye]
  have fresh : ({x,y} : Finset Pt) ∉ M := by
    intro he
    exact Finset.disjoint_left.mp (disj _ he) (by simp : x ∈ ({x,y} : Finset Pt)) (by simp)
  refine ⟨insert {x,y} M,⟨?_,?_⟩,by rw [card_insert_of_notMem fresh,count]⟩
  · intro e he
    rcases mem_insert.mp he with rfl | em
    · exact ⟨by simp [insert_subset_iff,hx,hy],card_pair g.1,g.2⟩
    · exact ⟨(edges e em).1.trans sub,(edges e em).2⟩
  · rw [Finset.coe_insert, Set.pairwise_insert]
    exact ⟨pair,fun e he _ => ⟨disj e he,(disj e he).symm⟩⟩

theorem addCost {k : ℕ} (nx : x ∉ Y) (d : (Y.filter (Adj a b x)).card ≤ k) :
    tally (insert x Y) (Adj a b) ≤ tally Y (Adj a b) + 2*k := by
  have e : (∑ z ∈ Y, if Adj a b x z then 1 else (0 : ℕ)) =
      (Y.filter (Adj a b x)).card := by rw [← sum_filter]; simp
  have sym (z : Pt) : Adj a b z x ↔ Adj a b x z := ⟨rev,rev⟩
  have no : ¬ Adj a b x x := fun h => h.1 rfl
  unfold tally
  rw [sum_insert nx, sum_insert nx, if_neg no]
  simp only [sum_insert nx, sum_add_distrib]
  have e' : (∑ z ∈ Y, if Adj a b z x then 1 else (0 : ℕ)) =
      (Y.filter (Adj a b x)).card := by
    rw [← e]; apply sum_congr rfl; intro z _; simp only [sym z]
  omega

theorem sparse (m : ℕ) (yes : Has a b X m) (no : ¬ Has a b X (m+1)) :
    ∃ Y R : Finset Pt, Y ⊆ X ∧ R ⊆ Y ∧ Y.card + m = X.card ∧
      Y.card ≤ R.card + m ∧ Has a b (X \ R) m ∧ tally Y (Adj a b) ≤ m*(m+1) := by
  induction m generalizing X with
  | zero =>
    refine ⟨X,X,Subset.rfl,Subset.rfl,by simp,by simp,⟨∅,⟨by simp,by simp⟩,rfl⟩,?_⟩
    have none (x) (hx : x ∈ X) (y) (hy : y ∈ X) : ¬ Adj a b x y := fun p =>
      no (grow (Y := ∅) ⟨∅,⟨by simp,by simp⟩,rfl⟩ (empty_subset X) hx hy (by simp) (by simp) p)
    unfold tally
    apply le_of_eq
    apply sum_eq_zero
    intro x hx
    apply sum_eq_zero
    intro y hy
    exact if_neg (none x hx y hy)
  | succ m ih =>
    obtain ⟨M,⟨edges,pair⟩,count⟩ := yes
    obtain ⟨e,he⟩ := card_pos.mp (by omega : 0 < M.card)
    obtain ⟨sube,ce,good⟩ := edges e he
    obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp ce
    obtain ⟨hx,hy⟩ : x ∈ X ∧ y ∈ X := by simpa [insert_subset_iff] using sube
    let Z := (X.erase x).erase y
    have sub : Z ⊆ X := (erase_subset _ _).trans (erase_subset _ _)
    have nx : x ∉ Z := by simp [Z]
    have ny : y ∉ Z := by simp [Z]
    have cz : Z.card + 2 = X.card := by
      have t := card_le_card sube
      rw [card_pair xy] at t
      unfold Z
      rw [card_erase_of_mem (mem_erase.mpr ⟨xy.symm,hy⟩),card_erase_of_mem hx]
      omega
    have yesZ : Has a b Z m := by
      refine ⟨M.erase {x,y},⟨?_,?_⟩,by rw [card_erase_of_mem he,count]; omega⟩
      · intro f hf
        obtain ⟨ne,fm⟩ := mem_erase.mp hf
        refine ⟨?_,(edges f fm).2⟩
        intro w hw
        have nw := disjoint_left.mp (pair fm he ne) hw
        simp [Z,(edges f fm).1 hw]
        simp at nw
        tauto
      · intro f hf g hg ne
        exact pair (mem_of_mem_erase hf) (mem_of_mem_erase hg) ne
    have noZ : ¬ Has a b Z (m+1) := fun h => no (grow h sub hx hy nx ny ⟨xy,good⟩)
    obtain ⟨Y,R,yz,ry,cy,cr,pm,t⟩ := ih yesZ noZ
    have rz := ry.trans yz
    have rx := rz.trans sub
    have xr : x ∉ R := fun h => nx (rz h)
    have yr : y ∉ R := fun h => ny (rz h)
    have pack : Has a b (X \ R) (m+1) :=
      grow pm (sdiff_subset_sdiff sub Subset.rfl) (mem_sdiff.mpr ⟨hx,xr⟩)
        (mem_sdiff.mpr ⟨hy,yr⟩) (fun h => nx (mem_sdiff.mp h).1)
        (fun h => ny (mem_sdiff.mp h).1) ⟨xy,good⟩
    have low : ∃ z ∈ X, z ∉ Y ∧ (R.filter (Adj a b z)).card ≤ 1 := by
      by_cases ax : (R.filter (Adj a b x)).card ≤ 1
      · exact ⟨x,hx,fun h => nx (yz h),ax⟩
      refine ⟨y,hy,fun h => ny (yz h),?_⟩
      by_contra! ay
      obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (R.filter (Adj a b y)).card by omega)
      obtain ⟨ur,au⟩ := mem_filter.mp hu
      obtain ⟨v,hv,vu⟩ := exists_mem_ne (show 1 < (R.filter (Adj a b x)).card by omega) u
      obtain ⟨vr,av⟩ := mem_filter.mp hv
      let W := (X.erase y).erase u
      have w : Z \ R ⊆ W := by
        intro z hz
        obtain ⟨zz,zr⟩ := mem_sdiff.mp hz
        exact mem_erase.mpr ⟨fun e => zr (e.symm ▸ ur),
          mem_erase.mpr ⟨fun e => ny (e ▸ zz),sub zz⟩⟩
      have xw : x ∈ W := mem_erase.mpr ⟨fun e => xr (e.symm ▸ ur),mem_erase.mpr ⟨xy,hx⟩⟩
      have vw : v ∈ W := mem_erase.mpr ⟨vu,mem_erase.mpr ⟨fun e => yr (e ▸ vr),rx vr⟩⟩
      have m1 := grow pm w xw vw (fun h => nx (mem_sdiff.mp h).1)
        (fun h => (mem_sdiff.mp h).2 vr) av
      exact no (grow m1 ((erase_subset _ _).trans (erase_subset _ _)) hy (rx ur)
        (by simp [W]) (by simp [W]) au)
    obtain ⟨z,zx,zy,l⟩ := low
    have deg : (Y.filter (Adj a b z)).card ≤ m+1 := by
      have s : Y.filter (Adj a b z) ⊆ (Y \ R) ∪ R.filter (Adj a b z) := by
        intro w hw
        obtain ⟨wy,aw⟩ := mem_filter.mp hw
        by_cases wr : w ∈ R
        · exact mem_union_right _ (mem_filter.mpr ⟨wr,aw⟩)
        · exact mem_union_left _ (mem_sdiff.mpr ⟨wy,wr⟩)
      have c := (card_le_card s).trans (card_union_le _ _)
      rw [card_sdiff_of_subset ry] at c
      omega
    refine ⟨insert z Y,R,insert_subset zx (yz.trans sub),ry.trans (subset_insert _ _),
      by rw [card_insert_of_notMem zy]; omega,by rw [card_insert_of_notMem zy]; omega,pack,?_⟩
    exact (addCost zy deg).trans (by nlinarith)

theorem nine (h : Cap P) (gp : InGeneralPosition (P : Set Pt))
    (size : P.card = 37) (ha : a ∈ P) (hb : b ∈ P) (ab : a ≠ b) :
    ∃ M, Packing a b ((P.erase a).erase b) M ∧ M.card = 9 := by
  let X := (P.erase a).erase b
  have v : Viewers P X a b :=
    ⟨(erase_subset _ _).trans (erase_subset _ _),ha,hb,ab,by simp [X],by simp [X]⟩
  have n : X.card = 35 := by
    unfold X
    rw [card_erase_of_mem (mem_erase.mpr ⟨ab.symm,hb⟩),card_erase_of_mem ha,size]
  suffices all : ∀ m : ℕ, m ≤ 9 → Has a b X m from all 9 le_rfl
  intro m lim
  induction m with
  | zero => exact ⟨∅,⟨by simp,by simp⟩,rfl⟩
  | succ m ih =>
    by_contra no
    obtain ⟨Y,R,yx,_,cy,_,_,t⟩ := sparse m (ih (by omega)) no
    have vy : Viewers P Y a b := ⟨yx.trans v.1,ha,hb,ab,fun q => v.2.2.2.2.1 (yx q),
      fun q => v.2.2.2.2.2 (yx q)⟩
    have u := cleanBound h gp vy (by omega) (by omega)
    have l : tally Y (Clean a b) ≤ tally Y (Adj a b) := by
      unfold tally
      apply sum_le_sum
      intro x hx
      apply sum_le_sum
      intro y hy
      by_cases cl : Clean a b x y
      · obtain ⟨xp,xa,xb⟩ := point vy hx
        obtain ⟨yp,ya,yb⟩ := point vy hy
        have ad : Adj a b x y := ⟨by intro e; subst y; exact cl.1 rfl,
          valid gp ha hb xp yp ab xa.symm ya.symm xb.symm yb.symm cl⟩
        simp [ad,cl]
      · simp [cl]
    have w : m*(m+1) ≤ 8*9 := Nat.mul_le_mul (by omega) lim
    omega
end
end Matching63

theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R3_H2_R1.H1 := by
  intro X size gp cap a ha b hb ab
  exact ⟨Rank62.through_pair cap gp size ha hb ab, Matching63.nine cap gp size ha hb ab⟩
