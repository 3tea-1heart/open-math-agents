import OMAReductions.R_Erdos982_erdos_982_R1_H2_R1_H2_R1_H2_R1

/-
# Erdős 982. A criterion using squared base-to-side ratios

Credit: @NikitaSergeev07

For every nondegenerate isosceles triangle with pin i and targets x,y,
put q = |x-y|²/|x-i|². If all these ratios belong to one proper ideal
of a subring of ℂ, n points in the real plane with no three collinear
have at least n²/2 distinct positive distances summed over the pins.
See ratio_average. Even if each target is allowed to exempt one pin
of its choice, some pin still sees at least floor(n/2) positive
distances (exceptional_bound). No coordinate field is specified.

For example, both criteria apply when the ratios being tested can be
written with even numerator and odd denominator. More generally one
can use any single prime (relative_ratio and two_bad_pins).

For complex coordinates put t = (x-y)/(x-i). Equality of the sides
gives t² = q(t-1). Pass to a prime above the given ideal in the
integral closure. Each t belongs to that prime. On any subset S
with at least two points, take the module M spanned by differences
of points in S. Nakayama's lemma in determinant form shows that
M ≠ P M. Membership in a fixed coset modulo P M gives a nonconstant
binary coloring that is preserved by the tested equalities.

We use the counting bounds of @Ethant35 in the ancestor reduction,
based on Wu and Peng, https://hexagonmath.org/pdf/2612.00264v1.
With exceptional pins each mixed pin-radius pair uses one target on
the small side at that target's exceptional pin, leaving a sufficiently
sparse cut.

A low-sum subset has a smaller or equal subset of size s on which
at most s-1 witnessed ties suffice to connect the targets, even after
the exceptions are chosen. Every connecting sample generates the unit
ideal by its ratios. In H1 such a sample consists of rational ratios
whose reduced numerators have no common prime factor. In H2 a target
participates in irrational ratios at two different pins, and a
connecting sample is available for every assignment of exceptions.
Both geometric residual questions remain open.
-/

namespace OMA.R_Erdos982_erdos_982_R1_H2_R1_H2_R1_H2_R1_H2_R1

open EuclideanGeometry Finset
open scoped Classical ComplexConjugate
open OMA.R_Erdos982_erdos_982_R1_H2_R1_H2_R1 OMA.R_Erdos982_erdos_982_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ m : ℕ, 7 ≤ m → ∀ [NeZero (2*m)] (p : Fin (2*m) → ℝ²),
  Function.Injective p → IsCcwConvexPolygon p → p 0 = 0 →
  (∀ v, ∃ r : ℝ, 2 < ((univ.erase v).filter (fun j ↦ dist (p v) (p j) = r)).card) →
  let d := fun i j ↦ dist (p i) (p j)
  (∀ q : Fin (2*m) → ℝ², Function.Injective q → IsCcwConvexPolygon q →
    (∀ i x y, d i x = d i y → dist (q i) (q x) = dist (q i) (q y)) →
    (univ.filter (fun i ↦ ∀ j, ∃ r : ℚ, (r : ℝ) = q i j)).card < m ∧
    ∀ c : ℝ², ∀ r : ℝ, (univ.filter (fun i ↦ dist (q i) c = r)).card ≤ 2*m-4) →
  ∀ T : Finset (Fin (2*m)), 2 ≤ T.card →
    2*(∑ i ∈ T, (T.image (d i)).card) ≤ T.card^2 →
    (∃ F : Finset (Fin (2*m) × Fin (2*m) × Fin (2*m)), F.card+1 ≤ T.card ∧
      (∀ i x y, (i,x,y) ∈ F → i ∈ T ∧ x ∈ T ∧ y ∈ T ∧ x ≠ y ∧ d i x = d i y ∧
        ∃ q : ℚ, (q : ℝ)*(d i x)^2 = (d x y)^2) ∧
      (∀ f : Fin (2*m) → ℤ, (∀ i x y, (i,x,y) ∈ F → f x = f y) →
        ∀ a ∈ T, ∀ b ∈ T, f a = f b) ∧
      ∀ k : ℤ, Prime k → ∃ i x y, (i,x,y) ∈ F ∧
        ¬∃ a b : ℤ, k ∣ a ∧ ¬k ∣ b ∧ (a : ℝ)*(d i x)^2 = (b : ℝ)*(d x y)^2) →
    ∃ i, m < (univ.image (d i)).card

def H2 : Prop := ∀ m : ℕ, 7 ≤ m → ∀ [NeZero (2*m)] (p : Fin (2*m) → ℝ²),
  Function.Injective p → IsCcwConvexPolygon p → p 0 = 0 →
  (∀ v, ∃ r : ℝ, 2 < ((univ.erase v).filter (fun j ↦ dist (p v) (p j) = r)).card) →
  let d := fun i j ↦ dist (p i) (p j)
  (∀ q : Fin (2*m) → ℝ², Function.Injective q → IsCcwConvexPolygon q →
    (∀ i x y, d i x = d i y → dist (q i) (q x) = dist (q i) (q y)) →
    (univ.filter (fun i ↦ ∀ j, ∃ r : ℚ, (r : ℝ) = q i j)).card < m ∧
    ∀ c : ℝ², ∀ r : ℝ, (univ.filter (fun i ↦ dist (q i) c = r)).card ≤ 2*m-4) →
  ∀ T : Finset (Fin (2*m)), 2 ≤ T.card →
    2*(∑ i ∈ T, (T.image (d i)).card) ≤ T.card^2 →
    (∀ e : Fin (2*m) → Fin (2*m), ∃ F : Finset (Fin (2*m) × Fin (2*m) × Fin (2*m)),
      F.card+1 ≤ T.card ∧
      (∀ i x y, (i,x,y) ∈ F → i ∈ T ∧ x ∈ T ∧ y ∈ T ∧ x ≠ y ∧ i ≠ e x ∧ d i x = d i y) ∧
      (∀ f : Fin (2*m) → ℤ, (∀ i x y, (i,x,y) ∈ F → f x = f y) →
        ∀ a ∈ T, ∀ b ∈ T, f a = f b) ∧
      ∀ (R : Subring ℂ) (I : Ideal R), (∀ i x y, (i,x,y) ∈ F →
        ∃ r ∈ I, (r : ℂ)*(d i x : ℂ)^2 = (d x y : ℂ)^2) → I = ⊤) →
    (∃ x ∈ T, ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧
      (∃ y ∈ T, x ≠ y ∧ d i x = d i y ∧ ¬∃ q : ℚ, (q : ℝ)*(d i x)^2 = (d x y)^2) ∧
       ∃ y ∈ T, x ≠ y ∧ d j x = d j y ∧ ¬∃ q : ℚ, (q : ℝ)*(d j x)^2 = (d x y)^2) →
    ∃ i, m < (univ.image (d i)).card

/-- The complex side ratio satisfies a monic polynomial over
the ring of squared length ratios. -/
theorem phase_relation {v w r : ℂ} (hv : v ≠ 0)
    (he : v * conj v = w * conj w)
    (hr : r * (v * conj v) = (v-w) * conj (v-w)) :
    ((v-w)/v)^2 = r * ((v-w)/v - 1) := by
  rw [map_sub] at hr
  field_simp
  apply mul_right_cancel₀ (show conj v ≠ 0 from (map_ne_zero _).mpr hv)
  linear_combination (v-w)*he + w*hr

open Polynomial in
theorem phase_integral {R : Subring ℂ} {r : R} {s : ℂ}
    (h : s^2 = (r : ℂ)*(s-1)) : IsIntegral R s := by
  refine ⟨X^2 - C r*(X - 1),monic_X_pow_sub ?_,?_⟩
  · apply lt_of_le_of_lt (degree_mul_le _ _)
    apply lt_of_le_of_lt (add_le_add degree_C_le (degree_sub_le _ _))
    norm_num
  · simp only [eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,eval₂_one]
    exact sub_eq_zero.mpr h

/-- Lift a common ideal to the integral closure. The side ratio
is zero in a residue field if its square is. -/
theorem lift_ratio_ideal {R : Subring ℂ} (I : Ideal R) (hI : I ≠ ⊤) :
    ∃ P : Ideal (integralClosure R ℂ), P ≠ ⊤ ∧
      ∀ (r : R), r ∈ I → ∀ s : ℂ, s^2 = (r : ℂ)*(s-1) →
        ∃ x ∈ P, (x : ℂ) = s := by
  let T := integralClosure R ℂ
  obtain ⟨J,hJ,hIJ⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨P,hP,hPJ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := T) J (by
    intro x hx
    have hx' : algebraMap R T x = algebraMap R T 0 :=
      (RingHom.mem_ker.mp hx).trans (map_zero _).symm
    rw [FaithfulSMul.algebraMap_injective R T hx']
    exact J.zero_mem)
  refine ⟨P,hP.ne_top,?_⟩
  intro r hr s hs
  let x : T := ⟨s,(mem_integralClosure_iff R ℂ).mpr (phase_integral hs)⟩
  refine ⟨x,hP.mem_of_pow_mem 2 ?_,rfl⟩
  have he : x^2 = algebraMap R T r * (x-1) := by
    apply Subtype.ext
    exact hs
  rw [he,mul_comm]
  apply Ideal.mul_mem_left
  rw [← Ideal.mem_comap,hPJ]
  exact hIJ hr

/-- The finite displacement module cannot equal I times itself.
The nonzero displacement rules out a nonzero annihilator. -/
theorem module_split {R : Subring ℂ} {T : Subalgebra R ℂ}
    {ι : Type} (S : Finset ι) (z : ι → ℂ) (P : Ideal T) (hP : P ≠ ⊤)
    {a b : ι} (_ha : a ∈ S) (hb : b ∈ S) (hne : z b ≠ z a) :
    ∃ f : ι → ℤ, (∃ c ∈ S, f a ≠ f c) ∧
      ∀ i ∈ S, ∀ x ∈ S, ∀ y : ι, ∀ t ∈ P,
        z x-z y = (t : ℂ)*(z x-z i) → f x = f y := by
  let v := fun i ↦ z i - z a
  let M := Submodule.span T (v '' (↑S : Set ι))
  let V := P • M
  have hmem (i : ι) (hi : i ∈ S) : v i ∈ M := Submodule.subset_span ⟨i,hi,rfl⟩
  have hsep : ∃ c ∈ S, v c ∉ V := by
    by_contra! hin
    have hle : M ≤ P • M := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      exact hin i hi
    obtain ⟨r,hr,hzero⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
      P M (Submodule.fg_span (S.finite_toSet.image v)) hle
    have hh : (r : ℂ) * (z b-z a) = 0 := hzero _ (hmem b hb)
    have hz : r = 0 := Subtype.ext ((mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hne))
    have hone := P.neg_mem hr
    rw [hz,zero_sub,neg_neg] at hone
    apply hP
    apply top_unique
    intro x _
    simpa using Ideal.mul_mem_left P x hone
  obtain ⟨c,hc,hn⟩ := hsep
  refine ⟨(fun i ↦ if v i ∈ V then 0 else 1),⟨c,hc,?_⟩,?_⟩
  · have hm : v a ∈ V := by simp only [v, sub_self, V.zero_mem]
    simp [hm,hn]
  intro i hi x hx y t ht he
  have hd : v x-v y ∈ V := by
    have h : v x-v y = t • (v x-v i) := by
      change z x-z a-(z y-z a) = (t : ℂ)*(z x-z a-(z i-z a))
      simpa only [sub_sub_sub_cancel_right] using he
    rw [h]
    exact Submodule.smul_mem_smul ht (M.sub_mem (hmem x hx) (hmem i hi))
  have heq : v x ∈ V ↔ v y ∈ V := by
    constructor
    · intro h
      simpa only [sub_sub_cancel] using V.sub_mem h hd
    · intro h
      simpa only [sub_add_cancel] using V.add_mem hd h
  simp only [heq]

/-- Planar coordinates as complex numbers, with no choice of
orientation or isometry needed in the hypothesis. -/
theorem complex_coordinates {ι : Type} (p : ι → ℝ²) (hp : Function.Injective p) :
    ∃ z : ι → ℂ, Function.Injective z ∧ ∀ i j,
      (z i-z j) * conj (z i-z j) = (dist (p i) (p j) : ℂ)^2 := by
  let z := fun i ↦ (p i 0 : ℂ) + (p i 1 : ℂ)*Complex.I
  have he (i j : ι) : (z i-z j) * conj (z i-z j) = (dist (p i) (p j) : ℂ)^2 := by
    rw [Complex.mul_conj, ← Complex.ofReal_pow, dist_sq_coord]
    apply congrArg Complex.ofReal
    simp [z,Complex.normSq_apply,pow_two]
  refine ⟨z,?_,he⟩
  intro i j hij
  have hz := he i j
  rw [hij,sub_self,zero_mul] at hz
  exact hp (dist_eq_zero.mp (Complex.ofReal_eq_zero.mp (sq_eq_zero_iff.mp hz.symm)))

/-- On any subset with a common proper ideal of selected chord ratios,
there is a nonconstant binary coloring preserved by the prescribed equal distances. -/
theorem ratio_coloring {ι : Type} (good : ι → ι → ι → Prop) (p : ι → ℝ²) (hp : Function.Injective p)
    (S : Finset ι) (hs : 2 ≤ S.card) {R : Subring ℂ} (I : Ideal R) (hI : I ≠ ⊤)
    (hq : ∀ i ∈ S, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → good i x y → dist (p i) (p x) = dist (p i) (p y) →
      ∃ r ∈ I, (r : ℂ)*(dist (p i) (p x) : ℂ)^2 = (dist (p x) (p y) : ℂ)^2) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ f : ι → ℤ, f a ≠ f b ∧
      ∀ i ∈ S, ∀ x ∈ S, ∀ y ∈ S, good i x y → dist (p i) (p x) = dist (p i) (p y) → f x = f y := by
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < S.card by omega)
  obtain ⟨z,hz,hd⟩ := complex_coordinates p hp
  obtain ⟨P,hP,hphase⟩ := lift_ratio_ideal I hI
  obtain ⟨f,⟨c,hc,hac⟩,hf⟩ := module_split S z P hP ha hb (hz.ne hab.symm)
  refine ⟨a,ha,c,hc,f,hac,?_⟩
  intro i hi x hx y hy hg hxy
  by_cases h : x = y
  · rw [h]
  have hxi : x ≠ i := by
    rintro rfl
    rw [dist_self] at hxy
    exact h (hp (dist_eq_zero.mp hxy.symm))
  obtain ⟨r,hr,he⟩ := hq i hi x hx y hy h hg hxy
  have hv := sub_ne_zero.mpr (hz.ne hxi)
  have hphase' := phase_relation (w := z y-z i) (r := (r : ℂ)) hv (by
    rw [hd,hd,dist_comm (p x),dist_comm (p y),hxy]) (by
    rw [sub_sub_sub_cancel_right,hd,hd,dist_comm (p x) (p i),he])
  obtain ⟨t,ht,ht'⟩ := hphase r hr _ hphase'
  apply hf i hi x hx y t ht
  rw [ht',sub_sub_sub_cancel_right,div_mul_cancel₀ _ hv]

/-- No three points may lie on any one perpendicular bisector. -/
theorem general_position {n : ℕ} (p : Fin n → ℝ²) (hp : Function.Injective p)
    (hgen : ∀ i j k, i < j → j < k → ¬Collinear ℝ ({p i,p j,p k} : Set ℝ²)) :
    ∀ x y, x ≠ y → (univ.filter (fun i ↦ dist (p i) (p x) = dist (p i) (p y))).card ≤ 2 := by
  intro x y hxy
  apply at_most_two
  intro i j k hi hj hk hij hjk
  apply hgen i j k hij hjk
  apply (e654_collinear_perpBisector _ _ (hp.ne hxy)).subset
  intro z hz
  rcases hz with rfl | rfl | rfl
  · exact AffineSubspace.mem_perpBisector_iff_dist_eq.mpr (mem_filter.mp hi).2
  · exact AffineSubspace.mem_perpBisector_iff_dist_eq.mpr (mem_filter.mp hj).2
  · exact AffineSubspace.mem_perpBisector_iff_dist_eq.mpr (mem_filter.mp hk).2

/-- For n ≥ 2 points in general position a single ideal containing
all squared base-to-side ratios gives the full rational-plane average.
No coordinate field hypothesis is required. -/
theorem ratio_average {n : ℕ} (hn : 2 ≤ n) (p : Fin n → ℝ²) (hp : Function.Injective p)
    (hgen : ∀ i j k, i < j → j < k → ¬Collinear ℝ ({p i,p j,p k} : Set ℝ²))
    {R : Subring ℂ} (I : Ideal R) (hI : I ≠ ⊤)
    (hq : ∀ i x y, x ≠ y → dist (p i) (p x) = dist (p i) (p y) →
      ∃ r ∈ I, (r : ℂ)*(dist (p i) (p x) : ℂ)^2 = (dist (p x) (p y) : ℂ)^2) :
    n^2 ≤ 2*(∑ i, {r : ℝ | ∃ j : Fin n, j ≠ i ∧ r = dist (p i) (p j)}.ncard) := by
  let d := fun i j ↦ dist (p i) (p j)
  have hself (x y : Fin n) (hxy : x ≠ y) : d x x ≠ d x y := by
    unfold d
    rw [dist_self]
    exact (dist_pos.mpr (hp.ne hxy)).ne
  have hh := model_sum_bound d (general_position p hp hgen) hself univ
    (by simpa using hn) (by
      intro S _ hsize
      obtain ⟨a,ha,b,hb,f,hneq,hf⟩ := ratio_coloring (fun _ _ _ ↦ True) p hp S
        (by omega) I hI (fun i _ x _ y _ h _ ↦ hq i x y h)
      refine ⟨a,ha,b,hb,f,(fun _ ↦ 0),?_,?_⟩
      · simpa using sq_pos_of_ne_zero (sub_ne_zero.mpr hneq)
      intro i hi x hx y hy he
      rw [hf i hi x hx y hy trivial he])
  unfold d at hh
  simp_rw [diagonal_count p hp] at hh
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at hh
  omega

/-- When each target is allowed one exceptional pin, the number
of mixed pin-radius pairs is at most the size of the smaller side. -/
theorem mixed_allowance {ι : Type} [DecidableEq ι] (S A B : Finset ι)
    (d : ι → ι → ℝ) (e : ι → ι)
    (h : ∀ i ∈ S, ∀ x ∈ B, ∀ y ∈ A, d i x = d i y → i = e x) :
    (∑ i ∈ S, (A.image (d i) ∩ B.image (d i)).card) ≤ B.card := by
  have hm (i : ι) (hi : i ∈ S) :
      (A.image (d i) ∩ B.image (d i)).card ≤ (B.filter (fun x ↦ i = e x)).card := by
    refine (card_le_card ?_).trans (card_image_le (f := d i))
    intro r hr
    obtain ⟨hya,hxb⟩ := mem_inter.mp hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hxb
    obtain ⟨y,hy,hyx⟩ := mem_image.mp hya
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,h i hi x hx y hy hyx.symm⟩,rfl⟩
  refine (sum_le_sum hm).trans ?_
  simp only [card_filter]
  rw [sum_comm]
  have hu (x : ι) (_ : x ∈ B) : (∑ i ∈ S, if i = e x then 1 else 0) ≤ 1 := by
    rw [sum_ite_eq']
    split <;> omega
  simpa using sum_le_sum hu

theorem color_split {ι : Type} [DecidableEq ι] (S : Finset ι) (f : ι → ℤ)
    {a b : ι} (ha : a ∈ S) (hb : b ∈ S) (hn : f a ≠ f b) :
    ∃ A B, Disjoint A B ∧ A ∪ B = S ∧ 0 < B.card ∧ B.card ≤ A.card ∧
      ∀ x ∈ B, ∀ y ∈ A, f x ≠ f y := by
  let X := S.filter (fun i ↦ f i = f a)
  let Y := S \ X
  have hd : Disjoint X Y := sdiff_disjoint.symm
  have hu : X ∪ Y = S := union_sdiff_of_subset (filter_subset _ _)
  have hx : 0 < X.card := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  have hy : 0 < Y.card := card_pos.mpr ⟨b,mem_sdiff.mpr ⟨hb,fun h ↦ hn (mem_filter.mp h).2.symm⟩⟩
  have hne (x : ι) (hX : x ∈ X) (y : ι) (hY : y ∈ Y) : f x ≠ f y := by
    intro h
    obtain ⟨hS,hnot⟩ := mem_sdiff.mp hY
    exact hnot (mem_filter.mpr ⟨hS,h.symm.trans (mem_filter.mp hX).2⟩)
  rcases le_total X.card Y.card with h | h
  · exact ⟨Y,X,hd.symm,(union_comm _ _).trans hu,hx,h,hne⟩
  exact ⟨X,Y,hd,hu,hy,h,fun x hX y hY ↦ (hne y hY x hX).symm⟩

theorem exceptional_cut {ι : Type} [DecidableEq ι] (p : ι → ℝ²) (hp : Function.Injective p)
    (S : Finset ι) (hs : 2 ≤ S.card) (e : ι → ι)
    {R : Subring ℂ} (I : Ideal R) (hI : I ≠ ⊤)
    (hq : ∀ i ∈ S, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → i ≠ e x → dist (p i) (p x) = dist (p i) (p y) →
      ∃ r ∈ I, (r : ℂ)*(dist (p i) (p x) : ℂ)^2 = (dist (p x) (p y) : ℂ)^2) :
    let d := fun i j ↦ dist (p i) (p j)
    ∃ A B, Disjoint A B ∧ A ∪ B = S ∧ 0 < B.card ∧ B.card ≤ A.card ∧
      (∑ i ∈ S, (A.image (d i) ∩ B.image (d i)).card) ≤ B.card := by
  intro d
  obtain ⟨a,ha,b,hb,f,hn,hf⟩ := ratio_coloring (fun i x _ ↦ i ≠ e x) p hp S hs I hI hq
  obtain ⟨A,B,hd,hu,hb,hba,hsep⟩ := color_split S f ha hb hn
  refine ⟨A,B,hd,hu,hb,hba,mixed_allowance S A B d e ?_⟩
  intro i hi x hx y hy he
  by_contra h
  exact hsep x hx y hy (hf i hi x (by rw [← hu]; exact mem_union_right A hx)
    y (by rw [← hu]; exact mem_union_left B hy) h he)

/-- Each target can exempt all its coincidences at one designated pin.
The designated pins may vary even among the targets of a single polygon. -/
theorem exceptional_bound {n : ℕ} (hn : 2 ≤ n) (p : Fin n → ℝ²)
    (hp : Function.Injective p)
    (hgen : ∀ i j k, i < j → j < k → ¬Collinear ℝ ({p i,p j,p k} : Set ℝ²))
    (e : Fin n → Fin n) {R : Subring ℂ} (I : Ideal R) (hI : I ≠ ⊤)
    (hq : ∀ i x y, x ≠ y → i ≠ e x → dist (p i) (p x) = dist (p i) (p y) →
      ∃ r ∈ I, (r : ℂ)*(dist (p i) (p x) : ℂ)^2 = (dist (p x) (p y) : ℂ)^2) :
    ∃ i, n/2 ≤ {r : ℝ | ∃ j : Fin n, j ≠ i ∧ r = dist (p i) (p j)}.ncard := by
  let d := fun i j ↦ dist (p i) (p j)
  let : NeZero n := ⟨by omega⟩
  have hh := sparse_split_bound d (general_position p hp hgen) univ univ_nonempty (by
    intro S _ hs
    exact exceptional_cut p hp S hs e I hI (fun i _ x _ y _ ↦ hq i x y))
  by_contra! h
  have hlow (i : Fin n) (_ : i ∈ univ) : 2*(univ.image (d i)).card ≤ n := by
    unfold d
    have := diagonal_count p hp i
    have := h i
    omega
  have hl := sum_le_sum hlow
  rw [← mul_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at hl
  rw [card_univ,Fintype.card_fin,pow_two] at hh
  exact hh.not_ge hl

/-- Select at most s−1 witnessed equalities. The target pairs connect
the s vertices even after each target has designated one exceptional pin. -/
theorem spanning_equalities {ι : Type} [DecidableEq ι] (d : ι → ι → ℝ)
    (S : Finset ι) (hs : S.Nonempty) (e : ι → ι)
    (hc : ∀ A B, Disjoint A B → A ∪ B = S → 0 < B.card → B.card ≤ A.card →
      B.card < (∑ i ∈ S, (A.image (d i) ∩ B.image (d i)).card)) :
    ∃ F : Finset (ι × ι × ι), F.card + 1 ≤ S.card ∧
      (∀ i x y, (i,x,y) ∈ F → i ∈ S ∧ x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ i ≠ e x ∧ d i x = d i y) ∧
      (∀ f : ι → ℤ, (∀ i x y, (i,x,y) ∈ F → f x = f y) →
        ∀ a ∈ S, ∀ b ∈ S, f a = f b) := by
  let D := fun X : Finset ι ↦ X.Nonempty ∧
    ∃ F : Finset (ι × ι × ι), F.card + 1 ≤ X.card ∧
      (∀ i x y, (i,x,y) ∈ F → i ∈ S ∧ x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ i ≠ e x ∧ d i x = d i y) ∧
      (∀ f : ι → ℤ, (∀ i x y, (i,x,y) ∈ F → f x = f y) →
        ∀ a ∈ X, ∀ b ∈ X, f a = f b)
  let T := S.powerset.filter D
  have ht : T.Nonempty := by
    obtain ⟨u,hu⟩ := hs
    refine ⟨{u},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hu),
      singleton_nonempty _,∅,by simp,by simp,?_⟩⟩
    simp
  obtain ⟨X,hX,hmax⟩ := T.exists_max_image Finset.card ht
  obtain ⟨hx,hn,F,hF,hf,hconn⟩ := mem_filter.mp hX
  obtain hx := mem_powerset.mp hx
  by_cases he : X = S
  · rw [he] at hF hconn
    exact ⟨F,hF,hf,hconn⟩
  let Y := S \ X
  have hy : Y.Nonempty := sdiff_nonempty.mpr (fun h ↦ he (Subset.antisymm hx h))
  have hd : Disjoint X Y := sdiff_disjoint.symm
  have hu : X ∪ Y = S := union_sdiff_of_subset hx
  have hcross (A B : Finset ι) (hab : Disjoint A B) (hU : A ∪ B = S)
      (hb : B.Nonempty) (hle : B.card ≤ A.card) :
      ∃ i ∈ S, ∃ x ∈ B, ∃ y ∈ A, i ≠ e x ∧ d i x = d i y := by
    by_contra! h
    have hm := mixed_allowance S A B d e (by
      intro i hi x hx y hy he
      by_contra hu
      exact h i hi x hx y hy hu he)
    exact (hc A B hab hU (card_pos.mpr hb) hle).not_ge hm
  obtain ⟨i,hi,x,y,hxy,hei,hdist⟩ : ∃ i ∈ S, ∃ x y,
      ((x ∈ X ∧ y ∈ Y) ∨ (y ∈ X ∧ x ∈ Y)) ∧ i ≠ e x ∧ d i x = d i y := by
    rcases le_total X.card Y.card with h | h
    · obtain ⟨i,hi,x,hx,y,hy,ht⟩ := hcross Y X hd.symm ((union_comm _ _).trans hu) hn h
      exact ⟨i,hi,x,y,.inl ⟨hx,hy⟩,ht⟩
    obtain ⟨i,hi,x,hx,y,hy,ht⟩ := hcross X Y hd hu hy h
    exact ⟨i,hi,x,y,.inr ⟨hy,hx⟩,ht⟩
  have hnew : x ∈ S ∧ y ∈ S ∧ x ≠ y := by
    rcases hxy with ⟨h,j⟩|⟨h,j⟩
    · exact ⟨hx h,(mem_sdiff.mp j).1,fun hxy ↦ (mem_sdiff.mp j).2 (hxy ▸ h)⟩
    exact ⟨(mem_sdiff.mp j).1,hx h,fun hxy ↦ (mem_sdiff.mp j).2 (hxy.symm ▸ h)⟩
  obtain ⟨v,hv,u,hu',hpair⟩ : ∃ v ∈ Y, ∃ u ∈ X, ∀ f : ι → ℤ, f x = f y → f v = f u := by
    rcases hxy with ⟨h,j⟩|⟨h,j⟩
    · exact ⟨y,j,x,h,fun _ h ↦ h.symm⟩
    exact ⟨x,j,y,h,fun _ h ↦ h⟩
  have hcard : (insert v X).card = X.card+1 := card_insert_of_notMem (mem_sdiff.mp hv).2
  have hbig : insert v X ∈ T := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (mem_sdiff.mp hv).1 hx),
      insert_nonempty _ _,insert (i,x,y) F,?_,?_,?_⟩
    · rw [hcard]
      exact Nat.add_le_add_right ((card_insert_le _ _).trans hF) _
    · intro r s t h
      rcases mem_insert.mp h with h | h
      · obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
        exact ⟨hi,hnew.1,hnew.2.1,hnew.2.2,hei,hdist⟩
      exact hf r s t h
    intro f he
    have hc' := hconn f (fun r s t h ↦ he r s t (mem_insert_of_mem h))
    have hh (a : ι) (ha : a ∈ insert v X) : f a = f u := by
      rcases mem_insert.mp ha with rfl | ha
      · exact hpair f (he _ _ _ (mem_insert_self _ _))
      exact hc' a ha u hu'
    exact fun a ha b hb ↦ (hh a ha).trans (hh b hb).symm
  have := hmax _ hbig
  omega

/-- Every connecting sample of nontrivial ties forces its ratios to
generate the unit ideal, in any subring containing those ratios. -/
theorem tree_obstruction {ι : Type} (p : ι → ℝ²) (hp : Function.Injective p)
    (S : Finset ι) (hs : 2 ≤ S.card) (F : Finset (ι × ι × ι))
    (hc : ∀ f : ι → ℤ, (∀ i x y, (i,x,y) ∈ F → f x = f y) →
        ∀ a ∈ S, ∀ b ∈ S, f a = f b)
    (ht : ∀ i x y, (i,x,y) ∈ F → i ∈ S ∧ x ∈ S ∧ y ∈ S ∧ x ≠ y ∧
      dist (p i) (p x) = dist (p i) (p y))
    (R : Subring ℂ) (I : Ideal R)
    (hq : ∀ i x y, (i,x,y) ∈ F → ∃ r ∈ I,
      (r : ℂ)*(dist (p i) (p x) : ℂ)^2 = (dist (p x) (p y) : ℂ)^2) :
    I = ⊤ := by
  by_contra hI
  obtain ⟨a,ha,b,hb,f,hne,hf⟩ := ratio_coloring (fun i x y ↦ (i,x,y) ∈ F) p hp
    S hs I hI (fun i _ x _ y _ _ h _ ↦ hq i x y h)
  apply hne
  refine hc f ?_ a ha b hb
  intro i x y h
  obtain ⟨hi,hx,hy,_,he⟩ := ht i x y h
  exact hf i hi x hx y hy h he

/-- Every low-sum configuration has a subset supporting small universal
obstructions, for arbitrary choices of one exceptional pin per target. -/
theorem obstruction_core {n : ℕ} (p : Fin n → ℝ²) (hp : Function.Injective p)
    (hq : ∀ x y, x ≠ y → (univ.filter (fun i ↦ dist (p i) (p x) = dist (p i) (p y))).card ≤ 2)
    (S : Finset (Fin n)) (hs : S.Nonempty)
    (hlow : 2 * (∑ i ∈ S, (S.image (fun j ↦ dist (p i) (p j))).card) ≤ S.card^2) :
    let d := fun i j ↦ dist (p i) (p j)
    ∃ T ⊆ S, 2 ≤ T.card ∧ 2*(∑ i ∈ T, (T.image (d i)).card) ≤ T.card^2 ∧
      ∀ e : Fin n → Fin n, ∃ F : Finset (Fin n × Fin n × Fin n), F.card+1 ≤ T.card ∧
        (∀ i x y, (i,x,y) ∈ F → i ∈ T ∧ x ∈ T ∧ y ∈ T ∧ x ≠ y ∧ i ≠ e x ∧ d i x = d i y) ∧
        (∀ f : Fin n → ℤ, (∀ i x y, (i,x,y) ∈ F → f x = f y) →
          ∀ a ∈ T, ∀ b ∈ T, f a = f b) ∧
        ∀ (R : Subring ℂ) (I : Ideal R), (∀ i x y, (i,x,y) ∈ F →
          ∃ r ∈ I, (r : ℂ)*(d i x : ℂ)^2 = (d x y : ℂ)^2) → I = ⊤ := by
  intro d
  obtain ⟨T,ht,hne,hl,hc⟩ := mixed_core d hq S hs hlow
  have htwo : 2 ≤ T.card := by
    by_contra! hn
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show T.card = 1 from by have := card_pos.mpr hne; omega)
    simp at hl
  refine ⟨T,ht,htwo,hl,?_⟩
  intro e
  obtain ⟨F,hF,hf,hconn⟩ := spanning_equalities d T hne e (by
    intro A B hd hu hb hba
    by_contra! hm
    have hh := (hc A B hd hu hb hba).2
    have h1 := Nat.mul_le_mul_left (2*T.card^2) hm
    have h2 := Nat.mul_le_mul_right (T.card * B.card^2) hba
    linarith only [hh,h1,h2,Nat.zero_le (A.card*B.card^2)])
  refine ⟨F,hF,hf,hconn,tree_obstruction p hp T htwo F hconn ?_⟩
  intro i x y h
  obtain ⟨hi,hx,hy,hxy,_,he⟩ := hf i x y h
  exact ⟨hi,hx,hy,hxy,he⟩

/-- A residue ring for rational ratios. A common prime divisor of
the numerators, with denominators prime to it, gives a proper ideal. -/
theorem prime_obstruction (p : ℤ) (hp : Prime p) :
    ∃ (R : Subring ℂ) (I : Ideal R), I ≠ ⊤ ∧
      ∀ a b : ℤ, p ∣ a → ¬p ∣ b → ∃ r ∈ I, (b : ℂ)*(r : ℂ) = a := by
  have hm {b d : ℤ} (hb : ¬p ∣ b) (hd : ¬p ∣ d) : ¬p ∣ b*d :=
    fun h ↦ (hp.dvd_or_dvd h).elim hb hd
  let R : Subring ℂ := {
    carrier := {x | ∃ a b : ℤ, ¬p ∣ b ∧ (b : ℂ)*x = a}
    one_mem' := ⟨1,1,hp.not_dvd_one,by simp⟩
    zero_mem' := ⟨0,1,hp.not_dvd_one,by simp⟩
    add_mem' := by
      rintro x y ⟨a,b,hb,hx⟩ ⟨c,d,hd,hy⟩
      refine ⟨a*d+b*c,b*d,hm hb hd,?_⟩
      push_cast
      linear_combination (d:ℂ)*hx+(b:ℂ)*hy
    neg_mem' := by
      rintro x ⟨a,b,hb,hx⟩
      exact ⟨-a,b,hb,by rw [mul_neg,hx,Int.cast_neg]⟩
    mul_mem' := by
      rintro x y ⟨a,b,hb,hx⟩ ⟨c,d,hd,hy⟩
      refine ⟨a*c,b*d,hm hb hd,?_⟩
      push_cast
      rw [mul_mul_mul_comm,hx,hy] }
  let I := Ideal.span ({(p : R)} : Set R)
  refine ⟨R,I,?_,?_⟩
  · intro h
    have h1 : (1 : R) ∈ I := by rw [h]; trivial
    obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp h1
    obtain ⟨a,b,hb,he⟩ := r.property
    have hv : (1 : ℂ) = (p : ℂ)*(r : ℂ) := by exact_mod_cast congrArg (fun x : R ↦ (x : ℂ)) hr
    have hz : (b : ℂ) = (p : ℂ)*a := by rw [← he,mul_left_comm,← hv,mul_one]
    exact hb ⟨a,by exact_mod_cast hz⟩
  intro a b ha hb
  obtain ⟨c,hc⟩ := ha
  have hb' : (b : ℂ) ≠ 0 := by
    exact_mod_cast (show b ≠ 0 from fun h ↦ hb (h ▸ dvd_zero _))
  let u : R := ⟨(c : ℂ)/b,c,b,hb,mul_div_cancel₀ _ hb'⟩
  refine ⟨(p : R)*u,Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),?_⟩
  change (b : ℂ)*((↑(p : R) : ℂ)*((c : ℂ)/b)) = a
  rw [hc]
  push_cast
  rw [mul_left_comm,mul_div_cancel₀ _ hb']

/-- A proper prime ideal suffices for a rational representation using
numerators divisible by the prime and denominators prime to it. -/
theorem relative_ratio {k : ℤ} (hk : Prime k) :
    ∃ (R : Subring ℂ) (I : Ideal R), I ≠ ⊤ ∧
      ∀ u v : ℝ, (∃ a b : ℤ, k ∣ a ∧ ¬k ∣ b ∧ (a : ℝ)*u^2 = (b : ℝ)*v^2) →
        ∃ r ∈ I, (r : ℂ)*(u : ℂ)^2 = (v : ℂ)^2 := by
  obtain ⟨R,I,hI,hr⟩ := prime_obstruction k hk
  refine ⟨R,I,hI,?_⟩
  rintro u v ⟨a,b,ha,hb,he⟩
  obtain ⟨r,hi,hbr⟩ := hr a b ha hb
  refine ⟨r,hi,?_⟩
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast (show b ≠ 0 from fun h ↦ hb (h ▸ dvd_zero _))
  apply mul_left_cancel₀ hb'
  rw [← mul_assoc,hbr]
  exact_mod_cast he

/-- In particular, squared chord ratios on a connecting sample cannot
all have even numerator and odd denominator. The same holds at any prime. -/
theorem coprime_sample {ι : Type} (d : ι → ι → ℝ) (F : Finset (ι × ι × ι))
    (hh : ∀ (R : Subring ℂ) (I : Ideal R), (∀ i x y, (i,x,y) ∈ F →
          ∃ r ∈ I, (r : ℂ)*(d i x : ℂ)^2 = (d x y : ℂ)^2) → I = ⊤)
    (k : ℤ) (hk : Prime k) :
    ∃ i x y, (i,x,y) ∈ F ∧
      ¬∃ a b : ℤ, k ∣ a ∧ ¬k ∣ b ∧ (a : ℝ)*(d i x)^2 = (b : ℝ)*(d x y)^2 := by
  obtain ⟨R,I,hI,hr⟩ := relative_ratio hk
  by_contra! h
  apply hI
  apply hh R
  intro i x y ht
  apply hr
  exact h i x y ht

/-- A target must have at least two distinct exceptional pins for
any fixed arithmetic test failing the common-ideal criterion. -/
theorem double_failure {ι : Type} (S : Finset ι) (h : S.Nonempty)
    (good : ι → ι → ι → Prop) (d : ι → ι → ℝ) :
    (∃ e : ι → ι, ∀ i ∈ S, ∀ x ∈ S, ∀ y ∈ S,
      x ≠ y → i ≠ e x → d i x = d i y → good i x y) ∨
    ∃ x ∈ S, ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧
      (∃ y ∈ S, x ≠ y ∧ d i x = d i y ∧ ¬good i x y) ∧
       ∃ y ∈ S, x ≠ y ∧ d j x = d j y ∧ ¬good j x y := by
  let bad := fun x i ↦ i ∈ S ∧ ∃ y ∈ S, x ≠ y ∧ d i x = d i y ∧ ¬good i x y
  obtain ⟨t,_⟩ := h
  let e := fun x ↦ if h : ∃ j, bad x j then h.choose else t
  have he (x : ι) (hb : ∃ j, bad x j) : bad x (e x) := by
    unfold e
    rw [dif_pos hb]
    exact hb.choose_spec
  apply or_iff_not_imp_right.mpr
  intro hn
  refine ⟨e,?_⟩
  intro i hi x hx y hy hxy hie hdist
  by_contra hbad
  have hu : bad x i := ⟨hi,y,hy,hxy,hdist,hbad⟩
  obtain ⟨hv,hw⟩ := he x ⟨i,hu⟩
  exact hn ⟨x,hx,i,hi,e x,hv,hie,hu.2,hw⟩

/-- For every prime, an all-pin failure forces one target to
participate at two different pins in ties whose ratios cannot
have numerator divisible by the prime and denominator prime to it. -/
theorem two_bad_pins {n : ℕ} (hn : 2 ≤ n) (p : Fin n → ℝ²)
    (hp : Function.Injective p)
    (hgen : ∀ i j k, i < j → j < k → ¬Collinear ℝ ({p i,p j,p k} : Set ℝ²))
    (hbad : ∀ i, {r : ℝ | ∃ j : Fin n, j ≠ i ∧ r = dist (p i) (p j)}.ncard < n/2)
    (k : ℤ) (hk : Prime k) :
    let d := fun i j ↦ dist (p i) (p j)
    let good := fun i x y ↦ ∃ a b : ℤ, k ∣ a ∧ ¬k ∣ b ∧ (a : ℝ)*(d i x)^2 = (b : ℝ)*(d x y)^2
    ∃ x i j, i ≠ j ∧
      (∃ y, x ≠ y ∧ d i x = d i y ∧ ¬good i x y) ∧
       ∃ y, x ≠ y ∧ d j x = d j y ∧ ¬good j x y := by
  intro d good
  have hn' : NeZero n := ⟨by omega⟩
  rcases double_failure univ univ_nonempty good d with ⟨e,he⟩|h
  · obtain ⟨R,I,hI,hr⟩ := relative_ratio hk
    obtain ⟨v,hv⟩ := exceptional_bound hn p hp hgen e I hI (by
      intro i x y hxy hei hd
      exact hr _ _ (he i (mem_univ i) x (mem_univ x) y (mem_univ y) hxy hei hd))
    exact False.elim ((hbad v).not_ge hv)
  simpa only [mem_univ,true_and] using h

theorem main : H1 → H2 → OMA.R_Erdos982_erdos_982_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ m hm hz p hp hc h0 htri R L _ hs hreal
  let d := fun i j ↦ dist (p i) (p j)
  obtain ⟨S,hS,hl,_⟩ := hs
  obtain ⟨T,_,hT,hlo,hcore⟩ := obstruction_core p hp (bisector_bound p hp hc) S hS hl
  let good := fun i x y ↦ ∃ q : ℚ, (q : ℝ)*(d i x)^2 = (d x y)^2
  rcases double_failure T (card_pos.mp (by omega)) good d with ⟨e,he⟩ | hfan
  · obtain ⟨F,hF,hf,hconn,hunit⟩ := hcore e
    apply h₁ m hm p hp hc h0 htri hreal T hT hlo
    refine ⟨F,hF,?_,hconn,coprime_sample d F hunit⟩
    intro i x y h
    obtain ⟨hi,hx,hy,hxy,hei,hd⟩ := hf i x y h
    exact ⟨hi,hx,hy,hxy,hd,he i hi x hx y hy hxy hei hd⟩
  exact h₂ m hm p hp hc h0 htri hreal T hT hlo hcore hfan

end OMA.R_Erdos982_erdos_982_R1_H2_R1_H2_R1_H2_R1_H2_R1
