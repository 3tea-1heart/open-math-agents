import OMAReductions.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R2_H2_R1
import Mathlib.RingTheory.Smooth.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Real.Hyperreal

-- Reduction can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R2.H2.R1.H2.R1 of step can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R2.H2.R1.H2
-- Credit: @jobiweiss

namespace OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R2_H2_R1_H2_R1

open Polynomial Algebra Filter
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047

private theorem smoothField (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K] :
    FormallySmooth F K := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F K
  let := hs.isAlgebraic_field
  exact .of_algebraicIndependent_of_isSeparable hs.1

-- Lift a transcendental parameter to any prescribed point above it.
private theorem liftParam {K B : Type} [Field K] [Algebra ℝ K] [CommRing B] [Algebra ℝ B]
    (w : K) (hw : Transcendental ℝ w) (g : B →ₐ[ℝ] K)
    (hg : Function.Surjective g) (hn : IsNilpotent (RingHom.ker g.toRingHom))
    (z : B) (hz : g z = w) :
    ∃ f : K →ₐ[ℝ] B, (∀ a, g (f a) = a) ∧ f w = z := by
  let : Algebra ℝ[X] K := (aeval w : ℝ[X] →ₐ[ℝ] K).toRingHom.toAlgebra
  have hi : Function.Injective (algebraMap ℝ[X] K) := transcendental_iff_injective.mp hw
  let F := FractionRing ℝ[X]
  let : Algebra F K := (IsFractionRing.lift (K := F) hi).toAlgebra
  let : IsScalarTower ℝ[X] F K := IsScalarTower.of_algebraMap_eq fun p =>
    (IsFractionRing.lift_algebraMap hi p).symm
  let : FormallySmooth ℝ[X] F := .of_isLocalization (nonZeroDivisors ℝ[X])
  let := smoothField F K
  let := FormallySmooth.comp ℝ[X] F K
  let : Algebra ℝ[X] B := (aeval z : ℝ[X] →ₐ[ℝ] B).toRingHom.toAlgebra
  let G : B →ₐ[ℝ[X]] K := {
    g.toRingHom with
    commutes' := fun p => by
      change g (aeval z p) = aeval w p
      rw [← aeval_algHom_apply, hz] }
  let f := FormallySmooth.liftOfSurjective (AlgHom.id ℝ[X] K) G hg hn
  have hc (p : ℝ[X]) : f (aeval w p) = aeval z p := f.commutes p
  let F' : K →ₐ[ℝ] B := {
    f.toRingHom with
    commutes' := fun r => by
      have h := hc (C r)
      rw [aeval_C, aeval_C] at h
      exact h }
  refine ⟨F', fun a => FormallySmooth.liftOfSurjective_apply (AlgHom.id ℝ[X] K) G hg hn a, ?_⟩
  have h := hc X
  rw [aeval_X, aeval_X] at h
  exact h

-- A polynomial cannot vanish on an ultrafilter-large part of an injective sequence.
private theorem infiniteParam (w : ℕ → ℝ) (hw : Function.Injective w)
    [Algebra ℝ Hyperreal] (L : (ℕ → ℝ) →ₐ[ℝ] Hyperreal) (hL : ∀ a, L a = Hyperreal.ofSeq a) :
    Transcendental ℝ (L w) := by
  rintro ⟨p,hp,h⟩
  rw [aeval_algHom_apply, hL] at h
  have he : ∀ᶠ n in hyperfilter ℕ, (aeval w p : ℕ → ℝ) n = 0 :=
    (Germ.coe_eq (l := (hyperfilter ℕ : Filter ℕ)) (f := aeval w p) (g := fun _ => 0)).mp h
  have hf := (finite_setOfPred_isRoot hp).preimage hw.injOn
  obtain ⟨n,hn,hne⟩ := (he.and (((show ∀ᶠ n in cofinite, n ∉ w ⁻¹' {x | p.IsRoot x} from by simpa [Filter.mem_cofinite] using hf).filter_mono
    (Nat.hyperfilter_le_atTop.trans Nat.cofinite_eq_atTop.ge)))).exists
  apply hne
  change p.eval (w n) = 0
  rw [← coe_aeval_eq_eval, ← show (Pi.evalAlgHom ℝ (fun _ : ℕ => ℝ) n) w = w n from rfl,
    aeval_algHom_apply]
  exact hn

-- Over a principal nilpotent thickening the ultrapower retains the same nilpotence bound.
private theorem deform {T : Type} [CommRing T] [Algebra ℝ T] (π : T →ₐ[ℝ] ℝ)
    (u : T) (hu : IsNilpotent u) (hp : π u = 0) (hd : ∀ a, π a = 0 → u ∣ a)
    (w : ℕ → ℝ) (hw : Function.Injective w) :
    ∃ F : (ℕ → ℝ) →+* Germ (hyperfilter ℕ : Filter ℕ) T,
      (∀ a, Germ.map π (F a) = Hyperreal.ofSeq a) ∧
      (∀ r : ℝ, F (fun _ => r) = Germ.ofFun (fun _ => algebraMap ℝ T r)) ∧
      F w = Germ.ofFun (fun n => algebraMap ℝ T (w n) + u) := by
  let l : Filter ℕ := hyperfilter ℕ
  let G := Germ l T
  let : Algebra ℝ Hyperreal := Hyperreal.coeRingHom.toRingHom.toAlgebra
  let L : (ℕ → ℝ) →ₐ[ℝ] Hyperreal := {
    toFun := Hyperreal.ofSeq
    map_zero' := rfl
    map_one' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl
    commutes' := fun _ => rfl }
  let J : (ℕ → T) →+* G := Germ.coeRingHom l
  let : Algebra ℝ G := (J.comp (algebraMap ℝ (ℕ → T))).toAlgebra
  have eq (a b : ℕ → ℝ) (h : ∀ n, a n = b n) : L a = L b := congrArg L (funext h)
  let g : G →ₐ[ℝ] Hyperreal := {
    toFun := Germ.map π
    map_zero' := eq (fun _ => π 0) 0 (fun _ => map_zero π)
    map_one' := eq (fun _ => π 1) 1 (fun _ => map_one π)
    map_add' := fun a b => Germ.inductionOn₂ a b fun x y =>
      eq (fun n => π (x n + y n)) (fun n => π (x n) + π (y n)) (fun _ => map_add π _ _)
    map_mul' := fun a b => Germ.inductionOn₂ a b fun x y =>
      eq (fun n => π (x n * y n)) (fun n => π (x n) * π (y n)) (fun _ => map_mul π _ _)
    commutes' := fun r => eq (fun _ => π (algebraMap ℝ T r)) (fun _ => r) (fun _ => π.commutes r) }
  have hg : Function.Surjective g := by
    intro a
    obtain ⟨x, rfl⟩ := Hyperreal.ofSeq_surjective a
    exact ⟨J (fun n => algebraMap ℝ T (x n)), eq _ x (fun n => π.commutes (x n))⟩
  let U := J (fun _ => u)
  have hk : RingHom.ker g.toRingHom ≤ Ideal.span ({U} : Set G) := by
    intro a
    induction a using Germ.inductionOn with
    | _ x =>
      intro hx
      have hx' : ∀ᶠ n in l, π (x n) = 0 :=
        (Germ.coe_eq (l := l) (f := fun n => π (x n)) (g := fun _ => 0)).mp hx
      choose y hy using fun n => show ∃ b, π (x n) = 0 → x n = u * b from by
        by_cases h : π (x n) = 0
        · exact ⟨(hd _ h).choose, fun _ => (hd _ h).choose_spec⟩
        exact ⟨0, fun h' => (h h').elim⟩
      exact Ideal.mem_span_singleton.mpr ⟨J y, (Germ.coe_eq (l := l)
        (f := x) (g := fun n => u * y n)).mpr (hx'.mono hy)⟩
  have hn : IsNilpotent (RingHom.ker g.toRingHom) := by
    obtain ⟨k, hk'⟩ := hu
    have hu' : U ^ k = 0 := by
      dsimp [U]
      rw [← map_pow]
      exact (congrArg J (show (fun _ : ℕ => u) ^ k = 0 by funext; exact hk')).trans (map_zero J)
    refine ⟨k, le_bot_iff.mp ((Ideal.pow_right_mono hk k).trans ?_)⟩
    rw [Ideal.span_singleton_pow, hu', Ideal.span_singleton_eq_bot.mpr rfl]
  have hz : g (J (fun n => algebraMap ℝ T (w n) + u)) = L w := by
    apply eq (fun n => π (algebraMap ℝ T (w n) + u)) w
    intro n
    rw [map_add, hp, add_zero, π.commutes]
    rfl
  obtain ⟨f, hf, he⟩ := liftParam (L w) (infiniteParam w hw L (fun _ => rfl)) g hg hn _ hz
  exact ⟨(f.comp L).toRingHom, fun a => hf (L a), fun r => (f.comp L).commutes r, he⟩

-- A sequence of distinct reciprocal distances yields an actual real base point
-- with a prescribed formal displacement in every chosen finite jet ring.
private theorem obtainJet {T : Type} [CommRing T] [Algebra ℝ T] (π : T →ₐ[ℝ] ℝ)
    (u : T) (hu : IsNilpotent u) (hp : π u = 0) (hd : ∀ a, π a = 0 → u ∣ a)
    (μ b : ℝ) (q : ℕ → Fin 6 → Vec2) (hq : ∀ n, IsCentralConfig μ (q n))
    (hf : ∀ n i, ∑ j : Fin 6, (mass μ j / ‖q n j - q n i‖ ^ 3) •
      (q n j - q n i) = -b • q n i)
    (hw : Function.Injective (fun n => ‖q n 5 - q n 0‖⁻¹)) :
    ∃ (n : ℕ) (X : Fin 2 → Fin 6 → T) (R : Fin 6 → Fin 6 → T),
      (∀ k i, π (X k i) = q n i k) ∧
      (∀ i j, π (R i j) = ‖q n j - q n i‖⁻¹) ∧
      R 0 5 = algebraMap ℝ T ‖q n 5 - q n 0‖⁻¹ + u ∧
      (∀ i j, R i j = R j i) ∧ (∀ i, R i i = 0) ∧
      (∀ i j, i ≠ j → R i j ^ 2 *
        ((X 0 j - X 0 i)^2 + (X 1 j - X 1 i)^2) = 1) ∧
      (∑ i, algebraMap ℝ T (mass μ i) * (X 0 i ^ 2 + X 1 i ^ 2) = 1) ∧
      (∀ k i, ∑ j, algebraMap ℝ T (mass μ j) * R i j ^ 3 * (X k j - X k i) =
        -algebraMap ℝ T b * X k i) := by
  classical
  let l : Filter ℕ := hyperfilter ℕ
  let J : (ℕ → T) →+* Germ l T := Germ.coeRingHom l
  let c := algebraMap ℝ T
  let w : ℕ → ℝ := fun _ => b
  let m : Fin 6 → ℕ → ℝ := fun i _ => mass μ i
  let x : Fin 2 → Fin 6 → ℕ → ℝ := fun k i n => q n i k
  let d : Fin 6 → Fin 6 → ℕ → ℝ := fun i j n => ‖q n j - q n i‖⁻¹
  have norm (v : Vec2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs]
  have force (k : Fin 2) (i : Fin 6) :
      ∑ j, m j * d i j ^ 3 * (x k j - x k i) = -w * x k i := by
    funext n
    have a := congrArg (EuclideanSpace.proj k : Vec2 →L[ℝ] ℝ) (hf n i)
    simp only [map_sum, map_smul, map_sub, smul_eq_mul] at a
    simpa [Finset.sum_apply, m, d, x, w, div_eq_mul_inv, inv_pow, EuclideanSpace.proj] using a
  obtain ⟨F, hF, hc, he⟩ := deform π u hu hp hd (d 0 5) hw
  have rep (a : ℕ → ℝ) : ∃ v : ℕ → T, F a = J v := by
    induction F a using Germ.inductionOn with
    | _ v => exact ⟨v, rfl⟩
  choose X hx using fun k i => rep (x k i)
  choose R hr using fun i j => rep (d i j)
  have hc' (r : ℝ) : F (fun _ => r) = J (fun _ => c r) := hc r
  have hm (i) : F (m i) = J (fun _ => c (mass μ i)) := hc' _
  have hb : F w = J (fun _ => c b) := hc' _
  have ev (a b : ℕ → T) (h : J a = J b) : ∀ᶠ n in l, a n = b n := Germ.coe_eq.mp h
  have base (v : ℕ → T) (a : ℕ → ℝ) (h : F a = J v) : ∀ᶠ n in l, π (v n) = a n := by
    have e := hF a
    rw [h] at e
    exact (Germ.coe_eq (l := l) (f := fun n => π (v n)) (g := a)).mp e
  have ex : ∀ᶠ n in l, ∀ k i, π (X k i n) = q n i k :=
    eventually_all.mpr fun k => eventually_all.mpr fun i => base _ _ (hx k i)
  have er : ∀ᶠ n in l, ∀ i j, π (R i j n) = d i j n :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => base _ _ (hr i j)
  have ew := ev (R 0 5) (fun n => c (d 0 5 n) + u) ((hr 0 5).symm.trans he)
  have es : ∀ᶠ n in l, ∀ i j, R i j n = R j i n := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ev _ _ ?_
    rw [← hr, ← hr]
    exact congrArg F (funext fun n => congrArg Inv.inv (norm_sub_rev _ _))
  have ez : ∀ᶠ n in l, ∀ i, R i i n = 0 := by
    refine eventually_all.mpr fun i => ev (R i i) 0 ?_
    have a : d i i = 0 := by funext n; simp [d]
    rw [← hr, a, map_zero, map_zero]
  have ed : ∀ᶠ n in l, ∀ i j, i ≠ j → R i j n ^ 2 *
      ((X 0 j n - X 0 i n)^2 + (X 1 j n - X 1 i n)^2) = 1 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun hij => ?_
    have a : d i j ^ 2 * ((x 0 j - x 0 i)^2 + (x 1 j - x 1 i)^2) = 1 := by
      funext n
      have h := norm_ne_zero_iff.mpr (sub_ne_zero.mpr ((hq n).1.ne hij.symm))
      have e := inv_mul_cancel₀ (pow_ne_zero 2 h)
      rw [← inv_pow, norm] at e
      exact e
    refine ev (R i j ^ 2 * ((X 0 j - X 0 i)^2 + (X 1 j - X 1 i)^2)) 1 ?_
    simpa only [map_mul, map_pow, map_add, map_sub, map_one, hr, hx] using congrArg F a
  have ei : ∀ᶠ n in l, ∑ i, c (mass μ i) * (X 0 i n ^ 2 + X 1 i n ^ 2) = 1 := by
    have a : ∑ i, m i * (x 0 i ^ 2 + x 1 i ^ 2) = 1 := by
      funext n
      simpa [Finset.sum_apply, m, x, norm] using (hq n).2.2.1
    have e : J (∑ i, (fun _ => c (mass μ i)) * (X 0 i ^ 2 + X 1 i ^ 2)) = J 1 := by
      simpa only [map_sum, map_mul, map_pow, map_add, map_one, hm, hx] using congrArg F a
    simpa only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.one_apply] using ev _ _ e
  have ef : ∀ᶠ n in l, ∀ k i, ∑ j, c (mass μ j) * R i j n ^ 3 * (X k j n - X k i n) =
      -c b * X k i n := by
    refine eventually_all.mpr fun k => eventually_all.mpr fun i => ?_
    have e : J (∑ j, (fun _ => c (mass μ j)) * R i j ^ 3 * (X k j - X k i)) =
        J (-(fun _ => c b) * X k i) := by
      simpa only [map_sum, map_mul, map_pow, map_sub, map_neg, hm, hb, hr, hx] using congrArg F (force k i)
    simpa only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Pi.neg_apply] using ev _ _ e
  obtain ⟨n, hn⟩ := (ex.and (er.and (ew.and (es.and (ez.and (ed.and (ei.and ef))))))).exists
  exact ⟨n, fun k i => X k i n, fun i j => R i j n, hn⟩
-- Collinear uniqueness and finiteness adapted from @minimumnz.
private lemma project_line {μ : ℝ} {q : Fin 6 → Vec2} (hq : IsCentralConfig μ q)
    {e : Vec2} {x : Fin 6 → ℝ} (he : ‖e‖ = 1) (hx : ∀ i, q i = x i • e) :
    Function.Injective x ∧ (∑ i, mass μ i * |x i| ^ 2 = 1) ∧
    ∃ a : ℝ, 0 < a ∧ ∀ i, ∑ j ∈ Finset.univ.erase i,
      (mass μ j / |x j - x i| ^ 3) * (x j - x i) = -a * x i := by
  obtain ⟨hinj, _, hI, ω, hω, hf⟩ := hq
  refine ⟨fun i j hij => hinj (by rw [hx, hx, hij]), ?_, ω ^ 2, sq_pos_of_pos hω, ?_⟩
  · simpa only [hx, norm_smul, he, mul_one, Real.norm_eq_abs] using hI
  · intro i
    have hne : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
    apply smul_left_injective ℝ hne
    simpa only [hx, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs,
      Finset.sum_smul, mul_smul] using hf i

/-- On either half-line the scalar inverse-square force decreases. -/
private lemma line_force_sign (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0)
    (ho : 0 < s ↔ 0 < t) :
    0 ≤ (t - s) * (s / |s| ^ 3 - t / |t| ^ 3) := by
  by_cases h : 0 < s
  · have k := ho.mp h
    rw [abs_of_pos h, abs_of_pos k]
    have id : (t - s) * (s / s ^ 3 - t / t ^ 3) =
        (t - s) ^ 2 * (s + t) / (s ^ 2 * t ^ 2) := by
      field_simp
      ring
    rw [id]
    positivity
  · have h' : s < 0 := lt_of_le_of_ne (le_of_not_gt h) hs
    have k : t < 0 := lt_of_le_of_ne (le_of_not_gt (mt ho.mpr h)) ht
    rw [abs_of_neg h', abs_of_neg k]
    have id : (t - s) * (s / (-s) ^ 3 - t / (-t) ^ 3) =
        (t - s) ^ 2 * (-s + -t) / (s ^ 2 * t ^ 2) := by
      field_simp
      ring
    rw [id]
    have ps : 0 < -s := neg_pos.mpr h'
    have pt : 0 < -t := neg_pos.mpr k
    positivity

/-- The uniqueness part of Moulton's theorem. Pair opposite directed force
terms first, then use equal moments of inertia to compare possibly different
positive rotation parameters. -/
private lemma line_unique (m x y : Fin 6 → ℝ) (hm : ∀ i, 0 < m i)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (ho : ∀ i j, x i < x j ↔ y i < y j)
    (ix : ∑ i, m i * |x i| ^ 2 = 1) (iy : ∑ i, m i * |y i| ^ 2 = 1)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (fx : ∀ i, ∑ j ∈ Finset.univ.erase i, (m j / |x j - x i| ^ 3) * (x j - x i) = -a * x i)
    (fy : ∀ i, ∑ j ∈ Finset.univ.erase i, (m j / |y j - y i| ^ 3) * (y j - y i) = -b * y i) :
    x = y := by
  let K (i j : Fin 6) := m i * (x i - y i) *
    ((m j / |x j - x i| ^ 3) * (x j - x i) - (m j / |y j - y i| ^ 3) * (y j - y i))
  have pair (i j : Fin 6) : 0 ≤ K i j + K j i := by
    by_cases hij : j = i
    · subst j
      simp [K]
    have h := line_force_sign (x j - x i) (y j - y i)
      (sub_ne_zero.mpr (hx.ne hij)) (sub_ne_zero.mpr (hy.ne hij))
      (by simpa only [sub_pos] using ho i j)
    refine (mul_nonneg (mul_pos (hm i) (hm j)).le h).trans_eq ?_
    unfold K
    rw [abs_sub_comm (x i) (x j), abs_sub_comm (y i) (y j)]
    ring
  have paired : 0 ≤ 2 * ∑ i, ∑ j, K i j := by
    have h : 0 ≤ ∑ i, ∑ j, (K i j + K j i) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => pair i j
    simp only [Finset.sum_add_distrib] at h
    rw [Finset.sum_comm (f := fun i j => K j i), ← two_mul] at h
    exact h
  have row (i : Fin 6) :
      ∑ j, K i j = m i * (x i - y i) * (-a * x i - -b * y i) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), show K i i = 0 by simp [K], add_zero]
    dsimp only [K]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, fx i, fy i]
  have balance : 2 * ∑ i, ∑ j, K i j =
      (b - a) * ((∑ i, m i * |x i| ^ 2) - ∑ i, m i * |y i| ^ 2) -
        (a + b) * ∑ i, m i * (x i - y i) ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [row, sq_abs, sq_abs]
    ring
  rw [balance, ix, iy, sub_self, mul_zero, zero_sub, neg_nonneg] at paired
  have hsum : (∑ i, m i * (x i - y i) ^ 2) ≤ 0 :=
    nonpos_of_mul_nonpos_right paired (add_pos ha hb)
  funext i
  have hi := (Finset.single_le_sum
    (f := fun j => m j * (x j - y j) ^ 2)
    (fun j _ => mul_nonneg (hm j).le (sq_nonneg _)) (Finset.mem_univ i)).trans hsum
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hi (hm i)) (sq_nonneg _)))

/-- Each strict order contributes at most one labelled vector. -/
private lemma line_finite {μ : ℝ} (hμ : 0 < μ) :
    {d : PairIdx → ℝ | ∃ (q : Fin 6 → Vec2) (e : Vec2) (x : Fin 6 → ℝ),
      IsCentralConfig μ q ∧ ‖e‖ = 1 ∧ (∀ i, q i = x i • e) ∧
      d = squaredDistanceVector q}.Finite := by
  classical
  let S := fun o : Fin 6 → Fin 6 → Bool =>
    {d : PairIdx → ℝ | ∃ (q : Fin 6 → Vec2) (e : Vec2) (x : Fin 6 → ℝ),
      IsCentralConfig μ q ∧ ‖e‖ = 1 ∧ (∀ i, q i = x i • e) ∧
      (∀ i j, x i < x j ↔ o i j = true) ∧ d = squaredDistanceVector q}
  have hS : ∀ o, (S o).Finite := by
    intro o
    apply Set.Subsingleton.finite
    rintro _ ⟨q, e, x, hq, he, hx, ox, rfl⟩ _ ⟨p, f, y, hp, hf, hy, oy, rfl⟩
    obtain ⟨ix, ux, a, ha, fx⟩ := project_line hq he hx
    obtain ⟨iy, uy, b, hb, fy⟩ := project_line hp hf hy
    have hm : ∀ i, 0 < mass μ i := by
      intro i
      unfold mass
      split <;> positivity
    have hxy := line_unique (mass μ) x y hm ix iy
      (fun i j => (ox i j).trans (oy i j).symm) ux uy a b ha hb fx fy
    subst y
    funext k
    simp only [squaredDistanceVector, hx, hy, ← sub_smul, norm_smul, he, hf]
  refine (Set.finite_iUnion hS).subset ?_
  rintro _ ⟨q, e, x, hq, he, hx, rfl⟩
  exact Set.mem_iUnion.mpr ⟨fun i j => decide (x i < x j), q, e, x, hq, he, hx,
    fun i j => by simp, rfl⟩

private theorem pairResidual {μ t : ℝ} {q : Fin 6 → Vec2} (hq : IsCentralConfig μ q)
    (hf : ∑ j : Fin 6, (mass μ j / ‖q j - q 0‖ ^ 3) • (q j - q 0) =
      -(t * (5 + μ)) • q 0) :
    ‖∑ j ∈ Finset.univ.erase (5 : Fin 6),
      (mass μ j / ‖q j - q 0‖ ^ 3 - t * mass μ j) • (q j - q 0)‖ ^ 2 =
    (μ / ‖q 0 - q 5‖ ^ 3 - t * μ) ^ 2 * ‖q 0 - q 5‖ ^ 2 := by
  have massSum : ∑ j, mass μ j = 5 + μ := by
    norm_num [Fin.sum_univ_succ, mass]
    ring
  let F := fun j => (mass μ j / ‖q j - q 0‖ ^ 3 - t * mass μ j) • (q j - q 0)
  have total : ∑ j, F j = 0 := by
    dsimp [F]
    simp_rw [sub_smul, Finset.sum_sub_distrib, mul_smul]
    rw [hf, ← Finset.smul_sum]
    simp_rw [smul_sub, Finset.sum_sub_distrib]
    rw [hq.2.1, ← Finset.sum_smul, massSum]
    module
  have h : ∑ j ∈ Finset.univ.erase (5 : Fin 6), F j = -F 5 :=
    eq_neg_of_add_eq_zero_left ((Finset.sum_erase_add _ F (Finset.mem_univ 5)).trans total)
  rw [h, norm_neg]
  dsimp [F]
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_rev (q 5) (q 0)]
  simp [mass]


-- Unconditional exception theorem. Fix any order before choosing the base point.
-- Outside finitely many values, EVERY configuration over the value admits a lift.
private theorem finiteExceptions {T : Type} [CommRing T] [Algebra ℝ T] (π : T →ₐ[ℝ] ℝ)
    (u : T) (hu : IsNilpotent u) (hp : π u = 0) (hd : ∀ a, π a = 0 → u ∣ a)
    (μ b : ℝ) :
    {a : ℝ | ∃ q, IsCentralConfig μ q ∧
      (∀ i, ∑ j : Fin 6, (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) = -b • q i) ∧
      a = ‖q 5 - q 0‖⁻¹ ∧ ¬ ∃ (X : Fin 2 → Fin 6 → T) (R : Fin 6 → Fin 6 → T),
      (∀ k i, π (X k i) = q i k) ∧
      (∀ i j, π (R i j) = ‖q j - q i‖⁻¹) ∧
      R 0 5 = algebraMap ℝ T ‖q 5 - q 0‖⁻¹ + u ∧
      (∀ i j, R i j = R j i) ∧ (∀ i, R i i = 0) ∧
      (∀ i j, i ≠ j → R i j ^ 2 *
        ((X 0 j - X 0 i)^2 + (X 1 j - X 1 i)^2) = 1) ∧
      (∑ i, algebraMap ℝ T (mass μ i) * (X 0 i ^ 2 + X 1 i ^ 2) = 1) ∧
      (∀ k i, ∑ j, algebraMap ℝ T (mass μ j) * R i j ^ 3 * (X k j - X k i) =
        -algebraMap ℝ T b * X k i)}.Finite := by
  classical
  by_contra hinf
  let e := Set.Infinite.natEmbedding _ hinf
  choose q hq force he bad using fun n => (e n).property
  have hw : Function.Injective (fun n => ‖q n 5 - q n 0‖⁻¹) := by
    intro i j h
    exact e.injective (Subtype.ext ((he i).trans (h.trans (he j).symm)))
  obtain ⟨n, hn⟩ := obtainJet π u hu hp hd μ b q hq force hw
  exact bad n hn

private theorem transfer (μ t : ℝ) (P : ℝ → Prop)
    (test : ∃ (T : Type) (_ : CommRing T) (_ : Algebra ℝ T) (π : T →ₐ[ℝ] ℝ) (u : T),
    u ≠ 0 ∧ IsNilpotent u ∧ π u = 0 ∧ (∀ a, π a = 0 → u ∣ a) ∧
    ∃ S : Finset ℝ, ∀ q, IsCentralConfig μ q →
      (¬ ∃ (e : Vec2) (x : Fin 6 → ℝ), ‖e‖ = 1 ∧ ∀ i, q i = x i • e) →
      (∀ i, ∑ j : Fin 6, (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) =
        -(t * (5 + μ)) • q i) →
      P ‖q 5 - q 0‖⁻¹ →
      ∀ (X : Fin 2 → Fin 6 → T) (R : Fin 6 → Fin 6 → T),
      (∀ k i, π (X k i) = q i k) →
      (∀ i j, π (R i j) = ‖q j - q i‖⁻¹) →
      R 0 5 = algebraMap ℝ T ‖q 5 - q 0‖⁻¹ + u →
      (∀ i j, R i j = R j i) → (∀ i, R i i = 0) →
      (∀ i j, i ≠ j → R i j ^ 2 *
        ((X 0 j - X 0 i)^2 + (X 1 j - X 1 i)^2) = 1) →
      (∑ i, algebraMap ℝ T (mass μ i) * (X 0 i ^ 2 + X 1 i ^ 2) = 1) →
      (∀ k i, ∑ j, algebraMap ℝ T (mass μ j) * R i j ^ 3 * (X k j - X k i) =
        -algebraMap ℝ T (t * (5 + μ)) * X k i) →
      ‖q 5 - q 0‖⁻¹ ∈ S) :
    {a : ℝ | ∃ q, IsCentralConfig μ q ∧
      (¬ ∃ (e : Vec2) (x : Fin 6 → ℝ), ‖e‖ = 1 ∧ ∀ i, q i = x i • e) ∧
      (∀ i, ∑ j : Fin 6, (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) =
        -(t * (5 + μ)) • q i) ∧ P a ∧ a = ‖q 5 - q 0‖⁻¹}.Finite := by
  classical
  obtain ⟨T, inst, alg, π, u, _, hu, hp, hd, S, hS⟩ := test
  have bad := finiteExceptions π u hu hp hd μ (t * (5 + μ))
  refine (bad.union S.finite_toSet).subset ?_
  rintro a ⟨q,hq,hl,hf,hp,rfl⟩
  by_cases h : ‖q 5 - q 0‖⁻¹ ∈ S
  · exact Or.inr h
  left
  refine ⟨q, hq, hf, rfl, ?_⟩
  rintro ⟨X,R,hx,hr,hw,hs,hz,hd',hi,hf'⟩
  exact h (hS q hq hl hf hp X R hx hr hw hs hz hd' hi hf')

-- The test ring may depend on the masses and speed. For example one may take
-- real polynomials modulo X^(k+1), with u the class of X and π evaluation at zero.
-- Only reciprocal distances admitting the prescribed lift have to be bounded
-- in number. The boundary case (inverse distance cubed = t) has zero residual.
def H1 : Prop :=
  ∀ μ : ℝ, 0 < μ → ∀ t : ℝ,
  ∃ (T : Type) (_ : CommRing T) (_ : Algebra ℝ T) (π : T →ₐ[ℝ] ℝ) (u : T),
    u ≠ 0 ∧ IsNilpotent u ∧ π u = 0 ∧ (∀ a, π a = 0 → u ∣ a) ∧
    ∃ S : Finset ℝ, ∀ q, IsCentralConfig μ q →
      (¬ ∃ (e : Vec2) (x : Fin 6 → ℝ), ‖e‖ = 1 ∧ ∀ i, q i = x i • e) →
      (∀ i, ∑ j : Fin 6, (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) =
        -(t * (5 + μ)) • q i) →
      (‖q 5 - q 0‖⁻¹) ^ 3 < t →
      ∀ (X : Fin 2 → Fin 6 → T) (R : Fin 6 → Fin 6 → T),
      (∀ k i, π (X k i) = q i k) →
      (∀ i j, π (R i j) = ‖q j - q i‖⁻¹) →
      R 0 5 = algebraMap ℝ T ‖q 5 - q 0‖⁻¹ + u →
      (∀ i j, R i j = R j i) → (∀ i, R i i = 0) →
      (∀ i j, i ≠ j → R i j ^ 2 *
        ((X 0 j - X 0 i)^2 + (X 1 j - X 1 i)^2) = 1) →
      (∑ i, algebraMap ℝ T (mass μ i) * (X 0 i ^ 2 + X 1 i ^ 2) = 1) →
      (∀ k i, ∑ j, algebraMap ℝ T (mass μ j) * R i j ^ 3 * (X k j - X k i) =
        -algebraMap ℝ T (t * (5 + μ)) * X k i) →
      ‖q 5 - q 0‖⁻¹ ∈ S

def H2 : Prop :=
  ∀ μ : ℝ, 0 < μ → ∀ t : ℝ,
  ∃ (T : Type) (_ : CommRing T) (_ : Algebra ℝ T) (π : T →ₐ[ℝ] ℝ) (u : T),
    u ≠ 0 ∧ IsNilpotent u ∧ π u = 0 ∧ (∀ a, π a = 0 → u ∣ a) ∧
    ∃ S : Finset ℝ, ∀ q, IsCentralConfig μ q →
      (¬ ∃ (e : Vec2) (x : Fin 6 → ℝ), ‖e‖ = 1 ∧ ∀ i, q i = x i • e) →
      (∀ i, ∑ j : Fin 6, (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) =
        -(t * (5 + μ)) • q i) →
      (‖q 5 - q 0‖⁻¹) ^ 3 > t →
      ∀ (X : Fin 2 → Fin 6 → T) (R : Fin 6 → Fin 6 → T),
      (∀ k i, π (X k i) = q i k) →
      (∀ i j, π (R i j) = ‖q j - q i‖⁻¹) →
      R 0 5 = algebraMap ℝ T ‖q 5 - q 0‖⁻¹ + u →
      (∀ i j, R i j = R j i) → (∀ i, R i i = 0) →
      (∀ i j, i ≠ j → R i j ^ 2 *
        ((X 0 j - X 0 i)^2 + (X 1 j - X 1 i)^2) = 1) →
      (∑ i, algebraMap ℝ T (mass μ i) * (X 0 i ^ 2 + X 1 i ^ 2) = 1) →
      (∀ k i, ∑ j, algebraMap ℝ T (mass μ j) * R i j ^ 3 * (X k j - X k i) =
        -algebraMap ℝ T (t * (5 + μ)) * X k i) →
      ‖q 5 - q 0‖⁻¹ ∈ S

theorem main : H1 → H2 → OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R2_H2_R1.H2 := by
  classical
  intro low high μ hμ t
  have lo := transfer μ t (fun a => a ^ 3 < t) (low μ hμ t)
  have hi := transfer μ t (fun a => a ^ 3 > t) (high μ hμ t)
  let p : PairIdx := ⟨(0,5), by decide⟩
  have line := (line_finite hμ).image (fun d => (Real.sqrt (d p))⁻¹)
  let f := fun a : ℝ => (μ / (a⁻¹) ^ 3 - t * μ) ^ 2 * (a⁻¹) ^ 2
  have finite := ((line.union (lo.union hi)).image f).insert 0
  refine ⟨finite.toFinset, ?_⟩
  intro q hq hf
  rw [Set.Finite.mem_toFinset, pairResidual hq (hf 0), norm_sub_rev (q 0) (q 5)]
  let a := ‖q 5 - q 0‖⁻¹
  by_cases h : a ^ 3 = t
  · have ht : μ / ‖q 5 - q 0‖ ^ 3 = t * μ := by
      rw [← h, div_eq_mul_inv, ← inv_pow, mul_comm]
    simp [ht]
  apply Set.mem_insert_of_mem
  refine ⟨a, ?_, by simp only [a, f, inv_inv]⟩
  by_cases hl : ∃ (e : Vec2) (x : Fin 6 → ℝ), ‖e‖ = 1 ∧ ∀ i, q i = x i • e
  · obtain ⟨e, x, he, hx⟩ := hl
    left
    refine ⟨squaredDistanceVector q, ⟨q,e,x,hq,he,hx,rfl⟩, ?_⟩
    simp [a, squaredDistanceVector, p, norm_sub_rev (q 0) (q 5)]
  right
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact Or.inl ⟨q, hq, hl, hf, hlt, rfl⟩
  · exact Or.inr ⟨q, hq, hl, hf, hgt, rfl⟩

end OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R2_H2_R1_H2_R1
