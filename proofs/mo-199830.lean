import OMAStatements.S_mo_199830
import Mathlib

/-!
# Two cubic maps with the same tower of abelian covers

A counterexample to Will Sawin's question on MathOverflow
https://mathoverflow.net/questions/199830
Formal statement by @qadmium. Disproof by @Cameron-Lyons.

In characteristic two take x = t²(t+1) and y = t(t+1)² on the punctured
line t(t+1) ≠ 0. The inverse on the image is t = x/(x+y).

The cover at level n has coordinates a₀ = 1 and
  aᵢ₊₁² + aᵢ₊₁ = aᵢ u^(2^i).
An integer pole weight extends along the successive quadratic algebras
by composition with their norms. Oddness of the weight of the next
radicand keeps all the coordinate rings integral. The elementary deck
transformations add a shifted Frobenius power to the sequence. They
commute and can align any two solutions over a domain.

At u = y replace aᵢ₊₁ by aᵢ₊₁ + t^(2^i) aᵢ to get a solution at u = x.
On the product pullback, idempotents record how long the first solution
agrees with this transformed second solution. Distinct first discrepancies
give distinct connected components, with no uniform bound on their number.

Finally a group relation would give a(x(t)) = b(y(t)) on the entire line
after inversion of the second map. Translation by 1 interchanges x and y.
In the local ring at zero a nonconstant pullback of an affine coordinate,
minus its value at zero, would then have orders m and n satisfying
2m = n and m = 2n. Separatedness extends the resulting constancy globally.
-/

noncomputable section
namespace CubicCovers

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory TensorProduct
open OMA.S_mo_199830
variable {K : Type} [Field K]

/-- An integer pole weight, normalized to be nonnegative on the coordinate ring. -/
structure Weight (R : Type) [CommRing R] where
  w : R → ℕ
  zero : w 0 = 0
  mul : ∀ {x y}, x ≠ 0 → y ≠ 0 → w (x * y) = w x + w y
  add : ∀ x y, w (x + y) ≤ max (w x) (w y)

variable {R A : Type} [CommRing R] [CommRing A]

namespace Weight
variable (v : Weight R)

lemma nonzero {x : R} (h : 0 < v.w x) : x ≠ 0 := by
  rintro rfl
  simp [v.zero] at h

lemma dom [CharP R 2] {x y : R} (h : v.w x < v.w y) : v.w (x + y) = v.w y := by
  have h₁ := v.add x y
  have h₂ := v.add x (x + y)
  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add] at h₂
  omega

variable [IsDomain R]

lemma one : v.w 1 = 0 := by
  have := v.mul (x := 1) (y := 1) one_ne_zero one_ne_zero
  rw [one_mul] at this
  omega

lemma pow {x : R} (h : x ≠ 0) (n : ℕ) : v.w (x ^ n) = n * v.w x := by
  induction n with
  | zero => simp [v.one]
  | succ n ih => rw [pow_succ, v.mul (pow_ne_zero n h) h, ih, Nat.succ_mul]

end Weight

open QuadraticAlgebra
open scoped Classical

namespace Weight
variable [CharP R 2] [IsDomain R] (v : Weight R) {c : R}

lemma norm_val (h : Odd (v.w c)) (z : QuadraticAlgebra R c 1) :
    v.w z.norm = max (2 * v.w z.re) (if z.im = 0 then 0 else 2 * v.w z.im + v.w c) := by
  obtain ⟨m, hm⟩ := h
  have hc : c ≠ 0 := v.nonzero (by omega)
  rw [norm_def, CharTwo.sub_eq_add, one_mul]
  split_ifs with hy
  · rw [hy, mul_zero, mul_zero, add_zero, add_zero, max_eq_left (Nat.zero_le _)]
    by_cases hx : z.re = 0
    · simp [hx, v.zero]
    rw [v.mul hx hx, two_mul]
  have hy' : v.w (c * z.im * z.im) = 2 * v.w z.im + v.w c := by
    rw [v.mul (mul_ne_zero hc hy) hy, v.mul hc hy]
    omega
  by_cases hx : z.re = 0
  · rw [hx, zero_mul, zero_mul, zero_add, zero_add, hy', v.zero]
    omega
  have hx' := v.mul hx hx
  have hxy := v.mul hx hy
  by_cases hd : v.w (z.re * z.re) < v.w (c * z.im * z.im)
  · rw [v.dom (lt_of_le_of_lt (v.add _ _) (by omega)), hy']
    omega
  rw [add_assoc, add_comm, v.dom (lt_of_le_of_lt (v.add _ _) (by omega)), hx']
  omega

lemma norm_ne (h : Odd (v.w c)) {z : QuadraticAlgebra R c 1} (hz : z ≠ 0) : z.norm ≠ 0 := by
  by_cases hi : z.im = 0
  · have hr : z.re ≠ 0 := fun he => hz (by ext <;> simp [hi, he])
    simpa [norm_def, hi] using mul_ne_zero hr hr
  apply v.nonzero
  rw [v.norm_val h, if_neg hi]
  obtain ⟨m, hm⟩ := h
  omega

lemma domain (h : Odd (v.w c)) : IsDomain (QuadraticAlgebra R c 1) := by
  let _ : NoZeroDivisors (QuadraticAlgebra R c 1) := by
    constructor
    intro x y e
    by_contra! hh
    have := mul_ne_zero (v.norm_ne h hh.1) (v.norm_ne h hh.2)
    exact this (by rw [← map_mul, e, QuadraticAlgebra.norm_zero])
  exact NoZeroDivisors.to_isDomain _

def extend (h : Odd (v.w c)) : Weight (QuadraticAlgebra R c 1) where
  w z := v.w z.norm
  zero := by rw [QuadraticAlgebra.norm_zero, v.zero]
  mul hx hy := by rw [map_mul, v.mul (v.norm_ne h hx) (v.norm_ne h hy)]
  add x y := by
    rw [v.norm_val h, v.norm_val h, v.norm_val h, re_add, im_add]
    have := v.add x.re y.re
    have := v.add x.im y.im
    split_ifs <;> first | omega | (simp_all [v.zero] <;> omega)

lemma extend_base (h : Odd (v.w c)) (x : R) :
    (v.extend h).w (algebraMap R _ x) = 2 * v.w x := by
  change v.w (norm _) = _
  rw [QuadraticAlgebra.norm_algebraMap]
  by_cases hx : x = 0
  · simp [hx, v.zero]
  exact v.pow hx 2

lemma extend_omega (h : Odd (v.w c)) : (v.extend h).w ω = v.w c := by
  change v.w (norm _) = _
  rw [v.norm_val h]
  simp [v.zero, v.one]

end Weight

lemma quad_sq {c : R} : (ω : QuadraticAlgebra R c 1) ^ 2 =
    algebraMap R _ c + ω := by
  rw [sq, omega_mul_omega_eq_algebraMap, map_one, one_mul]

lemma quad_img {c : R} [Algebra R A] (f : QuadraticAlgebra R c 1 →ₐ[R] A) :
    f ω ^ 2 = algebraMap R A c + f ω := by
  rw [← map_pow, quad_sq, map_add, f.commutes]

/-- Each quadratic step is étale. Lifts across square-zero ideals are explicit. -/
lemma quad_etale [IsNoetherianRing R] [CharP R 2] (c : R) :
    Algebra.Etale R (QuadraticAlgebra R c 1) := by
  refine ⟨Algebra.FormallyEtale.iff_comp_bijective.mpr ?_,
    Algebra.FinitePresentation.of_finiteType.mp ?_⟩
  case refine_2 => exact Module.Finite.finiteType _
  intro B _ _ I hI
  let q := Ideal.Quotient.mkₐ R I
  have two : (2 : B) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap R B) (CharTwo.two_eq_zero (R := R))
  have sqEq (x y : B) (h : q x = q y) : x ^ 2 = y ^ 2 := by
    have hm : x - y ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by
      change q (x - y) = 0
      rw [map_sub, h, sub_self])
    have h0 : (x - y)^2 ∈ I^2 := Ideal.pow_mem_pow hm _
    rw [hI, Ideal.mem_bot] at h0
    calc
      x ^ 2 = (x - y)^2 + 2 * ((x - y) * y) + y ^ 2 := by ring
      _ = y ^ 2 := by rw [h0, two, zero_mul, zero_add, zero_add]
  constructor
  · intro f g h
    apply QuadraticAlgebra.algHom_ext
    have he := sqEq (f ω) (g ω) (AlgHom.congr_fun h ω)
    rw [quad_img, quad_img] at he
    exact add_left_cancel he
  · intro f
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (f ω)
    change q r = f ω at hr
    let u := r ^ 2 - algebraMap R B c
    have hu : q u = f ω := by
      dsimp only [u]
      rw [map_sub, map_pow, hr, q.commutes, quad_img, add_sub_cancel_left]
    have hu' : u * u = c • (1 : B) + (1 : R) • u := by
      rw [← sq, sqEq u r (hu.trans hr.symm), ← Algebra.algebraMap_eq_smul_one, one_smul]
      exact (add_sub_cancel _ _).symm
    refine ⟨QuadraticAlgebra.lift ⟨u, hu'⟩, QuadraticAlgebra.algHom_ext ?_⟩
    simp [QuadraticAlgebra.lift_apply_apply, ← hu]
    rfl

/-- The truncated Artin–Schreier equations. -/
structure Sol (n : ℕ) (u : A) (a : ℕ → A) : Prop where
  init : a 0 = 1
  step : ∀ i < n, a (i+1) ^ 2 = a i * u ^ (2 ^ i) + a (i+1)

variable {n : ℕ}

theorem Sol.map {u : R} {a : ℕ → R} (h : Sol n u a) (f : R →+* A) :
    Sol n (f u) (f ∘ a) where
  init := by simp [h.init]
  step i hi := by simpa using congrArg f (h.step i hi)

open Polynomial

/-- A coordinate ring representing solutions and the next odd pole order. -/
structure Tower (K R : Type) [Field K] [CommRing R] (n : ℕ) where
  p : K[X] →+* R
  a : ℕ → R
  finite : p.Finite
  etale : p.Etale
  inj : Function.Injective p
  sol : Sol n (p X) a
  lift : ∀ {A : Type} [CommRing A] (b : K[X] →+* A) (z : ℕ → A), Sol n (b X) z →
    ∃ f : R →+* A, f.comp p = b ∧ ∀ i ≤ n, f (a i) = z i
  ext : ∀ {A : Type} [CommRing A] {f g : R →+* A}, f.comp p = g.comp p →
    (∀ i ≤ n, f (a i) = g (a i)) → f = g
  v : Weight R
  positive : 0 < v.w (p X)
  odd : Odd (v.w (a n * p X ^ (2 ^ n)))

def ground (K : Type) [Field K] : Tower K K[X] 0 where
  p := RingHom.id _
  a _ := 1
  finite := RingHom.Finite.id _
  etale := RingHom.Etale.of_bijective Function.bijective_id
  inj := Function.injective_id
  sol := ⟨rfl, by simp⟩
  lift b z h := ⟨b, rfl, by
    intro i hi
    obtain rfl : i = 0 := by omega
    exact (map_one b).trans h.init.symm⟩
  ext he _ := he
  v := ⟨natDegree, natDegree_zero, fun hx hy => natDegree_mul hx hy, natDegree_add_le⟩
  positive := by simp
  odd := by simp

lemma quad_ring_ext {c : R} {f g : QuadraticAlgebra R c 1 →+* A}
    (hf : f.comp (algebraMap R _) = g.comp (algebraMap R _)) (h : f ω = g ω) : f = g := by
  ext ⟨x,y⟩
  rw [mk_eq_add_smul_omega, Algebra.smul_def, map_add, map_add, map_mul, map_mul, h]
  exact congrArg₂ (· + ·) (DFunLike.congr_fun hf x)
    (congrArg (· * g ω) (DFunLike.congr_fun hf y))

lemma quad_ring_lift {c : R} (g : R →+* A) (y : A) (hy : y ^ 2 = g c + y) :
    ∃ f : QuadraticAlgebra R c 1 →+* A, f.comp (algebraMap R _) = g ∧ f ω = y := by
  let _ := g.toAlgebra
  have h : y * y = c • (1 : A) + (1 : R) • y := by
    rw [← sq, hy, ← Algebra.algebraMap_eq_smul_one, one_smul]
    rfl
  let F : QuadraticAlgebra R c 1 →ₐ[R] A := QuadraticAlgebra.lift ⟨y, h⟩
  refine ⟨F.toRingHom, RingHom.ext fun x => F.commutes x, ?_⟩
  change F ω = y
  simp [F, QuadraticAlgebra.lift_apply_apply]

namespace Tower

variable (D : Tower K R n)

def rad := D.a n * D.p X ^ (2 ^ n)
abbrev Next := QuadraticAlgebra R D.rad 1
abbrev inc := algebraMap R D.Next

def nextSeq (i : ℕ) : D.Next :=
  if i ≤ n then D.inc (D.a i) else ω

lemma old {i : ℕ} (hi : i ≤ n) : D.nextSeq i = D.inc (D.a i) := if_pos hi

lemma newCoord : D.nextSeq (n+1) = ω := if_neg (by omega)

lemma nextSol : Sol (n+1) ((D.inc.comp D.p) X) D.nextSeq where
  init := by rw [D.old (Nat.zero_le _), D.sol.init, map_one]
  step i hi := by
    by_cases he : i = n
    · subst i
      rw [D.newCoord, D.old le_rfl, quad_sq]
      exact congrArg (· + (ω : D.Next)) ((map_mul D.inc (D.a n) (D.p X ^ (2^n))).trans
        (congrArg (D.inc (D.a n) * ·) (map_pow D.inc (D.p X) (2^n))))
    rw [D.old (by omega), D.old (by omega)]
    exact (D.sol.map D.inc).step i (by omega)

lemma nextLift (b : K[X] →+* A) (z : ℕ → A) (hz : Sol (n+1) (b X) z) :
    ∃ f : D.Next →+* A, f.comp (D.inc.comp D.p) = b ∧
      ∀ i ≤ n+1, f (D.nextSeq i) = z i := by
  obtain ⟨g, hg, hg'⟩ := D.lift b z ⟨hz.init, fun i hi => hz.step i (by omega)⟩
  have hy : z (n+1) ^ 2 = g D.rad + z (n+1) := by
    have h : g (D.p X) = b X := DFunLike.congr_fun hg X
    rw [hz.step n (by omega), rad, map_mul, map_pow, h, hg' n le_rfl]
  obtain ⟨f, hf, hf'⟩ := quad_ring_lift g _ hy
  refine ⟨f, ?_, ?_⟩
  · rw [← RingHom.comp_assoc, show f.comp D.inc = g from hf, hg]
  · intro i hi
    by_cases h : i ≤ n
    · rw [D.old h]
      exact (DFunLike.congr_fun hf (D.a i)).trans (hg' i h)
    obtain rfl : i = n+1 := by omega
    rw [D.newCoord, hf']

lemma nextExt {f g : D.Next →+* A}
    (h : f.comp (D.inc.comp D.p) = g.comp (D.inc.comp D.p))
    (ha : ∀ i ≤ n+1, f (D.nextSeq i) = g (D.nextSeq i)) : f = g := by
  apply quad_ring_ext
  · apply D.ext h
    intro i hi
    have h' := ha i (by omega)
    rw [D.old hi] at h'
    exact h'
  · have := ha (n+1) le_rfl
    rwa [D.newCoord] at this

variable [CharP K 2]

include D in
lemma char_two : CharP R 2 := charP_of_injective_ringHom D.inj 2

omit [CharP K 2] in
include D in
lemma noeth : IsNoetherianRing R := by
  let _ := D.p.toAlgebra
  have : Module.Finite K[X] R := D.finite
  exact IsNoetherianRing.of_finite K[X] R

lemma nextEtale : (D.inc.comp D.p).Etale := by
  have := D.char_two
  have := D.noeth
  exact RingHom.Etale.stableUnderComposition _ _ D.etale
    (RingHom.etale_algebraMap.mpr (quad_etale D.rad))

variable [IsDomain R] [CharP R 2]

omit [CharP K 2] in
lemma nextDomain : IsDomain D.Next := D.v.domain (c := D.rad) D.odd

def nextWeight : Weight D.Next := D.v.extend (c := D.rad) D.odd

omit [CharP K 2] in
lemma nextPos : 0 < D.nextWeight.w ((D.inc.comp D.p) X) := by
  exact lt_of_lt_of_eq (Nat.mul_pos (show 0 < 2 by decide) D.positive)
    (D.v.extend_base (c := D.rad) D.odd (D.p X)).symm

omit [CharP K 2] in
lemma nextOdd : Odd (D.nextWeight.w (D.nextSeq (n+1) * (D.inc.comp D.p) X ^ 2^(n+1))) := by
  have : IsDomain D.Next := D.nextDomain
  have hx := D.nextWeight.nonzero D.nextPos
  have ha : (ω : D.Next) ≠ 0 := fun h => one_ne_zero (congrArg QuadraticAlgebra.im h : (1 : R) = 0)
  rw [D.newCoord, D.nextWeight.mul ha (pow_ne_zero _ hx), D.nextWeight.pow hx]
  apply Odd.add_even
  · exact (D.v.extend_omega (c := D.rad) D.odd).symm ▸ (show Odd (D.v.w D.rad) from D.odd)
  · exact ((even_two.pow_of_ne_zero (Nat.succ_ne_zero n))).mul_right _

def succ : Tower K D.Next (n+1) where
  p := D.inc.comp D.p
  a := D.nextSeq
  finite := RingHom.Finite.comp (RingHom.finite_algebraMap.mpr inferInstance) D.finite
  etale := D.nextEtale
  inj := QuadraticAlgebra.algebraMap_injective.comp D.inj
  sol := D.nextSol
  lift := D.nextLift
  ext := D.nextExt
  v := D.nextWeight
  positive := D.nextPos
  odd := D.nextOdd

lemma exists_tower (K : Type) [Field K] [CharP K 2] (n : ℕ) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R), Nonempty (Tower K R n) := by
  induction n with
  | zero => exact ⟨K[X], inferInstance, inferInstance, ⟨ground K⟩⟩
  | succ n ih =>
    obtain ⟨S, hS, hS', ⟨F⟩⟩ := ih
    have := F.char_two
    exact ⟨F.Next, inferInstance, F.nextDomain, ⟨F.succ⟩⟩

end Tower

end CubicCovers
end

noncomputable section
namespace CubicCovers

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory TensorProduct
open OMA.S_mo_199830
variable {K : Type} [Field K]

variable {R A : Type} [CommRing R] [CommRing A]
variable {n k : ℕ} {u : R} {a : ℕ → R}

def shift (k : ℕ) (a : ℕ → R) (i : ℕ) : R :=
  if k ≤ i then a i + a (i - k) ^ (2 ^ k) else a i

lemma shift_lt (a : ℕ → R) {i : ℕ} (hi : i < k) : shift k a i = a i :=
  if_neg (by omega)

lemma shift_eq (a : ℕ → R) (i : ℕ) (ha : a 0 = 1) :
    shift i a i = a i + 1 := by
  simp [shift, ha]

lemma shift_plus (k : ℕ) (a : ℕ → R) (j : ℕ) :
    shift k a (j+k) = a (j+k) + a j ^ (2^k) := by
  simp [shift]

lemma shift_map (k : ℕ) (a : ℕ → R) (f : R →+* A) (i : ℕ) :
    f (shift k a i) = shift k (f ∘ a) i := by
  unfold shift
  split <;> simp

lemma shift_congr {a b : ℕ → R} {i k : ℕ} (h : ∀ j ≤ i, a j = b j) :
    shift k a i = shift k b i := by
  simp [shift, h _ le_rfl, h _ (Nat.sub_le i k)]

variable [CharP R 2]

lemma powF (x y : R) (k : ℕ) :
    (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, CharTwo.add_sq]

lemma Sol.shifted (h : Sol n u a) (hk : 0 < k) : Sol n u (shift k a) where
  init := (shift_lt a hk).trans h.init
  step i hi := by
    rcases lt_trichotomy (i+1) k with hlt|rfl|hgt
    · rw [shift_lt a hlt, shift_lt a (by omega)]
      exact h.step i hi
    · rw [shift_eq a _ h.init, shift_lt a (by omega), CharTwo.add_sq,
        h.step i hi, one_pow, add_assoc]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + k := ⟨i-k, by omega⟩
      rw [show j+k+1 = j+1+k by omega, shift_plus, shift_plus, CharTwo.add_sq,
        show j+1+k = j+k+1 by omega, h.step _ hi,
        ← pow_mul, Nat.mul_comm (2^k) 2, pow_mul, h.step j (by omega),
        powF, mul_pow, ← pow_mul, ← pow_add, add_mul]
      ring

lemma shift_comm (a : ℕ → R) (k l i : ℕ) :
    shift k (shift l a) i = shift l (shift k a) i := by
  by_cases hki : k ≤ i
  · by_cases hli : l ≤ i
    · by_cases hkl : k + l ≤ i
      · simp only [shift, if_pos hki, if_pos hli, if_pos (show l ≤ i-k by omega),
          if_pos (show k ≤ i-l by omega), powF, ← pow_mul, Nat.mul_comm (2^l) (2^k),
          show i-l-k = i-k-l by omega]
        ac_rfl
      · simp only [shift, if_pos hki, if_pos hli, if_neg (show ¬l ≤ i-k by omega),
          if_neg (show ¬k ≤ i-l by omega)]
        ac_rfl
    · simp [shift, hki, hli, show ¬l ≤ i-k by omega]
  rw [shift_lt _ (by omega : i < k)]
  symm
  exact shift_congr (fun j hj => shift_lt _ (by omega))

lemma as_choice [IsDomain R] {x y c : R} (hx : x ^ 2 = c + x) (hy : y ^ 2 = c + y) :
    x = y ∨ x + 1 = y := by
  have h : (x+y) ^ 2 = x+y := by
    rw [CharTwo.add_sq, hx, hy, add_add_add_comm, CharTwo.add_self_eq_zero, zero_add]
  have h' : (x+y) * ((x+y)-1) = 0 := by rw [mul_sub, ← sq, h, mul_one, sub_self]
  rcases mul_eq_zero.mp h' with h0|h1
  · exact Or.inl (CharTwo.add_eq_zero.mp h0)
  right
  rw [← sub_eq_zero.mp h1, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

namespace Tower

variable (D : Tower K R n)

def sh (k : ℕ) (hk : 0 < k) : R →+* R :=
  (D.lift D.p (shift k D.a) (D.sol.shifted hk)).choose

lemma sh_base (k : ℕ) (hk : 0 < k) : (D.sh k hk).comp D.p = D.p :=
  (D.lift D.p (shift k D.a) (D.sol.shifted hk)).choose_spec.1

lemma sh_coord (k : ℕ) (hk : 0 < k) (i : ℕ) (hi : i ≤ n) :
    D.sh k hk (D.a i) = shift k D.a i :=
  (D.lift D.p (shift k D.a) (D.sol.shifted hk)).choose_spec.2 i hi

lemma sh_comm (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    (D.sh k hk).comp (D.sh l hl) = (D.sh l hl).comp (D.sh k hk) := by
  apply D.ext
  · rw [RingHom.comp_assoc, RingHom.comp_assoc, D.sh_base, D.sh_base, D.sh_base]
  intro i hi
  rw [RingHom.comp_apply, RingHom.comp_apply, D.sh_coord l hl i hi, D.sh_coord k hk i hi,
    shift_map, shift_map]
  exact (shift_congr (fun j hj => D.sh_coord k hk j (hj.trans hi))).trans
    ((shift_comm D.a l k i).trans
      (shift_congr (fun j hj => D.sh_coord l hl j (hj.trans hi))).symm)

omit [CharP R 2] in
lemma map_eqn (f : R →+* A) (i : ℕ) (hi : i < n) :
    f (D.a (i+1)) ^ 2 = f (D.a i) * f (D.p Polynomial.X) ^ (2^i) + f (D.a (i+1)) :=
  (D.sol.map f).step i hi

/-- Align the two points one coordinate at a time by elementary deck moves.
The predicate lets us carry the property of commuting with a fixed map. -/
lemma align [IsDomain A] [CharP A 2] (f g : R →+* A) (h : f.comp D.p = g.comp D.p)
    (P : (R →+* R) → Prop) (hid : P (RingHom.id R))
    (hstep : ∀ e, P e → ∀ k hk, P (e.comp (D.sh k hk))) :
    ∃ e : R →+* R, e.comp D.p = D.p ∧ P e ∧ f.comp e = g := by
  have partialAlign (m : ℕ) (hm : m ≤ n) :
      ∃ e : R →+* R, e.comp D.p = D.p ∧ P e ∧
        ∀ i ≤ m, (f.comp e) (D.a i) = g (D.a i) := by
    induction m with
    | zero =>
      refine ⟨RingHom.id _, rfl, hid, ?_⟩
      intro i hi
      obtain rfl : i = 0 := by omega
      simp [D.sol.init]
    | succ m ih =>
      obtain ⟨e, he, hp, ha⟩ := ih (by omega)
      have hu : (f.comp e) (D.p Polynomial.X) = g (D.p Polynomial.X) :=
        DFunLike.congr_fun (show (f.comp e).comp D.p = g.comp D.p by
          rw [RingHom.comp_assoc, he, h]) Polynomial.X
      have hx := D.map_eqn (f.comp e) m hm
      rw [hu, ha m le_rfl] at hx
      rcases as_choice hx (D.map_eqn g m hm) with ht|ht
      · refine ⟨e, he, hp, ?_⟩
        intro i hi
        rcases hi.eq_or_lt with rfl|hi
        · exact ht
        exact ha i (by omega)
      · refine ⟨e.comp (D.sh (m+1) (by omega)), ?_, hstep e hp _ _, ?_⟩
        · rw [RingHom.comp_assoc, D.sh_base, he]
        intro i hi
        rw [← RingHom.comp_assoc, RingHom.comp_apply, D.sh_coord _ _ i (hi.trans hm)]
        rcases hi.eq_or_lt with rfl|hi
        · rw [shift_eq D.a _ D.sol.init, map_add, map_one]
          exact ht
        rw [shift_lt _ hi]
        exact ha i (by omega)
  obtain ⟨e, he, hp, ha⟩ := partialAlign n le_rfl
  exact ⟨e, he, hp, D.ext (by rw [RingHom.comp_assoc, he, h]) ha⟩

lemma move [IsDomain A] [CharP A 2] (f g : R →+* A) (h : f.comp D.p = g.comp D.p) :
    ∃ e : R →+* R, e.comp D.p = D.p ∧ f.comp e = g := by
  obtain ⟨e, he, _, he'⟩ := D.align f g h (fun _ => True) trivial (by intros; trivial)
  exact ⟨e, he, he'⟩

variable [IsDomain R]

lemma centralizer (f g : R →+* R) (hf : f.comp D.p = D.p)
    (hg : ∀ k hk, (D.sh k hk).comp g = g.comp (D.sh k hk)) :
    f.comp g = g.comp f := by
  obtain ⟨e, _, h, he⟩ := D.align (RingHom.id R) f hf.symm
    (fun e => e.comp g = g.comp e) rfl (by
      intro e he k hk
      rw [RingHom.comp_assoc, hg, ← RingHom.comp_assoc, he, RingHom.comp_assoc])
  have : e = f := he
  exact this ▸ h

lemma commute (f g : R →+* R) (hf : f.comp D.p = D.p) (hg : g.comp D.p = D.p) :
    f.comp g = g.comp f := by
  apply D.centralizer f g hf
  intro k hk
  exact (D.centralizer g _ hg (fun l hl => D.sh_comm l k hl hk)).symm

lemma invert (f : R →+* R) (hf : f.comp D.p = D.p) :
    ∃ g : R →+* R, g.comp D.p = D.p ∧ f.comp g = RingHom.id R ∧
      g.comp f = RingHom.id R := by
  obtain ⟨g, hg, h⟩ := D.move f (RingHom.id R) hf
  exact ⟨g, hg, h, (D.commute g f hg hf).trans h⟩

end Tower

end CubicCovers
end

noncomputable section
namespace CubicCovers

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory TensorProduct
open OMA.S_mo_199830
variable {K : Type} [Field K]

variable {R A : Type} [CommRing R] [CommRing A] {n : ℕ}

def xi (t : R) := t^2 * (t+1)
def eta (t : R) := t * (t+1)^2

lemma map_xi (f : R →+* A) (t : R) : f (xi t) = xi (f t) := by
  simp [xi]

lemma map_eta (f : R →+* A) (t : R) : f (eta t) = eta (f t) := by
  simp [eta]

def transfer (t : R) (a : ℕ → R) : ℕ → R
  | 0 => a 0
  | i+1 => a (i+1) + a i * t ^ (2^i)

lemma transfer_map (t : R) (a : ℕ → R) (f : R →+* A) (i : ℕ) :
    f (transfer t a i) = transfer (f t) (f ∘ a) i := by
  cases i <;> simp [transfer]

section
variable [CharP R 2]

lemma sum_cubic (t : R) : xi t + eta t = t * (t + 1) := by
  unfold xi eta
  rw [CharTwo.add_sq, one_pow]
  calc
    _ = t^3 + t^3 + t*(t+1) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, zero_add]

lemma intertwine1 (t : R) : eta t + t^2 = xi t + t := by
  have := sum_cubic t
  rw [← CharTwo.add_eq_zero, add_add_add_comm, add_comm (eta t), this, mul_add,
    mul_one, ← sq, CharTwo.add_self_eq_zero]

omit [CharP R 2] in
lemma intertwine2 (t : R) : t * xi t ^ 2 = eta t * (t^2)^2 := by
  unfold xi eta
  ring

lemma transfer_zero (t b : R) (h : b ^ 2 = eta t + b) :
    (b + t) ^ 2 = xi t + (b + t) := by
  rw [CharTwo.add_sq, h, add_right_comm, intertwine1]
  ac_rfl

lemma transfer_succ (t a b c : R)
    (hb : b^2 = a * eta t + b) (hc : c^2 = b * eta t ^ 2 + c) :
    (c + b * t^2)^2 = (b + a*t) * xi t ^ 2 + (c + b * t^2) := by
  have h1 := congrArg (fun x : R => x^2) (intertwine1 t)
  simp only [CharTwo.add_sq] at h1
  rw [CharTwo.add_sq, hc, mul_pow, hb]
  calc
    _ = b * (eta t ^ 2 + (t^2)^2) + a * (eta t * (t^2)^2) + c := by ring
    _ = _ := by rw [h1, ← intertwine2]; ring

lemma eta_F (t : R) (i : ℕ) : eta t ^ 2^i = eta (t ^ 2^i) := by
  unfold eta
  rw [mul_pow, ← pow_mul, Nat.mul_comm 2 (2^i), pow_mul, powF, one_pow]

lemma xi_F (t : R) (i : ℕ) : xi t ^ 2^i = xi (t ^ 2^i) := by
  unfold xi
  rw [mul_pow, ← pow_mul, Nat.mul_comm 2 (2^i), pow_mul, powF, one_pow]

/-- Precomposition by Z + t Z² intertwines the two towers. -/
lemma Sol.transfer {t : R} {a : ℕ → R} (h : Sol n (eta t) a) :
    Sol n (xi t) (CubicCovers.transfer t a) where
  init := h.init
  step i hi := by
    cases i with
    | zero =>
      have h0 := h.step 0 hi
      simp only [h.init, pow_zero, pow_one, one_mul] at h0
      simpa [CubicCovers.transfer, h.init] using transfer_zero t _ h0
    | succ j =>
      have h1 := h.step j (by omega)
      have h2 := h.step (j+1) hi
      rw [eta_F] at h1
      rw [pow_succ 2 j, pow_mul, eta_F] at h2
      simp only [CubicCovers.transfer, pow_succ 2 j, pow_mul, xi_F]
      exact transfer_succ _ _ _ _ h1 h2

/-- Indicator of agreement through coefficient m. -/
def agree (a b : ℕ → R) : ℕ → R
  | 0 => 1
  | m+1 => agree a b m * (1 + (a (m+1) + b (m+1)))

lemma agree_idem {u : R} {a b : ℕ → R} (ha : Sol n u a) (hb : Sol n u b)
    (m : ℕ) (hm : m ≤ n) :
    agree a b m ^ 2 = agree a b m ∧ agree a b m * (a m + b m) = 0 := by
  induction m with
  | zero => simp [agree, ha.init, hb.init, CharTwo.add_self_eq_zero]
  | succ m ih =>
    obtain ⟨he, hz⟩ := ih (by omega)
    let d := a (m+1) + b (m+1)
    have hd : agree a b m * d^2 = agree a b m * d := by
      unfold d
      rw [CharTwo.add_sq, ha.step _ hm, hb.step _ hm, add_add_add_comm,
        ← add_mul, mul_add, ← mul_assoc, hz, zero_mul, zero_add]
    rw [agree]
    change (agree a b m * (1+d))^2 = _ ∧ agree a b m * (1+d) * d = 0
    constructor
    · rw [mul_pow, he, CharTwo.add_sq, one_pow, mul_add, hd, ← mul_add]
    · rw [mul_assoc, add_mul, one_mul, ← sq, mul_add, hd, CharTwo.add_self_eq_zero]

omit [CharP R 2] in
lemma agree_one (a b : ℕ → R) (q : R →+* A) [CharP A 2] (m : ℕ)
    (h : ∀ i ≤ m, q (a i) = q (b i)) : q (agree a b m) = 1 := by
  induction m with
  | zero => simp [agree]
  | succ m ih =>
    rw [agree, map_mul, map_add, map_one, map_add, h _ le_rfl,
      CharTwo.add_self_eq_zero, add_zero, mul_one]
    exact ih (fun i hi => h i (by omega))

omit [CharP R 2] in
lemma agree_zero (a b : ℕ → R) (q : R →+* A) [CharP A 2] (m : ℕ)
    (h : q (a (m+1)) = q (b (m+1)) + 1) : q (agree a b (m+1)) = 0 := by
  rw [agree, map_mul, map_add, map_one, map_add, h, add_right_comm,
    CharTwo.add_self_eq_zero, zero_add, CharTwo.add_self_eq_zero, mul_zero]

end

open Polynomial

lemma as_root [IsAlgClosed K] [CharP K 2] (c : K) :
    ∃ y : K, y^2 = c+y := by
  let p := C (1 : K) * X^2 + C 1 * X + C c
  have hp : p.natDegree = 2 := natDegree_quadratic one_ne_zero
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root p (fun h => by
    have : p.natDegree = 0 := natDegree_eq_of_degree_eq_some h
    omega)
  refine ⟨y, ?_⟩
  simp only [IsRoot, p, eval_add, eval_mul, eval_C, eval_pow, eval_X, one_mul] at hy
  rw [← CharTwo.add_eq_zero, add_comm c, ← add_assoc]
  exact hy

lemma sol_field [IsAlgClosed K] [CharP K 2] (u : K) (n : ℕ) :
    ∃ a : ℕ → K, Sol n u a := by
  choose root hr using (as_root (K := K))
  let a : ℕ → K := Nat.rec 1 (fun i y => root (y * u ^ (2^i)))
  exact ⟨a, rfl, fun i _ => hr (a i * u ^ (2^i))⟩

end CubicCovers
end

noncomputable section
namespace CubicCovers

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory TensorProduct
open OMA.S_mo_199830
variable {K : Type} [Field K]

variable {B R A : Type} [CommRing B] [CommRing R] [CommRing A]

abbrev sp {R S : Type} [CommRing R] [CommRing S] (a : R →+* S) :
    Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom a)

theorem sp_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (a : R →+* S) (b : S →+* T) : sp b ≫ sp a = sp (b.comp a) :=
  (Spec.map_comp (CommRingCat.ofHom a) (CommRingCat.ofHom b)).symm

theorem sp_inj {R S : Type} [CommRing R] [CommRing S] {a b : R →+* S}
    (h : sp a = sp b) : a = b := congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem sp_surj {R S : Type} [CommRing R] [CommRing S] (f : Spec (.of S) ⟶ Spec (.of R)) :
    ∃ a : R →+* S, sp a = f := by
  obtain ⟨a,ha⟩ := Spec.map_surjective f
  exact ⟨a.hom, ha⟩
def fromRing (D : Scheme) (r : B →+* Γ(D,⊤)) : D ⟶ Spec (.of B) :=
  (ΓSpec.adjunction.homEquiv D (.op (.of B))) (CommRingCat.ofHom r).op

theorem fromRing_surj {D : Scheme} (r : D ⟶ Spec (.of B)) :
    ∃ h : B →+* Γ(D,⊤), fromRing D h = r := by
  obtain ⟨h,hh⟩ := (ΓSpec.adjunction.homEquiv D (.op (.of B))).surjective r
  exact ⟨h.unop.hom, hh⟩

theorem fromRing_inj {D : Scheme} {r s : B →+* Γ(D,⊤)}
    (h : fromRing D r = fromRing D s) : r = s := by
  have hh := (ΓSpec.adjunction.homEquiv D (.op (.of B))).injective h
  exact congrArg (fun f => f.unop.hom) hh

theorem fromRing_comp {D : Scheme} (r : B →+* Γ(D,⊤)) (f : R →+* B) :
    fromRing D r ≫ sp f = fromRing D (r.comp f) :=
  (ΓSpec.adjunction.homEquiv_naturality_right (CommRingCat.ofHom r).op
    (CommRingCat.ofHom f).op).symm

theorem sp_id (A : Type) [CommRing A] : sp (RingHom.id A) = 𝟙 _ :=
  Spec.map_id _

theorem sp_point (Y : Scheme) (w : Spec (.of K) ⟶ Y) :
    ∃ q : Γ(Y,⊤) →+* K, ∀ {B : Type} [CommRing B] (r : B →+* Γ(Y,⊤)),
      w ≫ fromRing Y r = sp (q.comp r) := by
  obtain ⟨q, hq⟩ := sp_surj (w ≫ fromRing Y (RingHom.id (Γ(Y,⊤))))
  refine ⟨q, ?_⟩
  intro B _ r
  rw [← sp_comp, hq, Category.assoc, fromRing_comp]
  rfl

open Polynomial

abbrev line (K : Type) [Field K] : Space K := Over.mk (sp C)

namespace Tower

variable {n : ℕ} (D : Tower K R n)

abbrev cover : Space K := Over.mk (sp (D.p.comp C))

def project : D.cover ⟶ line K := Over.homMk (sp D.p) (sp_comp _ _)

lemma over_base {f : D.cover ⟶ D.cover} {e : R →+* R} (hf : f ≫ D.project = D.project)
    (he : sp e = f.left) : e.comp D.p = D.p := by
  apply sp_inj
  rw [← sp_comp, he]
  exact congrArg Over.Hom.left hf

lemma deck_iso [IsDomain R] [CharP R 2] (e : R →+* R) (he : e.comp D.p = D.p) :
    ∃ u : D.cover ≅ D.cover, u.hom ≫ D.project = D.project ∧ u.hom.left = sp e := by
  obtain ⟨g, _, heg, hge⟩ := D.invert e he
  let i : D.cover.left ≅ D.cover.left :=
    ⟨sp e, sp g, by rw [sp_comp, heg, sp_id]; rfl, by rw [sp_comp, hge, sp_id]; rfl⟩
  have hi : i.hom ≫ D.cover.hom = D.cover.hom := by
    change sp e ≫ sp (D.p.comp C) = sp (D.p.comp C)
    rw [sp_comp, ← RingHom.comp_assoc, he]
  refine ⟨Over.isoMk i hi, Over.OverMorphism.ext ?_, rfl⟩
  change sp e ≫ sp D.p = sp D.p
  rw [sp_comp, he]

theorem abelian [IsDomain R] [CharP K 2] : AbelianGaloisCover D.project := by
  have := D.char_two
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (IsFinite.SpecMap_iff (CommRingCat.ofHom D.p)).mpr D.finite
  · exact (HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom D.p)).mpr D.etale
  · exact ⟨D.finite.to_isIntegral.comap_surjective D.inj⟩
  · change ConnectedSpace (Spec (.of R))
    infer_instance
  · intro u v hu hv
    obtain ⟨e, he⟩ := sp_surj u.hom.left
    obtain ⟨g, hg⟩ := sp_surj v.hom.left
    apply Over.OverMorphism.ext
    rw [Over.comp_left, Over.comp_left, ← he, ← hg, sp_comp, sp_comp,
      D.commute e g (D.over_base hu he) (D.over_base hv hg)]
  · intro x y h
    obtain ⟨f, hf⟩ := sp_surj x.left
    obtain ⟨g, hg⟩ := sp_surj y.left
    have he : f.comp D.p = g.comp D.p := by
      apply sp_inj
      rw [← sp_comp, ← sp_comp, hf, hg]
      exact congrArg Over.Hom.left h
    obtain ⟨e, h₁, h₂⟩ := D.move f g he
    obtain ⟨u, hu, hu'⟩ := D.deck_iso e h₁
    refine ⟨u, hu, Over.OverMorphism.ext ?_⟩
    rw [Over.comp_left, ← hf, hu', sp_comp, h₂, hg]

end Tower

/-- Separate two test points of a scheme by a clopen set coming from an idempotent. -/
lemma cc_separate {Y : Scheme} (v : Y ⟶ Spec (.of R))
    {a b : Spec (.of K) ⟶ Y} {f g : R →+* K}
    (hf : a ≫ v = sp f) (hg : b ≫ v = sp g)
    (e : R) (he : e^2 = e) (h0 : f e = 0) (h1 : g e = 1)
    (z : PrimeSpectrum K) :
    _root_.ConnectedComponents.mk (a z) ≠ _root_.ConnectedComponents.mk (b z) := by
  let U : Set Y := v ⁻¹' (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum R))
  have hu : IsClopen U := by
    have h := PrimeSpectrum.isClopen_basicOpen_of_mul_add e (1-e)
      (by rw [mul_sub, mul_one, ← sq, he, sub_self]) (add_sub_cancel _ _)
    exact h.preimage v.continuous
  have hmem {w : Spec (.of K) ⟶ Y} {q : R →+* K} (hw : w ≫ v = sp q) :
      w z ∈ U ↔ q e ∉ z.asIdeal := by
    change (w ≫ v) z ∈ (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum R)) ↔ _
    rw [hw]
    exact PrimeSpectrum.mem_basicOpen _ (PrimeSpectrum.comap q z)
  have hb : b z ∈ U := (hmem hg).mpr (by rw [h1]; exact z.isPrime.one_notMem)
  intro eq
  have hcc := _root_.ConnectedComponents.coe_eq_coe.mp eq
  have ha := hu.connectedComponent_subset hb
  rw [← hcc] at ha
  exact (hmem hf).mp (ha mem_connectedComponent) (by rw [h0]; exact z.asIdeal.zero_mem)

lemma cc_bound [CharP K 2] {n : ℕ} (Y : Scheme) (c : K →+* Γ(Y,⊤))
    (u : Γ(Y,⊤)) (a b : ℕ → Γ(Y,⊤)) (ha : Sol n u a) (hb : Sol n u b)
    (pts : ∀ i : Fin n, ∃ (w : Spec (.of K) ⟶ Y) (q : Γ(Y,⊤) →+* K),
      w ≫ fromRing Y (RingHom.id _) = sp q ∧
        ∀ j ≤ n, q (a j) = shift (i.val+1) (q ∘ b) j) :
    Nonempty (Fin n ↪ _root_.ConnectedComponents Y) := by
  choose w q hq hw using pts
  let z := IsLocalRing.closedPoint K
  let F (i : Fin n) := _root_.ConnectedComponents.mk (w i z)
  have sep (i j : Fin n) (h : i < j) : F i ≠ F j := by
    have : Nontrivial (Γ(Y,⊤)) := (q i).domain_nontrivial
    have : CharP (Γ(Y,⊤)) 2 := charP_of_injective_ringHom c.injective 2
    apply cc_separate _ (hq i) (hq j) (agree a b (i.val+1))
      (agree_idem ha hb _ i.isLt).1
    · apply agree_zero
      rw [hw _ _ i.isLt, shift_eq _ _ (by simp [hb.init])]
      rfl
    · apply agree_one
      intro k hk
      rw [hw _ _ (hk.trans i.isLt), shift_lt _ (show k < j.val+1 by omega)]
      rfl
  refine ⟨F, ?_⟩
  intro i j h
  exact le_antisymm (le_of_not_gt (fun e => sep j i e h.symm))
    (le_of_not_gt (fun e => sep i j e h))

end CubicCovers
end

noncomputable section
namespace CubicCovers

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory TensorProduct
open OMA.S_mo_199830
variable {K : Type} [Field K]

open Polynomial
variable {R A : Type} [CommRing R] [CommRing A] {n : ℕ}

def substHom (r : K[X]) : K[X] →+* K[X] := eval₂RingHom C r

lemma subst_C (r : K[X]) (a : K) : substHom r (C a) = C a := by simp [substHom]
lemma subst_X (r : K[X]) : substHom r X = r := by simp [substHom]

def polyMap (r : K[X]) : line K ⟶ line K :=
  Over.homMk (sp (substHom r)) (by
    change sp (substHom r) ≫ sp C = sp C
    rw [sp_comp]
    exact congrArg (fun h : K →+* K[X] => sp h) (RingHom.ext (subst_C r)))

def cubic : Fin 2 → (line K ⟶ line K) := ![polyMap (xi X), polyMap (eta X)]

variable {U : Space K} (j : U ⟶ line K)

def param (i : Fin 2) : U ⟶ line K := j ≫ cubic i

namespace Tower

variable (D : Tower K R n)

abbrev prodMap := Limits.Pi.map (fun _ : Fin 2 => D.project)

abbrev Fib (j : U ⟶ line K) := pullback (Limits.Pi.lift (param j)) D.prodMap

abbrev paramProj : D.Fib j ⟶ line K :=
  pullback.fst _ _ ≫ j

abbrev covProj (i : Fin 2) : D.Fib j ⟶ D.cover :=
  pullback.snd _ _ ≫ Limits.Pi.π (fun _ => D.cover) i

lemma covProj_eq (i : Fin 2) : D.covProj j i ≫ D.project = D.paramProj j ≫ cubic i := by
  have e := pullback.condition_assoc (f := Limits.Pi.lift (param j)) (g := D.prodMap)
    (Limits.Pi.π (fun _ => line K) i)
  rw [prodMap, Limits.Pi.lift_π, Limits.Pi.map_π] at e
  unfold covProj paramProj
  rw [Category.assoc, Category.assoc]
  exact e.symm

lemma fib_lift (w : Point K ⟶ U) (x y : Point K ⟶ D.cover)
    (hx : x ≫ D.project = (w ≫ j) ≫ cubic 0)
    (hy : y ≫ D.project = (w ≫ j) ≫ cubic 1) :
    ∃ h : Point K ⟶ D.Fib j, h ≫ D.paramProj j = w ≫ j ∧
      h ≫ D.covProj j 0 = x ∧ h ≫ D.covProj j 1 = y := by
  let r : Fin 2 → (Point K ⟶ D.cover) := ![x,y]
  have he : w ≫ Limits.Pi.lift (param j) = Limits.Pi.lift r ≫ D.prodMap := by
    apply Limits.Pi.hom_ext
    intro i
    rw [Category.assoc, Category.assoc, Limits.Pi.lift_π, prodMap, Limits.Pi.map_π,
      Limits.Pi.lift_π_assoc, param, ← Category.assoc]
    fin_cases i
    · exact hx.symm
    · exact hy.symm
  refine ⟨pullback.lift _ _ he, ?_, ?_, ?_⟩
  · rw [paramProj, pullback.lift_fst_assoc]
  · rw [covProj, pullback.lift_snd_assoc, Limits.Pi.lift_π]
    rfl
  · rw [covProj, pullback.lift_snd_assoc, Limits.Pi.lift_π]
    rfl

lemma lift_point {u : Point K ⟶ line K} {t : K[X] →+* K} (ht : sp t = u.left)
    {r : K[X]} {z : ℕ → K} (hz : Sol n (t r) z) :
    ∃ (x : Point K ⟶ D.cover) (f : R →+* K), x ≫ D.project = u ≫ polyMap r ∧
      x.left = sp f ∧ ∀ i ≤ n, f (D.a i) = z i := by
  have h : Sol n ((t.comp (substHom r)) X) z := by
    rw [RingHom.comp_apply, subst_X]
    exact hz
  obtain ⟨f, hf, hf'⟩ := D.lift _ _ h
  have h' : sp f ≫ D.project.left = (u ≫ polyMap r).left := by
    change sp f ≫ sp D.p = u.left ≫ sp (substHom r)
    rw [← ht, sp_comp, sp_comp, hf]
  have h'' : sp f ≫ D.cover.hom = (Point K).hom := by
    rw [← Over.w D.project, ← Category.assoc, h', Over.w]
  exact ⟨Over.homMk (sp f) h'', f, Over.OverMorphism.ext h', rfl, hf'⟩

lemma eqn_section {Y : Space K} {x : Y ⟶ D.cover} {s : Y ⟶ line K} {r : K[X]}
    (he : x ≫ D.project = s ≫ polyMap r)
    {t : K[X] →+* Γ(Y.left,⊤)} {f : R →+* Γ(Y.left,⊤)}
    (ht : fromRing Y.left t = s.left) (hf : fromRing Y.left f = x.left) :
    Sol n (t r) (f ∘ D.a) := by
  have e : f.comp D.p = t.comp (substHom r) := by
    apply fromRing_inj
    rw [← fromRing_comp, ← fromRing_comp, ht, hf]
    exact congrArg Over.Hom.left he
  have h : f (D.p X) = t r := by
    rw [← RingHom.comp_apply, e, RingHom.comp_apply, subst_X]
  rw [← h]
  exact D.sol.map _

variable [CharP K 2] [IsAlgClosed K]

lemma distinct_pt (w : Point K ⟶ U)
    {t : K[X] →+* Γ((D.Fib j).left,⊤)} {f g : R →+* Γ((D.Fib j).left,⊤)}
    (ht : fromRing _ t = (D.paramProj j).left)
    (hf : fromRing _ f = (D.covProj j 0).left)
    (hg : fromRing _ g = (D.covProj j 1).left)
    (i : Fin n) :
    ∃ (v : Spec (.of K) ⟶ (D.Fib j).left) (q : Γ((D.Fib j).left,⊤) →+* K),
      v ≫ fromRing _ (RingHom.id _) = sp q ∧
      ∀ l ≤ n, q ((f ∘ D.a) l) =
        shift (i.val+1) (q ∘ transfer (t X) (g ∘ D.a)) l := by
  obtain ⟨u, hu⟩ := sp_surj (w ≫ j).left
  obtain ⟨b, hb⟩ := sol_field (eta (u X)) n
  obtain ⟨y, gy, hy, hgy, hy'⟩ := D.lift_point hu
    (r := eta X) (z := b) (by rw [map_eta]; exact hb)
  let a := transfer (u X) b
  obtain ⟨x, fx, hx, hfx, hx'⟩ := D.lift_point hu
    (r := xi X) (z := shift (i.val+1) a) (by
      rw [map_xi]
      exact hb.transfer.shifted (by omega))
  obtain ⟨v, hv, hvx, hvy⟩ := D.fib_lift j w x y hx hy
  obtain ⟨q, hq⟩ := sp_point _ v.left
  have qt : q.comp t = u := by
    apply sp_inj
    rw [← hq t, ht, hu, ← Over.comp_left, hv]
  have qf : q.comp f = fx := by
    apply sp_inj
    rw [← hq f, hf, ← hfx, ← Over.comp_left, hvx]
  have qg : q.comp g = gy := by
    apply sp_inj
    rw [← hq g, hg, ← hgy, ← Over.comp_left, hvy]
  refine ⟨v.left, q, hq _, ?_⟩
  intro l hl
  change (q.comp f) (D.a l) = _
  rw [qf, hx' l hl]
  apply shift_congr
  intro k hk
  simp only [Function.comp_apply, transfer_map, ← RingHom.comp_apply, qt]
  cases k with
  | zero =>
    change b 0 = (q.comp g) (D.a 0)
    rw [qg, hy' 0 (by omega)]
  | succ k =>
    simp only [a, transfer, Function.comp_apply, ← RingHom.comp_apply, qg,
      hy' _ (hk.trans hl), hy' k (by omega)]

theorem many_components (w : Point K ⟶ U) :
    Nonempty (Fin n ↪ _root_.ConnectedComponents (D.Fib j).left) := by
  obtain ⟨t, ht⟩ := fromRing_surj (D.paramProj j).left
  obtain ⟨f, hf⟩ := fromRing_surj (D.covProj j 0).left
  obtain ⟨g, hg⟩ := fromRing_surj (D.covProj j 1).left
  have hx := D.eqn_section (r := xi X) (D.covProj_eq j 0) ht hf
  have hy := D.eqn_section (r := eta X) (D.covProj_eq j 1) ht hg
  rw [map_xi] at hx
  rw [map_eta] at hy
  apply cc_bound _ (t.comp C) _ _ _ hx _ (D.distinct_pt j w ht hf hg)
  rcases subsingleton_or_nontrivial (Γ((D.Fib j).left,⊤)) with h|h
  · exact ⟨Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  have : CharP (Γ((D.Fib j).left,⊤)) 2 :=
    charP_of_injective_ringHom (t.comp C).injective 2
  exact hy.transfer

end Tower

theorem infinite_index [CharP K 2] [IsAlgClosed K] (w : Point K ⟶ U) :
    InfiniteIndex (C := fun _ => line K) (param j) := by
  intro N
  obtain ⟨S, _, _, ⟨D⟩⟩ := Tower.exists_tower K (N+1)
  exact ⟨fun _ => D.cover, fun _ => D.project, fun _ => D.abelian, D.many_components j w⟩

end CubicCovers
end

noncomputable section
namespace CubicCovers

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory TensorProduct
open OMA.S_mo_199830
variable {K : Type} [Field K]

open Polynomial

def punct (K : Type) [Field K] : K[X] := X*(X+1)
abbrev Loc (K : Type) [Field K] := Localization.Away (punct K)
abbrev res (K : Type) [Field K] := algebraMap K[X] (Loc K)

lemma punct_ne (K : Type) [Field K] : punct K ≠ 0 :=
  mul_ne_zero X_ne_zero (by
    intro h
    have := congrArg (eval (0 : K)) h
    simp at this)

lemma loc_dom (K : Type) [Field K] : IsDomain (Loc K) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _
    (powers_le_nonZeroDivisors_of_noZeroDivisors (punct_ne K))

lemma res_inj (K : Type) [Field K] : Function.Injective (res K) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors (punct_ne K))

abbrev curve (K : Type) [Field K] : Space K := Over.mk (sp ((res K).comp C))

def inc (K : Type) [Field K] : curve K ⟶ line K :=
  Over.homMk (sp (res K)) (sp_comp _ _)

lemma inc_open (K : Type) [Field K] : IsOpenImmersion (inc K).left :=
  IsOpenImmersion.of_isLocalization (S := Loc K) (punct K)

lemma line_smooth (K : Type) [Field K] : Smooth (line K).hom := by
  change Smooth (sp (algebraMap K K[X]))
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)
    (φ := CommRingCat.ofHom (algebraMap K K[X]))).mpr
      ((RingHom.smooth_algebraMap (R := K) (S := K[X])).mpr ⟨Algebra.FormallySmooth.polynomial K, inferInstance⟩)

lemma good_line (K : Type) [Field K] : SmoothCurve (line K) := by
  have := line_smooth K
  refine ⟨⟨?_,?_,?_,inferInstance⟩,this,?_⟩
  · change AlgebraicGeometry.IsIntegral (Spec (.of K[X]))
    infer_instance
  · change IsSeparated (sp (C : K →+* K[X]))
    infer_instance
  · change QuasiCompact (sp (C : K →+* K[X]))
    infer_instance
  · change topologicalKrullDim (PrimeSpectrum K[X]) = 1
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field, zero_add]

lemma good_curve (K : Type) [Field K] : Variety (curve K) := by
  have := loc_dom K
  have := inc_open K
  have := line_smooth K
  refine ⟨?_,?_,?_,?_⟩
  · change AlgebraicGeometry.IsIntegral (Spec (.of (Loc K)))
    infer_instance
  · change IsSeparated (sp ((res K).comp C))
    infer_instance
  · change QuasiCompact (sp ((res K).comp C))
    infer_instance
  · rw [← Over.w (inc K)]
    infer_instance

lemma dominant_sp {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Injective f) : IsDominant (sp f) :=
  ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical f).mpr
    (by rw [(RingHom.injective_iff_ker_eq_bot f).mp hf]; exact bot_le)⟩

lemma curve_point (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    Nonempty (Point K ⟶ curve K) := by
  obtain ⟨t, ht⟩ := as_root (1 : K)
  have h : IsUnit ((evalRingHom t) (punct K)) := by
    simp only [coe_evalRingHom, punct, eval_mul, eval_X, eval_add, eval_one]
    rw [mul_add, mul_one, ← sq, ht, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    exact isUnit_one
  let w : Loc K →+* K := IsLocalization.Away.lift _ h
  refine ⟨Over.homMk (sp w) ?_⟩
  change sp w ≫ sp ((res K).comp C) = 𝟙 _
  have he : w.comp ((res K).comp C) = RingHom.id K := by
    ext x
    exact (IsLocalization.Away.lift_eq (punct K) h (S := Loc K) (C x)).trans (eval_C)
  rw [sp_comp, he, sp_id]

/-- The coordinate ring of the punctured line is generated by the two
cubics after their sum has been made invertible. -/
lemma localized_surj {B : Type} [CommRing B] (f : B →+* Loc K) (c : K →+* B)
    (hc : ∀ k, f (c k) = res K (C k))
    (x s : B) (hx : f x = res K (xi X)) (hs : f s = res K (punct K)) :
    ∃ g : Localization.Away s →+* Loc K, Function.Surjective g ∧
      g.comp (algebraMap B _) = f := by
  let j := algebraMap B (Localization.Away s)
  have hunit : IsUnit (f s) := hs.symm ▸ IsLocalization.Away.algebraMap_isUnit (punct K)
  let g : Localization.Away s →+* Loc K := IsLocalization.Away.lift _ hunit
  have hj (y : B) : g (j y) = f y := IsLocalization.Away.lift_eq s hunit y
  let i : Localization.Away s := IsLocalization.Away.invSelf s
  have hi : j s * i = 1 := IsLocalization.Away.mul_invSelf s
  have hi' : res K (punct K) * g i = 1 := by
    rw [← hs, ← hj, ← map_mul, hi, map_one]
  let l : K[X] →+* Localization.Away s := eval₂RingHom (j.comp c) (j x * i)
  have hl : g.comp l = res K := by
    apply Polynomial.ringHom_ext
    · intro k
      simp [l, hj, hc]
    · have he : g (j x * i) = res K X := by
        have hx' : xi (X : K[X]) = X * punct K := by unfold xi punct; ring
        rw [map_mul, hj, hx, hx', map_mul, mul_assoc, hi', mul_one]
      rw [RingHom.comp_apply, show l X = j x * i by simp [l], he]
  refine ⟨g, ?_, RingHom.ext hj⟩
  intro y
  obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj (punct K) y
  refine ⟨l a * i^m, ?_⟩
  rw [map_mul, map_pow, ← RingHom.comp_apply, hl]
  change res K a * g i ^ m = y
  change y * res K (punct K) ^ m = res K a at ha
  rw [← ha, mul_assoc, ← mul_pow, hi', one_pow, mul_one]

lemma cubic_immersion [CharP K 2] {Y : Scheme} (j : Spec (.of (Loc K)) ⟶ Y)
    (u v : Y ⟶ Spec (.of K[X]))
    (hx : j ≫ u = sp (res K) ≫ sp (substHom (xi X)))
    (hy : j ≫ v = sp (res K) ≫ sp (substHom (eta X))) :
    IsImmersion j := by
  obtain ⟨a, rfl⟩ := fromRing_surj u
  obtain ⟨b, rfl⟩ := fromRing_surj v
  let w := fromRing Y (RingHom.id (Γ(Y,⊤)))
  obtain ⟨f, hf⟩ := sp_surj (j ≫ w)
  have ha : f.comp a = (res K).comp (substHom (xi X)) := by
    apply sp_inj
    rw [← sp_comp, hf, Category.assoc, ← sp_comp, ← hx]
    unfold w
    rw [fromRing_comp]
    rfl
  have hb : f.comp b = (res K).comp (substHom (eta X)) := by
    apply sp_inj
    rw [← sp_comp, hf, Category.assoc, ← sp_comp, ← hy]
    unfold w
    rw [fromRing_comp]
    rfl
  have hs : f (a X + b X) = res K (punct K) := by
    rw [map_add, ← RingHom.comp_apply, ← RingHom.comp_apply f, ha, hb,
      RingHom.comp_apply, RingHom.comp_apply, subst_X, subst_X, ← map_add, sum_cubic]
    rfl
  have hc (k : K) : f ((a.comp C) k) = res K (C k) := by
    rw [RingHom.comp_apply, ← RingHom.comp_apply f, ha, RingHom.comp_apply, subst_C]
  have hax : f (a X) = res K (xi X) := by
    rw [← RingHom.comp_apply, ha, RingHom.comp_apply, subst_X]
  obtain ⟨g, hg, hg'⟩ := localized_surj f _ hc _ _ hax hs
  have hclosed : IsClosedImmersion (sp g) :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom g) hg
  have hopen := IsOpenImmersion.of_isLocalization (S := Localization.Away (a X + b X)) (a X + b X)
  have : IsImmersion (j ≫ w) := by
    rw [← hf, ← hg', ← sp_comp]
    infer_instance
  exact IsImmersion.of_comp j w

lemma param_immersion (K : Type) [Field K] [CharP K 2] :
    IsImmersion (Limits.Pi.lift (param (inc K))).left := by
  apply cubic_immersion _ (Limits.Pi.π (fun _ : Fin 2 => line K) 0).left
    (Limits.Pi.π (fun _ : Fin 2 => line K) 1).left
  · rw [← Over.comp_left, Limits.Pi.lift_π]
    rfl
  · rw [← Over.comp_left, Limits.Pi.lift_π]
    rfl

end CubicCovers
end

noncomputable section
namespace CubicCovers

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory TensorProduct
open OMA.S_mo_199830
variable {K : Type} [Field K]

open Polynomial

abbrev origin (K : Type) [Field K] := RingHom.ker (evalRingHom (0 : K))
local instance origin_prime (K : Type) [Field K] : (origin K).IsPrime :=
  RingHom.ker_isPrime (evalRingHom (0 : K))

abbrev Germ (K : Type) [Field K] := Localization.AtPrime (origin K)
abbrev loc (K : Type) [Field K] := algebraMap K[X] (Germ K)
abbrev unif (K : Type) [Field K] := loc K X

lemma zero_iff (p : K[X]) : p ∈ origin K ↔ eval 0 p = 0 := Iff.rfl

lemma loc_inj (K : Type) [Field K] : Function.Injective (loc K) :=
  IsLocalization.injective _ (origin K).primeCompl_le_nonZeroDivisors

lemma loc_unit (p : K[X]) : IsUnit (loc K p) ↔ eval 0 p ≠ 0 :=
  IsLocalization.AtPrime.isUnit_to_map_iff (Germ K) (origin K) _

def eps (K : Type) [Field K] : Germ K →+* K :=
  IsLocalization.lift (g := evalRingHom (0 : K)) (M := (origin K).primeCompl)
    (fun y => isUnit_iff_ne_zero.mpr y.2)

lemma eps_loc (p : K[X]) : eps K (loc K p) = eval 0 p :=
  IsLocalization.lift_eq (g := evalRingHom (0 : K)) (M := (origin K).primeCompl)
    (S := Germ K) (fun y => isUnit_iff_ne_zero.mpr y.2) p

lemma eps_unif (K : Type) [Field K] : eps K (unif K) = 0 :=
  (eps_loc _).trans eval_X

def constG (K : Type) [Field K] : K →+* Germ K := (loc K).comp C

lemma eps_const (z : K) : eps K (constG K z) = z := (eps_loc _).trans eval_C

lemma subst_zero (r p : K[X]) (h : eval 0 r = 0) :
    eval 0 (substHom r p) = eval 0 p := by
  have he : (evalRingHom 0).comp (substHom r) = evalRingHom 0 := by
    apply Polynomial.ringHom_ext
    · intro k
      rw [RingHom.comp_apply, subst_C]
    · rw [RingHom.comp_apply, subst_X]
      exact h.trans eval_X.symm
  exact DFunLike.congr_fun he p

lemma loc_subst_unit (r : K[X]) (h : eval 0 r = 0) (y : (origin K).primeCompl) :
    IsUnit (((loc K).comp (substHom r)) y) := by
  rw [RingHom.comp_apply, loc_unit, subst_zero r _ h]
  exact y.2

def pullG (r : K[X]) (h : eval 0 r = 0) : Germ K →+* Germ K :=
  IsLocalization.lift (loc_subst_unit r h)

lemma pullG_loc (r : K[X]) (h : eval 0 r = 0) (p : K[X]) :
    pullG r h (loc K p) = loc K (substHom r p) :=
  IsLocalization.lift_eq (S := Germ K) (loc_subst_unit r h) p

lemma pullG_const (r : K[X]) (h : eval 0 r = 0) (z : K) :
    pullG r h (constG K z) = constG K z := by
  change pullG _ _ (loc K (C z)) = loc K (C z)
  rw [pullG_loc, subst_C]

lemma unif_ne (K : Type) [Field K] : unif K ≠ 0 :=
  (map_ne_zero_iff (loc K) (loc_inj K)).mpr X_ne_zero

lemma order_exists (a : Germ K) (ha : a ≠ 0) :
    ∃ (m : ℕ) (u : Germ K), IsUnit u ∧ a = unif K ^ m * u := by
  obtain ⟨⟨p,s⟩, h⟩ := IsLocalization.surj (origin K).primeCompl a
  change a * loc K (s : K[X]) = loc K p at h
  have hs : IsUnit (loc K (s : K[X])) := IsLocalization.map_units _ s
  have hp : p ≠ 0 := fun h0 => (mul_ne_zero ha hs.ne_zero) (h.trans (by rw [h0, map_zero]))
  obtain ⟨q,hq,hd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  have hq' := (loc_unit q).mpr (mt (dvd_iff_isRoot (a := 0) (p := q)).mpr hd)
  rw [map_zero, sub_zero] at hq
  obtain ⟨u, hu⟩ := hs
  refine ⟨rootMultiplicity 0 p, loc K q * ↑u⁻¹, hq'.mul (Units.isUnit _), ?_⟩
  rw [hq, map_mul, map_pow, ← hu] at h
  change a = loc K X ^ rootMultiplicity 0 p * _
  rw [← mul_assoc, ← h, mul_assoc, Units.mul_inv, mul_one]

lemma order_le {m n : ℕ} {u v : Germ K} (hu : IsUnit u)
    (h : unif K ^ m * u = unif K ^ n * v) : n ≤ m := by
  by_contra! hlt
  obtain ⟨j, hj⟩ : ∃ j, n = m + (j+1) := ⟨n-m-1, by omega⟩
  rw [hj, pow_add, mul_assoc] at h
  have he := mul_left_cancel₀ (pow_ne_zero m (unif_ne K)) h
  have h0 := (hu.map (eps K)).ne_zero
  apply h0
  rw [he, map_mul, map_pow, eps_unif, zero_pow (by omega), zero_mul]

abbrev px (K : Type) [Field K] := xi (X : K[X])
abbrev py (K : Type) [Field K] := eta (X : K[X])
lemma px_zero (K : Type) [Field K] : eval 0 (px K) = 0 := by simp [px, xi]
lemma py_zero (K : Type) [Field K] : eval 0 (py K) = 0 := by simp [py, eta]

abbrev pullX (K : Type) [Field K] := pullG (px K) (px_zero K)
abbrev pullY (K : Type) [Field K] := pullG (py K) (py_zero K)

lemma pull_order {m : ℕ} {a u : Germ K} (hu : IsUnit u) (ha : a = unif K^m * u) :
    (∃ w : Germ K, IsUnit w ∧ pullX K a = unif K^(2*m) * w) ∧
    (∃ w : Germ K, IsUnit w ∧ pullY K a = unif K^m * w) := by
  have h1 : IsUnit (unif K+1) := by
    have h := (loc_unit (X + 1 : K[X])).mpr (by simp)
    rw [map_add, map_one] at h
    exact h
  have hx : pullX K (unif K) = unif K ^ 2 * (unif K + 1) := by
    rw [pullX, unif, pullG_loc, subst_X, px, xi, map_mul, map_pow, map_add, map_one]
  have hy : pullY K (unif K) = unif K * (unif K + 1)^2 := by
    rw [pullY, unif, pullG_loc, subst_X, py, eta, map_mul, map_pow, map_add, map_one]
  constructor
  · refine ⟨_, (h1.pow m).mul (hu.map (pullX K)), ?_⟩
    rw [ha, map_mul, map_pow, hx, mul_pow, ← pow_mul, mul_assoc]
  · refine ⟨_, ((h1.pow 2).pow m).mul (hu.map (pullY K)), ?_⟩
    rw [ha, map_mul, map_pow, hy, mul_pow, mul_assoc]

lemma vanishing (a b : Germ K) (ha : eps K a = 0)
    (hxy : pullX K a = pullY K b) (hyx : pullY K a = pullX K b) :
    a = 0 := by
  by_contra hne
  obtain ⟨m, u, hu, ha'⟩ := order_exists a hne
  obtain ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩ := pull_order hu ha'
  have hb : b ≠ 0 := by
    intro e
    apply mul_ne_zero (pow_ne_zero (2*m) (unif_ne K)) hx.ne_zero
    rw [← hx', hxy, e, map_zero]
  obtain ⟨n, v, hv, hb'⟩ := order_exists b hb
  obtain ⟨⟨x',_,hx''⟩,⟨y',hy₂,hy''⟩⟩ := pull_order hv hb'
  rw [hx', hy''] at hxy
  rw [hy', hx''] at hyx
  have h₁ := order_le hy₂ hxy.symm
  have h₂ := order_le hy hyx
  obtain rfl : m = 0 := by omega
  exact (hu.map (eps K)).ne_zero (by simpa [ha'] using ha)

def reset (K : Type) [Field K] : Germ K →+* Germ K := (constG K).comp (eps K)

lemma rigid_germ (a b : Germ K)
    (hxy : pullX K a = pullY K b) (hyx : pullY K a = pullX K b) :
    a = reset K a := by
  let z := eps K a
  change a = constG K z
  apply sub_eq_zero.mp
  apply vanishing (a - constG K z) (b - constG K z)
  · rw [map_sub, eps_const, sub_self]
  · rw [map_sub, map_sub, hxy, pullX, pullY, pullG_const, pullG_const]
  · rw [map_sub, map_sub, hyx, pullX, pullY, pullG_const, pullG_const]

lemma rigid_homs {R : Type} [CommRing R] (a b : R →+* Germ K)
    (hxy : (pullX K).comp a = (pullY K).comp b)
    (hyx : (pullY K).comp a = (pullX K).comp b) : a = (reset K).comp a :=
  RingHom.ext fun r => rigid_germ (a r) (b r)
    (DFunLike.congr_fun hxy r) (DFunLike.congr_fun hyx r)

lemma eps_pull (r : K[X]) (h : eval 0 r = 0) :
    (eps K).comp (pullG r h) = eps K := by
  apply IsLocalization.ringHom_ext (origin K).primeCompl
  apply RingHom.ext
  intro p
  change eps K (pullG r h (loc K p)) = eps K (loc K p)
  rw [pullG_loc, eps_loc, eps_loc, subst_zero _ _ h]

lemma eps_closed (K : Type) [Field K] :
    sp (eps K) (IsLocalRing.closedPoint K) = IsLocalRing.closedPoint (Germ K) := by
  have := IsLocalHom.of_surjective (eps K) (fun z => ⟨constG K z, eps_const z⟩)
  exact IsLocalRing.comap_closedPoint (eps K)

lemma rigid_on_affine {A : Type} [CommRing A] (a b : Spec (.of (Germ K)) ⟶ Spec (.of A))
    (hxy : sp (pullX K) ≫ a = sp (pullY K) ≫ b)
    (hyx : sp (pullY K) ≫ a = sp (pullX K) ≫ b) : a = sp (reset K) ≫ a := by
  obtain ⟨f, rfl⟩ := sp_surj a
  obtain ⟨g, rfl⟩ := sp_surj b
  rw [sp_comp, sp_comp] at hxy hyx
  rw [sp_comp]
  exact congrArg (fun h : A →+* Germ K => sp h) (rigid_homs f g (sp_inj hxy) (sp_inj hyx))

lemma rigid_local {G : Scheme} (a b : Spec (.of (Germ K)) ⟶ G)
    (hxy : sp (pullX K) ≫ a = sp (pullY K) ≫ b)
    (hyx : sp (pullY K) ≫ a = sp (pullX K) ≫ b) : a = sp (reset K) ≫ a := by
  have he : sp (eps K) ≫ a = sp (eps K) ≫ b := by
    have hh := congrArg (fun h => sp (eps K) ≫ h) hxy
    rw [← Category.assoc, ← Category.assoc, sp_comp, sp_comp, pullX, pullY, eps_pull, eps_pull] at hh
    exact hh
  let z := IsLocalRing.closedPoint (Germ K)
  have hz : a z = b z := by
    unfold z
    rw [← eps_closed]
    exact congrArg (fun f : Spec (.of K) ⟶ G => f (IsLocalRing.closedPoint K)) he
  let i := G.affineCover.idx (a z)
  let j := G.affineCover.f i
  have hmem : a z ∈ Set.range j := G.affineCover.covers (a z)
  have hsub (d : Spec (.of (Germ K)) ⟶ G) (hd : d z ∈ Set.range j) :
      Set.range d ⊆ Set.range j := by
    rintro _ ⟨x,rfl⟩
    exact ((IsLocalRing.specializes_closedPoint x).map d.continuous).mem_open
      (j.isOpenEmbedding.isOpen_range) hd
  let A := IsOpenImmersion.lift j a (hsub a hmem)
  let B := IsOpenImmersion.lift j b (hsub b (hz ▸ hmem))
  have ha : A ≫ j = a := IsOpenImmersion.lift_fac _ _ _
  have hb : B ≫ j = b := IsOpenImmersion.lift_fac _ _ _
  have h₁ : sp (pullX K) ≫ A = sp (pullY K) ≫ B := by
    rw [← cancel_mono j, Category.assoc, Category.assoc, ha, hb, hxy]
  have h₂ : sp (pullY K) ≫ A = sp (pullX K) ≫ B := by
    rw [← cancel_mono j, Category.assoc, Category.assoc, ha, hb, hyx]
  have h : A = sp (reset K) ≫ A := rigid_on_affine A B h₁ h₂
  rw [← ha, ← Category.assoc]
  exact congrArg (fun f => f ≫ j) h

lemma lift_subst (r : K[X]) (h : eval 0 r = 0) :
    sp (pullG r h) ≫ sp (loc K) = sp (loc K) ≫ sp (substHom r) := by
  rw [sp_comp, sp_comp]
  exact congrArg (fun f : K[X] →+* Germ K => sp f) (RingHom.ext (pullG_loc r h))

lemma lift_reset (K : Type) [Field K] :
    sp (reset K) ≫ sp (loc K) =
      sp (loc K) ≫ sp C ≫ sp (evalRingHom (0 : K)) := by
  rw [← Category.assoc, sp_comp, sp_comp, sp_comp]
  apply congrArg (fun f : K[X] →+* Germ K => sp f)
  apply RingHom.ext
  intro p
  change constG K (eps K (loc K p)) = constG K (eval 0 p)
  rw [eps_loc]

lemma flip_X (K : Type) [Field K] [CharP K 2] :
    substHom (X+1 : K[X]) (px K) = py K := by
  rw [px, map_xi, subst_X, xi, add_assoc, CharTwo.add_self_eq_zero, add_zero, py, eta,
    mul_comm]

lemma flip_Y (K : Type) [Field K] [CharP K 2] :
    substHom (X+1 : K[X]) (py K) = px K := by
  rw [py, map_eta, subst_X, eta, add_assoc, CharTwo.add_self_eq_zero, add_zero, px, xi,
    mul_comm]

lemma poly_comp {r s : K[X]} : polyMap r ≫ polyMap s = polyMap (substHom r s) := by
  apply Over.OverMorphism.ext
  change sp (substHom r) ≫ sp (substHom s) = sp (substHom _)
  rw [sp_comp]
  apply congrArg (fun h : K[X] →+* K[X] => sp h)
  apply Polynomial.ringHom_ext
  · intro z
    rw [RingHom.comp_apply, subst_C, subst_C, subst_C]
  rw [RingHom.comp_apply, subst_X, subst_X]

lemma reverse_eq [CharP K 2] {G : Space K} {a b : line K ⟶ G}
    (h : polyMap (px K) ≫ a = polyMap (py K) ≫ b) :
    polyMap (py K) ≫ a = polyMap (px K) ≫ b := by
  have hh := congrArg (fun f => polyMap (X+1 : K[X]) ≫ f) h
  rw [← Category.assoc, ← Category.assoc, poly_comp, poly_comp, flip_X, flip_Y] at hh
  exact hh

def zeroPt (K : Type) [Field K] : Point K ⟶ line K :=
  Over.homMk (sp (evalRingHom 0)) (by
    change sp (evalRingHom (0 : K)) ≫ sp C = 𝟙 _
    have he : (evalRingHom (0 : K)).comp C = RingHom.id K := RingHom.ext fun _ => eval_C
    rw [sp_comp, he, sp_id])

def forgetLine (K : Type) [Field K] : line K ⟶ Point K :=
  Over.homMk (line K).hom (Category.comp_id _)

lemma rigid_global [CharP K 2] {G : Space K} [IsSeparated G.hom] (a b : line K ⟶ G)
    (h : polyMap (px K) ≫ a = polyMap (py K) ≫ b) :
    a = forgetLine K ≫ zeroPt K ≫ a := by
  have h₁ : sp (pullX K) ≫ sp (loc K) ≫ a.left = sp (pullY K) ≫ sp (loc K) ≫ b.left := by
    rw [← Category.assoc, ← Category.assoc, pullX, pullY, lift_subst, lift_subst,
      Category.assoc, Category.assoc]
    exact congrArg (fun f => sp (loc K) ≫ f.left) h
  have h₂ : sp (pullY K) ≫ sp (loc K) ≫ a.left = sp (pullX K) ≫ sp (loc K) ≫ b.left := by
    rw [← Category.assoc, ← Category.assoc, pullX, pullY, lift_subst, lift_subst,
      Category.assoc, Category.assoc]
    exact congrArg (fun f => sp (loc K) ≫ f.left) (reverse_eq h)
  have he := rigid_local _ _ h₁ h₂
  rw [← Category.assoc, lift_reset, Category.assoc, Category.assoc] at he
  have : AlgebraicGeometry.IsReduced (line K).left := by
    change AlgebraicGeometry.IsReduced (Spec (.of K[X]))
    infer_instance
  have := dominant_sp (loc K) (loc_inj K)
  apply Over.OverMorphism.ext
  exact ext_of_isDominant_of_isSeparated G.hom (by rw [Over.w, Over.w]) (sp (loc K)) he

lemma rigid_points [CharP K 2] {G : Space K} [IsSeparated G.hom] (a b : line K ⟶ G)
    (h : polyMap (px K) ≫ a = polyMap (py K) ≫ b) (x y : Point K ⟶ line K) :
    x ≫ a = y ≫ a := by
  have he : x ≫ forgetLine K = y ≫ forgetLine K :=
    Over.OverMorphism.ext ((Over.w x).trans (Over.w y).symm)
  rw [rigid_global a b h, ← Category.assoc, he, Category.assoc]

lemma extend_line {G : Space K} [IsSeparated G.hom] (a b : line K ⟶ G)
    (h : inc K ≫ a = inc K ≫ b) : a = b := by
  have : AlgebraicGeometry.IsReduced (line K).left := by
    change AlgebraicGeometry.IsReduced (Spec (.of K[X]))
    infer_instance
  have hdom : IsDominant (inc K).left := dominant_sp _ (res_inj K)
  apply Over.OverMorphism.ext
  exact ext_of_isDominant_of_isSeparated G.hom (by rw [Over.w, Over.w]) (inc K).left
    (congrArg Over.Hom.left h)

open scoped MonObj

lemma no_relation (K : Type) [Field K] [CharP K 2] :
    ¬ GroupRelation (C := fun _ => line K) (param (inc K)) := by
  rintro ⟨G,g,hsep,_,_,_,⟨i,x,y,hne⟩,h⟩
  have : IsSeparated G.X.hom := hsep
  rw [Fin.prod_univ_two] at h
  have he : polyMap (px K) ≫ g 0 = polyMap (py K) ≫ (g 1)⁻¹ := by
    apply extend_line
    rw [← Category.assoc, ← Category.assoc, GrpObj.comp_inv]
    exact eq_inv_of_mul_eq_one_left h
  apply hne
  fin_cases i
  · exact rigid_points _ _ he x y
  · have he' := rigid_points _ _ (reverse_eq he).symm x y
    rw [GrpObj.comp_inv, GrpObj.comp_inv] at he'
    exact inv_injective he'

end CubicCovers
end

open CubicCovers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199830.main) := by
  intro h
  let K := AlgebraicClosure (ZMod 2)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨w⟩ := curve_point K
  exact no_relation K (h 2 2 (fun _ => line K) (curve K) (param (inc K))
    (fun _ => good_line K) (good_curve K) (param_immersion K) (infinite_index _ w))
