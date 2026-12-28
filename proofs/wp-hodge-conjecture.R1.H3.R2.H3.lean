import OMAReductions.R_wp_hodge_conjecture_R1_H3_R2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Tactic.Push
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The Segre product and its first projection

Step wp-hodge-conjecture.R1.H3.R2.H3. Credit: @William7743.

Use rank-one equations and the equations of the base on each column.
The partial traces recover both factors. Pair base charts with explicit
affine charts of projective space, using a nonzero diagonal entry to
read the second factor. To prove injectivity of each real differential,
compose first with the left trace and then, separately, with normalized
coordinates of the right trace. The given inverse to a base chart is only
assumed continuous. This proof never differentiates that inverse.

For projection of an arbitrary small support we reuse our proof of the
regular image lemma for wp-hodge-conjecture.R2.H3.R2.H1.
Source: https://github.com/William7743/open-math-agents/blob/91a2a79f6bdca46b9ab84ea11bdaa9f22d25c24f/proofs/wp-hodge-conjecture.R2.H3.R2.H1.lean


We use the precise potentially infinite collection of local homogeneous
presentations in the statement. No single global tuple is assumed.
For closedness, project a homogeneous incidence locus using a polynomial
certificate at each point outside the image, and extract a homogeneous
part of the certificate. For the bound, choose one target linear form
at a time, pulling back through every admissible presentation at once.
Each new form avoids all the minimal primes below the vertex from the
previous step. This uses only a finite union of proper subspaces.
The source height bound then precludes even a single missed line.

The elementary cone lemmas are adapted from our proof
https://github.com/William7743/open-math-agents/blob/013063e58e9bf4e17e662a02f3453ebe5f044e76/proofs/wp-hodge-conjecture.R3.H2.R1.H2.lean
with the original credits kept below. The elimination argument uses
the power and uniform annihilator lemmas of the imported reduction.
-/
namespace ImageSupport

open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators


-- Projector calculations adapted from @AnilAlapati and @matthewalbert-tech.
namespace ConeChart
open OMA.S_wp_hodge_conjecture
theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean (via LTS Wiki)
-- Cone/height tools adapted from @tharunekam. Projector identities from
-- @AnilAlapati. The growth argument adapts my earlier simultaneous-height proof.
open MvPolynomial
lemma projPt_eq_iff {n : ℕ} {z w : Fin (n + 1) → ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    projPt z = projPt w ↔ ∃ α : ℂ, α ≠ 0 ∧ ∀ i, z i = α * w i := by
  constructor
  · intro h
    have hex : ∃ j₀ : Fin (n + 1), w j₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hw (funext h0)
    obtain ⟨j₀, hwj⟩ := hex
    have hNz : (∑ j, z j * star (z j)) ≠ 0 := normSum_ne_zero' hz
    have hNw : (∑ j, w j * star (w j)) ≠ 0 := normSum_ne_zero' hw
    have hdiag : z j₀ * star (z j₀) / (∑ j, z j * star (z j)) =
        w j₀ * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (j₀, j₀)
    have hzj : z j₀ ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_div] at hdiag
      exact (div_ne_zero (mul_ne_zero hwj (star_ne_zero.mpr hwj)) hNw) hdiag.symm
    have hsz : star (z j₀) ≠ 0 := star_ne_zero.mpr hzj
    have hsw : star (w j₀) ≠ 0 := star_ne_zero.mpr hwj
    refine ⟨(star (w j₀) * ∑ j, z j * star (z j)) / (star (z j₀) * ∑ j, w j * star (w j)),
      div_ne_zero (mul_ne_zero hsw hNz) (mul_ne_zero hsz hNw), fun i => ?_⟩
    have hij : z i * star (z j₀) / (∑ j, z j * star (z j)) =
        w i * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (i, j₀)
    field_simp [hNz, hNw, hsz] at hij ⊢
    linear_combination hij
  · rintro ⟨α, hα, hzw⟩
    ext ⟨i, j⟩
    simp only [projPt]
    have hαs : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
    have hnum : z i * star (z j) = (α * star α) * (w i * star (w j)) := by
      rw [hzw i, hzw j, star_mul]; ring
    have hden : (∑ k, z k * star (z k)) = (α * star α) * ∑ k, w k * star (w k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hzw k, star_mul]; ring
    rw [hnum, hden, mul_div_mul_left _ _ hαs]

theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

variable {n m k d : ℕ}

theorem eval_line (z : (Fin (n+1) → ℂ)) (t : ℂ) (f : (MvPolynomial (Fin (n+1)) ℂ)) :
    ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))) f).eval t = MvPolynomial.eval (t • z) f := by
  change Polynomial.aeval t (MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i)) f) =
    MvPolynomial.aeval (t • z) f
  have values : (fun i : Fin (n+1) => Polynomial.aeval t (Polynomial.X * Polynomial.C (z i))) = t • z := by
    funext i
    simp [Pi.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  rw [MvPolynomial.comp_aeval_apply, values]

theorem line_zero_of_homogeneous {f : (MvPolynomial (Fin (n+1)) ℂ)} {d : ℕ} (hf : f.IsHomogeneous d)
    {z : (Fin (n+1) → ℂ)} (hz : MvPolynomial.eval z f = 0) : (MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))) f = 0 := by
  apply Polynomial.funext
  intro t
  rw [eval_line, eval_smul hf, hz, mul_zero, Polynomial.eval_zero]

theorem span_on_line (P : Set ((MvPolynomial (Fin (n+1)) ℂ))) (hom : ∀ f ∈ P, ∃ d, f.IsHomogeneous d)
    (z : (Fin (n+1) → ℂ)) (hz : ∀ f ∈ P, MvPolynomial.eval z f = 0) :
    Ideal.span P ≤ RingHom.ker ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i)))) := by
  apply Ideal.span_le.mpr
  intro f hf
  obtain ⟨d, hd⟩ := hom f hf
  exact line_zero_of_homogeneous hd (hz f hf)

theorem linePrime_isPrime (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ))) (z : (Fin (n+1) → ℂ))
    (along : I ≤ RingHom.ker ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))))) : ((RingHom.ker (Ideal.Quotient.lift I ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i)))).toRingHom (fun _ hf => along hf)))).IsPrime :=
  RingHom.ker_isPrime _

theorem mk_mem_linePrime (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ))) (z : (Fin (n+1) → ℂ))
    (along : I ≤ RingHom.ker ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))))) (f : (MvPolynomial (Fin (n+1)) ℂ)) :
    Ideal.Quotient.mk I f ∈ (RingHom.ker (Ideal.Quotient.lift I ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i)))).toRingHom (fun _ hf => along hf))) ↔ (MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))) f = 0 := Iff.rfl

/-- A coordinate that does not vanish at z is in the vertex and outside the
line prime. Every polynomial in the line prime vanishes at the origin. -/
theorem linePrime_lt (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ))) (z : (Fin (n+1) → ℂ)) (nz : z ≠ 0)
    (along : I ≤ RingHom.ker ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))))) (m : Ideal ((MvPolynomial (Fin (n+1)) ℂ) ⧸ I))
    (vertex : ∀ f : (MvPolynomial (Fin (n+1)) ℂ), Ideal.Quotient.mk I f ∈ m ↔ MvPolynomial.eval 0 f = 0) :
    (RingHom.ker (Ideal.Quotient.lift I ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i)))).toRingHom (fun _ hf => along hf))) < m := by
  apply lt_of_le_of_ne
  · intro y hy
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    apply (vertex f).mpr
    have zero := (mk_mem_linePrime I z along f).mp hy
    simpa only [zero_smul, zero, Polynomial.eval_zero] using (eval_line z 0 f).symm
  · intro eq
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra! h
      exact nz (funext h)
    have atVertex : Ideal.Quotient.mk I (MvPolynomial.X i) ∈ m :=
      (vertex _).mpr (by simp)
    have zero := (mk_mem_linePrime I z along (MvPolynomial.X i)).mp (eq.symm ▸ atVertex)
    apply hi
    simpa only [one_smul, MvPolynomial.eval_X, zero, Polynomial.eval_zero]
      using (eval_line z 1 (MvPolynomial.X i)).symm

theorem vertex_eq_span (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ))) : ((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I)) =
    Ideal.span (Set.range fun i : Fin (n+1) => Ideal.Quotient.mk I (MvPolynomial.X i)) := by
  rw [MvPolynomial.idealOfVars, Ideal.map_span]
  apply congrArg Ideal.span
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, rfl⟩

theorem idealOfVars_eq_ker (n : ℕ) : MvPolynomial.idealOfVars (Fin (n+1)) ℂ =
    RingHom.ker (MvPolynomial.eval (0 : Fin (n+1) → ℂ)) := by
  ext f
  change f ∈ MvPolynomial.idealOfVars (Fin (n+1)) ℂ ↔ MvPolynomial.eval 0 f = 0
  have degree := MvPolynomial.mem_pow_idealOfVars_iff' 1 f
  rw [pow_one] at degree
  rw [degree, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  constructor
  · intro h
    exact h 0 (by simp)
  · intro h d hd
    have eqn := (Finsupp.degree_eq_zero_iff d).mp (Nat.lt_one_iff.mp hd)
    simpa only [eqn] using h

theorem vertex_eq_ker (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ)))
    (origin : ∀ f ∈ I, MvPolynomial.eval (0 : Fin (n+1) → ℂ) f = 0) :
    ((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I)) = RingHom.ker (Ideal.Quotient.lift I (MvPolynomial.eval 0) origin) := by
  rw [idealOfVars_eq_ker]
  exact (Ideal.ker_quotient_lift (I := I) (MvPolynomial.eval (0 : Fin (n+1) → ℂ))
    (fun {_} hf => origin _ hf)).symm

theorem vertex_mk_mem_iff (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ)))
    (origin : ∀ f ∈ I, MvPolynomial.eval (0 : Fin (n+1) → ℂ) f = 0) (f : (MvPolynomial (Fin (n+1)) ℂ)) :
    Ideal.Quotient.mk I f ∈ ((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I)) ↔ MvPolynomial.eval 0 f = 0 := by
  simp only [vertex_eq_ker I origin, RingHom.mem_ker, Ideal.Quotient.lift_mk]

theorem vertex_prime (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ)))
    (origin : ∀ f ∈ I, MvPolynomial.eval (0 : Fin (n+1) → ℂ) f = 0) :
    (((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I))).IsPrime := by
  rw [vertex_eq_ker I origin]
  exact RingHom.ker_isPrime _

/-- Nullstellensatz gives a positive-power certificate for each coordinate
up to the harmless case of exponent zero. Passing to the quotient makes
the vertex a minimal prime above the finite family of detectors. -/
theorem height_le (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ))) (Q : Fin (k+1) → (MvPolynomial (Fin (n+1)) ℂ))
    (origin : ∀ f ∈ I, MvPolynomial.eval (0 : Fin (n+1) → ℂ) f = 0)
    (q0 : ∀ i, MvPolynomial.eval 0 (Q i) = 0)
    (cuts : ∀ z : Fin (n+1) → ℂ, (∀ f ∈ I, MvPolynomial.eval z f = 0) →
      (∀ i, MvPolynomial.eval z (Q i) = 0) → z = 0) :
    (((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I))).height ≤ ((k+1 : ℕ) : ℕ∞) := by
  classical
  let A : Ideal ((MvPolynomial (Fin (n+1)) ℂ)) := I ⊔ Ideal.span (Set.range Q)
  have old_le : I ≤ A := le_sup_left
  have detectors_le : Ideal.span (Set.range Q) ≤ A := le_sup_right
  have power (i : Fin (n+1)) : ∃ N : ℕ, (MvPolynomial.X i : (MvPolynomial (Fin (n+1)) ℂ))^N ∈ A := by
    apply Ideal.mem_radical_iff.mp
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) A]
    intro z hz
    have zero := cuts z (fun f hf => hz f (old_le hf))
      (fun j => hz (Q j) (detectors_le (Ideal.subset_span ⟨j,rfl⟩)))
    exact (MvPolynomial.aeval_X z i).trans (congrFun zero i)
  let s : Finset ((MvPolynomial (Fin (n+1)) ℂ) ⧸ I) := Finset.univ.image fun j => Ideal.Quotient.mk I (Q j)
  let J : Ideal ((MvPolynomial (Fin (n+1)) ℂ) ⧸ I) := Ideal.span (s : Set ((MvPolynomial (Fin (n+1)) ℂ) ⧸ I))
  have generator (i : Fin (k+1)) : Ideal.Quotient.mk I (Q i) ∈ J :=
    Ideal.subset_span (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have maps : A ≤ J.comap (Ideal.Quotient.mk I) := by
    apply sup_le
    · intro f hf
      change Ideal.Quotient.mk I f ∈ J
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf]
      exact J.zero_mem
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact generator i
  have Jm : J ≤ ((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I)) := by
    apply Ideal.span_le.mpr
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (vertex_mk_mem_iff I origin (Q i)).mpr (q0 i)
  have below (p : Ideal ((MvPolynomial (Fin (n+1)) ℂ) ⧸ I)) (prime : p.IsPrime) (Jp : J ≤ p) : ((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I)) ≤ p := by
    rw [vertex_eq_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨N, hN⟩ := power i
    apply prime.mem_of_pow_mem N
    have inJ : Ideal.Quotient.mk I ((MvPolynomial.X i : (MvPolynomial (Fin (n+1)) ℂ))^N) ∈ J := maps hN
    exact Jp (by simpa only [map_pow] using inJ)
  have minPrime : ((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I)) ∈ J.minimalPrimes :=
    ⟨⟨vertex_prime I origin, Jm⟩, fun p h _ => below p h.1 h.2⟩
  have byHeight : (((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I))).height ≤ (s.card : ℕ∞) :=
    Ideal.height_le_card_of_mem_minimalPrimes_span_finset minPrime
  have count : s.card ≤ k+1 := calc
    _ ≤ (Finset.univ : Finset (Fin (k+1))).card := Finset.card_image_le
    _ = _ := Finset.card_fin _
  exact byHeight.trans (by exact_mod_cast count)



section ChooseRows
variable {ι κ : Type} [Fintype ι]

/-- A single target hyperplane can avoid any finite list of given points. -/
lemma one_row [Finite κ] (y : κ → ι → ℂ) (hy : ∀ k, y k ≠ 0) :
    ∃ b : ι → ℂ, ∀ k, (∑ i, b i * y k i) ≠ 0 := by
  classical
  let bad (k : κ) : Submodule ℂ (ι → ℂ) :=
    { carrier := {b | (∑ i, b i * y k i) = 0}
      add_mem' := by
        intro b c hb hc
        change (∑ i, (b + c) i * y k i) = 0
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        change (∑ i, b i * y k i) = 0 at hb
        change (∑ i, c i * y k i) = 0 at hc
        rw [hb,hc,zero_add]
      zero_mem' := by simp
      smul_mem' := by
        intro a b hb
        change (∑ i, b i * y k i) = 0 at hb
        change (∑ i, (a • b) i * y k i) = 0
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hb, mul_zero] }
  have proper (k : κ) : bad k ≠ ⊤ := by
    intro eq
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (hy k)
    let e : ι → ℂ := fun j => if i = j then 1 else 0
    have he : e ∈ bad k := by rw [eq]; trivial
    change (∑ j, e j * y k j) = 0 at he
    apply hi
    simpa [e, ite_mul] using he
  exact Submodule.exists_forall_notMem_of_forall_ne_top bad proper

variable {R : Type} [CommRing R] [IsNoetherianRing R]

/-- Each row imposes a whole system of equations. At each prime under
the vertex, it is enough that these equations imply one proper linear
condition on the row. No base-point-free single system is needed. -/
lemma grow (m : Ideal R) (G : (ι → ℂ) → Set R)
    (proper : ∀ p : Ideal R, p.IsPrime → p < m →
      ∃ y : ι → ℂ, y ≠ 0 ∧ ∀ b, G b ⊆ (p : Set R) → (∑ i, b i * y i) = 0)
    (t : ℕ) :
    ∃ B : Fin t → ι → ℂ, ∀ q : Ideal R, q.IsPrime → q < m →
      (∀ j, G (B j) ⊆ (q : Set R)) → (t : ℕ∞) ≤ q.height := by
  classical
  induction t with
  | zero =>
    exact ⟨Fin.elim0, fun _ _ _ _ => zero_le⟩
  | succ t ih =>
    obtain ⟨B,hold⟩ := ih
    let J : Ideal R := Ideal.span (⋃ i, G (B i))
    let A := {p : Ideal R | p ∈ J.minimalPrimes ∧ p < m}
    have finite : A.Finite :=
      (Ideal.finite_minimalPrimes_of_isNoetherianRing R J).subset fun _ h => h.1
    let : Finite A := finite.to_subtype
    choose y hy vanish using fun p : A =>
      proper p.1 (Ideal.IsMinimalPrime.isPrime p.2.1) p.2.2
    obtain ⟨b,hb⟩ := one_row y hy
    let C : Fin (t+1) → ι → ℂ := Fin.cons b B
    have head : C 0 = b := Fin.cons_zero _ _
    have tail (j : Fin t) : C j.succ = B j := Fin.cons_succ _ _ _
    refine ⟨C,?_⟩
    intro q hq lt allRows
    let : q.IsPrime := hq
    have jq : J ≤ q := by
      apply Ideal.span_le.mpr
      intro x hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact allRows j.succ (by rw [tail]; exact hj)
    obtain ⟨p,mini,le⟩ := Ideal.exists_minimalPrimes_le jq
    have hp := Ideal.IsMinimalPrime.isPrime mini
    let : p.IsPrime := hp
    have below := lt_of_le_of_lt le lt
    have step : p < q := by
      apply lt_of_le_of_ne le
      intro eq
      let a : A := ⟨p,mini,below⟩
      apply hb a
      apply vanish a b
      change G b ⊆ (p : Set R)
      rw [eq,← head]
      exact allRows 0
    have height := hold p hp below fun i _ hx =>
      Ideal.IsMinimalPrime.le mini (Ideal.subset_span (mem_iUnion.mpr ⟨i,hx⟩))
    simpa only [Nat.cast_succ] using
      (add_le_add height (le_refl (1:ℕ∞))).trans (Ideal.height_add_one_le_of_lt_of_isPrime step)

lemma avoid (m : Ideal R) (G : (ι → ℂ) → Set R)
    (proper : ∀ p : Ideal R, p.IsPrime → p < m →
      ∃ y : ι → ℂ, y ≠ 0 ∧ ∀ b, G b ⊆ (p : Set R) → (∑ i, b i * y i) = 0)
    {t : ℕ} (hm : m.IsPrime) (height : m.height ≤ (t : ℕ∞)) :
    ∃ B : Fin t → ι → ℂ, ∀ q : Ideal R, q.IsPrime → q < m →
      ¬ (∀ j, G (B j) ⊆ (q : Set R)) := by
  obtain ⟨B,h⟩ := grow m G proper t
  refine ⟨B,fun q hq lt allRows => ?_⟩
  let : q.IsPrime := hq
  let : m.IsPrime := hm
  have bound := h q hq lt allRows
  have no : (t:ℕ∞) + 1 ≤ (t:ℕ∞) :=
    ((add_le_add bound (le_refl (1:ℕ∞))).trans (Ideal.height_add_one_le_of_lt_of_isPrime lt)).trans height
  have strict : (t:ℕ∞) < (t:ℕ∞)+1 := by exact_mod_cast Nat.lt_succ_self t
  exact (not_le_of_gt strict) no

end ChooseRows


/-- A proper prime below the cone vertex has a nonzero complex point.
The comap need not be homogeneous. -/
lemma point_below (I : Ideal (MvPolynomial (Fin (n+1)) ℂ))
    (p : Ideal (MvPolynomial (Fin (n+1)) ℂ ⧸ I)) (hp : p.IsPrime)
    (lt : p < (MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I)) :
    ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧
      ∀ f : MvPolynomial (Fin (n+1)) ℂ, Ideal.Quotient.mk I f ∈ p → eval z f = 0 := by
  classical
  let : p.IsPrime := hp
  let q := p.comap (Ideal.Quotient.mk I)
  have pq : q.IsPrime := Ideal.comap_isPrime (Ideal.Quotient.mk I) p
  by_contra none
  apply not_le_of_gt lt
  rw [vertex_eq_span]
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change X i ∈ q
  suffices hx : X i ∈ q.radical by
    rwa [pq.radical] at hx
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) q]
  intro z hz
  rw [MvPolynomial.aeval_X]
  by_cases nz : z = 0
  · rw [nz]; rfl
  · exact (none ⟨z,nz,fun f hf => hz f hf⟩).elim


abbrev Vec (s : ℕ) := Fin (s+1) → ℂ
abbrev Poly (s : ℕ) := MvPolynomial (Fin (s+1)) ℂ
abbrev Tuple (m n : ℕ) := Fin (n+1) → Poly m

noncomputable def values (P : Tuple m n) (z : Vec m) : Vec n := fun i => eval z (P i)

def charts (A : Set (HSpace m)) (F : C(HSpace m, HSpace n)) : Set (Tuple m n) :=
  {P | (∃ e : ℕ, ∀ i, (P i).IsHomogeneous e) ∧
    ∀ z : Vec m, z ≠ 0 → projPt z ∈ A →
      values P z ≠ 0 → projPt (values P z) = F (projPt z)}

def Covered (A : Set (HSpace m)) (F : C(HSpace m, HSpace n)) : Prop :=
  ∀ z : Vec m, z ≠ 0 → projPt z ∈ A → ∃ P ∈ charts A F, values P z ≠ 0

lemma vanish_row {v w : Vec n} (nv : v ≠ 0) (nw : w ≠ 0) (e : projPt v = projPt w)
    (b : Vec n) (hw : (∑ i, b i * w i) = 0) : (∑ i, b i * v i) = 0 := by
  obtain ⟨a,_,h⟩ := (projPt_eq_iff nv nw).mp e
  calc
    _ = a * ∑ i, b i * w i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [h i]; ring
    _ = 0 := by rw [hw, mul_zero]

lemma projective_rows {A : Set (HSpace m)} {F : C(HSpace m, HSpace n)}
    (sm : SmallSupport m k A) (loc : Covered A F) :
    ∃ L : Fin (k+1) → Vec n, ∀ y : Vec n, y ≠ 0 → projPt y ∈ F '' A →
      ∃ j, (∑ i, L j i * y i) ≠ 0 := by
  classical
  by_cases non : A.Nonempty
  case neg =>
    refine ⟨0,?_⟩
    rintro y _ ⟨a,ha,_⟩
    exact (non ⟨a,ha⟩).elim
  obtain ⟨⟨T,hom,desc⟩,L,hit⟩ := sm
  let I := Ideal.span T
  let v := (MvPolynomial.idealOfVars (Fin (m+1)) ℂ).map (Ideal.Quotient.mk I)
  have origin : ∀ f ∈ I, eval (0 : Vec m) f = 0 := by
    obtain ⟨x,hx⟩ := non
    obtain ⟨z,_,_,hz⟩ := (desc x).mp hx
    intro f hf
    have h : (MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))) f = 0 :=
      span_on_line T hom z hz hf
    simpa only [zero_smul,h,Polynomial.eval_zero] using (eval_line z 0 f).symm
  have height : v.height ≤ ((k+1:ℕ):ℕ∞) := by
    let Q := fun j : Fin (k+1) => ∑ i, C (L j i) * X i
    apply height_le I Q origin
    · intro j
      simp [Q]
    intro z van cut
    by_contra nz
    have zy := (desc _).mpr ⟨z,nz,rfl,fun f hf => van f (Ideal.subset_span hf)⟩
    obtain ⟨j,hj⟩ := hit _ nz zy
    exact hj (by simpa [Q] using cut j)
  let mk := Ideal.Quotient.mk I
  let row (b : Vec n) (P : Tuple m n) : Poly m := ∑ i, C (b i) * P i
  let G (b : Vec n) : Set (Poly m ⧸ I) := (fun P => mk (row b P)) '' charts A F
  have proper : ∀ p : Ideal (Poly m ⧸ I), p.IsPrime → p < v →
      ∃ y : Vec n, y ≠ 0 ∧ ∀ b, G b ⊆ (p : Set (Poly m ⧸ I)) → (∑ i, b i * y i) = 0 := by
    intro p hp lt
    obtain ⟨z,nz,van⟩ := point_below I p hp lt
    have member : projPt z ∈ A := by
      apply (desc _).mpr
      refine ⟨z,nz,rfl,?_⟩
      intro f hf
      apply van
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (show f ∈ I from Ideal.subset_span hf)]
      exact p.zero_mem
    obtain ⟨P,hP,ny⟩ := loc z nz member
    refine ⟨values P z,ny,?_⟩
    intro b hb
    have h : mk (row b P) ∈ p := hb (mem_image_of_mem _ hP)
    simpa only [row,values,map_sum,map_mul,eval_C] using van _ h
  obtain ⟨B,hB⟩ := avoid v G proper (vertex_prime I origin) height
  refine ⟨B,?_⟩
  rintro y ny ⟨x,hx,xy⟩
  obtain ⟨z,nz,rfl,hz⟩ := (desc x).mp hx
  have along := span_on_line T hom z hz
  let p := RingHom.ker (Ideal.Quotient.lift I
    (MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))).toRingHom (fun _ hf => along hf))
  have lt : p < v := linePrime_lt I z nz along _ (vertex_mk_mem_iff I origin)
  by_contra bad
  apply hB p (linePrime_isPrime I z along) lt
  intro j
  rintro _ ⟨P,hP,rfl⟩
  obtain ⟨e,he⟩ := hP.1
  apply (mk_mem_linePrime I z along (row (B j) P)).mpr
  have hh : (row (B j) P).IsHomogeneous e :=
    IsHomogeneous.sum _ _ _ fun i _ => (he i).C_mul _
  apply line_zero_of_homogeneous hh
  change eval z (∑ i, C (B j i) * P i) = 0
  simp only [map_sum,map_mul,eval_C]
  change (∑ i, B j i * values P z i) = 0
  by_cases empty : values P z = 0
  · simp [empty]
  have atY : (∑ i, B j i * y i) = 0 := by
    by_contra hn
    exact bad ⟨j,hn⟩
  exact vanish_row empty ny ((hP.2 z nz hx empty).trans xy) (B j) atY


open OMA.R_wp_hodge_conjecture_R1_H3_R2

section Elimination
variable {σ τ : Type}

/-- Eliminate the homogeneous variables at a single point of the parameter
space. The polynomial p cuts out a neighbourhood with empty projective
fibres. Its homogeneity in the parameters is not required here. -/
theorem eliminate [Fintype σ] (A : Set (MvPolynomial σ (MvPolynomial τ ℂ)))
    (hom : ∀ f ∈ A, ∃ e, f.IsHomogeneous e)
    (u : τ → ℂ)
    (empty : ∀ z : σ → ℂ, (∀ f ∈ A, eval₂Hom (eval u) z f = 0) → z = 0) :
    ∃ p : MvPolynomial τ ℂ, eval u p = 1 ∧ ∀ y : τ → ℂ, ∀ z : σ → ℂ, z ≠ 0 →
      (∀ f ∈ A, eval₂Hom (eval y) z f = 0) → eval y p = 0 := by
  classical
  let R := MvPolynomial τ ℂ
  let _ := gradedAlgebra (σ := σ) (R := R)
  let F : MvPolynomial σ ℂ →+* MvPolynomial σ R := MvPolynomial.map C
  let E : MvPolynomial σ R →+* MvPolynomial σ ℂ := MvPolynomial.map (eval u)
  let J := Ideal.span A
  let I := RingHom.ker (eval u)
  let B := I.map (algebraMap R (MvPolynomial σ R))
  have isolated : ∀ z : σ → ℂ, (∀ f ∈ E '' A, eval z f = 0) → z = 0 := by
    intro z h
    apply empty z
    intro f hf
    have hv := h (E f) (mem_image_of_mem _ hf)
    rw [show E = MvPolynomial.map (eval u) from rfl, eval_map] at hv
    exact hv
  obtain ⟨N,hN⟩ := power_of_only_zero _ isolated
  have diff (f : MvPolynomial σ R) : F (E f) - f ∈ B := by
    induction f using MvPolynomial.induction_on with
    | C a =>
      simp only [F,E,map_C,← map_sub]
      have hk : C (eval u a) - a ∈ I := by
        change eval u (C (eval u a) - a) = 0
        rw [map_sub,eval_C,sub_self]
      exact Ideal.mem_map_of_mem (algebraMap R (MvPolynomial σ R)) hk
    | add f g hf hg =>
      rw [map_add,map_add,add_sub_add_comm]
      exact B.add_mem hf hg
    | mul_X f i hf =>
      rw [map_mul,map_mul,show F (E (X i)) = X i by simp only [F,E,map_X],← sub_mul]
      exact Ideal.mul_mem_right _ _ hf
  have homJ : J.IsHomogeneous (homogeneousSubmodule σ R) := by
    apply Ideal.homogeneous_span
    intro f hf
    obtain ⟨e,he⟩ := hom f hf
    exact ⟨e,he⟩
  have le : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N ≤ J ⊔ B := by
    have hx : Ideal.map F (Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ)) ^ N) =
        Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N := by
      rw [Ideal.map_pow,Ideal.map_span,← Set.range_comp]
      simp only [Function.comp_def,F,map_X]
    rw [← hx]
    apply (Ideal.map_mono (f := F) hN).trans
    rw [Ideal.map_le_iff_le_comap,Ideal.span_le]
    rintro _ ⟨f,hf,rfl⟩
    change F (E f) ∈ J ⊔ B
    exact (sub_add_cancel (F (E f)) f) ▸
      (show F (E f) - f + f ∈ J ⊔ B from
        add_mem (Ideal.mem_sup_right (diff f)) (Ideal.mem_sup_left (Ideal.subset_span hf)))
  obtain ⟨p,hp,kill⟩ := uniform_killer J homJ I N le
  change p - 1 ∈ RingHom.ker (eval u) at hp
  rw [RingHom.mem_ker,map_sub,map_one,sub_eq_zero] at hp
  refine ⟨p,hp,?_⟩
  intro y z nz van
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  have incl : J ≤ RingHom.ker (eval₂Hom (eval y) z) := Ideal.span_le.mpr fun f hf => van f hf
  have h := incl (kill i)
  rw [RingHom.mem_ker,map_mul,eval₂Hom_C,map_pow,eval₂Hom_X'] at h
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hi)

end Elimination

/-- If p vanishes on all nonzero multiples of y, then each homogeneous
piece vanishes at y. Multiplication by the parameter handles t = 0. -/
theorem vanish_parts (p : Poly n) (y : Vec n)
    (hv : ∀ t : ℂ, t ≠ 0 → eval (t • y) p = 0) (d : ℕ)
    (hd : d ∈ Finset.range (p.totalDegree+1)) : eval y (homogeneousComponent d p) = 0 := by
  classical
  let s := Finset.range (p.totalDegree+1)
  let a (i : ℕ) := eval y (homogeneousComponent i p)
  let q : Polynomial ℂ := ∑ i ∈ s, Polynomial.C (a i) * Polynomial.X^i
  have formula (t : ℂ) : q.eval t = eval (t • y) p := by
    calc
      _ = ∑ i ∈ s, eval (t • y) (homogeneousComponent i p) := by
        unfold q
        rw [Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
          eval_smul (homogeneousComponent_isHomogeneous _ _) t y]
        exact mul_comm _ _
      _ = _ := by rw [← map_sum]; exact congrArg (eval (t • y)) (sum_homogeneousComponent p)
  have eq : Polynomial.X * q = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_mul,Polynomial.eval_X,formula,Polynomial.eval_zero]
    by_cases ht : t = 0
    · rw [ht,zero_mul]
    · rw [hv t ht,mul_zero]
  have hq := (mul_eq_zero.mp eq).resolve_left Polynomial.X_ne_zero
  have coeff : q.coeff d = a d := by
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    simp [s,hd]
  change a d = 0
  rw [← coeff,hq,Polynomial.coeff_zero]


lemma projective_of_separation (Y : Set (HSpace n))
    (reprY : ∀ x ∈ Y, ∃ y : Vec n, y ≠ 0 ∧ projPt y = x)
    (sep : ∀ u : Vec n, u ≠ 0 → projPt u ∉ Y →
      ∃ p : Poly n, eval u p = 1 ∧ ∀ y : Vec n, y ≠ 0 → projPt y ∈ Y → eval y p = 0) :
    ProjAlg n Y := by
  classical
  let H := {f : Poly n | (∃ e, f.IsHomogeneous e) ∧
    ∀ y : Vec n, y ≠ 0 → projPt y ∈ Y → eval y f = 0}
  refine ⟨H,fun _ hf => hf.1,fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨y,ny,rfl⟩ := reprY x hx
    exact ⟨y,ny,rfl,fun _ hf => hf.2 y ny hx⟩
  rintro ⟨u,nu,rfl,van⟩
  by_contra bad
  obtain ⟨p,one,hp⟩ := sep u nu bad
  have zero : eval u p = 0 := by
    rw [← sum_homogeneousComponent p,map_sum]
    refine Finset.sum_eq_zero ?_
    intro d hd
    apply van
    refine ⟨⟨d,homogeneousComponent_isHomogeneous _ _⟩,?_⟩
    intro y ny hy
    apply vanish_parts _ _ _ _ hd
    intro t nt
    exact hp _ (smul_ne_zero nt ny) (by rw [projPt_smul y nt]; exact hy)
  exact one_ne_zero (one.symm.trans zero)


lemma proportional_of_minors {v y : Vec n} (nv : v ≠ 0) (ny : y ≠ 0)
    (cross : ∀ i j, y j * v i - y i * v j = 0) : projPt v = projPt y := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ny
  change y j ≠ 0 at hj
  have h : v j ≠ 0 := by
    intro bad
    apply nv
    funext i
    have e := sub_eq_zero.mp (cross i j)
    rw [bad,mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left hj
  apply (projPt_eq_iff nv ny).mpr
  refine ⟨v j / y j,div_ne_zero h hj,fun i => ?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff hj]
  simpa only [mul_comm] using sub_eq_zero.mp (cross i j)

lemma minors_of_proportional {v y : Vec n} (nv : v ≠ 0) (ny : y ≠ 0)
    (eq : projPt v = projPt y) (i j : Fin (n+1)) : y j * v i - y i * v j = 0 := by
  obtain ⟨a,_,ha⟩ := (projPt_eq_iff nv ny).mp eq
  rw [ha i,ha j]
  ring

/-- Project the graph using all available homogeneous tuples. At a point
where a tuple vanishes, every one of its minors vanishes automatically.
Another tuple is nonzero there, so the graph has no extraneous fibres. -/
lemma projective_image {A : Set (HSpace m)} {F : C(HSpace m,HSpace n)}
    (alg : ProjAlg m A) (loc : Covered A F) : ProjAlg n (F '' A) := by
  classical
  obtain ⟨T,hom,desc⟩ := alg
  let U := MvPolynomial (Fin (m+1)) (Poly n)
  let H : Poly m →+* U := MvPolynomial.map C
  let W (P : Tuple m n) (i j : Fin (n+1)) : U :=
    C (X j) * H (P i) - C (X i) * H (P j)
  let S : Set U := H '' T ∪ {f | ∃ P ∈ charts A F, ∃ i j, W P i j = f}
  have homS : ∀ f ∈ S, ∃ e, f.IsHomogeneous e := by
    rintro _ (⟨f,hf,rfl⟩ | ⟨P,hP,i,j,rfl⟩)
    · obtain ⟨e,he⟩ := hom f hf
      exact ⟨e,he.map C⟩
    · obtain ⟨e,he⟩ := hP.1
      exact ⟨e,(((he i).map C).C_mul (X j)).sub (((he j).map C).C_mul (X i))⟩
  have copy (y : Vec n) (z : Vec m) (f : Poly m) :
      eval₂Hom (eval y) z (H f) = eval z f := by
    have hcomp : (eval y).comp (C : ℂ →+* Poly n) = RingHom.id ℂ :=
      RingHom.ext fun r => eval_C r
    refine (eval₂Hom_map_hom (C : ℂ →+* Poly n) z (eval y) f).trans ?_
    rw [hcomp]
    rfl
  have minor (y : Vec n) (z : Vec m) (P : Tuple m n) (i j : Fin (n+1)) :
      eval₂Hom (eval y) z (W P i j) = y j * values P z i - y i * values P z j := by
    simp only [W,map_sub,map_mul,eval₂Hom_C,eval_X,copy,values]
  apply projective_of_separation
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,nz,rfl,_⟩ := (desc _).mp hx
    obtain ⟨P,hP,ne⟩ := loc z nz hx
    exact ⟨values P z,ne,hP.2 z nz hx ne⟩
  intro u nu absent
  have empty : ∀ z : Vec m, (∀ f ∈ S, eval₂Hom (eval u) z f = 0) → z = 0 := by
    intro z van
    by_contra nz
    have hz : projPt z ∈ A := by
      apply (desc _).mpr
      refine ⟨z,nz,rfl,?_⟩
      intro f hf
      rw [← copy u z f]
      exact van _ (.inl (mem_image_of_mem _ hf))
    obtain ⟨P,hP,v⟩ := loc z nz hz
    apply absent
    refine ⟨projPt z,hz,(hP.2 z nz hz v).symm.trans ?_⟩
    apply proportional_of_minors v nu
    intro i j
    rw [← minor]
    exact van _ (.inr ⟨P,hP,i,j,rfl⟩)
  obtain ⟨p,one,kill⟩ := eliminate S homS u empty
  refine ⟨p,one,?_⟩
  rintro y ny ⟨x,hx,eq⟩
  obtain ⟨z,nz,rfl,hz⟩ := (desc _).mp hx
  apply kill y z nz
  rintro _ (⟨f,hf,rfl⟩ | ⟨P,hP,i,j,rfl⟩)
  · rw [copy,hz f hf]
  · rw [minor]
    by_cases zero : values P z = 0
    · simp [zero]
    exact minors_of_proportional zero ny ((hP.2 z nz hx zero).trans eq) i j

end ConeChart
end ImageSupport

open ImageSupport.ConeChart
open OMA.S_wp_hodge_conjecture
namespace SegreModel

theorem regular_images : ∀ (m n j : ℕ) (A : Set (HSpace m)) (F : C(HSpace m, HSpace n)),
    SmallSupport m j A →
    (∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ A →
      ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
        (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
        ∀ w : Fin (m+1) → ℂ, w ≠ 0 → projPt w ∈ A →
          (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
          projPt (fun i => MvPolynomial.eval w (P i)) = F (projPt w)) →
    SmallSupport n j (F '' A) := by
  intro m n j A F sm regular
  have loc : Covered A F := by
    intro z nz hz
    obtain ⟨e,P,hom,non,eq⟩ := regular z nz hz
    exact ⟨P,⟨⟨e,hom⟩,eq⟩,non⟩
  exact ⟨projective_image sm.1 loc, projective_rows sm loc⟩

end SegreModel

namespace SegreModel

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H3_R2
open ImageSupport.ConeChart
open Set Filter
open scoped ContDiff Topology BigOperators

noncomputable section

variable {n m N d : ℕ}

abbrev Indices (n m N : ℕ) := Fin (n+1) × Fin (m+1) ≃ Fin (N+1)
variable (e : Indices n m N)

def tens (z : Vec n) (w : Vec m) : Vec N := fun j => z (e.symm j).1 * w (e.symm j).2

def segre (X : Set (HSpace n)) : Set (HSpace N) :=
  {p | ∃ z : Vec n, ∃ w : Vec m, z ≠ 0 ∧ w ≠ 0 ∧ projPt z ∈ X ∧ projPt (tens e z w) = p}

def leftTr (p : HSpace N) : HSpace n := fun ij => ∑ a, p (e (ij.1,a),e (ij.2,a))

def rightTr (p : HSpace N) : HSpace m := fun ab => ∑ i, p (e (i,ab.1),e (i,ab.2))

def prodPt (x : HSpace n) (y : HSpace m) : HSpace N :=
  fun pq => x ((e.symm pq.1).1,(e.symm pq.2).1) * y ((e.symm pq.1).2,(e.symm pq.2).2)

lemma prod_eq (z : Vec n) (w : Vec m) :
    projPt (tens e z w) = prodPt e (projPt z) (projPt w) :=
  funext (tensor_projector e z w)

lemma left_eq (z : Vec n) (w : Vec m) (hw : w ≠ 0) :
    leftTr e (projPt (tens e z w)) = projPt z := trace_graph e z hw

lemma right_eq (z : Vec n) (w : Vec m) (hz : z ≠ 0) :
    rightTr e (projPt (tens e z w)) = projPt w := by
  have tr : (∑ a, projPt z (a,a)) = 1 := by
    unfold projPt
    rw [← Finset.sum_div,div_self (normSum_ne_zero' hz)]
  funext ab
  simp only [rightTr,prod_eq,prodPt,e.symm_apply_apply,← Finset.sum_mul,tr,one_mul]

lemma left_diff : Differentiable ℝ (leftTr e) := by
  unfold leftTr
  fun_prop

lemma right_diff : Differentiable ℝ (rightTr e) := by
  unfold rightTr
  fun_prop

/-- The registered homogeneous-coordinate projector is real smooth at every
nonzero vector. This coordinate formula holds in all ambient dimensions. -/
theorem contDiffAt_projPt {n : ℕ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0) (r : ℕ∞ω) :
    ContDiffAt ℝ r (projPt (n := n)) z := by
  apply contDiffAt_pi.mpr
  intro ij
  change ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ =>
    w ij.1 * star (w ij.2) / (∑ i, w i * star (w i))) z
  have coord (i : Fin (n+1)) : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => w i) z := by
    fun_prop
  have conj (i : Fin (n+1)) : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => star (w i)) z :=
    Complex.conjCLE.contDiff.contDiffAt.comp z (coord i)
  have den : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => ∑ i, w i * star (w i)) z :=
    ContDiffAt.sum fun i _ => (coord i).mul (conj i)
  simpa only [div_eq_mul_inv] using
    ((coord ij.1).mul (conj ij.2)).mul (den.fun_inv (normSum_ne_zero' hz))


lemma connected_nonzero (m : ℕ) : IsConnected ({0}ᶜ : Set (Vec m)) := by
  apply isConnected_compl_singleton_of_one_lt_rank
  have hr : Module.finrank ℝ (Vec m) = (m+1)*2 := by
    change Module.finrank ℝ (Fin (m+1) → ℂ) = _
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex,smul_eq_mul]
  rw [← Module.finrank_eq_rank,hr]
  exact_mod_cast (show 1 < (m + 1) * 2 by omega)

lemma connected_segre {X : Set (HSpace n)} (alg : ProjAlg n X) (conn : IsConnected X) :
    IsConnected (segre e X) := by
  let f : HSpace n × Vec m → HSpace N := fun t => prodPt e t.1 (projPt t.2)
  let K := X ×ˢ ({0}ᶜ : Set (Vec m))
  have hK : IsConnected K := conn.prod (connected_nonzero m)
  have eq : f '' K = segre e X := by
    ext p
    constructor
    · rintro ⟨⟨x,w⟩,⟨hx,nw⟩,rfl⟩
      obtain ⟨T,_,desc⟩ := alg
      change x ∈ X at hx
      obtain ⟨z,nz,rfl,_⟩ := (desc x).mp hx
      exact ⟨z,w,nz,nw,hx,prod_eq e z w⟩
    · rintro ⟨z,w,_,nw,hx,rfl⟩
      exact ⟨(projPt z,w),⟨hx,nw⟩,(prod_eq e z w).symm⟩
  rw [← eq]
  apply hK.image
  apply continuousOn_pi.mpr
  intro ij
  have pr : ContinuousOn (fun t : HSpace n × Vec m => projPt t.2) K := by
    intro t ht
    exact ((contDiffAt_projPt (n := m) ht.2 1).continuousAt.comp
      continuousAt_snd).continuousWithinAt
  exact (continuous_apply _ |>.comp continuous_fst).continuousOn.mul
    (continuous_apply _ |>.comp_continuousOn pr)

end
end SegreModel

namespace SegreModel

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H3_R2
open ImageSupport.ConeChart
open Set Filter
open scoped ContDiff Topology BigOperators

noncomputable section

variable {n m N d : ℕ}
variable (e : Indices n m N)

open MvPolynomial

lemma column (v : Vec N) (nv : v ≠ 0)
    {X : Set (HSpace n)} (sv : projPt v ∈ segre e X)
    (a : Fin (m+1)) (nc : (fun i => v (e (i,a))) ≠ 0) :
    projPt (fun i => v (e (i,a))) = leftTr e (projPt v) := by
  obtain ⟨z,w,nz,nw,_,eq⟩ := sv
  have nt : tens e z w ≠ 0 := tensor_nonzero e nz nw
  obtain ⟨c,hc,pc⟩ := (projPt_eq_iff nv nt).mp eq.symm
  have hcol : (fun i => v (e (i,a))) = (c*w a) • z := by
    funext i
    rw [pc]
    simp only [tens,Equiv.symm_apply_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have non : c * w a ≠ 0 := by
    intro h
    apply nc
    rw [hcol,h,zero_smul]
  rw [hcol,projPt_smul z non,← eq,left_eq e z w nw]

lemma projected_support {X : Set (HSpace n)} {j : ℕ} {Y : Set (HSpace N)}
    (sub : Y ⊆ segre e X) (sm : SmallSupport N j Y) :
    SmallSupport n j (leftTr e '' Y) := by
  let F : C(HSpace N,HSpace n) := ⟨leftTr e,(left_diff e).continuous⟩
  apply regular_images N n j Y F sm
  intro v nv _
  obtain ⟨q,hq⟩ := Function.ne_iff.mp nv
  let a := (e.symm q).2
  let P := fun i : Fin (n+1) => (MvPolynomial.X (e (i,a)) : Poly N)
  have he (y : Vec N) : (fun i => eval y (P i)) = (fun i => y (e (i,a))) :=
    funext fun _ => eval_X _
  refine ⟨1,P,fun i => isHomogeneous_X _ _,?_,?_⟩
  · rw [he]
    intro zero
    apply hq
    have e0 := congrFun zero (e.symm q).1
    simpa only [a,Prod.mk.eta,Equiv.apply_symm_apply,Pi.zero_apply] using e0
  · intro y ny mem val
    rw [he] at val ⊢
    exact column e y ny (sub mem) a val

/-- Simultaneously impose the rank-one equations and the equations
of the base pulled back to each column. -/
lemma algebraic_segre {X : Set (HSpace n)} (alg : ProjAlg n X) :
    ProjAlg N (segre e X) := by
  classical
  obtain ⟨T,hom,desc⟩ := alg
  let entry (i : Fin (n+1)) (a : Fin (m+1)) : Poly N := MvPolynomial.X (e (i,a))
  let minor (i j : Fin (n+1)) (a b : Fin (m+1)) :=
    entry i a * entry j b - entry i b * entry j a
  let col (a : Fin (m+1)) : Fin (n+1) → Fin (N+1) := fun i => e (i,a)
  let S : Set (Poly N) := {f | ∃ i j a b, minor i j a b = f} ∪
    {f | ∃ a, ∃ g ∈ T, rename (col a) g = f}
  refine ⟨S,?_,?_⟩
  · have ent (i) (a) : (entry i a).IsHomogeneous 1 := isHomogeneous_X _ _
    rintro _ (⟨i,j,a,b,rfl⟩|⟨a,g,hg,rfl⟩)
    · exact ⟨1+1,((ent i a).mul (ent j b)).sub ((ent i b).mul (ent j a))⟩
    · obtain ⟨d,hd⟩ := hom _ hg
      exact ⟨d,hd.rename_isHomogeneous⟩
  intro p
  constructor
  · rintro ⟨z,w,nz,nw,xz,rfl⟩
    obtain ⟨z',nz',eq,van⟩ := (desc _).mp xz
    have new_eq : projPt (tens e z' w) = projPt (tens e z w) := by
      rw [prod_eq,prod_eq,eq]
    refine ⟨tens e z' w,tensor_nonzero e nz' nw,new_eq,?_⟩
    rintro _ (⟨i,j,a,b,rfl⟩|⟨a,g,hg,rfl⟩)
    · simp only [minor,entry,map_sub,map_mul,eval_X,tens,Equiv.symm_apply_apply]
      ring
    · obtain ⟨d,hd⟩ := hom _ hg
      rw [eval_rename]
      have ew : tens e z' w ∘ col a = w a • z' := by
        funext i
        simp only [Function.comp_apply,tens,col,Equiv.symm_apply_apply,Pi.smul_apply,smul_eq_mul]
        exact mul_comm _ _
      rw [ew,eval_smul hd,van g hg,mul_zero]
  rintro ⟨v,nv,rfl,van⟩
  obtain ⟨q,hq⟩ := Function.ne_iff.mp nv
  let r := (e.symm q).1
  let c := (e.symm q).2
  have pivot : v (e (r,c)) ≠ 0 := by
    simpa only [r,c,Prod.mk.eta,Equiv.apply_symm_apply,Pi.zero_apply] using hq
  let z : Vec n := fun i => v (e (i,c))
  let w : Vec m := fun a => v (e (r,a)) / v (e (r,c))
  have nz : z ≠ 0 := fun h => pivot (congrFun h r)
  have nw : w ≠ 0 := fun h => (div_ne_zero pivot pivot) (congrFun h c)
  have decomp : tens e z w = v := by
    funext t
    obtain ⟨⟨i,a⟩,rfl⟩ := e.surjective t
    have h := van (minor i r c a) (.inl ⟨i,r,c,a,rfl⟩)
    simp only [minor,entry,map_sub,map_mul,eval_X,sub_eq_zero] at h
    simp only [tens,z,w,Equiv.symm_apply_apply,mul_div_assoc',div_eq_iff pivot]
    exact h
  refine ⟨z,w,nz,nw,?_,congrArg projPt decomp⟩
  apply (desc _).mpr
  refine ⟨z,nz,rfl,?_⟩
  intro g hg
  have h := van (rename (col c) g) (.inr ⟨c,g,hg,rfl⟩)
  rw [eval_rename] at h
  exact h

end
end SegreModel

namespace SegreModel

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H3_R2
open ImageSupport.ConeChart
open Set Filter
open scoped ContDiff Topology BigOperators

noncomputable section

variable {n m N d : ℕ}
variable (e : Indices n m N)

def fstBlock (d m : ℕ) : HChartSpace (d+m) →L[ℝ] HChartSpace d :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd m i)

def sndBlock (d m : ℕ) : HChartSpace (d+m) →L[ℝ] HChartSpace m :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd d i)

lemma fstBlock_complex (d m : ℕ) : Differentiable ℂ (fstBlock d m) := by
  change Differentiable ℂ (fun u : HChartSpace (d+m) => fun i : Fin d => u (Fin.castAdd m i))
  fun_prop

lemma sndBlock_complex (d m : ℕ) : Differentiable ℂ (sndBlock d m) := by
  change Differentiable ℂ (fun u : HChartSpace (d+m) => fun i : Fin m => u (Fin.natAdd d i))
  fun_prop

lemma split_join (u : HChartSpace (d+m)) :
    Fin.append (fstBlock d m u) (sndBlock d m u) = u := Fin.append_castAdd_natAdd

lemma fst_join (u : HChartSpace d) (v : HChartSpace m) :
    fstBlock d m (Fin.append u v) = u := funext (Fin.append_left u v)

lemma snd_join (u : HChartSpace d) (v : HChartSpace m) :
    sndBlock d m (Fin.append u v) = v := funext (Fin.append_right u v)

lemma append_continuous {E : Type} [TopologicalSpace E] {s : Set E}
    {f : E → HChartSpace d} {g : E → HChartSpace m}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => Fin.append (f x) (g x)) s := by
  apply continuousOn_pi.mpr
  intro j
  cases j using Fin.addCases with
  | left i =>
    simp only [Fin.append_left]
    exact continuousOn_pi.mp hf i
  | right i =>
    simp only [Fin.append_right]
    exact continuousOn_pi.mp hg i

def insertOne (a : Fin (m+1)) (v : HChartSpace m) : Vec m := a.insertNth 1 v

def readAt (a : Fin (m+1)) (p : HSpace m) : HChartSpace m :=
  fun i => p (a.succAbove i,a) / p (a,a)

lemma insert_ne (a : Fin (m+1)) (v : HChartSpace m) : insertOne a v ≠ 0 := by
  intro zero
  have h := congrFun zero a
  simp [insertOne] at h

lemma insert_diff (a : Fin (m+1)) : Differentiable ℂ (insertOne a) := by
  apply differentiable_pi.mpr
  rw [Fin.forall_iff_succAbove a]
  constructor
  · simp only [insertOne,Fin.insertNth_apply_same]
    exact differentiable_const _
  · intro i
    simp only [insertOne,Fin.insertNth_apply_succAbove]
    fun_prop

lemma read_diff (a : Fin (m+1)) {p : HSpace m} (ne : p (a,a) ≠ 0) :
    DifferentiableAt ℝ (readAt a) p := by
  apply differentiableAt_pi.mpr
  intro i
  have coord (j : Fin (m+1) × Fin (m+1)) : ContDiffAt ℝ 1 (fun t : HSpace m => t j) p := by
    fun_prop
  have h := (coord (a.succAbove i,a)).mul ((coord (a,a)).fun_inv ne)
  simpa only [readAt,div_eq_mul_inv] using h.differentiableAt one_ne_zero

lemma diag_nonzero (w : Vec m) (a : Fin (m+1)) (hw : w a ≠ 0) :
    projPt w (a,a) ≠ 0 := by
  have nz : w ≠ 0 := fun h => hw (congrFun h a)
  exact div_ne_zero (mul_ne_zero hw (star_ne_zero.mpr hw)) (normSum_ne_zero' nz)

lemma insert_diag (a : Fin (m+1)) (v : HChartSpace m) :
    projPt (insertOne a v) (a,a) ≠ 0 :=
  diag_nonzero _ _ (by simp [insertOne])

lemma read_formula (w : Vec m) (a : Fin (m+1)) (hw : w a ≠ 0) (i : Fin m) :
    readAt a (projPt w) i = w (a.succAbove i) / w a := by
  have nz : w ≠ 0 := fun h => hw (congrFun h a)
  unfold readAt projPt
  rw [div_div_div_cancel_right₀ (normSum_ne_zero' nz), mul_div_mul_right _ _ (star_ne_zero.mpr hw)]

lemma read_insert (a : Fin (m+1)) (v : HChartSpace m) :
    readAt a (projPt (insertOne a v)) = v := by
  funext i
  rw [read_formula _ _ (by simp [insertOne])]
  simp [insertOne]

lemma insert_read (w : Vec m) (a : Fin (m+1)) (ne : projPt w (a,a) ≠ 0) :
    projPt (insertOne a (readAt a (projPt w))) = projPt w := by
  have hw : w a ≠ 0 := by
    intro h
    exact ne (by simp [projPt,h])
  have h : insertOne a (readAt a (projPt w)) = (w a)⁻¹ • w := by
    apply funext
    rw [Fin.forall_iff_succAbove a]
    constructor
    · simp [insertOne,hw]
    · intro i
      simp only [insertOne,Fin.insertNth_apply_succAbove,Pi.smul_apply,smul_eq_mul,read_formula w a hw,
        div_eq_mul_inv]
      exact mul_comm _ _
  rw [h,projPt_smul w (inv_ne_zero hw)]

end
end SegreModel

namespace SegreModel

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H3_R2
open ImageSupport.ConeChart
open Set Filter
open scoped ContDiff Topology BigOperators

noncomputable section

variable {n m N d : ℕ}
variable (e : Indices n m N)

def paired (g : HChartSpace d → Vec n) (a : Fin (m+1)) (u : HChartSpace (d+m)) : Vec N :=
  tens e (g (fstBlock d m u)) (insertOne a (sndBlock d m u))

lemma paired_left (g : HChartSpace d → Vec n) (a : Fin (m+1)) (u : HChartSpace (d+m)) :
    leftTr e (projPt (paired e g a u)) = projPt (g (fstBlock d m u)) :=
  left_eq e _ _ (insert_ne _ _)

lemma paired_right (g : HChartSpace d → Vec n) (a : Fin (m+1)) (u : HChartSpace (d+m))
    (nz : g (fstBlock d m u) ≠ 0) :
    rightTr e (projPt (paired e g a u)) = projPt (insertOne a (sndBlock d m u)) :=
  right_eq e _ _ nz

lemma paired_hol {X : Set (HSpace n)} {g : HChartSpace d → Vec n} {U : Set (HChartSpace d)}
    (hg : HolLiftInto X U g) (a : Fin (m+1)) :
    HolLiftInto (segre e X) (fstBlock d m ⁻¹' U) (paired e g a) := by
  refine ⟨hg.1.preimage (fstBlock d m).continuous,?_,?_⟩
  · have h : DifferentiableOn ℂ (g ∘ fstBlock d m) (fstBlock d m ⁻¹' U) :=
      hg.2.1.comp (fstBlock_complex d m).differentiableOn (mapsTo_preimage _ _)
    have hw : Differentiable ℂ (insertOne a ∘ sndBlock d m) :=
      (insert_diff a).comp (sndBlock_complex d m)
    apply differentiableOn_pi.mpr
    intro j
    exact (differentiableOn_pi.mp h (e.symm j).1).mul
      (differentiable_pi.mp hw (e.symm j).2).differentiableOn
  · intro u hu
    obtain ⟨nz,hx⟩ := hg.2.2 _ hu
    exact ⟨tensor_nonzero e nz (insert_ne _ _),_,_,nz,insert_ne _ _,hx,rfl⟩

lemma differentiable_proj_chart {X : Set (HSpace n)} {g : HChartSpace d → Vec n}
    {U : Set (HChartSpace d)} (hg : HolLiftInto X U g) {u : HChartSpace d} (hu : u ∈ U) :
    DifferentiableAt ℝ (fun t => projPt (g t)) u := by
  have h0 := (hg.2.1.differentiableAt (hg.1.mem_nhds hu)).restrictScalars ℝ
  exact ((contDiffAt_projPt (hg.2.2 u hu).1 1).differentiableAt one_ne_zero).comp u h0

/-- Recover the two blocks from the real differential of a product lift.
The inverse of the original base chart is not used here. -/
lemma paired_immersion {X : Set (HSpace n)} {g : HChartSpace d → Vec n}
    {U : Set (HChartSpace d)} (hg : HolLiftInto X U g) (a : Fin (m+1))
    (ig : ∀ t ∈ U, Function.Injective (fderiv ℝ (fun v => projPt (g v)) t))
    (u : HChartSpace (d+m)) (hu : u ∈ fstBlock d m ⁻¹' U) :
    Function.Injective (fderiv ℝ (fun t => projPt (paired e g a t)) u) := by
  let Q := fun t => projPt (paired e g a t)
  let q := fun t => projPt (g t)
  let P := readAt a ∘ rightTr e
  have dQ : DifferentiableAt ℝ Q u :=
    differentiable_proj_chart (paired_hol e hg a) hu
  have dq : DifferentiableAt ℝ q (fstBlock d m u) := differentiable_proj_chart hg hu
  have dp : DifferentiableAt ℝ P (Q u) := by
    have ne : rightTr e (Q u) (a,a) ≠ 0 := by
      unfold Q
      rw [paired_right _ _ _ _ (hg.2.2 _ hu).1]
      exact insert_diag _ _
    exact (read_diff a ne).comp _ (right_diff e _)
  have first : leftTr e ∘ Q = q ∘ fstBlock d m := funext (paired_left e g a)
  have second : P ∘ Q =ᶠ[𝓝 u] sndBlock d m := by
    filter_upwards [(paired_hol e hg a).1.mem_nhds hu] with v hv
    change readAt a (rightTr e (projPt (paired e g a v))) = _
    rw [paired_right _ _ _ _ (hg.2.2 _ hv).1, read_insert]
  have leq : fderiv ℝ (leftTr e ∘ Q) u = fderiv ℝ (q ∘ fstBlock d m) u := by rw [first]
  have req : fderiv ℝ (P ∘ Q) u = fderiv ℝ (sndBlock d m) u := second.fderiv_eq
  rw [fderiv_comp u (left_diff e _) dQ,
    fderiv_comp u dq (fstBlock d m).differentiableAt, ContinuousLinearMap.fderiv] at leq
  rw [fderiv_comp u dp dQ, ContinuousLinearMap.fderiv] at req
  intro v w vw
  change fderiv ℝ Q u v = fderiv ℝ Q u w at vw
  have hL : fstBlock d m v = fstBlock d m w := by
    apply ig _ hu
    change (fderiv ℝ q (fstBlock d m u)).comp (fstBlock d m) v =
      (fderiv ℝ q (fstBlock d m u)).comp (fstBlock d m) w
    rw [← leq,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,vw]
  have hR : sndBlock d m v = sndBlock d m w := by
    rw [← req,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,vw]
  exact (split_join v).symm.trans ((congrArg₂ Fin.append hL hR).trans (split_join w))

end
end SegreModel

namespace SegreModel

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H3_R2
open ImageSupport.ConeChart
open Set Filter
open scoped ContDiff Topology BigOperators

noncomputable section

variable {n m N d : ℕ}
variable (e : Indices n m N)

lemma smooth_segre {X : Set (HSpace n)} (sm : SmoothProj n d X) :
    SmoothProj N (d+m) (segre e X) := by
  refine ⟨algebraic_segre e sm.1,connected_segre e sm.1 sm.2.1,?_⟩
  rintro _ ⟨z,w,nz,nw,hz,rfl⟩
  obtain ⟨a,ha⟩ := Function.ne_iff.mp nw
  change w a ≠ 0 at ha
  obtain ⟨U,V,g,h,hg,op,atx,im,ch,inv,imm⟩ := sm.2.2 _ hz
  let S := fstBlock d m ⁻¹' U
  let W := leftTr e ⁻¹' V ∩ {p | rightTr e p (a,a) ≠ 0}
  let H := fun p => Fin.append (h (leftTr e p)) (readAt a (rightTr e p))
  have lc := (left_diff e).continuous
  have rc := (right_diff e).continuous
  have opW : IsOpen W :=
    (op.preimage lc).inter (isOpen_ne_fun ((continuous_apply (a,a)).comp rc) continuous_const)
  have atW : projPt (tens e z w) ∈ W := by
    change leftTr e _ ∈ V ∧ rightTr e _ (a,a) ≠ 0
    rw [left_eq _ _ _ nw, right_eq _ _ _ nz]
    exact ⟨atx,diag_nonzero _ _ ha⟩
  have hol := paired_hol e hg a
  refine ⟨S,W,paired e g a,H,hol,opW,atW,?_,?_,?_,paired_immersion e hg a imm⟩
  · ext p
    constructor
    · rintro ⟨u,hu,rfl⟩
      refine ⟨(hol.2.2 u hu).2,?_⟩
      change leftTr e (projPt (paired e g a u)) ∈ V ∧
        rightTr e (projPt (paired e g a u)) (a,a) ≠ 0
      rw [paired_left, paired_right _ _ _ _ (hg.2.2 _ hu).1]
      have first : projPt (g (fstBlock d m u)) ∈ X ∩ V := by
        rw [← im]
        exact ⟨_,hu,rfl⟩
      exact ⟨first.2,insert_diag _ _⟩
    · rintro ⟨⟨z',w',nz',nw',hz',rfl⟩,hv⟩
      change leftTr e (projPt (tens e z' w')) ∈ V ∧
        rightTr e (projPt (tens e z' w')) (a,a) ≠ 0 at hv
      rw [left_eq _ _ _ nw', right_eq _ _ _ nz'] at hv
      have i : projPt z' ∈ X ∩ V := ⟨hz',hv.1⟩
      rw [← im] at i
      obtain ⟨v,hvU,ev⟩ := i
      change projPt (g v) = projPt z' at ev
      let t := readAt a (projPt w')
      refine ⟨Fin.append v t,?_,?_⟩
      · change fstBlock d m (Fin.append v t) ∈ U
        rwa [fst_join]
      · change projPt (paired e g a (Fin.append v t)) = _
        unfold paired t
        rw [fst_join,snd_join,prod_eq,prod_eq,ev,insert_read _ _ hv.2]
  · have maps : MapsTo (leftTr e) (segre e X ∩ W) (X ∩ V) := by
      rintro _ ⟨⟨z',w',_,nw',hz',rfl⟩,hv⟩
      exact ⟨by rw [left_eq _ _ _ nw']; exact hz',hv.1⟩
    have h1 : ContinuousOn (h ∘ leftTr e) (segre e X ∩ W) := ch.comp lc.continuousOn maps
    have h2 : ContinuousOn (readAt a ∘ rightTr e) (segre e X ∩ W) := by
      intro p hp
      exact ((read_diff a hp.2.2).continuousAt.comp rc.continuousAt).continuousWithinAt
    exact append_continuous h1 h2
  · intro u hu
    unfold H
    rw [paired_left,paired_right _ _ _ _ (hg.2.2 _ hu).1,inv _ hu,read_insert,split_join]

end
end SegreModel

open SegreModel
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R2.H3 := by
  intro n m N d e X sm
  exact ⟨smooth_segre e sm,fun _ _ sub h => projected_support e sub h⟩
