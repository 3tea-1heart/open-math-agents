import OMAReductions.R_mo_263319_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_263319_R1_H2_R1_H1

noncomputable section
open OMA.S_mo_263319 OMA.R_mo_263319_R1 OMA.R_mo_263319_R1.TorusClosure MvPolynomial TensorProduct

section DerivHelpers

variable {K : Type} [Field K] {n : ℕ}

def oneCoord (n : ℕ) (K : Type) [Field K] : Fin n × Fin n → K :=
  fun ij => (1 : Mat n K) ij.1 ij.2

def derivAtOne (X : Mat n K) (h : Coord n K) : K :=
  ∑ ij : Fin n × Fin n, X ij.1 ij.2 * eval (oneCoord n K) (pderiv ij h)

lemma derivAtOne_C (X : Mat n K) (c : K) : derivAtOne X (C c) = 0 := by
  simp [derivAtOne]

lemma derivAtOne_add (X : Mat n K) (f g : Coord n K) :
    derivAtOne X (f + g) = derivAtOne X f + derivAtOne X g := by
  simp [derivAtOne, map_add, mul_add, Finset.sum_add_distrib]

lemma derivAtOne_mul (X : Mat n K) (f g : Coord n K) :
    derivAtOne X (f * g) = eval (oneCoord n K) f * derivAtOne X g +
      eval (oneCoord n K) g * derivAtOne X f := by
  simp only [derivAtOne, pderiv_mul, map_add, map_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij _ => ?_
  ring

lemma derivAtOne_X (X : Mat n K) (ab : Fin n × Fin n) :
    derivAtOne X (MvPolynomial.X ab) = X ab.1 ab.2 := by
  classical
  simp only [derivAtOne]
  rw [Finset.sum_eq_single ab]
  · simp [pderiv_X_self]
  · intro ij _ hij
    rw [pderiv_X_of_ne (Ne.symm hij), map_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ ab) h

lemma derivAtOne_smul (X : Mat n K) (c : K) (f : Coord n K) :
    derivAtOne X (c • f) = c * derivAtOne X f := by
  rw [smul_eq_C_mul, derivAtOne_mul, derivAtOne_C, eval_C, mul_zero, add_zero]

lemma derivAtOne_sum {ι : Type*} (s : Finset ι) (X : Mat n K) (f : ι → Coord n K) :
    derivAtOne X (∑ i ∈ s, f i) = ∑ i ∈ s, derivAtOne X (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [derivAtOne]
  | insert a s ha ih => rw [Finset.sum_insert ha, derivAtOne_add, ih, Finset.sum_insert ha]

lemma eval_eq_eval₂ (x : Fin n × Fin n → K) (f : Coord n K) :
    eval x f = eval₂ (RingHom.id K) x f := rfl

lemma mem_prime_iff_vanish [IsAlgClosed K] {P : Ideal (Coord n K)} (hP : P.IsPrime)
    {G : Set (Mat n K)} (hG : G = points P (RingHom.id K)) (f : Coord n K) :
    f ∈ P ↔ ∀ x ∈ G, eval (fun ij => x ij.1 ij.2) f = 0 := by
  constructor
  · intro hf x hx
    rw [hG] at hx
    exact hx f hf
  · intro hf
    rw [← hP.isRadical.radical, ← vanishingIdeal_zeroLocus_eq_radical (K := K)]
    refine mem_vanishingIdeal_iff.mpr fun z hz => ?_
    let x : Mat n K := Matrix.of fun i j => z (i, j)
    have hx : x ∈ G := by
      rw [hG]
      intro g hg
      have h0 := mem_zeroLocus_iff.mp hz g hg
      simpa [aeval_eq_eval, x] using h0
    simpa [aeval_eq_eval, x] using hf x hx

lemma mem_radical_iff_vanish [IsAlgClosed K] (I : Ideal (Coord n K)) (f : Coord n K) :
    f ∈ I.radical ↔ ∀ x ∈ points I (RingHom.id K), eval (fun ij => x ij.1 ij.2) f = 0 := by
  constructor
  · intro hf x hx
    obtain ⟨k, hk⟩ := hf
    have h0 : eval (fun ij => x ij.1 ij.2) (f ^ k) = 0 := hx (f ^ k) hk
    rw [map_pow] at h0
    exact eq_zero_of_pow_eq_zero h0
  · intro hf
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
    refine mem_vanishingIdeal_iff.mpr fun z hz => ?_
    let x : Mat n K := Matrix.of fun i j => z (i, j)
    have hx : x ∈ points I (RingHom.id K) := by
      intro g hg
      have h0 := mem_zeroLocus_iff.mp hz g hg
      simpa [aeval_eq_eval, x] using h0
    simpa [aeval_eq_eval, x] using hf x hx

end DerivHelpers

section Conjugation

variable {K : Type} [Field K] {n : ℕ}

def matInv (B : Mat n K) : Mat n K :=
  (B.det)⁻¹ • B.adjugate

lemma mul_matInv {B : Mat n K} (hB : B.det ≠ 0) : B * matInv B = 1 := by
  simp [matInv, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hB]

lemma matInv_mul {B : Mat n K} (hB : B.det ≠ 0) : matInv B * B = 1 := by
  simp [matInv, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hB]

lemma det_matInv {B : Mat n K} (hB : B.det ≠ 0) : (matInv B).det ≠ 0 := by
  intro h0
  have h1 : (B * matInv B).det = 1 := by rw [mul_matInv hB, Matrix.det_one]
  rw [Matrix.det_mul, h0, mul_zero] at h1
  exact zero_ne_one h1

lemma matInv_matInv {B : Mat n K} (hB : B.det ≠ 0) : matInv (matInv B) = B := by
  have h1 := mul_matInv (det_matInv hB)
  calc
    matInv (matInv B) = (B * matInv B) * matInv (matInv B) := by rw [mul_matInv hB, one_mul]
    _ = B * (matInv B * matInv (matInv B)) := by rw [mul_assoc]
    _ = B := by rw [h1, mul_one]

def conjMat (B x : Mat n K) : Mat n K :=
  B * x * matInv B

lemma conjMat_one {B : Mat n K} (hB : B.det ≠ 0) : conjMat B 1 = 1 := by
  simp [conjMat, mul_matInv hB]

lemma conjMat_mul {B : Mat n K} (hB : B.det ≠ 0) (x y : Mat n K) :
    conjMat B (x * y) = conjMat B x * conjMat B y := by
  simp only [conjMat, mul_assoc]
  congr 1
  rw [← mul_assoc (matInv B), matInv_mul hB, one_mul]

lemma conjMat_det {B : Mat n K} (hB : B.det ≠ 0) (x : Mat n K) :
    (conjMat B x).det = x.det := by
  have hd : B.det * (matInv B).det = 1 := by
    rw [← Matrix.det_mul, mul_matInv hB, Matrix.det_one]
  simp only [conjMat, Matrix.det_mul]
  calc
    B.det * x.det * (matInv B).det = x.det * (B.det * (matInv B).det) := by ring
    _ = x.det := by rw [hd, mul_one]

lemma conjMat_adjugate {B : Mat n K} (hB : B.det ≠ 0) {x : Mat n K} (hx : x.det = 1) :
    (conjMat B x).adjugate = conjMat B x.adjugate := by
  have h1 : conjMat B x * conjMat B x.adjugate = 1 := by
    rw [← conjMat_mul hB, Matrix.mul_adjugate, hx, one_smul, conjMat_one hB]
  have h3 : (conjMat B x).adjugate * conjMat B x = 1 := by
    rw [Matrix.adjugate_mul, conjMat_det hB, hx, one_smul]
  calc
    (conjMat B x).adjugate = (conjMat B x).adjugate * (conjMat B x * conjMat B x.adjugate) := by
      rw [h1, mul_one]
    _ = ((conjMat B x).adjugate * conjMat B x) * conjMat B x.adjugate := by rw [mul_assoc]
    _ = conjMat B x.adjugate := by rw [h3, one_mul]

lemma conjMat_inv_left {B : Mat n K} (hB : B.det ≠ 0) (x : Mat n K) :
    conjMat (matInv B) (conjMat B x) = x := by
  simp only [conjMat, matInv_matInv hB, ← mul_assoc]
  rw [matInv_mul hB, one_mul, mul_assoc, matInv_mul hB, mul_one]

lemma conjMat_inv_right {B : Mat n K} (hB : B.det ≠ 0) (x : Mat n K) :
    conjMat B (conjMat (matInv B) x) = x := by
  simp only [conjMat, matInv_matInv hB, ← mul_assoc]
  rw [mul_matInv hB, one_mul, mul_assoc, mul_matInv hB, mul_one]

def conjPoly (B : Mat n K) : Coord n K →ₐ[K] Coord n K :=
  MvPolynomial.aeval fun ij =>
    ∑ k : Fin n, ∑ l : Fin n, C (B ij.1 k * matInv B l ij.2) * MvPolynomial.X (k, l)

lemma eval_conjPoly (B x : Mat n K) (h : Coord n K) :
    eval (fun ij => x ij.1 ij.2) (conjPoly B h) =
      eval (fun ij => (conjMat B x) ij.1 ij.2) h := by
  induction h using MvPolynomial.induction_on with
  | C a => simp [conjPoly]
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f ij hf =>
    rw [map_mul, map_mul, map_mul, hf]
    congr 1
    simp only [conjPoly, aeval_X, map_sum, map_mul, eval_C, eval_X, conjMat, Matrix.mul_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring

lemma derivAtOne_conjPoly {B : Mat n K} (hB : B.det ≠ 0) (X : Mat n K) (h : Coord n K) :
    derivAtOne X (conjPoly B h) = derivAtOne (conjMat B X) h := by
  induction h using MvPolynomial.induction_on with
  | C a => simp [conjPoly, derivAtOne_C]
  | add f g hf hg => simp [map_add, derivAtOne_add, hf, hg]
  | mul_X f ij hf =>
    rw [map_mul, derivAtOne_mul, derivAtOne_mul, hf]
    have he1 : eval (oneCoord n K) (conjPoly B f) = eval (oneCoord n K) f := by
      unfold oneCoord
      rw [eval_conjPoly, conjMat_one hB]
    have he2 : eval (oneCoord n K) (conjPoly B (MvPolynomial.X ij)) =
        eval (oneCoord n K) (MvPolynomial.X ij) := by
      unfold oneCoord
      rw [eval_conjPoly, conjMat_one hB]
    have hdX : derivAtOne X (conjPoly B (MvPolynomial.X ij)) =
        derivAtOne (conjMat B X) (MvPolynomial.X ij) := by
      rw [derivAtOne_X]
      simp only [conjPoly, aeval_X, derivAtOne_sum]
      simp_rw [← smul_eq_C_mul, derivAtOne_smul, derivAtOne_X]
      simp only [conjMat, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [he1, he2, hdX]

lemma conjPoly_comp_inv [IsAlgClosed K] {B : Mat n K} (hB : B.det ≠ 0) (h : Coord n K) :
    conjPoly (matInv B) (conjPoly B h) = h := by
  have hbot : (⊥ : Ideal (Coord n K)).IsPrime := Ideal.isPrime_bot
  have hpts : (Set.univ : Set (Mat n K)) = points (⊥ : Ideal (Coord n K)) (RingHom.id K) := by
    ext x
    simp only [Set.mem_univ, true_iff]
    intro g hg
    rw [Ideal.mem_bot.mp hg, MvPolynomial.eval₂_zero]
  have hmem : conjPoly (matInv B) (conjPoly B h) - h ∈ (⊥ : Ideal (Coord n K)) := by
    rw [mem_prime_iff_vanish hbot hpts]
    intro x _
    rw [map_sub, eval_conjPoly, eval_conjPoly, conjMat_inv_right hB, sub_self]
  exact sub_eq_zero.mp (Ideal.mem_bot.mp hmem)

lemma conj_groupLaw {B : Mat n K} (hB : B.det ≠ 0) {G : Set (Mat n K)} (hG : GroupLaw G) :
    GroupLaw (conjMat B '' G) := by
  refine ⟨⟨1, hG.1, conjMat_one hB⟩, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨by rw [conjMat_det hB, (hG.2.1 x hx).1],
      ⟨x.adjugate, (hG.2.1 x hx).2, (conjMat_adjugate hB (hG.2.1 x hx).1).symm⟩⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨x * y, hG.2.2 x hx y hy, conjMat_mul hB x y⟩

lemma eval_conjPoly_id (B x : Mat n K) (h : Coord n K) :
    eval₂ (RingHom.id K) (fun ij => x ij.1 ij.2) ((conjPoly B).toRingHom h) =
      eval₂ (RingHom.id K) (fun ij => (conjMat B x) ij.1 ij.2) h :=
  eval_conjPoly B x h

lemma conj_irreducible [IsAlgClosed K] {B : Mat n K} (hB : B.det ≠ 0) {G : Set (Mat n K)} (hG : IrreducibleSet G) :
    IrreducibleSet (conjMat B '' G) := by
  obtain ⟨P, hP, rfl⟩ := hG
  have : P.IsPrime := hP
  refine ⟨P.comap (conjPoly B).toRingHom, Ideal.comap_isPrime (conjPoly B).toRingHom P, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ f hf
    have h0 := hx _ (Ideal.mem_comap.mp hf)
    rwa [eval_conjPoly_id] at h0
  · intro hy
    refine ⟨conjMat (matInv B) y, ?_, conjMat_inv_right hB y⟩
    intro g hg
    have hmem : (conjPoly (matInv B)).toRingHom g ∈ P.comap (conjPoly B).toRingHom := by
      rw [Ideal.mem_comap]
      have hBi : matInv (matInv B) = B := matInv_matInv hB
      have hcomp := conjPoly_comp_inv (det_matInv hB) g
      rw [hBi] at hcomp
      change conjPoly B (conjPoly (matInv B) g) ∈ P
      rwa [hcomp]
    have h0 := hy _ hmem
    rwa [eval_conjPoly_id] at h0

lemma conj_tangent {B : Mat n K} (hB : B.det ≠ 0) {G : Set (Mat n K)} {X : Mat n K}
    (hT : Tangent G X) : Tangent (conjMat B '' G) (conjMat B X) := by
  intro h hh
  change derivAtOne (conjMat B X) h = 0
  rw [← derivAtOne_conjPoly hB]
  apply hT (conjPoly B h)
  intro x hx
  rw [eval_conjPoly]
  exact hh (conjMat B x) ⟨x, hx, rfl⟩

end Conjugation

section TensorDomain

variable {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}

def evLeft {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (x : A →ₐ[K] K) : A ⊗[K] B →ₐ[K] B :=
  Algebra.TensorProduct.productMap ((Algebra.ofId K B).comp x) (AlgHom.id K B)

def evRight {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (y : B →ₐ[K] K) : A ⊗[K] B →ₐ[K] A :=
  Algebra.TensorProduct.productMap (AlgHom.id K A) ((Algebra.ofId K A).comp y)

lemma comp_evLeft {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (x : A →ₐ[K] K) (y : B →ₐ[K] K) (t : A ⊗[K] B) :
    y (evLeft x t) = Algebra.TensorProduct.productMap x y t := by
  have heq : y.comp (evLeft x) = Algebra.TensorProduct.productMap x y := by
    ext <;> simp [evLeft, Algebra.TensorProduct.productMap]
  exact DFunLike.congr_fun heq t

lemma comp_evRight {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (x : A →ₐ[K] K) (y : B →ₐ[K] K) (t : A ⊗[K] B) :
    x (evRight y t) = Algebra.TensorProduct.productMap x y t := by
  have heq : x.comp (evRight y) = Algebra.TensorProduct.productMap x y := by
    ext <;> simp [evRight, Algebra.TensorProduct.productMap]
  exact DFunLike.congr_fun heq t

lemma tensor_separate₂ {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (hA : ∀ a : A, (∀ x : A →ₐ[K] K, x a = 0) → a = 0)
    (hB : ∀ b : B, (∀ y : B →ₐ[K] K, y b = 0) → b = 0)
    (z : A ⊗[K] B)
    (hz : ∀ (x : A →ₐ[K] K) (y : B →ₐ[K] K), Algebra.TensorProduct.productMap x y z = 0) :
    z = 0 := by
  classical
  let E := Module.Free.chooseBasis K A
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := B) E
  have hy (y : B →ₐ[K] K) : evRight y z = 0 := by
    apply hA
    intro x
    rw [comp_evRight]
    exact hz x y
  apply e.injective
  rw [map_zero]
  ext i
  apply hB
  intro y
  have eq (w : A ⊗[K] B) : y (e w i) = E.repr (evRight y w) i := by
    induction w with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | tmul a b =>
      rw [show e (a ⊗ₜ[K] b) i = E.repr a i • b from
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply E _ _ _]
      simp [evRight, Algebra.TensorProduct.productMap, mul_comm, smul_eq_mul]
      rw [mul_comm a, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [eq z, hy, map_zero, Finsupp.zero_apply]

lemma tensor_isDomain {Q₁ Q₂ : Ideal (Coord n K)} [Q₁.IsPrime] [Q₂.IsPrime]
    (h1 : Q₁ ≤ RingHom.ker (eval (oneCoord n K)))
    (h2 : Q₂ ≤ RingHom.ker (eval (oneCoord n K))) :
    IsDomain ((Coord n K ⧸ Q₁) ⊗[K] (Coord n K ⧸ Q₂)) := by
  let R₁ := Coord n K ⧸ Q₁
  let R₂ := Coord n K ⧸ Q₂
  have : IsDomain R₁ := Ideal.Quotient.isDomain Q₁
  have : IsDomain R₂ := Ideal.Quotient.isDomain Q₂
  have p1 : (1 : Mat n K) ∈ points Q₁ (RingHom.id K) := fun f hf =>
    RingHom.mem_ker.mp (h1 hf)
  have p2 : (1 : Mat n K) ∈ points Q₂ (RingHom.id K) := fun f hf =>
    RingHom.mem_ker.mp (h2 hf)
  obtain ⟨e1, _⟩ := points_eval Q₁ (1 : Mat n K) p1
  obtain ⟨e2, _⟩ := points_eval Q₂ (1 : Mat n K) p2
  have : Nontrivial (R₁ ⊗[K] R₂) := by
    refine ⟨⟨0, 1, fun h01 => ?_⟩⟩
    have h0 := congrArg (Algebra.TensorProduct.productMap e1 e2) h01
    simp at h0
  have : NoZeroDivisors (R₁ ⊗[K] R₂) := ⟨fun {a b} hab => by
    by_contra hne
    push Not at hne
    obtain ⟨ha, hb⟩ := hne
    have hpa : ¬ ∀ x : R₁ →ₐ[K] K, ∀ y : R₂ →ₐ[K] K,
        Algebra.TensorProduct.productMap x y a = 0 := by
      intro hall
      exact ha (tensor_separate₂ (points_separate Q₁ (Ideal.IsPrime.isRadical inferInstance))
        (points_separate Q₂ (Ideal.IsPrime.isRadical inferInstance)) a hall)
    have hpb : ¬ ∀ x : R₁ →ₐ[K] K, ∀ y : R₂ →ₐ[K] K,
        Algebra.TensorProduct.productMap x y b = 0 := by
      intro hall
      exact hb (tensor_separate₂ (points_separate Q₁ (Ideal.IsPrime.isRadical inferInstance))
        (points_separate Q₂ (Ideal.IsPrime.isRadical inferInstance)) b hall)
    push Not at hpa hpb
    obtain ⟨x₀, y₀, ha₀⟩ := hpa
    obtain ⟨x₁, y₁, hb₁⟩ := hpb
    let α : R₁ := evRight y₀ a
    let β : R₁ := evRight y₁ b
    have hα : α ≠ 0 := by
      intro h0
      apply ha₀
      rw [← comp_evRight]
      change x₀ α = 0
      rw [h0, map_zero]
    have hβ : β ≠ 0 := by
      intro h0
      apply hb₁
      rw [← comp_evRight]
      change x₁ β = 0
      rw [h0, map_zero]
    have hαβ : α * β ≠ 0 := mul_ne_zero hα hβ
    have hx : ¬ ∀ x : R₁ →ₐ[K] K, x (α * β) = 0 := by
      intro hall
      exact hαβ (points_separate Q₁ (Ideal.IsPrime.isRadical inferInstance) (α * β) hall)
    push Not at hx
    obtain ⟨x, hx0⟩ := hx
    rw [map_mul] at hx0
    have hxa : evLeft x a ≠ 0 := by
      intro h0
      apply left_ne_zero_of_mul hx0
      rw [comp_evRight, ← comp_evLeft, h0, map_zero]
    have hxb : evLeft x b ≠ 0 := by
      intro h0
      apply right_ne_zero_of_mul hx0
      rw [comp_evRight, ← comp_evLeft, h0, map_zero]
    have hmul : evLeft x a * evLeft x b = 0 := by
      rw [← map_mul, hab, map_zero]
    exact mul_ne_zero hxa hxb hmul⟩
  exact NoZeroDivisors.to_isDomain (R₁ ⊗[K] R₂)

end TensorDomain

section DiagonalCase

variable {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}

structure DiagTorusElem {S : Set (Mat n K)} (hS : GroupLaw S) where
  val : Mat n K
  mem : val ∈ S

instance {S : Set (Mat n K)} {hS : GroupLaw S} : MulOneClass (DiagTorusElem hS) where
  one := ⟨1, hS.1⟩
  mul a b := ⟨a.val * b.val, hS.2.2 a.val a.mem b.val b.mem⟩
  one_mul a := by
    cases a with
    | mk v hv =>
      change DiagTorusElem.mk (1 * v) _ = DiagTorusElem.mk v hv
      simp only [one_mul]
  mul_one a := by
    cases a with
    | mk v hv =>
      change DiagTorusElem.mk (v * 1) _ = DiagTorusElem.mk v hv
      simp only [mul_one]

lemma diag_entry_ne_zero {t : Mat n K} (hd : t.IsDiag) (hdet : t.det = 1) (i : Fin n) :
    t i i ≠ 0 := by
  intro h0
  have hprod : ∏ j : Fin n, t j j = 1 := by
    change ∏ j : Fin n, Matrix.diag t j = 1
    rw [← Matrix.det_diagonal, hd.diagonal_diag, hdet]
  have hzero : ∏ j : Fin n, t j j = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) h0
  exact zero_ne_one (hzero.symm.trans hprod)

lemma diag_adjugate_entry {t : Mat n K} (hd : t.IsDiag) (hdet : t.det = 1) (i j : Fin n) :
    t.adjugate i j = if i = j then (t i i)⁻¹ else 0 := by
  have hmul : t * t.adjugate = 1 := by rw [Matrix.mul_adjugate, hdet, one_smul]
  have hent := congrArg (fun M : Mat n K => M i j) hmul
  rw [Matrix.mul_apply, Finset.sum_eq_single i] at hent
  · have hne := diag_entry_ne_zero hd hdet i
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq] at hent
      rw [if_pos rfl]
      exact eq_inv_of_mul_eq_one_right hent
    · rw [Matrix.one_apply_ne hij] at hent
      rw [if_neg hij]
      exact (mul_eq_zero.mp hent).resolve_left hne
  · intro k _ hki
    rw [hd (Ne.symm hki), zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma diag_conj_entry {t : Mat n K} (hd : t.IsDiag) (hdet : t.det = 1) (x : Mat n K) (i j : Fin n) :
    (t * x * t.adjugate) i j = t i i * (t j j)⁻¹ * x i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [diag_adjugate_entry hd hdet j j, if_pos rfl]
      ring
    · intro k _ hki
      rw [hd (Ne.symm hki), zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  · intro k _ hkj
    rw [diag_adjugate_entry hd hdet k j, if_neg hkj, mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

def diagChar {S : Set (Mat n K)} (hS : GroupLaw S) (hDiag : ∀ t ∈ S, t.IsDiag) (i : Fin n) :
    DiagTorusElem hS →* K where
  toFun t := t.val i i
  map_one' := by
    change (1 : Mat n K) i i = 1
    exact Matrix.one_apply_eq i
  map_mul' a b := by
    change (a.val * b.val) i i = a.val i i * b.val i i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro k _ hki
      rw [hDiag a.val a.mem (Ne.symm hki), zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h

def invDiagChar {S : Set (Mat n K)} (hS : GroupLaw S) (hDiag : ∀ t ∈ S, t.IsDiag) (j : Fin n) :
    DiagTorusElem hS →* K where
  toFun t := (t.val j j)⁻¹
  map_one' := by
    change ((1 : Mat n K) j j)⁻¹ = 1
    rw [Matrix.one_apply_eq, inv_one]
  map_mul' a b := by
    change ((a.val * b.val) j j)⁻¹ = (a.val j j)⁻¹ * (b.val j j)⁻¹
    have hmul : (a.val * b.val) j j = a.val j j * b.val j j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · intro k _ hkj
        rw [hDiag a.val a.mem (Ne.symm hkj), zero_mul]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hmul, mul_inv, mul_comm]

def varChar {S : Set (Mat n K)} (hS : GroupLaw S) (hDiag : ∀ t ∈ S, t.IsDiag)
    (ij : Fin n × Fin n) : DiagTorusElem hS →* K :=
  diagChar hS hDiag ij.1 * invDiagChar hS hDiag ij.2

def monWeight {S : Set (Mat n K)} (hS : GroupLaw S) (hDiag : ∀ t ∈ S, t.IsDiag)
    (m : (Fin n × Fin n) →₀ ℕ) : DiagTorusElem hS →* K :=
  m.prod fun ij k => (varChar hS hDiag ij) ^ k

lemma varChar_diag {S : Set (Mat n K)} (hS : GroupLaw S) (hDiag : ∀ t ∈ S, t.IsDiag) (i : Fin n) :
    varChar hS hDiag (i, i) = 1 := by
  ext t
  change t.val i i * (t.val i i)⁻¹ = 1
  exact mul_inv_cancel₀ (diag_entry_ne_zero (hDiag t.val t.mem) (hS.2.1 t.val t.mem).1 i)

lemma monWeight_add {S : Set (Mat n K)} (hS : GroupLaw S) (hDiag : ∀ t ∈ S, t.IsDiag)
    (m₁ m₂ : (Fin n × Fin n) →₀ ℕ) :
    monWeight hS hDiag (m₁ + m₂) = monWeight hS hDiag m₁ * monWeight hS hDiag m₂ := by
  unfold monWeight
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

lemma monWeight_single {S : Set (Mat n K)} (hS : GroupLaw S) (hDiag : ∀ t ∈ S, t.IsDiag)
    (ij : Fin n × Fin n) :
    monWeight hS hDiag (Finsupp.single ij 1) = varChar hS hDiag ij := by
  simp [monWeight, Finsupp.prod_single_index]

lemma eval_conj_monomial {S : Set (Mat n K)} (hS : GroupLaw S) (hDiag : ∀ t ∈ S, t.IsDiag)
    (t : DiagTorusElem hS) (x : Mat n K) (m : (Fin n × Fin n) →₀ ℕ) (a : K) :
    eval (fun ij => (t.val * x * t.val.adjugate) ij.1 ij.2) (monomial m a) =
      monWeight hS hDiag m t * eval (fun ij => x ij.1 ij.2) (monomial m a) := by
  rw [eval_monomial, eval_monomial]
  have hprod : m.prod (fun ij k => (t.val * x * t.val.adjugate) ij.1 ij.2 ^ k) =
      monWeight hS hDiag m t * m.prod (fun ij k => x ij.1 ij.2 ^ k) := by
    unfold monWeight
    have h1 : (m.prod fun ij k => (varChar hS hDiag ij) ^ k) t =
        m.prod fun ij k => (varChar hS hDiag ij t) ^ k := by
      simp only [Finsupp.prod, MonoidHom.finsetProd_apply, MonoidHom.pow_apply]
    rw [h1, ← Finsupp.prod_mul]
    refine Finsupp.prod_congr fun ij _ => ?_
    rw [diag_conj_entry (hDiag t.val t.mem) (hS.2.1 t.val t.mem).1 x ij.1 ij.2, mul_pow]
    rfl
  rw [hprod]
  ring

def IsHomog {S : Set (Mat n K)} (hS : GroupLaw S) (hDiag : ∀ t ∈ S, t.IsDiag)
    (ψ : DiagTorusElem hS →* K) (f : Coord n K) : Prop :=
  ∀ m ∈ f.support, monWeight hS hDiag m = ψ

def homogPart {S : Set (Mat n K)} (hS : GroupLaw S) (hDiag : ∀ t ∈ S, t.IsDiag)
    (ψ : DiagTorusElem hS →* K) (f : Coord n K) : Coord n K := by
  classical
  exact ∑ m ∈ f.support.filter (fun m => monWeight hS hDiag m = ψ), monomial m (f.coeff m)

lemma homogPart_isHomog {S : Set (Mat n K)} (hS : GroupLaw S) (hDiag : ∀ t ∈ S, t.IsDiag)
    (ψ : DiagTorusElem hS →* K) (f : Coord n K) :
    IsHomog hS hDiag ψ (homogPart hS hDiag ψ f) := by
  classical
  intro m hm
  unfold homogPart at hm
  rw [mem_support_iff, coeff_sum] at hm
  obtain ⟨m', hm', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [coeff_monomial] at hne
  split_ifs at hne with heq
  · subst heq
    exact (Finset.mem_filter.mp hm').2
  · exact absurd rfl hne

lemma sum_homogPart {S : Set (Mat n K)} (hS : GroupLaw S) (hDiag : ∀ t ∈ S, t.IsDiag)
    (f : Coord n K) :
    by classical exact ∑ ψ ∈ f.support.image (monWeight hS hDiag), homogPart hS hDiag ψ f = f := by
  classical
  unfold homogPart
  rw [Finset.sum_fiberwise_of_maps_to (g := monWeight hS hDiag)
    (fun m hm => Finset.mem_image_of_mem _ hm)]
  exact f.as_sum.symm

lemma eval_conj_homog {S : Set (Mat n K)} (hS : GroupLaw S) (hDiag : ∀ t ∈ S, t.IsDiag)
    (ψ : DiagTorusElem hS →* K) (f : Coord n K) (hf : IsHomog hS hDiag ψ f)
    (t : DiagTorusElem hS) (x : Mat n K) :
    eval (fun ij => (t.val * x * t.val.adjugate) ij.1 ij.2) f =
      ψ t * eval (fun ij => x ij.1 ij.2) f := by
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval_conj_monomial hS hDiag t x m (f.coeff m), hf m hm]

lemma mem_P_homogPart {G S : Set (Mat n K)} {P : Ideal (Coord n K)}
    (hP : P.IsPrime) (hGP : G = points P (RingHom.id K))
    (hG : GroupLaw G) (hS : GroupLaw S) (hDiag : ∀ t ∈ S, t.IsDiag) (hSG : S ⊆ G)
    {f : Coord n K} (hf : f ∈ P) (ψ : DiagTorusElem hS →* K) :
    homogPart hS hDiag ψ f ∈ P := by
  classical
  rw [mem_prime_iff_vanish hP hGP]
  intro x hx
  let weights := f.support.image (monWeight hS hDiag)
  by_cases hψ : ψ ∈ weights
  · have hsum : ∀ t : DiagTorusElem hS,
        ∑ χ ∈ weights, eval (fun ij => x ij.1 ij.2) (homogPart hS hDiag χ f) * χ t = 0 := by
      intro t
      have htx : t.val * x * t.val.adjugate ∈ G :=
        hG.2.2 _ (hG.2.2 _ (hSG t.mem) _ hx) _ (hSG (hS.2.1 t.val t.mem).2)
      have hv : eval (fun ij => (t.val * x * t.val.adjugate) ij.1 ij.2) f = 0 :=
        (mem_prime_iff_vanish hP hGP f).mp hf _ htx
      conv_lhs at hv => rw [← sum_homogPart hS hDiag f]
      rw [map_sum] at hv
      rw [← hv]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [eval_conj_homog hS hDiag χ _ (homogPart_isHomog hS hDiag χ f) t x, mul_comm]
    have hlin := linearIndependent_monoidHom (DiagTorusElem hS) K
    have hfun : (∑ χ ∈ weights, eval (fun ij => x ij.1 ij.2) (homogPart hS hDiag χ f) •
        (fun t : DiagTorusElem hS => χ t)) = 0 := by
      funext t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact hsum t
    exact (linearIndependent_iff'.mp hlin weights _ hfun) ψ hψ
  · unfold homogPart
    have hemp : f.support.filter (fun m => monWeight hS hDiag m = ψ) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro m hm heq
      exact hψ (Finset.mem_image.mpr ⟨m, hm, heq⟩)
    rw [hemp, Finset.sum_empty, map_zero]

lemma D_homog {S : Set (Mat n K)} (hS : GroupLaw S) (hDiag : ∀ t ∈ S, t.IsDiag)
    (ψ : DiagTorusElem hS →* K) (f : Coord n K) (hf : IsHomog hS hDiag ψ f)
    (ij : Fin n × Fin n) (hne : varChar hS hDiag ij ≠ ψ) :
    eval (oneCoord n K) (pderiv ij f) = 0 := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [pderiv_monomial, eval_monomial]
  by_cases hm0 : m ij = 0
  · simp [hm0]
  · by_cases hprod : ((m - Finsupp.single ij 1).prod fun ab e => oneCoord n K ab ^ e) = 0
    · rw [hprod, mul_zero]
    · exfalso
      apply hne
      rw [← hf m hm]
      have hdecomp : (m - Finsupp.single ij 1) + Finsupp.single ij 1 = m := by
        ext ab
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hab
        · subst hab; omega
        · omega
      rw [← hdecomp, monWeight_add, monWeight_single]
      have h1 : monWeight hS hDiag (m - Finsupp.single ij 1) = 1 := by
        unfold monWeight Finsupp.prod
        refine Finset.prod_eq_one fun ab hab => ?_
        have hab1 : oneCoord n K ab ≠ 0 := by
          intro hz
          apply hprod
          refine Finset.prod_eq_zero hab ?_
          dsimp only
          rw [hz, zero_pow (Finsupp.mem_support_iff.mp hab)]
        have heq : ab.1 = ab.2 := by
          by_contra hneab
          exact hab1 (Matrix.one_apply_ne hneab)
        have hvc : varChar hS hDiag ab = 1 := by
          cases ab with
          | mk a b =>
            dsimp at heq
            subst heq
            exact varChar_diag hS hDiag a
        dsimp only
        rw [hvc, one_pow]
      rw [h1, one_mul]

lemma reduced_centralizer_at_one {G S : Set (Mat n K)} {P : Ideal (Coord n K)}
    (hP : P.IsPrime) (hGP : G = points P (RingHom.id K))
    (hG : GroupLaw G) (hS : GroupLaw S) (hDiag : ∀ t ∈ S, t.IsDiag) (hSG : S ⊆ G) :
    let J₀ : Ideal (Coord n K) := Ideal.span ((fun ij => MvPolynomial.X ij) '' { ij | varChar hS hDiag ij ≠ 1 })
    let L : Ideal (Coord n K) := P ⊔ J₀
    ∀ f ∈ L.radical, ∃ a : Coord n K, eval (oneCoord n K) a ≠ 0 ∧ a * f ∈ L := by
  classical
  intro J₀ L
  let D : Coord n K →ₗ[K] (Fin n × Fin n → K) :=
    { toFun := fun f ij => eval (oneCoord n K) (pderiv ij f)
      map_add' := fun f g => by ext ij; simp
      map_smul' := fun c f => by ext ij; simp }
  let P_hom (ψ : DiagTorusElem hS →* K) : Submodule K (Coord n K) :=
    { carrier := { f | f ∈ P ∧ IsHomog hS hDiag ψ f }
      add_mem' := fun {f g} hf hg => ⟨P.add_mem hf.1 hg.1, fun m hm => by
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
        · exact hf.2 m h
        · exact hg.2 m h⟩
      zero_mem' := ⟨P.zero_mem, fun m hm => by simp at hm⟩
      smul_mem' := fun c f hf => ⟨P.smul_of_tower_mem c hf.1, fun m hm =>
        hf.2 m (MvPolynomial.support_smul hm)⟩ }
  let Q (ψ : DiagTorusElem hS →* K) : Submodule K (Fin n × Fin n → K) :=
    (P_hom ψ).map D
  have hproj : ∀ ψ : DiagTorusElem hS →* K, ∃ T : (Fin n × Fin n → K) →ₗ[K] (Fin n × Fin n → K),
      (∀ v, T v ∈ Q ψ) ∧ (∀ v ∈ Q ψ, T v = v) := by
    intro ψ
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (Q ψ)
    refine ⟨(Q ψ).subtype.comp (Submodule.projectionOnto (Q ψ) C hC), ?_, ?_⟩
    · intro v; exact (Submodule.projectionOnto (Q ψ) C hC v).2
    · intro v hv
      exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hC ⟨v, hv⟩)
  choose T hT_mem hT_id using hproj
  have hp_ex : ∀ ij : Fin n × Fin n, ∃ p : Coord n K,
      p ∈ P ∧ IsHomog hS hDiag (varChar hS hDiag ij) p ∧
      D p = -(T (varChar hS hDiag ij) (Pi.single ij 1)) := by
    intro ij
    have hmem : -(T (varChar hS hDiag ij) (Pi.single ij 1)) ∈ Q (varChar hS hDiag ij) :=
      (Q _).neg_mem (hT_mem _ _)
    obtain ⟨p, hp, hDp⟩ := hmem
    exact ⟨p, hp.1, hp.2, hDp⟩
  choose p hpP hpHom hpD using hp_ex
  let sP : Fin n × Fin n → Coord n K := fun ij => MvPolynomial.X ij + p ij
  have hsP_sub : ∀ ij, sP ij - MvPolynomial.X ij ∈ P := fun ij => by
    simpa [sP] using hpP ij
  have hP_le_m : P ≤ RingHom.ker (eval (oneCoord n K)) := by
    intro f hf
    exact (mem_prime_iff_vanish hP hGP f).mp hf 1 hG.1
  let m := RingHom.ker (eval (oneCoord n K))
  have hm_map : m.map (bind₁ sP) ≤ m := by
    refine Ideal.map_le_iff_le_comap.mpr fun g hg => ?_
    change bind₁ sP g ∈ m
    simpa using m.add_mem (hP_le_m (subst_mod P sP hsP_sub g)) hg
  have hsP_diff : ∀ f ∈ P, bind₁ sP f ∈ m ^ 2 := by
    have hhom : ∀ ψ : DiagTorusElem hS →* K, ∀ f ∈ P, IsHomog hS hDiag ψ f → bind₁ sP f ∈ m ^ 2 := by
      intro ψ f hf hfHom
      have ht := Ideal.mem_map_of_mem (bind₁ sP) (taylor_linear (oneCoord n K) f)
      rw [Ideal.map_pow] at ht
      have ht2 : bind₁ sP (f - C (eval (oneCoord n K) f) -
          ∑ ij, D f ij • (MvPolynomial.X ij - C (oneCoord n K ij))) ∈ m ^ 2 :=
        pow_le_pow_left' hm_map 2 ht
      have hf0 : eval (oneCoord n K) f = 0 := hP_le_m hf
      rw [hf0, map_zero, sub_zero, map_sub, map_sum] at ht2
      have hlin : (∑ ij : Fin n × Fin n, bind₁ sP (D f ij • (MvPolynomial.X ij - C (oneCoord n K ij)))) ∈ m ^ 2 := by
        have hterm (ij : Fin n × Fin n) :
            bind₁ sP (D f ij • (MvPolynomial.X ij - C (oneCoord n K ij))) -
              (D f ij • (MvPolynomial.X ij - C (oneCoord n K ij)) +
               ∑ ab, (D f ij * D (p ij) ab) • (MvPolynomial.X ab - C (oneCoord n K ab))) ∈ m ^ 2 := by
          have htp := taylor_linear (oneCoord n K) (p ij)
          have hp0 : eval (oneCoord n K) (p ij) = 0 := hP_le_m (hpP ij)
          rw [hp0, map_zero, sub_zero] at htp
          have htp' : D f ij • (p ij - ∑ ab, D (p ij) ab • (MvPolynomial.X ab - C (oneCoord n K ab))) ∈ m ^ 2 :=
            (m ^ 2).smul_of_tower_mem _ htp
          convert htp' using 1
          rw [map_smul, map_sub, bind₁_X_right, bind₁_C_right]
          simp only [sP, smul_sub, smul_add, Finset.smul_sum, smul_smul]
          abel
        have hsum_diff := (m ^ 2).sum_mem (t := Finset.univ) fun ij _ => hterm ij
        have hsum_zero : (∑ ij : Fin n × Fin n,
            (D f ij • (MvPolynomial.X ij - C (oneCoord n K ij)) +
             ∑ ab, (D f ij * D (p ij) ab) • (MvPolynomial.X ab - C (oneCoord n K ab)))) = 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun ab _ => ?_
          rw [← Finset.sum_smul, ← add_smul]
          have hcoeff : D f ab + ∑ ij : Fin n × Fin n, D f ij * D (p ij) ab = 0 := by
            have hTsum : (∑ ij : Fin n × Fin n, D f ij * D (p ij) ab) = -(T ψ (D f) ab) := by
              have h1 : D f = ∑ ij : Fin n × Fin n, D f ij • Pi.single ij (1 : K) := by
                ext cd
                simp [Pi.single_apply]
              conv_rhs => rw [h1, map_sum, Finset.sum_apply, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun ij _ => ?_
              by_cases hvc : varChar hS hDiag ij = ψ
              · rw [hpD ij, hvc]
                simp [map_smul, Pi.neg_apply, Pi.smul_apply]
              · have h0 : D f ij = 0 := D_homog hS hDiag ψ f hfHom ij hvc
                simp [h0]
            rw [hTsum, hT_id ψ (D f) ⟨f, ⟨hf, hfHom⟩, rfl⟩, add_neg_cancel]
          rw [hcoeff, zero_smul]
        rw [Finset.sum_sub_distrib, hsum_zero, sub_zero] at hsum_diff
        exact hsum_diff
      simpa using (m ^ 2).add_mem ht2 hlin
    intro f hf
    rw [← sum_homogPart hS hDiag f, map_sum]
    exact (m ^ 2).sum_mem fun ψ _ =>
      hhom ψ _ (mem_P_homogPart hP hGP hG hS hDiag hSG hf ψ) (homogPart_isHomog hS hDiag ψ f)
  have : Algebra.Smooth K (Coord n K ⧸ P) :=
    smooth_reduced_group P hP.isRadical (hGP ▸ hG)
  have hP_contract : P.map (bind₁ sP) ≤ m * P :=
    contraction_of_differential P (oneCoord n K) hP_le_m sP hsP_sub hsP_diff
  let π₀ : Coord n K →ₐ[K] Coord n K :=
    bind₁ fun ij => if varChar hS hDiag ij = 1 then MvPolynomial.X ij else 0
  let s : Fin n × Fin n → Coord n K := fun ij => π₀ (sP ij)
  have hπ₀_sub : ∀ g : Coord n K, π₀ g - g ∈ J₀ := by
    apply subst_mod J₀
    intro ij
    split_ifs with h1
    · simp
    · rw [zero_sub]
      exact J₀.neg_mem (Ideal.subset_span ⟨ij, h1, rfl⟩)
  have hs_sub : ∀ ij, s ij - MvPolynomial.X ij ∈ L := by
    intro ij
    have h1 : s ij - sP ij ∈ L := Ideal.mem_sup_right (hπ₀_sub (sP ij))
    have h2 : sP ij - MvPolynomial.X ij ∈ L := Ideal.mem_sup_left (hsP_sub ij)
    simpa using L.add_mem h1 h2
  have hs_zero : ∀ ij, varChar hS hDiag ij ≠ 1 → s ij = 0 := by
    intro ij hij
    have hsP_hom : IsHomog hS hDiag (varChar hS hDiag ij) (sP ij) := by
      intro mm hmm
      rcases Finset.mem_union.mp (MvPolynomial.support_add hmm) with h | h
      · have hX : MvPolynomial.X ij = monomial (Finsupp.single ij 1) (1 : K) := rfl
        rw [hX, support_monomial] at h
        split_ifs at h with h0
        · simp at h
        · rw [Finset.mem_singleton.mp h, monWeight_single]
      · exact hpHom ij mm h
    change π₀ (sP ij) = 0
    rw [(sP ij).as_sum, map_sum]
    refine Finset.sum_eq_zero fun mm hmm => ?_
    have hw : monWeight hS hDiag mm ≠ 1 := by
      rw [hsP_hom mm hmm]
      exact hij
    have hex : ∃ ab ∈ mm.support, varChar hS hDiag ab ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hw
      unfold monWeight Finsupp.prod
      refine Finset.prod_eq_one fun ab hab => ?_
      dsimp only
      rw [hall ab hab, one_pow]
    obtain ⟨ab, hab, hab_ne⟩ := hex
    change eval₂Hom C (fun xy => if varChar hS hDiag xy = 1 then MvPolynomial.X xy else 0)
      (monomial mm ((sP ij).coeff mm)) = 0
    rw [eval₂Hom_monomial]
    have hprod0 : (mm.prod fun xy k => (if varChar hS hDiag xy = 1 then MvPolynomial.X xy else (0 : Coord n K)) ^ k) = 0 := by
      refine Finset.prod_eq_zero hab ?_
      dsimp only
      rw [if_neg hab_ne, zero_pow (Finsupp.mem_support_iff.mp hab)]
    rw [hprod0, mul_zero]
  have hcomp : bind₁ s = π₀.comp (bind₁ sP) := by
    ext ij
    simp [s]
  have hπ₀_m : m.map π₀ ≤ m := by
    refine Ideal.map_le_iff_le_comap.mpr fun g hg => ?_
    change eval (oneCoord n K) (π₀ g) = 0
    have hsub : eval (oneCoord n K) (π₀ g - g) = 0 := by
      have hJ0_m : J₀ ≤ m := by
        rw [Ideal.span_le]
        rintro _ ⟨ij, hij, rfl⟩
        change eval (oneCoord n K) (MvPolynomial.X ij) = 0
        rw [eval_X]
        have hne : ij.1 ≠ ij.2 := by
          intro heq
          apply hij
          cases ij with
          | mk a b =>
            dsimp at heq
            subst heq
            exact varChar_diag hS hDiag a
        exact Matrix.one_apply_ne hne
      exact hJ0_m (hπ₀_sub g)
    rw [map_sub, sub_eq_zero] at hsub
    exact hsub.trans hg
  have hπ₀_P : P.map π₀ ≤ L := by
    refine Ideal.map_le_iff_le_comap.mpr fun g hg => ?_
    have h1 : π₀ g - g ∈ L := Ideal.mem_sup_right (hπ₀_sub g)
    have h2 : g ∈ L := Ideal.mem_sup_left hg
    simpa using L.add_mem h1 h2
  have hL_contract : L.map (bind₁ s) ≤ m * L := by
    rw [show L = P ⊔ J₀ from rfl, Ideal.map_sup]
    refine sup_le ?_ ?_
    · have hmap_le : P.map (bind₁ s) ≤ (P.map (bind₁ sP)).map π₀ := by
        refine Ideal.map_le_iff_le_comap.mpr fun g hg => ?_
        change bind₁ s g ∈ (P.map (bind₁ sP)).map π₀
        rw [hcomp, AlgHom.comp_apply]
        exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hg)
      calc
        P.map (bind₁ s) ≤ (P.map (bind₁ sP)).map π₀ := hmap_le
        _ ≤ (m * P).map π₀ := Ideal.map_mono hP_contract
        _ = m.map π₀ * P.map π₀ := Ideal.map_mul _ _ _
        _ ≤ m * L := Ideal.mul_mono hπ₀_m hπ₀_P
    · rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
      rintro _ ⟨ij, hij, rfl⟩
      change bind₁ s (MvPolynomial.X ij) ∈ m * L
      rw [bind₁_X_right, hs_zero ij hij]
      exact (m * L).zero_mem
  have hL_le_m : L ≤ m := by
    refine sup_le hP_le_m ?_
    rw [Ideal.span_le]
    rintro _ ⟨ij, hij, rfl⟩
    change eval (oneCoord n K) (MvPolynomial.X ij) = 0
    rw [eval_X]
    have hne : ij.1 ≠ ij.2 := by
      intro heq
      apply hij
      cases ij with
      | mk a b =>
        dsimp at heq
        subst heq
        exact varChar_diag hS hDiag a
    exact Matrix.one_apply_ne hne
  intro f hf
  have hmid : MvPolynomial.map (σ := Fin n × Fin n) (RingHom.id K) = RingHom.id _ := by
    ext <;> simp
  have hmap_L : L.map (map (RingHom.id K)) = L := by
    rw [hmid, Ideal.map_id]
  have hred := reduced_at_section (RingHom.id K) Function.injective_id (RingHom.id K)
    (oneCoord n K) s L L (hmap_L.le) hL_le_m hs_sub
    (by simpa [MvPolynomial.map_id] using hL_contract) f (by rwa [hmap_L])
  simpa [hmap_L] using hred

lemma fixed_component_diag {G S : Set (Mat n K)}
    (hG : GroupLaw G) (hGi : IrreducibleSet G) (hS : GroupLaw S) (hSi : IrreducibleSet S)
    (hDiag : ∀ t ∈ S, t.IsDiag) (hSG : S ⊆ G) :
    ∃ U : Set (Mat n K), S ⊆ U ∧ U ⊆ G ∧ GroupLaw U ∧ IrreducibleSet U ∧
      (∀ x ∈ U, ∀ t ∈ S, t * x * t.adjugate = x) ∧
      (∀ W : Set (Mat n K), GroupLaw W → IrreducibleSet W → W ⊆ G →
        (∀ x ∈ W, ∀ t ∈ S, t * x * t.adjugate = x) → W ⊆ U) ∧
      ∀ X : Mat n K, Tangent G X → (∀ t ∈ S, t * X * t.adjugate = X) → Tangent U X := by
  classical
  obtain ⟨P, hP, hGP⟩ := hGi
  let J₀ : Ideal (Coord n K) := Ideal.span ((fun ij => MvPolynomial.X ij) '' { ij | varChar hS hDiag ij ≠ 1 })
  let L : Ideal (Coord n K) := P ⊔ J₀
  let C : Set (Mat n K) := points L (RingHom.id K)
  have hC_eq : C = { x ∈ G | ∀ t ∈ S, t * x * t.adjugate = x } := by
    ext x
    simp only [C, Set.mem_ofPred_eq]
    constructor
    · intro hx
      refine ⟨hGP.symm ▸ fun f hf => hx f (Ideal.mem_sup_left hf), fun t ht => ?_⟩
      ext i j
      rw [diag_conj_entry (hDiag t ht) (hS.2.1 t ht).1 x i j]
      by_cases hvc : varChar hS hDiag (i, j) = 1
      · have h1 : t i i * (t j j)⁻¹ = 1 := by
          simpa [varChar, diagChar, invDiagChar] using DFunLike.congr_fun hvc ⟨t, ht⟩
        rw [h1, one_mul]
      · have hxij : x i j = 0 := by
          have h0 : eval (fun ij => x ij.1 ij.2) (MvPolynomial.X (i, j)) = 0 :=
            hx (MvPolynomial.X (i, j)) (Ideal.mem_sup_right (Ideal.subset_span ⟨(i, j), hvc, rfl⟩))
          simpa using h0
        rw [hxij, mul_zero]
    · rintro ⟨hxG, hxComm⟩ f hf
      rw [← eval_eq_eval₂]
      obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hf
      rw [map_add]
      have hp0 : eval (fun ij => x ij.1 ij.2) p = 0 := (mem_prime_iff_vanish hP hGP p).mp hp x hxG
      have hq0 : eval (fun ij => x ij.1 ij.2) q = 0 := by
        refine Submodule.span_induction ?_ (map_zero _) (fun _ _ _ _ ha hb => by simp [ha, hb])
          (fun c _ _ ha => by simp [ha]) hq
        rintro _ ⟨ij, hij, rfl⟩
        rw [eval_X]
        have hex : ∃ t : DiagTorusElem hS, varChar hS hDiag ij t ≠ 1 := by
          by_contra hall
          push Not at hall
          exact hij (DFunLike.ext _ _ hall)
        obtain ⟨t, ht⟩ := hex
        have heq := congrArg (fun M : Mat n K => M ij.1 ij.2) (hxComm t.val t.mem)
        rw [diag_conj_entry (hDiag t.val t.mem) (hS.2.1 t.val t.mem).1 x ij.1 ij.2] at heq
        have hsub : (varChar hS hDiag ij t - 1) * x ij.1 ij.2 = 0 := by
          change (t.val ij.1 ij.1 * (t.val ij.2 ij.2)⁻¹ - 1) * x ij.1 ij.2 = 0
          rw [sub_mul, one_mul, heq, sub_self]
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr ht)
      rw [hp0, hq0, add_zero]
  have hGC : GroupLaw C := by
    rw [hC_eq]
    refine ⟨⟨hG.1, fun t ht => by
      rw [mul_one, Matrix.mul_adjugate, (hS.2.1 t ht).1, one_smul]⟩, ?_, ?_⟩
    · rintro x ⟨hxG, hxComm⟩
      refine ⟨(hG.2.1 x hxG).1, (hG.2.1 x hxG).2, fun t ht => ?_⟩
      have htx : t * x = x * t := by
        have h1 := congrArg (fun M => M * t) (hxComm t ht)
        simpa [mul_assoc, Matrix.adjugate_mul, (hS.2.1 t ht).1] using h1
      have htxa : t * x.adjugate = x.adjugate * t := by
        have h1 := congrArg (fun M => x.adjugate * M * x.adjugate) htx.symm
        simp only [← mul_assoc, Matrix.adjugate_mul, (hG.2.1 x hxG).1, one_smul, one_mul] at h1
        simpa [mul_assoc, Matrix.mul_adjugate, (hG.2.1 x hxG).1] using h1
      rw [htxa, mul_assoc, Matrix.mul_adjugate, (hS.2.1 t ht).1, one_smul, mul_one]
    · rintro x ⟨hxG, hxComm⟩ y ⟨hyG, hyComm⟩
      refine ⟨hG.2.2 x hxG y hyG, fun t ht => ?_⟩
      calc
        t * (x * y) * t.adjugate = (t * x * t.adjugate) * (t * y * t.adjugate) := by
          simp only [mul_assoc]
          congr 2
          rw [← mul_assoc t.adjugate, Matrix.adjugate_mul, (hS.2.1 t ht).1, one_smul, one_mul]
        _ = x * y := by rw [hxComm t ht, hyComm t ht]
  let m : Ideal (Coord n K) := RingHom.ker (eval (oneCoord n K))
  have hm_prime : m.IsPrime := RingHom.ker_isPrime _
  have hL_le_m : L ≤ m := fun f hf => hGC.1 f hf
  obtain ⟨Q₀, hQ₀_min, hQ₀_le_m⟩ := Ideal.exists_minimalPrimes_le hL_le_m
  have hQ₀_prime : Q₀.IsPrime := hQ₀_min.1.1
  have hQ_mul_eq : ∀ Q₁ ∈ L.minimalPrimes, Q₁ ≤ m → ∀ Q₂ ∈ L.minimalPrimes, Q₂ ≤ m →
      Q₁ = Q₂ ∧ ∀ x ∈ points Q₁ (RingHom.id K), ∀ y ∈ points Q₂ (RingHom.id K),
        x * y ∈ points Q₁ (RingHom.id K) := by
    intro Q₁ hQ₁_min hQ₁_le_m Q₂ hQ₂_min hQ₂_le_m
    have : Q₁.IsPrime := hQ₁_min.1.1
    have : Q₂.IsPrime := hQ₂_min.1.1
    let R₁ := Coord n K ⧸ Q₁
    let R₂ := Coord n K ⧸ Q₂
    have : IsDomain (R₁ ⊗[K] R₂) := tensor_isDomain hQ₁_le_m hQ₂_le_m
    let μ : Coord n K →ₐ[K] R₁ ⊗[K] R₂ :=
      MvPolynomial.aeval fun ij =>
        ∑ k : Fin n, Ideal.Quotient.mk Q₁ (MvPolynomial.X (ij.1, k)) ⊗ₜ[K]
          Ideal.Quotient.mk Q₂ (MvPolynomial.X (k, ij.2))
    let Q := RingHom.ker μ.toRingHom
    have hQ_prime : Q.IsPrime := RingHom.ker_isPrime _
    have hμ_eval (x : R₁ →ₐ[K] K) (y : R₂ →ₐ[K] K) (f : Coord n K) :
        Algebra.TensorProduct.productMap x y (μ f) =
          eval (fun ij => (Matrix.of (fun a b => x (Ideal.Quotient.mk Q₁ (MvPolynomial.X (a, b)))) *
            Matrix.of (fun a b => y (Ideal.Quotient.mk Q₂ (MvPolynomial.X (a, b))))) ij.1 ij.2) f := by
      have heq : (Algebra.TensorProduct.productMap x y).comp μ =
          aeval (fun ij => (Matrix.of (fun a b => x (Ideal.Quotient.mk Q₁ (MvPolynomial.X (a, b)))) *
            Matrix.of (fun a b => y (Ideal.Quotient.mk Q₂ (MvPolynomial.X (a, b))))) ij.1 ij.2) := by
        ext ij
        simp [μ, Matrix.mul_apply]
      simpa [aeval_eq_eval] using DFunLike.congr_fun heq f
    have hL_le_Q : L ≤ Q := by
      intro f hf
      change μ f = 0
      apply tensor_separate₂ (points_separate Q₁ (Ideal.IsPrime.isRadical inferInstance))
        (points_separate Q₂ (Ideal.IsPrime.isRadical inferInstance))
      intro x y
      rw [hμ_eval]
      let mx : Mat n K := Matrix.of fun a b => x (Ideal.Quotient.mk Q₁ (MvPolynomial.X (a, b)))
      let my : Mat n K := Matrix.of fun a b => y (Ideal.Quotient.mk Q₂ (MvPolynomial.X (a, b)))
      have hmx : mx ∈ C := by
        intro g hg
        have hg1 : g ∈ Q₁ := hQ₁_min.1.2 hg
        have he := eval_after_universal Q₁ g x
        have h0 : x (Ideal.Quotient.mk Q₁ g) = 0 := by
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hg1, map_zero]
        rw [h0] at he
        simpa [mx] using he.symm
      have hmy : my ∈ C := by
        intro g hg
        have hg2 : g ∈ Q₂ := hQ₂_min.1.2 hg
        have he := eval_after_universal Q₂ g y
        have h0 : y (Ideal.Quotient.mk Q₂ g) = 0 := by
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hg2, map_zero]
        rw [h0] at he
        simpa [my] using he.symm
      exact hGC.2.2 mx hmx my hmy f hf
    have hp1 : (1 : Mat n K) ∈ points Q₁ (RingHom.id K) := fun f hf =>
      RingHom.mem_ker.mp (hQ₁_le_m hf)
    have hp2 : (1 : Mat n K) ∈ points Q₂ (RingHom.id K) := fun f hf =>
      RingHom.mem_ker.mp (hQ₂_le_m hf)
    obtain ⟨e1, he1⟩ := points_eval Q₁ (1 : Mat n K) hp1
    obtain ⟨e2, he2⟩ := points_eval Q₂ (1 : Mat n K) hp2
    have hQ_le_Q1 : Q ≤ Q₁ := by
      have hcomp : (evRight e2).comp μ = Ideal.Quotient.mkₐ K Q₁ := by
        ext ij
        simp only [AlgHom.comp_apply, μ, aeval_X, map_sum, evRight,
          Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, Algebra.ofId_apply]
        have h1 (k : Fin n) : e2 (Ideal.Quotient.mk Q₂ (MvPolynomial.X (k, ij.2))) = (1 : Mat n K) k ij.2 :=
          he2 k ij.2
        simp_rw [h1]
        rw [Finset.sum_eq_single ij.2]
        · simp [Matrix.one_apply_eq]
          rfl
        · intro k _ hk
          simp [Matrix.one_apply_ne hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      intro f hf
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change Ideal.Quotient.mkₐ K Q₁ f = 0
      rw [← hcomp, AlgHom.comp_apply, show μ f = 0 from hf, map_zero]
    have hQ_le_Q2 : Q ≤ Q₂ := by
      have hcomp : (evLeft e1).comp μ = Ideal.Quotient.mkₐ K Q₂ := by
        ext ij
        simp only [AlgHom.comp_apply, μ, aeval_X, map_sum, evLeft,
          Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, Algebra.ofId_apply]
        have h1 (k : Fin n) : e1 (Ideal.Quotient.mk Q₁ (MvPolynomial.X (ij.1, k))) = (1 : Mat n K) ij.1 k :=
          he1 ij.1 k
        simp_rw [h1]
        rw [Finset.sum_eq_single ij.1]
        · simp [Matrix.one_apply_eq]
          rfl
        · intro k _ hk
          simp [Matrix.one_apply_ne (Ne.symm hk)]
        · intro h; exact absurd (Finset.mem_univ _) h
      intro f hf
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change Ideal.Quotient.mkₐ K Q₂ f = 0
      rw [← hcomp, AlgHom.comp_apply, show μ f = 0 from hf, map_zero]
    have hQQ1 : Q = Q₁ := le_antisymm hQ_le_Q1 (hQ₁_min.2 ⟨hQ_prime, hL_le_Q⟩ hQ_le_Q1)
    have hQQ2 : Q = Q₂ := le_antisymm hQ_le_Q2 (hQ₂_min.2 ⟨hQ_prime, hL_le_Q⟩ hQ_le_Q2)
    refine ⟨hQQ1.symm.trans hQQ2, fun x hx y hy f hf => ?_⟩
    obtain ⟨ex, hex⟩ := points_eval Q₁ x hx
    obtain ⟨ey, hey⟩ := points_eval Q₂ y hy
    have hfQ : f ∈ Q := hQQ1.symm ▸ hf
    have hQ0 : μ f = 0 := hfQ
    have hev := congrArg (Algebra.TensorProduct.productMap ex ey) hQ0
    rw [map_zero, hμ_eval] at hev
    have hmx : Matrix.of (fun a b => ex (Ideal.Quotient.mk Q₁ (MvPolynomial.X (a, b)))) = x := by
      ext a b; exact hex a b
    have hmy : Matrix.of (fun a b => ey (Ideal.Quotient.mk Q₂ (MvPolynomial.X (a, b)))) = y := by
      ext a b; exact hey a b
    rw [hmx, hmy] at hev
    exact hev
  have hQ_uniq : ∀ Q₁ ∈ L.minimalPrimes, Q₁ ≤ m → Q₁ = Q₀ :=
    fun Q₁ h1 h2 => (hQ_mul_eq Q₁ h1 h2 Q₀ hQ₀_min hQ₀_le_m).1
  let U : Set (Mat n K) := points Q₀ (RingHom.id K)
  have hUC : U ⊆ C := fun x hx f hf => hx f (hQ₀_min.1.2 hf)
  have hU_one : (1 : Mat n K) ∈ U := fun f hf => RingHom.mem_ker.mp (hQ₀_le_m hf)
  have hU_mul : ∀ x ∈ U, ∀ y ∈ U, x * y ∈ U :=
    (hQ_mul_eq Q₀ hQ₀_min hQ₀_le_m Q₀ hQ₀_min hQ₀_le_m).2
  have hU_adj : ∀ x ∈ U, x.adjugate ∈ U := by
    have : Q₀.IsPrime := hQ₀_prime
    let R₀ := Coord n K ⧸ Q₀
    have : IsDomain R₀ := Ideal.Quotient.isDomain Q₀
    let M₀ : Mat n R₀ := Matrix.of fun a b => Ideal.Quotient.mk Q₀ (MvPolynomial.X (a, b))
    let ι : Coord n K →ₐ[K] R₀ := MvPolynomial.aeval fun ij => M₀.adjugate ij.1 ij.2
    let Q' := RingHom.ker ι.toRingHom
    have : Q'.IsPrime := RingHom.ker_isPrime _
    have hι_eval (x : R₀ →ₐ[K] K) (f : Coord n K) :
        x (ι f) = eval (fun ij => (M₀.map x).adjugate ij.1 ij.2) f := by
      have heq : x.comp ι = aeval (fun ij => (M₀.map x).adjugate ij.1 ij.2) := by
        ext ij
        simp only [AlgHom.comp_apply, ι, aeval_X]
        change x (M₀.adjugate ij.1 ij.2) = (x.toRingHom.mapMatrix M₀).adjugate ij.1 ij.2
        rw [← RingHom.map_adjugate]
        rfl
      simpa [aeval_eq_eval] using DFunLike.congr_fun heq f
    have hL_le_Q' : L ≤ Q' := by
      intro f hf
      change ι f = 0
      apply points_separate Q₀ hQ₀_prime.isRadical
      intro x
      rw [hι_eval]
      have hmx : M₀.map x ∈ C := by
        intro g hg
        have he := eval_after_universal Q₀ g x
        have h0 : x (Ideal.Quotient.mk Q₀ g) = 0 := by
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hQ₀_min.1.2 hg), map_zero]
        rw [h0] at he
        simpa [M₀] using he.symm
      exact (hGC.2.1 (M₀.map x) hmx).2 f hf
    have hQ'_le_m : Q' ≤ m := by
      obtain ⟨e0, he0⟩ := points_eval Q₀ (1 : Mat n K) hU_one
      intro f hf
      change eval (oneCoord n K) f = 0
      have h0 : e0 (ι f) = 0 := by rw [show ι f = 0 from hf, map_zero]
      rw [hι_eval] at h0
      have hm1 : M₀.map e0 = 1 := by
        ext a b
        exact he0 a b
      rw [hm1, Matrix.adjugate_one] at h0
      exact h0
    obtain ⟨Q₁, hQ₁_min, hQ₁_le_Q'⟩ := Ideal.exists_minimalPrimes_le hL_le_Q'
    have hQ0_le_Q' : Q₀ ≤ Q' := (hQ_uniq Q₁ hQ₁_min (hQ₁_le_Q'.trans hQ'_le_m)) ▸ hQ₁_le_Q'
    intro x hx f hf
    obtain ⟨ex, hex⟩ := points_eval Q₀ x hx
    have h0 : ex (ι f) = 0 := by rw [show ι f = 0 from hQ0_le_Q' hf, map_zero]
    rw [hι_eval] at h0
    have hmx : M₀.map ex = x := by
      ext a b
      exact hex a b
    rw [hmx] at h0
    exact h0
  have hGU : GroupLaw U := ⟨hU_one, fun x hx => ⟨(hGC.2.1 x (hUC hx)).1, hU_adj x hx⟩, hU_mul⟩
  have hMaxU : ∀ W : Set (Mat n K), GroupLaw W → IrreducibleSet W → W ⊆ G →
      (∀ x ∈ W, ∀ t ∈ S, t * x * t.adjugate = x) → W ⊆ U := by
    intro W hGW hIW hWG hWComm
    obtain ⟨PW, hPW, hWP⟩ := hIW
    have : PW.IsPrime := hPW
    have hL_le_PW : L ≤ PW := by
      intro f hf
      rw [mem_prime_iff_vanish hPW hWP]
      intro x hx
      have hxC : x ∈ C := hC_eq.symm ▸ ⟨hWG hx, hWComm x hx⟩
      exact hxC f hf
    have hPW_le_m : PW ≤ m := fun f hf => (mem_prime_iff_vanish hPW hWP f).mp hf 1 hGW.1
    obtain ⟨Q₁, hQ₁_min, hQ₁_le_PW⟩ := Ideal.exists_minimalPrimes_le hL_le_PW
    have hQ0_le_PW : Q₀ ≤ PW := (hQ_uniq Q₁ hQ₁_min (hQ₁_le_PW.trans hPW_le_m)) ▸ hQ₁_le_PW
    intro x hx f hf
    exact (hWP ▸ hx) f (hQ0_le_PW hf)
  have hSU : S ⊆ U := by
    refine hMaxU S hS hSi hSG fun x hx t ht => ?_
    ext i j
    rw [diag_conj_entry (hDiag t ht) (hS.2.1 t ht).1 x i j]
    by_cases hij : i = j
    · subst hij
      rw [mul_inv_cancel₀ (diag_entry_ne_zero (hDiag t ht) (hS.2.1 t ht).1 i), one_mul]
    · rw [hDiag x hx hij, mul_zero]
  refine ⟨U, hSU, fun x hx => (hC_eq ▸ hUC hx).1, hGU, ⟨Q₀, hQ₀_prime, rfl⟩,
    fun x hx => (hC_eq ▸ hUC hx).2, hMaxU, ?_⟩
  intro X hTanG hCommX h hh
  have hhQ0 : h ∈ Q₀ := (mem_prime_iff_vanish hQ₀_prime rfl h).mpr hh
  let F : Set (Ideal (Coord n K)) := L.minimalPrimes \ {Q₀}
  have hF_fin : F.Finite := (Ideal.finite_minimalPrimes_of_isNoetherianRing (I := L)).subset Set.sdiff_subset
  have hb_ex : ∀ Q : Ideal (Coord n K), Q ∈ F → ∃ b ∈ Q, eval (oneCoord n K) b ≠ 0 := by
    intro Q hQ
    have hnot : ¬ Q ≤ m := fun hle => hQ.2 (hQ_uniq Q hQ.1 hle)
    rw [SetLike.not_le_iff_exists] at hnot
    obtain ⟨b, hbQ, hbm⟩ := hnot
    exact ⟨b, hbQ, hbm⟩
  let b : Coord n K := ∏ Q ∈ hF_fin.toFinset,
    if hQ : Q ∈ F then Classical.choose (hb_ex Q hQ) else 1
  have hb_ne : eval (oneCoord n K) b ≠ 0 := by
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun Q hQ => ?_
    have hQF : Q ∈ F := hF_fin.mem_toFinset.mp hQ
    rw [dif_pos hQF]
    exact (Classical.choose_spec (hb_ex Q hQF)).2
  have hbh_rad : b * h ∈ L.radical := by
    rw [← Ideal.sInf_minimalPrimes]
    refine Ideal.mem_sInf.mpr fun Q hQ => ?_
    by_cases hQQ0 : Q = Q₀
    · subst hQQ0
      exact Q.mul_mem_left b hhQ0
    · have hQF : Q ∈ F := ⟨hQ, hQQ0⟩
      have hbQ : b ∈ Q := by
        have hmem : Q ∈ hF_fin.toFinset := hF_fin.mem_toFinset.mpr hQF
        dsimp only [b]
        rw [← Finset.mul_prod_erase _ _ hmem, dif_pos hQF]
        exact Q.mul_mem_right _ (Classical.choose_spec (hb_ex Q hQF)).1
      exact Q.mul_mem_right h hbQ
  obtain ⟨a, ha_ne, habh⟩ := reduced_centralizer_at_one hP hGP hG hS hDiag hSG (b * h) hbh_rad
  obtain ⟨p, hp, q, hq, heq⟩ := Submodule.mem_sup.mp habh
  have hdp : derivAtOne X p = 0 := hTanG p (fun x hx => (mem_prime_iff_vanish hP hGP p).mp hp x hx)
  have hdq : derivAtOne X q = 0 := by
    refine Submodule.span_induction ?_ (by simp [derivAtOne])
      (fun _ _ _ _ h1 h2 => by rw [derivAtOne_add, h1, h2, add_zero])
      (fun c g _ hg => ?_) hq
    · rintro _ ⟨ij, hij, rfl⟩
      rw [derivAtOne_X]
      have hex : ∃ t : DiagTorusElem hS, varChar hS hDiag ij t ≠ 1 := by
        by_contra hall
        push Not at hall
        exact hij (DFunLike.ext _ _ hall)
      obtain ⟨t, ht⟩ := hex
      have hXeq := congrArg (fun M : Mat n K => M ij.1 ij.2) (hCommX t.val t.mem)
      rw [diag_conj_entry (hDiag t.val t.mem) (hS.2.1 t.val t.mem).1 X ij.1 ij.2] at hXeq
      have hsub : (varChar hS hDiag ij t - 1) * X ij.1 ij.2 = 0 := by
        change (t.val ij.1 ij.1 * (t.val ij.2 ij.2)⁻¹ - 1) * X ij.1 ij.2 = 0
        rw [sub_mul, one_mul, hXeq, sub_self]
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr ht)
    · rw [smul_eq_mul, derivAtOne_mul, hg, mul_zero, zero_add]
      have hgm : eval (oneCoord n K) g = 0 := by
        have hJ0_m : J₀ ≤ m := by
          rw [Ideal.span_le]
          rintro _ ⟨ij, hij, rfl⟩
          change eval (oneCoord n K) (MvPolynomial.X ij) = 0
          rw [eval_X]
          have hne : ij.1 ≠ ij.2 := by
            intro heq'
            apply hij
            cases ij with
            | mk i j => dsimp at heq'; subst heq'; exact varChar_diag hS hDiag i
          exact Matrix.one_apply_ne hne
        exact hJ0_m (by assumption)
      rw [hgm, zero_mul]
  have hd_all : derivAtOne X (a * (b * h)) = 0 := by
    rw [← heq, derivAtOne_add, hdp, hdq, add_zero]
  rw [← mul_assoc, derivAtOne_mul] at hd_all
  have hh1 : eval (oneCoord n K) h = 0 := hQ₀_le_m hhQ0
  rw [hh1, zero_mul, add_zero, map_mul] at hd_all
  exact (mul_eq_zero.mp hd_all).resolve_left (mul_ne_zero ha_ne hb_ne)

end DiagonalCase

theorem fixed_component_general (K : Type) [Field K] [IsAlgClosed K] (n : ℕ)
    (G S : Set (Mat n K)) (hG : GroupLaw G) (hGi : IrreducibleSet G)
    (hS : Torus S) (hSG : S ⊆ G) :
    ∃ U : Set (Mat n K), S ⊆ U ∧ U ⊆ G ∧ GroupLaw U ∧ IrreducibleSet U ∧
      (∀ x ∈ U, ∀ t ∈ S, t * x * t.adjugate = x) ∧
      (∀ W : Set (Mat n K), GroupLaw W → IrreducibleSet W → W ⊆ G →
        (∀ x ∈ W, ∀ t ∈ S, t * x * t.adjugate = x) → W ⊆ U) ∧
      ∀ X : Mat n K, Tangent G X → (∀ t ∈ S, t * X * t.adjugate = X) → Tangent U X := by
  obtain ⟨B, hB, hBdiag⟩ := hS.2.2
  let G' := conjMat B '' G
  let S' := conjMat B '' S
  have hG' : GroupLaw G' := conj_groupLaw hB hG
  have hGi' : IrreducibleSet G' := conj_irreducible hB hGi
  have hS' : GroupLaw S' := conj_groupLaw hB hS.1
  have hSi' : IrreducibleSet S' := conj_irreducible hB hS.2.1
  have hDiag' : ∀ t ∈ S', t.IsDiag := by
    rintro _ ⟨t, ht, rfl⟩ i j hij
    have h0 := hBdiag t ht hij
    change (B * t * ((B.det)⁻¹ • B.adjugate)) i j = 0
    rw [Matrix.mul_smul, Matrix.smul_apply, h0, smul_zero]
  have hSG' : S' ⊆ G' := Set.image_mono hSG
  obtain ⟨U', hSU', hUG', hGU', hIU', hCommU', hMaxU', hTanU'⟩ :=
    fixed_component_diag hG' hGi' hS' hSi' hDiag' hSG'
  let Bi := matInv B
  have hBi : Bi.det ≠ 0 := det_matInv hB
  let U := conjMat Bi '' U'
  have hG_back : conjMat Bi '' G' = G := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rwa [conjMat_inv_left hB]
    · intro hx
      exact ⟨conjMat B x, ⟨x, hx, rfl⟩, conjMat_inv_left hB x⟩
  have hS_back : conjMat Bi '' S' = S := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rwa [conjMat_inv_left hB]
    · intro hx
      exact ⟨conjMat B x, ⟨x, hx, rfl⟩, conjMat_inv_left hB x⟩
  refine ⟨U, hS_back ▸ Set.image_mono hSU', hG_back ▸ Set.image_mono hUG',
    conj_groupLaw hBi hGU', conj_irreducible hBi hIU', ?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ t ht
    have hcomm := hCommU' u hu (conjMat B t) ⟨t, ht, rfl⟩
    have h1 := congrArg (conjMat Bi) hcomm
    rw [conjMat_mul hBi, conjMat_mul hBi, conjMat_adjugate hB (hS.1.2.1 t ht).1,
      conjMat_inv_left hB, conjMat_inv_left hB] at h1
    exact h1
  · intro W hGW hIW hWG hWComm
    let W' := conjMat B '' W
    have hW'U' : W' ⊆ U' := by
      refine hMaxU' W' (conj_groupLaw hB hGW) (conj_irreducible hB hIW) (Set.image_mono hWG) ?_
      rintro _ ⟨w, hw, rfl⟩ _ ⟨t, ht, rfl⟩
      rw [conjMat_adjugate hB (hS.1.2.1 t ht).1, ← conjMat_mul hB, ← conjMat_mul hB,
        hWComm w hw t ht]
    intro w hw
    exact ⟨conjMat B w, hW'U' ⟨w, hw, rfl⟩, conjMat_inv_left hB w⟩
  · intro X hTanG hCommX
    have hTanG' : Tangent G' (conjMat B X) := conj_tangent hB hTanG
    have hCommX' : ∀ t' ∈ S', t' * conjMat B X * t'.adjugate = conjMat B X := by
      rintro _ ⟨t, ht, rfl⟩
      rw [conjMat_adjugate hB (hS.1.2.1 t ht).1, ← conjMat_mul hB, ← conjMat_mul hB,
        hCommX t ht]
    have hTanU'X := hTanU' (conjMat B X) hTanG' hCommX'
    have hTanU := conj_tangent hBi hTanU'X
    rwa [conjMat_inv_left hB] at hTanU

end
end OMA.P_mo_263319_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_263319_R1_H2_R1.H1 :=
  OMA.P_mo_263319_R1_H2_R1_H1.fixed_component_general
