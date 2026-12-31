import OMAStatements.S_mo_107600_c2
import Mathlib

namespace OMA.P_mo_107600_c2

section cyc
open Polynomial Matrix

variable {n : ℕ} {F : Type*} [Field F]

/-- Krylov matrix. -/
def K (v : Fin n → F) (C : Matrix (Fin n) (Fin n) F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => ((C ^ (i : ℕ)) *ᵥ v) j

def Cyc (C : Matrix (Fin n) (Fin n) F) : Prop := ∃ v, (K v C).det ≠ 0

lemma inj_of {v : Fin n → F} {C X Y : Matrix (Fin n) (Fin n) F} (h : (K v C).det ≠ 0)
    (hX : X * C = C * X) (hY : Y * C = C * Y) (e : X *ᵥ v = Y *ᵥ v) : X = Y := by
  have hc : ∀ i : ℕ, X *ᵥ (C ^ i *ᵥ v) = Y *ᵥ (C ^ i *ᵥ v) := by
    intro i
    have h1 : Commute X (C ^ i) := (show Commute X C from hX).pow_right i
    have h2 : Commute Y (C ^ i) := (show Commute Y C from hY).pow_right i
    rw [mulVec_mulVec, mulVec_mulVec, h1.eq, h2.eq, ← mulVec_mulVec, ← mulVec_mulVec, e]
  have : (X - Y) * (K v C)ᵀ = 0 := by
    ext a b
    have := congrFun (hc b) a
    rw [Matrix.sub_mul, Matrix.sub_apply, Matrix.zero_apply, sub_eq_zero]
    simpa [Matrix.mul_apply, mulVec, dotProduct, K] using this
  have hu : IsUnit ((K v C)ᵀ).det := by rw [det_transpose]; exact isUnit_iff_ne_zero.2 h
  have h3 := congrArg (· * ((K v C)ᵀ)⁻¹) this
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one, Matrix.zero_mul] at h3
  exact sub_eq_zero.1 h3

def pol (C : Matrix (Fin n) (Fin n) F) (a : Fin n → F) : Matrix (Fin n) (Fin n) F :=
  ∑ i, a i • C ^ (i : ℕ)

lemma pol_mulVec (C : Matrix (Fin n) (Fin n) F) (a v : Fin n → F) :
    pol C a *ᵥ v = a ᵥ* K v C := by
  ext j
  simp [pol, Matrix.sum_mulVec, vecMul, dotProduct, K, Matrix.smul_mulVec]

lemma pol_comm (C : Matrix (Fin n) (Fin n) F) (a : Fin n → F) : pol C a * C = C * pol C a := by
  simp only [pol, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← pow_succ, ← pow_succ']

lemma pol_pol (C : Matrix (Fin n) (Fin n) F) (a b : Fin n → F) :
    Commute (pol C a) (pol C b) := by
  refine Commute.sum_right _ _ _ fun i _ => ?_
  exact ((show Commute (pol C a) C from pol_comm C a).pow_right _).smul_right _

lemma eq_pol {C X : Matrix (Fin n) (Fin n) F} (h : Cyc C) (hX : X * C = C * X) :
    ∃ a, X = pol C a := by
  obtain ⟨v, h⟩ := h
  refine ⟨(X *ᵥ v) ᵥ* (K v C)⁻¹, inj_of h hX (pol_comm _ _) ?_⟩
  rw [pol_mulVec, vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h), vecMul_one]

lemma cyc_comm {C X Y : Matrix (Fin n) (Fin n) F} (h : Cyc C) (hX : X * C = C * X)
    (hY : Y * C = C * Y) : X * Y = Y * X := by
  obtain ⟨a, rfl⟩ := eq_pol h hX
  obtain ⟨b, rfl⟩ := eq_pol h hY
  exact pol_pol C a b

lemma pol_inj {C : Matrix (Fin n) (Fin n) F} (h : Cyc C) : Function.Injective (pol C) := by
  obtain ⟨v, h⟩ := h
  intro a b e
  have := congrArg (· *ᵥ v) e
  simp only [pol_mulVec] at this
  exact Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)) this

section count
variable [Fintype F] [DecidableEq F]
open Classical in
noncomputable def Z (A : Matrix (Fin n) (Fin n) F) : Finset (Matrix (Fin n) (Fin n) F) :=
  Finset.univ.filter fun X => X * A = A * X

lemma mem_Z {A X : Matrix (Fin n) (Fin n) F} : X ∈ Z A ↔ X * A = A * X := by simp [Z]

lemma card_Z_cyc {C : Matrix (Fin n) (Fin n) F} (h : Cyc C) :
    (Z C).card = Fintype.card F ^ n := by
  have : Z C = Finset.univ.image (pol C) := by
    ext X
    simp only [mem_Z, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hX; obtain ⟨a, ha⟩ := eq_pol h hX; exact ⟨a, ha.symm⟩
    · rintro ⟨a, rfl⟩; exact pol_comm _ _
  rw [this, Finset.card_image_of_injective _ (pol_inj h)]
  simp

lemma card_Z_ge {A C : Matrix (Fin n) (Fin n) F} (h : Cyc C) (hA : C ∈ Z A) :
    Fintype.card F ^ n ≤ (Z A).card := by
  rw [← card_Z_cyc h]
  refine Finset.card_le_card fun X hX => ?_
  exact mem_Z.2 (cyc_comm h (mem_Z.1 hX) (mem_Z.1 hA).symm)

/-- polynomial Krylov -/
lemma line_poly (v : Fin n → F) (D E : Matrix (Fin n) (Fin n) F) :
    ∃ P : F[X], P.natDegree ≤ n ^ 2 ∧ ∀ t, P.eval t = (K v (D + t • E)).det := by
  let M : Matrix (Fin n) (Fin n) F[X] := Matrix.of fun i j => C (D i j) + X * C (E i j)
  let w : Fin n → F[X] := fun j => C (v j)
  have hdeg : ∀ i : ℕ, ∀ j, ((M ^ i *ᵥ w) j).natDegree ≤ i := by
    intro i
    induction i with
    | zero => intro j; simp [w]
    | succ i ih =>
      intro j
      rw [pow_succ', ← mulVec_mulVec]
      refine natDegree_sum_le_of_forall_le Finset.univ (fun k => M j k * (M ^ i *ᵥ w) k) fun k _ => ?_
      refine natDegree_mul_le.trans ?_
      have h1 : (M j k).natDegree ≤ 1 := by
        simp only [M, Matrix.of_apply]
        compute_degree
      have := ih k
      omega
  let Q : Matrix (Fin n) (Fin n) F[X] := Matrix.of fun i j => (M ^ (i : ℕ) *ᵥ w) j
  refine ⟨Q.det, ?_, fun t => ?_⟩
  · rw [Matrix.det_apply]
    refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    refine (natDegree_smul_le _ _).trans ?_
    refine (natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ n fun i _ => ?_).trans (by simp [sq])
    exact (hdeg _ _).trans (σ i).2.le
  · have hM : (evalRingHom t).mapMatrix M = D + t • E := by
      ext i j; simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, coe_evalRingHom, eval_add, eval_mul, eval_C, eval_X]
    rw [← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    have := RingHom.map_mulVec (evalRingHom t) (M ^ (i : ℕ)) w j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Q, K, Matrix.of_apply]
    rw [this, ← RingHom.mapMatrix_apply, map_pow, hM]
    congr 2
    ext j; simp [w]

open Classical in
lemma bad_count {A C₀ : Matrix (Fin n) (Fin n) F} (h : Cyc C₀) (hA : C₀ ∈ Z A) :
    (Fintype.card F - 1) * ((Z A).filter fun X => ¬ Cyc X).card ≤ n ^ 2 * (Z A).card := by
  obtain ⟨v, hv⟩ := h
  let B := (Z A).filter fun X => ¬ Cyc X
  let L : Finset (Matrix (Fin n) (Fin n) F × F) :=
    ((Z A) ×ˢ (Finset.univ.erase (1:F))).filter fun x => (K v (x.1 + x.2 • (C₀ - x.1))).det = 0
  have h1 : L.card ≤ (Z A).card * n ^ 2 := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := Prod.fst) (t := Z A) (fun x hx => ?_) _ (fun D _ => ?_) |>.trans (by rw [mul_comm])
    · simp only [L, Finset.mem_filter, Finset.mem_product] at hx; exact hx.1.1
    · obtain ⟨P, hP, hE⟩ := line_poly v D (C₀ - D)
      have hP0 : P ≠ 0 := by
        rintro rfl
        have := hE 1
        simp at this
        exact hv this.symm
      refine le_trans ?_ ((Polynomial.card_roots' P).trans hP)
      refine le_trans ?_ (Multiset.toFinset_card_le _)
      refine Finset.card_le_card_of_injOn Prod.snd (fun x hx => ?_) ?_
      · simp only [L, Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq] at hx
        obtain ⟨⟨_, h2⟩, rfl⟩ := hx
        simp [hP0, hE, h2]
      · intro x hx y hy e
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
        exact Prod.ext (hx.2.trans hy.2.symm) e
  have h2 : ((Finset.univ.erase (1:F)) ×ˢ B).card ≤ L.card := by
    refine Finset.card_le_card_of_injOn
      (fun x => ((1 - x.1)⁻¹ • (x.2 - x.1 • C₀), x.1)) (fun x hx => ?_) ?_
    · simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true, B, Finset.mem_filter] at hx
      obtain ⟨ht, hX, hc⟩ := hx
      have ht' : (1 - x.1) ≠ 0 := sub_ne_zero.2 (Ne.symm ht)
      simp only [L, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨⟨?_, ht⟩, ?_⟩
      · rw [mem_Z] at *
        simp only [smul_mul_assoc, mul_smul_comm, Matrix.sub_mul, Matrix.mul_sub, hX, hA]
      · have : (1 - x.1)⁻¹ • (x.2 - x.1 • C₀) + x.1 • (C₀ - (1 - x.1)⁻¹ • (x.2 - x.1 • C₀)) = x.2 := by
          ext i j
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
          field_simp
          ring
        rw [this]
        by_contra h0
        exact hc ⟨v, h0⟩
    · intro x hx y hy e
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hx hy
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      have ht' : (1 - y.1)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.2 (Ne.symm hy.1))
      rw [e2] at e1
      have := smul_right_injective _ ht' e1
      exact Prod.ext e2 (sub_left_injective this)
  rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h2
  exact h2.trans (h1.trans (by rw [mul_comm]))
end count
end cyc

section shift
open Polynomial

lemma exists_shift {F : Type*} [Field F] [Fintype F] {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : f.natDegree * g.natDegree < Fintype.card F) : ∃ c : F, IsCoprime f (g.comp (X - C c)) := by
  classical
  by_contra! hc
  let k := AlgebraicClosure F
  have h1 : ∀ c : F, ∃ a : k, aeval a f = 0 ∧ aeval (a - algebraMap F k c) g = 0 := by
    intro c
    have := (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed F k f (g.comp (X - C c))).not.1 (hc c)
    push Not at this
    obtain ⟨a, h1, h2⟩ := this
    refine ⟨a, h1, ?_⟩
    simpa [aeval_comp] using h2
  choose a h1 h2 using h1
  have : Fintype.card F ≤ ((f.aroots k).toFinset ×ˢ (g.aroots k).toFinset).card := by
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun c => (a c, a c - algebraMap F k c)) (fun c _ => ?_) ?_
    · simp [hf, hg, h1, h2]
    · intro c _ d _ e
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      rw [e1] at e2
      exact (algebraMap F k).injective (sub_right_injective e2)
  rw [Finset.card_product] at this
  have h3 : ∀ q : F[X], (q.aroots k).toFinset.card ≤ q.natDegree := fun q =>
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)
  exact absurd (this.trans (Nat.mul_le_mul (h3 f) (h3 g))) (not_le.2 h)

lemma comp_ne {F : Type*} [Field F] {g : F[X]} (hg : g ≠ 0) (c : F) : g.comp (X - C c) ≠ 0 := by
  intro h
  apply hg
  have := congrArg (fun p => p.comp (X + C c)) h
  simpa [comp_assoc] using this

lemma exists_shifts {F : Type*} [Field F] [Fintype F] {ι : Type*} (q : ι → F[X])
    (hq : ∀ i, q i ≠ 0) (N : ℕ) (hN : N ^ 2 < Fintype.card F) (s : Finset ι) 
    (hs : ∑ i ∈ s, (q i).natDegree ≤ N) :
    ∃ c : ι → F, (s : Set ι).Pairwise (Function.onFun IsCoprime fun i => (q i).comp (X - C (c i))) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hs
    obtain ⟨c, hc⟩ := ih (by omega)
    obtain ⟨d, hd⟩ := exists_shift (f := ∏ i ∈ s, (q i).comp (X - C (c i))) (g := q a)
      (Finset.prod_ne_zero_iff.2 fun i _ => comp_ne (hq i) _) (hq a) (by
        rw [natDegree_prod _ _ (fun i _ => comp_ne (hq i) _)]
        simp only [natDegree_comp, natDegree_X_sub_C, mul_one]
        refine lt_of_le_of_lt ?_ hN
        rw [sq]
        exact Nat.mul_le_mul (by omega) (by omega))
    rw [IsCoprime.prod_left_iff] at hd
    refine ⟨Function.update c a d, ?_⟩
    have hne : ∀ i ∈ s, i ≠ a := fun i hi e => ha (e ▸ hi)
    rw [Finset.coe_insert, Set.pairwise_insert]
    refine ⟨?_, ?_⟩
    · intro i hi j hj hij
      simp only [Function.onFun, Function.update_of_ne (hne i hi), Function.update_of_ne (hne j hj)]
      exact hc hi hj hij
    · intro b hb _
      simp only [Function.onFun, Function.update_of_ne (hne b hb), Function.update_self]
      exact ⟨(hd b hb).symm, hd b hb⟩

lemma exists_cyclic {F : Type*} [Field F] [Fintype F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (hV : (Module.finrank F V) ^ 2 < Fintype.card F) (φ : V →ₗ[F] V) :
    ∃ (ψ : V →ₗ[F] V) (v : V), ψ * φ = φ * ψ ∧
      ∀ g : F[X], aeval ψ g v = 0 → g.degree < Module.finrank F V → g = 0 := by
  classical
  obtain ⟨ι, _, p, hp, e, ⟨E⟩⟩ := Module.equiv_directSum_of_isTorsion
    (R := F[X]) (M := Module.AEval' φ) (Module.AEval.isTorsion_of_finiteDimensional F V φ)
  let q : ι → F[X] := fun i => p i ^ e i
  have hq : ∀ i, q i ≠ 0 := fun i => pow_ne_zero _ (hp i).ne_zero
  let N := (i : ι) → (F[X] ⧸ Ideal.span {q i})
  let E' : Module.AEval' φ ≃ₗ[F[X]] N := E.trans (DirectSum.linearEquivFunOnFintype _ _ _)
  let G : V ≃ₗ[F] N := (Module.AEval'.of φ).trans (E'.restrictScalars F)
  have hG : ∀ x, G (φ x) = (X : F[X]) • G x := by
    intro x
    change E' (Module.AEval'.of φ (φ x)) = X • E' (Module.AEval'.of φ x)
    rw [← map_smul, Module.AEval'.X_smul_of]
  have hdim : Module.finrank F V = ∑ i, (q i).natDegree := by
    have : ∀ i, Module.Finite F (F[X] ⧸ Ideal.span {q i}) := fun i => (AdjoinRoot.powerBasis (hq i)).finite
    rw [G.finrank_eq, Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun i _ => finrank_quotient_span_eq_natDegree
  obtain ⟨c, hc⟩ := exists_shifts q hq _ hV Finset.univ hdim.ge
  let T : N →ₗ[F[X]] N := LinearMap.pi fun i => (X + C (c i)) • LinearMap.proj i
  let T' : N →ₗ[F] N := T.restrictScalars F
  have hT : ∀ (g : F[X]) (x : N) (i : ι), (aeval T' g x) i = (g.comp (X + C (c i))) • x i := by
    intro g x i
    induction g using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [map_add, add_comp, add_smul, ← ha, ← hb]
      rfl
    | monomial k a =>
      have : ∀ k : ℕ, ((T' ^ k) x) i = ((X + C (c i)) ^ k) • x i := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', pow_succ', mul_smul, ← ih]
          rfl
      rw [aeval_monomial, monomial_comp, Module.End.mul_apply, Module.algebraMap_end_apply, Pi.smul_apply, this,
        mul_smul, ← algebraMap_eq, algebraMap_smul]
  let v : N := fun i => Ideal.Quotient.mk _ 1
  have hcj : ∀ g : F[X], ∀ x, aeval (G.symm.conj T') g x = G.symm (aeval T' g (G x)) := by
    intro g x
    have := Polynomial.aeval_algHom_apply (G.symm.conjAlgEquiv F).toAlgHom T' g
    exact LinearMap.congr_fun this x
  refine ⟨G.symm.conj T', G.symm v, ?_, ?_⟩
  · ext x
    apply G.injective
    simp only [Module.End.mul_apply, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hG,
      LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]
    exact map_smul T X (G x)
  · intro g hg hd
    rw [hcj, LinearEquiv.apply_symm_apply, LinearEquiv.map_eq_zero_iff] at hg
    have h1 : ∀ i, (q i).comp (X - C (c i)) ∣ g := by
      intro i
      have h2 := congrFun hg i
      rw [hT] at h2
      have h3 : (Ideal.Quotient.mk (Ideal.span {q i})) (g.comp (X + C (c i))) = 0 := by
        refine Eq.trans ?_ h2
        change _ = Ideal.Quotient.mk _ (g.comp (X + C (c i)) * 1)
        rw [mul_one]
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h3
      obtain ⟨r, hr⟩ := h3
      refine ⟨r.comp (X - C (c i)), ?_⟩
      rw [← mul_comp, ← hr, comp_assoc]
      simp
    have h4 : ∏ i, (q i).comp (X - C (c i)) ∣ g :=
      Finset.prod_dvd_of_coprime hc fun i _ => h1 i
    by_contra hg0
    have h5 := natDegree_le_of_dvd h4 hg0
    rw [natDegree_prod _ _ (fun i _ => comp_ne (hq i) _)] at h5
    simp only [natDegree_comp, natDegree_X_sub_C, mul_one] at h5
    rw [← hdim] at h5
    rw [degree_eq_natDegree hg0] at hd
    have := Nat.cast_lt.1 hd
    omega
end shift

section fin
open Matrix Polynomial Filter Topology
variable {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma card_mat : Fintype.card (Matrix (Fin n) (Fin n) F) = Fintype.card F ^ (n ^ 2) := by
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  change Fintype.card (Fin n → Fin n → F) = _
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, sq, pow_mul]

lemma exists_cyc_comm (h : n ^ 2 < Fintype.card F) (A : Matrix (Fin n) (Fin n) F) :
    ∃ C, Cyc C ∧ C ∈ Z A := by
  obtain ⟨ψ, v, h1, h2⟩ := exists_cyclic (V := Fin n → F) (by simpa using h) (Matrix.toLinAlgEquiv' A)
  refine ⟨Matrix.toLinAlgEquiv'.symm ψ, ⟨v, ?_⟩, ?_⟩
  · intro h0
    obtain ⟨a, ha, h3⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    rw [← pol_mulVec] at h3
    apply ha
    let g : F[X] := ∑ i : Fin n, C (a i) * X ^ (i : ℕ)
    have hg : g = 0 := by
      apply h2
      · have : aeval ψ g = Matrix.toLinAlgEquiv' (pol (Matrix.toLinAlgEquiv'.symm ψ) a) := by
          simp [g, pol, Algebra.smul_def]
        rw [this, Matrix.toLinAlgEquiv'_apply, h3]
      · rw [Module.finrank_fin_fun]
        exact degree_sum_fin_lt a
    ext i
    have := congrArg (fun p => coeff p i) hg
    simpa [g, finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_inj] using this
  · rw [mem_Z]
    apply Matrix.toLinAlgEquiv'.injective
    simpa using h1

lemma good_ge (h : n ^ 2 < Fintype.card F) (A : Matrix (Fin n) (Fin n) F) [DecidablePred (Cyc (n := n) (F := F))] :
    (Fintype.card F - 1 - n ^ 2) * (Z A).card ≤
      (Fintype.card F - 1) * ((Z A).filter fun X => Cyc X).card := by
  classical
  obtain ⟨C, hC, hA⟩ := exists_cyc_comm h A
  have h1 := bad_count hC hA
  have h2 := Finset.card_filter_add_card_filter_not (s := Z A) (fun X => Cyc X)
  rw [Nat.sub_mul]
  have h3 : (Fintype.card F - 1) * (Z A).card = (Fintype.card F - 1) * ((Z A).filter fun X => Cyc X).card
    + (Fintype.card F - 1) * ((Z A).filter fun X => ¬ Cyc X).card := by
    rw [← mul_add, h2]
  have h4 : (Fintype.card F - 1) * ((Z A).filter fun X => ¬ Cyc X).card ≤ n ^ 2 * (Z A).card := by
    convert h1
  omega

def NC (S : Finset (Matrix (Fin n) (Fin n) F)) : Prop := ∀ X ∈ S, ∀ Y ∈ S, X ≠ Y → X * Y ≠ Y * X

lemma upper (h : n ^ 2 < Fintype.card F) (S : Finset (Matrix (Fin n) (Fin n) F)) (hS : NC S) :
    S.card * ((Fintype.card F - 1 - n ^ 2) * Fintype.card F ^ n) ≤
      (Fintype.card F - 1) * Fintype.card F ^ (n ^ 2) := by
  classical
  have h1 : (S.biUnion fun A => (Z A).filter fun X => Cyc X).card ≤ Fintype.card F ^ (n ^ 2) := by
    refine (Finset.card_le_univ _).trans ?_
    exact (card_mat).le
  rw [Finset.card_biUnion] at h1
  · refine le_trans ?_ (Nat.mul_le_mul_left _ h1)
    rw [Finset.mul_sum, ← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun A _ => ?_
    refine le_trans ?_ (good_ge h A)
    obtain ⟨C, hC, hA⟩ := exists_cyc_comm h A
    exact Nat.mul_le_mul_left _ (card_Z_ge hC hA)
  · intro X hX Y hY hXY
    rw [Function.onFun, Finset.disjoint_left]
    intro C h1 h2
    rw [Finset.mem_filter, mem_Z] at h1 h2
    exact hS X hX Y hY hXY (cyc_comm h1.2 h1.1.symm h2.1.symm)

lemma lower (h : n ^ 2 < Fintype.card F) : ∃ S : Finset (Matrix (Fin n) (Fin n) F), NC S ∧
    (Fintype.card F - 1 - n ^ 2) * Fintype.card F ^ (n ^ 2) ≤
      (Fintype.card F - 1) * (S.card * Fintype.card F ^ n) := by
  classical
  let 𝒞 : Finset (Matrix (Fin n) (Fin n) F) := (Z 0).filter fun X => Cyc X
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image (𝒞.powerset.filter fun S => NC S) Finset.card
    ⟨∅, by
      rw [Finset.mem_filter]
      exact ⟨Finset.empty_mem_powerset _, by simp [NC]⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  refine ⟨S, hS.2, ?_⟩
  have h0 := good_ge h (0 : Matrix (Fin n) (Fin n) F)
  have hZ : (Z (0 : Matrix (Fin n) (Fin n) F)).card = Fintype.card F ^ (n ^ 2) := by
    have : Z (0 : Matrix (Fin n) (Fin n) F) = Finset.univ := by ext X; simp [mem_Z]
    rw [this, Finset.card_univ]
    exact card_mat
  rw [hZ] at h0
  refine h0.trans (Nat.mul_le_mul_left _ ?_)
  have hsub : 𝒞 ⊆ S.biUnion fun A => Z A := by
    intro C hC
    rw [Finset.mem_biUnion]
    by_contra! hno
    have hCS : C ∉ S := fun hc => hno C hc (mem_Z.2 rfl)
    have := hmax (insert C S) (by
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset hC hS.1, ?_⟩
      intro X hX Y hY hXY
      rw [Finset.mem_insert] at hX hY
      rcases hX with rfl | hX <;> rcases hY with rfl | hY
      · exact absurd rfl hXY
      · exact fun e => hno Y hY (mem_Z.2 e)
      · exact fun e => hno X hX (mem_Z.2 e.symm)
      · exact hS.2 X hX Y hY hXY)
    rw [Finset.card_insert_of_notMem hCS] at this
    omega
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ _ fun A hA => ?_)
  exact (card_Z_cyc (Finset.mem_filter.1 (hS.1 hA)).2).le
end fin

open Filter Topology OMA.S_mo_107600_c2

lemma A_bounds (n p : ℕ) (hp : p.Prime) (h : n ^ 2 + 1 < p) :
    ((p : ℝ) - 1 - n ^ 2) / (p - 1) ≤ (A n p : ℝ) / (p : ℝ) ^ (n ^ 2 - n) ∧
    (A n p : ℝ) / (p : ℝ) ^ (n ^ 2 - n) ≤ ((p : ℝ) - 1) / (p - 1 - n ^ 2) := by
  haveI := Fact.mk hp
  have hc : Fintype.card (ZMod p) = p := ZMod.card p
  have h' : n ^ 2 < Fintype.card (ZMod p) := by omega
  let T : Set ℕ := {k : ℕ | ∃ S : Finset (Matrix (Fin n) (Fin n) (ZMod p)),
    (∀ X ∈ S, ∀ Y ∈ S, X ≠ Y → X * Y ≠ Y * X) ∧ S.card = k}
  have hb : BddAbove T := ⟨Fintype.card (Matrix (Fin n) (Fin n) (ZMod p)), by
    rintro k ⟨S, _, rfl⟩; exact Finset.card_le_univ _⟩
  have hne : T.Nonempty := ⟨0, ∅, by simp, by simp⟩
  obtain ⟨S, hS, hSc⟩ : A n p ∈ T := Nat.sSup_mem hne hb
  have hu := upper h' S hS
  obtain ⟨S', hS', hl⟩ := lower (n := n) h'
  have hle : S'.card ≤ A n p := le_csSup hb ⟨S', hS', rfl⟩
  rw [hSc] at hu
  have hl2 := hl.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hle))
  rw [hc] at hu hl2
  have hn : n ^ 2 = (n ^ 2 - n) + n := by
    have : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
    omega
  have hp0 : 0 < p ^ n := pow_pos hp.pos _
  have hpow : p ^ (n ^ 2) = p ^ (n ^ 2 - n) * p ^ n := by rw [← pow_add, ← hn]
  rw [hpow] at hu hl2
  have hu' : A n p * (p - 1 - n ^ 2) ≤ (p - 1) * p ^ (n ^ 2 - n) :=
    Nat.le_of_mul_le_mul_right (by simpa only [mul_assoc] using hu) hp0
  have hl' : (p - 1 - n ^ 2) * p ^ (n ^ 2 - n) ≤ (p - 1) * A n p :=
    Nat.le_of_mul_le_mul_right (by simpa only [mul_assoc] using hl2) hp0
  have e1 : ((p - 1 : ℕ) : ℝ) = p - 1 := by rw [Nat.cast_sub hp.one_le]; simp
  have e2 : ((p - 1 - n ^ 2 : ℕ) : ℝ) = p - 1 - n ^ 2 := by
    rw [Nat.cast_sub (by omega), e1]; simp
  have hur : (A n p : ℝ) * (p - 1 - n ^ 2) ≤ (p - 1) * (p : ℝ) ^ (n ^ 2 - n) := by
    rw [← e2, ← e1]; exact_mod_cast hu'
  have hlr : ((p : ℝ) - 1 - n ^ 2) * (p : ℝ) ^ (n ^ 2 - n) ≤ (p - 1) * A n p := by
    rw [← e2, ← e1]; exact_mod_cast hl'
  have hR : (n : ℝ) ^ 2 + 1 < p := by exact_mod_cast h
  have hpp : (0 : ℝ) < (p : ℝ) ^ (n ^ 2 - n) := pow_pos (by exact_mod_cast hp.pos) _
  have h2 : (0 : ℝ) < p - 1 - n ^ 2 := by linarith
  have h1 : (0 : ℝ) < p - 1 := by nlinarith [sq_nonneg (n : ℝ)]
  constructor
  · rw [div_le_div_iff₀ h1 hpp]; linarith
  · rw [div_le_div_iff₀ hpp h2]; linarith

lemma lim_aux (n : ℕ) : Tendsto (fun p : ℕ => ((p : ℝ) - 1 - n ^ 2) / (p - 1)) atTop (𝓝 1) := by
  have h : Tendsto (fun p : ℕ => (p : ℝ) - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun p : ℕ => 1 - (n : ℝ) ^ 2 / ((p : ℝ) - 1)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (h.const_div_atTop _)
  rw [sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with p hp
  have : (1 : ℝ) < p := by exact_mod_cast hp
  have : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp

lemma lim_one (n : ℕ) :
    Tendsto (fun p : ℕ => (A n p : ℝ) / (p : ℝ) ^ (n ^ 2 - n)) (atTop ⊓ 𝓟 {p | p.Prime}) (𝓝 1) := by
  have hl := (lim_aux n).mono_left (inf_le_left : atTop ⊓ 𝓟 {p : ℕ | p.Prime} ≤ atTop)
  have hu := hl.inv₀ one_ne_zero
  rw [inv_one] at hu
  have hev : ∀ᶠ p : ℕ in atTop ⊓ 𝓟 {p | p.Prime}, p.Prime ∧ n ^ 2 + 1 < p := by
    rw [eventually_inf_principal]
    filter_upwards [eventually_gt_atTop (n ^ 2 + 1)] with p hp hq
    exact ⟨hq, hp⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [hev] with p hp
    exact (A_bounds n p hp.1 hp.2).1
  · filter_upwards [hev] with p hp
    rw [inv_div]
    exact (A_bounds n p hp.1 hp.2).2

end OMA.P_mo_107600_c2

open Filter Topology OMA.S_mo_107600_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_107600_c2.main := by
  intro n hn
  have h1 := OMA.P_mo_107600_c2.lim_one n
  refine ⟨?_, h1⟩
  have h2 : Tendsto (fun p : ℕ => ((p : ℝ) ^ n)⁻¹) (atTop ⊓ 𝓟 {p | p.Prime}) (𝓝 0) :=
    (((tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop).mono_left
      inf_le_left
  have h3 := h1.mul h2
  rw [mul_zero] at h3
  refine h3.congr fun p => ?_
  have hn2 : n ^ 2 = (n ^ 2 - n) + n := by
    have : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
    omega
  conv_rhs => rw [hn2, pow_add]
  rw [← div_eq_mul_inv, div_div]
