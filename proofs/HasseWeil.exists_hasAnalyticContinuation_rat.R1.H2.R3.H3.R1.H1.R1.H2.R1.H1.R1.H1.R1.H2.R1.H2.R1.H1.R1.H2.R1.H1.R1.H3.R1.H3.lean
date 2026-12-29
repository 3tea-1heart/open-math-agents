import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @drdedge

open scoped Classical

/-!
# Descent of a two-dimensional character through a unipotent kernel

If a nonidentity element of the kernel acts nontrivially, put its image
in shear form. The trace of its product with each conjugate forces the
entire representation to preserve the first line. Taking the diagonal
then kills the kernel without changing traces or determinants.
-/

private theorem descentScalars {k : Type} [Field k] {a d : k}
    (ht : a + d = 2) (hd : a * d = 1) : a = 1 ∧ d = 1 := by
  have hs : (a - 1) ^ 2 = 0 := by linear_combination a * ht - hd
  have ha := sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  exact ⟨ha, by simpa only [ha, one_mul] using hd⟩

/-- Take a coordinate vector v such that (N - 1)v and v form a basis. -/
private theorem descentShear {k : Type} [Field k] (N : Matrix (Fin 2) (Fin 2) k)
    (ht : N.trace = 2) (hd : N.det = 1) (hn : N ≠ 1) :
    ∃ P : Matrix (Fin 2) (Fin 2) k, P.det ≠ 0 ∧ N * P = P * !![1, 1; 0, 1] := by
  let a := N 0 0
  let b := N 0 1
  let c := N 1 0
  let d := N 1 1
  have hN : N = !![a, b; c, d] := Matrix.eta_fin_two N
  rw [hN, Matrix.trace_fin_two_of] at ht
  rw [hN, Matrix.det_fin_two_of] at hd
  by_cases hb : b = 0
  · have hc : c ≠ 0 := by
      intro h
      rw [hb, zero_mul, sub_zero] at hd
      obtain ⟨ha, hd'⟩ := descentScalars ht hd
      exact hn (by rw [hN, ha, hb, h, hd', Matrix.one_fin_two])
    have e₁ : a * (a - 1) + b * c = a - 1 := by linear_combination a * ht - hd
    have e₂ : c * (a - 1) + d * c = c := by linear_combination c * ht
    refine ⟨!![a - 1, 1; c, 0], ?_, ?_⟩
    · simpa only [Matrix.det_fin_two_of, mul_zero, one_mul, zero_sub, neg_ne_zero] using hc
    · rw [hN, Matrix.mul_fin_two, Matrix.mul_fin_two, e₁, e₂]
      simp only [mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, sub_add_cancel]
  · have e₁ : a * b + b * (d - 1) = b := by linear_combination b * ht
    have e₂ : c * b + d * (d - 1) = d - 1 := by linear_combination d * ht - hd
    refine ⟨!![b, 0; d - 1, 1], ?_, ?_⟩
    · simpa only [Matrix.det_fin_two_of, mul_one, zero_mul, sub_zero] using hb
    · rw [hN, Matrix.mul_fin_two, Matrix.mul_fin_two, e₁, e₂]
      simp only [mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, sub_add_cancel]

/-- This calculation works in characteristic two as well. -/
private theorem descentTriangular {k : Type} [Field k] (B C : Matrix (Fin 2) (Fin 2) k)
    (hBC : B * C = 1) (hCB : C * B = 1)
    (ht : (!![1, 1; 0, 1] * B * !![1, 1; 0, 1] * C).trace = 2) :
    B 1 0 = 0 := by
  have he : (!![1, 1; 0, 1] * B * !![1, 1; 0, 1] * C).trace =
      (B * C).trace + (B * C) 1 0 + (C * B) 1 0 + B 1 0 * C 1 0 := by
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    simp <;> ring
  have h10 : (1 : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := Matrix.one_apply_ne (by decide)
  have htr : (1 : Matrix (Fin 2) (Fin 2) k).trace = 2 := by
    rw [Matrix.trace_fin_two, Matrix.one_apply_eq, Matrix.one_apply_eq, one_add_one_eq_two]
  rw [he, hBC, hCB, htr, h10, add_zero, add_zero] at ht
  rcases mul_eq_zero.mp (add_eq_left.mp ht) with h | h
  · exact h
  have h00 : B 0 0 * C 0 0 = 1 := by
    have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M 0 0) hBC
    simpa [Matrix.mul_apply, Fin.sum_univ_two, h] using e
  have hz : B 1 0 * C 0 0 = 0 := by
    have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M 1 0) hBC
    simpa [Matrix.mul_apply, Fin.sum_univ_two, h] using e
  exact (mul_eq_zero.mp hz).resolve_right (right_ne_zero_of_mul_eq_one h00)

/-- Factoring a homomorphism into a monoid only uses inverses in the source. -/
private theorem descentFactor {G D M : Type} [Group G] [Group D] [Monoid M]
    (π : G →* D) (U : G →* M) (hπ : Function.Surjective π)
    (hk : ∀ g, π g = 1 → U g = 1) : ∃ S : D →* M, ∀ g, S (π g) = U g := by
  obtain ⟨s, hs⟩ := hπ.hasRightInverse
  have same (x y : G) (h : π x = π y) : U x = U y := by
    have hxy := hk (x * y⁻¹) (by rw [map_mul, map_inv, h, mul_inv_cancel])
    calc
      _ = U (x * y⁻¹ * y) := by rw [inv_mul_cancel_right]
      _ = _ := by rw [map_mul, hxy, one_mul]
  let S : D →* M :=
    { toFun := fun d => U (s d)
      map_one' := hk _ (hs 1)
      map_mul' := by
        intro x y
        rw [← map_mul]
        exact same _ _ (by rw [hs (x * y), map_mul, hs x, hs y]) }
  exact ⟨S, fun g => same _ g (hs _)⟩

private theorem finiteDescent
    (k G D : Type) [Field k] [Group G] [Finite G] [Group D] [Finite D]
    (π : G →* D) (R : G →* Matrix (Fin 2) (Fin 2) k)
    (hπ : Function.Surjective π)
    (hker : ∀ g, π g = 1 → (R g).trace = 2 ∧ (R g).det = 1) :
    ∃ S : D →* Matrix (Fin 2) (Fin 2) k,
      ∀ g, (S (π g)).trace = (R g).trace ∧ (S (π g)).det = (R g).det := by
  by_cases hk : ∀ g, π g = 1 → R g = 1
  · obtain ⟨S, hs⟩ := descentFactor π R hπ hk
    exact ⟨S, fun g => by rw [hs]; exact ⟨rfl, rfl⟩⟩
  obtain ⟨n, hn⟩ := not_forall.mp hk
  obtain ⟨hnπ, hne⟩ := Classical.not_imp.mp hn
  obtain ⟨P, hdet, hP⟩ := descentShear (R n) (hker n hnπ).1 (hker n hnπ).2 hne
  have h₁ := Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hdet)
  have h₂ := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hdet)
  let T : G →* Matrix (Fin 2) (Fin 2) k :=
    { toFun := fun g => P⁻¹ * R g * P
      map_one' := by rw [map_one, mul_one, h₁]
      map_mul' := by
        intro g h
        simp only [map_mul, mul_assoc]
        rw [← mul_assoc P P⁻¹, h₂, one_mul] }
  have chars (g : G) : (T g).trace = (R g).trace ∧ (T g).det = (R g).det := by
    change (P⁻¹ * R g * P).trace = _ ∧ (P⁻¹ * R g * P).det = _
    rw [Matrix.trace_mul_cycle, h₂, one_mul, Matrix.det_mul_right_comm, h₁, one_mul]
    exact ⟨rfl, rfl⟩
  have shear : T n = !![1, 1; 0, 1] := by
    change P⁻¹ * R n * P = _
    rw [mul_assoc, hP, ← mul_assoc, h₁, one_mul]
  have low (g : G) : T g 1 0 = 0 := by
    have h : π (n * g * n * g⁻¹) = 1 := by
      rw [map_mul, map_mul, map_mul, map_inv, hnπ, one_mul, mul_one, mul_inv_cancel]
    have ht := (chars _).1.trans (hker _ h).1
    rw [map_mul, map_mul, map_mul, shear] at ht
    exact descentTriangular (T g) (T g⁻¹)
      (by rw [← map_mul, mul_inv_cancel, map_one])
      (by rw [← map_mul, inv_mul_cancel, map_one]) ht
  have det (g : G) : T g 0 0 * T g 1 1 = (R g).det := by
    rw [← (chars g).2, Matrix.det_fin_two, low, mul_zero, sub_zero]
  let U : G →* Matrix (Fin 2) (Fin 2) k :=
    { toFun := fun g => !![T g 0 0, 0; 0, T g 1 1]
      map_one' := by rw [map_one, Matrix.one_apply_eq, Matrix.one_apply_eq, Matrix.one_fin_two]
      map_mul' := by
        intro g h
        rw [map_mul, Matrix.mul_fin_two]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, low, mul_zero, zero_mul, add_zero, zero_add] }
  have hu (g : G) (hg : π g = 1) : U g = 1 := by
    have ht : T g 0 0 + T g 1 1 = 2 := by
      rw [← Matrix.trace_fin_two, (chars g).1, (hker g hg).1]
    obtain ⟨ha, hd⟩ := descentScalars ht ((det g).trans (hker g hg).2)
    change !![T g 0 0, 0; 0, T g 1 1] = (1 : Matrix (Fin 2) (Fin 2) k)
    rw [ha, hd, Matrix.one_fin_two]
  obtain ⟨S, hs⟩ := descentFactor π U hπ hu
  refine ⟨S, fun g => ?_⟩
  rw [hs]
  change Matrix.trace !![T g 0 0, 0; 0, T g 1 1] = _ ∧ Matrix.det !![T g 0 0, 0; 0, T g 1 1] = _
  rw [Matrix.trace_fin_two_of, ← Matrix.trace_fin_two, Matrix.det_fin_two_of, zero_mul, sub_zero]
  exact ⟨(chars g).1, det g⟩

open scoped TensorProduct in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
private theorem specialiseComplex
    (A : Subring ℂ) (R : Type) [CommRing R] [Algebra A R] [Algebra.FiniteType A R]
    (hi : Function.Injective (algebraMap A R)) :
    ∃ f : R →+* ℂ, ∀ a, f (algebraMap A R a) = (a : ℂ) := by
  -- The generic fibre is nonempty even when R has zero divisors.
  let K := FractionRing A
  haveI : Module.Flat A K := IsLocalization.flat K (nonZeroDivisors A)
  let S := K ⊗[A] R
  haveI : Nontrivial S :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left A K R hi
  -- A closed point has residue field finite over K.
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  letI : Field (S ⧸ m) := Ideal.Quotient.field m
  haveI : Module.Finite K (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (S ⧸ m)
  letI : Algebra K ℂ := FractionRing.liftAlgebra A ℂ
  haveI : IsScalarTower A K ℂ := FractionRing.isScalarTower_liftAlgebra A ℂ
  let e : (S ⧸ m) →ₐ[K] ℂ := IsAlgClosed.lift
  let g : S →ₐ[K] ℂ := e.comp (Ideal.Quotient.mkₐ K m)
  let j : R →ₐ[A] S := Algebra.TensorProduct.includeRight
  let f : R →ₐ[A] ℂ := (g.restrictScalars A).comp j
  exact ⟨f.toRingHom, fun a ↦ f.commutes a⟩

set_option maxHeartbeats 1000000 in
private theorem realise
    (D : Type) [Group D] [Finite D] (A : Subring ℂ)
    (a d : ℕ → A) (test : ℕ → D → Prop)
    (h : ∀ b : A, b ≠ 0 → ∀ X : ℕ,
      ∃ (k : Type) (_ : Field k) (φ : A →+* k), φ b ≠ 0 ∧
      ∃ R : D →* Matrix (Fin 2) (Fin 2) k,
        ∀ p ≤ X, ∀ j, test p j →
          (R j).trace = φ (a p) ∧ (R j).det = φ (d p)) :
    ∃ S : D →* Matrix (Fin 2) (Fin 2) ℂ,
      ∀ p j, test p j → (S j).trace = (a p : ℂ) ∧ (S j).det = (d p : ℂ) := by
  let I := {b : A // b ≠ 0} × ℕ
  choose k F φ H using fun i : I => h i.1.val i.1.property i.2
  letI : ∀ i : I, Field (k i) := F
  choose R hR using fun i : I => (H i).2
  let E := (i : I) → k i
  let ψ : A →+* E := RingHom.pi φ
  letI : Algebra A E := ψ.toAlgebra
  -- Restrict the product to the algebra generated by all matrix entries.
  let entry (t : D × Fin 2 × Fin 2) : E := fun i => R i t.1 t.2.1 t.2.2
  let C := Algebra.adjoin A (Set.range entry)
  haveI : Algebra.FiniteType A C :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_range entry)
  let M (j : D) : Matrix (Fin 2) (Fin 2) C := Matrix.of fun r s =>
    ⟨entry (j,r,s),Algebra.subset_adjoin ⟨(j,r,s),rfl⟩⟩
  let ρ : D →* Matrix (Fin 2) (Fin 2) C :=
    { toFun := M
      map_one' := by
        apply Matrix.ext
        intro r s
        apply Subtype.ext
        funext i
        change R i 1 r s = ((1 : Matrix (Fin 2) (Fin 2) C) r s).val i
        rw [map_one, Matrix.one_apply, Matrix.one_apply]
        split <;> rfl
      map_mul' := by
        intro j l
        apply Matrix.ext
        intro r s
        apply Subtype.ext
        funext i
        change R i (j*l) r s = ((M j * M l) r s).val i
        simp only [map_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> rfl }
  -- A tail requires divisibility by one nonzero element and a lower bound
  -- for the index of the last test. Products refine both divisibilities.
  let J : Ideal C :=
    { carrier := {z | ∃ b : A, b ≠ 0 ∧ ∃ X : ℕ, ∀ i : I,
        b ∣ i.1.val → X ≤ i.2 → z.val i = 0}
      zero_mem' := ⟨1,one_ne_zero,0,fun _ _ _ => rfl⟩
      add_mem' := by
        rintro x y ⟨b,hb,X,hx⟩ ⟨c,hc,Y,hy⟩
        refine ⟨b*c,mul_ne_zero hb hc,max X Y,?_⟩
        intro i hbc hi
        change x.val i + y.val i = 0
        rw [hx i ((dvd_mul_right b c).trans hbc) ((le_max_left X Y).trans hi),
          hy i ((dvd_mul_left c b).trans hbc) ((le_max_right X Y).trans hi), zero_add]
      smul_mem' := by
        rintro u z ⟨b,hb,X,hz⟩
        refine ⟨b,hb,X,?_⟩
        intro i hi hX
        change u.val i * z.val i = 0
        rw [hz i hi hX, mul_zero] }
  -- A nonzero constant survives on each tail by testing the product of
  -- that constant with the prescribed divisor.
  have hi : Function.Injective (algebraMap A (C ⧸ J)) := by
    apply (injective_iff_map_eq_zero (algebraMap A (C ⧸ J))).mpr
    intro c hc
    change Ideal.Quotient.mk J (algebraMap A C c) = 0 at hc
    obtain ⟨b,hb,X,hx⟩ := Ideal.Quotient.eq_zero_iff_mem.mp hc
    by_contra hne
    let i : I := (⟨b*c,mul_ne_zero hb hne⟩,X)
    have hz : φ i c = 0 := hx i (dvd_mul_right b c) le_rfl
    apply (H i).1
    change φ i (b*c) = 0
    rw [map_mul, hz, mul_zero]
  obtain ⟨f,hf⟩ := specialiseComplex A (C ⧸ J) hi
  let τ := f.comp (Ideal.Quotient.mk J)
  have descend (z : C) (b : A) (p : ℕ)
      (hz : ∀ i : I, p ≤ i.2 → z.val i = φ i b) : τ z = (b : ℂ) := by
    have he : Ideal.Quotient.mk J z = algebraMap A (C ⧸ J) b := by
      change Ideal.Quotient.mk J z = Ideal.Quotient.mk J (algebraMap A C b)
      apply Ideal.Quotient.eq.mpr
      refine ⟨1,one_ne_zero,p,?_⟩
      intro i _ hpi
      change z.val i - φ i b = 0
      exact sub_eq_zero.mpr (hz i hpi)
    exact (congrArg f he).trans (hf b)
  refine ⟨τ.mapMatrix.toMonoidHom.comp ρ,?_⟩
  intro p j hj
  change ((ρ j).map τ).trace = (a p : ℂ) ∧ (τ.mapMatrix (ρ j)).det = (d p : ℂ)
  rw [← AddMonoidHom.map_trace, ← RingHom.map_det]
  constructor
  · refine descend _ _ p fun i hpi => ?_
    have ht := (hR i p hpi j hj).1
    rw [Matrix.trace_fin_two] at ht ⊢
    exact ht
  · refine descend _ _ p fun i hpi => ?_
    have hd := (hR i p hpi j hj).2
    rw [Matrix.det_fin_two] at hd ⊢
    exact hd

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro D _ _ A a d test models
  apply realise D A a d test
  intro b hb X
  obtain ⟨k,_,φ,hφ,G,_,_,π,R,hπ,hker,hp⟩ := models b hb X
  obtain ⟨S,hS⟩ := finiteDescent k G D π R hπ hker
  refine ⟨k,inferInstance,φ,hφ,S,?_⟩
  intro p hpX j hj
  obtain ⟨g,rfl,ht,hd⟩ := hp p hpX j hj
  exact ⟨(hS g).1.trans ht,(hS g).2.trans hd⟩
