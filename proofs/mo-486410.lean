import OMAStatements.S_mo_486410

section

open OMA.S_mo_486410

variable {k : Type} [CommRing k]

/-- All vertex restrictions agree in `π₀`: the edge from `0` to `θ 0` is the homotopy. -/
private lemma pi0Aug_map (A : SimplicialCommAlgebra k) (m n : ℕ)
    (θ : Fin (n + 1) →o Fin (m + 1)) (x : A.obj m) : pi0Aug A n (A.map θ x) = pi0Aug A m x := by
  simp only [pi0Aug, AlgHom.comp_apply]
  refine Ideal.Quotient.eq.2 ⟨A.map ⟨![0, θ 0], by simp [Fin.monotone_iff_le_succ]⟩ x, ?_⟩
  simp only [← A.map_comp]; rfl

/-- `D(f)` is detected modulo a nil ideal. -/
private lemma nil_open {n : ℕ} (f : MvPolynomial (Fin n) k) {R : Type} [CommRing R] [Algebra k R]
    (I : Ideal R) (h : ∀ z ∈ I, IsNilpotent z) (x : Fin n → R) :
    x ∈ classicalOpen f R ↔ (fun i => Ideal.Quotient.mk I (x i)) ∈ classicalOpen f (R ⧸ I) := by
  have := isLocalHom_of_le_jacobson_bot I fun z hz => Ideal.radical_le_jacobson (h z hz)
  exact (isUnit_map_iff (Ideal.Quotient.mk I) _).symm.trans
    (iff_of_eq (congrArg IsUnit (MvPolynomial.comp_aeval_apply x (Ideal.Quotient.mkₐ k I) f)))

theorem OMA.solution : type_of% @OMA.S_mo_486410.main := by
  refine ⟨fun k _ => pi0Aug_map, fun k _ n f A => ?_, fun k _ n f R _ _ m x => ?_,
    fun k _ A => ?_, fun k _ A _ _ I h => ?_⟩
  · refine ⟨by simp [derivedOpen, pi0Aug_map], by simp [derivedOpen, pi0Aug_map],
      fun x y => ⟨?_, fun e => ?_⟩, ⟨Equiv.ofBijective (fun x => IsLocalization.liftAlgHom
        (M := .powers f) (f := MvPolynomial.aeval x.1) ?_) ⟨fun x y h => ?_, fun φ => ?_⟩⟩⟩
    · rintro ⟨h, _, hx, hy⟩
      simp only [← hx, ← hy, pi0Aug_map]
    · have id1 (θ : Fin 1 →o Fin 1) (z : A.obj 0) : A.map θ z = z := by
        rw [Subsingleton.elim θ OrderHom.id, A.map_id]
      choose w hw using fun i => Ideal.Quotient.eq.1
        (show Ideal.Quotient.mk (pi0Ideal A) (y.1 i) = Ideal.Quotient.mk _ (x.1 i) by
          simpa [pi0Aug, id1] using (congrFun e i).symm)
      let h i := w i + A.map degen0 (x.1 i - A.map face1 (w i))
      have h1 : (fun i => A.map face1 (h i)) = x.1 := by
        ext i; simp only [h, map_add, ← A.map_comp, id1, add_sub_cancel]
      refine ⟨h, ?_, h1, ?_⟩
      · simpa [derivedOpen, ← h1, pi0Aug_map] using x.2
      · ext i
        simp only [h, map_add, ← A.map_comp, id1]
        linear_combination hw i
    · rintro ⟨_, m, rfl⟩
      simpa using x.2.pow m
    · ext i
      simpa using congr($h (algebraMap (MvPolynomial (Fin n) k) _ (MvPolynomial.X i)))
    · refine ⟨⟨φ.comp (Algebra.algHom k (MvPolynomial (Fin n) k) _) ∘ MvPolynomial.X, ?_⟩,
        IsLocalization.algHom_ext (.powers f) (MvPolynomial.algHom_ext fun i => ?_)⟩
      · show IsUnit _
        rw [← MvPolynomial.aeval_unique]
        exact (IsLocalization.Away.algebraMap_isUnit f).map φ
      · change IsLocalization.lift _ (algebraMap (MvPolynomial (Fin n) k) (Localization.Away f)
          (MvPolynomial.X i)) = _
        rw [IsLocalization.lift_eq]
        exact MvPolynomial.aeval_X _ _
  · exact (nil_open f (pi0Ideal (constSimplicialAlgebra k R))
      (fun z ⟨_, h⟩ => ⟨1, (pow_one z).trans (h.symm.trans (sub_self _))⟩) x).symm
  · refine ⟨fun m => isUnit_one.map (pi0Aug A m),
      fun m x y hx hy => show IsUnit _ from map_mul (pi0Aug A m) x y ▸ hx.mul hy,
      fun m x hx => hx.map (pi0Aug A m), fun θ x hx => show IsUnit _ by rwa [pi0Aug_map],
      fun m u n a hu => ?_⟩
    have key (w : Pi0 A) (c : Fin (n + 1) → Pi0 A) :
        (fun i => w * c i) ∈ unimodular n → c ∈ unimodular n :=
      fun ⟨b, hb⟩ => ⟨fun i => w * b i, by simpa only [mul_assoc, mul_left_comm] using hb⟩
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv'.1 hu
    simp only [map_mul]
    exact ⟨key _ _, fun h => key v _ (by simpa [← mul_assoc, hv] using h)⟩
  · have := isLocalHom_of_le_jacobson_bot I fun z hz => Ideal.radical_le_jacobson (h z hz)
    refine ⟨fun x => (isUnit_map_iff (Ideal.Quotient.mk I) x).symm, fun r M => ?_,
      fun n f x => nil_open f I h x, fun n a => ⟨fun ⟨b, hb⟩ => ?_, fun ⟨b, hb⟩ => ?_⟩⟩
    · simp only [Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
        isUnit_map_iff]
    · exact ⟨fun i => Ideal.Quotient.mk I (b i), by simpa using congr(Ideal.Quotient.mk I $hb)⟩
    · obtain ⟨c, rfl⟩ := (Ideal.Quotient.mk_surjective (I := I)).comp_left b
      have e : Ideal.Quotient.mk I (∑ i, a i * c i) = 1 := by simpa using hb
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.1
        (IsUnit.of_map (Ideal.Quotient.mk I) (∑ i, a i * c i) (e ▸ isUnit_one))
      exact ⟨fun i => c i * v, by simpa only [← mul_assoc, ← Finset.sum_mul] using hv⟩

end
