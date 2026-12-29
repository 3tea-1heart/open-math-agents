import OMAStatements.S_mo_489304

open Polynomial OMA.S_mo_489304 Module

-- an elementary abelian group and its dual have the same rank
lemma M (p : ℕ) [Fact p.Prime] (A : Type) [AddCommGroup A] [Module (ZMod p) A] : finrank (ZMod p) (A →+ ZMod p) = finrank (ZMod p) A :=
  LinearEquiv.finrank_eq { AddMonoidHom.toZModLinearMapEquiv p with map_smul' := by intros; rfl } |>.trans Subspace.dual_finrank_eq

lemma D {p : ℕ} [Fact p.Prime] {A : Type} [i : AddGroup A] [Finite A] (a : ∀ x y : A, x + y = y + x) (b : ∀ x : A, p • x = 0) :
    ∃ s, Nat.card A = p ^ s ∧ finrank (ZMod p) (A →+ ZMod p) = s := by
  let : AddCommGroup A := { i with add_comm := a }
  let := AddCommGroup.zmodModule b
  have := Module.Finite.of_finite (R := ZMod p) (M := A)
  exact ⟨finrank (ZMod p) A, by simpa using natCard_eq_pow_finrank (K := ZMod p) (V := A), M p A⟩

-- homomorphisms to Z/p extend along injections
lemma L {p : ℕ} [Fact p.Prime] {A B : Type} [i : AddGroup A] [j : AddGroup B] (a : ∀ x y : A, x + y = y + x) (b : ∀ x : A, p • x = 0)
    (c : ∀ x y : B, x + y = y + x) (d : ∀ x : B, p • x = 0) (f : A →+ B) (h : f.toFun.Injective) (l : A →+ ZMod p) :
    ∃ m : B →+ ZMod p, m.comp f = l := by
  let : AddCommGroup A := { i with add_comm := a }
  let : AddCommGroup B := { j with add_comm := c }
  let := AddCommGroup.zmodModule b
  let := AddCommGroup.zmodModule d
  obtain ⟨g, k⟩ := (f.toZModLinearMap p).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h)
  exact ⟨l.comp g.toAddMonoidHom, AddMonoidHom.ext fun x => congrArg l (LinearMap.congr_fun k x)⟩

theorem OMA.solution : type_of% @OMA.S_mo_489304.main := by
  classical
  intro p _ G _ _ r ⟨E, a, b⟩ c
  let I := {E : Subgroup G // IsElementaryAbelian p E}
  have u (E : I) (x y : Additive E.1) : x + y = y + x := Subtype.ext (E.2.1 _ x.toMul.2 _ y.toMul.2)
  have v (E : I) (x : Additive E.1) : p • x = 0 := Subtype.ext (E.2.2 _ x.toMul.2)
  have F (E : I) : Finite (DualGroup p E.1) := DFunLike.finite _
  let _ (E : I) := Fintype.ofFinite (DualGroup p E.1)
  have _ (E : I) := Module.Finite.of_finite (R := ZMod p) (M := DualGroup p E.1)
  have n (E : I) : Fintype.card (DualGroup p E.1) * E.1.index = Nat.card G := by
    obtain ⟨s, h, i⟩ := D (u E) (v E)
    rw [← E.1.card_mul_index, ← Nat.card_eq_fintype_card, natCard_eq_pow_finrank (K := ZMod p), i, Nat.card_zmod]
    exact congrArg (· * _) h.symm
  -- the characteristic polynomial of the regular representation of G on E
  let q (E : I) := (∏ w : DualGroup p E.1, (X - C (SymmetricAlgebra.ι (ZMod p) _ w))) ^ E.1.index
  have m (E : I) : (∏ w : DualGroup p E.1, (X - C (SymmetricAlgebra.ι (ZMod p) _ w))).Monic := monic_prod_X_sub_C _ _
  have d (E : I) : (q E).natDegree = Nat.card G := by
    simp [q, (m E).natDegree_pow, mul_comm, ← n E]
  have t (E E' : I) g h : (q E').map (restr p g E.1 E'.1 h).toRingHom = q E := by
    let f := (dualMap p (conjHom g E.1 E'.1 h)).toAddMonoidHom
    have s : Function.Surjective f := L (u E) (v E) (u E') (v E') (conjHom g E.1 E'.1 h).toAdditive fun x y h =>
      Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val h)))
    have k w : (Finset.univ.filter (f · = w)).card = (Finset.univ.filter (f · = 0)).card :=
      AddMonoidHom.card_fiber_eq_of_mem_range f (s w) (s 0)
    have l : Fintype.card (DualGroup p E'.1) = _ := Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (by simp)
    simp only [k, Finset.sum_const, smul_eq_mul, Finset.card_univ] at l
    have o := (n E').trans (n E).symm
    rw [l, mul_assoc] at o
    have := Finset.prod_comp (s := Finset.univ) (fun w => X - C (SymmetricAlgebra.ι (ZMod p) _ w)) f
    simp only [k, Finset.image_univ_of_surjective s, Finset.prod_pow] at this
    simp only [q, ← Nat.eq_of_mul_eq_mul_left Fintype.card_pos o, pow_mul, ← this, Polynomial.map_pow, Polynomial.map_prod]
    simp [restr, f]
  have i (w : ∀ E : I, DualGroup p E.1) : IsIntegral (limitRing p G) fun E : I => SymmetricAlgebra.ι (ZMod p) _ (w E) := by
    let e i : limitRing p G := ⟨fun E => (q E).coeff i, fun E E' g h => by
      change restr p g E.1 E'.1 h ((q E').coeff i) = (q E).coeff i
      rw [← t E E' g h, coeff_map]; rfl⟩
    refine ⟨∑ i ∈ Finset.range (Nat.card G + 1), monomial i (e i), monic_of_natDegree_le_of_coeff_eq_one (Nat.card G)
      (natDegree_sum_le_of_forall_le _ _ fun i h => (natDegree_monomial_le _).trans (by grind)) ?_, funext fun E => ?_⟩
    · simp [coeff_monomial]
      exact Subtype.ext (funext fun E => d E ▸ (m E).pow _)
    · have : (q E).eval (SymmetricAlgebra.ι (ZMod p) _ (w E)) = 0 := by
        simp [q, eval_prod, Finset.prod_eq_zero (Finset.mem_univ (w E)), Subgroup.index_ne_zero_of_finite]
      rw [eval_eq_sum_range, d] at this
      simp [eval₂_finsetSum, eval₂_monomial]
      exact this
  have := Fintype.ofFinite I
  have j : (algebraMap (limitRing p G) (∀ E : I, SymDual p E.1)).IsIntegral := fun f => by
    change IsIntegral (limitRing p G) f
    rw [← Finset.univ_sum_single f]
    refine .sum _ fun E _ => ?_
    induction f E using SymmetricAlgebra.induction with
    | algebraMap r => exact ⟨X ^ p - X, monic_X_pow_sub (degree_X_le.trans_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt)), by
        simp [sub_eq_zero]
        exact funext fun F => (Pi.apply_single (fun (E : I) (x : SymDual p E.1) => x ^ p) (fun _ => zero_pow (NeZero.ne p)) E _ F).trans (by rw [← map_pow, ZMod.pow_card])⟩
    | ι w =>
      exact (funext fun F => Pi.apply_single (fun E : I => SymmetricAlgebra.ι (ZMod p) (DualGroup p E.1)) (fun _ => map_zero _) E w F : _ = Pi.single E _) ▸ i (Pi.single E w)
    | mul a b h i => rw [Pi.single_mul]; exact h.mul i
    | add a b h i => rw [Pi.single_add]; exact h.add i
  have y (E : I) : ∃ s : ℕ, Nat.card E.1 = p ^ s ∧ ringKrullDim (SymDual p E.1) = s := by
    obtain ⟨s, h, i⟩ := D (u E) (v E)
    refine ⟨s, h, ?_⟩
    rw [ringKrullDim_eq_of_ringEquiv (SymmetricAlgebra.equivMvPolynomial (finBasis (ZMod p) (DualGroup p E.1))).toRingEquiv,
      MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, Nat.card_fin, i, zero_add]
  have z (E : I) := j.trans _ _ (RingHom.isIntegral_of_surjective (Pi.evalRingHom (fun E : I => SymDual p E.1) E) (Function.surjective_eval E))
  refine (iSup_le fun l => ?_).antisymm ?_
  · obtain ⟨Q, h⟩ := j.comap_surjective Subtype.val_injective l.head
    obtain ⟨E, q, i⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq Q
    let := ((Pi.evalRingHom (fun E : I => SymDual p E.1) E).comp (algebraMap (limitRing p G) _)).toAlgebra
    have : Algebra.IsIntegral (limitRing p G) (SymDual p E.1) := ⟨z E⟩
    have : q.asIdeal.LiesOver l.head.asIdeal := ⟨by rw [← h, ← i]; rfl⟩
    obtain ⟨L, h, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l q.asIdeal
    obtain ⟨s, i, k⟩ := y E
    rw [← h]
    exact (le_iSup (fun L : LTSeries _ => (L.length : WithBot ℕ∞)) L).trans (k.trans_le (by exact_mod_cast c _ s E.2 i))
  · obtain ⟨s, i, k⟩ := y ⟨E, a⟩
    rw [← Nat.pow_right_injective (Fact.out : p.Prime).two_le (i.symm.trans b), ← k]
    let := ((Pi.evalRingHom (fun E : I => SymDual p E.1) ⟨E, a⟩).comp (algebraMap (limitRing p G) _)).toAlgebra
    refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap (limitRing p G) _)) fun I J h => ?_
    obtain ⟨h, x, i, j⟩ := SetLike.lt_iff_le_and_exists.1 (show I.asIdeal < J.asIdeal from h)
    exact Ideal.comap_lt_comap_of_integral_mem_sdiff h ⟨i, j⟩ (z ⟨E, a⟩ x)
