import OMAStatements.S_mo_269680

-- L expands coefficients of a product with a polynomial. K splits the recurrence at Q.natDegree - m into the reflected series product and the reflected numerator.
-- Uniqueness, the value at infinity and the functional equation all follow from V and the unit U.
open OMA.S_mo_269680 Polynomial Finset
variable {R : Type} [CommRing R]

lemma L (p : R[X]) (G : PowerSeries R) {d} (h : p.natDegree ≤ d) (m) : PowerSeries.coeff m (G * (p : PowerSeries R)) = ∑ j ∈ range (d + 1), p.coeff j * if j ≤ m then PowerSeries.coeff (m - j) G else 0 := by
  have := congrArg (fun q : R[X] => PowerSeries.coeff m (G * (q : PowerSeries R))) (p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h))
  simp only [← coeToPowerSeries.ringHom_apply, map_sum, mul_sum] at this
  simpa [mul_left_comm G, PowerSeries.coeff_X_pow_mul', mul_comm G] using this

theorem OMA.solution : type_of% @OMA.S_mo_269680.main := by
  refine fun R _ => ⟨fun F P Q h => ?_, fun F P Q S W h k => ?_, fun s u N h => ⟨?_, ?_⟩⟩
  · have z : PowerSeries.coeff 0 F = 0 := by simp [h.zero]
    have D n := (coeff_coe ..).symm.trans ((congrArg (PowerSeries.coeff n) h.eq.symm).trans (L Q F le_rfl n))
    have K (b : ℤ → R) (c : ∀ n : ℕ, 1 ≤ n → b n = PowerSeries.coeff n F) (m : ℕ) : ∑ j ∈ range (Q.natDegree + 1), Q.coeff j * b (Q.natDegree - m - j) =
        PowerSeries.coeff m (PowerSeries.mk (fun m : ℕ => b (-m)) * (Q.reflect Q.natDegree : PowerSeries R)) + (P.reflect Q.natDegree).coeff m := by
      have e : (P.reflect Q.natDegree).coeff m = ∑ j ∈ range (Q.natDegree + 1), Q.coeff j * if j + m ≤ Q.natDegree then PowerSeries.coeff (Q.natDegree - m - j) F else 0 := by
        rw [coeff_reflect]
        by_cases e : m ≤ Q.natDegree
        · rw [revAt_le e, D]
          exact sum_congr rfl fun j _ => by congr 2; exact propext (by omega)
        · rw [revAt_eq_self_of_lt (by omega), coeff_eq_zero_of_natDegree_lt (by have := h.deg; omega)]
          exact (sum_eq_zero fun j _ => by rw [if_neg (by omega), mul_zero]).symm
      rw [L (Q.reflect Q.natDegree) _ (d := Q.natDegree) (by simpa using Q.natDegree_reflect_le (N := Q.natDegree)), e]
      refine Eq.trans ?_ (congrArg (· + _) (sum_range_reflect _ _))
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j i => ?_
      rw [mem_range] at i
      rw [coeff_reflect, revAt_le (by omega), show Q.natDegree - (Q.natDegree + 1 - 1 - j) = j by omega, ← mul_add, PowerSeries.coeff_mk]
      congr 1
      split_ifs with u v
      · rw [show Q.natDegree - m - j = 0 by omega, z, add_zero]
        congr 1; omega
      · rw [add_zero]
        congr 1; omega
      · rw [zero_add, ← c _ (by omega)]
        congr 1; omega
      · omega
    have U : IsUnit (Q.reflect Q.natDegree : PowerSeries R) := by
      simpa [PowerSeries.isUnit_iff_constantCoeff, coeff_reflect] using h.unit
    have V b (c : Extends Q F b) : PowerSeries.mk (fun m : ℕ => b (-m)) * (Q.reflect Q.natDegree : PowerSeries R) = -(P.reflect Q.natDegree : PowerSeries R) := by
      ext m
      simpa [eq_neg_iff_add_eq_zero] using (K b c.1 m).symm.trans (c.2 _)
    have ⟨v, w⟩ := U.exists_left_inv
    let b (n : ℤ) := if 0 < n then PowerSeries.coeff n.toNat F else PowerSeries.coeff (-n).toNat (-(P.reflect Q.natDegree : PowerSeries R) * v)
    have c (n : ℕ) (h : 1 ≤ n) : b n = PowerSeries.coeff n F := by simp [b]; omega
    have B : Rec Q b := by
      intro n
      by_cases i : n ≤ Q.natDegree
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = Q.natDegree - m := ⟨(Q.natDegree - n).toNat, by omega⟩
        rw [K b c, show PowerSeries.mk (fun m : ℕ => b (-m)) = -(P.reflect Q.natDegree : PowerSeries R) * v by ext; simp [b], mul_assoc, w]
        simp
      · lift n to ℕ using by omega
        rw [← coeff_eq_zero_of_natDegree_lt (p := P) (n := n) (by have := h.deg; omega), D]
        refine sum_congr rfl fun j i => ?_
        rw [mem_range] at i
        rw [if_pos (by omega), ← c _ (by omega), Nat.cast_sub (by omega)]
    refine ⟨⟨b, ⟨c, B⟩, fun a e => funext fun n => ?_⟩, fun b c => ⟨?_, V b c, ?_⟩⟩
    · by_cases i : 0 < n
      · lift n to ℕ using i.le
        rw [e.1 n (by omega), c n (by omega)]
      · have := congrArg (PowerSeries.coeff (-n).toNat) (U.mul_left_inj.1 ((V a e).trans (V b ⟨c, B⟩).symm))
        simpa [show -max (-n) 0 = n by omega] using this
    · have := congrArg (PowerSeries.coeff 0) (V b c)
      simp [coeff_reflect] at this
      simp [this]
    · rw [← neg_inj, ← V b c, ← neg_mul, U.mul_left_inj, PowerSeries.ext_iff]
      refine ⟨fun k => ⟨by simpa [h.zero] using (k 0).symm, fun n i => by simpa [c.1 n i] using (k n).symm⟩, fun ⟨a, i⟩ n => ?_⟩
      cases n with
      | zero => simp [h.zero, a]
      | succ n => simpa [← c.1] using (i (n + 1) (by simp)).symm
  · have e : P * W = Q * S := coe_injective R (by rw [Polynomial.coe_mul, Polynomial.coe_mul, ← h.eq, ← k.eq]; ring)
    have := congrArg (coeff · (Q.natDegree + W.natDegree)) e
    rwa [coeff_mul_add_eq_of_natDegree_le h.deg le_rfl, coeff_mul_add_eq_of_natDegree_le le_rfl k.deg, mul_comm (Q.coeff _)] at this
  · rw [coeff_zero_prod]
    exact prod_eq_one fun i j => by simp [(Nat.pos_iff_ne_zero.1 (h i j)).symm]
  · cases subsingleton_or_nontrivial R
    · exact isUnit_of_subsingleton _
    have : IsUnit (∏ i ∈ s, (1 - C (u i : R) * X ^ N i).leadingCoeff) := (IsUnit.prod_iff ..).2 fun i j => by
      rw [leadingCoeff_sub_of_degree_lt' (by rw [degree_one, degree_C_mul_X_pow _ (u i).ne_zero]; exact_mod_cast h i j), leadingCoeff_C_mul_X_pow]
      exact (u i).isUnit.neg
    rwa [leadingCoeff_prod' _ _ this.ne_zero]
