import OMAStatements.S_mo_448747

namespace O270M448747

open MvPolynomial OMA.S_mo_448747 Finset

variable {N : ℕ}

lemma inj (R : Type) [CommRing R] : Function.Injective (chernEval R N) := fun a b h =>
  esymmAlgHom_injective R (σ := Fin N) (by simp)
    (Subtype.ext ((esymmAlgHom_apply _).trans (h.trans (esymmAlgHom_apply _).symm)))

lemma ex1 (R : Type) [CommRing R] (f : MvPolynomial (Fin N) R) (hf : f.IsSymmetric) :
    ∃! Q, chernEval R N Q = f := by
  obtain ⟨Q, hQ⟩ := esymmAlgHom_surjective R (σ := Fin N) (n := N) (by simp) ⟨f, hf⟩
  have h : chernEval R N Q = f := (esymmAlgHom_apply _).symm.trans (congrArg Subtype.val hQ)
  exact ⟨Q, h, fun _ h' => inj R (h'.trans h.symm)⟩

lemma tps (R : Type) [CommRing R] (p : ℕ) (f : MvPolynomial (Fin N) R) (hf : f.IsSymmetric) :
    (totalPower R p N f).IsSymmetric := fun e => by
  have : (rename e).comp (totalPower R p N) = (totalPower R p N).comp (rename e) := by
    ext1; simp [totalPower]
  exact (DFunLike.congr_fun this f).trans (congrArg (totalPower R p N) (hf e))

lemma cc0 {M : ℕ} (g : Fin M → MvPolynomial (Fin N) ℤ) (hg : ∀ j, constantCoeff (g j) = 0)
    (f : MvPolynomial (Fin M) ℤ) : constantCoeff (aeval g f) = constantCoeff f := by
  exact (map_aeval g constantCoeff f).trans (by simp [hg])

lemma cce (n : ℕ) (hn : 0 < n) : constantCoeff (esymm (Fin N) ℤ n) = 0 := by
  simp only [esymm, map_sum, map_prod, constantCoeff_X, prod_const]
  exact sum_eq_zero fun t ht => by rw [(mem_powersetCard.1 ht).2, zero_pow hn.ne']

lemma key (g : MvPolynomial (Fin N) ℤ → MvPolynomial (Fin N) ℤ)
    (hg : ∀ f, f.IsSymmetric → chernEval ℤ N (g f) = f)
    (φ : MvPolynomial (Fin N) ℤ →ₐ[ℤ] MvPolynomial (Fin N) ℤ)
    (hs : ∀ f : MvPolynomial (Fin N) ℤ, f.IsSymmetric → (φ f).IsSymmetric)
    (hc : ∀ f, constantCoeff (φ f) = constantCoeff f) (j : Fin N) (n : ℕ) (hn : 0 < n) :
    constantCoeff (pderiv j (g (φ (psum (Fin N) ℤ n)))) =
      (-1) ^ (n + 1) * n * constantCoeff (pderiv j (g (φ (esymm (Fin N) ℤ n)))) := by
  have se := fun n => hs _ (esymm_isSymmetric (Fin N) ℤ n)
  have sp := fun n => hs _ (psum_isSymmetric (Fin N) ℤ n)
  have c0 : ∀ f, (φ f).IsSymmetric → constantCoeff (g (φ f)) = constantCoeff f := fun f h =>
    (cc0 (fun a : Fin N => esymm (Fin N) ℤ (a + 1)) (fun _ => cce _ (by omega)) _).symm.trans
      ((congrArg constantCoeff (hg _ h)).trans (hc f))
  have h : g (φ (psum (Fin N) ℤ n)) = (-1) ^ (n + 1) * n * g (φ (esymm (Fin N) ℤ n)) -
      ∑ a ∈ antidiagonal n with a.1 ∈ Set.Ioo 0 n,
        (-1) ^ a.1 * g (φ (esymm (Fin N) ℤ a.1)) * g (φ (psum (Fin N) ℤ a.2)) := by
    apply inj ℤ
    simp only [map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast, hg _ (se _),
      hg _ (sp _)]
    rw [psum_eq_mul_esymm_sub_sum (Fin N) ℤ n hn]
    simp
  rw [h, map_sub, map_sub, map_sum, map_sum, sum_eq_zero, sub_zero]
  · simp
  · intro a ha
    simp only [mem_filter, HasAntidiagonal.mem_antidiagonal, Set.mem_Ioo] at ha
    have : constantCoeff (psum (Fin N) ℤ a.2) = 0 := by simp [psum, show a.2 ≠ 0 by omega]
    simp [c0 _ (se _), c0 _ (sp _), cce a.1 ha.2.1, this]

end O270M448747

open O270M448747 MvPolynomial OMA.S_mo_448747 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_448747.main := by
  intro p N i k hp hi j hj
  obtain ⟨d, rfl⟩ : ∃ d, p = d + 1 := ⟨p - 1, by omega⟩
  obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hj ⊢
  have se := esymm_isSymmetric (Fin N) ℤ
  have sp := psum_isSymmetric (Fin N) ℤ
  have st := tps (N := N) ℤ (d + 1)
  choose! g hg using fun (f : MvPolynomial (Fin N) ℤ) hf => (ex1 ℤ f hf).exists
  have dS : ∀ n, 0 < n → constantCoeff (pderiv j (g (psum (Fin N) ℤ n))) =
      (-1) ^ (n + 1) * n * if (j : ℕ) + 1 = n then 1 else 0 := by
    intro n hn
    refine (key g hg (AlgHom.id ℤ _) (fun _ h => h) (fun _ => rfl) j n hn).trans (congrArg _ ?_)
    have : g (esymm (Fin N) ℤ n) = if h : n - 1 < N then X ⟨n - 1, h⟩ else 0 := by
      apply inj ℤ
      rw [hg _ (se n)]
      split_ifs
      · simp [chernEval, Nat.sub_add_cancel hn]
      · simp [esymm, powersetCard_eq_empty.2 (show #(univ : Finset (Fin N)) < n by simp; omega)]
    rw [AlgHom.id_apply, this]
    split_ifs <;> simp [pderiv_X, Pi.single_apply, Fin.ext_iff] <;> omega
  have hv : (a + 1 : ℤ) * constantCoeff (pderiv j (g (totalPower ℤ (d + 1) N
      (esymm (Fin N) ℤ (a + 1))))) = (-1) ^ (k * d) * (a + 1).choose k * (a + 1 + k * d : ℕ) := by
    have h1 := key g hg (totalPower ℤ (d + 1) N) st (cc0 _ (by simp)) j (a + 1) a.succ_pos
    have tp : g (totalPower ℤ (d + 1) N (psum (Fin N) ℤ (a + 1))) = ∑ m ∈ range (a + 2),
        ((a + 1).choose m : MvPolynomial (Fin N) ℤ) * g (psum (Fin N) ℤ (a + 1 + m * d)) := by
      apply inj ℤ
      simp only [hg _ (st _ (sp _)), map_sum, map_mul, map_natCast, hg _ (sp _)]
      simp only [psum, totalPower, map_sum, map_pow, aeval_X, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [show (X x + X x ^ (d + 1) : MvPolynomial (Fin N) ℤ) = (X x ^ d + 1) * X x by ring,
        mul_pow, add_pow, sum_mul]
      exact sum_congr rfl fun m _ => by ring
    have e : ∀ m, (j : ℕ) + 1 = a + 1 + m * d ↔ k = m := fun m => by
      rw [hj, Nat.add_left_cancel_iff, Nat.mul_left_inj (by omega)]
    simp [tp, dS _ (show 0 < a + 1 + _ by omega), e] at h1
    rw [ite_eq_left_iff.2 fun h => by simp [Nat.choose_eq_zero_of_lt (show a + 1 < k by omega)]] at h1
    apply mul_left_cancel₀ (pow_ne_zero (a + 2) (show (-1 : ℤ) ≠ 0 by decide))
    push_cast at h1 ⊢
    linear_combination -h1
  have H : ∀ Q : MvPolynomial (Fin N) ℤ, Q.coeff (Finsupp.single j 1) =
      constantCoeff (pderiv j Q) := fun Q => by simp [constantCoeff_eq, coeff_pderiv]
  refine ⟨ex1 ℤ _ (st _ (se _)), fun Q hQ => ?_,
    fun _ => ex1 _ _ (tps _ _ _ (esymm_isSymmetric _ _ _)), fun hpr Q hQ => ?_⟩
  · rw [H, inj ℤ (hQ.trans (hg _ (st _ (se _))).symm)]
    exact_mod_cast hv
  · obtain ⟨t, ht, ht'⟩ : ∃ t, (a + 1) * t = k * (a + 1).choose k ∧
        (a + 1).choose k = a.choose k + t := by
      cases k
      · exact ⟨0, by simp⟩
      · exact ⟨_, (Nat.add_one_mul_choose_eq a _).trans (mul_comm _ _),
          (Nat.choose_succ_succ' a _).trans (add_comm _ _)⟩
    have hc : constantCoeff (pderiv j (g (totalPower ℤ (d + 1) N (esymm (Fin N) ℤ (a + 1))))) =
        (-1) ^ (k * d) * (a.choose k + (d + 1) * t) := by
      apply mul_left_cancel₀ (show (a + 1 : ℤ) ≠ 0 by positivity)
      have h1 : (a + 1 : ℤ) * t = k * (a + 1).choose k := by exact_mod_cast ht
      have h2 : ((a + 1).choose k : ℤ) = a.choose k + t := by exact_mod_cast ht'
      push_cast at hv
      linear_combination hv - (-1) ^ (k * d) * d * h1 + (-1) ^ (k * d) * (a + 1) * h2
    have := Fact.mk hpr
    have s1 : (-1 : ZMod (d + 1)) ^ d = 1 :=
      ZMod.pow_card_sub_one_eq_one (neg_ne_zero.2 one_ne_zero)
    have s2 : (d : ZMod (d + 1)) + 1 = 0 := by exact_mod_cast ZMod.natCast_self (d + 1)
    have m := congrArg (map (Int.castRingHom (ZMod (d + 1)))) (hg _ (st _ (se (a + 1))))
    change map _ (bind₁ _ _) = map _ (bind₁ _ _) at m
    rw [map_bind₁, map_bind₁] at m
    simp only [map_add, map_pow, map_X, map_esymm] at m
    rw [inj (ZMod (d + 1)) (hQ.trans m.symm), coeff_map, H, hc]
    simp [pow_mul', s1, s2]
