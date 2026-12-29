import OMAStatements.S_mo_172649_c2

namespace OMA.P_mo_172649_c2

universe u

variable {R : Type u} [CommRing R]

/-! ### Working with Cauchy sequences -/

lemma exists_rep (I : Ideal R) (x : AdicCompletion I R) :
    ∃ f : ℕ → R, (∀ n, f (n + 1) - f n ∈ I ^ n) ∧
      ∀ n, AdicCompletion.evalₐ I n x = Ideal.Quotient.mk (I ^ n) (f n) := by
  choose f hf using fun n => Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  refine ⟨f, fun n => ?_, fun n => (hf n).symm⟩
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective I R x
  have h1 := hf n
  have h2 := hf (n + 1)
  rw [AdicCompletion.evalₐ_mk, Ideal.Quotient.eq] at h1 h2
  have h3 : s (n + 1) - s n ∈ I ^ n := by
    have := s.2 (Nat.le_succ n)
    rw [SModEq.sub_mem] at this
    have h4 : (s.1 n - s.1 (n+1)) ∈ I ^ n := by simpa using this
    have := neg_mem h4
    rwa [neg_sub] at this
  have h2' := Ideal.pow_le_pow_right (Nat.le_succ n) h2
  have : f (n + 1) - f n = (f (n+1) - s (n+1)) + (s (n+1) - s n) - (f n - s n) := by ring
  rw [this]
  exact sub_mem (add_mem h2' h3) h1

lemma exists_elt (I : Ideal R) (f : ℕ → R) (hf : ∀ n, f (n + 1) - f n ∈ I ^ n) :
    ∃ x : AdicCompletion I R,
      ∀ n, AdicCompletion.evalₐ I n x = Ideal.Quotient.mk (I ^ n) (f n) := by
  refine ⟨AdicCompletion.mk I R (AdicCompletion.AdicCauchySequence.mk I R f fun n => ?_),
    fun n => ?_⟩
  · rw [SModEq.sub_mem]
    have := neg_mem (hf n)
    rw [neg_sub] at this
    simpa using this
  · rw [AdicCompletion.evalₐ_mk]; rfl

lemma rep_sub (I : Ideal R) {f : ℕ → R} (hf : ∀ n, f (n + 1) - f n ∈ I ^ n) (n k : ℕ) :
    f (n + k) - f n ∈ I ^ n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Ideal.pow_le_pow_right (Nat.le_add_right n k) (hf (n + k))
    have := add_mem h ih
    rwa [sub_add_sub_cancel] at this

/-! ### Bezout domains -/

section bez
variable [IsDomain R] [IsBezout R]

lemma ex_gcd (x u : R) : ∃ d x' u', x = d * x' ∧ u = d * u' ∧ IsCoprime x' u' := by
  by_cases h0 : x = 0 ∧ u = 0
  · exact ⟨0, 1, 0, by simp [h0.1], by simp [h0.2], isCoprime_one_left⟩
  obtain ⟨d, hd⟩ := (IsBezout.span_pair_isPrincipal x u).principal
  have hx : x ∈ Ideal.span {d} := by
    have : x ∈ Ideal.span {x, u} := Ideal.subset_span (by simp)
    rw [hd] at this; exact this
  have hu : u ∈ Ideal.span {d} := by
    have : u ∈ Ideal.span {x, u} := Ideal.subset_span (by simp)
    rw [hd] at this; exact this
  have hdd : d ∈ Ideal.span {x, u} := by
    rw [hd]; exact Submodule.mem_span_singleton_self d
  obtain ⟨x', rfl⟩ := Ideal.mem_span_singleton'.1 hx
  obtain ⟨u', rfl⟩ := Ideal.mem_span_singleton'.1 hu
  obtain ⟨p, q, hpq⟩ := Ideal.mem_span_pair.1 hdd
  have hd0 : d ≠ 0 := by
    rintro rfl; exact h0 (by simp)
  refine ⟨d, x', u', mul_comm _ _, mul_comm _ _, p, q, ?_⟩
  apply mul_right_cancel₀ hd0
  linear_combination hpq

lemma mem_mul_ex {J K : Ideal R} {x : R} (hx : x ∈ J * K) : ∃ j ∈ J, ∃ k ∈ K, x = j * k := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm n hn => exact ⟨m, hm, n, hn, rfl⟩
  | add x _ y _ h1 h2 =>
    obtain ⟨j1, hj1, k1, hk1, rfl⟩ := h1
    obtain ⟨j2, hj2, k2, hk2, rfl⟩ := h2
    obtain ⟨j, a1, a2, rfl, rfl, p, q, h⟩ := ex_gcd j1 j2
    obtain ⟨k, b1, b2, rfl, rfl, r, s, h'⟩ := ex_gcd k1 k2
    refine ⟨j, ?_, k * (a1 * b1 + a2 * b2), ?_, by ring⟩
    · have : j = p * (j * a1) + q * (j * a2) := by linear_combination (-j) * h
      rw [this]; exact add_mem (J.mul_mem_left _ hj1) (J.mul_mem_left _ hj2)
    · have : k * (a1 * b1 + a2 * b2) = a1 * (k * b1) + a2 * (k * b2) := by ring
      rw [this]; exact add_mem (K.mul_mem_left _ hk1) (K.mul_mem_left _ hk2)

omit [IsDomain R] [IsBezout R] in
lemma comax {I : Ideal R} {s i : R} (h : IsCoprime s i) (hi : i ∈ I.radical) (L : ℕ) :
    ∃ α, ∃ β ∈ I ^ L, α * s + β = 1 := by
  obtain ⟨k, hk⟩ := hi
  obtain ⟨p, q, hpq⟩ := (h.pow_right (n := k * L))
  refine ⟨p, q * i ^ (k * L), ?_, hpq⟩
  rw [pow_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hk L)

variable {I : Ideal R} (hP : I.radical.IsPrime)
include hP

lemma LA {s x : R} {n : ℕ} (hs : s ∉ I.radical) (h : s * x ∈ I ^ (n + 1)) : x ∈ I ^ n := by
  rw [pow_succ] at h
  obtain ⟨z, hz, i, hi, hzi⟩ := mem_mul_ex h
  obtain ⟨d, s', i', rfl, rfl, hc⟩ := ex_gcd s i
  have hd : d ∉ I.radical := fun hd => hs (Ideal.mul_mem_right _ _ hd)
  have hd0 : d ≠ 0 := by rintro rfl; exact hd (zero_mem _)
  have hi' : i' ∈ I.radical := (hP.mem_or_mem (Ideal.le_radical hi)).resolve_left hd
  obtain ⟨α, β, hβ, hab⟩ := comax hc hi' n
  have e : s' * x = z * i' := by
    apply mul_left_cancel₀ hd0
    linear_combination hzi
  have : x = (α * i') * z + x * β := by linear_combination (-x) * hab + α * e
  rw [this]
  exact add_mem (Ideal.mul_mem_left _ _ hz) (Ideal.mul_mem_left _ _ hβ)

lemma L3 {d x' u' : R} {n : ℕ} (hc : IsCoprime x' u') (hx : d * x' ∉ I ^ n)
    (hu : d * u' ∈ I ^ (n + 1)) : x' ∉ I.radical ∧ u' ∈ I.radical := by
  have hu' : u' ∈ I.radical := by
    by_contra h
    rw [mul_comm] at hu
    exact hx (Ideal.mul_mem_right _ _ (LA hP h hu))
  refine ⟨fun h => hP.ne_top ?_, hu'⟩
  obtain ⟨p, q, hpq⟩ := hc
  rw [Ideal.eq_top_iff_one, ← hpq]
  exact add_mem (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ hu')

lemma L4 {x y : R} {n m : ℕ} (h : x * y ∈ I ^ (n + 1 + (m + 1))) (hx : x ∉ I ^ n)
    (hy : y ∉ I ^ m) : False := by
  rw [pow_add] at h
  obtain ⟨u, hu, v, hv, huv⟩ := mem_mul_ex h
  obtain ⟨d, x', u', rfl, rfl, hc⟩ := ex_gcd x u
  obtain ⟨e, y', v', rfl, rfl, hc'⟩ := ex_gcd y v
  have h1 := L3 hP hc hx hu
  have h2 := L3 hP hc' hy hv
  have hd0 : d ≠ 0 := by rintro rfl; exact hx (by simp)
  have he0 : e ≠ 0 := by rintro rfl; exact hy (by simp)
  have e1 : x' * y' = u' * v' := by
    apply mul_left_cancel₀ (mul_ne_zero hd0 he0)
    linear_combination huv
  have : x' * y' ∈ I.radical := by rw [e1]; exact Ideal.mul_mem_right _ _ h1.2
  exact (hP.mem_or_mem this).elim h1.1 h2.1

lemma L5 {x u : R} {n j : ℕ} (hx : x ∉ I ^ n) (hu : u ∈ I ^ (n + 1 + (j + 1))) (L : ℕ) :
    ∃ w ∈ I ^ j, u - x * w ∈ I ^ L := by
  rw [pow_add] at hu
  obtain ⟨a, ha, v, hv, rfl⟩ := mem_mul_ex hu
  obtain ⟨d, x', u', rfl, rfl, hc⟩ := ex_gcd x a
  have h1 := L3 hP hc hx ha
  obtain ⟨h, x'', v', rfl, rfl, hc'⟩ := ex_gcd x' v
  have hh : h ∉ I.radical := fun hd => h1.1 (Ideal.mul_mem_right _ _ hd)
  have hv' : v' ∈ I ^ j := LA hP hh hv
  have hv'' : v' ∈ I.radical :=
    (hP.mem_or_mem (Ideal.le_radical (Ideal.pow_le_self (Nat.succ_ne_zero j) hv))).resolve_left hh
  obtain ⟨α, β, hβ, hab⟩ := comax hc' hv'' L
  refine ⟨α * u' * v', Ideal.mul_mem_left _ _ hv', ?_⟩
  have : d * u' * (h * v') - d * (h * x'') * (α * u' * v') = (d * u' * (h * v')) * β := by
    linear_combination (-(d * u' * (h * v'))) * hab
  rw [this]
  exact Ideal.mul_mem_left _ _ hβ

/-- Every nonzero element of the completion is associated to the image of an element of `R`. -/
lemma assoc_of (f : AdicCompletion I R) :
    ∃ x : R, ∃ V : AdicCompletion I R, IsUnit V ∧ f = algebraMap R _ x * V := by
  by_cases hf0 : f = 0
  · exact ⟨0, 1, isUnit_one, by simp [hf0]⟩
  obtain ⟨F, hF, hfF⟩ := exists_rep I f
  have : ∃ n, F n ∉ I ^ n := by
    by_contra hcon
    push Not at hcon
    apply hf0
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [hfF, map_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact hcon n
  obtain ⟨n, hn⟩ := this
  set N := n + 3 with hN
  have hx : F N ∉ I ^ n := fun h => hn (by
    have := sub_mem h (rep_sub I hF n 3)
    rwa [hN, sub_sub_cancel] at this)
  have step : ∀ k W, F (N + k) - F N * W ∈ I ^ (N + k) →
      ∃ W', W' - W ∈ I ^ (k + 1) ∧ F (N + (k + 1)) - F N * W' ∈ I ^ (N + (k + 1)) := by
    intro k W hW
    have h1 : F (N + (k + 1)) - F N * W ∈ I ^ (n + 1 + ((k + 1) + 1)) := by
      have := add_mem (hF (N + k)) hW
      rw [sub_add_sub_cancel] at this
      convert this using 2
      all_goals first | rfl | omega
    obtain ⟨w, hw, hw'⟩ := L5 hP hx h1 (N + (k + 1))
    refine ⟨W + w, by simpa using hw, ?_⟩
    convert hw' using 1
    ring
  choose! st hst1 hst2 using step
  let V : ℕ → R := fun k => Nat.rec 1 (fun k W => st k W) k
  have hV0 : V 0 = 1 := rfl
  have hVs : ∀ k, V (k + 1) = st k (V k) := fun k => rfl
  have hVi : ∀ k, F (N + k) - F N * V k ∈ I ^ (N + k) := by
    intro k
    induction k with
    | zero => simp [hV0]
    | succ k ih => rw [hVs]; exact hst2 k _ ih
  have hVc : ∀ k, V (k + 1) - V k ∈ I ^ (k + 1) := fun k => by
    rw [hVs]; exact hst1 k _ (hVi k)
  have hVc' : ∀ k, V (k + 1) - V k ∈ I ^ k := fun k =>
    Ideal.pow_le_pow_right (Nat.le_succ k) (hVc k)
  have hV1 : ∀ k, 1 - V k ∈ I := by
    intro k
    induction k with
    | zero => simp [hV0]
    | succ k ih =>
      have := sub_mem ih (Ideal.pow_le_self (Nat.succ_ne_zero k) (hVc k))
      convert this using 1
      ring
  have hU : ∀ k, ∃ U, 1 - V k * U ∈ I ^ k := by
    intro k
    obtain ⟨U, hU⟩ := sub_dvd_pow_sub_pow 1 (1 - V k) k
    refine ⟨U, ?_⟩
    have : 1 - V k * U = (1 - V k) ^ k := by
      rw [one_pow, sub_sub_cancel] at hU
      linear_combination hU
    rw [this]
    exact Ideal.pow_mem_pow (hV1 k) k
  choose U hU using hU
  have hUc : ∀ k, U (k + 1) - U k ∈ I ^ k := by
    intro k
    have h1 := hU k
    have h2 := Ideal.pow_le_pow_right (Nat.le_succ k) (hU (k + 1))
    have h3 := hVc' k
    have : U (k + 1) - U k = U (k+1) * (1 - V k * U k) - U k * (1 - V (k+1) * U (k+1))
        - (U k * U (k+1)) * (V (k+1) - V k) := by ring
    rw [this]
    exact sub_mem (sub_mem (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2))
      (Ideal.mul_mem_left _ _ h3)
  obtain ⟨v, hv⟩ := exists_elt I V hVc'
  obtain ⟨u, hu⟩ := exists_elt I U hUc
  refine ⟨F N, v, IsUnit.of_mul_eq_one u ?_, ?_⟩
  · apply AdicCompletion.ext_evalₐ
    intro k
    rw [map_mul, hv, hu, map_one, ← map_mul, eq_comm, ← map_one (Ideal.Quotient.mk (I ^ k)),
      Ideal.Quotient.eq]
    exact hU k
  · apply AdicCompletion.ext_evalₐ
    intro k
    rw [map_mul, hv, hfF, AlgHom.commutes, Ideal.Quotient.algebraMap_eq, ← map_mul,
      Ideal.Quotient.eq]
    have h1 := Ideal.pow_le_pow_right (Nat.le_add_left k N) (hVi k)
    have h2 := rep_sub I hF k N
    rw [add_comm k N] at h2
    have := sub_mem h1 h2
    convert this using 1
    ring

lemma isDomain_of : IsDomain (AdicCompletion I R) := by
  have hnt : Nontrivial (AdicCompletion I R) := by
    refine ⟨0, 1, fun h => ?_⟩
    have := congrArg (AdicCompletion.evalₐ I 1) h
    rw [map_zero, map_one, eq_comm, ← map_one (Ideal.Quotient.mk (I ^ 1)),
      Ideal.Quotient.eq_zero_iff_mem, pow_one] at this
    exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.le_radical this))
  have hnz : NoZeroDivisors (AdicCompletion I R) := by
    refine ⟨fun {f g} hfg => ?_⟩
    obtain ⟨F, hF, hfF⟩ := exists_rep I f
    obtain ⟨G, hG, hgG⟩ := exists_rep I g
    by_contra hcon
    push Not at hcon
    have key : ∀ (f : AdicCompletion I R) (F : ℕ → R), f ≠ 0 →
        (∀ n, AdicCompletion.evalₐ I n f = Ideal.Quotient.mk (I ^ n) (F n)) →
        ∃ n, F n ∉ I ^ n := by
      intro f F hf h
      by_contra hcon
      push Not at hcon
      apply hf
      apply AdicCompletion.ext_evalₐ
      intro n
      rw [h, map_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact hcon n
    obtain ⟨n, hn⟩ := key f F hcon.1 hfF
    obtain ⟨m, hm⟩ := key g G hcon.2 hgG
    have h1 := congrArg (AdicCompletion.evalₐ I (n + 1 + (m + 1))) hfg
    rw [map_mul, hfF, hgG, map_zero, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at h1
    refine L4 hP h1 (fun h => hn ?_) (fun h => hm ?_)
    · have := rep_sub I hF n (1 + (m + 1))
      rw [show n + (1 + (m + 1)) = n + 1 + (m + 1) by ring] at this
      have := sub_mem h this
      rwa [sub_sub_cancel] at this
    · have := rep_sub I hG m (n + 1 + 1)
      rw [show m + (n + 1 + 1) = n + 1 + (m + 1) by ring] at this
      have := sub_mem h this
      rwa [sub_sub_cancel] at this
  exact NoZeroDivisors.to_isDomain _

lemma isBezout_of : IsBezout (AdicCompletion I R) := by
  rw [IsBezout.iff_span_pair_isPrincipal]
  intro f g
  obtain ⟨x, V, hV, rfl⟩ := assoc_of hP f
  obtain ⟨y, W, hW, rfl⟩ := assoc_of hP g
  obtain ⟨d, x', y', rfl, rfl, p, q, hpq⟩ := ex_gcd x y
  obtain ⟨V', hV'⟩ := hV.exists_right_inv
  obtain ⟨W', hW'⟩ := hW.exists_right_inv
  refine ⟨⟨algebraMap R _ d, ?_⟩⟩
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · exact Ideal.mem_span_singleton'.2 ⟨algebraMap R _ x' * V, by rw [map_mul]; ring⟩
    · exact Ideal.mem_span_singleton'.2 ⟨algebraMap R _ y' * W, by rw [map_mul]; ring⟩
  · change Ideal.span _ ≤ _
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_pair]
    refine ⟨algebraMap R _ p * V', algebraMap R _ q * W', ?_⟩
    have h := congrArg (algebraMap R (AdicCompletion I R)) hpq
    simp only [map_mul, map_add, map_one] at h ⊢
    linear_combination (algebraMap R (AdicCompletion I R) d) * h +
      (algebraMap R (AdicCompletion I R) p * algebraMap R (AdicCompletion I R) d *
        algebraMap R (AdicCompletion I R) x') * hV' +
      (algebraMap R (AdicCompletion I R) q * algebraMap R (AdicCompletion I R) d *
        algebraMap R (AdicCompletion I R) y') * hW'

end bez

/-! ### The converse -/

section conv
variable [IsDomain R] [IsBezout R]

lemma LC {I P : Ideal R} (hP : P.IsPrime) {x d y' : R} (haI : x * (d * y') ∈ I)
    (hIP : I ≤ P) (hx : x ∉ P) (hd : d ∉ P) (hy : y' ≠ 0) :
    ∃ F : ℕ → R, (∀ n, F (n + 1) - F n ∈ I ^ n) ∧ (∀ n, F n ∉ P) ∧
      ∀ n, ∃ K, (x * (d * y')) ^ (n + 1) ∣ F n * y' ^ K := by
  set a := x * (d * y') with ha
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (zero_mem _)
  have hd0 : d ≠ 0 := by rintro rfl; exact hd (zero_mem _)
  have ha0 : a ≠ 0 := mul_ne_zero hx0 (mul_ne_zero hd0 hy)
  have hyP : y' ∈ P :=
    (hP.mem_or_mem ((hP.mem_or_mem (hIP haI)).resolve_left hx)).resolve_left hd
  have H : ∀ k : ℕ, ∃ e c w q : R, e = 1 - q * w ∧ a ∣ e * y' ^ (2 ^ (k + 1)) ∧
      a * w = c * y' ^ (2 ^ (k + 1)) ∧ e ∉ P := by
    intro k
    obtain ⟨g, c, w, hg, hw, p, q, hpq⟩ := ex_gcd a (y' ^ (2 ^ (k + 1)))
    have h3 : a * w = c * y' ^ (2 ^ (k + 1)) := by rw [hw]; nth_rewrite 1 [hg]; ring
    refine ⟨p * c, c, w, q, by linear_combination hpq, ⟨p * w, ?_⟩, h3, ?_⟩
    · linear_combination (-p) * h3
    · obtain ⟨E, hE⟩ : ∃ E, 2 ^ (k + 1) = (E + 1) + 1 :=
        ⟨2 ^ (k + 1) - 2, by have : 2 ≤ 2 ^ (k + 1) := by
                               rw [pow_succ]; have := Nat.one_le_two_pow (n := k); omega
                             omega⟩
      have h4 : (x * d) * w = c * y' ^ (E + 1) := by
        apply mul_right_cancel₀ hy
        rw [hE, pow_succ] at h3
        linear_combination h3
      have h5 : (x * d) * w ∈ P := by
        rw [h4, pow_succ]; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hyP)
      have h6 : w ∈ P := (hP.mem_or_mem h5).resolve_left
        fun h => (hP.mem_or_mem h).elim hx hd
      intro h7
      apply hP.ne_top
      rw [Ideal.eq_top_iff_one, ← hpq]
      exact add_mem h7 (Ideal.mul_mem_left _ _ h6)
  choose e c w q he hae haw heP using H
  let f : ℕ → R := fun n => ∏ k ∈ Finset.range n, e k
  have hfs : ∀ n, f (n + 1) = f n * e n := fun n => Finset.prod_range_succ _ _
  have hfa : ∀ n, a ^ n ∣ f n * y' ^ (2 ^ (n + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := mul_dvd_mul ih (hae n)
      rw [pow_succ, hfs]
      convert this using 1
      rw [pow_succ 2 (n + 1), mul_two, pow_add]
      ring
  refine ⟨fun n => f (n + 1), fun n => ?_, fun n => ?_, fun n => ⟨_, hfa (n + 1)⟩⟩
  · have h1 : a ^ n ∣ f (n + 1) * w (n + 1) := by
      obtain ⟨t, ht⟩ := hfa (n + 1)
      refine ⟨c (n + 1) * t, ?_⟩
      apply mul_left_cancel₀ ha0
      linear_combination f (n + 1) * haw (n + 1) + c (n + 1) * ht
    have h2 : f (n + 1) * w (n + 1) ∈ I ^ n :=
      Ideal.mem_of_dvd _ h1 (Ideal.pow_mem_pow haI n)
    have : f (n + 1 + 1) - f (n + 1) = (-q (n + 1)) * (f (n + 1) * w (n + 1)) := by
      rw [hfs (n + 1), he (n + 1)]; ring
    change f (n + 1 + 1) - f (n + 1) ∈ _
    rw [this]
    exact Ideal.mul_mem_left _ _ h2
  · change f (n + 1) ∉ P
    intro h
    obtain ⟨k, -, hk⟩ := (hP.prod_mem_iff).1 h
    exact heP k hk

omit [IsDomain R] [IsBezout R] in
lemma ex_prime {I : Ideal R} {x : R} (hx : x ∉ I.radical) :
    ∃ P : Ideal R, P.IsPrime ∧ I ≤ P ∧ x ∉ P := by
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf] at hx
  push Not at hx
  obtain ⟨P, ⟨h1, h2⟩, h3⟩ := hx
  exact ⟨P, h2, h1, h3⟩

lemma radical_prime (I : Ideal R) (h : IsDomain (AdicCompletion I R)) : I.radical.IsPrime := by
  refine ⟨?_, ?_⟩
  · intro ht
    rw [Ideal.radical_eq_top] at ht
    apply one_ne_zero (α := AdicCompletion I R)
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [map_zero, map_one, ← map_one (Ideal.Quotient.mk (I ^ n)),
      Ideal.Quotient.eq_zero_iff_mem, ht, Ideal.top_pow]
    trivial
  · intro x₀ y₀ hxy
    by_contra hcon
    push Not at hcon
    obtain ⟨k, hk⟩ := hxy
    have hx : x₀ ^ k ∉ I.radical := fun h => hcon.1 (by
      have := Ideal.mem_radical_of_pow_mem h; simpa using this)
    have hy : y₀ ^ k ∉ I.radical := fun h => hcon.2 (by
      have := Ideal.mem_radical_of_pow_mem h; simpa using this)
    rw [mul_pow] at hk
    generalize x₀ ^ k = x at hx hk
    generalize y₀ ^ k = y at hy hk
    obtain ⟨P, hP, hIP, hxP⟩ := ex_prime hx
    obtain ⟨Q, hQ, hIQ, hyQ⟩ := ex_prime hy
    obtain ⟨d, x', y', rfl, rfl, hc⟩ := ex_gcd x y
    have hx0 : x' ≠ 0 := by rintro rfl; exact hxP (by simp)
    have hy0 : y' ≠ 0 := by rintro rfl; exact hyQ (by simp)
    obtain ⟨F, hF1, hF2, hF3⟩ := LC hP hk hIP hxP
      (fun h => hxP (Ideal.mul_mem_right _ _ h)) hy0
    have hk' : d * y' * (d * x') ∈ I := by rwa [mul_comm]
    obtain ⟨G, hG1, hG2, hG3⟩ := LC hQ hk' hIQ hyQ
      (fun h => hyQ (Ideal.mul_mem_right _ _ h)) hx0
    obtain ⟨f, hf⟩ := exists_elt I F hF1
    obtain ⟨g, hg⟩ := exists_elt I G hG1
    have hfg : f * g = 0 := by
      apply AdicCompletion.ext_evalₐ
      intro n
      rw [map_mul, hf, hg, ← map_mul, map_zero, Ideal.Quotient.eq_zero_iff_mem]
      obtain ⟨K, s, hs⟩ := hF3 n
      obtain ⟨L, t, ht⟩ := hG3 n
      obtain ⟨p, q, hpq⟩ := (hc.pow (m := L) (n := K))
      have : F n * G n = (d * x' * (d * y')) ^ (n + 1) * (p * F n * t + q * G n * s) := by
        rw [mul_comm (d * y') (d * x')] at ht
        linear_combination (-(F n * G n)) * hpq + p * F n * ht + q * G n * hs
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (Nat.le_succ n)
        (Ideal.pow_mem_pow hk _))
    rcases mul_eq_zero.1 hfg with h0 | h0
    · have := hf 1
      rw [h0, map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem, pow_one] at this
      exact hF2 1 (hIP this)
    · have := hg 1
      rw [h0, map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem, pow_one] at this
      exact hG2 1 (hIQ this)

end conv

lemma six : ¬ (Ideal.span {(6 : ℤ)}).radical.IsPrime := by
  intro h
  have h6 : (2 : ℤ) * 3 ∈ (Ideal.span {(6 : ℤ)}).radical :=
    Ideal.le_radical (Ideal.mem_span_singleton.2 (by norm_num))
  rcases h.mem_or_mem h6 with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [Ideal.mem_span_singleton] at hk
    have h3 : (3 : ℤ) ∣ 2 ^ k := dvd_trans (by norm_num) hk
    have := Int.prime_three.dvd_of_dvd_pow h3
    norm_num at this
  · rw [Ideal.mem_span_singleton] at hk
    have h3 : (2 : ℤ) ∣ 3 ^ k := dvd_trans (by norm_num) hk
    have := Int.prime_two.dvd_of_dvd_pow h3
    norm_num at this

end OMA.P_mo_172649_c2

open OMA.P_mo_172649_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_172649_c2.main := by
  refine ⟨fun h => six (radical_prime _ h), ?_⟩
  intro R _ _ _ I
  exact ⟨fun h => radical_prime I h.1, fun h => ⟨isDomain_of h, isBezout_of h⟩⟩
