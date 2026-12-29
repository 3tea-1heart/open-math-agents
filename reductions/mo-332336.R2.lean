import OMAStatements.S_mo_332336

-- Reduction mo-332336.R2 of Padé Approximants of Power Series with Natural Boundaries
-- Credit: @PythonProgrammer77
/-!
The square window argument on the problem desk by @alinamuliak inspired
this reduction. We remove the full rank condition by bounding the loss
on cancellation. A reduced denominator of degree q can generate only
2^q distinct binary states. H1 is proved in the accompanying manuscript
by interpolation on zero circles. H2 remains open.
-/
namespace OMA.R_mo_332336_R2

open Filter Polynomial OMA.S_mo_332336

lemma cancel_pair (G D : ℂ[X]) (hd : D.coeff 0 ≠ 0) :
    ∃ H A Q : ℂ[X], G = H * A ∧ D = H * Q ∧
      Q.coeff 0 = 1 ∧ IsCoprime A Q := by
  obtain ⟨a, q, ha, hq, h⟩ := extract_gcd G D
  have hrel : IsRelPrime a q := by
    intro b hb hq'
    exact isUnit_of_dvd_unit (dvd_gcd hb hq') h
  obtain ⟨x, y, he⟩ := hrel.isCoprime
  let v := q.coeff 0
  have hv : v ≠ 0 := by
    intro hz
    apply hd
    rw [hq, coeff_mul]
    simp [show q.coeff 0 = 0 from hz]
  have hv' : (C v : ℂ[X]) * C v⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hv, map_one]
  refine ⟨gcd G D * C v, C v⁻¹ * a, C v⁻¹ * q, ?_, ?_, ?_, ?_⟩
  · calc
      G = gcd G D * a := ha
      _ = gcd G D * (C v * C v⁻¹) * a := by rw [hv', mul_one]
      _ = _ := by ring
  · calc
      D = gcd G D * q := hq
      _ = gcd G D * (C v * C v⁻¹) * q := by rw [hv', mul_one]
      _ = _ := by ring
  · rw [coeff_C_mul]
    exact inv_mul_cancel₀ hv
  · refine ⟨C v * x, C v * y, ?_⟩
    calc
      _ = C v * C v⁻¹ * (x * a + y * q) := by ring
      _ = 1 := by rw [hv', he, one_mul]

lemma cyclic_simple {d : ℕ} (hd : 0 < d) {Q : ℂ[X]}
    (hq : Q ∣ X ^ d - C (1 : ℂ)) (s : ℂ) (hs : Q.eval s = 0) :
    Q.derivative.eval s ≠ 0 := by
  obtain ⟨H, he⟩ := hq
  have hs' : s ^ d = 1 := by
    have hh := congrArg (eval s) he
    simpa [hs, sub_eq_zero] using hh
  have hn : s ≠ 0 := by
    rintro rfl
    simp [zero_pow hd.ne'] at hs'
  intro hf
  have hh := congrArg (fun f : ℂ[X] => f.derivative.eval s) he
  simp only [map_sub, derivative_X_pow, derivative_C, sub_zero, derivative_mul,
    eval_mul, eval_pow, eval_C, eval_X, eval_add, hs, hf, zero_mul, zero_add] at hh
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (pow_ne_zero _ hn) hh

lemma coeff_product_at (Q F : ℂ[X]) (k : ℕ) :
    (Q * F).coeff k = ∑ j ∈ Finset.range (k+1), Q.coeff j * F.coeff (k-j) := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => Q.coeff i * F.coeff j) k

lemma square_pair (c : ℕ → Bool) (p d : ℕ) (hd : 0 < d)
    (hs : ∀ i < d, c (p+i) = c (p+i+d)) :
    ∃ A Q : ℂ[X], IsPadePair c (p+d-1) d A Q ∧ Q ∣ X ^ d - C (1 : ℂ) ∧
      ∀ k, p + Q.natDegree ≤ k → A.coeff k = 0 := by
  classical
  let F := ∑ i ∈ Finset.range (p+2*d), monomial i (coefficient c i)
  have hf (i : ℕ) (hi : i < p+2*d) : F.coeff i = coefficient c i := by
    simp [F, finsetSum_coeff, coeff_monomial, hi]
  let D : ℂ[X] := X^d - C 1
  let G := ∑ i ∈ Finset.range (p+d), monomial i ((D*F).coeff i)
  have hd0 : D.coeff 0 ≠ 0 := by
    simp [D, coeff_X_pow, hd.ne]
  have hdn : D.natDegree = d := natDegree_X_pow_sub_C
  have hgn : G.natDegree ≤ p+d-1 := by
    refine natDegree_sum_le_of_forall_le _ _ ?_
    intro i hi
    exact (natDegree_monomial_le _).trans (by simp at hi; omega)
  have hv : X^(p+2*d) ∣ D*F-G := by
    apply X_pow_dvd_iff.mpr
    intro k hk
    rw [coeff_sub, sub_eq_zero]
    by_cases h : k < p+d
    · simp [G, finsetSum_coeff, coeff_monomial, h]
    · have hh := hs (k-(p+d)) (by omega)
      rw [show p+(k-(p+d))=k-d by omega, show k-d+d=k by omega] at hh
      rw [coeff_eq_zero_of_natDegree_lt (p := G) (by omega)]
      dsimp [D]
      rw [sub_mul, map_one, one_mul, coeff_sub, coeff_X_pow_mul', if_pos (by omega),
          hf _ (by omega), hf _ hk]
      simp [coefficient, hh]
  obtain ⟨H,A,Q,hga,hdq,hq,hcop⟩ := cancel_pair G D hd0
  have hq' : Q ≠ 0 := by intro e; simp [e] at hq
  have hh : H ≠ 0 := by intro e; simp [hdq, e] at hd0
  have hdeg : H.natDegree + Q.natDegree = d := by
    rw [← natDegree_mul hh hq', ← hdq, hdn]
  have ha : A = 0 ∨ H.natDegree + A.natDegree ≤ p+d-1 := by
    by_cases e : A = 0
    · exact Or.inl e
    · right
      rw [← natDegree_mul hh e, ← hga]
      exact hgn
  have hcp : IsCoprime (X : ℂ[X]) H := by
    apply IsCoprime.of_isCoprime_of_dvd_right (y := D) _ ⟨Q,hdq⟩
    rwa [irreducible_X.coprime_iff_not_dvd, X_dvd_iff]
  have hw : X^(p+2*d) ∣ Q*F - A := by
    apply hcp.pow_left.dvd_of_dvd_mul_right
    rw [mul_comm _ H, mul_sub, ← mul_assoc, ← hdq, ← hga]
    exact hv
  refine ⟨A,Q, ⟨?_, by omega, hq, hcop, ?_⟩, ⟨H, hdq.trans (mul_comm _ _)⟩, ?_⟩
  · rcases ha with h|h
    · simp [h]
    · omega
  · intro k hk
    have he := X_pow_dvd_iff.mp hw k (by omega)
    rw [coeff_sub, sub_eq_zero, coeff_product_at] at he
    rw [← he]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [hf _ (by omega)]
  · intro k hk
    rcases ha with h|h
    · simp [h]
    · exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma forced_letter (c : ℕ → Bool) (p d : ℕ) (A Q : ℂ[X])
    (h : IsPadePair c (p+d-1) d A Q)
    (ha : ∀ k, p + Q.natDegree ≤ k → A.coeff k = 0)
    (k : ℕ) (h1 : p + Q.natDegree ≤ k) (h2 : k < p + 2*d) :
    coefficient c k =
      -∑ j ∈ Finset.range Q.natDegree, Q.coeff (j+1) * coefficient c (k-(j+1)) := by
  have e := h.2.2.2.2 k (by omega)
  rw [ha _ h1, Finset.sum_range_succ', h.2.2.1, one_mul, Nat.sub_zero] at e
  have he : ∑ j ∈ Finset.range Q.natDegree, Q.coeff (j+1) * coefficient c (k-(j+1)) =
      ∑ j ∈ Finset.range k, Q.coeff (j+1) * coefficient c (k-(j+1)) := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro j _ hj
    simp only [Finset.mem_range] at hj
    rw [coeff_eq_zero_of_natDegree_lt (p := Q) (by omega : Q.natDegree < j+1), zero_mul]
  rw [he]
  exact eq_neg_of_add_eq_zero_right e.symm

/-- Two equal blocks of length deg Q force equality as far as the comparison extends. -/
lemma follow_letters (c : ℕ → Bool) (p d : ℕ) (A Q : ℂ[X])
    (h : IsPadePair c (p+d-1) d A Q)
    (ha : ∀ k, p + Q.natDegree ≤ k → A.coeff k = 0)
    (i j : ℕ) (hij : i < j)
    (hh : ∀ x < Q.natDegree, c (p+i+x) = c (p+j+x)) :
    ∀ x, j+x < 2*d → c (p+i+x) = c (p+j+x) := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    by_cases he : x < Q.natDegree
    · exact hh x he
    have ht : coefficient c (p+i+x) = coefficient c (p+j+x) := by
      rw [forced_letter c p d A Q h ha _ (by omega) (by omega),
          forced_letter c p d A Q h ha (p+j+x) (by omega) (by omega)]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro l hl
      simp only [Finset.mem_range] at hl
      rw [show p+i+x-(l+1) = p+i+(x-(l+1)) by omega,
          show p+j+x-(l+1) = p+j+(x-(l+1)) by omega]
      simp only [coefficient, ih (x-(l+1)) (by omega) (by omega)]
    cases hi : c (p+i+x) <;> cases hj : c (p+j+x) <;> simp_all [coefficient]

/-- A long least period prevents collapse of the reduced denominator. -/
lemma period_bound (c : ℕ → Bool) (p d : ℕ) (A Q : ℂ[X])
    (hs : ∀ i < d, c (p+i) = c (p+i+d))
    (h : IsPadePair c (p+d-1) d A Q)
    (ha : ∀ k, p + Q.natDegree ≤ k → A.coeff k = 0)
    (hd : 2^Q.natDegree < d) :
    ∃ t, 0 < t ∧ t ≤ 2^Q.natDegree ∧ ∀ x < d, c (p+x) = c (p+x+t) := by
  let f : Fin (2^Q.natDegree + 1) → Fin Q.natDegree → Bool :=
    fun i x => c (p+i.val+x.val)
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simp)
  have step (a b : Fin (2^Q.natDegree + 1)) (hab : a.val < b.val) (hef : f a = f b) :
      ∃ t, 0 < t ∧ t ≤ 2^Q.natDegree ∧ ∀ x < d, c (p+x) = c (p+x+t) := by
    have hg := follow_letters c p d A Q h ha a.val b.val hab
      (fun x hx => congrFun hef ⟨x,hx⟩)
    refine ⟨b.val-a.val, by omega, by omega, ?_⟩
    intro x hx
    by_cases hxa : a.val ≤ x
    · have ht := hg (x-a.val) (by omega)
      convert ht using 2 <;> omega
    · have ht := hg (x+d-a.val) (by omega)
      rw [hs x hx, show p+x+(b.val-a.val)=p+(x+(b.val-a.val)) by omega,
        hs (x+(b.val-a.val)) (by omega)]
      convert ht using 2 <;> omega
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt|hlt
  · exact step i j hlt he
  · exact step j i hlt he.symm

lemma large_square (c : ℕ → Bool) (K p d : ℕ)
    (hd : 2^K < d) (hs : ∀ i < d, c (p+i) = c (p+i+d))
    (hg : ∀ t, 0 < t → t ≤ 2^K → ∃ i < d, c (p+i) ≠ c (p+i+t)) :
    ∃ (m n : ℕ) (P Q : ℂ[X]), K ≤ m ∧ K ≤ Q.natDegree ∧ IsPadePair c m n P Q ∧
      ∀ z : ℂ, Q.eval z = 0 → Q.derivative.eval z ≠ 0 := by
  have hk : K < 2^K := Nat.lt_two_pow_self
  have hd' : 0 < d := by omega
  obtain ⟨A,Q,h,hq,ha⟩ := square_pair c p d hd' hs
  refine ⟨p+d-1,d,A,Q,by omega,?_,h,cyclic_simple hd' hq⟩
  by_contra! ht
  have hle := Nat.pow_le_pow_right (n := 2) (by decide) ht.le
  obtain ⟨t,h1,h2,h3⟩ := period_bound c p d A Q hs h ha (lt_of_le_of_lt hle hd)
  obtain ⟨x,hx,hne⟩ := hg t h1 (h2.trans hle)
  exact hne (h3 x hx)

/-- Row interpolation on circles with one to three simple zeros. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    let f := fun z : ℂ => ∑' k : ℕ, coefficient c k * z^k
    {r : ℝ | 0 < r ∧ r < 1 ∧
      ∃ a b e : ℂ, ‖a‖ = r ∧ f a = 0 ∧
        ∀ z : ℂ, ‖z‖ = r → f z = 0 → deriv f z ≠ 0 ∧ (z = a ∨ z = b ∨ z = e)}.Infinite →
    ∀ K : ℕ, ∃ (m n : ℕ) (P Q : ℂ[X]), K ≤ m ∧ K ≤ Q.natDegree ∧ IsPadePair c m n P Q ∧
      ∀ z : ℂ, Q.eval z = 0 → Q.derivative.eval z ≠ 0

/-- The remaining case has bounded least periods of squares and only finitely many
circles with one to three simple zeros. Here only a finite disk is tested at each order. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, HasNaturalBoundary c →
    (∃ B : ℕ, ∀ p d : ℕ, B < d → (∀ i < d, c (p+i) = c (p+i+d)) →
      ∃ t, 0 < t ∧ t ≤ B ∧ ∀ i < d, c (p+i) = c (p+i+t)) →
    let f := fun z : ℂ => ∑' k : ℕ, coefficient c k * z^k
    {r : ℝ | 0 < r ∧ r < 1 ∧
      ∃ a b e : ℂ, ‖a‖ = r ∧ f a = 0 ∧
        ∀ z : ℂ, ‖z‖ = r → f z = 0 → deriv f z ≠ 0 ∧ (z = a ∨ z = b ∨ z = e)}.Finite →
    ∀ K : ℕ, ∃ (m n : ℕ) (P Q : ℂ[X]), K ≤ m ∧ K ≤ Q.natDegree ∧ IsPadePair c m n P Q ∧
      ∀ z : ℂ, ‖z‖ ≤ (K : ℝ) → Q.eval z = 0 → Q.derivative.eval z ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_332336.main := by
  classical
  intro h1 h2 c hc
  have step (K : ℕ) : ∃ (m n : ℕ) (P Q : ℂ[X]), K ≤ m ∧ K ≤ Q.natDegree ∧
      IsPadePair c m n P Q ∧ ∀ z : ℂ, ‖z‖ ≤ (K : ℝ) → Q.eval z = 0 → Q.derivative.eval z ≠ 0 := by
    suffices s : (∃ (m n : ℕ) (P Q : ℂ[X]), K ≤ m ∧ K ≤ Q.natDegree ∧
        IsPadePair c m n P Q ∧ ∀ z : ℂ, Q.eval z = 0 → Q.derivative.eval z ≠ 0) ∨
        (∃ (m n : ℕ) (P Q : ℂ[X]), K ≤ m ∧ K ≤ Q.natDegree ∧ IsPadePair c m n P Q ∧
          ∀ z : ℂ, ‖z‖ ≤ (K : ℝ) → Q.eval z = 0 → Q.derivative.eval z ≠ 0) by
      rcases s with ⟨m,n,P,Q,hm,hq,h,hs⟩|s
      · exact ⟨m,n,P,Q,hm,hq,h,fun z _ => hs z⟩
      · exact s
    by_cases hs : ∀ p d : ℕ, 2^K < d → (∀ i < d, c (p+i) = c (p+i+d)) →
        ∃ t, 0 < t ∧ t ≤ 2^K ∧ ∀ i < d, c (p+i) = c (p+i+t)
    · let f := fun z : ℂ => ∑' k : ℕ, coefficient c k * z^k
      let radii := {r : ℝ | 0 < r ∧ r < 1 ∧
        ∃ a b e : ℂ, ‖a‖ = r ∧ f a = 0 ∧
          ∀ z : ℂ, ‖z‖ = r → f z = 0 → deriv f z ≠ 0 ∧ (z = a ∨ z = b ∨ z = e)}
      by_cases hf : radii.Finite
      · exact Or.inr (h2 c hc ⟨2^K,hs⟩ hf K)
      · exact Or.inl (h1 c hf K)
    · push Not at hs
      obtain ⟨p,d,hd,hs,hg⟩ := hs
      exact Or.inl (large_square c K p d hd hs hg)
  choose m n P Q hm hq hp hs using step
  refine ⟨m,n,P,Q,tendsto_atTop_mono hm tendsto_id,?_,tendsto_atTop_mono hq tendsto_id,
    hp,?_⟩
  · exact tendsto_atTop_mono (fun j => (hq j).trans (hp j).2.1) tendsto_id
  · intro ξ ε hξ _
    obtain ⟨a,ha⟩ := exists_nat_gt (ε+1)
    filter_upwards [eventually_ge_atTop a] with j hj
    intro z hz
    apply hs j z
    have he : ‖z - ξ‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    calc
      ‖z‖ ≤ ‖z - ξ‖ + ‖ξ‖ := norm_le_norm_sub_add z ξ
      _ ≤ (j : ℝ) := by
        have hle : (a : ℝ) ≤ j := by exact_mod_cast hj
        linarith

end OMA.R_mo_332336_R2
