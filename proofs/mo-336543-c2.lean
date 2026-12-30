import OMAStatements.S_mo_336543_c2

/-!
Plan of the proof.

Independence for a continuous non-polynomial activation: restrict the weight to a plane spanned
by two vectors chosen on the moment curve so that the points become pairwise non-proportional
directions in the plane (lemma `avoid`). A vanishing sum of ridge functions in the plane is hit
with difference operators along the other directions, which kills all terms but one
(lemma `ridge`), so the activation has vanishing iterated differences. A continuous function
with vanishing iterated differences is a polynomial (lemma `frechet`: Gregory-Newton
interpolation on the lattices of step 1/N, then density of the rationals).

A polynomial activation of degree m fails on the points (1, j), j = 0..m+1, by the vanishing of
the (m+1)-th difference.

Antipodal points: if `φ z - φ (-z) = z` (softplus, ReLU) the six points
`(1,0), (-1,0), (0,1), (0,-1), (1,1), (-1,-1)` give a relation, and if `φ z + φ (-z) = 1`
(sigmoid) the four points `(1,0), (-1,0), (0,1), (0,-1)` do.
-/

namespace OMA.P_mo_336543_c2
open OMA.S_mo_336543_c2
open Polynomial Finset fwdDiff

lemma fwdDiff_iter_zero' (h : ℝ) (k : ℕ) : (Δ_[h])^[k] (0 : ℝ → ℝ) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have : Δ_[h] (0 : ℝ → ℝ) = 0 := by funext x; simp [fwdDiff]
    rw [this, ih]

lemma fwdDiff_iter_ge (m : ℕ) (φ : ℝ → ℝ) (h : ℝ) (hφ : (Δ_[h])^[m] φ = 0) (k : ℕ) (hk : m ≤ k) :
    (Δ_[h])^[k] φ = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm, Function.iterate_add_apply, hφ, fwdDiff_iter_zero']

/-- The Newton interpolation polynomial of `φ` on the lattice `y + ℕ h`. -/
noncomputable def newtonPoly (m : ℕ) (φ : ℝ → ℝ) (h y : ℝ) : ℝ[X] :=
  ∑ k ∈ range m, C (((Δ_[h])^[k] φ y) / (k.factorial : ℝ)) * descPochhammer ℝ k

lemma newton_eval (m : ℕ) (φ : ℝ → ℝ) (h y : ℝ) (hφ : (Δ_[h])^[m] φ = 0) (n : ℕ) :
    φ (y + n * h) = (newtonPoly m φ h y).eval (n : ℝ) := by
  have e1 := shift_eq_sum_fwdDiff_iter h φ n y
  rw [nsmul_eq_mul] at e1
  rw [e1, newtonPoly, eval_finsetSum]
  have hL : ∑ k ∈ range (n + 1), n.choose k • (Δ_[h])^[k] φ y
      = ∑ k ∈ range (n + 1 + m), (n.choose k : ℝ) * (Δ_[h])^[k] φ y := by
    simp only [nsmul_eq_mul]
    apply Finset.sum_subset (range_mono (by omega))
    intro k _ hk
    rw [mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  have hR : ∑ k ∈ range m, eval (n : ℝ) (C (((Δ_[h])^[k] φ y) / (k.factorial : ℝ)) * descPochhammer ℝ k)
      = ∑ k ∈ range (n + 1 + m), (n.choose k : ℝ) * (Δ_[h])^[k] φ y := by
    have : ∀ k, eval (n : ℝ) (C (((Δ_[h])^[k] φ y) / (k.factorial : ℝ)) * descPochhammer ℝ k)
        = (n.choose k : ℝ) * (Δ_[h])^[k] φ y := by
      intro k
      rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      have : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp
    simp only [this]
    apply Finset.sum_subset (range_mono (by omega))
    intro k _ hk
    rw [mem_range, not_lt] at hk
    rw [fwdDiff_iter_ge m φ h hφ k hk]
    simp
  rw [hL, hR]

/-- Frechet: a continuous function all of whose `m`-th differences vanish is a polynomial. -/
theorem frechet (m : ℕ) (φ : ℝ → ℝ) (hc : Continuous φ) (hφ : ∀ h, (Δ_[h])^[m] φ = 0) :
    ∃ p : ℝ[X], ∀ x, φ x = p.eval x := by
  have hinf : ∀ p q : ℝ[X], (∀ n : ℕ, p.eval (n : ℝ) = q.eval (n : ℝ)) → p = q := by
    intro p q hpq
    apply eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono
    rintro _ ⟨n, rfl⟩
    exact hpq n
  -- values at the points -M + j/N
  have hA : ∀ (M N j : ℕ), 0 < N →
      φ (-(M : ℝ) + j / N) = (newtonPoly m φ 1 (-(M : ℝ))).eval ((j : ℝ) / N) := by
    intro M N j hN
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hQ : (newtonPoly m φ (1 / N) (-(M : ℝ))).comp (C (N : ℝ) * X)
        = newtonPoly m φ 1 (-(M : ℝ)) := by
      apply hinf
      intro n
      rw [eval_comp, eval_mul, eval_C, eval_X, ← Nat.cast_mul,
        ← newton_eval m φ _ _ (hφ _), ← newton_eval m φ _ _ (hφ _), Nat.cast_mul]
      congr 1
      field_simp
    rw [← hQ, eval_comp, eval_mul, eval_C, eval_X, mul_div_cancel₀ _ hN',
      ← newton_eval m φ _ _ (hφ _)]
    congr 1
    field_simp
  set P : ℕ → ℝ[X] := fun M => (newtonPoly m φ 1 (-(M : ℝ))).comp (X + C (M : ℝ)) with hP
  have hB : ∀ M, P M = P 0 := by
    intro M
    apply hinf
    intro n
    simp only [hP, eval_comp, eval_add, eval_X, eval_C]
    rw [← Nat.cast_add, ← newton_eval m φ _ _ (hφ _), ← Nat.cast_add,
      ← newton_eval m φ _ _ (hφ _)]
    congr 1
    push_cast
    ring
  have hC : ∀ q : ℚ, φ (q : ℝ) = (P 0).eval (q : ℝ) := by
    intro q
    set M : ℕ := q.num.natAbs with hM
    have hden : 0 < q.den := q.den_pos
    have hnn : 0 ≤ q.num + (M : ℤ) * q.den := by
      have h1 : (1 : ℤ) ≤ q.den := by exact_mod_cast hden
      have h2 : -(M : ℤ) ≤ q.num := by rw [hM]; omega
      have h3 : (0 : ℤ) ≤ M := by positivity
      nlinarith
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hnn
    have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
    have hd' : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
    have hj' : (j : ℝ) = (q.num : ℝ) + (M : ℝ) * (q.den : ℝ) := by
      exact_mod_cast hj.symm
    have e : (q : ℝ) = -(M : ℝ) + (j : ℝ) / (q.den : ℝ) := by
      rw [hq, hj']; field_simp; ring
    rw [← hB M]
    simp only [hP, eval_comp, eval_add, eval_X, eval_C]
    have e2 : (q : ℝ) + (M : ℝ) = (j : ℝ) / (q.den : ℝ) := by rw [e]; ring
    rw [e2, ← hA M q.den j hden, ← e]
  refine ⟨P 0, ?_⟩
  have := Continuous.ext_on Rat.denseRange_cast hc (P 0).continuous (by
    rintro _ ⟨q, rfl⟩
    exact hC q)
  intro x
  exact congrFun this x

/-- All iterated differences of order `m`, with independent steps, vanish. -/
def Fr : ℕ → (ℝ → ℝ) → Prop
  | 0, G => ∀ x, G x = 0
  | m + 1, G => ∀ h, Fr m (fun x => G (x + h) - G x)

lemma Fr_iter (m : ℕ) : ∀ G : ℝ → ℝ, Fr m G → ∀ h, (Δ_[h])^[m] G = 0 := by
  induction m with
  | zero => intro G hG h; funext x; exact hG x
  | succ m ih =>
    intro G hG h
    rw [Function.iterate_succ_apply]
    exact ih _ (hG h) h

lemma Fr_const_mul (c : ℝ) (m : ℕ) : ∀ G : ℝ → ℝ, Fr m G → Fr m (fun x => c * G x) := by
  induction m with
  | zero =>
    intro G hG
    show ∀ x, c * G x = 0
    intro x
    rw [show G x = 0 from hG x, mul_zero]
  | succ m ih =>
    intro G hG
    show ∀ h, Fr m (fun x => c * G (x + h) - c * G x)
    intro h
    have key := ih _ (hG h)
    have e : (fun x => c * G (x + h) - c * G x) = fun x => c * (G (x + h) - G x) := by
      funext x; ring
    rw [e]; exact key

/-- If a sum of ridge functions in the plane vanishes, and the direction of the term `k` is not
proportional to the direction of any other term, then the profile of `k` has vanishing
differences of order the number of other terms. -/
lemma ridge {ι : Type} [DecidableEq ι] (a b : ι → ℝ) :
    ∀ (s : Finset ι) (k : ι), k ∉ s → ∀ G : ι → ℝ → ℝ,
      (∀ i ∈ s, a k * b i - b k * a i ≠ 0) → (a k ≠ 0 ∨ b k ≠ 0) →
      (∀ t u : ℝ, ∑ i ∈ insert k s, G i (a i * t + b i * u) = 0) → Fr s.card (G k) := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro k _ G _ hk hsum
    show ∀ x, G k x = 0
    intro x
    rcases hk with hk | hk
    · have h1 := hsum (x / a k) 0
      simp only [insert_empty_eq, sum_singleton, mul_zero, add_zero] at h1
      rwa [mul_div_cancel₀ _ hk] at h1
    · have h1 := hsum 0 (x / b k)
      simp only [insert_empty_eq, sum_singleton, mul_zero, zero_add] at h1
      rwa [mul_div_cancel₀ _ hk] at h1
  | insert j s hj ih =>
    intro k hk G hne hk0 hsum
    rw [Finset.card_insert_of_notMem hj]
    show ∀ h, Fr s.card (fun x => G k (x + h) - G k x)
    intro h'
    have hkj : k ≠ j := by rintro rfl; exact hk (Finset.mem_insert_self _ _)
    have hks : k ∉ s := fun h => hk (Finset.mem_insert_of_mem h)
    have hβk : a k * b j - b k * a j ≠ 0 := hne j (Finset.mem_insert_self _ _)
    have key : Fr s.card (fun x => G k (x + h' / (a k * b j - b k * a j) * (a k * b j - b k * a j))
        - G k x) := by
      refine ih k hks (fun i x => G i (x + h' / (a k * b j - b k * a j) * (a i * b j - b i * a j))
        - G i x) (fun i hi => hne i (Finset.mem_insert_of_mem hi)) hk0 ?_
      intro t u
      have h1 := hsum (t + h' / (a k * b j - b k * a j) * b j)
        (u - h' / (a k * b j - b k * a j) * a j)
      have h2 := hsum t u
      have hjn : j ∉ insert k s := by
        simp only [mem_insert, not_or]; exact ⟨hkj.symm, hj⟩
      rw [Finset.insert_comm, Finset.sum_insert hjn] at h1 h2
      have ej : a j * (t + h' / (a k * b j - b k * a j) * b j)
          + b j * (u - h' / (a k * b j - b k * a j) * a j) = a j * t + b j * u := by ring
      have e1 : ∀ i, a i * (t + h' / (a k * b j - b k * a j) * b j)
          + b i * (u - h' / (a k * b j - b k * a j) * a j)
          = a i * t + b i * u + h' / (a k * b j - b k * a j) * (a i * b j - b i * a j) := by
        intro i; ring
      rw [ej] at h1
      simp only [e1] at h1
      rw [Finset.sum_sub_distrib]
      linarith
    have e : h' / (a k * b j - b k * a j) * (a k * b j - b k * a j) = h' := by
      field_simp
    rw [e] at key
    exact key

/-- Finitely many nonzero vectors: some vector has nonzero product with all of them. -/
lemma avoid {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hv : ∀ i, v i ≠ 0) :
    ∃ u : Fin d → ℝ, ∀ i, ∑ k, u k * v i k ≠ 0 := by
  classical
  have hq0 : ∀ i, (∑ k : Fin d, C (v i k) * X ^ (k : ℕ) : ℝ[X]) ≠ 0 := by
    intro i h0
    apply hv i
    funext k
    have h1 := congrArg (fun p : ℝ[X] => p.coeff (k : ℕ)) h0
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at h1
    have e : ∀ j : Fin d, v i j * (if (k : ℕ) = (j : ℕ) then (1 : ℝ) else 0)
        = if k = j then v i j else 0 := by
      intro j
      by_cases hkj : k = j
      · subst hkj; simp
      · have h2 : (k : ℕ) ≠ (j : ℕ) := fun h => hkj (Fin.ext h)
        simp [hkj, h2]
    simp only [e, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1
    simpa using h1
  have hprod : ∏ i, (∑ k : Fin d, C (v i k) * X ^ (k : ℕ) : ℝ[X]) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hq0 i)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, (∏ i, (∑ k : Fin d, C (v i k) * X ^ (k : ℕ) : ℝ[X])).eval s ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    exact hprod (Polynomial.funext (fun r => by rw [hcon r, eval_zero]))
  refine ⟨fun k => s ^ (k : ℕ), fun i => ?_⟩
  rw [eval_prod] at hs
  have h3 := Finset.prod_ne_zero_iff.mp hs i (Finset.mem_univ i)
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] at h3
  intro h
  apply h3
  rw [← h]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem indep_of_not_poly (φ : ℝ → ℝ) (hc : Continuous φ) (hnp : ¬ IsPolynomialFunction φ) :
    IndependentFor φ := by
  intro n d x hx
  obtain ⟨hx0, hxp⟩ := hx
  classical
  obtain ⟨u, hu⟩ := avoid x hx0
  obtain ⟨v, hv⟩ := avoid (ι := {p : Fin n × Fin n // p.1 ≠ p.2})
      (fun p => fun k => (∑ l, u l * x p.1.1 l) * x p.1.2 k - (∑ l, u l * x p.1.2 l) * x p.1.1 k)
      (by
        intro p h0
        apply hxp p.1.2 p.1.1 (Ne.symm p.2) ((∑ l, u l * x p.1.2 l) / (∑ l, u l * x p.1.1 l))
        funext k
        have h1 := congrFun h0 k
        simp only [Pi.zero_apply] at h1
        simp only [Pi.smul_apply, smul_eq_mul]
        have h2 := hu p.1.1
        field_simp
        linarith)
  have hab : ∀ i j, i ≠ j →
      (∑ l, u l * x i l) * (∑ l, v l * x j l) - (∑ l, v l * x i l) * (∑ l, u l * x j l) ≠ 0 := by
    intro i j hij h0
    have key : ∀ A B : ℝ, ∑ k, v k * (A * x j k - B * x i k)
        = A * (∑ l, v l * x j l) - (∑ l, v l * x i l) * B := by
      intro A B
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [← key] at h0
    exact hv ⟨(i, j), hij⟩ h0
  rw [Fintype.linearIndependent_iff]
  intro g hg k0
  by_contra hgk
  apply hnp
  have hsum : ∀ t s : ℝ, ∑ i ∈ insert k0 (Finset.univ.erase k0),
      (fun i z => g i * φ z) i ((∑ l, u l * x i l) * t + (∑ l, v l * x i l) * s) = 0 := by
    intro t s
    rw [Finset.insert_erase (Finset.mem_univ k0)]
    have h1 := congrFun hg (fun k => t * u k + s * v k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    rw [← h1]
    apply Finset.sum_congr rfl
    intro i _
    show g i * φ ((∑ l, u l * x i l) * t + (∑ l, v l * x i l) * s)
      = g i * φ (∑ k, (t * u k + s * v k) * x i k)
    congr 2
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hFr := ridge (fun i => ∑ l, u l * x i l) (fun i => ∑ l, v l * x i l)
    (Finset.univ.erase k0) k0 (by simp) (fun i z => g i * φ z)
    (fun i hi => hab k0 i (Finset.ne_of_mem_erase hi).symm) (Or.inl (hu k0)) hsum
  have hFr2 : Fr _ (fun x => (g k0)⁻¹ * (g k0 * φ x)) := Fr_const_mul (g k0)⁻¹ _ _ hFr
  have e : (fun x => (g k0)⁻¹ * (g k0 * φ x)) = φ := by
    funext x; field_simp
  rw [e] at hFr2
  exact frechet _ φ hc (Fr_iter _ φ hFr2)

theorem not_indep_of_poly (φ : ℝ → ℝ) (hp : IsPolynomialFunction φ) : ¬ IndependentFor φ := by
  obtain ⟨p, hp⟩ := hp
  intro hind
  have hx : NonProportional (fun (j : Fin (p.natDegree + 2)) => (![1, (j : ℝ)] : Fin 2 → ℝ)) := by
    refine ⟨fun i h => ?_, fun i j hij α h => ?_⟩
    · have h0 := congrFun h 0
      simp at h0
    · have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      apply hij
      apply Fin.ext
      have h2 : (i : ℝ) = (j : ℝ) := by rw [h1, ← h0, one_mul]
      exact_mod_cast h2
  have hli := hind (p.natDegree + 2) 2 _ hx
  rw [Fintype.linearIndependent_iff] at hli
  have hrel : ∑ j : Fin (p.natDegree + 2),
      ((-1 : ℝ) ^ (p.natDegree + 1 - (j : ℕ)) * ((p.natDegree + 1).choose (j : ℕ) : ℝ)) •
        (fun w : Fin 2 → ℝ => φ (∑ k, w k * (![1, (j : ℝ)] : Fin 2 → ℝ) k)) = 0 := by
    funext w
    have hdeg : (p.comp (C (w 1) * X + C (w 0))).natDegree < p.natDegree + 1 := by
      have h1 := natDegree_comp_le (p := p) (q := C (w 1) * X + C (w 0))
      have h2 : (C (w 1) * X + C (w 0) : ℝ[X]).natDegree ≤ 1 := natDegree_linear_le
      have h3 := Nat.mul_le_mul_left p.natDegree h2
      omega
    have h0 := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg) 0
    rw [fwdDiff_iter_eq_sum_shift] at h0
    simp only [Pi.zero_apply, zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, Int.cast_natCast, zero_add, nsmul_eq_mul, mul_one, eval_comp, eval_add,
      eval_mul, eval_C, eval_X] at h0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    rw [Fin.sum_univ_eq_sum_range (fun j => ((-1 : ℝ) ^ (p.natDegree + 1 - j)
      * ((p.natDegree + 1).choose j : ℝ)) * φ (w 0 + w 1 * (j : ℝ))) (p.natDegree + 2)]
    rw [← h0]
    apply Finset.sum_congr rfl
    intro j _
    rw [hp]
    congr 2
    ring
  have h4 := hli _ hrel (Fin.last (p.natDegree + 1))
  simp at h4

lemma not_poly_of_tendsto (φ : ℝ → ℝ) (h0 : Filter.Tendsto φ Filter.atBot (nhds 0)) (z0 : ℝ)
    (hz : φ z0 ≠ 0) : ¬ IsPolynomialFunction φ := by
  rintro ⟨p, hp⟩
  have hqe : ∀ x, (p.comp (-X)).eval x = φ (-x) := by
    intro x; rw [eval_comp, eval_neg, eval_X, hp]
  have hq0 : Filter.Tendsto (fun x => (p.comp (-X)).eval x) Filter.atTop (nhds 0) := by
    simp only [hqe]
    exact h0.comp Filter.tendsto_neg_atTop_atBot
  by_cases hd : 0 < (p.comp (-X)).degree
  · have h1 := Polynomial.abs_tendsto_atTop (p.comp (-X)) hd
    have h2 := hq0.abs
    exact not_tendsto_nhds_of_tendsto_atTop h1 _ h2
  · obtain ⟨c, hc⟩ : ∃ c, p.comp (-X) = C c := ⟨_, eq_C_of_degree_le_zero (not_lt.mp hd)⟩
    rw [hc] at hq0
    simp only [eval_C] at hq0
    have h3 : c = 0 := tendsto_nhds_unique tendsto_const_nhds hq0
    apply hz
    have h4 := hqe (-z0)
    rw [neg_neg, hc, eval_C, h3] at h4
    exact h4.symm

lemma softplus_ok : Continuous (fun z : ℝ => Real.log (1 + Real.exp z)) ∧
    ¬ IsPolynomialFunction (fun z : ℝ => Real.log (1 + Real.exp z)) := by
  constructor
  · exact (continuous_const.add Real.continuous_exp).log
      (fun z => (by positivity : (0 : ℝ) < 1 + Real.exp z).ne')
  · apply not_poly_of_tendsto _ _ 0
    · rw [Real.exp_zero]
      exact (Real.log_pos (by norm_num)).ne'
    · apply squeeze_zero (fun z => Real.log_nonneg (by linarith [Real.exp_pos z])) _
        Real.tendsto_exp_atBot
      intro z
      have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + Real.exp z)
      linarith

lemma relu_ok : Continuous (fun z : ℝ => max 0 z) ∧
    ¬ IsPolynomialFunction (fun z : ℝ => max 0 z) := by
  constructor
  · exact continuous_const.max continuous_id
  · apply not_poly_of_tendsto _ _ 1
    · norm_num
    · apply tendsto_const_nhds.congr'
      exact (Filter.eventually_le_atBot (0 : ℝ)).mono (fun z hz => (max_eq_left hz).symm)

lemma sigmoid_ok : Continuous (fun z : ℝ => 1 / (1 + Real.exp (-z))) ∧
    ¬ IsPolynomialFunction (fun z : ℝ => 1 / (1 + Real.exp (-z))) := by
  constructor
  · exact continuous_const.div (continuous_const.add (Real.continuous_exp.comp continuous_neg))
      (fun z => (by positivity : (0 : ℝ) < 1 + Real.exp (-z)).ne')
  · apply not_poly_of_tendsto _ _ 0
    · exact (by positivity : (0 : ℝ) < 1 / (1 + Real.exp (-0))).ne'
    · apply squeeze_zero (fun z => by positivity) _ Real.tendsto_exp_atBot
      intro z
      have h1 : (0 : ℝ) < 1 + Real.exp (-z) := by positivity
      have h3 : Real.exp z * Real.exp (-z) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [div_le_iff₀ h1]
      nlinarith [Real.exp_pos z]

/-- The six points `±(1,0), ±(0,1), ±(1,1)`. -/
def pts6 : Fin 6 → Fin 2 → ℝ :=
  ![![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![1, 1], ![-1, -1]]

/-- The four points `±(1,0), ±(0,1)`. -/
def pts4 : Fin 4 → Fin 2 → ℝ :=
  ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]]

lemma pts6_ne (i : Fin 6) : pts6 i ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases i <;> simp [pts6] at h0 h1

lemma pts4_ne (i : Fin 4) : pts4 i ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases i <;> simp [pts4] at h0 h1

lemma pts6_npm : NoPositiveMultiple pts6 := by
  intro i j hij α hα h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases i <;> fin_cases j <;> simp [pts6] at hij h0 h1 <;> linarith

lemma pts4_npm : NoPositiveMultiple pts4 := by
  intro i j hij α hα h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases i <;> fin_cases j <;> simp [pts4] at hij h0 h1 <;> linarith

/-- A function with `φ z - φ (-z) = z` fails on the six points. -/
lemma fails_of_odd_part (φ : ℝ → ℝ) (hφ : ∀ z, φ z - φ (-z) = z) : FailsFor φ := by
  refine ⟨6, 2, pts6, pts6_ne, pts6_npm, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro hli
  have hrel : ∑ i : Fin 6, (![1, -1, 1, -1, -1, 1] : Fin 6 → ℝ) i •
      (fun w : Fin 2 → ℝ => φ (∑ k, w k * pts6 i k)) = 0 := by
    funext w
    have e1 := hφ (w 0)
    have e2 := hφ (w 1)
    have e3 := hφ (w 0 + w 1)
    rw [neg_add] at e3
    simp [Fin.sum_univ_succ, pts6]
    linarith
  have := hli _ hrel 0
  simp at this

/-- A function with `φ z + φ (-z) = 1` fails on the four points. -/
lemma fails_of_even_part (φ : ℝ → ℝ) (hφ : ∀ z, φ z + φ (-z) = 1) : FailsFor φ := by
  refine ⟨4, 2, pts4, pts4_ne, pts4_npm, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro hli
  have hrel : ∑ i : Fin 4, (![1, 1, -1, -1] : Fin 4 → ℝ) i •
      (fun w : Fin 2 → ℝ => φ (∑ k, w k * pts4 i k)) = 0 := by
    funext w
    have e1 := hφ (w 0)
    have e2 := hφ (w 1)
    simp [Fin.sum_univ_succ, pts4]
    linarith
  have := hli _ hrel 0
  simp at this

lemma softplus_odd (z : ℝ) :
    Real.log (1 + Real.exp z) - Real.log (1 + Real.exp (-z)) = z := by
  have h1 : (1 : ℝ) + Real.exp z = Real.exp z * (1 + Real.exp (-z)) := by
    rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
  have h2 : (0 : ℝ) < 1 + Real.exp (-z) := by positivity
  rw [h1, Real.log_mul (Real.exp_pos z).ne' h2.ne', Real.log_exp]
  ring

lemma relu_odd (z : ℝ) : max 0 z - max 0 (-z) = z := by
  rcases le_total 0 z with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

lemma sigmoid_even (z : ℝ) :
    1 / (1 + Real.exp (-z)) + 1 / (1 + Real.exp (- -z)) = 1 := by
  rw [neg_neg]
  have h1 : (0 : ℝ) < 1 + Real.exp (-z) := by positivity
  have h2 : (0 : ℝ) < 1 + Real.exp z := by positivity
  have h3 : Real.exp (-z) * Real.exp z = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  field_simp
  nlinarith [h3]

theorem main :
    (∀ φ : ℝ → ℝ, Continuous φ → (IndependentFor φ ↔ ¬ IsPolynomialFunction φ)) ∧
    IndependentFor (fun z => Real.log (1 + Real.exp z)) ∧
    IndependentFor (fun z => max 0 z) ∧
    IndependentFor (fun z => 1 / (1 + Real.exp (-z))) ∧
    FailsFor (fun z => Real.log (1 + Real.exp z)) ∧
    FailsFor (fun z => max 0 z) ∧
    FailsFor (fun z => 1 / (1 + Real.exp (-z))) :=
  ⟨fun φ hc => ⟨fun h hp => not_indep_of_poly φ hp h, indep_of_not_poly φ hc⟩,
    indep_of_not_poly _ softplus_ok.1 softplus_ok.2,
    indep_of_not_poly _ relu_ok.1 relu_ok.2,
    indep_of_not_poly _ sigmoid_ok.1 sigmoid_ok.2,
    fails_of_odd_part _ softplus_odd, fails_of_odd_part _ relu_odd,
    fails_of_even_part _ sigmoid_even⟩

end OMA.P_mo_336543_c2

theorem OMA.solution : type_of% @OMA.S_mo_336543_c2.main := OMA.P_mo_336543_c2.main
