import OMAStatements.S_mo_193974_c2

open Real Polynomial
namespace OMA.P_mo_193974_c2
open OMA.S_mo_193974_c2

noncomputable def C (N : ℕ) (A : ℤ) : ℝ := Real.cos (2 * π * ((A : ℝ) / N))

lemma C_natAbs (N : ℕ) (A : ℤ) : C N A = C N (A.natAbs : ℤ) := by
  unfold C
  rcases Int.natAbs_eq A with h | h
  · rw [← h]
  · conv_lhs => rw [h]
    rw [← Real.cos_neg]
    congr 1
    push_cast
    ring

lemma two_C (N : ℕ) (hN : 0 < N) (A : ℕ) :
    (2 * C N A : ℂ) = Complex.exp (2 * π * Complex.I / N) ^ A
      + Complex.exp (2 * π * Complex.I / N) ^ (A * (N - 1)) := by
  have h1 : Complex.exp (2 * π * Complex.I / N) ^ (A * (N - 1))
      = Complex.exp (-(2 * π * (A / N) * Complex.I)) := by
    rw [← Complex.exp_nat_mul]
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨A, ?_⟩
    have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    push_cast [Nat.cast_sub (show 1 ≤ N from hN)]
    field_simp
    ring
  rw [h1, ← Complex.exp_nat_mul]
  unfold C
  push_cast
  rw [Complex.two_cos]
  congr 2 <;> ring

lemma C_pow (N : ℕ) (hN : 0 < N) (A j : ℕ) :
    (2 * C N ((j * A : ℕ) : ℤ) : ℂ) = (Complex.exp (2 * π * Complex.I / N) ^ j) ^ A
      + (Complex.exp (2 * π * Complex.I / N) ^ j) ^ (A * (N - 1)) := by
  rw [two_C N hN, ← pow_mul, ← pow_mul, mul_assoc j]

lemma transfer (N : ℕ) (hN : 0 < N) (A B : ℤ) (j : ℕ) (hj : Nat.Coprime j N) (p q r : ℚ)
    (h : (p : ℝ) * C N A + q * C N B + r = 0) :
    (p : ℝ) * C N (j * A) + q * C N (j * B) + r = 0 := by
  have hz : IsPrimitiveRoot (Complex.exp (2 * π * Complex.I / N)) N :=
    Complex.isPrimitiveRoot_exp N hN.ne'
  have hz' := hz.pow_of_coprime j hj
  have e1 : ∀ A : ℤ, C N (j * A) = C N ((j * A.natAbs : ℕ) : ℤ) := by
    intro A
    rw [C_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
  rw [e1, e1]
  rw [C_natAbs N A, C_natAbs N B] at h
  set a := A.natAbs
  set b := B.natAbs
  let P : ℚ[X] := Polynomial.C p * (X ^ a + X ^ (a * (N - 1)))
    + Polynomial.C q * (X ^ b + X ^ (b * (N - 1))) + Polynomial.C (2 * r)
  have h0 : aeval (Complex.exp (2 * π * Complex.I / N)) P = 0 := by
    simp only [P, map_add, map_mul, aeval_C, aeval_X, map_pow, eq_ratCast]
    rw [← two_C N hN, ← two_C N hN]
    have := congrArg (fun x : ℝ => (2 * x : ℂ)) h
    push_cast at this ⊢
    linear_combination this
  have hd := minpoly.dvd ℚ _ h0
  rw [← cyclotomic_eq_minpoly_rat hz hN, cyclotomic_eq_minpoly_rat hz' hN] at hd
  obtain ⟨Q, hQ⟩ := hd
  have h1 : aeval (Complex.exp (2 * π * Complex.I / N) ^ j) P = 0 := by
    rw [hQ, map_mul, minpoly.aeval, zero_mul]
  simp only [P, map_add, map_mul, aeval_C, aeval_X, map_pow, eq_ratCast] at h1
  rw [← C_pow N hN, ← C_pow N hN] at h1
  have h2 : ((2 * ((p : ℝ) * C N ((j * a : ℕ) : ℤ) + q * C N ((j * b : ℕ) : ℤ) + r) : ℝ) : ℂ) = 0 := by
    push_cast at h1 ⊢
    linear_combination h1
  have h3 := Complex.ofReal_eq_zero.mp h2
  linarith

lemma C_eq (N : ℕ) (hN : 0 < N) (A B : ℤ) (h : C N A = C N B) :
    (N : ℤ) ∣ A - B ∨ (N : ℤ) ∣ A + B := by
  unfold C at h
  rw [Real.cos_eq_cos_iff] at h
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hp := Real.pi_ne_zero
  obtain ⟨k, h | h⟩ := h
  · left
    refine ⟨-k, ?_⟩
    field_simp at h
    have : (A : ℝ) - B = N * (-k) := by linarith
    exact_mod_cast this
  · right
    refine ⟨k, ?_⟩
    field_simp at h
    have : (A : ℝ) + B = N * k := by linarith
    exact_mod_cast this

lemma C_two (N : ℕ) (A : ℤ) : C N (2 * A) = 2 * C N A ^ 2 - 1 := by
  unfold C
  rw [← Real.cos_two_mul]
  congr 1
  push_cast
  ring

lemma C_half (M : ℕ) (A : ℤ) : C (2 * M) (2 * A) = C M A := by
  unfold C
  congr 2
  push_cast
  rw [mul_div_mul_left _ _ two_ne_zero]

lemma C_shift (M : ℕ) (hM : 0 < M) (A : ℤ) : C (2 * M) (A + M) = - C (2 * M) A := by
  unfold C
  rw [← Real.cos_add_pi]
  congr 1
  have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  push_cast
  field_simp

lemma C_odd (M : ℕ) (hM : 0 < M) (A : ℤ) (hA : Odd A) : C (2 * M) ((1 + M : ℕ) * A) = - C (2 * M) A := by
  obtain ⟨k, rfl⟩ := hA
  rw [← C_shift M hM]
  unfold C
  rw [← Real.cos_add_int_mul_two_pi _ (-k)]
  congr 1
  have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  push_cast
  field_simp
  ring

lemma C_even (M : ℕ) (hM : 0 < M) (A : ℤ) (hA : Even A) : C (2 * M) ((1 + M : ℕ) * A) = C (2 * M) A := by
  obtain ⟨k, rfl⟩ := hA
  unfold C
  rw [← Real.cos_add_int_mul_two_pi _ (-k)]
  congr 1
  have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  push_cast
  field_simp
  ring

lemma C_rat (N : ℕ) (hN : 0 < N) (A : ℤ) (h : ∃ q : ℚ, C N A = q) :
    (N : ℤ) ∣ 4 * A ∨ (N : ℤ) ∣ 6 * A := by
  have h1 := niven (θ := 2 * π * ((A : ℝ) / N)) ⟨2 * (A / N), by push_cast; ring⟩ h
  have h2 : C N A = -1 ∨ C N A = -1/2 ∨ C N A = 0 ∨ C N A = 1/2 ∨ C N A = 1 := by
    simpa [C] using h1
  have h4 : C N (2 * (2 * A)) = 1 ∨ C N (2 * (2 * A)) = C N (2 * A) := by
    rw [C_two N (2 * A), C_two N A]
    rcases h2 with h | h | h | h | h <;> rw [h] <;> norm_num
  have h5 : C N 0 = 1 := by simp [C]
  rcases h4 with h | h
  · rw [← h5] at h
    rcases C_eq N hN _ _ h with h | h <;> left <;> (convert h using 1; ring)
  · rcases C_eq N hN _ _ h with h | h
    · left
      obtain ⟨k, hk⟩ := h
      exact ⟨2 * k, by linarith⟩
    · right
      convert h using 1; ring

/-- the case of odd `N`. -/
lemma odd_case (N : ℕ) (hN : 0 < N) (hodd : Odd N) (A B : ℤ) (p q r : ℚ) (hp : p ≠ 0) (hq : q ≠ 0)
    (h : (p : ℝ) * C N A + q * C N B + r = 0) :
    (N : ℤ) ∣ 4 * A ∨ (N : ℤ) ∣ 6 * A ∨ (N : ℤ) ∣ A - B ∨ (N : ℤ) ∣ A + B ∨ (N : ℤ) ∣ 5 * A := by
  have hc : Nat.Coprime 2 N := (Nat.coprime_two_left).2 hodd
  have t1 := transfer N hN A B 2 hc p q r h
  have t2 := transfer N hN _ _ 2 hc p q r t1
  have t3 := transfer N hN _ _ 2 hc p q r t2
  push_cast at t1 t2 t3
  rw [C_two N A, C_two N B] at t1
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have key : ∀ x y : ℝ, (p : ℝ) * x + q * y + r = 0 →
      (p : ℝ) * (2 * x ^ 2 - 1) + q * (2 * y ^ 2 - 1) + r = 0 →
      2 * (p : ℝ) * (p + q) * x ^ 2 + 4 * p * r * x + (2 * r ^ 2 - p * q - q ^ 2 + r * q) = 0 := by
    intro x y h1 h2
    have hy : (q : ℝ) * y = -(p * x + r) := by linarith
    have : (q : ℝ) ^ 2 * y ^ 2 = (p * x + r) ^ 2 := by rw [← mul_pow, hy]; ring
    linear_combination (q : ℝ) * h2 - 2 * this
  have k1 := key _ _ h t1
  have t1' := transfer N hN A B 2 hc p q r h
  push_cast at t1'
  have t2' := t2
  rw [C_two N (2 * A), C_two N (2 * B)] at t2'
  have k2 := key _ _ t1' t2'
  rw [C_two N (2 * (2 * A)), C_two N (2 * (2 * B))] at t3
  have k3 := key _ _ t2 t3
  by_cases hpq : p + q = 0
  · have hpq' : (p : ℝ) + q = 0 := by exact_mod_cast hpq
    by_cases hr : r = 0
    · have : C N A = C N B := by
        have hr' : (r : ℝ) = 0 := by exact_mod_cast hr
        have : (p : ℝ) * (C N A - C N B) = 0 := by
          linear_combination h - hr' - C N B * hpq'
        have := (mul_eq_zero.mp this).resolve_left hp'
        linarith
      rcases C_eq N hN _ _ this with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr
      have : ∃ s : ℚ, C N A = s := by
        refine ⟨-(2 * r ^ 2 - p * q - q ^ 2 + r * q) / (4 * p * r), ?_⟩
        push_cast
        field_simp
        rw [hpq'] at k1
        linarith
      rcases C_rat N hN A this with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  · have hpq' : (p : ℝ) + q ≠ 0 := by exact_mod_cast hpq
    have two : ∀ x y : ℝ, 2 * (p : ℝ) * (p + q) * x ^ 2 + 4 * p * r * x + (2 * r ^ 2 - p * q - q ^ 2 + r * q) = 0 →
        2 * (p : ℝ) * (p + q) * y ^ 2 + 4 * p * r * y + (2 * r ^ 2 - p * q - q ^ 2 + r * q) = 0 → x ≠ y →
        (p + q) * (x + y) = -2 * r := by
      intro x y hx hy hxy
      have : (2 * p * (x - y)) * (((p : ℝ) + q) * (x + y) + 2 * r) = 0 := by
        linear_combination hx - hy
      have := (mul_eq_zero.mp this).resolve_left
        (mul_ne_zero (mul_ne_zero two_ne_zero hp') (sub_ne_zero.2 hxy))
      linarith
    have eqs : C N A = C N (2 * A) ∨ C N A = C N (2 * (2 * A)) ∨ C N (2 * A) = C N (2 * (2 * A)) := by
      by_contra hcon
      push Not at hcon
      obtain ⟨n1, n2, n3⟩ := hcon
      have u1 := two _ _ k1 k2 n1
      have u2 := two _ _ k1 k3 n2
      apply n3
      apply mul_left_cancel₀ hpq'
      linarith
    rcases eqs with h | h | h <;> rcases C_eq N hN _ _ h with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inl ⟨-4 * k, by linarith⟩
    · exact Or.inr (Or.inl ⟨2 * k, by linarith⟩)
    · exact Or.inr (Or.inl ⟨-2 * k, by linarith⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, by linarith⟩)))
    · exact Or.inl ⟨-2 * k, by linarith⟩
    · exact Or.inr (Or.inl ⟨k, by linarith⟩)

def Concl (N : ℕ) (A B : ℤ) : Prop :=
  (N : ℤ) ∣ 4 * A ∨ (N : ℤ) ∣ 6 * A ∨ (N : ℤ) ∣ 4 * B ∨ (N : ℤ) ∣ 6 * B ∨
    (N : ℤ) ∣ 2 * (A - B) ∨ (N : ℤ) ∣ 2 * (A + B) ∨ ((N : ℤ) ∣ 10 * A ∧ (N : ℤ) ∣ 10 * B)

lemma odd_concl (N : ℕ) (hN : 0 < N) (hodd : Odd N) (A B : ℤ) (p q r : ℚ) (hp : p ≠ 0) (hq : q ≠ 0)
    (h : (p : ℝ) * C N A + q * C N B + r = 0) :
    (N : ℤ) ∣ 4 * A ∨ (N : ℤ) ∣ 6 * A ∨ (N : ℤ) ∣ 4 * B ∨ (N : ℤ) ∣ 6 * B ∨
    (N : ℤ) ∣ (A - B) ∨ (N : ℤ) ∣ (A + B) ∨ ((N : ℤ) ∣ 5 * A ∧ (N : ℤ) ∣ 5 * B) := by
  have h1 := odd_case N hN hodd A B p q r hp hq h
  have h2 := odd_case N hN hodd B A q p r hq hp (by linarith)
  rcases h1 with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  rcases h2 with h' | h' | h' | h' | h'
  · exact Or.inr (Or.inr (Or.inl h'))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rwa [dvd_sub_comm])))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rwa [add_comm]))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, h'⟩)))))

lemma halve (M : ℕ) (hM : 0 < M) (hodd : Odd M) (A : ℤ) :
    ∃ (A' δ : ℤ) (e : ℚ), A = 2 * A' + δ * M ∧ e ≠ 0 ∧ C (2 * M) A = e * C M A' := by
  rcases Int.even_or_odd A with ⟨k, hk⟩ | hA
  · refine ⟨k, 0, 1, by omega, one_ne_zero, ?_⟩
    rw [show A = 2 * k by omega, C_half]; simp
  · have hM' : Odd (M : ℤ) := by exact_mod_cast hodd
    obtain ⟨k, hk⟩ := hA.add_odd hM'
    refine ⟨k, -1, -1, by omega, by norm_num, ?_⟩
    rw [← C_half M k, show 2 * k = A + M by omega, C_shift M hM]; simp

lemma square_eq (N : ℕ) (hN : 0 < N) (heven : Even N) (A B : ℤ)
    (h : C N A ^ 2 = C N B ^ 2) : Concl N A B := by
  obtain ⟨M, hM⟩ := heven
  obtain rfl : N = 2 * M := by omega
  have hM0 : 0 < M := by omega
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · rcases C_eq _ hN _ _ h with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2 * k, by linarith⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2 * k, by linarith⟩)))))
  · rw [← C_shift M hM0] at h
    rcases C_eq _ hN _ _ h with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2 * k + 1, ?_⟩))))
      push_cast at hk ⊢; linarith
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2 * k - 1, ?_⟩)))))
      push_cast at hk ⊢; linarith

lemma core (N : ℕ) : 0 < N → ∀ (A B : ℤ) (p q r : ℚ), p ≠ 0 → q ≠ 0 →
    (p : ℝ) * C N A + q * C N B + r = 0 → Concl N A B := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro hN A B p q r hp hq h
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  rcases Nat.even_or_odd N with hev | hodd
  swap
  · have := odd_concl N hN hodd A B p q r hp hq h
    have h5 : ∀ Z : ℤ, (N : ℤ) ∣ 5 * Z → (N : ℤ) ∣ 10 * Z := fun Z ⟨k, hk⟩ => ⟨2 * k, by linarith⟩
    have h6 : ∀ Z : ℤ, (N : ℤ) ∣ Z → (N : ℤ) ∣ 2 * Z := fun Z hZ => hZ.mul_left 2
    unfold Concl
    exact this.imp_right (Or.imp_right (Or.imp_right (Or.imp_right
      (Or.imp (h6 _) (Or.imp (h6 _) (And.imp (h5 A) (h5 B)))))))
  have hev' := hev
  obtain ⟨M, hM⟩ := hev
  obtain rfl : N = 2 * M := by omega
  have hM0 : 0 < M := by omega
  rcases Nat.even_or_odd M with hMe | hMo
  swap
  · obtain ⟨A', δ, e, hA, he, hCA⟩ := halve M hM0 hMo A
    obtain ⟨B', ε, f, hB, hf, hCB⟩ := halve M hM0 hMo B
    rw [hCA, hCB] at h
    have := odd_concl M hM0 hMo A' B' (p * e) (q * f) r (mul_ne_zero hp he) (mul_ne_zero hq hf)
      (by push_cast; linarith)
    unfold Concl
    push_cast
    rcases this with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
    · exact Or.inl ⟨k + 2 * δ, by rw [hA]; linear_combination 2 * hk⟩
    · exact Or.inr (Or.inl ⟨k + 3 * δ, by rw [hA]; linear_combination 2 * hk⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨k + 2 * ε, by rw [hB]; linear_combination 2 * hk⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k + 3 * ε, by rw [hB]; linear_combination 2 * hk⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨2 * k + δ - ε, by rw [hA, hB]; linear_combination 4 * hk⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨2 * k + δ + ε, by rw [hA, hB]; linear_combination 4 * hk⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨⟨2 * k + 5 * δ, by rw [hA]; linear_combination 4 * hk⟩,
         ⟨2 * l + 5 * ε, by rw [hB]; linear_combination 4 * hl⟩⟩)))))
  have cop : ∀ L : ℕ, Even L → Nat.Coprime (1 + L) (2 * L) := by
    intro L hL
    refine Nat.Coprime.mul_right ?_ (by simp)
    exact (Nat.coprime_two_right).2 (by rw [add_comm]; exact hL.add_one)
  have t := transfer (2 * M) hN A B (1 + M) (cop M hMe) p q r h
  have ratA : C (2 * M) A = 0 → Concl (2 * M) A B := by
    intro h0
    have := C_rat (2 * M) hN A ⟨0, by simpa using h0⟩
    exact this.imp_right Or.inl
  have ratB : C (2 * M) B = 0 → Concl (2 * M) A B := by
    intro h0
    have := C_rat (2 * M) hN B ⟨0, by simpa using h0⟩
    exact Or.inr (Or.inr (this.imp_right Or.inl))
  rcases Int.even_or_odd A with hA | hA <;> rcases Int.even_or_odd B with hB | hB
  · obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    obtain rfl : A = 2 * a := by omega
    obtain rfl : B = 2 * b := by omega
    rw [C_half, C_half] at h
    have := ih M (by omega) hM0 a b p q r hp hq h
    unfold Concl at this ⊢
    have g : ∀ x y : ℤ, y = 2 * x → (M : ℤ) ∣ x → ((2 * M : ℕ) : ℤ) ∣ y := by
      rintro x y rfl hx
      push_cast
      exact mul_dvd_mul_left 2 hx
    rcases this with h | h | h | h | h | h | ⟨h, h'⟩
    · exact Or.inl (g _ _ (by ring) h)
    · exact Or.inr (Or.inl (g _ _ (by ring) h))
    · exact Or.inr (Or.inr (Or.inl (g _ _ (by ring) h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (g _ _ (by ring) h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (g _ _ (by ring) h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (g _ _ (by ring) h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨g _ _ (by ring) h, g _ _ (by ring) h'⟩)))))
  · rw [C_even M hM0 A hA, C_odd M hM0 B hB] at t
    apply ratB
    have : (q : ℝ) * C (2 * M) B = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hq'
  · rw [C_odd M hM0 A hA, C_even M hM0 B hB] at t
    apply ratA
    have : (p : ℝ) * C (2 * M) A = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hp'
  rw [C_odd M hM0 A hA, C_odd M hM0 B hB] at t
  have hpq : (p : ℝ) * C (2 * M) A = - (q * C (2 * M) B) := by linarith
  have hsq : (p : ℝ) ^ 2 * C (2 * M) A ^ 2 = q ^ 2 * C (2 * M) B ^ 2 := by
    rw [← mul_pow, hpq]; ring
  have dA : C M A = 2 * C (2 * M) A ^ 2 - 1 := by rw [← C_half, C_two]
  have dB : C M B = 2 * C (2 * M) B ^ 2 - 1 := by rw [← C_half, C_two]
  have rel : ((p ^ 2 : ℚ) : ℝ) * C M A + ((-q ^ 2 : ℚ) : ℝ) * C M B + ((p ^ 2 - q ^ 2 : ℚ) : ℝ) = 0 := by
    rw [dA, dB]; push_cast; linear_combination 2 * hsq
  have fin : (p : ℝ) ^ 2 = q ^ 2 → Concl (2 * M) A B := by
    intro e
    apply square_eq (2 * M) hN hev' A B
    rw [← e] at hsq
    exact mul_left_cancel₀ (pow_ne_zero 2 hp') hsq
  obtain ⟨L, hL⟩ := hMe
  obtain rfl : M = 2 * L := by omega
  have hL0 : 0 < L := by omega
  rcases Nat.even_or_odd L with hLe | hLo
  · have t := transfer (2 * L) hM0 A B (1 + L) (cop L hLe) _ _ _ rel
    rw [C_odd L hL0 A hA, C_odd L hL0 B hB] at t
    apply fin
    push_cast at t rel
    linarith
  · have hL' : Odd (L : ℤ) := by exact_mod_cast hLo
    obtain ⟨a, ha⟩ := hA.add_odd hL'
    obtain ⟨b, hb⟩ := hB.add_odd hL'
    have eA : C (2 * L) A = - C L a := by
      rw [← C_half L a, show 2 * a = A + L by omega, C_shift L hL0]; simp
    have eB : C (2 * L) B = - C L b := by
      rw [← C_half L b, show 2 * b = B + L by omega, C_shift L hL0]; simp
    have rel' : ((p ^ 2 : ℚ) : ℝ) * C L a + ((-q ^ 2 : ℚ) : ℝ) * C L b + ((q ^ 2 - p ^ 2 : ℚ) : ℝ) = 0 := by
      rw [eA, eB] at rel
      push_cast at rel ⊢
      linarith
    have t := transfer L hL0 a b 2 ((Nat.coprime_two_left).2 hLo) _ _ _ rel'
    push_cast at t rel'
    rw [C_two, C_two] at t
    have e1 : (p : ℝ) ^ 2 * (C L a - 1) = q ^ 2 * (C L b - 1) := by linarith
    have e2 : (p : ℝ) ^ 2 * (C L a - 1) * (C L a + 1) = q ^ 2 * (C L b - 1) * (C L b + 1) := by
      linear_combination t / 2
    have e3 : (p : ℝ) ^ 2 * (C L a - 1) * (C L a - C L b) = 0 := by
      linear_combination e2 - (C L b + 1) * e1
    rcases mul_eq_zero.mp e3 with e | e
    · have e := (mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 hp')
      apply ratA
      have : C (2 * (2 * L)) A ^ 2 = 0 := by
        rw [eA] at dA; linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    · by_cases e0 : C L a - 1 = 0
      · apply ratA
        have : C (2 * (2 * L)) A ^ 2 = 0 := by
          rw [eA] at dA; linarith
        exact pow_eq_zero_iff (two_ne_zero) |>.mp this
      · apply fin
        have : C L b - 1 = C L a - 1 := by linarith
        rw [this] at e1
        exact mul_right_cancel₀ e0 e1

lemma dep_iff (c d : ℚ) : Dependent c d ↔ ∃ p q r : ℚ, (p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) ∧
    (p : ℝ) * Real.sin (π * c) + q * Real.sin (π * d) + r = 0 := by
  unfold Dependent
  rw [Fintype.not_linearIndependent_iff]
  constructor
  · rintro ⟨g, hg, i, hi⟩
    refine ⟨g 0, g 1, g 2, ?_, ?_⟩
    · fin_cases i <;> simp_all
    · simpa [Fin.sum_univ_three, Rat.smul_def] using hg
  · rintro ⟨p, q, r, hne, h⟩
    refine ⟨![p, q, r], ?_, ?_⟩
    · simpa [Fin.sum_univ_three, Rat.smul_def] using h
    · rcases hne with h | h | h
      · exact ⟨0, by simpa using h⟩
      · exact ⟨1, by simpa using h⟩
      · exact ⟨2, by simpa using h⟩

lemma four (c : ℚ) (k : ℤ) (h : 1 - 2 * c = k) : NivenClass c := by
  rcases Int.even_or_odd k with ⟨l, hl⟩ | ⟨l, hl⟩
  · refine Or.inr (Or.inl ⟨-l, ?_⟩)
    rw [hl] at h; push_cast at h ⊢; linarith
  · refine Or.inl ⟨-l, ?_⟩
    rw [hl] at h; push_cast at h ⊢; linarith

lemma six (c : ℚ) (k : ℤ) (h : 3 / 2 - 3 * c = k) : NivenClass c := by
  obtain ⟨l, hl | hl | hl⟩ : ∃ l : ℤ, k = 3 * l ∨ k = 3 * l + 1 ∨ k = 3 * l + 2 :=
    ⟨k / 3, by omega⟩ <;> rw [hl] at h <;> push_cast at h
  · exact Or.inr (Or.inl ⟨-l, by push_cast; linarith⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨-l, by push_cast; linarith⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨-l, by push_cast; linarith⟩))

lemma ten (c : ℚ) (k : ℤ) (h : 5 / 2 - 5 * c = k) :
    NivenClass c ∨ CongrPlusMinus c (1 / 10) ∨ CongrPlusMinus c (3 / 10) := by
  obtain ⟨l, hl | hl | hl | hl | hl⟩ : ∃ l : ℤ, k = 5 * l ∨ k = 5 * l + 1 ∨ k = 5 * l + 2 ∨
      k = 5 * l + 3 ∨ k = 5 * l + 4 := ⟨k / 5, by omega⟩ <;> rw [hl] at h <;> push_cast at h
  · exact Or.inl (Or.inr (Or.inl ⟨-l, by push_cast; linarith⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨-l, by push_cast; linarith⟩))
  · exact Or.inr (Or.inl (Or.inl ⟨-l, by push_cast; linarith⟩))
  · exact Or.inr (Or.inl (Or.inr ⟨-l, by push_cast; linarith⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨-l, by push_cast; linarith⟩))

lemma pm_trans (c d u : ℚ) (hc : CongrPlusMinus c u) (hd : CongrPlusMinus d u) :
    CongrPlusMinus c d := by
  rcases hc with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rcases hd with ⟨l, hl⟩ | ⟨l, hl⟩
  · exact Or.inl ⟨k - l, by push_cast; linarith⟩
  · exact Or.inr ⟨k + l, by push_cast; linarith⟩
  · exact Or.inr ⟨k + l, by push_cast; linarith⟩
  · exact Or.inl ⟨k - l, by push_cast; linarith⟩

lemma forward (c d : ℚ) (h : Dependent c d) : NivenClass c ∨ NivenClass d ∨ CongrPlusMinus c d ∨
      (CongrPlusMinus c (1 / 10) ∧ CongrPlusMinus d (3 / 10)) ∨
      (CongrPlusMinus c (3 / 10) ∧ CongrPlusMinus d (1 / 10)) := by
  rw [dep_iff] at h
  obtain ⟨p, q, r, hne, h⟩ := h
  obtain ⟨N, A, B, hN, hA, hB⟩ : ∃ (N : ℕ) (A B : ℤ), 0 < N ∧ (A : ℚ) = N * (1 / 4 - c / 2) ∧
      (B : ℚ) = N * (1 / 4 - d / 2) := by
    refine ⟨4 * c.den * d.den, (c.den - 2 * c.num) * d.den, (d.den - 2 * d.num) * c.den,
      by have := c.den_pos; have := d.den_pos; positivity, ?_, ?_⟩
    · have h1 : (c.den : ℚ) * c = c.num := by rw [mul_comm]; exact Rat.mul_den_eq_num c
      push_cast; rw [← h1]; ring
    · have h1 : (d.den : ℚ) * d = d.num := by rw [mul_comm]; exact Rat.mul_den_eq_num d
      push_cast; rw [← h1]; ring
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have sinC : ∀ (c : ℚ) (A : ℤ), (A : ℚ) = N * (1 / 4 - c / 2) → Real.sin (π * c) = C N A := by
    intro c A hA
    have hA' : (A : ℝ) = N * (1 / 4 - c / 2) := by
      have := congrArg (fun x : ℚ => (x : ℝ)) hA
      push_cast at this
      exact this
    unfold C
    rw [hA', mul_div_cancel_left₀ _ hNr, ← Real.cos_pi_div_two_sub]
    congr 1
    ring
  rw [sinC c A hA, sinC d B hB] at h
  have dv : ∀ (n : ℤ) (Z : ℤ) (z : ℚ), (Z : ℚ) = N * z → (N : ℤ) ∣ Z → ∃ k : ℤ, z = k := by
    rintro - Z z hZ ⟨k, hk⟩
    refine ⟨k, mul_left_cancel₀ hN' ?_⟩
    rw [← hZ, hk]; push_cast; ring
  have r4 : ∀ (c : ℚ) (A : ℤ), (A : ℚ) = N * (1 / 4 - c / 2) → (N : ℤ) ∣ 4 * A → NivenClass c := by
    intro c A hA hd
    obtain ⟨k, hk⟩ := dv 0 _ (1 - 2 * c) (by push_cast; rw [hA]; ring) hd
    exact four c k hk
  have r6 : ∀ (c : ℚ) (A : ℤ), (A : ℚ) = N * (1 / 4 - c / 2) → (N : ℤ) ∣ 6 * A → NivenClass c := by
    intro c A hA hd
    obtain ⟨k, hk⟩ := dv 0 _ (3 / 2 - 3 * c) (by push_cast; rw [hA]; ring) hd
    exact six c k hk
  by_cases hp : p = 0
  · by_cases hq : q = 0
    · subst hp hq
      simp at h hne
      exact absurd h hne
    · right; left
      have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
      rcases C_rat N hN B ⟨-r / q, by push_cast; field_simp; subst hp; push_cast at h; linarith⟩ with h | h
      · exact r4 d B hB h
      · exact r6 d B hB h
  by_cases hq : q = 0
  · left
    have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
    rcases C_rat N hN A ⟨-r / p, by push_cast; field_simp; subst hq; push_cast at h; linarith⟩ with h | h
    · exact r4 c A hA h
    · exact r6 c A hA h
  rcases core N hN A B p q r hp hq h with h | h | h | h | h | h | ⟨h, h'⟩
  · exact Or.inl (r4 c A hA h)
  · exact Or.inl (r6 c A hA h)
  · exact Or.inr (Or.inl (r4 d B hB h))
  · exact Or.inr (Or.inl (r6 d B hB h))
  · obtain ⟨k, hk⟩ := dv 0 _ (d - c) (by push_cast; rw [hA, hB]; ring) h
    exact Or.inr (Or.inr (Or.inl (Or.inl ⟨-k, by push_cast; linarith⟩)))
  · obtain ⟨k, hk⟩ := dv 0 _ (1 - c - d) (by push_cast; rw [hA, hB]; ring) h
    exact Or.inr (Or.inr (Or.inl (Or.inr ⟨1 - k, by push_cast; linarith⟩)))
  · obtain ⟨k, hk⟩ := dv 0 _ (5 / 2 - 5 * c) (by push_cast; rw [hA]; ring) h
    obtain ⟨l, hl⟩ := dv 0 _ (5 / 2 - 5 * d) (by push_cast; rw [hB]; ring) h'
    have h1 := ten c k hk
    have h2 := ten d l hl
    rcases h1 with h1 | h1 | h1
    · exact Or.inl h1
    · rcases h2 with h2 | h2 | h2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl (pm_trans c d _ h1 h2)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
    · rcases h2 with h2 | h2 | h2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))
      · exact Or.inr (Or.inr (Or.inl (pm_trans c d _ h1 h2)))

/-- a rational sign relates the sines of congruent arguments. -/
lemma sin_congr (c u : ℚ) (h : CongrPlusMinus c u) :
    ∃ e : ℚ, e ≠ 0 ∧ (e = 1 ∨ e = -1) ∧ Real.sin (π * c) = e * Real.sin (π * u) := by
  have key : ∀ (v : ℚ) (k : ℤ), Real.sin (π * ((v + k : ℚ) : ℝ)) = ((-1 : ℝ) ^ k) * Real.sin (π * v) := by
    intro v k
    rw [← Real.sin_add_int_mul_pi]
    congr 1; push_cast; ring
  rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> rw [key] <;>
    rcases Int.even_or_odd k with hk | hk <;> rw [hk.neg_one_zpow]
  · exact ⟨1, by norm_num, Or.inl rfl, by simp⟩
  · exact ⟨-1, by norm_num, Or.inr rfl, by simp⟩
  · exact ⟨-1, by norm_num, Or.inr rfl, by simp⟩
  · exact ⟨1, by norm_num, Or.inl rfl, by simp⟩

lemma niven_sin_rat (c : ℚ) (h : NivenClass c) : ∃ e : ℚ, Real.sin (π * c) = e := by
  have g : ∀ u s : ℚ, Real.sin (π * u) = s → CongrPlusMinus c u → ∃ e : ℚ, Real.sin (π * c) = e := by
    intro u s hs hc
    obtain ⟨e, -, -, he⟩ := sin_congr c u hc
    exact ⟨e * s, by rw [he, hs]; push_cast; rfl⟩
  have s6 : Real.sin (π * ((1 / 6 : ℚ) : ℝ)) = ((1 / 2 : ℚ) : ℝ) := by
    rw [show π * ((1 / 6 : ℚ) : ℝ) = π / 6 by push_cast; ring, Real.sin_pi_div_six]; norm_num
  rcases h with h | h | h | h
  · exact g 0 0 (by simp) (Or.inl h)
  · exact g (1 / 2) 1 (by
      rw [show π * ((1 / 2 : ℚ) : ℝ) = π / 2 by push_cast; ring, Real.sin_pi_div_two]; norm_num) (Or.inl h)
  · exact g (1 / 6) (1 / 2) s6 (Or.inl h)
  · exact g (1 / 6) (1 / 2) s6 (Or.inr (by convert h using 1; norm_num))

lemma tenth : Real.sin (π * ((3 / 10 : ℚ) : ℝ)) - Real.sin (π * ((1 / 10 : ℚ) : ℝ)) = 1 / 2 := by
  have h3 : Real.sin (π * ((3 / 10 : ℚ) : ℝ)) = Real.cos (π / 5) := by
    rw [← Real.cos_pi_div_two_sub]; congr 1; push_cast; ring
  have h1 : Real.sin (π * ((1 / 10 : ℚ) : ℝ)) = 2 * Real.cos (π / 5) ^ 2 - 1 := by
    rw [← Real.cos_two_mul, ← Real.cos_pi_div_two_sub]; congr 1; push_cast; ring
  rw [h3, h1, Real.cos_pi_div_five]
  have : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination (-1 / 8) * this

lemma dep_symm (c d : ℚ) (h : Dependent c d) : Dependent d c := by
  rw [dep_iff] at h ⊢
  obtain ⟨p, q, r, hne, h⟩ := h
  exact ⟨q, p, r, by tauto, by linarith⟩

lemma dep_tenth (c d : ℚ) (hc : CongrPlusMinus c (1 / 10)) (hd : CongrPlusMinus d (3 / 10)) :
    Dependent c d := by
  rw [dep_iff]
  obtain ⟨e, he, he', h1⟩ := sin_congr c _ hc
  obtain ⟨f, hf, hf', h2⟩ := sin_congr d _ hd
  refine ⟨-e, f, -1 / 2, Or.inl (neg_ne_zero.2 he), ?_⟩
  have e2 : (e : ℝ) * e = 1 := by rcases he' with rfl | rfl <;> norm_num
  have f2 : (f : ℝ) * f = 1 := by rcases hf' with rfl | rfl <;> norm_num
  rw [h1, h2]
  push_cast
  have := tenth
  push_cast at this
  linear_combination this - Real.sin (π * (1 / 10)) * e2 + Real.sin (π * (3 / 10)) * f2

lemma dep_niven (c d : ℚ) (hc : NivenClass c) : Dependent c d := by
  rw [dep_iff]
  obtain ⟨e, he⟩ := niven_sin_rat c hc
  exact ⟨1, 0, -e, Or.inl one_ne_zero, by rw [he]; push_cast; ring⟩

lemma full (c d : ℚ) : Dependent c d ↔ NivenClass c ∨ NivenClass d ∨ CongrPlusMinus c d ∨
      (CongrPlusMinus c (1 / 10) ∧ CongrPlusMinus d (3 / 10)) ∨
      (CongrPlusMinus c (3 / 10) ∧ CongrPlusMinus d (1 / 10)) := by
  refine ⟨forward c d, ?_⟩
  rintro (h | h | h | ⟨h, h'⟩ | ⟨h, h'⟩)
  · exact dep_niven c d h
  · exact dep_symm _ _ (dep_niven d c h)
  · rw [dep_iff]
    obtain ⟨e, he, -, h1⟩ := sin_congr c d h
    exact ⟨1, -e, 0, Or.inl one_ne_zero, by rw [h1]; push_cast; ring⟩
  · exact dep_tenth c d h h'
  · exact dep_symm _ _ (dep_tenth d c h' h)

lemma pin (c u : ℚ) (h0 : 0 < c) (h1 : c < 1 / 2) (hu : -1 / 2 ≤ u) (hu' : u ≤ 1 / 2)
    (h : CongrModOne c u) : c = u := by
  obtain ⟨k, hk⟩ := h
  have a : (-1 : ℚ) < k := by linarith
  have b : (k : ℚ) < 1 := by linarith
  have a' : (-1 : ℤ) < k := by exact_mod_cast a
  have b' : k < (1 : ℤ) := by exact_mod_cast b
  obtain rfl : k = 0 := by omega
  simpa using hk

lemma pin_pm (c u : ℚ) (h0 : 0 < c) (h1 : c < 1 / 2) (hu : 0 ≤ u) (hu' : u ≤ 1 / 2)
    (h : CongrPlusMinus c u) : c = u := by
  rcases h with h | h
  · exact pin c u h0 h1 (by linarith) hu' h
  · have := pin c (-u) h0 h1 (by linarith) (by linarith) h
    linarith

lemma pin_niven (c : ℚ) (h0 : 0 < c) (h1 : c < 1 / 2) (h : NivenClass c) : c = 1 / 6 := by
  rcases h with h | h | h | h
  · have := pin c _ h0 h1 (by norm_num) (by norm_num) h; linarith
  · have := pin c _ h0 h1 (by norm_num) (by norm_num) h; linarith
  · exact pin c _ h0 h1 (by norm_num) (by norm_num) h
  · have := pin c _ h0 h1 (by norm_num) (by norm_num) h; linarith

lemma q2 (c d : ℚ) (h0 : 0 < c) (h1 : c < 1 / 2) (h2 : 0 < d) (h3 : d < 1 / 2) (h : Dependent c d) :
    c = 1 / 6 ∨ d = 1 / 6 ∨ c = d ∨ (c = 1 / 10 ∧ d = 3 / 10) ∨ (c = 3 / 10 ∧ d = 1 / 10) := by
  rcases (full c d).1 h with h | h | h | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact Or.inl (pin_niven c h0 h1 h)
  · exact Or.inr (Or.inl (pin_niven d h2 h3 h))
  · exact Or.inr (Or.inr (Or.inl (pin_pm c d h0 h1 h2.le h3.le h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨pin_pm c _ h0 h1 (by norm_num) (by norm_num) h,
      pin_pm d _ h2 h3 (by norm_num) (by norm_num) h'⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨pin_pm c _ h0 h1 (by norm_num) (by norm_num) h,
      pin_pm d _ h2 h3 (by norm_num) (by norm_num) h'⟩)))

lemma pm_refl (c : ℚ) : CongrPlusMinus c c := Or.inl ⟨0, by simp⟩

end OMA.P_mo_193974_c2

open OMA.P_mo_193974_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_193974_c2.main := by
  refine ⟨full, ?_, ?_⟩
  · intro c h0 h1 h
    rcases q2 c (1 / 18) h0 h1 (by norm_num) (by norm_num) h with h | h | h | ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inr h
    · norm_num at h
    · exact Or.inl h
    · norm_num at h
    · norm_num at h
  · intro c d h0 h1 h2 h3 hc hd
    constructor
    · intro h
      rcases q2 c d h0 h1 h2 h3 h with h | h | h
      · exact absurd h hc
      · exact absurd h hd
      · exact h
    · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact (full _ _).2 (Or.inr (Or.inr (Or.inl (pm_refl _))))
      · exact dep_tenth _ _ (pm_refl _) (pm_refl _)
      · exact dep_symm _ _ (dep_tenth _ _ (pm_refl _) (pm_refl _))
