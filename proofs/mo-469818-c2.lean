import OMAStatements.S_mo_469818_c2

namespace OMA.P_mo_469818_c2

open Matrix OMA.S_mo_469818_c2

variable {n : ℕ} [NeZero n]

local instance instFintypeZ : Fintype (ZMod n) := ZMod.fintype n

lemma omega_pow_n : omega n ^ n = 1 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  rw [omega, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hn, Complex.exp_two_pi_mul_I]

lemma omega_ne : omega n ≠ 0 := Complex.exp_ne_zero _

lemma star_omega : star (omega n) * omega n = 1 := by
  have h : ‖omega n‖ = 1 := by
    rw [omega, Complex.norm_exp]
    simp [Complex.div_re]
  have := Complex.normSq_eq_conj_mul_self (z := omega n)
  rw [Complex.normSq_eq_norm_sq, h] at this
  simpa using this.symm

lemma omega_mod (k : ℕ) : omega n ^ (k % n) = omega n ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k n, pow_add, pow_mul, omega_pow_n, one_pow, one_mul]

lemma omega_succ (j : ZMod n) : omega n ^ (j + 1).val = omega n * omega n ^ j.val := by
  rw [ZMod.val_add, omega_mod, pow_add, mul_comm, ZMod.val_one_eq_one_mod, omega_mod, pow_one]

lemma shift_mul (M : Matrix (ZMod n) (ZMod n) ℂ) (i j : ZMod n) :
    (shift n * M) i j = M (i - 1) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (i - 1)]
  · simp [shift]
  · intro k _ hk
    have : i ≠ k + 1 := fun h => hk (by rw [h]; ring)
    simp [shift, this]
  · simp

lemma shift_pow_apply (k : ℕ) (i j : ZMod n) :
    (shift n ^ k) i j = if i = j + k then 1 else 0 := by
  induction k generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ', shift_mul, ih]
    congr 1
    push_cast
    rw [sub_eq_iff_eq_add, add_assoc]

lemma shift_pow_n : shift n ^ n = 1 := by
  ext i j
  rw [shift_pow_apply, Matrix.one_apply]; simp

lemma clock_pow_n : clock n ^ n = 1 := by
  rw [clock, Matrix.diagonal_pow, ← Matrix.diagonal_one]
  congr 1
  ext j
  rw [Pi.pow_apply, ← pow_mul, mul_comm, pow_mul, omega_pow_n, one_pow]

lemma comm1 : clock n * shift n = omega n • (shift n * clock n) := by
  ext i j
  rw [clock, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal]
  by_cases h : i = j + 1
  · simp [shift, h, omega_succ]
  · simp [shift, h]

lemma comm2 (r : ℕ) : clock n * shift n ^ r = omega n ^ r • (shift n ^ r * clock n) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, comm1, mul_smul_comm, smul_smul,
      ← pow_succ, mul_assoc]

lemma comm3 (b r : ℕ) :
    clock n ^ b * shift n ^ r = omega n ^ (b * r) • (shift n ^ r * clock n ^ b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, comm2, smul_mul_assoc, smul_smul,
      mul_assoc]
    congr 1
    ring

lemma pauli_mul (a b r s : ℕ) :
    pauli n a b * pauli n r s = omega n ^ (b * r) • pauli n (a + r) (b + s) := by
  unfold pauli
  calc _ = shift n ^ a * (clock n ^ b * shift n ^ r) * clock n ^ s := by simp only [mul_assoc]
    _ = _ := by
      rw [comm3, mul_smul_comm, smul_mul_assoc, pow_add, pow_add]
      simp only [mul_assoc]

lemma pauli_pow (a b k : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ pauli n a b ^ k = c • pauli n (a * k) (b * k) := by
  induction k with
  | zero => exact ⟨1, one_ne_zero, by simp [pauli]⟩
  | succ k ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨c * omega n ^ (b * k * a), mul_ne_zero hc (pow_ne_zero _ omega_ne), ?_⟩
    rw [pow_succ, h, smul_mul_assoc, pauli_mul, smul_smul]
    rfl

lemma shift_unitary : shift n ∈ unitaryGroup (ZMod n) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext i j
  rw [shift_mul, Matrix.star_apply, Matrix.one_apply]
  by_cases h : i = j
  · simp [shift, h]
  · have : ¬ j = i - 1 + 1 := by simpa using fun h' => h h'.symm
    simp [shift, h, this]
    simpa using this

lemma clock_unitary : clock n ∈ unitaryGroup (ZMod n) ℂ := by
  rw [mem_unitaryGroup_iff', clock, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext j
  simp only [Pi.star_apply, star_pow]
  rw [← mul_pow, star_omega, one_pow]

lemma pauli_unitary (a b : ℕ) : pauli n a b ∈ unitaryGroup (ZMod n) ℂ :=
  mul_mem (pow_mem shift_unitary a) (pow_mem clock_unitary b)

/-- the congruence makes the two Pauli matrices anticommute -/
lemma anti {a b r s : ℕ} (h : 2 * ((a : ℤ) * s - (b : ℤ) * r) ≡ n [ZMOD 2 * n]) :
    pauli n a b * pauli n r s = - (pauli n r s * pauli n a b) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have key : omega n ^ (b * r) = - omega n ^ (s * a) := by
    obtain ⟨k, hk⟩ := h.dvd
    have hk' : (n : ℂ) - 2 * (a * s - b * r) = 2 * n * k := by exact_mod_cast hk
    rw [omega, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← mul_neg_one, ← Complex.exp_pi_mul_I,
      ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨k - 1, ?_⟩
    push_cast
    have ht : (Real.pi : ℂ) * Complex.I = (Real.pi * Complex.I / n) * n := by
      rw [div_mul_cancel₀ _ hn]
    linear_combination (Real.pi * Complex.I / n) * hk' + (1 - 2 * (k : ℂ)) * ht
  rw [pauli_mul, pauli_mul, key, neg_smul, add_comm a r, add_comm b s]

lemma phi_iff {U V P : Matrix (ZMod n) (ZMod n) ℂ} (hU : U ∈ unitaryGroup (ZMod n) ℂ)
    (hV : V ∈ unitaryGroup (ZMod n) ℂ) :
    phi U V P = 0 ↔ P * (U * Vᴴ) = - (U * Vᴴ * P) := by
  have h1 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
  have h2 : U * Uᴴ = 1 := mem_unitaryGroup_iff.1 hU
  have h3 : V * Vᴴ = 1 := mem_unitaryGroup_iff.1 hV
  have h4 : Vᴴ * V = 1 := mem_unitaryGroup_iff'.1 hV
  unfold phi
  constructor
  · intro h
    have h' := eq_neg_of_add_eq_zero_left h
    calc P * (U * Vᴴ) = (U * Uᴴ) * P * (U * Vᴴ) := by rw [h2, one_mul]
      _ = U * (Uᴴ * P * U) * Vᴴ := by simp only [mul_assoc]
      _ = - (U * Vᴴ * P * (V * Vᴴ)) := by
          rw [h']; simp only [mul_assoc, mul_neg, neg_mul]
      _ = _ := by rw [h3, mul_one]
  · intro h
    rw [add_eq_zero_iff_eq_neg]
    calc Uᴴ * P * U = Uᴴ * (P * (U * Vᴴ)) * V := by
          simp only [mul_assoc]; rw [h4, mul_one]
      _ = - ((Uᴴ * U) * (Vᴴ * P * V)) := by
          rw [h]; simp only [mul_assoc, mul_neg, neg_mul]
      _ = _ := by rw [h1, one_mul]

lemma shift_mult {k : ℕ} (h : n ∣ k) : shift n ^ k = 1 := by
  obtain ⟨m, rfl⟩ := h; rw [pow_mul, shift_pow_n, one_pow]

lemma clock_mult {k : ℕ} (h : n ∣ k) : clock n ^ k = 1 := by
  obtain ⟨m, rfl⟩ := h; rw [pow_mul, clock_pow_n, one_pow]

lemma even_of {a b : ℕ} {W : Matrix (ZMod n) (ZMod n) ℂ} (hW : W ∈ unitaryGroup (ZMod n) ℂ)
    (h : pauli n a b * W = - (W * pauli n a b)) : Even (n / Nat.gcd (Nat.gcd a b) n) := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  set g := Nat.gcd (Nat.gcd a b) n with hg
  set d := n / g with hd
  have hgn : g ∣ n := Nat.gcd_dvd_right _ _
  have hga : g ∣ a := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hgb : g ∣ b := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have hnd : g * d = n := Nat.mul_div_cancel' hgn
  obtain ⟨c, hc, hP⟩ := pauli_pow (n := n) a b d
  have e1 : n ∣ a * d := by conv_lhs => rw [← hnd]
                            exact Nat.mul_dvd_mul_right hga d
  have e2 : n ∣ b * d := by conv_lhs => rw [← hnd]
                            exact Nat.mul_dvd_mul_right hgb d
  have e3 : pauli n (a * d) (b * d) = 1 := by
    rw [pauli, shift_mult e1, clock_mult e2, mul_one]
  rw [e3] at hP
  have h2 : W * star W = 1 := mem_unitaryGroup_iff.1 hW
  have hs : SemiconjBy W (- pauli n a b) (pauli n a b) := by
    unfold SemiconjBy; rw [h, mul_neg]
  have hp := (hs.pow_right d).eq
  rw [hodd.neg_pow, hP] at hp
  have h0 : (2 * c) • W = 0 := by
    have : -(c • W) = c • W := by simpa using hp
    rw [two_mul, add_smul]
    nth_rewrite 1 [← this]
    simp
  have hW0 : W = 0 := (smul_eq_zero.1 h0).resolve_left (mul_ne_zero two_ne_zero hc)
  rw [hW0, zero_mul] at h2
  exact zero_ne_one h2

lemma exists_rs {a b : ℕ} (h : Even (n / Nat.gcd (Nat.gcd a b) n)) :
    ∃ r s : ℕ, 2 * ((a : ℤ) * s - (b : ℤ) * r) ≡ n [ZMOD 2 * n] := by
  obtain ⟨m, hm⟩ := h
  have hgn : Nat.gcd (Nat.gcd a b) n ∣ n := Nat.gcd_dvd_right _ _
  have hnd := Nat.mul_div_cancel' hgn
  rw [hm] at hnd
  have b1 := Nat.gcd_eq_gcd_ab (Nat.gcd a b) n
  have b2 := Nat.gcd_eq_gcd_ab a b
  set g := Nat.gcd (Nat.gcd a b) n
  set u := Nat.gcdA (Nat.gcd a b) n
  set v := Nat.gcdB (Nat.gcd a b) n
  set x := Nat.gcdA a b
  set y := Nat.gcdB a b
  have hn0 : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hnd' : (g : ℤ) * (m + m) = n := by exact_mod_cast hnd
  refine ⟨((-(y * u * m)) % n).toNat, ((x * u * m) % n).toNat, ?_⟩
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn0), Int.toNat_of_nonneg (Int.emod_nonneg _ hn0)]
  have q1 := Int.emod_add_mul_ediv (-(y * u * m)) n
  have q2 := Int.emod_add_mul_ediv (x * u * m) n
  rw [Int.modEq_iff_dvd]
  refine ⟨v * m + a * ((x * u * m) / n) - b * ((-(y * u * m)) / n), ?_⟩
  linear_combination (-1 : ℤ) * hnd' + 2 * m * b1 + 2 * m * u * b2 - 2 * a * q2 + 2 * b * q1

lemma phi_of {a b r s : ℕ} {C U V : Matrix (ZMod n) (ZMod n) ℂ}
    (hC : C ∈ unitaryGroup (ZMod n) ℂ) (hV : V ∈ unitaryGroup (ZMod n) ℂ)
    (h : 2 * ((a : ℤ) * s - (b : ℤ) * r) ≡ n [ZMOD 2 * n])
    (hc : C * pauli n a b = pauli n a b * C) (hU : U = C * pauli n r s * V) :
    phi U V (pauli n a b) = 0 := by
  have hU' : U ∈ unitaryGroup (ZMod n) ℂ := by
    rw [hU]; exact mul_mem (mul_mem hC (pauli_unitary r s)) hV
  have h3 : V * Vᴴ = 1 := mem_unitaryGroup_iff.1 hV
  rw [phi_iff hU' hV, hU, mul_assoc _ V, h3, mul_one, ← mul_assoc, ← hc, mul_assoc, anti h,
    mul_neg, mul_assoc]

lemma eq_zero_of_neg {M : Matrix (ZMod n) (ZMod n) ℂ} (h : M = -M) : M = 0 := by
  have h2 : (2 : ℂ) • M = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h]
    exact add_neg_cancel M
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

lemma part1 (hn : 2 ≤ n) : ¬ ∃ U₁ ∈ unitaryGroup (ZMod n) ℂ, ∃ U₂ ∈ unitaryGroup (ZMod n) ℂ,
      ∀ a b : Fin n, ¬ ((a : ℕ) = 0 ∧ (b : ℕ) = 0) → phi U₁ U₂ (pauli n a b) = 0 := by
  rintro ⟨U, hU, V, hV, h⟩
  have hX := (phi_iff hU hV).1 (h ⟨1, by omega⟩ ⟨0, by omega⟩ (by simp))
  have hZ := (phi_iff hU hV).1 (h ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp))
  have hXZ := (phi_iff hU hV).1 (h ⟨1, by omega⟩ ⟨1, by omega⟩ (by simp))
  have hW : U * Vᴴ ∈ unitaryGroup (ZMod n) ℂ := mul_mem hU (Unitary.star_mem hV)
  set W := U * Vᴴ
  simp only [pauli, pow_one, pow_zero, mul_one, one_mul] at hX hZ hXZ
  have k : shift n * clock n * W = W * (shift n * clock n) := by
    rw [mul_assoc, hZ, mul_neg, ← mul_assoc, hX, neg_mul, neg_neg, mul_assoc]
  rw [k] at hXZ
  replace hXZ := eq_zero_of_neg hXZ
  have hP := pauli_unitary (n := n) 1 1
  have hWP := mem_unitaryGroup_iff.1 (mul_mem hW hP)
  simp only [pauli, pow_one] at hWP
  rw [hXZ, zero_mul] at hWP
  exact zero_ne_one hWP

end OMA.P_mo_469818_c2

open OMA.P_mo_469818_c2 OMA.S_mo_469818_c2 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_469818_c2.main := by
  intro n _ hn
  refine ⟨part1 hn, ?_, ?_⟩
  · intro a b _
    constructor
    · rintro ⟨U, hU, V, hV, h⟩
      exact even_of (mul_mem hU (Unitary.star_mem hV)) ((phi_iff hU hV).1 h)
    · intro h
      obtain ⟨r, s, hrs⟩ := exists_rs h
      exact ⟨pauli n r s, pauli_unitary r s, 1, one_mem _,
        phi_of (one_mem _) (one_mem _) hrs (by simp) (by simp)⟩
  · intro a b _ U hU V hV
    constructor
    · intro h
      have hW := (phi_iff hU hV).1 h
      have hWu : U * Vᴴ ∈ unitaryGroup (ZMod n) ℂ := mul_mem hU (Unitary.star_mem hV)
      obtain ⟨r, s, hrs⟩ := exists_rs (even_of hWu hW)
      have hQ := pauli_unitary (n := n) r s
      have q1 : star (pauli n r s) * pauli n r s = 1 := mem_unitaryGroup_iff'.1 hQ
      have q2 : pauli n r s * star (pauli n r s) = 1 := mem_unitaryGroup_iff.1 hQ
      have h4 : Vᴴ * V = 1 := mem_unitaryGroup_iff'.1 hV
      have hA := anti hrs
      have hA' : pauli n a b * star (pauli n r s) = - (star (pauli n r s) * pauli n a b) := by
        calc _ = star (pauli n r s) * (pauli n r s * pauli n a b) * star (pauli n r s) := by
              rw [← mul_assoc, q1, one_mul]
          _ = - (star (pauli n r s) * pauli n a b * (pauli n r s * star (pauli n r s))) := by
              rw [← neg_eq_iff_eq_neg.2 hA]; simp only [mul_neg, neg_mul, mul_assoc]
          _ = _ := by rw [q2, mul_one]
      refine ⟨r, s, hrs, U * Vᴴ * star (pauli n r s), mul_mem hWu (Unitary.star_mem hQ), ?_, ?_⟩
      · rw [← mul_assoc (pauli n a b), hW, neg_mul, mul_assoc _ (pauli n a b), hA', mul_neg,
          neg_neg, mul_assoc]
      · rw [mul_assoc _ (star _), q1, mul_one, mul_assoc, h4, mul_one]
    · rintro ⟨r, s, hrs, C, hC, hc, hU'⟩
      exact phi_of hC hV hrs hc hU'
