import OMAStatements.S_mo_363689_c2
import Mathlib
namespace OMA.P_mo_363689_c2
/-! arithmetic -/
lemma neg_range : ∀ x ∈ Finset.Icc (-52:ℤ) (-1), ¬ IsSquare ((4*x+1)*(x^2+52*x+16)) := by
  decide +kernel

lemma mod7 (a b : ℤ) (h : 16*b^2 = 7*a^4+206*a^2+7) : False := by
  have h7 : ∀ u v : ZMod 7, 16*v^2 = 7*u^4+206*u^2+7 → u = 0 := by decide +kernel
  have h7' : ∀ u v : ZMod 7, 16*v^2 = 7*u^4+206*u^2+7 → v = 0 := by decide +kernel
  have hc : (16*(b:ZMod 7)^2 = 7*(a:ZMod 7)^4+206*(a:ZMod 7)^2+7) := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 7) h
  obtain ⟨c, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 7).1 (h7 _ _ hc)
  obtain ⟨d, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b 7).1 (h7' _ _ hc)
  push_cast at h
  have h1 : 16*7*d^2 = 7^4*c^4 + 206*7*c^2+1 := by linarith
  omega

lemma pos_sq {X Q Z : ℤ} (hX : 0 < X) (h : IsCoprime X Q) (e : X*Q = Z^2) :
    ∃ a b : ℤ, X = a^2 ∧ Q = b^2 := by
  have hQ : 0 ≤ Q := by
    by_contra hh
    push Not at hh
    nlinarith [sq_nonneg Z, mul_pos_of_neg_of_neg (neg_neg_of_pos hX) hh]
  obtain ⟨a, ha⟩ := Int.sq_of_isCoprime h e
  obtain ⟨b, hb⟩ := Int.sq_of_isCoprime h.symm (by rw [mul_comm]; exact e)
  refine ⟨a, b, ?_, ?_⟩
  · rcases ha with ha | ha
    · exact ha
    · nlinarith [sq_nonneg a]
  · rcases hb with hb | hb
    · exact hb
    · nlinarith [sq_nonneg b]

lemma cop {X Q : ℤ} (h : ¬ (7:ℤ) ∣ X) (u v : ℤ) (k : ℕ) (e : u*X+v*Q = 7^k) : IsCoprime X Q := by
  have h7 : IsCoprime X ((7:ℤ)^k) :=
    (((Int.prime_iff_natAbs_prime.2 (by norm_num)).coprime_iff_not_dvd.2 h).symm).pow_right
  obtain ⟨r, s, hrs⟩ := h7
  exact ⟨r+s*u, s*v, by rw [← hrs, ← e]; ring⟩

lemma sq_both (X Q Z : ℤ) (hX : 0 < X) (h16 : 16*Q = X^2+206*X+49) (e : X*Q = Z^2) :
    ∃ a b : ℤ, X = a^2 ∧ Q = b^2 := by
  by_cases h : (7:ℤ) ∣ X
  swap
  · exact pos_sq hX (cop h (-(X+206)) 16 2 (by linear_combination h16)) e
  obtain ⟨X, rfl⟩ := h
  have hq : (7:ℤ) ∣ Q := by
    have : 16*Q = 7*(7*X^2+206*X+7) := by linarith
    omega
  obtain ⟨Q, rfl⟩ := hq
  have hz : (7:ℤ) ∣ Z := by
    have : (7:ℤ) ∣ Z^2 := ⟨7*X*Q, by rw [← e]; ring⟩
    exact (Int.prime_iff_natAbs_prime.2 (by norm_num)).dvd_of_dvd_pow this
  obtain ⟨Z, rfl⟩ := hz
  have e1 : X*Q = Z^2 := by linarith
  have h1 : 16*Q = 7*X^2+206*X+7 := by linarith
  have hX1 : 0 < X := by omega
  by_cases h : (7:ℤ) ∣ X
  swap
  · obtain ⟨a, b, rfl, rfl⟩ := pos_sq hX1 (cop h (-(7*X+206)) 16 1 (by linear_combination h1)) e1
    exact (mod7 a b (by rw [h1]; ring)).elim
  obtain ⟨X, rfl⟩ := h
  have hq : (7:ℤ) ∣ Q := by
    have : 16*Q = 7*(49*X^2+206*X+1) := by linarith
    omega
  obtain ⟨Q, rfl⟩ := hq
  have hz : (7:ℤ) ∣ Z := by
    have : (7:ℤ) ∣ Z^2 := ⟨7*X*Q, by rw [← e1]; ring⟩
    exact (Int.prime_iff_natAbs_prime.2 (by norm_num)).dvd_of_dvd_pow this
  obtain ⟨Z, rfl⟩ := hz
  obtain ⟨a, b, rfl, rfl⟩ := pos_sq (X := X) (Q := Q) (Z := Z) (by omega)
    ⟨-(49*X+206), 16, by linarith⟩ (by linarith)
  exact ⟨7*a, 7*b, by ring, by ring⟩

lemma int_pts (x Y : ℤ) (h : Y^2 = (4*x+1)*(x^2+52*x+16)) : x = 0 ∨ x = 12 := by
  rcases lt_or_ge x 0 with hx | hx
  · exfalso
    have h52 : -52 ≤ x := by
      by_contra hh
      push Not at hh
      nlinarith [sq_nonneg Y, mul_pos_of_neg_of_neg (show 4*x+1 < 0 by omega) (show x < 0 by omega), mul_pos_of_neg_of_neg (show x+52 < 0 by omega) (show x < 0 by omega)]
    exact neg_range x (Finset.mem_Icc.2 ⟨h52, by omega⟩) ⟨Y, by rw [← h]; ring⟩
  obtain ⟨a, b, ha, hb⟩ := sq_both (4*x+1) (x^2+52*x+16) Y (by omega) (by ring) h.symm
  wlog hb0 : 0 ≤ b generalizing b
  · exact this (-b) (by rw [hb]; ring) (by omega)
  obtain ⟨d, hd⟩ : ∃ d, d = x+26-b := ⟨_, rfl⟩
  have hd1 : d*(2*(x+26)-d) = 660 := by subst hd; linear_combination hb
  have hdp : 0 < d := by
    by_contra hh
    push Not at hh
    nlinarith
  have hdl : d ≤ 25 := by nlinarith
  have sq : ∀ n : ℤ, (4*x+1 = n) → IsSquare n := fun n hn => ⟨a, by rw [← hn, ha]; ring⟩
  interval_cases d <;> first
    | (exfalso; omega)
    | (left; omega)
    | (right; omega)
    | (exfalso
       have h1 : x = 140 := by omega
       exact absurd (sq 561 (by omega)) (by decide +kernel))
    | (exfalso
       have h1 : x = 32 := by omega
       exact absurd (sq 129 (by omega)) (by decide +kernel))

/-! 2-adic part -/
/-- 2-adic valuation is `k` or `-k` with `k ≥ 1`. -/
def G (k : ℕ) (X : ℚ) : Prop := 1 ≤ k ∧ ∃ a b : ℤ, Odd a ∧ Odd b ∧
  (X * (2^k*b) = a ∨ X * b = 2^k*a)

lemma odd_ne {a : ℤ} (h : Odd a) : a ≠ 0 := by rintro rfl; exact absurd h (by decide)

lemma G_unique_aux {k l : ℕ} {a b c d : ℤ} (ha : Odd a) (hd : Odd d) 
    (h : 2^k*(a*d) = 2^l*(c*b)) : l ≤ k := by
  by_contra hh
  push Not at hh
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hh
  have : a*d = 2*(2^m*(c*b)) := by
    have : (2:ℤ)^k ≠ 0 := by positivity
    apply mul_left_cancel₀ this
    rw [h]; ring
  have h2 := ha.mul hd
  rw [this] at h2
  exact (Int.not_odd_iff_even.2 ⟨_, two_mul _⟩) h2

lemma quad {X : ℚ} (h : X^2+206*X+49 = 0) : False := by
  have h1 : IsSquare (10560:ℚ) := ⟨X+103, by linear_combination -h⟩
  exact absurd h1 (by decide +kernel)

/-- the doubling step -/
lemma G_double {k : ℕ} {X X' : ℚ} (h : G k X)
    (e : X' * (4*X*(X^2+206*X+49)) = (X^2-49)^2) :
    1 ≤ k+2 ∧ ∃ a b : ℤ, Odd a ∧ Odd b ∧ X' * (2^(k+2)*b) = a := by
  obtain ⟨hk, a, b, ha, hb, h⟩ := h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hb0 : (b:ℚ) ≠ 0 := by exact_mod_cast odd_ne hb
  have ha0 : (a:ℚ) ≠ 0 := by exact_mod_cast odd_ne ha
  refine ⟨by omega, ?_⟩
  rcases h with h | h
  · obtain rfl : X = a/(2^(m+1)*b) := by field_simp; linear_combination h
    refine ⟨(a^2-49*(2^(m+1)*b)^2)^2, a*b*(a^2+206*a*(2^(m+1)*b)+49*(2^(m+1)*b)^2), ?_, ?_, ?_⟩
    · simp [Int.odd_sub, Int.odd_mul, parity_simps, ha]
    · simp [Int.odd_mul, parity_simps, ha, hb]
    · push_cast
      field_simp at e
      have h2 : (2:ℚ)^(m+1) ≠ 0 := by positivity
      ring_nf at e ⊢
      linear_combination e
  · obtain rfl : X = 2^(m+1)*a/b := by field_simp; linear_combination h
    refine ⟨((2^(m+1)*a)^2-49*b^2)^2, a*b*((2^(m+1)*a)^2+206*a*(2^(m+1)*b)+49*b^2), ?_, ?_, ?_⟩
    · simp [Int.odd_sub, Int.odd_mul, parity_simps, hb, show ¬ Odd (2:ℤ) by decide, show ¬ Even (49:ℤ) by decide]
    · simp [Int.odd_mul, parity_simps, ha, hb, show ¬ Odd (2:ℤ) by decide, show ¬ Even (49:ℤ) by decide]
    · push_cast
      field_simp at e
      have h2 : (2:ℚ)^(m+1) ≠ 0 := by positivity
      ring_nf at e ⊢
      linear_combination e

lemma two_pow_odd {n : ℤ} (hn : n ≠ 0) : ∃ (k : ℕ) (m : ℤ), Odd m ∧ n = 2^k*m := by
  obtain ⟨k, m, hm, h⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.2 hn)
  have hm' : Odd (m:ℤ) := by exact_mod_cast hm
  rcases Int.natAbs_eq n with e | e
  · exact ⟨k, m, hm', by rw [e, h]; push_cast; ring⟩
  · exact ⟨k, -m, hm'.neg, by rw [e, h]; push_cast; ring⟩

lemma tri {X : ℚ} (h : X ≠ 0) : (∃ k, G k X) ∨ ∃ a b : ℤ, Odd a ∧ Odd b ∧ X * b = a := by
  obtain ⟨i, a, ha, ha'⟩ := two_pow_odd (Rat.num_ne_zero.2 h)
  obtain ⟨j, b, hb, hb'⟩ := two_pow_odd (n := (X.den:ℤ)) (by exact_mod_cast X.den_ne_zero)
  have e : X * (2^j*b) = 2^i*a := by
    have h1 : X * X.den = X.num := Rat.mul_den_eq_num X
    have h2 : ((X.den:ℤ):ℚ) = 2^j*b := by rw [hb']; push_cast; ring
    have h3 : ((X.num:ℤ):ℚ) = 2^i*a := by rw [ha']; push_cast; ring
    rw [← h2, ← h3]; exact_mod_cast h1
  rcases lt_trichotomy i j with hij | hij | hij
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hij
    left; refine ⟨m+1, by omega, a, b, ha, hb, .inl ?_⟩
    apply mul_left_cancel₀ (show (2:ℚ)^i ≠ 0 by positivity)
    linear_combination e
  · subst hij
    right; refine ⟨a, b, ha, hb, ?_⟩
    apply mul_left_cancel₀ (show (2:ℚ)^i ≠ 0 by positivity)
    linear_combination e
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hij
    left; refine ⟨m+1, by omega, a, b, ha, hb, .inr ?_⟩
    apply mul_left_cancel₀ (show (2:ℚ)^j ≠ 0 by positivity)
    linear_combination e

/-- If `w` is a 2-adic unit then the double of a point with `X = w^2` is not. -/
lemma unit_step {a b : ℤ} (ha : Odd a) (hb : Odd b) {w X' : ℚ} (hw : w*b = a)
    (e : X' * (4*w^2*((w^2)^2+206*w^2+49)) = ((w^2)^2-49)^2) :
    (∃ k, G k X') := by
  have hb0 : (b:ℚ) ≠ 0 := by exact_mod_cast odd_ne hb
  obtain ⟨i, hi⟩ := Int.eight_dvd_sq_sub_one_of_odd ha
  obtain ⟨l, hl⟩ := Int.eight_dvd_sq_sub_one_of_odd hb
  have hi : a^2 = 8*i+1 := by linarith
  have hl : b^2 = 8*l+1 := by linarith
  have hiq : (a:ℚ)^2 = 8*i+1 := by exact_mod_cast hi
  have hlq : (b:ℚ)^2 = 8*l+1 := by exact_mod_cast hl
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = -3+i+4*i^2-49*l-196*l^2 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = 4+26*i+38*l+i^2+206*i*l+49*l^2 := ⟨_, rfl⟩
  have key : X' * ((8*i+1)*(8*l+1)*d) = c^2 := by
    obtain rfl : w = a/b := by field_simp; linear_combination hw
    field_simp at e
    have e2 : X' * (4*(b^2)*(a^2)*((a^2)^2+206*(a^2)*(b^2)+49*(b^2)^2)) = ((a^2)^2-49*(b^2)^2)^2 := by
      linear_combination e
    rw [hiq, hlq] at e2
    rw [hc, hd]
    push_cast
    linear_combination e2/256
  have hX' : X' ≠ 0 := by
    rintro rfl
    have hc0 : (w^2)^2-49 = 0 := by
      have : ((w^2)^2-49)^2 = 0 := by rw [← e]; ring
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have : (w^2-7)*(w^2+7) = 0 := by linear_combination hc0
    rcases mul_eq_zero.1 this with h | h
    · exact (show ¬ IsSquare (7:ℚ) by decide +kernel) ⟨w, by linear_combination -h⟩
    · nlinarith [sq_nonneg w]
  rcases tri hX' with h | ⟨r, s, hr, hs, h⟩
  · exact h
  exfalso
  have : r*((8*i+1)*(8*l+1)*d) = s*c^2 := by
    have : (r:ℚ)*((8*i+1)*(8*l+1)*d) = s*c^2 := by rw [← h, ← key]; ring
    exact_mod_cast this
  have hp := congrArg Even this
  rw [hc, hd] at hp
  have hr' := Int.not_even_iff_odd.2 hr
  have hs' := Int.not_even_iff_odd.2 hs
  simp [parity_simps, hr', hs'] at hp
  revert hp
  by_cases h1 : Even i <;> by_cases h2 : Even l <;> simp [h1, h2, Int.even_iff] 

/-! the curve -/
open WeierstrassCurve
abbrev W0 : WeierstrassCurve ℤ := ⟨1, 52, 0, 29, 4⟩
abbrev WQ : WeierstrassCurve.Affine ℚ := (W0.map (Int.castRingHom ℚ)).toAffine
lemma c1 : WQ.a₁ = 1 := by simp [WQ, W0]
lemma c2 : WQ.a₂ = 52 := by simp [WQ, W0]
lemma c3 : WQ.a₃ = 0 := by simp [WQ, W0]
lemma c4 : WQ.a₄ = 29 := by simp [WQ, W0]
lemma c6 : WQ.a₆ = 4 := by simp [WQ, W0]

lemma ns_iff {x y : ℚ} : WQ.Nonsingular x y ↔ y^2+x*y = x^3+52*x^2+29*x+4 := by
  have hd : WQ.Δ ≠ 0 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, c1, c2, c3, c4, c6]
    norm_num
  rw [← Affine.equation_iff_nonsingular_of_Δ_ne_zero hd, Affine.equation_iff, c1, c2, c3, c4, c6]
  simp

lemma dbl {x y : ℚ} (h : WQ.Nonsingular x y) (hy : 2*y+x ≠ 0) :
    ∃ (x' y' : ℚ) (h' : WQ.Nonsingular x' y'),
      Affine.Point.some _ _ h + Affine.Point.some _ _ h = Affine.Point.some _ _ h' ∧
      (4*x'+1)*(4*(4*x+1)*((4*x+1)^2+206*(4*x+1)+49)) = ((4*x+1)^2-49)^2 := by
  have e := ns_iff.1 h
  have hy' : y ≠ WQ.negY x y := by
    rw [Affine.negY, c1, c3]
    intro hh
    apply hy
    linear_combination hh
  refine ⟨_, _, _, Affine.Point.add_self_of_Y_ne hy', ?_⟩
  rw [Affine.slope_of_Y_ne rfl hy', Affine.addX, Affine.negY, c1, c2, c3, c4]
  have e2 : 4*(4*x+1)*((4*x+1)^2+206*(4*x+1)+49) = 64*(2*y+x)^2 := by linear_combination -256*e
  have hz : y - (-y-1*x-0) = 2*y+x := by ring
  rw [e2, hz]
  field_simp
  linear_combination (-256*(208+8*x))*e

lemma inf_L (k : ℕ) {x y : ℚ} (h : WQ.Nonsingular x y) (hG : G k (4*x+1)) :
    ¬ IsOfFinAddOrder (Affine.Point.some _ _ h) := by
  intro hf
  have step : ∀ n : ℕ, ∃ (x' y' : ℚ) (h' : WQ.Nonsingular x' y'),
      2^(n+1) • Affine.Point.some _ _ h = Affine.Point.some _ _ h' ∧
      1 ≤ k+2*(n+1) ∧ ∃ a b : ℤ, Odd a ∧ Odd b ∧ (4*x'+1) * (2^(k+2*(n+1))*b) = a := by
    have one : ∀ (l : ℕ) (x y : ℚ) (h : WQ.Nonsingular x y), G l (4*x+1) →
        ∃ (x' y' : ℚ) (h' : WQ.Nonsingular x' y'),
        2 • Affine.Point.some _ _ h = Affine.Point.some _ _ h' ∧
        1 ≤ l+2 ∧ ∃ a b : ℤ, Odd a ∧ Odd b ∧ (4*x'+1) * (2^(l+2)*b) = a := by
      intro l x y h hG
      have hy : 2*y+x ≠ 0 := by
        intro hy
        have e := ns_iff.1 h
        have e2 : (4*x+1)*((4*x+1)^2+206*(4*x+1)+49) = 0 := by
          linear_combination -64*e + 16*(2*y+x)*hy
        rcases mul_eq_zero.1 e2 with h0 | h0
        · obtain ⟨-, a, b, ha, hb, hh⟩ := hG
          rw [h0] at hh
          have ha0 : (a:ℚ) ≠ 0 := by exact_mod_cast odd_ne ha
          rcases hh with hh | hh
          · apply ha0; rw [← hh]; ring
          · have : (2:ℚ)^l*a ≠ 0 := by positivity
            apply this; rw [← hh]; ring
        · exact quad h0
      obtain ⟨x', y', h', e1, e2⟩ := dbl h hy
      exact ⟨x', y', h', by rw [two_nsmul, e1], G_double hG e2⟩
    intro n
    induction n with
    | zero => simpa using one k x y h hG
    | succ n ih =>
      obtain ⟨x', y', h', e1, h1, a, b, ha, hb, hab⟩ := ih
      obtain ⟨x2, y2, h2, e2, hh⟩ := one _ x' y' h' ⟨h1, a, b, ha, hb, .inl hab⟩
      exact ⟨x2, y2, h2, by rw [pow_succ, mul_nsmul, e1, e2], hh⟩
  have hfin := hf.finite_multiples
  have hinj : Function.Injective (fun n : ℕ => 2^(n+1) • Affine.Point.some _ _ h) := by
    intro m n hmn
    obtain ⟨x1, y1, h1, e1, -, a, b, ha, hb, hab⟩ := step m
    obtain ⟨x2, y2, h2, e2, -, c, d, hc, hd, hcd⟩ := step n
    simp only [e1, e2, Affine.Point.some.injEq] at hmn
    obtain ⟨rfl, rfl⟩ := hmn
    have key : (2:ℤ)^(k+2*(n+1))*(a*d) = 2^(k+2*(m+1))*(c*b) := by
      have : (2:ℚ)^(k+2*(n+1))*(a*d) = 2^(k+2*(m+1))*(c*b) := by
        rw [← hab, ← hcd]; ring
      exact_mod_cast this
    have l1 := G_unique_aux ha hd key
    have l2 := G_unique_aux hc hb key.symm
    omega
  exact Set.infinite_of_injective_forall_mem hinj
    (fun n => (AddSubmonoid.mem_multiples_iff _ _).2 ⟨_, rfl⟩) hfin

lemma tors {x y : ℚ} (h : WQ.Nonsingular x y)
    (hf : IsOfFinAddOrder (Affine.Point.some _ _ h)) : x = -1/4 ∧ y = 1/8 := by
  have e := ns_iff.1 h
  have e4 : 16*(2*y+x)^2 = (4*x+1)*((4*x+1)^2+206*(4*x+1)+49) := by linear_combination 64*e
  by_cases hy : 2*y+x = 0
  · rw [hy] at e4
    rcases mul_eq_zero.1 (show (4*x+1)*((4*x+1)^2+206*(4*x+1)+49) = 0 by rw [← e4]; ring) with h0 | h0
    · constructor <;> linarith
    · exact (quad h0).elim
  exfalso
  obtain ⟨x1, y1, h1, p1, d1⟩ := dbl h hy
  have hf1 : IsOfFinAddOrder (Affine.Point.some _ _ h1) := by rw [← p1]; exact hf.add hf
  obtain ⟨w, hw⟩ : ∃ w, w = ((4*x+1)^2-49)/(8*(2*y+x)) := ⟨_, rfl⟩
  have hX1 : 4*x1+1 = w^2 := by
    rw [hw, div_pow, eq_div_iff (by positivity)]
    linear_combination d1 + 4*(4*x1+1)*e4
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0, eq_comm, div_eq_zero_iff] at hw
    rcases hw with hw | hw
    · have : (4*x+1-7)*(4*x+1+7) = 0 := by linear_combination hw
      rcases mul_eq_zero.1 this with h7 | h7
      · have hx : x = 3/2 := by linarith
        subst hx
        exact (show ¬ IsSquare (10780:ℚ) by decide +kernel) ⟨4*(2*y+3/2), by linear_combination -e4⟩
      · have hx : x = -2 := by linarith
        subst hx
        exact (show ¬ IsSquare (9408:ℚ) by decide +kernel) ⟨4*(2*y+-2), by linear_combination -e4⟩
    · exact hy (by linarith)
  have hw2 : w^2 ≠ 0 := pow_ne_zero 2 hw0
  rcases tri hw0 with ⟨k, hk, a, b, ha, hb, hab⟩ | ⟨a, b, ha, hb, hab⟩
  · refine inf_L (2*k) h1 ?_ hf1
    rw [hX1]
    refine ⟨by omega, a^2, b^2, ha.pow, hb.pow, ?_⟩
    rcases hab with hab | hab
    · left; push_cast; rw [← hab]; ring
    · right; push_cast
      calc w^2*b^2 = (w*b)^2 := by ring
        _ = _ := by rw [hab]; ring
  · have hy1 : 2*y1+x1 ≠ 0 := by
      intro hy1
      have e1 := ns_iff.1 h1
      have e2 : (4*x1+1)*((4*x1+1)^2+206*(4*x1+1)+49) = 0 := by
        linear_combination -64*e1 + 16*(2*y1+x1)*hy1
      rcases mul_eq_zero.1 e2 with h0 | h0
      · exact hw2 (by rw [← hX1, h0])
      · exact quad h0
    obtain ⟨x2, y2, h2, p2, d2⟩ := dbl h1 hy1
    have hf2 : IsOfFinAddOrder (Affine.Point.some _ _ h2) := by rw [← p2]; exact hf1.add hf1
    rw [hX1] at d2
    obtain ⟨k, hk⟩ := unit_step ha hb hab d2
    exact inf_L k h2 hk hf2

lemma ht : WQ.Nonsingular (-1/4) (1/8) := ns_iff.2 (by norm_num)

lemma t_add {x y x' y' : ℚ} (h : WQ.Nonsingular x y) (h' : WQ.Nonsingular x' y') (hx : -1/4 ≠ x)
    (l : ℚ) (hl : l*(-1/4-x) = 1/8-y) (e1 : x' = l^2+l-52+1/4-x)
    (e2 : y' = -(l*(x'+1/4)+1/8)-x') :
    Affine.Point.some _ _ ht + Affine.Point.some _ _ h = Affine.Point.some _ _ h' := by
  have hs : WQ.slope (-1/4) x (1/8) y = l := by
    rw [Affine.slope_of_X_ne hx, div_eq_iff (sub_ne_zero.2 hx), hl]
  rw [Affine.Point.add_of_X_ne hx]
  have h1 : WQ.addX (-1/4) x (WQ.slope (-1/4) x (1/8) y) = x' := by
    rw [hs, Affine.addX, c1, c2, e1]; ring
  rw [Affine.Point.some.injEq]
  refine ⟨h1, ?_⟩
  rw [Affine.addY, Affine.negAddY, h1, hs, Affine.negY, c1, c3, e2]; ring

lemma t_two : Affine.Point.some _ _ ht + Affine.Point.some _ _ ht = 0 := by
  apply Affine.Point.add_self_of_Y_eq
  rw [Affine.negY, c1, c3]; norm_num

open OMA.S_mo_363689_c2

lemma pt (x y : ℤ) (h : (y:ℚ)^2+x*y = x^3+52*x^2+29*x+4) :
    WQ.Nonsingular (x:ℚ) (y:ℚ) := ns_iff.2 h

lemma t_mem : Affine.Point.some _ _ ht ∈ That W0 := by
  refine ⟨?_, ?_⟩
  · exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨2, by norm_num, by rw [two_nsmul]; exact t_two⟩
  rintro P ⟨x, y, h, rfl⟩
  have e := ns_iff.1 h
  have ez : y^2+x*y = x^3+52*x^2+29*x+4 := by exact_mod_cast e
  rcases int_pts x (2*y+x) (by linear_combination 4*ez) with rfl | rfl
  · have : (y-2)*(y+2) = 0 := by linear_combination ez
    rcases mul_eq_zero.1 this with hy | hy
    · obtain rfl : y = 2 := by omega
      exact ⟨12, -104, pt 12 (-104) (by norm_num),
        t_add h _ (by norm_num) (15/2) (by norm_num) (by norm_num) (by norm_num)⟩
    · obtain rfl : y = -2 := by omega
      exact ⟨12, 92, pt 12 92 (by norm_num),
        t_add h _ (by norm_num) (-17/2) (by norm_num) (by norm_num) (by norm_num)⟩
  · have : (y-92)*(y+104) = 0 := by linear_combination ez
    rcases mul_eq_zero.1 this with hy | hy
    · obtain rfl : y = 92 := by omega
      exact ⟨0, -2, pt 0 (-2) (by norm_num),
        t_add h _ (by norm_num) (15/2) (by norm_num) (by norm_num) (by norm_num)⟩
    · obtain rfl : y = -104 := by omega
      exact ⟨0, 2, pt 0 2 (by norm_num),
        t_add h _ (by norm_num) (-17/2) (by norm_num) (by norm_num) (by norm_num)⟩

end OMA.P_mo_363689_c2

open OMA.S_mo_363689_c2 OMA.P_mo_363689_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_363689_c2.main := by
  have hD : W0.Δ = 396165 := by decide
  refine ⟨W0, by rw [hD]; norm_num, ?_, ?_, ⟨_, t_mem, WeierstrassCurve.Affine.Point.some_ne_zero _⟩, ?_⟩
  · intro p hp h
    rw [hD] at h
    have h1 : p^12 ∣ 396165 := by exact_mod_cast h
    have h2 : p^12 ≤ 396165 := Nat.le_of_dvd (by norm_num) h1
    have h3 : p < 3 := by
      by_contra hh
      push Not at hh
      have := Nat.pow_le_pow_left hh 12
      norm_num at this
      omega
    have h4 := hp.two_le
    obtain rfl : p = 2 := by omega
    revert h1
    norm_num
  · exact ⟨_, 0, 2, pt 0 2 (by norm_num), rfl⟩
  · refine Set.Subset.antisymm (fun t h => h.1) ?_
    rintro (_ | ⟨x, y, h⟩) hf
    · exact ⟨hf, fun P hP => by
        rw [show (WeierstrassCurve.Affine.Point.zero : WQ.Point) = 0 from rfl, zero_add]; exact hP⟩
    · obtain ⟨rfl, rfl⟩ := tors h hf
      exact t_mem
