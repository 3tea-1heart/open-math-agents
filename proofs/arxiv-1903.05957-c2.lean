import OMAStatements.S_arxiv_1903_05957_c2

namespace OMA.P_arxiv_1903_05957_c2
open OMA.S_arxiv_1903_05957_c2
open Finset Polynomial

/-- Functions of the configuration whose real and imaginary parts have the wanted form. -/
def Good {n : ℕ} (f : (Fin n → Space) → ℂ) : Prop :=
  ∃ P Q : MvPolynomial (Factor n) ℚ, ∀ x : Fin n → Space, Function.Injective x →
    f x = ((MvPolynomial.aeval (Factor.val x) P : ℝ) : ℂ) +
      ((MvPolynomial.aeval (Factor.val x) Q : ℝ) : ℂ) * Complex.I

variable {n : ℕ}

lemma Good.congr {f g : (Fin n → Space) → ℂ} (hf : Good f)
    (h : ∀ x, Function.Injective x → g x = f x) : Good g := by
  obtain ⟨P, Q, H⟩ := hf
  exact ⟨P, Q, fun x hx => by rw [h x hx, H x hx]⟩

lemma good_rat (q : ℚ) : Good (fun _ : Fin n → Space => (q : ℂ)) :=
  ⟨MvPolynomial.C q, 0, fun x _ => by simp⟩

lemma good_I : Good (fun _ : Fin n → Space => Complex.I) :=
  ⟨0, 1, fun x _ => by simp⟩

lemma good_factor (f : Factor n) : Good (fun x => ((Factor.val x f : ℝ) : ℂ)) :=
  ⟨MvPolynomial.X f, 0, fun x _ => by simp⟩

lemma Good.add {f g : (Fin n → Space) → ℂ} (hf : Good f) (hg : Good g) :
    Good (fun x => f x + g x) := by
  obtain ⟨P, Q, H⟩ := hf
  obtain ⟨P', Q', H'⟩ := hg
  refine ⟨P + P', Q + Q', fun x hx => ?_⟩
  show _ = _
  beta_reduce
  rw [H x hx, H' x hx]
  simp only [map_add, Complex.ofReal_add]
  ring

lemma Good.mul {f g : (Fin n → Space) → ℂ} (hf : Good f) (hg : Good g) :
    Good (fun x => f x * g x) := by
  obtain ⟨P, Q, H⟩ := hf
  obtain ⟨P', Q', H'⟩ := hg
  refine ⟨P * P' - Q * Q', P * Q' + Q * P', fun x hx => ?_⟩
  show _ = _
  beta_reduce
  rw [H x hx, H' x hx]
  simp only [map_add, map_sub, map_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
  linear_combination ((MvPolynomial.aeval (Factor.val x) Q : ℝ) : ℂ) *
    ((MvPolynomial.aeval (Factor.val x) Q' : ℝ) : ℂ) * Complex.I_mul_I

lemma good_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin n → Space) → ℂ)
    (h : ∀ i ∈ s, Good (f i)) : Good (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using good_rat (n := n) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

lemma good_prod {ι : Type*} (s : Finset ι) (f : ι → (Fin n → Space) → ℂ)
    (h : ∀ i ∈ s, Good (f i)) : Good (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using good_rat (n := n) 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (by simp)).mul (ih fun i hi => h i (by simp [hi]))

/-- Homogeneous coordinates of the direction from `a` to `b`. -/
noncomputable def hh (x : Fin n → Space) (a b : Fin n) : ℂ × ℂ := hom (stereo (dir x a b))

noncomputable def br (p q : ℂ × ℂ) : ℂ := p.2 * q.1 - q.2 * p.1

lemma dir_swap (x : Fin n → Space) (a b : Fin n) : dir x b a = - dir x a b := by
  unfold dir
  rw [norm_sub_rev, ← smul_neg, neg_sub]

lemma dir_sq (x : Fin n → Space) (hx : Function.Injective x) {a b : Fin n} (hab : a ≠ b) :
    dir x a b 0 ^ 2 + dir x a b 1 ^ 2 + dir x a b 2 ^ 2 = 1 := by
  have h1 : ‖dir x a b‖ = 1 := by
    have : x b - x a ≠ 0 := sub_ne_zero.2 fun h => hab (hx h.symm)
    unfold dir
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 this)]
  have h2 := EuclideanSpace.norm_sq_eq (dir x a b)
  rw [h1, Fin.sum_univ_three] at h2
  simp only [Real.norm_eq_abs, sq_abs] at h2
  linarith

lemma hom_some (t : ℂ) : hom (t : OnePoint ℂ) = (1, t) := rfl
lemma hom_infty : hom (OnePoint.infty : OnePoint ℂ) = (0, -1) := rfl

lemma cast_sq {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    (a : ℂ) ^ 2 + (b : ℂ) ^ 2 + (c : ℂ) ^ 2 = 1 := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
    ← Complex.ofReal_add, h, Complex.ofReal_one]

/-- The spin projector: products of coordinates of antipodal points. -/
lemma antipodal (v : Space) (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    let h := hom (stereo v); let h' := hom (stereo (-v)); let d := br h h'
    d ≠ 0 ∧ h.1 * h'.1 = d * (((v 0 : ℂ) - v 1 * Complex.I) / 2) ∧
    h.1 * h'.2 = d * (-(1 - (v 2 : ℂ)) / 2) ∧
    h.2 * h'.1 = d * ((1 + (v 2 : ℂ)) / 2) ∧
    h.2 * h'.2 = d * (-((v 0 : ℂ) + v 1 * Complex.I) / 2) := by
  intro h h' d
  by_cases h1 : v 2 = 1
  · have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have h01 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have e1 : h = (0, -1) := by simp only [h, stereo, h1, if_true, hom_infty]
    have e2 : h' = (1, 0) := by
      have : ¬ ((-v) 2 = 1) := by simp [h1]; norm_num
      simp only [h', stereo, this, if_false, hom_some]
      simp [h0, h01]
    have e3 : d = -1 := by simp [d, br, e1, e2]
    rw [e3, e1, e2, h1, h0, h01]
    norm_num
  by_cases h2 : v 2 = -1
  · have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have h01 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have e1 : h' = (0, -1) := by
      have : ((-v) 2 = 1) := by simp [h2]
      simp only [h', stereo, this, if_true, hom_infty]
    have e2 : h = (1, 0) := by
      simp only [h, stereo, h1, if_false, hom_some]
      simp [h0, h01]
    have e3 : d = 1 := by simp [d, br, e1, e2]
    rw [e3, e1, e2, h2, h0, h01]
    norm_num
  have g1 : (1 - (v 2 : ℂ)) ≠ 0 := by
    rw [sub_ne_zero, ← Complex.ofReal_one]
    exact fun h => h1 (Complex.ofReal_injective h).symm
  have g2 : (1 + (v 2 : ℂ)) ≠ 0 := by
    intro h; apply h2
    apply Complex.ofReal_injective
    rw [Complex.ofReal_neg, Complex.ofReal_one]
    linear_combination h
  have e1 : h = (1, ((v 0 : ℂ) + v 1 * Complex.I) / (1 - (v 2 : ℂ))) := by
    simp only [h, stereo, h1, if_false, hom_some]
  have e2 : h' = (1, -((v 0 : ℂ) + v 1 * Complex.I) / (1 + (v 2 : ℂ))) := by
    have : ¬ ((-v) 2 = 1) := by
      simp only [PiLp.neg_apply]; intro h; exact h2 (by linarith)
    simp only [h', stereo, this, if_false, hom_some]
    simp only [PiLp.neg_apply, Complex.ofReal_neg, sub_neg_eq_add]
    congr 2; ring
  have hv' : (v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2 + (v 2 : ℂ) ^ 2 = 1 := cast_sq hv
  have e3 : d * ((1 - (v 2 : ℂ)) * (1 + (v 2 : ℂ))) = 2 * ((v 0 : ℂ) + v 1 * Complex.I) := by
    simp only [d, br, e1, e2]; field_simp; ring
  have g3 : ((v 0 : ℂ) + v 1 * Complex.I) * ((v 0 : ℂ) - v 1 * Complex.I)
      = (1 - (v 2 : ℂ)) * (1 + (v 2 : ℂ)) := by
    linear_combination hv' - (v 1 : ℂ) ^ 2 * Complex.I_mul_I
  have g4 : ((v 0 : ℂ) + v 1 * Complex.I) ≠ 0 := by
    intro h; rw [h, zero_mul] at g3; exact mul_ne_zero g1 g2 g3.symm
  have e4 : d = 2 * ((v 0 : ℂ) + v 1 * Complex.I) / ((1 - (v 2 : ℂ)) * (1 + (v 2 : ℂ))) := by
    rw [eq_div_iff (mul_ne_zero g1 g2), e3]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e4]; exact div_ne_zero (mul_ne_zero two_ne_zero g4) (mul_ne_zero g1 g2)
  · rw [e4, e1, e2]; field_simp; linear_combination -g3
  · rw [e4, e1, e2]; field_simp
  · rw [e4, e1, e2]; field_simp
  · rw [e4, e1, e2]; field_simp

/-- The two mixed contractions. -/
lemma mixed (u w h h' : ℂ × ℂ) (d e x y z a b c : ℂ)
    (h11 : h.1 * h'.1 = d * ((x - y * Complex.I) / 2))
    (h12 : h.1 * h'.2 = d * (-(1 - z) / 2))
    (h21 : h.2 * h'.1 = d * ((1 + z) / 2))
    (h22 : h.2 * h'.2 = d * (-(x + y * Complex.I) / 2))
    (u11 : u.1 * w.1 = e * ((a - b * Complex.I) / 2))
    (u12 : u.1 * w.2 = e * (-(1 - c) / 2))
    (u21 : u.2 * w.1 = e * ((1 + c) / 2))
    (u22 : u.2 * w.2 = e * (-(a + b * Complex.I) / 2)) :
    br u h * br w h' = d * e * ((1 - (x * a + y * b + z * c)) / 2) ∧
    br w h * br u h' = d * e * (-(1 + (x * a + y * b + z * c)) / 2) := by
  constructor
  · have : br u h * br w h' = (u.2 * w.2) * (h.1 * h'.1) - (u.2 * w.1) * (h.1 * h'.2)
        - (u.1 * w.2) * (h.2 * h'.1) + (u.1 * w.1) * (h.2 * h'.2) := by unfold br; ring
    rw [this, h11, h12, h21, h22, u11, u12, u21, u22]
    linear_combination (d * e * b * y / 2) * Complex.I_mul_I
  · have : br w h * br u h' = (u.2 * w.2) * (h.1 * h'.1) - (u.1 * w.2) * (h.1 * h'.2)
        - (u.2 * w.1) * (h.2 * h'.1) + (u.1 * w.1) * (h.2 * h'.2) := by unfold br; ring
    rw [this, h11, h12, h21, h22, u11, u12, u21, u22]
    linear_combination (d * e * b * y / 2) * Complex.I_mul_I

/-- A pair of a `u`-`u` contraction and a `w`-`w` contraction. -/
lemma paired (u w h h' k k' : ℂ × ℂ) (d d' e x y z p q r a b c : ℂ)
    (h11 : h.1 * h'.1 = d * ((x - y * Complex.I) / 2))
    (h12 : h.1 * h'.2 = d * (-(1 - z) / 2))
    (h21 : h.2 * h'.1 = d * ((1 + z) / 2))
    (h22 : h.2 * h'.2 = d * (-(x + y * Complex.I) / 2))
    (k11 : k.1 * k'.1 = d' * ((p - q * Complex.I) / 2))
    (k12 : k.1 * k'.2 = d' * (-(1 - r) / 2))
    (k21 : k.2 * k'.1 = d' * ((1 + r) / 2))
    (k22 : k.2 * k'.2 = d' * (-(p + q * Complex.I) / 2))
    (u11 : u.1 * w.1 = e * ((a - b * Complex.I) / 2))
    (u12 : u.1 * w.2 = e * (-(1 - c) / 2))
    (u21 : u.2 * w.1 = e * ((1 + c) / 2))
    (u22 : u.2 * w.2 = e * (-(a + b * Complex.I) / 2))
    (hs : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    (br u h * br u h') * (br w k * br w k') = d * d' * e ^ 2 *
      (-((x * p + y * q + z * r) - (x * a + y * b + z * c) * (p * a + q * b + r * c)
        + (x * (q * c - r * b) - y * (p * c - r * a) + z * (p * b - q * a)) * Complex.I) / 4) := by
  have e1 : br u h * br u h' = u.2 ^ 2 * (h.1 * h'.1) - u.1 * u.2 * (h.1 * h'.2 + h.2 * h'.1)
      + u.1 ^ 2 * (h.2 * h'.2) := by unfold br; ring
  have e2 : br w k * br w k' = w.2 ^ 2 * (k.1 * k'.1) - w.1 * w.2 * (k.1 * k'.2 + k.2 * k'.1)
      + w.1 ^ 2 * (k.2 * k'.2) := by unfold br; ring
  rw [e1, e2, h11, h12, h21, h22, k11, k12, k21, k22]
  generalize hA : d * ((x - y * Complex.I) / 2) = A
  generalize hB : d * (-(x + y * Complex.I) / 2) = B
  generalize hC : d * (-(1 - z) / 2) + d * ((1 + z) / 2) = Z
  generalize hA' : d' * ((p - q * Complex.I) / 2) = A'
  generalize hB' : d' * (-(p + q * Complex.I) / 2) = B'
  generalize hC' : d' * (-(1 - r) / 2) + d' * ((1 + r) / 2) = Z'
  have e3 : (u.2 ^ 2 * A - u.1 * u.2 * Z + u.1 ^ 2 * B) *
      (w.2 ^ 2 * A' - w.1 * w.2 * Z' + w.1 ^ 2 * B') =
      A * A' * (u.2 * w.2) ^ 2 - A * Z' * (u.2 * w.1) * (u.2 * w.2) + A * B' * (u.2 * w.1) ^ 2
      - Z * A' * (u.1 * w.2) * (u.2 * w.2) + Z * Z' * (u.1 * w.1) * (u.2 * w.2)
      - Z * B' * (u.1 * w.1) * (u.2 * w.1)
      + B * A' * (u.1 * w.2) ^ 2 - B * Z' * (u.1 * w.1) * (u.1 * w.2)
      + B * B' * (u.1 * w.1) ^ 2 := by ring
  rw [e3, u11, u12, u21, u22, ← hA, ← hB, ← hC, ← hA', ← hB', ← hC']
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI]; ring
  have hI4 : Complex.I ^ 4 = 1 := by rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, hI]; ring
  ring_nf
  simp only [hI, hI4]
  linear_combination (-(d * d' * e ^ 2) * ((x * p + y * q) / 8 + z * r / 4)) * hs

/-- Mathlib form of a dot product of two directions. -/
lemma good_dot {a b a' b' : Fin n} (h : a ≠ b) (h' : a' ≠ b') :
    Good (fun x : Fin n → Space => (dir x a b 0 : ℂ) * dir x a' b' 0 + (dir x a b 1 : ℂ) * dir x a' b' 1
      + (dir x a b 2 : ℂ) * dir x a' b' 2) := by
  refine (good_factor (.dot ⟨(a, b), h⟩ ⟨(a', b'), h'⟩)).congr fun x _ => ?_
  simp only [Factor.val, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  push_cast
  ring

lemma good_triple {a b a' b' a'' b'' : Fin n} (h : a ≠ b) (h' : a' ≠ b') (h'' : a'' ≠ b'') :
    Good (fun x : Fin n → Space =>
      (dir x a b 0 : ℂ) * ((dir x a' b' 1 : ℂ) * dir x a'' b'' 2 - (dir x a' b' 2 : ℂ) * dir x a'' b'' 1)
      - (dir x a b 1 : ℂ) * ((dir x a' b' 0 : ℂ) * dir x a'' b'' 2 - (dir x a' b' 2 : ℂ) * dir x a'' b'' 0)
      + (dir x a b 2 : ℂ) * ((dir x a' b' 0 : ℂ) * dir x a'' b'' 1 - (dir x a' b' 1 : ℂ) * dir x a'' b'' 0)) := by
  refine (good_factor (.triple ⟨(a, b), h⟩ ⟨(a', b'), h'⟩ ⟨(a'', b''), h''⟩)).congr fun x _ => ?_
  simp only [Factor.val, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  ring

/-- The bracket of the two coordinates belonging to a pair. -/
noncomputable def dd (x : Fin n → Space) (a b : Fin n) : ℂ := br (hh x a b) (hh x b a)

lemma anti (x : Fin n → Space) (hx : Function.Injective x) {a b : Fin n} (hab : a ≠ b) :
    dd x a b ≠ 0 ∧
    (hh x a b).1 * (hh x b a).1 = dd x a b * (((dir x a b 0 : ℂ) - dir x a b 1 * Complex.I) / 2) ∧
    (hh x a b).1 * (hh x b a).2 = dd x a b * (-(1 - (dir x a b 2 : ℂ)) / 2) ∧
    (hh x a b).2 * (hh x b a).1 = dd x a b * ((1 + (dir x a b 2 : ℂ)) / 2) ∧
    (hh x a b).2 * (hh x b a).2 = dd x a b * (-((dir x a b 0 : ℂ) + dir x a b 1 * Complex.I) / 2) := by
  have := antipodal (dir x a b) (dir_sq x hx hab)
  rw [← dir_swap] at this
  exact this

lemma good_mixed {i j a b : Fin n} (hij : i ≠ j) (hab : a ≠ b) :
    Good (fun x : Fin n → Space => br (hh x i j) (hh x a b) * br (hh x j i) (hh x b a)
      / (dd x a b * -dd x i j)) ∧
    Good (fun x : Fin n → Space => br (hh x j i) (hh x a b) * br (hh x i j) (hh x b a)
      / (dd x a b * -dd x i j)) := by
  constructor
  · refine ((good_rat (-1/2)).add ((good_rat (1/2)).mul (good_dot hab hij))).congr fun x hx => ?_
    obtain ⟨d0, h1, h2, h3, h4⟩ := anti x hx hab
    obtain ⟨e0, u1, u2, u3, u4⟩ := anti x hx hij
    rw [(mixed _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 u1 u2 u3 u4).1,
      div_eq_iff (mul_ne_zero d0 (neg_ne_zero.2 e0))]
    push_cast
    ring
  · refine ((good_rat (1/2)).add ((good_rat (1/2)).mul (good_dot hab hij))).congr fun x hx => ?_
    obtain ⟨d0, h1, h2, h3, h4⟩ := anti x hx hab
    obtain ⟨e0, u1, u2, u3, u4⟩ := anti x hx hij
    rw [(mixed _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 u1 u2 u3 u4).2,
      div_eq_iff (mul_ne_zero d0 (neg_ne_zero.2 e0))]
    push_cast
    ring

lemma good_paired {i j a b a' b' : Fin n} (hij : i ≠ j) (hab : a ≠ b) (hab' : a' ≠ b') :
    Good (fun x : Fin n → Space =>
      (br (hh x i j) (hh x a b) * br (hh x i j) (hh x b a) / (dd x a b * -dd x i j)) *
      (br (hh x j i) (hh x a' b') * br (hh x j i) (hh x b' a') / (dd x a' b' * -dd x i j))) := by
  refine (((good_rat (-1/4)).mul (good_dot hab hab')).add
    (((good_rat (1/4)).mul ((good_dot hab hij).mul (good_dot hab' hij))).add
      ((good_rat (-1/4)).mul ((good_triple hab hab' hij).mul good_I)))).congr fun x hx => ?_
  obtain ⟨d0, h1, h2, h3, h4⟩ := anti x hx hab
  obtain ⟨d0', k1, k2, k3, k4⟩ := anti x hx hab'
  obtain ⟨e0, u1, u2, u3, u4⟩ := anti x hx hij
  have hs : (dir x i j 0 : ℂ) ^ 2 + (dir x i j 1 : ℂ) ^ 2 + (dir x i j 2 : ℂ) ^ 2 = 1 :=
    cast_sq (dir_sq x hx hij)
  rw [div_mul_div_comm, paired _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 k1 k2 k3 k4 u1 u2 u3 u4 hs,
    div_eq_iff (mul_ne_zero (mul_ne_zero d0 (neg_ne_zero.2 e0)) (mul_ne_zero d0' (neg_ne_zero.2 e0)))]
  push_cast
  ring

/-- Sum of all indices, in two ways. -/
lemma card_Ioi_sum (n : ℕ) : ∑ a : Fin n, (a : ℕ) = ∑ a : Fin n, ∑ _b ∈ Finset.Ioi a, 1 := by
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [Fin.val_rev]
  omega

/-- One term of the expansion. -/
noncomputable def gg (i j : Fin n) (p : Fin n → Finset (Fin n)) (x : Fin n → Space) (a b : Fin n) : ℂ :=
  if b ∈ p a then br (hh x j i) (hh x a b) else br (hh x i j) (hh x a b)

lemma good_term {i j : Fin n} (hij : i ≠ j) (p : Fin n → Finset (Fin n))
    (hp : ∀ a, p a ⊆ Finset.univ.erase a) (hc : ∑ a, (p a).card = ∑ a : Fin n, (a : ℕ)) :
    Good (fun x : Fin n → Space => ∏ a, ∏ b ∈ Finset.Ioi a,
      (gg i j p x a b * gg i j p x b a / (dd x a b * -dd x i j))) := by
  classical
  set E : Finset (Σ _ : Fin n, Fin n) := Finset.univ.sigma fun a => Finset.Ioi a with hE
  have hne : ∀ e ∈ E, e.1 ≠ e.2 := by
    intro e he
    simp only [hE, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ioi] at he
    exact he.ne
  set f : (Σ _ : Fin n, Fin n) → (Fin n → Space) → ℂ := fun e x =>
    gg i j p x e.1 e.2 * gg i j p x e.2 e.1 / (dd x e.1 e.2 * -dd x i j) with hf
  set A := E.filter fun e => e.2 ∉ p e.1 ∧ e.1 ∉ p e.2 with hA
  set B := E.filter fun e => e.2 ∈ p e.1 ∧ e.1 ∈ p e.2 with hB
  set M := E.filter fun e => ¬ (e.2 ∉ p e.1 ∧ e.1 ∉ p e.2) ∧ ¬ (e.2 ∈ p e.1 ∧ e.1 ∈ p e.2) with hM
  have h1 : ∑ e ∈ E, ((if e.2 ∈ p e.1 then 1 else 0) + (if e.1 ∈ p e.2 then 1 else 0)) = ∑ e ∈ E, 1 := by
    rw [hE, Finset.sum_sigma, Finset.sum_sigma, ← card_Ioi_sum, ← hc]
    have := Finset.sum_sum_Ioi_add_eq_sum_sum_off_diag (fun b a : Fin n => if b ∈ p a then 1 else 0)
    simp only at this ⊢
    rw [this]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext b
    have := @hp a b
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at this
    simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_singleton]
    tauto
  have hcard : A.card = B.card := by
    have h2 : ∑ e ∈ E, ((if e.2 ∈ p e.1 then 1 else 0) + (if e.1 ∈ p e.2 then 1 else 0))
        + ∑ e ∈ E, (if e.2 ∉ p e.1 ∧ e.1 ∉ p e.2 then 1 else 0) =
        ∑ e ∈ E, 1 + ∑ e ∈ E, (if e.2 ∈ p e.1 ∧ e.1 ∈ p e.2 then 1 else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h : e.2 ∈ p e.1 <;> by_cases h' : e.1 ∈ p e.2 <;> simp [h, h']
    rw [h1] at h2
    rw [hA, hB, Finset.card_filter, Finset.card_filter]
    omega
  have hsplit : ∀ x, ∏ a, ∏ b ∈ Finset.Ioi a,
      (gg i j p x a b * gg i j p x b a / (dd x a b * -dd x i j)) =
      (∏ e : A, (f e.1 x * f ((Finset.equivOfCardEq hcard e : B) : Σ _ : Fin n, Fin n) x))
        * ∏ e ∈ M, f e x := by
    intro x
    rw [Finset.prod_mul_distrib, Equiv.prod_comp (Finset.equivOfCardEq hcard) (fun e : B => f e.1 x),
      Finset.prod_coe_sort A (fun e => f e x), Finset.prod_coe_sort B (fun e => f e x)]
    have e1 : ∏ a, ∏ b ∈ Finset.Ioi a,
      (gg i j p x a b * gg i j p x b a / (dd x a b * -dd x i j)) = ∏ e ∈ E, f e x := by
      rw [hE, Finset.prod_sigma]
    rw [e1, ← Finset.prod_filter_mul_prod_filter_not E (fun e => e.2 ∉ p e.1 ∧ e.1 ∉ p e.2),
      ← Finset.prod_filter_mul_prod_filter_not
        (E.filter fun e => ¬ (e.2 ∉ p e.1 ∧ e.1 ∉ p e.2)) (fun e => e.2 ∈ p e.1 ∧ e.1 ∈ p e.2),
      Finset.filter_filter, Finset.filter_filter, ← mul_assoc]
    congr 2
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext e
    simp only [hB, Finset.mem_filter]
    tauto
  refine Good.congr (f := fun x =>
      (∏ e : A, (f e.1 x * f ((Finset.equivOfCardEq hcard e : B) : Σ _ : Fin n, Fin n) x))
        * ∏ e ∈ M, f e x) ?_ fun x _ => hsplit x
  refine (good_prod _ (fun (e : A) x =>
    f e.1 x * f ((Finset.equivOfCardEq hcard e : B) : Σ _ : Fin n, Fin n) x) ?_).mul (good_prod _ f ?_)
  · intro e _
    obtain ⟨he1, he2, he3⟩ := Finset.mem_filter.1 e.2
    obtain ⟨hb1, hb2, hb3⟩ := Finset.mem_filter.1 (Finset.equivOfCardEq hcard e).2
    simp only [hf, gg, if_neg he2, if_neg he3, if_pos hb2, if_pos hb3]
    exact good_paired hij (hne _ he1) (hne _ hb1)
  · intro e he
    obtain ⟨he1, he2, he3⟩ := Finset.mem_filter.1 he
    by_cases h : e.2 ∈ p e.1
    · have h' : e.1 ∉ p e.2 := fun h' => he3 ⟨h, h'⟩
      simp only [hf, gg, if_pos h, if_neg h']
      exact (good_mixed hij (hne _ he1)).2
    · have h' : e.1 ∈ p e.2 := by by_contra h'; exact he2 ⟨h, h'⟩
      simp only [hf, gg, if_neg h, if_pos h']
      exact (good_mixed hij (hne _ he1)).1

lemma coeff_lin {ι : Type*} [DecidableEq ι] (s : Finset ι) (α β : ι → ℂ) (k : ℕ) :
    (∏ b ∈ s, (C (β b) * X + C (α b))).coeff k =
      ∑ t ∈ s.powersetCard k, ∏ b ∈ s, if b ∈ t then β b else α b := by
  rw [Finset.prod_add, Polynomial.finsetSum_coeff, Finset.powersetCard_eq_filter,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hts := Finset.mem_powerset.1 ht
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, ← map_prod,
    mul_right_comm, ← map_mul, Polynomial.coeff_C_mul_X_pow]
  have : (∏ b ∈ s, if b ∈ t then β b else α b) = (∏ b ∈ t, β b) * ∏ b ∈ s \ t, α b := by
    rw [← Finset.prod_sdiff hts, mul_comm]
    congr 1
    · exact Finset.prod_congr rfl fun b hb => if_pos hb
    · exact Finset.prod_congr rfl fun b hb => if_neg (Finset.mem_sdiff.1 hb).2
  rw [this]
  by_cases h : t.card = k
  · simp [h]
  · rw [if_neg h, if_neg (Ne.symm h)]

lemma hom_eval {ι : Type*} [DecidableEq ι] (s : Finset ι) (α β : ι → ℂ) (y z : ℂ) :
    ∏ b ∈ s, (β b * y + α b * z) = ∑ k ∈ Finset.range (s.card + 1),
      (∏ b ∈ s, (C (β b) * X + C (α b))).coeff k * (y ^ k * z ^ (s.card - k)) := by
  rw [Finset.prod_add, Finset.sum_powerset]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_lin, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨hts, htk⟩ := Finset.mem_powersetCard.1 ht
  have : (∏ b ∈ s, if b ∈ t then β b else α b) = (∏ b ∈ t, β b) * ∏ b ∈ s \ t, α b := by
    rw [← Finset.prod_sdiff hts, mul_comm]
    congr 1
    · exact Finset.prod_congr rfl fun b hb => if_pos hb
    · exact Finset.prod_congr rfl fun b hb => if_neg (Finset.mem_sdiff.1 hb).2
  rw [this, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_sdiff_of_subset hts, htk]
  ring

/-- Change of the basis of `ℂ²`. -/
lemma basis_change (h : Fin n → Fin n → ℂ × ℂ) (u w : ℂ × ℂ) :
    (Matrix.of fun a k : Fin n =>
      (∏ b ∈ Finset.univ.erase a, (C (h a b).1 * X + C (-(h a b).2))).coeff (k : ℕ)).det *
      ∏ a : Fin n, ∏ _b ∈ Finset.Ioi a, (-br u w) =
    (Matrix.of fun a k : Fin n =>
      (∏ b ∈ Finset.univ.erase a, (C (br w (h a b)) * X + C (br u (h a b)))).coeff (k : ℕ)).det := by
  set M1 := (Matrix.of fun a k : Fin n =>
      (∏ b ∈ Finset.univ.erase a, (C (h a b).1 * X + C (-(h a b).2))).coeff (k : ℕ)) with hM1
  set M2 := (Matrix.of fun a k : Fin n =>
      (∏ b ∈ Finset.univ.erase a, (C (br w (h a b)) * X + C (br u (h a b)))).coeff (k : ℕ)) with hM2
  let z : Fin n → ℂ := fun c => ((c : ℕ) : ℂ)
  let y1 : Fin n → ℂ := fun c => u.2 + z c * w.2
  let y2 : Fin n → ℂ := fun c => u.1 + z c * w.1
  have hz : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (z j - z i) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj => ?_
    rw [sub_ne_zero]
    intro h
    have : (j : ℕ) = i := Nat.cast_injective h
    exact (Finset.mem_Ioi.1 hj).ne' (Fin.ext this)
  have key : M1 * (Matrix.projVandermonde y1 y2).transpose = M2 * (Matrix.vandermonde z).transpose := by
    ext a c
    have hn : (Finset.univ.erase a).card + 1 = n := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have := a.pos
      omega
    have h1 := hom_eval (Finset.univ.erase a) (fun b => -(h a b).2) (fun b => (h a b).1) (y1 c) (y2 c)
    have h2 := hom_eval (Finset.univ.erase a) (fun b => br u (h a b)) (fun b => br w (h a b)) (z c) 1
    have h3 : ∏ b ∈ Finset.univ.erase a, ((h a b).1 * y1 c + -(h a b).2 * y2 c) =
        ∏ b ∈ Finset.univ.erase a, (br w (h a b) * z c + br u (h a b) * 1) :=
      Finset.prod_congr rfl fun b _ => by simp only [y1, y2, br]; ring
    rw [h3, h2, hn] at h1
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [hM1, hM2, Matrix.of_apply, Matrix.transpose_apply, Matrix.projVandermonde_apply,
      Matrix.vandermonde_apply]
    rw [Finset.sum_range, Finset.sum_range] at h1
    simp only [one_pow, mul_one] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 3
    rw [Fin.val_rev]
    omega
  have hdet := congrArg Matrix.det key
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose,
    Matrix.det_projVandermonde, Matrix.det_vandermonde] at hdet
  have h4 : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (y1 j * y2 i - y1 i * y2 j) =
      (∏ a : Fin n, ∏ _b ∈ Finset.Ioi a, (-br u w)) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (z j - z i) := by
    simp only [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    simp only [y1, y2, br]; ring
  rw [h4, ← mul_assoc] at hdet
  exact mul_right_cancel₀ hz hdet

lemma good_D (i j : Fin n) (hij : i ≠ j) : Good (fun x : Fin n → Space => D x) := by
  classical
  have hG : Good (fun x : Fin n → Space => ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) : ℚ) *
      ∑ σ : Equiv.Perm (Fin n), (((Equiv.Perm.sign σ : ℤ) : ℚ) : ℂ) *
        ∑ p ∈ Fintype.piFinset (fun a => (Finset.univ.erase a).powersetCard ((σ a : Fin n) : ℕ)),
          ∏ a, ∏ b ∈ Finset.Ioi a, (gg i j p x a b * gg i j p x b a / (dd x a b * -dd x i j))) := by
    refine (good_rat _).mul (good_sum _ _ fun σ _ => (good_rat _).mul (good_sum _ _ fun p hp => ?_))
    rw [Fintype.mem_piFinset] at hp
    refine good_term hij p (fun a => (Finset.mem_powersetCard.1 (hp a)).1) ?_
    rw [← Equiv.sum_comp σ (fun a : Fin n => (a : ℕ))]
    exact Finset.sum_congr rfl fun a _ => (Finset.mem_powersetCard.1 (hp a)).2
  refine hG.congr fun x hx => ?_
  have hd : ∏ a : Fin n, ∏ b ∈ Finset.Ioi a, dd x a b ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun a _ => Finset.prod_ne_zero_iff.2 fun b hb =>
      (anti x hx (Finset.mem_Ioi.1 hb).ne).1
  have he : ∏ a : Fin n, ∏ _b ∈ Finset.Ioi a, (-dd x i j) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun a _ => Finset.prod_ne_zero_iff.2 fun b hb =>
      neg_ne_zero.2 (anti x hx hij).1
  have hb := basis_change (hh x) (hh x i j) (hh x j i)
  set M1 := (Matrix.of fun a k : Fin n =>
      (∏ b ∈ Finset.univ.erase a, (C (hh x a b).1 * X + C (-(hh x a b).2))).coeff (k : ℕ)) with hM1
  have hD : D x = ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) : ℂ) * M1.det /
      ∏ a : Fin n, ∏ b ∈ Finset.Ioi a, dd x a b := by
    unfold D
    refine congrArg₂ (· / ·) ?_ rfl
    rw [← Matrix.det_transpose M1, ← Matrix.det_permute]
    refine congrArg Matrix.det ?_
    ext k a
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply, hM1, id,
      Fin.revPerm_apply, Fin.val_rev, poly, linFactor, sub_eq_add_neg, map_neg, hh]
    congr 1
    omega
  have hM2 : M1.det * ∏ a : Fin n, ∏ _b ∈ Finset.Ioi a, (-dd x i j) =
      ∑ σ : Equiv.Perm (Fin n), (((Equiv.Perm.sign σ : ℤ) : ℚ) : ℂ) *
        ∑ p ∈ Fintype.piFinset (fun a => (Finset.univ.erase a).powersetCard ((σ a : Fin n) : ℕ)),
          ∏ a, ∏ b ∈ Finset.Ioi a, (gg i j p x a b * gg i j p x b a) := by
    unfold dd
    rw [hb, ← Matrix.det_transpose, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Rat.cast_intCast]
    congr 1
    simp only [Matrix.transpose_apply, Matrix.of_apply, coeff_lin]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have := Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun b a : Fin n => gg i j p x a b)
    rw [this]
    refine Finset.prod_congr rfl fun a _ => ?_
    refine Finset.prod_congr ?_ fun b _ => rfl
    ext b; simp
  beta_reduce
  rw [hD, eq_div_of_mul_eq he hM2, Rat.cast_intCast, mul_div_assoc, div_div]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib]
  congr 1
  ring

end OMA.P_arxiv_1903_05957_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_05957_c2.main := by
  intro n hn
  obtain ⟨P, Q, H⟩ := OMA.P_arxiv_1903_05957_c2.good_D (n := n) ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
  refine ⟨P, Q, fun x hx => ?_⟩
  have h : OMA.S_arxiv_1903_05957_c2.D x = _ := H x hx
  rw [h]
  constructor <;> simp
