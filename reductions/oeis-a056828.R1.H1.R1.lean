import OMAReductions.R_oeis_a056828_R1

-- Reduction oeis-a056828.R1.H1.R1 of step oeis-a056828.R1.H1
-- Credit: @Cameron-Lyons

/-!
# Sums of three powerful numbers. Reduction to finite rotation checks

This proves the infinite part of the squarefree-kernel problem. It
includes a kernel proof through one million and a separate descent that
works for every squarefree value above seven in the class 7 mod 24.

The four remaining assertions concern finite sets of residues. For each
pair of initial forms, choose a form on which all bad residues can be
eliminated. The proof below constructs the initial representations and
proves that every possible elimination certificate suffices.

The mathematical argument for the finite assertions is given in the
appendix, with a self-contained integer calculation. The appendix is
external to Lean. The formal result of this file is a reduction.
The paper argument applies to all squarefree kernels above the cutoff.

The parent reduction by @dwilfand-sys supplies Legendre's theorem and
two auxiliary facts, with credit to @amurthy04 and @ivillar for the
three-square formalization.
-/

namespace OMA.R_oeis_a056828_R1_H1_R1

/-! A short vector in an integral ternary form of determinant nine.
A change of basis reduces either the first diagonal entry or the Gram determinant
of the first two columns. Their product is a positive integer throughout. -/

lemma nearest (a d : ℤ) (ha : 0 < a) :
    ∃ t : ℤ, 4 * (d + a*t)^2 ≤ a^2 := by
  let n := (2*d+a) / (2*a)
  have hm := Int.emod_add_mul_ediv (2*d+a) (2*a)
  have hn := Int.emod_nonneg (2*d+a) (show 2*a ≠ 0 by omega)
  have hl := Int.emod_lt_of_pos (2*d+a) (show 0 < 2*a by omega)
  refine ⟨-n, ?_⟩
  have hk : 0 ≤ a + 2*(d+a*(-n)) := by dsimp [n]; linarith
  have hj : 0 ≤ a - 2*(d+a*(-n)) := by dsimp [n]; linarith
  nlinarith only [mul_nonneg hk hj]

lemma bound_first {a l : ℤ} (ha : 0 < a)
    (h : 3 * a^2 ≤ 4*l) (g : 3*l^2 ≤ 36*a) : a < 3 := by
  by_contra! h3
  have h9 : 9 ≤ a^2 := by nlinarith
  have h27 : 27*a ≤ a^2*a^2 :=
    calc
      _ ≤ 9*a^2 := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right h9 (sq_nonneg _)
  have hh := mul_self_le_mul_self (by positivity) h
  nlinarith only [h27, hh, g, ha]

lemma pair_change (a b d : ℤ) (ha : 0 < a) (hl : 0 < a*b-d^2)
    (bad : 4*(a*b-d^2) < 3*a^2) :
    ∃ t : ℤ, 0 < b+2*t*d+t^2*a ∧ b+2*t*d+t^2*a < a := by
  obtain ⟨t, ht⟩ := nearest a d ha
  have eq : a*(b+2*t*d+t^2*a) = (a*b-d^2) + (d+a*t)^2 := by ring
  refine ⟨t, (mul_pos_iff_of_pos_left ha).mp ?_, (mul_lt_mul_iff_of_pos_left ha).mp ?_⟩
  · rw [eq]
    positivity
  · rw [eq]
    nlinarith only [ht,bad]

lemma small_gram_aux (n : ℕ) (a b c d e f : ℤ)
    (ha : 0 < a) (hl : 0 < a*b-d^2)
    (hd : a*b*c + 2*d*e*f - a*f^2 - b*e^2 - c*d^2 = 9)
    (hn : a*(a*b-d^2) = n) :
    ∃ i j k : ℤ, 0 < a*i^2 + b*j^2 + c*k^2 + 2*d*i*j + 2*e*i*k + 2*f*j*k ∧
        a*i^2 + b*j^2 + c*k^2 + 2*d*i*j + 2*e*i*k + 2*f*j*k < 3 := by
  induction n using Nat.strong_induction_on generalizing a b c d e f with
  | h n ih =>
    by_cases h1 : 3*a^2 ≤ 4*(a*b-d^2)
    · have eq : (a*b-d^2)*(a*c-e^2) - (a*f-d*e)^2 = 9*a := by
        linear_combination a * hd
      by_cases h2 : 3*(a*b-d^2)^2 ≤ 36*a
      · exact ⟨1, 0, 0, by simpa using ha, by simpa using bound_first ha h1 h2⟩
      obtain ⟨t, ht0, ht⟩ :=
        pair_change (a*b-d^2) (a*c-e^2) (a*f-d*e) hl (by omega) (by omega)
      let u := c+2*t*f+t^2*b
      let v := e+t*d
      have new : a*u-v^2 = (a*c-e^2)+2*t*(a*f-d*e)+t^2*(a*b-d^2) := by
        dsimp [u,v]; ring
      have hsmall : a*(a*u-v^2) < (n:ℤ) := by
        rw [← hn, new]; exact mul_lt_mul_of_pos_left ht ha
      have hpos : 0 < a*u-v^2 := new.symm ▸ ht0
      have hnew : a*u*b + 2*v*d*(f+t*b) - a*(f+t*b)^2 - u*d^2 - b*v^2 = 9 := by
        dsimp [u,v]; linear_combination hd
      obtain ⟨i,j,k,he⟩ := ih (a*(a*u-v^2)).toNat (by have := mul_pos ha hpos; omega)
        a u b v d (f+t*b) ha hpos hnew (by rw [Int.toNat_of_nonneg (by positivity)])
      refine ⟨i, t*j+k, j, ?_⟩
      dsimp [u,v] at he
      convert he using 2 <;> ring
    · obtain ⟨t, ht0, ht⟩ := pair_change a b d ha hl (by omega)
      let u := b+2*t*d+t^2*a
      let v := d+t*a
      have new : u*a-v^2 = a*b-d^2 := by dsimp [u,v]; ring
      have hsmall : u*(u*a-v^2) < (n:ℤ) := by
        rw [← hn, new]; exact mul_lt_mul_of_pos_right ht hl
      have hpos : 0 < u*a-v^2 := new.symm ▸ hl
      have hnew : u*a*c + 2*v*(f+t*e)*e - u*e^2 - a*(f+t*e)^2 - c*v^2 = 9 := by
        dsimp [u,v]; linear_combination hd
      obtain ⟨i,j,k,he⟩ := ih (u*(u*a-v^2)).toNat (by have h0 : 0 < u*(u*a-v^2) := mul_pos ht0 hpos; omega)
        u a c v (f+t*e) e ht0 hpos hnew
        (by rw [Int.toNat_of_nonneg (mul_pos ht0 hpos).le])
      refine ⟨t*i+j, i, k, ?_⟩
      dsimp [u,v] at he
      convert he using 2 <;> ring

open MollinWalshThreeSquares

/-! The auxiliary prime has residue −3 modulo 4m. The two minus signs in
quadratic reciprocity cancel because m is 3 modulo 4 and 1 modulo 3. -/
lemma auxiliary (m : ℕ) (hm : m % 24 = 7) :
    ∃ (q : ℕ) (b h t : ℤ), 0 < q ∧
      (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ q) ∧
      (q : ℤ) + 3 = m*t ∧ (q : ℤ)*h = b^2 + m := by
  have hcop : IsCoprime (-3 : ℤ) ((4*m : ℕ) : ℤ) := by
    refine ⟨(4*(m:ℤ)-1)/3, 1, ?_⟩
    push_cast
    omega
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  have hq4 : q % 4 = 1 := by
    have hh : (q:ℤ) = 4*(-(m*t))-3 := by linear_combination -ht
    omega
  have hd : (q:ℤ) + 3 = m*(-4*t) := by linear_combination -ht
  have hm4 : m % 4 = 3 := by omega
  have hmo : Odd m := Nat.odd_iff.mpr (by omega)
  have hqo : Odd q := Nat.odd_iff.mpr (by omega)
  have h3 : jacobiSym (m:ℤ) 3 = 1 := by
    rw [← jacobiSym.one_left 3]
    exact jacobiSym.mod_left' (by norm_num; omega)
  have hJq : jacobiSym (q:ℤ) m = 1 := by
    have hr : jacobiSym (q:ℤ) m = jacobiSym ((-1:ℤ)*(3:ℕ)) m := by
      apply jacobiSym.mod_left'
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
      apply Int.emod_eq_zero_of_dvd
      exact ⟨-4*t, by push_cast; linear_combination hd⟩
    rw [hr, jacobiSym.mul_left, jacobiSym.at_neg_one hmo, ZMod.χ₄_nat_three_mod_four hm4,
      jacobiSym.quadratic_reciprocity_three_mod_four (show 3%4 = 3 by decide) hm4, h3]
    norm_num
  have : Fact q.Prime := ⟨hq⟩
  have hJ : jacobiSym (-(m:ℤ)) q = 1 := by
    rw [← neg_one_mul (m:ℤ), jacobiSym.mul_left, jacobiSym.at_neg_one hqo,
      ZMod.χ₄_nat_one_mod_four hq4, jacobiSym.quadratic_reciprocity_one_mod_four' hmo hq4, hJq]
    norm_num
  obtain ⟨b, h, hb⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  refine ⟨q,b,h,-4*t,hq.pos,?_,hd,hb.symm⟩
  intro p hp hp4 hdvd
  have h := (Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd
  omega

open MollinWalshThreeSquares

-- The binary part follows the Ankeny proof formalized by @amurthy04,
-- @ivillar and @dwilfand-sys in the parent reduction. At primes dividing
-- m we now have q ≡ −3 and q ≡ 3y², and 3 is coprime to m.
lemma weighted_binary (m Q : ℕ) (hQ0 : 0 < Q) (hm : Squarefree m) (hm3 : m % 3 = 1)
    (hQm : (m : ℤ) ∣ (Q : ℤ) + 3)
    (hQ : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) (G : ℕ) (R e y : ℤ)
    (h1 : (m : ℤ) = R ^ 2 + 3*G) (h2 : (Q : ℤ) * G = e ^ 2 + m * y ^ 2) (h3 : (m : ℤ) ∣ R - e) :
    ∃ u w : ℕ, G = u ^ 2 + w ^ 2 := by
  rw [Nat.eq_sq_add_sq_iff]
  intro p hp hp4
  obtain ⟨hpp, hpG, hG0⟩ := Nat.mem_primeFactors.mp hp
  have : Fact p.Prime := ⟨hpp⟩
  have hpG' : (p : ℤ) ∣ (G : ℤ) := by exact_mod_cast hpG
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
  have hp0 : (p : ℤ) ≠ 0 := hprime.ne_zero
  have hpm : ¬ (p : ℤ) ∣ m := by
    intro hpm
    have hpR : (p : ℤ) ∣ R := by
      have hR2 : (p : ℤ) ∣ R ^ 2 := by
        have : R ^ 2 = m - 3*G := by linear_combination -h1
        rw [this]; exact dvd_sub hpm (dvd_mul_of_dvd_right hpG' _)
      exact hprime.dvd_of_dvd_pow hR2
    have hpe : (p : ℤ) ∣ e := by
      have hRe : (p : ℤ) ∣ R - e := dvd_trans hpm h3
      have h := dvd_sub hpR hRe
      simpa using h
    obtain ⟨R', rfl⟩ := hpR
    obtain ⟨e', rfl⟩ := hpe
    obtain ⟨G', hG'⟩ := hpG'
    obtain ⟨m', hm'⟩ := hpm
    have e1 : m' = p * R' ^ 2 + 3*G' := by
      apply mul_left_cancel₀ hp0
      rw [← hm', h1, hG']; ring
    have e2 : G' * (Q - 3*y ^ 2) = p * (e' ^ 2 + R' ^ 2 * y ^ 2) := by
      apply mul_left_cancel₀ hp0
      have h2' := h2
      rw [hG', hm', e1] at h2'
      linear_combination h2'
    have hdvd : (p : ℤ) ∣ G' * (Q - 3*y ^ 2) := ⟨_, e2⟩
    rcases hprime.dvd_or_dvd hdvd with hG'p | hQy
    · have hm'p : (p : ℤ) ∣ m' := by rw [e1]; exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hG'p _)
      obtain ⟨m'', rfl⟩ := hm'p
      have hsq : p * p ∣ m := by
        have : ((p * p : ℕ) : ℤ) ∣ (m : ℤ) := ⟨m'', by rw [hm']; push_cast; ring⟩
        exact_mod_cast this
      have hu := hm p hsq
      rw [Nat.isUnit_iff] at hu
      exact hpp.one_lt.ne' hu
    · have hQ1 := dvd_trans (show (p:ℤ) ∣ m by exact ⟨m',hm'⟩) hQm
      have hp3 : ¬ (p : ℤ) ∣ 3 := by
        intro heq
        have hd : p ∣ (3:ℕ) := by exact_mod_cast heq
        have : p = 3 := (Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp hd
        have hd' : p ∣ m := by exact_mod_cast (show (p:ℤ) ∣ m from ⟨m',hm'⟩)
        rw [this] at hd'
        omega
      have hy1 : (p : ℤ) ∣ y ^ 2 + 1 := by
        have he : (p:ℤ) ∣ 3 * (y^2+1) := by
          rw [show 3 * (y^2+1) = (Q:ℤ)+3-(Q-3*y^2) by ring]
          exact dvd_sub hQ1 hQy
        exact (hprime.dvd_or_dvd he).resolve_left hp3
      have hz : ((y : ZMod p)) ^ 2 + 1 = 0 := by
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (y ^ 2 + 1) p).mpr hy1
        push_cast at h; exact h
      have hsq : IsSquare (-1 : ZMod p) := ⟨(y : ZMod p), by linear_combination -hz⟩
      exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp4
  have hmR : (p : ℤ) ∣ m - R ^ 2 := by
    have : (m : ℤ) - R ^ 2 = 3*G := by linear_combination h1
    rw [this]; exact dvd_mul_of_dvd_right hpG' _
  have hev := even_padicValNat_sq_add p hp4 m R hmR hpm (Q * G) e y (by push_cast; exact h2)
  rw [padicValNat.mul hQ0.ne' hG0, padicValNat.eq_zero_of_not_dvd (hQ p hpp hp4), zero_add] at hev
  exact hev

lemma starting_equation {m q b h t : ℤ} (hm : 0 < m) (h3 : m % 3 = 1) (hq : 0 < q)
    (ht : q+3 = m*t) (hb : q*h = b^2+m) :
    ∃ R e y G : ℤ, 0 ≤ G ∧ m = R^2 + 3*G ∧ q*G = e^2+m*y^2 ∧ m ∣ R-e := by
  have minor : m*(q*t)-q^2 = 3*q := by linear_combination -q*ht
  have det : m*(q*t)*(h*t-1) + 2*q*b*(b*t) - m*(b*t)^2 - (q*t)*b^2 -
      (h*t-1)*q^2 = 9 := by
    linear_combination -(q*(h*t-1)-b^2*t+3)*ht + 3*t*hb
  have hpos : 0 < m*(q*t)-q^2 := by omega
  obtain ⟨z,x,y,hlo,hhi⟩ := small_gram_aux _ m (q*t) (h*t-1) q b (b*t)
    hm hpos det (Int.toNat_of_nonneg (mul_pos hm hpos).le).symm
  let e := q*x+b*y
  let R := e+m*z
  let G := q*x^2+2*b*x*y+h*y^2
  let r := m*z^2 + q*t*x^2 + (h*t-1)*y^2 + 2*q*z*x + 2*b*z*y + 2*(b*t)*x*y
  have h1 : m*r = R^2 + 3*G := by
    dsimp [r,G,R,e]
    linear_combination -(q*x^2+2*b*x*y+h*y^2)*ht + y^2*hb
  have h2 : q*G = e^2+m*y^2 := by
    dsimp [G,e]
    linear_combination y^2*hb
  have hG : 0 ≤ G := by
    apply (mul_nonneg_iff_of_pos_left hq).mp
    rw [h2]
    positivity
  have hr : r = 1 ∨ r = 2 := by
    change 0 < r at hlo
    change r < 3 at hhi
    omega
  have hr1 : r = 1 := by
    rcases hr with hr | hr
    · exact hr
    · have hsq : R^2 % 3 = 0 ∨ R^2 % 3 = 1 := by
        rw [sq, Int.mul_emod]
        have hr' : R % 3 = 0 ∨ R % 3 = 1 ∨ R % 3 = 2 := by omega
        rcases hr' with hx | hx | hx <;> rw [hx] <;> decide
      rw [hr] at h1
      omega
  rw [hr1, mul_one] at h1
  exact ⟨R,e,y,G,hG,h1,h2,z,by dsimp [R]; ring⟩

lemma represent_133 (m : ℕ) (hs : Squarefree m) (hm : m % 24 = 7) :
    ∃ x y z : ℤ, x^2 + 3*y^2 + 3*z^2 = m := by
  obtain ⟨q,b,h,t,hq,hgood,ht,hb⟩ := auxiliary m hm
  obtain ⟨R,e,y,G,hG,h1,h2,h3⟩ :=
    starting_equation (by omega) (by omega) (by omega) ht hb
  lift G to ℕ using hG
  obtain ⟨v,w,hw⟩ := weighted_binary m q hq hs (by omega) ⟨t,ht⟩ hgood G R e y h1 h2 h3
  have hw' : (G:ℤ) = (v:ℤ)^2 + (w:ℤ)^2 := by exact_mod_cast hw
  exact ⟨R,v,w,by linear_combination -h1 - 3*hw'⟩

/-! Reflections of x² + 3y² + 3z². The linear map on the first two
coordinates fixes the line x = y. Its denominator is two. -/

lemma reflection {m x y z d : ℤ} (hr : x^2 + 3*y^2 + 3*z^2 = m)
    (hd : 2*d = x-y) :
    (x-3*d)^2 + 3*(y+d)^2 + 3*z^2 = m := by
  linear_combination hr + 6*d*hd

lemma swap_yz {m x y z : ℤ} (hr : x^2 + 3*y^2 + 3*z^2 = m) :
    x^2 + 3*z^2 + 3*y^2 = m := by linear_combination hr

lemma odd_start {m x y z : ℤ} (hm : m % 8 = 7) (hr : x^2 + 3*y^2 + 3*z^2 = m) :
    ∃ a b c : ℤ, a^2 + 3*b^2 + 3*c^2 = m ∧ a%2 = 1 ∧ b%2 = 1 ∧ c%2 = 1 := by
  have table : ∀ i j k : Fin 8, (i.val^2+3*j.val^2+3*k.val^2)%8 = 7 →
      (i.val%2 = 1 ∧ j.val%2 = 1 ∧ k.val%2 = 1) ∨
      (i.val%2 = 0 ∧ j.val%2 = 0 ∧ k.val%2 = 1 ∧ i.val%4 ≠ j.val%4) ∨
      (i.val%2 = 0 ∧ k.val%2 = 0 ∧ j.val%2 = 1 ∧ i.val%4 ≠ k.val%4) := by
    decide
  have hres : ((x%8)^2 + 3*(y%8)^2 + 3*(z%8)^2)%8 = 7 := by
    rw [← hm, ← hr]
    simp only [sq, Int.add_emod, Int.mul_emod, Int.emod_emod]
  have key : ((x%8).toNat^2 + 3*(y%8).toNat^2 + 3*(z%8).toNat^2)%8 = 7 := by
    have hx : 0 ≤ x%8 := by omega
    have hy : 0 ≤ y%8 := by omega
    have hz : 0 ≤ z%8 := by omega
    zify
    simpa only [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy, Int.toNat_of_nonneg hz] using hres
  have ht := table ⟨(x%8).toNat,by omega⟩ ⟨(y%8).toNat,by omega⟩ ⟨(z%8).toNat,by omega⟩ key
  dsimp only at ht
  rcases ht with h | h | h
  · exact ⟨x,y,z,hr,by omega,by omega,by omega⟩
  · let d := (x-y)/2
    have hd : 2*d = x-y := by dsimp [d]; omega
    exact ⟨_,_,_,reflection hr hd,by omega,by omega,by omega⟩
  · let d := (x-z)/2
    have hd : 2*d = x-z := by dsimp [d]; omega
    exact ⟨_,_,_,reflection (swap_yz hr) hd,by omega,by omega,by omega⟩

lemma change_sign (x : ℤ) (hx : x%2 = 1) (hx3 : x%3 ≠ 0) :
    ∃ u : ℤ, u^2 = x^2 ∧ u%2 = 1 ∧ u%3 = 1 := by
  rcases (show x%3 = 1 ∨ x%3 = 2 by omega) with h | h
  · exact ⟨x,rfl,hx,h⟩
  · exact ⟨-x,by ring,by omega,by omega⟩

lemma one_multiple {m : ℤ} (hm : m%3 = 1)
    (no : ¬∃ a b c : ℤ, a^2 + 27*b^2 + 27*c^2 = m)
    (x y z : ℤ) (hr : x^2 + 3*y^2 + 3*z^2 = m)
    (hx : x%2 = 1) (hz : z%2 = 1) :
    y%3 ≠ 0 := by
  intro h
  apply no
  have hx3 : x%3 ≠ 0 := by
    intro hf
    have he : x^2 % 3 = 0 := by rw [sq,Int.mul_emod,hf]; decide
    omega
  have finish : ∀ a b : ℤ, a^2 + 3*b^2 + 3*y^2 = m → b%3 = 0 →
      ∃ s t u : ℤ, s^2 + 27*t^2 + 27*u^2 = m := by
    intro a b he hb
    obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero hb
    obtain ⟨u, hu⟩ := Int.dvd_of_emod_eq_zero h
    exact ⟨a,t,u,by rw [ht,hu] at he; linear_combination he⟩
  by_cases hz3 : z%3 = 0
  · exact finish x z (swap_yz hr) hz3
  obtain ⟨u,hu,hu2,hu3⟩ := change_sign x hx hx3
  obtain ⟨v,hv,hv2,hv3⟩ := change_sign z hz hz3
  have he : u^2 + 3*(-v)^2 + 3*y^2 = m := by rw [hu,neg_sq,hv]; exact swap_yz hr
  have hd : 2*((u+v)/2) = u-(-v) := by omega
  exact finish _ _ (reflection he hd) (by omega)

/-! In the absence of a solution, no normalized odd triple can lose its
parity on reflection. Indeed the other sign would then give an odd triple
with a coefficient divisible by three. -/
lemma preserve_odd {m : ℤ} (hm : m%3 = 1)
    (no : ¬∃ a b c : ℤ, a^2 + 27*b^2 + 27*c^2 = m)
    {x y z : ℤ} (hr : x^2 + 3*y^2 + 3*z^2 = m)
    (hx : x%6 = 1) (hy : y%6 = 1) (hz : z%6 = 1) :
    (x-3*((x-y)/2))%6 = 1 ∧ (y+(x-y)/2)%6 = 1 := by
  by_contra h
  have he : x^2 + 3*(-y)^2 + 3*z^2 = m := by rwa [neg_sq]
  have hd : 2*((x+y)/2) = x-(-y) := by omega
  have hh := one_multiple hm no _ _ _ (reflection he hd) (by omega) (by omega)
  omega

lemma divisible_gaps {m : ℤ} (hm : m%3 = 1)
    (no : ¬∃ a b c : ℤ, a^2 + 27*b^2 + 27*c^2 = m) (n : ℕ) :
    ∀ x y z : ℤ, x^2 + 3*y^2 + 3*z^2 = m →
      x%6 = 1 → y%6 = 1 → z%6 = 1 → 2^n ∣ x-y := by
  induction n with
  | zero =>
    intro x y z _ _ _ _
    simp
  | succ n ih =>
    intro x y z hr hx hy hz
    let d := (x-y)/2
    have hd : 2*d = x-y := by dsimp [d]; omega
    have h1 := ih x y z hr hx hy hz
    have h2 := ih x z y (swap_yz hr) hx hz hy
    obtain ⟨hx',hy'⟩ := preserve_odd hm no hr hx hy hz
    have h3 := ih _ _ _ (swap_yz (reflection hr hd)) hx' hz hy'
    have hh : 2^n ∣ d := by
      rw [show d = (x-z) - (x-3*d-z) - (x-y) by linear_combination -hd]
      exact dvd_sub (dvd_sub h2 h3) h1
    rw [pow_succ',← hd]
    exact mul_dvd_mul_left _ hh

lemma eq_of_all_twos {x y : ℤ} (h : ∀ n : ℕ, 2^n ∣ x-y) : x = y := by
  by_contra hne
  have hh : 2^(x-y).natAbs ∣ (x-y).natAbs := by
    simpa only [Int.natAbs_pow, show Int.natAbs 2 = 2 by decide] using
      (Int.natAbs_dvd_natAbs.mpr (h (x-y).natAbs))
  exact (x-y).natAbs.lt_two_pow_self.not_ge (Nat.le_of_dvd
    (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)) hh)

/-- A representation by the first form either descends to the second form,
or its value is seven times a square. -/
theorem reflect_or_diagonal {m : ℤ} (hm : m % 24 = 7)
    (rep : ∃ x y z : ℤ, x^2 + 3*y^2 + 3*z^2 = m) :
    (∃ x y z : ℤ, x^2 + 27*y^2 + 27*z^2 = m) ∨ ∃ t : ℤ, m = 7*t^2 := by
  by_cases no : ∃ a b c : ℤ, a^2 + 27*b^2 + 27*c^2 = m
  · exact Or.inl no
  right
  obtain ⟨u,v,w,h⟩ := rep
  obtain ⟨a,b,c,hr,ha,hb,hc⟩ := odd_start (by omega) h
  have hm3 : m % 3 = 1 := by omega
  have ha3 : a%3 ≠ 0 := by
    intro he
    have hh : a^2 % 3 = 0 := by rw [sq,Int.mul_emod,he]; decide
    omega
  obtain ⟨x,hx,hx2,hx3⟩ := change_sign a ha ha3
  obtain ⟨y,hy,hy2,hy3⟩ := change_sign b hb (one_multiple hm3 no _ _ _ hr ha hc)
  obtain ⟨z,hz,hz2,hz3⟩ := change_sign c hc (one_multiple hm3 no _ _ _ (swap_yz hr) ha hb)
  have hnew : x^2 + 3*y^2 + 3*z^2 = m := by rwa [hx,hy,hz]
  have hxy := eq_of_all_twos (x := x) (y := y)
    (fun n => divisible_gaps hm3 no n _ _ _ hnew (by omega) (by omega) (by omega))
  have hxz := eq_of_all_twos (x := x) (y := z)
    (fun n => divisible_gaps hm3 no n _ _ _ (swap_yz hnew) (by omega) (by omega) (by omega))
  rw [← hxy, ← hxz] at hnew
  exact ⟨x,by linear_combination -hnew⟩

theorem seven_mod_twenty_four (m : ℕ) (hs : Squarefree m)
    (hm : m % 24 = 7) (hl : 7 < m) :
    ∃ a b c : ℕ, a^2 + 27*b^2 + 27*c^2 = m := by
  have hr := represent_133 m hs hm
  rcases reflect_or_diagonal (by omega) hr with ⟨x,y,z,he⟩ | ⟨t,ht⟩
  · refine ⟨x.natAbs,y.natAbs,z.natAbs,?_⟩
    zify
    simpa only [Int.natCast_natAbs, sq_abs] using he
  · have ht' : m = 7*t.natAbs^2 := by
      zify
      simpa only [Int.natCast_natAbs, sq_abs] using ht
    have hd : t.natAbs*t.natAbs ∣ m := ⟨7,by rw [ht']; ring⟩
    have ht1 := Nat.isUnit_iff.mp (hs t.natAbs hd)
    simp [ht1] at ht'
    omega

open OMA.S_oeis_a056828

lemma powerful_atom (a b : ℕ) : a^2*b^3 = 0 ∨ IsPowerful (a^2*b^3) := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  refine Or.inr ⟨by positivity, ?_⟩
  intro p hp hd
  rcases hp.dvd_mul.mp hd with h | h
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2) _
  · exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2).trans
      (pow_dvd_pow b (by decide : 2 ≤ 3))) _

theorem residue_seven (m : ℕ) (hs : Squarefree m) (hm : m % 24 = 7) (hl : 7 < m) :
    ∃ x y z : ℕ, (x = 0 ∨ IsPowerful x) ∧ (y = 0 ∨ IsPowerful y) ∧
        (z = 0 ∨ IsPowerful z) ∧ x + y + z = m := by
  obtain ⟨a,b,c,h⟩ := seven_mod_twenty_four m hs hm hl
  exact ⟨_,_,_,powerful_atom a 1,powerful_atom b 3,powerful_atom c 3, by
    linear_combination h⟩

/-! Bounded integer orbits of a product of rotations. We only need
a quadratic relation on the three transverse coordinates. -/

lemma recurring_dvd {N t : ℤ} (ht : IsCoprime t N) (z : ℕ → ℤ)
    (hz : ∀ i, t * z (i+1) = N * (z i + z (i+2))) (k i : ℕ) :
    N^k ∣ z (i+k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    apply (ht.symm.pow_left).dvd_of_dvd_mul_left
    rw [← Nat.add_assoc, hz, pow_succ']
    exact mul_dvd_mul_left _ (dvd_add (ih i)
      (by rw [show i+k+2 = i+2+k by omega]; exact ih _))

lemma height_dvd {N t : ℤ} (hN : 1 < N) (ht : IsCoprime t N)
    (x y z : ℕ → ℤ) (b c R : ℤ)
    (hx : ∀ i, t*x (i+1) = N*(x i+x (i+2)))
    (hy : ∀ i, t*y (i+1) = N*(y i+y (i+2)))
    (hz : ∀ i, t*z (i+1) = N*(z i+z (i+2)))
    (hb : 0 < b) (hc : 0 < c)
    (hR : ∀ i, b*x i^2+c*y i^2+b*c*z i^2 ≤ R) :
    ∃ k : ℕ, b*x k^2+c*y k^2+b*c*z k^2 = 0 := by
  let k := R.natAbs
  have hi : k < (N^k).natAbs := by
    rw [Int.natAbs_pow]
    exact lt_of_lt_of_le k.lt_two_pow_self (Nat.pow_le_pow_left (by omega) k)
  have pass (v : ℕ → ℤ) (a : ℤ) (hv : ∀ i, t*v (i+1) = N*(v i+v (i+2))) :
      N^k ∣ a*v k^2 := by
    have h : N^k ∣ v k := by simpa using recurring_dvd ht v hv k 0
    exact dvd_mul_of_dvd_right (h.pow (by decide : (2:ℕ) ≠ 0)) a
  have hh := dvd_add (dvd_add (pass x b hx) (pass y c hy)) (pass z (b*c) hz)
  refine ⟨k, ?_⟩
  by_contra hn
  have hu := Int.natAbs_le_of_dvd_ne_zero hh hn
  have hh' : 0 ≤ b*x k^2+c*y k^2+b*c*z k^2 := by positivity
  have hv := hR k
  dsimp [k] at *
  omega

lemma squarefree_comparison {n a u : ℤ} (hn : Squarefree n) (ha : 0 < a)
    (h : n * a = u^2) : n ≤ a := by
  have hd : n ∣ u := (hn.dvd_pow_iff_dvd (by decide : (2:ℕ) ≠ 0)).mp ⟨a,h.symm⟩
  obtain ⟨k,hk⟩ := hd
  have he : a = n*k^2 := by
    apply mul_left_cancel₀ hn.ne_zero
    rw [h,hk]
    ring
  exact Int.le_of_dvd ha ⟨_, he⟩

open Matrix

lemma orbit_rec {A : Matrix (Fin 3) (Fin 3) ℤ} {N t : ℤ} (hN : 1 < N)
    (v : ℕ → Fin 3 → ℤ) (w : Fin 3 → ℤ)
    (ha : ∀ i, A *ᵥ (v i) = N • v (i+1)) (j k : Fin 3)
    (hr : ∀ x : Fin 3 → ℤ, let h (z : Fin 3 → ℤ) := z j*w k-z k*w j
      h (A *ᵥ A *ᵥ x) + N^2*h x = t*h (A *ᵥ x)) (i : ℕ) :
    let z (l : ℕ) := v l j*w k-v l k*w j
    t*z (i+1) = N*(z i+z (i+2)) := by
  have h := hr (v i)
  dsimp only at h ⊢
  rw [ha, Matrix.mulVec_smul, ha] at h
  simp only [Pi.smul_apply,smul_eq_mul] at h
  apply mul_left_cancel₀ (show N ≠ 0 by omega)
  linear_combination -h

open Matrix

/-- A bounded integral orbit with a transverse recurrence forces the
squarefree represented value below the reference vector's norm. -/
theorem orbit_bound {A : Matrix (Fin 3) (Fin 3) ℤ} {N t : ℤ} (hN : 1 < N)
    (ht : IsCoprime t N) (sf : ℤ) (hs : Squarefree sf)
    (b c : ℤ) (hb : 0 < b) (hc : 0 < c)
    (v : ℕ → Fin 3 → ℤ) (w : Fin 3 → ℤ)
    (ha : ∀ i, A *ᵥ (v i) = N • v (i+1))
    (hv : ∀ i, v i 0^2 + b*v i 1^2 + c*v i 2^2 = sf)
    (hw : 0 < w 0^2+b*w 1^2+c*w 2^2)
    (hr : ∀ x : Fin 3 → ℤ, ∀ j k, let h (z : Fin 3 → ℤ) := z j*w k-z k*w j
      h (A *ᵥ A *ᵥ x) + N^2*h x = t*h (A *ᵥ x)) :
    sf ≤ w 0^2+b*w 1^2+c*w 2^2 := by
  let u (j k : Fin 3) (i : ℕ) := v i j*w k-v i k*w j
  let m := w 0^2+b*w 1^2+c*w 2^2
  let inner (i : ℕ) := v i 0*w 0 + b*v i 1*w 1 + c*v i 2*w 2
  have eq (i : ℕ) :
      b*u 0 1 i^2+c*u 0 2 i^2+b*c*u 1 2 i^2 = sf*m-(inner i)^2 := by
    rw [← hv i]
    dsimp [u,m,inner]
    ring
  have hs' (j k : Fin 3) := orbit_rec hN v w ha j k (fun x => hr x j k)
  obtain ⟨i,hi⟩ := height_dvd hN ht (u 0 1) (u 0 2) (u 1 2) b c (sf*m)
    (hs' 0 1) (hs' 0 2) (hs' 1 2) hb hc (fun i => by rw [eq]; exact sub_le_self _ (sq_nonneg _))
  rw [eq] at hi
  exact squarefree_comparison hs hw (sub_eq_zero.mp hi)

/-- Repeatedly choose the guaranteed successor. -/
lemma run_orbit {A : Matrix (Fin 3) (Fin 3) ℤ} {N : ℤ}
    (P : (Fin 3 → ℤ) → Prop) (start : ∃ x, P x)
    (step : ∀ x, P x → ∃ y, P y ∧ A *ᵥ x = N • y) :
    ∃ v : ℕ → Fin 3 → ℤ, (∀ i, P (v i)) ∧ ∀ i, A *ᵥ (v i) = N • v (i+1) := by
  obtain ⟨x,hx⟩ := start
  have hs (z : Subtype P) : ∃ y : Subtype P, A *ᵥ z.val = N • y.val := by
    obtain ⟨y,hy,h⟩ := step z.val z.property
    exact ⟨⟨y,hy⟩,h⟩
  choose f hf using hs
  let a : ℕ → Subtype P := Nat.rec ⟨x,hx⟩ (fun _ z => f z)
  exact ⟨fun i => (a i).val, fun i => (a i).property, fun i => hf (a i)⟩

open Matrix

lemma mat_reduced (L : ℤ) (A : Matrix (Fin 3) (Fin 3) ℤ) (x : Fin 3 → ℤ) (j : Fin 3) :
    (A *ᵥ (fun i => x i % L)) j % L = (A *ᵥ x) j % L := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, Int.add_emod, Int.mul_emod, Int.emod_emod]

lemma scalar_reduced (L p : ℤ) (x : Fin 3 → ℤ) (j : Fin 3) :
    (p • (fun i => x i % L)) j % L = (p • x) j % L := by
  simp only [Pi.smul_apply, smul_eq_mul, Int.mul_emod, Int.emod_emod]

lemma lift_rotation {L p n : ℤ} (hp : 0 < p) (hd : p ∣ L)
    (q : (Fin 3 → ℤ) → ℤ) (hq : ∀ x, q (p • x) = p^2 * q x)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : ∀ x, q (A *ᵥ x) = p^2 * q x)
    (x : Fin 3 → ℤ) (hx : q x = n)
    (hdiv : ∀ j, p ∣ (A *ᵥ (fun i => x i % L)) j) :
    ∃ y : Fin 3 → ℤ, q y = n ∧ A *ᵥ x = p • y ∧
       (fun j => (A *ᵥ (fun i => x i % L)) j % L) =
          (fun j => (p • (fun i => y i % L)) j % L) := by
  have h (j : Fin 3) : p ∣ (A *ᵥ x) j := by
    have hm : (A *ᵥ (fun i => x i % L)) j ≡ (A *ᵥ x) j [ZMOD L] :=
      mat_reduced L A x j
    have hh := hd.trans (Int.modEq_iff_dvd.mp hm)
    exact (dvd_sub_left (hdiv j)).mp hh
  choose y hy using h
  have he : A *ᵥ x = p • y := funext hy
  refine ⟨y,?_,he,?_⟩
  · apply mul_left_cancel₀ (show p^2 ≠ 0 by positivity)
    rw [← hq, ← he, hA, hx]
  · funext j
    rw [mat_reduced, scalar_reduced, he]

lemma scale_diag (p b c : ℤ) (x : Fin 3 → ℤ) :
    (p • x) 0^2 + b*(p • x) 1^2 + c*(p • x) 2^2 =
      p^2 * (x 0^2 + b*x 1^2 + c*x 2^2) := by
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

open Matrix

/-- Lift a finite path in the residue graph one step at a time. -/
lemma lift_path {L p n : ℤ} (hp : 0 < p) (hd : p ∣ L)
    (q : (Fin 3 → ℤ) → ℤ) (hq : ∀ x, q (p • x) = p^2 * q x)
    (S : Set (Fin 3 → ℤ)) (hS : ∀ y, q y = n → (fun j => y j % L) ∈ S)
    (k : ℕ) (a : ℕ → Matrix (Fin 3) (Fin 3) ℤ) (T : ℕ → Set (Fin 3 → ℤ))
    (step : ∀ i < k, (∀ x, q (a i *ᵥ x) = p^2*q x) ∧
      ∀ x ∈ T i, (∀ j, p ∣ (a i *ᵥ x) j) ∧
        ∀ y ∈ S, (fun j => (a i *ᵥ x) j % L) = (fun j => (p • y) j % L) → y ∈ T (i+1))
    (x : Fin 3 → ℤ) (hx : q x = n) (hT : (fun j => x j % L) ∈ T 0) :
    ∃ z : Fin 3 → ℤ, q z = n ∧ (fun j => z j % L) ∈ T k ∧
      ((List.range k).reverse.map a).prod *ᵥ x = p^k • z := by
  induction k with
  | zero => exact ⟨x,hx,hT,by simp⟩
  | succ i ih =>
    obtain ⟨y,hy,hmem,hmat⟩ := ih (fun j hj => step j (by omega))
    obtain ⟨ha,hm⟩ := step i (by omega)
    obtain ⟨hdv,hst⟩ := hm _ hmem
    obtain ⟨z,hz,he,hr⟩ := lift_rotation hp hd q hq (a i) ha y hy hdv
    refine ⟨z,hz,hst _ (hS z hz) hr,?_⟩
    simp only [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.map_cons, List.prod_cons]
    rw [← Matrix.mulVec_mulVec, hmat, Matrix.mulVec_smul, he, smul_smul, pow_succ]

/-- Either some step leaves the set of represented residues or
a loop bounds the norm of the original representation. -/
lemma path_bound {L p n b c f : ℤ} (hp : 0 < p) (hd : p ∣ L)
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (hs : Squarefree n)
    (S : Set (Fin 3 → ℤ))
    (hS : ∀ y : Fin 3 → ℤ, y 0^2+b*y 1^2+c*y 2^2=n → (fun j => y j % L) ∈ S)
    (hsr : ∀ x ∈ S, ∃ y : Fin 3 → ℤ, y 0^2+b*y 1^2+c*y 2^2=n ∧ (fun j => y j % L) = x)
    (k : ℕ) (a : ℕ → Matrix (Fin 3) (Fin 3) ℤ) (T : ℕ → Set (Fin 3 → ℤ))
    (hne : (T 0).Nonempty) (hstart : T 0 ⊆ S) (hret : T k ⊆ T 0) :
    let q (x : Fin 3 → ℤ) := x 0^2 + b*x 1^2 + c*x 2^2
    (∀ i < k, (∀ x : Fin 3 → ℤ, q (a i *ᵥ x)=p^2*q x) ∧
      ∀ x ∈ T i, (∀ j, p ∣ (a i *ᵥ x) j) ∧
        ∀ y ∈ S, (fun j => (a i *ᵥ x) j % L) = (fun j => (p • y) j % L) → y ∈ T (i+1)) →
    (T k = ∅ ∨
      let A := ((List.range k).reverse.map a).prod
      let N := p^k
      ∃ (t : ℤ) (w : Fin 3 → ℤ), 1<N ∧ IsCoprime t N ∧ 0<q w ∧ f*q w ≤ 1000000 ∧
        ∀ x : Fin 3 → ℤ, ∀ i j, let h (z : Fin 3 → ℤ) := z i*w j - z j*w i
        h (A *ᵥ A *ᵥ x) + N^2*h x = t*h (A *ᵥ x)) → f*n ≤ 1000000 := by
  intro q step terminal
  obtain ⟨u,hu⟩ := hne
  obtain ⟨x,hx,he⟩ := hsr u (hstart hu)
  have hx' : (fun j => x j % L) ∈ T 0 := he.symm ▸ hu
  have run := lift_path hp hd q (scale_diag p b c) S hS k a T step
  rcases terminal with empty | orbit
  · obtain ⟨_,_,h,_⟩ := run x hx hx'
    rw [empty] at h
    exact h.elim
  dsimp only at orbit
  obtain ⟨t,w,hN,ht,hw,hfw,rel⟩ := orbit
  let P (v : Fin 3 → ℤ) := q v = n ∧ (fun j => v j % L) ∈ T 0
  obtain ⟨v,hv,hav⟩ := run_orbit (A := ((List.range k).reverse.map a).prod)
    (N := p^k) P ⟨x,hx,hx'⟩ (by
      intro y hy
      obtain ⟨z,hz,hm,h⟩ := run y hy.1 hy.2
      exact ⟨z,⟨hz,hret hm⟩,h⟩)
  have le := orbit_bound hN ht n hs b c hb hc v w hav (fun i => (hv i).1) hw rel
  exact (mul_le_mul_of_nonneg_left le hf.le).trans hfw

open OMA.S_oeis_a056828

lemma three_atoms {m : ℕ} (a b c : ℤ) (i j k : ℕ)
    (h : a^2*(i:ℤ)^3 + b^2*(j:ℤ)^3 + c^2*(k:ℤ)^3 = m) :
    ∃ x y z : ℕ, (x = 0 ∨ IsPowerful x) ∧ (y = 0 ∨ IsPowerful y) ∧
        (z = 0 ∨ IsPowerful z) ∧ x + y + z = m := by
  refine ⟨_,_,_,powerful_atom a.natAbs i,powerful_atom b.natAbs j,powerful_atom c.natAbs k,?_⟩
  zify
  simpa only [Int.natCast_natAbs,sq_abs] using h

lemma from_good {m : ℕ} (x : Fin 3 → ℤ) {b c f : ℤ}
    (form : ((b=1 ∧ c=1 ∧ f=5) ∨ (b=1 ∧ c=5 ∧ f=1) ∨
      (b=1 ∧ c=2 ∧ f=3) ∨ (b=2 ∧ c=3 ∧ f=1)))
    (hn : f * (x 0^2+b*x 1^2+c*x 2^2) = m)
    (good : ((c=1 ∧ 5 ∣ x 0) ∨ (c=2 ∧ 3 ∣ x 0 ∧ 2 ∣ x 1 ∧ 2 ∣ x 2) ∨
      (c=5 ∧ 5 ∣ x 2) ∨ (c=3 ∧ 2 ∣ x 1 ∧ 3 ∣ x 2))) :
    ∃ x y z : ℕ, (x = 0 ∨ IsPowerful x) ∧ (y = 0 ∨ IsPowerful y) ∧
        (z = 0 ∨ IsPowerful z) ∧ x + y + z = m := by
  rcases good with ⟨hc,hx⟩ | ⟨hc,hx,hy,hz⟩ | ⟨hc,hz⟩ | ⟨hc,hy,hz⟩
  · obtain ⟨rfl,rfl⟩ : b=1 ∧ f=5 := by omega
    subst c
    obtain ⟨t,ht⟩ := hx
    rw [ht] at hn
    exact three_atoms (x 1-2*x 2) (2*x 1+x 2) t 1 1 5 (by linear_combination hn)
  · obtain ⟨rfl,rfl⟩ : b=1 ∧ f=3 := by omega
    subst c
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    obtain ⟨w,hw⟩ := hz
    rw [hu,hv,hw] at hn
    exact three_atoms (2*v-4*w) (v+w) u 1 2 3 (by linear_combination hn)
  · obtain ⟨rfl,rfl⟩ : b=1 ∧ f=1 := by omega
    subst c
    obtain ⟨t,ht⟩ := hz
    rw [ht] at hn
    exact three_atoms (x 0) (x 1) t 1 1 5 (by linear_combination hn)
  · obtain ⟨rfl,rfl⟩ : b=2 ∧ f=1 := by omega
    subst c
    obtain ⟨v,hv⟩ := hy
    obtain ⟨w,hw⟩ := hz
    rw [hv,hw] at hn
    exact three_atoms (x 0) v w 1 2 3 (by linear_combination hn)

lemma mod_dvd_lift {t x L : ℤ} (ht : t ∣ L) (hx : t ∣ x % L) : t ∣ x := by
  rw [← Int.emod_add_mul_ediv x L]
  exact dvd_add hx (dvd_mul_of_dvd_left ht _)

lemma from_good_mod {m : ℕ} (x : Fin 3 → ℤ) {b c f : ℤ}
    (form : ((b=1 ∧ c=1 ∧ f=5) ∨ (b=1 ∧ c=5 ∧ f=1) ∨
      (b=1 ∧ c=2 ∧ f=3) ∨ (b=2 ∧ c=3 ∧ f=1)))
    (hn : f * (x 0^2+b*x 1^2+c*x 2^2) = m)
    (good : let x := fun j => x j % 14875492302093720
            ((c=1 ∧ 5 ∣ x 0) ∨ (c=2 ∧ 3 ∣ x 0 ∧ 2 ∣ x 1 ∧ 2 ∣ x 2) ∨
              (c=5 ∧ 5 ∣ x 2) ∨ (c=3 ∧ 2 ∣ x 1 ∧ 3 ∣ x 2))) :
    ∃ x y z : ℕ, (x = 0 ∨ IsPowerful x) ∧ (y = 0 ∨ IsPowerful y) ∧
        (z = 0 ∨ IsPowerful z) ∧ x + y + z = m := by
  apply from_good x form hn
  have h2 : (2:ℤ) ∣ 14875492302093720 := by decide
  have h3 : (3:ℤ) ∣ 14875492302093720 := by decide
  have h5 : (5:ℤ) ∣ 14875492302093720 := by decide
  dsimp only at good
  rcases good with ⟨h,hx⟩ | ⟨h,hx,hy,hz⟩ | ⟨h,hz⟩ | ⟨h,hy,hz⟩
  · exact .inl ⟨h, mod_dvd_lift h5 hx⟩
  · exact .inr (.inl ⟨h, mod_dvd_lift h3 hx, mod_dvd_lift h2 hy, mod_dvd_lift h2 hz⟩)
  · exact .inr (.inr (.inl ⟨h, mod_dvd_lift h5 hz⟩))
  · exact .inr (.inr (.inr ⟨h, mod_dvd_lift h2 hy, mod_dvd_lift h3 hz⟩))

open OMA.S_oeis_a056828 Matrix

lemma short_squarefree {n b c L : ℤ} (hs : Squarefree n) (x : Fin 3 → ℤ)
    (hn : x 0^2+b*x 1^2+c*x 2^2=n) :
    ∀ d : ℤ, 1 < d → d ∣ L → ¬(∀ j, d ∣ x j % L) := by
  intro d hd hd' h
  have div (j : Fin 3) : d*d ∣ x j^2 := by
    rw [← sq]
    exact pow_dvd_pow_of_dvd (mod_dvd_lift hd' (h j)) _
  have hv : d*d ∣ n := hn ▸ dvd_add (dvd_add (div 0)
    (dvd_mul_of_dvd_right (div 1) _)) (dvd_mul_of_dvd_right (div 2) _)
  rcases Int.isUnit_iff.mp (hs d hv) with h | h <;> omega

lemma form_mod (b c L : ℤ) (x : Fin 3 → ℤ) :
    ((x 0%L)^2+b*(x 1%L)^2+c*(x 2%L)^2)%L = (x 0^2+b*x 1^2+c*x 2^2)%L := by
  simp only [sq,Int.add_emod, Int.mul_emod, Int.emod_emod]

lemma reduce_powerful {m : ℕ} {B b c f n : ℤ} (hl : 1000000 < m)
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (form : ((b=1 ∧ c=1 ∧ f=5) ∨ (b=1 ∧ c=5 ∧ f=1) ∨
      (b=1 ∧ c=2 ∧ f=3) ∨ (b=2 ∧ c=3 ∧ f=1)))
    (hs : Squarefree n) (hfn : f*n = m) (hred : n%14875492302093720 = B/f%14875492302093720)
    (start : ∃ x : Fin 3 → ℤ, x 0^2+b*x 1^2+c*x 2^2=n) :
    let L : ℤ := 14875492302093720
    let V := Fin 3 → ℤ
    let M := Matrix (Fin 3) (Fin 3) ℤ
    let r (x : V) : V := fun j => x j % L
    let q (x : V) := x 0 ^ 2 + b*x 1 ^ 2 + c*x 2 ^ 2
    (∀ S : Set V, S.Nonempty → (∀ x ∈ S, r x=x ∧ q x % L=B/f%L ∧
      (∀ d : ℤ, 1 < d → d ∣ L → ¬ (∀ j, d ∣ x j)) ∧
      ¬((c=1 ∧ 5 ∣ x 0) ∨ (c=2 ∧ 3 ∣ x 0 ∧ 2 ∣ x 1 ∧ 2 ∣ x 2) ∨
        (c=5 ∧ 5 ∣ x 2) ∨ (c=3 ∧ 2 ∣ x 1 ∧ 3 ∣ x 2))) →
    ∃ (p : ℤ) (k : ℕ) (a : ℕ → M) (T : ℕ → Set V), 0<p ∧ p ∣ L ∧ p≤61 ∧ k≤96 ∧
      (T 0).Nonempty ∧ T 0 ⊆ S ∧ T k ⊆ T 0 ∧
      (∀ i < k, (∀ x : V, q (a i *ᵥ x)=p^2*q x) ∧
        ∀ x ∈ T i, (∀ j, p ∣ (a i *ᵥ x) j) ∧
        ∀ y ∈ S, r (a i *ᵥ x) = r (p • y) → y ∈ T (i+1)) ∧
      (T k = ∅ ∨
        let A := ((List.range k).reverse.map a).prod
        let N := p^k
        ∃ (t : ℤ) (w : V), 1<N ∧ IsCoprime t N ∧ 0<q w ∧ f*q w ≤ 1000000 ∧
          ∀ x : V, ∀ i j, let h (z : V) := z i*w j - z j*w i
          h (A *ᵥ A *ᵥ x) + N^2*h x = t*h (A *ᵥ x))) →
    ∃ x y z : ℕ, (x = 0 ∨ IsPowerful x) ∧ (y = 0 ∨ IsPowerful y) ∧
        (z = 0 ∨ IsPowerful z) ∧ x + y + z = m := by
  intro L V M r q hgraph
  by_contra no
  let S := {u : V | ∃ x : V, q x = n ∧ r x = u}
  have hS (y : V) (hy : q y = n) : r y ∈ S := ⟨y,hy,rfl⟩
  obtain ⟨x,hx⟩ := start
  specialize hgraph S ⟨_,hS x hx⟩ (by
    rintro _ ⟨y,hy,rfl⟩
    refine ⟨funext (fun j => Int.emod_emod _ _), ?_, short_squarefree hs y hy, ?_⟩
    · exact (form_mod b c L y).trans ((congrArg (fun z => z%L) hy).trans hred)
    · intro good
      exact no (from_good_mod y form ((congrArg (fun z => f*z) hy).trans hfn) good))
  obtain ⟨p,k,a,T,hp,hd,_,_,hne,hstart,hret,hstep,he⟩ := hgraph
  have hu := path_bound hp hd hb hc hf hs S hS (fun _ h => h)
    k a T hne hstart hret hstep he
  omega

open MollinWalshThreeSquares

lemma seed_one (n : ℕ) (hs : Squarefree n) (hm : n%8=3) :
    ∃ x : Fin 3 → ℤ, x 0^2 + 1*x 1^2 + 1*x 2^2 = n := by
  obtain ⟨a,b,c,h⟩ := three_squares_squarefree n hs (by omega)
  refine ⟨![(a:ℤ),b,c],?_⟩
  change (a:ℤ)^2+1*(b:ℤ)^2+1*(c:ℤ)^2 = _
  simp only [one_mul]
  exact_mod_cast h

lemma third_even (a b c n : ℤ) (h : a^2+b^2+c^2=2*n) (hc : c%2=0) :
    ∃ x : Fin 3 → ℤ, x 0^2 + 1*x 1^2 + 2*x 2^2 = n := by
  have hmod (x : ℤ) : x^2%2=x%2 := by
    rw [sq, Int.mul_emod]
    rcases (show x%2=0 ∨ x%2=1 by omega) with e|e <;> rw [e] <;> decide
  have ha := hmod a
  have hb := hmod b
  have hd := hmod c
  obtain ⟨u,hu⟩ : ∃ u : ℤ, a+b=2*u := ⟨(a+b)/2,by omega⟩
  obtain ⟨v,hv⟩ : ∃ v : ℤ, a-b=2*v := ⟨(a-b)/2,by omega⟩
  obtain ⟨w,hw⟩ := Int.dvd_of_emod_eq_zero hc
  have ea : a = u+v := by omega
  have eb : b = u-v := by omega
  rw [ea,eb,hw] at h
  refine ⟨![u,v,w],?_⟩
  change u^2+1*v^2+2*w^2 = _
  have h' : 2*(u^2+1*v^2+2*w^2)=2*n := by linear_combination h
  omega

lemma seed_two (n : ℕ) (hs : Squarefree n) (hm : n%8=5) :
    ∃ x : Fin 3 → ℤ, x 0^2 + 1*x 1^2 + 2*x 2^2 = n := by
  have h2 : Squarefree (2*n) :=
    Nat.squarefree_mul_iff.mpr ⟨Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega)),
      Nat.prime_two.squarefree,hs⟩
  obtain ⟨a,b,c,h⟩ := three_squares_squarefree (2*n) h2 (by omega)
  zify at h
  have parity (x : ℤ) : x^2%2=x%2 := by
    rw [sq, Int.mul_emod]
    rcases (show x%2=0 ∨ x%2=1 by omega) with e|e <;> rw [e] <;> decide
  have ha := parity a
  have hb := parity b
  have hc := parity c
  rcases (show (a:ℤ)%2=0 ∨ (b:ℤ)%2=0 ∨ (c:ℤ)%2=0 by omega) with e|e|e
  · exact third_even b c a n (by linear_combination h) e
  · exact third_even a c b n (by linear_combination h) e
  · exact third_even a b c n h e

/-! Prescribe one residue to give a leading binary minor and
a second one to distinguish the two possible integral classes. -/

lemma coprime_preserved {a b n : ℕ} (hc : a.Coprime n) (he : b ≡ a [MOD n]) :
    b.Coprime n := by
  change b%n = a%n at he
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, he, ← Nat.gcd_rec, Nat.gcd_comm]
  exact hc

lemma prime_pair {n k a h : ℕ} (hn : n ≠ 0) (hk : k ≠ 0) (hc : n.Coprime k)
    (ha : a.Coprime n) (hh : h.Coprime k) :
    ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD n] ∧ p ≡ h [MOD k] := by
  obtain ⟨b,hba,hbh⟩ := Nat.chineseRemainder hc a h
  have hb : b.Coprime (n*k) :=
    Nat.coprime_mul_iff_right.mpr ⟨coprime_preserved ha hba,coprime_preserved hh hbh⟩
  obtain ⟨p,-,hp,he⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (mul_ne_zero hn hk) hb
  exact ⟨p,hp,(he.of_dvd (dvd_mul_right _ _)).trans hba,
      (he.of_dvd (dvd_mul_left _ _)).trans hbh⟩

lemma coprime_euclid {n t k : ℕ} (h : k*t+1=n) : t.Coprime n := by
  rw [← h, Nat.coprime_mul_right_add_right]
  exact Nat.coprime_one_right _

lemma odd_prime_mod {n a p t : ℕ} (ht : t*a+1=n) (he : p ≡ a [MOD n]) :
    (n:ℤ) ∣ t*(p:ℤ) + 1 := by
  have hm : t*p+1 ≡ 0 [MOD n] := by
    have h := (he.mul_left t).add_right 1
    rw [ht] at h
    exact h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
  exact_mod_cast Nat.modEq_zero_iff_dvd.mp hm

lemma prime_five (n : ℕ) (hn : n%8=7) (h5 : ¬ 5∣n) :
    ∃ p : ℕ, p.Prime ∧ p%20=17 ∧ (n:ℤ) ∣ 2*(p:ℤ)+1 := by
  have hc : n.Coprime 20 := by
    rw [show 20=2*2*5 by decide,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
    have h := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (show n%2=1 by omega))
    exact ⟨⟨h,h⟩, ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h5).symm⟩
  have ht : 2*(n/2)+1 = n := by omega
  obtain ⟨p,hp,ha,hb⟩ := prime_pair (by omega) (by decide) hc (coprime_euclid ht)
    (show Nat.Coprime 17 20 by decide)
  exact ⟨p,hp,hb,odd_prime_mod ht ha⟩

lemma prime_six (n : ℕ) (hn : n%8=7) (h3 : ¬ 3∣n) :
    ∃ p : ℕ, p.Prime ∧ p%24=11 ∧ (n:ℤ) ∣ (p:ℤ)+1 := by
  have hc : n.Coprime 24 := by
    rw [show 24=2*2*2*3 by decide,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right,
      Nat.coprime_mul_iff_right]
    have h := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (show n%2=1 by omega))
    exact ⟨⟨⟨h,h⟩,h⟩, (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm⟩
  have ht : 1*(n-1)+1 = n := by omega
  obtain ⟨p,hp,ha,hb⟩ := prime_pair (by omega) (by decide) hc (coprime_euclid ht)
    (show Nat.Coprime 11 24 by decide)
  exact ⟨p,hp,hb,by simpa using odd_prime_mod ht ha⟩

open MollinWalshThreeSquares

lemma symbol_five {n p : ℕ} (hn : n%8=7) (hp : p%20=17)
    (hd : (n:ℤ) ∣ 2*(p:ℤ)+1) : jacobiSym (-(5*(n:ℤ))) p = 1 := by
  have ho : Odd n := Nat.odd_iff.mpr (by omega)
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hp4 : p%4=1 := by omega
  have h2 : jacobiSym 2 n = 1 := by
    rw [jacobiSym.at_two ho, ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hn, show n%2 ≠ 0 by omega]
  have hpn := jacobi_eq_neg_one _ n hd
  rw [jacobiSym.mul_left, h2, one_mul, jacobiSym.at_neg_one ho,
    ZMod.χ₄_nat_three_mod_four (show n%4=3 by omega)] at hpn
  have h5 : jacobiSym 5 p = -1 := by
    change jacobiSym ((5:ℕ):ℤ) p = -1
    rw [jacobiSym.quadratic_reciprocity_one_mod_four (by decide : 5%4 = 1) hpo]
    have hh : jacobiSym (p:ℤ) 5 = jacobiSym 2 5 :=
      jacobiSym.mod_left' (by norm_num; omega)
    rw [hh]
    norm_num
  rw [← neg_one_mul (5*(n:ℤ)), jacobiSym.mul_left, jacobiSym.at_neg_one hpo,
    ZMod.χ₄_nat_one_mod_four hp4,jacobiSym.mul_left,h5,
    jacobiSym.quadratic_reciprocity_one_mod_four' ho hp4,hpn]
  norm_num

lemma symbol_six {n p : ℕ} (hn : n%8=7) (hp : p%24=11)
    (hd : (n:ℤ) ∣ (p:ℤ)+1) : jacobiSym (-(6*(n:ℤ))) p = 1 := by
  have ho : Odd n := Nat.odd_iff.mpr (by omega)
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hp4 : p%4=3 := by omega
  have hn4 : n%4=3 := by omega
  have h2 : jacobiSym 2 p = -1 := by
    rw [jacobiSym.at_two hpo, ZMod.χ₈_nat_eq_if_mod_eight]
    simp [show p%8=3 by omega, show p%2=1 by omega]
  have hpn := jacobi_eq_neg_one _ n hd
  rw [jacobiSym.at_neg_one ho, ZMod.χ₄_nat_three_mod_four hn4] at hpn
  have h3 : jacobiSym 3 p = 1 := by
    change jacobiSym ((3:ℕ):ℤ) p = 1
    rw [jacobiSym.quadratic_reciprocity_three_mod_four (by decide : 3%4 = 3) hp4]
    have hh : jacobiSym (p:ℤ) 3 = jacobiSym 2 3 :=
      jacobiSym.mod_left' (by norm_num; omega)
    rw [hh]
    norm_num
  rw [← neg_one_mul (6*(n:ℤ)), jacobiSym.mul_left, jacobiSym.at_neg_one hpo,
    ZMod.χ₄_nat_three_mod_four hp4,jacobiSym.mul_left,show (6:ℤ) = 2*3 by decide,
    jacobiSym.mul_left,h2,h3, jacobiSym.quadratic_reciprocity_three_mod_four hn4 hp4,hpn]
  norm_num

open MollinWalshThreeSquares

lemma root_twice {p a : ℤ} (hp : p%2=1) (ha : a%2=1)
    (hb : ∃ b : ℤ, p ∣ b^2+a) : ∃ b : ℤ, 2*p ∣ b^2+a := by
  obtain ⟨b,u,hu⟩ := hb
  obtain ⟨r,hr,hd⟩ : ∃ r : ℤ, r%2=1 ∧ p ∣ r^2+a := by
    by_cases h : b%2=1
    · exact ⟨b,h,u,hu⟩
    exact ⟨b+p,by omega,u+2*b+p,by linear_combination hu⟩
  have hc : IsCoprime 2 p := ⟨(1-p)/2,1,by omega⟩
  have hs : r^2%2=1 := by rw [sq,Int.mul_emod,hr]; decide
  exact ⟨r,hc.mul_dvd (by omega) hd⟩

lemma seed_five_aux (n : ℕ) (hn : n%8=7) (h5 : ¬5∣n) :
    ∃ q b h t : ℤ, 0 < q ∧ q%5=4 ∧ q+1=n*t ∧ b^2+5*n=q*h := by
  obtain ⟨p,hp,hm,ht⟩ := prime_five n hn h5
  have : Fact p.Prime := ⟨hp⟩
  have r := exists_sq_add_dvd p _ (ZMod.isSquare_of_jacobiSym_eq_one (symbol_five hn hm ht))
  obtain ⟨b,h,he⟩ := root_twice (by omega) (by omega) r
  obtain ⟨t,hq⟩ := ht
  exact ⟨2*p,b,h,t,by have := hp.pos; omega,by omega,hq,he⟩

lemma seed_six_aux (n : ℕ) (hn : n%8=7) (h3 : ¬3∣n) :
    ∃ q b h t : ℤ, 0 < q ∧ q%3=2 ∧ q+1=n*t ∧ b^2+6*n=q*h := by
  obtain ⟨p,hp,hm,ht⟩ := prime_six n hn h3
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨b,h,he⟩ := exists_sq_add_dvd p _
    (ZMod.isSquare_of_jacobiSym_eq_one (symbol_six hn hm ht))
  obtain ⟨t,hq⟩ := ht
  exact ⟨p,b,h,t,by have := hp.pos; omega,by omega,hq,he⟩

lemma gram_seed {n q d b h t : ℤ} (ht : q+1=n*t) (hb : b^2+d*n=q*h) :
    ∃ e f : ℤ, n*t*e - n*f^2 - e = d := by
  refine ⟨h*n*t^2 - d*(q+2),b*t,?_⟩
  linear_combination -(h*n*t^2 - d*(q+2) + d*(n*t+q+1)) * ht - n*t^2*hb

/-! Reduction by the product of the first two leading principal minors.
The invariant P will record simultaneous representations by the form and its
adjugate. Only two changes of basis are needed. -/

lemma ternary_descent (D : ℤ) (hD : 0 < D)
    (P : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Prop)
    (step₁ : ∀ a b c d e f t : ℤ, P a b c d e f →
      P (b+2*t*d+t^2*a) a c (d+t*a) (f+t*e) e)
    (step₂ : ∀ a b c d e f t : ℤ, P a b c d e f →
      P a (c+2*t*f+t^2*b) b (e+t*d) d (f+t*b))
    (s : ℕ) (a b c d e f : ℤ)
    (ha : 0 < a) (hl : 0 < a*b-d^2)
    (hd : a*b*c+2*d*e*f-a*f^2-b*e^2-c*d^2 = D)
    (hs : a*(a*b-d^2) = s) (hp : P a b c d e f) :
    ∃ a b c d e f : ℤ, 0 < a ∧ 0 < a*b-d^2 ∧
      a*b*c+2*d*e*f-a*f^2-b*e^2-c*d^2 = D ∧ P a b c d e f ∧
      3*a^2 ≤ 4*(a*b-d^2) ∧ 3*(a*b-d^2)^2 ≤ 4*D*a := by
  induction s using Nat.strong_induction_on generalizing a b c d e f with
  | h s ih =>
    by_cases h1 : 3*a^2 ≤ 4*(a*b-d^2)
    · have eq : (a*b-d^2)*(a*c-e^2) - (a*f-d*e)^2 = D*a := by
        linear_combination a * hd
      by_cases h2 : 3*(a*b-d^2)^2 ≤ 4*D*a
      · exact ⟨a,b,c,d,e,f,ha,hl,hd,hp,h1,h2⟩
      obtain ⟨t, ht0, ht⟩ :=
        pair_change (a*b-d^2) (a*c-e^2) (a*f-d*e) hl
          (by rw [eq]; positivity) (by rw [eq]; nlinarith only [h2])
      let u := c+2*t*f+t^2*b
      let v := e+t*d
      have new : a*u-v^2 = (a*c-e^2)+2*t*(a*f-d*e)+t^2*(a*b-d^2) := by
        dsimp [u,v]; ring
      have hsmall : a*(a*u-v^2) < (s:ℤ) := by
        rw [← hs, new]; exact mul_lt_mul_of_pos_left ht ha
      have hpos : 0 < a*u-v^2 := new.symm ▸ ht0
      have hnew : a*u*b + 2*v*d*(f+t*b) - a*(f+t*b)^2 - u*d^2 - b*v^2 = D := by
        dsimp [u,v]; linear_combination hd
      exact ih (a*(a*u-v^2)).toNat (by have := mul_pos ha hpos; omega)
        a u b v d (f+t*b) ha hpos hnew (by rw [Int.toNat_of_nonneg (by positivity)])
        (step₂ _ _ _ _ _ _ t hp)
    · obtain ⟨t, ht0, ht⟩ := pair_change a b d ha hl (by omega)
      let u := b+2*t*d+t^2*a
      let v := d+t*a
      have new : u*a-v^2 = a*b-d^2 := by dsimp [u,v]; ring
      have hsmall : u*(u*a-v^2) < (s:ℤ) := by
        rw [← hs, new]; exact mul_lt_mul_of_pos_right ht hl
      have hpos : 0 < u*a-v^2 := new.symm ▸ hl
      have hnew : u*a*c + 2*v*(f+t*e)*e - u*e^2 - a*(f+t*e)^2 - c*v^2 = D := by
        dsimp [u,v]; linear_combination hd
      exact ih (u*(u*a-v^2)).toNat (by have h₀ : 0 < u*(u*a-v^2) := mul_pos ht0 hpos; omega)
        u a c v (f+t*e) e ht0 hpos hnew (by rw [Int.toNat_of_nonneg (mul_pos ht0 hpos).le])
        (step₁ _ _ _ _ _ _ t hp)

/-- The original norm n and the original leading minor q are tracked
as values of two quadratic forms under dual changes of coordinates. -/
lemma reduced_seed {n q D b h t : ℤ} (hn : 0 < n) (hq : 0 < q) (hD : 0 < D)
    (ht : q+1=n*t) (hb : b^2+D*n=q*h) :
    ∃ a b c d e f : ℤ, 0 < a ∧ 0 < a*b-d^2 ∧
      a*b*c+2*d*e*f-a*f^2-b*e^2-c*d^2 = D ∧
      3*a^2 ≤ 4*(a*b-d^2) ∧ 3*(a*b-d^2)^2 ≤ 4*D*a ∧
      ∃ x y z u v w : ℤ,
      a*x^2+b*y^2+c*z^2+2*d*x*y+2*e*x*z+2*f*y*z = n ∧
      (b*c-f^2)*u^2+(a*c-e^2)*v^2+(a*b-d^2)*w^2+
      2*(e*f-c*d)*u*v+2*(d*f-b*e)*u*w+2*(d*e-a*f)*v*w = q := by
  let P := fun a b c d e f : ℤ =>
      ∃ x y z u v w : ℤ,
        a*x^2+b*y^2+c*z^2+2*d*x*y+2*e*x*z+2*f*y*z = n ∧
        (b*c-f^2)*u^2+(a*c-e^2)*v^2+(a*b-d^2)*w^2+
        2*(e*f-c*d)*u*v+2*(d*f-b*e)*u*w+2*(d*e-a*f)*v*w = q
  have m₁ : ∀ a b c d e f t : ℤ, P a b c d e f →
      P (b+2*t*d+t^2*a) a c (d+t*a) (f+t*e) e := by
    rintro a b c d e f t ⟨x,y,z,u,v,w,hx,hu⟩
    exact ⟨y,x-t*y,z,v+t*u,u,w, by linear_combination hx, by linear_combination hu⟩
  have m₂ : ∀ a b c d e f t : ℤ, P a b c d e f →
      P a (c+2*t*f+t^2*b) b (e+t*d) d (f+t*b) := by
    rintro a b c d e f t ⟨x,y,z,u,v,w,hx,hu⟩
    exact ⟨x,z,y-t*z,u,w+t*v,v, by linear_combination hx, by linear_combination hu⟩
  obtain ⟨c,f,hg⟩ := gram_seed ht hb
  have hl : 0 < n*t-1^2 := by omega
  have hm : n*t*c+2*1*0*f-n*f^2-t*0^2-c*1^2 = D := by linear_combination hg
  have hh : P n t c 1 0 f :=
    ⟨1,0,0,0,0,1,by ring,by linear_combination -ht⟩
  obtain ⟨a,r,s,d,e,g,ha,hr,hd,hp,h₁,h₂⟩ :=
    ternary_descent D hD P m₁ m₂ (n*(n*t-1^2)).toNat n t c 1 0 f hn hl hm
      (by rw [Int.toNat_of_nonneg (mul_pos hn hl).le]) hh
  exact ⟨a,r,s,d,e,g,ha,hr,hd,h₁,h₂,hp⟩

lemma no_sq_three (x : ℤ) : x^2 % 3 ≠ 2 := by
  rw [sq,Int.mul_emod]
  have h : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  rcases h with h|h|h <;> rw [h] <;> decide

lemma no_sq_five (x : ℤ) : x^2 % 5 ≠ 3 := by
  rw [sq,Int.mul_emod]
  have h : x%5=0 ∨ x%5=1 ∨ x%5=2 ∨ x%5=3 ∨ x%5=4 := by omega
  rcases h with h|h|h|h|h <;> rw [h] <;> decide

lemma sq_four (x : ℤ) : x^2%4=0 ∨ x^2%4=1 := by
  rw [sq,Int.mul_emod]
  have h : x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 := by omega
  rcases h with h|h|h|h <;> rw [h] <;> decide

lemma even_gram {n b c d e f x y z : ℤ} (hb : 2∣b) (hc : 2∣c)
    (he : 2*x^2+b*y^2+c*z^2+2*d*x*y+2*e*x*z+2*f*y*z = n) :
    2 ∣ n := by
  obtain ⟨s,rfl⟩ := hb
  obtain ⟨t,rfl⟩ := hc
  exact ⟨x^2+s*y^2+t*z^2+d*x*y+e*x*z+f*y*z, by linear_combination -he⟩

lemma gram_two {b c d e f D : ℤ} (hD : D=5 ∨ D=6)
    (hl : 2*b-d^2=3 ∨ 2*b-d^2=4)
    (hd : 2*b*c+2*d*e*f-2*f^2-b*e^2-c*d^2 = D) : 2 ∣ b ∧ 2 ∣ c := by
  have hb : 2 ∣ b := by have := sq_four d; omega
  have eq : (2*b-d^2)*(2*c-e^2) - (2*f-d*e)^2 = 2*D := by
    linear_combination 2*hd
  refine ⟨hb,?_⟩
  rcases hl with h|h
  · rw [h] at eq
    have h6 : D=6 := by have := no_sq_three (2*f-d*e); omega
    obtain ⟨u,hu⟩ := hb
    have h3 : 3*c = 6 - 2*(d*e*f-f^2-u*e^2) := by
      linear_combination hd - c*h + e^2*hu + h6
    omega
  · rw [h] at eq
    have h6 : D=6 := by have := sq_four (2*f-d*e); omega
    obtain ⟨s,hs⟩ : ∃ s : ℤ, 2*f-d*e=2*s := by
      have : (2*f-d*e)^2%2=(2*f-d*e)%2 := by
        generalize 2*f-d*e = x
        rw [sq,Int.mul_emod]
        rcases (show x%2=0 ∨ x%2=1 by omega) with hh|hh <;> rw [hh] <;> decide
      exact ⟨(2*f-d*e)/2,by omega⟩
    rw [hs,h6] at eq
    have ht : 4*(2*c-e^2-s^2)=12 := by linear_combination eq
    have he := sq_four e
    have hh := sq_four s
    omega

lemma gram_first {n a b c d e f D x y z : ℤ} (hn : n%8=7) (hD : D=5 ∨ D=6)
    (ha : 0 < a) (hl : 0 < a*b-d^2)
    (hd : a*b*c+2*d*e*f-a*f^2-b*e^2-c*d^2 = D)
    (h1 : 3*a^2 ≤ 4*(a*b-d^2)) (h2 : 3*(a*b-d^2)^2 ≤ 4*D*a)
    (hx : a*x^2+b*y^2+c*z^2+2*d*x*y+2*e*x*z+2*f*y*z=n) : a=1 := by
  have hsmall := bound_first ha h1 (by rcases hD with h|h <;> rw [h] at h2 <;> linarith)
  by_contra hne
  have h : a=2 := by omega
  subst a
  have hl' : 2*b-d^2=3 ∨ 2*b-d^2=4 := by
    have hh : 3*(2*b-d^2)^2 ≤ 48 := by rcases hD with h|h <;> rw [h] at h2 <;> linarith
    have hu : 2*b-d^2 < 5 := by nlinarith
    omega
  obtain ⟨hb,hc⟩ := gram_two hD hl' hd
  exact (show ¬2∣n by omega) (even_gram hb hc hx)

/-- A represented cofactor fixes the leading coefficient of the
binary complement. The two wrong possibilities would give nonsquares. -/
lemma cofactor_choice {D q i j L U W : ℤ} (h : (D=5 ∧ q%5=4 ∧ i=1 ∧ j=5) ∨ (D=6 ∧ q%3=2 ∧ i=2 ∧ j=3))
    (hl : 0 < L) (hh : 3*L^2 ≤ 4*D) (hw : L*q = D*U+W^2) :
    L=i ∧ D=i*j := by
  have hu : L ≤ 2 := by
    have hD : D ≤ 6 := by omega
    nlinarith
  rcases h with ⟨rfl,hq,rfl,rfl⟩ | ⟨rfl,hq,rfl,rfl⟩
  · have := no_sq_five W
    rcases (show L=1 ∨ L=2 by omega) with h|h <;> rw [h] at hw <;> omega
  · have := no_sq_three W
    rcases (show L=1 ∨ L=2 by omega) with h|h <;> rw [h] at hw <;> omega

lemma finish_gram {b c d e f D q i j n x y z u v w : ℤ}
    (h : (D=5 ∧ q%5=4 ∧ i=1 ∧ j=5) ∨ (D=6 ∧ q%3=2 ∧ i=2 ∧ j=3))
    (hl : 0 < 1*b-d^2)
    (hd : 1*b*c+2*d*e*f-1*f^2-b*e^2-c*d^2 = D)
    (h2 : 3*(1*b-d^2)^2 ≤ 4*D*1)
    (hx : 1*x^2+b*y^2+c*z^2+2*d*x*y+2*e*x*z+2*f*y*z=n)
    (hu : (b*c-f^2)*u^2+(1*c-e^2)*v^2+(1*b-d^2)*w^2+
      2*(e*f-c*d)*u*v+2*(d*f-b*e)*u*w+2*(d*e-1*f)*v*w = q) :
    ∃ r : Fin 3 → ℤ, r 0^2+i*r 1^2+j*r 2^2=n := by
  let L := 1*b-d^2
  let s := f-d*e
  let U := L*u^2+(v-d*u)^2
  let W := L*(w-e*u)-s*(v-d*u)
  have hc : L*q = D*U+W^2 := by
    dsimp [L,U,W,s]
    linear_combination -(b-d^2)*hu + ((b-d^2)*u^2+(v-d*u)^2)*hd
  obtain ⟨he,hij⟩ := cofactor_choice h hl (by simpa [L] using h2) hc
  change L = i at he
  have det : L*(c-e^2)-s^2=D := by
    dsimp [L,s]; linear_combination hd
  rw [he,hij] at det
  obtain ⟨t,ht⟩ : ∃ t : ℤ, s=i*t := by
    rcases h with ⟨_,_,rfl,_⟩|⟨_,_,rfl,_⟩
    · exact ⟨s,by ring⟩
    · have hs : s^2%2=s%2 := by
        rw [sq, Int.mul_emod]
        rcases (show s%2=0 ∨ s%2=1 by omega) with hh|hh <;> rw [hh] <;> decide
      exact ⟨s/2,by omega⟩
  have hi : 0 < i := by rw [← he]; exact hl
  rw [ht] at det
  have hcc : c-e^2=i*t^2+j := by
    apply mul_left_cancel₀ hi.ne'
    linear_combination det
  refine ⟨![x+d*y+e*z,y+t*z,z],?_⟩
  change (x+d*y+e*z)^2+i*(y+t*z)^2+j*z^2=n
  dsimp [L] at he
  dsimp [s] at ht
  linear_combination hx - y^2*he - 2*y*z*ht - z^2*hcc

theorem seed_large {n D q b r t i j : ℤ} (hn : n%8=7) (h : (D=5 ∧ q%5=4 ∧ i=1 ∧ j=5) ∨ (D=6 ∧ q%3=2 ∧ i=2 ∧ j=3))
    (hn0 : 0<n) (hq : 0<q) (ht : q+1=n*t) (hb : b^2+D*n=q*r) :
    ∃ x : Fin 3 → ℤ, x 0^2+i*x 1^2+j*x 2^2=n := by
  obtain ⟨a,b,c,d,e,f,ha,hl,hd,h₁,h₂,x,y,z,u,v,w,hx,hu⟩ :=
    reduced_seed hn0 hq (show 0 < D by omega) ht hb
  have he := gram_first hn (by omega) ha hl hd h₁ h₂ hx
  subst a
  exact finish_gram h hl hd h₂ hx hu

lemma seed_five (n : ℕ) (hn : n%8=7) (h5 : ¬5∣n) :
    ∃ x : Fin 3 → ℤ, x 0^2 + 1*x 1^2 + 5*x 2^2=n := by
  obtain ⟨q,b,h,t,hq,hr,ht,hb⟩ := seed_five_aux n hn h5
  exact seed_large (by omega) (.inl ⟨rfl,hr,rfl,rfl⟩) (by omega) hq ht hb

lemma seed_six (n : ℕ) (hn : n%8=7) (h3 : ¬3∣n) :
    ∃ x : Fin 3 → ℤ, x 0^2 + 2*x 1^2 + 3*x 2^2=n := by
  obtain ⟨q,b,h,t,hq,hr,ht,hb⟩ := seed_six_aux n hn h3
  exact seed_large (by omega) (.inr ⟨rfl,hr,rfl,rfl⟩) (by omega) hq ht hb

lemma choose_seed {m : ℕ} (hs : Squarefree m) (hm : m%8=7)
    {B b c f : ℤ} (hB : B = (m:ℤ)%223132384531405800)
    (h : ((b=1 ∧ c=1 ∧ f=5 ∧ 5∣B) ∨ (b=1 ∧ c=5 ∧ f=1 ∧ ¬5∣B) ∨
      (b=1 ∧ c=2 ∧ f=3 ∧ 3∣B) ∨ (b=2 ∧ c=3 ∧ f=1 ∧ ¬3∣B))) :
    ∃ n : ℤ, Squarefree n ∧ f*n = m ∧ n%14875492302093720 = B/f%14875492302093720 ∧
      ∃ x : Fin 3 → ℤ, x 0^2+b*x 1^2+c*x 2^2=n := by
  rcases h with ⟨rfl,rfl,rfl,h5⟩ | ⟨rfl,rfl,rfl,h5⟩ | ⟨rfl,rfl,rfl,h3⟩ | ⟨rfl,rfl,rfl,h3⟩
  · obtain ⟨k,hk⟩ : 5∣m := by omega
    have hh : Squarefree k := by rw [hk] at hs; exact hs.of_mul_right
    exact ⟨k,Int.squarefree_natCast.mpr hh,by omega,by omega,seed_one k hh (by omega)⟩
  · exact ⟨m,Int.squarefree_natCast.mpr hs,by omega,by omega,seed_five m hm (by omega)⟩
  · obtain ⟨k,hk⟩ : 3∣m := by omega
    have hh : Squarefree k := by rw [hk] at hs; exact hs.of_mul_right
    exact ⟨k,Int.squarefree_natCast.mpr hh,by omega,by omega,seed_two k hh (by omega)⟩
  · exact ⟨m,Int.squarefree_natCast.mpr hs,by omega,by omega,seed_six m hm (by omega)⟩

lemma squarefree_class {m : ℕ} (hs : Squarefree m) (hm : m%8=7) :
    let B := (m:ℤ)%223132384531405800
    0 ≤ B ∧ B < 15*14875492302093720 ∧ B%8=7 ∧ ¬9 ∣ B ∧ ¬25 ∣ B := by
  have h3 : ¬ 3*3 ∣ m := fun h => (show ¬ IsUnit (3:ℕ) by simp) (hs 3 h)
  have h5 : ¬ 5*5 ∣ m := fun h => (show ¬ IsUnit (5:ℕ) by simp) (hs 5 h)
  dsimp only
  omega

/-- Bits in a translated union give a summand and a bit of the input. -/
lemma shift_witness (A : List (ℕ × ℕ)) (b m : ℕ)
    (hm : (A.foldr (fun t r => (b <<< (t.1^2*t.2^3)) ||| r) 0).testBit m = true) :
    ∃ a i k : ℕ, b.testBit k = true ∧ a^2*i^3+k=m := by
  induction A with
  | nil => simp at hm
  | cons t A ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at hm
    rcases hm with ⟨ht,h⟩|h
    · exact ⟨t.1,t.2,_,h,Nat.add_sub_of_le ht⟩
    · exact ih h

lemma square_witness (A : List ℕ) (m : ℕ)
    (hm : (A.foldr (fun t r => ((1:ℕ) <<< (t^2)) ||| r) 0).testBit m = true) :
    ∃ a : ℕ, a^2=m := by
  induction A with
  | nil => simp at hm
  | cons t A ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero] at hm
    exact hm.elim (fun h => ⟨t,by omega⟩) ih

lemma mask_power (n : ℕ) :
    255 * (((2:ℕ)^(8*n)-1)/255) + 1 = 2^(8*n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.mul_succ,pow_add,show (2:ℕ)^8=256 by decide]
    omega

lemma mask_bit (n i : ℕ) (hi : i < n) :
    (((2:ℕ)^(8*n)-1)/255).testBit (8*i) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have h := mask_power n
    have e : ((2:ℕ)^(8*n.succ)-1)/255 = 256*((2^(8*n)-1)/255)+1 := by
      rw [Nat.mul_succ, pow_add,show (2:ℕ)^8=256 by decide]
      omega
    rw [e]
    cases i with
    | zero =>
      rw [Nat.mul_zero,Nat.testBit_zero,decide_eq_true_eq]
      omega
    | succ i =>
      rw [Nat.mul_succ, Nat.testBit_add, show (2:ℕ)^8=256 by decide,
        show (256*((2^(8*n)-1)/255)+1)/256 = (2^(8*n)-1)/255 by omega]
      exact ih i (by omega)

lemma mask_hits (m : ℕ) (hu : m ≤ 1000000) (hm : m%8=7) :
    (((2^1000000 - 1)/255 : ℕ) <<< 7).testBit m = true := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by omega,by
    have h := mask_bit 125000 (m/8) (by omega)
    rw [show 8*125000=(1000000:ℕ) by decide] at h
    rw [show m-7=8*(m/8) by omega]
    exact h⟩

lemma mask_implication {m a b n : ℕ} (hlt : n ≤ m)
    (h : ((a ||| (2^n-1)) &&& b) = b) (hb : b.testBit m = true) :
    a.testBit m = true := by
  have he := congrArg (fun k : ℕ => k.testBit m) h
  rw [Nat.testBit_and, hb, Bool.and_true, Nat.testBit_or,
    Nat.testBit_two_pow_sub_one, decide_eq_false (by omega : ¬ m<n), Bool.or_false] at he
  exact he

lemma certify_sumset (X Y : List (ℕ × ℕ))
    (check :
      let F := fun (A : List (ℕ × ℕ)) (b : ℕ) =>
        A.foldr (fun t r => (b <<< (t.1^2*t.2^3)) ||| r) 0
      let G := ((List.range 1001).reverse.foldr (fun t r => ((1:ℕ) <<< (t^2)) ||| r) 0)
      let T := ((2^1000000 - 1)/255 : ℕ) <<< 7
      (((F Y (F X G)) ||| (2^512-1)) &&& T) = T) :
    ∀ m : ℕ, 511 < m → m ≤ 1000000 → m % 8 = 7 →
    ∃ a b c i j k : ℕ, a^2*i^3+b^2*j^3+c^2*k^3=m := by
  intro m hl hu hm
  have h := mask_implication (n:=512) (m:=m) hl check (mask_hits m hu hm)
  obtain ⟨a,i,r,hr,ha⟩ := shift_witness Y _ m h
  obtain ⟨b,j,s,hs,hb⟩ := shift_witness X _ r hr
  obtain ⟨c,hc⟩ := square_witness _ s hs
  exact ⟨a,b,c,i,j,1,by rw [one_pow,mul_one,hc,add_assoc,hb,ha]⟩

/-! A bit in position t represents the summand t. Start with the squares,
take translates by the 512 and 195 smallest powerful numbers including
zero, and test the bits in positions 7 modulo 8. All three operations
are checked by reduction of natural-number arithmetic in the kernel. -/

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem small_complete :
    ∀ m : ℕ, 511 < m → m ≤ 1000000 → m % 8 = 7 →
    ∃ a b c i j k : ℕ, a^2*i^3+b^2*j^3+c^2*k^3=m := by
  let X : List (ℕ × ℕ) := [
  (263,1), (1,41), (262,1), (5,14), (261,1), (92,2), (260,1), (50,3), (14,7), (259,1), (258,1),
  (91,2), (23,5), (257,1), (256,1), (7,11), (255,1), (49,3), (90,2), (254,1), (253,1), (8,10),
  (252,1), (89,2), (251,1), (250,1), (17,6), (48,3), (249,1), (88,2), (3,19), (248,1), (247,1),
  (87,2), (246,1), (22,5), (245,1), (47,3), (244,1), (1,39), (86,2), (243,1), (242,1), (241,1),
  (13,7), (85,2), (240,1), (46,3), (239,1), (238,1), (84,2), (237,1), (236,1), (16,6), (235,1),
  (21,5), (83,2), (5,13), (1,38), (234,1), (45,3), (233,1), (4,15), (232,1), (82,2), (231,1),
  (230,1), (81,2), (229,1), (44,3), (228,1), (227,1), (80,2), (226,1), (1,37), (225,1), (224,1),
  (20,5), (79,2), (43,3), (223,1), (12,7), (222,1), (7,10), (221,1), (78,2), (2,23), (15,6),
  (220,1), (219,1), (6,11), (42,3), (218,1), (77,2), (217,1), (216,1), (215,1), (76,2), (214,1),
  (41,3), (213,1), (19,5), (75,2), (212,1), (211,1), (3,17), (210,1), (4,14), (74,2), (209,1),
  (208,1), (40,3), (1,35), (207,1), (73,2), (2,22), (206,1), (14,6), (205,1), (204,1), (11,7),
  (72,2), (203,1), (39,3), (202,1), (18,5), (201,1), (71,2), (200,1), (199,1), (1,34), (198,1),
  (70,2), (38,3), (197,1), (196,1), (69,2), (195,1), (194,1), (193,1), (2,21), (68,2), (37,3),
  (192,1), (13,6), (191,1), (17,5), (190,1), (6,10), (1,33), (67,2), (189,1), (188,1), (4,13),
  (36,3), (187,1), (66,2), (186,1), (10,7), (185,1), (184,1), (65,2), (183,1), (5,11), (182,1),
  (35,3), (64,2), (181,1), (180,1), (179,1), (16,5), (63,2), (178,1), (177,1), (34,3), (12,6),
  (176,1), (62,2), (175,1), (3,15), (174,1), (173,1), (1,31), (61,2), (172,1), (33,3), (171,1),
  (170,1), (60,2), (169,1), (168,1), (15,5), (167,1), (59,2), (9,7), (32,3), (166,1), (2,19),
  (165,1), (1,30), (58,2), (164,1), (163,1), (162,1), (11,6), (57,2), (31,3), (161,1), (160,1),
  (159,1), (56,2), (5,10), (158,1), (3,14), (157,1), (14,5), (1,29), (156,1), (30,3), (55,2),
  (155,1), (154,1), (153,1), (54,2), (152,1), (151,1), (29,3), (150,1), (53,2), (149,1), (8,7),
  (148,1), (52,2), (147,1), (10,6), (146,1), (4,11), (28,3), (13,5), (145,1), (51,2), (144,1),
  (143,1), (142,1), (50,2), (141,1), (3,13), (27,3), (2,17), (140,1), (139,1), (49,2), (138,1),
  (137,1), (136,1), (48,2), (26,3), (135,1), (12,5), (134,1), (133,1), (47,2), (1,26), (9,6),
  (132,1), (131,1), (46,2), (130,1), (25,3), (7,7), (129,1), (128,1), (45,2), (127,1), (4,10),
  (126,1), (125,1), (24,3), (44,2), (124,1), (123,1), (11,5), (122,1), (43,2), (121,1), (120,1),
  (23,3), (119,1), (42,2), (118,1), (8,6), (117,1), (2,15), (116,1), (41,2), (115,1), (22,3),
  (114,1), (40,2), (113,1), (112,1), (10,5), (6,7), (111,1), (39,2), (1,23), (110,1), (3,11),
  (21,3), (109,1), (108,1), (38,2), (107,1), (106,1), (105,1), (2,14), (37,2), (104,1), (20,3),
  (1,22), (103,1), (7,6), (102,1), (36,2), (101,1), (9,5), (100,1), (99,1), (35,2), (19,3),
  (98,1), (97,1), (1,21), (34,2), (96,1), (95,1), (3,10), (94,1), (2,13), (18,3), (33,2),
  (93,1), (5,7), (92,1), (91,1), (32,2), (90,1), (8,5), (89,1), (17,3), (6,6), (88,1),
  (31,2), (87,1), (86,1), (85,1), (30,2), (84,1), (16,3), (83,1), (1,19), (29,2), (82,1),
  (81,1), (80,1), (28,2), (79,1), (7,5), (78,1), (15,3), (77,1), (27,2), (76,1), (75,1),
  (4,7), (74,1), (26,2), (5,6), (73,1), (2,11), (14,3), (72,1), (71,1), (25,2), (1,17),
  (70,1), (69,1), (68,1), (24,2), (13,3), (6,5), (67,1), (66,1), (23,2), (65,1), (64,1),
  (2,10), (63,1), (12,3), (22,2), (62,1), (61,1), (60,1), (21,2), (59,1), (4,6), (1,15),
  (58,1), (11,3), (57,1), (20,2), (56,1), (5,5), (3,7), (55,1), (54,1), (19,2), (53,1),
  (1,14), (52,1), (10,3), (51,1), (18,2), (50,1), (49,1), (17,2), (48,1), (47,1), (1,13),
  (9,3), (46,1), (16,2), (45,1), (4,5), (3,6), (44,1), (43,1), (15,2), (42,1), (8,3),
  (41,1), (40,1), (14,2), (39,1), (38,1), (2,7), (37,1), (13,2), (1,11), (7,3), (36,1),
  (35,1), (34,1), (12,2), (3,5), (33,1), (32,1), (1,10), (6,3), (11,2), (31,1), (30,1),
  (2,6), (29,1), (10,2), (28,1), (27,1), (26,1), (5,3), (9,2), (25,1), (24,1), (23,1),
  (8,2), (2,5), (22,1), (21,1), (4,3), (20,1), (7,2), (19,1), (1,7), (18,1), (17,1),
  (6,2), (16,1), (3,3), (15,1), (1,6), (5,2), (14,1), (13,1), (12,1), (4,2), (1,5),
  (11,1), (2,3), (10,1), (9,1), (3,2), (8,1), (7,1), (6,1), (2,2), (1,3), (5,1),
  (4,1), (3,1), (1,2), (2,1), (1,1), (0,1)]
  let Y : List (ℕ × ℕ) := [
  (104,1), (20,3), (1,22), (103,1), (7,6), (102,1), (36,2), (101,1), (9,5), (100,1), (99,1),
  (35,2), (19,3), (98,1), (97,1), (1,21), (34,2), (96,1), (95,1), (3,10), (94,1), (2,13),
  (18,3), (33,2), (93,1), (5,7), (92,1), (91,1), (32,2), (90,1), (8,5), (89,1), (17,3),
  (6,6), (88,1), (31,2), (87,1), (86,1), (85,1), (30,2), (84,1), (16,3), (83,1), (1,19),
  (29,2), (82,1), (81,1), (80,1), (28,2), (79,1), (7,5), (78,1), (15,3), (77,1), (27,2),
  (76,1), (75,1), (4,7), (74,1), (26,2), (5,6), (73,1), (2,11), (14,3), (72,1), (71,1),
  (25,2), (1,17), (70,1), (69,1), (68,1), (24,2), (13,3), (6,5), (67,1), (66,1), (23,2),
  (65,1), (64,1), (2,10), (63,1), (12,3), (22,2), (62,1), (61,1), (60,1), (21,2), (59,1),
  (4,6), (1,15), (58,1), (11,3), (57,1), (20,2), (56,1), (5,5), (3,7), (55,1), (54,1),
  (19,2), (53,1), (1,14), (52,1), (10,3), (51,1), (18,2), (50,1), (49,1), (17,2), (48,1),
  (47,1), (1,13), (9,3), (46,1), (16,2), (45,1), (4,5), (3,6), (44,1), (43,1), (15,2),
  (42,1), (8,3), (41,1), (40,1), (14,2), (39,1), (38,1), (2,7), (37,1), (13,2), (1,11),
  (7,3), (36,1), (35,1), (34,1), (12,2), (3,5), (33,1), (32,1), (1,10), (6,3), (11,2),
  (31,1), (30,1), (2,6), (29,1), (10,2), (28,1), (27,1), (26,1), (5,3), (9,2), (25,1),
  (24,1), (23,1), (8,2), (2,5), (22,1), (21,1), (4,3), (20,1), (7,2), (19,1), (1,7),
  (18,1), (17,1), (6,2), (16,1), (3,3), (15,1), (1,6), (5,2), (14,1), (13,1), (12,1),
  (4,2), (1,5), (11,1), (2,3), (10,1), (9,1), (3,2), (8,1), (7,1), (6,1), (2,2),
  (1,3), (5,1), (4,1), (3,1), (1,2), (2,1), (1,1), (0,1)]
  refine certify_sumset X Y ?_
  unfold X Y
  decide +kernel

open Matrix OMA.S_oeis_a056828

/-! ## The four finite local checks

The four cases depend on the factors 3 and 5 of the squarefree kernel.
For each kernel residue, choose one form of norm m/f with coefficients
(1,b,c). S is any nonempty set of bad primitive residue vectors. A
certificate consists of a nonempty part of S, a sequence of numerator
matrices (all denominators p), and sets of possible successive residues.
It either forces a move out of S, or forces a loop with a small axis.
The matrix identity in the last line is linear in x. It can be checked
on the three standard basis vectors. Only the first k matrices and
the first k+1 sets enter. The numerical tests are documented below.
-/

/-- Local check for the forms of determinant 1 and 2. -/
def H1 : Prop :=
  let L : ℤ := 14875492302093720
  let V := Fin 3 → ℤ
  let M := Matrix (Fin 3) (Fin 3) ℤ
  let r (x : V) : V := fun j => x j % L
  ∀ m : ℤ, 0 ≤ m → m < 15*L → m%8 = 7 →
    5 ∣ m → ¬25 ∣ m → 3 ∣ m → ¬9 ∣ m →
  ∃ b c f : ℤ, ((b = 1 ∧ c = 1 ∧ f = 5) ∨ (b = 1 ∧ c = 2 ∧ f = 3)) ∧
    let q (x : V) := x 0^2 + b*x 1^2 + c*x 2^2
    ∀ S : Set V, S.Nonempty →
      (∀ x ∈ S, r x = x ∧ q x % L = m/f % L ∧
        (∀ d : ℤ, 1 < d → d ∣ L → ¬ (∀ j, d ∣ x j)) ∧
        ¬ ((c = 1 ∧ 5 ∣ x 0) ∨ (c = 2 ∧ 3 ∣ x 0 ∧ 2 ∣ x 1 ∧ 2 ∣ x 2))) →
    ∃ (p : ℤ) (k : ℕ) (a : ℕ → M) (T : ℕ → Set V),
      0 < p ∧ p ∣ L ∧ p ≤ 61 ∧ k ≤ 96 ∧
      (T 0).Nonempty ∧ T 0 ⊆ S ∧ T k ⊆ T 0 ∧
      (∀ i < k, (∀ x : V, q (a i *ᵥ x) = p^2*q x) ∧
        ∀ x ∈ T i, (∀ j, p ∣ (a i *ᵥ x) j) ∧
          ∀ y ∈ S, r (a i *ᵥ x) = r (p • y) → y ∈ T (i+1)) ∧
      (T k = ∅ ∨
        let A := ((List.range k).reverse.map a).prod
        let N := p^k
        ∃ (t : ℤ) (w : V), 1 < N ∧ IsCoprime t N ∧ 0 < q w ∧ f*q w ≤ 1000000 ∧
          ∀ x : V, ∀ i j, let h (z : V) := z i*w j - z j*w i
          h (A *ᵥ A *ᵥ x) + N^2*h x = t*h (A *ᵥ x))

/-- Local check for the forms of determinant 5 and 2. -/
def H2 : Prop :=
  let L : ℤ := 14875492302093720
  let V := Fin 3 → ℤ
  let M := Matrix (Fin 3) (Fin 3) ℤ
  let r (x : V) : V := fun j => x j % L
  ∀ m : ℤ, 0 ≤ m → m < 15*L → m%8 = 7 →
    ¬5 ∣ m → 3 ∣ m → ¬9 ∣ m →
  ∃ b c f : ℤ, ((b = 1 ∧ c = 5 ∧ f = 1) ∨ (b = 1 ∧ c = 2 ∧ f = 3)) ∧
    let q (x : V) := x 0^2 + b*x 1^2 + c*x 2^2
    ∀ S : Set V, S.Nonempty →
      (∀ x ∈ S, r x = x ∧ q x % L = m/f % L ∧
        (∀ d : ℤ, 1 < d → d ∣ L → ¬ (∀ j, d ∣ x j)) ∧
        ¬ ((c = 5 ∧ 5 ∣ x 2) ∨ (c = 2 ∧ 3 ∣ x 0 ∧ 2 ∣ x 1 ∧ 2 ∣ x 2))) →
    ∃ (p : ℤ) (k : ℕ) (a : ℕ → M) (T : ℕ → Set V),
      0 < p ∧ p ∣ L ∧ p ≤ 61 ∧ k ≤ 96 ∧
      (T 0).Nonempty ∧ T 0 ⊆ S ∧ T k ⊆ T 0 ∧
      (∀ i < k, (∀ x : V, q (a i *ᵥ x) = p^2*q x) ∧
        ∀ x ∈ T i, (∀ j, p ∣ (a i *ᵥ x) j) ∧
          ∀ y ∈ S, r (a i *ᵥ x) = r (p • y) → y ∈ T (i+1)) ∧
      (T k = ∅ ∨
        let A := ((List.range k).reverse.map a).prod
        let N := p^k
        ∃ (t : ℤ) (w : V), 1 < N ∧ IsCoprime t N ∧ 0 < q w ∧ f*q w ≤ 1000000 ∧
          ∀ x : V, ∀ i j, let h (z : V) := z i*w j - z j*w i
          h (A *ᵥ A *ᵥ x) + N^2*h x = t*h (A *ᵥ x))

/-- Local check for the forms of determinant 1 and 3. -/
def H3 : Prop :=
  let L : ℤ := 14875492302093720
  let V := Fin 3 → ℤ
  let M := Matrix (Fin 3) (Fin 3) ℤ
  let r (x : V) : V := fun j => x j % L
  ∀ m : ℤ, 0 ≤ m → m < 15*L → m%8 = 7 →
    5 ∣ m → ¬25 ∣ m → m%3 = 2 →
  ∃ b c f : ℤ, ((b = 1 ∧ c = 1 ∧ f = 5) ∨ (b = 2 ∧ c = 3 ∧ f = 1)) ∧
    let q (x : V) := x 0^2 + b*x 1^2 + c*x 2^2
    ∀ S : Set V, S.Nonempty →
      (∀ x ∈ S, r x = x ∧ q x % L = m/f % L ∧
        (∀ d : ℤ, 1 < d → d ∣ L → ¬ (∀ j, d ∣ x j)) ∧
        ¬ ((c = 1 ∧ 5 ∣ x 0) ∨ (c = 3 ∧ 2 ∣ x 1 ∧ 3 ∣ x 2))) →
    ∃ (p : ℤ) (k : ℕ) (a : ℕ → M) (T : ℕ → Set V),
      0 < p ∧ p ∣ L ∧ p ≤ 61 ∧ k ≤ 96 ∧
      (T 0).Nonempty ∧ T 0 ⊆ S ∧ T k ⊆ T 0 ∧
      (∀ i < k, (∀ x : V, q (a i *ᵥ x) = p^2*q x) ∧
        ∀ x ∈ T i, (∀ j, p ∣ (a i *ᵥ x) j) ∧
          ∀ y ∈ S, r (a i *ᵥ x) = r (p • y) → y ∈ T (i+1)) ∧
      (T k = ∅ ∨
        let A := ((List.range k).reverse.map a).prod
        let N := p^k
        ∃ (t : ℤ) (w : V), 1 < N ∧ IsCoprime t N ∧ 0 < q w ∧ f*q w ≤ 1000000 ∧
          ∀ x : V, ∀ i j, let h (z : V) := z i*w j - z j*w i
          h (A *ᵥ A *ᵥ x) + N^2*h x = t*h (A *ᵥ x))

/-- Local check for the forms of determinant 5 and 3. -/
def H4 : Prop :=
  let L : ℤ := 14875492302093720
  let V := Fin 3 → ℤ
  let M := Matrix (Fin 3) (Fin 3) ℤ
  let r (x : V) : V := fun j => x j % L
  ∀ m : ℤ, 0 ≤ m → m < 15*L → m%8 = 7 →
    ¬5 ∣ m → m%3 = 2 →
  ∃ b c f : ℤ, ((b = 1 ∧ c = 5 ∧ f = 1) ∨ (b = 2 ∧ c = 3 ∧ f = 1)) ∧
    let q (x : V) := x 0^2 + b*x 1^2 + c*x 2^2
    ∀ S : Set V, S.Nonempty →
      (∀ x ∈ S, r x = x ∧ q x % L = m/f % L ∧
        (∀ d : ℤ, 1 < d → d ∣ L → ¬ (∀ j, d ∣ x j)) ∧
        ¬ ((c = 5 ∧ 5 ∣ x 2) ∨ (c = 3 ∧ 2 ∣ x 1 ∧ 3 ∣ x 2))) →
    ∃ (p : ℤ) (k : ℕ) (a : ℕ → M) (T : ℕ → Set V),
      0 < p ∧ p ∣ L ∧ p ≤ 61 ∧ k ≤ 96 ∧
      (T 0).Nonempty ∧ T 0 ⊆ S ∧ T k ⊆ T 0 ∧
      (∀ i < k, (∀ x : V, q (a i *ᵥ x) = p^2*q x) ∧
        ∀ x ∈ T i, (∀ j, p ∣ (a i *ᵥ x) j) ∧
          ∀ y ∈ S, r (a i *ᵥ x) = r (p • y) → y ∈ T (i+1)) ∧
      (T k = ∅ ∨
        let A := ((List.range k).reverse.map a).prod
        let N := p^k
        ∃ (t : ℤ) (w : V), 1 < N ∧ IsCoprime t N ∧ 0 < q w ∧ f*q w ≤ 1000000 ∧
          ∀ x : V, ∀ i j, let h (z : V) := z i*w j - z j*w i
          h (A *ᵥ A *ᵥ x) + N^2*h x = t*h (A *ᵥ x))

theorem large_from_residues (graph :
  let L : ℤ := 14875492302093720
    let V := Fin 3 → ℤ
    let M := Matrix (Fin 3) (Fin 3) ℤ
    let r (x : V) : V := fun j => x j % L
    ∀ m : ℤ, 0 ≤ m → m < 15*L → m%8 = 7 → m%3 ≠ 1 → ¬9 ∣ m → ¬25 ∣ m →
    ∃ b c f : ℤ, ((b=1 ∧ c=1 ∧ f=5 ∧ 5∣m) ∨ (b=1 ∧ c=5 ∧ f=1 ∧ ¬5∣m) ∨
      (b=1 ∧ c=2 ∧ f=3 ∧ 3∣m) ∨ (b=2 ∧ c=3 ∧ f=1 ∧ ¬3∣m)) ∧
    let q (x : V) := x 0 ^ 2 + b*x 1 ^ 2 + c*x 2 ^ 2
    ∀ S : Set V, S.Nonempty → (∀ x ∈ S, r x=x ∧ q x % L=m/f%L ∧
      (∀ d : ℤ, 1 < d → d ∣ L → ¬ (∀ j, d ∣ x j)) ∧
      ¬((c=1 ∧ 5 ∣ x 0) ∨ (c=2 ∧ 3 ∣ x 0 ∧ 2 ∣ x 1 ∧ 2 ∣ x 2) ∨
        (c=5 ∧ 5 ∣ x 2) ∨ (c=3 ∧ 2 ∣ x 1 ∧ 3 ∣ x 2))) →
    ∃ (p : ℤ) (k : ℕ) (a : ℕ → M) (T : ℕ → Set V), 0<p ∧ p ∣ L ∧ p≤61 ∧ k≤96 ∧
      (T 0).Nonempty ∧ T 0 ⊆ S ∧ T k ⊆ T 0 ∧
      (∀ i < k, (∀ x : V, q (a i *ᵥ x)=p^2*q x) ∧
        ∀ x ∈ T i, (∀ j, p ∣ (a i *ᵥ x) j) ∧
        ∀ y ∈ S, r (a i *ᵥ x) = r (p • y) → y ∈ T (i+1)) ∧
      (T k = ∅ ∨
        let A := ((List.range k).reverse.map a).prod
        let N := p^k
        ∃ (t : ℤ) (w : V), 1<N ∧ IsCoprime t N ∧ 0<q w ∧ f*q w ≤ 1000000 ∧
          ∀ x : V, ∀ i j, let h (z : V) := z i*w j - z j*w i
          h (A *ᵥ A *ᵥ x) + N^2*h x = t*h (A *ᵥ x))) (m : ℕ) (hs : Squarefree m)
    (hm : m%8=7) (hl : 1000000 < m) :
    ∃ x y z : ℕ, (x = 0 ∨ IsPowerful x) ∧ (y = 0 ∨ IsPowerful y) ∧
        (z = 0 ∨ IsPowerful z) ∧ x + y + z = m := by
  by_cases h : m%3=1
  · exact residue_seven m hs (by omega) (by omega)
  obtain ⟨h₀,h₁,h₈,h₉,h₂₅⟩ := squarefree_class hs hm
  let B := (m:ℤ)%223132384531405800
  have hh : B%3 ≠ 1 := by dsimp [B]; omega
  obtain ⟨b,c,f,hform,hgraph⟩ := graph B h₀ h₁ h₈ hh h₉ h₂₅
  obtain ⟨n,hn,he,hr,hx⟩ := choose_seed hs hm (B:=B) rfl hform
  exact reduce_powerful (B:=B) (b:=b) (c:=c) (f:=f) hl
    (by omega) (by omega) (by omega) (by omega) hn he hr hx hgraph

set_option maxHeartbeats 2500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a056828_R1.H1 := by
  intro h₁ h₂ h₃ h₄ m hs hm hl
  by_cases h : m ≤ 1000000
  · obtain ⟨a,b,c,i,j,k,he⟩ := small_complete m hl h hm
    exact ⟨_,_,_,powerful_atom a i,powerful_atom b j,powerful_atom c k,he⟩
  refine large_from_residues ?_ m hs hm (by omega)
  intro L V M r n h₀ hL h₈ h₃' h₉ h₂₅
  by_cases h3 : 3 ∣ n
  · by_cases h5 : 5 ∣ n
    · obtain ⟨b,c,f,hbc,cert⟩ := h₁ n h₀ hL h₈ h5 h₂₅ h3 h₉
      refine ⟨b,c,f,hbc.elim (fun u => .inl ⟨u.1,u.2.1,u.2.2,h5⟩)
        (fun u => .inr (.inr (.inl ⟨u.1,u.2.1,u.2.2,h3⟩))),?_⟩
      intro q S ne bad
      apply cert S ne
      intro x hx
      obtain ⟨hr,hq,hp,hg⟩ := bad x hx
      exact ⟨hr,hq,hp,fun g => hg (g.imp_right Or.inl)⟩
    · obtain ⟨b,c,f,hbc,cert⟩ := h₂ n h₀ hL h₈ h5 h3 h₉
      refine ⟨b,c,f,.inr (hbc.elim (fun u => .inl ⟨u.1,u.2.1,u.2.2,h5⟩)
        (fun u => .inr (.inl ⟨u.1,u.2.1,u.2.2,h3⟩))),?_⟩
      intro q S ne bad
      apply cert S ne
      intro x hx
      obtain ⟨hr,hq,hp,hg⟩ := bad x hx
      exact ⟨hr,hq,hp,fun g => hg (Or.inr (g.elim (fun z => .inr (.inl z)) Or.inl))⟩
  · have h3' : n%3=2 := by omega
    by_cases h5 : 5 ∣ n
    · obtain ⟨b,c,f,hbc,cert⟩ := h₃ n h₀ hL h₈ h5 h₂₅ h3'
      refine ⟨b,c,f,hbc.elim (fun u => .inl ⟨u.1,u.2.1,u.2.2,h5⟩)
        (fun u => .inr (.inr (.inr ⟨u.1,u.2.1,u.2.2,h3⟩))),?_⟩
      intro q S ne bad
      apply cert S ne
      intro x hx
      obtain ⟨hr,hq,hp,hg⟩ := bad x hx
      exact ⟨hr,hq,hp,fun g => hg (g.imp_right (fun z => .inr (.inr z)))⟩
    · obtain ⟨b,c,f,hbc,cert⟩ := h₄ n h₀ hL h₈ h5 h3'
      refine ⟨b,c,f,.inr (hbc.elim (fun u => .inl ⟨u.1,u.2.1,u.2.2,h5⟩)
        (fun u => .inr (.inr ⟨u.1,u.2.1,u.2.2,h3⟩))),?_⟩
      intro q S ne bad
      apply cert S ne
      intro x hx
      obtain ⟨hr,hq,hp,hg⟩ := bad x hx
      exact ⟨hr,hq,hp,fun g => hg (.inr (.inr g))⟩

end OMA.R_oeis_a056828_R1_H1_R1

/-
## Mathematical verification of the finite assertions H1 through H4

The following argument and computation are independent of Lean. The
formal implication above does not use this comment.

Write D for the diagonal matrix with entries 1,b,c, d for its
determinant, Q(x) for the associated quadratic form and n for m/f.
The four possibilities, with their target conditions, are

   d    D        f       condition                 target
   1    1,1,1    5       5 divides m               5 divides x
   5    1,1,5    1       5 does not divide m      5 divides z
   2    1,1,2    3       3 divides m               3 divides x, y and z even
   6    1,2,3    1       3 does not divide m      y even, 3 divides z

Here (x,y,z) is the vector. The first two rows form family A, the last
two family B. Exactly one row of each family applies.

Put P = (11,23,31,41,43,47,53,59,61). Then L = 120 times the product of
P. Every p in P is prime and 30 is a nonsquare modulo p. The number
-d n is -5m up to a square factor for A and -6m up to a square factor
for B, in every field F_p in the list. At each p assign a letter A or B
according to which of these two numbers is a nonzero square. Exactly
one is when p does not divide m. If p divides m use the letter R.
A test for a family specifies some of the primes. A positive entry
requires its family letter and a negative entry requires R.

### Labels

Use the residue vector modulo 5 for A and modulo 3 for B, together
with parity. The norm in this small odd modulus is a unit by the
hypotheses on m. In family A, when n is 3 or 4 modulo 5 double the
residue vector modulo 5 only. The operation commutes with all moves
and preserves zero coordinates. In either family the resulting norm
residue r is 1 or 2. The mode is 10d+r.

The possible parities follow by using 0,1,4 for the squares modulo 8.
For d=1 or 5 all coordinates are odd. For d=2 exactly one of the first
two is odd and the last is even. For d=6 parity is (s,s,1-s).
By signs make the three small residues lie between 0 and half the
modulus. For d=1 sort them. For d=5 sort the first two. For d=2 put
the odd coordinate first. This is the normalized label. Normalization
is an integral isometry. If S contains a vector whose normalization
is outside S, the corresponding signed permutation gives a one-step
certificate with p=1 and empty final set. Otherwise normalized vectors
occur in S. In what follows consider just those normalized vectors.

### Moves

At a listed prime p, take all projective lines l with Q(l)=0. A line
is incident to v when lᵀ D v=0 modulo p. The vector v is nonzero modulo
p by primitivity. If p divides n, the plane perpendicular to v has
radical spanned by v and rank one, so its only isotropic line is that
radical. Otherwise this plane is nondegenerate with determinant d/n
up to squares, by adjoining v to a basis of the plane. A nonsingular
binary form has two isotropic lines if the negative of its determinant
is a square and none otherwise, by diagonalization. Thus the specified
primes have exactly two incident lines for positive entries and one
for negative entries.

For each isotropic line the calculation exhibits an integer matrix M
with Mᵀ D M = p²D whose rows modulo p span the row lᵀ D. These
identities are verified directly for all lines. Compose on the left
with the signed permutation that normalizes the result. Whether the
result hits the target and the choice of permutation depend only on
the label and the line, since p is a unit at the label moduli.

For each incident line, Mv is divisible by p. Every possible successor
u in S satisfies p u = Mv modulo L. Its normalized label is determined.
At any other listed prime the incident lines are carried bijectively
by M since det M = ±p³. At p the columns of M span a single isotropic
line. This line is incident to u. Indeed, writing Mv/p integrally gives
MᵀD(Mv/p) = p D v, and u agrees with Mv/p modulo L/p. Thus the new
incident set must contain this incoming line. These are necessary
conditions, so extra candidate successors are harmless.

### Enumeration and elimination

A state stores a normalized bad label and, at each specified prime,
the entire unordered set of incident lines. Suppose a normalized
vector in S ever has a required move with no successor in S. Taking
that vector alone for T(0) and the empty set for T(1) proves the
assertion. Hence we may assume every such move has a successor.
In particular, moves hitting the target are impossible.

For efficiency, build the initial states by extending one prime at a
time. For a label c, one line at each of some earlier primes, and a
new prime j, compute a mask of possible lines at j. For the empty
tuple use all lines at j whose move avoids the target. For a nonempty
tuple take the first move g. If it hits the target the mask is empty.
Otherwise intersect the mask for the remaining tuple with the inverse
image under g of the mask for the transported remaining tuple at the
new label. Induction shows that for genuine vectors in S each incident
line at j belongs to this mask, using a successor for g. Intersect over
all choices of one line at each previous prime. Extend by all subsets
of the required size in this intersection. Memoization affects only
running time.

Now delete states that lack a candidate successor for some incident
line, using the transport rule above. For a positive prime also follow
forced moves. A move is forced when there is just one candidate
successor state. At that state continue by its other incident line.
A cycle of such moves gives a fixed list of matrices a(0),...,a(k-1).
For each phase take T(i) to be the subset of S consisting of normalized
vectors in that phase's state, with T(k) = T(0). Every possible
successor in S then belongs to the next set.

Write A = a(k-1)...a(0), N = p^k. Check k ≤ 96 and tr A nonzero mod p.
The computation finds a nonzero w with f Q(w) ≤ 1000000 and verifies
A w = s N w, where s is the product of the determinant signs.
It checks this by carrying w through all k steps with exact divisions.
The modular calculation suggesting w is immaterial to acceptance.
The D-orthogonal complement of w is invariant. On that plane A has
trace t = tr A - s N and determinant N². Therefore by the two by two
characteristic identity, (A² - t A + N² I)x is parallel to w for every
x. Its two-coordinate minors with w vanish. This is exactly the last
condition of the local check, and t is coprime to N.

Delete the states on each cycle passing these checks. If any such
state contains a vector from S, choose a cyclic starting phase there.
The reference vector can be transported to that phase, with the same
norm by the checked integral divisions. The trace and determinant
are unchanged under cyclic permutation. This proves the desired
certificate. Thus in the absence of a certificate every deletion
preserves all states of normalized vectors in S. One may use a larger
set of candidates from the start of a pass throughout that pass.
Exhaustion contradicts nonemptiness.

### Coverage

The computation below is a reproducible finite proof of the needed
exhaustions. It takes no input. It credits a test only when every
state has been eliminated. The search order and state cap merely
choose which tests to try. Each credited test marks its mode on all
compatible words of length nine. Finally each of the 19683 words has
all four modes of A or all four modes of B marked. The chosen family
depends on m alone, before S is given, as required.

There are 4721 credited tests with 51894144 initial states in total.
The search checks 222428 successful cycles, of maximum length 84 and
maximum scaled reference norm 997730. The last assertion also records
the sum, over tests, of the number of distinct scaled reference norms.
Arithmetic uses checked integers on a 64-bit platform. The following
Rust 2021 source uses the standard library, with overflow checks enabled.
It performs no file or network operations. Its assertions are the
verification. This appendix adds no axiom to the Lean development.

//! Finite verification of the residue assertions for A056828.
//! Standard library only. Assertions are part of the verification.
use std::collections::{BTreeMap, HashMap, HashSet};

type Z = i64;
type V = [Z; 3];
type Mat = [V; 3];
const PRIMES: [Z; 9] = [11, 23, 31, 41, 43, 47, 53, 59, 61];
const LIMIT: Z = 1_000_000;
const MODES: [Z; 8] = [11, 12, 51, 52, 21, 22, 61, 62];
fn gcd(mut a: Z, mut b: Z) -> Z {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}
fn times(v: V, t: Z) -> V {
    v.map(|x| t * x)
}
fn residue(v: V, p: Z) -> V {
    v.map(|x| x.rem_euclid(p))
}
fn inv(t: Z, p: Z) -> Z {
    (1..p).find(|&i| (i * t).rem_euclid(p) == 1).unwrap()
}
fn ip(v: V, w: V) -> Z {
    v[0] * w[0] + v[1] * w[1] + v[2] * w[2]
}
fn had(v: V, w: V) -> V {
    std::array::from_fn(|i| v[i] * w[i])
}
fn apply(a: Mat, v: V) -> V {
    a.map(|r| ip(r, v))
}
fn transpose(a: Mat) -> Mat {
    std::array::from_fn(|j| a.map(|r| r[j]))
}
fn wedge(u: V, v: V) -> V {
    std::array::from_fn(|j| u[(j + 1) % 3] * v[(j + 2) % 3] - u[(j + 2) % 3] * v[(j + 1) % 3])
}
fn line(v: V, p: Z) -> V {
    let x = v.into_iter().find(|x| x % p != 0).unwrap();
    residue(times(v, inv(x, p)), p)
}
fn iso(q: V, a: Mat, p: Z) -> bool {
    let c = transpose(a);
    (0..3).all(|i| (0..3).all(|j| ip(c[i], had(q, c[j])) == if i == j { p * p * q[i] } else { 0 }))
}

struct Lines {
    p: Z,
    dir: Vec<V>,
    index: HashMap<V, usize>,
    arrows: Vec<Mat>,
}
impl Lines {
    fn build(p: Z, q: V) -> Self {
        // List all isotropic directions directly in projective coordinates.
        let mut dir = vec![];
        for x in 0..=1 {
            for y in 0..p {
                for z in 0..p {
                    let u = [x, y, z];
                    if u != [0; 3] && u == line(u, p) && ip(u, had(u, q)) % p == 0 {
                        dir.push(u);
                    }
                }
            }
        }
        assert_eq!(dir.len(), p as usize + 1);
        let index: HashMap<V, usize> = dir
            .iter()
            .copied()
            .enumerate()
            .map(|(i, u)| (u, i))
            .collect();
        assert_eq!(index.len(), dir.len());
        // Try possible first and second orthogonal columns, then recover the third.
        let vectors = |w: Z| {
            let mut v = vec![];
            let size = (w as u64).isqrt() as Z;
            for x in -size..=size {
                for y in -size..=size {
                    let t = w - q[0] * x * x - q[1] * y * y;
                    if t < 0 || t % q[2] != 0 {
                        continue;
                    }
                    let z = ((t / q[2]) as u64).isqrt() as Z;
                    if z * z * q[2] == t {
                        if z > 0 {
                            v.push([x, y, -z]);
                        }
                        v.push([x, y, z]);
                    }
                }
            }
            v
        };
        let uu = vectors(q[0] * p * p);
        let vv = vectors(q[1] * p * p);
        let mut arrows = vec![[[0; 3]; 3]; dir.len()];
        let iq = q.map(|k| inv(k, p));
        for &u in &uu {
            for &v in &vv {
                if ip(had(q, u), v) != 0 {
                    continue;
                }
                let num = times(wedge(u, v), q[2]);
                if (0..3).any(|i| num[i] % (p * q[i]) != 0) {
                    continue;
                }
                let w = std::array::from_fn(|i| num[i] / (p * q[i]));
                let a = transpose([u, v, w]);
                if let Some(row) = a.into_iter().find(|r| residue(*r, p) != [0; 3]) {
                    let j = index[&line(had(row, iq), p)];
                    if arrows[j] == [[0; 3]; 3] {
                        arrows[j] = a;
                    }
                }
            }
        }
        // The construction need not be trusted. Check each matrix and its whole kernel.
        for (&a, &d) in arrows.iter().zip(&dir) {
            assert!(iso(q, a, p));
            assert!(a.into_iter().any(|row| residue(row, p) != [0; 3]));
            for row in a {
                assert_eq!(residue(wedge(row, had(q, d)), p), [0; 3]);
            }
        }
        Self {
            p,
            dir,
            index,
            arrows,
        }
    }
}
type Label = (V, Z);
struct Form {
    d: Z,
    r: Z,
    q: V,
    m: Z,
    labels: Vec<Label>,
}
impl Form {
    fn new(code: Z) -> Self {
        assert!(MODES.contains(&code));
        let d = code / 10;
        let r = code % 10;
        let q = match d {
            1 => [1, 1, 1],
            2 => [1, 1, 2],
            5 => [1, 1, 5],
            6 => [1, 2, 3],
            _ => unreachable!(),
        };
        let m = if d == 1 || d == 5 { 5 } else { 3 };
        let mut f = Form {
            d,
            r,
            q,
            m,
            labels: vec![],
        };
        let mut labels = HashSet::new();
        for x in 0..m {
            for y in 0..m {
                for z in 0..m {
                    let v = [x, y, z];
                    if ip(had(q, v), v) % m != r {
                        continue;
                    }
                    let par = match d {
                        2 => vec![[1, 0, 0], [0, 1, 0]],
                        6 => vec![[1, 1, 0], [0, 0, 1]],
                        _ => vec![[1, 1, 1]],
                    };
                    for s in par {
                        if let Some((tag, _)) =
                            f.normalize([[1, 0, 0], [0, 1, 0], [0, 0, 1]], v, s, 1)
                        {
                            labels.insert(tag);
                        }
                    }
                }
            }
        }
        f.labels = labels.into_iter().collect();
        f.labels.sort_unstable();
        assert!(!f.labels.is_empty() && f.labels.len() < 16);
        f
    }
    fn normalize(&self, mut a: Mat, old: V, par: V, p: Z) -> Option<(Label, Mat)> {
        let m = self.m;
        let mut w = residue(times(apply(a, old), inv(p, m)), m);
        let mut h = residue(apply(a, par), 2);
        for j in 0..3 {
            if w[j] > m / 2 {
                w[j] = m - w[j];
                a[j] = times(a[j], -1);
            }
        }
        if self.d == 2 {
            if h[1] == 1 {
                a.swap(0, 1);
                w.swap(0, 1);
                h.swap(0, 1);
            }
            assert_eq!(h, [1, 0, 0]);
        } else if self.d == 6 {
            assert!(h == [0, 0, 1] || h == [1, 1, 0]);
        } else {
            assert_eq!(h, [1, 1, 1]);
            let n = if self.d == 1 { 3 } else { 2 };
            for i in 0..n {
                for j in 1..n - i {
                    if w[j - 1] > w[j] {
                        w.swap(j - 1, j);
                        a.swap(j - 1, j);
                    }
                }
            }
        }
        assert_eq!(ip(w, had(self.q, w)) % m, self.r);
        let parity = if self.d == 6 { h[1] } else { 0 };
        let good = match self.d {
            1 | 2 => w[0] == 0,
            5 | 6 => w[2] == 0 && parity == 0,
            _ => unreachable!(),
        };
        if good {
            None
        } else {
            Some(((w, parity), a))
        }
    }
    fn par(&self, i: usize) -> V {
        let s = self.labels[i].1;
        match self.d {
            2 => [1, 0, 0],
            6 => [s, s, 1 - s],
            _ => [1, 1, 1],
        }
    }
    fn factor(&self) -> Z {
        match self.d {
            1 => 5,
            2 => 3,
            _ => 1,
        }
    }
}
struct Move {
    out: usize,
    back: usize,
    a: Mat,
    line: [Vec<usize>; 9],
    inv_bit: [Vec<u64>; 9],
}
struct Board {
    form: Form,
    p: Vec<Z>,
    width: Vec<usize>,
    moves: Vec<Vec<Vec<Option<Move>>>>, // color, prime, direction
}
impl Board {
    fn from_primes(f: Form, pr: &[Z], db: &mut HashMap<(Z, Z), Lines>) -> Self {
        let width: Vec<usize> = pr.iter().map(|&p| if p > 0 { 2 } else { 1 }).collect();
        let p: Vec<Z> = pr.iter().map(|p| p.abs()).collect();
        assert!(p.len() <= 9 && !p.is_empty() && p.windows(2).all(|w| w[0] < w[1]));
        for &t in &p {
            assert!(PRIMES.contains(&t));
            db.entry((f.d, t)).or_insert_with(|| Lines::build(t, f.q));
        }
        let ls: Vec<&Lines> = p.iter().map(|&t| &db[&(f.d, t)]).collect();
        let moves = (0..f.labels.len())
            .map(|c| {
                ls.iter()
                    .enumerate()
                    .map(|(i, l)| {
                        l.arrows
                            .iter()
                            .map(|&a| {
                                let (tag, b) = f.normalize(a, f.labels[c].0, f.par(c), l.p)?;
                                let out = f.labels.iter().position(|t| *t == tag).unwrap();
                                assert!(iso(f.q, b, l.p));
                                let backs: HashSet<_> = transpose(b)
                                    .into_iter()
                                    .filter(|v| residue(*v, l.p) != [0; 3])
                                    .map(|v| l.index[&line(v, l.p)])
                                    .collect();
                                assert_eq!(backs.len(), 1);
                                let back = *backs.iter().next().unwrap();
                                let line: [Vec<usize>; 9] = std::array::from_fn(|j| {
                                    if j == i || j >= ls.len() {
                                        return Vec::new();
                                    }
                                    let z = ls[j];
                                    let v: Vec<_> = z
                                        .dir
                                        .iter()
                                        .map(|&d| z.index[&line(apply(b, d), z.p)])
                                        .collect();
                                    let mask = v.iter().fold(0u64, |x, &u| x | (1 << u));
                                    assert_eq!(mask.count_ones() as usize, z.dir.len());
                                    v
                                });
                                let inv_bit = std::array::from_fn(|j| {
                                    let mut bits = vec![0; line[j].len()];
                                    for (t, &s) in line[j].iter().enumerate() {
                                        bits[s] = 1 << t;
                                    }
                                    bits
                                });
                                Some(Move {
                                    out,
                                    back,
                                    a: b,
                                    line,
                                    inv_bit,
                                })
                            })
                            .collect()
                    })
                    .collect()
            })
            .collect();
        Board {
            form: f,
            p,
            width,
            moves,
        }
    }
}

// A state is a color and at each prime either one direction twice or two distinct
// directions in increasing order. All entries fit in 4 + 9*12 bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
struct State(u128);
impl State {
    #[inline]
    fn color(self) -> usize {
        (self.0 & 15) as usize
    }
    #[inline]
    fn edge(self, j: usize, s: usize) -> usize {
        ((self.0 >> (4 + 12 * j + 6 * s)) & 63) as usize
    }
    #[inline]
    fn set(self, j: usize, u: usize, v: usize) -> State {
        let sh = 4 + 12 * j;
        let t = (u.min(v) + 64 * u.max(v)) as u128;
        State((self.0 & !(4095u128 << sh)) | (t << sh))
    }
}
impl Move {
    #[inline]
    fn pull(&self, j: usize, mut x: u64) -> u64 {
        let mut y = 0;
        while x != 0 {
            let t = x.trailing_zeros() as usize;
            y |= self.inv_bit[j][t];
            x &= x - 1;
        }
        y
    }
}
// For the masks of possible directions at p_j, eliminate earlier directions
// in INCREASING order. Cache only a suffix of the choices if the full
// auxiliary table would be large.
struct TestMask {
    j: usize,
    first: usize,
    stride: [usize; 10],
    dense: Vec<Vec<u64>>,
}
impl TestMask {
    fn pushed(b: &Board, step: &Move, a: usize, j: usize, mut x: usize) -> usize {
        let mut t = 0;
        let mut z = 1;
        for i in (a..j).rev() {
            let n = b.p[i] as usize + 1;
            t += z * step.line[i][x % n];
            z *= n;
            x /= n;
        }
        t
    }
    fn prepare(b: &Board, j: usize) -> Self {
        let mut stride = [1usize; 10];
        for a in (0..j).rev() {
            stride[a] = (b.p[a] as usize + 1) * stride[a + 1];
        }
        let mut first = j;
        let mut dense: Vec<Vec<u64>> = b
            .moves
            .iter()
            .map(|c| {
                let mut mask = 0;
                for (v, e) in c[j].iter().enumerate() {
                    if e.is_some() {
                        mask |= 1u64 << v;
                    }
                }
                vec![mask]
            })
            .collect();
        for a in (0..j).rev() {
            if stride[a] > 2_500_000 {
                break;
            }
            let mut ext = vec![vec![0; stride[a]]; dense.len()];
            for (c, list) in b.moves.iter().enumerate() {
                for (e, g) in list[a].iter().enumerate() {
                    let Some(g) = g else {
                        continue;
                    };
                    let n = stride[a + 1];
                    let block = &mut ext[c][e * n..(e + 1) * n];
                    for (v, row) in block.iter_mut().enumerate() {
                        if dense[c][v] == 0 {
                            continue;
                        }
                        let t = Self::pushed(b, g, a + 1, j, v);
                        let allowed = dense[g.out][t];
                        if allowed == 0 {
                            continue;
                        }
                        *row = dense[c][v] & g.pull(j, allowed);
                    }
                }
            }
            dense = ext;
            first = a;
        }
        Self {
            j,
            first,
            stride,
            dense,
        }
    }
    #[inline]
    fn query(&self, b: &Board, c: usize, a: usize, x: usize) -> u64 {
        if a == self.first {
            return self.dense[c][x];
        }
        self.sparse(b, c, a, x)
    }
    fn sparse(&self, b: &Board, c: usize, a: usize, x: usize) -> u64 {
        let n = self.stride[a + 1];
        let Some(g) = &b.moves[c][a][x / n] else {
            return 0;
        };
        let v = x % n;
        let y = self.query(b, c, a + 1, v);
        if y == 0 {
            return 0;
        }
        let u = Self::pushed(b, g, a + 1, self.j, v);
        y & g.pull(self.j, self.query(b, g.out, a + 1, u))
    }
}
struct Builder<'a> {
    b: &'a Board,
    masks: Vec<TestMask>,
    keys: [Vec<usize>; 10],
    states: Vec<State>,
}
impl<'a> Builder<'a> {
    fn run(b: &'a Board) -> Vec<State> {
        let n = b.p.len();
        let masks = (0..n).map(|j| TestMask::prepare(b, j)).collect();
        let mut len = 1;
        let keys = std::array::from_fn(|i| {
            if i > 0 && i <= n {
                len *= b.width[i - 1];
            }
            vec![0; len]
        });
        let mut a = Self {
            b,
            masks,
            keys,
            states: Vec::new(),
        };
        for c in 0..b.form.labels.len() {
            a.extend(0, State(c as u128));
        }
        a.states
    }
    #[inline]
    fn extend(&mut self, j: usize, root: State) {
        if self.states.len() > CAP {
            return;
        }
        if j == self.b.p.len() {
            self.states.push(root);
            return;
        }
        let mut bits = u64::MAX;
        let mask = &self.masks[j];
        let c = root.color();
        if mask.first == 0 {
            let tab = &mask.dense[c];
            for &key in &self.keys[j] {
                bits &= tab[key];
                if bits == 0 {
                    return;
                }
            }
        } else {
            for &key in &self.keys[j] {
                bits &= mask.query(self.b, c, 0, key);
                if bits == 0 {
                    return;
                }
            }
        }
        let mul = self.b.p[j] as usize + 1;
        let count = self.keys[j].len();
        while bits != 0 {
            let u = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            if bits == 0 && self.b.width[j] > 1 {
                break;
            }
            if j + 1 < self.b.p.len() {
                for k in 0..count {
                    self.keys[j + 1][k] = self.keys[j][k] * mul + u;
                }
            }
            if self.b.width[j] == 1 {
                self.extend(j + 1, root.set(j, u, u));
            } else {
                let mut more = bits;
                while more != 0 {
                    let v = more.trailing_zeros() as usize;
                    more &= more - 1;
                    if j + 1 < self.b.p.len() {
                        for k in 0..count {
                            self.keys[j + 1][count + k] = self.keys[j][k] * mul + v;
                        }
                    }
                    self.extend(j + 1, root.set(j, u, v));
                }
            }
        }
    }
}

// A loop certificate. Long matrix products are used only modulo p and a
// separate auxiliary modulus. A guessed axis never suffices. The integral
// point is run along the entire loop, with all divisions checked.
fn inverse_large(mut a: Z, n: Z) -> Option<Z> {
    a = a.rem_euclid(n);
    let (mut b, mut x, mut y) = (n, 1, 0);
    while b != 0 {
        let k = a / b;
        (a, b) = (b, a - k * b);
        (x, y) = (y, x - k * y);
    }
    if a == 1 {
        Some(x.rem_euclid(n))
    } else {
        None
    }
}
fn product(mats: &[Mat], p: Z) -> Mat {
    let mut out = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
    for &a in mats {
        out = out.map(|v| residue(apply(a, v), p));
    }
    transpose(out)
}
fn sign_return(mut v: V, mats: &[Mat], p: Z) -> bool {
    let init = v;
    let mut sign = 1;
    for &a in mats {
        let det = ip(a[0], wedge(a[1], a[2]));
        assert_eq!(det.abs(), p * p * p);
        sign *= det.signum();
        let next = apply(a, v);
        if residue(next, p) != [0; 3] {
            return false;
        }
        v = next.map(|x| x / p);
    }
    v == times(init, sign)
}
fn small_axis(b: &Board, p: Z, mats: &[Mat]) -> Option<Z> {
    assert!(!mats.is_empty());
    if mats.len() > 96 {
        return None;
    }
    let t = product(mats, p);
    if (t[0][0] + t[1][1] + t[2][2]) % p == 0 {
        return None;
    }
    for q in [2_147_483_647, 1_000_000_007] {
        let d = b.form.q;
        let h = product(mats, q);
        let skew: V = std::array::from_fn(|i| {
            let j = (i + 1) % 3;
            let k = (i + 2) % 3;
            (d[j] * h[j][k] - d[k] * h[k][j]).rem_euclid(q)
        });
        let Some(t) = skew.into_iter().find_map(|a| inverse_large(a, q)) else {
            continue;
        };
        let dir = residue(times(skew, t), q);
        for a in 1..=(LIMIT as u64).isqrt() as Z {
            let v = times(dir, a).map(|x| (x + q / 2).rem_euclid(q) - q / 2);
            if v.iter().any(|x| x.abs() > 1000) {
                continue;
            }
            let m = b.form.factor() * ip(v, had(v, d));
            if m <= 0 || m > LIMIT || gcd(gcd(v[0], v[1]), v[2]) != 1 {
                continue;
            }
            if sign_return(v, mats, p) {
                return Some(m);
            }
        }
    }
    None
}

#[derive(Default)]
struct Report {
    loops: usize,
    longest: usize,
    max_norm: Z,
    seen: HashSet<Z>,
}
// For a fixed prime, index every possible arrival by its image direction
// and all the other coordinates. Return NONE, MULTIPLE, or a unique state's
// index and its continuation direction.
const NONE: usize = usize::MAX;
const MULTIPLE: usize = usize::MAX - 1;
fn pass(b: &Board, j: usize, xs: &[State], remove: &mut [bool], report: &mut Report) {
    let width = b.width[j];
    let mut buckets = HashMap::with_capacity(xs.len() * width);
    for (id, &x) in xs.iter().enumerate() {
        for t in 0..width {
            let incoming = x.edge(j, t);
            let key = x.set(j, incoming, incoming);
            let next = 2 * id + 1 - t;
            buckets
                .entry(key)
                .and_modify(|k| *k = MULTIPLE)
                .or_insert(next);
        }
    }
    let mut arc = vec![NONE; 2 * xs.len()];
    for (id, &x) in xs.iter().enumerate() {
        if remove[id] {
            continue;
        }
        for t in 0..width {
            let u = x.edge(j, t);
            let Some(step) = &b.moves[x.color()][j][u] else {
                remove[id] = true;
                break;
            };
            let mut y = State(step.out as u128);
            for i in 0..b.p.len() {
                if i == j {
                    y = y.set(j, step.back, step.back);
                } else {
                    let map = &step.line[i];
                    y = y.set(i, map[x.edge(i, 0)], map[x.edge(i, 1)]);
                }
            }
            match buckets.get(&y).copied() {
                None => {
                    remove[id] = true;
                    break;
                }
                Some(MULTIPLE) => (),
                Some(k) => arc[2 * id + t] = k,
            }
        }
    }
    if width == 1 {
        return;
    }
    let mut status = vec![0; arc.len()];
    let mut chain = Vec::new();
    for i in 0..arc.len() {
        if status[i] != 0 {
            continue;
        }
        chain.clear();
        let mut v = i;
        while v != NONE && status[v] == 0 {
            status[v] = 1;
            chain.push(v);
            v = arc[v];
        }
        if v != NONE && status[v] == 1 {
            let start = chain.iter().rposition(|&x| x == v).unwrap();
            let cyc = &chain[start..];
            let matrices: Vec<_> = cyc
                .iter()
                .map(|&x| {
                    let z = xs[x / 2];
                    b.moves[z.color()][j][z.edge(j, x % 2)].as_ref().unwrap().a
                })
                .collect();
            if let Some(m) = small_axis(b, b.p[j], &matrices) {
                report.loops += 1;
                report.max_norm = report.max_norm.max(m);
                report.longest = report.longest.max(cyc.len());
                report.seen.insert(m);
                for &k in cyc {
                    remove[k / 2] = true;
                }
            }
        }
        for &v in &chain {
            status[v] = 2;
        }
    }
}
fn eliminate(b: &Board, mut xs: Vec<State>) -> Option<Report> {
    let mut r = Report::default();
    while !xs.is_empty() {
        let mut gone = vec![false; xs.len()];
        for j in (0..b.p.len()).rev() {
            pass(b, j, &xs, &mut gone, &mut r);
            if gone.iter().all(|x| *x) {
                break;
            }
        }
        let mut k = 0;
        let n = xs.len();
        xs.retain(|_| {
            let keep = !gone[k];
            k += 1;
            keep
        });
        if xs.len() == n {
            return None;
        }
    }
    Some(r)
}

// A word has letter 0 for a split A, 1 for a split B, 2 for a common
// ramified prime. A successful test imposes only its listed letters.
fn cover(words: &mut [u8], pos: usize, pr: &[Z], mode: usize) {
    if pos == PRIMES.len() {
        assert!(pr.is_empty() && words.len() == 1);
        words[0] |= 1 << mode;
        return;
    }
    let k = words.len() / 3;
    if !pr.is_empty() && pr[0].abs() == PRIMES[pos] {
        let i = if pr[0] < 0 { 2 } else { mode / 4 };
        cover(&mut words[i * k..(i + 1) * k], pos + 1, &pr[1..], mode);
    } else {
        for v in words.chunks_mut(k) {
            cover(v, pos + 1, pr, mode);
        }
    }
}

// Search and verification. The rule for choosing subsets only controls time.
// Coverage is verified separately by applying each successful test to every
// compatible word of length nine.
const CAP: usize = 625_000;
type Key = (usize, Vec<Z>);
type Totals = (usize, usize, usize, usize, usize, Z);
struct Search {
    cache: HashMap<(Z, Z), Lines>,
    results: BTreeMap<Key, bool>,
    words: Vec<u8>,
    stats: [Totals; 9],
}
fn covered(bits: u8) -> bool {
    bits & 15 == 15 || bits & 240 == 240
}
impl Search {
    fn test(&mut self, idx: usize, pr: &[Z]) -> bool {
        let key = (idx, pr.to_vec());
        if let Some(&pass) = self.results.get(&key) {
            return pass;
        }
        let code = MODES[idx];
        let b = Board::from_primes(Form::new(code), pr, &mut self.cache);
        let xs = Builder::run(&b);
        let k = xs.len();
        let rep = if k > CAP { None } else { eliminate(&b, xs) };
        let passed = rep.is_some();
        self.results.insert(key, passed);
        if let Some(rep) = rep {
            cover(&mut self.words, 0, pr, idx);
            for i in [idx, 8] {
                let s = &mut self.stats[i];
                s.0 += 1;
                s.1 += k;
                s.2 += rep.loops;
                s.3 += rep.seen.len();
                s.4 = s.4.max(rep.longest);
                s.5 = s.5.max(rep.max_norm);
            }
        }
        passed
    }

    fn visit(&mut self, i: usize, lists: &mut [Vec<Z>; 2], mut bits: u8) {
        let score = |s: &[Z]| s.len() + s.iter().filter(|p| **p > 0).count();
        let first = usize::from(score(&lists[1]) > score(&lists[0]));
        for g in [first, 1 - first] {
            let s = &lists[g];
            let w = score(s);
            if w < 7 {
                continue;
            }
            if i < PRIMES.len() && w == 7 && s.len() == 4 && (g == 1 || s[3].abs() > 47) {
                continue;
            }
            for j in [2, 3, 0, 1] {
                let idx = g * 4 + j;
                if bits >> idx & 1 == 1 {
                    continue;
                }
                if self.test(idx, s) {
                    bits |= 1 << idx;
                    if covered(bits) {
                        return;
                    }
                } else if i == PRIMES.len() {
                    break;
                }
            }
        }
        assert!(i < PRIMES.len());
        for g in 0..=1 {
            lists[g].push(PRIMES[i]);
            self.visit(i + 1, lists, bits);
            lists[g].pop();
        }
        for s in lists.iter_mut() {
            s.push(-PRIMES[i]);
        }
        self.visit(i + 1, lists, bits);
        for s in lists.iter_mut() {
            s.pop();
        }
    }
}

fn main() {
    assert!(usize::BITS >= 64);
    for &p in &PRIMES {
        assert!(p > 5 && (2..p).all(|i| p % i != 0));
        assert!((0..p).all(|i| (i * i - 30) % p != 0));
    }

    let mut s = Search {
        cache: HashMap::new(),
        results: BTreeMap::new(),
        words: vec![0; 3usize.pow(PRIMES.len() as u32)],
        stats: [Totals::default(); 9],
    };
    s.visit(0, &mut [vec![], vec![]], 0);
    assert!(s.words.iter().all(|&w| covered(w)));
    assert_eq!(s.words.len(), 19683);
    assert_eq!(s.results.len(), 4772);
    assert_eq!(s.stats[8], (4721, 51894144, 222428, 17609, 84, 997730));
}
-/
