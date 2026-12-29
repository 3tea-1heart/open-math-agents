import OMAReductions.R_EulerBrick_cuboidThree_R1_H3_R1

-- Reduction EulerBrick.cuboidThree.R1.H3.R1.H2.R1 of step EulerBrick.cuboidThree.R1.H3.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_EulerBrick_cuboidThree_R1_H3_R1_H2_R1

open Polynomial Finset
/- The root-valuation argument below follows Lemma 1 of V. Asiryan,
arXiv:2611.10012. Use the identity for the three squared fractions
directly in a nonarchimedean field. -/
lemma small_correction {K : Type} [NormedField K] [IsUltrametricDist K]
    (x y : K) (h : ‖x‖ ≠ ‖y‖) :
    x+y ≠ 0 ∧ ‖4*x*y / (x+y)^2‖ < 1 := by
  have h1 := IsUltrametricDist.norm_add_le_max (x+y) (-y)
  have h2 := IsUltrametricDist.norm_add_le_max (x+y) (-x)
  rw [add_neg_cancel_right, norm_neg] at h1
  rw [add_comm x y, add_neg_cancel_right, norm_neg, add_comm y x] at h2
  have hn : 0 < ‖x+y‖ ∧ ‖x‖*‖y‖ < ‖x+y‖^2 := by
    rcases lt_or_gt_of_ne h with h' | h'
    · have hy := (le_max_iff.mp h2).resolve_right (not_le.mpr h')
      have hp := (norm_nonneg x).trans_lt h'
      exact ⟨hp.trans_le hy, (mul_lt_mul_of_pos_right h' hp).trans_le
        (by rw [sq]; exact mul_self_le_mul_self hp.le hy)⟩
    · have hx := (le_max_iff.mp h1).resolve_right (not_le.mpr h')
      have hp := (norm_nonneg y).trans_lt h'
      exact ⟨hp.trans_le hx, (mul_lt_mul_of_pos_left h' hp).trans_le
        (by rw [sq]; exact mul_self_le_mul_self hp.le hx)⟩
  refine ⟨norm_pos_iff.mp hn.1, ?_⟩
  have h4 : ‖(4:K)‖ ≤ 1 := by
    simpa using IsUltrametricDist.norm_natCast_le_one K 4
  rw [norm_div, norm_pow, norm_mul, norm_mul, mul_assoc, div_lt_one (pow_pos hn.1 2)]
  exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h4).trans_lt hn.2

lemma local_root {K : Type} [NormedField K] [IsUltrametricDist K]
    (x A B U : K)
    (h : ((x-A)*(x+B)*(x+U))^2 + ((x-B)*(x+A)*(x+U))^2 -
      ((x-U)*(x+A)*(x+B))^2 = 0) :
    ‖x‖ = ‖A‖ ∨ ‖x‖ = ‖B‖ ∨ ‖x‖ = ‖U‖ := by
  by_contra! hne
  obtain ⟨ha,hna⟩ := small_correction x A hne.1
  obtain ⟨hb,hnb⟩ := small_correction x B hne.2.1
  obtain ⟨hu,hnu⟩ := small_correction x U hne.2.2
  have he : 4*x*A/(x+A)^2 + 4*x*B/(x+B)^2 + -(4*x*U/(x+U)^2) = 1 := by
    field_simp
    linear_combination -h
  have hh {a b : K} (h₁ : ‖a‖ < 1) (h₂ : ‖b‖ < 1) : ‖a+b‖ < 1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h₁ h₂)
  have bad := hh (hh hna hnb) (show ‖-(4*x*U/(x+U)^2)‖ < 1 by rwa [norm_neg])
  rw [he, norm_one] at bad
  exact lt_irrefl _ bad

lemma prime_norm (p : ℕ) [Fact p.Prime] (z : ℤ) (hz : z ≠ 0) :
    ‖(z : PadicAlgCl p)‖ = ((p:ℝ)^(padicValNat p z.natAbs))⁻¹ := by
  have eq := norm_algebraMap' (PadicAlgCl p) (((z:ℚ) : ℚ_[p]))
  rw [Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hz),
    padicValRat.of_int, zpow_neg, zpow_natCast] at eq
  push_cast at eq
  simpa only [map_intCast, padicValInt] using eq

lemma root_product_norm {K : Type} [NormedField K] (p : ℕ) (s : Multiset K)
    (h : ∀ x ∈ s, ∃ n : ℕ, ‖x‖ = ((p:ℝ)^(n*2))⁻¹) :
    ∃ n : ℕ, ‖(s.map (fun x => 0 - x)).prod‖ = ((p:ℝ)^(n*2))⁻¹ := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @cons a s ih =>
    obtain ⟨m,hm⟩ := h a (Multiset.mem_cons_self _ _)
    obtain ⟨n,hn⟩ := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    refine ⟨m+n, ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, zero_sub, norm_mul, norm_neg, hm, hn,
      Nat.add_mul, pow_add, mul_inv]

lemma integral_square (r : ℤ) (hr : r ≠ 0)
    (h : ∀ (p : ℕ) [Fact p.Prime], ∃ n : ℕ,
       ‖(r : PadicAlgCl p)‖ = ((p:ℝ)^(n*2))⁻¹) :
    ∃ n : ℕ, r.natAbs = n^2 := by
  have ev (p : ℕ) : r.natAbs.factorization p / 2 * 2 = r.natAbs.factorization p := by
    by_cases hp : p.Prime
    · let _ : Fact p.Prime := ⟨hp⟩
      obtain ⟨n,hn⟩ := h p
      rw [prime_norm p r hr, inv_inj] at hn
      have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
      have he := pow_right_injective₀ (zero_lt_one.trans hp1) hp1.ne' hn
      rw [Nat.factorization_def _ hp, he]
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
  let f := r.natAbs.factorization
  refine ⟨∏ p ∈ f.support, p^(f p / 2), ?_⟩
  rw [← Finset.prod_pow]
  have hf := Nat.prod_factorization_pow_eq_self (show r.natAbs ≠ 0 by omega)
  conv_lhs => rw [← hf]
  unfold Finsupp.prod
  apply prod_congr rfl
  intro p _
  rw [← pow_mul, show f p / 2 * 2 = f p from ev p]

lemma factor_square (a b c : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (g : ℤ[X]) (hm : g.Monic)
    (hdv : g ∣ (
      ((X - C (a ^ 2)) * (X + C (b ^ 2)) * (X + C (c ^ 2))) ^ 2
      + ((X - C (b ^ 2)) * (X + C (a ^ 2)) * (X + C (c ^ 2))) ^ 2
      - ((X - C (c ^ 2)) * (X + C (a ^ 2)) * (X + C (b ^ 2))) ^ 2)) :
    ∃ n : ℕ, (g.coeff 0).natAbs = n^2 := by
  by_cases hzero : g.coeff 0 = 0
  · exact ⟨0,by simp [hzero]⟩
  apply integral_square _ hzero
  intro p inst
  let K := PadicAlgCl p
  let φ := Int.castRingHom K
  let G := g.map φ
  have hmG : G.Monic := hm.map φ
  have hG := (IsAlgClosed.splits G).eval_eq_prod_roots_of_monic hmG 0
  rw [← coeff_zero_eq_eval_zero] at hG
  have eq : ((g.coeff 0 : ℤ) : PadicAlgCl p) = (G.roots.map (fun x => 0-x)).prod := by
    rw [← hG]
    exact (coeff_map φ 0).symm
  rw [eq]
  apply root_product_norm
  intro x hx
  have hd := ((mem_roots hmG.ne_zero).mp hx).dvd (Polynomial.map_dvd φ hdv)
  have hF := hd.eq_zero
  have hval : ((x-(a:K)^2)*(x+(b:K)^2)*(x+(c:K)^2))^2 +
      ((x-(b:K)^2)*(x+(a:K)^2)*(x+(c:K)^2))^2 -
      ((x-(c:K)^2)*(x+(a:K)^2)*(x+(b:K)^2))^2 = 0 := by
    simpa [φ] using hF
  have hs (z : ℤ) (hz : 0 < z) (he : ‖x‖ = ‖(z:K)^2‖) :
      ∃ n : ℕ, ‖x‖ = ((p:ℝ)^(n*2))⁻¹ := by
    refine ⟨padicValNat p z.natAbs, ?_⟩
    rw [he, norm_pow, pow_mul, ← inv_pow]
    exact congrArg (fun f : ℝ => f^2) (prime_norm p z hz.ne')
  rcases local_root _ _ _ _ hval with h | h | h
  · exact hs a ha h
  · exact hs b hb h
  · exact hs c hc h

lemma write_cube (p : ℤ[X]) (hm : p.Monic) (hd : p.natDegree = 3) :
    p = X^3 + C (p.coeff 2)*X^2 + C (p.coeff 1)*X + C (p.coeff 0) := by
  have h := hm.coeff_natDegree
  rw [hd] at h
  have e := p.as_sum_range_C_mul_X_pow
  rw [hd] at e
  simp only [sum_range_succ, sum_range_zero, h, map_one, pow_zero, pow_one] at e
  exact e.trans (by ring)

set_option maxHeartbeats 1000000 in
lemma coefficient_system (a b c : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (p : ℤ[X]) (hm : p.Monic)
    (hd : p.natDegree = 3) (hdv : p ∣ (
      ((X - C (a ^ 2)) * (X + C (b ^ 2)) * (X + C (c ^ 2))) ^ 2
      + ((X - C (b ^ 2)) * (X + C (a ^ 2)) * (X + C (c ^ 2))) ^ 2
      - ((X - C (c ^ 2)) * (X + C (a ^ 2)) * (X + C (b ^ 2))) ^ 2)) :
    let S := a^2+b^2
    let T := a^2*b^2
    let U := c^2
    ∃ y z i j r t : ℤ,
      (∃ n : ℕ, r.natAbs = n^2) ∧ (∃ n : ℕ, t.natAbs = n^2) ∧
      y+z=2*(3*U-S) ∧
      i+j+y*z=S^2+4*S*U-14*T+U^2 ∧
      r+t+y*j+z*i=2*(3*S^2*U-S*T-S*U^2-10*T*U) ∧
      y*t+z*r+i*j=S^2*U^2+4*S*T*U+T^2-14*T*U^2 ∧
      i*t+j*r=2*(T*U)*(3*T-S*U) ∧ r*t=(T*U)^2 := by
  let F : ℤ[X] := (
      ((X - C (a ^ 2)) * (X + C (b ^ 2)) * (X + C (c ^ 2))) ^ 2
      + ((X - C (b ^ 2)) * (X + C (a ^ 2)) * (X + C (c ^ 2))) ^ 2
      - ((X - C (c ^ 2)) * (X + C (a ^ 2)) * (X + C (b ^ 2))) ^ 2)
  have hF : F.Monic := by dsimp only [F]; monicity!
  have hdF : F.natDegree = 6 := by dsimp only [F]; compute_degree!
  have hp_sq := factor_square a b c ha hb hc p hm hdv
  obtain ⟨q,hq⟩ := hdv
  change F = p*q at hq
  rw [hq] at hF hdF
  have hqm := hm.of_mul_monic_left hF
  have hq_sq := factor_square a b c ha hb hc q hqm ⟨p,hq.trans (mul_comm _ _)⟩
  rw [natDegree_mul hm.ne_zero hqm.ne_zero, hd] at hdF
  have hqd : q.natDegree = 3 := by omega
  let y := p.coeff 2
  let z := q.coeff 2
  let i := p.coeff 1
  let j := q.coeff 1
  let r := p.coeff 0
  let t := q.coeff 0
  let S := a^2+b^2
  let T := a^2*b^2
  let U := c^2
  have e :
      (X^6 + C (y+z)*X^5 + C (i+j+y*z)*X^4 + C (r+t+y*j+z*i)*X^3
        + C (y*t+z*r+i*j)*X^2 + C (i*t+j*r)*X + C (r*t) : ℤ[X]) =
      X^6 + C (2*(3*U-S))*X^5 + C (S^2+4*S*U-14*T+U^2)*X^4
        + C (2*(3*S^2*U-S*T-S*U^2-10*T*U))*X^3
        + C (S^2*U^2+4*S*T*U+T^2-14*T*U^2)*X^2 + C (2*(T*U)*(3*T-S*U))*X + C ((T*U)^2) := by
    calc
      _ = p*q := by
        conv_rhs => rw [write_cube p hm hd, write_cube q hqm hqd]
        dsimp only [y,z,i,j,r,t]
        simp only [map_add, map_mul]
        ring
      _ = F := hq.symm
      _ = _ := by
        dsimp only [F,S,T,U]
        simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
        ring
  refine ⟨y,z,i,j,r,t,hp_sq,hq_sq,?_,?_,?_,?_,?_,?_⟩
  · have hh := congrArg (fun g : ℤ[X] => g.coeff 5) e
    simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X] at hh
    simpa using hh
  · have hh := congrArg (fun g : ℤ[X] => g.coeff 4) e
    simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X] at hh
    simpa using hh
  · have hh := congrArg (fun g : ℤ[X] => g.coeff 3) e
    simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X] at hh
    simpa using hh
  · have hh := congrArg (fun g : ℤ[X] => g.coeff 2) e
    simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X] at hh
    simpa using hh
  · have hh := congrArg (fun g : ℤ[X] => g.coeff 1) e
    simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X] at hh
    simpa using hh
  · have hh := congrArg (fun g : ℤ[X] => g.coeff 0) e
    simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X] at hh
    simpa using hh

/- For equal constant coefficients, the linear coefficient fixes
the sum of the two X coefficients. Their difference and the difference
of the X² coefficients satisfy a rank-one identity. For positive
constants it gives a rational square root of 10. Negative constants
force a coincidence of parameters. -/
lemma no_ten (x y : ℤ) (hy : y ≠ 0) (h : x^2 = 10*y^2) : False := by
  have hy' : (y:ℚ) ≠ 0 := by exact_mod_cast hy
  have hs : IsSquare ((10:ℕ):ℚ) := by
    refine ⟨(x:ℚ)/y, ?_⟩
    rw [← sq, div_pow, eq_div_iff (by positivity)]
    exact_mod_cast h.symm
  exact (show ¬ IsSquare (10:ℕ) by
    rintro ⟨z,hz⟩
    by_cases hm : z ≤ 3
    · nlinarith
    · have : 4 ≤ z := by omega
      nlinarith) (Rat.isSquare_natCast_iff.mp hs)

lemma balanced_eq (u v r l m n y z i j : ℤ)
    (h5 : y+z=2*u) (hs : i+j=2*v) (h4 : i+j+y*z=l)
    (h3 : r+r+y*j+z*i=2*m) (h2 : y*r+z*r+i*j=n) :
    (u^2+2*v-l)*(v^2+2*u*r-n) - (u*v+r-m)^2 = 0 := by
  have hd : (y-z)^2 = 4*(u^2+2*v-l) := by
    linear_combination (y+z+2*u)*h5 + 4*hs - 4*h4
  have he : (i-j)^2 = 4*(v^2+2*u*r-n) := by
    linear_combination (i+j+2*v)*hs + 4*r*h5 - 4*h2
  have hde : (y-z)*(i-j) = 4*(u*v+r-m) := by
    linear_combination (i+j)*h5 + 2*u*hs - 2*h3
  have hh : (4*(u^2+2*v-l))*(4*(v^2+2*u*r-n)) = (4*(u*v+r-m))^2 := by
    rw [← hd, ← he, ← hde, mul_pow]
  linarith

lemma distinct_constants (S T U m y z i j r : ℤ)
    (hT : T = m^2) (hm : m ≠ 0) (hu : U ≠ 0)
    (hs : S^2 - 4*T ≠ 0) (hr : S*U-T-U^2 ≠ 0)
    (h5 : y+z=2*(3*U-S))
    (h4 : i+j+y*z=S^2+4*S*U-14*T+U^2)
    (h3 : r+r+y*j+z*i=2*(3*S^2*U-S*T-S*U^2-10*T*U))
    (h2 : y*r+z*r+i*j=S^2*U^2+4*S*T*U+T^2-14*T*U^2)
    (h1 : i*r+j*r=2*(T*U)*(3*T-S*U))
    (h0 : r*r=(T*U)^2) : False := by
  have hk : T*U ≠ 0 := mul_ne_zero (by rw [hT]; exact pow_ne_zero _ hm) hu
  rw [← sq] at h0
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h0 with hp | hp
  · have hij : i+j = 2*(3*T-S*U) := by
      apply mul_right_cancel₀ hk
      rw [hp] at h1
      linear_combination h1
    have hb := balanced_eq _ _ _ _ _ _ _ _ _ _ h5 hij h4 h3 h2
    rw [hp] at hb
    let d := (S^2-40*T)*(T+U^2)+S*(S^2+32*T)*U
    have hdisc : d^2 = 160*T*U^2*(S^2-4*T)^2 := by
      apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by norm_num)
      dsimp [d]
      linear_combination -(S^2-40*T) * hb
    have hx : d^2 = 10*(4*m*U*(S^2-4*T))^2 := by rw [hdisc, hT]; ring
    exact no_ten d _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hm) hu) hs) hx
  · have hij : i+j = 2*(-(3*T-S*U)) := by
      apply mul_right_cancel₀ hk
      rw [hp] at h1
      linear_combination -h1
    have hb := balanced_eq _ _ _ _ _ _ _ _ _ _ h5 hij h4 h3 h2
    rw [hp] at hb
    have hall : -16 * (S^2-4*T) * (S*U-T-U^2)^2 = 0 := by
      linear_combination hb
    exact mul_ne_zero (mul_ne_zero (by norm_num) hs) (pow_ne_zero _ hr) hall

/- A separate argument for ab = c². The normalized sextic is reciprocal.
First exclude v² = 3 + r + 1/r for r different from its inverse.
Descend on the reduced denominator of v. It squares to the product
of the absolute numerator and denominator of r. -/
lemma den_le (a b : ℤ) : ((a:ℚ)/b).den ≤ b.natAbs ∨ b = 0 := by
  by_cases h : b = 0
  · exact Or.inr h
  left
  rw [← Rat.divInt_eq_div]
  apply Nat.le_of_dvd (by omega)
  have hd := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd a b)
  simpa using hd

lemma den_coprime (a b : ℤ) (hb : b ≠ 0) (h : IsCoprime a b) :
    ((a:ℚ)/b).den = b.natAbs := by
  rcases lt_or_gt_of_ne hb with hn | hp
  · have eq := Rat.den_div_eq_of_coprime (neg_pos.mpr hn)
      (Int.isCoprime_iff_nat_coprime.mp h.neg_left.neg_right)
    rw [Int.cast_neg,Int.cast_neg,neg_div_neg_eq] at eq
    omega
  · have := Rat.den_div_eq_of_coprime hp (Int.isCoprime_iff_nat_coprime.mp h)
    omega

lemma product_den (v r t : ℚ) (h : r*t=1) (hv : v^2=3+r+t) :
    v.den^2 = r.num.natAbs * r.den := by
  let a := r.num
  let b : ℤ := r.den
  have hb : 0 < b := by dsimp [b]; exact_mod_cast r.den_pos
  have hab : IsCoprime a b := Int.isCoprime_iff_nat_coprime.mpr (by
    simpa only [a,b,Int.natAbs_natCast] using r.reduced)
  have hr : r = (a:ℚ)/b := by simpa [a,b] using (Rat.num_div_den r).symm
  have ha : a ≠ 0 := by
    intro h0
    rw [hr,h0] at h
    norm_num at h
  have ht : t = (b:ℚ)/a := by
    rw [hr,div_mul_eq_mul_div,div_eq_iff (by positivity)] at h
    rw [eq_div_iff (by exact_mod_cast ha), mul_comm]
    simpa using h
  have he : v^2 = ((↑(a^2+3*a*b+b^2 : ℤ) : ℚ) / ↑(a*b : ℤ)) := by
    rw [hv,hr,ht]
    push_cast
    field_simp
    ring
  have hc : IsCoprime (a*b) (a^2+3*a*b+b^2) := by
    apply IsCoprime.mul_left
    · rw [show a^2+3*a*b+b^2=b^2+a*(a+3*b) by ring]
      exact hab.pow_right.add_mul_left_right _
    · rw [show a^2+3*a*b+b^2=a^2+b*(3*a+b) by ring]
      exact hab.symm.pow_right.add_mul_left_right _
  rw [← Rat.den_pow, he, den_coprime _ _ (mul_ne_zero ha hb.ne') hc.symm, Int.natAbs_mul]
  simp [a,b]

lemma coprime_factor_square {a b c : ℕ} (h : a.Coprime b) (eq : a*b=c^2) :
    ∃ k : ℕ, a = k^2 := by
  apply exists_eq_pow_of_mul_eq_pow _ eq
  exact Nat.isUnit_iff.mpr h.gcd_eq_one

/- For positive r, choose the orientation with odd denominator b².
If the numerator of v is c, the integers 2a²+3b² ± 2c are coprime
and multiply to 5b⁴. A square among them gives denominator at most b. -/
lemma square_split (x y b : ℕ) (h : x*y=5*b^2) (hb : (x+y).Coprime b) :
    (∃ m : ℕ, x=m^2) ∨ (∃ m : ℕ, y=m^2) := by
  have hp : Nat.Prime 5 := by decide
  have hc : x.Coprime y := by
    apply Nat.coprime_of_dvd
    intro p pr hx hy
    have hpb := hb.of_dvd_left (dvd_add hx hy)
    have hh : p^2 ∣ 5*b^2 := by rw [← h,sq]; exact mul_dvd_mul hx hy
    have hf := ((hpb.pow_left 2).pow_right 2).dvd_of_dvd_mul_right hh
    have ht := pr.two_le
    rcases (Nat.dvd_prime hp).mp hf with ha|ha
    · nlinarith
    · by_cases hi : p ≤ 2
      · nlinarith
      · have : 3 ≤ p := by omega
        nlinarith
  have h5 : 5 ∣ x*y := by rw [h]; exact dvd_mul_right _ _
  rcases hp.dvd_mul.mp h5 with h5|h5
  · obtain ⟨z,rfl⟩ := h5
    right
    apply coprime_factor_square (hc.symm.of_dvd_right (dvd_mul_left z 5)) (c:=b)
    nlinarith
  · obtain ⟨z,rfl⟩ := h5
    left
    apply coprime_factor_square (hc.of_dvd_right (dvd_mul_left z 5)) (c:=b)
    nlinarith

set_option maxHeartbeats 600000 in
lemma smaller_square (a b : ℕ) (c : ℤ) (ha : 0 < a) (hb : 0 < b)
    (ho : Odd b) (hp : (a^2).Coprime (b^2))
    (hc : c^2=(a:ℤ)^4+3*a^2*b^2+(b:ℤ)^4) :
    1 < a ∧ ∃ d m : ℤ, d^2=c^2 ∧ m ≠ 0 ∧ m^2=2*(a:ℤ)^2+3*b^2+2*d := by
  let x := 2*(a:ℤ)^2+3*b^2+2*c
  let y := 2*(a:ℤ)^2+3*b^2-2*c
  have hx : x*y=5*((b:ℤ)^2)^2 := by dsimp [x,y]; linear_combination -4*hc
  have hs : x+y=4*(a:ℤ)^2+6*b^2 := by dsimp [x,y]; ring
  have hpos : 0 < x*y := by rw [hx]; positivity
  have hboth : 0 < x ∧ 0 < y := by
    rcases mul_pos_iff.mp hpos with h|h
    · exact h
    · nlinarith
  have xcast := Int.natAbs_of_nonneg hboth.1.le
  have ycast := Int.natAbs_of_nonneg hboth.2.le
  have hp' : x.natAbs*y.natAbs=5*(b^2)^2 := by
    have hxy := congrArg Int.natAbs hx
    simpa [Int.natAbs_mul,Int.natAbs_pow] using hxy
  have hsum : x.natAbs+y.natAbs=4*a^2+6*b^2 := by
    apply Nat.cast_injective (R:=ℤ)
    push_cast
    rw [abs_of_pos hboth.1,abs_of_pos hboth.2]
    exact hs
  have hco : (x.natAbs+y.natAbs).Coprime (b^2) := by
    rw [hsum,Nat.coprime_add_mul_right_left]
    have h4 : Nat.Coprime 4 (b^2) := ((Nat.coprime_two_left.mpr ho).pow_left 2).pow_right 2
    exact h4.mul_left hp
  constructor
  · by_contra! he
    have he1 : a = 1 := by omega
    rw [he1] at hc
    push_cast at hc
    have hb' : 0 < (b:ℤ) := by exact_mod_cast hb
    have hcomp : ((b:ℤ)^2+1)^2 < c^2 ∧ c^2 < ((b:ℤ)^2+2)^2 := by
      constructor <;> nlinarith only [hc,hb']
    have hh : |c| ≤ (b:ℤ)^2+1 ∨ (b:ℤ)^2+2 ≤ |c| := by omega
    rw [← sq_abs c] at hcomp
    rcases hh with hh|hh
    · exact (not_lt_of_ge (pow_le_pow_left₀ (abs_nonneg c) hh 2)) hcomp.1
    · exact (not_lt_of_ge (pow_le_pow_left₀ (by positivity) hh 2)) hcomp.2
  · rcases square_split _ _ _ hp' hco with ⟨n,hn⟩|⟨n,hn⟩
    · rw [hn, Nat.cast_pow] at xcast
      exact ⟨c,n,rfl,by intro h0; rw [h0] at xcast; nlinarith only [xcast,hboth.1],xcast⟩
    · rw [hn, Nat.cast_pow] at ycast
      refine ⟨-c,n,by ring,by intro h0; rw [h0] at ycast; nlinarith only [ycast,hboth.2],?_⟩
      rw [ycast]
      dsimp [y]
      ring

lemma lower_positive (v r t : ℚ) (h : r*t=1)
    (hv : v^2=3+r+t) (hn : 0 < r.num) (ho : Odd r.den) :
    ∃ w x y : ℚ, w.den < v.den ∧ x*y=1 ∧ x ≠ y ∧ w^2=3+x+y := by
  have hp := product_den v r t h hv
  obtain ⟨a,ha⟩ := coprime_factor_square r.reduced hp.symm
  obtain ⟨b,hb⟩ := coprime_factor_square r.reduced.symm
    ((mul_comm r.den r.num.natAbs).trans hp.symm)
  have ha0 : 0 < a := Nat.pos_of_ne_zero (by intro h0; rw [h0,zero_pow (by decide : 2 ≠ 0)] at ha; omega)
  have hb0 : 0 < b := Nat.pos_of_ne_zero (by
    intro h0
    have hh := r.den_pos
    rw [h0,zero_pow (by decide : 2 ≠ 0)] at hb
    omega)
  have hden : v.den = a*b := by
    rw [ha,hb,← mul_pow] at hp
    exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hp
  have hnum : r.num = (a:ℤ)^2 := by
    rw [← Int.natAbs_of_nonneg hn.le,ha,Nat.cast_pow]
  have hr : r = (a:ℚ)^2/(b:ℚ)^2 := by
    calc
      _ = (r.num:ℚ)/r.den := (Rat.num_div_den r).symm
      _ = _ := by rw [hnum,hb]; push_cast; rfl
  have ht : t = (b:ℚ)^2/(a:ℚ)^2 := by
    rw [hr,div_mul_eq_mul_div,div_eq_iff (by positivity)] at h
    rw [eq_div_iff (by positivity)]
    linarith
  have hc : v.num^2=(a:ℤ)^4+3*a^2*b^2+(b:ℤ)^4 := by
    have hh : (v.num:ℚ)^2=(a:ℚ)^4+3*a^2*b^2+(b:ℚ)^4 := by
      rw [← v.den_mul_eq_num, hden, mul_pow, hv, hr, ht]
      push_cast
      field_simp
      ring
    exact_mod_cast hh
  have ho' : Odd b := Nat.coprime_two_left.mp
    ((Nat.coprime_two_left.mpr ho).of_dvd_right (by rw [hb]; exact dvd_pow_self _ (by decide)))
  obtain ⟨ha1,d,m,hd,hm,hm2⟩ := smaller_square a b v.num ha0 hb0 ho'
    (by rw [← ha,← hb]; exact r.reduced) hc
  have hd' : (d:ℚ)^2=(a:ℚ)^4+3*a^2*b^2+(b:ℚ)^4 := by exact_mod_cast hd.trans hc
  have hm' : (m:ℚ)^2=2*(a:ℚ)^2+3*b^2+2*d := by exact_mod_cast hm2
  refine ⟨(m:ℚ)/b, ((a:ℚ)^2+d+a*m)/(b:ℚ)^2, ((a:ℚ)^2+d-a*m)/(b:ℚ)^2, ?_, ?_, ?_, ?_⟩
  · have hh := (den_le m (b:ℤ)).resolve_right (by positivity)
    rw [Int.cast_natCast, Int.natAbs_natCast] at hh
    rw [hden]
    exact hh.trans_lt (by simpa using (Nat.mul_lt_mul_of_pos_right ha1 hb0))
  · field_simp
    linear_combination hd' - (a:ℚ)^2*hm'
  · intro he
    have hh := (div_left_inj' (show (b:ℚ)^2 ≠ 0 by positivity)).mp he
    have h0 : (a:ℚ)*m = 0 := by linarith
    exact mul_ne_zero (by positivity) (by exact_mod_cast hm) h0
  · field_simp
    linear_combination hm'

/- If r = -a/b, replace v by (a+b)/(a-b). Its denominator is at most
the absolute difference, strictly below the old denominator. -/
lemma lower_negative (v r t : ℚ) (h : r*t=1) (hne : r ≠ t)
    (hv : v^2=3+r+t) (hn : r.num < 0) :
    ∃ w x y : ℚ, w.den < v.den ∧ x*y=1 ∧ x ≠ y ∧ w^2=3+x+y := by
  let a : ℤ := -r.num
  let b : ℤ := r.den
  have ha : 0 < a := by dsimp [a]; omega
  have hb : 0 < b := by dsimp [b]; exact_mod_cast r.den_pos
  have hp : (v.den:ℤ)^2=a*b := by
    have hx : (r.num.natAbs:ℤ)=a := by dsimp [a]; omega
    dsimp only [b]
    rw [← Nat.cast_pow, product_den v r t h hv, Nat.cast_mul, hx]
  have hr : r = -(a:ℚ)/b  := by simpa [a,b] using (Rat.num_div_den r).symm
  have ht : t = -(b:ℚ)/a := by
    rw [hr,div_mul_eq_mul_div,div_eq_iff (by positivity)] at h
    rw [eq_div_iff (by positivity)]
    linarith
  have hab : a-b ≠ 0 := by
    intro h'
    apply hne
    rw [hr,ht,sub_eq_zero.mp h']
  have h0 : v ≠ 0 := by
    intro hz
    rw [hz] at hp
    norm_num at hp
    have : a = b := by
      by_contra hd
      rcases lt_or_gt_of_ne hd with hd|hd <;> nlinarith
    exact hab (sub_eq_zero.mpr this)
  have eq : (1-v^2)*((a:ℚ)*b)=((a:ℚ)-b)^2 := by
    rw [hv,hr,ht]
    field_simp
    ring
  have hdq : (a:ℚ)-b ≠ 0 := by exact_mod_cast hab
  have hd : 0 < 1-v^2 := pos_of_mul_pos_left (eq.symm ▸ sq_pos_of_ne_zero hdq) (by positivity)
  have hp1 : 1+v ≠ 0 := by intro hg; nlinarith
  have hm1 : 1-v ≠ 0 := by intro hg; nlinarith
  refine ⟨(↑(a+b:ℤ):ℚ)/↑(a-b:ℤ), (1-v)/(1+v), (1+v)/(1-v), ?_, ?_, ?_, ?_⟩
  · apply lt_of_le_of_lt ((den_le (a+b) (a-b)).resolve_right hab)
    have hlt : ((a:ℚ)-b)^2 < (a:ℚ)*b := by
      rw [← eq]
      nlinarith [mul_pos (sq_pos_of_ne_zero h0) (show 0 < (a:ℚ)*b by positivity)]
    have hlt' : (a-b)^2 < (v.den:ℤ)^2 := by
      rw [hp]
      exact_mod_cast hlt
    have hs : ((a-b).natAbs:ℤ)^2 < (v.den:ℤ)^2 := by rwa [Int.natCast_natAbs,sq_abs]
    exact_mod_cast (show ((a-b).natAbs:ℤ) < v.den by nlinarith)
  · field_simp
  · intro he
    rw [div_eq_div_iff hp1 hm1] at he
    apply h0
    linarith
  · push_cast
    have aux : 3+(1-v)/(1+v)+(1+v)/(1-v) = 1+4/(1-v^2) := by
      field_simp
      ring
    rw [aux]
    field_simp
    linear_combination 4*eq

lemma descent (v r t : ℚ) (h : r*t=1) (hne : r ≠ t)
    (hv : v^2=3+r+t) : False := by
  induction hd : v.den using Nat.strong_induction_on generalizing v r t with
  | h n ih =>
    have step (x y : ℚ) (he : x*y=1) (hxy : x ≠ y) (hf : v^2=3+x+y)
        (ho : Odd x.den) : False := by
      have hn : x.num ≠ 0 := by
        intro hnum
        have h0 := x.num_div_den
        rw [hnum] at h0
        simp only [Int.cast_zero, zero_div] at h0
        exact (left_ne_zero_of_mul_eq_one he) h0.symm
      obtain ⟨w,u,z,hw,hp,hu,hg⟩ := (lt_or_gt_of_ne hn).elim
        (fun h₁ => lower_negative v x y he hxy hf h₁)
        (fun h₂ => lower_positive v x y he hf h₂ ho)
      exact ih w.den (hw.trans_eq hd) w u z hp hu hg rfl
    by_cases ho : Odd r.den
    · exact step r t h hne hv ho
    have hd2 : 2 ∣ r.den := by rw [Nat.odd_iff] at ho; omega
    have ht : t = r⁻¹ := by
      apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h)
      rw [h, mul_inv_cancel₀ (left_ne_zero_of_mul_eq_one h)]
    have hot : Odd t.den := by
      rw [ht, Rat.den_inv_of_ne_zero (left_ne_zero_of_mul_eq_one h), ← Nat.coprime_two_right]
      exact r.reduced.of_dvd_right hd2
    exact step t r ((mul_comm t r).trans h) hne.symm (by linarith) hot

/- For reciprocal cubics the values at 1 and -1 would make 2 a
rational square. Otherwise the first factor vanishes at the negative
of its constant term. Use the trace x of this root and its inverse,
then complete the square in the normalized parameter s. -/
lemma reciprocity_test (s d y z i j r t : ℚ)
    (hd : d^2 = s^2-4) (hd0 : d ≠ 0)
    (hne : r ≠ t)
    (h5 : y+z=2*(3-s))
    (h4 : i+j+y*z=s^2+4*s-13)
    (h3 : r+t+y*j+z*i=2*(3*s^2-2*s-10))
    (h2 : y*t+z*r+i*j=s^2+4*s-13)
    (h1 : i*t+j*r=2*(3-s)) (h0 : r*t=1) :
    ∃ v : ℚ, v^2 = 3+r+t := by
  let p := fun x : ℚ => x^3 + y*x^2 + i*x + r
  let q := fun x : ℚ => x^3 + z*x^2 + j*x + t
  have mul (x : ℚ) : p x * q x =
      x^6 + 2*(3-s)*(x^5+x) + (s^2+4*s-13)*(x^4+x^2) +
        2*(3*s^2-2*s-10)*x^3 + 1 := by
    dsimp only [p,q]
    linear_combination x^5*h5 + x^4*h4 + x^3*h3 + x^2*h2 + x*h1 + h0
  have hr : r ≠ 0 := left_ne_zero_of_mul_eq_one h0
  have step : (i-r*z)*(i-r*y-1+r^2)=0 := by
    linear_combination r^2*(h4-h2) + (i-1)*r*(h1-h5) + (-i^2+i+r*y)*h0
  rcases mul_eq_zero.mp step with he | he
  · have hj : j-t*y = 0 := by
      linear_combination t*(h1-h5) - t^2*he + (-j-t*z)*h0
    have hplus : q 1 = t*p 1 := by
      dsimp only [p,q]
      linear_combination hj-t*he-(z+1)*h0
    have hminus : q (-1) = -t*p (-1) := by
      dsimp only [p,q]
      linear_combination -hj-t*he+(1-z)*h0
    have evplus := mul 1
    have evminus := mul (-1)
    rw [hplus] at evplus
    rw [hminus] at evminus
    have hP : t*(p 1)^2 = 8*d^2 := by linear_combination evplus-8*hd
    have hM : t*(p (-1))^2 = 4*(s-2)^2 := by linear_combination -evminus
    have hs : s-2 ≠ 0 := by
      intro h
      have : d^2 = 0 := by rw [hd, sub_eq_zero.mp h]; norm_num
      exact pow_ne_zero _ hd0 this
    have htwo : IsSquare ((2:ℕ) : ℚ) := by
      refine ⟨(t*p 1*p (-1))/(4*d*(s-2)), ?_⟩
      have hn : 4*d*(s-2) ≠ 0 := by positivity
      rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 hn)]
      norm_num
      linear_combination -(t*(p (-1))^2)*hP - (8*d^2)*hM
    exact False.elim ((show ¬IsSquare (2:ℕ) from Nat.prime_two.prime.not_isSquare)
      (Rat.isSquare_natCast_iff.mp htwo))
  · have hp : p (-r)=0 := by
      dsimp [p]
      linear_combination -r*he
    let x := -r-t
    have ht : t = 1/r := by rw [eq_div_iff hr, mul_comm, h0]
    have hf := mul (-r)
    rw [hp,zero_mul] at hf
    have hpoly : s^2*(x+6) + s*(-2*x^2+4*x) + x^3+6*x^2-16*x-32 = 0 := by
      dsimp [x]
      rw [ht]
      field_simp
      linear_combination hf
    have hx : x+2 ≠ 0 := by
      intro h
      dsimp [x] at h
      apply hne
      have : (r-t)^2=0 := by linear_combination -(r+t+2)*h-4*h0
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
    refine ⟨((x+6)*s-x*(x-2))/(4*(x+2)), ?_⟩
    rw [div_pow, div_eq_iff (by positivity)]
    have hw : 3 + r + t = 3-x := by dsimp [x]; ring
    rw [hw]
    linear_combination (x+6)*hpoly

lemma reciprocal_case (S U d y z i j r t : ℤ)
    (hu : U ≠ 0) (hd : d^2 = S^2-4*U^2) (hd0 : d ≠ 0) (hne : r ≠ t)
    (h5 : y+z=2*(3*U-S))
    (h4 : i+j+y*z=S^2+4*S*U-14*U^2+U^2)
    (h3 : r+t+y*j+z*i=2*(3*S^2*U-S*U^2-S*U^2-10*U^2*U))
    (h2 : y*t+z*r+i*j=S^2*U^2+4*S*U^2*U+(U^2)^2-14*U^2*U^2)
    (h1 : i*t+j*r=2*(U^2*U)*(3*U^2-S*U))
    (h0 : r*t=(U^2*U)^2) : False := by
  have hu' : (U:ℚ) ≠ 0 := by exact_mod_cast hu
  have hrt : (r:ℚ)/U^3 * ((t:ℚ)/U^3) = 1 := by
    have e : (r:ℚ)*t=((U:ℚ)^2*U)^2 := by exact_mod_cast h0
    field_simp
    linear_combination e
  have hne' : (r:ℚ)/U^3 ≠ (t:ℚ)/U^3 := by
    intro h
    have := (div_left_inj' (show (U:ℚ)^3 ≠ 0 by positivity)).mp h
    exact hne (by exact_mod_cast this)
  have ht := reciprocity_test ((S:ℚ)/U) ((d:ℚ)/U) ((y:ℚ)/U) ((z:ℚ)/U)
    ((i:ℚ)/U^2) ((j:ℚ)/U^2) ((r:ℚ)/U^3) ((t:ℚ)/U^3)
  have hdx : ((d:ℚ)/U)^2=((S:ℚ)/U)^2-4 := by
    field_simp
    rw [mul_comm _ (4:ℚ)]
    exact_mod_cast hd
  have hdz : (d:ℚ)/U ≠ 0 := div_ne_zero (by exact_mod_cast hd0) hu'
  suffices ∃ v : ℚ, v^2=3+(r:ℚ)/U^3+(t:ℚ)/U^3 by
    obtain ⟨v,hv⟩ := this
    exact descent _ _ _ hrt hne' hv
  refine ht hdx hdz hne' ?_ ?_ ?_ ?_ ?_ hrt
  · have e : (y:ℚ)+z=2*(3*(U:ℚ)-S) := by exact_mod_cast h5
    field_simp
    linear_combination e
  · have e : (i:ℚ)+j+y*z=(S:ℚ)^2+4*S*U-14*U^2+U^2 := by exact_mod_cast h4
    field_simp
    linear_combination e
  · have e : (r:ℚ)+t+y*j+z*i=2*(3*(S:ℚ)^2*U-S*U^2-S*U^2-10*U^2*U) := by exact_mod_cast h3
    field_simp
    linear_combination e
  · have e : (y:ℚ)*t+z*r+i*j=(S:ℚ)^2*U^2+4*S*U^2*U+(U^2)^2-14*U^2*U^2 := by
      exact_mod_cast h2
    field_simp
    linear_combination e
  · have e : (i:ℚ)*t+j*r=2*((U:ℚ)^2*U)*(3*U^2-S*U) := by exact_mod_cast h1
    field_simp
    linear_combination e

/- For the remaining triples take x to be half the difference of the
two X² coefficients. Eliminate the X coefficients to get one cubic
and one quartic in x. Cancel their leading terms, then shift and
cancel twice more. The three remaining quadratics vanish on the same
vector (x²,x,1), so their coefficient determinant vanishes. -/
lemma three_rows (l m n u v w a b c x : ℤ)
    (h : l*x^2+m*x+n=0) (h' : u*x^2+v*x+w=0) (h'' : a*x^2+b*x+c=0) :
    l*(v*c-b*w)-m*(u*c-a*w)+n*(u*b-a*v)=0 := by
  linear_combination (u*b-a*v)*h + (a*m-l*b)*h' + (l*v-u*m)*h''

lemma next_row (A B C D l m n x : ℤ)
    (hf : A*x^3+B*x^2+C*x+D=0) (h : l*x^2+m*x+n=0) :
    (A*m-l*B)*x^2+(A*n-l*C)*x+(-l*D)=0 := by
  linear_combination A*x*h-l*hf

lemma det_zero (A B C D E G H J x : ℤ)
    (hf : A*x^3+B*x^2+C*x+D=0)
    (hg : E*x^4+G*x^2+H*x+J=0) :
    let l := A^2*G-E*A*C+E*B^2
    let m := A^2*H-E*A*D+E*B*C
    let n := A^2*J+E*B*D
    let l' := A*m-l*B
    let m' := A*n-l*C
    let n' := -l*D
    let l'' := A*m'-l'*B
    let m'' := A*n'-l'*C
    let n'' := -l'*D
    l*(m'*n''-m''*n')-m*(l'*n''-l''*n')+n*(l'*m''-l''*m')=0 := by
  intro l m n u v w a b c
  have h : l*x^2+m*x+n=0 := by
    dsimp only [l,m,n]
    linear_combination A^2*hg+(E*B-E*A*x)*hf
  have h' : u*x^2+v*x+w=0 := next_row _ _ _ _ _ _ _ _ hf h
  have h'' : a*x^2+b*x+c=0 := next_row _ _ _ _ _ _ _ _ hf h'
  exact three_rows _ _ _ _ _ _ _ _ _ _ h h' h''

lemma collapse (u q R h N r t y z i j : ℤ)
    (h5 : y+z=2*u) (h4 : i+j+y*z=q+u^2)
    (h3 : r+t+y*j+z*i=2*R)
    (h2 : y*t+z*r+i*j=h) (h1 : i*t+j*r=2*N) :
    let w := r+t
    let f := r-t
    let A := w
    let B := -u*f
    let C := w*q-4*N
    let D := -(w+u*q-2*R)*f
    let E := f^2-w^2
    let G := 2*q*f^2-2*w*C
    let H := -4*f^3
    let J := f^2*(q^2+4*u*w-4*h)-C^2
    let l := A^2*G-E*A*C+E*B^2
    let m := A^2*H-E*A*D+E*B*C
    let n := A^2*J+E*B*D
    let l' := A*m-l*B
    let m' := A*n-l*C
    let n' := -l*D
    let l'' := A*m'-l'*B
    let m'' := A*n'-l'*C
    let n'' := -l'*D
    l*(m'*n''-m''*n')-m*(l'*n''-l''*n')+n*(l'*m''-l''*m')=0 := by
  intro w f A B C D E G H J
  let x := y-u
  let e := i-j
  have hy : y = u+x := by dsimp [x]; ring
  have hz : z = u-x := by dsimp [x]; omega
  rw [hy,hz] at h4 h3 h2
  have hv : i+j = q+x^2 := by linear_combination h4
  have hd : x*e = w+u*(q+x^2)-2*R := by
    dsimp only [w,e]
    linear_combination u*hv-h3
  have he : f*e = w*(q+x^2)-4*N := by
    dsimp only [w,e,f]
    linear_combination (r+t)*hv - 2*h1
  have he2 : e^2 = (q+x^2)^2+4*u*w-4*x*f-4*h := by
    dsimp only [w,e,f]
    linear_combination (i+j+q+x^2)*hv - 4*h2
  have hc : A*x^3+B*x^2+C*x+D=0 := by
    dsimp only [A,B,C,D]
    linear_combination f*hd-x*he
  have hq : E*x^4+G*x^2+H*x+J=0 := by
    dsimp only [E,G,H,J,C]
    linear_combination (f*e+w*(q+x^2)-4*N)*he - f^2*he2
  exact det_zero A B C D E G H J x hc hq

lemma sign_pair (r t K : ℤ) (hk : 0 < K) (hprod : r*t=K^2) (hne : r ≠ t)
    (hr : ∃ m : ℕ, r.natAbs=m^2) (ht : ∃ n : ℕ, t.natAbs=n^2) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ x*y=K ∧ x ≠ y ∧
      ((r=x^2 ∧ t=y^2) ∨ (r= -x^2 ∧ t= -y^2)) := by
  obtain ⟨x,hx⟩ := hr
  obtain ⟨y,hy⟩ := ht
  have hx' : |r| = (x:ℤ)^2 := by rw [← Int.natCast_natAbs,hx,Nat.cast_pow]
  have hy' : |t| = (y:ℤ)^2 := by rw [← Int.natCast_natAbs,hy,Nat.cast_pow]
  have hs : ((x:ℤ)*y)^2 = K^2 := by rw [mul_pow,← hx',← hy',← abs_mul,hprod,abs_of_nonneg (sq_nonneg _)]
  have he := (pow_left_inj₀ (show 0 ≤ (x:ℤ)*y by positivity) hk.le (by decide : 2 ≠ 0)).mp hs
  have hp : 0 < (x:ℤ)*y := he.symm ▸ hk
  have hx0 : 0 < (x:ℤ) := pos_of_mul_pos_left hp (by positivity)
  have hy0 : 0 < (y:ℤ) := pos_of_mul_pos_right hp (by positivity)
  have hp' : 0 < r*t := by rw [hprod]; positivity
  have hsg : (r=(x:ℤ)^2 ∧ t=(y:ℤ)^2) ∨ (r= -(x:ℤ)^2 ∧ t= -(y:ℤ)^2) := by
    rcases mul_pos_iff.mp hp' with h|h
    · left
      rw [← hx',← hy',abs_of_pos h.1,abs_of_pos h.2]
      exact ⟨rfl,rfl⟩
    · right
      rw [← hx',← hy',abs_of_neg h.1,abs_of_neg h.2,neg_neg,neg_neg]
      exact ⟨rfl,rfl⟩
  refine ⟨x,y,hx0,hy0,he,?_,hsg⟩
  intro hh
  rw [hh] at hsg
  rcases hsg with h|h <;> exact hne (h.1.trans h.2.symm)

/- If the constants coincide modulo d the rank-one identity still holds
modulo d after clearing the two factors of the common constant.
Apply this both at the sum and at the difference of the square roots. -/

lemma boundary_identity {A : Type} [CommRing A] (u v k l m n y z i j : A)
    (h5 : y+z=2*u) (hs : k*(i+j)=2*k*v) (h4 : i+j+y*z=l)
    (h3 : k+k+y*j+z*i=2*m) (h2 : y*k+z*k+i*j=n) :
    16*k^2*((u^2+2*v-l)*(v^2+2*u*k-n) - (u*v+k-m)^2) = 0 := by
  have hd : k*(y-z)^2 = 4*k*(u^2+2*v-l) := by
    linear_combination k*(y+z+2*u)*h5 + 4*hs - 4*k*h4
  have he : k*(i-j)^2 = 4*k*(v^2+2*u*k-n) := by
    linear_combination (i+j+2*v)*hs + 4*k^2*h5 - 4*k*h2
  have hde : k*(y-z)*(i-j) = 4*k*(u*v+k-m) := by
    linear_combination k*(i+j)*h5 + 2*u*hs - 2*k*h3
  calc
    _ = 4*k*(u^2+2*v-l) * (4*k*(v^2+2*u*k-n)) - (4*k*(u*v+k-m))^2 := by ring
    _ = 0 := by rw [← hd, ← he, ← hde]; ring

lemma mod_zero (d x : ℤ) : (x : ZMod d.natAbs) = 0 ↔ d ∣ x := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.natAbs_dvd_natAbs (a:=d),
    ← Int.natAbs_dvd_natAbs (a:=↑d.natAbs)]
  simp

lemma forced_boundary (d u v k l m n y z i j r t : ℤ)
    (hr : d ∣ r-k) (ht : d ∣ t-k)
    (h5 : y+z=2*u) (h4 : i+j+y*z=l)
    (h3 : r+t+y*j+z*i=2*m) (h2 : y*t+z*r+i*j=n) (h1 : i*t+j*r=2*k*v) :
    d ∣ 16*k^2*((u^2+2*v-l)*(v^2+2*u*k-n) - (u*v+k-m)^2) := by
  have eq (a : ℤ) (h : d ∣ a-k) : (a:ZMod d.natAbs) = (k:ZMod d.natAbs) := by
    have hh := (mod_zero d (a-k)).mpr h
    rw [Int.cast_sub] at hh
    exact sub_eq_zero.mp hh
  have h1' := congrArg (fun x : ℤ => (x:ZMod d.natAbs)) h1
  have h2' := congrArg (fun x : ℤ => (x:ZMod d.natAbs)) h2
  have h3' := congrArg (fun x : ℤ => (x:ZMod d.natAbs)) h3
  have h4' := congrArg (fun x : ℤ => (x:ZMod d.natAbs)) h4
  have h5' := congrArg (fun x : ℤ => (x:ZMod d.natAbs)) h5
  apply (mod_zero d _).mp
  push_cast at h1' h2' h3' h4' h5' ⊢
  rw [eq r hr,eq t ht] at h1' h2' h3'
  exact boundary_identity (u:ZMod d.natAbs) v k l m n y z i j h5'
    (by rw [mul_add,mul_comm (k:ZMod d.natAbs) i,mul_comm (k:ZMod d.natAbs) j]; exact h1') h4' h3' h2'

/-- Nonvanishing on pairs of distinct positive square constants.
For each triple the only search variable is a divisor x of (abc)². -/
def H1 : Prop :=
  ∀ a b c : ℤ, gcd a (gcd b c) = 1 → 0 < a → 0 < b → 0 < c →
    a ≠ b → b ≠ c → c ≠ a → b*c ≠ a^2 → a*c ≠ b^2 → a*b ≠ c^2 →
    ∀ x y : ℤ, 0 < x → 0 < y → x*y = a^2*b^2*c^2 → x ≠ y →
    let r := x^2
    let t := y^2
    let S := a^2+b^2
    let T := a^2*b^2
    let U := c^2
    let u := 3*U-S
    let q := S^2+4*S*U-14*T+U^2-u^2
    let R := 3*S^2*U-S*T-S*U^2-10*T*U
    let h := S^2*U^2+4*S*T*U+T^2-14*T*U^2
    let N := T*U*(3*T-S*U)
    let K := T*U
    let Y := 3*T-S*U
    let l := S^2+4*S*U-14*T+U^2
    let g := fun k v : ℤ =>
      16*k^2*((u^2+2*v-l)*(v^2+2*u*k-h)-(u*v+k-R)^2)
    x-y ∣ g K Y → x+y ∣ g (-K) (-Y) →
    let w := r+t
    let f := r-t
    let A := w
    let B := -u*f
    let C := w*q-4*N
    let D := -(w+u*q-2*R)*f
    let E := f^2-w^2
    let G := 2*q*f^2-2*w*C
    let H := -4*f^3
    let J := f^2*(q^2+4*u*w-4*h)-C^2
    let l := A^2*G-E*A*C+E*B^2
    let m := A^2*H-E*A*D+E*B*C
    let n := A^2*J+E*B*D
    let l' := A*m-l*B
    let m' := A*n-l*C
    let n' := -l*D
    let l'' := A*m'-l'*B
    let m'' := A*n'-l'*C
    let n'' := -l'*D
    l*(m'*n''-m''*n')-m*(l'*n''-l''*n')+n*(l'*m''-l''*m') ≠ 0

/-- Nonvanishing on pairs of distinct negative square constants.
The reciprocal family and equal constants have already been removed. -/
def H2 : Prop :=
  ∀ a b c : ℤ, gcd a (gcd b c) = 1 → 0 < a → 0 < b → 0 < c →
    a ≠ b → b ≠ c → c ≠ a → b*c ≠ a^2 → a*c ≠ b^2 → a*b ≠ c^2 →
    ∀ x y : ℤ, 0 < x → 0 < y → x*y = a^2*b^2*c^2 → x ≠ y →
    let r := -x^2
    let t := -y^2
    let S := a^2+b^2
    let T := a^2*b^2
    let U := c^2
    let u := 3*U-S
    let q := S^2+4*S*U-14*T+U^2-u^2
    let R := 3*S^2*U-S*T-S*U^2-10*T*U
    let h := S^2*U^2+4*S*T*U+T^2-14*T*U^2
    let N := T*U*(3*T-S*U)
    let K := T*U
    let Y := 3*T-S*U
    let l := S^2+4*S*U-14*T+U^2
    let g := fun k v : ℤ =>
      16*k^2*((u^2+2*v-l)*(v^2+2*u*k-h)-(u*v+k-R)^2)
    x-y ∣ g (-K) (-Y) → x+y ∣ g K Y →
    let w := r+t
    let f := r-t
    let A := w
    let B := -u*f
    let C := w*q-4*N
    let D := -(w+u*q-2*R)*f
    let E := f^2-w^2
    let G := 2*q*f^2-2*w*C
    let H := -4*f^3
    let J := f^2*(q^2+4*u*w-4*h)-C^2
    let l := A^2*G-E*A*C+E*B^2
    let m := A^2*H-E*A*D+E*B*C
    let n := A^2*J+E*B*D
    let l' := A*m-l*B
    let m' := A*n-l*C
    let n' := -l*D
    let l'' := A*m'-l'*B
    let m'' := A*n'-l'*C
    let n'' := -l'*D
    l*(m'*n''-m''*n')-m*(l'*n''-l''*n')+n*(l'*m''-l''*m') ≠ 0


set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_EulerBrick_cuboidThree_R1_H3_R1.H2 := by
  intro hp hn a b c _ hg ha hb hc hab hbc hca hA hB p hm hd hdv
  obtain ⟨y,z,i,j,r,t,hr,ht,h5,h4,h3,h2,h1,h0⟩ :=
    coefficient_system a b c ha hb hc p hm hd hdv
  let S := a^2+b^2
  let T := a^2*b^2
  let U := c^2
  let K := T*U
  let d := a^2-b^2
  have hU : U ≠ 0 := by dsimp [U]; positivity
  have hK : 0 < K := by dsimp [K,T,U]; positivity
  have hd0 : d ≠ 0 := sub_ne_zero.mpr
    (mt (pow_left_inj₀ ha.le hb.le (by decide : 2 ≠ 0)).mp hab)
  have hdS : d^2=S^2-4*T := by dsimp [S,T,d]; ring
  have hs : S^2-4*T ≠ 0 := hdS ▸ pow_ne_zero 2 hd0
  have hgap : S*U-T-U^2 ≠ 0 := by
    rw [show S*U-T-U^2 = (a^2-c^2)*(c^2-b^2) by dsimp [S,T,U]; ring]
    exact mul_ne_zero
      (sub_ne_zero.mpr (mt (pow_left_inj₀ ha.le hc.le (by decide : 2 ≠ 0)).mp hca.symm))
      (sub_ne_zero.mpr (mt (pow_left_inj₀ hc.le hb.le (by decide : 2 ≠ 0)).mp hbc.symm))
  have hne : r ≠ t := by
    intro e
    subst t
    exact distinct_constants S T U (a*b) y z i j r (mul_pow a b 2).symm
      (by positivity) hU hs hgap h5 h4 h3 h2 h1 h0
  have hC : a*b ≠ c^2 := by
    intro e
    have he : a^2*b^2=U^2 := by rw [← mul_pow, e]
    have hds : d^2 = S^2-4*U^2 := by rw [hdS]; dsimp only [T]; rw [he]
    rw [he] at h4 h3 h2 h1 h0
    exact reciprocal_case S U d y z i j r t hU hds hd0 hne h5 h4 h3 h2 h1 h0
  let u := 3*U-S
  let q := S^2+4*S*U-14*T+U^2-u^2
  let R := 3*S^2*U-S*T-S*U^2-10*T*U
  let M := S^2*U^2+4*S*T*U+T^2-14*T*U^2
  let N := T*U*(3*T-S*U)
  have h4' : i+j+y*z=q+u^2 := by dsimp only [q]; rw [sub_add_cancel]; exact h4
  have h1' : i*t+j*r=2*N := by dsimp only [N,S,T,U]; rw [← mul_assoc]; exact h1
  have det := collapse u q R M N r t y z i j h5 h4' h3 h2 h1'
  let Y := 3*T-S*U
  let L := S^2+4*S*U-14*T+U^2
  let g := fun k v : ℤ => 16*k^2*((u^2+2*v-L)*(v^2+2*u*k-M)-(u*v+k-R)^2)
  have plus (m : ℤ) (h₁ : m ∣ r-K) (h₂ : m ∣ t-K) : m ∣ g K Y :=
    forced_boundary m u Y K L R M y z i j r t h₁ h₂ h5 h4 h3 h2 h1
  have minus (m : ℤ) (h₁ : m ∣ r-(-K)) (h₂ : m ∣ t-(-K)) : m ∣ g (-K) (-Y) :=
    forced_boundary m u (-Y) (-K) L R M y z i j r t h₁ h₂ h5 h4 h3 h2
      (by rw [show 2*(-K)*(-Y)=2*K*Y by ring]; exact h1)
  obtain ⟨x,v,hx,hv,he,hxv,heq⟩ := sign_pair r t K hK h0 hne hr ht
  rcases heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine hp a b c hg ha hb hc hab hbc hca hA hB hC x v hx hv he hxv
      (plus _ ?_ ?_) (minus _ ?_ ?_) det
    · exact ⟨x, by rw [← he]; ring⟩
    · exact ⟨-v, by rw [← he]; ring⟩
    · exact ⟨x, by rw [← he]; ring⟩
    · exact ⟨v, by rw [← he]; ring⟩
  · refine hn a b c hg ha hb hc hab hbc hca hA hB hC x v hx hv he hxv
      (minus _ ?_ ?_) (plus _ ?_ ?_) det
    · exact ⟨-x, by rw [← he]; ring⟩
    · exact ⟨v, by rw [← he]; ring⟩
    · exact ⟨-x, by rw [← he]; ring⟩
    · exact ⟨-v, by rw [← he]; ring⟩

end OMA.R_EulerBrick_cuboidThree_R1_H3_R1_H2_R1
