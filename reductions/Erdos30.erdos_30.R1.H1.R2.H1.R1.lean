import OMAReductions.R_Erdos30_erdos_30_R1_H1_R2

-- Reduction Erdos30.erdos_30.R1.H1.R2.H1.R1 of step Erdos30.erdos_30.R1.H1.R2.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos30_erdos_30_R1_H1_R2_H1_R1

/-!
## A quarter-power Vaughan decomposition with a sharp interval cutoff

Here the coefficient 1/2 matters. The prime-existence statement of
Baker, Harman and Pintz (2001) does not by itself give this coefficient.
For comparison, see Theorem 2 in R. Li, *The number of primes in short
intervals and numerical calculations for Harman's sieve*.

We take both cutoffs at U = floor(n^(1/4)). The ordinary Möbius
moments in H1 keep the Type I main term above 7h/8. The proof below
bounds the entire Type I error by h/8, including both integer endpoints,
the varying logarithm and the product of the two truncated convolutions.
It also proves the elementary bound on the sum of Λ(b)/b used there.

The remaining Type II sum is divided along the hyperbola at floor(sqrt n).
The two signed sums have different weights on their short variables and
disjoint supports. H2 and H3 allow a loss of h/8 each. Both outer sums
stop at floor(sqrt n). Neither estimate asks for a prime count on the
original interval. These cancellation estimates remain open here.
-/
open ArithmeticFunction Finset Filter
open scoped ArithmeticFunction.Moebius

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/07e64ce3b1ea1531ebd4de9fc830b21326d80434/reductions/Erdos470.erdos_470.parts.ii.R3.H2.R2.H2.R1.lean#L354-L359 (via LTS Wiki)
lemma vaughan (M L : ArithmeticFunction ℝ) :
    vonMangoldt = L + (M * ArithmeticFunction.log - M * (zeta : ArithmeticFunction ℝ) * L) +
      (((μ : ArithmeticFunction ℝ) - M) * (zeta : ArithmeticFunction ℝ)) * (vonMangoldt - L) := by
  rw [sub_mul,coe_moebius_mul_coe_zeta,show M * ArithmeticFunction.log =
    M * (zeta : ArithmeticFunction ℝ) * vonMangoldt from by rw [mul_assoc,zeta_mul_vonMangoldt]]
  ring

/-- Divisor switching with open left and closed right endpoints, including at multiples. -/
lemma pairs (l n : ℕ) (A B : ArithmeticFunction ℝ) :
    ∑ k ∈ Ioc l n, (A * B) k =
      ∑ d ∈ Ioc 0 n, A d * ∑ j ∈ Ioc (l / d) (n / d), B j := by
  simp_rw [ArithmeticFunction.mul_apply, Finset.mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun a _ => ⟨a.2.1, a.2.2⟩)
    (fun b _ => ⟨b.1 * b.2, (b.1,b.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, d, j⟩ h
    simp only [mem_sigma, mem_Ioc, Nat.mem_divisorsAntidiagonal] at h ⊢
    rcases h with ⟨⟨hl,hn⟩, rfl,hne⟩
    have hd : 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul hne)
    exact ⟨⟨hd, le_trans (Nat.le_mul_of_pos_right d
      (Nat.pos_of_ne_zero (right_ne_zero_of_mul hne))) hn⟩,
      (Nat.div_lt_iff_lt_mul hd).2 (by rwa [mul_comm]),
      (Nat.le_div_iff_mul_le hd).2 (by rwa [mul_comm])⟩
  · rintro ⟨d,j⟩ h
    simp only [mem_sigma,mem_Ioc,Nat.mem_divisorsAntidiagonal] at h ⊢
    have hl := (Nat.div_lt_iff_lt_mul h.1.1).1 h.2.1
    have hn := (Nat.le_div_iff_mul_le h.1.1).1 h.2.2
    rw [mul_comm j d] at hl hn
    exact ⟨⟨hl, hn⟩, trivial, (lt_of_le_of_lt (Nat.zero_le _) hl).ne'⟩
  · rintro ⟨k, d, j⟩ h
    simp only [mem_sigma,Nat.mem_divisorsAntidiagonal] at h
    exact congrArg (fun k : ℕ => (⟨k,(d,j)⟩ : Σ _ : ℕ, ℕ × ℕ)) h.2.1
  · rintro ⟨d,j⟩ _; rfl
  · rintro ⟨k,d,j⟩ _; rfl


lemma shortConvolution (l n u : ℕ) (A B : ArithmeticFunction ℝ)
    (hA : ∀ d, u < d → A d = 0) :
    ∑ k ∈ Ioc l n, (A * B) k =
      ∑ d ∈ Ioc 0 u, A d * ∑ j ∈ Ioc (l / d) (n / d), B j := by
  rw [pairs]
  rcases le_total n u with h | h
  · refine sum_subset (Ioc_subset_Ioc_right h) ?_
    intro d hd hd'
    have hnd : n < d := by simp only [mem_Ioc] at hd hd'; omega
    rw [Nat.div_eq_of_lt hnd, Ioc_eq_empty_of_le (Nat.zero_le _), sum_empty, mul_zero]
  · symm
    refine sum_subset (Ioc_subset_Ioc_right h) ?_
    intro d hd hd'
    rw [hA d (by simp only [mem_Ioc] at hd hd'; omega), zero_mul]

lemma coeffBound (U : ℕ) (M L : ArithmeticFunction ℝ)
    (hM : ∀ d, M d = if d ≤ U then (μ d : ℝ) else 0)
    (hL : ∀ b, L b = if b ≤ U then vonMangoldt b else 0) (m : ℕ) :
    |(M * L) m| ≤ Real.log m ∧ (U * U < m → (M * L) m = 0) := by
  constructor
  · rw [← ArithmeticFunction.log_apply, ← zeta_mul_vonMangoldt,
      ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
    rintro ⟨d,b⟩ h
    simp only [Nat.mem_divisorsAntidiagonal] at h
    have hd : d ≠ 0 := left_ne_zero_of_mul (by rw [h.1]; exact h.2 : d * b ≠ 0)
    have hm : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
    have hb : 0 ≤ vonMangoldt b := vonMangoldt_nonneg
    simp only [hM,hL,natCoe_apply,zeta_apply_ne hd, Nat.cast_one, one_mul, abs_mul]
    split_ifs <;> simp only [abs_zero, abs_of_nonneg hb, zero_mul, mul_zero] <;> nlinarith
  · intro h
    rw [ArithmeticFunction.mul_apply]
    refine sum_eq_zero ?_
    rintro ⟨a,b⟩ hab
    simp only [Nat.mem_divisorsAntidiagonal] at hab
    simp only [hM,hL]
    split_ifs with ha hb <;> try simp
    exact False.elim (h.not_ge (hab.1 ▸ Nat.mul_le_mul ha hb))


lemma countErr {n d : ℕ} {h : ℝ} (hd : 0 < d) (hh : 0 ≤ h) (hn : h ≤ n) :
    |(#(Ioc (⌊(n : ℝ) - h⌋₊ / d) (n / d)) : ℝ) - h / d| ≤ 1 := by
  have h₁ : ⌊(n : ℝ) - h⌋₊ ≤ n := Nat.floor_le_of_le (by linarith)
  rw [Nat.card_Ioc, Nat.cast_sub (Nat.div_le_div_right h₁),
    show n / d = ⌊(n : ℝ) / d⌋₊ by rw [Nat.floor_div_natCast, Nat.floor_natCast]]
  rw [← Nat.floor_div_natCast]
  have h₂ : 0 ≤ (n : ℝ) - h := by linarith
  have hx := Nat.floor_le (show 0 ≤ (n : ℝ) / d by positivity)
  have hy := Nat.floor_le (show 0 ≤ ((n : ℝ)-h) / d by positivity)
  have hz := Nat.lt_floor_add_one ((n : ℝ) / d)
  have hw := Nat.lt_floor_add_one (((n : ℝ)-h) / d)
  rw [show h / d = (n : ℝ) / d - ((n : ℝ) - h) / d by ring]
  rw [abs_le]; constructor <;> linarith

lemma logErr {n d k : ℕ} {h : ℝ} (hd : 0 < d) (hn : 0 < n)
    (hh : 2*h ≤ n) (hk : k ∈ Ioc (⌊(n : ℝ) - h⌋₊ / d) (n / d)) :
    |Real.log k - (Real.log n - Real.log d)| ≤ 2*h / n := by
  obtain ⟨hk1,hk2⟩ := mem_Ioc.mp hk
  have hk0 : 0 < k := lt_of_le_of_lt (Nat.zero_le _) hk1
  have hp : (0:ℝ) < k*d := by positivity
  have hkd : (n : ℝ) - h < k*d := by
    have hne := (Nat.div_lt_iff_lt_mul hd).mp hk1
    exact_mod_cast (Nat.floor_lt (by linarith : (0:ℝ) ≤ n - h)).mp hne
  have hle : (k:ℝ)*d ≤ n := by exact_mod_cast (Nat.le_div_iff_mul_le hd).mp hk2
  have hx : (0:ℝ) < n := by positivity
  rw [show Real.log k - (Real.log n - Real.log d) = Real.log ((k:ℝ)*d) - Real.log n
    by rw [Real.log_mul (by positivity) (by positivity)]; ring]
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hp hle)), neg_sub,
    ← Real.log_div hx.ne' hp.ne']
  refine le_trans (Real.log_le_sub_one_of_pos (div_pos hx hp)) ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hp, div_add_one hx.ne', div_mul_eq_mul_div,
    le_div_iff₀ hx]
  nlinarith [mul_le_mul_of_nonneg_left (show (n:ℝ) / 2 ≤ k*d by linarith)
    (show 0 ≤ h by linarith), mul_le_mul_of_nonneg_left hkd.le hx.le]


lemma logBlock {n d : ℕ} {h : ℝ} (hd : 0 < d) (hn : d ≤ n)
    (hh : 2*h ≤ n) (h0 : 0 ≤ h) :
    |(∑ j ∈ Ioc (⌊(n : ℝ) - h⌋₊ / d) (n / d), Real.log j) -
      (h / d) * (Real.log n - Real.log d)| ≤ (h+1) * (2*h/n) + Real.log n := by
  let s := Ioc (⌊(n : ℝ) - h⌋₊ / d) (n / d)
  let w := Real.log n - Real.log d
  have hc : |(#s : ℝ) - h / d| ≤ 1 := countErr hd h0 (by linarith)
  have hs : (#s : ℝ) ≤ h+1 := by
    have := div_le_self h0 (show (1:ℝ) ≤ d by exact_mod_cast hd)
    linarith [(abs_le.mp hc).2]
  have hl : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have hw : 0 ≤ w := sub_nonneg.mpr (Real.log_le_log (by positivity) (by exact_mod_cast hn))
  have he : |∑ j ∈ s, (Real.log j - w)| ≤ (h+1) * (2*h/n) := by
    calc
      _ ≤ ∑ _j ∈ s, 2*h / n := (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun _ hj => logErr hd (hd.trans_le hn) hh hj)
      _ = (#s : ℝ) * (2*h/n) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (by positivity)
  have hf : |((#s : ℝ) - h / d)*w| ≤ Real.log n := by
    rw [abs_mul,abs_of_nonneg hw]
    exact (mul_le_mul_of_nonneg_right hc hw).trans (by dsimp [w]; linarith)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at he
  change |(∑ j ∈ s, Real.log j) - h / d * w| ≤ _
  calc
    _ = |((∑ j ∈ s, Real.log j) - (#s:ℝ)*w) + ((#s:ℝ)-h/d)*w| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add he hf)


lemma firstTypeI {n U : ℕ} {h : ℝ} (hU : U ≤ n)
    (hh : 2*h ≤ n) (h0 : 0 ≤ h) (M : ArithmeticFunction ℝ)
    (hM : ∀ d, M d = if d ≤ U then (μ d : ℝ) else 0) :
    |(∑ k ∈ Ioc ⌊(n : ℝ) - h⌋₊ n, (M * ArithmeticFunction.log) k) -
     h * ∑ d ∈ Ioc 0 U, (μ d : ℝ) / d * (Real.log n - Real.log d)| ≤
     U * ((h+1) * (2*h/n) + Real.log n) := by
  rw [shortConvolution _ _ U M _ (fun d hd => by rw [hM, if_neg (not_le_of_gt hd)]),
      Finset.mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ Ioc 0 U, ((h+1) * (2*h/n) + Real.log n) := by
      refine sum_le_sum ?_
      intro d hd
      obtain ⟨hd0,hdu⟩ := mem_Ioc.mp hd
      have hm : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
      simp only [hM, if_pos hdu, ArithmeticFunction.log_apply]
      rw [show h * ((μ d : ℝ) / d * (Real.log n - Real.log d)) =
        (μ d : ℝ) * (h / d * (Real.log n - Real.log d)) by ring,
        ← mul_sub, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans (logBlock hd0 (hdu.trans hU) hh h0)
    _ = _ := by simp [Nat.card_Ioc, nsmul_eq_mul,mul_add]

lemma secondTypeI {n W : ℕ} {h : ℝ} (hW : W ≤ n) (hh : h ≤ n) (h0 : 0 ≤ h)
    (C : ArithmeticFunction ℝ) (hC : ∀ d, |C d| ≤ Real.log d ∧ (W < d → C d = 0)) :
    |(∑ k ∈ Ioc ⌊(n : ℝ) - h⌋₊ n, (C * (zeta : ArithmeticFunction ℝ)) k) -
     h * ∑ d ∈ Ioc 0 W, C d / d| ≤ W * Real.log n := by
  rw [shortConvolution _ _ W C _ (fun d => (hC d).2), Finset.mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ Ioc 0 W, Real.log n := by
      refine sum_le_sum ?_
      intro d hd
      obtain ⟨hd0,hdw⟩ := mem_Ioc.mp hd
      have hd' : |C d| ≤ Real.log n := (hC d).1.trans (Real.log_le_log (by positivity) (by exact_mod_cast hdw.trans hW))
      have he : ∀ j ∈ Ioc (⌊(n:ℝ)-h⌋₊ / d) (n/d), (zeta : ArithmeticFunction ℝ) j = 1 := by
        intro j hj
        rw [natCoe_apply,zeta_apply_ne ((Nat.zero_le _).trans_lt (mem_Ioc.mp hj).1).ne',
          Nat.cast_one]
      rw [sum_congr rfl he, sum_const, nsmul_eq_mul, mul_one,
        show h * (C d / d) = C d * (h / d) by ring, ← mul_sub, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (countErr hd0 h0 hh)).trans hd'
    _ = _ := by simp [Nat.card_Ioc,nsmul_eq_mul]


lemma factor {U : ℕ} (A B : ArithmeticFunction ℝ)
    (hA : ∀ d, A d = if d ≤ U then (μ d : ℝ) else 0)
    (hB : ∀ b, B b = if b ≤ U then vonMangoldt b else 0) :
    ∑ k ∈ Ioc 0 (U*U), (A * B) k / k =
      (∑ d ∈ Ioc 0 U, (μ d : ℝ) / d) * ∑ b ∈ Ioc 0 U, vonMangoldt b / b := by
  let F : ArithmeticFunction ℝ := ⟨fun d => A d / d, by simp⟩
  let G : ArithmeticFunction ℝ := ⟨fun b => B b / b, by simp⟩
  have eqn (k : ℕ) : (A * B) k / k = (F * G) k := by
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    rintro ⟨d,b⟩ h
    change A d * B b / (k:ℝ) = (A d / d) * (B b / b)
    rw [div_mul_div_comm, ← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp h).1]
  simp_rw [eqn]
  have hs (d : ℕ) (hd : U < d) : F d = 0 := by
    change A d / d = 0
    rw [hA, if_neg hd.not_ge,zero_div]
  rw [shortConvolution _ _ _ F G hs, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro d hd
  obtain ⟨hd0,hdU⟩ := mem_Ioc.mp hd
  have hU : U ≤ U*U / d := (Nat.le_div_iff_mul_le hd0).mpr (Nat.mul_le_mul_left U hdU)
  have he : (∑ b ∈ Ioc 0 (U*U/d), G b) = ∑ b ∈ Ioc 0 U, G b := by
    symm
    refine sum_subset (Ioc_subset_Ioc_right hU) ?_
    intro b hb hb'
    change B b / b = 0
    rw [hB,if_neg (by simp only [mem_Ioc] at hb hb';omega),zero_div]
  rw [Nat.zero_div, he]
  congr 1
  · change A d / d = _
    rw [hA, if_pos hdU]
  · refine sum_congr rfl ?_
    intro b hb
    change B b / b = _
    rw [hB, if_pos (mem_Ioc.mp hb).2]



/-- No prime number theorem is needed to bound this part of the main term. -/
lemma mangoldtSum {U : ℕ} (hU : 0 < U) :
    ∑ b ∈ Ioc 0 U, vonMangoldt b / b ≤ 2 * Real.log U := by
  have hs : ∑ d ∈ Ioc 0 U, vonMangoldt d * ↑(U/d : ℕ) =
      ∑ j ∈ Ioc 0 U, Real.log j := by
    have hf := pairs 0 U vonMangoldt (zeta : ArithmeticFunction ℝ)
    rw [vonMangoldt_mul_zeta] at hf
    simp only [ArithmeticFunction.log_apply, Nat.zero_div] at hf
    rw [hf]
    refine sum_congr rfl ?_
    intro d _
    have he : ∀ j ∈ Ioc 0 (U / d), (zeta : ArithmeticFunction ℝ) j = 1 := by
      intro j hj
      rw [natCoe_apply,zeta_apply_ne (mem_Ioc.mp hj).1.ne',Nat.cast_one]
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc,Nat.sub_zero]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < U by positivity)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ b ∈ Ioc 0 U, 2 * (vonMangoldt b * ↑(U/b : ℕ)) := by
      refine sum_le_sum ?_
      intro b hb
      obtain ⟨hb0,hbU⟩ := mem_Ioc.mp hb
      have hb₁ : 1 ≤ U / b := (Nat.le_div_iff_mul_le hb0).mpr (by simpa using hbU)
      have hb₂ : U < (U / b + 1) * b :=
        (Nat.div_lt_iff_lt_mul hb0).mp (Nat.lt_succ_self _)
      have hb₃ : (U:ℝ) ≤ 2 * ↑(U/b : ℕ) * b := by
        exact_mod_cast (hb₂.le.trans (Nat.mul_le_mul_right b (by omega : U/b+1 ≤ 2*(U/b))))
      rw [← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ) < b)]
      refine (mul_le_mul_of_nonneg_right hb₃ vonMangoldt_nonneg).trans ?_
      exact le_of_eq (by ring)
    _ = 2 * ∑ j ∈ Ioc 0 U, Real.log j := by rw [← Finset.mul_sum,hs]
    _ ≤ 2 * ∑ _j ∈ Ioc 0 U, Real.log U := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine sum_le_sum ?_
      intro j hj
      obtain ⟨hj0,hjU⟩ := mem_Ioc.mp hj
      exact Real.log_le_log (by positivity) (by exact_mod_cast hjU)
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]; ring


lemma largeSum {U l n : ℕ} (A B : ArithmeticFunction ℝ)
    (hA : ∀ d, d ≤ U → A d = 0) (hl : U ≤ n)
    (hB : ∀ k, B k = if U < k then vonMangoldt k else 0) :
    ∑ k ∈ Ioc l n, (A * B) k =
      ∑ d ∈ Ioc U n, A d * ∑ j ∈ Ioc (max U (l / d)) (n / d), vonMangoldt j := by
  rw [pairs, ← sum_Ioc_consecutive _ (Nat.zero_le U) hl,
    sum_eq_zero (s := Ioc 0 U) (fun d hd => by rw [hA d (mem_Ioc.mp hd).2, zero_mul]), zero_add]
  refine sum_congr rfl ?_
  intro d _
  simp_rw [hB]
  rw [← Finset.sum_filter]
  congr 2
  ext j
  simp only [mem_filter,mem_Ioc,max_lt_iff]
  tauto

lemma largeCoeff {U : ℕ} (M : ArithmeticFunction ℝ)
    (hM : ∀ d, M d = if d ≤ U then (μ d : ℝ) else 0) (m : ℕ) :
    (((μ : ArithmeticFunction ℝ)-M) * (zeta : ArithmeticFunction ℝ)) m =
      ∑ d ∈ m.divisors with U < d, (μ d : ℝ) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun d b => ((μ : ArithmeticFunction ℝ)-M) d * (zeta : ArithmeticFunction ℝ) b),
    sum_filter]
  refine sum_congr rfl ?_
  intro d hd
  obtain ⟨hdm,hm⟩ := Nat.mem_divisors.mp hd
  have hp : m / d ≠ 0 := right_ne_zero_of_mul
    (by rw [Nat.mul_div_cancel' hdm]; exact hm : d*(m/d) ≠ 0)
  rw [natCoe_apply,zeta_apply_ne hp,Nat.cast_one,mul_one]
  change (μ d : ℝ) - M d = _
  rw [hM]
  by_cases he : d ≤ U
  · rw [if_pos he, if_neg he.not_gt, sub_self]
  · rw [if_neg he, if_pos (not_le.mp he), sub_zero]


lemma bilinear {U l n : ℕ} (hun : U ≤ n) (M L : ArithmeticFunction ℝ)
    (hM : ∀ d, M d = if d ≤ U then (μ d : ℝ) else 0)
    (hL : ∀ b, L b = if b ≤ U then vonMangoldt b else 0) :
    ∑ k ∈ Ioc l n,
       ((((μ : ArithmeticFunction ℝ)-M) * (zeta : ArithmeticFunction ℝ)) *
         (vonMangoldt-L)) k =
     ∑ d ∈ Ioc U n, (∑ a ∈ d.divisors with U < a, (μ a : ℝ)) *
       ∑ j ∈ Ioc (max U (l / d)) (n / d), vonMangoldt j := by
  rw [largeSum (U := U) _ _ _ hun]
  · simp_rw [largeCoeff M hM]
  · intro k
    change vonMangoldt k - L k = _
    rw [hL]
    by_cases hk : k ≤ U
    · rw [if_pos hk, if_neg hk.not_gt, sub_self]
    · rw [if_neg hk, if_pos (not_le.mp hk), sub_zero]
  · intro d hd
    rw [largeCoeff M hM]
    refine sum_eq_zero ?_
    intro a ha
    obtain ⟨ha', hua⟩ := mem_filter.mp ha
    exact False.elim (hua.not_ge ((Nat.le_of_dvd
      (Nat.pos_of_ne_zero (Nat.mem_divisors.mp ha').2) (Nat.mem_divisors.mp ha').1).trans hd))

lemma principal {n U : ℕ} (hu : 0 < U) (hU : U * U ≤ n)
    (hn : Real.log n ≤ 4 * Real.log ((U : ℝ)+1))
    (hm : 7/8 + |∑ d ∈ Ioc 0 U, (μ d : ℝ) / d| * (4 * Real.log ((U:ℝ)+1)) ≤
      ∑ d ∈ Ioc 0 U, -(μ d : ℝ) / d * Real.log d) :
    7/8 ≤ (∑ d ∈ Ioc 0 U, (μ d : ℝ) / d * (Real.log n - Real.log d)) -
      (∑ d ∈ Ioc 0 U, (μ d : ℝ) / d) * ∑ b ∈ Ioc 0 U, vonMangoldt b / b := by
  let S := ∑ d ∈ Ioc 0 U, (μ d : ℝ) / d
  let Q := ∑ b ∈ Ioc 0 U, vonMangoldt b / b
  have hq : 0 ≤ Q := sum_nonneg (fun i _ => div_nonneg vonMangoldt_nonneg (by positivity))
  have hq' : Q ≤ Real.log n := by
    apply (mangoldtSum hu).trans
    have hu' : 0 < (U:ℝ) := by positivity
    have hle := Real.log_le_log (mul_pos hu' hu')
      (show (U:ℝ) * U ≤ n by exact_mod_cast hU)
    rw [Real.log_mul hu'.ne' hu'.ne'] at hle
    linarith
  have hs := mul_le_mul (neg_le_abs S)
    (show Real.log n - Q ≤ 4 * Real.log ((U:ℝ)+1) by linarith)
    (sub_nonneg.mpr hq') (abs_nonneg S)
  simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul]
  simp only [neg_div, neg_mul, sum_neg_distrib] at hm
  dsimp [S,Q] at hs
  linarith


lemma hyperbola {l n U : ℕ} (f g : ℕ → ℝ) :
    (∑ d ∈ Ioc n.sqrt n, f d * ∑ j ∈ Ioc (max U (l / d)) (n / d), g j) =
     ∑ j ∈ Ioc U n.sqrt, g j * ∑ d ∈ Ioc (max n.sqrt (l / j)) (n / j), f d := by
  simp_rw [Finset.mul_sum]
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun a _ => ⟨a.2,a.1⟩) (fun b _ => ⟨b.2,b.1⟩) ?_ ?_
    (by intros; rfl) (by intros; rfl) ?_
  · rintro ⟨d,j⟩ ha
    simp only [mem_sigma,mem_Ioc,max_lt_iff] at ha ⊢
    obtain ⟨⟨hd,_⟩,⟨huj,hl⟩,hn⟩ := ha
    have hd0 := (Nat.zero_le _).trans_lt hd
    have hj0 := (Nat.zero_le _).trans_lt huj
    rw [Nat.div_lt_iff_lt_mul hd0,mul_comm] at hl
    rw [Nat.le_div_iff_mul_le hd0,mul_comm] at hn
    refine ⟨⟨huj,?_⟩, ⟨hd, (Nat.div_lt_iff_lt_mul hj0).mpr hl⟩,
      (Nat.le_div_iff_mul_le hj0).mpr hn⟩
    by_contra! hj
    exact (Nat.lt_succ_sqrt n).not_ge ((Nat.mul_le_mul hd hj).trans hn)
  · rintro ⟨j,d⟩ ha
    simp only [mem_sigma,mem_Ioc,max_lt_iff] at ha ⊢
    obtain ⟨⟨huj,_⟩,⟨hd,hl⟩,hn⟩ := ha
    have hd0 := (Nat.zero_le _).trans_lt hd
    have hj0 := (Nat.zero_le _).trans_lt huj
    have hdn := hn.trans (Nat.div_le_self n j)
    rw [Nat.div_lt_iff_lt_mul hj0,mul_comm] at hl
    rw [Nat.le_div_iff_mul_le hj0,mul_comm] at hn
    exact ⟨⟨hd,hdn⟩, ⟨huj, (Nat.div_lt_iff_lt_mul hd0).mpr hl⟩,
      (Nat.le_div_iff_mul_le hd0).mpr hn⟩
  · intro a _
    exact mul_comm _ _


lemma powerBudget {x h : ℝ} {U : ℕ} (hx : 1 ≤ x)
    (hlog : 1 ≤ Real.log x) (hsmall : Real.log x ≤ 1/48 * x ^ ((1:ℝ)/40))
    (hh : h = x ^ ((21 : ℝ)/40)) (hu : U = ⌊x ^ ((1 : ℝ)/4)⌋₊) :
    0 < U ∧ (U : ℝ) * U ≤ x ∧ (U:ℝ) ≤ x - h ∧ 2*h ≤ x ∧
    Real.log x ≤ 4 * Real.log ((U : ℝ)+1) ∧
    (U:ℝ) * ((h+1) * (2*h / x) + Real.log x) + ((U : ℝ)*U) * Real.log x ≤ h/8 := by
  have hx0 : 0 < x := by linarith
  let y := x ^ ((1:ℝ)/4)
  have hy : 1 ≤ y := Real.one_le_rpow hx (by norm_num)
  have hh1 : 1 ≤ h := hh ▸ Real.one_le_rpow hx (by norm_num)
  have hu0 : 0 < U := by rw [hu]; exact Nat.le_floor (by simpa [y] using hy)
  have huy : (U:ℝ) ≤ y := by rw [hu]; exact Nat.floor_le (by positivity)
  have hyu : y < (U:ℝ)+1 := by rw [hu]; exact Nat.lt_floor_add_one _
  have hsq : y*y = x ^ ((1:ℝ)/2) := by
    dsimp [y]; rw [← Real.rpow_add hx0]; norm_num
  have hle : y*y ≤ x := by
    rw [hsq]; exact (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1:ℝ)/2 ≤ 1)).trans_eq
      (Real.rpow_one x)
  have hsmall' : 2 * h ≤ x := by
    have hpow : 2 ≤ x ^ ((19:ℝ)/40) := by
      exact le_trans (b := x ^ ((1:ℝ)/40)) (by linarith)
        (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
    apply (mul_le_mul_of_nonneg_right hpow (by linarith : 0 ≤ h)).trans
    rw [hh, ← Real.rpow_add hx0, show (19:ℝ)/40 + 21/40 = 1 by norm_num,Real.rpow_one]
  have hyh : y ≤ h := by
    rw [hh]; exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  refine ⟨hu0, (mul_self_le_mul_self (by positivity) huy).trans hle,
    by linarith, hsmall', ?_, ?_⟩
  · have hlo := Real.log_le_log (show 0 < y by linarith) hyu.le
    dsimp [y] at hlo
    rw [Real.log_rpow hx0] at hlo
    linarith
  have hh2 : h*h ≤ y*x := by
    dsimp [y]; rw [hh,← Real.rpow_add hx0,← Real.rpow_add_one hx0.ne']
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hdiff : (h+1) * (2*h / x) ≤ 4 * y := by
    rw [← mul_div_assoc, div_le_iff₀ hx0]
    nlinarith
  have hy0 : 0 ≤ y := by linarith
  have hxlog : 0 ≤ Real.log x := by linarith
  have hu2 := mul_self_le_mul_self (by positivity) huy
  calc
    _ ≤ y * (4 * y + Real.log x) + (y*y) * Real.log x :=
      add_le_add (mul_le_mul huy (add_le_add hdiff le_rfl) (by have := zero_le_one.trans hh1; positivity) hy0)
        (mul_le_mul_of_nonneg_right hu2 hxlog)
    _ ≤ 6 * (y*y) * Real.log x := by
      nlinarith [mul_le_mul_of_nonneg_right (show y ≤ y*y by nlinarith) hxlog,
        mul_le_mul_of_nonneg_left hlog (show 0 ≤ y*y by positivity)]
    _ ≤ 6 * (y*y) * (1/48 * x ^ ((1:ℝ)/40)) := mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = _ := by
      rw [hh,hsq,show (21:ℝ)/40 = 1/2 + 1/40 by norm_num, Real.rpow_add hx0]
      ring


lemma localEstimate {n l U : ℕ} {h : ℝ} (hU : U * U ≤ n)
    (hul : U ≤ l) (hln : l ≤ n) (hl : l = ⌊(n:ℝ) - h⌋₊)
    (h0 : 0 ≤ h) (hn : 2*h ≤ n)
    (he : (U:ℝ) * ((h+1) * (2*h / n) + Real.log n) + ((U : ℝ)*U) * Real.log n ≤ h/8)
    (hp : 7/8 ≤ (∑ d ∈ Ioc 0 U, (μ d : ℝ) / d * (Real.log n - Real.log d)) -
      (∑ d ∈ Ioc 0 U, (μ d : ℝ) / d) * ∑ b ∈ Ioc 0 U, vonMangoldt b / b)
    (ha : -(h / 8) ≤ ∑ d ∈ Ioc U n.sqrt, (∑ a ∈ d.divisors with U < a, (μ a : ℝ)) *
        ∑ j ∈ Ioc (max U (l / d)) (n / d), vonMangoldt j)
    (hb : -(h / 8) ≤ ∑ j ∈ Ioc U n.sqrt, vonMangoldt j *
        ∑ d ∈ Ioc (max n.sqrt (l / j)) (n / j), ∑ a ∈ d.divisors with U < a, (μ a : ℝ)) :
    h / 2 ≤ Chebyshev.psi n - Chebyshev.psi ((n:ℝ)-h) := by
  let M : ArithmeticFunction ℝ := ⟨fun d => if d ≤ U then (μ d : ℝ) else 0, by simp⟩
  let L : ArithmeticFunction ℝ := ⟨fun d => if d ≤ U then vonMangoldt d else 0, by simp⟩
  have hM (d : ℕ) : M d = if d ≤ U then (μ d : ℝ) else 0 := rfl
  have hL (d : ℕ) : L d = if d ≤ U then vonMangoldt d else 0 := rfl
  let A := ((μ : ArithmeticFunction ℝ) - M) * (zeta : ArithmeticFunction ℝ)
  let I := Ioc l n
  have hun := hul.trans hln
  have h1 := (abs_le.mp (firstTypeI hun hn h0 M hM)).1
  have h2 := (abs_le.mp (secondTypeI hU (by linarith : h ≤ n) h0 (M*L)
    (coeffBound U M L hM hL))).2
  rw [← hl] at h1
  rw [← hl,factor M L hM hL,Nat.cast_mul] at h2
  have h3 : -(h/8) + -(h/8) ≤ ∑ k ∈ I, (A * (vonMangoldt - L)) k := by
    dsimp only [I,A]
    rw [bilinear hun M L hM hL,
      ← Finset.sum_Ioc_consecutive _ (Nat.le_sqrt.mpr hU) (Nat.sqrt_le_self n),
      hyperbola (fun d => ∑ a ∈ d.divisors with U < a, (μ a : ℝ)) vonMangoldt]
    exact add_le_add ha hb
  have decom (k : ℕ) (hk : k ∈ I) :
      vonMangoldt k = ((M * ArithmeticFunction.log) k - (M * L * (zeta : ArithmeticFunction ℝ)) k) +
        (A * (vonMangoldt - L)) k := by
    have eq := congrArg (fun f : ArithmeticFunction ℝ => f k) (vaughan M L)
    rw [show M * (zeta : ArithmeticFunction ℝ) * L = M * L * (zeta : ArithmeticFunction ℝ)
      by ring] at eq
    change vonMangoldt k = L k + ((M * ArithmeticFunction.log) k -
      (M * L * (zeta : ArithmeticFunction ℝ)) k) + (A * (vonMangoldt - L)) k at eq
    rw [hL k,if_neg ((hul.trans_lt (mem_Ioc.mp hk).1).not_ge),zero_add] at eq
    exact eq
  unfold Chebyshev.psi
  rw [Nat.floor_natCast, ← hl, ← sum_Ioc_consecutive _ (Nat.zero_le l) hln, add_sub_cancel_left,
    Finset.sum_congr (s₁ := I) rfl decom, sum_add_distrib, sum_sub_distrib]
  dsimp only [I] at h3 ⊢
  linarith only [h1,h2,h3,he,mul_le_mul_of_nonneg_left hp h0,h0]


/-- A single classical long-range mean estimate at the fourth-root cutoff.
Sufficient, for example, are the standard limits of the first logarithmic
Möbius moment and of log(U+1) times the zeroth moment. -/
def H1 : Prop :=
  ∀ᶠ U : ℕ in Filter.atTop,
    7/8 + |∑ d ∈ Finset.Ioc 0 U, (ArithmeticFunction.moebius d : ℝ) / d| *
      (4 * Real.log ((U:ℝ)+1)) ≤
      ∑ d ∈ Finset.Ioc 0 U, -(ArithmeticFunction.moebius d : ℝ) / d * Real.log d

/-- Small side of the hyperbola carrying the truncated divisor weight.
All inner endpoints are integer quotients. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
    let U := ⌊(n:ℝ) ^ ((1:ℝ)/4)⌋₊
    let h := (n:ℝ) ^ ((21:ℝ)/40)
    let l := ⌊(n:ℝ)-h⌋₊
    (-(h/8)) ≤ ∑ d ∈ Finset.Ioc U n.sqrt,
      (∑ a ∈ d.divisors with U < a, (ArithmeticFunction.moebius a : ℝ)) *
      ∑ j ∈ Finset.Ioc (max U (l / d)) (n / d), ArithmeticFunction.vonMangoldt j

/-- Complementary range, now with the von Mangoldt weight on the shorter
variable. The strict cutoff at sqrt n counts the diagonal exactly once. -/
def H3 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
    let U := ⌊(n:ℝ) ^ ((1:ℝ)/4)⌋₊
    let h := (n:ℝ) ^ ((21:ℝ)/40)
    let l := ⌊(n:ℝ)-h⌋₊
    (-(h/8)) ≤ ∑ j ∈ Finset.Ioc U n.sqrt, ArithmeticFunction.vonMangoldt j *
      ∑ d ∈ Finset.Ioc (max n.sqrt (l / j)) (n / j),
        ∑ a ∈ d.divisors with U < a, (ArithmeticFunction.moebius a : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_Erdos30_erdos_30_R1_H1_R2.H1 := by
  intro hm ha hb
  unfold H1 at hm
  unfold H2 at ha
  unfold H3 at hb
  have ht : Tendsto (fun n : ℕ => ⌊(n:ℝ) ^ ((1:ℝ)/4)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop)
  have hx : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/40)).bound
    (show (0:ℝ) < 1/48 by norm_num)
  filter_upwards [ht.eventually hm, ha, hb, hx.eventually (eventually_ge_atTop 1),
    hx.eventually (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)),
    hx.eventually hs] with n hmn han hbn hnx hnlog hsmall
  let h := (n:ℝ) ^ ((21:ℝ)/40)
  let U := ⌊(n:ℝ) ^ ((1:ℝ)/4)⌋₊
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hs' : Real.log n ≤ 1/48 * (n:ℝ) ^ ((1:ℝ)/40) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hnx),
      abs_of_nonneg (show 0 ≤ (n:ℝ) ^ ((1:ℝ)/40) by positivity)] using hsmall
  obtain ⟨hu,hU,hul,hn,hlog,he⟩ := powerBudget (h := h) (U := U) hnx hnlog hs' rfl rfl
  have hUn : U*U ≤ n := by exact_mod_cast hU
  exact localEstimate hUn (Nat.le_floor hul) (Nat.floor_le_of_le (by linarith)) rfl hh hn he
    (principal hu hUn hlog hmn) han hbn



end OMA.R_Erdos30_erdos_30_R1_H1_R2_H1_R1
