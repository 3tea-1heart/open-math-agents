import OMAReductions.R_oeis_a062730_R2

/-!
# An effective reduction for the equidistant case of OEIS A062730
Credit: @PythonProgrammer77. The common-divisor and curvature tools below
are adapted from @yuka30240, reductions/oeis-a062730.R3.lean, in particular
cross_products through prime_interval, adjacent_dvd, gcd_join, strip_gcd_dvd,
divides_lcm, upper_prime_gap, secants and the second difference calculation.
The transfer using the lower end of the interval and the start of the series
calculation are based on the same author's notes on the root problem.
The parent equal-spacing step is due to @UlteriorAI.

The new ingredient is an approximation with an integer defect w and a
nonzero signed error. Together with a short interval lcm estimate this
leaves two explicit finite tests. The proof here carries out the transfer,
establishes the cutoffs and reduces to four independent statements.
A computer-assisted argument for all four, including exact source code,
is available at https://gist.github.com/PythonProgrammer77/71133ff2f89aaaed14abcd158f77654c
-/

namespace OMA.R_oeis_a062730_R2_H1_R2

open Finset

/-- An estimate in one variable. Rosser and Schoenfeld's bound on ψ(3d)
and integrating log between d and 3d give the constant 4 exp(5.12)/27 < 25. -/
def H1 : Prop :=
  ∀ d : ℕ, 4 ≤ d →
    (3*d).lcmUpto * (2*d).choose d * d.factorial * (d^2)^d ≤
      25^d * (3*d).factorial

/-- Invert the expansion of the average of the two binomial ratios at fixed
defect w = 3(x²-r)/2-d²-2. The cubic correction has a strict sign at each
positive integer w. Only the following precision is needed. -/
def H2 : Prop :=
  ∀ j d x : ℕ, 4 ≤ d → d ≤ j → 2*d ≤ x → 500*d^2 ≤ 2*j+x →
    2*(j+x+d).choose d * (j+d).choose d =
      j.choose d * (j+d).choose d + (j+x+d).choose d * (j+x).choose d →
    x^2 ≤ 2*j+x+d^2 ∧
    ∃ w : ℕ, 1 ≤ w ∧ 10*(2*j+x)*w ≤ 3*(d^2)^2 ∧
      let e := Nat.dist (2940*w*x^2+3920*d^2)
        (784*(d^2)^2+1540*d^2*w+475*w^2+1820*w+3136)
      0 < e ∧ e*d^2 ≤ 900*w^3

/-- A bounded search by exact signs. The last filter allows an odd sieve
through 641 million. -/
def H3 : Prop :=
  ∀ j d x : ℕ, 4 ≤ d → d < 1600 → d ≤ j → 2*d ≤ x → x ≤ 25*d →
    2*j+x ≤ 500*d^2 → d*(x-d) < j+d →
    (∀ p : ℕ, j+x < p → p ≤ j+x+d → ¬ p.Prime) →
    2*(j+x+d).choose d * (j+d).choose d ≠
      j.choose d * (j+d).choose d + (j+x+d).choose d * (j+x).choose d

/-- The finite square test. For each (d,w) only the two nearest multiples
of 2940w to the quartic need to be tested. -/
def H4 : Prop :=
  ∀ d w : ℕ, 4 ≤ d → 1 ≤ w → w ≤ 781 → 1600*w ≤ d^2 → d^2 ≤ 900*w^3 →
    ∀ x : ℕ, x ≤ 2^48 →
      let e := Nat.dist (2940*w*x^2+3920*d^2)
        (784*(d^2)^2+1540*d^2*w+475*w^2+1820*w+3136)
      0 < e → 900*w^3 < e*d^2

-- From @yuka30240's R3.
/-- The two ratios at the middle column add to two. -/
lemma cross_products (r i j k : ℕ) (hij : i < j) (hjk : j < k) (hkr : k ≤ r)
    (hap : 2*r.choose j = r.choose i + r.choose k) :
    2 * (r-i).choose (j-i) * k.choose (k-j) =
      j.choose (j-i) * k.choose (k-j) + (r-i).choose (j-i) * (r-j).choose (k-j) := by
  have h1 : r.choose j * j.choose (j-i) = r.choose i * (r-i).choose (j-i) := by
    rw [Nat.choose_symm hij.le]
    exact Nat.choose_mul hij.le
  have h2 : r.choose k * k.choose (k-j) = r.choose j * (r-j).choose (k-j) := by
    rw [Nat.choose_symm hjk.le]
    exact Nat.choose_mul hjk.le
  apply Nat.eq_of_mul_eq_mul_left (Nat.choose_pos (show j ≤ r by omega))
  calc
    _ = (2*r.choose j) * (r-i).choose (j-i) * k.choose (k-j) := by ring
    _ = r.choose i * (r-i).choose (j-i) * k.choose (k-j) +
        (r-i).choose (j-i) * (r.choose k * k.choose (k-j)) := by rw [hap]; ring
    _ = _ := by rw [← h1,h2]; ring

lemma shared_factors {A B C D : ℕ} (h : 2*A*D=B*D+A*C) :
    A ∣ B*D ∧ D ∣ A*C := by
  constructor
  · apply (Nat.dvd_add_iff_left (dvd_mul_right A C)).mpr
    rw [← h]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · apply (Nat.dvd_add_iff_right (dvd_mul_left D B)).mpr
    rw [← h]
    exact dvd_mul_left _ _

/-- A prime divisor of a binomial coefficient must divide a numerator factor. -/
lemma prime_interval {p n b : ℕ} (hp : p.Prime) (hb : b ≤ n) (hd : p ∣ n.choose b) :
    ∃ z : ℕ, n-b < z ∧ z ≤ n ∧ p ∣ z := by
  have hh : p ∣ n.descFactorial b := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact dvd_mul_of_dvd_right hd _
  clear hd
  induction b with
  | zero => simp [hp.not_dvd_one] at hh
  | succ b ih =>
    rw [Nat.descFactorial_succ] at hh
    rcases hp.dvd_mul.mp hh with h|h
    · exact ⟨n-b,by omega,by omega,h⟩
    obtain ⟨z,hl,hu,hz⟩ := ih (by omega) h
    exact ⟨z,by omega,hu,hz⟩

lemma adjacent_dvd {n b t : ℕ} (hb : 0 < b) (hn : b ≤ n)
    (hl : b * n.choose b ∣ t) (hr : b * (n+1).choose b ∣ t) :
    (b+1) * (n+1).choose (b+1) ∣ t := by
  obtain ⟨u,hu⟩ := hl
  obtain ⟨v,hv⟩ := hr
  rw [mul_comm, ← Nat.add_one_mul_choose_eq]
  apply Nat.dvd_of_mul_dvd_mul_right hb
  have e1 : t*(n+1) = (n+1)*n.choose b*b*u := by rw [hu]; ring
  have e2 : t*(n+1-b) = (n+1)*n.choose b*b*v := by
    rw [hv]
    calc
      _ = (n+1).choose b * (n+1-b) * b * v := by ring
      _ = _ := by rw [← Nat.choose_mul_succ_eq]; ring
  rw [show t*b = t*(n+1) - t*(n+1-b) by
    rw [← Nat.mul_sub, show n+1-(n+1-b)=b by omega],e1,e2]
  exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)

lemma gcd_join {a b c t : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : 0 < t)
    (h1 : a.gcd c ∣ t) (h2 : b.gcd c ∣ t) : (a.lcm b).gcd c ∣ t := by
  rw [← Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_left _ ha).ne' ht.ne',
      Nat.factorization_gcd ha.ne' hc.ne'] at h1
  rw [← Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_left _ hb).ne' ht.ne',
      Nat.factorization_gcd hb.ne' hc.ne'] at h2
  have hd := Nat.lcm_pos ha hb
  rw [← Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_left _ hd).ne' ht.ne',
      Nat.factorization_gcd hd.ne' hc.ne', Nat.factorization_lcm ha.ne' hb.ne']
  intro p
  specialize h1 p
  specialize h2 p
  simp only [Finsupp.sup_apply, Finsupp.inf_apply, inf_sup_right] at h1 h2 ⊢
  exact sup_le h1 h2

lemma strip_gcd_dvd {n b c t : ℕ} (hb : 0 < b) (hn : b ≤ n) (hc : 0 < c) (ht : 0 < t)
    (h : ∀ z : ℕ, n-b < z → z ≤ n → z.gcd c ∣ t) :
    (b * n.choose b).gcd c ∣ t := by
  induction b, hb using Nat.le_induction generalizing n with
  | base => simpa using h n (by omega) le_rfl
  | succ b hb ih =>
    obtain _|n := n
    · omega
    have hn' : b ≤ n := by omega
    have h1 := ih hn' (fun z hl hu => h z (by omega) (by omega))
    have h2 := ih (show b ≤ n+1 by omega) (fun z hl hu => h z (by omega) hu)
    have h3 := gcd_join (Nat.mul_pos hb (Nat.choose_pos hn'))
      (Nat.mul_pos hb (Nat.choose_pos (by omega : b ≤ n+1))) hc ht h1 h2
    exact (Nat.gcd_dvd_gcd_of_dvd_left c
      (adjacent_dvd hb hn' (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _))).trans h3

lemma divides_lcm {z n : ℕ} (hz : 0 < z) (hn : z ≤ n) : z ∣ n.lcmUpto := by
  exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hz,hn⟩)

/-- Strictly increasing first differences give a strict secant inequality. -/
lemma secants (f : ℕ → ℤ) (i j k : ℕ) (hi : i < j) (hj : j < k)
    (h : ∀ t, i ≤ t → t+1 < k → f (t+1) - f t < f (t+2) - f (t+1)) :
    ((k:ℤ)-j)*(f j-f i) < ((j:ℤ)-i)*(f k-f j) := by
  let d := fun t => f (t+1) - f t
  have hm : ∀ u v, i ≤ u → u < v → v < k → d u < d v := by
    intro u v hu hv
    induction v, hv using Nat.le_induction with
    | base => exact fun hk => h u hu hk
    | succ t ht ih =>
      intro htk
      exact (ih (by omega)).trans (h t (by omega) htk)
  have h1 : f j-f i < ((j:ℤ)-i)*d j := by
    rw [← sum_Ico_sub f hi.le]
    have hsum : (∑ t ∈ Ico i j, d t) < ∑ _t ∈ Ico i j, d j := by
      apply sum_lt_sum_of_nonempty ⟨i,mem_Ico.mpr ⟨le_rfl,hi⟩⟩
      intro t ht
      obtain ⟨hlt,htu⟩ := mem_Ico.mp ht
      exact hm t j hlt htu hj
    rw [sum_const,Nat.card_Ico,nsmul_eq_mul, Nat.cast_sub hi.le] at hsum
    exact hsum
  have h2 : ((k:ℤ)-j)*d j ≤ f k-f j := by
    rw [← sum_Ico_sub f hj.le]
    have hsum : (∑ _t ∈ Ico j k, d j) ≤ ∑ t ∈ Ico j k, d t := by
      apply sum_le_sum
      intro t ht
      obtain ⟨hlt,htu⟩ := mem_Ico.mp ht
      rcases hlt.eq_or_lt with rfl|e
      · exact le_rfl
      exact (hm j t hi.le e htu).le
    rw [sum_const,Nat.card_Ico,nsmul_eq_mul, Nat.cast_sub hj.le] at hsum
    exact hsum
  calc
    _ < ((k:ℤ)-j)*(((j:ℤ)-i)*d j) := mul_lt_mul_of_pos_left h1 (by omega)
    _ = ((j:ℤ)-i)*(((k:ℤ)-j)*d j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by omega)

lemma second_difference (r t : ℕ) (ht : t+2 ≤ r) :
    (((r.choose (t+2) : ℤ)-r.choose (t+1)) - ((r.choose (t+1) : ℤ)-r.choose t)) *
      ((r:ℤ)-t)*(t+2) =
      (r.choose (t+1) : ℤ) * (((r:ℤ)-2*(t+1))^2-(r+2)) := by
  have h1 := Nat.choose_succ_right_eq r t
  have h2 := Nat.choose_succ_right_eq r (t+1)
  zify [show t ≤ r by omega,show t+1 ≤ r by omega] at h1 h2
  linear_combination -(t+2:ℤ)*h1+((r:ℤ)-t)*h2

lemma curvature_sign (r t : ℕ) (ht : 2*(t+2) ≤ r) :
    let a := (r.choose (t+1):ℤ) - r.choose t
    let b := (r.choose (t+2):ℤ) - r.choose (t+1)
    ((r+2 < (r-2*(t+1))^2) → a < b) ∧
    (((r-2*(t+1))^2 < r+2) → b < a) := by
  dsimp only
  have h := second_difference r t (by omega)
  have hc : (0:ℤ) < r.choose (t+1) := by
    exact_mod_cast Nat.choose_pos (by omega : t+1 ≤ r)
  have hp : (0:ℤ) < (r-t:ℤ)*(t+2) := mul_pos (by omega) (by omega)
  rw [mul_assoc] at h
  constructor
  · intro e
    zify [show 2*(t+1) ≤ r by omega] at e
    have h1 := mul_pos hc (sub_pos.mpr e)
    rw [←h] at h1
    exact sub_pos.mp (pos_of_mul_pos_left h1 hp.le)
  · intro e
    zify [show 2*(t+1) ≤ r by omega] at e
    have h1 := mul_neg_of_pos_of_neg hc (sub_neg.mpr e)
    rw [←h] at h1
    exact sub_neg.mp (neg_of_mul_neg_left h1 hp.le)

lemma upper_prime_gap (r i j k : ℕ) (hi : i < j) (hj : j < k) (hk : 2*k ≤ r)
    (hap : 2*r.choose j = r.choose i + r.choose k) :
    ∀ p : ℕ, r-j < p → p ≤ r-i → ¬ p.Prime := by
  intro p hp hq pp
  have ha : p ∣ (r-i).choose (j-i) := pp.dvd_choose (by omega) (by omega) hq
  have hd := (shared_factors (cross_products r i j k hi hj (by omega) hap)).1
  rcases pp.dvd_mul.mp (ha.trans hd) with h|h
  · obtain ⟨z,hl,hu,hz⟩ := prime_interval pp (by omega) h
    have := Nat.le_of_dvd (show 0 < z by omega) hz
    omega
  · obtain ⟨z,hl,hu,hz⟩ := prime_interval pp (by omega) h
    have := Nat.le_of_dvd (show 0 < z by omega) hz
    omega
lemma strip_dvd {n b t : ℕ} (hb : 0 < b) (hn : b ≤ n)
    (h : ∀ z, n-b < z → z ≤ n → z ∣ t) : b * n.choose b ∣ t := by
  induction b, hb using Nat.le_induction generalizing n with
  | base => simpa using h n (by omega) le_rfl
  | succ b hb ih =>
    obtain _|n := n
    · omega
    apply adjacent_dvd hb (by omega)
    · exact ih (by omega) (fun z hl hu => h z (by omega) (by omega))
    · exact ih (by omega) (fun z hl hu => h z (by omega) hu)


/-- Keep the lower endpoint when passing from differences to an lcm.
Each member of a strip divides the strip binomial times a short lcm. -/
lemma short_multiple {n b z : ℕ} (hb : b ≤ n) (hl : n-b < z) (hu : z ≤ n) :
    z ∣ b.lcmUpto * n.choose b := by
  let s := n-z
  have hs : s+1 ≤ b := by dsimp [s]; omega
  have he : (s+1)*b.choose (s+1) ∣ b.lcmUpto :=
    strip_dvd (by omega) hs (fun a ha hu => divides_lcm (by omega) hu)
  have h : z ∣ n.choose b * ((s+1)*b.choose (s+1)) := by
    have hn : n.choose (s+1) * (s+1) = n.choose s * (n-s) :=
      Nat.choose_succ_right_eq n s
    rw [mul_comm (s+1), ← mul_assoc, Nat.choose_mul hs,
      mul_right_comm, hn, show n-s=z by dsimp [s]; omega]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  rw [mul_comm]
  exact h.trans (Nat.mul_dvd_mul_left _ he)

/-- Equal gaps force divisibility by a short binomial times two factors
depending on d alone. -/
lemma transfer (j d x : ℕ) (hd : 4 ≤ d) (hx : 2*d ≤ x)
    (h : 2*(j+x+d).choose d * (j+d).choose d =
      j.choose d * (j+d).choose d + (j+x+d).choose d * (j+x).choose d) :
    (j+d).choose d ∣ (3*d).lcmUpto * (x+d).choose (3*d) * (2*d).choose d := by
  have hc := Nat.choose_mul (n := j+x+d) (k := 2*d) (s := d) (by omega)
  rw [show j+x+d-d=j+x by omega,show 2*d-d=d by omega] at hc
  have hf := (shared_factors h).2
  rw [← hc] at hf
  have hp := Nat.choose_pos (show 2*d ≤ j+x+d by omega)
  have ht := Nat.mul_pos (Nat.lcmUpto_pos (3*d))
    (Nat.choose_pos (show 3*d ≤ x+d by omega))
  apply (dvd_gcd_mul_of_dvd_mul hf).trans
  apply Nat.mul_dvd_mul _ dvd_rfl
  change Nat.gcd _ _ ∣ _
  refine (gcd_dvd_gcd (dvd_mul_left _ d) (dvd_mul_left _ (2*d))).trans ?_
  apply strip_gcd_dvd (by omega) (by omega) (Nat.mul_pos (by omega) hp) ht
  intro z hl hu
  rw [Nat.gcd_comm]
  apply strip_gcd_dvd (by omega) (by omega) (by omega) ht
  intro v vl vu
  have he : v.gcd z ∣ v-z := Nat.dvd_sub (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
  exact he.trans (short_multiple (by omega) (by omega) (by omega))

/-- Pair the extreme terms of the descending factorial. -/
lemma short_bound (d x : ℕ) (hd : 4 ≤ d) (hx : 2*d ≤ x) :
    (3*d).factorial * (x+d).choose (3*d) ≤ (x^3)^d := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  let f (i : ℕ) := x+d-i
  calc
    _ = (∏ i ∈ range (3*d), f i) * ∏ i ∈ range (3*d), f (3*d-1-i) := by
        rw [prod_range_reflect, sq]
    _ ≤ ∏ _i ∈ range (3*d), x^2 := by
        rw [← prod_mul_distrib]
        apply prod_le_prod (fun _ _ => Nat.zero_le _)
        intro i hi
        have hi' := mem_range.mp hi
        have ht : f i + f (3*d-1-i) ≤ 2*x := by dsimp [f]; omega
        have he := Nat.pow_le_pow_left ht 2
        zify at he ⊢
        nlinarith only [he, sq_nonneg
          ((f i : ℤ) - (f (3*d-1-i) : ℤ))]
    _ = _ := by rw [prod_const,card_range,← pow_mul,← pow_mul,← pow_mul]; ring_nf

lemma size_bound (h₁ : H1) (j d x : ℕ) (hd : 4 ≤ d) (hx : 2*d ≤ x)
    (h : 2*(j+x+d).choose d * (j+d).choose d =
      j.choose d * (j+d).choose d + (j+x+d).choose d * (j+x).choose d) :
    j * d^2 ≤ 25 * x^3 := by
  have hlow : j^d ≤ d.factorial * (j+d).choose d := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    calc
      _ = ∏ _i ∈ range d, j := by rw [prod_const, card_range]
      _ ≤ _ := by
        apply prod_le_prod (fun _ _ => Nat.zero_le _)
        intro i hi
        have := mem_range.mp hi
        omega
  have hu := Nat.le_of_dvd
    (Nat.mul_pos (Nat.mul_pos (Nat.lcmUpto_pos _)
      (Nat.choose_pos (by omega : 3*d ≤ x+d))) (Nat.choose_pos (by omega : d ≤ 2*d)))
    (transfer j d x hd hx h)
  apply (Nat.pow_le_pow_iff_left (by omega : d ≠ 0)).mp
  rw [mul_pow, mul_pow 25]
  calc
    _ ≤ d.factorial * ((3*d).lcmUpto * (x+d).choose (3*d) * (2*d).choose d) *
        (d^2)^d := Nat.mul_le_mul_right _ (hlow.trans (Nat.mul_le_mul_left _ hu))
    _ = ((3*d).lcmUpto * (2*d).choose d * d.factorial * (d^2)^d) *
        (x+d).choose (3*d) := by ring
    _ ≤ 25^d * (3*d).factorial * (x+d).choose (3*d) :=
        Nat.mul_le_mul_right _ (h₁ d hd)
    _ ≤ 25^d * (x^3)^d := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (short_bound d x hd hx)

lemma curved (r i d : ℕ) (hd : 4 ≤ d) (hk : 2*(i+2*d) ≤ r)
    (hap : 2*r.choose (i+d) = r.choose i + r.choose (i+2*d)) :
    (r-2*(i+2*d)+2)^2 ≤ r+2 := by
  by_contra! hn
  have he := secants (fun t => (r.choose t:ℤ)) i (i+d) (i+2*d) (by omega) (by omega)
    (fun t _ ht => (curvature_sign r t (by omega)).1
      (hn.trans_le (Nat.pow_le_pow_left (by omega) 2)))
  rw [show (r.choose (i+2*d):ℤ)-r.choose (i+d) =
      (r.choose (i+d):ℤ)-r.choose i by omega,
    show ((i+2*d:ℕ):ℤ)-(i+d:ℕ)=((i+d:ℕ):ℤ)-i by omega] at he
  exact lt_irrefl _ he

/-- The polynomial estimates avoid any optimization over real variables. -/
lemma small_limits (j d x : ℕ) (hd : 4 ≤ d) (hx : 2*d ≤ x)
    (hg : d*(x-d) < j+d) (hsize : j*d^2 ≤ 25*x^3)
    (hs : 2*j+x ≤ 500*d^2) (hc : (x-2*d+2)^2 ≤ 2*j+x+2) :
    x ≤ 25*d ∧ d < 1600 := by
  have hu : x ≤ 25*d := by
    by_contra! h
    have ht := Nat.pow_le_pow_left (show 23*d ≤ x-2*d+2 by omega) 2
    nlinarith
  refine ⟨hu, ?_⟩
  by_contra! hbig
  rcases le_total x (4*d) with he|he
  · have ht := Nat.mul_le_mul_left (25*x) (Nat.pow_le_pow_left he 2)
    have hj : j ≤ 400*x := by
      apply (Nat.mul_le_mul_right_iff (show 0 < d^2 by positivity)).mp
      nlinarith only [ht,hsize]
    have hcut := Nat.mul_le_mul hbig (show x ≤ 4*(x-d-1) by omega)
    have heq : d*(x-d) = d*(x-d-1)+d := by
      rw [← Nat.mul_succ,show (x-d-1).succ=x-d by omega]
    nlinarith only [hj,hcut,hg,heq]
  · have hh : (x-2*d)^2 ≤ 2*j := by
      have hh' : x ≤ 4*(x-2*d) := by omega
      nlinarith only [hh',hc]
    have hpoly : x^3 ≤ 31*d*(x-2*d)^2 := by
      zify [hx] at hu he ⊢
      have hp := mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr he))
        (show (0:ℤ) ≤ x-2*d by omega)
      have hq := mul_nonneg (sq_nonneg (d:ℤ)) (show (0:ℤ) ≤ 34*x-76*d by omega)
      nlinarith only [hp,hq]
    have hlin : j*d^2 ≤ 1550*(j*d) := by
      nlinarith only [hsize,hpoly,Nat.mul_le_mul_left (31*d) hh]
    have hj : 0 < j := by
      have := Nat.mul_le_mul_left d (show 2 ≤ x-d by omega)
      omega
    have hs' : (j*d)*d ≤ (j*d)*1550 := by nlinarith only [hlin]
    have := (Nat.mul_le_mul_left_iff (show 0 < j*d by positivity)).mp hs'
    omega

lemma large_limits (j d x w : ℕ) (hd : 4 ≤ d) (hsize : j*d^2 ≤ 25*x^3)
    (hl : 500*d^2 ≤ 2*j+x) (hc : x^2 ≤ 2*j+x+d^2)
    (hw : 1 ≤ w) (hlim : d^2 ≤ 900*w^3) (hb : 10*(2*j+x)*w ≤ 3*(d^2)^2) :
    w ≤ 781 ∧ 1600*w ≤ d^2 ∧ x ≤ 2^48 := by
  let r := 2*j+x
  have hr : 8000 ≤ r := by dsimp [r]; nlinarith
  have he : 500*x^2 ≤ 501*r := by dsimp [r]; omega
  have hj : 79*r ≤ 160*j := by
    have ht : 80*x ≤ r := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      nlinarith only [he, Nat.mul_le_mul_left r hr, hr]
    dsimp [r] at *
    omega
  have he' : 79*d^2 ≤ 4008*x := by
    apply (Nat.mul_le_mul_left_iff (show 0 < r by omega)).mp
    nlinarith only [Nat.mul_le_mul_right (d^2) hj, hsize, Nat.mul_le_mul_right x he]
  have hh : (d^2)^2 ≤ 2601*r := by
    nlinarith only [Nat.pow_le_pow_left he' 2, he, hr]
  have hb' : 10*r*w ≤ 3*(d^2)^2 := hb
  have hw' : w ≤ 781 := by
    apply (Nat.mul_le_mul_left_iff (show 0 < r by omega)).mp
    nlinarith only [hb',hh,hr]
  refine ⟨hw', ?_, ?_⟩
  · apply (Nat.mul_le_mul_left_iff (show 0 < d^2 by positivity)).mp
    nlinarith only [Nat.mul_le_mul_right w hl,hb,Nat.zero_le (d^2*w)]
  · have hsmall : 10*r ≤ 3*(d^2)^2 := by
      nlinarith only [Nat.mul_le_mul_left r hw,hb']
    have hx' : x^2 ≤ r+d^2 := hc
    have hD : d^2 ≤ 2^39 := by
      have hh' := Nat.pow_le_pow_left hw' 3
      norm_num at hh' ⊢
      omega
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    have hbnd := Nat.pow_le_pow_left hD 2
    norm_num at hbnd ⊢
    omega

/-- Equal spacings of at least four are impossible under the four estimates. -/
theorem exclusion (h₁ : H1) (h₂ : H2) (h₃ : H3) (h₄ : H4)
    (r i d : ℕ) (hd : 4 ≤ d) (hk : 2*(i+2*d) ≤ r)
    (hg : d*(r-(i+d)-(i+2*d)) < i+2*d)
    (hap : 2*r.choose (i+d) = r.choose i + r.choose (i+2*d)) : False := by
  let j := i+d
  let x := r-2*j
  have hj : d ≤ j := by dsimp [j]; omega
  have hx : 2*d ≤ x := by dsimp [x,j]; omega
  have hr : 2*j+x = r := by dsimp [x,j]; omega
  have hij : i < j := by dsimp [j]; omega
  have hjk : j < i+2*d := by dsimp [j]; omega
  have hgap : d*(x-d) < j+d := by
    rw [show x-d=r-(i+d)-(i+2*d) by dsimp [x,j]; omega,
      show j+d=i+2*d by dsimp [j]; omega]
    exact hg
  have h := cross_products r i j (i+2*d) hij hjk (by omega) hap
  rw [show r-i=j+x+d by dsimp [j] at *; omega,
      show j-i=d by dsimp [j]; omega, show i+2*d-j=d by dsimp [j]; omega,
      show r-j=j+x by omega,show i+2*d=j+d by dsimp [j]; omega] at h
  have hsize := size_bound h₁ j d x hd hx h
  rcases le_total (2*j+x) (500*d^2) with hs|hl
  · have hc := curved r i d hd hk hap
    rw [show r-2*(i+2*d)=x-2*d by dsimp [x,j]; omega, ← hr] at hc
    obtain ⟨hu,hd'⟩ := small_limits j d x hd hx hgap hsize hs hc
    have hp := upper_prime_gap r i j (i+2*d) hij hjk hk hap
    rw [show r-j=j+x by omega, show r-i=j+x+d by dsimp [j] at *; omega] at hp
    exact h₃ j d x hd hd' hj hx hu hs hgap hp h
  · obtain ⟨hc,w,hw,hb,he⟩ := h₂ j d x hd hj hx hl h
    have hlim : d^2 ≤ 900*w^3 := by
      refine le_trans ?_ he.2
      exact Nat.le_mul_of_pos_left _ he.1
    obtain ⟨hw',hd',hx'⟩ := large_limits j d x w hd hsize hl hc hw hlim hb
    exact (not_lt.mpr he.2) (h₄ d w hd hw hw' hd' hlim x hx' he.1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a062730_R2.H1 := by
  intro h₁ h₂ h₃ h₄ r i d _ hd hk hg hap
  exact (exclusion h₁ h₂ h₃ h₄ r i d hd hk hg hap).elim

end OMA.R_oeis_a062730_R2_H1_R2
