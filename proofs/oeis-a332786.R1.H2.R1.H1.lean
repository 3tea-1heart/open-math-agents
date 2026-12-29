import OMAReductions.R_oeis_a332786_R1_H2_R1

/-!
## A332786. A supercongruence for the mixed case

Work with rationals integral at p. The design of the reduction is due to
@parton69 (R1) and @Deldor14 (R1.H2.R1).

Write twice the truncated sum as a sum of reflected terms. Separate
indices divisible by p from the other indices. For the latter,
reflection pairs the denominators. For the former we prove a relative
form of the Jacobsthal binomial congruence using products over p-units.
Neither the harmonic estimate nor the product estimate requires that
the interval length be a power of p.
-/

namespace A332786Step
open Finset

variable {p n : ℕ} [hp : Fact p.Prime]
variable {x y a b : ℚ}

def R (p : ℕ) (x : ℚ) : Prop := padicNorm p x ≤ 1
/-- x is divisible by a, up to p-units and p-integral factors. -/
def D (p : ℕ) (a x : ℚ) : Prop := padicNorm p x ≤ padicNorm p a

lemma rn (n : ℕ) : R p (n:ℚ) := padicNorm.of_nat n
lemma ri (h : ¬ p ∣ n) : R p (1/(n:ℚ)) := by
  rw [R, padicNorm.div, padicNorm.one, (padicNorm.nat_eq_one_iff _).mpr h, div_one]
lemma R.add (hx : R p x) (hy : R p y) : R p (x+y) :=
  padicNorm.nonarchimedean.trans (max_le hx hy)
lemma R.mul (hx : R p x) (hy : R p y) : R p (x*y) :=
  (padicNorm.mul ..).trans_le (mul_le_one₀ hx (padicNorm.nonneg _) hy)
lemma D.mul (hx : D p a x) (hy : D p b y) : D p (a*b) (x*y) := by
  simpa [D] using mul_le_mul hx hy (padicNorm.nonneg _) (padicNorm.nonneg _)
lemma D.mk (hy : R p y) (e : x = a*y) : D p a x := by
  rw [D, e, padicNorm.mul]
  exact mul_le_of_le_one_right (padicNorm.nonneg _) hy
lemma D.cancel (h : D p a (x*y)) (hu : padicNorm p x = 1) : D p a y := by
  simpa [D, hu] using h
lemma dsum {s : Finset ℕ} {f : ℕ → ℚ} (hf : ∀ i ∈ s, D p a (f i)) :
    D p a (∑ i ∈ s, f i) := padicNorm.sum_le' hf (padicNorm.nonneg _)

lemma two (h5 : 5 ≤ p) : padicNorm p 2 = 1 :=
  mod_cast padicNorm.padicNorm_of_prime_of_ne (p:=p) (q:=2) (by omega)

def U (p n : ℕ) := (Icc 1 n).filter fun i => ¬ p ∣ i

lemma inside {i : ℕ} (hn : p ∣ n) (hi : i ∈ U p n) : 0 < i ∧ i < n ∧ ¬ p ∣ i := by
  obtain ⟨hi,h⟩ := mem_filter.mp hi
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  exact ⟨h1, h2.lt_of_ne (by rintro rfl; contradiction), h⟩

lemma flipU (hn : p ∣ n) (i : ℕ) (hi : i ∈ U p n) : n-i ∈ U p n := by
  obtain ⟨_,lt,nd⟩ := inside hn hi
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
    fun h => nd ((Nat.dvd_sub_iff_right lt.le hn).mp h)⟩

lemma flipP {M : Type*} [CommMonoid M] (hn : p ∣ n) (f : ℕ → M) :
    ∏ i ∈ U p n, f (n-i) = ∏ i ∈ U p n, f i :=
  prod_nbij' (n - ·) (n - ·) (flipU hn) (flipU hn)
    (fun _ hi => Nat.sub_sub_self (inside hn hi).2.1.le)
    (fun _ hi => Nat.sub_sub_self (inside hn hi).2.1.le) (fun _ _ => rfl)

lemma flipSum (hn : p ∣ n) (f : ℕ → ℚ) : ∑ i ∈ U p n, f (n-i) = ∑ i ∈ U p n, f i :=
  flipP (M := Multiplicative ℚ) hn f

lemma nz (hn : p ∣ n) {i : ℕ} (hi : i ∈ U p n) : (i:ℚ) ≠ 0 ∧ (n:ℚ) - i ≠ 0 := by
  obtain ⟨a,b,_⟩ := inside hn hi
  exact ⟨by positivity, sub_ne_zero.mpr (mod_cast b.ne')⟩

lemma tr (hn : p ∣ n) (i : ℕ) (hi : i ∈ U p n) : R p (1/(i:ℚ) * (1/((n:ℚ)-i))) := by
  obtain ⟨_,h,c⟩ := inside hn hi
  rw [← Nat.cast_sub h.le]
  exact (ri c).mul (ri (inside hn (flipU hn i hi)).2.2)

-- The multiplier q is two modulo p and one modulo the complementary
-- factor of n. Simply doubling would fail for even n.
lemma tsum (h5 : 5 ≤ p) (hn : p ∣ n) (hn0 : n ≠ 0) :
    D p (n:ℚ) (∑ i ∈ U p n, 1/(i:ℚ) * (1/((n:ℚ)-i))) := by
  obtain ⟨e,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 p hp.out.ne_one
  let q := u^(p-1)+1
  have small (k : ℕ) (hk : 0 < k) (h4 : k < 5) : (k : ZMod p) ≠ 0 := fun h => by
    have := Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff _ _).mp h)
    omega
  have hq : (q : ZMod p) = 2 := by
    simp [q, ZMod.pow_card_sub_one_eq_one ((ZMod.natCast_eq_zero_iff u p).not.mpr hu),
      one_add_one_eq_two]
  have nd : ¬ p ∣ q := by
    rw [← ZMod.natCast_eq_zero_iff, hq]
    exact_mod_cast small 2 two_pos (by omega)
  have hcq : n.Coprime q := by
    rw [he]
    exact Nat.Coprime.mul_left ((hp.out.coprime_iff_not_dvd.mpr nd).pow_left e)
      ((Nat.coprime_pow_left_iff (Nat.sub_pos_of_lt hp.out.one_lt) _ _).mp (by simp [q]))
  let f (i : ℕ) := q*i % n
  let t (i : ℕ) := 1/(i:ℚ) * (1/((n:ℚ)-i))
  have maps : ∀ i ∈ U p n, f i ∈ U p n := fun i hi => by
    have h : ¬ p ∣ f i := fun h => (inside hn hi).2.2 <|
      (hp.out.dvd_mul.mp ((Nat.dvd_mod_iff hn).mp h)).resolve_left nd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun e => h (e ▸ dvd_zero _),
      (Nat.mod_lt _ (Nat.pos_of_ne_zero hn0)).le⟩, h⟩
  have inj : Set.InjOn f (U p n) := fun i hi j hj h =>
    (Nat.ModEq.cancel_left_of_coprime hcq h).eq_of_lt_of_lt (inside hn hi).2.1 (inside hn hj).2.1
  have re : ∑ i ∈ U p n, t (f i) = ∑ i ∈ U p n, t i :=
    sum_nbij f maps inj (surjOn_of_injOn_of_card_le f maps inj le_rfl) fun _ _ => rfl
  have hq2 : padicNorm p ((q^2-1 : ℤ) : ℚ) = 1 := (padicNorm.int_eq_one_iff _).mpr fun h => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    push_cast [hq] at h
    exact small 3 (by omega) (by omega) (by linear_combination h)
  push_cast at hq2
  change D p n (∑ i ∈ U p n, t i)
  apply D.cancel _ hq2
  rw [sub_one_mul]
  nth_rw 1 [← re]
  rw [mul_sum, ← sum_sub_distrib]
  apply dsum
  intro i hi
  obtain ⟨h0,h1⟩ := nz hn hi
  obtain ⟨h2,h3⟩ := nz hn (maps i hi)
  obtain ⟨c,hc⟩ : ∃ c, f i + n*c = q*i := ⟨_, Nat.mod_add_div (q*i) n⟩
  replace hc : (f i:ℚ) + n*c = q*i := mod_cast hc
  refine D.mk (((tr hn _ (maps i hi)).mul (tr hn i hi)).mul
    (padicNorm.of_int ((q:ℤ)^2*i - f i - c*(q*i+f i)))) ?_
  push_cast [t]
  field_simp
  linear_combination ((q:ℚ)*i + f i) * hc

lemma expand {s : Finset ℕ} {f : ℕ → ℚ} {x : ℚ} (hx : R p x) (hf : ∀ i ∈ s, R p (f i)) :
    ∃ w, R p w ∧ ∏ i ∈ s, (1+x*f i) = 1 + x * (∑ i ∈ s, f i + x * w) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp [R],by simp⟩
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, R p (f j) := fun j hj => hf j (mem_insert_of_mem hj)
    obtain ⟨w,hw,eq⟩ := ih hs
    refine ⟨_,hw.add ((hf i (mem_insert_self ..)).mul
      (R.add (padicNorm.sum_le' hs zero_le_one) (hx.mul hw))),?_⟩
    rw [prod_insert hi, eq, sum_insert hi]
    ring

def block (p n k : ℕ) : ℚ := ∏ i ∈ U p n, (1 + (k:ℚ)*(1/(i:ℚ)))

lemma block_unit {k : ℕ} (h5 : 5 ≤ p) (hk : p ∣ k) : padicNorm p (block p n k + 1) = 1 := by
  have hr : ∀ i ∈ U p n, R p (1 / (i:ℚ)) := fun i hi => ri (mem_filter.mp hi).2
  obtain ⟨w,hw,eq⟩ := expand (rn k) hr
  have lt : D p k (block p n k - 1) :=
    D.mk (R.add (padicNorm.sum_le' hr zero_le_one) ((rn k).mul hw))
      (by rw [block, eq, add_sub_cancel_left])
  have h := lt_of_le_of_lt lt ((padicNorm.nat_lt_one_iff _).mpr hk)
  rw [show block p n k + 1 = 2 + (block p n k - 1) by ring,
    padicNorm.add_eq_max_of_ne (by rw [two h5]; exact h.ne'), two h5, max_eq_left h.le]

-- For P = ∏ (1 + k/i), multiply P by its reflection. The paired
-- factor is 1 + k(n+k)/(i(n-i)). Its linear term gains n from tsum,
-- and its quadratic remainder gains n since k is divisible by n.
lemma block_D {k : ℕ} (h5 : 5 ≤ p) (hn : p ∣ n) (hn0 : n ≠ 0) (hk : p ∣ k)
    (hr : D p n k) : D p ((k:ℚ)*(n+k)*n) (block p n k - 1) := by
  have he : block p n k ^ 2 =
      ∏ i ∈ U p n, (1+(k:ℚ)*(n+k)*(1/(i:ℚ) * (1/((n:ℚ)-i)))) := by
    rw [sq]
    nth_rw 2 [block]
    rw [← flipP hn, block, ← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    obtain ⟨h0,h1⟩ := nz hn hi
    rw [Nat.cast_sub (inside hn hi).2.1.le]
    field_simp
    ring
  obtain ⟨w,hw,eq⟩ := expand ((rn k).mul ((rn n).add (rn k))) (tr hn)
  have ht : D p n (k*(n+k)) := le_trans (D.mk ((rn n).add (rn k)) rfl) hr
  refine D.cancel ?_ (block_unit (n:=n) h5 hk)
  rw [show (block p n k + 1)*(block p n k - 1) = block p n k ^ 2 - 1 by ring, he, eq,
    add_sub_cancel_left]
  exact D.mul le_rfl (padicNorm.nonarchimedean.trans
    (max_le (tsum h5 hn hn0) (le_trans (D.mk hw rfl) ht)))

lemma choose_prod (n k : ℕ) :
    ((k+n).choose n:ℚ) = ∏ i ∈ Icc 1 n, (1 + (k:ℚ)*(1/(i:ℚ))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq (k+n) n)
    rw [prod_Icc_succ_top (by omega), ← ih, ← Nat.add_assoc]
    push_cast at h ⊢
    field_simp
    linarith

lemma mults (hp : 0 < p) (n : ℕ) :
    (Icc 1 (p*n)).filter (p ∣ ·) = (Icc 1 n).image (p * ·) := by
  ext j
  simp only [mem_filter, mem_Icc, mem_image]
  constructor
  · rintro ⟨⟨h1,h2⟩,k,rfl⟩
    exact ⟨k,⟨Nat.pos_of_mul_pos_left h1, Nat.le_of_mul_le_mul_left h2 hp⟩,rfl⟩
  · rintro ⟨k,⟨h1,h2⟩,rfl⟩
    exact ⟨⟨Nat.mul_pos hp h1, Nat.mul_le_mul_left _ h2⟩, dvd_mul_right ..⟩

-- The choice of the factor with smaller valuation can be made in either
-- order by binomial symmetry. The two arguments below are p*n and p*k.
lemma jac {k : ℕ} (h5 : 5 ≤ p) (hn : 0 < n) (hk : 0 < k) :
    D p ((↑(p*n):ℚ)*↑(p*k)*↑(p*(k+n))*↑((k+n).choose n))
      (((p*(k+n)).choose (p*n):ℚ) - ((k+n).choose n:ℚ)) := by
  wlog h : D p (↑(p*n)) ↑(p*k) generalizing n k
  · have H := this (n:=k) (k:=n) hk hn (le_of_not_ge h)
    rw [Nat.add_comm n k, mul_comm (↑(p*k):ℚ),
      Nat.choose_symm_of_eq_add (show p*(k+n) = p*k + p*n from Nat.mul_add ..),
      Nat.choose_symm_of_eq_add (show k+n = k+n from rfl)] at H
    exact H
  have hp0 := hp.out.pos
  have hs : ((p*(k+n)).choose (p*n):ℚ) = ((k+n).choose n : ℚ)*block p (p*n) (p*k) := by
    rw [Nat.mul_add, choose_prod, choose_prod,
      ← prod_filter_mul_prod_filter_not (Icc 1 (p*n)) (p ∣ ·), mults hp0,
      prod_image (mul_right_injective₀ hp0.ne').injOn, block, U]
    refine congrArg (· * _) (prod_congr rfl fun i _ => ?_)
    have : (p:ℚ) ≠ 0 := mod_cast hp0.ne'
    push_cast
    field_simp
  rw [hs, ← mul_sub_one]
  exact le_trans (D.mul (le_rfl : D p (((k+n).choose n:ℕ):ℚ) _)
    (block_D h5 (dvd_mul_right p n) (Nat.mul_pos hp0 hn).ne' (dvd_mul_right p k) h))
    (le_of_eq (congrArg _ (by push_cast; ring)))

def W (n i : ℕ) : ℚ := ((n.choose i : ℚ) + 1)/i
def S (n : ℕ) : ℚ := ∑ i ∈ Icc 1 n, W n i

lemma lower {i n : ℕ} (hi : 0 < i) (hn : 0 < n) :
    (n.choose i:ℚ)*i = (n:ℚ)*↑((n-1).choose (i-1)) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact_mod_cast (Nat.add_one_mul_choose_eq n i).symm

lemma doubling (n : ℕ) : S n = 2 * ∑ i ∈ Icc 1 n, (2:ℚ)^(i-1)/i := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    have c := congrArg (Nat.cast : ℕ → ℚ) (Nat.sum_range_choose (n+1))
    rw [sum_range_eq_add_Ico _ (by omega), Ico_add_one_right_eq_Icc, Nat.choose_zero_right] at c
    push_cast at c
    have hW : ∀ i ∈ Icc 1 (n+1), W (n+1) i = W n i + ((n+1).choose i:ℚ)/(n+1) := by
      intro i hi
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show 0 < i from (mem_Icc.mp hi).1).ne'
      have hl := lower (i:=i+1) (n:=n+1) (by omega) (by omega)
      simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one, Nat.choose_succ_succ] at hl
      unfold W
      rw [Nat.choose_succ_succ]
      push_cast
      field_simp
      linarith
    have hstep : S (n+1) =
        S n + 1/((n:ℚ)+1) + (∑ i ∈ Icc 1 (n+1), ((n+1).choose i:ℚ))/(n+1) := by
      unfold S
      rw [sum_congr rfl hW, sum_add_distrib, ← sum_div, sum_Icc_succ_top (by omega)]
      simp [W]
    rw [hstep, ih, sum_Icc_succ_top (by omega : 1 ≤ n+1) (fun i => (2:ℚ)^(i-1)/i),
      Nat.add_sub_cancel, show ∑ i ∈ Icc 1 (n+1), ((n+1).choose i:ℚ) = 2^(n+1)-1 by linarith,
      pow_succ]
    push_cast
    ring

lemma off (h5 : 5 ≤ p) (hn : p ∣ n) (hn0 : n ≠ 0) :
    D p ((n:ℚ)^2) (∑ i ∈ U p n, W n i) := by
  apply D.cancel (x:=2) _ (two h5)
  have he : 2 * ∑ i ∈ U p n, W n i = n * (∑ i ∈ U p n, 1/(i:ℚ) * (1/((n:ℚ)-i)) +
      ∑ i ∈ U p n, (n.choose i:ℚ) * (1/(i:ℚ) * (1/((n:ℚ)-i)))) := by
    rw [two_mul]
    nth_rw 2 [← flipSum hn]
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨h0,h1⟩ := nz hn hi
    have h := (inside hn hi).2.1.le
    rw [W, W, Nat.choose_symm h, Nat.cast_sub h]
    field_simp
    ring
  rw [he, sq]
  refine D.mul le_rfl (padicNorm.nonarchimedean.trans
    (max_le (tsum h5 hn hn0) (dsum fun i hi => ?_)))
  obtain ⟨h0,_,c⟩ := inside hn hi
  refine D.mk ((rn ((n-1).choose (i-1))).mul ((ri c).mul (tr hn i hi))) ?_
  obtain ⟨_,_⟩ := nz hn hi
  field_simp
  linear_combination lower h0 (Nat.pos_of_ne_zero hn0)

-- After dividing by p*i the factor p*k is left over. Together
-- with the smaller binomial it supplies the remaining factor p*n.
lemma term (h5 : 5 ≤ p) {i : ℕ} (hi : i ∈ Icc 1 n) :
    D p ((↑(p*n):ℚ)^2) (W (p*n) (p*i) - W n i / p) := by
  obtain ⟨hi0,hu⟩ := mem_Icc.mp hi
  have hp0 : 0 < p := hp.out.pos
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hu
  rcases k.eq_zero_or_pos with rfl|hk
  · exact D.mk (y:=0) (by simp [R]) (by simp [W, div_div, mul_comm])
  have h := (jac h5 hi0 hk).mul (le_rfl : D p (1/(↑(p*i):ℚ)) _)
  have hch : ((k+i).choose i:ℚ)*k = ((k+i : ℕ):ℚ)*↑((k+i-1).choose (k-1)) := by
    rw [← Nat.choose_symm_add]
    exact lower hk (by omega)
  have : (i:ℚ) ≠ 0 := by positivity
  have : (p:ℚ) ≠ 0 := by positivity
  refine le_trans (le_of_eq (congrArg (padicNorm p) ?_))
    (le_trans h (D.mk (rn ((k+i-1).choose (k-1))) ?_))
  · unfold W
    push_cast
    field_simp
    ring
  · rw [mul_one_div, div_eq_iff (by positivity)]
    push_cast at hch ⊢
    linear_combination (p:ℚ)^3*i*(k+i)*hch

lemma step (h5 : 5 ≤ p) (hn : 0 < n) : D p ((↑(p*n):ℚ)^2) (S (p*n) - S n / p) := by
  have hp0 := hp.out.pos
  rw [S, S, ← sum_filter_add_sum_filter_not (Icc 1 (p*n)) (p ∣ ·), mults hp0,
    sum_image (mul_right_injective₀ hp0.ne').injOn, add_sub_right_comm, sum_div, ← sum_sub_distrib]
  exact padicNorm.nonarchimedean.trans (max_le (dsum fun _ hi => term h5 hi)
    (off h5 (dvd_mul_right p n) (Nat.mul_pos hp0 hn).ne'))

lemma val {a : ℕ} (h5 : 5 ≤ p) (h : D p ((p:ℚ)^a) (2*x)) :
    x = 0 ∨ (a:ℤ) ≤ padicValRat p x := by
  refine or_iff_not_imp_left.mpr fun hx => ?_
  have p0 : (p:ℚ) ≠ 0 := mod_cast hp.out.ne_zero
  replace h := D.cancel h (two h5)
  rw [D, padicNorm.eq_zpow_of_nonzero hx, padicNorm.eq_zpow_of_nonzero (pow_ne_zero _ p0),
    zpow_le_zpow_iff_right₀ (mod_cast hp.out.one_lt), padicValRat.pow,
    padicValRat.self hp.out.one_lt] at h
  omega

end A332786Step

open A332786Step in
theorem OMA.solution : OMA.R_oeis_a332786_R1_H2_R1.H1 := by
  intro p e m hp h5 hm _
  let _ : Fact p.Prime := ⟨hp⟩
  have hn : 0 < p^e*m := Nat.mul_pos (pow_pos hp.pos _) (by omega)
  dsimp only
  refine (val h5 (a := 3*(e+1)) ?_).imp_right fun h => by omega
  have h : D p ((p:ℚ)^(3*(e+1))) ((p:ℚ)^(e+1)*(S (p*(p^e*m)) - S (p^e*m)/p)) :=
    le_trans (D.mul le_rfl (step h5 hn)) (D.mk (rn (m*m)) (by push_cast; ring))
  convert h using 1
  rw [doubling, doubling, show p^(e+1)*m = p*(p^e*m) by ring]
  have : (p:ℚ) ≠ 0 := mod_cast hp.ne_zero
  have : (m:ℚ) ≠ 0 := mod_cast (by omega : m ≠ 0)
  push_cast
  field_simp
  ring
