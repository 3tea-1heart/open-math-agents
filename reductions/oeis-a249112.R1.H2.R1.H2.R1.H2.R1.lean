import OMAReductions.R_oeis_a249112_R1_H2_R1_H2_R1

-- Reduction oeis-a249112.R1.H2.R1.H2.R1.H2.R1 of step oeis-a249112.R1.H2.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a249112_R1_H2_R1_H2_R1_H2_R1

-- A249112 was formalized by @keiichisince1986-bot. This is the remaining
-- tail in the range split by @dvelkow. We use the same factorial test as
-- in proofs/oeis-a249112.R1.H2.R1.H2.R1.H1.lean, with a variable cutoff.
-- The lemma every_progression proves an infinite family of cases without
-- either estimate. The final argument applies the two estimates at n.

-- Let f(k) = n + k(k+1)/2. Sieve out divisors up to z = floor(sqrt n).
-- The sieve has period 2d with d = z!, and C is its count on a full period.
-- lift_iff below shows exactly what these local classes represent.
-- The following two estimates are conjectural. Both were tested for every
-- 16735 ≤ n ≤ 20000 using the product of local proportions to evaluate C/(2d).

-- H1 bounds the number S of survivors in [1,n] from below by two plus
-- four fifths of the count predicted by the full period.
def H1 : Prop :=
  ∀ n : ℕ, 16734 < n →
    let d := n.sqrt.factorial
    let f := fun k : ℕ => n + k*(k+1)/2
    let C := ((Finset.range (2*d)).filter fun k => (f k).Coprime d).card
    let S := ((Finset.Icc 1 n).filter fun k => (f k).Coprime d).card
    4*n*C ≤ 5*(2*d)*(S-2)

-- H2 bounds a sum of incidences by the same four fifths. For each
-- z < p ≤ n, count survivors in the roots of f modulo p with f(k) ≥ p².
-- A value with several qualifying prime divisors may be charged repeatedly.
def H2 : Prop :=
  ∀ n : ℕ, 16734 < n →
    let d := n.sqrt.factorial
    let f := fun k : ℕ => n + k*(k+1)/2
    let C := ((Finset.range (2*d)).filter fun k => (f k).Coprime d).card
    let P := (Finset.Ioc n.sqrt n).filter Nat.Prime
    let B := ∑ p ∈ P, ((Finset.Icc 1 n).filter fun k =>
      (f k).Coprime d ∧ p*p ≤ f k ∧ p ∣ f k).card
    5*(2*d)*B ≤ 4*n*C

lemma twice (k : ℕ) : 2*(k*(k+1)/2) = k*(k+1) :=
  Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one k)

lemma cancel2 {a b m : ℕ} (hm : 0 < m) (he : 2*a ≡ 2*b [MOD 2*m]) :
    a ≡ b [MOD m] := by
  have h := Nat.ModEq.cancel_left_div_gcd (by omega : 0 < 2*m) he
  rwa [Nat.gcd_eq_right (dvd_mul_right 2 m), Nat.mul_div_cancel_left m (by decide : 0 < 2)] at h

lemma local_T {k j p : ℕ} (hp : p.Prime) (h : k ≡ j [MOD p^2]) :
    (k*(k+1)/2) ≡ (j*(j+1)/2) [MOD p] := by
  have e : 2*(k*(k+1)/2) ≡ 2*(j*(j+1)/2) [MOD p^2] := by
    rw [twice,twice]
    exact h.mul (h.add_right 1)
  by_cases h2 : p = 2
  · subst p
    exact cancel2 (by decide) e
  · have hc := (Nat.coprime_primes hp Nat.prime_two).mpr h2
    exact Nat.ModEq.cancel_left_of_coprime hc
      (e.of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0)))

-- For each prime divisor p of the modulus, prescribe index 0 or 1
-- according as p does not divide s or does. Use moduli p² so division by
-- two in the triangular number is harmless even for p = 2.
lemma admissible (s m : ℕ) (hm : 0 < m) : ∃ t : ℕ, (s+(t*(t+1)/2)).Coprime m := by
  let a := fun p : ℕ => if p ∣ s then 1 else 0
  let P := m.primeFactors
  have pr (p : ℕ) (hp : p ∈ P) : p.Prime := (Nat.mem_primeFactors.mp hp).1
  obtain ⟨t,ht⟩ := Nat.chineseRemainderOfFinset a (fun p => p^2) P
    (fun p hp => pow_ne_zero 2 (pr p hp).ne_zero)
    (fun p hp q hq hne =>
      (((Nat.coprime_primes (pr p hp) (pr q hq)).mpr hne).pow_left 2).pow_right 2)
  refine ⟨t, Nat.coprime_of_dvd' ?_⟩
  intro p hp hd hpm
  have h := (local_T hp (ht p (Nat.mem_primeFactors.mpr ⟨hp,hpm,hm.ne'⟩))).add_left s
  have he : p ∣ s + (a p * (a p+1) / 2) := Nat.dvd_of_mod_eq_zero (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  by_cases e : p ∣ s
  · simp [a,e] at he
    exact (Nat.dvd_add_right e).mp he
  · simp [a,e] at he

-- For the unconditional progression result we need close primes.
-- Keep integers up to L separate and group larger p by floor(sqrt(16p)).
lemma big_bucket (L p : ℕ) (hp : L < p) : L < (if p ≤ L then p else L + Nat.sqrt (16*p)) := by
  rw [if_neg (by omega : ¬ p ≤ L)]
  have h : 1 ≤ Nat.sqrt (16*p) := Nat.le_sqrt.mpr (by omega)
  omega

lemma sq_bucket (L p : ℕ) (hp : 0 < p) :
    (if p ≤ L then p else L + Nat.sqrt (16*p)) * (if p ≤ L then p else L + Nat.sqrt (16*p)) ≤ (2*L*L+32)*p := by
  have h : L * L ≤ L * L * p := by simpa using Nat.mul_le_mul_left (L*L) hp
  split
  · nlinarith
  · nlinarith [Nat.sqrt_le (16*p), sq_nonneg ((L : ℤ) - ↑(Nat.sqrt (16*p)))]

lemma same_bucket {L p q : ℕ} (hpq : p < q) (e : (if p ≤ L then p else L + Nat.sqrt (16*p)) = (if q ≤ L then q else L + Nat.sqrt (16*q))) :
    L < p ∧ (q-p)^2 ≤ p := by
  have hp : L < p := by
    by_contra! hc
    rw [if_pos hc] at e
    by_cases h : q ≤ L
    · rw [if_pos h] at e
      omega
    · have hq := big_bucket L q (by omega)
      omega
  refine ⟨hp,?_⟩
  rw [if_neg (by omega : ¬p ≤ L), if_neg (by omega : ¬q ≤ L)] at e
  have hs := Nat.sqrt_le (16*p)
  have ht := Nat.lt_succ_sqrt (16*q)
  rw [← Nat.add_left_cancel e, Nat.succ_eq_add_one] at ht
  have h : 8*(q-p) ≤ Nat.sqrt (16*p) := by
    nlinarith [Nat.sub_add_cancel hpq.le]
  nlinarith

open ArithmeticFunction
-- Use the divergence theorem for the prime part of the von Mangoldt
-- series in one reduced residue class.
lemma apDiverges {m a : ℕ} [NeZero m] (hc : a.Coprime m) :
    ¬ Summable (fun p : {p : ℕ // p.Prime ∧ p ≡ a [MOD m]} =>
      Real.log (p.val : ℝ) / (p.val : ℝ)) := by
  let S := { p : ℕ | p.Prime ∧ p ≡ a [MOD m] }
  let f := fun p : ℕ => Real.log (p : ℝ) / (p : ℝ)
  intro hs
  apply vonMangoldt.not_summable_residueClass_prime_div ((ZMod.isUnit_iff_coprime _ _).mpr hc)
  have hid : S.indicator f =
      (fun p : ℕ => (if p.Prime then vonMangoldt.residueClass (a : ZMod m) p else 0) / (p : ℝ)) := by
    ext p
    by_cases hp : p.Prime
    · simp [S, f, Set.indicator, hp, vonMangoldt.residueClass, vonMangoldt_apply_prime hp,
        ZMod.natCast_eq_natCast_iff]
      split <;> simp
    · simp [S, Set.indicator, hp]
  rw [← hid]
  exact (summable_subtype_iff_indicator (s:=S) (f:=f)).mp hs

lemma log_comparison {p b K : ℝ} (hp : 0 < p) (hb : 0 < b) (hk : 1 ≤ K)
    (hk' : b*b ≤ K*p) :
    Real.log p / p ≤ (4*K) * (1 / (b ^ (3/2:ℝ))) := by
  have hkpos : 0 < K := by linarith
  have hk1 : K ^ (3/4:ℝ) ≤ K := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hk (by norm_num : (3/4:ℝ) ≤ 1)
  have he : b ^ (3/2:ℝ) ≤ K * p ^ (3/4:ℝ) := by
    have ht := Real.rpow_le_rpow (by positivity) hk' (by norm_num : 0 ≤ (3/4:ℝ))
    rw [Real.mul_rpow hkpos.le hp.le, ← pow_two, ← Real.rpow_two,
      ← Real.rpow_mul hb.le, show (2:ℝ) * (3/4) = 3/2 by norm_num] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right hk1 (by positivity))
  have hlog := Real.log_le_rpow_div hp.le (by norm_num : (0:ℝ) < 1/4)
  rw [← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ hp (by positivity)).mpr
  calc
    _ ≤ (p ^ (1/4:ℝ) / (1/4)) * (K * p ^ (3/4:ℝ)) :=
      mul_le_mul hlog he (by positivity) (by positivity)
    _ = 4*K * (p ^ (1/4:ℝ) * p ^ (3/4:ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hp, show (1:ℝ)/4 + 3/4 = 1 by norm_num, Real.rpow_one]

-- A positive integer label bounded by a constant times sqrt(p) cannot
-- be injective on those primes, by comparison with the 3/2 series.
lemma apCollision {m a : ℕ} [NeZero m] (hc : a.Coprime m)
    (b : ℕ → ℕ) (K : ℕ) (hk : 1 ≤ K) (hb : ∀ p, p.Prime → 0 < b p)
    (hK : ∀ p, p.Prime → b p * b p ≤ K * p) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≡ a [MOD m] ∧ p < q ∧ b p = b q := by
  by_contra! hn
  let S := {p : ℕ // p.Prime ∧ p ≡ a [MOD m]}
  let j := fun p : S => b p.val
  have hin : Function.Injective j := by
    intro p q h
    apply Subtype.ext
    rcases lt_trichotomy p.val q.val with hlt | he | hgt
    · exact (hn _ _ p.property.1 q.property.1 p.property.2 hlt h).elim
    · exact he
    · exact (hn _ _ q.property.1 p.property.1 q.property.2 hgt h.symm).elim
  apply apDiverges hc
  have hs : Summable (fun i : ℕ => 1 / (i : ℝ) ^ (3/2:ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  refine Summable.of_nonneg_of_le ?_ ?_ ((hs.comp_injective hin).mul_left (4*(K : ℝ)))
  · intro p
    have h : (1:ℝ) ≤ p.val := by exact_mod_cast p.property.1.pos
    exact div_nonneg (Real.log_nonneg h) (by positivity)
  intro p
  exact log_comparison (by exact_mod_cast p.property.1.pos) (b := (b p.val : ℝ))
    (by exact_mod_cast hb _ p.property.1) (K := (K : ℝ)) (by exact_mod_cast hk)
    (by exact_mod_cast hK _ p.property.1)

-- Include the residue modulo D in the label. A collision gives both
-- the upper bound on the gap and our desired divisibility.
lemma closeAP {m a : ℕ} [NeZero m] (hc : a.Coprime m) (L D : ℕ) (hd : 0 < D) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≡ a [MOD m] ∧ p < q ∧
      L < p ∧ (q-p)^2 ≤ p ∧ D ∣ q-p := by
  let bucket (L p : ℕ) := if p ≤ L then p else L + Nat.sqrt (16*p)
  let box (L D p : ℕ) := D * bucket L p + p%D
  let C := 2*L*L+32
  have hp (p : ℕ) (h : p.Prime) : 0 < bucket L p := by
    by_cases he : p ≤ L
    · simpa only [bucket,if_pos he] using h.pos
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (big_bucket _ _ (lt_of_not_ge he))
  have hb (p : ℕ) (h : p.Prime) : 0 < box L D p :=
    Nat.add_pos_left (Nat.mul_pos hd (hp p h)) _
  have hK (p : ℕ) (h : p.Prime) :
      box L D p * box L D p ≤ ((2*D)^2*C)*p := by
    have e : box L D p ≤ 2*D*bucket L p := by
      have he : D ≤ D*bucket L p := by simpa using Nat.mul_le_mul_left D (hp p h)
      dsimp only [box]
      nlinarith [Nat.mod_lt p hd]
    calc
      _ ≤ (2*D*bucket L p)^2 := by simpa [pow_two] using Nat.mul_le_mul e e
      _ = (2*D)^2*(bucket L p * bucket L p) := by ring
      _ ≤ (2*D)^2*(C*p) := Nat.mul_le_mul_left _ (sq_bucket L p h.pos)
      _ = _ := by ring
  obtain ⟨p,q,hp',hq,ha,hpq,he⟩ :=
    apCollision hc _ _ (show 1 ≤ (2*D)^2*C by unfold C; exact Nat.succ_le_of_lt (by positivity)) hb hK
  dsimp only [box] at he
  have he₁ : bucket L p = bucket L q := by
    have hmp := Nat.mod_lt p hd
    have hmq := Nat.mod_lt q hd
    have hu : D * bucket L p < D * (bucket L q+1) := by
      rw [Nat.mul_succ]
      omega
    have hv : D * bucket L q < D * (bucket L p+1) := by
      rw [Nat.mul_succ]
      omega
    have h₁ := Nat.lt_of_mul_lt_mul_left hu
    have h₂ := Nat.lt_of_mul_lt_mul_left hv
    omega
  obtain ⟨hL,hs⟩ := same_bucket hpq he₁
  rw [he₁] at he
  exact ⟨p,q,hp',hq,ha,hpq,hL,hs,(Nat.modEq_iff_dvd' hpq.le).mp (Nat.add_left_cancel he)⟩

-- Put u = 2t+1 and v = (q-p)/u. Then k = v-t-1 satisfies
-- T(k+u)-T(k) = q-p, and T(k) agrees with T(t) modulo m.
lemma two_shifts {s m p q t N : ℕ} (hm : 0 < m) (hp : p.Prime) (hq : q.Prime)
    (hs : p ≡ s + (t*(t+1)/2) [MOD m]) (hpq : p < q) (hN : 2*N+2 < p) (hd : (q-p)^2 ≤ p)
    (hD : (2*t+1) * (2*m*(t+1)) ∣ q-p) :
    ∃ n k : ℕ, N < n ∧ n ≡ s [MOD m] ∧ 0 < k ∧
      k + (2*t+1) ≡ t [MOD 2*m] ∧ (n + (k*(k+1)/2)).Prime ∧ (n + ((k + (2*t+1))*((k + (2*t+1))+1)/2)).Prime := by
  obtain ⟨w,hw⟩ := hD
  have hw' : 0 < w := Nat.pos_of_ne_zero (by intro e; rw [e, mul_zero] at hw; omega)
  let v := 2*m*(t+1)*w
  have hv : 2*(t+1) ≤ v := by
    have ht : 2 ≤ 2*m := by omega
    exact (Nat.mul_le_mul_right _ ht).trans (Nat.le_mul_of_pos_right _ hw')
  have eq : q-p = (2*t+1)*v := by rw [hw]; unfold v; ring
  let k := v - (t+1)
  have ek : v = k+(t+1) := by omega
  have e₁ : ((k + (2*t+1))*((k + (2*t+1))+1)/2) = (k*(k+1)/2) + (q-p) := by
    rw [eq,ek]
    nlinarith [twice k, twice (k+(2*t+1))]
  have e₂ : (k*(k+1)/2) ≡ (t*(t+1)/2) [MOD m] := by
    apply cancel2 hm
    rw [twice,twice]
    have et : t*(t+1) + v*(v-(2*t+1)) = k*(k+1) := by
      zify [show 2*t+1 ≤ v by omega]
      rw [ek]
      push_cast
      ring
    have hv' : v ≡ 0 [MOD 2*m] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    rw [← et]
    simpa only [zero_mul,add_zero] using (hv'.mul_right (v-(2*t+1))).add_left (t*(t+1))
  have bound : 2*(k*(k+1)/2) ≤ p := by
    have h₁ : v ≤ q-p := eq.symm ▸ Nat.le_mul_of_pos_left _ (show 0 < 2*t+1 by omega)
    rw [twice]
    nlinarith
  have er : p-(k*(k+1)/2) ≡ s [MOD m] := by
    apply Nat.ModEq.add_left_cancel e₂
    rw [Nat.add_sub_of_le (by omega : (k*(k+1)/2) ≤ p), add_comm ((t*(t+1)/2))]
    exact hs
  have hindex : k + (2*t+1) ≡ t [MOD 2*m] := by
    have hv' : v ≡ 0 [MOD 2*m] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    rw [show k + (2*t+1) = v + t by omega]
    simpa only [zero_add] using hv'.add_right t
  refine ⟨p-(k*(k+1)/2),k,by omega,er,by omega,hindex,?_,?_⟩
  · rwa [Nat.sub_add_cancel (by omega : (k*(k+1)/2) ≤ p)]
  · rwa [e₁, ← add_assoc, Nat.sub_add_cancel (by omega : (k*(k+1)/2) ≤ p),
         Nat.add_sub_of_le hpq.le]

lemma period_eq {t k m : ℕ} (hm : 0 < m) (h : k ≡ t [MOD 2*m]) :
    (k*(k+1)/2) ≡ (t*(t+1)/2) [MOD m] := by
  apply cancel2 hm
  rw [twice,twice]
  exact h.mul (h.add_right 1)

-- Unconditional characterization of the complete-period survivors.
-- Exactly those t with s+T(t) coprime to m occur modulo 2m as the second
-- index of a pair with separation 2t+1 for arbitrarily large n = s mod m.
lemma lift_iff (s m t : ℕ) (hm : 0 < m) :
    (s + (t*(t+1)/2)).Coprime m ↔
      ∀ N : ℕ, ∃ n k : ℕ, N < n ∧ n ≡ s [MOD m] ∧ 0 < k ∧
        k + (2*t+1) ≡ t [MOD 2*m] ∧
        (n + (k*(k+1)/2)).Prime ∧ (n + ((k + (2*t+1))*((k + (2*t+1))+1)/2)).Prime := by
  constructor
  · intro ht N
    let _ : NeZero m := ⟨hm.ne'⟩
    obtain ⟨p,q,hp,hq,hs,hpq,hN,hd,hD⟩ :=
      closeAP ht (2*N+2) ((2*t+1)*(2*m*(t+1))) (by positivity)
    exact two_shifts hm hp hq hs hpq hN hd hD
  · intro h
    obtain ⟨n,k,hn,hs,_,hi,_,hp⟩ := h m
    have e := hs.add (period_eq hm hi)
    have hc := hp.coprime_iff_not_dvd.mpr
      (show ¬ n + ((k + (2*t+1))*((k + (2*t+1))+1)/2) ∣ m from fun hd => by have := Nat.le_of_dvd hm hd; omega)
    exact Nat.coprime_iff_gcd_eq_one.mpr (e.gcd_eq.symm.trans hc.gcd_eq_one)

-- In particular, the original two-prime conclusion holds unconditionally
-- for arbitrarily large inputs in every arithmetic progression.
lemma every_progression (s m N : ℕ) (hm : 0 < m) :
    ∃ n : ℕ, N < n ∧ n ≡ s [MOD m] ∧ ∃ i j : ℕ, 0 < i ∧ i < j ∧
      (n + i*(i+1)/2).Prime ∧ (n + j*(j+1)/2).Prime := by
  obtain ⟨t,ht⟩ := admissible s m hm
  obtain ⟨n,k,hn,hs,hk,_,hp,hq⟩ := (lift_iff s m t hm).mp ht N
  exact ⟨n,hn,hs,k,k+(2*t+1),hk,by omega,hp,hq⟩

-- Now fix the input. The full-period count is strictly positive.
lemma positive_period (n d : ℕ) (hd : 0 < d) :
    0 < ((Finset.range (2*d)).filter fun k => (n + (k*(k+1)/2)).Coprime d).card := by
  obtain ⟨t,ht⟩ := admissible n d hd
  let k := t % (2*d)
  have e : k ≡ t [MOD 2*d] := Nat.mod_modEq _ _
  have et := period_eq hd e
  refine Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.mod_lt t (by omega)),?_⟩⟩
  exact Nat.coprime_iff_gcd_eq_one.mpr ((et.add_left n).gcd_eq.trans ht.gcd_eq_one)

-- For any list of values between 2 and n² a composite survivor
-- contributes to the incidence sum at its least prime divisor.
lemma medium_loss (n z : ℕ) (f : ℕ → ℕ)
    (hf : ∀ k ∈ Finset.Icc 1 n, 1 < f k ∧ f k ≤ n*n) :
    ((Finset.Icc 1 n).filter fun k => (f k).Coprime z.factorial).card ≤
      ((Finset.Icc 1 n).filter fun k => (f k).Prime).card +
      ∑ p ∈ (Finset.Ioc z n).filter Nat.Prime,
        ((Finset.Icc 1 n).filter fun k => (f k).Coprime z.factorial ∧
          p*p ≤ f k ∧ p ∣ f k).card := by
  let I := Finset.Icc 1 n
  let P := (Finset.Ioc z n).filter Nat.Prime
  let good := I.filter fun k => (f k).Prime
  let R := I.filter fun k => (f k).Coprime z.factorial
  let lost := fun p => I.filter fun k =>
    (f k).Coprime z.factorial ∧ p*p ≤ f k ∧ p ∣ f k
  have cover : R ⊆ good ∪ P.biUnion lost := by
    intro k hk
    obtain ⟨hi,hc⟩ := Finset.mem_filter.mp hk
    by_cases e : (f k).Prime
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,e⟩)
    obtain ⟨h₁,h₂⟩ := hf k hi
    let p := (f k).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hsq : p*p ≤ f k := by simpa only [p,pow_two] using Nat.minFac_sq_le_self (by omega : 0 < f k) e
    have hdiv : p ∣ f k := Nat.minFac_dvd (f k)
    have hpz : z < p := by
      by_contra! hs
      exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hdiv (Nat.dvd_factorial hp.pos hs))
    have hpn : p ≤ n := by nlinarith
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,?_,?_⟩)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpz,hpn⟩,hp⟩
    · exact Finset.mem_filter.mpr ⟨hi,hc,hsq,hdiv⟩
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_biUnion_le _))

lemma conclusion (h1 : H1) (h2 : H2) (n : ℕ) (hn : 16734 < n) :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (n + k₁*(k₁+1)/2).Prime ∧
      (n + k₂*(k₂+1)/2).Prime := by
  let d := n.sqrt.factorial
  let f := fun k : ℕ => n + (k*(k+1)/2)
  let I := Finset.Icc 1 n
  let C := ((Finset.range (2*d)).filter fun k => (f k).Coprime d).card
  let S := (I.filter fun k => (f k).Coprime d).card
  let P := (Finset.Ioc n.sqrt n).filter Nat.Prime
  let B := ∑ p ∈ P, (I.filter fun k => (f k).Coprime d ∧ p*p ≤ f k ∧ p ∣ f k).card
  have hd : 0 < d := Nat.factorial_pos _
  have hc : 0 < C := positive_period n d hd
  have h₁ : 4*n*C ≤ 5*(2*d)*(S-2) := h1 n hn
  have h₂ : 5*(2*d)*B ≤ 4*n*C := h2 n hn
  have hs : 0 < S-2 := Nat.pos_of_mul_pos_left ((show 0 < 4*n*C by positivity).trans_le h₁)
  have hb : B ≤ S-2 := Nat.le_of_mul_le_mul_left (h₂.trans h₁) (by positivity)
  have hf : ∀ k ∈ I, 1 < f k ∧ f k ≤ n*n := by
    intro k hk
    have he := (Finset.mem_Icc.mp hk).2
    dsimp [f]
    constructor
    · omega
    · nlinarith [twice k]
  have hbound : S ≤ (I.filter fun k => (f k).Prime).card + B := medium_loss n n.sqrt f hf
  have h : 1 < (I.filter fun k => (f k).Prime).card := by omega
  obtain ⟨i,j,hi,hj,hij⟩ := Finset.one_lt_card_iff.mp h
  obtain ⟨him,hip⟩ := Finset.mem_filter.mp hi
  obtain ⟨hjm,hjp⟩ := Finset.mem_filter.mp hj
  rcases lt_or_gt_of_ne hij with h|h
  · exact ⟨i,j,(Finset.mem_Icc.mp him).1,h,hip,hjp⟩
  · exact ⟨j,i,(Finset.mem_Icc.mp hjm).1,h,hjp,hip⟩

theorem main : H1 → H2 → OMA.R_oeis_a249112_R1_H2_R1_H2_R1.H2 := by
  exact fun h1 h2 => conclusion h1 h2

end OMA.R_oeis_a249112_R1_H2_R1_H2_R1_H2_R1
