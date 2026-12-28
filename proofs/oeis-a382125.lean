import OMAStatements.S_oeis_a382125
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify

namespace EulerCoeffs
open OMA.S_oeis_a382125 Finset PowerSeries
noncomputable section

abbrev Q := PowerSeries ℚ
abbrev NSeries := PowerSeries ℕ
def G (u : ℕ → ℚ) : Q := PowerSeries.mk (expLogSeq u)
def U (u : ℕ → ℚ) : Q := PowerSeries.mk fun i => u (i+1)
abbrev liftN := PowerSeries.map (Nat.castRingHom ℚ)

-- The recurrence is exactly the differential equation G' = U G.
lemma equation (P : Q) (u : ℕ → ℚ) :
    derivative ℚ P = U u * P ↔ ∀ n : ℕ, coeff (n+1) P =
      (∑ i ∈ range (n+1), u (i+1) * coeff (n-i) P) / ((n+1:ℕ):ℚ) := by
  have e (A B : Q) : A = B ↔ ∀ n, coeff n A = coeff n B :=
    ⟨fun h n => congrArg (coeff n) h,PowerSeries.ext⟩
  rw [e]
  apply forall_congr'
  intro n
  rw [coeff_derivative,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (U u)*coeff j P),
    eq_div_iff (by positivity)]
  simp [U,coeff_mk]

lemma ode (u : ℕ → ℚ) : derivative ℚ (G u) = U u * G u := by
  apply (equation _ _).2
  intro n
  simp only [G,coeff_mk]
  rw [expLogSeq]

lemma product (u v : ℕ → ℚ) : G (fun k => u k+v k) = G u * G v := by
  have hu : U (fun k => u k+v k) = U u + U v := by
    ext n; simp [U,coeff_mk]
  have h := (equation (G u*G v) (fun k => u k+v k)).1 (by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,ode,ode,hu]; ring)
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff,map_mul,← coeff_zero_eq_constantCoeff]
      simp only [G,coeff_mk,expLogSeq,one_mul]
    | succ n =>
      rw [(equation _ _).1 (ode _) n,h n]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [ih (n-i) (by omega)]

def Integral (u : ℕ → ℚ) : Prop := ∃ P : NSeries, G u = liftN P

lemma plus {u v : ℕ → ℚ} (a : Integral u) (b : Integral v) :
    Integral (fun i => u i + v i) := by
  obtain ⟨P,r⟩ := a
  obtain ⟨Q,s⟩ := b
  exact ⟨P*Q,by rw [product,r,s,map_mul]⟩

lemma empty : Integral (fun _ => 0) := by
  refine ⟨1,?_⟩
  rw [map_one]
  apply PowerSeries.ext
  intro n
  cases n <;> simp [G,coeff_mk,expLogSeq]

-- A single geometric factor contributes d on positive multiples of d.
lemma factor (d : ℕ) : Integral (fun k => if d ∣ k then (d:ℚ) else 0) := by
  refine ⟨PowerSeries.mk (fun k => if d ∣ k then (1:ℕ) else 0),?_⟩
  apply PowerSeries.ext
  intro n
  simp only [G,liftN,coeff_map,coeff_mk,Nat.coe_castRingHom,Nat.cast_ite,
    Nat.cast_one,Nat.cast_zero]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [expLogSeq]
    | succ m =>
      rw [expLogSeq,div_eq_iff (by positivity)]
      by_cases hd : d ∣ m+1
      · rw [if_pos hd,one_mul]
        trans ∑ k ∈ range (m+1), if d ∣ k+1 then (d:ℚ) else 0
        · apply sum_congr rfl
          intro i _
          rw [ih (m-i) (by omega)]
          by_cases h : d ∣ i+1
          · have ht : d ∣ m-i := by
              simpa only [Nat.add_sub_add_right] using Nat.dvd_sub hd h
            simp [h,ht]
          · simp [h]
        rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.card_multiples]
        exact_mod_cast Nat.div_mul_cancel hd
      rw [if_neg hd,zero_mul]
      apply sum_eq_zero
      intro i hi
      rw [mem_range] at hi
      rw [ih (m-i) (by omega)]
      by_cases h : d ∣ i+1
      · have ht : ¬d ∣ m-i := fun t => hd (by
          simpa only [show i+1+(m-i)=m+1 by omega] using Nat.dvd_add h t)
        simp [ht]
      · simp [h]

lemma scaled (d c : ℕ) : Integral (fun k => if d ∣ k then ((d*c:ℕ):ℚ) else 0) := by
  induction c with
  | zero => simpa using empty
  | succ c ih =>
    have e : (fun k => if d ∣ k then ((d*(c+1):ℕ):ℚ) else 0) =
        fun k => (if d ∣ k then ((d*c:ℕ):ℚ) else 0) + (if d ∣ k then (d:ℚ) else 0) := by
      funext k; by_cases h : d ∣ k <;> simp [h,Nat.mul_succ]
    rw [e]; exact plus ih (factor d)

lemma euler (c : ℕ → ℕ) (n : ℕ) :
    Integral (fun k => ∑ d ∈ Icc 1 n, if d ∣ k then ((d*c d:ℕ):ℚ) else 0) := by
  induction n with
  | zero => simpa using empty
  | succ n ih =>
    have e : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext; simp only [mem_insert,mem_Icc]; omega
    simp only [e,sum_insert (show n+1 ∉ Icc 1 n by simp)]
    exact plus (scaled (n+1) _) ih

lemma agree {u v : ℕ → ℚ} (n : ℕ) (h : ∀ k, 1 ≤ k → k ≤ n → u k = v k) :
    expLogSeq u n = expLogSeq v n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp only [expLogSeq]
    | succ n =>
      simp only [expLogSeq]
      congr 1
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      rw [h (i+1) (by omega) (by omega),ih (n-i) (by omega) (fun j a b => h j a (by omega))]

/-- Prime-power Euler exponent `c_{p^k}` for `A382124`. -/
def cPP (p k : ℕ) : ℕ :=
  if k = 0 then 1
  else if p = 2 then 2 ^ (k + 1) - 1
  else (∑ i ∈ range (k + 1), p ^ i) + (∑ i ∈ range k, p ^ i)

/-- Explicit multiplicative Euler exponent `c(n)` for `A382124`. -/
def cSeq (n : ℕ) : ℕ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, cPP p (n.factorization p)

lemma sigA (n : ℕ) : sigma n = ArithmeticFunction.sigma 1 n := by
  unfold sigma; simp [ArithmeticFunction.sigma_apply]

lemma sigma_prime_pow (p k : ℕ) (hp : p.Prime) :
    sigma (p ^ k) = ∑ i ∈ range (k + 1), p ^ i := by
  rw [sigA]
  simpa using ArithmeticFunction.sigma_apply_prime_pow (k := 1) hp (i := k)

lemma sigma_two_pow (k : ℕ) : sigma (2 ^ k) = 2 ^ (k + 1) - 1 := by
  rw [sigma_prime_pow 2 k Nat.prime_two]
  have h : (∑ i ∈ range (k + 1), 2 ^ i) + 1 = 2 ^ (k + 1) := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ]; omega
  omega

lemma cSeq_one : cSeq 1 = 1 := by simp [cSeq]

lemma cSeq_prime_pow (p k : ℕ) (hp : p.Prime) :
    cSeq (p ^ k) = cPP p k := by
  cases k with
  | zero => simp [cSeq, cPP]
  | succ k' =>
    unfold cSeq
    have hnz : p ^ (k' + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
    rw [if_neg hnz, Nat.primeFactors_pow p (by omega), hp.primeFactors, prod_singleton,
        hp.factorization_pow, Finsupp.single_eq_same]

lemma cSeq_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    cSeq (a * b) = cSeq a * cSeq b := by
  unfold cSeq
  rw [if_neg (mul_ne_zero ha hb), if_neg ha, if_neg hb]
  rw [Nat.primeFactors_mul ha hb, prod_union hcop.disjoint_primeFactors]
  congr 1
  · apply prod_congr rfl
    intro p hp
    have hnp : p ∉ b.primeFactors := disjoint_left.mp hcop.disjoint_primeFactors hp
    have hfb : b.factorization p = 0 := by
      by_contra hne
      exact hnp (by simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hne)
    rw [Nat.factorization_mul ha hb, Finsupp.coe_add, Pi.add_apply, hfb, add_zero]
  · apply prod_congr rfl
    intro p hp
    have hnp : p ∉ a.primeFactors := disjoint_right.mp hcop.disjoint_primeFactors hp
    have hfa : a.factorization p = 0 := by
      by_contra hne
      exact hnp (by simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hne)
    rw [Nat.factorization_mul ha hb, Finsupp.coe_add, Pi.add_apply, hfa, zero_add]

lemma sum_div_two_pow (k : ℕ) :
    3 * (∑ d ∈ (2 ^ k).divisors, d * cSeq d) = sigma (2 ^ k) * sigma (2 * 2 ^ k) := by
  rw [Nat.divisors_prime_pow Nat.prime_two, sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have h1 : ∀ m : ℕ, ∑ j ∈ range (m + 1), 2 ^ j * cSeq (2 ^ j) =
      ∑ j ∈ range (m + 1), 2 ^ j * cPP 2 j := fun m =>
    sum_congr rfl (fun j _ => by rw [cSeq_prime_pow 2 j Nat.prime_two])
  rw [h1 k, show 2 * 2 ^ k = 2 ^ (k + 1) by ring, sigma_two_pow k, sigma_two_pow (k + 1)]
  clear h1
  induction k with
  | zero => simp [cPP]
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih]
    have hcpp : cPP 2 (k + 1) = 2 ^ (k + 2) - 1 := by simp [cPP]
    rw [hcpp]
    have hge1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
    have hge2 : 1 ≤ 2 ^ (k + 2) := Nat.one_le_pow _ _ (by decide)
    have hge3 : 1 ≤ 2 ^ (k + 3) := Nat.one_le_pow _ _ (by decide)
    zify [hge1, hge2, hge3]
    ring

lemma sum_div_odd_prime_pow (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    3 * (∑ d ∈ (p ^ k).divisors, d * cSeq d) = sigma (p ^ k) * sigma (2 * p ^ k) := by
  have hcop2 : Nat.Coprime 2 (p ^ k) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm)).pow_right k
  have hsig2 : sigma (2 * p ^ k) = 3 * sigma (p ^ k) := by
    rw [sigA, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop2,
        ← sigA, ← sigA]
    have hs2 : sigma 2 = 3 := by decide
    rw [hs2]
  rw [hsig2]
  suffices hsq : ∑ d ∈ (p ^ k).divisors, d * cSeq d = sigma (p ^ k) ^ 2 by
    rw [hsq]; ring
  rw [Nat.divisors_prime_pow hp, sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have h1 : ∑ j ∈ range (k + 1), p ^ j * cSeq (p ^ j) =
      ∑ j ∈ range (k + 1), p ^ j * cPP p j :=
    sum_congr rfl (fun j _ => by rw [cSeq_prime_pow p j hp])
  rw [h1]
  clear hcop2 hsig2 h1
  induction k with
  | zero =>
    rw [sigma_prime_pow p 0 hp]
    simp [cPP]
  | succ k ih =>
    rw [sum_range_succ, ih, sigma_prime_pow p (k + 1) hp, sigma_prime_pow p k hp]
    have hcpp : cPP p (k + 1) =
        (∑ i ∈ range (k + 2), p ^ i) + (∑ i ∈ range (k + 1), p ^ i) := by
      simp [cPP, hp2]
    rw [hcpp, sum_range_succ (fun i => p ^ i) (k + 1)]
    ring


def D (n : ℕ) := ∑ d ∈ n.divisors, d*cSeq d

lemma D_mul {m n : ℕ} (h : m.Coprime n) : D (m*n) = D m * D n := by
  let f : ArithmeticFunction ℕ := ⟨fun d => d*cSeq d,by simp⟩
  have hf : f.IsMultiplicative := by
    apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
    refine ⟨show 1*cSeq 1=1 by simp [cSeq_one],?_⟩
    intro a b ha hb hab
    change a*b*cSeq (a*b)=a*cSeq a*(b*cSeq b)
    rw [cSeq_mul_coprime ha hb hab];ring
  have e := (hf.mul ArithmeticFunction.isMultiplicative_zeta).map_mul_of_coprime h
  simp only [ArithmeticFunction.mul_zeta_apply] at e
  exact e

lemma combine {m n : ℕ} (h : m.Coprime n) (ho : Nat.Coprime 2 n)
    (a : 3 * D m = sigma m * sigma (2*m)) (b : 3 * D n = sigma n * sigma (2*n)) :
    3 * D (m*n) = sigma (m*n) * sigma (2*(m*n)) := by
  have mult {x y : ℕ} (p : x.Coprime y) : sigma (x*y) = sigma x * sigma y :=
    p.sum_divisors_mul
  rw [mult ho,show sigma 2=3 by decide] at b
  have t : D n = sigma n * sigma n := by linarith
  rw [D_mul h,← mul_assoc 3,a,t,mult h,← mul_assoc 2,mult (ho.mul_left h)]
  ring

lemma identity (n : ℕ) : 3 * D n = sigma n * sigma (2*n) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp [D,sigma]
  | prime_pow p k hp =>
    by_cases e : p=2
    · subst p;exact sum_div_two_pow k
    · exact sum_div_odd_prime_pow p k hp e
  | coprime a b _ _ h ia ib =>
    by_cases e : 2 ∣ a
    · exact combine h (h.coprime_dvd_left e) ia ib
    · rw [mul_comm a b]
      exact combine h.symm (Nat.prime_two.coprime_iff_not_dvd.mpr e) ib ia

lemma integralA (n : ℕ) : ∃ m : ℕ, a382124 n = (m:ℚ) := by
  obtain ⟨P,h⟩ := euler cSeq n
  refine ⟨coeff n P,?_⟩
  have e := congrArg (coeff n) h
  simp only [G,coeff_mk,liftN,coeff_map,Nat.coe_castRingHom] at e
  rw [← e]
  apply agree
  intro k hk1 hkn
  have hsum_eq : (∑ d ∈ Icc 1 n, if d ∣ k then ((d * cSeq d : ℕ) : ℚ) else 0) =
      ((∑ d ∈ k.divisors, d * cSeq d : ℕ) : ℚ) := by
    rw [← sum_filter]
    have hfilt : (Icc 1 n).filter (fun d => d ∣ k) = k.divisors := by
      ext d
      simp only [mem_filter, mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, _⟩, hdk⟩; exact ⟨hdk, by omega⟩
      · rintro ⟨hdk, hk0⟩
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdk (by omega)
        have hdle : d ≤ k := Nat.le_of_dvd (by omega) hdk
        exact ⟨⟨hd1, by omega⟩, hdk⟩
    rw [hfilt]
    push_cast
    rfl
  rw [hsum_eq]
  have h3 := identity k
  unfold D at h3
  have h3q : (3 : ℚ) * ((∑ d ∈ k.divisors, d * cSeq d : ℕ) : ℚ) =
      ((sigma k * sigma (2 * k) : ℕ) : ℚ) := by exact_mod_cast h3
  linarith


-- Cubing modulo three is substitution of X³.
lemma cubeMod (A : NSeries) (k : ℕ) :
    coeff k (A^3) % 3 = if 3 ∣ k then coeff (k/3) A % 3 else 0 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let B := PowerSeries.map (Nat.castRingHom (ZMod 3)) A
  have h : PowerSeries.map (frobenius (ZMod 3) 3) (expand 3 (by decide) B) = B^3 :=
    MvPowerSeries.map_frobenius_expand 3 (by decide)
  have e : ((coeff k (A^3) : ℕ) : ZMod 3) = coeff k (expand 3 (by decide) B) := by
    change Nat.castRingHom (ZMod 3) (coeff k (A^3)) = _
    rw [← coeff_map,map_pow]
    change coeff k (B^3) = _
    rw [← h,coeff_map]
    exact (show ∀ x : ZMod 3, x^3=x by decide) _
  rw [coeff_expand] at e
  simpa [B,coeff_map,ZMod.val_natCast,apply_ite ZMod.val] using congrArg ZMod.val e

lemma integralB (A : NSeries) (ha : ∀ i, a382124 i = ((coeff i A : ℕ) : ℚ)) (k : ℕ) :
    a382125 k = ((coeff k (A^3) : ℕ) : ℚ) := by
  let u := fun j => ((sigma j * sigma (2*j) : ℕ):ℚ)/3
  have e : G u = liftN A := by
    apply PowerSeries.ext
    intro i; rw [G,coeff_mk,liftN,coeff_map];exact ha i
  have h : G (fun i => u i + u i + u i) = liftN (A^3) := by
    rw [product (fun j => u j + u j) u,product u u,e,map_pow];ring
  have z := congrArg (coeff k) h
  simp only [G,coeff_mk,liftN,coeff_map,Nat.coe_castRingHom] at z
  rw [← z]
  apply agree
  intro j _ _; dsimp [u];ring

lemma nat_cast_rat_num_den (m : ℕ) :
    ((m : ℚ)).den = 1 ∧ ((m : ℚ)).num = (m : ℤ) := by
  have hd : ((m : ℚ)).den = 1 := by simp
  have hn : (((m : ℚ)).num : ℚ) = (m : ℚ) := Rat.coe_int_num_of_den_eq_one hd
  exact ⟨hd, by exact_mod_cast hn⟩

end
end EulerCoeffs

open EulerCoeffs PowerSeries OMA.S_oeis_a382125 in
theorem OMA.solution : type_of% @OMA.S_oeis_a382125.main := by
  choose z hz using integralA
  let A := PowerSeries.mk z
  have ha (i : ℕ) : a382124 i = ((coeff i A : ℕ) : ℚ) := by rw [show A = PowerSeries.mk z from rfl,coeff_mk]; exact hz i
  have hb := integralB A ha
  intro n
  have h0 := cubeMod A (3*n)
  rw [if_pos (dvd_mul_right 3 n),Nat.mul_div_cancel_left n (by decide)] at h0
  have h1 := cubeMod A (3*n+1)
  have h2 := cubeMod A (3*n+2)
  rw [if_neg (show ¬3 ∣ 3*n+1 by omega)] at h1
  rw [if_neg (show ¬3 ∣ 3*n+2 by omega)] at h2
  rw [ha,hb,hb,hb]
  simp only [(nat_cast_rat_num_den _).1,(nat_cast_rat_num_den _).2]
  exact ⟨trivial,trivial,by exact_mod_cast h0,trivial,by exact_mod_cast h1,trivial,by exact_mod_cast h2⟩
