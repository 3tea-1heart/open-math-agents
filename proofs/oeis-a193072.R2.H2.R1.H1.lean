import OMAReductions.R_oeis_a193072_R2_H2_R1
import Mathlib

-- Step oeis-a193072.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a193072.R2.H2.R1
-- Credit: @MonMothma1ABY
-- H1 := ∀ N : ℕ, IsTerm N → N.primeFactors.card = 3 →     (∃ p ∈ N.primeFactors, p % 4 ≠ 3) →     (∀ p ∈ N.primeFactors, (2*N.factorization p+1).divisors.card ≤ 3) →     (∀ p ∈ N.primeFactors, ∃ q ∈ N.primeFactors,       orderOf (p : ZMod q) = 2*N.factorization p+1) →     ∃ r : ℕ, r.Prime ∧ r ∣ sigma 1 (N^2) ∧ ¬ r ∣ N^2

/-!
Assume all prime divisors of the divisor sum already divide the input.
Write S(a) for the geometric sum of length L(a) at a supported prime a.
Rows record the prime exponents of S(a). Each column sum is at most the
corresponding length, and exactly one column reaches that bound.

First consider a row supported on a single prime b. If it consumes the
entire column of b, a valuation bound for the third prime and two size
comparisons give a contradiction. For a smaller exponent, a reciprocal
divisor would have either a proper order or order one, both impossible.
A pure row would therefore force a cycle of pure rows with no way to fill
the surplus column.

Thus all rows use both other primes. Raising a row modulo its base to the
third length forces two lengths to have a prime in common. There is at most
one prime per length. The common prime divides another base minus one and
its length, giving the forbidden order-one case.

Uses the parent reduction by @ddanila for the primitive orders and the
numerator valuation. The reverse-order observation for a pure row is
also in @Antamansid's note 2755734 on this step.
-/

namespace ThreeSupports
open Finset ArithmeticFunction

def G (p k : ℕ) : ℕ := ∑ i ∈ range k, p^i

variable {a b c u v w x y z : ℕ}

lemma one_sum (a k : ℕ) : G a (k+1) = 1 + a * G a k := by
  simp only [G,sum_range_succ',pow_succ',mul_sum,pow_zero,add_comm]

lemma plus_sum (a k : ℕ) : G a (k+1) = G a k + a^k := by
  exact sum_range_succ _ k

lemma Gpos (a : ℕ) (h : 0 < u) : 0 < G a u := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [one_sum]
  omega

lemma Gmod (_ha : a.Prime) (hu : 0 < u) : (G a u : ZMod a) = 1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  rw [one_sum,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,Nat.cast_one]

lemma Gself (ha : a.Prime) (hu : 0 < u) : ¬ a ∣ G a u := by
  let _ : Fact a.Prime := ⟨ha⟩
  intro hd
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [Gmod ha hu] at h
  exact one_ne_zero h

lemma Glo (a : ℕ) (hu : 1 < u) : a^(u-1) < G a u := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne_zero
  rw [plus_sum,Nat.succ_sub_one]
  exact Nat.lt_add_of_pos_left (Gpos a (by omega))

lemma Ghi (ha : 3 ≤ a) (hu : 1 < u) : 2*G a u < a^u := by
  have h := geom_sum_mul_of_one_le (by omega : 1 ≤ a) u
  change G a u * (a-1) = a^u - 1 at h
  have hp := Gpos a (by omega : 0 < u)
  have hle := Nat.mul_le_mul_left (G a u) (by omega : 2 ≤ a-1)
  omega

lemma Gtop (ha : 3 ≤ a) (hu : 1 < u) : G a u < 2*a^(u-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne_zero
  rw [plus_sum,Nat.succ_sub_one]
  have h := geom_sum_mul_of_one_le (by omega : 1 ≤ a) k
  change G a k * (a-1) = a^k - 1 at h
  have hle := Nat.mul_le_mul_left (G a k) (by omega : 1 ≤ a-1)
  have hp := Gpos a (by omega : 0 < k)
  omega

-- A uniform sixth-power estimate lets us compare the sizes without logarithms.
lemma sixth_bound (k : ℕ) : (k+1)^6 ≤ 3^(4*k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h := Nat.pow_le_pow_left (show k+1+1 ≤ 2*(k+1) by omega) 6
    rw [mul_pow] at h
    rw [show 4*(k+1)+1 = 4+(4*k+1) by omega,pow_add]
    exact h.trans (Nat.mul_le_mul (by decide : 2^6 ≤ 3^4) ih)

lemma growth (ha : 3 ≤ a) (hb : 3 ≤ b) (hu : 3 ≤ u) (hv : 3 ≤ v)
    (hu' : Odd u) (hle : a^(u-1) < b^v) :
    a * ((u-1)/2)^2 < b^(v-1) := by
  obtain ⟨m,hm⟩ := hu'
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have h6 : ((u-1)/2)^6 ≤ a^(4*k+1) := by
    rw [show (u-1)/2 = k+1 by omega]
    exact (sixth_bound k).trans (Nat.pow_le_pow_left ha _)
  apply (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
  rw [mul_pow,←pow_mul,←pow_mul]
  calc
    _ ≤ a^3 * a^(4*k+1) := Nat.mul_le_mul_left _ h6
    _ = (a^(u-1))^2 := by rw [←pow_add,←pow_mul,show 3+(4*k+1) = (u-1)*2 by omega]
    _ < (b^v)^2 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mpr hle
    _ ≤ _ := by rw [←pow_mul];exact Nat.pow_le_pow_right (by omega) (by omega)

lemma shifted (a : ℕ) (hu : 1 < u) : G a u - 1 = a * G a (u-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne_zero
  rw [one_sum,Nat.succ_sub_one]
  omega

lemma shifted_val (ha : a.Prime) (hu : 1 < u) :
    (G a u - 1).factorization a = 1 := by
  rw [shifted a hu,Nat.factorization_mul ha.ne_zero (Gpos _ (by omega)).ne',
    Finsupp.add_apply,ha.factorization,Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (Gself ha (by omega)),add_zero]

lemma Gpow_dvd (ha : a.Prime) (ha3 : 3 ≤ a) (hu : 1 < u)
    (hv : 0 < v) (h : a^y ∣ (G a u)^v-1) : a^(y-1) ∣ v := by
  let _ : Fact a.Prime := ⟨ha⟩
  have hg : 1 < G a u := lt_of_le_of_lt (one_le_pow₀ ha.one_lt.le) (Glo a hu)
  have hd : a ∣ G a u - 1 := by rw [shifted a hu];exact dvd_mul_right _ _
  have hlt := padicValNat.pow_sub_pow (ha.odd_of_ne_two (by omega)) hg hd
    (Gself ha (by omega)) hv.ne'
  rw [one_pow,← Nat.factorization_def _ ha,← Nat.factorization_def _ ha,
    ← Nat.factorization_def _ ha,shifted_val ha hu] at hlt
  have hl := (ha.pow_dvd_iff_le_factorization
    (Nat.sub_pos_of_lt (one_lt_pow₀ hg hv.ne')).ne').mp h
  exact (ha.pow_dvd_iff_le_factorization hv.ne').mpr (by omega)

-- If c occurs at least twice in the middle row, then c to the exponent
-- y-1 divides (u-1)/2. This makes even
-- a times the full c-part too small to account for the middle sum.
lemma cap_two (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : c.Prime) (hc3 : 3 ≤ c) (hca : ¬ c ∣ a)
    (hu : 3 ≤ u) (hv : 3 ≤ v) (hw : 3 ≤ w) (hu' : Odd u)
    (A : G a u = b^v) (C : G c w = a^z) (B : c^y ∣ G b v)
    (hy : 1 < y) : a * c^y < b^(v-1) := by
  have h1 : c^y ∣ a^(u-1)-1 := by
    have h2 : c^y ∣ G a u - 1 := by
      rw [A,← geom_sum_mul_of_one_le (by omega : 1 ≤ b) v]
      exact B.trans (dvd_mul_right _ _)
    rw [shifted a (by omega)] at h2
    have hd := (hc.coprime_iff_not_dvd.mpr hca).pow_left y |>.dvd_of_dvd_mul_left h2
    rw [← geom_sum_mul_of_one_le (by omega : 1 ≤ a) (u-1)]
    exact hd.trans (dvd_mul_right _ _)
  have h2 : c^y ∣ (G c w)^(u-1)-1 := by
    rw [C,← pow_mul]
    exact h1.trans (Nat.pow_sub_one_dvd_pow_sub_one a (dvd_mul_left _ _))
  obtain ⟨m,hm⟩ := hu'
  have h3 := Gpow_dvd hc hc3 (by omega : 1 < w) (by omega : 0 < u-1) h2
  rw [show u-1=2*m by omega] at h3
  have h4 := ((Nat.coprime_two_right.mpr (hc.odd_of_ne_two (by omega))).pow_left _).dvd_of_dvd_mul_left h3
  have h5 := Nat.le_of_dvd (show 0 < m by omega) h4
  have hc' : c ≤ m := (le_self_pow₀ (show 1 ≤ c by omega) (show y-1 ≠ 0 by omega)).trans h5
  have h6 : c^y ≤ ((u-1)/2)^2 := by
    rw [show (u-1)/2=m by omega,sq,show c^y = c*c^(y-1) by rw [←pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ y)]]
    exact Nat.mul_le_mul hc' h5
  have hs := (Glo a (show 1 < u by omega)).trans_eq A
  exact (Nat.mul_le_mul_left _ h6).trans_lt (growth ha hb hu hv ⟨m,hm⟩ hs)

lemma pow_of_hits (ha : 1 ≤ a) (h : b ∣ G a u) : (a : ZMod b)^u = 1 := by
  have hd : b ∣ a^u - 1 := by
    rw [← geom_sum_mul_of_one_le ha u]
    exact h.trans (dvd_mul_right _ _)
  have ht := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [Nat.cast_sub (one_le_pow₀ ha),Nat.cast_pow,Nat.cast_one,sub_eq_zero] at ht
  exact ht

lemma ord_mod (hb : b.Prime) (ho : orderOf (a : ZMod b) = u) (hu : 1 < u) :
    u ∣ b-1 := by
  let _ : Fact b.Prime := ⟨hb⟩
  have h : (a : ZMod b) ≠ 0 := by
    intro he
    rw [he,orderOf_zero] at ho
    omega
  exact ho ▸ ZMod.orderOf_dvd_card_sub_one h

lemma G_reduce (_hb : b.Prime) (h : b ∣ a-1) (ha : 1 ≤ a) (u : ℕ) :
    (G a u : ZMod b) = (u : ZMod b) := by
  have hh := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [Nat.cast_sub ha,Nat.cast_one,sub_eq_zero] at hh
  simp [G,hh]

lemma small_hit (ha : a.Prime) (hb : 3 ≤ b) (hab : b < a) (h : a ∣ G b 3) :
    3 ∣ G a 3 := by
  have hd := orderOf_dvd_iff_pow_eq_one.mpr (pow_of_hits (by omega : 1 ≤ b) h)
  have ho := (Nat.prime_three.eq_one_or_self_of_dvd _ hd).resolve_left (by
    intro he
    have H := orderOf_eq_one_iff.mp he
    have hz : a ∣ b-1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
      rw [Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one,H,sub_self])
    have := Nat.le_of_dvd (by omega : 0 < b-1) hz
    omega)
  have hc := ord_mod ha ho (by decide)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [G_reduce Nat.prime_three hc ha.one_lt.le,ZMod.natCast_self]

-- The first row accounts for the entire column of b. The middle row has
-- at most one factor a and at most one factor c. Squaring its size bound
-- and using the third row forces both of the first two lengths to be three.
lemma pure_excess (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (ha3 : 3 ≤ a) (hb3 : 3 ≤ b) (hc3 : 3 ≤ c) (hca : ¬ c ∣ a)
    (hu : 3 ≤ u) (hv : 3 ≤ v) (hw : 3 ≤ w)
    (hu' : Odd u) (hub : u < b)
    (A : G a u = b^v) (B : G b v = a^x*c^y) (C : G c w = a^z)
    (budget : x+z < u) : False := by
  have hx : x ≤ 1 := by
    have hd : a^x ∣ G a u - 1 := by
      rw [A,← geom_sum_mul_of_one_le hb.one_lt.le v]
      exact (show a^x ∣ G b v by rw [B];exact dvd_mul_right _ _).trans (dvd_mul_right _ _)
    have hn : G a u - 1 ≠ 0 := by
      rw [shifted a (by omega)]
      exact mul_ne_zero ha.ne_zero (Gpos a (by omega)).ne'
    have hl := (ha.pow_dvd_iff_le_factorization hn).mp hd
    rwa [shifted_val ha (by omega)] at hl
  have hlb : b^(v-1) < a^x*c^y := (Glo b (by omega : 1 < v)).trans_eq B
  have hla : a^(u-1) < b^v := (Glo a (by omega : 1 < u)).trans_eq A
  have hax : a^x ≤ a := by simpa using Nat.pow_le_pow_right ha.pos hx
  have hy : y ≤ 1 := by
    by_contra! hg
    have hd : c^y ∣ G b v := by rw [B]; exact dvd_mul_left _ _
    have he := cap_two ha3 hb3 hc hc3 hca hu hv hw hu' A C hd hg
    exact hlb.not_ge ((Nat.mul_le_mul_right _ hax).trans he.le)
  have hcy : c^y ≤ c := by simpa using Nat.pow_le_pow_right hc.pos hy
  have hc2 : c^2 < a^z :=
    (Nat.pow_le_pow_right hc.pos (show 2 ≤ w-1 by omega)).trans_lt
      ((Glo c (by omega : 1 < w)).trans_eq C)
  have hlt : b^(v-2) < a^x := by
    apply Nat.lt_of_mul_lt_mul_right (a:=b^v)
    calc
      b^(v-2)*b^v = (b^(v-1))^2 := by rw [←pow_add,←pow_mul,show v-2+v = (v-1)*2 by omega]
      _ < (a^x*c)^2 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mpr
        (hlb.trans_le (Nat.mul_le_mul_left _ hcy))
      _ ≤ (a^x)^2 * a^z := by rw [mul_pow];exact Nat.mul_le_mul_left _ hc2.le
      _ = a^x * a^(x+z) := by rw [sq,mul_assoc,pow_add]
      _ ≤ a^x * a^(u-1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ha.pos (by omega))
      _ < a^x * b^v := Nat.mul_lt_mul_of_pos_left hla (pow_pos ha.pos _)
  have hba : b < a^x := lt_of_le_of_lt
    (le_self_pow₀ hb.one_lt.le (show v-2 ≠ 0 by omega)) hlt
  have hxx : x = 1 := by
    by_contra hn
    rw [show x=0 by omega,pow_zero] at hba
    omega
  rw [hxx,pow_one] at hba hlt B
  have he : (v-2)*(u-1) < v := by
    apply (Nat.pow_lt_pow_iff_right hb.one_lt).mp
    rw [pow_mul]
    exact ((Nat.pow_lt_pow_iff_left (show u-1 ≠ 0 by omega)).mpr hlt).trans hla
  have hv3 : v = 3 := by
    have H := Nat.mul_le_mul_left (v-2) (by omega : 2 ≤ u-1)
    omega
  have hu3 : u = 3 := by rw [hv3] at he;norm_num at he;omega
  rw [hv3] at B
  rw [hu3,hv3] at A
  have hh := small_hit ha hb3 hba (show a ∣ G b 3 by rw [B]; exact dvd_mul_right _ _)
  rw [A] at hh
  have hb' := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hb).mp
    (Nat.prime_three.dvd_of_dvd_pow hh)
  omega

-- A nontrivial proper divisor d must be the only intermediate divisor.
lemma square_length {d : ℕ} (hd : 1 < d) (hdu : d ∣ u) (hlt : d < u)
    (hcard : u.divisors.card ≤ 3) : u = d*d := by
  obtain ⟨k,hk⟩ := hdu
  have hk1 : 1 < k := by
    by_contra! he
    have h := Nat.mul_le_mul_left d he
    omega
  have hk2 : k < u := by
    rw [hk]
    exact lt_mul_of_one_lt_left (by omega) hd
  have hne := show u ≠ 0 by omega
  have hm : ({1,d,u} : Finset ℕ) ⊆ u.divisors := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    refine Nat.mem_divisors.mpr ⟨?_,hne⟩
    rcases hi with rfl|rfl|rfl
    · exact one_dvd _
    · exact ⟨k,hk⟩
    · exact dvd_refl _
  have he := eq_of_subset_of_card_le hm (by
    simpa [show d ≠ u by omega,show 1 ≠ u by omega,show 1 ≠ d by omega] using hcard)
  have hkm : k ∈ u.divisors := Nat.mem_divisors.mpr ⟨hk ▸ dvd_mul_left _ _,hne⟩
  rw [←he] at hkm
  simp only [mem_insert,mem_singleton] at hkm
  rw [hk,show k=d by omega]

lemma short_impossible {d : ℕ} (ha : 3 ≤ a) (hc : 3 ≤ c) (hd : 1 < d) (hw : 3 ≤ w)
    (h : G a d = c) (C : G c w = a^z) (hz : z < d*d) (hdz : d ∣ z) : False := by
  obtain ⟨t,ht⟩ := hdz
  have ht' : t < d := by
    rw [ht] at hz
    exact Nat.lt_of_mul_lt_mul_left hz
  have hc1 := Glo a hd
  rw [h] at hc1
  have haz : (d-1)*(w-1) < d*t := by
    apply (Nat.pow_lt_pow_iff_right (by omega : 1 < a)).mp
    rw [pow_mul,←ht,←C]
    exact (Nat.pow_le_pow_left hc1.le _).trans_lt (Glo c (by omega))
  have htw : w-1 ≤ t := by
    by_contra! hne
    have hle := Nat.mul_le_mul_left (d-1) (show t+1 ≤ w-1 by omega)
    rw [Nat.mul_succ,Nat.sub_mul,one_mul] at hle
    have := Nat.le_mul_of_pos_left t (show 0 < d by omega)
    omega
  have hc2 := Ghi ha hd
  rw [h] at hc2
  have hlow : 2*c^(w-1) ≤ a^z := by
    rw [ht,pow_mul]
    calc
      _ ≤ 2^t*c^t := Nat.mul_le_mul (le_self_pow₀ (by decide : 1 ≤ (2:ℕ))
          (by omega : t ≠ 0)) (Nat.pow_le_pow_right (by omega) htw)
      _ ≤ _ := by rw [←mul_pow];exact Nat.pow_le_pow_left hc2.le _
  exact (Gtop hc (by omega : 1 < w)).not_ge (hlow.trans_eq C.symm)

-- The three supported primes, the odd lengths, and the unique surplus prime.
structure Setup where
  T : Finset ℕ
  L : ℕ → ℕ
  P : ℕ
  card : T.card = 3
  prime : ∀ {a}, a ∈ T → Nat.Prime a
  base : ∀ {a}, a ∈ T → 3 ≤ a
  length : ∀ {a}, a ∈ T → 3 ≤ L a
  odd : ∀ {a}, a ∈ T → Odd (L a)
  count : ∀ {a}, a ∈ T → (L a).divisors.card ≤ 3
  support : ∀ {a r}, a ∈ T → Nat.Prime r → r ∣ G a (L a) → r ∈ T
  realize : ∀ {a d}, a ∈ T → 1 < d → d ∣ L a → ∃ r ∈ T, orderOf (a : ZMod r) = d
  surplus : P ∈ T
  lower : L P ≤ ∑ i ∈ T, (G i (L i)).factorization P
  bound : ∀ {a}, a ∈ T → (∑ i ∈ T, (G i (L i)).factorization a) ≤ L a
  strict : ∀ {a}, a ∈ T → P ≠ a → (∑ i ∈ T, (G i (L i)).factorization a) < L a

def Setup.S (D : Setup) (a : ℕ) := G a (D.L a)
def Setup.V (D : Setup) (a b : ℕ) := (D.S a).factorization b

structure Triple (D : Setup) (a b c : ℕ) : Prop where
  ha : a ∈ D.T
  hb : b ∈ D.T
  hc : c ∈ D.T
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  eq : D.T = {a,b,c}

variable {D : Setup}

lemma Triple.rot (t : Triple D a b c) : Triple D b c a :=
  ⟨t.hb,t.hc,t.ha,t.bc,t.ab.symm,t.ac.symm,by rw [t.eq];ext; simp;tauto⟩

lemma Triple.flip (t : Triple D a b c) : Triple D a c b :=
  ⟨t.ha,t.hc,t.hb,t.ac,t.ab,t.bc.symm,by rw [t.eq];ext; simp;tauto⟩

lemma Triple.cases (t : Triple D a b c) {p : ℕ} (hp : p ∈ D.T) : p=a ∨ p=b ∨ p=c := by
  simpa only [t.eq,mem_insert,mem_singleton] using hp

lemma Setup.pos (D : Setup) (ha : a ∈ D.T) : D.S a ≠ 0 :=
  (Gpos a (by have := D.length ha; omega : 0 < D.L a)).ne'

lemma Setup.self (D : Setup) (ha : a ∈ D.T) : ¬a ∣ D.S a :=
  Gself (D.prime ha) (by have := D.length ha; omega)

lemma Setup.off (D : Setup) (ha : a ∈ D.T) : D.V a a = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (D.self ha)

lemma Setup.vpos (D : Setup) (ha : a ∈ D.T) (hb : b ∈ D.T)
    (hd : b ∣ D.S a) : 0 < D.V a b :=
  (D.prime hb).factorization_pos_of_dvd (D.pos ha) hd

lemma Triple.row (t : Triple D a b c) : D.S a = b^(D.V a b) * c^(D.V a c) := by
  have he : D.S a = ∏ p ∈ D.T, p^(D.V a p) := by
    refine (Nat.prod_primeFactors_pow_factorization (D.pos t.ha)).trans ?_
    refine prod_subset (fun r hr => D.support t.ha (Nat.prime_of_mem_primeFactors hr)
      (Nat.dvd_of_mem_primeFactors hr)) ?_
    intro r hr h
    have hh : ¬ r ∣ D.S a := fun hd => h (Nat.mem_primeFactors.mpr ⟨D.prime hr,hd,D.pos t.ha⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hh,pow_zero]
  simpa [t.eq,t.ab,t.ac,t.bc,D.off t.ha] using he

lemma Triple.pure (t : Triple D a b c) (h : ¬ c ∣ D.S a) :
    D.S a = b^(D.V a b) := by
  rw [t.row,show D.V a c = 0 from Nat.factorization_eq_zero_of_not_dvd h,pow_zero,mul_one]

lemma Triple.col (t : Triple D a b c) :
    (∑ i ∈ D.T, (G i (D.L i)).factorization a) = D.V b a + D.V c a := by
  change (∑ i ∈ D.T, D.V i a) = _
  simp [t.eq,t.ab,t.ac,t.bc,D.off t.ha]

lemma Triple.budget (t : Triple D a b c) : D.V b a + D.V c a ≤ D.L a :=
  t.col ▸ D.bound t.ha

lemma Triple.unpaid (t : Triple D a b c) (h : D.P ≠ a) : D.V b a + D.V c a < D.L a :=
  t.col ▸ D.strict t.ha h

lemma Triple.vle (t : Triple D a b c) : D.V a b ≤ D.L b := by
  have := t.rot.budget
  omega

lemma Ghit (hb : b.Prime) (hu : 1 < u) (h : orderOf (a : ZMod b) = u) :
    b ∣ G a u := by
  let _ : Fact b.Prime := ⟨hb⟩
  have hn : (a : ZMod b) ≠ 1 := fun he => hu.ne ((orderOf_eq_one_iff.mpr he).symm.trans h)
  have hp : (a : ZMod b)^u = 1 := orderOf_dvd_iff_pow_eq_one.mp h.dvd
  have H := geom_sum_mul (a : ZMod b) u
  rw [hp,sub_self] at H
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa [G] using (mul_eq_zero.mp H).resolve_right (sub_ne_zero.mpr hn)

lemma Setup.grow (D : Setup) (ha : a ∈ D.T) : 1 < D.L a :=
  lt_of_lt_of_le (by decide : 1 < 3) (D.length ha)

lemma Triple.other (t : Triple D a b c) {d : ℕ} (hd : 1 < d)
    (hdu : d ∣ D.L a) (hc : orderOf (a : ZMod c) ≠ d) :
    orderOf (a : ZMod b) = d := by
  obtain ⟨r,hr,h⟩ := D.realize t.ha hd hdu
  rcases t.cases hr with he|he|he
  · subst r
    let _ : Fact a.Prime := ⟨D.prime t.ha⟩
    rw [ZMod.natCast_self,orderOf_zero] at h
    omega
  · exact he ▸ h
  · exact (hc (he ▸ h)).elim

lemma Triple.full (t : Triple D a b c) (ha : ¬ c ∣ D.S a) :
    orderOf (a : ZMod b) = D.L a :=
  t.other (D.grow t.ha) (dvd_refl _) (fun h => ha (Ghit (D.prime t.hc) (D.grow t.ha) h))

lemma Triple.forward (t : Triple D a b c) (ha : ¬ c ∣ D.S a) : b ∣ D.S a :=
  Ghit (D.prime t.hb) (D.grow t.ha) (t.full ha)

lemma Triple.back (t : Triple D a b c) (ha : ¬ c ∣ D.S a) :
    orderOf (b : ZMod a) ∣ D.V a b := by
  apply orderOf_dvd_iff_pow_eq_one.mpr
  have h : (D.S a : ZMod a) = 1 := Gmod (D.prime t.ha) (D.grow t.ha).le
  rwa [t.pure ha,Nat.cast_pow] at h

lemma Triple.reverse_full (t : Triple D a b c) (ha : ¬ c ∣ D.S a)
    (hb : orderOf (b : ZMod a) = D.L b) : D.L b ≤ D.V a b := by
  have h := t.back ha
  rw [hb] at h
  exact Nat.le_of_dvd (D.vpos t.ha t.hb (t.forward ha)) h

lemma Gdiv (hb : 1 < b) {d : ℕ} (hd : d ∣ u) : G b d ∣ G b u := by
  apply Nat.dvd_of_mul_dvd_mul_right (Nat.sub_pos_of_lt hb)
  rw [G,G,geom_sum_mul_of_one_le hb.le,geom_sum_mul_of_one_le hb.le]
  exact Nat.pow_sub_one_dvd_pow_sub_one _ hd

-- A proper reverse order gives a smaller repunit dividing both the second
-- row and the first row minus one. Their common part is at most the first base.
lemma Triple.short (t : Triple D a b c) (ha : ¬ c ∣ D.S a)
    (hba : a ∣ D.S b) (hbudget : D.V a b < D.L b) (hd : 1 < orderOf (b : ZMod a))
    (hlt : orderOf (b : ZMod a) < D.L b) : False := by
  let d := orderOf (b : ZMod a)
  have hdu : d ∣ D.L b := orderOf_dvd_iff_pow_eq_one.mpr
    (pow_of_hits (D.prime t.hb).one_lt.le hba)
  have he : D.L b = d*d := square_length hd hdu hlt (D.count t.hb)
  have hdz : d ∣ D.V a b := t.back ha
  have hbc := t.rot.other (D.grow t.hb) (dvd_refl _) hlt.ne
  have hnc : ¬ c ∣ G b d := by
    intro h
    have h' := orderOf_dvd_iff_pow_eq_one.mpr (pow_of_hits (D.prime t.hb).one_lt.le h)
    rw [hbc] at h'
    exact hlt.not_ge (Nat.le_of_dvd (lt_trans (by decide : 0 < 1) hd) h')
  have hg : G b d ∣ a^(D.V b a) := by
    have h : G b d ∣ D.S b := Gdiv (D.prime t.hb).one_lt hdu
    rw [t.rot.row] at h
    exact (((D.prime t.hc).coprime_iff_not_dvd.mpr hnc).pow_left _).symm.dvd_of_dvd_mul_left h
  have hga : G b d ∣ a := by
    have h : G b d ∣ G a (D.L a) - 1 := by
      change G b d ∣ D.S a - 1
      rw [t.pure ha,← geom_sum_mul_of_one_le (D.prime t.hb).one_lt.le]
      exact (Gdiv (D.prime t.hb).one_lt hdz).trans (dvd_mul_right _ _)
    rw [shifted a (D.grow t.ha)] at h
    have hw := (D.prime t.ha).coprime_iff_not_dvd.mpr
      (Gself (D.prime t.ha) (Nat.sub_pos_of_lt (D.grow t.ha)))
    exact (Nat.Coprime.of_dvd_left hg (hw.pow_left _)).dvd_of_dvd_mul_right h
  have hgt : 1 < G b d := lt_of_le_of_lt (one_le_pow₀ (D.prime t.hb).one_lt.le) (Glo b hd)
  have hEq := ((D.prime t.ha).eq_one_or_self_of_dvd _ hga).resolve_left hgt.ne'
  have hz : D.V a b < d*d := hbudget.trans_eq he
  exact short_impossible (D.base t.hb) (D.base t.ha) hd (D.length t.ha)
    hEq (t.pure ha) hz hdz

lemma Triple.room (t : Triple D a b c) (ha : ¬ c ∣ D.S a) : D.V a b < D.L b := by
  by_contra! hn
  have he := le_antisymm t.vle hn
  have hP : D.P = b := by
    by_contra h
    have := t.rot.unpaid h
    omega
  have hcb : ¬ b ∣ D.S c := by
    intro hc
    have := t.rot.budget
    have := D.vpos t.hc t.hb hc
    omega
  have hna : D.P ≠ a := hP ▸ t.ab.symm
  have hnc : ¬ c ∣ a := fun h => t.ac.symm
    ((Nat.prime_dvd_prime_iff_eq (D.prime t.hc) (D.prime t.ha)).mp h)
  have hlt := Nat.le_of_dvd (Nat.sub_pos_of_lt (D.prime t.hb).one_lt)
    (ord_mod (D.prime t.hb) (t.full ha) (D.grow t.ha))
  have hA := t.pure ha
  rw [he] at hA
  exact pure_excess (D.prime t.ha) (D.prime t.hb) (D.prime t.hc)
    (D.base t.ha) (D.base t.hb) (D.base t.hc) hnc
    (D.length t.ha) (D.length t.hb) (D.length t.hc) (D.odd t.ha)
    (by have := D.grow t.ha; omega) hA t.rot.flip.row (t.rot.rot.pure hcb) (t.unpaid hna)

-- The exceptional prime divides the base minus one. A prime length equal
-- to that prime contributes exactly one copy by lifting the exponent.
lemma trig_val (ha : a.Prime) (ha3 : 3 ≤ a) (hb : 1 < b)
    (hd : a ∣ b-1) : (G b a).factorization a = 1 := by
  let _ : Fact a.Prime := ⟨ha⟩
  have hn : ¬ a ∣ b := by
    intro h
    have := Nat.dvd_sub h hd
    rw [Nat.sub_sub_self hb.le] at this
    exact ha.not_dvd_one this
  have ht := padicValNat.pow_sub_pow (ha.odd_of_ne_two (by omega)) hb hd hn ha.ne_zero
  have e : b^a-1 = G b a * (b-1) := (geom_sum_mul_of_one_le hb.le a).symm
  rw [one_pow,e,← Nat.factorization_def _ ha,← Nat.factorization_def _ ha,
    ← Nat.factorization_def _ ha,Nat.factorization_mul (Gpos b ha.pos).ne'
      (Nat.sub_pos_of_lt hb).ne',Finsupp.add_apply,ha.factorization,Finsupp.single_eq_same] at ht
  omega

lemma trig_max (ha : 1 < a) (hc : c.Prime) (hab : a < b) (hbc : b < c)
    (hy : y ≤ a) (hb : c ∣ G b a) (H : G c a = a*b^y) : False := by
  have hle : a-1 ≤ y := by
    by_contra! he
    have hx : a*b^y ≤ c^(a-1) := by
      calc
        _ ≤ c*c^y := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hbc.le _)
        _ ≤ _ := by rw [←pow_succ'];exact Nat.pow_le_pow_right hc.pos he
    exact (Glo c ha).not_ge (H.le.trans hx)
  have hpow := pow_of_hits (by omega : 1 ≤ b) hb
  have hz := Gmod hc (lt_trans (by decide : 0 < 1) ha)
  rw [H,Nat.cast_mul,Nat.cast_pow] at hz
  have ha' := Nat.mod_eq_of_lt (show a < c by omega)
  rcases hy.eq_or_lt with e|e
  · rw [e,hpow,mul_one] at hz
    have ht := (ZMod.natCast_eq_natCast_iff a 1 c).mp (by simpa using hz)
    rw [Nat.ModEq,ha',Nat.mod_eq_of_lt hc.one_lt] at ht
    omega
  · have h := congrArg (fun z : ZMod c => z * (b : ZMod c)) hz
    change ((a : ZMod c) * b^y) * b = 1 * b at h
    rw [mul_assoc,←pow_succ,show y+1=a by omega,hpow,mul_one,one_mul] at h
    have ht := (ZMod.natCast_eq_natCast_iff a b c).mp h
    rw [Nat.ModEq,ha',Nat.mod_eq_of_lt hbc] at ht
    omega

lemma Triple.trig (t : Triple D a b c) (h : a ∣ D.S b) (hr : a ∣ b-1) :
    D.L b = a ∧ orderOf (b : ZMod c) = a ∧ a ∣ c-1 := by
  have hp := D.prime t.ha
  have hb := D.prime t.hb
  have he : orderOf (b : ZMod a) = 1 := by
    apply orderOf_eq_one_iff.mpr
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hr
    rwa [Nat.cast_sub hb.one_lt.le,Nat.cast_one,sub_eq_zero] at hz
  have hd : a ∣ D.L b := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [← G_reduce hp hr hb.one_lt.le]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr h
  have H := t.rot.other hp.one_lt hd (by rw [he]; exact hp.ne_one.symm)
  have hfull := t.rot.other (D.grow t.hb) (dvd_refl _) (by rw [he]; exact (D.grow t.hb).ne)
  exact ⟨hfull.symm.trans H,H,ord_mod (D.prime t.hc) H hp.one_lt⟩

lemma Triple.paired (t : Triple D a b c)
    (hb : a ∣ D.S b) (hc : a ∣ D.S c)
    (hr : a ∣ b-1) (hs : a ∣ c-1) (hlt : b < c) : False := by
  obtain ⟨hL,ho,_⟩ := t.trig hb hr
  obtain ⟨hM,_,_⟩ := t.flip.trig hc hs
  have ha := D.prime t.ha
  have hcb := Ghit (D.prime t.hc) ha.one_lt ho
  have hV : D.V c a = 1 := by
    rw [Setup.V,Setup.S,hM]
    exact trig_val ha (D.base t.ha) (D.prime t.hc).one_lt hs
  have he := t.rot.rot.row
  rw [Setup.S,hM,hV,pow_one] at he
  have hle := t.rot.rot.flip.vle
  rw [hL] at hle
  have hab := Nat.le_of_dvd (Nat.sub_pos_of_lt (D.prime t.hb).one_lt) hr
  exact trig_max ha.one_lt (D.prime t.hc)
    (lt_of_le_of_lt hab (Nat.sub_lt (D.prime t.hb).pos Nat.one_pos)) hlt hle hcb he

lemma Triple.no_trig (t : Triple D a b c) (hb : a ∣ D.S b) (hr : a ∣ b-1) : False := by
  obtain ⟨hL,ho,hs⟩ := t.trig hb hr
  by_cases hc : a ∣ D.S c
  · rcases lt_or_gt_of_ne t.bc with h|h
    · exact t.paired hb hc hr hs h
    · exact t.flip.paired hc hb hs hr h
  · have t' := t.rot.rot.flip
    exact (t'.room hc).not_ge (t'.reverse_full hc (ho.trans hL.symm))

lemma Triple.no_back (t : Triple D a b c) (ha : ¬ c ∣ D.S a) : ¬ a ∣ D.S b := by
  intro hb
  have hpos := D.vpos t.ha t.hb (t.forward ha)
  have hlt := t.room ha
  have hd := t.back ha
  have he := Nat.lt_of_le_of_lt (Nat.le_of_dvd hpos hd) hlt
  have hone : orderOf (b : ZMod a) ≠ 1 := by
    intro h
    apply t.no_trig hb
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (D.prime t.hb).one_lt.le,Nat.cast_one,orderOf_eq_one_iff.mp h,sub_self]
  have hne : orderOf (b : ZMod a) ≠ 0 := by
    intro h
    rw [h,zero_dvd_iff] at hd
    omega
  exact t.short ha hb hlt (by omega) he

-- Pure rows would propagate around a directed triangle. Its surplus column
-- needs all of its valuation from one row, contrary to the strict estimate.
lemma Triple.unpaid_vertex (t : Triple D a b c) (hb : ¬ a ∣ D.S b)
    (hc : ¬ b ∣ D.S c) : D.P ≠ a := by
  intro h
  have hl := D.lower
  rw [h,t.col,show D.V b a = 0 from Nat.factorization_eq_zero_of_not_dvd hb,zero_add] at hl
  exact (t.rot.rot.room hc).not_ge hl

lemma Triple.both (t : Triple D a b c) : c ∣ D.S a := by
  by_contra ha
  have hb := t.no_back ha
  have hc := t.rot.no_back hb
  rcases t.cases D.surplus with h|h|h
  · exact t.unpaid_vertex hb hc h
  · exact t.rot.unpaid_vertex hc ha h
  · exact t.rot.rot.unpaid_vertex ha hb h

-- In the mixed case, reduce the row for b modulo b and raise to L(c).
-- The c-factor disappears, so L(a) divides V(b,a) times L(c). Since the
-- first factor is positive and less than L(a), coprimality is impossible.
lemma Triple.link (t : Triple D a b c) (ho : orderOf (a : ZMod b) = D.L a) :
    ∃ p : ℕ, p.Prime ∧ p ∣ D.L a ∧ p ∣ D.L c := by
  have hrow : (D.S b : ZMod b) = 1 := Gmod (D.prime t.hb) (D.grow t.hb).le
  rw [t.rot.flip.row,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow] at hrow
  have hc : (c : ZMod b)^(D.L c) = 1 :=
    pow_of_hits (D.prime t.hc).one_lt.le t.rot.rot.both
  have eq := congrArg (fun z : ZMod b => z^(D.L c)) hrow
  rw [mul_pow,one_pow,←pow_mul,←pow_mul,mul_comm (D.V b c),pow_mul _ (D.L c),hc,one_pow,mul_one] at eq
  have hd := orderOf_dvd_iff_pow_eq_one.mpr eq
  rw [ho] at hd
  have hpos := D.vpos t.hb t.ha t.rot.both
  have hpos' := D.vpos t.hc t.ha t.rot.rot.flip.both
  have hg : (D.L a).gcd (D.L c) ≠ 1 := by
    intro H
    have h := (Nat.coprime_iff_gcd_eq_one.mpr H).dvd_of_dvd_mul_right hd
    have := Nat.le_of_dvd hpos h
    have := t.budget
    omega
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hg
  exact ⟨p,hp,hd.trans (Nat.gcd_dvd_left _ _),hd.trans (Nat.gcd_dvd_right _ _)⟩

lemma Setup.same (D : Setup) (hc : c ∈ D.T) (ha : a.Prime) (hb : b.Prime)
    (hac : a ∣ D.L c) (hbc : b ∣ D.L c) : a = b := by
  have hl := Nat.le_of_dvd (show 0 < D.L c by have := D.grow hc;omega) hac
  symm
  apply (Nat.prime_dvd_prime_iff_eq hb ha).mp
  rcases hl.eq_or_lt with h|h
  · rwa [h]
  · rw [square_length ha.one_lt hac h (D.count hc)] at hbc
    exact (hb.dvd_mul.mp hbc).elim id id

lemma Triple.shared (t : Triple D a b c) (ho : orderOf (a : ZMod b) = D.L a) :
    ∃ p : ℕ, p.Prime ∧ p ∣ D.L a ∧ p ∣ D.L b := by
  by_cases h : orderOf (b : ZMod a) = D.L b
  · obtain ⟨p,hp,ha,hc⟩ := t.link ho
    obtain ⟨q,hq,hb,hc'⟩ := t.rot.flip.link h
    exact ⟨p,hp,ha,(D.same t.hc hp hq hc hc').symm ▸ hb⟩
  · obtain ⟨p,hp,hb,ha⟩ := t.rot.link (t.rot.other (D.grow t.hb) (dvd_refl _) h)
    exact ⟨p,hp,ha,hb⟩

lemma Triple.absurd (t : Triple D a b c) (ho : orderOf (a : ZMod b) = D.L a) : False := by
  obtain ⟨p,hp,ha,hb⟩ := t.shared ho
  have hmod := ha.trans (ord_mod (D.prime t.hb) ho (D.grow t.ha))
  have hdiv : p ∣ D.S b := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Setup.S,G_reduce hp hmod (D.prime t.hb).one_lt.le]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hb
  rcases t.cases (D.support t.hb hp hdiv) with h|h|h
  · subst p
    exact t.no_trig hdiv hmod
  · subst p
    exact D.self t.hb hdiv
  · subst p
    exact t.rot.rot.flip.no_trig hdiv hmod

lemma impossible (D : Setup) : False := by
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := card_eq_three.mp D.card
  have t : Triple D a b c :=
    ⟨by simp [he],by simp [he],by simp [he],hab,hac,hbc,he⟩
  by_cases ho : orderOf (a : ZMod b) = D.L a
  · exact t.absurd ho
  · exact t.flip.absurd (t.flip.other (D.grow t.ha) (dvd_refl _) ho)

end ThreeSupports

open Finset ArithmeticFunction OMA.S_oeis_a193072 OMA.R_oeis_a193072_R2_H2_R1 ThreeSupports

theorem OMA.solution : OMA.R_oeis_a193072_R2_H2_R1.H1 := by
  intro N hN hcard _ hcount _
  by_contra! closed
  have hn : N ≠ 0 := by obtain ⟨k,hk⟩ := hN.1; omega
  let L := fun p => 2*N.factorization p + 1
  let P := sigma 1 (N^2) / (sigma 1 (N^2)).gcd (N^2)
  have hp : P.Prime := hN.2.1
  have hpd : P ∣ sigma 1 (N^2) := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hlen (a : ℕ) (ha : a ∈ N.primeFactors) : 3 ≤ L a := by
    have h := (Nat.prime_of_mem_primeFactors ha).factorization_pos_of_dvd hn
      (Nat.dvd_of_mem_primeFactors ha)
    dsimp only [L]
    omega
  have hprod : sigma 1 (N^2) = ∏ i ∈ N.primeFactors, G i (L i) := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hn),
      Nat.primeFactors_pow _ (by decide : (2:ℕ) ≠ 0)]
    simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,mul_one,G,L]
  have hval (a : ℕ) :
      (if P = a then 1 else 0 : ℕ) =
      (∑ i ∈ N.primeFactors, (G i (L i)).factorization a) - 2*N.factorization a := by
    have he := reduced_numerator_factorization hn a
    change P.factorization a = (sigma 1 (N^2)).factorization a - 2*N.factorization a at he
    have hnz (i : ℕ) (hi : i ∈ N.primeFactors) : G i (L i) ≠ 0 :=
      (Gpos i (by have := hlen i hi; omega : 0 < L i)).ne'
    rw [hp.factorization,Finsupp.single_apply,hprod,Nat.factorization_prod hnz,
      Finsupp.finsetSum_apply] at he
    exact he
  apply impossible
  refine {
    T := N.primeFactors
    L := L
    P := P
    card := hcard
    prime := fun ha => Nat.prime_of_mem_primeFactors ha
    base := ?_
    length := fun {a} ha => hlen a ha
    odd := fun {a} _ => ⟨N.factorization a,rfl⟩
    count := fun {a} ha => hcount a ha
    support := ?_
    realize := fun ha hd hdv =>
      closed_has_exact_order_for_length_divisor hn hN.1 closed ha hd hdv
    surplus := Nat.mem_primeFactors.mpr ⟨hp,hp.dvd_of_dvd_pow (closed P hp hpd),hn⟩
    lower := ?_
    bound := ?_
    strict := ?_ }
  · intro a ha
    have hh := (Nat.prime_of_mem_primeFactors ha).two_le
    obtain ⟨m,hm⟩ := hN.1.of_dvd_nat (Nat.dvd_of_mem_primeFactors ha)
    omega
  · intro a r ha hr hd
    have hdv : r ∣ sigma 1 (N^2) := by
      rw [hprod]
      exact hd.trans (dvd_prod_of_mem _ ha)
    exact Nat.mem_primeFactors.mpr ⟨hr,hr.dvd_of_dvd_pow (closed r hr hdv),hn⟩
  · have h := hval P
    rw [if_pos rfl] at h
    change 2*N.factorization P+1 ≤ _
    omega
  · intro a _
    have h := hval a
    change _ ≤ 2*N.factorization a+1
    split at h <;> omega
  · intro a _ hne
    have h := hval a
    rw [if_neg hne] at h
    change _ < 2*N.factorization a+1
    omega
