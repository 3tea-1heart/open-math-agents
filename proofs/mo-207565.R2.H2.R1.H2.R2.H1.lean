import OMAReductions.R_mo_207565_R2_H2_R1_H2_R2

-- Step mo-207565.R2.H2.R1.H2.R2.H1: hypothesis H1 of reduction mo-207565.R2.H2.R1.H2.R2
-- Credit: @V16-git
-- H1 := let C := fun n : ℕ => ∑ i ∈ range (n+1),     if n / 4 ≤ i ∧ n / 4 ≤ n - i then       (-1 : ℤ)^i * (n.choose i : ℤ) * (Nat.nth Nat.Prime (n-i) : ℤ) else 0   let E := fun n : ℕ =>     ((n+1 : ℕ) : ℤ) * ((n.choose (n/4) : ℤ) * (Nat.nth Nat.Prime n : ℤ))   ∀ k : ℕ, 100 < k → k < 1024 →     2^(k+4) < (k : ℤ) *       (4 * (|C (k+1)| - 2 * E (k+1)) + 4 * (|C (k+2)| - 2 * E (k+2)) +         (|C (k+3)| - 2 * E (k+3)))

/-
The early lower bound by exact binomial sums

The inputs are all primes below 8192. The proof checks every entry
with the gcd against the factorial of a truncated divisor bound.
There is one 1056-bit digit per prime. The initial digit at rank j is
8192 + (-1)^j p_j. Adding the right shift by one digit does a Pascal
step at every valid position. The n-th row has all its required digits
below 16384 times 2^n, so there is no carry into another position.

The lowest digit gives the unsigned prime difference after subtracting
the offset and taking the absolute value. The boundary binomial
coefficient is updated by exact division. Checking the full differences
with three times the error pays for passing to the central window.

The prime test and digit concatenation adapt my PrimePack verifier.
-/

namespace PrimeStack
open Finset OMA.S_mo_207565
open OMA.R_mo_207565_R2_H2_R1_H2_R2 (pull_row reflect_d)

def width : ℕ := 1056

def base : ℕ := 1 <<< width

lemma base_eq : base = 2^width := by rw [base,Nat.shiftLeft_eq,one_mul]

lemma base_big : 16384 < base := by
  rw [base_eq]
  exact lt_of_lt_of_le (by decide : 16384 < 2^15)
    (Nat.pow_le_pow_right (by decide) (by decide))

def digit (p i : ℕ) : ℕ := (p >>> (width*i))%base

def initial (j n : ℕ) : ℕ := if j%2=0 then 8192+n else 8192-n

def join (v w : ℕ × ℕ) : ℕ × ℕ := (v.1+w.1,v.2+(w.2 <<< (width*v.1)))

def primeBit (a : ℕ) : Bool :=
  if a%2 == 0 then a == 2
  else decide (2 ≤ a) && (Nat.gcd a (Nat.factorial (min (a-1) 96)) == 1)

lemma bit_correct (a : ℕ) (ha : a < 8192) :
    primeBit a = true ↔ Nat.Prime a := by
  rw [primeBit]
  split
  · rename_i hh
    rw [beq_iff_eq] at hh ⊢
    have hd := Nat.dvd_iff_mod_eq_zero.mpr hh
    refine ⟨fun h => h.symm ▸ Nat.prime_two, fun hp => ?_⟩
    exact (hp.dvd_iff_eq (by decide : 2≠1)).mp hd
  · rw [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    constructor
    · rintro ⟨hl,hg⟩
      by_contra hn
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < a) hn
      have hp := Nat.minFac_prime (by omega : a ≠ 1)
      have hd : a.minFac ≤ min (a-1) 96 := by
        apply le_min
        · have ht := hp.two_le
          have : a.minFac < a := by nlinarith
          omega
        · nlinarith
      have h := Nat.dvd_gcd (Nat.minFac_dvd a)
        (Nat.dvd_factorial (Nat.minFac_pos a) hd)
      rw [hg] at h
      exact hp.not_dvd_one h
    · intro hp
      refine ⟨hp.two_le,?_⟩
      change Nat.Coprime a _
      rw [hp.coprime_iff_not_dvd,hp.dvd_factorial]
      have := hp.two_le
      omega

lemma initial_ok (j n : ℕ) (hn : n < 8192) :
    initial j n < 16384 ∧
      (initial j n:ℤ) = 8192 + (-1:ℤ)^j*n := by
  unfold initial
  split
  · rename_i h
    rw [(Nat.even_iff.mpr h).neg_one_pow,one_mul,Nat.cast_add]
    exact ⟨by omega,rfl⟩
  · rename_i h
    have ho : Odd j := Nat.odd_iff.mpr (by omega)
    rw [ho.neg_one_pow,Nat.cast_sub hn.le]
    exact ⟨by omega,by push_cast;ring⟩

def sieve : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, j => if primeBit a then (1,initial j a) else (0,0)
  | t+1, a, j =>
    let v := sieve t a j
    let w := sieve t (a+2^t) (j+v.1)
    join v w

lemma digit_div (p i : ℕ) : digit p i = p/base^i%base := by
  rw [digit,Nat.shiftRight_eq_div_pow,pow_mul,base_eq]

lemma join_word (v w : ℕ × ℕ) :
    (join v w).2 = v.2+base^v.1*w.2 := by
  simp only [join,Nat.shiftLeft_eq,pow_mul,base_eq]
  rw [Nat.mul_comm w.2]

lemma join_first (v w : ℕ × ℕ) {i : ℕ} (hi : i < v.1) :
    digit (join v w).2 i = digit v.2 i := by
  have hd : base^i*base ∣ base^v.1 := by
    rw [← pow_succ]; exact pow_dvd_pow _ hi
  obtain ⟨b,hb⟩ := hd
  rw [digit_div,digit_div,join_word,hb,← Nat.mod_mul_right_div_self,
    Nat.mul_assoc (base^i*base),Nat.add_mul_mod_self_left,Nat.mod_mul_right_div_self]

lemma join_last (v w : ℕ × ℕ) (hv : v.2 < base^v.1) (i : ℕ) :
    digit (join v w).2 (v.1+i) = digit w.2 i := by
  rw [digit_div,digit_div,join_word,pow_add,← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (by rw [base_eq]; positivity),Nat.div_eq_of_lt hv,zero_add]

lemma join_length (v w : ℕ × ℕ) (hv : v.2 < base^v.1) (hw : w.2 < base^w.1) :
    (join v w).2 < base^(join v w).1 := by
  rw [join_word]
  change v.2+base^v.1*w.2 < base^(v.1+w.1)
  rw [pow_add]
  have h := Nat.mul_le_mul_left (base^v.1) hw
  rw [Nat.mul_succ] at h
  omega

structure Table (j : ℕ) (v : ℕ × ℕ) : Prop where
  short : v.2 < base^v.1
  entry : ∀ i, i < v.1 → Nat.nth Nat.Prime (j+i) < 8192 ∧
    digit v.2 i = initial (j+i) (Nat.nth Nat.Prime (j+i))

lemma Table.joined {j : ℕ} {v w : ℕ × ℕ} (hv : Table j v) (hw : Table (j+v.1) w) :
    Table j (join v w) := by
  refine ⟨join_length v w hv.short hw.short,?_⟩
  intro i hi
  change i < v.1+w.1 at hi
  rcases lt_or_ge i v.1 with h|h
  · rw [join_first v w h]; exact hv.entry i h
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [join_last _ _ hv.short,← Nat.add_assoc]
    exact hw.entry t (by omega)

lemma sieve_spec (t a j : ℕ) (ha : a+2^t ≤ 8192)
    (hj : j = Nat.count Nat.Prime a) :
    j+(sieve t a j).1 = Nat.count Nat.Prime (a+2^t) ∧ Table j (sieve t a j) := by
  induction t generalizing a j with
  | zero =>
    rw [pow_zero] at ha ⊢
    rw [Nat.count_succ,sieve]
    by_cases hp : Nat.Prime a
    · rw [if_pos ((bit_correct _ (by omega)).mpr hp),if_pos hp]
      have hh := (initial_ok j a (by omega)).1
      have hd : initial j a < base := hh.trans base_big
      refine ⟨by simp [hj],⟨?_,?_⟩⟩
      · simpa only [pow_one] using hd
      · intro i hi
        change i < 1 at hi
        have he : Nat.nth Nat.Prime j = a := hj.symm ▸ (Nat.nth_count hp)
        obtain rfl : i = 0 := by omega
        simpa only [Nat.add_zero,he,digit,Nat.mul_zero,Nat.shiftRight_zero,
          Nat.mod_eq_of_lt hd] using And.intro (show a < 8192 by omega) (rfl : initial j a=initial j a)
    · rw [if_neg (mt (bit_correct _ (by omega)).mp hp),if_neg hp]
      exact ⟨by simp [hj],⟨by simp,fun _ h => by simp at h⟩⟩
  | succ t ih =>
    rw [pow_succ',two_mul,← Nat.add_assoc] at ha ⊢
    obtain ⟨hv,ht⟩ := ih a j ((Nat.le_add_right _ _).trans ha) hj
    obtain ⟨hw,hu⟩ := ih (a+2^t) _ ha hv
    rw [sieve]
    exact ⟨by simp only [join]; omega,ht.joined hu⟩

theorem initial_table : Table 0 (sieve 13 0 0) :=
  (sieve_spec 13 0 0 (by decide) (by simp)).2

def roll (p : ℕ) := p + (p >>> width)

lemma digit_zero (p : ℕ) : digit p 0 = p%base := by
  rw [digit,Nat.mul_zero,Nat.shiftRight_zero]

lemma digit_succ (p i : ℕ) : digit p (i+1) = digit (p/base) i := by
  rw [digit_div,digit_div,pow_succ',Nat.div_div_eq_div_mul]

lemma digit_shift (p i : ℕ) : digit (p >>> width) i = digit p (i+1) := by
  rw [digit_succ,Nat.shiftRight_eq_div_pow,base_eq]

lemma no_carry (p v i : ℕ) (h : ∀ j, j ≤ i → digit p j + digit v j < base) :
    digit (p+v) i = digit p i + digit v i := by
  induction i generalizing p v with
  | zero =>
    have u := h 0 le_rfl
    rw [digit_zero,digit_zero] at u
    rw [digit_zero,digit_zero,digit_zero,Nat.add_mod,Nat.mod_eq_of_lt u]
  | succ i ih =>
    have u := h 0 (by omega)
    rw [digit_zero,digit_zero] at u
    rw [digit_succ,digit_succ,digit_succ,Nat.add_div (by have := base_big;omega : 0<base),
      if_neg (not_le.mpr u),Nat.add_zero]
    apply ih
    intro j hj
    rw [← digit_succ,← digit_succ]
    exact h (j+1) (by omega)

lemma field (n : ℕ) (hn : n ≤ 1028) : 16384*2^n ≤ base := by
  rw [base_eq,show (16384:ℕ)=2^14 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold width; omega)

lemma digit_roll {p n i : ℕ} (hn : n+1 ≤ 1028)
    (h : ∀ j, j ≤ i+1 → digit p j < 16384*2^n) :
    digit (roll p) i = digit p i + digit p (i+1) := by
  rw [roll,no_carry,digit_shift]
  intro j hj
  rw [digit_shift]
  apply lt_of_lt_of_le _ (field (n+1) hn)
  rw [pow_succ,← mul_assoc]
  have a := h j (by omega)
  have b := h (j+1) (by omega)
  omega

structure Good (n p : ℕ) : Prop where
  small : ∀ j, j+n < 1027 → digit p j < 16384*2^n
  value : ∀ j, j+n < 1027 → (digit p j:ℤ) = 8192*2^n +
    ∑ t ∈ range (n+1), (n.choose t:ℤ)*((-1:ℤ)^(j+t)*Nat.nth Nat.Prime (j+t))

lemma start {v : ℕ × ℕ} (hv : Table 0 v) (hz : 1027 ≤ v.1) : Good 0 v.2 := by
  have e (j : ℕ) (hj : j+0 < 1027) :
      digit v.2 j < 16384 ∧ (digit v.2 j:ℤ) = 8192+(-1:ℤ)^j*Nat.nth Nat.Prime j := by
    obtain ⟨hl,hd⟩ := hv.entry j (by omega)
    rw [zero_add] at hl hd
    rw [hd]
    exact initial_ok _ _ hl
  constructor
  · intro j hj
    simpa only [pow_zero,mul_one] using (e j hj).1
  intro j hj
  simpa using (e j hj).2

lemma Good.next {n p : ℕ} (g : Good n p) : Good (n+1) (roll p) := by
  have e (j : ℕ) (hj : j+(n+1)<1027) : digit (roll p) j = digit p j + digit p (j+1) :=
    digit_roll (by omega) (fun t ht ↦ g.small _ (by omega))
  constructor
  · intro j hj
    rw [e j hj,pow_succ,← mul_assoc]
    have u := g.small j (by omega)
    have v := g.small (j+1) (by omega)
    omega
  intro j hj
  rw [e j hj,Nat.cast_add,g.value _ (by omega),g.value _ (by omega),pull_row]
  have y : (∑ t ∈ range (n+1), (n.choose t:ℤ)*((-1:ℤ)^(j+1+t)*Nat.nth Nat.Prime (j+1+t))) =
      ∑ t ∈ range (n+1), (n.choose t:ℤ)*((-1:ℤ)^(j+(t+1))*Nat.nth Nat.Prime (j+(t+1))) := by
    apply sum_congr rfl
    intro t _
    rw [show j+1+t=j+(t+1) by omega]
  rw [y,pow_succ]
  simp_rw [mul_add,sum_add_distrib]
  ring

def read (n p : ℕ) : ℤ := (p%base:ℕ) - (8192:ℤ)*((1:ℕ) <<< n)

lemma Good.valid {n p : ℕ} (g : Good n p) (hn : n < 1027) : |read n p| = |d n| := by
  have v := g.value 0 (by omega)
  simp only [digit_zero,zero_add] at v
  rw [read,v,Nat.shiftLeft_eq,one_mul,Nat.cast_pow,Nat.cast_ofNat,add_comm,add_sub_cancel_right,
    reflect_d,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]

def edge (n b : ℕ) : ℕ :=
  b*(n+1)/(if (n+1)/4=n/4 then n+1-n/4 else n/4+1)

lemma edge_eq (n : ℕ) : edge n (n.choose (n/4)) = (n+1).choose ((n+1)/4) := by
  unfold edge
  split
  next h =>
    rw [h,Nat.choose_mul_succ_eq,Nat.mul_div_cancel _ (by omega)]
  next h =>
    let t := n/4
    have e : (n+1)/4 = t+1 := by unfold t;omega
    rw [e]
    apply Nat.div_eq_of_eq_mul_left (by omega)
    rw [Nat.choose_succ_right_eq,← show (n+1).choose t * (n+1-t) =
      n.choose t * (n+1) from (Nat.choose_mul_succ_eq _ _).symm]

def distN (x y : ℕ) : ℕ := x-y+(y-x)

lemma distN_cast (x y : ℕ) : (distN x y:ℤ) = |(x:ℤ)-y| := by
  unfold distN
  rcases le_total y x with h|h
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,abs_of_nonneg (by omega)]
  rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_of_nonpos (by omega)]
  ring

def amp (n p : ℕ) := distN (p%base) (8192 <<< n)

def bill (n b q : ℕ) := (n+1)*(b*distN (digit q n) 8192)

lemma amp_ok {n p : ℕ} (g : Good n p) (hn : n < 1027) : (amp n p:ℤ) = |d n| := by
  rw [← g.valid hn,read,amp,distN_cast,Nat.shiftLeft_eq,Nat.shiftLeft_eq]
  push_cast
  rw [one_mul]

lemma bill_ok {v : ℕ × ℕ} (h : Table 0 v) (n b : ℕ) (hn : n < v.1) :
    (bill n b v.2:ℤ) = ((n+1:ℕ):ℤ) * ((b:ℤ) * Nat.nth Nat.Prime n) := by
  obtain ⟨a,e⟩ := h.entry n hn
  rw [zero_add] at a e
  rw [bill,e,Nat.cast_mul,Nat.cast_mul,distN_cast,(initial_ok n _ a).2,Nat.cast_ofNat,
    add_sub_cancel_left,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (Int.natCast_nonneg _)]

def check (n p q b : ℕ) : Bool :=
  let p₁ := roll p
  let p₂ := roll p₁
  let b₁ := edge n b
  let b₂ := edge (n+1) b₁
  decide ((1 <<< (n+3)) + (n-1)*(3*(4*bill n b q+4*bill (n+1) b₁ q+bill (n+2) b₂ q)) <
    (n-1)*(4*amp n p+4*amp (n+1) p₁+amp (n+2) p₂))

def scan (q t : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive:=fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => true)
    (fun _ rest n p b => (decide (n < 102) || check n p q b) &&
      rest (n+1) (roll p) (edge n b)) t

def verify : Bool :=
  let v := sieve 13 0 0
  decide (1027 ≤ v.1) && scan v.2 1025 0 v.2 1

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem pass : verify = true := by
  decide +kernel

def Paid (E : ℕ → ℤ) (k : ℕ) : Prop :=
  2^(k+4) < (k:ℤ) *
    (4 * (|d (k+1)| - 3*E (k+1)) + 4 * (|d (k+2)| - 3*E (k+2)) +
      (|d (k+3)| - 3*E (k+3)))

lemma from_check {v : ℕ × ℕ} (h : Table 0 v) (hv : 1027 ≤ v.1)
    {E : ℕ → ℤ} (he : ∀ n, E n = ((n+1:ℕ):ℤ)*((n.choose (n/4):ℤ)*Nat.nth Nat.Prime n))
    {p k : ℕ} (hk : k < 1024) (g : Good (k+1) p)
    (ok : check (k+1) p v.2 ((k+1).choose ((k+1)/4)) = true) :
    Paid E k := by
  unfold check at ok
  have o := of_decide_eq_true ok
  rw [edge_eq,edge_eq,Nat.add_sub_cancel,Nat.shiftLeft_eq,one_mul] at o
  have r := Int.ofNat_lt.mpr o
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at r
  have x (n : ℕ) (hn : n<1027) :
      (bill n (n.choose (n/4)) v.2:ℤ) = E n :=
    (bill_ok h n _ (by omega)).trans (he n).symm
  rw [amp_ok g (by omega),amp_ok g.next (by omega),amp_ok g.next.next (by omega),
    x _ (by omega),x _ (by omega),x _ (by omega)] at r
  unfold Paid
  linarith only [r]

lemma scan_ok {v : ℕ × ℕ} (h : Table 0 v) (hv : 1027 ≤ v.1)
    {E : ℕ → ℤ} (he : ∀ n, E n = ((n+1:ℕ):ℤ)*((n.choose (n/4):ℤ)*Nat.nth Nat.Prime n))
    {t n p : ℕ} (g : Good n p) (ok : scan v.2 t n p (n.choose (n/4)) = true) :
    ∀ k, 100 < k → k < 1024 → n ≤ k+1 → k+1 < n+t → Paid E k := by
  induction t generalizing n p with
  | zero => intro k _ _ _ _; omega
  | succ t ih =>
    change ((decide (n<102) || check n p v.2 (n.choose (n/4))) &&
      scan v.2 t (n+1) (roll p) (edge n (n.choose (n/4)))) = true at ok
    rw [edge_eq,Bool.and_eq_true] at ok
    intro k hk hb hl hr
    rcases hl.eq_or_lt with eq|lt
    · subst n
      have u := ok.1
      simp only [Bool.or_eq_true,decide_eq_true_eq,show ¬ k+1<102 by omega,false_or] at u
      exact from_check h hv he hb g u
    exact ih g.next ok.2 k hk hb lt (by omega)

lemma first_rows (E : ℕ → ℤ)
    (he : ∀ n, E n = ((n+1:ℕ):ℤ)*((n.choose (n/4):ℤ)*Nat.nth Nat.Prime n)) :
    ∀ k, 100 < k → k < 1024 → Paid E k := by
  have e := pass
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at e
  intro k hk hb
  exact scan_ok initial_table e.1 he (t:=1025) (start initial_table e.1) e.2
    k hk hb (by omega) (by omega)

end PrimeStack

open PrimeStack (first_rows Paid)
open OMA.S_mo_207565

theorem OMA.solution : OMA.R_mo_207565_R2_H2_R1_H2_R2.H1 := by
  unfold OMA.R_mo_207565_R2_H2_R1_H2_R2.H1
  intro C E k hk hb
  have cut (n : ℕ) : |d n|-3*E n ≤ |C n|-2*E n := by
    have h : |d n-C n| ≤ E n := OMA.R_mo_207565_R2_H2_R1.truncate_bound n
    linarith only [h,abs_sub_abs_le_abs_sub (d n) (C n)]
  have a := first_rows E (fun _ => rfl) k hk hb
  unfold Paid at a
  refine a.trans_le (mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg _))
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (cut _) (by decide))
    (mul_le_mul_of_nonneg_left (cut _) (by decide))) (cut _)
