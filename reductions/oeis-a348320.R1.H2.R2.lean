import OMAReductions.R_oeis_a348320_R1
import Mathlib

-- Reduction oeis-a348320.R1.H2.R2 of step oeis-a348320.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a348320_R1_H2_R2

variable {n k m a b : ℕ}

-- Reverse the digits, putting the decimal point after the units digit.
-- Keep the length of the original list even when the integer ends in zero.
private lemma weight_formula (n : ℕ) :
    (10:ℚ) * (Nat.ofDigits 10 (Nat.digits 10 n).reverse : ℕ) / 10^(Nat.digits 10 n).length =
    (↑(n%10) : ℚ) + (10 * (Nat.ofDigits 10 (Nat.digits 10 (n/10)).reverse : ℕ) /
      10^(Nat.digits 10 (n/10)).length) / 10 := by
  by_cases hn : n = 0
  · subst n
    norm_num [Nat.ofDigits]
  rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hn), List.reverse_cons,
    Nat.ofDigits_append, Nat.ofDigits_singleton, List.length_reverse, List.length_cons]
  push_cast
  rw [pow_succ]
  field_simp
  ring

section Carry

variable {W : ℕ → ℚ} (hw : ∀ z, W z = (↑(z % 10) : ℚ) + W (z / 10) / 10)

include hw

private lemma wzero : W 0 = 0 := by
  have h := hw 0
  norm_num at h
  linarith

private lemma wten (a : ℕ) : W (10 * a) = W a / 10 := by
  rw [hw (10 * a), Nat.mul_div_cancel_left _ (by decide : 0 < 10)]
  simp

private lemma wsmall (h : n < 10) : W n = (n : ℚ) := by
  rw [hw n, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h, wzero hw]
  ring

private lemma wbound (a : ℕ) : 0 ≤ W a ∧ W a < 10 := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases ha : a = 0
    · rw [ha, wzero hw]
      norm_num
    obtain ⟨h1,h2⟩ := ih (a / 10) (Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide))
    have h3 : (↑(a%10) : ℚ) ≤ 9 := by exact_mod_cast (by omega : a%10 ≤ 9)
    have h4 : (0:ℚ) ≤ ↑(a%10) := by positivity
    rw [hw a]
    constructor <;> linarith

private lemma wpos (ha : 0 < a) : 0 < W a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases h : a/10 = 0
    · rw [wsmall hw (show a < 10 by omega)]
      positivity
    have := ih (a/10) (Nat.div_lt_self ha (by decide)) (by omega)
    rw [hw a]
    positivity

-- A carry in the units costs ten, while the entire tail has weight below one.
-- With no carry the assertion follows inductively for the two tails.
private lemma wadd_aux (s : ℕ) :
    ∀ a b, a+b=s → W (a+b) ≤ W a + W b := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro a b hs
    by_cases hz : s = 0
    · rw [show a = 0 by omega, show b = 0 by omega]
      simp [wzero hw]
    by_cases hc : 10 ≤ a%10 + b%10
    · have hu : (↑((a+b)%10) : ℚ) + 10 = ↑(a%10) + ↑(b%10) := by
        exact_mod_cast (by omega : (a+b)%10 + 10 = a%10 + b%10)
      have h1 := (wbound hw ((a+b)/10)).2
      have h2 := (wbound hw (a/10)).1
      have h3 := (wbound hw (b/10)).1
      rw [hw (a+b),hw a,hw b]
      linarith
    · have h : (a+b)%10 = a%10 + b%10 := by omega
      have hd : (a+b)/10 = a/10 + b/10 := by omega
      have h1 := ih (a/10+b/10) (by omega) (a/10) (b/10) rfl
      rw [hw (a+b),hw a,hw b,h,hd,Nat.cast_add]
      linarith

private lemma wadd (a b : ℕ) : W (a+b) ≤ W a + W b :=
  wadd_aux hw _ a b rfl

private lemma wunit (ha : ¬10 ∣ a) : W a = 1 + W (a-1) := by
  have h : a%10 = 1 + (a-1)%10 := by omega
  have h' : a/10 = (a-1)/10 := by omega
  rw [hw a,hw (a-1),h,h',Nat.cast_add,Nat.cast_one]
  ring

private lemma wcoef (a c : ℕ) : W (c*a) ≤ (c:ℚ) * W a := by
  induction c with
  | zero => simp [wzero hw]
  | succ c ih =>
    rw [Nat.succ_mul, Nat.cast_succ]
    exact (wadd hw _ _).trans (by linarith)

-- Peel off one low digit and apply subadditivity to the two products.
private lemma wmul (a b : ℕ) : W (a*b) ≤ W a * W b := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases ha : a = 0
    · simp [ha, wzero hw]
    have ht := ih (a/10) (Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide))
    have h : a*b = (a%10)*b + 10*((a/10)*b) := by
      rw [←mul_assoc,←add_mul,Nat.mod_add_div]
    calc
      W (a*b) ≤ W ((a%10)*b) + W (10*((a/10)*b)) := by
        rw [h]
        exact wadd hw _ _
      _ ≤ W a * W b := by
        rw [wten hw,hw a]
        linarith [wcoef hw b (a%10)]

private lemma wpow (a k : ℕ) : W (a^k) ≤ W a ^ k := by
  induction k with
  | zero => rw [pow_zero,pow_zero,wsmall hw (by decide : 1 < 10),Nat.cast_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (wmul hw _ _).trans (mul_le_mul_of_nonneg_right ih (wbound hw _).1)

-- In (1+a)^5 the middle two terms carry a factor of ten. That factor
-- contributes only 1/10 to W, saving 99/10 times the weight bound.
private lemma fifth (a : ℕ) :
    W ((1+a)^5) ≤ (1+W a)^5 - 99/10 * W a ^ 2 * (1+W a) := by
  have hsum (u v s t y z : ℕ) :
      W (u+v+s+t+y+z) ≤ W u + W v + W s + W t + W y + W z := by
    linarith only [wadd hw (u+v+s+t+y) z, wadd hw (u+v+s+t) y, wadd hw (u+v+s) t,
      wadd hw (u+v) s, wadd hw u v]
  have hexp : (1+a)^5 = 1 + 5*a + 10*a^2 + 10*a^3 + 5*a^4 + a^5 := by ring
  rw [hexp]
  refine (hsum _ _ _ _ _ _).trans ?_
  rw [wten hw,wten hw,wsmall hw (by decide : 1 < 10)]
  norm_num only [Nat.cast_one]
  have hd : W (5*a) ≤ 5 * W a := by simpa using wcoef hw a 5
  have he : W (5*a^4) ≤ 5 * W (a^4) := by simpa using wcoef hw (a^4) 5
  linarith only [hd,he,wpow hw a 2,wpow hw a 3,wpow hw a 4,wpow hw a 5]

private lemma fifth_loss (ha : ¬10 ∣ a) :
    W (a^5) ≤ W a ^ 5 - 99/10 * (W a-1)^2 * W a := by
  have h := fifth hw (a-1)
  rw [show 1+(a-1) = a by omega] at h
  rw [wunit hw ha]
  linarith only [h]

-- Accumulate this loss in blocks of five, with any remaining factors
-- treated by submultiplicativity.
private lemma weight_strict (ha : 1 < a) (h0 : ¬10 ∣ a) (hk : 5 ≤ k) :
    W (a^k) ≤ (W a ^ 5 - 99/10 * (W a-1)^2 * W a)^(k/5) * W a^(k%5) ∧
    (W a ^ 5 - 99/10 * (W a-1)^2 * W a)^(k/5) * W a^(k%5) < W a^k := by
  have he : a^k = (a^5)^(k/5) * a^(k%5) := by
    rw [←pow_mul,←pow_add,Nat.div_add_mod]
  have hw1 : 1 < W a := by
    rw [wunit hw h0]
    exact lt_add_of_pos_right _ (wpos hw (by omega))
  have hw2 := (wbound hw (a^5)).1
  have hw3 := fifth_loss hw h0
  have hw4 := (wbound hw a).1
  constructor
  · rw [he]
    refine (wmul hw _ _).trans ?_
    refine mul_le_mul ((wpow hw _ _).trans (pow_le_pow_left₀ hw2 hw3 _)) (wpow hw _ _)
      (wbound hw _).1 (pow_nonneg (hw2.trans hw3) _)
  · have hk' : k/5 ≠ 0 := by omega
    have hw5 : 0 < W a-1 := sub_pos.mpr hw1
    have hw6 : 0 < W a := by linarith
    have hlt : W a ^ 5 - 99/10 * (W a-1)^2 * W a < W a^5 :=
      sub_lt_self _ (by positivity)
    have ht := pow_lt_pow_left₀ hlt (hw2.trans hw3) hk'
    have h' := mul_lt_mul_of_pos_right ht (pow_pos hw6 (k%5))
    rwa [←pow_mul,←pow_add,Nat.div_add_mod] at h'

end Carry

-- A palindrome has W equal to its ordinary leading significand. If the
-- reversal of a does not exceed a, the strict loss forces an extra digit.
private lemma palindrome_filter (ha : 1 < a) (hk : 5 ≤ k)
    (hp : (Nat.digits 10 (a^k)).reverse = Nat.digits 10 (a^k)) :
    ¬ 10 ∣ a ∧
    (a < Nat.ofDigits 10 (Nat.digits 10 a).reverse ∨
      k * Nat.log 10 a + 1 < (Nat.digits 10 (a^k)).length) := by
  let W : ℕ → ℚ := fun z => (10:ℚ) * (Nat.ofDigits 10 (Nat.digits 10 z).reverse : ℕ) /
    10^(Nat.digits 10 z).length
  have hw : ∀ z, W z = (↑(z%10) : ℚ) + W (z/10) / 10 := weight_formula
  have ha0 : a ≠ 0 := by omega
  have hp0 := pow_ne_zero k ha0
  have hrev : W (a^k) = 10 * (a:ℚ)^k / 10^(Nat.digits 10 (a^k)).length := by
    dsimp only [W]
    rw [hp,Nat.ofDigits_digits,Nat.cast_pow]
  have hwbig : 1 ≤ W (a^k) := by
    rw [hrev,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast Nat.base_pow_length_digits_le 10 _ (by decide) hp0
  have h0 : ¬ 10 ∣ a := by
    intro h
    obtain ⟨t,ht⟩ := dvd_pow h (show k ≠ 0 by omega)
    rw [ht,wten hw] at hwbig
    linarith [(wbound hw t).2]
  refine ⟨h0,?_⟩
  have hs := weight_strict hw ha h0 hk
  have hlt := lt_of_le_of_lt hs.1 hs.2
  by_contra! he
  have hL : (10:ℚ)^(Nat.digits 10 (a^k)).length ≤ 10^(k * Nat.log 10 a + 1) :=
    pow_le_pow_right₀ (by norm_num) he.2
  have hW : W a ≤ (a:ℚ) / 10^(Nat.log 10 a) := by
    dsimp only [W]
    rw [Nat.length_digits 10 _ (by decide) ha0, pow_succ]
    have hr : ((Nat.ofDigits 10 (Nat.digits 10 a).reverse : ℕ) : ℚ) ≤ a := by exact_mod_cast he.1
    field_simp
    linarith
  have h1 := pow_le_pow_left₀ (wbound hw _).1 hW k
  rw [div_pow (a:ℚ) ((10:ℚ)^(Nat.log 10 a)),←pow_mul (10:ℚ) (Nat.log 10 a),mul_comm (Nat.log 10 a)] at h1
  have h2 := lt_of_lt_of_le hlt h1
  rw [hrev,div_lt_div_iff₀ (by positivity) (by positivity)] at h2
  rw [pow_succ] at hL
  nlinarith only [h2,mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ (a:ℚ)^k)]

-- First two terms of the binomial expansion suffice to separate powers.
private lemma next_power (n k : ℕ) :
    n^(k+1) + (k+1)*n^k ≤ (n+1)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      n^(k+1+1) + (k+1+1)*n^(k+1)
        ≤ (n^(k+1)+(k+1)*n^k)*(n+1) := by
          simp only [pow_succ]
          nlinarith [Nat.zero_le ((k+1)*n^k)]
      _ ≤ (n+1)^(k+1+1) := by rw [pow_succ (n+1) (k+1)]; exact Nat.mul_le_mul_right _ ih

-- In a prefix interval [u E T, (u+1) E T), T is the decimal scale of u
-- and E is 1 or 10. The bound a ≤ 3u makes the gap to the next kth power
-- at least E T. Hence the right endpoint minus one determines a.
private lemma candidate {u E T : ℕ} (hu : 0 < u) (hE : E ≤ 10) (hT : T ≤ 10*u)
    (ha : 1 < a) (hk : 5 ≤ k) (hlo : u*(E*T) ≤ a^k)
    (hhi : a^k < (u+1)*(E*T)) :
    Nat.nthRoot k ((u+1)*(E*T)-1) = a := by
  have hub : u + 1 ≤ 2*u := by omega
  have hsmall : a ≤ 3 * u := by
    have h1 := Nat.pow_le_pow_right (by omega : 0 < a) hk
    have h2 := Nat.mul_le_mul hub (Nat.mul_le_mul hE hT)
    have h3 := Nat.pow_le_pow_right hu (by decide : 2 ≤ 5)
    have h4 : 2*u * (10*(10*u)) ≤ (3*u)^5 := by
      rw [mul_pow]
      nlinarith
    by_contra! hl
    exact (Nat.pow_lt_pow_left hl (by decide : 5 ≠ 0)).not_ge
      (h1.trans (hhi.le.trans (h2.trans h4)))
  have hgap : E*T ≤ k*a^(k-1) := by
    apply Nat.le_of_mul_le_mul_left _ hu
    calc
      u * (E*T) ≤ a^k := hlo
      _ = a*a^(k-1) := by rw [←pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ k)]
      _ ≤ (u*k)*a^(k-1) := Nat.mul_le_mul_right _ (by nlinarith)
      _ = u*(k*a^(k-1)) := by ring
  have h1 := next_power a (k-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h1
  have h2 : (u+1)*(E*T) ≤ (a+1)^k := by
    rw [add_mul,one_mul]
    exact (add_le_add hlo hgap).trans h1
  have hk0 : k ≠ 0 := by omega
  apply le_antisymm
  · by_contra! hbad
    have ht := (Nat.le_nthRoot_iff hk0).mp (Nat.succ_le_of_lt hbad)
    change (a+1)^k ≤ (u+1)*(E*T)-1 at ht
    omega
  · exact (Nat.le_nthRoot_iff hk0).mpr (by omega)

-- Split a palindrome into opposite halves and at most one center digit.
private lemma mirrored {l : List ℕ} (h : l.Palindrome) :
    ∃ u c : List ℕ, l = u.reverse ++ c ++ u ∧ c.length ≤ 1 := by
  induction h with
  | nil => exact ⟨[],[],by simp⟩
  | singleton x => exact ⟨[],[x],by simp⟩
  | @cons_concat x l h ih =>
    obtain ⟨u,c,rfl,hc⟩ := ih
    exact ⟨u ++ [x],c,by simp [hc]⟩

private lemma pal_even {l : List ℕ} (h : l.Palindrome) (he : Even l.length) :
    (↑(Nat.ofDigits 10 l : ℕ) : ZMod 11) = 0 := by
  induction h with
  | nil => simp [Nat.ofDigits]
  | singleton x => simp at he
  | @cons_concat x l h ih =>
    simp only [List.length_cons,List.length_append,List.length_nil] at he
    have he' : Even l.length := by rw [Nat.even_iff] at *; omega
    rw [Nat.ofDigits_cons,Nat.ofDigits_append,Nat.ofDigits_singleton]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [ih he',show (10:ZMod 11) = -1 by decide,he'.neg_one_pow]
    ring

-- Taking the high half keeps the leading digit nonzero. The reversed
-- half may start with zeros, which are accounted for by the scale T.
private lemma upper_digits {l r : List ℕ} (hs : Nat.digits 10 n = l ++ r) :
    Nat.digits 10 (Nat.ofDigits 10 r) = r := by
  apply Nat.digits_ofDigits 10 (by decide)
  · intro x hx
    apply Nat.digits_lt_base (m:=n) (by decide : 1 < 10)
    exact hs.symm ▸ List.mem_append_right _ hx
  · intro hr
    have hl : Nat.digits 10 n ≠ [] := by simp [hs,hr]
    have hn := Nat.digits_ne_nil_iff_ne_zero.mp hl
    have hv : ∀ p : Nat.digits 10 n ≠ [], (Nat.digits 10 n).getLast p ≠ 0 :=
      fun _ => Nat.getLast_digit_ne_zero 10 hn
    rw [hs] at hv
    have h := hv (by simp [hr])
    rwa [List.getLast_append_of_ne_nil _ hr] at h

private lemma half_interval {u c : List ℕ}
    (hs : Nat.digits 10 n = u.reverse ++ c ++ u) :
    let z := Nat.ofDigits 10 u
    let t := 10^u.length
    let e := 10^c.length
    z * (e*t) ≤ n ∧ n < (z+1)*(e*t) ∧ n%t = Nat.ofDigits 10 u.reverse := by
  dsimp only
  have hlo : Nat.ofDigits 10 (u.reverse ++ c) < 10^(u.reverse ++ c).length := by
    apply Nat.ofDigits_lt_base_pow_length (by decide)
    intro i hi
    apply Nat.digits_lt_base (m := n) (by decide : 1 < 10)
    rw [hs]
    exact List.mem_append_left _ hi
  have hlow : Nat.ofDigits 10 u.reverse < 10^u.length := by
    rw [← List.length_reverse (as := u)]
    apply Nat.ofDigits_lt_base_pow_length (by decide)
    intro i hi
    apply Nat.digits_lt_base (m := n) (by decide : 1 < 10)
    rw [hs]
    exact List.mem_append_left _ (List.mem_append_left _ hi)
  have he := Nat.ofDigits_digits 10 n
  rw [hs,Nat.ofDigits_append, List.length_append,List.length_reverse,
    pow_add,mul_comm (10^u.length),mul_comm _ (Nat.ofDigits 10 u)] at he
  rw [List.length_append,List.length_reverse,pow_add,mul_comm (10^u.length)] at hlo
  refine ⟨by omega,?_,?_⟩
  · rw [add_mul,one_mul]
    omega
  · rw [←he,Nat.ofDigits_append,List.length_reverse]
    rw [show Nat.ofDigits 10 u.reverse + 10^u.length * Nat.ofDigits 10 c +
          Nat.ofDigits 10 u * (10^c.length * 10^u.length) =
          Nat.ofDigits 10 u.reverse +
          10^u.length * (Nat.ofDigits 10 c + Nat.ofDigits 10 u * 10^c.length) by ring,
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlow]

-- Descend through factors 2 and 3. This gives the exponent list from the
-- root problem's second reduction, here by a separate induction.
private lemma small_exponent (hk : 5 ≤ k) :
    ∃ d, d ∣ k ∧ 5 ≤ d ∧ (d.Prime ∨ d = 6 ∨ d = 8 ∨ d = 9) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    obtain ⟨p,hp,hpk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
    by_cases h : 5 ≤ p
    · exact ⟨p,hpk,h,Or.inl hp⟩
    obtain ⟨q,hq⟩ := hpk
    have hp' : p = 2 ∨ p = 3 := by
      have := hp.two_le
      have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
      omega
    by_cases hq' : 5 ≤ q
    · have hlt : q < k := by rcases hp' with rfl|rfl <;> omega
      obtain ⟨d,hd,h5,hcond⟩ := ih q hlt hq'
      exact ⟨d,hd.trans (by rw [hq]; exact dvd_mul_left _ _),h5,hcond⟩
    have : k = 6 ∨ k = 8 ∨ k = 9 ∨ k = 12 := by
      rcases hp' with rfl|rfl <;> omega
    rcases this with rfl|rfl|rfl|rfl
    · exact ⟨6,by decide,by decide,by decide⟩
    · exact ⟨8,by decide,by decide,by decide⟩
    · exact ⟨9,by decide,by decide,by decide⟩
    · exact ⟨6,by decide,by decide,by decide⟩

private lemma half_data {u c : List ℕ} (ha : 1 < a) (hk : 5 ≤ k)
    (hs : Nat.digits 10 (a^k) = u.reverse ++ c ++ u) (hc : c.length ≤ 1) :
    let z := Nat.ofDigits 10 u
    let t := 10^u.length
    let e := 10^c.length
    0 < z ∧ Nat.digits 10 z = u ∧
    z * (e*t) ≤ a^k ∧ a^k%t = Nat.ofDigits 10 u.reverse ∧
    Nat.nthRoot k ((z+1)*(e*t)-1) = a := by
  dsimp only
  have hb := upper_digits hs
  have hx := Nat.pow_le_pow_left (show 2 ≤ a by omega) 5
  have hy := Nat.pow_le_pow_right (show 0 < a by omega) hk
  have hbig : 32 ≤ a^k := hx.trans hy
  have hE : 10^c.length ≤ (10:ℕ) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hc
  have hz : 0 < Nat.ofDigits 10 u := by
    by_contra! he
    have hnil : u = [] := by rw [←hb,Nat.eq_zero_of_le_zero he,Nat.digits_zero]
    have hl := Nat.lt_base_pow_length_digits (m := a^k) (by decide : 1 < 10)
    simp [hs,hnil] at hl
    omega
  have ht := Nat.base_pow_length_digits_le 10 _ (by decide) hz.ne'
  rw [hb] at ht
  obtain ⟨hl,hr,hrv⟩ := half_interval hs
  exact ⟨hz,hb,hl,hrv,candidate hz hE ht ha hk hl hr⟩

-- A strip of exponents starting at L only needs roots below B+2.
private lemma strip {L w B : ℕ} (ha : 1 < a) (hk : L ≤ k ∧ k < L+w)
    (hx : a^k < 10^18) (hb : 10^18 ≤ (B+2)^L)
    (ht : ∀ i : Fin w, ∀ j : Fin B,
      (Nat.digits 10 ((j.val+2)^(L+i.val))).reverse ≠ Nat.digits 10 ((j.val+2)^(L+i.val))) :
    (Nat.digits 10 (a^k)).reverse ≠ Nat.digits 10 (a^k) := by
  have ht' : a < B+2 := by
    by_contra! he
    exact hx.not_ge (hb.trans ((Nat.pow_le_pow_left he _).trans
      (Nat.pow_le_pow_right (by omega : 0 < a) hk.1)))
  have hg := ht ⟨k-L,by omega⟩ ⟨a-2,by omega⟩
  dsimp only at hg
  rwa [Nat.sub_add_cancel (by omega : 2 ≤ a),Nat.add_sub_of_le hk.1] at hg

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private lemma finite_range (ha : 1 < a) (hk : 5 ≤ k) (hx : a^k < 10^18) :
    (Nat.digits 10 (a^k)).reverse ≠ Nat.digits 10 (a^k) := by
  by_cases h5 : k < 6
  · exact strip (L:=5) (w:=1) (B:=4000) ha (by omega) hx (by decide) (by decide +kernel)
  by_cases h6 : k < 7
  · exact strip (L:=6) (w:=1) (B:=1000) ha (by omega) hx (by decide) (by decide +kernel)
  by_cases h7 : k < 9
  · exact strip (L:=7) (w:=2) (B:=380) ha (by omega) hx (by decide) (by decide +kernel)
  by_cases h9 : k < 13
  · exact strip (L:=9) (w:=4) (B:=100) ha (by omega) hx (by decide) (by decide +kernel)
  by_cases h13 : k < 18
  · exact strip (L:=13) (w:=5) (B:=24) ha (by omega) hx (by decide) (by decide +kernel)
  by_cases h18 : k < 30
  · exact strip (L:=18) (w:=12) (B:=8) ha (by omega) hx (by decide) (by decide +kernel)
  by_cases h30 : k < 40
  · exact strip (L:=30) (w:=10) (B:=2) ha (by omega) hx (by decide) (by decide +kernel)
  by_cases h40 : k < 60
  · exact strip (L:=40) (w:=20) (B:=1) ha (by omega) hx (by decide) (by decide +kernel)
  exact False.elim (hx.not_ge ((by decide : 10^18 ≤ (2:ℕ)^60).trans
    ((Nat.pow_le_pow_left ha 60).trans (Nat.pow_le_pow_right (by omega) (by omega)))))

-- The integer u is the leading half, with the middle digit omitted.
-- The candidate a depends only on u and k. Neither condition quantifies
-- over possible roots or over middle digits.
def H1 : Prop :=
  ∀ u k : ℕ, 10^9 ≤ u → 5 ≤ k → (Nat.Prime k ∨ k = 6 ∨ k = 8 ∨ k = 9) →
    let h := (Nat.digits 10 u).length
    let t := 10^h
    let r : ℕ := Nat.ofDigits 10 (Nat.digits 10 u).reverse
    let a := Nat.nthRoot k ((u+1)*t-1)
    11^k ∣ u*t+r → 11 ∣ a → u*t ≤ a^k → ¬10 ∣ a →
    (a < Nat.ofDigits 10 (Nat.digits 10 a).reverse ∨ k * Nat.log 10 a + 1 < 2*h) →
    a^k % t ≠ r

def H2 : Prop :=
  ∀ u k : ℕ, 10^8 ≤ u → 5 ≤ k → (Nat.Prime k ∨ k = 6 ∨ k = 8 ∨ k = 9) →
    let h := (Nat.digits 10 u).length
    let t := 10^h
    let r : ℕ := Nat.ofDigits 10 (Nat.digits 10 u).reverse
    let a := Nat.nthRoot k ((u+1)*(10*t)-1)
    u*(10*t) ≤ a^k → ¬10 ∣ a →
    (a < Nat.ofDigits 10 (Nat.digits 10 a).reverse ∨ k * Nat.log 10 a < 2*h) →
    a^k % t ≠ r

theorem main : H1 → H2 → OMA.R_oeis_a348320_R1.H2 := by
  intro h₁ h₂ n k hn hk hp
  obtain ⟨d,hd,hd5,ht⟩ := small_exponent hk
  obtain ⟨q,hq⟩ := hd
  have hq0 : q ≠ 0 := by intro he; rw [he,mul_zero] at hq; omega
  have he : n^k = (n^q)^d := by rw [hq,mul_comm d,pow_mul]
  rw [he] at hp
  -- The even prefix also forces a factor of 11 in the root.
  -- The odd case tests all ten middle digits in one interval.
  have htest {a k : ℕ} (ha : 1 < a) (hk : 5 ≤ k)
      (ht : Nat.Prime k ∨ k = 6 ∨ k = 8 ∨ k = 9)
      (hp : (Nat.digits 10 (a^k)).reverse = Nat.digits 10 (a^k)) : False := by
    have hbig : 10^18 ≤ a^k := by
      by_contra! he
      exact finite_range ha hk he hp
    have hl := List.Palindrome.of_reverse_eq hp
    obtain ⟨u,c,hs,hc⟩ := mirrored hl
    obtain ⟨hz,hb,hlo,hrv,hcand⟩ := half_data ha hk hs hc
    obtain ⟨h0,hord⟩ := palindrome_filter ha hk hp
    have hlen : (Nat.digits 10 (a^k)).length = u.length + c.length + u.length := by
      rw [hs, List.length_append,List.length_append,List.length_reverse]
    have hlarge : 18 < (Nat.digits 10 (a^k)).length := by
      by_contra! h
      exact (Nat.lt_base_pow_length_digits (m:=a^k) (by decide : 1 < 10)).not_ge
        ((Nat.pow_le_pow_right (by decide) h).trans hbig)
    have hu := Nat.base_pow_length_digits_le 10 _ (by decide) hz.ne'
    rw [hb] at hu
    rw [hlen] at hord hlarge
    rcases show c.length = 0 ∨ c.length = 1 by omega with he|he
    · have h11 : 11 ∣ a^k := by
        have hv := pal_even hl (by rw [hlen,he]; exact ⟨u.length,by omega⟩)
        rw [Nat.ofDigits_digits] at hv
        exact (ZMod.natCast_eq_zero_iff _ _).mp hv
      have hd : 11^k ∣ a^k := by
        obtain ⟨q,hq⟩ := (by decide : Nat.Prime 11).dvd_of_dvd_pow h11
        rw [hq,mul_pow]
        exact dvd_mul_right _ _
      have hn : a^k = Nat.ofDigits 10 u * 10^u.length + Nat.ofDigits 10 u.reverse := by
        have heq := Nat.ofDigits_digits 10 (a^k)
        rw [hs,List.eq_nil_of_length_eq_zero he,List.append_nil,Nat.ofDigits_append,
          List.length_reverse] at heq
        rw [mul_comm,add_comm]
        exact heq.symm
      rw [hn] at hd
      simp only [he,pow_zero,one_mul] at hlo hcand
      have hsize : 10^9 ≤ Nat.ofDigits 10 u := by
        have := (Nat.pow_le_pow_right (by decide : 0 < 10)
          (by omega : 10 ≤ u.length)).trans hu
        omega
      have h := h₁ _ k hsize hk ht
      dsimp only at h
      rw [hb,hcand] at h
      exact h hd ((by decide : Nat.Prime 11).dvd_of_dvd_pow h11) hlo h0 (by omega) hrv
    · simp only [he,pow_one] at hlo hcand
      have hsize : 10^8 ≤ Nat.ofDigits 10 u := by
        have := (Nat.pow_le_pow_right (by decide : 0 < 10)
          (by omega : 9 ≤ u.length)).trans hu
        omega
      have h := h₂ _ k hsize hk ht
      dsimp only at h
      rw [hb,hcand] at h
      exact h hlo h0 (by omega) hrv
  exact htest (one_lt_pow₀ hn hq0) hd5 ht hp

end OMA.R_oeis_a348320_R1_H2_R2
