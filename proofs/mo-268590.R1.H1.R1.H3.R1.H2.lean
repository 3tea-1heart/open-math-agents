import OMAReductions.R_mo_268590_R1_H1_R1_H3_R1
import Mathlib

/-!
# Four consecutive bases: determine all three drops in the leading digits
-- Source: https://mathoverflow.net/questions/268590
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382059
-- Credit: @parton69 and @davidNbreslauer for the shared-index setting.
-- Credit: @wtho704, @PanoramicaSystems and @Dugongue for earlier reductions and statement.

Adapt the interior estimates of #382059 to k ≥ 4 without primality.
Then transfer both interior prefixes outwards. The only possible profiles
have successive drops 1,1,1 or 3,1,2. The latter requires even initial base.
For an earlier treatment of the possible indices see PR #221553.
-- Credit: @kumagi
-- Source: https://oeis.org/A333512

For a palindrome polynomial P of degree 2k, reciprocity at x = ±1 gives
(1 - k x B) P(B+x) ≡ P(x) modulo B². We prove this along with bounds
for the ordinary and alternating digit sums by removing the outer digits.
-/
namespace OMA.R_mo_268590_R1_H1_R1_H3_R1_H2_R3
open OMA.S_mo_268590

lemma even_power (B x : ℤ) (hx : x^2=1) (k : ℕ) :
    ∃ t : ℤ, (B+x)^(2*k) = 1 + 2*k*x*B + B^2*t := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t*(B+x)^2 + 1 + 4*k + 2*k*x*B, ?_⟩
    rw [Nat.mul_succ, pow_add, ht]
    push_cast
    linear_combination (1+2*(k:ℤ)*x*B+4*k*B^2)*hx

lemma peel {l : List ℕ} {k : ℕ} (hl : l.length=2*(k+1)+1)
    (hp : l.reverse=l) :
    ∃ a m, l=a::(m++[a]) ∧ m.length=2*k+1 ∧ m.reverse=m := by
  obtain ⟨a,r,rfl⟩ := List.exists_cons_of_ne_nil (show l ≠ [] by intro h; simp [h] at hl)
  rcases List.eq_nil_or_concat r with h|⟨m,b,h⟩
  · simp [h] at hl
  rw [List.concat_eq_append] at h
  subst r
  simp only [List.reverse_cons,List.reverse_append] at hp
  obtain ⟨rfl,e⟩ := List.cons.inj hp
  refine ⟨_,m,rfl,?_,List.append_cancel_right e⟩
  simp at hl
  omega

lemma symmetric_eval {B x M : ℤ} {b k : ℕ} (hx : x=1 ∨ x= -1) (hb : (b:ℤ)=B+x)
    (l : List ℕ) (hl : l.length=2*k+1) (hp : l.reverse=l)
    (bound : ∀ a ∈ l, (a:ℤ) ≤ M) :
    ∃ s t : ℤ, (1-k*x*B)*((Nat.ofDigits b l : ℕ):ℤ)=s+B^2*t ∧
      (x=1 → 0 ≤ s ∧ s ≤ (2*k+1)*M) ∧
      (x= -1 → -(k:ℤ)*M ≤ s ∧ s ≤ (k+1)*M) := by
  have xx : x^2=1 := by rcases hx with h|h <;> rw [h] <;> decide
  induction k generalizing l with
  | zero =>
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (by simpa using hl)
    have ha := bound a (by simp)
    refine ⟨a,0,by rw [Nat.ofDigits_singleton]; simp,?_,?_⟩ <;> simp <;> omega
  | succ k ih =>
    obtain ⟨a,m,rfl,hm,pm⟩ := peel hl hp
    obtain ⟨s,t,e,h1,h2⟩ := ih m hm pm (fun v hv => bound v (by simp [hv]))
    have ha := bound a (by simp)
    obtain ⟨z,hz⟩ := even_power B x xx (k+1)
    let K : ℤ := k+1
    have coeff : (1-K*x*B)*(B+x) = x*(1-k*x*B)-K*x*B^2 := by
      unfold K
      linear_combination -B*xx
    have ends : (1-K*x*B)*(1+(B+x)^(2*(k+1))) =
        2+B^2*((1-K*x*B)*z-2*K^2) := by
      rw [hz]
      push_cast
      unfold K
      linear_combination -2*((k:ℤ)+1)^2*B^2*xx
    refine ⟨2*a+x*s, (a:ℤ)*((1-K*x*B)*z-2*K^2)+x*t-K*x*Nat.ofDigits b m,?_,?_,?_⟩
    · have form : ((Nat.ofDigits b (a::(m++[a])) : ℕ):ℤ) =
          a*(1+(B+x)^(2*(k+1)))+(B+x)*Nat.ofDigits b m := by
        rw [Nat.ofDigits_cons,Nat.ofDigits_append,Nat.ofDigits_singleton,hm]
        push_cast
        rw [hb,show 2*(k+1)=2*k+1+1 by omega,pow_succ]
        ring
      rw [form, Nat.cast_succ]
      change (1-K*x*B)*_ = _
      linear_combination (a:ℤ)*ends + ((Nat.ofDigits b m : ℕ):ℤ)*coeff + x*e
    · intro h
      specialize h1 h
      rw [h,Nat.cast_succ]
      constructor <;> linarith
    · intro h
      specialize h2 h
      rw [h,Nat.cast_succ]
      constructor <;> linarith

lemma middle {B n p : ℕ} (hB : 2 ≤ B) (hn : 0 < n)
    (len : (Nat.digits B n).length=p+1)
    (pal : (Nat.digits B n).reverse=Nat.digits B n) :
    n/B^p = n%B := by
  have e : (Nat.digits B n).drop p = [n%B] := by
    rw [← pal, List.drop_reverse,len,Nat.add_sub_cancel_left,
      Nat.digits_eq_cons_digits_div (by omega) (by omega)]
    simp
  rw [Nat.self_div_pow_eq_ofDigits_drop p n hB,e,Nat.ofDigits_singleton]

lemma neighbor {b B n k : ℕ} {x M : ℤ} (hb : 1 < b) (hx : x=1 ∨ x= -1)
    (h : (b:ℤ)=B+x) (hbM : (b:ℤ) ≤ M+1)
    (len : (Nat.digits b n).length=2*k+1)
    (pal : (Nat.digits b n).reverse=Nat.digits b n) :
    ∃ s t : ℤ, (1-k*x*B)*n=s+(B:ℤ)^2*t ∧
      (x=1 → 0 ≤ s ∧ s ≤ (2*k+1)*M) ∧
      (x= -1 → -(k:ℤ)*M ≤ s ∧ s ≤ (k+1)*M) := by
  have h := symmetric_eval (M:=M) hx h _ len pal (by
    intro a ha
    have := Nat.digits_lt_base hb ha
    omega)
  rw [Nat.ofDigits_digits] at h
  exact h

lemma window {B n k : ℕ} (hB : 3 ≤ B) (hk : 4 ≤ k) (hn : 0 < n)
    (len : ∀ b : ℕ, B-1 ≤ b → b ≤ B+1 → (Nat.digits b n).length=2*k+1)
    (pal : ∀ b : ℕ, B-1 ≤ b → b ≤ B+1 →
      (Nat.digits b n).reverse=Nat.digits b n) :
    ∃ m : ℤ, 2*(k:ℤ)*(n/B^(2*k):ℕ)-k ≤ m*B ∧
      m*B ≤ 2*(k:ℤ)*(n/B^(2*k):ℕ)+3*k ∧
      ∃ r : ℤ, -(k:ℤ)-2 ≤ 2*((n/B%B:ℕ):ℤ)-(m+2*r)*B ∧
        2*((n/B%B:ℕ):ℤ)-(m+2*r)*B ≤ 3*k+2 := by
  obtain ⟨s,t,ep,hp,_⟩ := neighbor (B:=B) (x:=1) (M:=B) (by omega) (by simp)
    (by omega) (by omega) (len (B+1) (by omega) le_rfl) (pal _ (by omega) le_rfl)
  obtain ⟨v,w,em,_,hm⟩ := neighbor (B:=B) (x:= -1) (M:=(B:ℤ)-1) (by omega) (by simp)
    (by omega) (by omega) (len (B-1) le_rfl (by omega)) (pal _ le_rfl (by omega))
  obtain ⟨hs,hs'⟩ := hp rfl
  obtain ⟨hv,hv'⟩ := hm rfl
  let m := w-t-2*(k:ℤ)*(n/B:ℕ)
  have eb : (n%B:ℕ)+(B:ℤ)*(n/B:ℕ)=(n:ℤ) := by exact_mod_cast Nat.mod_add_div n B
  have eq : (m*B-2*(k:ℤ)*(n%B:ℕ))*B=s-v := by
    unfold m
    linear_combination ep - em - 2*(k:ℤ)*B*eb
  have bp : (0:ℤ)<B := by omega
  have lb : -(k:ℤ)-1 < m*B-2*(k:ℤ)*(n%B:ℕ) := by
    apply (Int.mul_lt_mul_right bp).mp
    linarith
  have ub : m*B-2*(k:ℤ)*(n%B:ℕ) < 3*k+1 := by
    apply (Int.mul_lt_mul_right bp).mp
    linarith
  rw [middle (by omega) hn (len B (by omega) (by omega)) (pal B (by omega) (by omega))]
  let r := t+(k:ℤ)*(n/B:ℕ)-(n/B/B:ℕ)
  have eb' : (n/B%B:ℕ)+(B:ℤ)*(n/B/B:ℕ)=((n/B:ℕ):ℤ) := by
    exact_mod_cast Nat.mod_add_div (n/B) B
  have sum : (2*((n/B%B:ℕ):ℤ)-(m+2*r)*B)*B=s+v-2*(n%B:ℕ) := by
    unfold r m
    linear_combination ep + em + 2*eb + 2*(B:ℤ)*eb'
  have ha : ((n%B:ℕ):ℤ)<B := by exact_mod_cast Nat.mod_lt _ (by omega : 0<B)
  refine ⟨m,by omega,by omega,r,?_,?_⟩
  · apply (Int.mul_le_mul_right bp).mp
    linarith
  · apply (Int.mul_le_mul_right bp).mp
    linarith

lemma spread (B p : ℕ) : B*(B+1)^p ≤ B*B^p + p*(B+1)^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    have e := Nat.pow_le_pow_left (Nat.le_succ B) p
    have h := Nat.mul_le_mul_right (B+1) ih
    rw [pow_succ,pow_succ]
    linarith only [h,Nat.mul_le_mul_left (B+1) e,Nat.zero_le (B^p)]

lemma rise (B p : ℕ) : (B+p)*B^p ≤ B*(B+1)^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    have h := Nat.mul_le_mul_right (B+1) ih
    rw [pow_succ,pow_succ]
    linarith only [h,Nat.zero_le (p*B^p)]

lemma leading_bounds {B p n : ℕ} (hb : 2 ≤ B) (hn : n < B^(p+1))
    (hl : (B+1)^p ≤ n) :
    let a := n/B^p
    let c := n/(B+1)^p
    1 ≤ c ∧ c ≤ a ∧ a < B ∧ a ≤ c+p ∧ p*c < B*(a+1-c) := by
  intro a c
  have ab : a < B := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < B^p)).mpr
    rwa [mul_comm, ← pow_succ]
  have ca : c ≤ a := Nat.div_le_div_left (Nat.pow_le_pow_left (by omega) p) (by positivity)
  have hc : c*(B+1)^p ≤ n := Nat.div_mul_le_self _ _
  have ha : a*B^p ≤ n := Nat.div_mul_le_self _ _
  have uc : n < (c+1)*(B+1)^p :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have ua : n < (a+1)*B^p :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  refine ⟨(Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa),ca,ab,?_,?_⟩
  · have t : a*(B+1)^p ≤ a*B^p + p*(B+1)^p := by
      have e := Nat.mul_le_mul_left (B-a) (Nat.pow_le_pow_left (show B ≤ B+1 by omega) p)
      rw [Nat.sub_mul,Nat.sub_mul] at e
      have l := Nat.mul_le_mul_right (B^p) ab.le
      have r := Nat.mul_le_mul_right ((B+1)^p) ab.le
      have := spread B p
      omega
    have h : a < (c+p+1) := Nat.lt_of_mul_lt_mul_right
      (show a*(B+1)^p < (c+p+1)*(B+1)^p by linarith only [ha,uc,t])
    omega
  · have t := Nat.mul_le_mul_left c (rise B p)
    have h : p*c+B*c < B*(a+1) := Nat.lt_of_mul_lt_mul_right
      (show (p*c+B*c)*B^p < B*(a+1)*B^p by
        linarith only [t,Nat.mul_le_mul_left B hc,Nat.mul_lt_mul_of_pos_left ua (by omega : 0<B)])
    rw [Nat.mul_sub]
    omega

lemma compare_indices {B k a c m j : ℤ} (hk : 4 ≤ k) (hb : 4*k^2+6*k < B)
    (hc : 1 ≤ c) (ca : c ≤ a) (ab : a < B) (ac : a ≤ c+2*k)
    (pc : 2*k*c < B*(a+1-c))
    (ma : 2*k*a-k ≤ m*B) (mb : m*B ≤ 2*k*a+3*k)
    (ja : 2*k*c-k ≤ j*(B+1)) (jb : j*(B+1) ≤ 2*k*c+3*k) :
    m=j ∧ a ≤ c+1 ∧ (m=1 ∨ m=2) := by
  have pos : 0 < B := by nlinarith
  have large : 3*k < B := by nlinarith
  have jp : 1 ≤ j := by
    by_contra! h
    have t : j ≤ 0 := by omega
    nlinarith
  have jmax : j ≤ 2*k := by
    by_contra! h
    have t := mul_le_mul_of_nonneg_right (show 2*k+1 ≤ j by omega) (by omega : 0 ≤ B+1)
    nlinarith
  have eq : m=j := by
    rcases lt_trichotomy m j with h|h|h
    · have t := mul_le_mul_of_nonneg_right (show m+1 ≤ j by omega) pos.le
      nlinarith
    · exact h
    · have t := mul_le_mul_of_nonneg_right (show j+1 ≤ m by omega) pos.le
      nlinarith
  subst j
  have gap : a ≤ c+1 := by
    by_contra! h
    have t := mul_le_mul_of_nonneg_left (show c+2 ≤ a by omega) (by omega : 0 ≤ k)
    linarith
  refine ⟨rfl,gap,?_⟩
  have lim := mul_le_mul_of_nonneg_left (show a+1-c ≤ 2 by omega) pos.le
  have endpt : m < 3 := by
    by_contra! h
    have t := mul_le_mul_of_nonneg_right h (by omega : 0 ≤ B+1)
    linarith
  omega

lemma parity_strip {k B c r m : ℤ} (hk : 4 ≤ k) (hb : 4*k^2+6*k < B)
    (lo : 0 ≤ c) (hi : c < B)
    (h : -k-2 ≤ 2*c-(m+2*r)*B ∧ 2*c-(m+2*r)*B ≤ 3*k+2) :
    (m=1 → B-k-2 ≤ 2*c ∧ 2*c ≤ B+3*k+2) ∧
    (m=2 → 2*c ≤ 3*k+2 ∨ 2*B-k-2 ≤ 2*c) := by
  have big : 3*k+2 < B := by nlinarith
  have low : 0 ≤ m+2*r := by
    by_contra! e
    have t := mul_le_mul_of_nonneg_right (show m+2*r ≤ -1 by omega) (by omega : 0 ≤ B)
    linarith
  have high : m+2*r ≤ 2 := by
    by_contra! e
    have t := mul_le_mul_of_nonneg_right (show 3 ≤ m+2*r by omega) (by omega : 0 ≤ B)
    linarith
  rcases (show m+2*r=0 ∨ m+2*r=1 ∨ m+2*r=2 by omega) with e|e|e <;>
    rw [e] at h <;> omega

lemma prefix_two {B n p : ℕ} (hb : 2 ≤ B) (hn : 0 < n)
    (len : (Nat.digits B n).length=p+1+1)
    (pal : (Nat.digits B n).reverse=Nat.digits B n) :
    n/B^p = n/B%B + B*(n/B^(p+1)) := by
  have nz : n/B ≠ 0 := by
    have l := (Nat.lt_digits_length_iff (by omega : 1<B) n).mp (by omega : 1 < (Nat.digits B n).length)
    rw [pow_one] at l
    exact Nat.ne_of_gt (Nat.div_pos l (by omega))
  have e : (Nat.digits B n).drop p = [n/B%B,n%B] := by
    rw [← pal, List.drop_reverse,len,show p+1+1-p=2 by omega,
      Nat.digits_eq_cons_digits_div (by omega) (by omega),Nat.digits_eq_cons_digits_div (by omega) nz]
    simp
  rw [middle hb hn len pal,Nat.self_div_pow_eq_ofDigits_drop p n hb,e,
    Nat.ofDigits_cons,Nat.ofDigits_singleton]

lemma change_base {B n p a c s t : ℕ} (hb : 2 ≤ B)
    (left : n/B^p=s+B*a) (right : n/(B+1)^p=t+(B+1)*c) :
    (p+1)*c+t+B*c ≤ B*a+s := by
  have lo := Nat.div_mul_le_self n ((B+1)^p)
  rw [right] at lo
  have hi : n < (s+B*a+1)*B^p :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (by rw [left]; omega)
  have e := Nat.mul_le_mul_left (t+(B+1)*c) (rise B p)
  have lt : (t+(B+1)*c)*(B+p) < (s+B*a+1)*B := Nat.lt_of_mul_lt_mul_right
    (show (t+(B+1)*c)*(B+p)*B^p < (s+B*a+1)*B*B^p by
      linarith only [e,Nat.mul_lt_mul_of_pos_left (lo.trans_lt hi) (by omega : 0<B)])
  have l : (p+1)*c+t+B*c < B*a+s+1 := Nat.lt_of_mul_lt_mul_right
    (show ((p+1)*c+t+B*c)*B < (B*a+s+1)*B by
      linarith only [lt,Nat.zero_le (t*p),Nat.zero_le (c*p)])
  omega

lemma sharpen {k B a c s t m : ℤ} (hk : 4 ≤ k) (hb : 4*k^2+6*k < B)
    (ca : c ≤ a) (ac : a ≤ c+1) (hs : s < B) (ht : 0 ≤ t)
    (bound : m*(B+1) ≤ 2*k*c+3*k) (shift : 2*k*c+t+B*c ≤ B*a+s)
    (cen : m=1 → B-k-2 ≤ 2*s ∧ 2*s ≤ B+3*k+2)
    (ends : m=2 → 2*s ≤ 3*k+2 ∨ 2*B-k-2 ≤ 2*s)
    (right : m=2 → 2*t ≤ 3*k+2 ∨ 2*(B+1)-k-2 ≤ 2*t)
    (hm : m=1 ∨ m=2) :
    a=c+1 ∧ (m=2 → 2*B-k-2 ≤ 2*s ∧ 2*t ≤ 3*k+2) := by
  have big : 10*k < B := by nlinarith
  have gap : a=c+1 := by
    by_contra! h
    have z : a=c := by omega
    rw [z] at shift
    rcases hm with q|q
    · specialize cen q
      rw [q] at bound
      linarith
    · rw [q] at bound
      linarith
  refine ⟨gap,fun h => ?_⟩
  rw [h] at bound
  rw [gap] at shift
  rcases ends h with e|e <;> rcases right h with f|f <;> constructor <;> linarith

lemma transfer {q n h : ℕ} (hq : 2 ≤ q) :
    let f := n/q^h
    let g := n/(q+1)^h
    g*(q+h) < (f+1)*q ∧ f*q < (g+1)*q+h*f := by
  intro f g
  have lo : f*q^h ≤ n := Nat.div_mul_le_self _ _
  have lo' : g*(q+1)^h ≤ n := Nat.div_mul_le_self _ _
  have hi : n < (f+1)*q^h := (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have hi' : n < (g+1)*(q+1)^h :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a:=q^h)
    linarith only [Nat.mul_le_mul_left g (rise q h),
      Nat.mul_lt_mul_of_pos_left (lo'.trans_lt hi) (by omega : 0<q)]
  · apply Nat.lt_of_mul_lt_mul_right (a:=(q+1)^h)
    linarith only [Nat.mul_le_mul_left f (spread q h),
      Nat.mul_lt_mul_of_pos_left (lo.trans_lt hi') (by omega : 0<q)]

lemma exterior {q n h : ℕ} (hq : 2 ≤ q)
    :
    let x := n/q^h
    let z := n/(q+1)^h
    z*(q+h) < (n/q^(h+1)+1)*q*q ∧ n/q^(h+1)*q < z+1+h*(n/q^(h+1)) ∧
    (h+1)*(n/(q+1)^(h+1)) + q*(n/(q+1)^(h+1)) ≤ x ∧
    x*q < (n/(q+1)^(h+1)+1)*(q+1)*q+h*x := by
  have gt := transfer (n:=n) (h:=h) hq
  dsimp only at gt
  have low (b : ℕ) (_hb : 0<b) : n/b^(h+1)*b ≤ n/b^h := by
    rw [pow_succ,← Nat.div_div_eq_div_mul]
    exact Nat.div_mul_le_self _ _
  have high (b : ℕ) (hb : 0<b) : n/b^h < (n/b^(h+1)+1)*b := by
    rw [pow_succ,← Nat.div_div_eq_div_mul]
    exact (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
  dsimp only
  refine ⟨gt.1.trans_le (Nat.mul_le_mul_right _ (high q (by omega))),?_,?_,?_⟩
  · by_cases hs : h ≤ q
    · apply Nat.lt_of_mul_lt_mul_right (a:=q)
      have t := Nat.mul_le_mul_left (q-h) (low q (by omega))
      have e := congrArg (fun y => y * (n/q^(h+1)*q)) (Nat.sub_add_cancel hs)
      have f := congrArg (fun y => y * (n/q^h)) (Nat.sub_add_cancel hs)
      linarith only [gt.2,t,e,f]
    · have t := Nat.mul_le_mul_right (n/q^(h+1)) (show q ≤ h by omega)
      linarith [Nat.zero_le (n/(q+1)^h)]
  · have t := Nat.mul_le_mul_right (q+h) (low (q+1) (by omega))
    have m := Nat.zero_le (h*(n/(q+1)^(h+1)))
    have e : (h+1)*(n/(q+1)^(h+1)) + q*(n/(q+1)^(h+1)) < n/q^h+1 := by
      apply Nat.lt_of_mul_lt_mul_right (a:=q)
      linarith only [t,m,gt.1]
    omega
  · exact gt.2.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_right _ (high (q+1) (by omega))) _)

lemma profile {k B x a c z s t m : ℤ} (hk : 4 ≤ k) (hb : 6*k*(k+1)<B)
    (ha : a<B) (h : a=c+1) (hm : m=1 ∨ m=2)
    (wa : 2*k*a-k ≤ m*B) (wc : m*(B+1) ≤ 2*k*c+3*k)
    (sl : m*B-k-2 ≤ 2*s) (su : 2*s ≤ B+3*k+2 ∨ s<B ∧ m=2)
    (tl : 0 ≤ t) (tu : 2*t ≤ (2-m)*(B+1)+3*k+2)
    (l : (s+B*a)*(B-1+(2*k-1)) < (x+1)*(B-1)*(B-1))
    (u : x*(B-1) < s+B*a+1+(2*k-1)*x)
    (v : (2*k-1+1)*z+(B+1)*z ≤ t+(B+1)*c)
    (w : (t+(B+1)*c)*(B+1) <
      (z+1)*(B+1+1)*(B+1)+(2*k-1)*(t+(B+1)*c)) :
    x=a+(2*m-1) ∧ z+m=c := by
  have big : 20*k < B := by nlinarith
  have large : k^2 < B := by nlinarith
  have lb : m*(B+1)-k ≤ 2*k*a := by rw [h]; linarith
  have bpos : 0 < B := by omega
  have xs : a+(2*m-1) ≤ x := by
    by_contra! no
    have L := mul_le_mul_of_nonneg_right (show x+1 ≤ a+(2*m-1) by omega)
      (sq_nonneg (B-1))
    have A := mul_le_mul_of_nonneg_right lb bpos.le
    have S := mul_le_mul_of_nonneg_right sl (show 0 ≤ B-1+(2*k-1) by omega)
    have kb := mul_le_mul_of_nonneg_right hk bpos.le
    have bb := mul_le_mul_of_nonneg_right big.le bpos.le
    rcases hm with rfl|rfl <;> linarith only [L,A,S,l,ha,large,big,hk,kb,bb]
  have xu : x ≤ a+(2*m-1) := by
    by_contra! no
    have L := mul_le_mul_of_nonneg_right (show a+2*m ≤ x by omega)
      (show 0 ≤ B-2*k by omega)
    rcases hm with rfl|rfl <;> rcases su with h'|⟨h',e⟩ <;> linarith
  have zs : c ≤ z+m := by
    by_contra! no
    have L := mul_le_mul_of_nonneg_right (show z+1+m ≤ c by omega)
      (show 0 ≤ (B+1+1)*(B+1) by positivity)
    have A := mul_le_mul_of_nonneg_right (show 2*k*c ≤ m*(B+1+1) by
      rw [h] at wa; linarith [show 0 ≤ m by omega]) (show 0 ≤ B+1 by omega)
    have T := mul_nonneg tl (show 0 ≤ B+1-(2*k-1) by omega)
    linarith only [L,A,T,w]
  have zu : z+m ≤ c := by
    by_contra! no
    have L := mul_le_mul_of_nonneg_right (show c+1-m ≤ z by omega)
      (show 0 ≤ B+1+2*k by omega)
    rcases hm with rfl|rfl <;> linarith only [L,v,wc,tu,big,hk]
  omega

lemma even_start {n B : ℕ} (hh : B ∣ n-n%B) (hr : (B+2) ∣ n-n%(B+2))
    (e : n%B=n%(B+2)+3) : Even (B-1) := by
  have left := Nat.mod_le n B
  have right := Nat.mod_le n (B+2)
  by_cases he : Even B
  · have h2 := even_iff_two_dvd.mp he
    have h4 := dvd_trans h2 hh
    have h5 := dvd_trans (show 2 ∣ B+2 by omega) hr
    omega
  · rw [even_iff_two_dvd] at *
    omega

lemma outside {B n k : ℕ} (hb : 3 ≤ B) (hk : 4 ≤ k)
    (leading : ∀ D : ℕ, B-1 ≤ D → D ≤ B+2 → n/D^(2*k)=n%D)
    (two : ∀ D : ℕ, B ≤ D → D ≤ B+1 → n/D^(2*k-1)=n/D%D + D*(n%D)) :
    let x : ℤ := (n%(B-1):ℕ)
    let z : ℤ := (n%(B+2):ℕ)
    let a : ℤ := (n%B:ℕ)
    let c : ℤ := (n%(B+1):ℕ)
    let s : ℤ := (n/B%B:ℕ)
    let t : ℤ := (n/(B+1)%(B+1):ℕ)
    (s+B*a)*(B-1+(2*(k:ℤ)-1)) < (x+1)*(B-1)*(B-1) ∧
    x*(B-1) < s+B*a+1+(2*(k:ℤ)-1)*x ∧
    (2*(k:ℤ)-1+1)*z+(B+1)*z ≤ t+(B+1)*c ∧
    (t+(B+1)*c)*(B+1) < (z+1)*(B+1+1)*(B+1)+(2*(k:ℤ)-1)*(t+(B+1)*c) := by
  obtain ⟨l,u,_,_⟩ := exterior (n:=n) (h:=2*k-1) (by omega : 2 ≤ B-1)
  obtain ⟨_,_,v,w⟩ := exterior (n:=n) (h:=2*k-1) (by omega : 2 ≤ B+1)
  rw [show B-1+1=B by omega,two B le_rfl (by omega),show 2*k-1+1=2*k by omega,
    leading (B-1) le_rfl (by omega)] at l u
  rw [two (B+1) (by omega) le_rfl,show 2*k-1+1=2*k by omega,show B+1+1=B+2 by omega,
    leading (B+2) (by omega) le_rfl] at v w
  dsimp only
  rw [show (B:ℤ)-1=((B-1:ℕ):ℤ) by omega,show 2*(k:ℤ)-1=((2*k-1:ℕ):ℤ) by omega]
  refine ⟨by exact_mod_cast l,by exact_mod_cast u,?_,by exact_mod_cast w⟩
  rw [show ((2*k-1:ℕ):ℤ)+1=((2*k:ℕ):ℤ) by omega]
  exact_mod_cast v

def H1 : Prop :=
  ∀ n b k : ℕ, 2 ≤ b → 4 ≤ k →
    let B := b+1
    let a := n%B
    let c := n%(B+1)
    let s := n/B%B
    let t := n/(B+1)%(B+1)
    6*k*(k+1)<B → (b+3)^(2*k) ≤ n → n < b^(2*k+1) →
    n%b=a+1 → a=c+1 → c=n%(b+3)+1 →
    2*k*a ≤ 1*B+k → 1*B ≤ 2*k*a+3*k →
    2*k*c ≤ 1*(B+1)+k → 1*(B+1) ≤ 2*k*c+3*k →
    B ≤ 2*s+k+2 → 2*s ≤ B+3*k+2 →
    B+1 ≤ 2*t+k+2 → 2*t ≤ B+1+3*k+2 →
    ¬ ∀ i < 4, NontrivPalindrome (b+i) n

def H2 : Prop :=
  ∀ n b k : ℕ, 2 ≤ b → 4 ≤ k →
    let B := b+1
    let a := n%B
    let c := n%(B+1)
    let s := n/B%B
    let t := n/(B+1)%(B+1)
    6*k*(k+1)<B → (b+3)^(2*k) ≤ n → n < b^(2*k+1) →
    Even b → n%b=a+3 → a=c+1 → c=n%(b+3)+2 →
    2*k*a ≤ 2*B+k → 2*B ≤ 2*k*a+3*k →
    2*k*c ≤ 2*(B+1)+k → 2*(B+1) ≤ 2*k*c+3*k →
    2*B ≤ 2*s+k+2 → 2*t ≤ 3*k+2 →
    ¬ ∀ i < 4, NontrivPalindrome (b+i) n
set_option maxHeartbeats 1800000 in
lemma classify (one : H1) (twoCases : H2) {n b k : ℕ} (hb : 2 ≤ b) (hk : 4 ≤ k)
    (large : 6*k*(k+1)<b+1) (lo : (b+3)^(2*k) ≤ n) (hi : n < b^(2*k+1))
    (all : ∀ i < 4, NontrivPalindrome (b+i) n) : False := by
  let B := b+1
  change 6*k*(k+1)<B at large
  have hB : 3 ≤ B := by unfold B; omega
  have hn : 0<n := lt_of_lt_of_le (by positivity) lo
  have pal := fun i (h : i<4) => (all i h).2
  have base : B-1=b := by unfold B; omega
  have lo' : (B+2)^(2*k) ≤ n := lo
  have hi' : n < (B-1)^(2*k+1) := by rwa [base]
  have lengths (D : ℕ) (h : B-1 ≤ D) (u : D ≤ B+2) :
      (Nat.digits D n).length=2*k+1 := by
    have low := (Nat.lt_digits_length_iff (by omega : 1<D) n).mpr
      ((Nat.pow_le_pow_left u _).trans lo')
    have high := (Nat.digits_length_le_iff (by omega : 1<D) n).mpr
      (hi'.trans_le (Nat.pow_le_pow_left h _))
    omega
  have symm (D : ℕ) (h : B-1 ≤ D) (u : D ≤ B+2) :
      (Nat.digits D n).reverse=Nat.digits D n := by
    simpa only [show b+(D-b)=D by omega] using pal (D-b) (by omega)
  have win := fun (D : ℕ) (h : B ≤ D) (u : D ≤ B+1) =>
    window (B:=D) (by omega) hk (by omega : 0<n)
      (fun v hv hv' => lengths v (by omega) (by omega))
      (fun v hv hv' => symm v (by omega) (by omega))
  have leading (D : ℕ) (h : B-1 ≤ D) (u : D ≤ B+2) : n/D^(2*k)=n%D :=
    middle (by omega) (by omega) (lengths D (by omega) (by omega)) (symm D (by omega) (by omega))
  have short : ¬ B ≤ 4*k^2+6*k := by nlinarith
  obtain ⟨m,m1,m2,r,sr⟩ := win B le_rfl (by omega)
  obtain ⟨j,j1,j2,q,tq⟩ := win (B+1) (by omega) le_rfl
  have bounds := leading_bounds (B:=B) (p:=2*k) (by omega)
    (hi'.trans_le (Nat.pow_le_pow_left (by omega) _))
    ((Nat.pow_le_pow_left (by omega) _).trans lo')
  dsimp only at bounds
  obtain ⟨hc,ca,ab,ac,pc⟩ := bounds
  rw [leading B (by omega) (by omega)] at m1 m2 ca ab ac pc
  rw [leading (B+1) (by omega) (by omega)] at j1 j2 hc ca ac pc
  have bk : 4*(k:ℤ)^2+6*k < B := by exact_mod_cast Nat.lt_of_not_ge short
  have ki : (4:ℤ) ≤ k := by omega
  have pc' : 2*(k:ℤ)*(n%(B+1):ℕ) < (B:ℤ)*((n%B:ℕ)+1-((n%(B+1):ℕ):ℤ)) := by
    rw [Nat.mul_sub] at pc
    have e : 2*k*(n%(B+1))+B*(n%(B+1)) < B*(n%B+1) := by omega
    rw [mul_sub]
    apply lt_sub_iff_add_lt.mpr
    exact_mod_cast e
  simp only [Nat.cast_add,Nat.cast_one] at j1 j2 tq
  obtain ⟨eq,gap,hm⟩ := compare_indices ki bk (by exact_mod_cast hc)
    (by exact_mod_cast ca) (by exact_mod_cast ab) (by exact_mod_cast ac) pc' m1 m2 j1 j2
  subst j
  have sh := parity_strip ki bk (by positivity) (by exact_mod_cast Nat.mod_lt (n/B) (by omega : 0<B)) sr
  have th := parity_strip ki (B:=(B:ℤ)+1) (c:=((n/(B+1)%(B+1):ℕ):ℤ)) (by omega) (by positivity)
    (by exact_mod_cast Nat.mod_lt (n/(B+1)) (by omega : 0<B+1)) tq
  have two (D : ℕ) (h : B ≤ D) (u : D ≤ B+1) :
      n/D^(2*k-1) = n/D%D + D*(n%D) := by
    have e := prefix_two (p:=2*k-1) (B:=D) (n:=n) (by omega) (by omega)
      (by rw [show 2*k-1+1=2*k by omega]; exact lengths D (by omega) (by omega))
      (symm D (by omega) (by omega))
    rwa [show 2*k-1+1=2*k by omega,leading D (by omega) (by omega)] at e
  have shift := change_base (by omega) (two B le_rfl (by omega)) (two (B+1) (by omega) le_rfl)
  rw [show 2*k-1+1=2*k by omega] at shift
  obtain ⟨drop,ends⟩ := sharpen ki bk (t:=((n/(B+1)%(B+1):ℕ):ℤ)) (by exact_mod_cast ca) gap
    (by exact_mod_cast Nat.mod_lt (n/B) (by omega : 0<B)) (by positivity)
    j2 (by exact_mod_cast shift) sh.1 sh.2 th.2 hm
  obtain ⟨l,u,v,w⟩ := outside hB hk leading two
  have sl : m*B-k-2 ≤ 2*((n/B%B:ℕ):ℤ) := by
    rcases hm with h|h
    · rw [h,one_mul]; exact (sh.1 h).1
    · rw [h]; exact (ends h).1
  have su : 2*((n/B%B:ℕ):ℤ) ≤ B+3*k+2 ∨ ((n/B%B:ℕ):ℤ)<B ∧ m=2 := by
    rcases hm with h|h
    · exact Or.inl (sh.1 h).2
    · exact Or.inr ⟨by exact_mod_cast Nat.mod_lt (n/B) (by omega : 0<B),h⟩
  have tu : 2*((n/(B+1)%(B+1):ℕ):ℤ) ≤ (2-m)*(B+1)+3*k+2 := by
    rcases hm with h|h
    · rw [h,show (2:ℤ)-1=1 by decide,one_mul]; exact (th.1 h).2
    · rw [h,sub_self,zero_mul,zero_add]; exact (ends h).2
  have big : 6*(k:ℤ)*(k+1)<B := by exact_mod_cast large
  obtain ⟨left,right⟩ := profile ki big (by exact_mod_cast ab) drop hm m1 j2 sl su
    (by positivity) tu l u v w
  rw [base] at left
  rw [show B+2=b+3 by rfl] at right
  rcases hm with h|h
  · obtain ⟨x,y⟩ := sh.1 h
    obtain ⟨z,f⟩ := th.1 h
    rw [h,one_mul] at m1 m2 j1 j2
    rw [sub_le_iff_le_add] at m1 j1
    norm_cast at m1 m2 j1 j2
    rw [h] at left right
    unfold B at *
    apply one n b k hb hk large lo hi _ _ _ _ _ _ _ _ _ _ _ all <;> omega
  · obtain ⟨x,y⟩ := ends h
    rw [h] at m1 m2 j1 j2 left right
    rw [sub_le_iff_le_add] at m1 j1
    norm_cast at m1 m2 j1 j2
    have div (D : ℕ) : D ∣ n-n%D := by
      have h := Nat.mod_add_div n D
      exact ⟨n/D,by omega⟩
    have even := even_start (div B) (div (B+2)) (by rw [show B+2=b+3 by rfl]; omega)
    rw [base] at even
    unfold B at *
    apply twoCases n b k hb hk large lo hi even _ _ _ _ _ _ _ _ _ all <;> omega

theorem main : H1 → H2 → OMA.R_mo_268590_R1_H1_R1_H3_R1.H2 := by
  intro one two k hk b j e E t T z hb
  dsimp only
  intro large _ _ _ _ _ _ _ lo hi _ _ pal
  exact classify one two hb hk large lo hi pal

end OMA.R_mo_268590_R1_H1_R1_H3_R1_H2_R3

namespace Child0

-- Step mo-268590.R1.H1.R1.H3.R1.H2.R3.H1: hypothesis H1 of reduction mo-268590.R1.H1.R1.H3.R1.H2.R3
-- Credit: @amp2600
-- H1 := ∀ n b k : ℕ, 2 ≤ b → 4 ≤ k →     let B := b+1     let a := n%B     let c := n%(B+1)     let s := n/B%B     let t := n/(B+1)%(B+1)     6*k*(k+1)<B → (b+3)^(2*k) ≤ n → n < b^(2*k+1) →     n%b=a+1 → a=c+1 → c=n%(b+3)+1 →     2*k*a ≤ 1*B+k → 1*B ≤ 2*k*a+3*k →     2*k*c ≤ 1*(B+1)+k → 1*(B+1) ≤ 2*k*c+3*k →     B ≤ 2*s+k+2 → 2*s ≤ B+3*k+2 →     B+1 ≤ 2*t+k+2 → 2*t ≤ B+1+3*k+2 →     ¬ ∀ i < 4, NontrivPalindrome (b+i) n

open Finset
open OMA.S_mo_268590 OMA.R_mo_268590_R1_H1_R1_H3_R1_H2_R3


-- Adapt the reciprocal polynomial calculation of @kumagi (PR #382100)
-- to track both signs on the same list of digits.
private def EvalAt (b k : ℕ) (x : ℤ) (l : List ℕ) (s : ℤ) : Prop :=
  ∃ t : ℤ, (1-(k:ℤ)*x*(b-x))*((Nat.ofDigits b l : ℕ):ℤ)=s+((b:ℤ)-x)^2*t

private lemma wrapEval {b k a : ℕ} {m : List ℕ} {x s : ℤ} (hx : x^2=1)
    (hm : m.length=2*k+1) (e : EvalAt b k x m s) :
    EvalAt b (k+1) x (a::(m++[a])) (2*a+x*s) := by
  let B := (b:ℤ)-x
  have hb : (b:ℤ)=B+x := by unfold B; ring
  obtain ⟨t,e⟩ := e
  change (1-(k:ℤ)*x*B)*_=s+B^2*t at e
  obtain ⟨z,hz⟩ := even_power B x hx (k+1)
  let K : ℤ := k+1
  have coeff : (1-K*x*B)*(B+x) = x*(1-k*x*B)-K*x*B^2 := by
    unfold K
    linear_combination -B*hx
  have ends : (1-K*x*B)*(1+(B+x)^(2*(k+1))) =
      2+B^2*((1-K*x*B)*z-2*K^2) := by
    rw [hz]
    push_cast
    unfold K
    linear_combination -2*((k:ℤ)+1)^2*B^2*hx
  refine ⟨(a:ℤ)*((1-K*x*B)*z-2*K^2)+x*t-K*x*Nat.ofDigits b m,?_⟩
  have form : ((Nat.ofDigits b (a::(m++[a])) : ℕ):ℤ) =
      a*(1+(B+x)^(2*(k+1)))+(B+x)*Nat.ofDigits b m := by
    rw [Nat.ofDigits_cons,Nat.ofDigits_append,Nat.ofDigits_singleton,hm]
    push_cast
    rw [hb,show 2*(k+1)=2*k+1+1 by omega,pow_succ]
    ring
  rw [form, Nat.cast_succ]
  change (1-K*x*B)*_ = 2*a+x*s+B^2*_
  linear_combination (a:ℤ)*ends + ((Nat.ofDigits b m : ℕ):ℤ)*coeff + x*e

private lemma bothSigns {b k : ℕ} {l : List ℕ} (hl : l.length=2*k+1)
    (hp : l.reverse=l) (bound : ∀ a ∈ l, a < b) :
    ∃ s t : ℤ, EvalAt b k 1 l s ∧ EvalAt b k (-1) l t ∧
      0 ≤ s+t ∧ s+t ≤ 2*(k+1)*((b:ℤ)-1) ∧
      0 ≤ s-t ∧ s-t ≤ 2*k*((b:ℤ)-1) := by
  induction k generalizing l with
  | zero =>
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (by simpa using hl)
    have h := bound a (by simp)
    refine ⟨a,a,⟨0,by simp⟩,⟨0,by simp⟩,?_⟩
    push_cast
    constructor <;> [omega; constructor <;> [linarith; simp]]
  | succ k ih =>
    obtain ⟨a,m,rfl,hm,pm⟩ := peel hl hp
    obtain ⟨s,t,es,et,lo,hi,lo',hi'⟩ := ih hm pm (fun v hv => bound v (by simp [hv]))
    have ha := bound a (by simp)
    refine ⟨_,_,wrapEval (by decide) hm es,wrapEval (by decide) hm et,?_⟩
    push_cast
    have h : (a:ℤ) ≤ b-1 := by omega
    have h' : 0 ≤ (a:ℤ) := by positivity
    constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]]

private lemma coupled {b k n : ℕ} (hb : 2 ≤ b) (hk : 4 ≤ k) (hn : 0<n)
    (hl : (Nat.digits b n).length=2*k+1) (hp : (Nat.digits b n).reverse=Nat.digits b n) :
    ∃ s t u v : ℤ,
      (1-(k:ℤ)*(b-1:ℤ))*n=s+((b:ℤ)-1)^2*u ∧
      (1+(k:ℤ)*(b+1:ℤ))*n=t+((b:ℤ)+1)^2*v ∧
      0 ≤ s ∧ s ≤ (2*k+1)*((b:ℤ)-1) ∧
      -(k:ℤ)*(b-1:ℤ) ≤ t ∧ t ≤ (k+1)*((b:ℤ)-1) ∧
      4*((n/b%b:ℕ):ℤ) ≤ s-t ∧ s-t ≤ 4*((n/b%b:ℕ):ℤ)+2*(k-2:ℤ)*(b-1:ℤ) := by
  obtain ⟨j,rfl⟩ : ∃ j, k=j+1+1 := ⟨k-2,by omega⟩
  obtain ⟨a,m,e,hm,pm⟩ := peel hl hp
  obtain ⟨d,l,rfl,hll,pl⟩ := peel hm pm
  have bound : ∀ x ∈ a::((d::(l++[d]))++[a]), x < b := by
    rw [← e]
    exact fun x hx => Nat.digits_lt_base (by omega) hx
  have ha := bound a (by simp)
  have hd := bound d (by simp)
  have he : n/b%b=d := by
    have nd : n/b ≠ 0 := by
      have := (Nat.lt_digits_length_iff (by omega : 1<b) n).mp (by omega : 1 < (Nat.digits b n).length)
      rw [pow_one] at this
      exact Nat.ne_of_gt (Nat.div_pos this (by omega))
    rw [Nat.digits_eq_cons_digits_div (by omega) (by omega),Nat.digits_eq_cons_digits_div (by omega) nd] at e
    exact (List.cons.inj (List.cons.inj e).2).1
  obtain ⟨s,t,es,et,lo,hi,lo',hi'⟩ := bothSigns (b:=b) hll pl (fun x hx => bound x (by simp [hx]))
  have ex := wrapEval (a:=a) (by decide) hm (wrapEval (a:=d) (by decide) hll es)
  have ey := wrapEval (a:=a) (by decide) hm (wrapEval (a:=d) (by decide) hll et)
  rw [← e] at ex ey
  obtain ⟨u,eu⟩ := ex
  obtain ⟨v,ev⟩ := ey
  simp only [Nat.ofDigits_digits,mul_one,mul_neg,sub_neg_eq_add,neg_mul] at eu ev
  refine ⟨_,_,u,v,eu,ev,?_⟩
  rw [he]
  push_cast
  have h1 : (a:ℤ) ≤ b-1 := by omega
  have h2 : (d:ℤ) ≤ b-1 := by omega
  have h3 : 0 ≤ (a:ℤ) := by positivity
  have h4 : 0 ≤ (d:ℤ) := by positivity
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
private lemma trailingPair (n q : ℕ) :
    ∃ w : ℤ, (n:ℤ) = ((n%q:ℕ):ℤ) + (q:ℤ)*((n/q%q:ℕ):ℤ) + (q:ℤ)^2*w := by
  refine ⟨((n/q/q:ℕ):ℤ), ?_⟩
  have a : ((n%q:ℕ):ℤ) + (q:ℤ)*((n/q:ℕ):ℤ) = n := by exact_mod_cast Nat.mod_add_div n q
  have b : ((n/q%q:ℕ):ℤ) + (q:ℤ)*((n/q/q:ℕ):ℤ) = ((n/q:ℕ):ℤ) := by
    exact_mod_cast Nat.mod_add_div (n/q) q
  linear_combination -a - (q:ℤ)*b


private lemma liftPair {q n k : ℕ} {x S W : ℤ}
    (h : (1-(k:ℤ)*x*q)*n=S+(q:ℤ)^2*W) :
    ∃ j : ℤ, S = ((n%q:ℕ):ℤ) + (q:ℤ)*(((n/q%q:ℕ):ℤ)-k*x*((n%q:ℕ):ℤ)+q*j) := by
  obtain ⟨w,ew⟩ := trailingPair n q
  refine ⟨w-(k:ℤ)*x*((n/q%q:ℕ):ℤ)-(k:ℤ)*x*q*w-W,?_⟩
  linear_combination -h + (1-(k:ℤ)*x*q)*ew

private lemma normLift {A Q S L j k : ℤ} (hQ : 10*k+10<Q) (hk : 4 ≤ k)
    (ha : 0 ≤ A) (hb : A<Q) (lo : -k*Q ≤ S) (hi : S ≤ (2*k+1)*Q)
    (l : -3*Q ≤ 4*L) (r : 4*L ≤ 3*Q)
    (e : S = A+Q*(L+Q*j)) : S = A+Q*L := by
  have hq : 0 < Q := by omega
  rcases lt_trichotomy j 0 with h|h|h
  · have := mul_le_mul_of_nonneg_left (show j ≤ -1 by omega) hq.le
    have g : L+Q*j ≤ -k-1 := by omega
    linarith only [e,lo,hb,mul_le_mul_of_nonneg_left g hq.le]
  · simp [h] at e
    exact e
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ j by omega) hq.le
    have g : 2*k+2 ≤ L+Q*j := by omega
    linarith only [e,hi,ha,hq,mul_le_mul_of_nonneg_left g hq.le]

private def oddWeight (Q k A C v t : ℤ) : ℤ :=
  A-C+Q*(v-k*A)-(Q+2)*(t+k*C-(Q+2))

private lemma combine {b k n : ℕ} (hk : 4 ≤ k) (hb : 10*k+10<b) (hn : 0<n)
    (hl : (Nat.digits (b+1) n).length=2*k+1)
    (hp : (Nat.digits (b+1) n).reverse=Nat.digits (b+1) n)
    (ha : b ≤ 4*k*(n%b) ∧ 4*k*(n%b) ≤ 3*b)
    (hc : b+2 ≤ 4*k*(n%(b+2)) ∧ 4*k*(n%(b+2)) ≤ 3*(b+2)) :
    let d := oddWeight b k (n%b:ℕ) (n%(b+2):ℕ) (n/b%b:ℕ) (n/(b+2)%(b+2):ℕ)
    4*((n/(b+1)%(b+1):ℕ):ℤ) ≤ d ∧
      d ≤ 4*((n/(b+1)%(b+1):ℕ):ℤ)+2*(k-2:ℤ)*b := by
  obtain ⟨s,t,u,v,es,et,ls,hs,lt,ht,lo,hi⟩ := coupled (by omega) hk hn hl hp
  simp only [Nat.cast_add,Nat.cast_one] at es et hs lt ht hi
  rw [add_sub_cancel_right] at es hs lt ht hi
  obtain ⟨i,ei⟩ := liftPair (x:=1) (q:=b) (k:=k) (W:=u) (S:=s) (n:=n) (by simpa using es)
  obtain ⟨j,ej⟩ := liftPair (x:= -1) (q:=b+2) (k:=k) (W:=v) (S:=t) (n:=n) (by
    push_cast
    convert et using 1 <;> ring)
  have a0 := Nat.mod_lt n (by omega : 0<b)
  have a1 := Nat.mod_lt (n/b) (by omega : 0<b)
  have c0 := Nat.mod_lt n (by omega : 0<b+2)
  have c1 := Nat.mod_lt (n/(b+2)) (by omega : 0<b+2)
  have a : (b:ℤ) ≤ 4*k*((n%b:ℕ):ℤ) ∧ 4*k*((n%b:ℕ):ℤ) ≤ 3*b := by exact_mod_cast ha
  have c : (b:ℤ)+2 ≤ 4*k*((n%(b+2):ℕ):ℤ) ∧ 4*k*((n%(b+2):ℕ):ℤ) ≤ 3*(b+2:ℤ) := by exact_mod_cast hc
  rw [mul_one] at ei
  have s' := normLift (k:=k) (by omega) (by omega) (by omega) (by omega)
    (by nlinarith only [ls,show 0 ≤ (k:ℤ)*b by positivity]) hs
    (by linarith only [a.2, show 0 ≤ ((n/b%b:ℕ):ℤ) by positivity])
    (by linarith only [a.1,show ((n/b%b:ℕ):ℤ)<b by omega]) ei
  have et' : t = ((n%(b+2):ℕ):ℤ) + ((b:ℤ)+2)*
      ((((n/(b+2)%(b+2):ℕ):ℤ)+k*((n%(b+2):ℕ):ℤ)-(b+2:ℤ))+(b+2:ℤ)*(j+1)) := by
    simp only [Nat.cast_add,Nat.cast_ofNat] at ej
    linarith only [ej]
  have t' := normLift (k:=k) (by omega) (by omega) (by omega) (by omega)
    (by linarith only [lt,show 0 ≤ (k:ℤ) by positivity])
    (by linarith only [ht,show 0 ≤ (k:ℤ)*b by positivity,show 0 ≤ (k:ℤ) by positivity])
    (by linarith only [c.1,show 0 ≤ ((n/(b+2)%(b+2):ℕ):ℤ) by positivity])
    (by linarith only [c.2,show ((n/(b+2)%(b+2):ℕ):ℤ)<b+2 by omega]) et'
  dsimp only [oddWeight]
  constructor <;> linarith only [s',t',lo,hi]

private lemma rise2 (Q : ℤ) (h : 2 ≤ Q) (p : ℕ) :
    (2*Q^2 + 2*(p:ℤ)*Q + (p:ℤ)*(p+1))*(Q-1)^p ≤ 2*Q^2*Q^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ Q p,pow_succ (Q-1) p]
    push_cast
    have hq : 0 ≤ Q := by omega
    have hh : 0 ≤ Q-1 := by omega
    linarith only [mul_le_mul_of_nonneg_right ih hq,
      show 0 ≤ ((p:ℤ)+1)*(p+2)*(Q-1)^p by positivity]

private lemma fall2 (Q : ℤ) (h : 2 ≤ Q) (p : ℕ) :
    (2*Q^3 - 2*(p:ℤ)*Q^2 + (p:ℤ)*(p+1)*(Q-p))*(Q+1)^p ≤ 2*Q^3*Q^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ Q p,pow_succ (Q+1) p]
    push_cast
    have hq : 0 ≤ Q := by omega
    linarith only [mul_le_mul_of_nonneg_right ih hq,
      show 0 ≤ (2*(p:ℤ)*(p+1)*Q + ((p:ℤ)+1)^2*(p+2))*(Q+1)^p by positivity]

private lemma compareFloors {Q W n p : ℕ} (_hq : 0<Q) (hw : 0<W)
    (A C : ℤ) (hc : 0<C)
    (h : A*(W:ℤ)^p ≤ C*(Q:ℤ)^p) :
    A*((n/Q^p:ℕ):ℤ) < C*(((n/W^p:ℕ):ℤ)+1) := by
  have lo : ((n/Q^p:ℕ):ℤ)*(Q:ℤ)^p ≤ n := by exact_mod_cast Nat.div_mul_le_self n (Q^p)
  have hi : (n:ℤ) < (((n/W^p:ℕ):ℤ)+1)*(W:ℤ)^p := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul (by positivity : 0<W^p)).mp (Nat.lt_succ_self (n/W^p))
  apply (mul_lt_mul_iff_left₀ (by positivity : 0<(W:ℤ)^p)).mp
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ ((n/Q^p:ℕ):ℤ) by positivity),
    mul_lt_mul_of_pos_left (lo.trans_lt hi) hc]

private lemma leftMove {Q k a s v : ℤ} (hk : 4 ≤ k) (hb : 6*k*(k+1)<Q)
    (ha : Q ≤ 2*k*a+3*k) (hs : Q ≤ 2*s+k+2) (hs0 : 0 ≤ s)
    (h : (2*Q^2+2*(2*k-1)*Q+(2*k-1)*(2*k))*(s+Q*a) <
      2*Q^2*(v+(Q-1)*(a+1)+1)) :
    s+2*k-(Q-2*k*a)-1 ≤ v := by
  have hq : 0 < Q := by nlinarith
  have pp : 0 ≤ 2*k-1 := by omega
  have small : (2*k-1)*(Q-2*s+Q-2*k*a) ≤ 2*Q := by
    have h1 : Q-2*s+Q-2*k*a ≤ 4*k+2 := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left h1 pp,hb,hk,sq_nonneg k]
  by_contra! bad
  have e : v ≤ s+2*k-(Q-2*k*a)-2 := by omega
  linarith only [h,mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 2*Q^2),
    mul_le_mul_of_nonneg_left small hq.le,show 0 ≤ (2*k-1)*(2*k)*s by positivity]

private lemma rightMove {Q k c t u : ℤ} (hk : 4 ≤ k) (hb : 6*k*(k+1)<Q)
    (he : 0 ≤ Q-2*k*c) (hc : Q ≤ 2*k*c+3*k) (ht : 2*t ≤ Q+3*k+2) (ht0 : 0 ≤ t)
    (h : (2*Q^3-2*(2*k-1)*Q^2+(2*k-1)*(2*k)*(Q-(2*k-1)))*(t+Q*c) <
      2*Q^3*(u+(Q+1)*(c-1)+1)) :
    t+Q-2*k*c-1 ≤ u := by
  have hq : 0 < Q := by nlinarith
  have pp : 0 ≤ 2*k-1 := by omega
  have small : (2*k-1)*(2*t-Q+Q-2*k*c+(2*k-1)) ≤ 4*Q := by
    have h1 : 2*t-Q+Q-2*k*c+(2*k-1) ≤ 8*k+1 := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left h1 pp,hb,hk,sq_nonneg k]
  have hqc : 0 ≤ Q-(2*k-1) := by nlinarith
  by_contra! bad
  have e : u ≤ t+Q-2*k*c-2 := by omega
  linarith only [h,mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 2*Q^3),
    mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ Q^2),
    show 0 ≤ (2*k-1)*(2*k)*(Q-(2*k-1))*t by positivity,
    show 0 ≤ (2*k-1)^2*(Q-2*k*c)*Q by positivity]

private lemma conflict {B k a s t v u : ℤ} (hk : 4 ≤ k) (hb : 6*k*(k+1)<B)
    (ha : 2*k*a ≤ B+k) (hs : 2*s ≤ B+3*k+2) (ht : B+1 ≤ 2*t+k+2)
    (hv : s+2*k-(B-2*k*a)-1 ≤ v)
    (hu : t+(B+1)-2*k*(a-1)-1 ≤ u)
    (d1 : oddWeight (B-1) k (a+1) (a-1) v t ≤ 4*s+2*(k-2)*(B-1))
    (d2 : 4*t ≤ oddWeight B k a (a-2) s u) : False := by
  have h : 10*k+20 < B := by nlinarith
  unfold oddWeight at d1 d2
  linarith only [h,hk,ha,hs,ht,d1,d2,mul_le_mul_of_nonneg_left hv (show 0 ≤ B-1 by omega),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ B+2 by omega)]

private lemma moveBoth {Q W k n : ℕ} (hk : 4 ≤ k) (hb : 6*k*(k+1)<Q)
    (hW : Q=W+1)
    (top : ∀ D, W ≤ D → D ≤ Q+2 → n/D^(2*k-1)=n/D%D+D*(n%D))
    (hA : n%W=n%Q+1) (hac : n%Q=n%(Q+1)+1) (hcz : n%(Q+1)=n%(Q+2)+1)
    (ha : 2*k*(n%Q) ≤ Q+k) (ha' : Q ≤ 2*k*(n%Q)+3*k)
    (hc : Q+1 ≤ 2*k*(n%(Q+1))+3*k)
    (hs : Q ≤ 2*(n/Q%Q)+k+2) (ht : 2*(n/(Q+1)%(Q+1)) ≤ Q+1+3*k+2) :
    let a := ((n%Q:ℕ):ℤ)
    let s := ((n/Q%Q:ℕ):ℤ)
    let t := ((n/(Q+1)%(Q+1):ℕ):ℤ)
    let v := ((n/W%W:ℕ):ℤ)
    let u := ((n/(Q+2)%(Q+2):ℕ):ℤ)
    s+2*k-(Q-2*k*a:ℤ)-1 ≤ v ∧ t+(Q+1:ℤ)-2*k*(a-1)-1 ≤ u := by
  intro a s t v u
  have q : 2 < Q := by nlinarith
  have q' : 0 < W := by omega
  have big : 6*(k:ℤ)*(k+1)<Q := by exact_mod_cast hb
  have hQ : (W:ℤ)=(Q:ℤ)-1 := by omega
  have hAC : ((n%(Q+1):ℕ):ℤ) = a-1 := by unfold a; omega
  have hCZ : ((n%(Q+2):ℕ):ℤ) = a-1-1 := by unfold a; omega
  have hp : ((2*k-1:ℕ):ℤ) = 2*k-1 := by omega
  have hca : (Q:ℤ)+1 ≤ 2*k*(a-1)+3*k := by rw [← hAC]; exact_mod_cast hc
  constructor
  · apply leftMove (by omega : 4 ≤ (k:ℤ)) big (by unfold a; exact_mod_cast ha')
      (by unfold s; exact_mod_cast hs) (by unfold s; positivity)
    have e := rise2 Q (by omega) (2*k-1)
    rw [← hQ] at e
    have f := compareFloors (n:=n) (by omega) q' _ _ (by positivity) e
    rw [top Q (by omega) (by omega),top W le_rfl (by omega),hA] at f
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,hp,hQ] at f
    unfold a s v
    linarith only [f]
  · have hae : 2*(k:ℤ)*a ≤ Q+k := by unfold a; exact_mod_cast ha
    apply rightMove (by omega : 4 ≤ (k:ℤ)) (show 6*(k:ℤ)*(k+1)<Q+1 by omega)
      (by linarith) hca (by unfold t; exact_mod_cast ht) (by unfold t; positivity)
    have e := fall2 (↑(Q+1:ℕ)) (by omega) (2*k-1)
    rw [show ((Q+1:ℕ):ℤ)+1 = ((Q+2:ℕ):ℤ) by omega] at e
    have f := compareFloors (n:=n) (by omega) (by omega) _ _ (by positivity) e
    rw [top (Q+1) (by omega) (by omega),top (Q+2) (by omega) le_rfl] at f
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,hp,hAC,hCZ] at f
    unfold t u
    linarith only [f]

theorem result : OMA.R_mo_268590_R1_H1_R1_H3_R1_H2_R3.H1 := by
  intro n b k hb hk B a c s t big lo hi hA hac hcz ha ha' hc hc' hs hs' ht ht' all
  have hn : 0<n := lt_of_lt_of_le (by positivity) lo
  have lengths (D : ℕ) (h : b ≤ D) (u : D ≤ b+3) :
      (Nat.digits D n).length=2*k+1 := by
    have low := (Nat.lt_digits_length_iff (by omega : 1<D) n).mpr
      ((Nat.pow_le_pow_left u _).trans lo)
    have high := (Nat.digits_length_le_iff (by omega : 1<D) n).mpr
      (hi.trans_le (Nat.pow_le_pow_left h _))
    omega

  simp only [one_mul] at ha ha' hc hc' hs hs' ht ht'
  have bp : 10*k+10<b := by unfold B at big; nlinarith
  have top (D : ℕ) (h : b ≤ D) (u : D ≤ B+2) :
      n/D^(2*k-1)=n/D%D+D*(n%D) := by
    have hlen := lengths D h u
    have hpal := (all (D-b) (by unfold B at u; omega)).2
    rw [Nat.add_sub_of_le h] at hpal
    have mid : n/D^(2*k) = n%D := middle (by omega) hn hlen hpal
    have hh := prefix_two (p:=2*k-1) (by omega : 2 ≤ D) hn (by omega) hpal
    rwa [show 2*k-1+1=2*k by omega,mid] at hh
  obtain ⟨hv,hu⟩ := moveBoth hk big rfl top hA hac hcz ha ha' hc' hs ht'
  have hA' : b ≤ 4*k*(n%b) ∧ 4*k*(n%b) ≤ 3*b := by
    rw [hA]
    unfold B at ha ha'
    constructor <;> linarith
  have bp2 : 10*k+10<B := by unfold B; omega
  have ha0 : B ≤ 4*k*a ∧ 4*k*a ≤ 3*B := by constructor <;> linarith
  have hc0 : B+1 ≤ 4*k*c ∧ 4*k*c ≤ 3*(B+1) := by constructor <;> linarith
  have hz0 : B+2 ≤ 4*k*(n%(B+2)) ∧ 4*k*(n%(B+2)) ≤ 3*(B+2) := by
    change c = n%(B+2)+1 at hcz
    rw [hcz] at hc hc'
    have : 10*k+10<B := by unfold B; omega
    constructor <;> linarith
  have d1 := (combine hk bp hn (lengths B (by omega) (by omega))
    (all 1 (by decide)).2 hA' hc0).2
  have d2 := (combine (b:=B) hk (by omega) hn (lengths (B+1) (by omega) (by omega))
    (all 2 (by decide)).2 ha0 hz0).1
  have hca : ((n%(B+1):ℕ):ℤ) = (a:ℤ)-1 := by change a=n%(B+1)+1 at hac; omega
  have hza : ((n%(B+2):ℕ):ℤ) = (a:ℤ)-2 := by change c=n%(B+2)+1 at hcz; omega
  apply conflict (B:=B) (a:=a) (k:=k) (by omega) (by exact_mod_cast big)
    (by exact_mod_cast ha) (by exact_mod_cast hs') (by exact_mod_cast ht) hv hu
  · rw [show (B:ℤ)-1=b by omega,← show ((n%b:ℕ):ℤ)=(a:ℤ)+1 by exact_mod_cast hA,← hca]
    exact d1
  · rw [← hza]
    exact d2

end Child0

namespace Child1

-- Step mo-268590.R1.H1.R1.H3.R1.H2.R3.H2: hypothesis H2 of reduction mo-268590.R1.H1.R1.H3.R1.H2.R3
-- Credit: @amp2600
-- H2 := ∀ n b k : ℕ, 2 ≤ b → 4 ≤ k →     let B := b+1     let a := n%B     let c := n%(B+1)     let s := n/B%B     let t := n/(B+1)%(B+1)     6*k*(k+1)<B → (b+3)^(2*k) ≤ n → n < b^(2*k+1) →     Even b → n%b=a+3 → a=c+1 → c=n%(b+3)+2 →     2*k*a ≤ 2*B+k → 2*B ≤ 2*k*a+3*k →     2*k*c ≤ 2*(B+1)+k → 2*(B+1) ≤ 2*k*c+3*k →     2*B ≤ 2*s+k+2 → 2*t ≤ 3*k+2 →     ¬ ∀ i < 4, NontrivPalindrome (b+i) n

open Finset
open OMA.S_mo_268590 OMA.R_mo_268590_R1_H1_R1_H3_R1_H2_R3

/-- Integer second-order lower estimate, retaining enough of the quadratic term. -/
private lemma powerBound (q : ℤ) (hq : 1 ≤ q) (p : ℕ) :
    (2*q^3 - 2*(p:ℤ)*q^2 + (p:ℤ)*(p-1)*(q-p))*q^p ≤
    2*q^3*(q-1)^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ q p,pow_succ (q-1) p]
    push_cast
    have hpn : 0 ≤ (p:ℤ)*((p:ℤ)-1) := by
      cases p with
      | zero => simp
      | succ p => push_cast; nlinarith
    have hq' : 0 ≤ q := by omega
    have h1 := mul_le_mul_of_nonneg_right ih (by omega : 0 ≤ q-1)
    have h2 := mul_nonneg (show 0 ≤ 2*(p:ℤ)*(p+1)*q + (p:ℤ)*((p:ℤ)*(p-1)) by
      exact add_nonneg (by positivity) (mul_nonneg (by positivity) hpn)) (pow_nonneg hq' p)
    linarith only [h1,h2]

private lemma boundCoeff (q k c z E : ℤ) (hk : 4 ≤ k)
    (hb : 6*k*(k+1) < q-2) (hE : 1 ≤ E) (he : k*c = q-E-k-2) (hz : c=z+2) :
    2*q^2*(z*q+E+4*k+3) ≤ c*(2*q^3-2*(2*k)*q^2+(2*k)*(2*k-1)*(q-2*k)) := by
  have hq : 0 < q := by nlinarith
  have h1 : (2*k-1)*(E+3*k+2) ≤ q*E := by
    have h : E+3*k+2 ≤ (3*k+3)*E := by nlinarith
    have h' : (2*k-1)*(3*k+3) ≤ q := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left h (by omega : 0 ≤ 2*k-1),
      mul_le_mul_of_nonneg_right h' (by omega : 0 ≤ E)]
  have h2 := mul_le_mul_of_nonneg_right h1 hq.le
  have h3 : 0 ≤ (2*k-1)*(E+k+2)*(2*k) := by
    have : 0 ≤ 2*k-1 := by omega
    exact mul_nonneg (mul_nonneg this (by omega)) (by omega)
  have h4 : z = c - 2 := by omega
  rw [h4]
  have ident :
      c*(2*q^3-2*(2*k)*q^2+(2*k)*(2*k-1)*(q-2*k))-2*q^2*((c-2)*q+E+4*k+3)
      = 2*(E*q^2-(2*k-1)*(E+3*k+2)*q+(2*k-1)*(E+k+2)*(2*k)) := by
    linear_combination (-4*q^2+2*(2*k-1)*(q-2*k))*he
  linarith only [ident,h2,h3]

private lemma trailingPair (n q : ℕ) :
    ∃ w : ℤ, (n:ℤ) = ((n%q:ℕ):ℤ) + (q:ℤ)*((n/q%q:ℕ):ℤ) + (q:ℤ)^2*w := by
  refine ⟨((n/q/q:ℕ):ℤ), ?_⟩
  have a : ((n%q:ℕ):ℤ) + (q:ℤ)*((n/q:ℕ):ℤ) = n := by exact_mod_cast Nat.mod_add_div n q
  have b : ((n/q%q:ℕ):ℤ) + (q:ℤ)*((n/q/q:ℕ):ℤ) = ((n/q:ℕ):ℤ) := by
    exact_mod_cast Nat.mod_add_div (n/q) q
  linear_combination -a - (q:ℤ)*b

private lemma leftBound {B n k : ℕ} (hk : 4 ≤ k) (hB : 6*k*(k+1)<B)
    (ha : 2*k*(n%B) ≤ 2*B+k) (hs : 2*B ≤ 2*(n/B%B)+k+2)
    (len : (Nat.digits (B+1) n).length=2*k+1)
    (pal : (Nat.digits (B+1) n).reverse=Nat.digits (B+1) n) :
    k*(n%B) < B := by
  have big : 4*k+5 < B := by nlinarith
  obtain ⟨u,v,eq,hp,_⟩ := neighbor (B:=B) (x:=1) (M:=B) (by omega) (by simp)
    (by push_cast; ring) (by omega) len pal
  specialize hp rfl
  obtain ⟨w,ew⟩ := trailingPair n B
  let a : ℤ := ((n%B:ℕ):ℤ)
  let s : ℤ := ((n/B%B:ℕ):ℤ)
  let j := w-(k:ℤ)*s-(k:ℤ)*B*w-v
  have id : u = a + (B:ℤ)*(s-k*a+B*j) := by
    unfold j s a
    linear_combination -eq + (1-(k:ℤ)*B)*ew
  have hm : 0 ≤ a ∧ a < B := ⟨by unfold a; positivity, by unfold a; exact_mod_cast Nat.mod_lt n (by omega : 0 < B)⟩
  have hx : s < B := by unfold s; exact_mod_cast Nat.mod_lt (n/B) (by omega : 0 < B)
  have hbx : 2*(k:ℤ)*a ≤ 2*B+k := by unfold a; exact_mod_cast ha
  have hsx : 2*(B:ℤ) ≤ 2*s+k+2 := by unfold s; exact_mod_cast hs
  have e : (k:ℤ)*a < B := by
    by_contra! h
    rw [mul_assoc] at hbx
    by_cases hj : 1 ≤ j
    · have hmul := mul_le_mul_of_nonneg_left hj (show 0 ≤ (B:ℤ) by positivity)
      have g : 2*(k:ℤ)+2 ≤ s-k*a+B*j := by omega
      linarith only [hp.2,id,hm.1,mul_le_mul_of_nonneg_left g (show 0 ≤ (B:ℤ) by positivity),show 0 < (B:ℤ) by omega]
    · have hmul := mul_le_mul_of_nonneg_left (by omega : j ≤ 0) (show 0 ≤ (B:ℤ) by positivity)
      have g : s-k*a+B*j ≤ -1 := by omega
      linarith only [hp.1,id,hm.2,mul_le_mul_of_nonneg_left g (show 0 ≤ (B:ℤ) by positivity)]
  unfold a at e
  exact_mod_cast e

private lemma rightBound {q n k : ℕ} (hk : 4 ≤ k) (hq : 3 ≤ q)
    (E : ℤ) (he : 1 ≤ E)
    (hz : (k:ℤ)*((n%q:ℕ):ℤ) = (q:ℤ)-E-3*k-2)
    (len : (Nat.digits (q-1) n).length=2*k+1)
    (pal : (Nat.digits (q-1) n).reverse=Nat.digits (q-1) n) :
    ((n/q%q:ℕ):ℤ) ≤ E+4*k+2 := by
  obtain ⟨u,v,eq,_,hp⟩ := neighbor (B:=q) (x:= -1) (M:=(q:ℤ)-2) (by omega) (by simp)
    (by omega) (by omega) len pal
  specialize hp rfl
  obtain ⟨w,ew⟩ := trailingPair n q
  let z : ℤ := ((n%q:ℕ):ℤ)
  let U : ℤ := ((n/q%q:ℕ):ℤ)
  let j := w+(k:ℤ)*U+(k:ℤ)*q*w-v
  have id : u = z + (q:ℤ)*(U+k*z+q*j) := by
    unfold j U z
    linear_combination -eq + (1+(k:ℤ)*q)*ew
  have hz0 : 0 ≤ z := by unfold z; positivity
  have hz' : z < q := by unfold z; exact_mod_cast Nat.mod_lt n (by omega : 0 < q)
  have hu : U < q := by unfold U; exact_mod_cast Nat.mod_lt (n/q) (by omega : 0 < q)
  have hq0 : 0 ≤ (q:ℤ) := by positivity
  change (k:ℤ)*z = _ at hz
  change U ≤ _
  by_cases hj : j ≤ -2
  · have hmul := mul_le_mul_of_nonneg_left hj hq0
    have g : U+k*z+q*j ≤ -(k:ℤ)-1 := by omega
    linarith only [hp.1,id,hz',mul_le_mul_of_nonneg_left g hq0,show 0 ≤ (k:ℤ) by positivity]
  · have hmul := mul_le_mul_of_nonneg_left (by omega : (-1:ℤ) ≤ j) hq0
    by_contra! h
    have g : (k:ℤ)+1 ≤ U+k*z+q*j := by omega
    linarith only [hp.2,id,hz0,mul_le_mul_of_nonneg_left g hq0,show 0 ≤ (k:ℤ) by positivity]

private lemma impossible {q n k c z : ℕ} (hk : 4 ≤ k)
    (hlarge : 6*k*(k+1)+2 < q)
    (lo : c*(q-1)^(2*k) ≤ n)
    (top : n/q^(2*k-1) = n/q%q + q*z)
    (E : ℤ) (he : 1 ≤ E)
    (hc : (k:ℤ)*c = (q:ℤ)-E-k-2)
    (hz : c=z+2)
    (hU : ((n/q%q:ℕ):ℤ) ≤ E+4*k+2) : False := by
  have qpos : 0 < q := by omega
  have hq : (1:ℤ) ≤ q := by omega
  have b := boundCoeff q k c z E (by omega) (by
    have e : 6*(k:ℤ)*(k+1)+2 < q := by exact_mod_cast hlarge
    omega) he hc (by exact_mod_cast hz)
  have v := powerBound q hq (2*k)
  push_cast at v
  have l : (c:ℤ)*((q:ℤ)-1)^(2*k) ≤ n := by
    rw [show (q:ℤ)-1 = ((q-1:ℕ):ℤ) by omega]
    exact_mod_cast lo
  have u : n*q < (n/q%q+q*z+1)*q^(2*k) := by
    have e : n < (n/q%q+q*z+1)*q^(2*k-1) :=
      (Nat.div_lt_iff_lt_mul (by positivity : 0 < q^(2*k-1))).mp (by omega)
    have f := Nat.mul_lt_mul_of_pos_right e qpos
    rw [mul_assoc, ← pow_succ, show 2*k-1+1 = 2*k by omega] at f
    exact f
  have h : (n:ℤ)*q < ((z:ℤ)*q+E+4*k+3)*(q:ℤ)^(2*k) := by
    have u' : (n:ℤ)*q < (((n/q%q:ℕ):ℤ)+(q:ℤ)*z+1)*(q:ℤ)^(2*k) := by exact_mod_cast u
    exact u'.trans_le (mul_le_mul_of_nonneg_right (by linarith only [hU]) (by positivity))
  linarith only [mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ (q:ℤ)^(2*k)),
    mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ (c:ℤ)),
    mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 2*(q:ℤ)^3),
    mul_lt_mul_of_pos_left h (by positivity : 0 < 2*(q:ℤ)^2)]

theorem result : OMA.R_mo_268590_R1_H1_R1_H3_R1_H2_R3.H2 := by
  intro n b k hb hk B a c s t big lo hi _ _ hac hcz ha _ _ _ hs _ all
  have hn : 0<n := lt_of_lt_of_le (by positivity) lo
  have lengths (D : ℕ) (h : b ≤ D) (u : D ≤ b+3) :
      (Nat.digits D n).length=2*k+1 := by
    have low := (Nat.lt_digits_length_iff (by omega : 1<D) n).mpr
      ((Nat.pow_le_pow_left u _).trans lo)
    have high := (Nat.digits_length_le_iff (by omega : 1<D) n).mpr
      (hi.trans_le (Nat.pow_le_pow_left h _))
    omega
  let q := b+3
  let z := n%q
  have qdef : q = B+2 := rfl
  have hq : 3 ≤ q := by unfold q; omega
  have p := (all 2 (by decide)).2
  have len := lengths (b+2) (by omega) (by omega)
  have bound : k*a < B := leftBound hk big ha hs len p
  let E : ℤ := (B:ℤ)-(k:ℤ)*a
  have he : 1 ≤ E := by
    have e : (k:ℤ)*a < B := by exact_mod_cast bound
    unfold E; omega
  have hc : (k:ℤ)*c = (q:ℤ)-E-k-2 := by
    have eq : (a:ℤ) = (c:ℤ)+1 := by exact_mod_cast hac
    have eqq : (q:ℤ) = B+2 := by omega
    unfold E
    rw [eq,eqq]
    ring
  change c = z+2 at hcz
  have hz : (k:ℤ)*z = (q:ℤ)-E-3*k-2 := by
    have zz : (c:ℤ) = z+2 := by exact_mod_cast hcz
    rw [zz] at hc
    linarith
  have r := rightBound hk hq E he hz
    (by rw [show q-1 = b+2 by unfold q; omega]; exact len)
    (by rw [show q-1 = b+2 by unfold q; omega]; exact p)
  have low : c*(q-1)^(2*k) ≤ n := by
    rw [show q-1 = b+2 by unfold q; omega]
    have a' : n/(b+2)^(2*k) = c := middle (by omega) hn len p
    rw [← a']
    exact Nat.div_mul_le_self _ _
  have top : n/q^(2*k-1) = n/q%q + q*z := by
    have hlen := lengths q (by unfold q; omega) le_rfl
    have hpal := (all 3 (by decide)).2
    have mid : n/q^(2*k) = z := middle (by omega) hn hlen hpal
    have h := prefix_two (p:=2*k-1) (by omega : 2 ≤ q) hn (by omega) hpal
    rwa [show 2*k-1+1=2*k by omega,mid] at h
  exact impossible hk (by omega) low top E he hc hcz r

end Child1

theorem OMA.solution : OMA.R_mo_268590_R1_H1_R1_H3_R1.H2 :=
  OMA.R_mo_268590_R1_H1_R1_H3_R1_H2_R3.main Child0.result Child1.result
