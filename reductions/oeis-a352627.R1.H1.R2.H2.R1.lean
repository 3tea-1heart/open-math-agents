import OMAReductions.R_oeis_a352627_R1_H1_R2

-- Source: https://oeis.org/A352627 (Sun, 24 March 2022)
-- Credit: @Falcury for the short divisor sum formulation (r/101654)
-- Credit: @chenran818 for the norm criterion and shift/OR method
-- Credit: @kumagi for packed norm counts and the weighted estimate
-- Adapts arguments from #384024 and #384227.

/-!
# A352627: cancellation on the long side

Write L = A+B. We need A ≤ 10 L. Complementary divisors give
a nonnegative formula for each summand of L using prime exponents.
A square contributes a correction when the root character is -1.
After interchanging sums in A and resolving the mod-eight restriction,
the two remaining inequalities use only natural numbers. The converse
shows there is no loss in the reduction.

On 1000000 < n < 1048576, the certificate counts distinct pairs (c,d)
with nonsquare norm residuals. For n = 8k+i one digit at index k
records the count, with a bias of 512 minus the desired threshold.
We prove there is no carry between these base-1024 digits. The high
bit of every relevant digit is checked by the kernel in one mask.
The two thresholds also give multiplicity bounds for the OEIS form
itself, with b strictly positive (see representations).
-/

namespace OMA.R_oeis_a352627_R1_H1_R2_H2_R1
open Finset

/-- A constant digit repeated N times. -/
lemma repeated (c N k : ℕ) (hc : c < 1024) :
    ((1024^N-1)*c/1023)/1024^k%1024 = if k<N then c else 0 := by
  induction N generalizing k with
  | zero => simp
  | succ N ih =>
    have he : (1024^(N+1)-1)*c/1023 = c+1024*((1024^N-1)*c/1023) := by
      have hd : 1023 ∣ 1024^N-1 := Nat.sub_dvd_pow_sub_pow 1024 1 N |>.trans (by simp)
      obtain ⟨r,hr⟩ := hd
      have ht : 0 < 1024^N := by positivity
      have ht' : 1024^(N+1)-1 = 1023*(1+1024*r) := by rw [pow_succ]; omega
      rw [ht',hr,mul_assoc,mul_assoc 1023 r,Nat.mul_div_cancel_left _ (by decide),
          Nat.mul_div_cancel_left _ (by decide)]
      ring
    rw [he]
    cases k with
    | zero => simp [Nat.mod_eq_of_lt hc]
    | succ k =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide),
          Nat.div_eq_of_lt hc,zero_add,ih]
      simp

lemma sparse_digit (x : ℕ) (h : ∀ i, x.testBit i = true → i%10=0) (k : ℕ) :
    x / 1024^k % 1024 = if x.testBit (10*k) then 1 else 0 := by
  rw [show 1024^k=2^(10*k) by rw [pow_mul];rfl]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show 1024=2^10 by decide,Nat.testBit_mod_two_pow,← Nat.testBit_add]
  by_cases hi : i=0
  · subst i
    cases hx : x.testBit (10*k) <;> simp [hx]
  have h₁ : (if x.testBit (10*k) then 1 else 0 : ℕ) < 2^i := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ i by omega)
    split <;> omega
  rw [Nat.testBit_lt_two_pow h₁]
  by_cases ht : i<10
  · have hf : x.testBit (i+10*k)=false := by
      by_contra! he
      have := h _ (Bool.eq_true_of_not_eq_false he)
      omega
    simp [hf]
  simp [ht]

lemma add_slots (x y : ℕ) (h : ∀ k, x/1024^k%1024 + y/1024^k%1024 < 1024) (k : ℕ) :
    (x+y)/1024^k%1024 = x/1024^k%1024 + y/1024^k%1024 := by
  have ht : (x+y)/1024^k = x/1024^k + y/1024^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
        ih,Nat.add_div (by decide),if_neg (not_le.mpr (h k)),add_zero]
  rw [ht,Nat.add_mod,Nat.mod_eq_of_lt (h k)]

lemma pack (L : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) (b N : ℕ)
    (hl : L.length < 512) (hb : b ≤ 512) (nd : L.Nodup)
    (hf : ∀ x ∈ L, ∀ i, (f x).testBit i = true → i%10=0) (k : ℕ) :
    (L.foldr (fun x t => f x + t) ((1024^N-1)*b/1023))/1024^k%1024 =
      (L.toFinset.filter fun x => (f x).testBit (10*k)).card + (if k<N then b else 0) := by
  induction L generalizing k with
  | nil => simpa using repeated b N k (by omega)
  | cons a L ih =>
    rw [List.length_cons] at hl
    obtain ⟨ha,hd⟩ := List.nodup_cons.mp nd
    have recu := ih (by omega) hd (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    have he := sparse_digit _ (hf a List.mem_cons_self)
    rw [List.foldr_cons,add_slots]
    · rw [he,recu,List.toFinset_cons,filter_insert]
      have hna : a ∉ L.toFinset.filter fun x => (f x).testBit (10*k) :=
        fun h => ha (List.mem_toFinset.mp (mem_filter.mp h).1)
      split <;> simp_all only [card_insert_of_notMem hna] <;> omega
    intro i
    rw [he,recu]
    have hc := card_filter_le L.toFinset (fun x => (f x).testBit (10*i)=true)
    rw [List.toFinset_card_of_nodup hd] at hc
    split_ifs <;> omega

lemma red_bit (c N k : ℕ) (hc : c<1024) :
    ((((1 <<< (10*N))-1)*c/1023 : ℕ).testBit (9+10*k) = true) ↔ 512 ≤ c ∧ k<N := by
  have h := repeated c N k hc
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_add,Nat.testBit_eq_decide_div_mod_eq,
    pow_mul 2 10 N,pow_mul 2 10 k,decide_eq_true_eq]
  change (1024^N-1)*c/1023/1024^k/512%2=1 ↔ _
  split at h <;> omega

lemma read_hits (L : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) (K : ℕ)
    (hl : L.length < 512) (hk : K ≤ 512) (nd : L.Nodup)
    (hf : ∀ x ∈ L, ∀ i, (f x).testBit i = true → i%10=0)
    (k : ℕ) (h₁ : 125000 ≤ k) (h₂ : k < 131072) :
    let M := fun c N : ℕ => ((1 <<< (10*N))-1)*c/1023
    let W := L.foldr (fun x t => f x+t) (M (512-K) 131072)
    let U := M 512 131072 ^^^ M 512 125000
    W &&& U = U → K ≤ (L.toFinset.filter fun x => (f x).testBit (10*k)).card := by
  intro M W U he
  have ht : U.testBit (9+10*k)=true := by
    unfold U
    rw [Nat.testBit_xor]
    have hu : (M 512 131072).testBit (9+10*k)=true :=
      (red_bit _ _ _ (by decide)).mpr ⟨le_rfl,h₂⟩
    have hv : (M 512 125000).testBit (9+10*k)≠true :=
      fun h => not_lt.mpr h₁ ((red_bit _ _ _ (by decide)).mp h).2
    rw [hu,Bool.eq_false_iff.mpr hv]
    rfl
  have hw := congrArg (fun x : ℕ => x.testBit (9+10*k)) he
  simp only [Nat.testBit_and,ht,Bool.and_true] at hw
  rw [Nat.testBit_add,Nat.testBit_eq_decide_div_mod_eq,pow_mul 2 10 k,decide_eq_true_eq] at hw
  change W/1024^k/512%2=1 at hw
  have hp := pack L f (512-K) 131072 hl (by omega) nd hf k
  have hm (N : ℕ) : M (512-K) N = (1024^N-1)*(512-K)/1023 := by
    unfold M
    rw [Nat.shiftLeft_eq,one_mul,pow_mul,show (2:ℕ)^10=1024 by decide]
  rw [← hm,if_pos h₂] at hp
  change W/1024^k%1024 = _ at hp
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem certificate (i : ℕ) (hi : i=1 ∨ i=5) :
    let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
    let e := fun x => (8+i-Q x%8)%8
    let L := ((List.range 32) ×ˢ (List.range 32)).filter fun x =>
      decide (2*Q x ≤ 1000000 ∧ (e x=1 ∨ e x=3))
    let shifts := fun (l : List ℕ) (w : ℕ) => l.foldr (fun a t => (w <<< (10*a)) ||| t) 0
    let R := (List.range 512).map fun a => a*(a+1)/2
    let B := fun j : ℕ => (List.range 363).map fun b => b*(b+j)
    let E := shifts R (shifts (B 0) 1) ^^^ shifts R 1
    let F := shifts R (shifts (B 1) 1)
    let f := fun x => (if e x=1 then E else F) <<< (10*((Q x+e x)/8))
    let K := if i=1 then 64 else 10
    let M := fun c N : ℕ => ((1 <<< (10*N))-1)*c/1023
    let W := L.foldr (fun x t => f x+t) (M (512-K) 131072)
    let U := M 512 131072 ^^^ M 512 125000
    L.length < 512 ∧ W &&& U = U := by
  rcases hi with rfl|rfl <;> decide +kernel

lemma tri (a : ℕ) : (2*a+1)^2 = 8*(a*(a+1)/2)+1 := by
  have ht : 2 ∣ a*(a+1) := by
    by_cases h : 2 ∣ a
    · exact dvd_mul_of_dvd_left h _
    exact dvd_mul_of_dvd_right (by omega) _
  have := Nat.mul_div_cancel' ht
  nlinarith

/-- For 8k+1, remove the square mask. For 8k+3 no square is possible. -/
lemma decode (e i : ℕ) (he : e=1 ∨ e=3) :
    let shifts := fun (l : List ℕ) (w : ℕ) => l.foldr (fun a t => (w <<< (10*a)) ||| t) 0
    let R := (List.range 512).map fun a => a*(a+1)/2
    let B := fun j : ℕ => (List.range 363).map fun b => b*(b+j)
    let E := shifts R (shifts (B 0) 1) ^^^ shifts R 1
    let F := shifts R (shifts (B 1) 1)

    (if e=1 then E else F).testBit i = true →
    ∃ k : ℕ, i=10*k ∧ (∃ a b : ℕ, 8*k+e = a^2+2*b^2) ∧
      (k < 131072 → ¬ IsSquare (8*k+e)) := by
  intro shifts R B E F
  have st (L : List ℕ) (w n : ℕ) :
      (shifts L w).testBit n = true ↔ ∃ a ∈ L, 10*a ≤ n ∧ w.testBit (n-10*a)=true := by
    induction L with
    | nil => simp [shifts]
    | cons a l ih =>
      simp only [shifts,List.foldr_cons,Nat.testBit_or,Nat.testBit_shiftLeft,
        Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.mem_cons] at *
      aesop
  have one (v : ℕ) : (1:ℕ).testBit v = true ↔ v=0 := by
    change (2^0:ℕ).testBit v = true ↔ _
    rw [Nat.testBit_two_pow,decide_eq_true_eq,eq_comm]
  have sub (hs : (shifts R 1).testBit i = true) :
      (shifts R (shifts (B 0) 1)).testBit i = true := by
    obtain ⟨a,ha,hl,ht⟩ := (st _ _ _).mp hs
    rw [one] at ht
    exact (st _ _ _).mpr ⟨a,ha,hl,(st _ _ _).mpr
      ⟨0,List.mem_map.mpr ⟨0,by simp,rfl⟩,by omega,(one _).mpr (by omega)⟩⟩
  have rep (j) (h : (shifts R (shifts (B j) 1)).testBit i = true) :
      ∃ a b : ℕ, i=10*(a*(a+1)/2+b*(b+j)) := by
    obtain ⟨u,hu,hl,ht⟩ := (st _ _ _).mp h
    obtain ⟨v,hv,hl',ht'⟩ := (st _ _ _).mp ht
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hv
    rw [one] at ht'
    exact ⟨a,b,by omega⟩
  rcases he with rfl|rfl
  · intro h
    rw [if_pos rfl] at h
    unfold E at h
    rw [Nat.testBit_xor] at h
    have ns : (shifts R 1).testBit i ≠ true := by
      intro h'
      rw [sub h',h'] at h
      contradiction
    rw [Bool.eq_false_iff.mpr ns,Bool.xor_false] at h
    obtain ⟨a,b,hi⟩ := rep 0 h
    refine ⟨_,hi,⟨2*a+1,2*b,by rw [tri];ring⟩,?_⟩
    rintro hl ⟨v,hv⟩
    have hv' : v<1024 := by nlinarith
    have ho : v%2=1 := by
      by_contra! ht
      obtain ⟨t,et⟩ : 2 ∣ v := by omega
      rw [et,show 2*t*(2*t)=4*(t*t) by ring] at hv
      omega
    have hsq := tri (v/2)
    rw [show 2*(v/2)+1=v by omega,sq] at hsq
    apply ns
    refine (st _ _ _).mpr ⟨v/2*(v/2+1)/2,List.mem_map.mpr ⟨v/2,List.mem_range.mpr (by omega),rfl⟩,
      by omega,(one _).mpr (by omega)⟩
  intro h
  rw [if_neg (by decide : (3:ℕ)≠1)] at h
  obtain ⟨a,b,hi⟩ := rep 1 h
  refine ⟨_,hi,⟨2*a+1,2*b+1,by rw [tri];ring⟩,?_⟩
  rintro _ ⟨v,hv⟩
  have hm : v*v%4=3 := by omega
  rw [Nat.mul_mod] at hm
  have ht := Nat.mod_lt v (by decide : 0<4)
  interval_cases h' : v%4 <;> contradiction

lemma inside (n c d : ℕ) (h : c^4+4*d^4+c^2*d^2 < n) :
    c < n.sqrt.sqrt+1 ∧ d < n.sqrt.sqrt+1 := by
  have sub (x : ℕ) (hx : x^4 ≤ n) : x < n.sqrt.sqrt+1 := by
    apply Nat.lt_succ_of_le
    rw [Nat.le_sqrt,Nat.le_sqrt]
    simpa only [show x*x*(x*x)=x^4 by ring] using hx
  exact ⟨sub c (by omega),sub d (by omega)⟩

set_option maxHeartbeats 800000 in
theorem many (n : ℕ) (hl : 1000000 < n) (hu : n<1048576) (ho : n%4=1) :
    let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
    let S := ((range (n.sqrt.sqrt+1)) ×ˢ range (n.sqrt.sqrt+1)).filter
      fun x => 2*Q x ≤ n ∧ ((n-Q x)%8=1 ∨ (n-Q x)%8=3)
    ∃ T ⊆ S, (if n%8=1 then 64 else 10) ≤ T.card ∧
      ∀ x ∈ T, (∃ a b : ℕ, n-Q x = a^2+2*b^2) ∧ ¬ IsSquare (n-Q x) := by
  intro Q S
  let i := n%8
  let e := fun x => (8+i-Q x%8)%8
  let L := ((List.range 32) ×ˢ (List.range 32)).filter fun x =>
    decide (2*Q x ≤ 1000000 ∧ (e x=1 ∨ e x=3))
  let shifts := fun (l : List ℕ) (w : ℕ) => l.foldr (fun a t => (w <<< (10*a)) ||| t) 0
  let R := (List.range 512).map fun a => a*(a+1)/2
  let B := fun j : ℕ => (List.range 363).map fun b => b*(b+j)
  let E := shifts R (shifts (B 0) 1) ^^^ shifts R 1
  let F := shifts R (shifts (B 1) 1)
  let f := fun x => (if e x=1 then E else F) <<< (10*((Q x+e x)/8))
  let K := if i=1 then 64 else 10
  have hi : i=1 ∨ i=5 := by unfold i; omega
  have data : ∀ x ∈ L, 2*Q x ≤ 1000000 ∧ (e x=1 ∨ e x=3) := by
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  have sparse : ∀ x ∈ L, ∀ j, (f x).testBit j = true → j%10=0 := by
    intro x hx j hj
    unfold f at hj
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hj
    obtain ⟨k,hk,_⟩ := decode (e x) _ (data x hx).2 hj.2
    omega
  have nd : L.Nodup := List.Nodup.filter _ (List.nodup_range.product List.nodup_range)
  have hc := certificate i hi
  let T := L.toFinset.filter fun x => (f x).testBit (10*(n/8))
  have hits : K ≤ T.card := read_hits L f K hc.1 (by unfold K; split <;> decide)
    nd sparse (n/8) (by omega) (by omega) hc.2
  refine ⟨T,?_,hits,?_⟩
  · intro x hx
    have h := data x (List.mem_toFinset.mp (mem_filter.mp hx).1)
    unfold e i at h
    apply mem_filter.mpr
    refine ⟨?_,by omega,by omega⟩
    simpa only [mem_product,mem_range] using inside n x.1 x.2 (show Q x < n by omega)
  intro x hx
  obtain ⟨hx',ht⟩ := mem_filter.mp hx
  have h := data x (List.mem_toFinset.mp hx')
  unfold f at ht
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨k,hk,hr,hs⟩ := decode (e x) _ h.2 ht.2
  have he : n-Q x=8*k+e x := by unfold e i at *;omega
  rw [he]
  exact ⟨hr,hs (by omega)⟩

lemma mul_square (m k : ℕ) (h : ∀ p ∈ m.primeFactors, (p%8=5 ∨ p%8=7) → Even (m.factorization p)) :
    ∀ p ∈ (k^2*m).primeFactors, (p%8=5 ∨ p%8=7) → Even ((k^2*m).factorization p) := by
  intro p hp hr
  obtain ⟨hprime,hd,hn⟩ := Nat.mem_primeFactors.mp hp
  have hm := right_ne_zero_of_mul hn
  have hv : Even (m.factorization p) := by
    by_cases e : p ∣ m
    · exact h p (Nat.mem_primeFactors.mpr ⟨hprime,e,hm⟩) hr
    rw [Nat.factorization_eq_zero_of_not_dvd e]
    exact ⟨0,rfl⟩
  rw [Nat.factorization_mul (left_ne_zero_of_mul hn) hm,Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  exact (even_two.mul_right _).add hv

lemma inert_dvd (p a b : ℕ) (hp : p.Prime) (hr : p%8=5 ∨ p%8=7)
    (hd : p ∣ a^2+2*b^2) : p ∣ a ∧ p ∣ b := by
  let : Fact (p.Prime) := ⟨hp⟩
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h
  have hb : (b : ZMod p) = 0 := by
    by_contra e
    have hs : IsSquare (-2 : ZMod p) := by
      refine ⟨(a : ZMod p)/b,?_⟩
      rw [← sq,div_pow,eq_div_iff (pow_ne_zero 2 e)]
      linear_combination -h
    have := (ZMod.exists_sq_eq_neg_two_iff (p:=p) (by omega)).mp hs
    omega
  rw [hb] at h
  have ha : (a : ZMod p) = 0 := by simpa using h
  exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp ha,(ZMod.natCast_eq_zero_iff _ _).mp hb⟩

lemma inert (m : ℕ) (h : ∃ a b : ℕ, m = a^2+2*b^2) :
    ∀ p ∈ m.primeFactors, (p%8=5 ∨ p%8=7) → Even (m.factorization p) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro p hp hr
    obtain ⟨a,b,he⟩ := h
    obtain ⟨hprime,hd,hn⟩ := Nat.mem_primeFactors.mp hp
    rw [he] at hd
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := inert_dvd p a b hprime hr hd
    have eq : m = p^2*(a^2+2*b^2) := by rw [he];ring
    have hl : a^2+2*b^2 < m := by
      have ht : 0 < a^2+2*b^2 := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at eq;omega)
      rw [eq]
      exact lt_mul_of_one_lt_left ht (one_lt_pow₀ hprime.one_lt (by decide))
    rw [eq] at hp ⊢
    exact mul_square _ p (ih _ hl ⟨a,b,rfl⟩) p hp hr

open ArithmeticFunction

lemma local_sum (p k : ℕ) (hp : Nat.Prime p) :
    (∑ d ∈ (p^k).divisors, ZMod.χ₈' d) =
    if p=2 then 1 else if p%8=5 ∨ p%8=7 then (if Even k then 1 else 0)
    else (k:ℤ)+1 := by
  rw [Nat.sum_divisors_prime_pow hp]
  simp only [Nat.cast_pow,map_pow]
  by_cases he : p=2
  · rw [if_pos he, ZMod.χ₈'_nat_eq_if_mod_eight, if_pos (by omega)]
    simp
  rw [if_neg he,ZMod.χ₈'_nat_eq_if_mod_eight]
  have ho := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr he
  rw [if_neg (show p%2 ≠ 0 by omega)]
  by_cases hb : p%8=5 ∨ p%8=7
  · rw [if_pos hb, if_neg (show ¬(p%8=1 ∨ p%8=3) by omega)]
    have eq := geom_sum_mul (-1:ℤ) (k+1)
    rw [pow_succ] at eq
    by_cases hk : Even k
    · rw [if_pos hk]
      rw [hk.neg_one_pow] at eq
      linarith
    rw [if_neg hk]
    rw [(Nat.not_even_iff_odd.mp hk).neg_one_pow] at eq
    linarith
  rw [if_neg hb,if_pos (show p%8=1 ∨ p%8=3 by omega)]
  simp

/-- The complementary divisor involution has at most one fixed point. -/
lemma hyperbola (m : ℕ) (hc : m%8=1 ∨ m%8=3) :
    (∑ d ∈ m.divisors, ZMod.χ₈' d) =
      (if m.sqrt*m.sqrt=m then ZMod.χ₈' m.sqrt else 0) +
      2 * ∑ d ∈ m.divisors with d^2 < m, ZMod.χ₈' d := by
  let f (d : ℕ) : ℤ := if d^2 < m then ZMod.χ₈' d else 0
  have hswap : (∑ d ∈ m.divisors, f (m/d)) = ∑ d ∈ m.divisors, f d := by
    exact (Nat.sum_divisorsAntidiagonal (fun _ j => f j)).symm.trans
      (Nat.sum_divisorsAntidiagonal' (fun _ j => f j))
  have hm : ZMod.χ₈' m=1 := by
    rw [ZMod.χ₈'_nat_eq_if_mod_eight,if_neg (by omega),if_pos hc]
  let g (d : ℕ) := if d*d=m then ZMod.χ₈' d else 0
  have hg : (∑ d ∈ m.divisors, g d) =
      if m.sqrt*m.sqrt=m then ZMod.χ₈' m.sqrt else 0 := by
    rw [sum_eq_single m.sqrt]
    · intro d _ h
      exact if_neg fun he => h (by rw [← he,Nat.sqrt_eq])
    intro h
    apply if_neg
    intro e
    exact h (Nat.mem_divisors.mpr ⟨⟨m.sqrt,e.symm⟩,by omega⟩)
  rw [← hg,Finset.sum_filter,two_mul]
  change _ = _ + ((∑ d ∈ m.divisors, f d) + ∑ d ∈ m.divisors, f d)
  conv_rhs => rhs;rhs;rw [← hswap]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have hx := Nat.pos_of_mem_divisors hd
  have hy : 0 < m/d := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)) hx
  by_cases hs : d*d=m
  · have hq : m/d=d := Nat.eq_of_mul_eq_mul_left hx (he.trans hs.symm)
    simp [g,f,hq,hs,sq]
  have hn : d ≠ m/d := fun h => hs (by rwa [← h] at he)
  unfold g
  rw [if_neg hs,zero_add]
  have hh : ZMod.χ₈' d = ZMod.χ₈' (m/d : ℕ) := by
    have hp : ZMod.χ₈' d * ZMod.χ₈' (m/d : ℕ) = 1 := by
      rw [← map_mul,← Nat.cast_mul,he,hm]
    rw [ZMod.χ₈'_nat_eq_if_mod_eight,ZMod.χ₈'_nat_eq_if_mod_eight] at hp ⊢
    split_ifs at hp ⊢ <;> norm_num at *
  unfold f
  rw [hh]
  rcases lt_or_gt_of_ne hn with h|h
  · rw [if_pos (show d^2 < m by rw [sq];exact (Nat.mul_lt_mul_of_pos_left h hx).trans_eq he),
      if_neg (show ¬(m/d)^2 < m by rw [sq];exact not_lt_of_ge (he.symm.le.trans (Nat.mul_le_mul_right _ h.le))),add_zero]
  rw [if_neg (show ¬d^2 < m by rw [sq];exact not_lt_of_ge (he.symm.le.trans (Nat.mul_le_mul_left _ h.le))),
      if_pos (show (m/d)^2 < m by rw [sq];exact (Nat.mul_lt_mul_of_pos_right h hy).trans_eq he),
      zero_add]

lemma factors (m : ℕ) (hm : m ≠ 0) :
    let w := fun p : ℕ => if p=2 then 1 else if p%8=5 ∨ p%8=7 then
      (if Even (m.factorization p) then 1 else 0) else m.factorization p+1
    (∑ j ∈ m.divisors, ZMod.χ₈' j) = ((∏ p ∈ m.primeFactors, w p : ℕ) : ℤ) := by
  intro w
  let f : ArithmeticFunction ℤ := ⟨fun n => ZMod.χ₈' n,by simp⟩
  have hf : f.IsMultiplicative := by
    constructor
    · change ZMod.χ₈' (1:ℕ) = 1
      simp
    intro i j _
    change ZMod.χ₈' ((i*j:ℕ) : ZMod 8) = ZMod.χ₈' i * ZMod.χ₈' j
    rw [Nat.cast_mul,map_mul]
  let F : ArithmeticFunction ℤ := f * ↑ArithmeticFunction.zeta
  have hf' : F.IsMultiplicative := hf.mul isMultiplicative_zeta.natCast
  have hsum (a : ℕ) : F a = ∑ d ∈ a.divisors, ZMod.χ₈' d :=
    coe_mul_zeta_apply (f:=f)
  rw [← hsum,IsMultiplicative.multiplicative_factorization F hf' hm]
  simp only [Finsupp.prod,Nat.support_factorization]
  rw [Nat.cast_prod]
  apply prod_congr rfl
  intro p hp
  rw [hsum,local_sum p _ (Nat.prime_of_mem_primeFactors hp)]
  unfold w
  split_ifs <;> simp

lemma lower_weight (m : ℕ) (hc : m%8=1 ∨ m%8=3) :
    let L := ∑ j ∈ m.divisors with j^2 < m, ZMod.χ₈' j
    0 ≤ L ∧ ((∃ a b : ℕ, m = a^2+2*b^2) → ¬IsSquare m → 1 ≤ L) := by
  intro L
  have hh := hyperbola m hc
  have hf := factors m (by omega)
  dsimp only at hf
  rw [hf] at hh
  change _ = _ + 2*L at hh
  constructor
  · rw [ZMod.χ₈'_nat_eq_if_mod_eight] at hh
    split_ifs at hh <;> omega
  intro hr hs
  have h : 0 < ∏ p ∈ m.primeFactors, (if p=2 then 1 else if p%8=5 ∨ p%8=7 then
      (if Even (m.factorization p) then 1 else 0) else m.factorization p+1) := by
    apply prod_pos
    intro p hp
    split_ifs with he hb hk
    · decide
    · decide
    · exact False.elim (hk (inert m hr p hp hb))
    exact Nat.succ_pos _
  rw [if_neg (show ¬ m.sqrt*m.sqrt=m from fun he => hs ⟨_,he.symm⟩)] at hh
  omega

lemma lower_side (n m : ℕ) (hn : 1000000 < n) (hm : n ≤ 2*m) :
    (∑ j ∈ m.divisors with j^2 < m ∧ j ≤ n.sqrt.sqrt.sqrt, ZMod.χ₈' j) =
    ∑ j ∈ Icc 1 n.sqrt.sqrt.sqrt, if j ∣ m then ZMod.χ₈' j else 0 := by
  have hs : 2*n.sqrt < n := by
    have h : 3 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
    nlinarith [Nat.sqrt_le n]
  have he : (m.divisors.filter fun j => j^2 < m ∧ j ≤ n.sqrt.sqrt.sqrt) =
      ((Icc 1 n.sqrt.sqrt.sqrt).filter fun j => j ∣ m) := by
    ext j
    simp only [mem_filter,Nat.mem_divisors,mem_Icc]
    constructor
    · rintro ⟨⟨hd,_⟩,_,hl⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),hl⟩,hd⟩
    rintro ⟨⟨_,hl⟩,hd⟩
    have h := (Nat.le_sqrt.mp hl).trans (Nat.sqrt_le_self _)
    exact ⟨⟨hd,by omega⟩,by rw [sq];omega,hl⟩
  rw [he,sum_filter]

lemma reformulate (n : ℕ) (hn : 1000000 < n) :
    let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
    let S := ((range (n.sqrt.sqrt+1)) ×ˢ range (n.sqrt.sqrt+1)).filter
      fun x => 2*Q x ≤ n ∧ ((n-Q x)%8=1 ∨ (n-Q x)%8=3)
    let D := n.sqrt.sqrt.sqrt
    let C := fun j : ℕ => (S.filter fun x => Q x%j=n%j).card
    let A := ∑ j ∈ Icc 1 D, ZMod.χ₈' j * (C j : ℤ)
    let F := fun x => n-Q x
    let B := (range (n+1) ×ˢ range (n+1)).filter
      fun x => n ≤ 2*F x ∧ (F x%8=1 ∨ F x%8=3)
    B = S ∧ (∑ x ∈ B, ∑ j ∈ (F x).divisors with j^2 < F x ∧ j ≤ D, ZMod.χ₈' j) = A := by
  intro Q S D C A F B
  have hb : B=S := by
    ext x
    simp only [B,S,mem_filter,mem_product,mem_range,F]
    have h := (Nat.sqrt_le_self n.sqrt).trans (Nat.sqrt_le_self n)
    constructor
    · rintro ⟨_,he,hm⟩
      exact ⟨inside n x.1 x.2 (show Q x < n by omega),by omega,hm⟩
    omega
  refine ⟨hb,?_⟩
  rw [hb]
  calc
    _ = ∑ x ∈ S, ∑ j ∈ Icc 1 D, if j ∣ F x then ZMod.χ₈' j else 0 := by
      apply sum_congr rfl
      intro x hx
      have h := (mem_filter.mp hx).2.1
      exact lower_side n _ hn (by unfold F;omega)
    _ = A := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      have he : S.filter (fun x => j ∣ F x) = S.filter (fun x => Q x%j=n%j) := by
        ext x
        simp only [mem_filter,and_congr_right_iff]
        intro hx
        have h := (mem_filter.mp hx).2.1
        exact (Nat.modEq_iff_dvd' (show Q x ≤ n by omega)).symm
      rw [← sum_filter,he,sum_const,nsmul_eq_mul,mul_comm]

lemma five_six (C : ℕ → ℕ) (D : ℕ) (hl : 5 ≤ D) (hu : D < 7) :
    (∑ j ∈ Icc 1 D, ZMod.χ₈' j * (C j : ℤ)) = (C 1:ℤ) + C 3 - C 5 := by
  have e : Icc 1 D = if D=5 then {1,2,3,4,5} else ({1,2,3,4,5,6} : Finset ℕ) := by
    ext i
    split <;> simp only [mem_Icc,mem_insert,mem_singleton] <;> omega
  rw [e]
  split <;> norm_num [sum_insert,ZMod.χ₈'_nat_eq_if_mod_eight] <;> ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma ceiling (i r : ℕ) (hi : i=1 ∨ i=5) (hr : r<3) :
    let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
    let U := (range 32 ×ˢ range 32).filter fun x =>
      2*Q x ≤ 1048576 ∧ ((8+i-Q x%8)%8=1 ∨ (8+i-Q x%8)%8=3)
    U.card + (U.filter fun x => Q x%3=r).card ≤ 10*(if i=1 then 64 else 10) := by
  rcases hi with rfl|rfl <;> interval_cases r <;> decide +kernel

lemma early_upper (n : ℕ) (hl : 1000000 < n) (hu : n<1048576) (ho : n%4=1) :
    let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
    let S := ((range (n.sqrt.sqrt+1)) ×ˢ range (n.sqrt.sqrt+1)).filter
      fun x => 2*Q x ≤ n ∧ ((n-Q x)%8=1 ∨ (n-Q x)%8=3)
    let D := n.sqrt.sqrt.sqrt
    let C := fun j : ℕ => (S.filter fun x => Q x%j=n%j).card
    let A := ∑ j ∈ Icc 1 D, ZMod.χ₈' j * (C j : ℤ)
    A ≤ 10*((if n%8=1 then 64 else 10 : ℕ) : ℤ) := by
  intro Q S D C A
  let i := n%8
  let U := (range 32 ×ˢ range 32).filter fun x =>
    2*Q x ≤ 1048576 ∧ ((8+i-Q x%8)%8=1 ∨ (8+i-Q x%8)%8=3)
  have h : S ⊆ U := by
    intro x hx
    have hr : n.sqrt.sqrt < 32 := by rw [Nat.sqrt_lt,Nat.sqrt_lt];omega
    simp only [S,U,mem_filter,mem_product,mem_range,i] at hx ⊢
    omega
  have h₁ : C 1 ≤ U.card := (card_filter_le _ _).trans (card_le_card h)
  have h₃ : C 3 ≤ (U.filter fun x => Q x%3=n%3).card := card_le_card (filter_subset_filter _ h)
  have hc : U.card + (U.filter fun x => Q x%3=n%3).card ≤ 10*(if i=1 then 64 else 10) :=
    ceiling i (n%3) (by unfold i;omega) (by omega)
  have ha : A = (C 1:ℤ) + C 3 - C 5 :=
    five_six C D (by unfold D;rw [Nat.le_sqrt,Nat.le_sqrt,Nat.le_sqrt];omega)
      (by unfold D;rw [Nat.sqrt_lt,Nat.sqrt_lt,Nat.sqrt_lt];omega)
  unfold i at hc
  omega

/-- Strict lower weight, including the correction for a square with
negative root character. All quantities on the right are natural. -/
lemma weight_identity (m : ℕ) (hc : m%8=1 ∨ m%8=3) :
    let W := fun m : ℕ =>
      let w := fun p : ℕ => if p=2 then 1 else if p%8=5 ∨ p%8=7 then
        (if Even (m.factorization p) then 1 else 0) else m.factorization p+1
      (∏ p ∈ m.primeFactors, w p)/2 +
        if m.sqrt*m.sqrt=m ∧ (m.sqrt%8=5 ∨ m.sqrt%8=7) then 1 else 0
    (∑ j ∈ m.divisors with j^2 < m, ZMod.χ₈' j) = (W m:ℤ) := by
  intro W
  have he := hyperbola m hc
  have hf := factors m (by omega)
  dsimp only at hf
  rw [hf,ZMod.χ₈'_nat_eq_if_mod_eight] at he
  dsimp only [W]
  split_ifs at he ⊢ <;> omega

lemma signs (C : ℕ → ℕ) (D : ℕ) :
    let P := ∑ j ∈ Icc 1 D with j%8=1 ∨ j%8=3, C j
    let N := ∑ j ∈ Icc 1 D with j%8=5 ∨ j%8=7, C j
    (∑ j ∈ Icc 1 D, ZMod.χ₈' j * (C j : ℤ)) = (P : ℤ) - (N : ℤ) := by
  intro P N
  unfold P N
  rw [Nat.cast_sum,Nat.cast_sum,sum_filter,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [ZMod.χ₈'_nat_eq_if_mod_eight]
  split_ifs <;> omega

lemma initial_range (n : ℕ) (hl : 1000000 < n) (hu : n<1048576) (ho : n%4=1) :
    let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
    let S := ((range (n.sqrt.sqrt+1)) ×ˢ range (n.sqrt.sqrt+1)).filter
      fun x => 2*Q x ≤ n ∧ ((n-Q x)%8=1 ∨ (n-Q x)%8=3)
    let D := n.sqrt.sqrt.sqrt
    let C := fun j : ℕ => (S.filter fun x => Q x%j=n%j).card
    let A := ∑ j ∈ Icc 1 D, ZMod.χ₈' j * (C j : ℤ)
    let L := fun x => ∑ j ∈ (n-Q x).divisors with j^2 < n-Q x, ZMod.χ₈' j
    A ≤ 10 * ∑ x ∈ S, L x := by
  intro Q S D C A L
  obtain ⟨T,hT,hk,h⟩ := many n hl hu ho
  have cls (x) (hx : x ∈ S) := (mem_filter.mp hx).2.2
  have h₁ : (T.card:ℤ) ≤ ∑ x ∈ T, L x := by
    have he : (T.card:ℤ) = ∑ _x ∈ T, (1:ℤ) := by simp
    rw [he]
    apply sum_le_sum
    intro x hx
    exact (lower_weight _ (cls x (hT hx))).2 (h x hx).1 (h x hx).2
  have h₂ : (∑ x ∈ T, L x) ≤ ∑ x ∈ S, L x :=
    sum_le_sum_of_subset_of_nonneg hT fun x hx _ => (lower_weight _ (cls x hx)).1
  have he : A ≤ 10*((if n%8=1 then 64 else 10 : ℕ):ℤ) := early_upper n hl hu ho
  omega

/-- Recover actual representations of the original quartic form,
distinguished by their last two coordinates. -/
theorem representations (n : ℕ) (hl : 1000000 < n) (hu : n<1048576) (ho : n%4=1) :
    ∃ T : Finset (ℕ × ℕ), (if n%8=1 then 64 else 10) ≤ T.card ∧
      ∀ x ∈ T, ∃ a b : ℕ, 0 < b ∧
        a^2+2*b^2+x.1^4+4*x.2^4+x.1^2*x.2^2=n := by
  obtain ⟨T,hT,hk,h⟩ := many n hl hu ho
  refine ⟨T,hk,?_⟩
  intro x hx
  obtain ⟨⟨a,b,he⟩,hs⟩ := h x hx
  have hlo := (mem_filter.mp (hT hx)).2.1
  dsimp only at hlo he
  refine ⟨a,b,?_,by omega⟩
  by_contra! hb
  have := show b = 0 by omega
  exact hs ⟨a,by simpa [this,sq] using he⟩

lemma cut (m D : ℕ) :
    (∑ j ∈ m.divisors with j^2 < m ∧ j ≤ D, ZMod.χ₈' j) +
    (∑ j ∈ m.divisors with j^2 < m ∧ D < j, ZMod.χ₈' j) =
    (∑ j ∈ m.divisors with j^2 < m, ZMod.χ₈' j) := by
  simp only [sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  split_ifs <;> omega

/-- The eligible shifts depend only on c mod 4 and d mod 2. -/
lemma quartic_mod (x y : ℕ) :
    let q := (x^4+4*y^4+x^2*y^2)%8
    ((q=0 ∨ q=6) ↔ (x%2=0 ∧ (y%2=0 ∨ x%4=2)) ∨ (x%2=1 ∧ y%2=1)) ∧
    ((q=4 ∨ q=2) ↔ x%4=0 ∧ y%2=1) := by
  dsimp only
  rw [Nat.add_mod,Nat.add_mod (x^4), Nat.mul_mod 4, Nat.mul_mod (x^2),
    Nat.pow_mod x 4,Nat.pow_mod x 2,Nat.pow_mod y 2,Nat.pow_mod y 4,
    ← Nat.mod_mod_of_dvd x (by decide : 4 ∣ 8),← Nat.mod_mod_of_dvd x (by decide : 2 ∣ 8),
    ← Nat.mod_mod_of_dvd y (by decide : 2 ∣ 8)]
  have hx := Nat.mod_lt x (by decide : 0 < 8)
  have hy := Nat.mod_lt y (by decide : 0 < 8)
  interval_cases h : x%8 <;> interval_cases t : y%8 <;> decide

lemma both_halves (n : ℕ) (hn : 1000000 < n) :
   (let rem (x : ℕ × ℕ) := n - (x.1^4 + 4*x.2^4 + x.1^2*x.2^2)
    let S := ((range (n+1)) ×ˢ (range (n+1))).filter
      (fun x => n ≤ 2*rem x ∧ ((rem x)%8=1 ∨ (rem x)%8=3))
    let D := Nat.sqrt (Nat.sqrt (Nat.sqrt n))
    let A := ∑ x ∈ S, ∑ j ∈ (rem x).divisors.filter (fun j => j^2 < rem x ∧ j ≤ D),
      ZMod.χ₈' (j : ZMod 8)
    let B := ∑ x ∈ S, ∑ j ∈ (rem x).divisors.filter (fun j => j^2 < rem x ∧ D < j),
      ZMod.χ₈' (j : ZMod 8)
    0 ≤ 9 * A + 10 * B) ↔
   (let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
    let S := ((range (n.sqrt.sqrt+1)) ×ˢ range (n.sqrt.sqrt+1)).filter
      fun x => 2*Q x ≤ n ∧ ((n-Q x)%8=1 ∨ (n-Q x)%8=3)
    let D := n.sqrt.sqrt.sqrt
    let C := fun j : ℕ => (S.filter fun x => Q x%j=n%j).card
    let A := ∑ j ∈ Icc 1 D, ZMod.χ₈' j * (C j : ℤ)
    let L := fun x => ∑ j ∈ (n-Q x).divisors with j^2 < n-Q x, ZMod.χ₈' j
    A ≤ 10 * ∑ x ∈ S, L x) := by
  let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
  let m := fun x => n-Q x
  let D := n.sqrt.sqrt.sqrt
  let S := ((range (n.sqrt.sqrt+1)) ×ˢ range (n.sqrt.sqrt+1)).filter
    fun x => 2*Q x ≤ n ∧ ((n-Q x)%8=1 ∨ (n-Q x)%8=3)
  let F := fun x => ∑ j ∈ (m x).divisors with j^2 < m x ∧ j ≤ D, ZMod.χ₈' j
  let G := fun x => ∑ j ∈ (m x).divisors with j^2 < m x ∧ D < j, ZMod.χ₈' j
  let L := fun x => ∑ j ∈ (m x).divisors with j^2 < m x, ZMod.χ₈' j
  have hc : (∑ x ∈ S, F x) + (∑ x ∈ S, G x) = ∑ x ∈ S, L x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => cut (m x) D
  have hr := reformulate n hn
  dsimp only at hr ⊢
  rw [← hr.2,hr.1]
  change 0 ≤ 9 * (∑ x ∈ S, F x) + 10 * (∑ x ∈ S, G x) ↔
    (∑ x ∈ S, F x) ≤ 10 * ∑ x ∈ S, L x
  omega

lemma unsigned_form (n : ℕ) (hn : 1000000 < n) :
   (let rem (x : ℕ × ℕ) := n - (x.1^4 + 4*x.2^4 + x.1^2*x.2^2)
    let S := ((range (n+1)) ×ˢ (range (n+1))).filter
      (fun x => n ≤ 2*rem x ∧ ((rem x)%8=1 ∨ (rem x)%8=3))
    let D := Nat.sqrt (Nat.sqrt (Nat.sqrt n))
    let A := ∑ x ∈ S, ∑ j ∈ (rem x).divisors.filter (fun j => j^2 < rem x ∧ j ≤ D),
      ZMod.χ₈' (j : ZMod 8)
    let B := ∑ x ∈ S, ∑ j ∈ (rem x).divisors.filter (fun j => j^2 < rem x ∧ D < j),
      ZMod.χ₈' (j : ZMod 8)
    0 ≤ 9 * A + 10 * B) ↔
   (let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
    let S := ((range (n.sqrt.sqrt+1)) ×ˢ range (n.sqrt.sqrt+1)).filter
      fun x => 2*Q x ≤ n ∧ ((n-Q x)%8=1 ∨ (n-Q x)%8=3)
    let D := n.sqrt.sqrt.sqrt
    let C := fun j : ℕ => (S.filter fun x => Q x%j=n%j).card
    let P := ∑ j ∈ Icc 1 D with j%8=1 ∨ j%8=3, C j
    let N := ∑ j ∈ Icc 1 D with j%8=5 ∨ j%8=7, C j
    let W := fun m : ℕ =>
      let w := fun p : ℕ => if p=2 then 1 else if p%8=5 ∨ p%8=7 then
        (if Even (m.factorization p) then 1 else 0) else m.factorization p+1
      (∏ p ∈ m.primeFactors, w p)/2 +
        if m.sqrt*m.sqrt=m ∧ (m.sqrt%8=5 ∨ m.sqrt%8=7) then 1 else 0
    P ≤ N + 10 * ∑ x ∈ S, W (n-Q x)) := by
  rw [both_halves n hn]
  let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
  let S := ((range (n.sqrt.sqrt+1)) ×ˢ range (n.sqrt.sqrt+1)).filter
    fun x => 2*Q x ≤ n ∧ ((n-Q x)%8=1 ∨ (n-Q x)%8=3)
  let D := n.sqrt.sqrt.sqrt
  let C := fun j : ℕ => (S.filter fun x => Q x%j=n%j).card
  let P := ∑ j ∈ Icc 1 D with j%8=1 ∨ j%8=3, C j
  let N := ∑ j ∈ Icc 1 D with j%8=5 ∨ j%8=7, C j
  let W := fun m : ℕ =>
    let w := fun p : ℕ => if p=2 then 1 else if p%8=5 ∨ p%8=7 then
      (if Even (m.factorization p) then 1 else 0) else m.factorization p+1
    (∏ p ∈ m.primeFactors, w p)/2 +
      if m.sqrt*m.sqrt=m ∧ (m.sqrt%8=5 ∨ m.sqrt%8=7) then 1 else 0
  let L := fun x => ∑ j ∈ (n-Q x).divisors with j^2 < n-Q x, ZMod.χ₈' j
  have hw : (∑ x ∈ S, L x) = ((∑ x ∈ S, W (n-Q x) : ℕ):ℤ) := by
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro x hx
    exact weight_identity _ (mem_filter.mp hx).2.2
  change (∑ j ∈ Icc 1 D, ZMod.χ₈' j * (C j : ℤ)) ≤ 10 * (∑ x ∈ S, L x) ↔
    P ≤ N + 10 * ∑ x ∈ S, W (n-Q x)
  have hp : (∑ j ∈ Icc 1 D, ZMod.χ₈' j * (C j : ℤ)) = (P:ℤ) - N := signs C D
  rw [hw,hp]
  omega

lemma class1 (n : ℕ) (hn : 1000000 < n) (ho : n%8=1) :
   (let rem (x : ℕ × ℕ) := n - (x.1^4 + 4*x.2^4 + x.1^2*x.2^2)
    let S := ((range (n+1)) ×ˢ (range (n+1))).filter
      (fun x => n ≤ 2*rem x ∧ ((rem x)%8=1 ∨ (rem x)%8=3))
    let D := Nat.sqrt (Nat.sqrt (Nat.sqrt n))
    let A := ∑ x ∈ S, ∑ j ∈ (rem x).divisors.filter (fun j => j^2 < rem x ∧ j ≤ D),
      ZMod.χ₈' (j : ZMod 8)
    let B := ∑ x ∈ S, ∑ j ∈ (rem x).divisors.filter (fun j => j^2 < rem x ∧ D < j),
      ZMod.χ₈' (j : ZMod 8)
    0 ≤ 9 * A + 10 * B) ↔
   (let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
    let S := ((range (n.sqrt.sqrt+1)) ×ˢ range (n.sqrt.sqrt+1)).filter
      fun x => 2*Q x ≤ n ∧ ((x.1%2=0 ∧ (x.2%2=0 ∨ x.1%4=2)) ∨ (x.1%2=1 ∧ x.2%2=1))
    let D := n.sqrt.sqrt.sqrt
    let C := fun j : ℕ => (S.filter fun x => Q x%j=n%j).card
    let P := ∑ j ∈ Icc 1 D with j%8=1 ∨ j%8=3, C j
    let N := ∑ j ∈ Icc 1 D with j%8=5 ∨ j%8=7, C j
    let W := fun m : ℕ =>
      let w := fun p : ℕ => if p=2 then 1 else if p%8=5 ∨ p%8=7 then
        (if Even (m.factorization p) then 1 else 0) else m.factorization p+1
      (∏ p ∈ m.primeFactors, w p)/2 +
        if m.sqrt*m.sqrt=m ∧ (m.sqrt%8=5 ∨ m.sqrt%8=7) then 1 else 0
    P ≤ N + 10 * ∑ x ∈ S, W (n-Q x)) := by
  rw [unsigned_form n hn]
  let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
  let B := (range (n.sqrt.sqrt+1)) ×ˢ range (n.sqrt.sqrt+1)
  have he : (B.filter fun x => 2*Q x ≤ n ∧ ((n-Q x)%8=1 ∨ (n-Q x)%8=3)) =
      B.filter fun x => 2*Q x ≤ n ∧ ((x.1%2=0 ∧ (x.2%2=0 ∨ x.1%4=2)) ∨ (x.1%2=1 ∧ x.2%2=1)) := by
    ext x
    simp only [mem_filter,and_congr_right_iff]
    intro _ hx
    have hq : (Q x%8=0 ∨ Q x%8=6) ↔ ((x.1%2=0 ∧ (x.2%2=0 ∨ x.1%4=2)) ∨ (x.1%2=1 ∧ x.2%2=1)) := (quartic_mod x.1 x.2).1
    rw [← hq]
    omega
  dsimp only
  rw [he]

lemma class2 (n : ℕ) (hn : 1000000 < n) (ho : n%8=5) :
   (let rem (x : ℕ × ℕ) := n - (x.1^4 + 4*x.2^4 + x.1^2*x.2^2)
    let S := ((range (n+1)) ×ˢ (range (n+1))).filter
      (fun x => n ≤ 2*rem x ∧ ((rem x)%8=1 ∨ (rem x)%8=3))
    let D := Nat.sqrt (Nat.sqrt (Nat.sqrt n))
    let A := ∑ x ∈ S, ∑ j ∈ (rem x).divisors.filter (fun j => j^2 < rem x ∧ j ≤ D),
      ZMod.χ₈' (j : ZMod 8)
    let B := ∑ x ∈ S, ∑ j ∈ (rem x).divisors.filter (fun j => j^2 < rem x ∧ D < j),
      ZMod.χ₈' (j : ZMod 8)
    0 ≤ 9 * A + 10 * B) ↔
   (let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
    let S := ((range (n.sqrt.sqrt+1)) ×ˢ range (n.sqrt.sqrt+1)).filter
      fun x => 2*Q x ≤ n ∧ (x.1%4=0 ∧ x.2%2=1)
    let D := n.sqrt.sqrt.sqrt
    let C := fun j : ℕ => (S.filter fun x => Q x%j=n%j).card
    let P := ∑ j ∈ Icc 1 D with j%8=1 ∨ j%8=3, C j
    let N := ∑ j ∈ Icc 1 D with j%8=5 ∨ j%8=7, C j
    let W := fun m : ℕ =>
      let w := fun p : ℕ => if p=2 then 1 else if p%8=5 ∨ p%8=7 then
        (if Even (m.factorization p) then 1 else 0) else m.factorization p+1
      (∏ p ∈ m.primeFactors, w p)/2 +
        if m.sqrt*m.sqrt=m ∧ (m.sqrt%8=5 ∨ m.sqrt%8=7) then 1 else 0
    P ≤ N + 10 * ∑ x ∈ S, W (n-Q x)) := by
  rw [unsigned_form n hn]
  let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
  let B := (range (n.sqrt.sqrt+1)) ×ˢ range (n.sqrt.sqrt+1)
  have he : (B.filter fun x => 2*Q x ≤ n ∧ ((n-Q x)%8=1 ∨ (n-Q x)%8=3)) =
      B.filter fun x => 2*Q x ≤ n ∧ (x.1%4=0 ∧ x.2%2=1) := by
    ext x
    simp only [mem_filter,and_congr_right_iff]
    intro _ hx
    have hq : (Q x%8=4 ∨ Q x%8=2) ↔ (x.1%4=0 ∧ x.2%2=1) := (quartic_mod x.1 x.2).2
    rw [← hq]
    omega
  dsimp only
  rw [he]

/-- Both odd coordinates, or an even first coordinate with the indicated restriction. -/
def H1 : Prop :=
  ∀ n : ℕ, 1048576 ≤ n → n%8=1 →
    let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
    let S := ((range (n.sqrt.sqrt+1)) ×ˢ range (n.sqrt.sqrt+1)).filter
      fun x => 2*Q x ≤ n ∧ ((x.1%2=0 ∧ (x.2%2=0 ∨ x.1%4=2)) ∨ (x.1%2=1 ∧ x.2%2=1))
    let D := n.sqrt.sqrt.sqrt
    let C := fun j : ℕ => (S.filter fun x => Q x%j=n%j).card
    let P := ∑ j ∈ Icc 1 D with j%8=1 ∨ j%8=3, C j
    let N := ∑ j ∈ Icc 1 D with j%8=5 ∨ j%8=7, C j
    let W := fun m : ℕ =>
      let w := fun p : ℕ => if p=2 then 1 else if p%8=5 ∨ p%8=7 then
        (if Even (m.factorization p) then 1 else 0) else m.factorization p+1
      (∏ p ∈ m.primeFactors, w p)/2 +
        if m.sqrt*m.sqrt=m ∧ (m.sqrt%8=5 ∨ m.sqrt%8=7) then 1 else 0
    P ≤ N + 10 * ∑ x ∈ S, W (n-Q x)

/-- In the class 5 modulo 8 only pairs (4u,2v+1) survive. -/
def H2 : Prop :=
  ∀ n : ℕ, 1048576 ≤ n → n%8=5 →
    let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
    let S := ((range (n.sqrt.sqrt+1)) ×ˢ range (n.sqrt.sqrt+1)).filter
      fun x => 2*Q x ≤ n ∧ (x.1%4=0 ∧ x.2%2=1)
    let D := n.sqrt.sqrt.sqrt
    let C := fun j : ℕ => (S.filter fun x => Q x%j=n%j).card
    let P := ∑ j ∈ Icc 1 D with j%8=1 ∨ j%8=3, C j
    let N := ∑ j ∈ Icc 1 D with j%8=5 ∨ j%8=7, C j
    let W := fun m : ℕ =>
      let w := fun p : ℕ => if p=2 then 1 else if p%8=5 ∨ p%8=7 then
        (if Even (m.factorization p) then 1 else 0) else m.factorization p+1
      (∏ p ∈ m.primeFactors, w p)/2 +
        if m.sqrt*m.sqrt=m ∧ (m.sqrt%8=5 ∨ m.sqrt%8=7) then 1 else 0
    P ≤ N + 10 * ∑ x ∈ S, W (n-Q x)

theorem main : H1 → H2 → OMA.R_oeis_a352627_R1_H1_R2.H2 := by
  intro h₁ h₂ n ho hn
  by_cases hu : n < 1048576
  · exact (both_halves n hn).mpr (initial_range n hn hu ho)
  rcases show n%8=1 ∨ n%8=5 by omega with h|h
  · exact (class1 n hn h).mpr (h₁ n (by omega) h)
  exact (class2 n hn h).mpr (h₂ n (by omega) h)

/-- The remaining estimates are also necessary. -/
theorem converse (h : OMA.R_oeis_a352627_R1_H1_R2.H2) : H1 ∧ H2 := by
  constructor
  · intro n hn ho
    exact (class1 n (by omega) ho).mp (h n (by omega) (by omega))
  intro n hn ho
  exact (class2 n (by omega) ho).mp (h n (by omega) (by omega))

end OMA.R_oeis_a352627_R1_H1_R2_H2_R1
