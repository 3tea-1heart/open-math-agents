import OMAReductions.R_mo_476578_R1
import Mathlib

-- Reduction mo-476578.R1.H2.R1 of step mo-476578.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_mo_476578_R1_H2_R1

open OMA.S_mo_476578
open ArithmeticFunction

/-!
An exact product construction for Sun's sigma / phi conjecture.

Max Alekseyev's observation at MathOverflow 476578 suggests squarefree
supports. The prime prefix argument and divisor-pair identity draw on
@lings520's notes 2893387 and 2893044. The collision in 2893433 is the
reason to control the support of the entire remaining product.

For (b+d)/b use m = ceil(b/d) and take (m+1)/m. Without reducing
the fraction, its remaining gap is m*d-b < d and its next index is
at least m squared. Thus two preliminary primes in (2m,2m²] are safe.
Only the last prime can collide with a later factor. At such a collision,
replace that prime just once, outside the sparse suffix, keeping at most
three primes through 2m². Each subsequent squaring adds at most C+2.

Both remaining inputs concern one index at a time. For fixed C and k
the second test is finite too, by finite_repair_bound. For example,
C+5 pairwise disjoint alternatives of size at most C through 2k² suffice.
The proof needs neither that stronger supply nor a bound on the number
of distinct primes used for a general rational target.
-/

private lemma prime_values (p : ℕ) (hp : p.Prime) :
    (sigma 1 p : ℚ) / (p.totient : ℚ) = ((p:ℚ)+1)/(p-1) := by
  have hs : sigma 1 p = p+1 := by
    simpa [Finset.sum_range_succ,add_comm] using sigma_apply_prime_pow (i:=1) (k:=1) hp
  rw [hs,Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one,Nat.cast_add,Nat.cast_one]

private lemma weighted_support (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    0 < ∏ p ∈ s, p ∧
    (∏ p ∈ s, ((p:ℚ)+1)/(p-1)) = (sigma 1 (∏ p ∈ s, p) : ℚ) / ((∏ p ∈ s, p).totient : ℚ) := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert p s hp ih =>
    have hpr := hs p (Finset.mem_insert_self _ _)
    have hsub : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    obtain ⟨hpos,hval⟩ := ih hsub
    have hc : p.Coprime (∏ q ∈ s, q) := by
      refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
      exact (Nat.coprime_primes hpr (hsub q hq)).mpr (fun he => hp (he ▸ hq))
    rw [Finset.prod_insert hp,Finset.prod_insert hp]
    refine ⟨mul_pos hpr.pos hpos,?_⟩
    rw [hval,← prime_values p hpr,isMultiplicative_sigma.map_mul_of_coprime hc,
      Nat.totient_mul hc,Nat.cast_mul,Nat.cast_mul,div_mul_div_comm]

-- Use the finite prime block estimate to obtain an arbitrarily large product.
private lemma sum_lower (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    1 + (∑ p ∈ s, 1 / (p:ℚ)) ≤ ∏ p ∈ s, ((p:ℚ)+1)/(p-1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hpr := hs p (Finset.mem_insert_self _ _)
    have hsub : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have h2 : (2:ℚ) ≤ p := by exact_mod_cast hpr.two_le
    have h1 : (1:ℚ) + 1/p ≤ ((p:ℚ)+1)/(p-1) := by
      have hp0 : 0 < (p:ℚ) := by linarith
      have hp' : 0 < (p:ℚ)-1 := by linarith
      field_simp
      linarith
    rw [Finset.sum_insert hp,Finset.prod_insert hp]
    refine le_trans ?_ (mul_le_mul h1 (ih hsub) (by positivity) (by linarith [show (0:ℚ) ≤ 1/p by positivity]))
    have hz : 0 ≤ (1/(p:ℚ)) * (∑ q ∈ s, 1/(q:ℚ)) := by positivity
    linarith

private lemma big_block (K n : ℕ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ K ≤ p) ∧
      (n:ℚ)/2 + 1 ≤ ∏ p ∈ s, ((p:ℚ)+1)/(p-1) := by
  induction n generalizing K with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ n ih =>
    let M := (4 ^ (K.primesBelow.card + 1)).succ
    let s := M.primesBelow \ K.primesBelow
    have hs (p : ℕ) (hp : p ∈ s) : p.Prime ∧ K ≤ p ∧ p < M := by
      obtain ⟨hp,hk⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hm,hpp⟩ := Nat.mem_primesBelow.mp hp
      exact ⟨hpp, le_of_not_gt fun he => hk (Nat.mem_primesBelow.mpr ⟨he,hpp⟩),hm⟩
    have he : (1:ℚ)/2 ≤ ∑ p ∈ s, 1/(p:ℚ) := by
      have hr : (1:ℝ)/2 ≤ ∑ p ∈ s, 1/(p:ℝ) := one_half_le_sum_primes_ge_one_div K
      rw [← Rat.cast_le (K := ℝ)]
      push_cast
      exact hr
    have hv : (3:ℚ)/2 ≤ ∏ p ∈ s, ((p:ℚ)+1)/(p-1) := by
      linarith [sum_lower s (fun p h => (hs p h).1)]
    obtain ⟨t,ht,ht'⟩ := ih (max K M)
    have dis : Disjoint s t :=
      Finset.disjoint_left.mpr fun p h h' =>
        (hs p h).2.2.not_ge ((le_max_right _ _).trans (ht p h').2)
    refine ⟨s ∪ t, ?_, ?_⟩
    · intro p h
      rcases Finset.mem_union.mp h with hh | hh
      · exact ⟨(hs p hh).1,(hs p hh).2.1⟩
      · exact ⟨(ht p hh).1,(le_max_left _ _).trans (ht p hh).2⟩
    · rw [Finset.prod_union dis, Nat.cast_succ]
      refine le_trans ?_ (mul_le_mul hv ht' (by positivity) (by linarith))
      linarith [show (0:ℚ) ≤ n by positivity]

private lemma crossing {x : ℚ} {N : ℕ} (hx : 1 ≤ x)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 2*N+1 ≤ p)
    (hh : x < ∏ p ∈ s, ((p:ℚ)+1)/(p-1)) :
    ∃ (p : ℕ) (a : Finset ℕ), 2*N+1 ≤ p ∧ (∀ q ∈ a, q.Prime ∧ q < p) ∧
      (∏ q ∈ a, ((q:ℚ)+1)/(q-1)) ≤ x ∧
        x < (∏ q ∈ a, ((q:ℚ)+1)/(q-1)) * (((p:ℚ)+1)/(p-1)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hs0 : s.Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.prod_empty] at hh
      exact hh.not_ge hx
    let p := s.max' hs0
    have hp : p ∈ s := s.max'_mem hs0
    by_cases h : (∏ q ∈ s.erase p, ((q:ℚ)+1)/(q-1)) ≤ x
    · refine ⟨p,s.erase p,(hs p hp).2,?_,h,?_⟩
      · intro q hq
        obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hq
        exact ⟨(hs q hmem).1,lt_of_le_of_ne (s.le_max' q hmem) hne⟩
      · rwa [Finset.prod_erase_mul _ (fun q : ℕ => ((q:ℚ)+1)/(q-1)) hp]
    · exact ih _ (Finset.erase_ssubset hp) (fun q hq => hs q (Finset.mem_of_mem_erase hq))
        (lt_of_not_ge h)

private lemma rational_gap (r : ℚ) (hr : 1 ≤ r) :
    ∃ b d : ℕ, 0 < b ∧ r = (↑(b+d:ℕ):ℚ)/(b:ℚ) := by
  have hb : 0 < (r.den:ℚ) := by exact_mod_cast r.den_pos
  have h : (r.den:ℚ) ≤ r.num := by
    rw [← Rat.den_mul_eq_num]
    exact le_mul_of_one_le_right hb.le hr
  have ht : (r.den:ℤ) ≤ r.num := by exact_mod_cast h
  let d := r.num.toNat-r.den
  have hq : ((r.den + d:ℕ) : ℤ) = r.num := by unfold d; omega
  refine ⟨r.den,d,r.den_pos,?_⟩
  refine (Rat.num_div_den r).symm.trans ?_
  rw [← hq, Int.cast_natCast]

-- Stop just before crossing x, and apply the sparse representation
-- to the remaining factor. Its lower cutoff puts all primes above the prefix.
private lemma harvest {N : ℕ} (hN : 2 ≤ N)
    (small : ∀ (d b L : ℕ), N ≤ L → 0 < b → L*d < b+d →
      ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 2*L < p) ∧
        (∏ p ∈ s, ((p:ℚ)+1)/(p-1)) = (↑(b+d:ℕ):ℚ)/(b:ℚ))
    {x : ℚ} (hx : 1 ≤ x) : x ∈ S := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*x)
  obtain ⟨s,hs,hv⟩ := big_block (2*N+1) n
  obtain ⟨p,a,hp,ha,hax,hxa⟩ := crossing hx s hs (by linarith)
  let A := ∏ q ∈ a, ((q:ℚ)+1)/(q-1)
  have hA : 0 < A := by
    apply Finset.prod_pos
    intro q hq
    have hh : (1:ℚ) < q := by exact_mod_cast (ha q hq).1.one_lt
    exact div_pos (by positivity) (by linarith)
  have hr : 1 ≤ x/A := (one_le_div hA).mpr hax
  have hr' : x/A < ((p:ℚ)+1)/(p-1) := by
    rw [div_lt_iff₀ hA,mul_comm]
    exact hxa
  obtain ⟨b,d,hb,eq⟩ := rational_gap (x/A) hr
  have hpp : 0 < (p:ℚ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < p by omega))
  rw [eq,div_lt_div_iff₀ (by positivity) hpp] at hr'
  have h' : p*d < 2*b+d := by
    push_cast at hr'
    have hq : (p:ℚ)*d < 2*b+d := by linarith
    exact_mod_cast hq
  let L := (p-1)/2+1
  have hl : L*d < b+d := by
    have hh := Nat.mul_le_mul_right d (show 2*L ≤ p+1 by unfold L; omega)
    rw [Nat.add_mul,one_mul,mul_assoc] at hh
    omega
  obtain ⟨t,ht,ht'⟩ := small d b L (by unfold L; omega) hb hl
  have hg (q : ℕ) (hq : q ∈ t) : p ≤ q :=
    le_trans (show p ≤ 2*L by unfold L; omega) (ht q hq).2.le
  have dis : Disjoint a t :=
    Finset.disjoint_left.mpr fun q h1 h2 => (ha q h1).2.not_ge (hg q h2)
  have hall (q : ℕ) (hq : q ∈ a ∪ t) : q.Prime := by
    rcases Finset.mem_union.mp hq with h | h
    · exact (ha q h).1
    · exact (ht q h).1
  obtain ⟨hn',he⟩ := weighted_support _ hall
  refine ⟨_,hn',?_⟩
  rw [← he,Finset.prod_union dis,ht',← eq]
  exact (mul_div_cancel₀ x hA.ne').symm

-- Take m to be the least integer with b ≤ m*d. The next denominator
-- threshold grows quadratically while the positive difference decreases.
private lemma one_descent {b d L : ℕ} (hb : 0 < b) (hd : 0 < d) (h : L*d < b+d) :
    ∃ m e : ℕ, L ≤ m ∧ 0 < m ∧ e < d ∧
      m^2*e < b*(m+1)+e ∧
      (↑(b+d:ℕ):ℚ)/(b:ℚ) =
       (((m:ℚ)+1)/m) * ((↑(b*(m+1)+e:ℕ):ℚ) / (↑(b*(m+1):ℕ):ℚ)) := by
  have he : ∃ m : ℕ, b ≤ m*d := ⟨b,Nat.le_mul_of_pos_right b hd⟩
  let m := Nat.find he
  have hm : b ≤ m*d := Nat.find_spec he
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun z => by rw [z,zero_mul] at hm; omega)
  have hm' : m*d < b+d := by
    have hh : ¬b ≤ (m-1)*d := Nat.find_min he (show m-1 < m by omega)
    rw [Nat.sub_mul, one_mul] at hh
    omega
  have hL : L ≤ m := by
    by_contra! hl
    have hbad := Nat.mul_le_mul_right d (show m+1 ≤ L by omega)
    rw [Nat.add_mul,one_mul] at hbad
    omega
  let e := m*d-b
  have ee : b+e = m*d := Nat.add_sub_of_le hm
  have hed : e < d := by omega
  have ht : m*e < b+e := by rw [ee]; exact Nat.mul_lt_mul_of_pos_left hed hm0
  refine ⟨m,e,hL,hm0,hed,?_,?_⟩
  · have htt := Nat.mul_lt_mul_of_pos_left ht hm0
    rw [Nat.mul_add,← mul_assoc,← sq] at htt
    rw [Nat.mul_add,mul_one,mul_comm b m]
    omega
  · have hq : (b:ℚ)+e = m*d := by exact_mod_cast ee
    push_cast
    field_simp
    linear_combination -hq

private lemma expanded_ratio {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, ((p:ℚ)+1)/(p-1)) =
       (↑(∏ p ∈ s, (p+1):ℕ):ℚ) / (↑(∏ p ∈ s, (p-1):ℕ):ℚ) ∧
    0 < (↑(∏ p ∈ s, (p-1):ℕ):ℚ) := by
  have hd : 0 < ∏ p ∈ s, (p-1:ℕ) :=
    Finset.prod_pos fun p hp => Nat.sub_pos_of_lt (hs p hp).one_lt
  refine ⟨?_,by exact_mod_cast hd⟩
  rw [Finset.prod_div_distrib,Nat.cast_prod,Nat.cast_prod]
  congr 1
  · exact Finset.prod_congr rfl fun p _ => by simp
  · exact Finset.prod_congr rfl fun p hp => by rw [Nat.cast_sub (hs p hp).one_le,Nat.cast_one]

private lemma last_factor {m k : ℕ} {s : Finset ℕ} (hm : 0 < m) (hk : 0 < k)
    (hs : ∀ p ∈ s, p.Prime)
    (h : (m+1) * (∏ p ∈ s, (p-1)) * k = m * (∏ p ∈ s, (p+1)) * (k+1)) :
    (∏ p ∈ s, ((p:ℚ)+1)/(p-1)) * (((k:ℚ)+1)/k) = ((m:ℚ)+1)/m := by
  obtain ⟨he,hd⟩ := expanded_ratio hs
  rw [he,div_mul_div_comm,div_eq_div_iff (by positivity) (by positivity)]
  have hh : (↑((m+1) * (∏ p ∈ s, (p-1)) * k:ℕ):ℚ) =
      (↑(m * (∏ p ∈ s, (p+1)) * (k+1):ℕ):ℚ) := by exact_mod_cast h
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hh
  linear_combination -hh

private lemma replacement_value {k : ℕ} {s : Finset ℕ} (hk : 0 < k)
    (hs : ∀ p ∈ s, p.Prime)
    (h : (k+1) * (∏ p ∈ s, (p-1)) = k * (∏ p ∈ s, (p+1))) :
    (∏ p ∈ s, ((p:ℚ)+1)/(p-1)) = ((k:ℚ)+1)/k := by
  obtain ⟨he,hd⟩ := expanded_ratio hs
  rw [he,div_eq_div_iff hd.ne' (by positivity),mul_comm _ (k:ℚ)]
  have hh : (↑((k+1) * (∏ p ∈ s, (p-1)):ℕ):ℚ) =
      (↑(k * (∏ p ∈ s, (p+1)):ℕ):ℚ) := by exact_mod_cast h
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_mul] at hh
  exact hh.symm

private lemma self_weight (k : ℕ) :
    ((↑(2*k+1:ℕ):ℚ)+1)/((↑(2*k+1:ℕ):ℚ)-1) = ((k:ℚ)+1)/k := by
  push_cast
  rw [show (2:ℚ)*k+1+1 = 2*(k+1) by ring,add_sub_cancel_right,
    mul_div_mul_left _ _ (by norm_num : (2:ℚ) ≠ 0)]

-- Elementary height bound. If a/b is represented with at most C primes,
-- some prime is less than 2Ca. Removing it at most squares that budget.
private lemma reciprocal_loss (s : Finset ℕ) (K : ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ K ≤ p) :
    1 - ∏ p ∈ s, ((p:ℚ)-1)/(p+1) ≤ (s.card:ℚ)*(2/(K+1)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    obtain ⟨hpr,hpk⟩ := hs p (Finset.mem_insert_self _ _)
    have h2 : (1:ℚ) < p := by exact_mod_cast hpr.one_lt
    have hsub := ih (fun q h => hs q (Finset.mem_insert_of_mem h))
    have hx : 0 ≤ ((p:ℚ)-1)/(p+1) := div_nonneg (by linarith) (by positivity)
    have hy : ((p:ℚ)-1)/(p+1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hz : 1-((p:ℚ)-1)/(p+1) ≤ 2/(K+1) := by
      rw [one_sub_div (by positivity)]
      have he : (p:ℚ)+1-(p-1) = 2 := by ring
      rw [he]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hpk 1)
    rw [Finset.prod_insert hp,Finset.card_insert_of_notMem hp,Nat.cast_add,Nat.cast_one]
    have hm := mul_le_mul_of_nonneg_left hsub hx
    have hn := mul_le_mul_of_nonneg_right hy (show 0 ≤ (s.card:ℚ)*(2/(K+1)) by positivity)
    linarith

private lemma peel {a b C : ℕ} {s : Finset ℕ} (hb : 0 < b) (hc : s.card ≤ C)
    (hne : s.Nonempty) (hp : ∀ p ∈ s, p.Prime)
    (he : (∏ p ∈ s, ((p:ℚ)+1)/(p-1)) = (a:ℚ)/b) :
    ∃ p ∈ s, p < 2*C*a := by
  have hba : b < a := by
    have h := sum_lower s hp
    have h' : 0 < ∑ p ∈ s, 1/(p:ℚ) := by
      apply Finset.sum_pos _ hne
      intro p h
      have h0 := (hp p h).pos
      positivity
    rw [he] at h
    have h1 : 1 < (a:ℚ)/b := by linarith
    exact_mod_cast (one_lt_div (by positivity : 0 < (b:ℚ))).mp h1
  by_contra! h
  have hpos : 0 < (a:ℚ) := by exact_mod_cast hb.trans hba
  have hi := reciprocal_loss s (2*C*a) (fun p hh => ⟨hp p hh, h p hh⟩)
  have hrev : (∏ p ∈ s, ((p:ℚ)-1)/(p+1)) = (b:ℚ)/a := by
    rw [← inv_div,← he, ← Finset.prod_inv_distrib]
    simp only [inv_div]
  rw [hrev] at hi
  push_cast at hi
  have hc' : (s.card:ℚ) ≤ C := by exact_mod_cast hc
  have hg : (b:ℚ)+1 ≤ a := by exact_mod_cast hba
  have hh : 1-(b:ℚ)/a ≤ C*(2/((2:ℚ)*C*a+1)) :=
    hi.trans (mul_le_mul_of_nonneg_right hc' (by positivity))
  field_simp at hh
  nlinarith [mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ (2:ℚ)*C*a+1)]

private lemma support_bound {a b C : ℕ} (s : Finset ℕ) (hb : 0 < b) (hc : s.card ≤ C)
    (hp : ∀ p ∈ s, p.Prime)
    (he : (∏ p ∈ s, ((p:ℚ)+1)/(p-1)) = (a:ℚ)/b)
    (q : ℕ) (hq : q ∈ s) : q ≤ (2*C*a)^(2^(s.card-1)) := by
  induction s using Finset.strongInductionOn generalizing a b with
  | _ s ih =>
    obtain ⟨p,hp',hlt⟩ := peel hb hc ⟨q,hq⟩ hp he
    by_cases hqp : q = p
    · subst q
      exact hlt.le.trans (le_self_pow₀ (by omega) (by positivity))
    have h1 := hp p hp'
    have h2 := h1.one_lt
    have hx : q ∈ s.erase p := Finset.mem_erase.mpr ⟨hqp,hq⟩
    have h' : (∏ r ∈ s.erase p, ((r:ℚ)+1)/(r-1)) =
        (↑(a*(p-1):ℕ):ℚ) / (↑(b*(p+1):ℕ):ℚ) := by
      have he' := (Finset.prod_erase_mul s (fun r : ℕ => ((r:ℚ)+1)/(r-1)) hp').trans he
      have hv : 0 < (p:ℚ)-1 := sub_pos.mpr (by exact_mod_cast h2)
      rw [Nat.cast_mul,Nat.cast_sub h1.one_le,Nat.cast_one,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      field_simp at he' ⊢
      linarith
    have hcard := Finset.card_erase_of_mem hp'
    have hr := ih _ (Finset.erase_ssubset hp') (by positivity) (by omega)
      (fun p h => hp p (Finset.mem_of_mem_erase h)) h' hx
    have hh : 2*C*(a*(p-1)) ≤ (2*C*a)^2 := by
      rw [← mul_assoc, sq]
      exact Nat.mul_le_mul_left _ (by omega)
    apply hr.trans
    apply (Nat.pow_le_pow_left hh _).trans
    have hc' : 0 < (s.erase p).card := Finset.card_pos.mpr ⟨q,hx⟩
    rw [← pow_mul,← pow_succ',show ((s.erase p).card-1)+1 = s.card-1 by omega]

private lemma finite_repair_bound {C k : ℕ} {s : Finset ℕ} (hc : 2 ≤ C)
    (hk : 4*C ≤ k) (hn : s.card ≤ C)
    (hp : ∀ p ∈ s, p.Prime ∧ 2*k+1 < p)
    (he : (k+1) * (∏ p ∈ s, (p-1)) = k * (∏ p ∈ s, (p+1))) :
    ∀ q ∈ s, q ≤ k^(2^C) := by
  have hr := replacement_value (by omega : 0 < k) (fun p h => (hp p h).1) he
  rw [← Nat.cast_succ] at hr
  intro q hq
  have hv := support_bound s (by omega : 0 < k) hn (fun p h => (hp p h).1) hr q hq
  have hu : 2*C*(k+1) ≤ k^2 := by nlinarith
  apply hv.trans
  apply (Nat.pow_le_pow_left hu _).trans
  rw [← pow_mul, ← pow_succ']
  exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

private lemma replace_pair {k d e : ℕ} {b : Finset ℕ}
    (hd : 0 < d) (he : d < e) (hde : d*e=k*(k+1))
    (p : (2*(k+d)+1).Prime) (q : (2*(k+e)+1).Prime)
    (hp : 2*(k+d)+1 ∉ b) (hq : 2*(k+e)+1 ∉ b) :
    ∃ s : Finset ℕ, s.card ≤ 2 ∧ Disjoint s b ∧
      (∀ r ∈ s, r.Prime ∧ 2*k+1 < r) ∧
      (k+1) * (∏ r ∈ s, (r-1)) = k * (∏ r ∈ s, (r+1)) := by
  have hn : 2*(k+d)+1 ≠ 2*(k+e)+1 := by omega
  have hnot : 2*(k+d)+1 ∉ ({2*(k+e)+1} : Finset ℕ) := fun h => hn (Finset.mem_singleton.mp h)
  refine ⟨{2*(k+d)+1,2*(k+e)+1},?_,?_,?_,?_⟩
  · rw [Finset.card_insert_of_notMem hnot,Finset.card_singleton]
  · exact Finset.disjoint_left.mpr (by simp [hp,hq])
  · intro r h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · exact ⟨p,by omega⟩
    · exact ⟨q,by omega⟩
  · rw [Finset.prod_insert hnot,Finset.prod_insert hnot,Finset.prod_singleton,Finset.prod_singleton,
      Nat.add_sub_cancel,Nat.add_sub_cancel]
    nlinarith

private lemma finite_to_sparse {C k : ℕ} (hc : 2 ≤ C) (hk : 4*C ≤ k)
    (solve : ∀ b : Finset ℕ, (∀ p ∈ b, p.Prime ∧ 2*k+1 < p ∧ p ≤ k^(2^C)) →
      (∀ i : ℕ, i < C → (b.filter (· ≤ 2*k^(2^(i+1)))).card ≤ C+4+i*(C+2)) →
      (∀ d e : ℕ, 0 < d → d < e → d*e = k*(k+1) →
        (2*(k+d)+1).Prime → (2*(k+e)+1).Prime → 2*(k+d)+1 ∈ b ∨ 2*(k+e)+1 ∈ b) →
      ∃ s : Finset ℕ, s.card ≤ C ∧ Disjoint s b ∧
        (∀ p ∈ s, p.Prime ∧ 2*k+1 < p) ∧
        (k+1) * (∏ p ∈ s, (p-1)) = k * (∏ p ∈ s, (p+1)))
    (b : Finset ℕ)
    (hb : ∀ i : ℕ, (b.filter (· ≤ 2*k^(2^(i+1)))).card ≤ C+4+i*(C+2)) :
    ∃ s : Finset ℕ, s.card ≤ C ∧ Disjoint s b ∧
      (∀ p ∈ s, p.Prime ∧ 2*k+1 < p) ∧
      (k+1) * (∏ p ∈ s, (p-1)) = k * (∏ p ∈ s, (p+1)) := by
  let t := b.filter (fun p => p.Prime ∧ 2*k+1 < p ∧ p ≤ k^(2^C))
  have ht : ∀ p ∈ t, p.Prime ∧ 2*k+1 < p ∧ p ≤ k^(2^C) :=
    fun p h => (Finset.mem_filter.mp h).2
  have card (i : ℕ) (_ : i < C) :
      (t.filter (· ≤ 2*k^(2^(i+1)))).card ≤ C+4+i*(C+2) := by
    refine le_trans (Finset.card_le_card ?_) (hb i)
    exact Finset.filter_subset_filter _ (Finset.filter_subset _ _)
  have aux : ∃ s : Finset ℕ, s.card ≤ C ∧ Disjoint s t ∧
      (∀ p ∈ s, p.Prime ∧ 2*k+1 < p) ∧
      (k+1) * (∏ p ∈ s, (p-1)) = k * (∏ p ∈ s, (p+1)) := by
    by_cases h : ∀ d e : ℕ, 0 < d → d < e → d*e = k*(k+1) →
        (2*(k+d)+1).Prime → (2*(k+e)+1).Prime → 2*(k+d)+1 ∈ t ∨ 2*(k+e)+1 ∈ t
    · exact solve t ht card h
    push Not at h
    obtain ⟨d,e,hd,he,hde,p,q,hp,hq⟩ := h
    obtain ⟨s,hs,hs'⟩ := replace_pair hd he hde p q hp hq
    exact ⟨s,hs.trans hc,hs'⟩
  obtain ⟨s,hs,hd,hp,he⟩ := aux
  refine ⟨s,hs,Finset.disjoint_left.mpr ?_,hp,he⟩
  intro p hps hpb
  exact Finset.disjoint_left.mp hd hps (Finset.mem_filter.mpr
    ⟨hpb,(hp p hps).1,(hp p hps).2,finite_repair_bound hc hk hs hp he p hps⟩)

-- The two-factor identity of @lings520 (note 2893044), with explicit bounds.
private lemma divisor_pair {m d e : ℕ} (hm : 4 ≤ m) (hd : 0 < d) (he : d < e)
    (hde : d*e = m*(m+1)) :
    m+d < m^2 ∧ m+e < m^4 ∧ (2 ≤ d → m+e < m^2) ∧
    (((m+d:ℕ):ℚ)+1)/((m+d:ℕ):ℚ) * ((((m+e:ℕ):ℚ)+1)/((m+e:ℕ):ℚ)) =
      ((m:ℚ)+1)/m := by
  have hdm : d ≤ m := by
    by_contra! hh
    have hu : m+1 ≤ d := by omega
    have hl := Nat.mul_le_mul hu he.le
    nlinarith
  have ee : e ≤ m*(m+1) := by rw [← hde]; exact Nat.le_mul_of_pos_left e hd
  refine ⟨by nlinarith, ?_, ?_, ?_⟩
  · have ha := Nat.mul_le_mul_left (m^2) (show 3 ≤ m^2 by nlinarith)
    nlinarith
  · intro h2
    have hh := Nat.mul_le_mul_right e h2
    nlinarith
  · have heq : (d:ℚ)*e = m*(m+1:ℚ) := by exact_mod_cast hde
    push_cast
    field_simp
    linear_combination -heq

private lemma pair_case {m d e : ℕ} (hm : 4 ≤ m) (hd : 0 < d) (he : d < e)
    (hde : d*e = m*(m+1)) (p : (2*(m+d)+1).Prime) (q : (2*(m+e)+1).Prime) :
    ∃ a : Finset ℕ, a.card ≤ 2 ∧
      (∀ r ∈ a, r.Prime ∧ 2*m < r ∧ r ≤ 2*m^2) ∧
      let A := (m+1) * ∏ r ∈ a, (r-1)
      let B := m * ∏ r ∈ a, (r+1)
      B < A ∧ (A-B) ∣ B ∧
      let k := B/(A-B)
      m ≤ k ∧ k < m^4 ∧ (2*k+1).Prime ∧ 2*k+1 ∉ a := by
  obtain ⟨h1,h2,_,_⟩ := divisor_pair hm hd he hde
  refine ⟨{2*(m+d)+1},by simp,?_,?_⟩
  · intro r hr
    rw [Finset.mem_singleton.mp hr]
    exact ⟨p,by omega,by omega⟩
  · simp only [Finset.prod_singleton, Nat.add_sub_cancel,Finset.mem_singleton]
    have ha : (m+1) * (2*(m+d)) = m*(2*(m+d)+1+1) + 2*d := by ring
    have hb : m*(2*(m+d)+1+1) = 2*d*(m+e) := by
      nlinarith
    rw [ha, Nat.add_sub_cancel_left, hb, Nat.mul_div_cancel_left _ (by omega : 0 < 2*d)]
    exact ⟨by omega,dvd_mul_right _ _,by omega,h2,q,by omega⟩

private lemma get_factors {m : ℕ} (hm : 2 ≤ m)
    (h : ¬(2*m+1).Prime →
      ∃ a : Finset ℕ, a.card ≤ 2 ∧
        (∀ p ∈ a, p.Prime ∧ 2*m < p ∧ p ≤ 2*m^2) ∧
        let A := (m+1) * ∏ p ∈ a, (p-1)
        let B := m * ∏ p ∈ a, (p+1)
        B < A ∧ (A-B) ∣ B ∧
        let k := B/(A-B)
        m ≤ k ∧ k < m^4 ∧ (2*k+1).Prime ∧ 2*k+1 ∉ a) :
    ∃ (a : Finset ℕ) (k : ℕ), a.card ≤ 2 ∧
      (∀ p ∈ a, p.Prime ∧ 2*m < p ∧ p ≤ 2*m^2) ∧ m ≤ k ∧ k < m^4 ∧
      (2*k+1).Prime ∧ 2*k+1 ∉ a ∧
      (∏ p ∈ a, ((p:ℚ)+1)/(p-1)) * (((k:ℚ)+1)/k) = ((m:ℚ)+1)/m := by
  by_cases hp : (2*m+1).Prime
  · have h4 : m < m^4 := by
      have : m ≤ m^3 := le_self_pow₀ (by omega) (by decide)
      rw [pow_succ]
      nlinarith
    exact ⟨∅,m,by simp,by simp,le_rfl,h4,hp,by simp,by simp⟩
  obtain ⟨a,ha,hs,hBA,hdiv,hk,hk',hpr,hnot⟩ := h hp
  let A := (m+1) * ∏ p ∈ a, (p-1)
  let B := m * ∏ p ∈ a, (p+1)
  let k := B/(A-B)
  change m ≤ k at hk
  refine ⟨a,k,ha,hs,hk,hk',hpr,hnot, last_factor (by omega) (by omega) (fun p h => (hs p h).1) ?_⟩
  have e : (A-B)*k = B := Nat.mul_div_cancel' hdiv
  change A*k = B*(k+1)
  calc
    A*k = (B+(A-B))*k := by rw [Nat.add_sub_of_le hBA.le]
    _ = B*(k+1) := by rw [Nat.add_mul,e,Nat.mul_add,mul_one]

-- A suffix beginning at m squared has at most 3 + i*(C+2) elements
-- through its i-th enlarged cutoff. Remove the index in collision.
private lemma sparse_erase {C k m : ℕ} {t : Finset ℕ}
    (hk : k < m^4) (hit : 2*k+1 ∈ t)
    (ht : ∀ i : ℕ, (t.filter (· ≤ 2*(m^2)^(2^(i+1)))).card ≤ 3+i*(C+2)) :
    ∀ i : ℕ, ((t.erase (2*k+1)).filter (· ≤ 2*k^(2^(i+1)))).card ≤ C+4+i*(C+2) := by
  intro i
  let A := 2*(m^2)^(2^((i+1)+1))
  have he : A = 2*(m^4)^(2^(i+1)) := by
    unfold A
    rw [pow_succ' 2 (i+1),pow_mul (m^2), ← pow_mul m 2 2,show 2*2=4 from rfl]
  have hb : 2*k^(2^(i+1)) ≤ A := by
    rw [he]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk.le _)
  let u := t.filter (· ≤ A)
  have hu : 2*k+1 ∈ u := by
    have hh : m^4 ≤ (m^4)^(2^(i+1)) := le_self_pow₀ (by omega) (by positivity)
    apply Finset.mem_filter.mpr
    rw [he]
    exact ⟨hit,by omega⟩
  have sub : ((t.erase (2*k+1)).filter (· ≤ 2*k^(2^(i+1)))) ⊆ u.erase (2*k+1) := by
    intro q hq
    obtain ⟨hq,hb'⟩ := Finset.mem_filter.mp hq
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hq
    exact Finset.mem_erase.mpr ⟨hne,Finset.mem_filter.mpr ⟨hmem,hb'.trans hb⟩⟩
  refine (Finset.card_le_card sub).trans ?_
  rw [Finset.card_erase_of_mem hu]
  have hh : u.card ≤ 3+(i+1)*(C+2) := ht (i+1)
  rw [Nat.add_mul,one_mul] at hh
  omega

-- When 2k+1 collides, the larger replacement primes are above the
-- current square cutoff. There is no upper restriction on their size.
private lemma repair {m k C : ℕ} (hC : 2 ≤ C) {a t : Finset ℕ} (hm : 2 ≤ m)
    (ha : ∀ p ∈ a, p.Prime ∧ 2*m < p ∧ p ≤ 2*m^2)
    (hk : m ≤ k) (hk' : k < m^4) (hpr : (2*k+1).Prime) (hnot : 2*k+1 ∉ a)
    (ht : ∀ p ∈ t, p.Prime ∧ 2*m^2 < p)
    (htall : ∀ i : ℕ, (t.filter (· ≤ 2*(m^2)^(2^(i+1)))).card ≤ 3+i*(C+2))
    (avoid : ∀ b : Finset ℕ, (∀ i : ℕ, (b.filter (· ≤ 2*k^(2^(i+1)))).card ≤ C+4+i*(C+2)) →
      ∃ s : Finset ℕ, s.card ≤ C ∧ Disjoint s b ∧
        (∀ p ∈ s, p.Prime ∧ 2*k+1 < p) ∧
        (k+1) * (∏ p ∈ s, (p-1)) = k * (∏ p ∈ s, (p+1))) :
    ∃ v : Finset ℕ, v.card ≤ C ∧ (v.filter (· ≤ 2*m^2)).card ≤ 1 ∧
      (∀ p ∈ v, p.Prime ∧ 2*m < p) ∧ Disjoint v (a ∪ t) ∧
      (∏ p ∈ v, ((p:ℚ)+1)/(p-1)) = ((k:ℚ)+1)/k := by
  by_cases hhit : 2*k+1 ∈ t
  · obtain ⟨v,hv,hd,hs,he⟩ := avoid _ (sparse_erase hk' hhit htall)
    have hlo := (ht _ hhit).2
    refine ⟨v,hv,?_,?_,?_,replacement_value (by omega) (fun p hp => (hs p hp).1) he⟩
    · have hem : v.filter (· ≤ 2*m^2) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro p hp
        exact (hlo.trans (hs p hp).2).not_ge
      simp [hem]
    · intro p hp
      obtain ⟨hpr',hl⟩ := hs p hp
      exact ⟨hpr',by omega⟩
    · apply Finset.disjoint_left.mpr
      intro p hp hpt
      obtain ⟨_,hl⟩ := hs p hp
      rcases Finset.mem_union.mp hpt with hpa | hpt
      · exact (hlo.trans hl).not_ge (ha p hpa).2.2
      · exact Finset.disjoint_left.mp hd hp (Finset.mem_erase.mpr
          ⟨hl.ne',hpt⟩)
  · refine ⟨{2*k+1},by rw [Finset.card_singleton]; omega,?_,?_,?_,?_⟩
    · exact (Finset.card_filter_le _ _).trans (by simp)
    · intro p hp
      rw [Finset.mem_singleton.mp hp]
      exact ⟨hpr,by omega⟩
    · exact Finset.disjoint_left.mpr fun p hp h =>
        (show 2*k+1 ∉ a ∪ t from by simp [hnot,hhit]) (Finset.mem_singleton.mp hp ▸ h)
    · rw [Finset.prod_singleton]
      exact self_weight k

private lemma joined_capacity {a v t : Finset ℕ} {L m C : ℕ} (hl : L ≤ m)
    (ha : a.card ≤ 2) (hv : v.card ≤ C) (hv1 : (v.filter (· ≤ 2*m^2)).card ≤ 1)
    (ht : ∀ p ∈ t, p.Prime ∧ 2*m^2 < p)
    (htall : ∀ i : ℕ, (t.filter (· ≤ 2*(m^2)^(2^(i+1)))).card ≤ 3+i*(C+2)) :
    ∀ i : ℕ, ((v ∪ (a ∪ t)).filter (· ≤ 2*L^(2^(i+1)))).card ≤ 3+i*(C+2) := by
  have hem : t.filter (· ≤ 2*m^2) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun p hp => (ht p hp).2.not_ge
  have mono (i : ℕ) :
      ((v ∪ (a ∪ t)).filter (· ≤ 2*L^i)).card ≤
      ((v ∪ (a ∪ t)).filter (· ≤ 2*m^i)).card := by
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hh,hp'⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr
      ⟨hh,hp'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _))⟩
  intro i
  apply (mono (2^(i+1))).trans
  rw [Finset.filter_union,Finset.filter_union]
  cases i with
  | zero =>
    rw [show (2:ℕ)^(0+1) = 2 from rfl,hem,Finset.union_empty,zero_mul,add_zero]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add hv1 ((Finset.card_filter_le _ _).trans ha))
  | succ i =>
    have hx : m^(2^(i.succ+1)) = (m^2)^(2^(i+1)) := by
      rw [pow_succ' 2 i.succ,pow_mul]
    rw [hx]
    have hh := htall i
    have hb := (Finset.card_union_le _ _).trans
      (Nat.add_le_add ((Finset.card_filter_le v (· ≤ 2*(m^2)^(2^(i+1)))).trans hv)
        ((Finset.card_union_le _ _).trans
          (Nat.add_le_add ((Finset.card_filter_le a (· ≤ 2*(m^2)^(2^(i+1)))).trans ha) hh)))
    refine hb.trans ?_
    rw [Nat.succ_mul]
    omega

private lemma descent {N C : ℕ} (hC : 2 ≤ C) (hN : 2 ≤ N)
    (init : ∀ m : ℕ, N ≤ m → ¬(2*m+1).Prime →
    ∃ a : Finset ℕ, a.card ≤ 2 ∧
      (∀ p ∈ a, p.Prime ∧ 2*m < p ∧ p ≤ 2*m^2) ∧
      let A := (m+1) * ∏ p ∈ a, (p-1)
      let B := m * ∏ p ∈ a, (p+1)
      B < A ∧ (A-B) ∣ B ∧
      let k := B/(A-B)
      m ≤ k ∧ k < m^4 ∧ (2*k+1).Prime ∧ 2*k+1 ∉ a)
    (fixup : ∀ k : ℕ, N ≤ k → (2*k+1).Prime →
    ∀ b : Finset ℕ, (∀ i : ℕ, (b.filter (· ≤ 2*k^(2^(i+1)))).card ≤ C+4+i*(C+2)) →
      ∃ s : Finset ℕ, s.card ≤ C ∧ Disjoint s b ∧
        (∀ p ∈ s, p.Prime ∧ 2*k+1 < p) ∧
        (k+1) * (∏ p ∈ s, (p-1)) = k * (∏ p ∈ s, (p+1)))
    (d b L : ℕ) (hL : N ≤ L) (hb : 0 < b) (h : L*d < b+d) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 2*L < p) ∧
      (∀ i : ℕ, (s.filter (· ≤ 2*L^(2^(i+1)))).card ≤ 3+i*(C+2)) ∧
      (∏ p ∈ s, ((p:ℚ)+1)/(p-1)) = (↑(b+d:ℕ):ℚ)/(b:ℚ) := by
  induction d using Nat.strong_induction_on generalizing b L with
  | h d ih =>
    by_cases hz : d = 0
    · subst d
      exact ⟨∅,by simp [hb.ne']⟩
    obtain ⟨m,e,hm,hm0,he,hq,eq⟩ := one_descent hb (Nat.pos_of_ne_zero hz) h
    have hm2 : m ≤ m^2 := le_self_pow₀ hm0 (by decide)
    obtain ⟨t,ht,htall,ht'⟩ :=
      ih e he (b*(m+1)) (m^2) (hL.trans (hm.trans hm2)) (by positivity) hq
    obtain ⟨a,k,ha,hs,hk,hk',hpr,hnot,hval⟩ :=
      get_factors (hN.trans (hL.trans hm)) (init m (hL.trans hm))
    obtain ⟨v,hv,hv1,hvp,hd,heq⟩ := repair hC (hN.trans (hL.trans hm)) hs hk hk' hpr hnot
      ht htall (fixup k (hL.trans (hm.trans hk)) hpr)
    have hat : Disjoint a t :=
      Finset.disjoint_left.mpr fun p hp hpt => (ht p hpt).2.not_ge (hs p hp).2.2
    have hbound := joined_capacity (C := C) hm ha hv hv1 ht htall
    refine ⟨v ∪ (a ∪ t), ?_, hbound,?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · obtain ⟨hpp,hlo⟩ := hvp p hp
        exact ⟨hpp,by omega⟩
      rcases Finset.mem_union.mp hp with hp | hp
      · obtain ⟨hpp,hlo,_⟩ := hs p hp
        exact ⟨hpp,by omega⟩
      · obtain ⟨hpp,hlo⟩ := ht p hp
        exact ⟨hpp,by omega⟩
    · rw [Finset.prod_union hd,Finset.prod_union hat,heq,ht',eq,← hval]
      ring

-- A finite divisor test with at most two preliminary primes. The last
-- prime may be well beyond the square of the index.
def H1 : Prop :=
  ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ¬(2*m+1).Prime →
    (∀ d e : ℕ, 0 < d → d < e → d*e = m*(m+1) →
      (2*(m+d)+1).Prime → ¬(2*(m+e)+1).Prime) →
    ∃ a : Finset ℕ, a.card ≤ 2 ∧
      (∀ p ∈ a, p.Prime ∧ 2*m < p ∧ p ≤ 2*m^2) ∧
      let A := (m+1) * ∏ p ∈ a, (p-1)
      let B := m * ∏ p ∈ a, (p+1)
      B < A ∧ (A-B) ∣ B ∧
      let k := B/(A-B)
      m ≤ k ∧ k < m^4 ∧ (2*k+1).Prime ∧ 2*k+1 ∉ a

-- Replace a large prime weight avoiding a sparse forbidden set.
-- At most C+4 are forbidden through the first cutoff. After that,
-- squaring the index cutoff increases the allowance by C+2.
def H2 : Prop :=
  ∃ N C : ℕ, 2 ≤ C ∧ ∀ k : ℕ, N ≤ k → (2*k+1).Prime →
    ∀ b : Finset ℕ, (∀ p ∈ b, p.Prime ∧ 2*k+1 < p ∧ p ≤ k^(2^C)) →
      (∀ i : ℕ, i < C → (b.filter (· ≤ 2*k^(2^(i+1)))).card ≤ C+4+i*(C+2)) →
      (∀ d e : ℕ, 0 < d → d < e → d*e = k*(k+1) →
        (2*(k+d)+1).Prime → (2*(k+e)+1).Prime → 2*(k+d)+1 ∈ b ∨ 2*(k+e)+1 ∈ b) →
      ∃ s : Finset ℕ, s.card ≤ C ∧ Disjoint s b ∧
        (∀ p ∈ s, p.Prime ∧ 2*k+1 < p) ∧
        (k+1) * (∏ p ∈ s, (p-1)) = k * (∏ p ∈ s, (p+1))

theorem main : H1 → H2 → OMA.R_mo_476578_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,C,hC,hB⟩ x hx
  let N := max (4*C) (max A B)
  have hC4 : 4*C ≤ N := le_max_left _ _
  have hN4 : 4 ≤ N := by omega
  have hN : 2 ≤ N := by omega
  have hAN : A ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hBN : B ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  refine harvest hN ?_ hx
  intro d b L hL hb hh
  obtain ⟨s,hs,_,eq⟩ := descent hC hN (fun m hm hp => by
    by_cases h : ∀ d e : ℕ, 0 < d → d < e → d*e = m*(m+1) →
        (2*(m+d)+1).Prime → ¬(2*(m+e)+1).Prime
    · exact hA m (hAN.trans hm) hp h
    push Not at h
    obtain ⟨d,e,hd,he,hde,p,q⟩ := h
    exact pair_case (hN4.trans hm) hd he hde p q)
    (fun k hk hpk => finite_to_sparse hC (hC4.trans hk) (hB k (hBN.trans hk) hpk)) d b L hL hb hh
  exact ⟨s,hs,eq⟩
end OMA.R_mo_476578_R1_H2_R1
