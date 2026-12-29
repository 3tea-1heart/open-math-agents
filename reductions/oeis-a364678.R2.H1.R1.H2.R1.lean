import OMAReductions.R_oeis_a364678_R2_H1_R1

-- Reduction oeis-a364678.R2.H1.R1.H2.R1
-- Source: https://oeis.org/A364678 (Brian Kehrig), A023193
-- Credit: Sudharsan Rajendiran for the statement and @josephabickel for the step.
-- Credit: @Hiphex for the sparse residue and totient arguments adapted below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a364678.R2.lean
-- Credit: @kumagi for this reduction.

namespace OMA.R_oeis_a364678_R2_H1_R1_H2_R1
open Finset OMA.S_oeis_a364678
open scoped Classical

lemma lower {n : ℕ} {S : Finset ℕ} (hs : S ⊆ Ioo 0 n)
    (hc : ∀ x ∈ S, Nat.Coprime x n) (ha : Admissible S) : S.card ≤ a n := by
  unfold a
  apply le_csSup
  · refine ⟨(Ioo 0 n).card, ?_⟩
    rintro m ⟨T,ht,_,_,rfl⟩
    exact card_le_card ht
  exact ⟨S,hs,hc,ha,rfl⟩

lemma optimum (n : ℕ) : ∃ S : Finset ℕ, S ⊆ Ioo 0 n ∧
    (∀ x ∈ S, Nat.Coprime x n) ∧ Admissible S ∧ S.card=a n := by
  let U : Set ℕ := {m | ∃ T : Finset ℕ, T ⊆ Ioo 0 n ∧
    (∀ x ∈ T, Nat.Coprime x n) ∧ Admissible T ∧ T.card=m}
  have hne : U.Nonempty := by
    refine ⟨0,∅,empty_subset _,by simp,?_,card_empty⟩
    intro p hp
    exact ⟨0,hp.pos,by simp⟩
  have hbdd : BddAbove U := ⟨(Ioo 0 n).card,by
    rintro m ⟨T,ht,_,_,rfl⟩
    exact card_le_card ht⟩
  exact Nat.sSup_mem hne hbdd

/-- Only the first occurrences of 2 and 3 cost a constant in
the cubic estimate. All larger primes satisfy p³ ≤ (p−1)⁴. -/
lemma phi_cube (n : ℕ) :
    16*n^3 ≤ (if 2 ∣ n then 8 else 1)*(if 3 ∣ n then 27 else 16)*n.totient^4 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 1
    · interval_cases n <;> decide
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    obtain ⟨m,hm⟩ := (show p ∣ n from Nat.minFac_dvd n)
    have hm0 : 0 < m := by
      by_contra! h
      simp [show m=0 by omega] at hm
      omega
    have hm' : m < n := by
      have := Nat.mul_le_mul_right m hp.two_le
      omega
    have hi := ih m hm'
    have ht (r : ℕ) (hr : r.Prime) (h : p ≠ r) : r ∣ p*m ↔ r ∣ m := by
      rw [hr.dvd_mul]
      exact or_iff_right (fun hh => h ((Nat.dvd_prime hp).mp hh |>.resolve_left hr.ne_one).symm)
    rw [hm,mul_pow]
    by_cases hpm : p ∣ m
    · have he (r : ℕ) (hr : r.Prime) : r ∣ p*m ↔ r ∣ m := by
        rw [hr.dvd_mul]
        exact ⟨fun h => h.elim (fun hd => hd.trans hpm) id,Or.inr⟩
      rw [Nat.totient_mul_of_prime_of_dvd hp hpm,if_congr (he 2 Nat.prime_two) rfl rfl,
        if_congr (he 3 Nat.prime_three) rfl rfl,mul_pow]
      have hpow : p^3 ≤ p^4 := Nat.pow_le_pow_right hp.pos (by decide)
      simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul hpow hi
    rw [Nat.totient_mul_of_prime_of_not_dvd hp hpm,mul_pow]
    by_cases h2 : p=2
    · have hh := ht 3 Nat.prime_three (by omega)
      rw [h2] at hh hpm ⊢
      simp only [if_pos (dvd_mul_right 2 m),if_congr hh rfl rfl]
      simp only [if_neg hpm] at hi
      simpa only [show (2:ℕ)-1=1 by decide,one_pow,one_mul,show (2:ℕ)^3=8 by decide,
        mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_left 8 hi
    rw [if_congr (ht 2 Nat.prime_two h2) rfl rfl]
    by_cases h3 : p=3
    · rw [h3] at hpm ⊢
      rw [if_pos (dvd_mul_right 3 m)]
      rw [if_neg hpm] at hi
      simpa only [show (3:ℕ)^3=27 by decide,show ((3:ℕ)-1)^4=16 by decide,
        mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_left 27 hi
    rw [if_congr (ht 3 Nat.prime_three h3) rfl rfl]
    have h4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
    have hp5 : 5 ≤ p := by have := hp.two_le; omega
    have hpow : p^3 ≤ (p-1)^4 := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hp5
      rw [hk,show 5+k-1=4+k by omega]
      nlinarith [Nat.zero_le (k^4),Nat.zero_le (k^3)]
    simpa only [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul hpow hi

/-- Discard a smallest residue class. -/
lemma discard (C : Finset ℕ) (p : ℕ) (hp : 0 < p) :
    ∃ S ⊆ C, (p-1)*C.card ≤ p*S.card ∧ ∃ r < p, ∀ x ∈ S, x%p ≠ r := by
  have hh : C.card < (range p).card*(C.card/p+1) := by
    rw [card_range,mul_add,mul_one]
    have := Nat.mod_add_div C.card p
    have := Nat.mod_lt C.card hp
    omega
  obtain ⟨r,hr,hsmall⟩ := exists_card_fiber_lt_of_card_lt_mul
    (f := fun x : ℕ => x%p) hh
  let E := C.filter fun x => x%p=r
  let S := C \ E
  have hES : E ⊆ C := filter_subset _ _
  have hpart : S.card+E.card=C.card := card_sdiff_add_card_eq_card hES
  have hE : p*E.card ≤ C.card := (Nat.mul_le_mul_left p (show E.card≤C.card/p by
    change E.card < C.card/p+1 at hsmall
    omega)).trans (Nat.mul_div_le _ _)
  have hm : p*S.card+p*E.card=p*C.card := by rw [← mul_add,hpart]
  refine ⟨S,sdiff_subset,?_,r,mem_range.mp hr,?_⟩
  · rw [Nat.sub_mul,one_mul]
    omega
  intro x hx heq
  exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,heq⟩)

/-- The loss from odd primes telescopes after squaring. -/
lemma thin_square (C : Finset ℕ) (t : ℕ) (ht : 1 ≤ t) :
    ∃ S ⊆ C, C.card^2 ≤ 4*(2*((t-1)/2)+1)*S.card^2 ∧
      ∀ q : ℕ, q.Prime → q ≤ t → ∃ r < q, ∀ x ∈ S, x%q ≠ r := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht2 : t ≤ 1
    · obtain ⟨S,hS,hc,hr⟩ := discard C 2 (by decide)
      have hh : C.card ≤ 2*S.card := by simpa using hc
      refine ⟨S,hS,?_,?_⟩
      · have h := Nat.pow_le_pow_left hh 2
        rw [show 2*((t+1-1)/2)+1=1 by omega]
        nlinarith
      intro q hq hle
      have heq : q=2 := by have := hq.two_le; omega
      rwa [heq]
    obtain ⟨T,hT,hc,hr⟩ := ih (by omega)
    by_cases hp : Nat.Prime (t+1)
    · obtain ⟨S,hS,hs,hnew⟩ := discard T (t+1) (by omega)
      refine ⟨S,hS.trans hT,?_,?_⟩
      · have ho := hp.eq_two_or_odd.resolve_left (by omega)
        rw [show 2*((t-1)/2)+1=t-1 by omega] at hc
        rw [show 2*((t+1-1)/2)+1=t+1 by omega]
        rw [Nat.add_sub_cancel] at hs
        have hmul : (t-1)*(t+1) ≤ t^2 := by
          obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ t)
          rw [hk,show 1+k-1=k by omega]
          nlinarith
        apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < t+1)
        calc
          _ ≤ (t+1)*(4*(t-1)*T.card^2) := Nat.mul_le_mul_left _ hc
          _ = 4*((t-1)*(t+1))*T.card^2 := by ring
          _ ≤ 4*t^2*T.card^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmul)
          _ = 4*(t*T.card)^2 := by ring
          _ ≤ 4*((t+1)*S.card)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 2)
          _ = _ := by ring
      intro q hq hle
      rcases Nat.eq_or_lt_of_le hle with rfl|hlt
      · exact hnew
      obtain ⟨r,hlt',hh⟩ := hr q hq (by omega)
      exact ⟨r,hlt',fun x hx => hh x (hS hx)⟩
    refine ⟨T,hT,hc.trans (Nat.mul_le_mul_right _ (by omega)),?_⟩
    intro q hq hl
    exact hr q hq (by have : q ≠ t+1 := by rintro rfl; contradiction
                      omega)

lemma admissible_small (S : Finset ℕ) (u : ℕ) (hs : S.card ≤ u)
    (h : ∀ q : ℕ, q.Prime → q ≤ u → ∃ r < q, ∀ x ∈ S, x%q ≠ r) :
    Admissible S := by
  intro q hq
  by_cases hl : q ≤ u
  · exact h q hq hl
  have hlt : (S.image fun x => x%q).card < (range q).card := by
    rw [card_range]
    exact card_image_le.trans_lt (by omega)
  obtain ⟨r,hr,hn⟩ := exists_mem_notMem_of_card_lt_card hlt
  exact ⟨r,mem_range.mp hr,fun x hx he => hn (mem_image.mpr ⟨x,hx,he⟩)⟩

lemma phi_upper (n m : ℕ) (hn : 1 < n) (h : a n ≤ m) :
    n.totient^2 ≤ 4*(m+1)*m^2 := by
  let C := (range n).filter (fun x => n.Coprime x)
  obtain ⟨T,hT,hl,hr⟩ := thin_square C (m+1) (by omega)
  have ht : T.card ≤ m := by
    by_contra! hm
    obtain ⟨S,hS,hc⟩ := exists_subset_card_eq (show m+1 ≤ T.card by omega)
    have had : Admissible S := by
      apply admissible_small S (m+1) hc.le
      intro q hq hle
      obtain ⟨r,hlt,hh⟩ := hr q hq hle
      exact ⟨r,hlt,fun x hx => hh x (hS hx)⟩
    have hs : S ⊆ Ioo 0 n := by
      intro x hx
      have hi := mem_filter.mp (hT (hS hx))
      have h0 : 0 < x := by
        by_contra! h
        have : x=0 := by omega
        simp [this,Nat.Coprime] at hi
        omega
      exact mem_Ioo.mpr ⟨h0,mem_range.mp hi.1⟩
    have := lower hs (fun x hx => (mem_filter.mp (hT (hS hx))).2.symm) had
    omega
  rw [Nat.totient_eq_card_coprime]
  exact hl.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left ht 2))

/-- A quadratic search window, improving the quartic bound. -/
theorem quadratic {n m : ℕ} (hn : 1 < n) (h : a n ≤ m) : n ≤ 6*m*(m+1) := by
  have hc := phi_cube n
  have h1 : (if 2 ∣ n then 8 else 1)*(if 3 ∣ n then 27 else 16) ≤ (216:ℕ) := by
    split_ifs <;> decide
  have h2 := phi_upper n m hn h
  have h3 : 16*n^3 ≤ 16*(6*m*(m+1))^3 := by
    calc
      _ ≤ 216*(n.totient^2)^2 := hc.trans (by rw [← pow_mul]; exact Nat.mul_le_mul_right _ h1)
      _ ≤ 216*(4*(m+1)*m^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 2)
      _ = (3456*m^3*(m+1)^2)*m := by ring
      _ ≤ (3456*m^3*(m+1)^2)*(m+1) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hh := Nat.le_of_mul_le_mul_left h3 (by decide : 0 < 16)
  exact le_of_not_gt (fun hgt => (Nat.pow_lt_pow_left hgt (by decide : 3 ≠ 0)).not_ge hh)

/-- One common shift avoids all the small primes. -/
lemma simultaneous (S : Finset ℕ) (ha : Admissible S) (t : ℕ) :
    ∃ b : ℕ, ∀ p : ℕ, p.Prime → p ≤ t → ∀ x ∈ S, ¬ p ∣ b+x := by
  induction t with
  | zero =>
    exact ⟨0,fun p hp hl => by have := hp.two_le; omega⟩
  | succ t ih =>
    obtain ⟨b,hb⟩ := ih
    by_cases h : (t+1).Prime
    · let q := t+1
      obtain ⟨r,hr,hn⟩ := ha q h
      obtain ⟨c,hc,hc'⟩ := Nat.chineseRemainder
        (h.coprime_factorial_of_lt (Nat.lt_succ_self t)).symm b (q-r)
      refine ⟨c,?_⟩
      intro p hp hl x hx hd
      by_cases hle : p ≤ t
      · exact hb p hp hle x hx (((hc.add_right x).dvd_iff (hp.dvd_factorial.mpr hle)).mp hd)
      have heq : p=q := by unfold q; omega
      subst p
      have hh := ((hc'.add_right x).dvd_iff (dvd_refl q)).mp hd
      have hh' : q ∣ q-r+r := by rw [Nat.sub_add_cancel hr.le]
      have he := (Nat.modEq_zero_iff_dvd.mpr hh).trans (Nat.modEq_zero_iff_dvd.mpr hh').symm
      have hv : x%q=r%q := Nat.ModEq.add_left_cancel' (q-r) he
      exact hn x hx (hv.trans (Nat.mod_eq_of_lt hr))
    refine ⟨b,?_⟩
    intro p hp hl
    have hne : p ≠ t+1 := by rintro rfl; contradiction
    exact hb p hp (by omega)

/-- The maximum cardinality in the finite gcd test, truncated at t,
coincides with the actual capacity truncated at t. -/
theorem shift_test (n t k : ℕ) (hk : k ≤ t) :
    k ≤ a n ↔ ∃ b < t.factorial,
      k ≤ ((Ioo 0 n).filter fun x : ℕ => x.Coprime n ∧ (b+x).Coprime t.factorial).card := by
  constructor
  · intro h
    obtain ⟨S,hs,hc,ha,hcard⟩ := optimum n
    obtain ⟨b,hb⟩ := simultaneous S ha t
    refine ⟨b%t.factorial,Nat.mod_lt _ (Nat.factorial_pos t),?_⟩
    apply (h.trans hcard.ge).trans
    apply card_le_card
    intro x hx
    refine mem_filter.mpr ⟨hs hx,hc x hx,?_⟩
    apply Nat.coprime_of_dvd
    intro p hp hd hd'
    have hmod : b%t.factorial ≡ b [MOD t.factorial] := by simp [Nat.ModEq]
    exact hb p hp (hp.dvd_factorial.mp hd') x hx (((hmod.add_right x).dvd_iff hd').mp hd)
  rintro ⟨b,_,h⟩
  obtain ⟨S,hS,he⟩ := exists_subset_card_eq h
  have hs (x : ℕ) (hx : x ∈ S) := mem_filter.mp (hS hx)
  rw [← he]
  refine lower (fun x hx => (hs x hx).1) (fun x hx => (hs x hx).2.1) ?_
  apply admissible_small S t (he.le.trans hk)
  intro p hp hl
  let r := (p-b%p)%p
  refine ⟨r,Nat.mod_lt _ hp.pos,?_⟩
  intro x hx hxr
  have hd : p ∣ b+x := by
    have h' : x ≡ p-b%p [MOD p] := hxr
    have hb : b ≡ b%p [MOD p] := by simp [Nat.ModEq]
    apply ((hb.add h').dvd_iff (dvd_refl p)).mpr
    rw [Nat.add_sub_of_le (Nat.mod_lt b hp.pos).le]
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes (hs x hx).2.2 hd (hp.dvd_factorial.mpr hl))

/-- An equality test using only one finite list of gcd counts. -/
theorem exact_test (n m : ℕ) :
    let Q := (m+1).factorial
    let f := fun b : ℕ => ((Ioo 0 n).filter fun x : ℕ =>
      x.Coprime n ∧ (b+x).Coprime Q).card
    a n = m ↔ (∃ b < Q, f b = m) ∧ (∀ b < Q, f b ≤ m) := by
  intro Q f
  have hl : m ≤ a n ↔ ∃ b < Q, m ≤ f b := shift_test n (m+1) m (by omega)
  have hu : m+1 ≤ a n ↔ ∃ b < Q, m+1 ≤ f b := shift_test n (m+1) (m+1) le_rfl
  constructor
  · intro h
    have hmax (b : ℕ) (hb : b < Q) : f b ≤ m := by
      by_contra! h'
      have := hu.mpr ⟨b,hb,h'⟩
      omega
    obtain ⟨b,hb,hb'⟩ := hl.mp h.ge
    exact ⟨⟨b,hb,le_antisymm (hmax b hb) hb'⟩,hmax⟩
  rintro ⟨⟨b,hb,he⟩,hmax⟩
  have hlow := hl.mpr ⟨b,hb,he.ge⟩
  by_contra! h
  obtain ⟨c,hc,hc'⟩ := hu.mp (by omega)
  have := hmax c hc
  omega


lemma up_to_prime (n p : ℕ) (h : n ≤ p) (hp : p.Prime) : a n ≤ a p := by
  obtain ⟨S,hs,_,ha,he⟩ := optimum n
  rw [← he]
  have hsub : S ⊆ Ioo 0 p := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_Ioo.mp (hs hx)
    exact mem_Ioo.mpr ⟨h1,h2.trans_le h⟩
  apply lower hsub _ ha
  intro x hx
  obtain ⟨h1,h2⟩ := mem_Ioo.mp (hsub hx)
  exact (Nat.coprime_of_lt_prime h1.ne' h2 hp).symm

/-- At most half of the extra positions can occur. -/
theorem jump_bound (p q : ℕ) (hp : p.Prime) (hpq : p < q) :
    a q ≤ a p + (q-p+1)/2 := by
  obtain ⟨S,hs,_,ha,he⟩ := optimum q
  let T := S.filter fun x => x < p
  have ht := (show T ⊆ S from filter_subset _ _)
  have hT : T.card ≤ a p := by
    apply lower
    · intro x hx
      exact mem_Ioo.mpr ⟨(mem_Ioo.mp (hs (ht hx))).1,(mem_filter.mp hx).2⟩
    · intro x hx
      exact (Nat.coprime_of_lt_prime (mem_Ioo.mp (hs (ht hx))).1.ne'
        (mem_filter.mp hx).2 hp).symm
    intro r hr
    obtain ⟨b,hb,hh⟩ := ha r hr
    exact ⟨b,hb,fun x hx => hh x (ht hx)⟩
  have hpart := card_sdiff_add_card_eq_card ht
  obtain ⟨r,hr,hmiss⟩ := ha 2 Nat.prime_two
  have hb (x : ℕ) (hx : x ∈ S \ T) : p ≤ x ∧ x < q ∧ x%2 ≠ r := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
    exact ⟨le_of_not_gt fun h => h2 (mem_filter.mpr ⟨h1,h⟩),
      (mem_Ioo.mp (hs h1)).2,hmiss x h1⟩
  have hrest : (S \ T).card ≤ (range ((q-p+1)/2)).card := by
    apply card_le_card_of_injOn (fun x => (x-p)/2)
    · intro x hx
      have := hb x hx
      apply mem_range.mpr
      change (x-p)/2 < (q-p+1)/2
      omega
    intro x hx y hy heq
    have := hb x hx
    have := hb y hy
    change (x-p)/2 = (y-p)/2 at heq
    omega
  rw [card_range] at hrest
  omega

lemma first_value : a 2 = 1 := by
  have hl : ({1} : Finset ℕ).card ≤ a 2 := by
    apply lower
    · simp
    · simp
    intro q hq
    have := hq.two_le
    refine ⟨0,hq.pos,?_⟩
    simp [Nat.mod_eq_of_lt (by omega : 1 < q)]
  obtain ⟨S,hs,_,_,he⟩ := optimum 2
  have hu := card_le_card hs
  rw [Nat.card_Ioo] at hu
  rw [card_singleton] at hl
  omega

/-- Every positive value not already seen at a prime is skipped by
a bounded pair of consecutive prime moduli. -/
theorem bracket (m : ℕ) (hm : 0 < m) (h : ¬ ∃ p : ℕ, p.Prime ∧ a p = m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ 2*p ∧ p ≤ 6*m^2 ∧
      (∀ r : ℕ, p < r → r < q → ¬ r.Prime) ∧
      a p < m ∧ m < a q ∧ a q ≤ a p + (q-p+1)/2 := by
  have hex : ∃ q : ℕ, q.Prime ∧ m < a q := by
    obtain ⟨q,hq,hpr⟩ := Nat.exists_infinite_primes (6*m*(m+1)+1)
    exact ⟨q,hpr,lt_of_not_ge fun hh => by have := quadratic hpr.one_lt hh; omega⟩
  let q := Nat.find hex
  obtain ⟨hq,hmq⟩ := (show q.Prime ∧ m < a q from Nat.find_spec hex)
  have h2 : 2 < q := by
    have := hq.two_le
    have hh : q ≠ 2 := fun e => by rw [e,first_value] at hmq; omega
    omega
  let p := Nat.findGreatest Nat.Prime (q-1)
  have hp : p.Prime := Nat.findGreatest_spec (by omega : 2 ≤ q-1) Nat.prime_two
  have hpq : p < q := by have : p ≤ q-1 := Nat.findGreatest_le _; omega
  have gap (r : ℕ) (hl : p < r) (hu : r < q) : ¬ r.Prime :=
    Nat.findGreatest_is_greatest hl (by omega)
  have hu : q ≤ 2*p := by
    obtain ⟨r,hr,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
    exact (le_of_not_gt (fun h => gap r hl h hr)).trans hu
  have hpm : a p < m := by
    have hn : ¬ m < a p := fun hh => Nat.find_min hex hpq ⟨hp,hh⟩
    have he : a p ≠ m := fun e => h ⟨p,hp,e⟩
    omega
  have hbound := quadratic hp.one_lt (show a p ≤ m-1 by omega)
  rw [Nat.sub_add_cancel hm] at hbound
  have hb : p ≤ 6*m^2 := hbound.trans (by rw [sq,← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega))
  exact ⟨p,q,hp,hq,hpq,hu,hb,gap,hpm,hmq,jump_bound p q hp hpq⟩

/-- Recover the value immediately below the upper endpoint of a jump. -/
def H1 : Prop := ∀ m p q : ℕ, 0 < m → p.Prime → q.Prime →
  p < q → q ≤ 2*p → p ≤ 6*m^2 → (∀ r : ℕ, p < r → r < q → ¬ r.Prime) →
  a p < m → a q = m+1 → 3 ≤ q-p →
  let Q := (m+1).factorial
  let f := fun n b : ℕ => ((Ioo 0 n).filter fun x : ℕ =>
    x.Coprime n ∧ (b+x).Coprime Q).card
  ∃ n ∈ Ioc p (6*m*(m+1)), ¬ n.Prime ∧
    (∃ b < Q, f n b = m) ∧ (∀ b < Q, f n b ≤ m)

/-- Recover the interior values of jumps skipping at least two values. -/
def H2 : Prop := ∀ m p q : ℕ, 0 < m → p.Prime → q.Prime →
  p < q → q ≤ 2*p → p ≤ 6*m^2 → (∀ r : ℕ, p < r → r < q → ¬ r.Prime) →
  a p < m → m+2 ≤ a q → 5 ≤ q-p →
  let Q := (m+1).factorial
  let f := fun n b : ℕ => ((Ioo 0 n).filter fun x : ℕ =>
    x.Coprime n ∧ (b+x).Coprime Q).card
  ∃ n ∈ Ioc p (6*m*(m+1)), ¬ n.Prime ∧
    (∃ b < Q, f n b = m) ∧ (∀ b < Q, f n b ≤ m)

/-- A prime crossing forces every possible witness to be composite
and to lie strictly to the right of the lower endpoint. -/
lemma locate (n m p q : ℕ) (hp : p.Prime) (_hq : q.Prime)
    (hgap : ∀ r : ℕ, p < r → r < q → ¬ r.Prime)
    (hl : a p < m) (hu : m < a q) (he : a n = m) :
    n ∈ Ioc p (6*m*(m+1)) ∧ ¬ n.Prime := by
  have hpn : p < n := by
    by_contra! h
    have := up_to_prime n p h hp
    omega
  refine ⟨mem_Ioc.mpr ⟨hpn,quadratic (hp.one_lt.trans hpn) he.le⟩,?_⟩
  intro hn
  have hqn : q ≤ n := le_of_not_gt fun h => hgap n hpn h hn
  have := up_to_prime q n hqn hn
  omega

theorem main : H1 → H2 → OMA.R_oeis_a364678_R2_H1_R1.H2 := by
  intro h1 h2 m hm
  have hout (n : ℕ) (hn : 1 ≤ n) (he : a n = m) :
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ 2*(m+1)^4 ∧ a n = m :=
    ⟨n,hn,OMA.R_oeis_a364678_R2.bounded_value he.le,he⟩
  by_cases h : ∃ p : ℕ, p.Prime ∧ a p = m
  · obtain ⟨p,hp,he⟩ := h
    exact hout p hp.pos he
  obtain ⟨p,q,hp,hq,hpq,h2p,h7,hgap,hl,hu,hb⟩ := bracket m hm h
  by_cases ht : a q = m+1
  · obtain ⟨n,hn,_,htest⟩ := h1 m p q hm hp hq hpq h2p h7 hgap hl ht (by omega)
    exact hout n (by have := (mem_Ioc.mp hn).1; omega) ((exact_test n m).mpr htest)
  obtain ⟨n,hn,_,htest⟩ := h2 m p q hm hp hq hpq h2p h7 hgap hl (by omega) (by omega)
  exact hout n (by have := (mem_Ioc.mp hn).1; omega) ((exact_test n m).mpr htest)

/-- Neither of the two finite recovery statements adds a conjecture. -/
theorem equivalence :
    (H1 ∧ H2) ↔ (∀ m : ℕ, 0 < m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) := by
  constructor
  · rintro ⟨h1,h2⟩ m hm
    obtain ⟨n,hn,_,he⟩ := main h1 h2 m hm
    exact ⟨n,hn,he⟩
  intro hall
  constructor <;> intro m p q hm hp hq _ _ _ hgap hl hu _ <;>
    obtain ⟨n,_,he⟩ := hall m hm <;>
    obtain ⟨hn,hc⟩ := locate n m p q hp hq hgap hl (by omega) he <;>
    exact ⟨n,hn,hc,(exact_test n m).mp he⟩

end OMA.R_oeis_a364678_R2_H1_R1_H2_R1
