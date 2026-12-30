import OMAReductions.R_oeis_a067843_R1

-- Reduction oeis-a067843.R1.H1.R3 of step oeis-a067843.R1.H1
-- Credit: @kumagi

namespace OMA.R_oeis_a067843_R1_H1_R3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a067843.R1.H1.R2.H2.R1.H1.R1.lean
-- Credit: @dchaplinsky for the pivot certificates and comparison proof,
-- adapted here to bound arbitrary subsets with one reserved cutoff factor.
-- Credit: @MarvinRem for the original structure argument, adapted below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a067843.R1.H1.R1.lean
-- The Euler comparison adapts half_certificate and the residue exclusion.
-- Credit: @para1lel, building on @ordinarybob (#141272), @jiyongparkphysics
-- (#249145), @Aeronix-Liu (#221307), and @MarvinRem (#111625).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ad4697d61a9675493aed53de74028e88f27709bf/reductions/oeis-a067843.R1.H1.R1.H2.R1.lean
-- Totient product identity by @MBimrose.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a067843.R1.H1.R2.lean#L279-L297 (via LTS Wiki)

open Finset

/-!
Put N = 2q − 3 and k = ω(N). A solution would have N = 2φ(N)+3.
The earlier finite recursion multiplies the current product by at most
twice that product times the number of remaining factors at each step.
Here we instead collect a nonempty block of factors whenever the
remaining Euler product has a specified deficit. This gives a bound
with a constant base independent of k. Applying a certified margin for
the smallest factors removes more than 32000 doublings from the bound.
The final two tests preserve the original primality condition on q.
-/

lemma split_small (t : ℕ) (S : Finset ℕ) (h : t ≤ S.card) :
    ∃ T ⊆ S, T.card = t ∧ ∀ p ∈ T, ∀ q ∈ S \ T, p ≤ q := by
  induction t generalizing S with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp⟩
  | succ t ih =>
    have hs := card_pos.mp (show 0 < S.card by omega)
    let x := S.min' hs
    have hx : x ∈ S := min'_mem S hs
    obtain ⟨T,hT,ht,hle⟩ := ih (S.erase x) (by rw [card_erase_of_mem hx]; omega)
    have hn : x ∉ T := fun he => (mem_erase.mp (hT he)).1 rfl
    refine ⟨insert x T,insert_subset hx (hT.trans (erase_subset _ _)),by rw [card_insert_of_notMem hn,ht],?_⟩
    intro p hp q hq
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hq
    rcases mem_insert.mp hp with rfl | he
    · exact min'_le _ q h1
    exact hle p he q (mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun e => h2 (mem_insert.mpr (.inl e)),h1⟩,
      fun e => h2 (mem_insert_of_mem e)⟩)

/-- If every j-th entry exceeds K times 2^j, then the total
reciprocal mass cannot pay for a deficit of 1/K. -/
lemma pack (S : Finset ℕ) (K : ℕ) (hk : 1 ≤ K)
    (h : (∏ p ∈ S, (1 - (p:ℚ)⁻¹)) ≤ 1 - (K:ℚ)⁻¹) :
    ∃ U ⊆ S, U.Nonempty ∧ ∀ p ∈ U, p ≤ K * 2^U.card := by
  induction S using Finset.strongInductionOn generalizing K with
  | _ S ih =>
    have hK : (1:ℚ) ≤ K := by exact_mod_cast hk
    have hk' : (0:ℚ) < K := by linarith
    have hs : S.Nonempty := by
      by_contra! he
      simp [he] at h
      linarith [inv_pos.mpr hk']
    let p := S.min' hs
    have hp : p ∈ S := min'_mem _ hs
    by_cases ha : p ≤ K*2
    · exact ⟨{p},singleton_subset_iff.mpr hp,singleton_nonempty _,by simpa using ha⟩
    let R := S.erase p
    have hR : (∏ q ∈ R, (1 - (q:ℚ)⁻¹)) ≤ 1 - (↑(K*2) : ℚ)⁻¹ := by
      rw [← mul_prod_erase S (fun q => 1 - (q:ℚ)⁻¹) hp] at h
      have hle : (K:ℚ)*2 ≤ p := by exact_mod_cast le_of_not_ge ha
      have hv : 1 - ((K:ℚ)*2)⁻¹ ≤ 1 - (p:ℚ)⁻¹ :=
        by simpa only [one_div] using sub_le_sub_left (one_div_le_one_div_of_le (by positivity) hle) (1:ℚ)
      have hw : ((K:ℚ)*2)⁻¹ = (K:ℚ)⁻¹/2 := by rw [mul_inv,div_eq_mul_inv]
      have hu := inv_le_one_of_one_le₀ hK
      rw [Nat.cast_mul,Nat.cast_ofNat]
      apply le_of_mul_le_mul_left _ (show 0 < 1 - (p:ℚ)⁻¹ by linarith)
      refine h.trans ?_
      calc
        _ ≤ (1 - ((K:ℚ)*2)⁻¹) * (1 - ((K:ℚ)*2)⁻¹) := by
          rw [hw]; nlinarith [sq_nonneg ((K:ℚ)⁻¹)]
        _ ≤ _ := mul_le_mul_of_nonneg_right hv (by linarith)
    obtain ⟨U,hU,hne,hu⟩ := ih R (erase_ssubset hp) (K*2) (by omega) hR
    have hn : p ∉ U := fun he => (mem_erase.mp (hU he)).1 rfl
    refine ⟨insert p U,insert_subset hp (hU.trans (erase_subset _ _)),insert_nonempty _ _,?_⟩
    intro q hq
    rw [card_insert_of_notMem hn,pow_succ',← mul_assoc]
    rcases mem_insert.mp hq with rfl | he
    · obtain ⟨x,hx⟩ := hne
      exact (min'_le S x (mem_erase.mp (hU hx)).2).trans (hu x hx)
    exact hu q he

lemma growth (j h : ℕ) (hh : 4 ≤ h) :
    h + j * (h-2+j) ≤ h * 2^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,← mul_assoc]
    have hj : j ≤ j*j := by nlinarith
    have hk : 4*j ≤ h*j := by gcongr
    have hl : h-2+2=h := by omega
    nlinarith [congrArg (fun x : ℕ => x*j) hl]

lemma pratio (S : Finset ℕ) (hs : ∀ p ∈ S, 1 < p) :
    (∏ p ∈ S, (1 - (p:ℚ)⁻¹)) * ↑(∏ p ∈ S, p) = (↑(∏ p ∈ S, (p-1)):ℚ) := by
  rw [Nat.cast_prod,Nat.cast_prod,← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  have := hs p hp
  rw [Nat.cast_sub this.le,Nat.cast_one,sub_mul,one_mul,inv_mul_cancel₀ (by positivity)]

/-- Completing a partially specified solution costs at most one
doubling of the exponent per remaining prime, with no factor k. -/
theorem complete (S : Finset ℕ) (A B h : ℕ) (hs : ∀ p ∈ S, 1 < p)
    (hb : 4 ≤ B) (hh : 4 ≤ h) (hu : 4*B ≤ 2^h)
    (he : A * (∏ p ∈ S, p) = B * (∏ p ∈ S, (p-1)) + 3) :
    A * (∏ p ∈ S, p) ≤ 2^(h * 2^S.card) := by
  induction S using Finset.strongInductionOn generalizing A B h with
  | _ S ih =>
    by_cases h0 : S = ∅
    · subst S
      simp at he ⊢
      omega
    have hl : (∏ p ∈ S, (p-1)) < ∏ p ∈ S, p := by
      obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr h0
      rw [← mul_prod_erase S _ hp, ← mul_prod_erase S (fun p => p) hp]
      have hpos : 0 < ∏ q ∈ S.erase p, q := prod_pos fun q hq => (hs q (mem_erase.mp hq).2).trans' (by decide)
      exact (Nat.mul_le_mul_left _ (prod_le_prod (by intros; omega)
        (show ∀ q ∈ S.erase p, q-1 ≤ q from fun q _ => by omega))).trans_lt
          (Nat.mul_lt_mul_of_pos_right (by have := hs p hp; omega) hpos)
    have hAB : A+1 ≤ B := by
      by_contra! h
      have := Nat.mul_le_mul (show B ≤ A by omega) (show (∏ p ∈ S, (p-1))+1 ≤ ∏ p ∈ S, p from hl)
      nlinarith
    have hw : (∏ p ∈ S, (1 - (p:ℚ)⁻¹)) ≤ 1 - (B:ℚ)⁻¹ := by
      have hp : 0 < ∏ p ∈ S, p := by omega
      have h1 : (B:ℚ) * ↑(∏ p ∈ S, (p-1)) + ↑(∏ p ∈ S, p) ≤ (B:ℚ) * ↑(∏ p ∈ S, p) := by
        exact_mod_cast (show B * (∏ p ∈ S, (p-1)) + (∏ p ∈ S, p) ≤ B * (∏ p ∈ S, p) by
          nlinarith [Nat.mul_le_mul_right (∏ p ∈ S, p) hAB])
      apply le_of_mul_le_mul_left _ (show (0:ℚ) < B by positivity)
      rw [mul_sub, mul_one, mul_inv_cancel₀ (by positivity)]
      apply le_of_mul_le_mul_right _ (show (0:ℚ) < ↑(∏ p ∈ S, p) by positivity)
      rw [mul_assoc,pratio S hs]
      linarith
    obtain ⟨U,hU,hn,hg⟩ := pack S B (by omega) hw
    have hx : B ≤ 2^(h-2) := by
      have hh' : 2^h = 4 * 2^(h-2) := by
        conv => lhs; rw [show h = 2+(h-2) by omega, pow_add]
        rfl
      omega
    have hp : 0 < ∏ p ∈ U, (p-1) := prod_pos fun p hp => Nat.sub_pos_of_lt (hs p (hU hp))
    have hU' : (∏ p ∈ U, (p-1)) ≤ (2^(h-2+U.card))^U.card := by
      rw [← prod_const]
      apply prod_le_prod (by intros; omega)
      intro p hp
      rw [pow_add]
      exact (Nat.sub_le _ _).trans ((hg p hp).trans (Nat.mul_le_mul_right _ hx))
    have hb' : 4*(B * ∏ p ∈ U, (p-1)) ≤ 2^(h*2^U.card) := by
      rw [← mul_assoc]
      apply (Nat.mul_le_mul hu hU').trans
      rw [← pow_mul, ← pow_add, mul_comm (h-2+U.card)]
      exact Nat.pow_le_pow_right (by decide) (growth U.card h hh)
    have hprod (f : ℕ → ℕ) : (∏ p ∈ U, f p) * (∏ p ∈ S \ U, f p) = ∏ p ∈ S, f p :=
      (mul_comm _ _).trans (prod_sdiff hU)
    have hss : S \ U ⊂ S := by
      obtain ⟨p,hp⟩ := hn
      exact ⟨sdiff_subset,fun z => (mem_sdiff.mp (z (hU hp))).2 hp⟩
    have ht := ih (S \ U) hss (A * ∏ p ∈ U, p) (B * ∏ p ∈ U, (p-1)) (h*2^U.card)
      (fun p hp => hs p (mem_sdiff.mp hp).1)
      (hb.trans (Nat.le_mul_of_pos_right _ hp)) (hh.trans (Nat.le_mul_of_pos_right _ (by positivity))) hb'
      (by rw [mul_assoc, mul_assoc B, hprod (fun p => p), hprod (fun p => p-1)]; exact he)
    rw [mul_assoc A,hprod (fun p => p),mul_assoc h,← pow_add,Nat.add_comm U.card,
        card_sdiff_add_card_eq_card hU] at ht
    exact ht

lemma start_cost (j t : ℕ) (hj : 1 ≤ j) (ht : t ≤ 33534) :
    3 + (20+j)*(t+j) ≤ 2^(19+j) := by
  induction j, hj using Nat.le_induction with
  | base => norm_num; omega
  | succ j hj ih =>
    rw [← Nat.add_assoc 19,pow_succ]
    nlinarith

/-- A uniform positive margin for every small subproduct saves t−19
doublings, independently of the total number of prime divisors. -/
theorem saved (S : Finset ℕ) (t D : ℕ) (ht : 19 ≤ t) (ht' : t ≤ 33534)
    (hd : 1 ≤ D) (hd' : D ≤ 2^20) (hs : ∀ p ∈ S, 5 ≤ p)
    (he : (∏ p ∈ S, p) = 2*(∏ p ∈ S, (p-1))+3)
    (hmargin : ∀ T ⊆ S, T.card ≤ t →
      (1:ℚ)/2 < (∏ p ∈ T, (1 - (p:ℚ)⁻¹)) * (1 - (D:ℚ)⁻¹)) :
    t < S.card ∧ (∏ p ∈ S, p) ≤ 2^(2^(S.card - (t-19))) := by
  have hs' (p : ℕ) (hp : p ∈ S) : 1 < p := by have := hs p hp; omega
  have hw : (∏ p ∈ S, (1 - (p:ℚ)⁻¹)) < 1/2 := by
    apply lt_of_mul_lt_mul_right _ (show (0:ℚ) ≤ ↑(∏ p ∈ S, p) by positivity)
    rw [pratio S hs', he]
    push_cast
    linarith
  have hpos (p : ℕ) (hp : p ∈ S) : (0:ℚ) < 1 - (p:ℚ)⁻¹ :=
    sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hs' p hp))
  have hc : t < S.card := by
    by_contra! hh
    have hle := hmargin S Subset.rfl hh
    have hl : (1:ℚ) - (D:ℚ)⁻¹ ≤ 1 := sub_le_self _ (by positivity)
    exact (hw.trans hle).not_ge (mul_le_of_le_one_right (prod_pos hpos).le hl)
  refine ⟨hc,?_⟩
  obtain ⟨T,hT,hcard,hmin⟩ := split_small t S hc.le
  have hR : (∏ p ∈ S \ T, (1 - (p:ℚ)⁻¹)) ≤ 1 - (D:ℚ)⁻¹ := by
    apply le_of_mul_le_mul_left _ (prod_pos (s := T) fun p hp => hpos p (hT hp))
    rw [mul_comm,prod_sdiff hT]
    exact (hw.trans (hmargin T hT hcard.le)).le
  obtain ⟨U,hU,hn,hbound⟩ := pack _ _ hd hR
  have hj : 1 ≤ U.card := card_pos.mpr hn
  let V := T ∪ U
  have hV : V ⊆ S := union_subset hT (hU.trans sdiff_subset)
  have hv : V.card = t + U.card := by
    rw [show V = T ∪ U from rfl,card_union_of_disjoint
      (disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp (hU hq)).2 hp),hcard]
  have hp (p : ℕ) (h : p ∈ V) : p ≤ 2^(20+U.card) := by
    rw [pow_add]
    apply le_trans _ (Nat.mul_le_mul_right _ hd')
    rcases mem_union.mp h with he|he
    · obtain ⟨q,hq⟩ := hn
      exact (hmin p he q (hU hq)).trans (hbound q hq)
    exact hbound p he
  have hprod (f : ℕ → ℕ) : (∏ p ∈ V, f p) * (∏ p ∈ S \ V, f p) = ∏ p ∈ S, f p :=
    (mul_comm _ _).trans (prod_sdiff hV)
  have hl : 4 ≤ 2 * ∏ p ∈ V, (p-1) := by
    obtain ⟨p,hp⟩ := hn
    have hh := mem_union_right T hp
    have hg : 0 < ∏ p ∈ V, (p-1) := prod_pos fun q hq => Nat.sub_pos_of_lt (hs' q (hV hq))
    have hf := Nat.le_of_dvd hg (dvd_prod_of_mem (fun p => p-1) hh)
    have := hs p (hV hh)
    omega
  have hu : 4*(2 * ∏ p ∈ V, (p-1)) ≤ 2^(2^(19+U.card)) := by
    have h1 : (∏ p ∈ V, (p-1)) ≤ (2^(20+U.card))^V.card := by
      rw [← prod_const]
      exact prod_le_prod (by intros; omega) fun p h => (Nat.sub_le _ _).trans (hp p h)
    rw [← mul_assoc, show 4*2 = 2^3 by decide]
    apply (Nat.mul_le_mul_left _ h1).trans
    rw [← pow_mul, ← pow_add, hv]
    exact Nat.pow_le_pow_right (by decide) (start_cost _ _ hj ht')
  have h4 : 4 ≤ 2^(19+U.card) := (show 4 ≤ 2^2 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hh := complete (S \ V) (∏ p ∈ V, p) (2 * ∏ p ∈ V, (p-1)) (2^(19+U.card))
    (fun p hp => hs' p (mem_sdiff.mp hp).1) hl h4 hu
    (by rw [hprod (fun p => p),mul_assoc 2,hprod (fun p => p-1)]; exact he)
  have hk := card_sdiff_add_card_eq_card hV
  rw [hprod (fun p => p), ← pow_add,
    show 19 + U.card + (S \ V).card = S.card - (t-19) by omega] at hh
  exact hh

-- The next structural lemmas use the arguments of @MarvinRem and @MBimrose.
lemma dvd_three_of_dvd {N p : ℕ} (hN : N = 2 * Nat.totient N + 3) (hpN : p ∣ N)
    (hpt : p ∣ Nat.totient N) : p ∣ 3 := by
  have h2 : p ∣ 2 * Nat.totient N := Dvd.dvd.mul_left hpt 2
  rw [hN] at hpN
  exact (Nat.dvd_add_right h2).mp hpN

/-- The structure forced by `N = 2 phi(N) + 3` for odd `N` not divisible by `3`. -/
lemma structure_of_eq {N : ℕ} (hN : N = 2 * Nat.totient N + 3) (h3 : ¬ 3 ∣ N)
    (h2 : ¬ 2 ∣ N) :
    Squarefree N ∧ Nat.Coprime N 6 ∧ (∀ p ∈ N.primeFactors, p % 3 = 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have hp' : p.Prime := hp
    have hsq : p ^ 2 ∣ N := by rw [pow_two]; exact hpp
    have ht : Nat.totient (p ^ 2) ∣ Nat.totient N := Nat.totient_dvd_of_dvd hsq
    rw [Nat.totient_prime_pow hp' (by norm_num)] at ht
    have hpt : p ∣ Nat.totient N :=
      (Dvd.dvd.mul_right (dvd_pow_self p (by norm_num)) (p - 1)).trans ht
    have hpN : p ∣ N := (dvd_mul_right p p).trans hpp
    have hp3 : p ∣ 3 := dvd_three_of_dvd hN hpN hpt
    have hpeq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp' Nat.prime_three).mp hp3
    exact h3 (hpeq ▸ hpN)
  · have c2 : Nat.Coprime N 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      exact h2
    have c3 : Nat.Coprime N 3 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
      exact h3
    have h6 : (6 : ℕ) = 2 * 3 := by norm_num
    rw [h6]
    exact Nat.Coprime.mul_right c2 c3
  · intro p hp
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpN : p ∣ N := Nat.dvd_of_mem_primeFactors hp
    have hne3 : p ≠ 3 := fun h => h3 (h ▸ hpN)
    have hmod0 : p % 3 ≠ 0 := by
      intro h
      have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
      exact hne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp').mp h3p).symm
    have hmod1 : p % 3 ≠ 1 := by
      intro h
      have hp1 : 1 ≤ p := hp'.one_lt.le
      have h31 : 3 ∣ p - 1 := Nat.dvd_of_mod_eq_zero (by omega)
      have ht : Nat.totient p ∣ Nat.totient N := Nat.totient_dvd_of_dvd hpN
      rw [Nat.totient_prime hp'] at ht
      have h3t : 3 ∣ Nat.totient N := h31.trans ht
      have h3N : 3 ∣ N := by
        rw [hN]
        exact Nat.dvd_add (Dvd.dvd.mul_left h3t 2) (dvd_refl 3)
      exact h3 h3N
    omega

lemma totient_eq_prod_of_squarefree {N : ℕ} (hsq : Squarefree N) :
    Nat.totient N = ∏ p ∈ N.primeFactors, (p - 1) := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hsq,
    Nat.div_self (Nat.pos_of_ne_zero hsq.ne_zero), one_mul]

lemma prod_modEq_three {s : Finset ℕ} {f g : ℕ → ℕ}
    (h : ∀ x ∈ s, f x % 3 = g x % 3) :
    (∏ x ∈ s, f x) % 3 = (∏ x ∈ s, g x) % 3 := by
  induction s using Finset.induction_on with
  | empty => norm_num
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Nat.ModEq.mul (h a (Finset.mem_insert_self a s))
      (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

lemma prod_mod_three_of_one {s : Finset ℕ} {f : ℕ → ℕ}
    (h : ∀ x ∈ s, f x % 3 = 1) : (∏ x ∈ s, f x) % 3 = 1 := by
  have h1 : (∏ x ∈ s, f x) % 3 = (∏ _x ∈ s, (1 : ℕ)) % 3 :=
    prod_modEq_three (g := fun _ => 1) (fun x hx => by rw [h x hx])
  have h2 : (∏ _x ∈ s, (1 : ℕ)) = 1 := by simp
  rw [h2] at h1
  rwa [show (1 : ℕ) % 3 = 1 by norm_num] at h1

lemma totient_mod_three {N : ℕ} (hsq : Squarefree N)
    (hmod : ∀ p ∈ N.primeFactors, p % 3 = 2) : Nat.totient N % 3 = 1 := by
  rw [totient_eq_prod_of_squarefree hsq]
  refine prod_mod_three_of_one ?_
  intro p hp
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have := hmod p hp
  omega

lemma odd_card_primeFactors {N : ℕ} (hN : N = 2 * Nat.totient N + 3)
    (hsq : Squarefree N) (hmod : ∀ p ∈ N.primeFactors, p % 3 = 2) :
    Odd N.primeFactors.card := by
  have hphi : Nat.totient N % 3 = 1 := totient_mod_three hsq hmod
  have hNmod : N % 3 = 2 := by omega
  have hprod : (∏ p ∈ N.primeFactors, p) = N :=
    Nat.prod_primeFactors_of_squarefree hsq
  have hmodprod : (∏ p ∈ N.primeFactors, p) % 3 = 2 ^ N.primeFactors.card % 3 := by
    simpa using (prod_modEq_three (s := N.primeFactors) (f := fun p => p)
      (g := fun _ => 2) hmod)
  rw [hprod, hNmod] at hmodprod
  have hz : (2 : ZMod 3) ^ N.primeFactors.card = 2 := by
    have hc := congrArg (fun n : ℕ => (n : ZMod 3)) hmodprod.symm
    simpa using hc
  rw [show (2 : ZMod 3) = -1 by decide, neg_one_pow_eq_ite] at hz
  by_cases he : Even N.primeFactors.card
  · rw [if_pos he] at hz
    exact ((by decide : (1 : ZMod 3) ≠ 2) hz).elim
  · exact Nat.not_even_iff_odd.mp he

-- Largest-prime elimination from @dchaplinsky, cited above.
theorem take_out {N : ℕ} (sq : Squarefree N) (he : N = 2*N.totient+3)
    (big : 3 ≤ N.primeFactors.card) (lo : ∀ p ∈ N.primeFactors, 5 ≤ p) :
    ∃ M p : ℕ, N = M*p ∧ Nat.Prime p ∧ (∀ r ∈ M.primeFactors, r < p) ∧
      Squarefree M ∧ M.primeFactors.card + 1 = N.primeFactors.card ∧
      3 < M ∧ M < 2*M.totient ∧ (2*M.totient - M) * (p - 1) = M - 3 := by
  obtain ⟨p, hp, hmax⟩ := N.primeFactors.exists_max_image (fun x => x)
    (Finset.card_pos.mp (by omega))
  have prime := Nat.prime_of_mem_primeFactors hp
  let M := ∏ r ∈ N.primeFactors.erase p, r
  have fac : N = M*p :=
    (Nat.prod_primeFactors_of_squarefree sq).symm.trans
      (Finset.prod_erase_mul N.primeFactors (fun r => r) hp).symm
  have factors : M.primeFactors = N.primeFactors.erase p :=
    Nat.primeFactors_prod fun _ hr => Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hr).2
  have smaller : ∀ r ∈ M.primeFactors, r < p := by
    rw [factors]
    intro r hr
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hr
    exact lt_of_le_of_ne (hmax _ mem) ne
  have card : M.primeFactors.card + 1 = N.primeFactors.card := by
    rw [factors, Finset.card_erase_add_one hp]
  have gt : 3 < M := by
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (show 0 < M.primeFactors.card by omega)
    have upper := Nat.le_of_mem_primeFactors hr
    rw [factors] at hr
    have lower := lo _ (Finset.mem_erase.mp hr).2
    omega
  rw [fac] at sq
  obtain ⟨cop, sqM, _⟩ := Nat.squarefree_mul_iff.mp sq
  refine ⟨M, p, fac, prime, smaller, sqM, card, gt, ?_⟩
  rw [fac, Nat.totient_mul cop, Nat.totient_prime prime, ← mul_assoc] at he
  have split : M*(p-1) + M = M*p := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel prime.one_le]
  have lt : M < 2*M.totient := by
    by_contra! h
    have := Nat.mul_le_mul_right (p-1) h
    omega
  refine ⟨lt, ?_⟩
  rw [Nat.sub_mul]
  omega

lemma endpoint (q : ℕ) (hq : q.Prime) (hq4 : q%4=3)
    (h : (2*q-3).totient+3=q) :
    let N := 2*q-3
    Squarefree N ∧ (∀ p ∈ N.primeFactors, p%6=5) ∧ Odd N.primeFactors.card ∧
    N = 2*N.totient + 3 := by
  have hq2 : 2 ≤ q := hq.two_le
  by_cases hq3 : q = 3
  · subst hq3
    have h0 : Nat.totient (2 * 3 - 3) = 0 := by omega
    rw [Nat.totient_eq_zero] at h0
    omega
  have hq7 : 7 ≤ q := by omega
  have hN : 2 * q - 3 = 2 * Nat.totient (2 * q - 3) + 3 := by omega
  have h2 : ¬ 2 ∣ 2 * q - 3 := by omega
  have h3 : ¬ 3 ∣ 2 * q - 3 := by
    intro hd
    have h2q : 3 ∣ 2 * q := by
      have he : 2 * q = (2 * q - 3) + 3 := by omega
      rw [he]
      exact Nat.dvd_add hd (dvd_refl 3)
    have h3q : 3 ∣ q := Nat.Coprime.dvd_of_dvd_mul_left (by norm_num) h2q
    exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h3q).symm
  obtain ⟨hsq, hcop, hmod⟩ := structure_of_eq hN h3 h2
  refine ⟨hsq,?_,odd_card_primeFactors hN hsq hmod,hN⟩
  intro p hp
  have ho : ¬ 2 ∣ p := fun hd => h2 (hd.trans (Nat.dvd_of_mem_primeFactors hp))
  have := hmod p hp
  omega

lemma recover {M p : ℕ} (hs : Squarefree M) (hm : 3 < M)
    (hl : M < 2*M.totient) (hp : p.Prime)
    (hmax : ∀ r ∈ M.primeFactors, r < p)
    (hdef : (2*M.totient-M)*(p-1) = M-3) :
    (M*p).totient = M.totient*(p-1) ∧ M*p = 2*(M*p).totient+3 := by
  have hcop : M.Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    exact lt_irrefl p (hmax p (Nat.mem_primeFactors.mpr ⟨hp,hd,hs.ne_zero⟩))
  rw [Nat.totient_mul hcop, Nat.totient_prime hp]
  refine ⟨rfl,?_⟩
  have hh := Nat.mul_le_mul_right (p-1) hl.le
  rw [Nat.sub_mul] at hdef
  have hsplit : M*(p-1)+M=M*p := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_le]
  rw [← mul_assoc]
  omega

/-! Reserve one place at the cutoff in the charged Euler product.
The margin now holds on every sufficiently small subset of the support.
The arithmetic blocks below are the certificates of @dchaplinsky. -/
namespace Charge

/-- Products over a cover can be bounded without disjointness. -/
theorem cover (M E : Finset ℕ) (B : ℕ → Finset ℕ) (w : ℕ → ℚ)
    (pos : ∀ q ∈ E, 0 ≤ w q ∧ w q ≤ 1)
    (valid : ∀ p ∈ M, ∀ q ∈ B p, 0 ≤ w q ∧ w q ≤ 1)
    (bound : ∀ p ∈ M, 0 ≤ w p ∧ w p ≤ ∏ q ∈ B p, w q)
    (incl : ∀ q ∈ E, ∃ p ∈ M, q ∈ B p) :
    ∏ p ∈ M, w p ≤ ∏ q ∈ E, w q := by
  induction M using Finset.induction_on generalizing E with
  | empty =>
    have emp : E = ∅ := eq_empty_of_forall_notMem fun q hq => by
      simpa using incl q hq
    rw [emp]
  | @insert p M hp ih =>
    -- Assign E ∩ B p to p, leaving only E \ B p for the other blocks.
    have remaining : ∀ q ∈ E \ B p, ∃ r ∈ M, q ∈ B r := by
      intro q hq
      obtain ⟨mem, out⟩ := mem_sdiff.mp hq
      obtain ⟨r, hr, hqr⟩ := incl q mem
      rcases mem_insert.mp hr with rfl | hr
      · exact (out hqr).elim
      · exact ⟨r, hr, hqr⟩
    have right : ∏ r ∈ M, w r ≤ ∏ q ∈ E \ B p, w q :=
      ih _ (fun q hq => pos q (mem_sdiff.mp hq).1)
        (fun r hr => valid r (mem_insert_of_mem hr))
        (fun r hr => bound r (mem_insert_of_mem hr)) remaining
    have vb := valid p (mem_insert_self _ _)
    have left : w p ≤ ∏ q ∈ E ∩ B p, w q :=
      (bound p (mem_insert_self _ _)).2.trans
        (prod_le_prod_of_subset_of_le_one inter_subset_right
          (fun q hq => (vb q hq).1) (fun q hq _ => (vb q hq).2))
    rw [prod_insert hp, mul_comm]
    calc
      _ ≤ (∏ r ∈ E \ B p, w r) * ∏ q ∈ E ∩ B p, w q :=
        mul_le_mul right left (bound p (mem_insert_self _ _)).1
          (prod_nonneg fun q hq => (pos q (mem_sdiff.mp hq).1).1)
      _ = ∏ q ∈ E, w q := by rw [← prod_union (disjoint_sdiff_inter E (B p)), sdiff_union_inter]

/-- A discarded prime forces an absent pivot and lies in its progression. -/
theorem linked {N D : ℕ} (he : N = 2*N.totient+3) (hr : ∀ q ∈ N.primeFactors, q%6=5)
    (P : List ℕ) (hp : ∀ p ∈ P, 5 ≤ p ∧ p%6=5 ∧ p.Prime)
    (allowed : ℕ → Bool) (ha : ∀ q ∈ N.primeFactors, allowed q = true)
    {q : ℕ} (hq : q ∈ N.primeFactors) (lt : q < D) (bad : Nat.gcd (q-1) P.prod ≠ 1) :
    ∃ p ∈ P.toFinset \ N.primeFactors,
      q ∈ (((List.range (D / (6*p) + 1)).map (fun i => (6*i+2)*p+1)).filter allowed).toFinset := by
  obtain ⟨p, prime, div⟩ := Nat.exists_prime_and_dvd bad
  have pmem : p ∈ P := mem_list_primes_of_dvd_prod prime.prime
    (fun r h => (hp r h).2.2.prime) (div.trans (Nat.gcd_dvd_right _ _))
  obtain ⟨low, pres, _⟩ := hp p pmem
  have pred : p ∣ q-1 := div.trans (Nat.gcd_dvd_left _ _)
  have miss : p ∉ N.primeFactors := by
    intro mem
    have dt := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)
    rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors hq)] at dt
    have dn := Nat.dvd_of_mem_primeFactors mem
    rw [he] at dn
    have d3 := (Nat.dvd_add_right (dvd_mul_of_dvd_right (pred.trans dt) 2)).mp dn
    have := Nat.le_of_dvd (by decide : 0 < 3) d3
    omega
  refine ⟨p, mem_sdiff.mpr ⟨List.mem_toFinset.mpr pmem, miss⟩, ?_⟩
  obtain ⟨t, deq⟩ := pred
  have qres := hr q hq
  have four : (q-1)%6 = 4 := by omega
  rw [deq, Nat.mul_mod, pres] at four
  have repr : (6*(t/6)+2)*p+1 = q := by
    rw [show 6*(t/6)+2 = t by omega, mul_comm, ← deq]
    omega
  have idx : t/6 ≤ D/(6*p) := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 6*p)).mpr
    nlinarith
  exact List.mem_toFinset.mpr (List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨t/6, List.mem_range.mpr (by omega), repr⟩, ha q hq⟩)

/-- Account separately for the omitted pivots and the ordinary missing terms. -/
theorem half_certificate {slack : ℕ} {S : Finset ℕ} (D : ℕ) (hD : 1 < D) (initial : Finset ℕ) (positive : ∀ p ∈ S, 0 < p)
    (small : ∀ divisor ∈ initial, 1 < divisor ∧ divisor ≤ D)
    (P : Finset ℕ) (B : ℕ → Finset ℕ) (sub : P ⊆ initial)
    (blocks : ∀ p ∈ P, (∀ q ∈ B p, 1 < q) ∧
      1 - (p : ℚ)⁻¹ ≤ ∏ q ∈ B p, (1 - (q : ℚ)⁻¹))
    (outside : ∀ q ∈ S, q ∉ initial → q < D →
      ∃ p ∈ P \ S, q ∈ B p)
    (hsl : 1 ≤ slack)
    (size : S.card + 1 + P.card ≤ initial.card + slack)
    (certificate : (∏ divisor ∈ initial, divisor) * D ^ slack <
      2 * (∏ divisor ∈ initial, (divisor - 1)) * (D-1:ℕ) ^ slack) : 
    (1:ℚ)/2 < (∏ p ∈ S, (1 - (p:ℚ)⁻¹)) * (1 - (D:ℚ)⁻¹) := by
  let weight := fun divisor : ℕ => 1 - (divisor : ℚ)⁻¹
  let cutoff : ℚ := weight D
  have hD' : (1:ℚ) < D := by exact_mod_cast hD
  have hd : 0 < D := by omega
  have cutpos : 0 ≤ cutoff := by
    dsimp [cutoff,weight]
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hD'.le)
  have cutle : cutoff ≤ 1 := sub_le_self _ (by positivity)
  have cross : (∏ divisor ∈ initial, weight divisor) * (∏ divisor ∈ initial, (divisor : ℚ)) =
      ∏ divisor ∈ initial, ((divisor - 1 : ℕ) : ℚ) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro divisor belongs
    have h := (small divisor belongs).1
    dsimp [weight]; rw [Nat.cast_sub h.le, Nat.cast_one, sub_mul, one_mul,
      inv_mul_cancel₀ (by exact_mod_cast (show divisor ≠ 0 by omega) : (divisor : ℚ) ≠ 0)]
  have converted : (∏ divisor ∈ initial, (divisor : ℚ)) * D ^ slack <
      2 * (∏ divisor ∈ initial, ((divisor - 1 : ℕ) : ℚ)) * (D-1:ℕ) ^ slack := by
    simpa only [Nat.cast_prod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α := ℚ)).mpr certificate
  have exactLower : 1 / 2 < (∏ divisor ∈ initial, weight divisor) * cutoff ^ slack := by
    have positiveProd : (0 : ℚ) < ∏ divisor ∈ initial, (divisor : ℚ) := prod_pos fun divisor belongs => by
      exact_mod_cast Nat.zero_lt_of_lt (small divisor belongs).1
    apply (mul_lt_mul_iff_left₀ (show (0 : ℚ) < (∏ divisor ∈ initial, (divisor : ℚ)) * D ^ slack by positivity)).mp
    have regroup : ((∏ divisor ∈ initial, weight divisor) * cutoff ^ slack) * ((∏ divisor ∈ initial, (divisor : ℚ)) * D ^ slack) =
        ((∏ divisor ∈ initial, weight divisor) * ∏ divisor ∈ initial, (divisor : ℚ)) * (cutoff ^ slack * D ^ slack) := by ring
    have hmul : cutoff * D = ((D-1:ℕ):ℚ) := by
      dsimp [cutoff,weight]
      rw [Nat.cast_sub hD.le,Nat.cast_one,sub_mul,one_mul,inv_mul_cancel₀ (by positivity)]
    rw [regroup, cross, ← mul_pow, hmul]
    linarith only [converted]
  have mono {first second : ℕ} (above : 0 < first) (ordered : first ≤ second) : weight first ≤ weight second := by
    dsimp [weight]; apply sub_le_sub_left
    simpa [one_div] using one_div_le_one_div_of_le (by exact_mod_cast above : 0 < (first : ℚ))
      (by exact_mod_cast ordered : (first : ℚ) ≤ second)
  have nonneg {divisor : ℕ} (pos : 0 < divisor) : 0 ≤ weight divisor := by
    simpa [weight] using mono (by decide : 0 < 1) pos
  let M := P \ S
  let U := (initial \ S) \ M
  let F := S \ initial
  let E := F.filter fun q => q < D
  have sm : M ⊆ initial \ S := sdiff_subset_sdiff sub (Subset.refl _)
  have cut : (initial \ S) ∩ M = M := inter_eq_right.mpr sm
  have su : U ⊆ initial := sdiff_subset.trans sdiff_subset
  have sizeU : F.card ≤ U.card + (slack-1) := by
    have left := card_sdiff_add_card_inter initial S
    have right := card_sdiff_add_card_inter S initial
    have mid := card_sdiff_add_card_inter (initial \ S) M
    rw [inter_comm] at right
    rw [cut] at mid
    have mle : M.card ≤ P.card := card_le_card sdiff_subset
    change S.card + 1 + P.card ≤ initial.card + slack at size
    unfold F U
    omega
  have weightLe (p : ℕ) : weight p ≤ 1 := sub_le_self _ (by positivity)
  have paid : (∏ p ∈ M, weight p) ≤ ∏ q ∈ E, weight q := by
    apply cover M E B weight
    · intro q hq
      have h := (mem_sdiff.mp (mem_filter.mp hq).1).1
      exact ⟨nonneg (positive _ h), weightLe q⟩
    · intro p hp q hq
      exact ⟨nonneg (Nat.zero_lt_of_lt ((blocks p (mem_sdiff.mp hp).1).1 q hq)), weightLe q⟩
    · intro p hp
      have h := (mem_sdiff.mp hp).1
      exact ⟨nonneg (Nat.zero_lt_of_lt (small p (sub h)).1), (blocks p h).2⟩
    · intro q hq
      obtain ⟨a,b⟩ := mem_filter.mp hq
      exact outside q (mem_sdiff.mp a).1 (mem_sdiff.mp a).2 b
  have missingBound : (∏ q ∈ U, weight q) ≤ cutoff ^ U.card := by
    calc
      _ ≤ ∏ _q ∈ U, cutoff := by
        apply prod_le_prod
        · intro q h; exact nonneg (Nat.zero_lt_of_lt (small q (su h)).1)
        · intro q h
          obtain ⟨gt, bound⟩ := small q (su h)
          exact mono (Nat.zero_lt_of_lt gt) bound
      _ = _ := by simp
  have ordinary : (∏ q ∈ U, weight q) * cutoff ^ (slack-1) ≤
      ∏ q ∈ F \ E, weight q := calc
    _ ≤ cutoff ^ U.card * cutoff ^ (slack-1) :=
      mul_le_mul_of_nonneg_right missingBound (pow_nonneg cutpos (slack-1))
    _ = cutoff ^ (U.card + (slack-1)) := by rw [pow_add]
    _ ≤ cutoff ^ (F \ E).card :=
      pow_le_pow_of_le_one cutpos cutle ((card_le_card sdiff_subset).trans sizeU)
    _ = ∏ _q ∈ F \ E, cutoff := by simp
    _ ≤ _ := by
      apply prod_le_prod (fun _ _ => cutpos)
      intro q hq
      apply mono hd
      exact le_of_not_gt fun h => (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨(mem_sdiff.mp hq).1,h⟩)
  have lowerDiff : (∏ q ∈ initial \ S, weight q) * cutoff ^ (slack-1) ≤
      ∏ q ∈ F, weight q := by
    have cutE : F ∩ E = E := inter_eq_right.mpr (filter_subset _ _)
    rw [← prod_inter_mul_prod_sdiff (initial \ S) M, cut, mul_assoc,
        ← prod_inter_mul_prod_sdiff F E, cutE]
    exact mul_le_mul paid ordinary (mul_nonneg (prod_nonneg fun q h =>
      nonneg (Nat.zero_lt_of_lt (small q (su h)).1)) (pow_nonneg cutpos _))
      (prod_nonneg fun q h =>
        nonneg (positive _ (mem_sdiff.mp (mem_filter.mp h).1).1))
  have lower : (∏ divisor ∈ initial, weight divisor) * cutoff ^ (slack-1) ≤ ∏ divisor ∈ S, weight divisor := by
    rw [← prod_inter_mul_prod_sdiff initial S, ← prod_inter_mul_prod_sdiff S initial,
      inter_comm S initial, mul_assoc]
    exact mul_le_mul_of_nonneg_left lowerDiff (prod_nonneg fun divisor mem =>
      nonneg (positive _ (mem_inter.mp mem).2))
  change (1:ℚ)/2 < (∏ p ∈ S, weight p) * cutoff
  apply exactLower.trans_le
  have hh := mul_le_mul_of_nonneg_right lower cutpos
  rwa [mul_assoc, ← pow_succ, Nat.sub_add_cancel hsl] at hh

theorem single {p : ℕ} (hp : 1 < p) (L : List ℕ) (hn : L.Nodup)
    (hl : ∀ q ∈ L.toFinset, 1 < q)
    (bound : (p-1)*L.prod ≤ p*(L.map (fun q => q-1)).prod) :
    1 - (p : ℚ)⁻¹ ≤ ∏ q ∈ L.toFinset, (1 - (q : ℚ)⁻¹) := by
  let s := L.toFinset
  have int : (p-1)*(∏ q ∈ s, q) ≤ p*∏ q ∈ s, (q-1) := by
    unfold s
    rw [List.prod_toFinset _ hn, List.prod_toFinset _ hn, List.map_id']
    exact bound
  have rat : ((p-1 : ℕ) : ℚ)*(∏ q ∈ s, (q:ℚ)) ≤
      (p:ℚ)*∏ q ∈ s, ((q-1 : ℕ) : ℚ) := by
    simpa only [Nat.cast_prod,Nat.cast_mul] using (Nat.cast_le (α := ℚ)).mpr int
  have tr (q : ℕ) (hq : 1 < q) : (1 - (q:ℚ)⁻¹)*q = ((q-1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub hq.le, Nat.cast_one, sub_mul, one_mul, inv_mul_cancel₀ (by positivity)]
  have scale : 0 < (p:ℚ)*(∏ q ∈ s, (q:ℚ)) :=
    mul_pos (by positivity) (prod_pos fun q hq => by
      exact_mod_cast Nat.zero_lt_of_lt (hl q hq))
  apply (mul_le_mul_iff_left₀ scale).mp
  rw [← mul_assoc, tr p hp, mul_left_comm (∏ q ∈ L.toFinset, (1 - (q : ℚ)⁻¹))]
  change _ ≤ (p:ℚ)*((∏ q ∈ s, (1 - (q : ℚ)⁻¹)) * ∏ q ∈ s, (q:ℚ))
  rw [← prod_mul_distrib, prod_congr (s₂ := s) (g := fun q => ((q-1 : ℕ) : ℚ)) rfl (fun q hq => tr q (hl q hq))]
  exact rat

/-- Certificate format for the sieve, with a separate check for each pivot. -/
theorem supported {N : ℕ} (he : N = 2*N.totient+3) (hr : ∀ q ∈ N.primeFactors, q%6=5)
    (D k slack t : ℕ) (P : List ℕ) (allowed : ℕ → Bool)
    (ha : ∀ q ∈ N.primeFactors, allowed q = true)
    (rem : D%6=5)
    (hsl : 1 ≤ slack) (size : t + 1 + P.length ≤ k+slack)
    (good : P.all (fun p => decide (5 ≤ p ∧ p%6=5 ∧ p.minFac = p ∧ p < D) &&
        allowed p && Nat.gcd (p-1) P.prod == 1) = true)
    (hc : P.all (fun p =>
      let r := ((List.range (D/(6*p)+1)).map (fun i => (6*i+2)*p+1)).filter allowed
      decide ((p-1)*r.prod ≤ p*(r.map (fun q => q-1)).prod)) = true)
    (num : ∀ l : List ℕ, l = ((List.range (D/6)).map (fun i => 6*i+5)).filter (fun p =>
             allowed p && Nat.gcd (p-1) P.prod == 1) →
           l.length = k ∧ l.prod*D^slack < 2*(l.map (fun q => q-1)).prod*(D-1)^slack) :
    ∀ S ⊆ N.primeFactors, S.card ≤ t →
      (1:ℚ)/2 < (∏ p ∈ S, (1 - (p:ℚ)⁻¹)) * (1 - (D:ℚ)⁻¹) := by
  let l := ((List.range (D/6)).map (fun i => 6*i+5)).filter (fun p =>
    allowed p && Nat.gcd (p-1) P.prod == 1)
  have num := num l rfl
  let r := fun p : ℕ => ((List.range (D/(6*p)+1)).map (fun i => (6*i+2)*p+1)).filter allowed
  have inj : Function.Injective (fun i : ℕ => 6*i+5) := by
    intro x y heq; dsimp at heq; omega
  have nd : l.Nodup := (List.nodup_range.map inj).filter _
  have small (q : ℕ) (hq : q ∈ l.toFinset) : 1 < q ∧ q ≤ D := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_filter.mp (List.mem_toFinset.mp hq)).1
    have := List.mem_range.mp hi
    omega
  have mem (q : ℕ) (h1 : q%6=5) (lt : q < D) (ok : allowed q = true)
      (g : Nat.gcd (q-1) P.prod = 1) : q ∈ l.toFinset := by
    refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_map.mpr ?_, by simp [ok,g]⟩)
    exact ⟨q/6,List.mem_range.mpr (by omega),by omega⟩
  have facts (p : ℕ) (hp : p ∈ P) : (5 ≤ p ∧ p%6=5 ∧ p.minFac = p ∧ p < D) ∧
      allowed p = true ∧ Nat.gcd (p-1) P.prod = 1 := by
    simpa only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] using
      List.all_eq_true.mp good p hp
  have piv : P.toFinset ⊆ l.toFinset := by
    intro p hp
    obtain ⟨⟨_,u,_,v⟩,w,x⟩ := facts p (List.mem_toFinset.mp hp)
    exact mem p u v w x
  have hs (p : ℕ) (hp : p ∈ P) : 5 ≤ p ∧ p%6=5 ∧ p.Prime := by
    obtain ⟨⟨a,b,c,_⟩,_⟩ := facts p hp
    exact ⟨a,b,Nat.prime_def_minFac.mpr ⟨by omega,c⟩⟩
  have charge (p : ℕ) (hp : p ∈ P.toFinset) : (∀ q ∈ (r p).toFinset, 1 < q) ∧
      1 - (p : ℚ)⁻¹ ≤ ∏ q ∈ (r p).toFinset, (1 - (q : ℚ)⁻¹) := by
    have hh := List.mem_toFinset.mp hp
    have hp5 := (hs p hh).1
    have right (q : ℕ) (hq : q ∈ (r p).toFinset) : 1 < q := by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp (List.mem_toFinset.mp hq)).1
      exact Nat.lt_add_of_pos_left (by positivity)
    have one : Function.Injective (fun i : ℕ => (6*i+2)*p+1) := by
      intro i j e
      have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) (Nat.add_right_cancel e)
      omega
    refine ⟨right,single (by omega) (r p) ((List.nodup_range.map one).filter _) right ?_⟩
    exact of_decide_eq_true (List.all_eq_true.mp hc p hh)
  have miss (q : ℕ) (hq : q ∈ N.primeFactors) (notmem : q ∉ l.toFinset) (lt : q < D) :
      ∃ p ∈ P.toFinset \ N.primeFactors, q ∈ (r p).toFinset :=
    linked he hr P hs allowed ha hq lt fun g => notmem (mem q (hr q hq) lt (ha q hq) g)
  have cert : (∏ q ∈ l.toFinset, q)*D^slack < 2*(∏ q ∈ l.toFinset, (q-1))*(D-1)^slack := by
    rw [List.prod_toFinset _ nd, List.prod_toFinset _ nd, List.map_id']
    exact num.2
  intro S hS hsize
  have outside (q : ℕ) (hq : q ∈ S) (ho : q ∉ l.toFinset) (hlt : q < D) :
      ∃ p ∈ P.toFinset \ S, q ∈ (r p).toFinset := by
    obtain ⟨p,hp,he⟩ := miss q (hS hq) ho hlt
    exact ⟨p,mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1,fun hh => (mem_sdiff.mp hp).2 (hS hh)⟩,he⟩
  have bound : S.card + 1 + P.toFinset.card ≤ l.toFinset.card + slack := by
    have hlen : l.length = k := num.1
    rw [List.toFinset_card_of_nodup nd, hlen]
    exact (Nat.add_le_add (show S.card + 1 ≤ t + 1 by omega) (List.toFinset_card_le P)).trans size
  exact half_certificate D (by omega) l.toFinset (fun p hp => Nat.pos_of_mem_primeFactors (hS hp)) small
    P.toFinset (fun p => (r p).toFinset) piv charge outside hsl bound cert

/-- Combine rational lower bounds from adjacent intervals. -/
theorem merge (f : ℕ → Bool) (a b c k m x y u v r n j z w : ℕ)
    (er : r = a+b) (en : n = b+c) (ej : j = k+m) (ez : z = x*u) (ew : w = y*v)
    (h1 : ∀ l : List ℕ, l = ((List.range' a b).map (fun i => 6*i+5)).filter f →
          l.length = k ∧ l.prod*x ≤ (l.map (fun q => q-1)).prod*y)
    (h2 : ∀ l : List ℕ, l = ((List.range' r c).map (fun i => 6*i+5)).filter f →
          l.length = m ∧ l.prod*u ≤ (l.map (fun q => q-1)).prod*v) :
    ∀ l : List ℕ, l = ((List.range' a n).map (fun i => 6*i+5)).filter f →
    l.length = j ∧ l.prod*z ≤ (l.map (fun q => q-1)).prod*w := by
  subst r n j z w
  intro l he
  subst l
  have h1 := h1 _ rfl
  have h2 := h2 _ rfl
  rw [← List.range'_append_1, List.map_append, List.filter_append, List.length_append,
    List.prod_append, List.map_append, List.prod_append]
  refine ⟨congrArg₂ Nat.add h1.1 h2.1, ?_⟩
  rw [mul_mul_mul_comm _ _ x u, mul_mul_mul_comm _ _ y v]
  exact Nat.mul_le_mul h1.2 h2.2

theorem finish (f : ℕ → Bool) (D k slack x y n : ℕ) (en : n = D/6)
    (h : ∀ l : List ℕ, l = ((List.range' 0 n).map (fun i => 6*i+5)).filter f →
         l.length = k ∧ l.prod*x ≤ (l.map (fun q => q-1)).prod*y)
    (arith : y*D^slack < 2*x*(D-1)^slack) :
    ∀ l : List ℕ, l = ((List.range (D/6)).map (fun i => 6*i+5)).filter f →
    l.length = k ∧ l.prod*D^slack < 2*(l.map (fun q => q-1)).prod*(D-1)^slack := by
  subst n
  intro l hl
  rw [List.range_eq_range'] at hl
  have h := h l hl
  refine ⟨h.1, ?_⟩
  let P := (l.map (fun q => q-1)).prod
  have pos : 0 < P := by
    apply List.prod_pos
    intro a ha
    rw [hl] at ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq).1
    omega
  have step : x * (l.prod*D^slack) < x * (2*P*(D-1)^slack) := by
    calc
      _ = (l.prod*x)*D^slack := by ac_rfl
      _ ≤ (P*y)*D^slack := Nat.mul_le_mul_right _ h.2
      _ = P*(y*D^slack) := mul_assoc _ _ _
      _ < P*(2*x*(D-1)^slack) := Nat.mul_lt_mul_of_pos_left arith pos
      _ = _ := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_left step

-- Each piece proves a rounded-down rational bound by integer arithmetic.
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem piece5_0 :
    ∀ l : List ℕ, l = ((List.range' 0 16000).map (fun i => 6*i+5)).filter (fun p : ℕ => (fun p : ℕ => p%5 != 1 && (if p ≤ 798 then p.minFac == p else Nat.gcd p (Nat.factorial 798) == 1)) p && Nat.gcd (p-1) ([17, 23, 29, 53, 83, 89, 113, 149, 173, 197, 257, 263, 269, 293, 317, 353, 359, 383, 389, 419, 449, 467, 479, 503, 509, 557, 563, 569, 593, 617, 653, 659, 677, 683, 773, 797, 809, 827, 857, 863, 887, 947, 977, 983, 1049, 1097, 1109, 1217, 1223, 1229, 1283, 1373, 1409, 1433, 1439, 1487, 1493, 1499, 1523, 1553, 1559, 1607, 1613, 1637, 1709, 1733, 1787, 1823, 1847, 1877, 1889, 1907, 1913, 1949, 1997, 2003, 2027, 2039, 2063, 2069, 2129, 2207, 2213, 2237, 2243, 2267, 2273, 2297, 2309, 2339, 2357, 2399, 2417, 2477, 2543, 2549, 2579, 2609, 2633, 2663, 2693, 2699, 2729, 2753, 2777, 2837, 2897, 2903, 2909, 2927, 2957, 2963, 3023, 3089, 3137, 3167, 3203, 3209, 3257, 3323, 3329, 3347, 3389, 3407, 3413, 3449, 3527, 3533, 3557, 3623, 3659, 3677, 3719, 3797, 3803, 3863, 3929, 3947, 3989, 4019, 4133, 4157, 4229, 4253, 4283, 4289, 4337, 4349, 4373, 4397, 4493, 4517, 4637, 4643, 4673, 4703, 4733, 4787, 4793, 4817, 4889, 4919, 4967, 5003, 5009, 5039, 5189, 5297, 5303, 5309, 5333, 5393, 5477, 5483, 5573, 5639, 5657, 5669, 5693, 5717, 5783, 5813, 5879, 5897, 5903, 5939, 5987, 6029, 6089, 6113, 6173, 6197, 6203, 6263, 6269, 6299, 6317, 6353, 6389, 6449, 6569, 6599, 6653, 6689, 6719, 6737, 6803, 6833, 6863, 6917, 6959, 6977, 6983, 7013, 7079, 7109, 7187, 7229, 7253, 7283, 7307, 7349, 7433, 7457, 7517, 7523, 7529, 7547, 7559, 7589, 7643, 7649, 7673, 7703, 7757, 7793, 7823, 7829, 7853, 7877, 7907, 7919, 7937, 7949, 8009, 8069, 8087, 8117, 8123, 8147, 8219, 8273, 8369, 8387, 8423, 8429, 8447, 8513, 8537, 8543, 8573, 8597, 8627, 8663, 8753, 8783, 8819, 8837, 8849, 8867, 8963, 8969, 8999, 9029, 9059, 9137, 9173, 9203, 9209, 9323, 9413, 9437, 9473, 9497, 9533] : List ℕ).prod == 1) →
    l.length = 2335 ∧ l.prod*53657826285958 ≤ (l.map (fun q => q-1)).prod*100000000000000 := by
  intro l he
  subst l
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem piece5_1 :
    ∀ l : List ℕ, l = ((List.range' 16000 16000).map (fun i => 6*i+5)).filter (fun p : ℕ => (fun p : ℕ => p%5 != 1 && (if p ≤ 798 then p.minFac == p else Nat.gcd p (Nat.factorial 798) == 1)) p && Nat.gcd (p-1) ([17, 23, 29, 53, 83, 89, 113, 149, 173, 197, 257, 263, 269, 293, 317, 353, 359, 383, 389, 419, 449, 467, 479, 503, 509, 557, 563, 569, 593, 617, 653, 659, 677, 683, 773, 797, 809, 827, 857, 863, 887, 947, 977, 983, 1049, 1097, 1109, 1217, 1223, 1229, 1283, 1373, 1409, 1433, 1439, 1487, 1493, 1499, 1523, 1553, 1559, 1607, 1613, 1637, 1709, 1733, 1787, 1823, 1847, 1877, 1889, 1907, 1913, 1949, 1997, 2003, 2027, 2039, 2063, 2069, 2129, 2207, 2213, 2237, 2243, 2267, 2273, 2297, 2309, 2339, 2357, 2399, 2417, 2477, 2543, 2549, 2579, 2609, 2633, 2663, 2693, 2699, 2729, 2753, 2777, 2837, 2897, 2903, 2909, 2927, 2957, 2963, 3023, 3089, 3137, 3167, 3203, 3209, 3257, 3323, 3329, 3347, 3389, 3407, 3413, 3449, 3527, 3533, 3557, 3623, 3659, 3677, 3719, 3797, 3803, 3863, 3929, 3947, 3989, 4019, 4133, 4157, 4229, 4253, 4283, 4289, 4337, 4349, 4373, 4397, 4493, 4517, 4637, 4643, 4673, 4703, 4733, 4787, 4793, 4817, 4889, 4919, 4967, 5003, 5009, 5039, 5189, 5297, 5303, 5309, 5333, 5393, 5477, 5483, 5573, 5639, 5657, 5669, 5693, 5717, 5783, 5813, 5879, 5897, 5903, 5939, 5987, 6029, 6089, 6113, 6173, 6197, 6203, 6263, 6269, 6299, 6317, 6353, 6389, 6449, 6569, 6599, 6653, 6689, 6719, 6737, 6803, 6833, 6863, 6917, 6959, 6977, 6983, 7013, 7079, 7109, 7187, 7229, 7253, 7283, 7307, 7349, 7433, 7457, 7517, 7523, 7529, 7547, 7559, 7589, 7643, 7649, 7673, 7703, 7757, 7793, 7823, 7829, 7853, 7877, 7907, 7919, 7937, 7949, 8009, 8069, 8087, 8117, 8123, 8147, 8219, 8273, 8369, 8387, 8423, 8429, 8447, 8513, 8537, 8543, 8573, 8597, 8627, 8663, 8753, 8783, 8819, 8837, 8849, 8867, 8963, 8969, 8999, 9029, 9059, 9137, 9173, 9203, 9209, 9323, 9413, 9437, 9473, 9497, 9533] : List ℕ).prod == 1) →
    l.length = 2108 ∧ l.prod*98486435532056 ≤ (l.map (fun q => q-1)).prod*100000000000000 := by
  intro l he
  subst l
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem piece5_2 :
    ∀ l : List ℕ, l = ((List.range' 32000 16000).map (fun i => 6*i+5)).filter (fun p : ℕ => (fun p : ℕ => p%5 != 1 && (if p ≤ 798 then p.minFac == p else Nat.gcd p (Nat.factorial 798) == 1)) p && Nat.gcd (p-1) ([17, 23, 29, 53, 83, 89, 113, 149, 173, 197, 257, 263, 269, 293, 317, 353, 359, 383, 389, 419, 449, 467, 479, 503, 509, 557, 563, 569, 593, 617, 653, 659, 677, 683, 773, 797, 809, 827, 857, 863, 887, 947, 977, 983, 1049, 1097, 1109, 1217, 1223, 1229, 1283, 1373, 1409, 1433, 1439, 1487, 1493, 1499, 1523, 1553, 1559, 1607, 1613, 1637, 1709, 1733, 1787, 1823, 1847, 1877, 1889, 1907, 1913, 1949, 1997, 2003, 2027, 2039, 2063, 2069, 2129, 2207, 2213, 2237, 2243, 2267, 2273, 2297, 2309, 2339, 2357, 2399, 2417, 2477, 2543, 2549, 2579, 2609, 2633, 2663, 2693, 2699, 2729, 2753, 2777, 2837, 2897, 2903, 2909, 2927, 2957, 2963, 3023, 3089, 3137, 3167, 3203, 3209, 3257, 3323, 3329, 3347, 3389, 3407, 3413, 3449, 3527, 3533, 3557, 3623, 3659, 3677, 3719, 3797, 3803, 3863, 3929, 3947, 3989, 4019, 4133, 4157, 4229, 4253, 4283, 4289, 4337, 4349, 4373, 4397, 4493, 4517, 4637, 4643, 4673, 4703, 4733, 4787, 4793, 4817, 4889, 4919, 4967, 5003, 5009, 5039, 5189, 5297, 5303, 5309, 5333, 5393, 5477, 5483, 5573, 5639, 5657, 5669, 5693, 5717, 5783, 5813, 5879, 5897, 5903, 5939, 5987, 6029, 6089, 6113, 6173, 6197, 6203, 6263, 6269, 6299, 6317, 6353, 6389, 6449, 6569, 6599, 6653, 6689, 6719, 6737, 6803, 6833, 6863, 6917, 6959, 6977, 6983, 7013, 7079, 7109, 7187, 7229, 7253, 7283, 7307, 7349, 7433, 7457, 7517, 7523, 7529, 7547, 7559, 7589, 7643, 7649, 7673, 7703, 7757, 7793, 7823, 7829, 7853, 7877, 7907, 7919, 7937, 7949, 8009, 8069, 8087, 8117, 8123, 8147, 8219, 8273, 8369, 8387, 8423, 8429, 8447, 8513, 8537, 8543, 8573, 8597, 8627, 8663, 8753, 8783, 8819, 8837, 8849, 8867, 8963, 8969, 8999, 9029, 9059, 9137, 9173, 9203, 9209, 9323, 9413, 9437, 9473, 9497, 9533] : List ℕ).prod == 1) →
    l.length = 1983 ∧ l.prod*99164926984320 ≤ (l.map (fun q => q-1)).prod*100000000000000 := by
  intro l he
  subst l
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem piece5_3 :
    ∀ l : List ℕ, l = ((List.range' 48000 16000).map (fun i => 6*i+5)).filter (fun p : ℕ => (fun p : ℕ => p%5 != 1 && (if p ≤ 798 then p.minFac == p else Nat.gcd p (Nat.factorial 798) == 1)) p && Nat.gcd (p-1) ([17, 23, 29, 53, 83, 89, 113, 149, 173, 197, 257, 263, 269, 293, 317, 353, 359, 383, 389, 419, 449, 467, 479, 503, 509, 557, 563, 569, 593, 617, 653, 659, 677, 683, 773, 797, 809, 827, 857, 863, 887, 947, 977, 983, 1049, 1097, 1109, 1217, 1223, 1229, 1283, 1373, 1409, 1433, 1439, 1487, 1493, 1499, 1523, 1553, 1559, 1607, 1613, 1637, 1709, 1733, 1787, 1823, 1847, 1877, 1889, 1907, 1913, 1949, 1997, 2003, 2027, 2039, 2063, 2069, 2129, 2207, 2213, 2237, 2243, 2267, 2273, 2297, 2309, 2339, 2357, 2399, 2417, 2477, 2543, 2549, 2579, 2609, 2633, 2663, 2693, 2699, 2729, 2753, 2777, 2837, 2897, 2903, 2909, 2927, 2957, 2963, 3023, 3089, 3137, 3167, 3203, 3209, 3257, 3323, 3329, 3347, 3389, 3407, 3413, 3449, 3527, 3533, 3557, 3623, 3659, 3677, 3719, 3797, 3803, 3863, 3929, 3947, 3989, 4019, 4133, 4157, 4229, 4253, 4283, 4289, 4337, 4349, 4373, 4397, 4493, 4517, 4637, 4643, 4673, 4703, 4733, 4787, 4793, 4817, 4889, 4919, 4967, 5003, 5009, 5039, 5189, 5297, 5303, 5309, 5333, 5393, 5477, 5483, 5573, 5639, 5657, 5669, 5693, 5717, 5783, 5813, 5879, 5897, 5903, 5939, 5987, 6029, 6089, 6113, 6173, 6197, 6203, 6263, 6269, 6299, 6317, 6353, 6389, 6449, 6569, 6599, 6653, 6689, 6719, 6737, 6803, 6833, 6863, 6917, 6959, 6977, 6983, 7013, 7079, 7109, 7187, 7229, 7253, 7283, 7307, 7349, 7433, 7457, 7517, 7523, 7529, 7547, 7559, 7589, 7643, 7649, 7673, 7703, 7757, 7793, 7823, 7829, 7853, 7877, 7907, 7919, 7937, 7949, 8009, 8069, 8087, 8117, 8123, 8147, 8219, 8273, 8369, 8387, 8423, 8429, 8447, 8513, 8537, 8543, 8573, 8597, 8627, 8663, 8753, 8783, 8819, 8837, 8849, 8867, 8963, 8969, 8999, 9029, 9059, 9137, 9173, 9203, 9209, 9323, 9413, 9437, 9473, 9497, 9533] : List ℕ).prod == 1) →
    l.length = 1947 ∧ l.prod*99418653499092 ≤ (l.map (fun q => q-1)).prod*100000000000000 := by
  intro l he
  subst l
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem piece5_4 :
    ∀ l : List ℕ, l = ((List.range' 64000 16000).map (fun i => 6*i+5)).filter (fun p : ℕ => (fun p : ℕ => p%5 != 1 && (if p ≤ 798 then p.minFac == p else Nat.gcd p (Nat.factorial 798) == 1)) p && Nat.gcd (p-1) ([17, 23, 29, 53, 83, 89, 113, 149, 173, 197, 257, 263, 269, 293, 317, 353, 359, 383, 389, 419, 449, 467, 479, 503, 509, 557, 563, 569, 593, 617, 653, 659, 677, 683, 773, 797, 809, 827, 857, 863, 887, 947, 977, 983, 1049, 1097, 1109, 1217, 1223, 1229, 1283, 1373, 1409, 1433, 1439, 1487, 1493, 1499, 1523, 1553, 1559, 1607, 1613, 1637, 1709, 1733, 1787, 1823, 1847, 1877, 1889, 1907, 1913, 1949, 1997, 2003, 2027, 2039, 2063, 2069, 2129, 2207, 2213, 2237, 2243, 2267, 2273, 2297, 2309, 2339, 2357, 2399, 2417, 2477, 2543, 2549, 2579, 2609, 2633, 2663, 2693, 2699, 2729, 2753, 2777, 2837, 2897, 2903, 2909, 2927, 2957, 2963, 3023, 3089, 3137, 3167, 3203, 3209, 3257, 3323, 3329, 3347, 3389, 3407, 3413, 3449, 3527, 3533, 3557, 3623, 3659, 3677, 3719, 3797, 3803, 3863, 3929, 3947, 3989, 4019, 4133, 4157, 4229, 4253, 4283, 4289, 4337, 4349, 4373, 4397, 4493, 4517, 4637, 4643, 4673, 4703, 4733, 4787, 4793, 4817, 4889, 4919, 4967, 5003, 5009, 5039, 5189, 5297, 5303, 5309, 5333, 5393, 5477, 5483, 5573, 5639, 5657, 5669, 5693, 5717, 5783, 5813, 5879, 5897, 5903, 5939, 5987, 6029, 6089, 6113, 6173, 6197, 6203, 6263, 6269, 6299, 6317, 6353, 6389, 6449, 6569, 6599, 6653, 6689, 6719, 6737, 6803, 6833, 6863, 6917, 6959, 6977, 6983, 7013, 7079, 7109, 7187, 7229, 7253, 7283, 7307, 7349, 7433, 7457, 7517, 7523, 7529, 7547, 7559, 7589, 7643, 7649, 7673, 7703, 7757, 7793, 7823, 7829, 7853, 7877, 7907, 7919, 7937, 7949, 8009, 8069, 8087, 8117, 8123, 8147, 8219, 8273, 8369, 8387, 8423, 8429, 8447, 8513, 8537, 8543, 8573, 8597, 8627, 8663, 8753, 8783, 8819, 8837, 8849, 8867, 8963, 8969, 8999, 9029, 9059, 9137, 9173, 9203, 9209, 9323, 9413, 9437, 9473, 9497, 9533] : List ℕ).prod == 1) →
    l.length = 1902 ∧ l.prod*99557916117003 ≤ (l.map (fun q => q-1)).prod*100000000000000 := by
  intro l he
  subst l
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem piece5_5 :
    ∀ l : List ℕ, l = ((List.range' 80000 16000).map (fun i => 6*i+5)).filter (fun p : ℕ => (fun p : ℕ => p%5 != 1 && (if p ≤ 798 then p.minFac == p else Nat.gcd p (Nat.factorial 798) == 1)) p && Nat.gcd (p-1) ([17, 23, 29, 53, 83, 89, 113, 149, 173, 197, 257, 263, 269, 293, 317, 353, 359, 383, 389, 419, 449, 467, 479, 503, 509, 557, 563, 569, 593, 617, 653, 659, 677, 683, 773, 797, 809, 827, 857, 863, 887, 947, 977, 983, 1049, 1097, 1109, 1217, 1223, 1229, 1283, 1373, 1409, 1433, 1439, 1487, 1493, 1499, 1523, 1553, 1559, 1607, 1613, 1637, 1709, 1733, 1787, 1823, 1847, 1877, 1889, 1907, 1913, 1949, 1997, 2003, 2027, 2039, 2063, 2069, 2129, 2207, 2213, 2237, 2243, 2267, 2273, 2297, 2309, 2339, 2357, 2399, 2417, 2477, 2543, 2549, 2579, 2609, 2633, 2663, 2693, 2699, 2729, 2753, 2777, 2837, 2897, 2903, 2909, 2927, 2957, 2963, 3023, 3089, 3137, 3167, 3203, 3209, 3257, 3323, 3329, 3347, 3389, 3407, 3413, 3449, 3527, 3533, 3557, 3623, 3659, 3677, 3719, 3797, 3803, 3863, 3929, 3947, 3989, 4019, 4133, 4157, 4229, 4253, 4283, 4289, 4337, 4349, 4373, 4397, 4493, 4517, 4637, 4643, 4673, 4703, 4733, 4787, 4793, 4817, 4889, 4919, 4967, 5003, 5009, 5039, 5189, 5297, 5303, 5309, 5333, 5393, 5477, 5483, 5573, 5639, 5657, 5669, 5693, 5717, 5783, 5813, 5879, 5897, 5903, 5939, 5987, 6029, 6089, 6113, 6173, 6197, 6203, 6263, 6269, 6299, 6317, 6353, 6389, 6449, 6569, 6599, 6653, 6689, 6719, 6737, 6803, 6833, 6863, 6917, 6959, 6977, 6983, 7013, 7079, 7109, 7187, 7229, 7253, 7283, 7307, 7349, 7433, 7457, 7517, 7523, 7529, 7547, 7559, 7589, 7643, 7649, 7673, 7703, 7757, 7793, 7823, 7829, 7853, 7877, 7907, 7919, 7937, 7949, 8009, 8069, 8087, 8117, 8123, 8147, 8219, 8273, 8369, 8387, 8423, 8429, 8447, 8513, 8537, 8543, 8573, 8597, 8627, 8663, 8753, 8783, 8819, 8837, 8849, 8867, 8963, 8969, 8999, 9029, 9059, 9137, 9173, 9203, 9209, 9323, 9413, 9437, 9473, 9497, 9533] : List ℕ).prod == 1) →
    l.length = 1921 ∧ l.prod*99635989884838 ≤ (l.map (fun q => q-1)).prod*100000000000000 := by
  intro l he
  subst l
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem piece5_6 :
    ∀ l : List ℕ, l = ((List.range' 96000 10000).map (fun i => 6*i+5)).filter (fun p : ℕ => (fun p : ℕ => p%5 != 1 && (if p ≤ 798 then p.minFac == p else Nat.gcd p (Nat.factorial 798) == 1)) p && Nat.gcd (p-1) ([17, 23, 29, 53, 83, 89, 113, 149, 173, 197, 257, 263, 269, 293, 317, 353, 359, 383, 389, 419, 449, 467, 479, 503, 509, 557, 563, 569, 593, 617, 653, 659, 677, 683, 773, 797, 809, 827, 857, 863, 887, 947, 977, 983, 1049, 1097, 1109, 1217, 1223, 1229, 1283, 1373, 1409, 1433, 1439, 1487, 1493, 1499, 1523, 1553, 1559, 1607, 1613, 1637, 1709, 1733, 1787, 1823, 1847, 1877, 1889, 1907, 1913, 1949, 1997, 2003, 2027, 2039, 2063, 2069, 2129, 2207, 2213, 2237, 2243, 2267, 2273, 2297, 2309, 2339, 2357, 2399, 2417, 2477, 2543, 2549, 2579, 2609, 2633, 2663, 2693, 2699, 2729, 2753, 2777, 2837, 2897, 2903, 2909, 2927, 2957, 2963, 3023, 3089, 3137, 3167, 3203, 3209, 3257, 3323, 3329, 3347, 3389, 3407, 3413, 3449, 3527, 3533, 3557, 3623, 3659, 3677, 3719, 3797, 3803, 3863, 3929, 3947, 3989, 4019, 4133, 4157, 4229, 4253, 4283, 4289, 4337, 4349, 4373, 4397, 4493, 4517, 4637, 4643, 4673, 4703, 4733, 4787, 4793, 4817, 4889, 4919, 4967, 5003, 5009, 5039, 5189, 5297, 5303, 5309, 5333, 5393, 5477, 5483, 5573, 5639, 5657, 5669, 5693, 5717, 5783, 5813, 5879, 5897, 5903, 5939, 5987, 6029, 6089, 6113, 6173, 6197, 6203, 6263, 6269, 6299, 6317, 6353, 6389, 6449, 6569, 6599, 6653, 6689, 6719, 6737, 6803, 6833, 6863, 6917, 6959, 6977, 6983, 7013, 7079, 7109, 7187, 7229, 7253, 7283, 7307, 7349, 7433, 7457, 7517, 7523, 7529, 7547, 7559, 7589, 7643, 7649, 7673, 7703, 7757, 7793, 7823, 7829, 7853, 7877, 7907, 7919, 7937, 7949, 8009, 8069, 8087, 8117, 8123, 8147, 8219, 8273, 8369, 8387, 8423, 8429, 8447, 8513, 8537, 8543, 8573, 8597, 8627, 8663, 8753, 8783, 8819, 8837, 8849, 8867, 8963, 8969, 8999, 9029, 9059, 9137, 9173, 9203, 9209, 9323, 9413, 9437, 9473, 9497, 9533] : List ℕ).prod == 1) →
    l.length = 1191 ∧ l.prod*99803473862314 ≤ (l.map (fun q => q-1)).prod*100000000000000 := by
  intro l he
  subst l
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem certp5 :
    ([17, 23, 29, 53, 83, 89, 113, 149, 173, 197, 257, 263, 269, 293, 317, 353, 359, 383, 389, 419, 449, 467, 479, 503, 509, 557, 563, 569, 593, 617, 653, 659, 677, 683, 773, 797, 809, 827, 857, 863, 887, 947, 977, 983, 1049, 1097, 1109, 1217, 1223, 1229, 1283, 1373, 1409, 1433, 1439, 1487, 1493, 1499, 1523, 1553, 1559, 1607, 1613, 1637, 1709, 1733, 1787, 1823, 1847, 1877, 1889, 1907, 1913, 1949, 1997, 2003, 2027, 2039, 2063, 2069, 2129, 2207, 2213, 2237, 2243, 2267, 2273, 2297, 2309, 2339, 2357, 2399, 2417, 2477, 2543, 2549, 2579, 2609, 2633, 2663, 2693, 2699, 2729, 2753, 2777, 2837, 2897, 2903, 2909, 2927, 2957, 2963, 3023, 3089, 3137, 3167, 3203, 3209, 3257, 3323, 3329, 3347, 3389, 3407, 3413, 3449, 3527, 3533, 3557, 3623, 3659, 3677, 3719, 3797, 3803, 3863, 3929, 3947, 3989, 4019, 4133, 4157, 4229, 4253, 4283, 4289, 4337, 4349, 4373, 4397, 4493, 4517, 4637, 4643, 4673, 4703, 4733, 4787, 4793, 4817, 4889, 4919, 4967, 5003, 5009, 5039, 5189, 5297, 5303, 5309, 5333, 5393, 5477, 5483, 5573, 5639, 5657, 5669, 5693, 5717, 5783, 5813, 5879, 5897, 5903, 5939, 5987, 6029, 6089, 6113, 6173, 6197, 6203, 6263, 6269, 6299, 6317, 6353, 6389, 6449, 6569, 6599, 6653, 6689, 6719, 6737, 6803, 6833, 6863, 6917, 6959, 6977, 6983, 7013, 7079, 7109, 7187, 7229, 7253, 7283, 7307, 7349, 7433, 7457, 7517, 7523, 7529, 7547, 7559, 7589, 7643, 7649, 7673, 7703, 7757, 7793, 7823, 7829, 7853, 7877, 7907, 7919, 7937, 7949, 8009, 8069, 8087, 8117, 8123, 8147, 8219, 8273, 8369, 8387, 8423, 8429, 8447, 8513, 8537, 8543, 8573, 8597, 8627, 8663, 8753, 8783, 8819, 8837, 8849, 8867, 8963, 8969, 8999, 9029, 9059, 9137, 9173, 9203, 9209, 9323, 9413, 9437, 9473, 9497, 9533] : List ℕ).all (fun p =>
      let r := ((List.range (636005/(6*p)+1)).map (fun i => (6*i+2)*p+1)).filter (fun p : ℕ => p%5 != 1 && (if p ≤ 798 then p.minFac == p else Nat.gcd p (Nat.factorial 798) == 1))
      decide ((p-1)*r.prod ≤ p*(r.map (fun q => q-1)).prod)) = true := by decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem cert5 :
    ∀ l : List ℕ, l = ((List.range (636005/6)).map (fun i => 6*i+5)).filter (fun p : ℕ => (fun p : ℕ => p%5 != 1 && (if p ≤ 798 then p.minFac == p else Nat.gcd p (Nat.factorial 798) == 1)) p && Nat.gcd (p-1) ([17, 23, 29, 53, 83, 89, 113, 149, 173, 197, 257, 263, 269, 293, 317, 353, 359, 383, 389, 419, 449, 467, 479, 503, 509, 557, 563, 569, 593, 617, 653, 659, 677, 683, 773, 797, 809, 827, 857, 863, 887, 947, 977, 983, 1049, 1097, 1109, 1217, 1223, 1229, 1283, 1373, 1409, 1433, 1439, 1487, 1493, 1499, 1523, 1553, 1559, 1607, 1613, 1637, 1709, 1733, 1787, 1823, 1847, 1877, 1889, 1907, 1913, 1949, 1997, 2003, 2027, 2039, 2063, 2069, 2129, 2207, 2213, 2237, 2243, 2267, 2273, 2297, 2309, 2339, 2357, 2399, 2417, 2477, 2543, 2549, 2579, 2609, 2633, 2663, 2693, 2699, 2729, 2753, 2777, 2837, 2897, 2903, 2909, 2927, 2957, 2963, 3023, 3089, 3137, 3167, 3203, 3209, 3257, 3323, 3329, 3347, 3389, 3407, 3413, 3449, 3527, 3533, 3557, 3623, 3659, 3677, 3719, 3797, 3803, 3863, 3929, 3947, 3989, 4019, 4133, 4157, 4229, 4253, 4283, 4289, 4337, 4349, 4373, 4397, 4493, 4517, 4637, 4643, 4673, 4703, 4733, 4787, 4793, 4817, 4889, 4919, 4967, 5003, 5009, 5039, 5189, 5297, 5303, 5309, 5333, 5393, 5477, 5483, 5573, 5639, 5657, 5669, 5693, 5717, 5783, 5813, 5879, 5897, 5903, 5939, 5987, 6029, 6089, 6113, 6173, 6197, 6203, 6263, 6269, 6299, 6317, 6353, 6389, 6449, 6569, 6599, 6653, 6689, 6719, 6737, 6803, 6833, 6863, 6917, 6959, 6977, 6983, 7013, 7079, 7109, 7187, 7229, 7253, 7283, 7307, 7349, 7433, 7457, 7517, 7523, 7529, 7547, 7559, 7589, 7643, 7649, 7673, 7703, 7757, 7793, 7823, 7829, 7853, 7877, 7907, 7919, 7937, 7949, 8009, 8069, 8087, 8117, 8123, 8147, 8219, 8273, 8369, 8387, 8423, 8429, 8447, 8513, 8537, 8543, 8573, 8597, 8627, 8663, 8753, 8783, 8819, 8837, 8849, 8867, 8963, 8969, 8999, 9029, 9059, 9137, 9173, 9203, 9209, 9323, 9413, 9437, 9473, 9497, 9533] : List ℕ).prod == 1) →
    l.length = 13387 ∧ l.prod*636005^19774 < 2*(l.map (fun q => q-1)).prod*(636005-1)^19774 := by
  let f := fun p : ℕ => (fun p : ℕ => p%5 != 1 && (if p ≤ 798 then p.minFac == p else Nat.gcd p (Nat.factorial 798) == 1)) p && Nat.gcd (p-1) ([17, 23, 29, 53, 83, 89, 113, 149, 173, 197, 257, 263, 269, 293, 317, 353, 359, 383, 389, 419, 449, 467, 479, 503, 509, 557, 563, 569, 593, 617, 653, 659, 677, 683, 773, 797, 809, 827, 857, 863, 887, 947, 977, 983, 1049, 1097, 1109, 1217, 1223, 1229, 1283, 1373, 1409, 1433, 1439, 1487, 1493, 1499, 1523, 1553, 1559, 1607, 1613, 1637, 1709, 1733, 1787, 1823, 1847, 1877, 1889, 1907, 1913, 1949, 1997, 2003, 2027, 2039, 2063, 2069, 2129, 2207, 2213, 2237, 2243, 2267, 2273, 2297, 2309, 2339, 2357, 2399, 2417, 2477, 2543, 2549, 2579, 2609, 2633, 2663, 2693, 2699, 2729, 2753, 2777, 2837, 2897, 2903, 2909, 2927, 2957, 2963, 3023, 3089, 3137, 3167, 3203, 3209, 3257, 3323, 3329, 3347, 3389, 3407, 3413, 3449, 3527, 3533, 3557, 3623, 3659, 3677, 3719, 3797, 3803, 3863, 3929, 3947, 3989, 4019, 4133, 4157, 4229, 4253, 4283, 4289, 4337, 4349, 4373, 4397, 4493, 4517, 4637, 4643, 4673, 4703, 4733, 4787, 4793, 4817, 4889, 4919, 4967, 5003, 5009, 5039, 5189, 5297, 5303, 5309, 5333, 5393, 5477, 5483, 5573, 5639, 5657, 5669, 5693, 5717, 5783, 5813, 5879, 5897, 5903, 5939, 5987, 6029, 6089, 6113, 6173, 6197, 6203, 6263, 6269, 6299, 6317, 6353, 6389, 6449, 6569, 6599, 6653, 6689, 6719, 6737, 6803, 6833, 6863, 6917, 6959, 6977, 6983, 7013, 7079, 7109, 7187, 7229, 7253, 7283, 7307, 7349, 7433, 7457, 7517, 7523, 7529, 7547, 7559, 7589, 7643, 7649, 7673, 7703, 7757, 7793, 7823, 7829, 7853, 7877, 7907, 7919, 7937, 7949, 8009, 8069, 8087, 8117, 8123, 8147, 8219, 8273, 8369, 8387, 8423, 8429, 8447, 8513, 8537, 8543, 8573, 8597, 8627, 8663, 8753, 8783, 8819, 8837, 8849, 8867, 8963, 8969, 8999, 9029, 9059, 9137, 9173, 9203, 9209, 9323, 9413, 9437, 9473, 9497, 9533] : List ℕ).prod == 1
  exact finish f 636005 13387 19774 51579029178067207227446668544922086090503552810068984701382893828431620238869821372253229720043520 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 106000 rfl
       (merge f 0 96000 10000 12196 1191 516805950554628502566065471320501093726838270188294635620884589934502038361827655680 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000 99803473862314 100000000000000 96000 106000 13387 51579029178067207227446668544922086090503552810068984701382893828431620238869821372253229720043520 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 rfl rfl rfl rfl rfl
        (merge f 0 80000 16000 10275 1921 5186940493610460875545406500904554641189479742982003809890162306703360 10000000000000000000000000000000000000000000000000000000000000000000000 99635989884838 100000000000000 80000 96000 12196 516805950554628502566065471320501093726838270188294635620884589934502038361827655680 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000 rfl rfl rfl rfl rfl
        (merge f 0 64000 16000 8373 1902 52099729443057408227783319269451390853800702888505221120 100000000000000000000000000000000000000000000000000000000 99557916117003 100000000000000 64000 80000 10275 5186940493610460875545406500904554641189479742982003809890162306703360 10000000000000000000000000000000000000000000000000000000000000000000000 rfl rfl rfl rfl rfl
        (merge f 0 48000 16000 6426 1947 524043804752729225029172190566611115919360 1000000000000000000000000000000000000000000 99418653499092 100000000000000 48000 64000 8373 52099729443057408227783319269451390853800702888505221120 100000000000000000000000000000000000000000000000000000000 rfl rfl rfl rfl rfl
        (merge f 0 32000 16000 4443 1983 5284568049302262402131669648 10000000000000000000000000000 99164926984320 100000000000000 32000 48000 6426 524043804752729225029172190566611115919360 1000000000000000000000000000000000000000000 rfl rfl rfl rfl rfl
        (merge f 0 16000 16000 2335 2108 53657826285958 100000000000000 98486435532056 100000000000000 16000 32000 4443 5284568049302262402131669648 10000000000000000000000000000 rfl rfl rfl rfl rfl
        piece5_0 piece5_1) piece5_2) piece5_3) piece5_4) piece5_5) piece5_6) (by decide +kernel)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem piece0_0 :
    ∀ l : List ℕ, l = ((List.range' 0 16000).map (fun i => 6*i+5)).filter (fun p : ℕ => (fun p : ℕ => p != 5 && (if p ≤ 490 then p.minFac == p else Nat.gcd p (Nat.factorial 490) == 1)) p && Nat.gcd (p-1) ([11, 17, 29, 41, 47, 53, 71, 101, 113, 131, 149, 167, 173, 179, 191, 197, 251, 257, 269, 281, 293, 311, 317, 389, 401, 431, 449, 461, 467, 479, 491, 509, 521, 557, 593, 599, 641, 653, 677, 701, 719, 761, 773, 797, 827, 839, 857, 887, 911, 971, 977, 1031, 1091, 1097, 1109, 1151, 1163, 1181, 1217, 1229, 1289, 1301, 1319, 1367, 1373, 1427, 1481, 1487, 1493, 1499, 1511, 1553] : List ℕ).prod == 1) →
    l.length = 2956 ∧ l.prod*57305053144887 ≤ (l.map (fun q => q-1)).prod*100000000000000 := by
  intro l he
  subst l
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem piece0_1 :
    ∀ l : List ℕ, l = ((List.range' 16000 16000).map (fun i => 6*i+5)).filter (fun p : ℕ => (fun p : ℕ => p != 5 && (if p ≤ 490 then p.minFac == p else Nat.gcd p (Nat.factorial 490) == 1)) p && Nat.gcd (p-1) ([11, 17, 29, 41, 47, 53, 71, 101, 113, 131, 149, 167, 173, 179, 191, 197, 251, 257, 269, 281, 293, 311, 317, 389, 401, 431, 449, 461, 467, 479, 491, 509, 521, 557, 593, 599, 641, 653, 677, 701, 719, 761, 773, 797, 827, 839, 857, 887, 911, 971, 977, 1031, 1091, 1097, 1109, 1151, 1163, 1181, 1217, 1229, 1289, 1301, 1319, 1367, 1373, 1427, 1481, 1487, 1493, 1499, 1511, 1553] : List ℕ).prod == 1) →
    l.length = 2621 ∧ l.prod*98122222342548 ≤ (l.map (fun q => q-1)).prod*100000000000000 := by
  intro l he
  subst l
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem piece0_2 :
    ∀ l : List ℕ, l = ((List.range' 32000 8000).map (fun i => 6*i+5)).filter (fun p : ℕ => (fun p : ℕ => p != 5 && (if p ≤ 490 then p.minFac == p else Nat.gcd p (Nat.factorial 490) == 1)) p && Nat.gcd (p-1) ([11, 17, 29, 41, 47, 53, 71, 101, 113, 131, 149, 167, 173, 179, 191, 197, 251, 257, 269, 281, 293, 311, 317, 389, 401, 431, 449, 461, 467, 479, 491, 509, 521, 557, 593, 599, 641, 653, 677, 701, 719, 761, 773, 797, 827, 839, 857, 887, 911, 971, 977, 1031, 1091, 1097, 1109, 1151, 1163, 1181, 1217, 1229, 1289, 1301, 1319, 1367, 1373, 1427, 1481, 1487, 1493, 1499, 1511, 1553] : List ℕ).prod == 1) →
    l.length = 1259 ∧ l.prod*99415440292927 ≤ (l.map (fun q => q-1)).prod*100000000000000 := by
  intro l he
  subst l
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem certp0 :
    ([11, 17, 29, 41, 47, 53, 71, 101, 113, 131, 149, 167, 173, 179, 191, 197, 251, 257, 269, 281, 293, 311, 317, 389, 401, 431, 449, 461, 467, 479, 491, 509, 521, 557, 593, 599, 641, 653, 677, 701, 719, 761, 773, 797, 827, 839, 857, 887, 911, 971, 977, 1031, 1091, 1097, 1109, 1151, 1163, 1181, 1217, 1229, 1289, 1301, 1319, 1367, 1373, 1427, 1481, 1487, 1493, 1499, 1511, 1553] : List ℕ).all (fun p =>
      let r := ((List.range (240005/(6*p)+1)).map (fun i => (6*i+2)*p+1)).filter (fun p : ℕ => p != 5 && (if p ≤ 490 then p.minFac == p else Nat.gcd p (Nat.factorial 490) == 1))
      decide ((p-1)*r.prod ≤ p*(r.map (fun q => q-1)).prod)) = true := by decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem cert0 :
    ∀ l : List ℕ, l = ((List.range (240005/6)).map (fun i => 6*i+5)).filter (fun p : ℕ => (fun p : ℕ => p != 5 && (if p ≤ 490 then p.minFac == p else Nat.gcd p (Nat.factorial 490) == 1)) p && Nat.gcd (p-1) ([11, 17, 29, 41, 47, 53, 71, 101, 113, 131, 149, 167, 173, 179, 191, 197, 251, 257, 269, 281, 293, 311, 317, 389, 401, 431, 449, 461, 467, 479, 491, 509, 521, 557, 593, 599, 641, 653, 677, 701, 719, 761, 773, 797, 827, 839, 857, 887, 911, 971, 977, 1031, 1091, 1097, 1109, 1151, 1163, 1181, 1217, 1229, 1289, 1301, 1319, 1367, 1373, 1427, 1481, 1487, 1493, 1499, 1511, 1553] : List ℕ).prod == 1) →
    l.length = 6836 ∧ l.prod*240005^26771 < 2*(l.map (fun q => q-1)).prod*(240005-1)^26771 := by
  let f := fun p : ℕ => (fun p : ℕ => p != 5 && (if p ≤ 490 then p.minFac == p else Nat.gcd p (Nat.factorial 490) == 1)) p && Nat.gcd (p-1) ([11, 17, 29, 41, 47, 53, 71, 101, 113, 131, 149, 167, 173, 179, 191, 197, 251, 257, 269, 281, 293, 311, 317, 389, 401, 431, 449, 461, 467, 479, 491, 509, 521, 557, 593, 599, 641, 653, 677, 701, 719, 761, 773, 797, 827, 839, 857, 887, 911, 971, 977, 1031, 1091, 1097, 1109, 1151, 1163, 1181, 1217, 1229, 1289, 1301, 1319, 1367, 1373, 1427, 1481, 1487, 1493, 1499, 1511, 1553] : List ℕ).prod == 1
  exact finish f 240005 6836 26771 559002996314015244327414270082135819366452 1000000000000000000000000000000000000000000 40000 rfl
       (merge f 0 32000 8000 5577 1259 5622899166034131723588752076 10000000000000000000000000000 99415440292927 100000000000000 32000 40000 6836 559002996314015244327414270082135819366452 1000000000000000000000000000000000000000000 rfl rfl rfl rfl rfl
        (merge f 0 16000 16000 2956 2621 57305053144887 100000000000000 98122222342548 100000000000000 16000 32000 5577 5622899166034131723588752076 10000000000000000000000000000 rfl rfl rfl rfl rfl
        piece0_0 piece0_1) piece0_2) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem run5 {N : ℕ} (he : N = 2*N.totient+3) (hr : ∀ q ∈ N.primeFactors, q%6=5)
    (h5 : 5 ∈ N.primeFactors) : ∀ S ⊆ N.primeFactors, S.card ≤ 32875 →
      (1:ℚ)/2 < (∏ p ∈ S, (1 - (p:ℚ)⁻¹)) * (1 - (636005:ℚ)⁻¹) := by
  have allowed (p : ℕ) (hp : p ∈ N.primeFactors) : (fun p : ℕ => p%5 != 1 && (if p ≤ 798 then p.minFac == p else Nat.gcd p (Nat.factorial 798) == 1)) p = true := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have good : (if p ≤ 798 then p.minFac == p else Nat.gcd p (Nat.factorial 798) == 1) = true := by
      by_cases h : p ≤ 798
      · simp [h,pr.minFac_eq]
      · simp [h,(pr.coprime_factorial_of_lt (lt_of_not_ge h)).gcd_eq_one]
    have avoid : p%5 ≠ 1 := by
      intro hx
      have div : 5 ∣ p-1 := by omega
      have dt := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
      rw [Nat.totient_prime pr] at dt
      have dn := Nat.dvd_of_mem_primeFactors h5
      rw [he] at dn
      exact (by decide : ¬ 5 ∣ 3) ((Nat.dvd_add_right (dvd_mul_of_dvd_right (div.trans dt) 2)).mp dn)
    simp [good,avoid]
  exact supported he hr 636005 13387 19774 32875 [17, 23, 29, 53, 83, 89, 113, 149, 173, 197, 257, 263, 269, 293, 317, 353, 359, 383, 389, 419, 449, 467, 479, 503, 509, 557, 563, 569, 593, 617, 653, 659, 677, 683, 773, 797, 809, 827, 857, 863, 887, 947, 977, 983, 1049, 1097, 1109, 1217, 1223, 1229, 1283, 1373, 1409, 1433, 1439, 1487, 1493, 1499, 1523, 1553, 1559, 1607, 1613, 1637, 1709, 1733, 1787, 1823, 1847, 1877, 1889, 1907, 1913, 1949, 1997, 2003, 2027, 2039, 2063, 2069, 2129, 2207, 2213, 2237, 2243, 2267, 2273, 2297, 2309, 2339, 2357, 2399, 2417, 2477, 2543, 2549, 2579, 2609, 2633, 2663, 2693, 2699, 2729, 2753, 2777, 2837, 2897, 2903, 2909, 2927, 2957, 2963, 3023, 3089, 3137, 3167, 3203, 3209, 3257, 3323, 3329, 3347, 3389, 3407, 3413, 3449, 3527, 3533, 3557, 3623, 3659, 3677, 3719, 3797, 3803, 3863, 3929, 3947, 3989, 4019, 4133, 4157, 4229, 4253, 4283, 4289, 4337, 4349, 4373, 4397, 4493, 4517, 4637, 4643, 4673, 4703, 4733, 4787, 4793, 4817, 4889, 4919, 4967, 5003, 5009, 5039, 5189, 5297, 5303, 5309, 5333, 5393, 5477, 5483, 5573, 5639, 5657, 5669, 5693, 5717, 5783, 5813, 5879, 5897, 5903, 5939, 5987, 6029, 6089, 6113, 6173, 6197, 6203, 6263, 6269, 6299, 6317, 6353, 6389, 6449, 6569, 6599, 6653, 6689, 6719, 6737, 6803, 6833, 6863, 6917, 6959, 6977, 6983, 7013, 7079, 7109, 7187, 7229, 7253, 7283, 7307, 7349, 7433, 7457, 7517, 7523, 7529, 7547, 7559, 7589, 7643, 7649, 7673, 7703, 7757, 7793, 7823, 7829, 7853, 7877, 7907, 7919, 7937, 7949, 8009, 8069, 8087, 8117, 8123, 8147, 8219, 8273, 8369, 8387, 8423, 8429, 8447, 8513, 8537, 8543, 8573, 8597, 8627, 8663, 8753, 8783, 8819, 8837, 8849, 8867, 8963, 8969, 8999, 9029, 9059, 9137, 9173, 9203, 9209, 9323, 9413, 9437, 9473, 9497, 9533]
    (fun p : ℕ => p%5 != 1 && (if p ≤ 798 then p.minFac == p else Nat.gcd p (Nat.factorial 798) == 1)) allowed (by decide) (by decide) (by decide +kernel) (by decide +kernel) certp5 cert5

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem run0 {N : ℕ} (he : N = 2*N.totient+3) (hr : ∀ q ∈ N.primeFactors, q%6=5)
    (h5 : 5 ∉ N.primeFactors) : ∀ S ⊆ N.primeFactors, S.card ≤ 33534 →
      (1:ℚ)/2 < (∏ p ∈ S, (1 - (p:ℚ)⁻¹)) * (1 - (240005:ℚ)⁻¹) := by
  have allowed (p : ℕ) (hp : p ∈ N.primeFactors) : (fun p : ℕ => p != 5 && (if p ≤ 490 then p.minFac == p else Nat.gcd p (Nat.factorial 490) == 1)) p = true := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have good : (if p ≤ 490 then p.minFac == p else Nat.gcd p (Nat.factorial 490) == 1) = true := by
      by_cases h : p ≤ 490
      · simp [h,pr.minFac_eq]
      · simp [h,(pr.coprime_factorial_of_lt (lt_of_not_ge h)).gcd_eq_one]
    have ne : p ≠ 5 := by rintro rfl; contradiction
    simp [good,ne]
  exact supported he hr 240005 6836 26771 33534 [11, 17, 29, 41, 47, 53, 71, 101, 113, 131, 149, 167, 173, 179, 191, 197, 251, 257, 269, 281, 293, 311, 317, 389, 401, 431, 449, 461, 467, 479, 491, 509, 521, 557, 593, 599, 641, 653, 677, 701, 719, 761, 773, 797, 827, 839, 857, 887, 911, 971, 977, 1031, 1091, 1097, 1109, 1151, 1163, 1181, 1217, 1229, 1289, 1301, 1319, 1367, 1373, 1427, 1481, 1487, 1493, 1499, 1511, 1553]
    (fun p : ℕ => p != 5 && (if p ≤ 490 then p.minFac == p else Nat.gcd p (Nat.factorial 490) == 1)) allowed (by decide) (by decide) (by decide +kernel) (by decide +kernel) certp0 cert0

end Charge

/-- When 5 is present, only cofactor supports with at least
32876 elements need the two simultaneous primality tests. -/
def H1 : Prop := ∀ M : ℕ, 3 < M → Squarefree M → 5 ∣ M →
    (∀ r ∈ M.primeFactors, r%6=5) →
    let k := M.primeFactors.card + 1
    Odd k → 32877 ≤ k →
    let d := 2*M.totient - M
    0 < d → d ∣ M-3 →
    let p := (M-3)/d+1
    (∀ r ∈ M.primeFactors, r < p) → p%6=5 →
    M*p ≤ 2^(2^(k-32856)) →
    ¬ (p.Prime ∧ (M.totient*(p-1)+3).Prime)

/-- Omitting 5 saves a further 659 doublings. -/
def H2 : Prop := ∀ M : ℕ, 3 < M → Squarefree M → ¬ 5 ∣ M →
    (∀ r ∈ M.primeFactors, r%6=5) →
    let k := M.primeFactors.card + 1
    Odd k → 33535 ≤ k →
    let d := 2*M.totient - M
    0 < d → d ∣ M-3 →
    let p := (M-3)/d+1
    (∀ r ∈ M.primeFactors, r < p) → p%6=5 →
    M*p ≤ 2^(2^(k-33515)) →
    ¬ (p.Prime ∧ (M.totient*(p-1)+3).Prime)

/-- Bounds for the full support, before eliminating the largest prime. -/
theorem bounds {N : ℕ} (sq : Squarefree N) (hr : ∀ p ∈ N.primeFactors, p%6=5)
    (he : N = 2*N.totient+3) :
    let k := N.primeFactors.card
    (5 ∈ N.primeFactors → 32875 < k ∧ N ≤ 2^(2^(k-32856))) ∧
    (5 ∉ N.primeFactors → 33534 < k ∧ N ≤ 2^(2^(k-33515))) := by
  have hs (p : ℕ) (hp : p ∈ N.primeFactors) : 5 ≤ p := by have := hr p hp; omega
  have hh : (∏ p ∈ N.primeFactors, p) = 2*(∏ p ∈ N.primeFactors, (p-1))+3 := by
    rw [Nat.prod_primeFactors_of_squarefree sq, ← totient_eq_prod_of_squarefree sq]
    exact he
  constructor
  · intro h5
    have ht := saved _ 32875 636005 (by decide) (by decide) (by decide) (by decide)
      hs hh (Charge.run5 he hr h5)
    rw [Nat.prod_primeFactors_of_squarefree sq] at ht
    exact ht
  intro h5
  have ht := saved _ 33534 240005 (by decide) (by decide) (by decide) (by decide)
    hs hh (Charge.run0 he hr h5)
  rw [Nat.prod_primeFactors_of_squarefree sq] at ht
  exact ht

theorem main : H1 → H2 → OMA.R_oeis_a067843_R1.H1 := by
  intro h1 h2 q hq hq4 h
  obtain ⟨sq,hr,ho,he⟩ := endpoint q hq hq4 h
  let N := 2*q-3
  have hlo (p : ℕ) (hp : p ∈ N.primeFactors) : 5 ≤ p := by have := hr p hp; omega
  obtain ⟨h5,h0⟩ := bounds sq hr he
  have hbig : 3 ≤ N.primeFactors.card := by
    by_cases hmem : 5 ∈ N.primeFactors
    · exact le_trans (by decide : 3 ≤ 32876) (h5 hmem).1
    exact le_trans (by decide : 3 ≤ 33535) (h0 hmem).1
  obtain ⟨M,p,hfac,hp,hmax,hs,hk,hm,hl,hdef⟩ := take_out sq he hbig hlo
  have hres (r : ℕ) (hrr : r ∈ M.primeFactors) : r%6=5 := by
    apply hr r
    rw [hfac]
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hrr,
      dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hrr) _,mul_ne_zero hs.ne_zero hp.ne_zero⟩
  have hpr : p%6=5 := by
    apply hr p
    rw [hfac]
    exact Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_left _ _,mul_ne_zero hs.ne_zero hp.ne_zero⟩
  change M.primeFactors.card + 1 = N.primeFactors.card at hk
  have hm5 : 5 ∈ N.primeFactors ↔ 5 ∣ M := by
    have hpp : 5 < p := by
      obtain ⟨r,hr'⟩ := card_pos.mp (show 0 < M.primeFactors.card by omega)
      have := hres r hr'
      have := hmax r hr'
      omega
    unfold N
    rw [hfac, Nat.mem_primeFactors]
    have hp5 : Nat.Prime 5 := by decide
    have hh : ¬ 5 ∣ p := fun h => (ne_of_lt hpp) ((Nat.prime_dvd_prime_iff_eq hp5 hp).mp h)
    simp [hp5, hp5.dvd_mul, hh, hs.ne_zero, hp.ne_zero]
  have hd : 0 < 2*M.totient-M := by omega
  have hdv : 2*M.totient-M ∣ M-3 := ⟨p-1,hdef.symm⟩
  have hpe : (M-3)/(2*M.totient-M)+1=p := by
    rw [← hdef, Nat.mul_div_cancel_left _ hd, Nat.sub_add_cancel hp.one_le]
  have hv := (recover hs hm hl hp hmax hdef).1
  have hq' : (M.totient*(p-1)+3).Prime := by rw [← hv, ← hfac,h]; exact hq
  change Odd N.primeFactors.card at ho
  rw [← hk] at ho
  by_cases hm' : 5 ∣ M
  · obtain ⟨ha,hb⟩ := h5 (hm5.mpr hm')
    unfold N at hk
    rw [← hk] at ha hb
    rw [hfac] at hb
    have hcard : 32877 ≤ M.primeFactors.card + 1 := by obtain ⟨j,hj⟩ := ho; omega
    have hw := h1 M hm hs hm' hres ho hcard hd hdv
    dsimp only at hw
    rw [hpe] at hw
    exact hw hmax hpr hb ⟨hp,hq'⟩
  obtain ⟨ha,hb⟩ := h0 (mt hm5.mp hm')
  unfold N at hk
  rw [← hk] at ha hb
  rw [hfac] at hb
  have hw := h2 M hm hs hm' hres ho ha hd hdv
  dsimp only at hw
  rw [hpe] at hw
  exact hw hmax hpr hb ⟨hp,hq'⟩

theorem exact_reduction : (H1 ∧ H2) ↔ OMA.R_oeis_a067843_R1.H1 := by
  constructor
  · exact fun ⟨h1,h2⟩ => main h1 h2
  intro h
  have impossible (M : ℕ) (hm : 3 < M) (hs : Squarefree M)
      (hd : 0 < 2*M.totient - M) (hv : 2*M.totient - M ∣ M-3) :
      let p := (M-3)/(2*M.totient-M)+1
      (∀ r ∈ M.primeFactors, r < p) → p%6=5 →
      ¬ (p.Prime ∧ (M.totient*(p-1)+3).Prime) := by
    rintro p hmax hpr ⟨hp,hq⟩
    have hdef : (2*M.totient-M)*(p-1)=M-3 := by
      unfold p
      rw [Nat.add_sub_cancel, Nat.mul_div_cancel' hv]
    obtain ⟨ht,he⟩ := recover hs hm (by omega) hp hmax hdef
    have h4 : (M.totient*(p-1)+3)%4=3 := by
      have ht2 := Nat.totient_even (show 2 < M by omega)
      obtain ⟨a,ha⟩ := ht2
      have hb : 2 ∣ p-1 := by omega
      obtain ⟨b,hb⟩ := hb
      rw [ha,hb,show (a+a)*(2*b)=4*(a*b) by ring]
      omega
    apply h _ hq h4
    have hx : 2*(M.totient*(p-1)+3)-3=M*p := by omega
    rw [hx,ht]
  constructor <;> intro M hm hs _ _ k _ _ d hd hv p hmax hr _
  · exact impossible M hm hs hd hv hmax hr
  · exact impossible M hm hs hd hv hmax hr

end OMA.R_oeis_a067843_R1_H1_R3
