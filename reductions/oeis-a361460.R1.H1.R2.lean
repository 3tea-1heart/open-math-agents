import OMAReductions.R_oeis_a361460_R1

-- Reduction oeis-a361460.R1.H1.R2 of step oeis-a361460.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a361460_R1_H1_R2

/-!
## Reusing a prime at several indices of the LCM recurrence

Put c(i) = b(i−1), for i ≥ 2. A prime r ≥ 5 first contributes a factor
1+r to x at i = r. In fact, before a first failure, every multiple i of r
also contributes 1+r if no prime t < i has r dividing 1+t. Indeed, such a t
would be necessary for r to divide x(i−1). Without r in x(i−1), the quotient
c(i) must be a multiple of r, so the induction hypothesis forces c(i) = r.

H1 asks for one prime in a progression below p². The theorem first_obstruction
proves that even this restricted problem requires H1. H2 is a finite product
test at higher powers. It allows different multiples of the same prime and
uses the full contribution from each factor. For instance 103 alone at
indices 103, 206, 309, 412 and 515 supplies five factors of 13.

For comparison see S. Ruiz-Cabello, arXiv:1504.05041, Conjecture 3 and
Propositions 4 and 5. Using k distinct primes r with p dividing 1+r
and r < p^(k+1) suffices for the product test by taking i = r, since
a prime r ≥ 5 has no earlier prime t with r dividing 1+t. The repeated
index construction allows other witnesses. Both general bounds remain open.

To see why the tests suffice, suppose c(n+1) is composite and let p be its
least prime factor. Write n+1 = d c(n+1) with d = gcd(x n,n+1). Whenever
p^j divides d we have p^(j+2) ≤ n+1. The product test or H1 then supplies
p^(j+1) in x n and hence in d. This would give arbitrarily large divisors of d.
-/

open Finset

open OMA.S_oeis_a361460
open OMA.R_oeis_a361460_R1 (x_succ b_eq)
open scoped Classical

/-- The first prime in the progression must occur before the square. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p →
    ∃ r : ℕ, r.Prime ∧ 5 ≤ r ∧ r < p^2 ∧ p ∣ 1+r

/-- Higher powers via products of forced factors at distinct indices. -/
def H2 : Prop := ∀ p k : ℕ, p.Prime → 3 ≤ p → 2 ≤ k →
    ∃ (S : Finset ℕ) (f : ℕ → ℕ),
      (∀ i ∈ S, 2 ≤ i ∧ i < p^(k+1) ∧ (f i).Prime ∧ 5 ≤ f i ∧ f i ∣ i ∧
        (∀ t : ℕ, t.Prime → t < i → ¬ f i ∣ 1+t)) ∧
      p^k ∣ ∏ i ∈ S, (1+f i)

lemma step_eq (n : ℕ) (hn : 1 ≤ n) : x (n+1) = x n * (1 + b n) := by
  rw [b_eq n hn, x_succ n hn]

private lemma grow {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : x i ∣ x j := by
  induction j, hij using Nat.le_induction with
  | base => exact dvd_refl _
  | succ n h ih => rw [step_eq n (hi.trans h)]; exact dvd_mul_of_dvd_left ih _

private lemma gc (n : ℕ) (hn : 1 ≤ n) : (x n).gcd (n+1) * b n = n+1 := by
  rw [b_eq n hn, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]

private lemma bdvd {n : ℕ} (hn : 1 ≤ n) : b n ∣ n+1 := by
  exact ⟨_,(gc n hn).symm.trans (mul_comm _ _)⟩

private lemma bpos {n : ℕ} (hn : 1 ≤ n) : 0 < b n :=
  Nat.pos_of_dvd_of_pos (bdvd hn) (by omega)

private lemma next_even (j : ℕ) (hj : 1 ≤ j) : b (2*j+1) ∣ b j := by
  have hodd := bdvd (n := 2*j) (by omega)
  have hd : 2 ∣ 1 + b (2*j) := by
    have : ¬ 2 ∣ b (2*j) := fun h => (by omega : ¬ 2 ∣ 2*j+1) (h.trans hodd)
    omega
  have h2 : 2 * x j ∣ x (2*j+1) := by
    rw [step_eq _ (by omega), mul_comm 2]
    exact mul_dvd_mul (grow hj (by omega)) hd
  have he : 2 * Nat.gcd (x j) (j+1) ∣ (x (2*j+1)).gcd (2*j+1+1) := by
    refine Nat.dvd_gcd ((mul_dvd_mul_left 2 (Nat.gcd_dvd_left _ _)).trans h2) ?_
    rw [show 2*j+1+1 = 2*(j+1) by omega]
    exact mul_dvd_mul_left 2 (Nat.gcd_dvd_right _ _)
  obtain ⟨t, ht⟩ := he
  refine ⟨t,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 * (x j).gcd (j+1) from
    Nat.mul_pos (by decide) (Nat.gcd_pos_of_pos_right _ (by omega)))
  calc
    _ = 2 * (j+1) := by rw [mul_assoc, gc j hj]
    _ = (x (2*j+1)).gcd (2*j+1+1) * b (2*j+1) := by rw [gc _ (by omega)];omega
    _ = _ := by rw [ht];ring

private lemma inherit_good (j : ℕ) (hj : 1 ≤ j) (h : b j = 1 ∨ (b j).Prime) :
    b (2*j+1) = 1 ∨ (b (2*j+1)).Prime := by
  have hd := next_even j hj
  rcases h with h|h
  · rw [h] at hd
    exact Or.inl (Nat.eq_one_of_dvd_one hd)
  rcases h.eq_one_or_self_of_dvd _ hd with h'|h'
  · exact Or.inl h'
  · exact Or.inr (h'.symm ▸ h)

private lemma prime_step (n : ℕ) (hn : 1 ≤ n) (hp : (n+1).Prime) :
    b n = 1 ∨ (b n).Prime := by
  rcases hp.eq_one_or_self_of_dvd _ (bdvd hn) with h|h
  · exact Or.inl h
  · exact Or.inr (h.symm ▸ hp)

private lemma origin (n : ℕ) (hn : 1 ≤ n)
    (prev : ∀ j : ℕ, 1 ≤ j → j < n → b j = 1 ∨ (b j).Prime)
    (r : ℕ) (hr : r.Prime) (h3 : 3 ≤ r) (hd : r ∣ x n) :
    ∃ t : ℕ, t.Prime ∧ t ≤ n ∧ r ∣ 1+t := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hle := Nat.le_of_dvd (show 0 < x 1 by decide) hd
    rw [show x 1 = 1 by decide] at hle
    omega
  | succ n hn ih =>
    rw [step_eq n hn] at hd
    rcases hr.dvd_mul.mp hd with ha|ha
    · obtain ⟨t,ht,hlt,hdiv⟩ := ih (fun j hj hjn => prev j hj (by omega)) ha
      exact ⟨t,ht,by omega,hdiv⟩
    · rcases prev n hn (by omega) with he|he
      · rw [he] at ha
        have := Nat.le_of_dvd (by decide) ha
        omega
      exact ⟨b n,he,Nat.le_of_dvd (by omega) (bdvd hn),ha⟩

private lemma forced (n : ℕ)
    (prev : ∀ j : ℕ, 1 ≤ j → j < n → b j = 1 ∨ (b j).Prime)
    (i r : ℕ) (hi : 2 ≤ i) (hle : i ≤ n) (hr : r.Prime) (h3 : 3 ≤ r)
    (hd : r ∣ i) (hfree : ∀ t : ℕ, t.Prime → t < i → ¬ r ∣ 1+t) :
    b (i-1) = r := by
  have hno : ¬ r ∣ x (i-1) := by
    intro h
    obtain ⟨t,ht,hlt,hdiv⟩ := origin (i-1) (by omega)
      (fun j hj hjn => prev j hj (by omega)) r hr h3 h
    exact hfree t ht (by omega) hdiv
  have hdiv : r ∣ b (i-1) := by
    rw [show i = i-1+1 by omega] at hd
    rw [← gc (i-1) (by omega)] at hd
    exact (hr.dvd_mul.mp hd).resolve_left (fun h => hno (h.trans (Nat.gcd_dvd_left _ _)))
  rcases prev (i-1) (by omega) (by omega) with he|hp
  · rw [he] at hdiv
    exact (hr.ne_one (Nat.eq_one_of_dvd_one hdiv)).elim
  exact ((hp.eq_one_or_self_of_dvd r hdiv).resolve_left hr.ne_one).symm

private lemma part_prod (n : ℕ) (hn : 1 ≤ n) (S : Finset ℕ) (f : ℕ → ℕ)
    (hs : ∀ i ∈ S, 2 ≤ i ∧ i ≤ n ∧ b (i-1) = f i) :
    (∏ i ∈ S, (1+f i)) ∣ x n := by
  induction n, hn using Nat.le_induction generalizing S with
  | base =>
    have : S = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => by
      obtain ⟨hl,hu,_⟩ := hs i hi
      omega
    simp [this]
  | succ n hn ih =>
    rw [step_eq n hn]
    by_cases h : n+1 ∈ S
    · have hi := ih (S.erase (n+1)) (by
        intro i hi
        obtain ⟨hne,hi⟩ := mem_erase.mp hi
        obtain ⟨hl,hu,he⟩ := hs i hi
        exact ⟨hl, by omega, he⟩)
      have he := (hs (n+1) h).2.2
      simp only [Nat.add_sub_cancel] at he
      rw [← prod_erase_mul _ _ h, he]
      exact mul_dvd_mul hi (dvd_refl _)
    · apply dvd_mul_of_dvd_left
      apply ih
      intro i hi
      obtain ⟨hl,hu,he⟩ := hs i hi
      have hne : i ≠ n+1 := fun e => h (e ▸ hi)
      exact ⟨hl,by omega,he⟩

private lemma free_prime (r : ℕ) (hr : r.Prime) (h5 : 5 ≤ r) :
    ∀ t : ℕ, t.Prime → t < r → ¬ r ∣ 1+t := by
  intro t ht hlt hd
  have hle := Nat.le_of_dvd (by omega) hd
  have he := hr.odd_of_ne_two (by omega)
  have ho := ht.odd_of_ne_two (by omega)
  simp only [Nat.odd_iff] at he ho
  omega

private lemma supply (small : H1) (higher : H2) (n : ℕ) (hn : 1 ≤ n)
    (prev : ∀ j : ℕ, 1 ≤ j → j < n → b j = 1 ∨ (b j).Prime)
    (p k : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) (hk : 1 ≤ k) (hle : p^(k+1) ≤ n+1) :
    p^k ∣ x n := by
  by_cases h1 : k = 1
  · subst k
    change p^2 ≤ n+1 at hle
    have hw : ∃ r : ℕ, r.Prime ∧ 5 ≤ r ∧ r < p^2 ∧ p ∣ 1+r := by
      by_cases h5 : 5 ≤ p
      · exact small p hp h5
      have he : p = 3 := by
        have : p ≠ 4 := by intro h;rw [h] at hp;norm_num at hp
        omega
      subst p
      exact ⟨5,by decide,by decide,by decide,by decide⟩
    obtain ⟨r,hr,h5,hlt,hd⟩ := hw
    have hrn : r ≤ n := by omega
    have hf := forced n prev r r (by omega) hrn hr (by omega) (dvd_refl _) (free_prime r hr h5)
    have he : x r = x (r-1) * (1+r) := by
      have hh := step_eq (r-1) (by omega)
      rw [Nat.sub_add_cancel (by omega),hf] at hh
      exact hh
    rw [pow_one]
    apply dvd_trans _ (grow (by omega) hrn)
    rw [he]
    exact dvd_mul_of_dvd_right hd _
  obtain ⟨S,f,hs,hprod⟩ := higher p k hp h3 (by omega)
  refine hprod.trans (part_prod n hn S f ?_)
  intro i hi
  obtain ⟨hl,hu,hr,h5,hd,hfree⟩ := hs i hi
  exact ⟨hl,by omega,forced n prev i (f i) hl (by omega) hr (by omega) hd hfree⟩

private lemma no_bad_odd (small : H1) (higher : H2) (n : ℕ) (hn : 1 ≤ n)
    (ho : Odd (n+1)) (prev : ∀ j : ℕ, 1 ≤ j → j < n → b j = 1 ∨ (b j).Prime) :
    b n = 1 ∨ (b n).Prime := by
  by_contra! bad
  let p := (b n).minFac
  let d := (x n).gcd (n+1)
  have hp : p.Prime := Nat.minFac_prime bad.1
  have hpb : p ∣ b n := Nat.minFac_dvd _
  have h3 : 3 ≤ p := by
    have hodd := (Odd.of_dvd_nat ho (hpb.trans (bdvd hn)))
    rw [Nat.odd_iff] at hodd
    have := hp.two_le
    omega
  have hsq : p^2 ≤ b n := Nat.minFac_sq_le_self (bpos hn) bad.2
  have hd : 0 < d := Nat.gcd_pos_of_pos_right _ (by omega)
  have allpow (k : ℕ) : p^k ∣ d := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hle : p^(k+1+1) ≤ n+1 := by
        rw [show k+1+1 = k+2 by omega, pow_add]
        exact (Nat.mul_le_mul (Nat.le_of_dvd hd ih) hsq).trans_eq (gc n hn)
      have hmul : p^(k+1) ∣ n+1 := by
        rw [pow_succ]
        exact (mul_dvd_mul ih hpb).trans (dvd_of_eq (gc n hn))
      exact Nat.dvd_gcd (supply small higher n hn prev p (k+1) hp h3 (by omega) hle) hmul
  have hu := Nat.le_of_dvd hd (allpow d)
  exact (Nat.lt_two_pow_self (n := d)).not_ge ((Nat.pow_le_pow_left hp.two_le d).trans hu)

private lemma propagate
    (odd_step : ∀ n : ℕ, 1 ≤ n → ¬ (n+1).Prime → Even n →
      (∀ j : ℕ, 1 ≤ j → j < n → b j = 1 ∨ (b j).Prime) → b n = 1 ∨ (b n).Prime)
    (n : ℕ) (hn : 1 ≤ n) : b n = 1 ∨ (b n).Prime := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hp : (n+1).Prime
    · exact prime_step n hn hp
    rcases Nat.even_or_odd n with he|⟨j,hj⟩
    · exact odd_step n hn hp he (fun i hi hlt => ih i hlt hi)
    have hj1 : 1 ≤ j := by
      by_contra! hj0
      have : n = 1 := by omega
      rw [this] at hp
      exact hp Nat.prime_two
    rw [hj]
    exact inherit_good j hj1 (ih j (by omega) hj1)

/-- The square threshold is necessary already for this even-index statement. -/
lemma first_obstruction (sol : OMA.R_oeis_a361460_R1.H1) : H1 := by
  have allgood : ∀ n : ℕ, 1 ≤ n → b n = 1 ∨ (b n).Prime :=
    propagate (fun n hn hc he _ => sol n hn hc he)
  intro p hp h5
  let n := p^2 - 1
  have hs : n+1 = p^2 := Nat.sub_add_cancel (by nlinarith)
  have hn : 1 ≤ n := by nlinarith [hs]
  have hd : p ∣ x n := by
    by_contra h
    have hg : Nat.gcd (x n) (n+1) = 1 := by
      rw [hs]
      exact (hp.coprime_iff_not_dvd.mpr h).symm.pow_right 2
    have hb : b n = p^2 := by rw [b_eq n hn,hg,Nat.div_one,hs]
    have good := allgood n hn
    rw [hb,pow_two] at good
    rcases good with h1 | hprime
    · nlinarith
    have hfactor := hprime.eq_one_or_self_of_dvd p (dvd_mul_right _ _)
    rcases hfactor with h1 | h2 <;> nlinarith
  obtain ⟨r,hr,hle,hdiv⟩ := origin n hn (fun j hj _ => allgood j hj) p hp (by omega) hd
  have hr5 : 5 ≤ r := by
    have := Nat.le_of_dvd (by omega) hdiv
    have h4 : r ≠ 4 := by intro h; rw [h] at hr;norm_num at hr
    omega
  exact ⟨r,hr,hr5,by omega,hdiv⟩

/-- One prime can supply the whole product via its first k multiples. -/
lemma repeated_factor {p k r : ℕ} (hr : r.Prime) (hr5 : 5 ≤ r)
    (hd : p ∣ 1+r) (hk : k*r < p^(k+1))
    (hfree : ∀ t : ℕ, t.Prime → t < k*r → ¬ r ∣ 1+t) :
    ∃ (S : Finset ℕ) (f : ℕ → ℕ),
      (∀ i ∈ S, 2 ≤ i ∧ i < p^(k+1) ∧ (f i).Prime ∧ 5 ≤ f i ∧ f i ∣ i ∧
        (∀ t : ℕ, t.Prime → t < i → ¬ f i ∣ 1+t)) ∧
      p^k ∣ ∏ i ∈ S, (1+f i) := by
  let g := fun a : ℕ => (a+1)*r
  have hinj : Function.Injective g := by
    intro i j he
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_right hr.pos he)
  refine ⟨(range k).image g,fun _ => r,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have hlo : r ≤ g j := by dsimp [g]; nlinarith
    have hu : g j ≤ k*r := Nat.mul_le_mul_right r (mem_range.mp hj)
    exact ⟨by omega,hu.trans_lt hk,hr,hr5,dvd_mul_left _ _,
      fun t ht hlt => hfree t ht (hlt.trans_le hu)⟩
  · rw [prod_const,card_image_of_injective _ hinj,card_range]
    exact pow_dvd_pow_of_dvd hd _

/-- A certificate using all five multiples of 103 up to 515. -/
lemma five_from_one :
    ∃ (S : Finset ℕ) (f : ℕ → ℕ),
      (∀ i ∈ S, 2 ≤ i ∧ i < 13^(5+1) ∧ (f i).Prime ∧ 5 ≤ f i ∧ f i ∣ i ∧
        (∀ t : ℕ, t.Prime → t < i → ¬ f i ∣ 1+t)) ∧
      13^5 ∣ ∏ i ∈ S, (1+f i) := by
  apply repeated_factor (r := 103) (by norm_num) (by decide) (by decide) (by decide)
  intro t ht hlt hdiv
  obtain ⟨u,hu⟩ := hdiv
  have : t = 102 ∨ t = 205 ∨ t = 308 ∨ t = 411 ∨ t = 514 := by omega
  rcases this with h|h|h|h|h <;> rw [h] at ht <;> norm_num at ht

theorem main : H1 → H2 → OMA.R_oeis_a361460_R1.H1 := by
  intro small higher n hn _ _
  apply propagate _ n hn
  intro m hm _ he prev
  have ho : Odd (m+1) := by
    obtain ⟨k,hk⟩ := he
    exact ⟨k,by omega⟩
  exact no_bad_odd small higher m hm ho prev
end OMA.R_oeis_a361460_R1_H1_R2
