import OMAReductions.R_oeis_a282173_c2_R1

namespace OMA.P_oeis_a282173_c2_R1_H1

open Finset

private lemma four_pow_le_choose_central (n : ℕ) :
    4 ^ n ≤ (2 * n + 1) * (2 * n).choose n := by
  have h4 : (4 : ℕ) ^ n = 2 ^ (2 * n) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  rw [h4, ← Nat.sum_range_choose (2 * n)]
  calc
    ∑ i ∈ range (2 * n + 1), (2 * n).choose i
      ≤ ∑ _i ∈ range (2 * n + 1), (2 * n).choose n := by
        refine sum_le_sum fun i _ => ?_
        simpa [Nat.mul_div_right n (by decide : 0 < 2)] using Nat.choose_le_middle i (2 * n)
    _ = (2 * n + 1) * (2 * n).choose n := by simp

private lemma choose_odd_le_four_pow (t : ℕ) :
    (2 * t + 1).choose t ≤ 4 ^ t := by
  have hsym : (2 * t + 1).choose (t + 1) = (2 * t + 1).choose t := by
    have h := Nat.choose_symm (show t ≤ 2 * t + 1 by omega)
    simpa [show 2 * t + 1 - t = t + 1 by omega] using h
  have hsub : ({t, t + 1} : Finset ℕ) ⊆ range (2 * t + 2) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact mem_range.mpr (by omega)
  have hsum : ∑ i ∈ ({t, t + 1} : Finset ℕ), (2 * t + 1).choose i ≤
      ∑ i ∈ range (2 * t + 2), (2 * t + 1).choose i :=
    sum_le_sum_of_subset hsub
  rw [sum_pair (by omega : t ≠ t + 1), hsym, Nat.sum_range_choose (2 * t + 1)] at hsum
  have hpow : (2 : ℕ) ^ (2 * t + 1) = 2 * 4 ^ t := by
    rw [pow_succ, show (2 : ℕ) ^ (2 * t) = 4 ^ t by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]]
    ring
  omega

private lemma primorial_le_four_pow (m : ℕ) :
    (∏ p ∈ (Icc 1 m).filter Nat.Prime, p) ≤ 4 ^ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm2 : m ≤ 2
    · interval_cases m <;> decide
    · rcases Nat.mod_two_eq_zero_or_one m with heven | hodd
      · have hnp : ¬ m.Prime := by
          intro hp
          rcases hp.eq_two_or_odd with rfl | h1 <;> omega
        have hEq : (Icc 1 m).filter Nat.Prime = (Icc 1 (m - 1)).filter Nat.Prime := by
          ext p
          simp only [mem_filter, mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            refine ⟨⟨h1, ?_⟩, hp⟩
            by_contra hlt
            have hpm : p = m := by omega
            exact hnp (hpm ▸ hp)
          · rintro ⟨⟨h1, h2⟩, hp⟩
            exact ⟨⟨h1, by omega⟩, hp⟩
        rw [hEq]
        exact (ih (m - 1) (by omega)).trans (Nat.pow_le_pow_right (by decide) (by omega))
      · set t := m / 2
        have hm : m = 2 * t + 1 := by omega
        have ht : 1 ≤ t := by omega
        let A := (Icc 1 (t + 1)).filter Nat.Prime
        let B := (Ioc (t + 1) (2 * t + 1)).filter Nat.Prime
        have hdisj : Disjoint A B := by
          refine disjoint_left.mpr fun p hpA hpB => ?_
          have h1 := (mem_Icc.mp (mem_filter.mp hpA).1).2
          have h2 := (mem_Ioc.mp (mem_filter.mp hpB).1).1
          omega
        have hunion : (Icc 1 m).filter Nat.Prime = A ∪ B := by
          ext p
          simp only [A, B, mem_union, mem_filter, mem_Icc, mem_Ioc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            by_cases hle : p ≤ t + 1
            · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
            · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
          · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
        have hA : ∏ p ∈ A, p ≤ 4 ^ (t + 1) := ih (t + 1) (by omega)
        have hBdvd : (∏ p ∈ B, p) ∣ (2 * t + 1).choose t := by
          have hmem_dvd : ∀ p ∈ B, p ∣ (2 * t + 1).choose t := by
            intro p hp
            have hmem := mem_filter.mp hp
            have hrange := mem_Ioc.mp hmem.1
            have hprime : p.Prime := hmem.2
            have hfact : (2 * t + 1).choose t * t.factorial * (t + 1).factorial =
                (2 * t + 1).factorial := by
              have h := Nat.choose_mul_factorial_mul_factorial (show t ≤ 2 * t + 1 by omega)
              simpa [show 2 * t + 1 - t = t + 1 by omega] using h
            have hdvd : p ∣ (2 * t + 1).choose t * t.factorial * (t + 1).factorial := by
              rw [hfact]
              exact Nat.dvd_factorial hprime.pos hrange.2
            have hnd1 : ¬ p ∣ (t + 1).factorial := by
              rw [hprime.dvd_factorial]
              omega
            have hnd2 : ¬ p ∣ t.factorial := by
              rw [hprime.dvd_factorial]
              omega
            rcases hprime.dvd_mul.mp hdvd with h1 | h2
            · rcases hprime.dvd_mul.mp h1 with h3 | h4
              · exact h3
              · exact (hnd2 h4).elim
            · exact (hnd1 h2).elim
          have hprimeB : ∀ p ∈ B, p.Prime := fun p hp => (mem_filter.mp hp).2
          suffices ∀ S : Finset ℕ, (∀ p ∈ S, p ∣ (2 * t + 1).choose t) →
              (∀ p ∈ S, p.Prime) → (∏ p ∈ S, p) ∣ (2 * t + 1).choose t from
            this B hmem_dvd hprimeB
          intro S
          induction S using Finset.induction_on with
          | empty => intro _ _; simp
          | @insert a s has ihs =>
            intro hdvdS hprS
            rw [prod_insert has]
            have ha_p : a.Prime := hprS a (mem_insert_self a s)
            have hs_p : ∀ q ∈ s, q.Prime := fun q hq => hprS q (mem_insert_of_mem hq)
            have hcop : a.Coprime (∏ q ∈ s, q) := by
              refine Nat.Coprime.prod_right fun q hq => ?_
              exact (Nat.coprime_primes ha_p (hs_p q hq)).mpr (fun heq => has (heq ▸ hq))
            exact hcop.mul_dvd_of_dvd_of_dvd (hdvdS a (mem_insert_self a s))
              (ihs (fun q hq => hdvdS q (mem_insert_of_mem hq)) hs_p)
        have hB : ∏ p ∈ B, p ≤ 4 ^ t :=
          (Nat.le_of_dvd (Nat.choose_pos (by omega)) hBdvd).trans (choose_odd_le_four_pow t)
        rw [hunion, prod_union hdisj, hm]
        calc
          (∏ p ∈ A, p) * (∏ p ∈ B, p) ≤ 4 ^ (t + 1) * 4 ^ t := Nat.mul_le_mul hA hB
          _ = 4 ^ (2 * t + 1) := by rw [← pow_add, show t + 1 + t = 2 * t + 1 by omega]

private lemma factorization_factorial_eq {p : ℕ} (hp : p.Prime) (n L : ℕ)
    (hL : n < p ^ (L + 1)) :
    (n.factorial).factorization p = ∑ i ∈ Icc 1 L, n / p ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (Nat.lt_of_succ_lt hL)
    rw [Nat.factorial_succ,
      Nat.factorization_mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n),
      Finsupp.add_apply, ih']
    have hdiv : ∀ i ∈ Icc 1 L,
        (n + 1) / p ^ i = n / p ^ i + if p ^ i ∣ n + 1 then 1 else 0 := by
      intro i _
      have hd : 0 < p ^ i := pow_pos hp.pos i
      by_cases h : p ^ i ∣ n + 1
      · rw [if_pos h]
        obtain ⟨q, hq⟩ := h
        have hqpos : 1 ≤ q := by
          rcases eq_or_ne q 0 with rfl | hne
          · simp at hq
          · omega
        have h1 : (n + 1) / p ^ i = q := by
          rw [hq, Nat.mul_div_cancel_left _ hd]
        have h2 : n / p ^ i = q - 1 := by
          refine Nat.div_eq_of_lt_le ?_ ?_
          · have : (q - 1) * p ^ i + p ^ i = q * p ^ i := by
              rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hqpos]
            nlinarith
          · rw [Nat.sub_add_cancel hqpos, mul_comm]
            omega
        omega
      · rw [if_neg h, add_zero]
        set q := n / p ^ i
        set r := n % p ^ i
        have hdm : p ^ i * q + r = n := Nat.div_add_mod n (p ^ i)
        have hrm : r < p ^ i := Nat.mod_lt n hd
        have hr1 : r + 1 < p ^ i := by
          by_contra hge
          have heq : r + 1 = p ^ i := by omega
          exact h ⟨q + 1, by nlinarith⟩
        exact Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
    rw [sum_congr rfl hdiv, sum_add_distrib, add_comm]
    congr 1
    have hle : (n + 1).factorization p ≤ L := by
      have hpow : p ^ ((n + 1).factorization p) ≤ n + 1 :=
        Nat.le_of_dvd (Nat.succ_pos n) (Nat.ordProj_dvd (n + 1) p)
      have hlt : p ^ ((n + 1).factorization p) < p ^ (L + 1) := lt_of_le_of_lt hpow hL
      have := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
      omega
    have hfilt : (Icc 1 L).filter (fun i => p ^ i ∣ n + 1) =
        Icc 1 ((n + 1).factorization p) := by
      ext i
      simp only [mem_filter, mem_Icc, hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero n),
        Nat.succ_eq_add_one]
      omega
    rw [← sum_filter, sum_const, hfilt, Nat.card_Icc]
    simp

private lemma factorization_centralBinom_eq {p : ℕ} (hp : p.Prime) (n L : ℕ)
    (hL : 2 * n < p ^ (L + 1)) :
    ((2 * n).choose n).factorization p =
      ∑ i ∈ Icc 1 L, (2 * n / p ^ i - 2 * (n / p ^ i)) := by
  have hfact : (2 * n).choose n * n.factorial * n.factorial = (2 * n).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    simpa [show 2 * n - n = n by omega] using h
  have hne1 : (2 * n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hne2 : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hfacEq : ((2 * n).choose n).factorization p +
      2 * (n.factorial).factorization p = ((2 * n).factorial).factorization p := by
    have h := congrArg (fun m => m.factorization p) hfact
    rw [Nat.factorization_mul (mul_ne_zero hne1 hne2) hne2,
      Nat.factorization_mul hne1 hne2, Finsupp.add_apply, Finsupp.add_apply] at h
    omega
  rw [factorization_factorial_eq hp (2 * n) L hL,
    factorization_factorial_eq hp n L (by omega)] at hfacEq
  have hsum : (∑ i ∈ Icc 1 L, (2 * n / p ^ i - 2 * (n / p ^ i))) +
      2 * ∑ i ∈ Icc 1 L, n / p ^ i = ∑ i ∈ Icc 1 L, 2 * n / p ^ i := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hle : 2 * (n / p ^ i) ≤ 2 * n / p ^ i := by
      rw [Nat.le_div_iff_mul_le (pow_pos hp.pos i)]
      have h1 := Nat.div_mul_le_self n (p ^ i)
      linarith
    exact Nat.sub_add_cancel hle
  omega

private lemma centralBinom_pow_factorization_le {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : 0 < n) :
    p ^ (((2 * n).choose n).factorization p) ≤ 2 * n := by
  let L := Nat.log p (2 * n)
  have hL : 2 * n < p ^ (L + 1) := Nat.lt_pow_succ_log_self hp.one_lt (2 * n)
  have hfac := factorization_centralBinom_eq hp n L hL
  have hleL : ((2 * n).choose n).factorization p ≤ L := by
    rw [hfac]
    calc
      ∑ i ∈ Icc 1 L, (2 * n / p ^ i - 2 * (n / p ^ i))
        ≤ ∑ _i ∈ Icc 1 L, 1 := by
          refine sum_le_sum fun i _ => ?_
          have hpos : 0 < p ^ i := pow_pos hp.pos i
          have h1 : 2 * n < p ^ i * (2 * (n / p ^ i) + 2) := by
            have hlt : n < p ^ i * (n / p ^ i + 1) := by
              have := Nat.lt_div_mul_add hpos (a := n)
              linarith
            linarith
          have h2 : 2 * n / p ^ i < 2 * (n / p ^ i) + 2 :=
            (Nat.div_lt_iff_lt_mul hpos).mpr (by linarith)
          omega
      _ = L := by simp [Nat.card_Icc]
  exact (Nat.pow_le_pow_right hp.pos hleL).trans (Nat.pow_log_le_self p (by omega))

private lemma centralBinom_factorization_le_one {p : ℕ} (hp : p.Prime) (n : ℕ)
    (hsq : 2 * n < p ^ 2) :
    ((2 * n).choose n).factorization p ≤ 1 := by
  have hfac := factorization_centralBinom_eq hp n 1 hsq
  rw [hfac]
  simp only [Icc_self, sum_singleton, pow_one]
  have hpos : 0 < p := hp.pos
  have hlt : n < p * (n / p + 1) := by
    have := Nat.lt_div_mul_add hpos (a := n)
    linarith
  have h2 : 2 * n / p < 2 * (n / p) + 2 :=
    (Nat.div_lt_iff_lt_mul hpos).mpr (by linarith)
  omega

private lemma centralBinom_factorization_eq_zero_mid {p : ℕ} (hp : p.Prime) (n : ℕ)
    (hn : 5 ≤ n) (hlo : 2 * n < 3 * p) (hhi : p ≤ n) :
    ((2 * n).choose n).factorization p = 0 := by
  have hsq : 2 * n < p ^ 2 := by nlinarith
  have hfac := factorization_centralBinom_eq hp n 1 hsq
  rw [hfac]
  simp only [Icc_self, sum_singleton, pow_one]
  have h1 : n / p = 1 :=
    Nat.div_eq_of_lt_le (by omega) (by omega)
  have h2 : 2 * n / p = 2 := by
    have hge : 2 * p ≤ 2 * n := by omega
    have hlt : 2 * n < 3 * p := hlo
    rw [Nat.div_eq_of_lt_le hge hlt]
  omega

private lemma centralBinom_factorization_eq_zero_hi {p : ℕ} (hp : p.Prime) (n : ℕ)
    (hhi : 2 * n < p) :
    ((2 * n).choose n).factorization p = 0 := by
  have hfac := factorization_centralBinom_eq hp n 0 (by simpa using hhi)
  rw [hfac]
  simp

private lemma card_primes_le (s : ℕ) :
    ((Icc 1 s).filter Nat.Prime).card ≤ s / 2 + 1 := by
  let S := (Icc 1 s).filter Nat.Prime
  have h1 : S.card ≤ (S.erase 2).card + 1 := by
    by_cases h2 : 2 ∈ S
    · rw [card_erase_add_one h2]
    · rw [erase_eq_of_notMem h2]
      omega
  have h2 : (S.erase 2).card ≤ (Icc 1 (s / 2)).card := by
    refine Finset.card_le_card_of_injOn (fun p => p / 2) ?_ ?_
    · intro p hp
      rw [mem_coe, mem_erase, mem_filter, mem_Icc] at hp
      obtain ⟨hne2, ⟨_, hps⟩, hprime⟩ := hp
      have hge3 : 3 ≤ p := by
        have := hprime.two_le
        omega
      change p / 2 ∈ (Icc 1 (s / 2) : Set ℕ)
      rw [mem_coe, mem_Icc]
      omega
    · intro p hp q hq heq
      dsimp only at heq
      rw [mem_coe, mem_erase, mem_filter] at hp hq
      have hop := hp.2.2.odd_of_ne_two hp.1
      have hoq := hq.2.2.odd_of_ne_two hq.1
      obtain ⟨a, ha⟩ := hop
      obtain ⟨b, hb⟩ := hoq
      omega
  rw [Nat.card_Icc] at h2
  change S.card ≤ s / 2 + 1
  omega

private lemma exp_margin (k : ℕ) (hk : 10 ≤ k) :
    2 * (k + 2) + 2 * (k + 1) * (2 ^ (k / 2) + 1) ≤ 2 ^ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk10 : k = 10
    · subst hk10; decide
    · by_cases hk11 : k = 11
      · subst hk11; decide
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        have hm : 10 ≤ m := by omega
        have hprev := ih m (by omega) hm
        have hdiv : (m + 2) / 2 = m / 2 + 1 := by omega
        have hpow1 : (2 : ℕ) ^ ((m + 2) / 2) = 2 * 2 ^ (m / 2) := by
          rw [hdiv, pow_succ']
        have hpow2 : (2 : ℕ) ^ (m + 2) = 4 * 2 ^ m := by
          rw [pow_add]
          ring
        have hpos : 1 ≤ 2 ^ (m / 2) := Nat.one_le_pow _ _ (by decide)
        rw [hpow1, hpow2]
        nlinarith

private lemma sqrt_two_pow_div_two_le (k : ℕ) :
    Nat.sqrt (2 ^ (k + 1)) / 2 ≤ 2 ^ (k / 2) := by
  have hsq : 2 ^ (k + 1) ≤ (2 * 2 ^ (k / 2)) ^ 2 := by
    calc
      2 ^ (k + 1) ≤ 2 ^ ((k / 2 + 1) * 2) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      _ = (2 ^ (k / 2 + 1)) ^ 2 := by rw [pow_mul]
      _ = (2 * 2 ^ (k / 2)) ^ 2 := by rw [show (2 : ℕ) ^ (k / 2 + 1) = 2 * 2 ^ (k / 2) by rw [pow_succ']]
  have hsqrt : Nat.sqrt (2 ^ (k + 1)) ≤ 2 * 2 ^ (k / 2) := by
    by_contra hgt
    have h1 : 2 * 2 ^ (k / 2) + 1 ≤ Nat.sqrt (2 ^ (k + 1)) := by omega
    have h2 : Nat.sqrt (2 ^ (k + 1)) * Nat.sqrt (2 ^ (k + 1)) ≤ 2 ^ (k + 1) :=
      Nat.sqrt_le (2 ^ (k + 1))
    have h3 : (2 * 2 ^ (k / 2) + 1) * (2 * 2 ^ (k / 2) + 1) ≤
        Nat.sqrt (2 ^ (k + 1)) * Nat.sqrt (2 ^ (k + 1)) := Nat.mul_le_mul h1 h1
    have h4 : 2 * 2 ^ (k / 2) * (2 * 2 ^ (k / 2)) <
        (2 * 2 ^ (k / 2) + 1) * (2 * 2 ^ (k / 2) + 1) := by
      set a := 2 * 2 ^ (k / 2)
      have : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by ring
      omega
    rw [sq] at hsq
    omega
  omega

end OMA.P_oeis_a282173_c2_R1_H1

open Finset OMA.P_oeis_a282173_c2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a282173_c2_R1.H1 := by
  intro k hk
  let n := 2 ^ k
  have hn1024 : 1024 ≤ n := by
    simpa [n] using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hn5 : 5 ≤ n := by omega
  have h2n : 2 * n = 2 ^ (k + 1) := by
    dsimp [n]
    rw [pow_succ']
  let C := (2 * n).choose n
  have hCpos : 0 < C := Nat.choose_pos (by omega)
  let s := Nat.sqrt (2 * n)
  have hs_le : s ≤ 2 * n / 3 := by
    have hsq : s * s ≤ 2 * n := Nat.sqrt_le (2 * n)
    have hdiv3 : 2 * n ≤ 3 * (2 * n / 3) + 2 := by omega
    nlinarith
  have h23_le : 2 * n / 3 ≤ n := by omega
  let S1 := (Icc 1 s).filter Nat.Prime
  let S2 := (Ioc s (2 * n / 3)).filter Nat.Prime
  let S3 := (Ioc n (2 * n)).filter Nat.Prime
  have hsub : C.primeFactors ⊆ S1 ∪ (S2 ∪ S3) := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hfac_ne : C.factorization p ≠ 0 := by
      rw [Nat.mem_primeFactors] at hp
      exact Finsupp.mem_support_iff.mp (Nat.support_factorization C ▸ Nat.mem_primeFactors.mpr hp)
    have hp_le : p ≤ 2 * n := by
      by_contra hgt
      exact hfac_ne (centralBinom_factorization_eq_zero_hi hprime n (by omega))
    have hp_ge1 : 1 ≤ p := hprime.pos
    by_cases h1 : p ≤ s
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp_ge1, h1⟩, hprime⟩)
    · by_cases h2 : p ≤ 2 * n / 3
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, h2⟩, hprime⟩))
      · by_cases h3 : p ≤ n
        · exfalso
          exact hfac_ne (centralBinom_factorization_eq_zero_mid hprime n hn5 (by omega) h3)
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hp_le⟩, hprime⟩))
  have hdisj23 : Disjoint S2 S3 := by
    refine disjoint_left.mpr fun p hp2 hp3 => ?_
    have a := (mem_Ioc.mp (mem_filter.mp hp2).1).2
    have b := (mem_Ioc.mp (mem_filter.mp hp3).1).1
    omega
  have hdisj1 : Disjoint S1 (S2 ∪ S3) := by
    refine disjoint_left.mpr fun p hp1 hp23 => ?_
    have a := (mem_Icc.mp (mem_filter.mp hp1).1).2
    rcases mem_union.mp hp23 with hp2 | hp3
    · have b := (mem_Ioc.mp (mem_filter.mp hp2).1).1; omega
    · have b := (mem_Ioc.mp (mem_filter.mp hp3).1).1; omega
  have hC_eq : C = ∏ p ∈ C.primeFactors, p ^ (C.factorization p) := by
    have h := Nat.prod_factorization_pow_eq_self hCpos.ne'
    simpa [Finsupp.prod, Nat.support_factorization] using h.symm
  have hC_le : C ≤ (∏ p ∈ S1, p ^ (C.factorization p)) *
      ((∏ p ∈ S2, p ^ (C.factorization p)) * (∏ p ∈ S3, p ^ (C.factorization p))) := by
    calc
      C = ∏ p ∈ C.primeFactors, p ^ (C.factorization p) := hC_eq
      _ ≤ ∏ p ∈ S1 ∪ (S2 ∪ S3), p ^ (C.factorization p) := by
        refine prod_le_prod_of_subset_of_one_le' hsub fun p hp _ => ?_
        have hprime : p.Prime := by
          rcases mem_union.mp hp with hp1 | hp23
          · exact (mem_filter.mp hp1).2
          · rcases mem_union.mp hp23 with hp2 | hp3
            · exact (mem_filter.mp hp2).2
            · exact (mem_filter.mp hp3).2
        exact Nat.one_le_pow _ _ hprime.pos
      _ = (∏ p ∈ S1, p ^ (C.factorization p)) *
          ((∏ p ∈ S2, p ^ (C.factorization p)) * (∏ p ∈ S3, p ^ (C.factorization p))) := by
        rw [prod_union hdisj1, prod_union hdisj23]
  have hP1 : ∏ p ∈ S1, p ^ (C.factorization p) ≤ 2 ^ ((k + 1) * (s / 2 + 1)) := by
    calc
      ∏ p ∈ S1, p ^ (C.factorization p)
        ≤ ∏ _p ∈ S1, 2 ^ (k + 1) := by
          refine prod_le_prod' fun p hp => ?_
          rw [← h2n]
          exact centralBinom_pow_factorization_le (mem_filter.mp hp).2 n (by omega)
      _ = (2 ^ (k + 1)) ^ S1.card := by simp
      _ = 2 ^ ((k + 1) * S1.card) := by rw [← pow_mul]
      _ ≤ 2 ^ ((k + 1) * (s / 2 + 1)) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left _ (card_primes_le s))
  have hP2 : ∏ p ∈ S2, p ^ (C.factorization p) ≤ 2 ^ (2 * (2 * n / 3)) := by
    have hS2_sub : S2 ⊆ (Icc 1 (2 * n / 3)).filter Nat.Prime := by
      intro p hp
      obtain ⟨hr, hpr⟩ := mem_filter.mp hp
      obtain ⟨hl, hu⟩ := mem_Ioc.mp hr
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos, hu⟩, hpr⟩
    calc
      ∏ p ∈ S2, p ^ (C.factorization p)
        ≤ ∏ p ∈ S2, p := by
          refine prod_le_prod' fun p hp => ?_
          have hpr := (mem_filter.mp hp).2
          have hgt : s < p := (mem_Ioc.mp (mem_filter.mp hp).1).1
          have hsq : 2 * n < p ^ 2 := by
            have := Nat.lt_succ_sqrt (2 * n)
            have : s + 1 ≤ p := by omega
            nlinarith
          have hle1 := centralBinom_factorization_le_one hpr n hsq
          simpa using Nat.pow_le_pow_right hpr.pos hle1
      _ ≤ ∏ p ∈ (Icc 1 (2 * n / 3)).filter Nat.Prime, p :=
        prod_le_prod_of_subset_of_one_le' hS2_sub fun p hp _ => (mem_filter.mp hp).2.pos
      _ ≤ 4 ^ (2 * n / 3) := primorial_le_four_pow (2 * n / 3)
      _ = 2 ^ (2 * (2 * n / 3)) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  have hP3 : ∏ p ∈ S3, p ^ (C.factorization p) ≤ 2 ^ ((k + 1) * S3.card) := by
    calc
      ∏ p ∈ S3, p ^ (C.factorization p)
        ≤ ∏ _p ∈ S3, 2 ^ (k + 1) := by
          refine prod_le_prod' fun p hp => ?_
          rw [← h2n]
          exact centralBinom_pow_factorization_le (mem_filter.mp hp).2 n (by omega)
      _ = (2 ^ (k + 1)) ^ S3.card := by simp
      _ = 2 ^ ((k + 1) * S3.card) := by rw [← pow_mul]
  have hlower : 2 ^ (2 * n) ≤ 2 ^ (k + 2) * C := by
    have h1 := four_pow_le_choose_central n
    have h4 : (4 : ℕ) ^ n = 2 ^ (2 * n) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    have h2 : 2 * n + 1 ≤ 2 ^ (k + 2) := by
      have : 2 ^ (k + 2) = 4 * n := by dsimp [n]; rw [pow_add]; ring
      omega
    rw [h4] at h1
    exact h1.trans (Nat.mul_le_mul_right C h2)
  have hcomb : 2 ^ (2 * n) ≤
      2 ^ ((k + 2) + (k + 1) * (s / 2 + 1) + 2 * (2 * n / 3) + (k + 1) * S3.card) := by
    calc
      2 ^ (2 * n) ≤ 2 ^ (k + 2) * C := hlower
      _ ≤ 2 ^ (k + 2) * ((∏ p ∈ S1, p ^ (C.factorization p)) *
          ((∏ p ∈ S2, p ^ (C.factorization p)) * (∏ p ∈ S3, p ^ (C.factorization p)))) :=
        Nat.mul_le_mul_left _ hC_le
      _ ≤ 2 ^ (k + 2) * (2 ^ ((k + 1) * (s / 2 + 1)) *
          (2 ^ (2 * (2 * n / 3)) * 2 ^ ((k + 1) * S3.card))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hP1 (Nat.mul_le_mul hP2 hP3))
      _ = 2 ^ ((k + 2) + (k + 1) * (s / 2 + 1) + 2 * (2 * n / 3) + (k + 1) * S3.card) := by
        simp only [← pow_add, add_assoc]
  have hexp : 2 * n ≤ (k + 2) + (k + 1) * (s / 2 + 1) + 2 * (2 * n / 3) + (k + 1) * S3.card :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcomb
  have hsdiv : s / 2 ≤ 2 ^ (k / 2) := by
    dsimp [s]
    rw [h2n]
    exact sqrt_two_pow_div_two_le k
  have hmargin : 2 * (k + 2) + 2 * ((k + 1) * (s / 2 + 1)) ≤ n := by
    have h1 := exp_margin k hk
    have h2 : (k + 1) * (s / 2 + 1) ≤ (k + 1) * (2 ^ (k / 2) + 1) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right hsdiv 1)
    change 2 * (k + 2) + 2 * ((k + 1) * (s / 2 + 1)) ≤ 2 ^ k
    linarith
  have hdiv3 : 3 * (2 * n / 3) ≤ 2 * n := Nat.mul_div_le (2 * n) 3
  change n ≤ 6 * (k + 1) * S3.card
  linarith
