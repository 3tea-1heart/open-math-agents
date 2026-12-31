import OMAStatements.S_oeis_a367504

open OMA.S_oeis_a367504

private lemma gpf_pos (n : ℕ) : 0 < greatestPrimeFactor n :=
  Nat.zero_lt_one.trans_le (le_max_left _ _)

private lemma gpf_dvd (n : ℕ) : greatestPrimeFactor n ∣ n := by
  unfold greatestPrimeFactor
  by_cases h : n.primeFactors.Nonempty
  · obtain ⟨p, hp, hpe⟩ := Finset.sup_mem_of_nonempty (f := id) h
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    rw [show n.primeFactors.sup id = p from hpe.symm, max_eq_right (by omega)]
    exact Nat.dvd_of_mem_primeFactors hp
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sup_empty]; simp

private lemma gpf_eq {n q : ℕ} (hn : 0 < n) (hq : q.Prime) (hd : q ∣ n)
    (hb : ∀ p, p.Prime → p ∣ n → p ≤ q) : greatestPrimeFactor n = q :=
  le_antisymm
    (max_le (by have := hq.two_le; omega) (Finset.sup_le fun p hp =>
      hb p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)))
    ((Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hq, hd, hn.ne'⟩)).trans (le_max_right _ _))

private lemma gpf_two : greatestPrimeFactor 2 = 2 :=
  gpf_eq (by decide) Nat.prime_two dvd_rfl fun _ _ hd => Nat.le_of_dvd (by decide) hd

private lemma all_even {a : ℕ → ℕ} (ha : IsCommasSequence a) (n : ℕ) : 2 ∣ a n := by
  by_contra h
  have hq : ¬ 2 ∣ greatestPrimeFactor (a n) := fun hh => h (hh.trans (gpf_dvd _))
  have hm : (a (n + 1)).minFac % 2 = a (n + 1) % 2 := by
    by_cases h2 : 2 ∣ a (n + 1)
    · rw [(Nat.minFac_eq_two_iff _).mpr h2, Nat.mod_eq_zero_of_dvd h2]
    · have hf : ¬ 2 ∣ (a (n + 1)).minFac := fun hh => h2 (hh.trans (Nat.minFac_dvd _))
      rw [Nat.dvd_iff_mod_eq_zero] at h2 hf; omega
  rw [Nat.dvd_iff_mod_eq_zero] at h hq
  have hd := congrArg (· % 2) (ha.2.2 n)
  rw [Nat.mul_mod, show greatestPrimeFactor (a n) % 2 = 1 by omega, hm, one_mul, Nat.mod_mod] at hd
  rcases le_total (a (n + 1)) (a n) with hle | hle
  · rw [Nat.dist_eq_sub_of_le hle] at hd; omega
  · rw [Nat.dist_eq_sub_of_le_right hle] at hd; omega

private lemma next_cases {a : ℕ → ℕ} (ha : IsCommasSequence a) (n : ℕ) :
    a (n + 1) = a n + 2 * greatestPrimeFactor (a n) ∨
      a (n + 1) + 2 * greatestPrimeFactor (a n) = a n := by
  have hd := ha.2.2 n
  rw [(Nat.minFac_eq_two_iff _).mpr (all_even ha (n + 1)), mul_comm _ 2] at hd
  rcases le_total (a (n + 1)) (a n) with hle | hle
  · rw [Nat.dist_eq_sub_of_le hle] at hd; exact Or.inr (by omega)
  · rw [Nat.dist_eq_sub_of_le_right hle] at hd; exact Or.inl (by omega)

private def Smooth (q t : ℕ) : Prop :=
  ∀ j, 0 < j → j ≤ t → ∀ p, p.Prime → p ∣ j → p ≤ q

private lemma gpf_scaled {q t : ℕ} (hq : q.Prime) (ht : 0 < t) (hs : Smooth q t) :
    greatestPrimeFactor (2 * q * t) = q :=
  gpf_eq (by positivity [hq.pos]) hq ⟨2 * t, by ring⟩ fun p hp hd => by
    rcases hp.dvd_mul.mp hd with hd | hd
    · rcases hp.dvd_mul.mp hd with hd | hd
      · exact ((Nat.dvd_prime_two_le Nat.prime_two hp.two_le).mp hd) ▸ hq.two_le
      · exact ((Nat.dvd_prime_two_le hq hp.two_le).mp hd).le
    · exact hs t ht le_rfl p hp hd

private lemma proposed_phase (n : ℕ) :
    ∃ q t, q.Prime ∧ 0 < t ∧ proposed (n + 1) = 2 * q * t ∧ Smooth q t := by
  induction n with
  | zero =>
    exact ⟨3, 1, Nat.prime_three, by decide, by norm_num [proposed, gpf_two],
      fun j hj hj1 _ _ hd => (Nat.le_of_dvd hj hd).trans (by omega)⟩
  | succ n ih =>
    obtain ⟨q, t, hq, ht, hx, hs⟩ := ih
    have hx' : proposed (n + 2) = 2 * q * (t + 1) := by
      rw [proposed, hx, gpf_scaled hq ht hs]; ring
    by_cases h : ∀ p, p.Prime → p ∣ t + 1 → p ≤ q
    · refine ⟨q, t + 1, hq, by omega, hx', fun j hj hjt p hp hd => ?_⟩
      by_cases h1 : j ≤ t
      · exact hs j hj h1 p hp hd
      · exact h p hp (show j = t + 1 by omega ▸ hd)
    · push Not at h
      obtain ⟨r, hr, hrd, hqr⟩ := h
      have hle : r ≤ t + 1 := Nat.le_of_dvd (by omega) hrd
      have he : t + 1 = r := by
        by_contra hne
        exact (not_le_of_gt hqr) (hs r hr.pos (by omega) r hr dvd_rfl)
      exact ⟨r, q, hr, hq.pos, by rw [hx', he]; ring,
        fun j hj hjq _ _ hd => (Nat.le_of_dvd hj hd).trans (hjq.trans hqr.le)⟩

private lemma descending_impossible {a : ℕ → ℕ} (ha : IsCommasSequence a)
    {q : ℕ} (hq : q.Prime) (t : ℕ) :
    ∀ n, Smooth q t → a n = 2 * q * (t + 1) → a (n + 1) = 2 * q * t → False := by
  induction t with
  | zero => intro n _ _ hc; have := ha.2.1 (n + 1); omega
  | succ t ih =>
    intro n hs hp hc
    have hg : greatestPrimeFactor (a (n + 1)) = q := hc ▸ gpf_scaled hq (by omega) hs
    rcases next_cases ha (n + 1) with h | h
    · have : a (n + 2) = a n := by rw [h, hg, hc, hp]; ring
      have := ha.1 this; omega
    · exact ih (n + 1) (fun j hj hjt => hs j hj (by omega)) hc (by rw [hg, hc] at h; linarith only [h])

theorem OMA.solution : type_of% @OMA.S_oeis_a367504.main := by
  have p_even : ∀ n, 2 ∣ proposed n := fun n => by
    induction n with
    | zero => decide
    | succ _ ih => exact Nat.dvd_add ih ⟨_, rfl⟩
  have p_pos : ∀ n, 0 < proposed n := fun n => by
    induction n with
    | zero => decide
    | succ _ ih => rw [proposed]; omega
  have p_mono : StrictMono proposed := strictMono_nat_of_lt_succ fun n => by
    have := gpf_pos (proposed n); rw [proposed]; omega
  refine ⟨⟨p_mono.injective, p_pos, fun n => ?_⟩, fun a ha n hpre => ?_⟩
  · rw [(Nat.minFac_eq_two_iff _).mpr (p_even (n + 1)),
      Nat.dist_eq_sub_of_le_right (p_mono.monotone (Nat.le_succ n)),
      proposed, Nat.add_sub_cancel_left, mul_comm]
  · cases n with
    | zero => exact Nat.le_of_dvd (ha.2.1 0) (all_even ha 0)
    | succ n =>
      have he := hpre n (Nat.lt_succ_self n)
      rcases next_cases ha n with h | h
      · rw [proposed, he, h]
      · cases n with
        | zero =>
          have h0 : proposed 0 = 2 := rfl
          rw [← he, h0, gpf_two] at h; omega
        | succ n =>
          obtain ⟨q, t, hq, ht, hp, hs⟩ := proposed_phase n
          obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
          rw [← he, hp, gpf_scaled hq ht hs] at h
          exact (descending_impossible ha hq u (n + 1)
            (fun j hj hju => hs j hj (by omega)) (he.symm.trans hp) (by linarith only [h])).elim
