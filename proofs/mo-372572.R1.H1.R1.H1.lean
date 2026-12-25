import OMAReductions.R_mo_372572_R1_H1_R1

-- Step mo-372572.R1.H1.R1.H1: hypothesis H1 of reduction mo-372572.R1.H1.R1
-- Credit: @Stewasev

private def primes63 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307]

private def isPrime307 (k : ℕ) : Bool :=
  decide (2 ≤ k) && (List.range 18).all (fun d => d < 2 || k < d * d || k % d != 0)

private theorem isPrime307_iff {k : ℕ} (hk : k ≤ 307) : isPrime307 k = true ↔ k.Prime := by
  simp only [isPrime307, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨hk2, hd⟩
    by_contra hnp
    have hsq : k.minFac ^ 2 ≤ k := Nat.minFac_sq_le_self (by omega) hnp
    have hp : k.minFac.Prime := Nat.minFac_prime (by omega)
    have hlt18 : k.minFac < 18 := by
      by_contra hge
      have h18 : 18 * 18 ≤ k.minFac * k.minFac := Nat.mul_le_mul (by omega) (by omega)
      rw [sq] at hsq; omega
    have h1 := hd k.minFac hlt18
    have h2 : ¬ k.minFac < 2 := by have := hp.two_le; omega
    have h3 : ¬ k < k.minFac * k.minFac := by rw [sq] at hsq; omega
    simp only [h2, h3, false_or] at h1
    exact h1 (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd k))
  · intro hp
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases h2 : d < 2
    · left; left; exact h2
    by_cases hsq : k < d * d
    · left; right; exact hsq
    · right
      intro hmod
      have hdvd : d ∣ k := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
      · omega
      · have : 2 * d ≤ d * d := Nat.mul_le_mul_right d hp.two_le
        omega

private def checkChain (prev : ℕ) : List ℕ → Bool
  | [] => true
  | q :: qs =>
    decide (prev < q) && decide (q ≤ 307) && isPrime307 q &&
    (List.range (q - prev - 1)).all (fun d => !isPrime307 (prev + 1 + d)) &&
    checkChain q qs

private theorem primes63_chain : checkChain 1 primes63 = true := by decide

private theorem count_range_zero {a b : ℕ} (hab : a ≤ b)
    (hnone : ∀ x, a ≤ x → x < b → ¬ x.Prime) :
    Nat.count Nat.Prime b = Nat.count Nat.Prime a := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · rw [Nat.count_succ, if_neg (hnone b (by omega) (by omega)), Nat.add_zero]
      exact ih (by omega) (fun x hx1 hx2 => hnone x hx1 (by omega))

private theorem checkChain_sound :
    ∀ (qs : List ℕ) (prev cnt : ℕ),
      checkChain prev qs = true →
      Nat.count Nat.Prime (prev + 1) = cnt →
      ∀ i < qs.length,
        (qs.getD i 0).Prime ∧ Nat.count Nat.Prime (qs.getD i 0) = cnt + i := by
  intro qs
  induction qs with
  | nil => intro prev cnt _ _ i hi; simp at hi
  | cons q qs ih =>
    intro prev cnt hch hcnt i hi
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, Bool.not_eq_true'] at hch
    rcases hch with ⟨⟨⟨⟨hlt, hle307⟩, hqp⟩, hgap⟩, hrest⟩
    have hqprime : q.Prime := (isPrime307_iff hle307).mp hqp
    have hqcnt : Nat.count Nat.Prime q = cnt := by
      rw [← hcnt]
      apply count_range_zero (by omega)
      intro x hx1 hx2 hxprime
      have hd : x - (prev + 1) < q - prev - 1 := by omega
      have hfalse := hgap (x - (prev + 1)) hd
      have hxeq : prev + 1 + (x - (prev + 1)) = x := by omega
      rw [hxeq] at hfalse
      have htrue := (isPrime307_iff (by omega)).mpr hxprime
      rw [htrue] at hfalse
      cases hfalse
    cases i with
    | zero =>
      exact ⟨hqprime, by simpa using hqcnt⟩
    | succ i =>
      simp only [List.length_cons] at hi
      have hcnt' : Nat.count Nat.Prime (q + 1) = cnt + 1 := by
        rw [Nat.count_succ, if_pos hqprime, hqcnt]
      have hres := ih q (cnt + 1) hrest hcnt' i (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres

private theorem p_eq_primes63 {i : ℕ} (hi : i < 63) :
    OMA.S_mo_372572.p i = primes63.getD i 0 := by
  have hcnt2 : Nat.count Nat.Prime 2 = 0 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  have h := checkChain_sound primes63 1 0 primes63_chain hcnt2 i (by simpa [primes63] using hi)
  have hnth : Nat.nth Nat.Prime (Nat.count Nat.Prime (primes63.getD i 0)) = primes63.getD i 0 :=
    Nat.nth_count h.1
  rw [h.2, Nat.zero_add] at hnth
  exact hnth

private def c1 (k : ℕ) : ℕ :=
  (List.range k).countP (fun i => primes63.getD i 0 % 3 != primes63.getD (i + 1) 0 % 3)

private def c2 (k : ℕ) : ℕ :=
  (List.range k).countP (fun i => primes63.getD i 0 % 3 == primes63.getD (i + 1) 0 % 3)

private theorem c2_le_c1 : (List.range 62).all (fun k => decide (c2 k ≤ c1 k)) = true := by
  decide

private theorem finset_eq_range_of_downward {S : Finset ℕ}
    (hdown : ∀ a b, a < b → b ∈ S → a ∈ S) : S = Finset.range S.card := by
  by_contra hne
  have hsub : ¬ S ⊆ Finset.range S.card := by
    intro h
    exact hne (Finset.eq_of_subset_of_card_le h (by simp))
  rw [Finset.not_subset] at hsub
  rcases hsub with ⟨b, hbS, hbnot⟩
  simp only [Finset.mem_range, not_lt] at hbnot
  have hsub2 : Finset.range (S.card + 1) ⊆ S := by
    intro a ha
    rw [Finset.mem_range] at ha
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ ha) with hlt | rfl
    · exact hdown a b (lt_of_lt_of_le hlt hbnot) hbS
    · rcases lt_or_eq_of_le hbnot with hlt | rfl
      · exact hdown S.card b hlt hbS
      · exact hbS
  have := Finset.card_le_card hsub2
  simp at this

theorem OMA.solution : OMA.R_mo_372572_R1_H1_R1.H1 := by
  intro n hn
  have hmono : StrictMono OMA.S_mo_372572.p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hp62 : OMA.S_mo_372572.p 62 = 307 := by
    rw [p_eq_primes63 (by omega)]; rfl
  let S := (Finset.range n).filter (fun i => OMA.S_mo_372572.p (i + 1) ≤ n)
  have hSdown : ∀ a b, a < b → b ∈ S → a ∈ S := by
    intro a b hab hb
    simp only [S, Finset.mem_filter, Finset.mem_range] at hb ⊢
    exact ⟨lt_trans hab hb.1, le_trans (le_of_lt (hmono (by omega))) hb.2⟩
  have hSeq : S = Finset.range S.card := finset_eq_range_of_downward hSdown
  have hSlt61 : ∀ i ∈ S, i < 61 := by
    intro i hi
    simp only [S, Finset.mem_filter, Finset.mem_range] at hi
    by_contra hge
    have h62 : 62 ≤ i + 1 := by omega
    have := hmono.monotone h62
    omega
  have hcard : S.card ≤ 61 := by
    have hsub : S ⊆ Finset.range 61 := fun i hi => Finset.mem_range.mpr (hSlt61 i hi)
    simpa using Finset.card_le_card hsub
  have hf1 : OMA.S_mo_372572.f1 n = c1 S.card := by
    rw [OMA.S_mo_372572.f1, c1]
    have heq : (Finset.range n).filter (fun i => OMA.S_mo_372572.p (i + 1) ≤ n ∧
        OMA.S_mo_372572.p i % 3 ≠ OMA.S_mo_372572.p (i + 1) % 3) =
        ((List.range S.card).filter (fun i =>
          primes63.getD i 0 % 3 != primes63.getD (i + 1) 0 % 3)).toFinset := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter,
        List.mem_range, bne_iff_ne, ne_eq]
      constructor
      · rintro ⟨hin, hp, hne⟩
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin, hp⟩
        have hik : i < S.card := Finset.mem_range.mp (hSeq ▸ hiS)
        have hi61 : i < 61 := hSlt61 i hiS
        rw [p_eq_primes63 (by omega), p_eq_primes63 (by omega)] at hne
        exact ⟨hik, hne⟩
      · rintro ⟨hik, hne⟩
        have hiS : i ∈ S := hSeq.symm ▸ Finset.mem_range.mpr hik
        have hi61 : i < 61 := hSlt61 i hiS
        simp only [S, Finset.mem_filter, Finset.mem_range] at hiS
        exact ⟨hiS.1, hiS.2, by rwa [p_eq_primes63 (by omega), p_eq_primes63 (by omega)]⟩
    rw [heq, List.toFinset_card_of_nodup ((List.nodup_range).filter _), List.countP_eq_length_filter]
  have hf2 : OMA.S_mo_372572.f2 n = c2 S.card := by
    rw [OMA.S_mo_372572.f2, c2]
    have heq : (Finset.range n).filter (fun i => OMA.S_mo_372572.p (i + 1) ≤ n ∧
        OMA.S_mo_372572.p i % 3 = OMA.S_mo_372572.p (i + 1) % 3) =
        ((List.range S.card).filter (fun i =>
          primes63.getD i 0 % 3 == primes63.getD (i + 1) 0 % 3)).toFinset := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter,
        List.mem_range, beq_iff_eq]
      constructor
      · rintro ⟨hin, hp, hne⟩
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin, hp⟩
        have hik : i < S.card := Finset.mem_range.mp (hSeq ▸ hiS)
        have hi61 : i < 61 := hSlt61 i hiS
        rw [p_eq_primes63 (by omega), p_eq_primes63 (by omega)] at hne
        exact ⟨hik, hne⟩
      · rintro ⟨hik, hne⟩
        have hiS : i ∈ S := hSeq.symm ▸ Finset.mem_range.mpr hik
        have hi61 : i < 61 := hSlt61 i hiS
        simp only [S, Finset.mem_filter, Finset.mem_range] at hiS
        exact ⟨hiS.1, hiS.2, by rwa [p_eq_primes63 (by omega), p_eq_primes63 (by omega)]⟩
    rw [heq, List.toFinset_card_of_nodup ((List.nodup_range).filter _), List.countP_eq_length_filter]
  rw [hf1, hf2]
  have h := List.all_eq_true.mp c2_le_c1 S.card (List.mem_range.mpr (by omega))
  exact of_decide_eq_true h
