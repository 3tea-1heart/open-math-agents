import OMAReductions.R_oeis_a361629_R1

-- Step oeis-a361629.R1.H2: hypothesis H2 of reduction oeis-a361629.R1
-- Credit: @vika527

section Proof
open OMA.S_oeis_a361629

private lemma le_foldr_max : ∀ (l : List ℕ) {x : ℕ}, x ∈ l → x ≤ l.foldr max 0
  | [], _, h => nomatch h
  | y :: ys, x, h => by
    simp only [List.mem_cons] at h
    simp only [List.foldr_cons]
    rcases h with rfl | h
    · exact le_max_left _ _
    · exact (le_foldr_max ys h).trans (le_max_right _ _)

private lemma tab_length (N : ℕ) : (tab N).length = N := by
  induction N with
  | zero => rfl
  | succ N ih => simp [tab, ih]

private lemma tab_getD_eq_a : ∀ (N k : ℕ), 1 ≤ k → k ≤ N → (tab N).getD (k - 1) 0 = a k
  | 0, k, hk1, hk0 => by omega
  | N + 1, k, hk1, hkN => by
    by_cases h : k = N + 1
    · subst k
      rfl
    · have hkN' : k ≤ N := by omega
      have hlt : k - 1 < (tab N).length := by rw [tab_length]; omega
      calc (tab (N + 1)).getD (k - 1) 0
          = (tab N ++ [next (tab N)]).getD (k - 1) 0 := rfl
        _ = (tab N).getD (k - 1) 0 := by
            rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hlt]
            exact List.getElem_append_left hlt
        _ = a k := tab_getD_eq_a N k hk1 hkN'

private lemma a_eq_next (n : ℕ) (hn : 1 ≤ n) : a n = next (tab (n - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hlen : (tab m).length = m := tab_length m
  simp only [a, tab, Nat.add_sub_cancel]
  rw [List.getD_eq_getElem _ _ (by simp [hlen])]
  simp [hlen]

private lemma a_one : a 1 = 1 := by
  rw [a_eq_next 1 le_rfl]
  simp [next, tab_length]

private lemma a_two : a 2 = 2 := by
  rw [a_eq_next 2 (by omega)]
  simp [next, tab_length]

private lemma mem_tab_iff (N x : ℕ) : x ∈ tab N ↔ ∃ k, 1 ≤ k ∧ k ≤ N ∧ a k = x := by
  constructor
  · intro hx
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
    have hlen : idx < N := by simpa [tab_length] using hidx
    refine ⟨idx + 1, by omega, by omega, ?_⟩
    rw [← tab_getD_eq_a N (idx + 1) (by omega) (by omega), Nat.add_sub_cancel]
    rw [List.getD_eq_getElem _ _ hidx]
  · rintro ⟨k, hk1, hkN, rfl⟩
    have hlt : k - 1 < (tab N).length := by rw [tab_length]; omega
    rw [← tab_getD_eq_a N k hk1 hkN, List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem hlt

private lemma mem_tab_mono {N M x : ℕ} (hNM : N ≤ M) (hx : x ∈ tab N) : x ∈ tab M := by
  rw [mem_tab_iff] at hx ⊢
  obtain ⟨k, hk1, hkN, rfl⟩ := hx
  exact ⟨k, hk1, hkN.trans hNM, rfl⟩

private lemma bestPrime_spec {x y : ℕ} (hx : 1 ≤ x) (hy : 2 ≤ y) :
    (bestPrime x y).Prime ∧ bestPrime x y ∣ x * y := by
  set P := (x * y).primeFactors
  set S := if ∃ p ∈ P, cnt x y p = 1 then 1 else 2
  set F := P.filter (fun p => cnt x y p = S)
  have hxy : 2 ≤ x * y := by nlinarith
  have hF : F.Nonempty := by
    by_cases h1 : ∃ p ∈ P, cnt x y p = 1
    · obtain ⟨p, hp, hc⟩ := h1
      refine ⟨p, Finset.mem_filter.mpr ⟨hp, ?_⟩⟩
      simp [S, show ∃ q ∈ P, cnt x y q = 1 from ⟨p, hp, hc⟩, hc]
    · obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : x * y ≠ 1)
      have hpP : p ∈ P := Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩
      have hne1 : cnt x y p ≠ 1 := fun hc => h1 ⟨p, hpP, hc⟩
      have hor : p ∣ x ∨ p ∣ y := hp.dvd_mul.mp hd
      have hc2 : cnt x y p = 2 := by
        unfold cnt at hne1 ⊢
        by_cases hpx : p ∣ x <;> by_cases hpy : p ∣ y <;> simp_all
      refine ⟨p, Finset.mem_filter.mpr ⟨hpP, ?_⟩⟩
      simp [S, h1, hc2]
  obtain ⟨p₀, hp₀, hsup⟩ := Finset.exists_mem_eq_sup F hF id
  have hp₀P : p₀ ∈ P := (Finset.mem_filter.mp hp₀).1
  have hmem := Nat.mem_primeFactors.mp hp₀P
  change (F.sup id).Prime ∧ F.sup id ∣ x * y
  rw [hsup]
  exact ⟨hmem.1, hmem.2.1⟩

private lemma bestPrime_eq_of_largest_fresh {x y q : ℕ}
    (hx : 1 ≤ x) (hy : 2 ≤ y) (hq : q.Prime) (hqy : q ∣ y) (hqx : ¬ q ∣ x)
    (hmax : ∀ p, p.Prime → p ∣ x * y → p ≤ q) :
    bestPrime x y = q := by
  set P := (x * y).primeFactors
  set S := if ∃ p ∈ P, cnt x y p = 1 then 1 else 2
  set F := P.filter (fun p => cnt x y p = S)
  have hqP : q ∈ P := Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_of_dvd_right hqy x, by nlinarith⟩
  have hcq : cnt x y q = 1 := by simp [cnt, hqx, hqy]
  have hS : S = 1 := by simp [S, show ∃ p ∈ P, cnt x y p = 1 from ⟨q, hqP, hcq⟩]
  have hqF : q ∈ F := Finset.mem_filter.mpr ⟨hqP, by rw [hS]; exact hcq⟩
  change F.sup id = q
  apply le_antisymm
  · apply Finset.sup_le
    intro p hp
    have hpP := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1
    exact hmax p hpP.1 hpP.2.1
  · exact Finset.le_sup (f := id) hqF

private lemma next_nonempty (p : ℕ) (hp : 1 ≤ p) (l : List ℕ) :
    {m : ℕ | 1 ≤ m ∧ p ∣ m ∧ m ∉ l}.Nonempty := by
  let M := l.foldr max 0
  refine ⟨p * (M + 1), Nat.mul_pos hp (Nat.succ_pos M), dvd_mul_right p (M + 1), ?_⟩
  intro hmem
  have h1 : p * (M + 1) ≤ M := le_foldr_max l hmem
  have h2 : M + 1 ≤ p * (M + 1) := by nlinarith
  omega

private lemma a_step_eq (n : ℕ) (hn : 3 ≤ n) :
    a n = sInf {m : ℕ | 1 ≤ m ∧ bestPrime (a (n - 2)) (a (n - 1)) ∣ m ∧ m ∉ tab (n - 1)} := by
  rw [a_eq_next n (by omega)]
  unfold next
  have hlen : (tab (n - 1)).length = n - 1 := tab_length (n - 1)
  have hnotlt : ¬ (tab (n - 1)).length < 2 := by omega
  rw [if_neg hnotlt, hlen]
  have h1 : (tab (n - 1)).getD (n - 1 - 2) 0 = a (n - 2) := by
    rw [← tab_getD_eq_a (n - 1) (n - 2) (by omega) (by omega), Nat.sub_right_comm]
  have h2 : (tab (n - 1)).getD (n - 1 - 1) 0 = a (n - 1) := by
    rw [← tab_getD_eq_a (n - 1) (n - 1) (by omega) (by omega)]
  rw [h1, h2]

private lemma a_basics : ∀ n : ℕ, 1 ≤ n →
    1 ≤ a n ∧ (2 ≤ n → 2 ≤ a n) ∧ a n ∉ tab (n - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 =>
      rw [a_one]
      simp [tab]
    | 2 =>
      rw [a_two]
      refine ⟨by omega, fun _ => le_rfl, ?_⟩
      simp [tab, next]
    | k + 3 =>
      have hk1 := ih (k + 1) (by omega) (by omega)
      have hk2 := ih (k + 2) (by omega) (by omega)
      have hbp := bestPrime_spec hk1.1 (hk2.2.1 (by omega))
      have heq := a_step_eq (k + 3) (by omega)
      have hne := next_nonempty (bestPrime (a (k + 1)) (a (k + 2)))
        (by have := hbp.1.two_le; omega) (tab (k + 2))
      have hmem := Nat.sInf_mem hne
      rw [show k + 3 - 2 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega] at heq
      rw [heq]
      refine ⟨hmem.1, fun _ => ?_, hmem.2.2⟩
      exact hbp.1.two_le.trans (Nat.le_of_dvd hmem.1 hmem.2.1)

private lemma a_pos (n : ℕ) (hn : 1 ≤ n) : 1 ≤ a n := (a_basics n hn).1
private lemma a_ge_two (n : ℕ) (hn : 2 ≤ n) : 2 ≤ a n := (a_basics n (by omega)).2.1 hn
private lemma a_not_mem_prev (n : ℕ) (hn : 1 ≤ n) : a n ∉ tab (n - 1) := (a_basics n hn).2.2

private lemma a_dvd_bestPrime (n : ℕ) (hn : 3 ≤ n) :
    bestPrime (a (n - 2)) (a (n - 1)) ∣ a n := by
  have hbp := bestPrime_spec (a_pos (n - 2) (by omega)) (a_ge_two (n - 1) (by omega))
  have hne := next_nonempty (bestPrime (a (n - 2)) (a (n - 1)))
    (by have := hbp.1.two_le; omega) (tab (n - 1))
  rw [a_step_eq n hn]
  exact (Nat.sInf_mem hne).2.1

private lemma a_min {n m : ℕ} (hn : 3 ≤ n) (hm1 : 1 ≤ m)
    (hd : bestPrime (a (n - 2)) (a (n - 1)) ∣ m) (hnm : m ∉ tab (n - 1)) :
    a n ≤ m := by
  rw [a_step_eq n hn]
  exact Nat.sInf_le ⟨hm1, hd, hnm⟩

private def divBy (n q : ℕ) : Prop := ∃ k, 1 ≤ k ∧ k ≤ n ∧ q ∣ a k

private noncomputable def primeSet (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).biUnion fun k => (a k).primeFactors

private noncomputable def maxP (n : ℕ) : ℕ := (primeSet n).sup id

private lemma mem_primeSet_iff {n q : ℕ} (hq : q.Prime) : q ∈ primeSet n ↔ divBy n q := by
  unfold primeSet divBy
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Nat.mem_primeFactors]
  constructor
  · rintro ⟨k, ⟨hk1, hkn⟩, _, hqk, _⟩
    exact ⟨k, hk1, hkn, hqk⟩
  · rintro ⟨k, hk1, hkn, hqk⟩
    exact ⟨k, ⟨hk1, hkn⟩, hq, hqk, by have := a_pos k hk1; omega⟩

private lemma primeSet_mono {n m : ℕ} (h : n ≤ m) : primeSet n ⊆ primeSet m := by
  intro q hq
  simp only [primeSet, Finset.mem_biUnion, Finset.mem_Icc] at hq ⊢
  obtain ⟨k, ⟨hk1, hkn⟩, hqk⟩ := hq
  exact ⟨k, ⟨hk1, hkn.trans h⟩, hqk⟩

private lemma maxP_mono {n m : ℕ} (h : n ≤ m) : maxP n ≤ maxP m :=
  Finset.sup_mono (primeSet_mono h)

private lemma divBy_succ_iff {n q : ℕ} : divBy (n + 1) q ↔ divBy n q ∨ q ∣ a (n + 1) := by
  constructor
  · rintro ⟨k, hk1, hkn, hqk⟩
    by_cases h : k = n + 1
    · right; exact h ▸ hqk
    · left; exact ⟨k, hk1, by omega, hqk⟩
  · rintro (⟨k, hk1, hkn, hqk⟩ | hq)
    · exact ⟨k, hk1, by omega, hqk⟩
    · exact ⟨n + 1, by omega, le_rfl, hq⟩

private lemma divBy_le_maxP {n q : ℕ} (hq : q.Prime) (hd : divBy n q) : q ≤ maxP n :=
  Finset.le_sup (f := id) ((mem_primeSet_iff hq).mpr hd)

private def GoodInv (n : ℕ) : Prop :=
  2 ≤ maxP n ∧
  (maxP n).Prime ∧
  (∀ q : ℕ, q.Prime → (divBy n q ↔ q ≤ maxP n)) ∧
  (∀ q : ℕ, q.Prime → divBy (n - 1) q → q ∈ tab n) ∧
  (3 ≤ n → maxP (n - 1) < maxP n →
    (∀ q : ℕ, q.Prime → maxP (n - 1) < q → maxP n ≤ q) ∧
    ¬ (a n).Prime ∧
    bestPrime (a (n - 1)) (a n) = maxP n ∧
    maxP n ∉ tab n)

private lemma maxP_two : maxP 2 = 2 := by
  have hps : primeSet 2 = {2} := by
    ext q
    by_cases hq : q.Prime
    · rw [mem_primeSet_iff hq, Finset.mem_singleton]
      constructor
      · rintro ⟨k, hk1, hk2, hqk⟩
        have hk : k = 1 ∨ k = 2 := by omega
        rcases hk with rfl | rfl
        · rw [a_one] at hqk
          exact (hq.not_dvd_one hqk).elim
        · rw [a_two] at hqk
          exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hqk
      · rintro rfl
        exact ⟨2, by omega, le_rfl, by rw [a_two]⟩
    · simp only [primeSet, Finset.mem_biUnion, Finset.mem_Icc, Nat.mem_primeFactors,
        Finset.mem_singleton]
      constructor
      · rintro ⟨_, _, hp, _, _⟩; exact (hq hp).elim
      · rintro rfl; exact (hq Nat.prime_two).elim
  simp [maxP, hps]

private lemma inv_two : GoodInv 2 := by
  refine ⟨by rw [maxP_two], by rw [maxP_two]; exact Nat.prime_two, ?_, ?_, fun h => by omega⟩
  · intro q hq
    rw [maxP_two]
    constructor
    · intro hd
      have h := divBy_le_maxP hq hd
      rwa [maxP_two] at h
    · intro hle
      have hq2 : q = 2 := by have := hq.two_le; omega
      subst q
      exact ⟨2, by omega, le_rfl, by rw [a_two]⟩
  · intro q hq ⟨k, hk1, hk2, hqk⟩
    have hk : k = 1 := by omega
    subst k
    rw [a_one] at hqk
    exact (hq.not_dvd_one hqk).elim

private lemma inv_three : GoodInv 3 := by
  have ha3 : a 3 = 4 := by
    have hbp : bestPrime (a 1) (a 2) = 2 := by
      rw [a_one, a_two]
      exact bestPrime_eq_of_largest_fresh (by omega) (by omega) Nat.prime_two (by norm_num)
        (by norm_num) (fun p hp hd => by
          have := Nat.le_of_dvd (by norm_num) hd; omega)
    have hle : a 3 ≤ 4 := by
      apply a_min (by omega) (by omega)
      · rw [show 3 - 2 = 1 by omega, show 3 - 1 = 2 by omega, hbp]; norm_num
      · intro hm
        rw [mem_tab_iff] at hm
        obtain ⟨k, hk1, hk2, hk⟩ := hm
        have : k = 1 ∨ k = 2 := by omega
        rcases this with rfl | rfl
        · rw [a_one] at hk; omega
        · rw [a_two] at hk; omega
    have hge2 : 2 ≤ a 3 := a_ge_two 3 (by omega)
    have hd2 : 2 ∣ a 3 := by
      have := a_dvd_bestPrime 3 (by omega)
      simpa [hbp] using this
    have hne2 : a 3 ≠ 2 := by
      intro h2
      have hnot := a_not_mem_prev 3 (by omega)
      apply hnot
      rw [mem_tab_iff]
      exact ⟨2, by omega, by omega, by rw [a_two, h2]⟩
    omega
  have hps : primeSet 3 = primeSet 2 := by
    ext q
    by_cases hq : q.Prime
    · rw [mem_primeSet_iff hq, mem_primeSet_iff hq, divBy_succ_iff]
      constructor
      · rintro (h | hqa)
        · exact h
        · rw [ha3] at hqa
          have h2 : q ∣ 2 := hq.dvd_of_dvd_pow (by simpa using hqa : q ∣ 2 ^ 2)
          exact ⟨2, by omega, le_rfl, by rwa [a_two]⟩
      · exact Or.inl
    · simp only [primeSet, Finset.mem_biUnion, Finset.mem_Icc, Nat.mem_primeFactors]
      constructor <;> (rintro ⟨_, _, hp, _, _⟩; exact (hq hp).elim)
  have hmax3 : maxP 3 = 2 := by rw [maxP, hps]; exact maxP_two
  refine ⟨by rw [hmax3], by rw [hmax3]; exact Nat.prime_two, ?_, ?_, fun _ hlt => by
    rw [show 3 - 1 = 2 by omega, maxP_two, hmax3] at hlt; omega⟩
  · intro q hq
    rw [hmax3, ← maxP_two]
    have heq : divBy 3 q ↔ divBy 2 q := by
      rw [← mem_primeSet_iff hq, ← mem_primeSet_iff hq, hps]
    rw [heq]
    exact inv_two.2.2.1 q hq
  · intro q hq hd
    have hq2 : q ≤ 2 := by
      have := (inv_two.2.2.1 q hq).mp hd
      rwa [maxP_two] at this
    have : q = 2 := by have := hq.two_le; omega
    subst q
    rw [mem_tab_iff]
    exact ⟨2, by omega, by omega, a_two⟩

private lemma inv_all : ∀ n : ℕ, 2 ≤ n → GoodInv n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 => omega
    | 2 => exact inv_two
    | 3 => exact inv_three
    | k + 4 =>
      set m := k + 3
      have hm3 : 3 ≤ m := by omega
      have ih_m : GoodInv m := ih m (by omega) (by omega)
      have ih_m1 : GoodInv (m - 1) := ih (m - 1) (by omega) (by omega)
      obtain ⟨hM2, hMp, hseg, hprev, hfresh⟩ := ih_m
      have hm_le : maxP (m - 1) ≤ maxP m := maxP_mono (by omega)
      set p := bestPrime (a (m - 1)) (a m)
      have hbp := bestPrime_spec (a_pos (m - 1) (by omega)) (a_ge_two m (by omega))
      have hp_prime : p.Prime := hbp.1
      have hp_le : p ≤ maxP m := by
        apply (hseg p hp_prime).mp
        rcases hp_prime.dvd_mul.mp hbp.2 with hd1 | hd2
        · exact ⟨m - 1, by omega, by omega, hd1⟩
        · exact ⟨m, by omega, le_rfl, hd2⟩
      have ha_dvd : p ∣ a (m + 1) := by
        have := a_dvd_bestPrime (m + 1) (by omega)
        simpa [show m + 1 - 2 = m - 1 by omega, show m + 1 - 1 = m by omega, p] using this
      have ha_pos : 1 ≤ a (m + 1) := a_pos (m + 1) (by omega)
      have ha_min : ∀ r, 1 ≤ r → p ∣ r → r ∉ tab m → a (m + 1) ≤ r := fun r hr1 hdr hnr =>
        a_min (n := m + 1) (by omega) hr1
          (by simpa [show m + 1 - 2 = m - 1 by omega, show m + 1 - 1 = m by omega, p] using hdr)
          (by simpa [show m + 1 - 1 = m by omega] using hnr)
      by_cases hlt : maxP (m - 1) < maxP m
      · obtain ⟨hleast, _, hbp_eq, hnot_in⟩ := hfresh hm3 hlt
        have hp_eq : p = maxP m := hbp_eq
        have ha_eq : a (m + 1) = maxP m := by
          apply le_antisymm
          · exact ha_min (maxP m) (by omega) (by rw [hp_eq]) hnot_in
          · exact Nat.le_of_dvd ha_pos (hp_eq ▸ ha_dvd)
        have hps : primeSet (m + 1) = primeSet m := by
          ext q
          by_cases hq : q.Prime
          · rw [mem_primeSet_iff hq, mem_primeSet_iff hq, divBy_succ_iff]
            constructor
            · rintro (hd | hqd)
              · exact hd
              · rw [ha_eq] at hqd
                have : q = maxP m := (Nat.prime_dvd_prime_iff_eq hq hMp).mp hqd
                subst q
                exact (hseg (maxP m) hMp).mpr le_rfl
            · exact Or.inl
          · simp only [primeSet, Finset.mem_biUnion, Finset.mem_Icc, Nat.mem_primeFactors]
            constructor <;> (rintro ⟨_, _, hpr, _, _⟩; exact (hq hpr).elim)
        have hmax_eq : maxP (m + 1) = maxP m := by simp [maxP, hps]
        refine ⟨by rw [hmax_eq]; exact hM2, by rw [hmax_eq]; exact hMp, ?_, ?_, fun _ hlt' => by
          rw [show m + 1 - 1 = m by omega, hmax_eq] at hlt'; omega⟩
        · intro q hq
          rw [← mem_primeSet_iff hq, hps, mem_primeSet_iff hq, hmax_eq]
          exact hseg q hq
        · intro q hq hd
          rw [show m + 1 - 1 = m by omega] at hd
          have hqle : q ≤ maxP m := (hseg q hq).mp hd
          by_cases hqm : q = maxP m
          · subst q
            rw [mem_tab_iff]
            exact ⟨m + 1, by omega, le_rfl, ha_eq⟩
          · have hqlt : q < maxP m := lt_of_le_of_ne hqle hqm
            have hqle' : q ≤ maxP (m - 1) := by
              by_contra! hgt
              have := hleast q hq hgt
              omega
            have hd' : divBy (m - 1) q := (ih_m1.2.2.1 q hq).mpr hqle'
            exact mem_tab_mono (by omega) (hprev q hq hd')
      · have hmeq : maxP (m - 1) = maxP m := le_antisymm hm_le (not_lt.mp hlt)
        have hall_in : ∀ q : ℕ, q.Prime → divBy m q → q ∈ tab m := by
          intro q hq hd
          have hqle : q ≤ maxP (m - 1) := hmeq.symm ▸ (hseg q hq).mp hd
          exact hprev q hq ((ih_m1.2.2.1 q hq).mpr hqle)
        have hex : ∃ q : ℕ, q.Prime ∧ maxP m < q := by
          obtain ⟨q, hqge, hqp⟩ := Nat.exists_infinite_primes (maxP m + 1)
          exact ⟨q, hqp, by omega⟩
        classical
        let q0 : ℕ := Nat.find hex
        have hq0_spec : q0.Prime ∧ maxP m < q0 := Nat.find_spec hex
        have hq0_p : q0.Prime := hq0_spec.1
        have hq0_gt : maxP m < q0 := hq0_spec.2
        have hq0_min : ∀ q : ℕ, q.Prime → maxP m < q → q0 ≤ q := fun q hqp hqgt =>
          Nat.find_min' hex ⟨hqp, hqgt⟩
        have hq0_not_div : ¬ divBy m q0 := fun hd =>
          (not_le_of_gt hq0_gt) ((hseg q0 hq0_p).mp hd)
        have hq0_not_in : q0 ∉ tab m := by
          intro hm
          rw [mem_tab_iff] at hm
          obtain ⟨r, hr1, hrm, hr⟩ := hm
          exact hq0_not_div ⟨r, hr1, hrm, hr ▸ dvd_rfl⟩
        have hpq0_not_in : p * q0 ∉ tab m := by
          intro hm
          rw [mem_tab_iff] at hm
          obtain ⟨r, hr1, hrm, hr⟩ := hm
          exact hq0_not_div ⟨r, hr1, hrm, hr ▸ dvd_mul_left q0 p⟩
        have ha_le : a (m + 1) ≤ p * q0 :=
          ha_min (p * q0) (Nat.mul_pos (by have := hp_prime.two_le; omega)
            (by have := hq0_p.two_le; omega)) (dvd_mul_right p q0) hpq0_not_in
        have hprime_dich : ∀ q : ℕ, q.Prime → q ∣ a (m + 1) → q ≤ maxP m ∨ q = q0 := by
          intro q hq hqd
          by_cases hle : q ≤ maxP m
          · exact Or.inl hle
          · right
            have hgt : maxP m < q := lt_of_not_ge hle
            have hne : p ≠ q := by omega
            have hcop : p.Coprime q := (Nat.coprime_primes hp_prime hq).mpr hne
            have hpqd : p * q ∣ a (m + 1) := hcop.mul_dvd_of_dvd_of_dvd ha_dvd hqd
            have hpq_le : p * q ≤ p * q0 := (Nat.le_of_dvd ha_pos hpqd).trans ha_le
            have hq_le : q ≤ q0 := Nat.le_of_mul_le_mul_left hpq_le (by have := hp_prime.two_le; omega)
            exact le_antisymm hq_le (hq0_min q hq hgt)
        by_cases hq0_dvd : q0 ∣ a (m + 1)
        · have hcop : p.Coprime q0 := (Nat.coprime_primes hp_prime hq0_p).mpr (by omega)
          have ha_eq : a (m + 1) = p * q0 :=
            le_antisymm ha_le (Nat.le_of_dvd ha_pos (hcop.mul_dvd_of_dvd_of_dvd ha_dvd hq0_dvd))
          have hps : primeSet (m + 1) = insert q0 (primeSet m) := by
            ext q
            by_cases hq : q.Prime
            · rw [mem_primeSet_iff hq, Finset.mem_insert, mem_primeSet_iff hq, divBy_succ_iff]
              constructor
              · rintro (hd | hqd)
                · exact Or.inr hd
                · rcases hprime_dich q hq hqd with hle | rfl
                  · exact Or.inr ((hseg q hq).mpr hle)
                  · exact Or.inl rfl
              · rintro (rfl | hd)
                · exact Or.inr hq0_dvd
                · exact Or.inl hd
            · simp only [primeSet, Finset.mem_biUnion, Finset.mem_Icc, Nat.mem_primeFactors,
                Finset.mem_insert]
              constructor
              · rintro ⟨_, _, hpr, _, _⟩; exact (hq hpr).elim
              · rintro (rfl | ⟨_, _, hpr, _, _⟩)
                · exact (hq hq0_p).elim
                · exact (hq hpr).elim
          have hmax_eq : maxP (m + 1) = q0 := by
            rw [maxP, hps, Finset.sup_insert, id_eq, ← maxP, max_eq_left hq0_gt.le]
          have hseg' : ∀ q : ℕ, q.Prime → (divBy (m + 1) q ↔ q ≤ q0) := by
            intro q hq
            rw [← mem_primeSet_iff hq, hps, Finset.mem_insert, mem_primeSet_iff hq, hseg q hq]
            constructor
            · rintro (rfl | hle) <;> omega
            · intro hle
              by_cases h : q ≤ maxP m
              · exact Or.inr h
              · left
                have := hq0_min q hq (lt_of_not_ge h)
                omega
          refine ⟨by rw [hmax_eq]; omega, by rw [hmax_eq]; exact hq0_p,
            by rw [hmax_eq]; exact hseg', ?_, ?_⟩
          · intro q hq hd
            rw [show m + 1 - 1 = m by omega] at hd
            exact mem_tab_mono (by omega) (hall_in q hq hd)
          · intro _ _
            rw [show m + 1 - 1 = m by omega, hmax_eq]
            refine ⟨hq0_min, ?_, ?_, ?_⟩
            · rw [ha_eq]
              exact Nat.not_prime_mul (by have := hp_prime.two_le; omega)
                (by have := hq0_p.two_le; omega)
            · apply bestPrime_eq_of_largest_fresh (a_pos m (by omega)) (a_ge_two (m + 1) (by omega))
                hq0_p hq0_dvd (fun h => hq0_not_div ⟨m, by omega, le_rfl, h⟩)
              intro q hq hqd
              rcases hq.dvd_mul.mp hqd with h1 | h2
              · exact (hseg' q hq).mp ⟨m, by omega, by omega, h1⟩
              · exact (hseg' q hq).mp ⟨m + 1, by omega, le_rfl, h2⟩
            · intro hm
              rw [mem_tab_iff] at hm
              obtain ⟨r, hr1, hrm, hr⟩ := hm
              by_cases h : r = m + 1
              · subst r
                have : 2 * q0 ≤ p * q0 := Nat.mul_le_mul_right q0 hp_prime.two_le
                have := hq0_p.two_le
                omega
              · exact hq0_not_in ((mem_tab_iff m q0).mpr ⟨r, hr1, by omega, hr⟩)
        · have hps : primeSet (m + 1) = primeSet m := by
            ext q
            by_cases hq : q.Prime
            · rw [mem_primeSet_iff hq, mem_primeSet_iff hq, divBy_succ_iff]
              constructor
              · rintro (hd | hqd)
                · exact hd
                · rcases hprime_dich q hq hqd with hle | rfl
                  · exact (hseg q hq).mpr hle
                  · exact (hq0_dvd hqd).elim
              · exact Or.inl
            · simp only [primeSet, Finset.mem_biUnion, Finset.mem_Icc, Nat.mem_primeFactors]
              constructor <;> (rintro ⟨_, _, hpr, _, _⟩; exact (hq hpr).elim)
          have hmax_eq : maxP (m + 1) = maxP m := by simp [maxP, hps]
          refine ⟨by rw [hmax_eq]; exact hM2, by rw [hmax_eq]; exact hMp, ?_, ?_, fun _ hlt' => by
            rw [show m + 1 - 1 = m by omega, hmax_eq] at hlt'; omega⟩
          · intro q hq
            rw [← mem_primeSet_iff hq, hps, mem_primeSet_iff hq, hmax_eq]
            exact hseg q hq
          · intro q hq hd
            rw [show m + 1 - 1 = m by omega] at hd
            exact mem_tab_mono (by omega) (hall_in q hq hd)

end Proof

theorem OMA.solution : OMA.R_oeis_a361629_R1.H2 := by
  open OMA.S_oeis_a361629 in
  intro i j hi hj hpi hpj hlt
  by_contra! hji
  have hij : j < i := by
    apply lt_of_le_of_ne hji
    intro h; subst h; exact lt_irrefl _ hlt
  have hj2 : 2 ≤ j := by
    by_contra! h
    have hj1 : j = 1 := by omega
    subst hj1
    rw [a_one] at hpj
    exact Nat.not_prime_one hpj
  have hj3 : 3 ≤ j := by
    by_contra! h
    have hj2' : j = 2 := by omega
    subst hj2'
    rw [a_two] at hlt
    have := hpi.two_le
    omega
  have invj := inv_all j (by omega)
  have invj1 := inv_all (j - 1) (by omega)
  have hmax_eq : maxP (j - 1) = maxP j := by
    apply le_antisymm (maxP_mono (by omega))
    by_contra! hgt
    exact (invj.2.2.2.2 hj3 hgt).2.1 hpj
  have hq_le : a i ≤ maxP (j - 1) := by
    rw [hmax_eq]
    have haj_le : a j ≤ maxP j := (invj.2.2.1 (a j) hpj).mp ⟨j, hj, le_rfl, dvd_rfl⟩
    exact hlt.le.trans haj_le
  have hdiv : divBy (j - 1) (a i) := (invj1.2.2.1 (a i) hpi).mpr hq_le
  have hin : a i ∈ tab j := invj.2.2.2.1 (a i) hpi hdiv
  have hin' : a i ∈ tab (i - 1) := mem_tab_mono (by omega) hin
  exact a_not_mem_prev i hi hin'
