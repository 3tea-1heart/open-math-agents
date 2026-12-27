import OMAReductions.R_oeis_a064114_R2_H2_R1

-- Step oeis-a064114.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a064114.R2.H2.R1
-- Credit: @benfavre

namespace OMA.P_oeis_a064114_R2_H2_R1_H1

open OMA.S_oeis_a064114 OMA.R_oeis_a064114_R2

def findDiv (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | fuel + 1, d =>
    if n % d == 0 then d
    else if n < d * d then n
    else findDiv n fuel (d + 1)

lemma findDiv_spec :
    ∀ fuel d n : ℕ, 2 ≤ d → d + fuel = n →
      (∀ k : ℕ, 2 ≤ k → k < d → ¬ k ∣ n) →
      let p := findDiv n fuel d
      2 ≤ p ∧ p ∣ n ∧ ∀ k : ℕ, 2 ≤ k → k < p → ¬ k ∣ n
  | 0, d, n, hd, hsum, hprev => by
    unfold findDiv
    refine ⟨by omega, dvd_refl n, fun k hk2 hkn => hprev k hk2 (by omega)⟩
  | fuel + 1, d, n, hd, hsum, hprev => by
    unfold findDiv
    by_cases hmod : n % d = 0
    · simp only [hmod, beq_self_eq_true, ↓reduceIte]
      exact ⟨hd, Nat.dvd_of_mod_eq_zero hmod, hprev⟩
    · have hb : (n % d == 0) = false := beq_false_of_ne hmod
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      by_cases hsq : n < d * d
      · simp only [hsq, ↓reduceIte]
        refine ⟨by omega, dvd_refl n, fun k hk2 hkn hkdiv => ?_⟩
        by_cases hkd : k < d
        · exact hprev k hk2 hkd hkdiv
        · have hq_dvd : n / k ∣ n := Nat.div_dvd_of_dvd hkdiv
          have hq_mul : k * (n / k) = n := Nat.mul_div_cancel' hkdiv
          have hq2 : 2 ≤ n / k := by
            by_contra h
            have hqle : n / k ≤ 1 := by omega
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hqle with h0 | h1
            · rw [h0, mul_zero] at hq_mul; omega
            · rw [h1, mul_one] at hq_mul; omega
          have hq_lt : n / k < d := by nlinarith
          exact hprev (n / k) hq2 hq_lt hq_dvd
      · simp only [hsq, ↓reduceIte]
        have hprev' : ∀ k : ℕ, 2 ≤ k → k < d + 1 → ¬ k ∣ n := by
          intro k hk2 hlt hkdiv
          by_cases hkd : k = d
          · subst hkd; exact hmod (Nat.mod_eq_zero_of_dvd hkdiv)
          · exact hprev k hk2 (by omega) hkdiv
        exact findDiv_spec fuel (d + 1) n (by omega) (by omega) hprev'

def minFacFast (n : ℕ) : ℕ := findDiv n (n - 2) 2

lemma minFacFast_prime {n : ℕ} (hn : 2 ≤ n) : (minFacFast n).Prime := by
  have hsp := findDiv_spec (n - 2) 2 n le_rfl (by omega) (fun k hk2 hlt => by omega)
  obtain ⟨hp2, hpdvd, hmin⟩ := hsp
  rw [Nat.prime_def_lt']
  exact ⟨hp2, fun k hk2 hkp hkdiv => hmin k hk2 hkp (hkdiv.trans hpdvd)⟩

lemma minFacFast_dvd {n : ℕ} (hn : 2 ≤ n) : minFacFast n ∣ n :=
  (findDiv_spec (n - 2) 2 n le_rfl (by omega) (fun k hk2 hlt => by omega)).2.1

def stripPow (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => (0, n)
  | fuel + 1, n =>
    if n % p == 0 then
      let r := stripPow p fuel (n / p)
      (r.1 + 1, r.2)
    else
      (0, n)

lemma stripPow_spec :
    ∀ fuel p n : ℕ, 2 ≤ p → 0 < n → n ≤ fuel →
      let r := stripPow p fuel n
      p ^ r.1 * r.2 = n ∧ ¬ p ∣ r.2 ∧ 0 < r.2 ∧ (p ∣ n → 0 < r.1 ∧ r.2 < n)
  | 0, _, n, _, hn, hle => by omega
  | fuel + 1, p, n, hp, hn, hle => by
    unfold stripPow
    by_cases hmod : n % p = 0
    · simp only [hmod, beq_self_eq_true, ↓reduceIte]
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hdiv_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hdvd) (by omega)
      have hdiv_lt : n / p < n := Nat.div_lt_self hn (by omega)
      have ih := stripPow_spec fuel p (n / p) hp hdiv_pos (by omega)
      obtain ⟨heq, hndvd, hpos, _⟩ := ih
      have hle_div : (stripPow p fuel (n / p)).2 ≤ n / p := by
        calc
          (stripPow p fuel (n / p)).2 = 1 * (stripPow p fuel (n / p)).2 := (one_mul _).symm
          _ ≤ p ^ (stripPow p fuel (n / p)).1 * (stripPow p fuel (n / p)).2 :=
            Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by omega))
          _ = n / p := heq
      refine ⟨?_, hndvd, hpos, fun _ => ⟨by omega, lt_of_le_of_lt hle_div hdiv_lt⟩⟩
      calc
        p ^ ((stripPow p fuel (n / p)).1 + 1) * (stripPow p fuel (n / p)).2
            = p * (p ^ (stripPow p fuel (n / p)).1 * (stripPow p fuel (n / p)).2) := by
              rw [pow_succ]; ring
        _ = p * (n / p) := by rw [heq]
        _ = n := Nat.mul_div_cancel' hdvd
    · have hb : (n % p == 0) = false := beq_false_of_ne hmod
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hndvd : ¬ p ∣ n := fun h => hmod (Nat.mod_eq_zero_of_dvd h)
      exact ⟨by simp, hndvd, hn, fun h => absurd h hndvd⟩

def usigmaAux : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, n =>
    if n ≤ 1 then 1
    else
      let p := minFacFast n
      let r := stripPow p n n
      (p ^ r.1 + 1) * usigmaAux fuel r.2

lemma usigma_one : usigma 1 = 1 := by
  unfold usigma unitaryDivisors
  decide

lemma usigmaAux_eq :
    ∀ fuel n : ℕ, 0 < n → n ≤ fuel → usigmaAux fuel n = usigma n
  | 0, n, hn, hle => by omega
  | fuel + 1, n, hn, hle => by
    unfold usigmaAux
    by_cases h1 : n ≤ 1
    · simp only [h1, ↓reduceIte]
      have hn1 : n = 1 := by omega
      subst hn1
      exact usigma_one.symm
    · simp only [h1, ↓reduceIte]
      have hn2 : 2 ≤ n := by omega
      have hp : (minFacFast n).Prime := minFacFast_prime hn2
      have hdvd : minFacFast n ∣ n := minFacFast_dvd hn2
      have hsp := stripPow_spec n (minFacFast n) n hp.two_le hn le_rfl
      obtain ⟨heq, hndvd, hpos, hstrict⟩ := hsp
      obtain ⟨ha_pos, hlt⟩ := hstrict hdvd
      have ih := usigmaAux_eq fuel (stripPow (minFacFast n) n n).2 hpos (by omega)
      have hsum := sum_parts hp ha_pos hpos hndvd
      rw [heq] at hsum
      rw [ih, hsum]
      ring

def usigmaFast (m : ℕ) : ℕ := usigmaAux m m

lemma usigmaFast_eq {m : ℕ} (hm : 0 < m) : usigmaFast m = usigma m :=
  usigmaAux_eq m m hm le_rfl

def witnessFor (m q : ℕ) : List ℕ × List ℕ :=
  match m, q with
  | 84, 11 => ([1, 3, 7, 28], [3])
  | 84, 13 => ([3, 4, 21, 28], [])
  | 84, 17 => ([3, 4], [1])
  | 126, 11 => ([2, 18], [1, 7])
  | 126, 13 => ([7, 14, 63], [])
  | 126, 17 => ([2], [2])
  | 132, 7 => ([11, 33], [1, 3])
  | 154, 3 => ([7, 22, 154], [1, 14])
  | 154, 9 => ([], [1, 11])
  | 154, 13 => ([2], [2])
  | 156, 7 => ([], [1, 3, 4])
  | 182, 3 => ([7, 182], [1, 7, 13])
  | 182, 9 => ([1, 7, 13], [7])
  | 182, 11 => ([1, 13, 14], [])
  | 198, 7 => ([9, 99], [])
  | 204, 7 => ([3], [3])
  | 228, 7 => ([1], [1])
  | 231, 2 => ([], [1, 3, 33, 77])
  | 231, 4 => ([], [7, 11])
  | 234, 7 => ([], [1, 2, 9])
  | 238, 3 => ([14, 238], [2, 14])
  | 238, 9 => ([2, 34], [])
  | 266, 3 => ([1, 266], [19])
  | 266, 9 => ([1, 2], [1])
  | 273, 2 => ([], [1, 13, 21, 91])
  | 273, 4 => ([], [1, 13])
  | 286, 3 => ([11, 286], [1])
  | 286, 7 => ([2, 26], [])
  | _, 3 => ([1, 2], [1, 2])
  | _, _ => ([1, 3], [1, 3])

def isUdivBool (m d : ℕ) : Bool :=
  (d != 0) && (m % d == 0) && (Nat.gcd d (m / d) == 1)

def isNodupBool : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && isNodupBool xs

lemma nodup_of_isNodupBool : ∀ l : List ℕ, isNodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [isNodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_isNodupBool xs h.2⟩
    intro hx
    have hc : xs.contains x = true := List.contains_iff_mem.mpr hx
    rw [hc] at h
    exact Bool.noConfusion h.1

lemma mem_unitary_of_isUdivBool {m d : ℕ} (hm : 0 < m) (h : isUdivBool m d = true) :
    d ∈ unitaryDivisors m := by
  simp only [isUdivBool, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  obtain ⟨⟨_, hmod⟩, hgcd⟩ := h
  exact (mem_unitary hm).mpr ⟨m / d, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod), hgcd⟩

def checkPair (m us D q : ℕ) : Bool :=
  if q < 2 then true
  else if (q * m) % 10 == 0 || Nat.gcd q m != 1 then true
  else
    let e := us - q * D
    let st := witnessFor m q
    isNodupBool st.1 && isNodupBool st.2 &&
    st.1.all (isUdivBool m) && st.2.all (isUdivBool m) &&
    (st.1.sum + q * st.2.sum == e)

def checkM (m : ℕ) : Bool :=
  if m == 0 then true
  else
    let us := usigmaFast m
    if us < 2 * m then
      let D := 2 * m - us
      let maxQ := us / (D + 1)
      (List.range (maxQ + 1)).all (checkPair m us D)
    else true

def checkRange (lo len : ℕ) : Bool :=
  (List.range len).all (fun k => checkM (lo + k))

theorem checkR0 : checkRange 1 100 = true := by decide
theorem checkR1 : checkRange 101 100 = true := by decide
theorem checkR2 : checkRange 201 100 = true := by decide

lemma checkM_true {m : ℕ} (hmpos : 0 < m) (hmle : m ≤ 300) : checkM m = true := by
  by_cases h1 : m ≤ 100
  · have h := List.all_eq_true.mp checkR0 (m - 1) (List.mem_range.mpr (by omega))
    rwa [show 1 + (m - 1) = m by omega] at h
  · by_cases h2 : m ≤ 200
    · have h := List.all_eq_true.mp checkR1 (m - 101) (List.mem_range.mpr (by omega))
      rwa [show 101 + (m - 101) = m by omega] at h
    · have h := List.all_eq_true.mp checkR2 (m - 201) (List.mem_range.mpr (by omega))
      rwa [show 201 + (m - 201) = m by omega] at h

lemma list_toFinset_sum : ∀ l : List ℕ, l.Nodup → ∑ d ∈ l.toFinset, d = l.sum
  | [], _ => by simp
  | x :: xs, h => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hx), List.sum_cons,
      list_toFinset_sum xs hxs]

end OMA.P_oeis_a064114_R2_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a064114_R2_H2_R1.H1 := by
  intro m p a q D e hmle hmpos hp hapos hq hpm hnot10 hDpos husD huse hqe
  open OMA.S_oeis_a064114 OMA.P_oeis_a064114_R2_H2_R1_H1 in
  have hcm : checkM m = true := checkM_true hmpos hmle
  have hus_eq : usigmaFast m = usigma m := usigmaFast_eq hmpos
  have hq2 : 2 ≤ q := by
    rw [hq]
    calc
      2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos hapos
  have hD_eq : 2 * m - usigmaFast m = D := by omega
  have hus_lt : usigmaFast m < 2 * m := by omega
  have hq_le_max : q ≤ usigmaFast m / (D + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < D + 1)]
    have : q * D + q ≤ usigma m := by omega
    rw [hus_eq]
    linarith
  have hcp : checkPair m (usigmaFast m) D q = true := by
    unfold checkM at hcm
    have hm0 : (m == 0) = false := by simp [Nat.ne_of_gt hmpos]
    rw [hm0] at hcm
    simp only [Bool.false_eq_true, ↓reduceIte, hus_lt, hD_eq] at hcm
    exact List.all_eq_true.mp hcm q (List.mem_range.mpr (by omega))
  have hcop : Nat.gcd q m = 1 := by
    rw [hq]
    exact (hp.coprime_iff_not_dvd.mpr hpm).pow_left a
  have hmod10 : (q * m) % 10 ≠ 0 := fun h => hnot10 (Nat.dvd_of_mod_eq_zero h)
  unfold checkPair at hcp
  have hq_not_lt : ¬ q < 2 := by omega
  have hskip : ((q * m) % 10 == 0 || Nat.gcd q m != 1) = false := by
    simp [hmod10, hcop]
  simp only [hq_not_lt, ↓reduceIte, hskip, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at hcp
  obtain ⟨⟨⟨⟨hs_nd, ht_nd⟩, hs_all⟩, ht_all⟩, hsum_eq⟩ := hcp
  have he_eq : usigmaFast m - q * D = e := by omega
  rw [he_eq] at hsum_eq
  let st := witnessFor m q
  refine ⟨st.1.toFinset, ?_, st.2.toFinset, ?_, ?_⟩
  · intro d hd
    exact mem_unitary_of_isUdivBool hmpos (List.all_eq_true.mp hs_all d (List.mem_toFinset.mp hd))
  · intro d hd
    exact mem_unitary_of_isUdivBool hmpos (List.all_eq_true.mp ht_all d (List.mem_toFinset.mp hd))
  · rw [list_toFinset_sum st.1 (nodup_of_isNodupBool st.1 hs_nd),
      list_toFinset_sum st.2 (nodup_of_isNodupBool st.2 ht_nd)]
    exact hsum_eq
