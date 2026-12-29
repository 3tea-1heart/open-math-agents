import OMAReductions.R_oeis_a396456_R1_H3_R1_H2_R1

-- Step oeis-a396456.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a396456.R1.H3.R1.H2.R1
-- Credit: @benfavre
-- H1 := ∀ x y : ℕ, 300 < x → x ≤ 600 → PrimeComplete x → PrimeComplete y → x < y →     (∀ a : ℕ, y ≠ x + 2^a) → nextPrime x = nextPrime y →     (x,y) ∈ ([(90,96),(480,486),(4608,4620)] : List (ℕ × ℕ))

private def divAll (p : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => if n % p = 0 then divAll p k (n / p) else n

private lemma divAll_dvd (p : ℕ) : ∀ k n, divAll p k n ∣ n
  | 0, _ => dvd_refl _
  | k + 1, n => by
    unfold divAll
    split_ifs with h
    · exact (divAll_dvd p k (n / p)).trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero h))
    · exact dvd_refl _

private lemma divAll_not_dvd (p : ℕ) (hp : 2 ≤ p) :
    ∀ k n, 0 < n → n < p ^ k → ¬ p ∣ divAll p k n
  | 0, n, hn, hlt => by simp at hlt; omega
  | k + 1, n, hn, hlt => by
    unfold divAll
    split_ifs with h
    · have hd : p ∣ n := Nat.dvd_of_mod_eq_zero h
      have hpos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hd) (by omega)
      have hlt' : n / p < p ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        simpa [pow_succ] using hlt
      exact divAll_not_dvd p hp k (n / p) hpos hlt'
    · intro hd
      exact h (Nat.mod_eq_zero_of_dvd hd)

private def pcCheck (n : ℕ) : Bool :=
  (n % 2 == 0) &&
  (n % 5 != 0 || n % 3 == 0) &&
  (n % 7 != 0 || (n % 3 == 0 && n % 5 == 0)) &&
  (divAll 7 4 (divAll 5 4 (divAll 3 6 (divAll 2 10 n))) == 1)

private lemma pcCheck_of_primeComplete {n : ℕ} (hpc : OMA.S_oeis_a396456.PrimeComplete n)
    (hn : n ≤ 600) : pcCheck n = true := by
  have hpos : 0 < n := by have := hpc.1; omega
  have h2 : 2 ∣ n := by
    have hmp : n.minFac.Prime := Nat.minFac_prime (by have := hpc.1; omega)
    exact hpc.2 2 n.minFac (by norm_num) hmp (Nat.minFac_dvd n) hmp.two_le
  have hle7 : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ 7 := by
    intro q hq hqn
    by_contra hgt
    have hq8 : 8 ≤ q := by omega
    have h3 : 3 ∣ n := hpc.2 3 q (by norm_num) hq hqn (by omega)
    have h5 : 5 ∣ n := hpc.2 5 q (by norm_num) hq hqn (by omega)
    have h7 : 7 ∣ n := hpc.2 7 q (by norm_num) hq hqn (by omega)
    have h6 : 6 ∣ n := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3
    have h30 : 30 ∣ n := (by decide : Nat.Coprime 6 5).mul_dvd_of_dvd_of_dvd h6 h5
    have h210 : 210 ∣ n := (by decide : Nat.Coprime 30 7).mul_dvd_of_dvd_of_dvd h30 h7
    have hnotdvd : ¬ q ∣ 210 := by
      intro hd
      have hd' : q ∣ 2 * (3 * (5 * 7)) := hd
      rcases hq.dvd_mul.mp hd' with h | hd2
      · have := Nat.le_of_dvd (by omega) h; omega
      rcases hq.dvd_mul.mp hd2 with h | hd3
      · have := Nat.le_of_dvd (by omega) h; omega
      rcases hq.dvd_mul.mp hd3 with h | h
      · have := Nat.le_of_dvd (by omega) h; omega
      · have := Nat.le_of_dvd (by omega) h; omega
    have hcop : Nat.Coprime 210 q := (hq.coprime_iff_not_dvd.mpr hnotdvd).symm
    have hmul : 210 * q ∣ n := hcop.mul_dvd_of_dvd_of_dvd h210 hqn
    have hle : 210 * q ≤ n := Nat.le_of_dvd hpos hmul
    omega
  set m2 := divAll 2 10 n
  set m3 := divAll 3 6 m2
  set m5 := divAll 5 4 m3
  set m7 := divAll 7 4 m5
  have hm2 : m2 ∣ n := divAll_dvd 2 10 n
  have hm3 : m3 ∣ m2 := divAll_dvd 3 6 m2
  have hm5 : m5 ∣ m3 := divAll_dvd 5 4 m3
  have hm7 : m7 ∣ m5 := divAll_dvd 7 4 m5
  have hm2_pos : 0 < m2 := Nat.pos_of_dvd_of_pos hm2 hpos
  have hm3_pos : 0 < m3 := Nat.pos_of_dvd_of_pos hm3 hm2_pos
  have hm5_pos : 0 < m5 := Nat.pos_of_dvd_of_pos hm5 hm3_pos
  have hm7_pos : 0 < m7 := Nat.pos_of_dvd_of_pos hm7 hm5_pos
  have hm2_le : m2 ≤ 600 := le_trans (Nat.le_of_dvd hpos hm2) hn
  have hm3_le : m3 ≤ 600 := le_trans (Nat.le_of_dvd hm2_pos hm3) hm2_le
  have hm5_le : m5 ≤ 600 := le_trans (Nat.le_of_dvd hm3_pos hm5) hm3_le
  have hnd2 : ¬ 2 ∣ m2 := divAll_not_dvd 2 (by omega) 10 n hpos (by omega)
  have hnd3 : ¬ 3 ∣ m3 := divAll_not_dvd 3 (by omega) 6 m2 hm2_pos (by omega)
  have hnd5 : ¬ 5 ∣ m5 := divAll_not_dvd 5 (by omega) 4 m3 hm3_pos (by omega)
  have hnd7 : ¬ 7 ∣ m7 := divAll_not_dvd 7 (by omega) 4 m5 hm5_pos (by omega)
  have hm7_eq : m7 = 1 := by
    by_contra hne
    have hqp : m7.minFac.Prime := Nat.minFac_prime hne
    have hqd7 : m7.minFac ∣ m7 := Nat.minFac_dvd m7
    have hqd5 : m7.minFac ∣ m5 := hqd7.trans hm7
    have hqd3 : m7.minFac ∣ m3 := hqd5.trans hm5
    have hqd2 : m7.minFac ∣ m2 := hqd3.trans hm3
    have hqdn : m7.minFac ∣ n := hqd2.trans hm2
    have hqle : m7.minFac ≤ 7 := hle7 m7.minFac hqp hqdn
    have hqge : 2 ≤ m7.minFac := hqp.two_le
    interval_cases hq : m7.minFac
    · exact hnd2 hqd2
    · exact hnd3 hqd3
    · exact absurd hqp (by norm_num)
    · exact hnd5 hqd5
    · exact absurd hqp (by norm_num)
    · exact hnd7 hqd7
  have hmod2 : n % 2 = 0 := Nat.mod_eq_zero_of_dvd h2
  have h53 : n % 5 = 0 → n % 3 = 0 := fun h =>
    Nat.mod_eq_zero_of_dvd (hpc.2 3 5 (by norm_num) (by norm_num) (Nat.dvd_of_mod_eq_zero h) (by omega))
  have h73 : n % 7 = 0 → n % 3 = 0 := fun h =>
    Nat.mod_eq_zero_of_dvd (hpc.2 3 7 (by norm_num) (by norm_num) (Nat.dvd_of_mod_eq_zero h) (by omega))
  have h75 : n % 7 = 0 → n % 5 = 0 := fun h =>
    Nat.mod_eq_zero_of_dvd (hpc.2 5 7 (by norm_num) (by norm_num) (Nat.dvd_of_mod_eq_zero h) (by omega))
  unfold pcCheck
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  refine ⟨⟨⟨hmod2, ?_⟩, ?_⟩, hm7_eq⟩
  · by_cases h5 : n % 5 = 0
    · exact Or.inr (h53 h5)
    · exact Or.inl h5
  · by_cases h7 : n % 7 = 0
    · exact Or.inr ⟨h73 h7, h75 h7⟩
    · exact Or.inl h7

private lemma lt_of_nextPrime_eq {x y p : ℕ}
    (hnp : OMA.S_oeis_a396456.nextPrime x = OMA.S_oeis_a396456.nextPrime y)
    (hp : p.Prime) (hxp : x < p) : y < p := by
  have hle : OMA.S_oeis_a396456.nextPrime x ≤ p := Nat.sInf_le ⟨hp, hxp⟩
  have hne : {q : ℕ | q.Prime ∧ y < q}.Nonempty := by
    obtain ⟨q, hqy, hq⟩ := Nat.exists_infinite_primes (y + 1)
    exact ⟨q, hq, by omega⟩
  have hylt : y < OMA.S_oeis_a396456.nextPrime y := (Nat.sInf_mem hne).2
  omega

private lemma pc_list_1 :
    ∀ x ∈ Finset.Icc 301 400, pcCheck x = true →
      x ∈ ({324, 360, 384, 420, 432, 450, 480, 486, 512, 540, 576, 600} : Finset ℕ) := by
  decide

private lemma pc_list_2 :
    ∀ x ∈ Finset.Icc 401 500, pcCheck x = true →
      x ∈ ({324, 360, 384, 420, 432, 450, 480, 486, 512, 540, 576, 600} : Finset ℕ) := by
  decide

private lemma pc_list_3 :
    ∀ x ∈ Finset.Icc 501 600, pcCheck x = true →
      x ∈ ({324, 360, 384, 420, 432, 450, 480, 486, 512, 540, 576, 600} : Finset ℕ) := by
  decide

private lemma pc_list_in_range :
    ∀ x ∈ Finset.Icc 301 600, pcCheck x = true →
      x ∈ ({324, 360, 384, 420, 432, 450, 480, 486, 512, 540, 576, 600} : Finset ℕ) := by
  intro x hx hpc
  rw [Finset.mem_Icc] at hx
  by_cases h1 : x ≤ 400
  · exact pc_list_1 x (Finset.mem_Icc.mpr ⟨hx.1, h1⟩) hpc
  by_cases h2 : x ≤ 500
  · exact pc_list_2 x (Finset.mem_Icc.mpr ⟨by omega, h2⟩) hpc
  exact pc_list_3 x (Finset.mem_Icc.mpr ⟨by omega, hx.2⟩) hpc

private lemma no_pc_between :
    (∀ y ∈ Finset.Ioo 324 331, pcCheck y = false) ∧
    (∀ y ∈ Finset.Ioo 360 367, pcCheck y = false) ∧
    (∀ y ∈ Finset.Ioo 384 389, pcCheck y = false) ∧
    (∀ y ∈ Finset.Ioo 450 457, pcCheck y = false) ∧
    (∀ y ∈ Finset.Ioo 480 487, pcCheck y = true → y = 486) ∧
    (∀ y ∈ Finset.Ioo 512 521, pcCheck y = false) := by
  decide

theorem OMA.solution : OMA.R_oeis_a396456_R1_H3_R1_H2_R1.H1 := by
  intro x y hlo hhi hpcx hpcy hxy _ hnp
  have hx_pc : pcCheck x = true := pcCheck_of_primeComplete hpcx hhi
  have hx_mem : x ∈ ({324, 360, 384, 420, 432, 450, 480, 486, 512, 540, 576, 600} : Finset ℕ) :=
    pc_list_in_range x (Finset.mem_Icc.mpr ⟨by omega, hhi⟩) hx_pc
  obtain ⟨h324, h360, h384, h450, h480, h512⟩ := no_pc_between
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem
  rcases hx_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hy : y < 331 := lt_of_nextPrime_eq hnp (by norm_num) (by omega)
    have := h324 y (Finset.mem_Ioo.mpr ⟨hxy, hy⟩)
    have := pcCheck_of_primeComplete hpcy (by omega)
    simp_all
  · have hy : y < 367 := lt_of_nextPrime_eq hnp (by norm_num) (by omega)
    have := h360 y (Finset.mem_Ioo.mpr ⟨hxy, hy⟩)
    have := pcCheck_of_primeComplete hpcy (by omega)
    simp_all
  · have hy : y < 389 := lt_of_nextPrime_eq hnp (by norm_num) (by omega)
    have := h384 y (Finset.mem_Ioo.mpr ⟨hxy, hy⟩)
    have := pcCheck_of_primeComplete hpcy (by omega)
    simp_all
  · have hy : y < 421 := lt_of_nextPrime_eq hnp (by norm_num) (by omega)
    omega
  · have hy : y < 433 := lt_of_nextPrime_eq hnp (by norm_num) (by omega)
    omega
  · have hy : y < 457 := lt_of_nextPrime_eq hnp (by norm_num) (by omega)
    have := h450 y (Finset.mem_Ioo.mpr ⟨hxy, hy⟩)
    have := pcCheck_of_primeComplete hpcy (by omega)
    simp_all
  · have hy : y < 487 := lt_of_nextPrime_eq hnp (by norm_num) (by omega)
    have hy486 : y = 486 := h480 y (Finset.mem_Ioo.mpr ⟨hxy, hy⟩) (pcCheck_of_primeComplete hpcy (by omega))
    subst hy486
    simp
  · have hy : y < 487 := lt_of_nextPrime_eq hnp (by norm_num) (by omega)
    omega
  · have hy : y < 521 := lt_of_nextPrime_eq hnp (by norm_num) (by omega)
    have := h512 y (Finset.mem_Ioo.mpr ⟨hxy, hy⟩)
    have := pcCheck_of_primeComplete hpcy (by omega)
    simp_all
  · have hy : y < 541 := lt_of_nextPrime_eq hnp (by norm_num) (by omega)
    omega
  · have hy : y < 577 := lt_of_nextPrime_eq hnp (by norm_num) (by omega)
    omega
  · have hy : y < 601 := lt_of_nextPrime_eq hnp (by norm_num) (by omega)
    omega

