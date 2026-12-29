import OMAReductions.R_mo_30590_R1_H2_R1


private def c210 (x : ℕ) : Bool :=
  (x % 2 != 0) && (x % 3 != 0) && (x % 5 != 0) && (x % 7 != 0)

private def ctRow : ℕ → List ℕ
  | 0 => [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6]
  | 1 => [7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13]
  | 2 => [14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20]
  | 3 => [21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 23, 23, 24, 24, 24, 24, 25, 25, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27]
  | 4 => [27, 27, 28, 28, 28, 28, 28, 28, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 31, 31, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33]
  | 5 => [34, 34, 35, 35, 35, 35, 35, 35, 36, 36, 36, 36, 36, 36, 37, 37, 37, 37, 38, 38, 39, 39, 39, 39, 40, 40, 40, 40, 40, 40]
  | 6 => [41, 41, 42, 42, 42, 42, 42, 42, 43, 43, 43, 43, 44, 44, 45, 45, 45, 45, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47]
  | _ => []

private def ct210 (r : ℕ) : ℕ :=
  (ctRow (r / 30)).getD (r % 30) 48

private def mrRow : ℕ → List ℕ
  | 0 => [18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 20]
  | 1 => [20, 20, 20, 20, 20, 21, 21, 22, 22, 22, 22]
  | 2 => [23, 23, 23, 23, 24, 24, 24, 24, 25, 25, 25]
  | 3 => [25, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27]
  | 4 => [27, 27, 28, 28, 29, 29, 29, 29, 30, 30, 30]
  | 5 => [30, 30, 30, 31, 31, 31, 31, 32, 32, 32, 32]
  | _ => []

private def cf210 (n : ℕ) : ℕ :=
  48 * (n / 210) + ct210 (n % 210)

private def mr210 (m : ℕ) : ℕ :=
  (mrRow ((m - 69) / 11)).getD ((m - 69) % 11) 48

private def p134 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
   59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]

private lemma c210_mod (x : ℕ) : c210 x = c210 (x % 210) := by
  unfold c210
  have h2 : x % 2 = (x % 210) % 2 := by omega
  have h3 : x % 3 = (x % 210) % 3 := by omega
  have h5 : x % 5 = (x % 210) % 5 := by omega
  have h7 : x % 7 = (x % 210) % 7 := by omega
  rw [h2, h3, h5, h7]

private lemma ct210_step_lt :
    ∀ a : Fin 14, ∀ b : Fin 15,
      15 * a.1 + b.1 < 209 →
      ct210 (15 * a.1 + b.1 + 1) =
        ct210 (15 * a.1 + b.1) + if c210 (15 * a.1 + b.1) then 1 else 0 := by
  decide

private lemma cf210_succ (n : ℕ) :
    cf210 (n + 1) = cf210 n + if c210 n then 1 else 0 := by
  rw [c210_mod n]
  unfold cf210
  by_cases hr : n % 210 < 209
  · have hdiv : (n + 1) / 210 = n / 210 := by omega
    have hmod : (n + 1) % 210 = n % 210 + 1 := by omega
    rw [hdiv, hmod]
    set r := n % 210
    have hdecomp : r = 15 * (r / 15) + r % 15 := by omega
    have hstep := ct210_step_lt ⟨r / 15, by omega⟩ ⟨r % 15, by omega⟩ (by dsimp; omega)
    dsimp only at hstep
    rw [← hdecomp] at hstep
    omega
  · have hr209 : n % 210 = 209 := by omega
    have hdiv : (n + 1) / 210 = n / 210 + 1 := by omega
    have hmod : (n + 1) % 210 = 0 := by omega
    have h0 : ct210 0 = 0 := by decide
    have h209 : ct210 209 = 47 := by decide
    have hc209 : c210 209 = true := by decide
    rw [hdiv, hmod, hr209, h0, h209, hc209]
    simp only [↓reduceIte]
    omega

private lemma cf210_add_mul (a k : ℕ) : cf210 (a + 210 * k) = cf210 a + 48 * k := by
  unfold cf210
  have hdiv : (a + 210 * k) / 210 = a / 210 + k := by omega
  have hmod : (a + 210 * k) % 210 = a % 210 := by omega
  rw [hdiv, hmod]
  omega

private lemma cf210_window_grid :
    ∀ a : Fin 14, ∀ b : Fin 15, ∀ u : Fin 6, ∀ v : Fin 11,
      cf210 ((15 * a.1 + b.1) + (69 + 11 * u.1 + v.1)) ≤
        cf210 (15 * a.1 + b.1) + mr210 (69 + 11 * u.1 + v.1) := by
  decide

private lemma cf210_window_rem {r m : ℕ} (hr : r < 210) (hm69 : 69 ≤ m) (hm134 : m ≤ 134) :
    cf210 (r + m) ≤ cf210 r + mr210 m := by
  set j := m - 69
  have hj : j < 66 := by omega
  have hr_eq : 15 * (r / 15) + r % 15 = r := by omega
  have hm_eq : 69 + 11 * (j / 11) + j % 11 = m := by omega
  have hg := cf210_window_grid ⟨r / 15, by omega⟩ ⟨r % 15, by omega⟩
    ⟨j / 11, by omega⟩ ⟨j % 11, by omega⟩
  dsimp only at hg
  rwa [hr_eq, hm_eq] at hg

private lemma cf210_window (a m : ℕ) (hm69 : 69 ≤ m) (hm134 : m ≤ 134) :
    cf210 (a + m) ≤ cf210 a + mr210 m := by
  have h1 : a + m = (a % 210 + m) + 210 * (a / 210) := by omega
  have h2 : a = a % 210 + 210 * (a / 210) := by omega
  have hrem := cf210_window_rem (Nat.mod_lt a (by omega)) hm69 hm134
  conv_lhs => rw [h1]
  rw [cf210_add_mul]
  conv_rhs => rw [h2]
  rw [cf210_add_mul]
  omega

private lemma prime_gt_seven_c210 {p : ℕ} (hp : Nat.Prime p) (h7 : 7 < p) : c210 p = true := by
  have hnotdvd : ∀ d, 1 < d → d ≤ 7 → p % d ≠ 0 := by
    intro d hd1 hd7 hmod
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
  unfold c210
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨⟨⟨hnotdvd 2 (by omega) (by omega), hnotdvd 3 (by omega) (by omega)⟩,
    hnotdvd 5 (by omega) (by omega)⟩, hnotdvd 7 (by omega) (by omega)⟩

private lemma count_le_cf210 {a : ℕ} (ha : 8 ≤ a) :
    ∀ m, Nat.count Nat.Prime (a + m) + cf210 a ≤ Nat.count Nat.Prime a + cf210 (a + m)
  | 0 => by simp
  | m + 1 => by
    have ih := count_le_cf210 ha m
    have hassoc : a + (m + 1) = (a + m) + 1 := by omega
    rw [hassoc, Nat.count_succ, cf210_succ]
    by_cases hp : Nat.Prime (a + m)
    · have hc : c210 (a + m) = true := prime_gt_seven_c210 hp (by omega)
      simp only [hp, hc, ↓reduceIte]
      omega
    · simp only [hp, ↓reduceIte]
      omega

private lemma p134_nodup : p134.Nodup := by decide

private lemma p134_prime : ∀ p ∈ p134, Nat.Prime p := by
  intro p hp
  simp only [p134, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma p134_le_primeCounting (m : ℕ) :
    (p134.filter (· ≤ m)).length ≤ Nat.primeCounting m := by
  rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting',
    Nat.count_eq_card_filter_range]
  have hnodup : (p134.filter (· ≤ m)).Nodup := p134_nodup.filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  apply Finset.card_le_card
  intro p hp
  rw [List.mem_toFinset, List.mem_filter] at hp
  rcases hp with ⟨hmem, hle⟩
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨by simpa using Nat.lt_succ_of_le (by simpa using hle), p134_prime p hmem⟩

private lemma mr210_le_p134_grid :
    ∀ u : Fin 6, ∀ v : Fin 11,
      mr210 (69 + 11 * u.1 + v.1) ≤ (p134.filter (· ≤ (69 + 11 * u.1 + v.1))).length := by
  decide

private lemma mr210_le_p134 {m : ℕ} (hm69 : 69 ≤ m) (hm134 : m ≤ 134) :
    mr210 m ≤ (p134.filter (· ≤ m)).length := by
  set j := m - 69
  have hj : j < 66 := by omega
  have hm_eq : 69 + 11 * (j / 11) + j % 11 = m := by omega
  have hg := mr210_le_p134_grid ⟨j / 11, by omega⟩ ⟨j % 11, by omega⟩
  dsimp only at hg
  rwa [hm_eq] at hg

theorem OMA.solution : OMA.R_mo_30590_R1_H2_R1.H1 := by
  intro m n hm69 hm134 hmn
  have hcmp := count_le_cf210 (a := n + 1) (by omega) m
  have hwin := cf210_window (n + 1) m hm69 hm134
  have hmr := mr210_le_p134 hm69 hm134
  have hpi := p134_le_primeCounting m
  have h1 : Nat.primeCounting (m + n) = Nat.count Nat.Prime (n + 1 + m) := by
    rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting']
    congr 1
    omega
  have h2 : Nat.primeCounting n = Nat.count Nat.Prime (n + 1) := by
    rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting']
  rw [h1, h2]
  omega
