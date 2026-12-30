import OMAStatements.S_oeis_a120862

namespace A120862

open OMA.S_oeis_a120862 Function

private def s (n : ℕ) : ℕ :=
  let r := Nat.sqrt (13 * n * n)
  if (r + n) % 2 = 0 then r else r - 1

private def f (n : ℕ) : ℕ := (11 * n + 3 * s n) / 2

private lemma not_sq {n r : ℕ} (hn : 0 < n) : r * r ≠ 13 * n * n := fun h => by
  have hr : r ≠ 0 := fun hr0 => by subst hr0; nlinarith
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have h1 := congrArg (padicValNat 13) h
  rw [padicValNat.mul hr hr, padicValNat.mul (by positivity) (by omega),
    padicValNat.mul (by norm_num) (by omega), padicValNat_self] at h1
  omega

private lemma s_spec {n : ℕ} (hn : 0 < n) :
    (s n + n) % 2 = 0 ∧ s n * s n < 13 * n * n ∧ 13 * n * n < (s n + 2) * (s n + 2) := by
  have h1 := lt_of_le_of_ne (Nat.sqrt_le (13 * n * n)) (not_sq hn)
  have h2 := Nat.lt_succ_sqrt (13 * n * n)
  dsimp only [s]; generalize Nat.sqrt (13 * n * n) = r at *
  split_ifs with h
  · exact ⟨h, h1, by nlinarith⟩
  · rcases r with _ | t
    · simp at h2; omega
    · exact ⟨by omega, by simp; nlinarith, by simpa [Nat.succ_eq_add_one] using h2⟩

private lemma s_unique {n t : ℕ} (hn : 0 < n) (hp : (t + n) % 2 = 0)
    (h1 : t * t < 13 * n * n) (h2 : 13 * n * n < (t + 2) * (t + 2)) : s n = t := by
  obtain ⟨_, a, b⟩ := s_spec hn
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := Nat.mul_le_mul (show s n + 2 ≤ t by omega) (show s n + 2 ≤ t by omega); omega
  · have := Nat.mul_le_mul (show t + 2 ≤ s n by omega) (show t + 2 ≤ s n by omega); omega

private lemma two_f {n : ℕ} (hn : 0 < n) : 2 * f n = 11 * n + 3 * s n := by
  have := (s_spec hn).1; unfold f; omega

private lemma jlem {n : ℕ} (hn : 0 < n) :
    ∃ j : ℤ, 13 * (n : ℤ) ^ 2 - (s n : ℤ) ^ 2 = 4 * j ∧ 0 < j ∧ j ≤ s n := by
  obtain ⟨_, h1, h2⟩ := s_spec hn
  obtain ⟨k, hk⟩ : ∃ k : ℕ, s n + n = 2 * k := ⟨(s n + n) / 2, by omega⟩
  have hk' : (s n : ℤ) = 2 * k - n := by omega
  have h4 : 4 * (3 * (n : ℤ) * n + k * n - k * k) = 13 * n ^ 2 - s n ^ 2 := by rw [hk']; ring
  have h1' : (s n : ℤ) ^ 2 < 13 * n ^ 2 := by exact_mod_cast (by simpa [sq, mul_assoc] using h1)
  have h2' : 13 * (n : ℤ) ^ 2 < (s n + 2) ^ 2 := by exact_mod_cast (by simpa [sq, mul_assoc] using h2)
  exact ⟨3 * n * n + k * n - k * k, h4.symm, by linarith, by nlinarith⟩

private lemma f_pos {n : ℕ} (hn : 0 < n) : n < f n := by have := two_f hn; omega

private lemma sf_D {n : ℕ} (hn : 0 < n) :
    2 * s (f n) = 11 * s n + 39 * n ∧
    13 * (f n : ℤ) ^ 2 - (s (f n) : ℤ) ^ 2 = 13 * (n : ℤ) ^ 2 - (s n : ℤ) ^ 2 := by
  obtain ⟨_, _, _⟩ := s_spec hn
  obtain ⟨t, ht⟩ : ∃ t : ℕ, 2 * t = 11 * s n + 39 * n := ⟨(11 * s n + 39 * n) / 2, by omega⟩
  obtain ⟨j, hj, hj0, hjs⟩ := jlem hn
  have hfz : 2 * (f n : ℤ) = 11 * n + 3 * s n := by exact_mod_cast two_f hn
  have htz : 2 * (t : ℤ) = 11 * s n + 39 * n := by exact_mod_cast ht
  have key : 13 * (f n : ℤ) ^ 2 - (t : ℤ) ^ 2 = 4 * j := by
    have : 4 * (13 * (f n : ℤ) ^ 2 - (t : ℤ) ^ 2) = 4 * (13 * (n : ℤ) ^ 2 - (s n : ℤ) ^ 2) := by
      linear_combination (13 * (2 * (f n : ℤ) + (11 * n + 3 * s n))) * hfz
        - (2 * (t : ℤ) + (11 * s n + 39 * n)) * htz
    linarith
  have e : s (f n) = t := s_unique (hn.trans (f_pos hn)) (by omega)
    (by exact_mod_cast (show (t : ℤ) * t < 13 * f n * f n by nlinarith))
    (by exact_mod_cast (show 13 * (f n : ℤ) * f n < (t + 2) * (t + 2) by nlinarith))
  rw [e]; exact ⟨ht, by linarith⟩

private lemma f_f (n : ℕ) : f (f n) = 11 * f n - n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [f, s]
  · have := two_f hn; have := (sf_D hn).1; have := two_f (hn.trans (f_pos hn)); omega

private lemma f_gap (n : ℕ) : f n + 2 ≤ f (n + 1) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · have := two_f Nat.one_pos; simp [f, s] at this ⊢; omega
  · have hsucc : 0 < n + 1 := by omega
    obtain ⟨_, h1, h2⟩ := s_spec hn
    obtain ⟨_, h1', h2'⟩ := s_spec hsucc
    have h3 : s n + 1 ≤ s (n + 1) := by
      by_contra hc
      have := Nat.mul_le_mul (show s (n + 1) + 2 ≤ s n + 1 by omega)
        (show s (n + 1) + 2 ≤ s n + 1 by omega)
      have : 13 * n + 6 < s n := by nlinarith
      nlinarith
    have := two_f hn; have := two_f hsucc; omega

private lemma f_mono : StrictMono f := strictMono_nat_of_lt_succ fun n => by have := f_gap n; omega

private lemma sec_eq (n : ℕ) : secondTerm n = f n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [secondTerm, f, s]
  obtain ⟨_, h1, h2⟩ := s_spec hn
  obtain ⟨m, hm⟩ : ∃ m : ℕ, s n + n = 2 * m := ⟨(s n + n) / 2, by omega⟩
  set x : ℝ := Real.sqrt 13 * n
  have hx2 : x * x = 13 * n * n := by
    dsimp [x]; nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 13 by norm_num)]
  have h1' : (s n : ℝ) * s n < 13 * n * n := by exact_mod_cast h1
  have h2' : 13 * (n : ℝ) * n < (s n + 2) * (s n + 2) := by exact_mod_cast h2
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hs0 : (0 : ℝ) ≤ s n := by positivity
  have hsx : (s n : ℝ) < x := by nlinarith
  have hxs : x < s n + 2 := by nlinarith
  have hm' : (s n : ℝ) + n = 2 * m := by exact_mod_cast hm
  have hf' : 2 * (f n : ℝ) = 11 * n + 3 * s n := by exact_mod_cast two_f hn
  have e1 : (1 + Real.sqrt 13) / 2 * (n : ℝ) = (x - s n) / 2 + ((m : ℤ) : ℝ) := by
    push_cast; dsimp [x]; linarith
  have e2 : (11 + 3 * Real.sqrt 13) / 2 * (n : ℝ) = 3 * ((x - s n) / 2) + ((f n : ℤ) : ℝ) := by
    push_cast; dsimp [x]; linarith
  unfold secondTerm
  rw [e1, e2, Int.fract_add_intCast, Int.floor_add_intCast,
    Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  simp

private lemma row_eq (a : ℕ) : ∀ h, row a h = f^[h] a ∧ row a (h + 1) = f^[h + 1] a
  | 0 => ⟨by simp [row], by simp [row, sec_eq]⟩
  | h + 1 => by
    obtain ⟨a1, a2⟩ := row_eq a h
    exact ⟨a2, by rw [row, a1, a2, iterate_succ_apply', iterate_succ_apply', iterate_succ_apply', f_f]⟩

private lemma ent (g h : ℕ) : entry g h = f^[h] (seed g) := (row_eq _ h).1

private lemma sd_def (g : ℕ) : seed g =
    sInf {n : ℕ | 0 < n ∧ ∀ r < g, ∀ h, f^[h] (seed r) ≠ n} := by
  simpa only [fun r h => (row_eq (seed r) h).1] using seed.eq_1 g

private lemma sd_mem (g : ℕ) : 0 < seed g ∧ ∀ r < g, ∀ h, f^[h] (seed r) ≠ seed g := by
  have hne : {n : ℕ | 0 < n ∧ ∀ r < g, ∀ h, f^[h] (seed r) ≠ n}.Nonempty := by
    set B := (Finset.range g).sup seed
    refine ⟨f B + 1, Nat.succ_pos _, fun r hr h hh => ?_⟩
    have hB : seed r ≤ f B := (Finset.le_sup (f := seed) (Finset.mem_range.mpr hr)).trans (f_mono.id_le B)
    rcases h with _ | h
    · simp at hh; omega
    · rw [iterate_succ_apply'] at hh
      rcases lt_or_ge B (f^[h] (seed r)) with hlt | hge
      · have := f_mono.monotone (Nat.succ_le_of_lt hlt)
        have := f_gap B; rw [Nat.succ_eq_add_one] at *; omega
      · have := f_mono.monotone hge; omega
  have hm := Nat.sInf_mem hne
  rwa [← sd_def] at hm

private lemma sd_le {g n : ℕ} (hn : 0 < n) (h : ∀ r < g, ∀ h, f^[h] (seed r) ≠ n) :
    seed g ≤ n := by rw [sd_def]; exact Nat.sInf_le ⟨hn, h⟩

private lemma sd_mono : StrictMono seed := strictMono_nat_of_lt_succ fun g => by
  obtain ⟨h0, h1⟩ := sd_mem (g + 1)
  have := sd_le h0 fun r hr => h1 r (Nat.lt_succ_of_lt hr)
  have h3 := h1 g (Nat.lt_succ_self g) 0; simp at h3; omega

private lemma it_pos {n : ℕ} (hn : 0 < n) : ∀ h, 0 < f^[h] n
  | 0 => hn
  | h + 1 => by rw [iterate_succ_apply']; exact (it_pos hn h).trans (f_pos (it_pos hn h))

private lemma uniq {g g' h h' : ℕ} (hle : h ≤ h') (e : f^[h] (seed g) = f^[h'] (seed g')) :
    g = g' ∧ h = h' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [iterate_add_apply] at e
  have e' := (f_mono.injective.iterate h) e
  rcases d with _ | d
  · simp at e'; exact ⟨sd_mono.injective e', by omega⟩
  · rw [iterate_succ_apply'] at e'
    set m := f^[d] (seed g')
    obtain ⟨h0, h1⟩ := sd_mem g
    have hm0 : 0 < m := by rcases m with _ | m <;> [simp [f, s] at e'; exact Nat.succ_pos m]; omega
    have := f_pos hm0
    by_cases hc : ∀ r < g, ∀ k, f^[k] (seed r) ≠ m
    · have := sd_le hm0 hc; omega
    · push Not at hc; obtain ⟨r, hr, k, hk⟩ := hc
      exact absurd (by rw [iterate_succ_apply', hk, ← e']) (h1 r hr (k + 1))

private lemma D_it {n : ℕ} (hn : 0 < n) : ∀ h,
    13 * (f^[h] n : ℤ) ^ 2 - (s (f^[h] n) : ℤ) ^ 2 = 13 * (n : ℤ) ^ 2 - (s n : ℤ) ^ 2
  | 0 => rfl
  | h + 1 => by rw [iterate_succ_apply', (sf_D (it_pos hn h)).2, D_it hn h]

end A120862

open OMA.S_oeis_a120862 A120862 Function in
theorem OMA.solution : type_of% @OMA.S_oeis_a120862.main := by
  refine ⟨fun g h => ent g h ▸ it_pos (sd_mem g).1 h,
    fun _ _ h => by simpa only [ent, iterate_zero, id_eq] using sd_mono h,
    fun g => strictMono_nat_of_lt_succ fun h => by
      rw [ent, ent, iterate_succ_apply']; exact f_pos (it_pos (sd_mem g).1 h),
    fun n hn => ?_,
    fun _ _ _ _ h1 h2 => by
      simp only [ent] at *
      exact ⟨by simpa only [iterate_succ_apply'] using f_mono h1,
        by simpa only [iterate_succ_apply'] using f_mono h2⟩,
    fun g => ?_⟩
  · have ⟨r, h, hrh⟩ : ∃ r h, f^[h] (seed r) = n := by
      by_contra hc; push Not at hc
      have := sd_le (g := n + 1) hn fun r _ => hc r
      have : n + 1 ≤ seed (n + 1) := sd_mono.id_le (n + 1); omega
    refine ⟨(r, h), by simpa only [ent] using hrh, fun ⟨r', h'⟩ e => ?_⟩
    simp only [ent] at e; rw [← hrh] at e
    rcases le_total h' h with hle | hle
    · obtain ⟨a, b⟩ := uniq hle e; rw [a, b]
    · obtain ⟨a, b⟩ := uniq hle e.symm; rw [a, b]
  · have hg := (sd_mem g).1
    obtain ⟨j, hj, hj0, -⟩ := jlem hg
    refine ⟨j, hj0, fun h => ?_⟩
    obtain ⟨j', hj', -, hle⟩ := jlem (it_pos hg h)
    have hjj : j' = j := by have := D_it hg h; linarith
    rw [hjj] at hj' hle; rw [ent]
    exact ⟨(s (f^[h] (seed g)) : ℤ) + 1 - j, by linarith, by linear_combination -hj'⟩
