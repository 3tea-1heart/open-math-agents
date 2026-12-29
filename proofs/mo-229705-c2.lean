import OMAStatements.S_mo_229705_c2

namespace OMA.P_mo_229705_c2

theorem part1 (p : ℕ → ℕ) (hp : StrictMono p) (hpr : ∀ n, (p n).Prime)
    (hl : Filter.Tendsto (fun n => (p (n + 1) : ℝ) / p n) Filter.atTop (nhds 1)) :
    Set.Ioi (0 : ℝ) ⊆ closure {x : ℝ | ∃ m n, x = (p n : ℝ) / p m} := by
  intro x hx
  have hx : 0 < x := hx
  have pos : ∀ n, (0 : ℝ) < p n := fun n => by exact_mod_cast (hpr n).pos
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hδ : (1 : ℝ) < 1 + ε / x := by have := div_pos hε hx; linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hl.eventually_lt_const hδ)
  obtain ⟨m, hm⟩ := exists_nat_gt ((p N : ℝ) / x)
  have hm' : (p N : ℝ) < x * p m := by
    rw [div_lt_iff₀ hx] at hm
    have h1 : (m : ℝ) ≤ p m := by exact_mod_cast hp.le_apply
    nlinarith
  have hex : ∃ k, x * p m < p k := by
    obtain ⟨k, hk⟩ := exists_nat_gt (x * p m)
    exact ⟨k, hk.trans_le (by exact_mod_cast hp.le_apply)⟩
  classical
  have hs := Nat.find_spec hex
  have hmin := fun j => @Nat.find_min _ _ hex j
  generalize Nat.find hex = k at hs hmin
  have hNk : N < k := by
    have : (p N : ℝ) < p k := hm'.trans hs
    exact hp.lt_iff_lt.1 (by exact_mod_cast this)
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have h1 : (p n : ℝ) ≤ x * p m := not_lt.1 (hmin n (by omega))
  have h2 := hN n (by omega)
  rw [div_lt_iff₀ (pos n)] at h2
  refine ⟨p n / p m, ⟨m, n, rfl⟩, ?_⟩
  have hr : (p n : ℝ) / p m ≤ x := by rwa [div_le_iff₀ (pos m)]
  have h3 : x < (1 + ε / x) * (p n / p m) := by
    rw [← mul_div_assoc, lt_div_iff₀ (pos m)]
    linarith
  have h4 : ε / x * (p n / p m) ≤ ε := by
    calc ε / x * (p n / p m) ≤ ε / x * x := by gcongr
      _ = ε := by field_simp
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

theorem step (q : {q : ℕ // q.Prime}) :
    ∃ r : {q : ℕ // q.Prime}, 2 * q.1 < r.1 ∧ r.1 ≤ 4 * q.1 := by
  obtain ⟨r, hr, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * q.1)
    (by have := q.2.pos; omega)
  exact ⟨⟨r, hr⟩, h1, by simp only; omega⟩

theorem part2 : ∃ p : ℕ → ℕ, StrictMono p ∧ (∀ n, (p n).Prime) ∧ (∀ n, p (n + 1) ≤ 4 * p n) ∧
      ¬ Set.Ioi (0 : ℝ) ⊆ closure {x : ℝ | ∃ m n, x = (p n : ℝ) / p m} := by
  choose f hf1 hf2 using step
  let s : ℕ → {q : ℕ // q.Prime} := fun n => Nat.rec ⟨2, Nat.prime_two⟩ (fun _ q => f q) n
  have hs : ∀ n, s (n + 1) = f (s n) := fun n => rfl
  have h2 : ∀ n, 2 * (s n).1 < (s (n + 1)).1 := fun n => by rw [hs]; exact hf1 _
  have hmono : StrictMono (fun n => (s n).1) :=
    strictMono_nat_of_lt_succ (fun n => by have := h2 n; omega)
  refine ⟨fun n => (s n).1, hmono, fun n => (s n).2,
    fun n => by simp only [hs]; exact hf2 _, ?_⟩
  intro hsub
  have h34 := hsub (show (3 / 4 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num [Set.mem_Ioi])
  obtain ⟨y, ⟨hy1, hy2⟩, m, n, rfl⟩ := mem_closure_iff.1 h34 (Set.Ioo (1 / 2) 1) isOpen_Ioo
    (by constructor <;> norm_num)
  have pos : (0 : ℝ) < (s m).1 := by exact_mod_cast (s m).2.pos
  rw [lt_div_iff₀ pos] at hy1
  rw [div_lt_one pos] at hy2
  have hnm : n < m := hmono.lt_iff_lt.1 (by exact_mod_cast hy2)
  have h3 : (s (n + 1)).1 ≤ (s m).1 := hmono.monotone hnm
  have h4 : (2 * (s n).1 : ℝ) < (s m).1 := by exact_mod_cast (h2 n).trans_le h3
  linarith

end OMA.P_mo_229705_c2

theorem OMA.solution : type_of% @OMA.S_mo_229705_c2.main :=
  ⟨OMA.P_mo_229705_c2.part1, OMA.P_mo_229705_c2.part2⟩
