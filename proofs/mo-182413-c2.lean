import OMAStatements.S_mo_182413_c2

namespace OMA.P_mo_182413_c2

lemma even_mono (x y s : ℝ) (h1 : x ^ 2 * s ^ 3 = s + 1) (h2 : x * y * s ^ 3 = 1)
    (h3 : y ^ 2 * s ^ 3 = s - 1) (hs : s ^ 2 = 2) :
    ∀ k i j : ℕ, i + j = 2 * k → ∃ a b : ℤ, x ^ i * y ^ j * s ^ (3 * k) = a + b * s := by
  intro k
  induction k with
  | zero =>
    intro i j h
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    exact ⟨1, 0, by simp⟩
  | succ k ih =>
    intro i j h
    by_cases hi : 2 ≤ i
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hi
      obtain ⟨a, b, e⟩ := ih i j (by omega)
      refine ⟨a + 2 * b, a + b, ?_⟩
      push_cast
      calc _ = (x ^ i * y ^ j * s ^ (3 * k)) * (x ^ 2 * s ^ 3) := by ring
        _ = _ := by rw [e, h1]; linear_combination (b : ℝ) * hs
    · by_cases hj : 2 ≤ j
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj
        obtain ⟨a, b, e⟩ := ih i j (by omega)
        refine ⟨-a + 2 * b, a - b, ?_⟩
        push_cast
        calc _ = (x ^ i * y ^ j * s ^ (3 * k)) * (y ^ 2 * s ^ 3) := by ring
          _ = _ := by rw [e, h3]; linear_combination (b : ℝ) * hs
      · obtain ⟨rfl, rfl, rfl⟩ : i = 1 ∧ j = 1 ∧ k = 0 := by omega
        exact ⟨1, 0, by simpa using h2⟩

lemma spow (s : ℝ) (hs : s ^ 2 = 2) (r : ℕ) (a b : ℤ) :
    ∃ c d : ℤ, (a + b * s) * s ^ r = c + d * s := by
  induction r with
  | zero => exact ⟨a, b, by simp⟩
  | succ r ih =>
    obtain ⟨c, d, e⟩ := ih
    refine ⟨2 * d, c, ?_⟩
    push_cast
    rw [pow_succ, ← mul_assoc, e]
    linear_combination (d : ℝ) * hs

lemma mono (x y s : ℝ) (h1 : x ^ 2 * s ^ 3 = s + 1) (h2 : x * y * s ^ 3 = 1)
    (h3 : y ^ 2 * s ^ 3 = s - 1) (hs : s ^ 2 = 2) (hy : y = x * (s - 1)) (m i j : ℕ)
    (h : i + j ≤ 2 * m + 1) :
    ∃ a b c d : ℤ, x ^ i * y ^ j * s ^ (3 * m) = (a + b * s) + x * (c + d * s) := by
  have E := even_mono x y s h1 h2 h3 hs
  rcases Nat.even_or_odd' (i + j) with ⟨k, hk | hk⟩
  · obtain ⟨a, b, e⟩ := E k i j hk
    obtain ⟨c, d, e'⟩ := spow s hs (3 * (m - k)) a b
    refine ⟨c, d, 0, 0, ?_⟩
    have : 3 * m = 3 * k + 3 * (m - k) := by omega
    rw [this, pow_add, ← mul_assoc, e, e']
    simp
  · have : 3 * m = 3 * k + 3 * (m - k) := by omega
    rcases i with _ | i
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      obtain ⟨a, b, e⟩ := E k 0 j (by omega)
      obtain ⟨c, d, e'⟩ := spow s hs (3 * (m - k)) (-a + 2 * b) (a - b)
      refine ⟨0, 0, c, d, ?_⟩
      rw [← e', this]
      push_cast
      calc _ = (x ^ 0 * y ^ j * s ^ (3 * k)) * y * s ^ (3 * (m - k)) := by ring
        _ = _ := by rw [e, hy]; linear_combination (b : ℝ) * x * s ^ (3 * (m - k)) * hs
    · obtain ⟨a, b, e⟩ := E k i j (by omega)
      obtain ⟨c, d, e'⟩ := spow s hs (3 * (m - k)) a b
      refine ⟨0, 0, c, d, ?_⟩
      rw [← e', this]
      push_cast
      calc _ = (x ^ i * y ^ j * s ^ (3 * k)) * x * s ^ (3 * (m - k)) := by ring
        _ = _ := by rw [e]; ring

lemma poly (x y s : ℝ) (h1 : x ^ 2 * s ^ 3 = s + 1) (h2 : x * y * s ^ 3 = 1)
    (h3 : y ^ 2 * s ^ 3 = s - 1) (hs : s ^ 2 = 2) (hy : y = x * (s - 1)) (m : ℕ)
    (p : MvPolynomial (Fin 2) ℤ) (hp : p.totalDegree ≤ 2 * m + 1) :
    ∃ a b c d : ℤ, MvPolynomial.aeval ![x, y] p * s ^ (3 * m)
      = (a + b * s) + x * (c + d * s) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_induction _
    (fun z : ℝ => ∃ a b c d : ℤ, z * s ^ (3 * m) = (a + b * s) + x * (c + d * s)) ?_ ?_ ?_
  · rintro u v ⟨a, b, c, d, e⟩ ⟨a', b', c', d', e'⟩
    refine ⟨a + a', b + b', c + c', d + d', ?_⟩
    push_cast
    linear_combination e + e'
  · exact ⟨0, 0, 0, 0, by simp⟩
  · intro t ht
    have hd := MvPolynomial.le_totalDegree ht
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hd
    obtain ⟨a, b, c, d, e⟩ := mono x y s h1 h2 h3 hs hy m (t 0) (t 1) (by omega)
    refine ⟨p.coeff t * a, p.coeff t * b, p.coeff t * c, p.coeff t * d, ?_⟩
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, eq_intCast]
    push_cast
    linear_combination ((p.coeff t : ℤ) : ℝ) * e

lemma lin (s : ℝ) (hs : s = √2) (a b : ℤ) (h : (a : ℝ) + b * s = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb
    have : Irrational ((a : ℝ) + b * s) := by
      rw [hs]; exact (irrational_sqrt_two.intCast_mul hb).intCast_add a
    exact this (by rw [h]; exact ⟨0, by simp⟩)
  subst hb
  exact ⟨by simpa using h, rfl⟩

lemma contra (x s : ℝ) (hs : s = √2) (hs2 : s ^ 2 = 2) (hx : 4 * x ^ 2 = 2 + s) (a b c d : ℤ)
    (h : 1 = (a + b * s) * s + x * (c + d * s) * s) : False := by
  have key : ((2 * c ^ 2 + 4 * d ^ 2 + 4 * c * d - 2 * (1 - 2 * b) ^ 2 - 4 * a ^ 2 : ℤ) : ℝ)
      + ((c ^ 2 + 2 * d ^ 2 + 4 * c * d + 4 * (1 - 2 * b) * a : ℤ) : ℝ) * s = 0 := by
    have h' : x * (c + d * s) * s = 1 - 2 * b - a * s := by linear_combination -h - b * hs2
    have h'' : (2 + s) * (c + d * s) ^ 2 * s ^ 2 = 4 * (1 - 2 * b - a * s) ^ 2 := by
      rw [← h', ← hx]; ring
    rw [hs2] at h''
    push_cast
    linear_combination h'' / 2 + (-(2 + s) * d ^ 2 - 2 * c * d + 2 * a ^ 2) * hs2
  obtain ⟨e1, e2⟩ := lin s hs _ _ key
  have hc : Even c := by
    have : Even (c ^ 2) := ⟨-(d ^ 2 + 2 * c * d + 2 * (1 - 2 * b) * a), by linarith⟩
    exact (Int.even_pow.1 this).1
  obtain ⟨c, rfl⟩ := hc
  ring_nf at e1 e2
  omega

end OMA.P_mo_182413_c2

open OMA.P_mo_182413_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_182413_c2.main := by
  intro n
  obtain ⟨s, hs⟩ : ∃ s, s = √2 := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; positivity
  have hs2 : s ^ 2 = 2 := by rw [hs]; exact Real.sq_sqrt (by norm_num)
  obtain ⟨x, hxd⟩ : ∃ x, x = Real.cos (Real.pi / 8) := ⟨_, rfl⟩
  obtain ⟨y, hyd⟩ : ∃ y, y = Real.sin (Real.pi / 8) := ⟨_, rfl⟩
  have x0 : 0 < x := by
    rw [hxd]; exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have e4 : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
  have hxx : 4 * x ^ 2 = 2 + s := by
    have := Real.cos_sq (Real.pi / 8)
    rw [e4, Real.cos_pi_div_four, ← hxd, ← hs] at this
    linarith
  have hyy : 4 * y ^ 2 = 2 - s := by
    have := Real.sin_sq_add_cos_sq (Real.pi / 8)
    rw [← hxd, ← hyd] at this
    linarith
  have hxy : 4 * (x * y) = s := by
    have := Real.sin_two_mul (Real.pi / 8)
    rw [e4, Real.sin_pi_div_four, ← hxd, ← hyd, ← hs] at this
    linarith
  have s3 : s ^ 3 = 2 * s := by linear_combination s * hs2
  have h1 : x ^ 2 * s ^ 3 = s + 1 := by rw [s3]; linear_combination s / 2 * hxx + hs2 / 2
  have h2 : x * y * s ^ 3 = 1 := by rw [s3]; linear_combination s / 2 * hxy + hs2 / 2
  have h3 : y ^ 2 * s ^ 3 = s - 1 := by rw [s3]; linear_combination s / 2 * hyy - hs2 / 2
  have hy : y = x * (s - 1) := by
    apply mul_left_cancel₀ (mul_pos four_pos x0).ne'
    linear_combination hxy - (s - 1) * hxx - hs2
  have hsn : √(2 ^ n) = s ^ n := by
    rw [hs, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]
  have hceil : ⌈(n : ℚ) / 3⌉₊ = (n + 2) / 3 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [Nat.ceil_eq_iff (by omega)]
    have a1 : (n + 2) / 3 - 1 = (n - 1) / 3 := by omega
    have a2 : 3 * ((n + 2) / 3 - 1) < n := by omega
    have a3 : n ≤ 3 * ((n + 2) / 3) := by omega
    have a2' : (3 : ℚ) * (((n + 2) / 3 - 1 : ℕ) : ℚ) < n := by exact_mod_cast a2
    have a3' : (n : ℚ) ≤ 3 * (((n + 2) / 3 : ℕ) : ℚ) := by exact_mod_cast a3
    constructor <;> linarith
  rw [hceil, hsn, ← hxd, ← hyd]
  have lower : ∀ p : MvPolynomial (Fin 2) ℤ, MvPolynomial.aeval ![x, y] p = 1 / s ^ n →
      2 * ((n + 2) / 3) ≤ p.totalDegree := by
    intro p hp
    by_contra hlt
    obtain ⟨m, hm⟩ : ∃ m, (n + 2) / 3 = m + 1 := ⟨(n + 2) / 3 - 1, by omega⟩
    obtain ⟨a, b, c, d, e⟩ := poly x y s h1 h2 h3 hs2 hy m p (by omega)
    obtain ⟨r, rfl⟩ : ∃ r, n = 3 * m + (r + 1) := ⟨n - 3 * m - 1, by omega⟩
    obtain ⟨a', b', e1⟩ := spow s hs2 r a b
    obtain ⟨c', d', e2⟩ := spow s hs2 r c d
    apply contra x s hs hs2 hxx a' b' c' d'
    rw [← e1, ← e2]
    have : (1 : ℝ) = (MvPolynomial.aeval ![x, y] p * s ^ (3 * m)) * s ^ (r + 1) := by
      rw [hp, mul_assoc, ← pow_add]; field_simp
    rw [e] at this
    linear_combination this
  have upper : ∃ p : MvPolynomial (Fin 2) ℤ, p.totalDegree ≤ 2 * ((n + 2) / 3) ∧
      MvPolynomial.aeval ![x, y] p = 1 / s ^ n := by
    have key : ∀ (k r e : ℕ) (q : MvPolynomial (Fin 2) ℤ), q.totalDegree ≤ e →
        MvPolynomial.aeval ![x, y] q = 1 / s ^ r →
        ∃ p : MvPolynomial (Fin 2) ℤ, p.totalDegree ≤ 2 * k + e ∧
          MvPolynomial.aeval ![x, y] p = 1 / s ^ (3 * k + r) := by
      intro k r e q hq hv
      refine ⟨(MvPolynomial.X 0 * MvPolynomial.X 1) ^ k * q, ?_, ?_⟩
      · refine (MvPolynomial.totalDegree_mul _ _).trans (add_le_add ?_ hq)
        refine (MvPolynomial.totalDegree_pow _ _).trans ?_
        have := MvPolynomial.totalDegree_mul (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ)
          (MvPolynomial.X 1)
        rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X] at this
        nlinarith
      · have hxy' : x * y = 1 / s ^ 3 := by rw [eq_div_iff (by positivity)]; exact h2
        simp only [map_mul, map_pow, MvPolynomial.aeval_X, hv, Matrix.cons_val_zero,
          Matrix.cons_val_one, hxy']
        rw [pow_add, pow_mul, div_pow, one_pow, div_mul_div_comm, one_mul]
    have hX : ∀ i j : Fin 2,
        (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin 2) ℤ).totalDegree ≤ 2 := by
      intro i j
      have := MvPolynomial.totalDegree_mul (MvPolynomial.X i : MvPolynomial (Fin 2) ℤ)
          (MvPolynomial.X j)
      rwa [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X] at this
    have h012 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases h012 with h | h | h
    · obtain ⟨p, a, b⟩ := key (n / 3) 0 0 1 (by simp) (by simp)
      exact ⟨p, by omega, by rw [b]; congr 2; omega⟩
    · obtain ⟨p, a, b⟩ := key (n / 3) 1 2
        (MvPolynomial.X 0 * MvPolynomial.X 0 - MvPolynomial.X 1 * MvPolynomial.X 1)
        ((MvPolynomial.totalDegree_sub _ _).trans (max_le (hX _ _) (hX _ _))) (by
          simp only [map_sub, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          rw [eq_div_iff (by positivity)]
          linear_combination s / 4 * hxx - s / 4 * hyy + hs2 / 2)
      exact ⟨p, by omega, by rw [b]; congr 2; omega⟩
    · obtain ⟨p, a, b⟩ := key (n / 3) 2 2
        (MvPolynomial.X 0 * MvPolynomial.X 0 - MvPolynomial.X 0 * MvPolynomial.X 1)
        ((MvPolynomial.totalDegree_sub _ _).trans (max_le (hX _ _) (hX _ _))) (by
          simp only [map_sub, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          rw [eq_div_iff (by positivity), hs2]
          linear_combination hxx / 2 - hxy / 2)
      exact ⟨p, by omega, by rw [b]; congr 2; omega⟩
  constructor
  · obtain ⟨p, a, b⟩ := upper
    exact ⟨p, le_antisymm a (lower p b), b⟩
  · rintro d ⟨p, rfl, b⟩
    exact lower p b
