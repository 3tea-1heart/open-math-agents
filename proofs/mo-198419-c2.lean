import OMAStatements.S_mo_198419_c2

namespace OMA.P_mo_198419_c2
open OMA.S_mo_198419_c2 Filter Topology

noncomputable def f (x : ℝ) : ℝ := x * Real.log x * Real.log (Real.log x)
noncomputable def g (x : ℝ) : ℝ := Real.log (Real.log (Real.log x))
noncomputable def a (m : ℕ) : ℕ := ⌊f m⌋₊

lemma log_gt_one {x : ℝ} (hx : 3 ≤ x) : 1 < Real.log x := by
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

lemma f_deriv {x : ℝ} (hx : 3 ≤ x) : HasDerivAt f
    (Real.log x * Real.log (Real.log x) + Real.log (Real.log x) + 1) x := by
  have h1 := log_gt_one hx
  have hx0 : x ≠ 0 := by linarith
  have h2 := Real.hasDerivAt_log hx0
  have h3 := ((hasDerivAt_id x).mul h2).mul (h2.log (by linarith))
  refine h3.congr_deriv ?_
  have : Real.log x ≠ 0 := by linarith
  simp only [id, Pi.mul_apply]
  field_simp

lemma f_step {x : ℝ} (hx : 3 ≤ x) : f x + 1 ≤ f (x + 1) := by
  have := (convex_Ici (3:ℝ)).mul_sub_le_image_sub_of_le_deriv (f := f) (C := 1)
    (fun y hy => (f_deriv hy).continuousAt.continuousWithinAt)
    (fun y hy => (f_deriv (interior_subset hy)).differentiableAt.differentiableWithinAt)
    (fun y hy => by
      have hy' : 3 ≤ y := interior_subset hy
      rw [(f_deriv hy').deriv]
      have h1 := log_gt_one hy'
      have h2 := Real.log_pos h1
      nlinarith [mul_pos (by linarith : 0 < Real.log y) h2])
    x hx (x + 1) (by simp only [Set.mem_Ici]; linarith) (by linarith)
  linarith

lemma f_nonneg {x : ℝ} (hx : 3 ≤ x) : 0 ≤ f x := by
  have h1 := log_gt_one hx
  have h2 := Real.log_pos h1
  unfold f
  positivity

lemma a_step {m : ℕ} (hm : 3 ≤ m) : a m < a (m + 1) := by
  have h3 : (3:ℝ) ≤ m := by exact_mod_cast hm
  have := f_step h3
  have h0 := f_nonneg h3
  unfold a
  rw [Nat.lt_iff_add_one_le, ← Nat.floor_add_one h0]
  push_cast
  exact Nat.floor_le_floor this

lemma a_strict {m k : ℕ} (hm : 3 ≤ m) (h : m < k) : a m < a k := by
  induction k, h using Nat.le_induction with
  | base => exact a_step hm
  | succ k hk ih => exact ih.trans (a_step (by omega))

lemma log16 {x : ℝ} (hx : 16 ≤ x) : 2 < Real.log x ∧ 1 < Real.log (Real.log x) := by
  have h : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have h2 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16:ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have h3 := Real.log_two_gt_d9
  refine ⟨by linarith, ?_⟩
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

lemma f_ge {x : ℝ} (hx : 16 ≤ x) : x ≤ f x := by
  obtain ⟨h1, h2⟩ := log16 hx
  unfold f
  rw [mul_assoc]
  exact le_mul_of_one_le_right (by linarith) (by nlinarith)

lemma a_ge {m : ℕ} (hm : 16 ≤ m) : m ≤ a m :=
  Nat.le_floor (f_ge (by exact_mod_cast hm))

lemma g_deriv {x : ℝ} (hx : 16 ≤ x) : HasDerivAt g (1 / f x) x := by
  obtain ⟨h1, h2⟩ := log16 hx
  have h3 := ((Real.hasDerivAt_log (by linarith : x ≠ 0)).log (by linarith)).log (by linarith)
  refine h3.congr_deriv ?_
  unfold f
  have : x ≠ 0 := by linarith
  have : Real.log x ≠ 0 := by linarith
  have : Real.log (Real.log x) ≠ 0 := by linarith
  field_simp

lemma f_mono {x y : ℝ} (hx : 16 ≤ x) (h : x ≤ y) : f x ≤ f y := by
  obtain ⟨h1, h2⟩ := log16 hx
  have h3 : Real.log x ≤ Real.log y := Real.log_le_log (by linarith) h
  have h4 : Real.log (Real.log x) ≤ Real.log (Real.log y) := Real.log_le_log (by linarith) h3
  unfold f
  have : 0 < x := by linarith
  have : 0 < Real.log x := by linarith
  have : 0 < Real.log (Real.log x) := by linarith
  have : 0 < y := by linarith
  have : 0 < Real.log y := by linarith
  gcongr

lemma g_step {x : ℝ} (hx : 16 ≤ x) : 1 / f (x + 1) ≤ g (x + 1) - g x ∧
    g (x + 1) - g x ≤ 1 / f x := by
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope g (fun y => 1 / f y) (by linarith : x < x + 1)
    (fun y hy => (g_deriv (hx.trans hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => g_deriv (hx.trans hy.1.le))
  have h' : g (x + 1) - g x = 1 / f c := by rw [h]; ring
  have h16 : 16 ≤ c := hx.trans hc.1.le
  have p1 := f_ge hx
  have p2 := f_ge h16
  rw [h']
  exact ⟨one_div_le_one_div_of_le (by linarith) (f_mono h16 hc.2.le),
    one_div_le_one_div_of_le (by linarith) (f_mono hx hc.1.le)⟩

noncomputable def P (M : ℕ) : ℝ := ∑ m ∈ Finset.Icc 3 M, 1 / (a m : ℝ)

lemma summable_tele : Summable (fun i : ℕ => 1 / f ((i + 16 : ℕ) : ℝ) - 1 / f ((i + 16 : ℕ) + 1 : ℝ)) := by
  have key : ∀ i : ℕ, (16:ℝ) ≤ ((i + 16 : ℕ) : ℝ) := fun i => by push_cast; linarith [i.cast_nonneg (α := ℝ)]
  refine summable_of_sum_range_le (c := 1 / f ((0 + 16 : ℕ) : ℝ)) (fun i => ?_) (fun n => ?_)
  · have := g_step (key i)
    linarith
  · have := Finset.sum_range_sub' (fun i : ℕ => 1 / f ((i + 16 : ℕ) : ℝ)) n
    have e : ∀ i : ℕ, ((i + 16 : ℕ) + 1 : ℝ) = ((i + 1 + 16 : ℕ) : ℝ) := fun i => by push_cast; ring
    simp only [e]
    rw [this]
    have : 0 ≤ 1 / f ((n + 16 : ℕ) : ℝ) := by
      have := f_ge (key n); have := key n
      exact one_div_nonneg.2 (by linarith)
    linarith

lemma floor_bound {x : ℝ} (hx : 16 ≤ x) (n : ℕ) (hn : (n:ℝ) = x) :
    0 ≤ 1 / (a n : ℝ) - 1 / f x ∧ 1 / (a n : ℝ) - 1 / f x ≤ 1 / (n:ℝ) ^ 2 := by
  subst hn
  have h1 := f_ge hx
  have h2 : (n:ℝ) ≤ a n := by exact_mod_cast a_ge (by exact_mod_cast hx)
  have h3 : (a n : ℝ) ≤ f n := Nat.floor_le (by linarith)
  have h4 : f n < a n + 1 := Nat.lt_floor_add_one _
  have p1 : (0:ℝ) < a n := by linarith
  have p2 : 0 < f n := by linarith
  refine ⟨sub_nonneg.2 (one_div_le_one_div_of_le p1 h3), ?_⟩
  rw [div_sub_div _ _ p1.ne' p2.ne', div_le_div_iff₀ (by positivity) (by nlinarith)]
  have : (n:ℝ)^2 ≤ a n * f n := by nlinarith
  nlinarith [sq_nonneg (n:ℝ)]

lemma P_tendsto : ∃ γ, Tendsto (fun M : ℕ => P M - g M) atTop (𝓝 γ) := by
  have key : ∀ i : ℕ, (16:ℝ) ≤ ((i + 16 : ℕ) : ℝ) := fun i => by push_cast; linarith [i.cast_nonneg (α := ℝ)]
  let u : ℕ → ℝ := fun i => P (i + 16) - g ((i + 16 : ℕ) : ℝ)
  have hsum : Summable (fun i => u (i + 1) - u i) := by
    have h2 : Summable (fun i : ℕ => 1 / ((i + 17 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 17).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine Summable.of_norm_bounded (summable_tele.add h2) (fun i => ?_)
    have e1 : P (i + 1 + 16) = P (i + 16) + 1 / (a (i + 17) : ℝ) := by
      unfold P
      rw [show i + 1 + 16 = (i + 16) + 1 by ring, Finset.sum_Icc_succ_top (by omega)]
    have e2 : ((i + 1 + 16 : ℕ) : ℝ) = ((i + 16 : ℕ) : ℝ) + 1 := by push_cast; ring
    have e3 : ((i + 17 : ℕ) : ℝ) = ((i + 16 : ℕ) : ℝ) + 1 := by push_cast; ring
    have s := g_step (key i)
    have b := floor_bound (x := ((i + 16 : ℕ) : ℝ) + 1) (by linarith [key i]) (i + 17) e3
    simp only [u]
    rw [e1, e2, Real.norm_eq_abs, abs_le]
    have : 0 ≤ 1 / ((i + 17 : ℕ) : ℝ) ^ 2 := by positivity
    rw [e3] at b this
    constructor <;> linarith [s.1, s.2, b.1, b.2]
  refine ⟨u 0 + ∑' i, (u (i + 1) - u i), ?_⟩
  rw [← tendsto_add_atTop_iff_nat 16]
  have := (hsum.hasSum.tendsto_sum_nat).const_add (u 0)
  simp only [Finset.sum_range_sub] at this
  simpa [u] using this

/-- number of the last term `≤ n` -/
noncomputable def N (n : ℕ) : ℕ := Nat.findGreatest (fun m => a m ≤ n) n

lemma N_ge {n m : ℕ} (hm : 16 ≤ m) (h : a m ≤ n) : m ≤ N n :=
  Nat.le_findGreatest ((a_ge hm).trans h) h

lemma N_tendsto : Tendsto N atTop atTop := by
  refine tendsto_atTop.2 (fun b => ?_)
  filter_upwards [eventually_ge_atTop (a (b + 16))] with n hn
  have := N_ge (by omega) hn
  omega

lemma N_spec {n : ℕ} (hn : a 16 ≤ n) : 16 ≤ N n ∧ a (N n) ≤ n ∧ n < a (N n + 1) ∧ N n ≤ n := by
  have h16 := N_ge le_rfl hn
  refine ⟨h16, Nat.findGreatest_spec (P := fun m => a m ≤ n) ((a_ge le_rfl).trans hn) hn, ?_,
    Nat.findGreatest_le _⟩
  by_contra h
  push Not at h
  have := N_ge (by omega) h
  omega

lemma partialSum_eq {n : ℕ} (hn : a 16 ≤ n) : partialSum n = P (N n) := by
  classical
  obtain ⟨h16, h1, h2, -⟩ := N_spec hn
  have mono : ∀ {i j}, 3 ≤ i → i ≤ j → a i ≤ a j := fun {i j} hi hij => by
    rcases hij.eq_or_lt with rfl | h
    · rfl
    · exact (a_strict hi h).le
  have himg : P (N n) = ∑ k ∈ (Finset.Icc 3 (N n)).image a, 1 / (k : ℝ) := by
    unfold P
    rw [Finset.sum_image]
    intro i hi j hj hij
    simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (a_strict hi.1 h).ne
    · exact h
    · exact absurd hij (a_strict hj.1 h).ne'
  rw [himg]
  unfold partialSum
  refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, hkn⟩, -, m, hm, hkm⟩ := hk
    simp only [Finset.mem_image, Finset.mem_Icc]
    refine ⟨m, ⟨hm, ?_⟩, hkm.symm⟩
    by_contra h
    push Not at h
    have h4 : a (N n + 1) ≤ a m := mono (by omega) h
    have h5 : a m = k := hkm.symm
    omega
  · intro k hk
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_Icc, Finset.mem_filter] at hk
    obtain ⟨⟨m, ⟨hm, hmN⟩, rfl⟩, h⟩ := hk
    have h6 := mono hm hmN
    have : a m = 0 := by
      by_contra h0
      exact h ⟨⟨by omega, by omega⟩, by omega, m, hm, rfl⟩
    simp [this]

lemma log_ratio {u v : ℕ → ℝ} {C : ℝ} (hv : Tendsto v atTop atTop)
    (h : ∀ᶠ n in atTop, v n ≤ u n ∧ u n ≤ v n + C) :
    Tendsto (fun n => Real.log (u n) - Real.log (v n)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n => C / v n) atTop (𝓝 0) := hv.const_div_atTop C
  refine squeeze_zero' ?_ ?_ h0
  · filter_upwards [h, hv.eventually_gt_atTop 0] with n hn hp
    exact sub_nonneg.2 (Real.log_le_log hp hn.1)
  · filter_upwards [h, hv.eventually_gt_atTop 0] with n hn hp
    have hu : 0 < u n := by linarith
    rw [← Real.log_div hu.ne' hp.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one hp.ne']
    gcongr
    linarith

lemma g_N : Tendsto (fun n : ℕ => g n - g (N n)) atTop (𝓝 0) := by
  have hN : Tendsto (fun n => ((N n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp N_tendsto
  refine log_ratio (u := fun n : ℕ => Real.log (Real.log n)) (C := Real.log 6)
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hN)) ?_
  filter_upwards [eventually_ge_atTop (a 16)] with n hn
  obtain ⟨h16, h1, h2, h3⟩ := N_spec hn
  have h16' : (16:ℝ) ≤ N n := by exact_mod_cast h16
  have h3' : (N n : ℝ) ≤ n := by exact_mod_cast h3
  obtain ⟨l1, l2⟩ := log16 h16'
  have m1 : Real.log (N n) ≤ Real.log n := Real.log_le_log (by linarith) h3'
  refine ⟨Real.log_le_log (by linarith) m1, ?_⟩
  rw [← Real.log_mul (by linarith) (by norm_num)]
  refine Real.log_le_log (by linarith) ?_
  set y : ℝ := (N n : ℝ) + 1 with hy
  have hfy : (n:ℝ) ≤ y ^ 3 := by
    have e1 : (n:ℝ) ≤ a (N n + 1) := by exact_mod_cast h2.le
    have e2 : (a (N n + 1) : ℝ) ≤ f y := by
      have := Nat.floor_le (a := f ((N n + 1 : ℕ) : ℝ)) (f_nonneg (by push_cast; linarith))
      push_cast at this
      simpa [a, hy] using this
    have hy16 : 16 ≤ y := by linarith
    obtain ⟨q1, q2⟩ := log16 hy16
    have e3 : Real.log y ≤ y := Real.log_le_self (by linarith)
    have e4 : Real.log (Real.log y) ≤ y := (Real.log_le_self (by linarith)).trans e3
    have e5 : f y ≤ y * y * y := by
      unfold f
      gcongr
    calc (n:ℝ) ≤ y * y * y := by linarith
      _ = y ^ 3 := by ring
  have hyN : y ≤ (N n : ℝ) ^ 2 := by nlinarith
  have hfin : (n:ℝ) ≤ (N n : ℝ) ^ 6 := by
    calc (n:ℝ) ≤ y ^ 3 := hfy
      _ ≤ ((N n : ℝ) ^ 2) ^ 3 := by gcongr
      _ = _ := by ring
  have := Real.log_le_log (by linarith) hfin
  rw [Real.log_pow] at this
  push_cast at this
  linarith

lemma part1 : ∃ γ : ℝ, Tendsto (fun n : ℕ => partialSum n - g n) atTop (𝓝 γ) := by
  obtain ⟨γ, h⟩ := P_tendsto
  refine ⟨γ, ?_⟩
  have := (h.comp N_tendsto).sub g_N
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop (a 16)] with n hn
  rw [partialSum_eq hn]
  simp only [Function.comp]
  ring

/-- the Euler product bound -/
lemma harmonic_le (n : ℕ) : (harmonic n : ℝ) ≤ ∏ p ∈ Nat.primesBelow (n + 1), (1 - (p:ℝ)⁻¹)⁻¹ := by
  let F : ℕ →* ℝ :=
    { toFun := fun k => (k:ℝ)⁻¹, map_one' := by simp, map_mul' := fun x y => by simp [mul_comm] }
  have h := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric (f := F)
    (fun {p} hp => by
      have : (1:ℝ) < p := by exact_mod_cast hp.one_lt
      simp only [F, MonoidHom.coe_mk, OneHom.coe_mk, norm_inv, Real.norm_natCast]
      exact inv_lt_one_of_one_lt₀ this) (n + 1)
  have h2 := h.2
  have hin : ∀ k ∈ Finset.Icc 1 n, k ∈ (n + 1).smoothNumbers := fun k hk => by
    rw [Finset.mem_Icc] at hk
    exact Nat.mem_smoothNumbers_of_lt (by omega) (by omega)
  rw [harmonic_eq_sum_Icc]
  push_cast
  refine le_trans (le_of_eq ?_) (sum_le_hasSum ((Finset.Icc 1 n).subtype (· ∈ (n + 1).smoothNumbers))
    (fun i _ => by simp [F]) h2)
  rw [Finset.sum_subtype_of_mem (fun k : ℕ => F k) hin]
  rfl

lemma prime_bound : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → Real.log (Real.log (n + 1)) ≤ primeSum n + C := by
  have hs : Summable (fun k : ℕ => 2 * (1 / (k:ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left 2
  refine ⟨∑' k : ℕ, 2 * (1 / (k:ℝ) ^ 2), fun n hn => ?_⟩
  have h0 : 0 < Real.log (n + 1) := Real.log_pos (by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  have h1 : Real.log (n + 1) ≤ harmonic n := by exact_mod_cast log_add_one_le_harmonic n
  have hset : Nat.primesBelow (n + 1) = {p ∈ Finset.Icc 1 n | p.Prime} := by
    ext p
    simp only [Nat.mem_primesBelow, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨h, hp⟩; exact ⟨⟨hp.one_le, by omega⟩, hp⟩
    · rintro ⟨⟨_, h⟩, hp⟩; exact ⟨by omega, hp⟩
  have hp2 : ∀ p ∈ Nat.primesBelow (n + 1), (2:ℝ) ≤ p := fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
  have hpos : ∀ p ∈ Nat.primesBelow (n + 1), (0:ℝ) < 1 - (p:ℝ)⁻¹ := fun p hp => by
    have := inv_lt_one_of_one_lt₀ (by linarith [hp2 p hp] : (1:ℝ) < p)
    linarith
  calc Real.log (Real.log (n + 1))
      ≤ Real.log (∏ p ∈ Nat.primesBelow (n + 1), (1 - (p:ℝ)⁻¹)⁻¹) :=
        Real.log_le_log h0 (h1.trans (harmonic_le n))
    _ = ∑ p ∈ Nat.primesBelow (n + 1), Real.log ((1 - (p:ℝ)⁻¹)⁻¹) :=
        Real.log_prod (fun p hp => (inv_pos.2 (hpos p hp)).ne')
    _ ≤ ∑ p ∈ Nat.primesBelow (n + 1), (1 / (p:ℝ) + 2 * (1 / (p:ℝ) ^ 2)) := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        have h2 := hp2 p hp
        refine (Real.log_le_sub_one_of_pos (inv_pos.2 (hpos p hp))).trans ?_
        have e : (1 - (p:ℝ)⁻¹)⁻¹ - 1 = 1 / ((p:ℝ) - 1) := by
          have : (p:ℝ) - 1 ≠ 0 := by linarith
          have : (p:ℝ) ≠ 0 := by linarith
          field_simp
          ring
        have e2 : 1 / (p:ℝ) + 2 * (1 / (p:ℝ) ^ 2) = (p + 2) / (p:ℝ) ^ 2 := by
          have : (p:ℝ) ≠ 0 := by linarith
          field_simp
        rw [e, e2, div_le_div_iff₀ (by linarith) (by positivity)]
        nlinarith
    _ = primeSum n + ∑ p ∈ Nat.primesBelow (n + 1), 2 * (1 / (p:ℝ) ^ 2) := by
        rw [Finset.sum_add_distrib, hset]; rfl
    _ ≤ _ := by
        gcongr
        exact hs.sum_le_tsum _ (fun i _ => by positivity)

lemma part2 : Tendsto (fun n : ℕ => partialSum n / primeSum n) atTop (𝓝 0) := by
  obtain ⟨γ, h⟩ := part1
  obtain ⟨C, hC⟩ := prime_bound
  have hLL : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have o1 : (fun n : ℕ => partialSum n - g n) =o[atTop] (fun n : ℕ => Real.log (Real.log n)) :=
    (h.isBigO_one ℝ).trans_isLittleO
      ((Asymptotics.isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp hLL))))
  have o2 : (fun n : ℕ => g n) =o[atTop] (fun n : ℕ => Real.log (Real.log n)) :=
    Real.isLittleO_log_id_atTop.comp_tendsto hLL
  have o3 : (fun n : ℕ => partialSum n) =o[atTop] (fun n : ℕ => Real.log (Real.log n)) := by
    simpa using o1.add o2
  have o4 : (fun n : ℕ => Real.log (Real.log n)) =O[atTop] primeSum := by
    refine Asymptotics.IsBigO.of_bound 2 ?_
    filter_upwards [hLL.eventually_ge_atTop (2 * |C|), eventually_ge_atTop 16] with n hn h16
    have h16' : (16:ℝ) ≤ n := by exact_mod_cast h16
    obtain ⟨l1, l2⟩ := log16 h16'
    have b := hC n (by omega)
    have c : Real.log (Real.log n) ≤ Real.log (Real.log (n + 1)) :=
      Real.log_le_log (by linarith) (Real.log_le_log (by linarith) (by linarith))
    have d := le_abs_self C
    rw [Real.norm_of_nonneg (by linarith)]
    have := Real.le_norm_self (primeSum n)
    linarith
  exact (o3.trans_isBigO o4).tendsto_div_nhds_zero

end OMA.P_mo_198419_c2

theorem OMA.solution : type_of% @OMA.S_mo_198419_c2.main :=
  ⟨OMA.P_mo_198419_c2.part1, OMA.P_mo_198419_c2.part2⟩
