import OMAStatements.S_wp_sarnak_conjecture

-- Reduction wp-sarnak-conjecture.R2: Unconditional Lean 4 formalization of Sarnak's theorem
-- (2010) reducing Sarnak's Mobius disjointness conjecture for ALL compact metric zero-entropy
-- dynamical systems (X, T) to pure arithmetic even-order Mobius Chowla correlations — completely
-- eliminating all topology, metric spaces, compactness, continuous maps, observables, and
-- Dynamics.coverEntropy from both H1 (2-point Mobius Chowla) and H2 (higher even-order Mobius
-- Chowla, |A| >= 4).
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- WHY THIS COMPLETELY ELIMINATES TOPOLOGICAL DYNAMICS FROM THE OPEN CORE.
-- 1. Unconditional glue (proved below with zero sorry):
--    * Complex-to-real & unit-bounded normalization on compact metric X, plus range(N+1) -> range N.
--    * Subexponential dynamical covering extraction from Dynamics.coverEntropy T Set.univ = 0 via
--      ExpGrowth.expGrowthSup_le_iff and Dynamics.coverMincard_finite_iff: for every delta, eta > 0,
--      eventually there is a finite (U_delta, H)-dynamical cover F with |F| <= exp(eta * H).
--    * Uniform block shift-averaging identity with explicit O(H/N) boundary error.
--    * 2r-th moment Jensen inequality (ConvexOn.map_sum_le) + union bound over the cover F.
--    * Inductive combinatorial bound on even-multiplicity ("paired") tuples h : Fin (2*r) -> Fin H:
--      card <= (2*r)^r * H^r (via Fin.succ o Fin.succAbove index-pair elimination).
--    * Fiberwise parity reduction of prod_{j : Fin (2*r)} mu(n + h j) into odd-multiplicity shifts
--      A(h) and positive-even-multiplicity shifts B(h): since sum of multiplicities is 2*r (even),
--      |A(h)| is always even, so every unpaired tuple has either |A(h)| = 2 (dispatched by H1) or
--      |A(h)| >= 4 even (dispatched by H2).
--    * Choosing r = floor((e^2 / 16) * H) and eta = (e^2 / 32) * log 2 yields
--      |F| * (2*r / H)^r <= 2^r * (e^2 / 8)^r = (e / 2)^(2*r), closing the 2r-th moment bound.
-- 2. H1 (OPEN — 2-point Mobius Chowla conjecture, |A| = 2; logarithmic version proved by Tao 2016,
--    averaged version by Matomaki-Radziwill-Tao 2015): pure arithmetic, zero dynamics.
-- 3. H2 (OPEN — higher even-order Mobius Chowla conjecture, |A| >= 4 even): pure arithmetic,
--    zero dynamics.

namespace OMA.R_wp_sarnak_conjecture_R2

open Filter Topology ArithmeticFunction Finset
open scoped Uniformity

/- ### Part 1: Basic Mobius parity and power-mean / shift-averaging estimates -/

private lemma abs_moebius_real_le_one (n : ℕ) : |(moebius n : ℝ)| ≤ 1 := by
  have h : |moebius n| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
  exact_mod_cast h

private lemma moebius_real_pow_odd {n k : ℕ} (hk : Odd k) :
    (moebius n : ℝ) ^ k = (moebius n : ℝ) := by
  rcases hk with ⟨m, rfl⟩
  have hsq : (moebius n : ℝ) ^ 2 = 0 ∨ (moebius n : ℝ) ^ 2 = 1 := by
    have h := @ArithmeticFunction.moebius_sq n
    by_cases hsf : Squarefree n
    · right; rw [if_pos hsf] at h; exact_mod_cast h
    · left; rw [if_neg hsf] at h; exact_mod_cast h
  have hcube : (moebius n : ℝ) ^ 3 = (moebius n : ℝ) := by
    have h0 : (moebius n : ℝ) = 0 ∨ (moebius n : ℝ) ^ 2 = 1 := by
      rcases hsq with h0 | h1
      · left; exact sq_eq_zero_iff.mp h0
      · right; exact h1
    rcases h0 with h0 | h1
    · rw [h0]; ring
    · calc (moebius n : ℝ) ^ 3 = (moebius n : ℝ) ^ 2 * (moebius n : ℝ) := by ring
        _ = 1 * (moebius n : ℝ) := by rw [h1]
        _ = (moebius n : ℝ) := one_mul _
  induction m with
  | zero => simp
  | succ m ih =>
    calc (moebius n : ℝ) ^ (2 * (m + 1) + 1)
        = (moebius n : ℝ) ^ (2 * m + 1) * (moebius n : ℝ) ^ 2 := by ring
      _ = (moebius n : ℝ) * (moebius n : ℝ) ^ 2 := by rw [ih]
      _ = (moebius n : ℝ) ^ 3 := by ring
      _ = (moebius n : ℝ) := hcube

private lemma moebius_real_pow_even_pos {n k : ℕ} (hk0 : 0 < k) (hk : Even k) :
    (moebius n : ℝ) ^ k = (moebius n : ℝ) ^ 2 := by
  rcases hk with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
  have hsq : (moebius n : ℝ) ^ 2 = 0 ∨ (moebius n : ℝ) ^ 2 = 1 := by
    have h := @ArithmeticFunction.moebius_sq n
    by_cases hsf : Squarefree n
    · right; rw [if_pos hsf] at h; exact_mod_cast h
    · left; rw [if_neg hsf] at h; exact_mod_cast h
  rw [show t + 1 + (t + 1) = 2 * (t + 1) by omega, pow_mul]
  rcases hsq with h0 | h1
  · rw [h0, zero_pow (by omega : t + 1 ≠ 0)]
  · rw [h1, one_pow]

private lemma sum_shift_diff_bound (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1) (N h : ℕ) :
    |∑ n ∈ Finset.range N, a (n + h) - ∑ n ∈ Finset.range N, a n| ≤ 2 * (h : ℝ) := by
  have hshift : ∑ n ∈ Finset.range N, a (n + h) = ∑ m ∈ Finset.Ico h (N + h), a m := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hsub : N + h - h = N := Nat.add_sub_cancel N h
    rw [hsub]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [add_comm]
  have hsplit1 : ∑ m ∈ Finset.Ico 0 (N + h), a m =
      ∑ m ∈ Finset.Ico 0 N, a m + ∑ m ∈ Finset.Ico N (N + h), a m :=
    (Finset.sum_Ico_consecutive a (Nat.zero_le N) (Nat.le_add_right N h)).symm
  have hsplit2 : ∑ m ∈ Finset.Ico 0 (N + h), a m =
      ∑ m ∈ Finset.Ico 0 h, a m + ∑ m ∈ Finset.Ico h (N + h), a m :=
    (Finset.sum_Ico_consecutive a (Nat.zero_le h) (Nat.le_add_left h N)).symm
  have hrange : ∑ n ∈ Finset.range N, a n = ∑ m ∈ Finset.Ico 0 N, a m := by
    rw [Nat.Ico_zero_eq_range]
  have hdiff : ∑ n ∈ Finset.range N, a (n + h) - ∑ n ∈ Finset.range N, a n =
      ∑ m ∈ Finset.Ico N (N + h), a m - ∑ m ∈ Finset.Ico 0 h, a m := by
    rw [hshift, hrange]; linarith
  rw [hdiff]
  have hb1 : |∑ m ∈ Finset.Ico N (N + h), a m| ≤ (h : ℝ) := by
    calc |∑ m ∈ Finset.Ico N (N + h), a m|
        ≤ ∑ m ∈ Finset.Ico N (N + h), |a m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ Finset.Ico N (N + h), (1 : ℝ) := Finset.sum_le_sum fun m _ => ha m
      _ = (h : ℝ) := by simp
  have hb2 : |∑ m ∈ Finset.Ico 0 h, a m| ≤ (h : ℝ) := by
    calc |∑ m ∈ Finset.Ico 0 h, a m|
        ≤ ∑ m ∈ Finset.Ico 0 h, |a m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ Finset.Ico 0 h, (1 : ℝ) := Finset.sum_le_sum fun m _ => ha m
      _ = (h : ℝ) := by simp
  calc |∑ m ∈ Finset.Ico N (N + h), a m - ∑ m ∈ Finset.Ico 0 h, a m|
      ≤ |∑ m ∈ Finset.Ico N (N + h), a m| + |∑ m ∈ Finset.Ico 0 h, a m| := abs_sub _ _
    _ ≤ (h : ℝ) + (h : ℝ) := add_le_add hb1 hb2
    _ = 2 * (h : ℝ) := by ring

private lemma block_avg_diff_bound (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1)
    {N H : ℕ} (hN : 1 ≤ N) (hH : 1 ≤ H) :
    |(1 / (N : ℝ)) * ∑ n ∈ Finset.range N, a n -
      (1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
        ((1 / (H : ℝ)) * ∑ h : Fin H, a (n + h.val))| ≤ 2 * (H : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hswap :
      ∑ n ∈ Finset.range N, ((1 / (H : ℝ)) * ∑ h : Fin H, a (n + h.val)) =
      (1 / (H : ℝ)) * ∑ h : Fin H, ∑ n ∈ Finset.range N, a (n + h.val) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
  have hrew :
      ∑ n ∈ Finset.range N, a n -
        ∑ n ∈ Finset.range N, ((1 / (H : ℝ)) * ∑ h : Fin H, a (n + h.val)) =
      (1 / (H : ℝ)) * ∑ h : Fin H,
        (∑ n ∈ Finset.range N, a n - ∑ n ∈ Finset.range N, a (n + h.val)) := by
    rw [hswap, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, ← mul_assoc, one_div_mul_cancel hHpos.ne', one_mul]
  have hfac :
      (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, a n -
        (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, ((1 / (H : ℝ)) * ∑ h : Fin H, a (n + h.val)) =
      (1 / (N : ℝ)) * ((1 / (H : ℝ)) * ∑ h : Fin H,
        (∑ n ∈ Finset.range N, a n - ∑ n ∈ Finset.range N, a (n + h.val))) := by
    rw [← mul_sub, hrew]
  rw [hfac, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hNpos),
    abs_of_pos (one_div_pos.mpr hHpos)]
  have hsum_bd :
      |∑ h : Fin H, (∑ n ∈ Finset.range N, a n - ∑ n ∈ Finset.range N, a (n + h.val))| ≤
        (H : ℝ) * (2 * (H : ℝ)) := by
    calc |∑ h : Fin H, (∑ n ∈ Finset.range N, a n - ∑ n ∈ Finset.range N, a (n + h.val))|
        ≤ ∑ h : Fin H, |∑ n ∈ Finset.range N, a n - ∑ n ∈ Finset.range N, a (n + h.val)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _h : Fin H, (2 * (H : ℝ)) := by
          refine Finset.sum_le_sum fun h _ => ?_
          rw [abs_sub_comm]
          have h1 := sum_shift_diff_bound a ha N h.val
          have h2 : (h.val : ℝ) ≤ (H : ℝ) := by exact_mod_cast h.isLt.le
          linarith
      _ = (H : ℝ) * (2 * (H : ℝ)) := by simp
  calc (1 / (N : ℝ)) * ((1 / (H : ℝ)) *
          |∑ h : Fin H, (∑ n ∈ Finset.range N, a n - ∑ n ∈ Finset.range N, a (n + h.val))|)
      ≤ (1 / (N : ℝ)) * ((1 / (H : ℝ)) * ((H : ℝ) * (2 * (H : ℝ)))) := by gcongr
    _ = 2 * (H : ℝ) / (N : ℝ) := by field_simp [hNpos.ne', hHpos.ne']

private lemma pow_avg_le_avg_pow (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) {N m : ℕ} (hN : 1 ≤ N) :
    ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N, a n) ^ m ≤
      (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, (a n) ^ m := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ m) := convexOn_pow m
  have hw0 : ∀ n ∈ Finset.range N, (0 : ℝ) ≤ 1 / (N : ℝ) := fun _ _ => by positivity
  have hw1 : ∑ _n ∈ Finset.range N, (1 / (N : ℝ)) = 1 := by
    simp [hNpos.ne']
  have hmem : ∀ n ∈ Finset.range N, a n ∈ Set.Ici (0 : ℝ) := fun n _ => ha n
  have hj := hconv.map_sum_le hw0 hw1 hmem
  simpa only [smul_eq_mul, ← Finset.mul_sum] using hj

/- ### Part 2: Combinatorial upper bound on even-multiplicity ("paired") tuples -/

private def mult {H m : ℕ} (tup : Fin m → Fin H) (u : Fin H) : ℕ :=
  (Finset.univ.filter (fun j : Fin m => tup j = u)).card

private def IsPaired {H m : ℕ} (tup : Fin m → Fin H) : Prop :=
  ∀ u : Fin H, Even (mult tup u)

private lemma card_paired_le (H r : ℕ) :
    (Finset.univ.filter (fun tup : Fin (2 * r) → Fin H =>
      ∀ u : Fin H, Even (mult tup u))).card ≤ (2 * r) ^ r * H ^ r := by
  induction r with
  | zero =>
    simp only [Nat.mul_zero, pow_zero, mul_one]
    calc (Finset.univ.filter (fun tup : Fin 0 → Fin H => ∀ u : Fin H, Even (mult tup u))).card
        ≤ (Finset.univ : Finset (Fin 0 → Fin H)).card := Finset.card_filter_le _ _
      _ = 1 := by simp
  | succ r ih =>
    classical
    let P_prev : Finset (Fin (2 * r) → Fin H) :=
      Finset.univ.filter (fun tup => ∀ u : Fin H, Even (mult tup u))
    let P_cur : Finset (Fin (2 * (r + 1)) → Fin H) :=
      Finset.univ.filter (fun tup => ∀ u : Fin H, Even (mult tup u))
    let castFin : Fin (2 * (r + 1)) ≃ Fin (2 * r + 1 + 1) :=
      finCongr (by omega)
    let emb : Fin (2 * r + 1) → Fin (2 * r) → Fin (2 * (r + 1)) :=
      fun p j => castFin.symm (Fin.succ (Fin.succAbove p j))
    have hemb_inj : ∀ p, Function.Injective (emb p) := fun p j₁ j₂ h =>
      Fin.succAbove_right_injective (Fin.succ_injective _ (castFin.symm.injective h))
    let recon : (Fin (2 * r + 1) × Fin H × (Fin (2 * r) → Fin H)) → (Fin (2 * (r + 1)) → Fin H) :=
      fun ⟨p, u₀, h'⟩ k =>
        if hk0 : castFin k = 0 then u₀
        else
          let k1 : Fin (2 * r + 1) := Fin.pred (castFin k) hk0
          if hkp : k1 = p then u₀
          else h' (Classical.choose (Fin.exists_succAbove_eq hkp))
    have hsub : P_cur ⊆
        (Finset.univ ×ˢ (Finset.univ ×ˢ P_prev)).image recon := by
      intro tup htup
      have hpaired : ∀ u : Fin H, Even (mult tup u) := (Finset.mem_filter.mp htup).2
      let idx0 : Fin (2 * (r + 1)) := castFin.symm 0
      let u₀ : Fin H := tup idx0
      have h0_mem : idx0 ∈ Finset.univ.filter (fun j => tup j = u₀) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hcard_ge2 : 2 ≤ mult tup u₀ := by
        have hpos : 0 < mult tup u₀ := Finset.card_pos.mpr ⟨idx0, h0_mem⟩
        rcases hpaired u₀ with ⟨t, ht⟩
        omega
      have hex_other : ∃ k : Fin (2 * (r + 1)), k ≠ idx0 ∧ tup k = u₀ := by
        have hcard_erase : 1 ≤ ((Finset.univ.filter (fun j => tup j = u₀)).erase idx0).card := by
          rw [Finset.card_erase_of_mem h0_mem]
          change 1 ≤ mult tup u₀ - 1
          omega
        obtain ⟨k, hk⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hcard_erase)
        rw [Finset.mem_erase, Finset.mem_filter] at hk
        exact ⟨k, hk.1, hk.2.2⟩
      obtain ⟨k₀, hk₀_ne, hk₀_eq⟩ := hex_other
      have hck₀_ne : castFin k₀ ≠ 0 := by
        intro h0
        apply hk₀_ne
        exact castFin.injective (by simpa [idx0] using h0)
      let p : Fin (2 * r + 1) := Fin.pred (castFin k₀) hck₀_ne
      have hp_eq : castFin.symm (Fin.succ p) = k₀ := by
        simp [p]
      let h' : Fin (2 * r) → Fin H := fun j => tup (emb p j)
      have hh'_paired : h' ∈ P_prev := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun u => ?_⟩
        let S_big : Finset (Fin (2 * (r + 1))) := Finset.univ.filter (fun j => tup j = u)
        let S_sm : Finset (Fin (2 * r)) := Finset.univ.filter (fun j => h' j = u)
        have himg_eq : S_sm.image (emb p) = (S_big.erase idx0).erase k₀ := by
          ext k
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase, S_sm, S_big]
          constructor
          · rintro ⟨j, hj, rfl⟩
            refine ⟨?_, ?_, hj⟩
            · intro hk0
              have h1 : Fin.succ (Fin.succAbove p j) = Fin.succ p := by
                have h := congrArg castFin hk0
                rw [← hp_eq] at h
                simpa [emb] using h
              have h2 : Fin.succAbove p j = p := Fin.succ_injective _ h1
              exact Fin.succAbove_ne p j h2
            · intro hk0
              have := congrArg castFin hk0
              simp [emb, idx0] at this
          · rintro ⟨hk_ne_k₀, hk_ne_0, htup_k⟩
            have hck_ne0 : castFin k ≠ 0 := fun h0 =>
              hk_ne_0 (castFin.injective (by simpa [idx0] using h0))
            let k1 : Fin (2 * r + 1) := Fin.pred (castFin k) hck_ne0
            have hk1_ne_p : k1 ≠ p := by
              intro hEq
              apply hk_ne_k₀
              apply castFin.injective
              have : Fin.succ k1 = Fin.succ p := congrArg Fin.succ hEq
              simpa [k1, p] using this
            obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hk1_ne_p
            refine ⟨j, ?_, ?_⟩
            · dsimp only [h', emb]
              have hk_eq : castFin.symm (Fin.succ (Fin.succAbove p j)) = k := by
                rw [hj]
                apply castFin.injective
                simp [k1]
              rwa [hk_eq]
            · dsimp only [emb]
              rw [hj]
              apply castFin.injective
              simp [k1]
        have hcard_sm : mult h' u = ((S_big.erase idx0).erase k₀).card := by
          change S_sm.card = _
          rw [← himg_eq, Finset.card_image_of_injective _ (hemb_inj p)]
        rw [hcard_sm]
        by_cases hu : u = u₀
        · subst hu
          have h1 : idx0 ∈ S_big := h0_mem
          have h2 : k₀ ∈ S_big.erase idx0 :=
            Finset.mem_erase.mpr ⟨hk₀_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀_eq⟩⟩
          rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1]
          rcases hpaired u₀ with ⟨t, ht⟩
          change S_big.card = t + t at ht
          have hge2 : 2 ≤ S_big.card := hcard_ge2
          exact ⟨t - 1, by omega⟩
        · have h1 : idx0 ∉ S_big := by
            simp only [S_big, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Ne.symm hu
          have h2 : k₀ ∉ S_big.erase idx0 := by
            simp only [S_big, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
              hk₀_eq]
            intro h; exact hu h.2.symm
          rw [Finset.erase_eq_of_notMem h2, Finset.erase_eq_of_notMem h1]
          exact hpaired u
      rw [Finset.mem_image]
      refine ⟨(p, u₀, h'), Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, hh'_paired⟩⟩, ?_⟩
      funext k
      dsimp only [recon]
      split_ifs with hk0 hkp
      · have hk_eq : k = idx0 := castFin.injective (by simpa [idx0] using hk0)
        rw [hk_eq]
      · have hk_eq : k = k₀ := by
          apply castFin.injective
          have h1 : Fin.succ (Fin.pred (castFin k) hk0) = Fin.succ p := congrArg Fin.succ hkp
          simpa [p] using h1
        rw [hk_eq, hk₀_eq]
      · dsimp only [h', emb]
        have hsucc : Fin.succAbove p (Classical.choose (Fin.exists_succAbove_eq hkp)) =
            Fin.pred (castFin k) hk0 :=
          Classical.choose_spec (Fin.exists_succAbove_eq hkp)
        rw [hsucc, Fin.succ_pred, Equiv.symm_apply_apply]
    calc P_cur.card
        ≤ ((Finset.univ ×ˢ (Finset.univ ×ˢ P_prev)).image recon).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ ×ˢ (Finset.univ ×ˢ P_prev)).card := Finset.card_image_le
      _ = (2 * r + 1) * (H * P_prev.card) := by
          simp [Finset.card_product]
      _ ≤ (2 * (r + 1)) * (H * ((2 * r) ^ r * H ^ r)) := by
          have h1 : 2 * r + 1 ≤ 2 * (r + 1) := by omega
          exact Nat.mul_le_mul h1 (Nat.mul_le_mul_left H ih)
      _ ≤ (2 * (r + 1)) * (H * ((2 * (r + 1)) ^ r * H ^ r)) := by
          have hpow : (2 * r) ^ r ≤ (2 * (r + 1)) ^ r :=
            Nat.pow_le_pow_left (by omega) r
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow))
      _ = (2 * (r + 1)) ^ (r + 1) * H ^ (r + 1) := by ring

/- ### Part 3: Fiberwise Mobius parity decomposition and Chowla cancellation for unpaired tuples -/

private lemma prod_moebius_tuple_decomp {H r : ℕ} (tup : Fin (2 * r) → Fin H) (n : ℕ) :
    let A : Finset ℕ := (Finset.univ.filter (fun u : Fin H => Odd (mult tup u))).image Fin.val
    let B : Finset ℕ := (Finset.univ.filter (fun u : Fin H =>
      0 < mult tup u ∧ Even (mult tup u))).image Fin.val
    ∏ j : Fin (2 * r), (moebius (n + (tup j).val) : ℝ) =
      (∏ a ∈ A, (moebius (n + a) : ℝ)) * (∏ b ∈ B, (moebius (n + b) : ℝ) ^ 2) := by
  intro A B
  have hfib :
      ∏ j : Fin (2 * r), (moebius (n + (tup j).val) : ℝ) =
      ∏ u : Fin H, (moebius (n + u.val) : ℝ) ^ (mult tup u) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := tup) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun u _ => ?_
    have hcongr :
        ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * r) => tup j = u), (moebius (n + (tup j).val) : ℝ) =
        ∏ _j ∈ Finset.univ.filter (fun j : Fin (2 * r) => tup j = u), (moebius (n + u.val) : ℝ) :=
      Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
    rw [hcongr, Finset.prod_const]
    rfl
  rw [hfib]
  let S_odd : Finset (Fin H) := Finset.univ.filter (fun u : Fin H => Odd (mult tup u))
  let S_ev : Finset (Fin H) := Finset.univ.filter (fun u : Fin H =>
    0 < mult tup u ∧ Even (mult tup u))
  have hdisjS : Disjoint S_odd S_ev := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have ho : Odd (mult tup u) := (Finset.mem_filter.mp hu1).2
    have he : Even (mult tup u) := (Finset.mem_filter.mp hu2).2.2
    exact (Nat.not_odd_iff_even.mpr he) ho
  have hzero : ∀ u : Fin H, u ∉ S_odd ∪ S_ev →
      (moebius (n + u.val) : ℝ) ^ (mult tup u) = 1 := by
    intro u hu
    have hnot1 : ¬ Odd (mult tup u) := fun ho =>
      hu (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩))
    have hnot2 : ¬ (0 < mult tup u ∧ Even (mult tup u)) := fun he =>
      hu (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))
    have hev : Even (mult tup u) := Nat.not_odd_iff_even.mp hnot1
    have h0 : mult tup u = 0 := by
      by_contra hne
      exact hnot2 ⟨Nat.pos_of_ne_zero hne, hev⟩
    rw [h0, pow_zero]
  have hsubset :
      ∏ u : Fin H, (moebius (n + u.val) : ℝ) ^ (mult tup u) =
      ∏ u ∈ S_odd ∪ S_ev, (moebius (n + u.val) : ℝ) ^ (mult tup u) :=
    (Finset.prod_subset (Finset.subset_univ _) fun u _ hu => hzero u hu).symm
  rw [hsubset, Finset.prod_union hdisjS]
  have hodd_prod :
      ∏ u ∈ S_odd, (moebius (n + u.val) : ℝ) ^ (mult tup u) =
      ∏ a ∈ A, (moebius (n + a) : ℝ) := by
    rw [Finset.prod_image (fun x _ y _ h => Fin.ext h)]
    refine Finset.prod_congr rfl fun u hu =>
      moebius_real_pow_odd (Finset.mem_filter.mp hu).2
  have hev_prod :
      ∏ u ∈ S_ev, (moebius (n + u.val) : ℝ) ^ (mult tup u) =
      ∏ b ∈ B, (moebius (n + b) : ℝ) ^ 2 := by
    rw [Finset.prod_image (fun x _ y _ h => Fin.ext h)]
    refine Finset.prod_congr rfl fun u hu => by
      have h := (Finset.mem_filter.mp hu).2
      exact moebius_real_pow_even_pos h.1 h.2
  rw [hodd_prod, hev_prod]

private lemma card_odd_mult_even {H r : ℕ} (tup : Fin (2 * r) → Fin H) :
    Even ((Finset.univ.filter (fun u : Fin H => Odd (mult tup u))).card) := by
  have hsum : ∑ u : Fin H, mult tup u = 2 * r := by
    have h := Finset.card_eq_sum_card_fiberwise (f := tup) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    simpa [mult] using h.symm
  have hmod : (∑ u : Fin H, mult tup u) % 2 =
      (Finset.univ.filter (fun u : Fin H => Odd (mult tup u))).card % 2 := by
    rw [Finset.sum_nat_mod]
    have hcongr : ∑ u : Fin H, mult tup u % 2 =
        ∑ u : Fin H, if Odd (mult tup u) then 1 else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases ho : Odd (mult tup u)
      · rw [if_pos ho]; exact Nat.odd_iff.mp ho
      · rw [if_neg ho]; exact Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)
    rw [hcongr, Finset.sum_boole, Nat.cast_id]
  rw [hsum, Nat.mul_mod_right] at hmod
  exact Nat.even_iff.mpr hmod.symm

/- ### Part 4: Dynamical cover extraction from `Dynamics.coverEntropy T Set.univ = 0` -/

private lemma exists_small_dyn_cover {X : Type} [MetricSpace X] [CompactSpace X]
    (T : X → X) (hEnt : Dynamics.coverEntropy T Set.univ = 0)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (Hmin : ℕ) :
    ∃ (H : ℕ) (F : Finset X), Hmin ≤ H ∧ 1 ≤ H ∧
      (F.card : ℝ) ≤ Real.exp (η * (H : ℝ)) ∧
      ∀ y : X, ∃ z ∈ F, ∀ h < H, dist (T^[h] y) (T^[h] z) < δ := by
  let U : SetRel X X := {p : X × X | dist p.1 p.2 < δ}
  have hU_uni : U ∈ 𝓤 X := Metric.dist_mem_uniformity hδ
  have hU_ent : Dynamics.coverEntropyEntourage T Set.univ U ≤ 0 :=
    (Dynamics.coverEntropyEntourage_le_coverEntropy T Set.univ hU_uni).trans hEnt.le
  have hgrowth : ExpGrowth.expGrowthSup
      (fun H : ℕ => (Dynamics.coverMincard T Set.univ U H).toENNReal) ≤ (0 : EReal) := hU_ent
  have hη_gt : (0 : EReal) < (η : EReal) := by exact_mod_cast hη
  have hev := (ExpGrowth.expGrowthSup_le_iff.mp hgrowth) (η : EReal) hη_gt
  rw [Filter.eventually_atTop] at hev
  obtain ⟨H₀, hH₀⟩ := hev
  let H : ℕ := max (max Hmin H₀) 1
  have hH_ge_min : Hmin ≤ H := le_trans (le_max_left _ _) (le_max_left _ _)
  have hH_ge_0 : H₀ ≤ H := le_trans (le_max_right _ _) (le_max_left _ _)
  have hH_ge_1 : 1 ≤ H := le_max_right _ _
  have hbd_enn : (Dynamics.coverMincard T Set.univ U H).toENNReal ≤
      EReal.exp ((η : EReal) * (H : ℕ)) := hH₀ H hH_ge_0
  have hexp_eq : EReal.exp ((η : EReal) * (H : ℕ)) = ENNReal.ofReal (Real.exp (η * (H : ℝ))) := by
    have hmul : (η : EReal) * (H : ℕ) = ((η * (H : ℝ) : ℝ) : EReal) := by
      simp [EReal.coe_mul]
    rw [hmul, EReal.exp_coe]
  rw [hexp_eq] at hbd_enn
  have hfin : Dynamics.coverMincard T Set.univ U H < ⊤ := by
    by_contra htop
    have heq : Dynamics.coverMincard T Set.univ U H = ⊤ := top_le_iff.mp (not_lt.mp htop)
    rw [heq, ENat.toENNReal_top] at hbd_enn
    exact (ENNReal.ofReal_lt_top).ne (top_le_iff.mp hbd_enn)
  obtain ⟨F, hF_cov, hF_card⟩ := (Dynamics.coverMincard_finite_iff T Set.univ U H).mp hfin
  refine ⟨H, F, hH_ge_min, hH_ge_1, ?_, ?_⟩
  · have hF_enn : (F.card : ENNReal) ≤ ENNReal.ofReal (Real.exp (η * (H : ℝ))) := by
      simpa [← hF_card] using hbd_enn
    have hF_ofReal : ENNReal.ofReal (F.card : ℝ) ≤ ENNReal.ofReal (Real.exp (η * (H : ℝ))) := by
      simpa [ENNReal.ofReal_natCast] using hF_enn
    exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hF_ofReal
  · intro y
    obtain ⟨z, hzF, hyz⟩ := hF_cov (Set.mem_univ y)
    refine ⟨z, hzF, fun h hh => ?_⟩
    exact (Dynamics.mem_dynEntourage.mp hyz) h hh

/- ### Hypotheses H1 and H2 (Pure arithmetic Mobius Chowla — ZERO topology or dynamics!) -/

/-- **2-point Mobius Chowla conjecture (OPEN; logarithmic version proved by Tao 2016, averaged
version proved by Matomaki–Radziwill–Tao 2015).** For every pair of distinct shifts `a₁ ≠ a₂` and
every finite set `B` of additional squarefree shifts disjoint from `{a₁, a₂}`,
`(1/N) ∑_{n < N} μ(n + a₁) μ(n + a₂) ∏_{b ∈ B} μ(n + b)² → 0` as `N → ∞`. -/
def H1 : Prop :=
  ∀ (a₁ a₂ : ℕ) (B : Finset ℕ), a₁ ≠ a₂ → a₁ ∉ B → a₂ ∉ B →
    Tendsto (fun N : ℕ =>
        (1 / (N : ℝ)) *
          ∑ n ∈ Finset.range N,
            (moebius (n + a₁) : ℝ) * (moebius (n + a₂) : ℝ) *
              (∏ b ∈ B, (moebius (n + b) : ℝ) ^ 2))
      atTop (𝓝 0)

/-- **Higher even-order Mobius Chowla conjecture (OPEN, Chowla 1965 / Sarnak 2010).** For every
finite set `A` of at least 4 shifts with `|A|` even and every finite set `B` disjoint from `A`,
`(1/N) ∑_{n < N} (∏_{a ∈ A} μ(n + a)) (∏_{b ∈ B} μ(n + b)²) → 0` as `N → ∞`. -/
def H2 : Prop :=
  ∀ (A B : Finset ℕ), 4 ≤ A.card → Even A.card → Disjoint A B →
    Tendsto (fun N : ℕ =>
        (1 / (N : ℝ)) *
          ∑ n ∈ Finset.range N,
            (∏ a ∈ A, (moebius (n + a) : ℝ)) * (∏ b ∈ B, (moebius (n + b) : ℝ) ^ 2))
      atTop (𝓝 0)

/- ### Part 5: Unconditional proof of Sarnak's Theorem (2010): (H1 ∧ H2) → Sarnak's Conjecture -/

section Helpers

private lemma unpaired_tuple_tendsto_zero (h1 : H1) (h2 : H2) {H r : ℕ}
    (tup : Fin (2 * r) → Fin H) (hunp : ¬ IsPaired tup) :
    Tendsto (fun N : ℕ =>
        (1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
          ∏ j : Fin (2 * r), (moebius (n + (tup j).val) : ℝ))
      atTop (𝓝 0) := by
  let S_odd : Finset (Fin H) := Finset.univ.filter (fun u : Fin H => Odd (mult tup u))
  let S_ev : Finset (Fin H) := Finset.univ.filter (fun u : Fin H =>
    0 < mult tup u ∧ Even (mult tup u))
  let A : Finset ℕ := S_odd.image Fin.val
  let B : Finset ℕ := S_ev.image Fin.val
  have hfun_eq :
      (fun N : ℕ => (1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
          ∏ j : Fin (2 * r), (moebius (n + (tup j).val) : ℝ)) =
      (fun N : ℕ => (1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
          (∏ a ∈ A, (moebius (n + a) : ℝ)) * (∏ b ∈ B, (moebius (n + b) : ℝ) ^ 2)) := by
    funext N
    congr 1
    exact Finset.sum_congr rfl fun n _ => prod_moebius_tuple_decomp tup n
  rw [hfun_eq]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨u1, hu1, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨u2, hu2, hu_eq⟩ := Finset.mem_image.mp hxB
    have : u2 = u1 := Fin.ext hu_eq
    subst this
    have ho : Odd (mult tup u2) := (Finset.mem_filter.mp hu1).2
    have he : Even (mult tup u2) := (Finset.mem_filter.mp hu2).2.2
    exact (Nat.not_odd_iff_even.mpr he) ho
  have hcardA_eq : A.card = S_odd.card := Finset.card_image_of_injective _ Fin.val_injective
  have hevA : Even A.card := hcardA_eq ▸ card_odd_mult_even tup
  have hposA : 1 ≤ A.card := by
    rw [hcardA_eq]
    obtain ⟨u, hu⟩ := Classical.not_forall.mp hunp
    have ho : Odd (mult tup u) := Nat.not_even_iff_odd.mp hu
    exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩⟩
  by_cases hcard2 : A.card = 2
  · obtain ⟨a₁, a₂, hne, hAeq⟩ := Finset.card_eq_two.mp hcard2
    have ha₁_notB : a₁ ∉ B := Finset.disjoint_left.mp hdisj (hAeq ▸ Finset.mem_insert_self a₁ {a₂})
    have ha₂_notB : a₂ ∉ B :=
      Finset.disjoint_left.mp hdisj (hAeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂))
    have hprod2 : ∀ n : ℕ,
        ∏ a ∈ A, (moebius (n + a) : ℝ) = (moebius (n + a₁) : ℝ) * (moebius (n + a₂) : ℝ) := by
      intro n
      rw [hAeq, Finset.prod_pair hne]
    simpa only [hprod2] using h1 a₁ a₂ B hne ha₁_notB ha₂_notB
  · have hge4 : 4 ≤ A.card := by
      rcases hevA with ⟨t, ht⟩
      omega
    exact h2 A B hge4 hevA hdisj

private lemma moment_2r_bound {X : Type} (F : Finset X) (hF_ne : F.Nonempty)
    {H r N : ℕ} (hH : 1 ≤ H) (hN : 1 ≤ N)
    (v : X → Fin H → ℝ) (hv_bd : ∀ z h, |v z h| ≤ 1)
    {e : ℝ} (hF_le : (F.card : ℝ) ≤ (2 : ℝ) ^ r)
    (hratio : 2 * (r : ℝ) / (H : ℝ) ≤ e ^ 2 / 8) :
    let UnpairedFin : Finset (Fin (2 * r) → Fin H) :=
      Finset.univ.filter (fun tup => ¬ (∀ u : Fin H, Even (mult tup u)))
    let M_n : ℕ → ℝ := fun n =>
      F.sup' hF_ne (fun z => |(1 / (H : ℝ)) * ∑ h : Fin H, (moebius (n + h.val) : ℝ) * v z h|)
    ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N, M_n n) ^ (2 * r) ≤
      (e / 2) ^ (2 * r) +
        ∑ z ∈ F, (1 / ((H : ℝ) ^ (2 * r))) *
          ∑ tup ∈ UnpairedFin,
            (∏ j : Fin (2 * r), v z (tup j)) *
              ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
                ∏ j : Fin (2 * r), (moebius (n + (tup j).val) : ℝ)) := by
  classical
  intro UnpairedFin M_n
  let PairedFin : Finset (Fin (2 * r) → Fin H) :=
    Finset.univ.filter (fun tup => ∀ u : Fin H, Even (mult tup u))
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hM_nonneg : ∀ n, 0 ≤ M_n n := fun n => by
    obtain ⟨z₀, hz₀⟩ := hF_ne
    exact le_trans (abs_nonneg _) (Finset.le_sup' (fun z =>
      |(1 / (H : ℝ)) * ∑ h : Fin H, (moebius (n + h.val) : ℝ) * v z h|) hz₀)
  have hM_pow_le : ∀ n : ℕ,
      (M_n n) ^ (2 * r) ≤
        ∑ z ∈ F, ((1 / (H : ℝ)) * ∑ h : Fin H, (moebius (n + h.val) : ℝ) * v z h) ^ (2 * r) := by
    intro n
    obtain ⟨z_max, hz_max_mem, hz_max_eq⟩ := Finset.exists_mem_eq_sup' hF_ne
      (fun z => |(1 / (H : ℝ)) * ∑ h : Fin H, (moebius (n + h.val) : ℝ) * v z h|)
    change (F.sup' hF_ne _) ^ (2 * r) ≤ _
    rw [hz_max_eq, pow_mul, sq_abs, ← pow_mul]
    exact Finset.single_le_sum
      (f := fun z => ((1 / (H : ℝ)) * ∑ h : Fin H, (moebius (n + h.val) : ℝ) * v z h) ^ (2 * r))
      (fun z _ => by rw [pow_mul]; positivity) hz_max_mem
  have hj := pow_avg_le_avg_pow M_n hM_nonneg (m := 2 * r) hN
  have hstep1 :
      (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, (M_n n) ^ (2 * r) ≤
      (1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
        ∑ z ∈ F, ((1 / (H : ℝ)) * ∑ h : Fin H, (moebius (n + h.val) : ℝ) * v z h) ^ (2 * r) := by
    gcongr with n _
    exact hM_pow_le n
  have hexpand :
      (1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
        ∑ z ∈ F, ((1 / (H : ℝ)) * ∑ h : Fin H, (moebius (n + h.val) : ℝ) * v z h) ^ (2 * r) =
      ∑ z ∈ F, (1 / ((H : ℝ) ^ (2 * r))) *
        ∑ tup : Fin (2 * r) → Fin H,
          (∏ j : Fin (2 * r), v z (tup j)) *
            ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
              ∏ j : Fin (2 * r), (moebius (n + (tup j).val) : ℝ)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hpow_inner : ∀ n : ℕ,
        ((1 / (H : ℝ)) * ∑ h : Fin H, (moebius (n + h.val) : ℝ) * v z h) ^ (2 * r) =
        (1 / ((H : ℝ) ^ (2 * r))) *
          ∑ tup : Fin (2 * r) → Fin H,
            (∏ j : Fin (2 * r), v z (tup j)) *
              (∏ j : Fin (2 * r), (moebius (n + (tup j).val) : ℝ)) := by
      intro n
      rw [mul_pow, one_div_pow, Fintype.sum_pow]
      congr 1
      refine Finset.sum_congr rfl fun tup _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => mul_comm _ _
    simp_rw [hpow_inner, ← Finset.mul_sum]
    rw [← mul_assoc, mul_comm (1 / (N : ℝ)) (1 / (H : ℝ) ^ (2 * r)), mul_assoc]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun tup _ => ?_
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (N : ℝ)), mul_assoc]
  have hsplit :
      ∑ z ∈ F, (1 / ((H : ℝ) ^ (2 * r))) *
        ∑ tup : Fin (2 * r) → Fin H,
          (∏ j : Fin (2 * r), v z (tup j)) *
            ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
              ∏ j : Fin (2 * r), (moebius (n + (tup j).val) : ℝ)) =
      (∑ z ∈ F, (1 / ((H : ℝ) ^ (2 * r))) *
        ∑ tup ∈ PairedFin,
          (∏ j : Fin (2 * r), v z (tup j)) *
            ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
              ∏ j : Fin (2 * r), (moebius (n + (tup j).val) : ℝ))) +
      (∑ z ∈ F, (1 / ((H : ℝ) ^ (2 * r))) *
        ∑ tup ∈ UnpairedFin,
          (∏ j : Fin (2 * r), v z (tup j)) *
            ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
              ∏ j : Fin (2 * r), (moebius (n + (tup j).val) : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← mul_add]
    congr 1
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun tup : Fin (2 * r) → Fin H => ∀ u : Fin H, Even (mult tup u)) _).symm
  have hpaired_bd :
      ∑ z ∈ F, (1 / ((H : ℝ) ^ (2 * r))) *
        ∑ tup ∈ PairedFin,
          (∏ j : Fin (2 * r), v z (tup j)) *
            ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
              ∏ j : Fin (2 * r), (moebius (n + (tup j).val) : ℝ)) ≤
        (e / 2) ^ (2 * r) := by
    have hterm_le1 : ∀ z : X, ∀ tup : Fin (2 * r) → Fin H,
        (∏ j : Fin (2 * r), v z (tup j)) *
          ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
            ∏ j : Fin (2 * r), (moebius (n + (tup j).val) : ℝ)) ≤ 1 := by
      intro z tup
      have h1 : |∏ j : Fin (2 * r), v z (tup j)| ≤ 1 := by
        rw [Finset.abs_prod]
        calc ∏ j : Fin (2 * r), |v z (tup j)| ≤ ∏ _j : Fin (2 * r), (1 : ℝ) :=
              Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => hv_bd z (tup j))
          _ = 1 := by simp
      have h2 : |(1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
          ∏ j : Fin (2 * r), (moebius (n + (tup j).val) : ℝ)| ≤ 1 := by
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hN_pos)]
        have hs : |∑ n ∈ Finset.range N, ∏ j : Fin (2 * r), (moebius (n + (tup j).val) : ℝ)| ≤
            (N : ℝ) := by
          calc |∑ n ∈ Finset.range N, ∏ j : Fin (2 * r), (moebius (n + (tup j).val) : ℝ)|
              ≤ ∑ n ∈ Finset.range N, |∏ j : Fin (2 * r), (moebius (n + (tup j).val) : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _n ∈ Finset.range N, (1 : ℝ) := by
                refine Finset.sum_le_sum fun n _ => ?_
                rw [Finset.abs_prod]
                calc ∏ j : Fin (2 * r), |(moebius (n + (tup j).val) : ℝ)|
                    ≤ ∏ _j : Fin (2 * r), (1 : ℝ) :=
                      Finset.prod_le_prod (fun _ _ => abs_nonneg _)
                        (fun j _ => abs_moebius_real_le_one _)
                  _ = 1 := by simp
            _ = (N : ℝ) := by simp
        calc (1 / (N : ℝ)) * |∑ n ∈ Finset.range N,
              ∏ j : Fin (2 * r), (moebius (n + (tup j).val) : ℝ)|
            ≤ (1 / (N : ℝ)) * (N : ℝ) := by gcongr
          _ = 1 := one_div_mul_cancel hN_pos.ne'
      calc (∏ j : Fin (2 * r), v z (tup j)) *
            ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
              ∏ j : Fin (2 * r), (moebius (n + (tup j).val) : ℝ))
          ≤ |(∏ j : Fin (2 * r), v z (tup j)) *
              ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
                ∏ j : Fin (2 * r), (moebius (n + (tup j).val) : ℝ))| := le_abs_self _
        _ = |∏ j : Fin (2 * r), v z (tup j)| *
              |(1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
                ∏ j : Fin (2 * r), (moebius (n + (tup j).val) : ℝ)| := abs_mul _ _
        _ ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hcard_p : (PairedFin.card : ℝ) ≤ (2 * (r : ℝ)) ^ r * (H : ℝ) ^ r := by
      exact_mod_cast card_paired_le H r
    have hpow_alg :
        ((2 * (r : ℝ)) ^ r * (H : ℝ) ^ r) / (H : ℝ) ^ (2 * r) =
        (2 * (r : ℝ) / (H : ℝ)) ^ r := by
      rw [div_pow, show 2 * r = r + r by omega, pow_add]
      field_simp [hH_pos.ne']
    have hstep_sum :
        ∑ z ∈ F, (1 / ((H : ℝ) ^ (2 * r))) *
          ∑ tup ∈ PairedFin,
            (∏ j : Fin (2 * r), v z (tup j)) *
              ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
                ∏ j : Fin (2 * r), (moebius (n + (tup j).val) : ℝ)) ≤
        (F.card : ℝ) * ((PairedFin.card : ℝ) / (H : ℝ) ^ (2 * r)) := by
      calc ∑ z ∈ F, (1 / ((H : ℝ) ^ (2 * r))) *
              ∑ tup ∈ PairedFin,
                (∏ j : Fin (2 * r), v z (tup j)) *
                  ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
                    ∏ j : Fin (2 * r), (moebius (n + (tup j).val) : ℝ))
          ≤ ∑ _z ∈ F, (1 / ((H : ℝ) ^ (2 * r))) * (PairedFin.card : ℝ) := by
            refine Finset.sum_le_sum fun z _ => ?_
            gcongr
            calc ∑ tup ∈ PairedFin,
                  (∏ j : Fin (2 * r), v z (tup j)) *
                    ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
                      ∏ j : Fin (2 * r), (moebius (n + (tup j).val) : ℝ))
                ≤ ∑ _tup ∈ PairedFin, (1 : ℝ) := Finset.sum_le_sum fun tup _ => hterm_le1 z tup
              _ = (PairedFin.card : ℝ) := by simp
        _ = (F.card : ℝ) * ((PairedFin.card : ℝ) / (H : ℝ) ^ (2 * r)) := by
            simp [div_eq_mul_inv, mul_comm]
    calc ∑ z ∈ F, (1 / ((H : ℝ) ^ (2 * r))) *
            ∑ tup ∈ PairedFin,
              (∏ j : Fin (2 * r), v z (tup j)) *
                ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
                  ∏ j : Fin (2 * r), (moebius (n + (tup j).val) : ℝ))
        ≤ (F.card : ℝ) * ((PairedFin.card : ℝ) / (H : ℝ) ^ (2 * r)) := hstep_sum
      _ ≤ (2 : ℝ) ^ r * (((2 * (r : ℝ)) ^ r * (H : ℝ) ^ r) / (H : ℝ) ^ (2 * r)) := by
          gcongr
      _ = (2 : ℝ) ^ r * ((2 * (r : ℝ) / (H : ℝ)) ^ r) := by rw [hpow_alg]
      _ ≤ (2 : ℝ) ^ r * ((e ^ 2 / 8) ^ r) := by gcongr
      _ = (e / 2) ^ (2 * r) := by
          rw [← mul_pow, pow_mul]
          congr 1
          ring
  have hmain := le_trans hj (le_trans hstep1 (by rw [hexpand, hsplit]))
  linarith

private lemma sarnak_real_unit (h1 : H1) (h2 : H2)
    {X : Type} [MetricSpace X] [CompactSpace X] (T : X → X)
    (hEnt : Dynamics.coverEntropy T Set.univ = 0)
    (g : X → ℝ) (hg_cont : Continuous g) (hg_bd : ∀ y : X, |g y| ≤ 1) (x : X) :
    Tendsto (fun N : ℕ =>
        (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, (moebius n : ℝ) * g (T^[n] x))
      atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  let e : ℝ := min (ε / 4) 1
  have he_pos : 0 < e := lt_min (by linarith) one_pos
  have he_le_eps : e ≤ ε / 4 := min_le_left _ _
  have hg_uc : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous hg_cont
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.uniformContinuous_iff.mp hg_uc e he_pos
  let c : ℝ := e ^ 2 / 16
  have hc_pos : 0 < c := by positivity
  let η : ℝ := (c / 2) * Real.log 2
  have hη_pos : 0 < η := mul_pos (by linarith) (Real.log_pos (by norm_num))
  let Hmin : ℕ := Nat.ceil (2 / c) + 1
  obtain ⟨H, F, hH_ge_min, hH_ge_1, hF_card_bd, hF_cov⟩ :=
    exists_small_dyn_cover T hEnt hδ_pos hη_pos Hmin
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH_ge_1
  have hF_nonempty : F.Nonempty := by
    obtain ⟨z, hz, _⟩ := hF_cov x
    exact ⟨z, hz⟩
  have hcH_ge2 : (2 : ℝ) ≤ c * (H : ℝ) := by
    have h1 : (2 / c : ℝ) ≤ (Hmin : ℝ) := by
      have := Nat.le_ceil (2 / c)
      have : (Nat.ceil (2 / c) : ℝ) ≤ (Hmin : ℝ) := by exact_mod_cast Nat.le_succ _
      linarith
    have h2 : (Hmin : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_ge_min
    have h3 := (div_le_iff₀ hc_pos).mp (le_trans h1 h2)
    linarith
  let r : ℕ := Nat.floor (c * (H : ℝ))
  have hr_ge_half : (c / 2) * (H : ℝ) ≤ (r : ℝ) := by
    have hlt : c * (H : ℝ) - 1 < (r : ℝ) := Nat.sub_one_lt_floor (c * (H : ℝ))
    linarith
  have hr_le : (r : ℝ) ≤ c * (H : ℝ) := Nat.floor_le (by positivity)
  have hr_pos : 1 ≤ r := by
    have h1 : (1 : ℝ) ≤ (r : ℝ) := by linarith
    exact_mod_cast h1
  have hF_le_2r : (F.card : ℝ) ≤ (2 : ℝ) ^ r := by
    have h1 : η * (H : ℝ) ≤ (r : ℝ) * Real.log 2 := by
      dsimp only [η]
      have hlog : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
      nlinarith
    calc (F.card : ℝ) ≤ Real.exp (η * (H : ℝ)) := hF_card_bd
      _ ≤ Real.exp ((r : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h1
      _ = (Real.exp (Real.log 2)) ^ r := by rw [Real.exp_nat_mul]
      _ = (2 : ℝ) ^ r := by rw [Real.exp_log (by norm_num)]
  have hratio : 2 * (r : ℝ) / (H : ℝ) ≤ e ^ 2 / 8 := by
    rw [div_le_iff₀ hH_pos]
    have : (r : ℝ) ≤ e ^ 2 / 16 * (H : ℝ) := hr_le
    linarith
  let v : X → Fin H → ℝ := fun z h => g (T^[h.val] z)
  have hv_bd : ∀ z h, |v z h| ≤ 1 := fun z h => hg_bd (T^[h.val] z)
  let UnpairedFin : Finset (Fin (2 * r) → Fin H) :=
    Finset.univ.filter (fun tup => ¬ (∀ u : Fin H, Even (mult tup u)))
  let unpSum : ℕ → ℝ := fun N =>
    ∑ z ∈ F, (1 / ((H : ℝ) ^ (2 * r))) *
      ∑ tup ∈ UnpairedFin,
        (∏ j : Fin (2 * r), v z (tup j)) *
          ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
            ∏ j : Fin (2 * r), (moebius (n + (tup j).val) : ℝ))
  have hunp_tendsto : Tendsto unpSum atTop (𝓝 0) := by
    have hterm : ∀ z ∈ F, ∀ tup ∈ UnpairedFin,
        Tendsto (fun N : ℕ =>
          (∏ j : Fin (2 * r), v z (tup j)) *
            ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
              ∏ j : Fin (2 * r), (moebius (n + (tup j).val) : ℝ)))
          atTop (𝓝 0) := by
      intro z _ tup htup
      have hunp : ¬ IsPaired tup := (Finset.mem_filter.mp htup).2
      have h0 := unpaired_tuple_tendsto_zero h1 h2 tup hunp
      simpa using h0.const_mul (∏ j : Fin (2 * r), v z (tup j))
    have hinner : ∀ z ∈ F,
        Tendsto (fun N : ℕ =>
          (1 / ((H : ℝ) ^ (2 * r))) *
            ∑ tup ∈ UnpairedFin,
              (∏ j : Fin (2 * r), v z (tup j)) *
                ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
                  ∏ j : Fin (2 * r), (moebius (n + (tup j).val) : ℝ)))
          atTop (𝓝 0) := by
      intro z hz
      have hs := tendsto_finsetSum UnpairedFin (fun tup htup => hterm z hz tup htup)
      simpa using hs.const_mul (1 / ((H : ℝ) ^ (2 * r)))
    simpa [unpSum] using tendsto_finsetSum F hinner
  have he2_pos : 0 < (e / 2) ^ (2 * r) := by positivity
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hunp_tendsto ((e / 2) ^ (2 * r)) he2_pos
  let N₀ : ℕ := max (max N₁ 1) (Nat.ceil (2 * (H : ℝ) / e) + 1)
  refine ⟨N₀, fun N hN => ?_⟩
  have hN_ge_N1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_ge_1 : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_ge_1
  have hshift_small : 2 * (H : ℝ) / (N : ℝ) < e := by
    have h1 : 2 * (H : ℝ) / e < (N₀ : ℝ) := by
      have hc := Nat.le_ceil (2 * (H : ℝ) / e)
      have hle : Nat.ceil (2 * (H : ℝ) / e) + 1 ≤ N₀ := le_max_right _ _
      have hs : (Nat.ceil (2 * (H : ℝ) / e) : ℝ) + 1 ≤ (N₀ : ℝ) := by exact_mod_cast hle
      linarith
    have h2 : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h3 : 2 * (H : ℝ) / e < (N : ℝ) := lt_of_lt_of_le h1 h2
    rw [div_lt_iff₀ hN_pos]
    have h4 := (div_lt_iff₀ he_pos).mp h3
    linarith
  let a : ℕ → ℝ := fun n => (moebius n : ℝ) * g (T^[n] x)
  have ha_bd : ∀ n, |a n| ≤ 1 := fun n => by
    dsimp only [a]
    rw [abs_mul]
    calc |(moebius n : ℝ)| * |g (T^[n] x)| ≤ 1 * 1 :=
          mul_le_mul (abs_moebius_real_le_one n) (hg_bd _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hblock_diff := block_avg_diff_bound a ha_bd hN_ge_1 hH_ge_1
  let B_n : ℕ → ℝ := fun n =>
    (1 / (H : ℝ)) * ∑ h : Fin H, a (n + h.val)
  let M_n : ℕ → ℝ := fun n =>
    F.sup' hF_nonempty (fun z => |(1 / (H : ℝ)) * ∑ h : Fin H, (moebius (n + h.val) : ℝ) * v z h|)
  have hB_le : ∀ n : ℕ, |B_n n| ≤ e + M_n n := by
    intro n
    obtain ⟨z, hzF, hz_close⟩ := hF_cov (T^[n] x)
    have hdiff_H :
        |(1 / (H : ℝ)) * ∑ h : Fin H, a (n + h.val) -
          (1 / (H : ℝ)) * ∑ h : Fin H, (moebius (n + h.val) : ℝ) * v z h| ≤ e := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (one_div_pos.mpr hH_pos)]
      have hterm_bd : ∀ h : Fin H,
          |a (n + h.val) - (moebius (n + h.val) : ℝ) * v z h| ≤ e := by
        intro h
        dsimp only [a, v]
        rw [add_comm n h.val, Function.iterate_add_apply, ← mul_sub, abs_mul]
        have hdist : dist (T^[h.val] (T^[n] x)) (T^[h.val] z) < δ := hz_close h.val h.isLt
        have hg_close : |g (T^[h.val] (T^[n] x)) - g (T^[h.val] z)| < e := by
          simpa [Real.dist_eq] using hδ_spec hdist
        calc |(moebius (h.val + n) : ℝ)| * |g (T^[h.val] (T^[n] x)) - g (T^[h.val] z)|
            ≤ 1 * e := mul_le_mul (abs_moebius_real_le_one _) hg_close.le (abs_nonneg _) zero_le_one
          _ = e := one_mul e
      calc (1 / (H : ℝ)) * |∑ h : Fin H, (a (n + h.val) - (moebius (n + h.val) : ℝ) * v z h)|
          ≤ (1 / (H : ℝ)) * ∑ h : Fin H, |a (n + h.val) - (moebius (n + h.val) : ℝ) * v z h| := by
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ (1 / (H : ℝ)) * ∑ _h : Fin H, e := by
            gcongr with h _; exact hterm_bd h
        _ = e := by simp [hH_pos.ne']
    have hsup_ge : |(1 / (H : ℝ)) * ∑ h : Fin H, (moebius (n + h.val) : ℝ) * v z h| ≤ M_n n :=
      Finset.le_sup' (fun z =>
        |(1 / (H : ℝ)) * ∑ h : Fin H, (moebius (n + h.val) : ℝ) * v z h|) hzF
    have htri : |B_n n| ≤ |B_n n - (1 / (H : ℝ)) * ∑ h : Fin H, (moebius (n + h.val) : ℝ) * v z h| +
        |(1 / (H : ℝ)) * ∑ h : Fin H, (moebius (n + h.val) : ℝ) * v z h| := by
      have := abs_add_le (B_n n - (1 / (H : ℝ)) * ∑ h : Fin H, (moebius (n + h.val) : ℝ) * v z h)
        ((1 / (H : ℝ)) * ∑ h : Fin H, (moebius (n + h.val) : ℝ) * v z h)
      simpa using this
    linarith
  have hmom := moment_2r_bound F hF_nonempty hH_ge_1 hN_ge_1 v hv_bd hF_le_2r hratio
  have hunp_bd : unpSum N < (e / 2) ^ (2 * r) := by
    have h := hN₁ N hN_ge_N1
    rw [Real.dist_eq, sub_zero] at h
    exact lt_of_le_of_lt (le_abs_self _) h
  have hM_avg_le : (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, M_n n ≤ e := by
    have hpow_le : ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N, M_n n) ^ (2 * r) ≤ e ^ (2 * r) := by
      have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * r) := by
        have h1 : 1 ≤ 2 * r := by omega
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (2 * r) := pow_le_pow_right₀ (by norm_num) h1
      have hsum_le : ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N, M_n n) ^ (2 * r) ≤
          (e / 2) ^ (2 * r) + unpSum N := hmom
      calc ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N, M_n n) ^ (2 * r)
          ≤ (e / 2) ^ (2 * r) + (e / 2) ^ (2 * r) := by linarith
        _ = 2 * (e / 2) ^ (2 * r) := by ring
        _ ≤ (2 : ℝ) ^ (2 * r) * (e / 2) ^ (2 * r) := by gcongr
        _ = e ^ (2 * r) := by rw [← mul_pow]; congr 1; ring
    exact le_of_pow_le_pow_left₀ (by omega : 2 * r ≠ 0) he_pos.le hpow_le
  have hB_avg_le : |(1 / (N : ℝ)) * ∑ n ∈ Finset.range N, B_n n| ≤ 2 * e := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hN_pos)]
    calc (1 / (N : ℝ)) * |∑ n ∈ Finset.range N, B_n n|
        ≤ (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, |B_n n| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, (e + M_n n) := by
          gcongr with n _; exact hB_le n
      _ = e + (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, M_n n := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            mul_add, ← mul_assoc, one_div_mul_cancel hN_pos.ne', one_mul]
      _ ≤ e + e := by linarith
      _ = 2 * e := by ring
  rw [Real.dist_eq, sub_zero]
  have htri :
      |(1 / (N : ℝ)) * ∑ n ∈ Finset.range N, a n| ≤
      |(1 / (N : ℝ)) * ∑ n ∈ Finset.range N, a n -
        (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, B_n n| +
      |(1 / (N : ℝ)) * ∑ n ∈ Finset.range N, B_n n| := by
    have := abs_add_le
      ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N, a n -
        (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, B_n n)
      ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N, B_n n)
    simpa using this
  calc |(1 / (N : ℝ)) * ∑ n ∈ Finset.range N, a n|
      ≤ 2 * (H : ℝ) / (N : ℝ) + 2 * e := by linarith
    _ < e + 2 * e := by linarith
    _ = 3 * e := by ring
    _ < ε := by linarith

private lemma sarnak_real (h1 : H1) (h2 : H2)
    {X : Type} [MetricSpace X] [CompactSpace X] (T : X → X)
    (hEnt : Dynamics.coverEntropy T Set.univ = 0)
    (g : X → ℝ) (hg_cont : Continuous g) (x : X) :
    Tendsto (fun N : ℕ =>
        (1 / (N : ℝ)) * ∑ n ∈ Finset.range (N + 1), (moebius n : ℝ) * g (T^[n] x))
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg_cont.continuousOn
  let M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hg_bd : ∀ y : X, |g y| ≤ M := fun y =>
    le_trans (by simpa [Real.norm_eq_abs] using hC y (Set.mem_univ y)) (le_max_left C 1)
  have hunit : Tendsto (fun N : ℕ =>
      (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, (moebius n : ℝ) * (g (T^[n] x) / M))
      atTop (𝓝 0) := by
    refine sarnak_real_unit h1 h2 T hEnt (fun y => g y / M) (hg_cont.div_const M) (fun y => ?_) x
    rw [abs_div, abs_of_pos hM_pos]
    exact (div_le_one hM_pos).mpr (hg_bd y)
  have hmainN : Tendsto (fun N : ℕ =>
      (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, (moebius n : ℝ) * g (T^[n] x))
      atTop (𝓝 0) := by
    have hmul := hunit.const_mul M
    simp only [mul_zero] at hmul
    refine hmul.congr fun N => ?_
    rw [← mul_assoc, mul_comm M (1 / (N : ℝ)), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    field_simp [hM_pos.ne']
  have htail : Tendsto (fun N : ℕ =>
      (1 / (N : ℝ)) * ((moebius N : ℝ) * g (T^[N] x))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N => ?_)
      (by simpa using (tendsto_const_div_atTop_nhds_zero_nat M))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, one_div, abs_inv, Nat.abs_cast]
    have h1 : |(moebius N : ℝ)| * |g (T^[N] x)| ≤ M := by
      calc |(moebius N : ℝ)| * |g (T^[N] x)| ≤ 1 * M :=
            mul_le_mul (abs_moebius_real_le_one N) (hg_bd _) (abs_nonneg _) zero_le_one
        _ = M := one_mul M
    calc (N : ℝ)⁻¹ * (|(moebius N : ℝ)| * |g (T^[N] x)|)
        ≤ (N : ℝ)⁻¹ * M := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Nat.cast_nonneg N))
      _ = M / (N : ℝ) := by rw [div_eq_inv_mul]
  have hadd := hmainN.add htail
  simp only [add_zero] at hadd
  refine hadd.congr fun N => ?_
  rw [Finset.sum_range_succ, mul_add]

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_wp_sarnak_conjecture.main := by
  intro h1 h2 X _ _ T _ hEnt f hf x
  have hre := sarnak_real h1 h2 T hEnt (fun y => (f y).re) (Complex.continuous_re.comp hf) x
  have him := sarnak_real h1 h2 T hEnt (fun y => (f y).im) (Complex.continuous_im.comp hf) x
  have hcomb : Tendsto (fun N : ℕ =>
      ((1 / (N : ℝ)) * ∑ n ∈ Finset.range (N + 1), (moebius n : ℝ) * (f (T^[n] x)).re : ℂ) +
      ((1 / (N : ℝ)) * ∑ n ∈ Finset.range (N + 1), (moebius n : ℝ) * (f (T^[n] x)).im : ℂ) *
        Complex.I) atTop (𝓝 0) := by
    have hreC := (Complex.continuous_ofReal.tendsto 0).comp hre
    have himC := ((Complex.continuous_ofReal.tendsto 0).comp him).mul_const Complex.I
    simpa using hreC.add himC
  refine hcomb.congr fun N => ?_
  push_cast
  rw [mul_assoc, ← mul_add, Finset.sum_mul, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_assoc, ← mul_add, Complex.re_add_im]

end OMA.R_wp_sarnak_conjecture_R2
