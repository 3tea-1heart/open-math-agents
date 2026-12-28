import OMAReductions.R_Erdos935_erdos_935_parts_i_R3_H1_R1
import Mathlib

/-!
# Proof of `Erdos935.erdos_935.parts.i.R3.H1.R1.H2`

Given the abc conjecture, let `m = |k| ≥ 1`. For `z > m`, divide `{z, |z - k|, m}` by their
common gcd `d ≤ m` to obtain a pairwise coprime positive triple summing to the largest term.
The radical of the triple divides `m * rad(|z * (z - k)|)`, giving `z ≤ K * rad(|z * (z - k)|)^(1+δ)`
with `K = max K₀ 1 * m * m^(1+δ)`.
-/

private lemma rad_mul_le (x y : ℕ) (hx : 0 < x) :
    (∏ p ∈ (x * y).primeFactors, p) ≤ x * (∏ p ∈ y.primeFactors, p) := by
  by_cases hy : y = 0
  · subst hy; simp; exact hx
  have hsub : (x * y).primeFactors ⊆ x.primeFactors ∪ y.primeFactors := by
    rw [Nat.primeFactors_mul hx.ne' hy]
  calc (∏ p ∈ (x * y).primeFactors, p)
      ≤ ∏ p ∈ x.primeFactors ∪ y.primeFactors, p :=
        Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ => by
          rcases Finset.mem_union.mp hp with h | h <;> exact (Nat.prime_of_mem_primeFactors h).pos
    _ ≤ (∏ p ∈ x.primeFactors, p) * (∏ p ∈ y.primeFactors, p) := by
        have h1 : ∀ p ∈ x.primeFactors ∩ y.primeFactors, 1 ≤ p := fun p hp =>
          (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos
        have := Finset.prod_union_inter (s₁ := x.primeFactors) (s₂ := y.primeFactors) (f := id)
        have hge : 1 ≤ ∏ p ∈ x.primeFactors ∩ y.primeFactors, p :=
          Finset.one_le_prod' fun p hp => h1 p hp
        calc (∏ p ∈ x.primeFactors ∪ y.primeFactors, p)
            ≤ (∏ p ∈ x.primeFactors ∪ y.primeFactors, p) * (∏ p ∈ x.primeFactors ∩ y.primeFactors, p) :=
              Nat.le_mul_of_pos_right _ hge
          _ = (∏ p ∈ x.primeFactors, p) * (∏ p ∈ y.primeFactors, p) := this
    _ ≤ x * (∏ p ∈ y.primeFactors, p) :=
        Nat.mul_le_mul_right _ (Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd x))

private lemma rad_dvd_le {u v : ℕ} (hv : 0 < v) (h : u ∣ v) :
    (∏ p ∈ u.primeFactors, p) ≤ ∏ p ∈ v.primeFactors, p :=
  Finset.prod_le_prod_of_subset_of_one_le' (Nat.primeFactors_mono h hv.ne') fun p hp _ =>
    (Nat.prime_of_mem_primeFactors hp).pos

theorem OMA.solution : OMA.R_Erdos935_erdos_935_parts_i_R3_H1_R1.H2 := by
  intro habc k hk δ hδ
  obtain ⟨K0, hK0⟩ := habc δ hδ
  set m : ℕ := k.natAbs
  have hm_pos : 0 < m := Int.natAbs_pos.mpr hk
  let K : ℝ := max K0 1 * (m : ℝ) * (m : ℝ) ^ (1 + δ)
  have hK_pos : 0 < K := by
    have : (0 : ℝ) < max K0 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    positivity
  refine ⟨K, hK_pos, ?_⟩
  intro z hz
  have hz_pos_Z : 0 < z := lt_trans (by exact_mod_cast hm_pos) hz
  set zn : ℕ := z.toNat
  have hzn_eq : (zn : ℤ) = z := Int.toNat_of_nonneg hz_pos_Z.le
  have hzn_gt : m < zn := by
    have : (m : ℤ) < (zn : ℤ) := by rw [hzn_eq]; exact hz
    exact_mod_cast this
  have hzn_pos : 0 < zn := lt_trans hm_pos hzn_gt
  set yn : ℕ := (z - k).natAbs
  have hyn_pos : 0 < yn := by
    apply Int.natAbs_pos.mpr
    have : k ≤ (m : ℤ) := Int.le_natAbs
    omega
  -- Form ordered triple (A, B, C) with A + B = C where C = max zn yn
  have htri : (k > 0 ∧ yn + m = zn) ∨ (k < 0 ∧ zn + m = yn) := by
    by_cases hkp : k > 0
    · left; refine ⟨hkp, ?_⟩
      have hk_eq : (m : ℤ) = k := Int.natAbs_of_nonneg hkp.le
      have hzk : 0 ≤ z - k := by omega
      have hyn_eq : (yn : ℤ) = z - k := Int.natAbs_of_nonneg hzk
      omega
    · right; refine ⟨lt_of_le_of_ne (not_lt.mp hkp) hk, ?_⟩
      have hk_eq : (m : ℤ) = -k := by
        have := Int.ofNat_natAbs_of_nonpos (not_lt.mp hkp); exact this
      have hzk : 0 ≤ z - k := by omega
      have hyn_eq : (yn : ℤ) = z - k := Int.natAbs_of_nonneg hzk
      omega
  have step : ∀ (A B C : ℕ), 0 < A → 0 < B → 0 < C → B = m → A + B = C →
      zn ≤ C → A * B * C ∣ m * (zn * yn) →
      (z : ℝ) ≤ K * ((∏ p ∈ (z * (z - k)).natAbs.primeFactors, p : ℕ) : ℝ) ^ (1 + δ) := by
    intro A B C hA hB hC hBm hsum hznC hdvd
    set d : ℕ := Nat.gcd A B
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left B hA
    have hdA : d ∣ A := Nat.gcd_dvd_left A B
    have hdB : d ∣ B := Nat.gcd_dvd_right A B
    have hdC : d ∣ C := hsum ▸ dvd_add hdA hdB
    set a := A / d; set b := B / d; set c := C / d
    have ha_pos : 0 < a := Nat.div_pos (Nat.le_of_dvd hA hdA) hd_pos
    have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hB hdB) hd_pos
    have hc_pos : 0 < c := Nat.div_pos (Nat.le_of_dvd hC hdC) hd_pos
    have habc_sum : a + b = c := by
      apply Nat.mul_left_cancel hd_pos
      calc d * (a + b) = d * a + d * b := mul_add _ _ _
        _ = A + B := by rw [Nat.mul_div_cancel' hdA, Nat.mul_div_cancel' hdB]
        _ = C := hsum
        _ = d * c := (Nat.mul_div_cancel' hdC).symm
    have hcop_ab : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hd_pos
    have hcop_ac : Nat.Coprime a c := by rw [← habc_sum, add_comm]; exact Nat.coprime_add_self_right.mpr hcop_ab
    have hcop_bc : Nat.Coprime b c := by rw [← habc_sum]; exact Nat.coprime_add_self_right.mpr hcop_ab.symm
    have hpair : ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
      intro x hx y hy hxy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hcop_ab
      · exact hcop_ac
      · exact hcop_ab.symm
      · exact (hxy rfl).elim
      · exact hcop_bc
      · exact hcop_ac.symm
      · exact hcop_bc.symm
      · exact (hxy rfl).elim
    have hbd := hK0 a b c ha_pos hb_pos hc_pos hpair habc_sum
    have hprod_dvd : a * b * c ∣ m * (zn * yn) :=
      dvd_trans (mul_dvd_mul (mul_dvd_mul (Nat.div_dvd_of_dvd hdA) (Nat.div_dvd_of_dvd hdB)) (Nat.div_dvd_of_dvd hdC)) hdvd
    have hprod_pos : 0 < m * (zn * yn) := Nat.mul_pos hm_pos (Nat.mul_pos hzn_pos hyn_pos)
    have hrad_le_nat : (∏ p ∈ (a * b * c).primeFactors, p) ≤ m * (∏ p ∈ (zn * yn).primeFactors, p) :=
      (rad_dvd_le hprod_pos hprod_dvd).trans (rad_mul_le m (zn * yn) hm_pos)
    have hrad_eq : (z * (z - k)).natAbs = zn * yn := by
      rw [Int.natAbs_mul, ← hzn_eq, Int.natAbs_natCast, hzn_eq]
    have hd_le_m : d ≤ m := Nat.le_of_dvd hm_pos (hBm ▸ hdB)
    have hrad_rpow :
        ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + δ) ≤
          (m : ℝ) ^ (1 + δ) * ((∏ p ∈ (zn * yn).primeFactors, p : ℕ) : ℝ) ^ (1 + δ) := by
      have h1 : ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ≤ (m : ℝ) * ((∏ p ∈ (zn * yn).primeFactors, p : ℕ) : ℝ) := by
        exact_mod_cast hrad_le_nat
      calc ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + δ)
          ≤ ((m : ℝ) * ((∏ p ∈ (zn * yn).primeFactors, p : ℕ) : ℝ)) ^ (1 + δ) :=
            Real.rpow_le_rpow (by positivity) h1 (by linarith)
        _ = (m : ℝ) ^ (1 + δ) * ((∏ p ∈ (zn * yn).primeFactors, p : ℕ) : ℝ) ^ (1 + δ) :=
            Real.mul_rpow (by positivity) (by positivity)
    have hC_eq : C = d * c := (Nat.mul_div_cancel' hdC).symm
    have hK0_le : K0 ≤ max K0 1 := le_max_left _ _
    have hz_le_C : (z : ℝ) ≤ (C : ℝ) := by rw [← hzn_eq]; exact_mod_cast hznC
    calc (z : ℝ) ≤ (C : ℝ) := hz_le_C
      _ = (d : ℝ) * (c : ℝ) := by rw [hC_eq]; push_cast; rfl
      _ ≤ (m : ℝ) * (K0 * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + δ)) := by
          apply mul_le_mul (by exact_mod_cast hd_le_m) hbd.le (by positivity) (by positivity)
      _ ≤ (m : ℝ) * (max K0 1 * ((m : ℝ) ^ (1 + δ) * ((∏ p ∈ (zn * yn).primeFactors, p : ℕ) : ℝ) ^ (1 + δ))) := by
          gcongr
      _ = K * ((∏ p ∈ (z * (z - k)).natAbs.primeFactors, p : ℕ) : ℝ) ^ (1 + δ) := by
          rw [hrad_eq]; dsimp only [K]; ring
  rcases htri with ⟨_, heq⟩ | ⟨_, heq⟩
  · exact step yn m zn hyn_pos hm_pos hzn_pos rfl heq le_rfl (by
      have : yn * m * zn = m * (zn * yn) := by ring
      rw [this])
  · exact step zn m yn hzn_pos hm_pos hyn_pos rfl heq (by omega) (by
      have : zn * m * yn = m * (zn * yn) := by ring
      rw [this])
