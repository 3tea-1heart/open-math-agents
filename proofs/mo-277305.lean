import OMAStatements.S_mo_277305
import Mathlib

-- Problem: mo-277305
-- Upstream: https://mathoverflow.net/questions/277305
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_277305

open OMA.S_mo_277305 PowerSeries

variable {K : Type} [Field K]

abbrev E (s : PowerSeries K × PowerSeries K) (N : ℕ) : Prop :=
  IsSmoothBranch (blowupStep^[N] s) ∧ ∀ n < N, ¬ IsSmoothBranch (blowupStep^[n] s)

theorem peel {s t : PowerSeries K × PowerSeries K} {N : ℕ} (h : blowupStep s = t)
    (h1 : s.1.order ≠ 1) (h2 : s.2.order ≠ 1) (ih : E t N) : E s (1 + N) := by
  rw [add_comm]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [Function.iterate_succ_apply, h]; exact ih.1
  · rcases n with _ | n
    · exact not_or.2 ⟨h1, h2⟩
    · rw [Function.iterate_succ_apply, h]; exact ih.2 n (by omega)

theorem divXPow_X_pow (n k : ℕ) (h : k ≤ n) :
    divXPow ((X : PowerSeries K) ^ n) k = X ^ (n - k) := by
  ext i
  simp [divXPow, coeff_X_pow, show i + k = n ↔ i = n - k by omega]

theorem psd_X (g : PowerSeries K) (n : ℕ) : powerSeriesDiv g (X ^ n) = divXPow g n := by
  simp [powerSeriesDiv, order_X_pow, divXPow_X_pow n n le_rfl]

theorem order_sub (f g : PowerSeries K) (a b : ℕ) (hf : f.order = a) (hg : g.order = b)
    (hab : a < b) :
    (powerSeriesDiv g f - C (constantCoeff (powerSeriesDiv g f))).order = ((b - a : ℕ) : ℕ∞) := by
  have hu : IsUnit (divXPow f a) := isUnit_iff_constantCoeff.2
    (isUnit_iff_ne_zero.2 (by simpa [divXPow] using (order_eq_nat.mp hf).1))
  have hd : (divXPow g a).order = ((b - a : ℕ) : ℕ∞) := by
    rw [order_eq_nat] at hg ⊢
    simp only [divXPow, coeff_mk, Nat.sub_add_cancel hab.le]
    exact ⟨hg.1, fun i hi => hg.2 _ (by omega)⟩
  have hq : (powerSeriesDiv g f).order = ((b - a : ℕ) : ℕ∞) := by
    rw [powerSeriesDiv, hf, ENat.toNat_natCast, order_mul,
      order_zero_of_unit (isUnit_ringInverse.2 hu), add_zero, hd]
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_of_lt_order 0
    (by rw [hq]; exact_mod_cast Nat.sub_pos_of_lt hab), map_zero, sub_zero, hq]

theorem count_lt : ∀ a b, 1 < a → a < b → euclidBlowupCount a b = 1 + euclidBlowupCount a (b - a)
  | a + 1, b + 1, _, _ => by
    rw [euclidBlowupCount, if_neg (by omega), if_pos (by omega), Nat.add_sub_add_right]

theorem part1_aux (x y : PowerSeries K) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b)
    (hx : x.order = a) (hy : y.order = b) : E (x, y) (euclidBlowupCount a b) := by
  fun_induction euclidBlowupCount a b generalizing x y with
  | case1 => omega
  | case2 => omega
  | case3 a b h =>
    exact ⟨h.imp (fun h => by simpa [h] using hx) (fun h => by simpa [h] using hy), by simp⟩
  | case4 a b h hab ih =>
    exact peel (if_pos (by rw [hx, hy, Nat.cast_le]; omega)) (by simp [hx]; omega) (by simp [hy]; omega)
      (ih x _ ha (by omega) (by simpa using (Nat.coprime_sub_self_right (by omega)).2 hcop) hx
        (by simpa using order_sub x y _ _ hx hy (by omega)))
  | case5 a b h _ hab ih =>
    exact peel (if_neg (by rw [hx, hy, Nat.cast_le]; omega)) (by simp [hx]; omega) (by simp [hy]; omega)
      (ih _ y (by omega) hb (by simpa using (Nat.coprime_sub_self_left (by omega)).2 hcop)
        (by simpa using order_sub y x _ _ hy hx (by omega)) hy)
  | case6 a b h h1 h2 =>
    obtain rfl : a = b := by omega
    rw [Nat.coprime_self] at hcop
    omega

theorem part2_aux (p r : ℕ) (y : PowerSeries K) (hp : p.Prime) (h0 : constantCoeff y = 0)
    (hnd : ¬ p ∣ r) (hr : coeff r y ≠ 0) (hvan : ∀ j < r, ¬ p ∣ j → coeff j y = 0) :
    E (X ^ p, y) (euclidBlowupCount p r) := by
  have hp1 := hp.one_lt
  have hv : ∀ i < p, i < r → coeff i y = 0 := fun i hip hir => by
    rcases i.eq_zero_or_pos with rfl | hi
    · simpa using h0
    · exact hvan i hir fun hd => (Nat.le_of_dvd hi hd).not_gt hip
  rcases lt_or_gt_of_ne (show r ≠ p from fun h => hnd h.symm.dvd) with hrp | hrp
  · exact part1_aux _ y p r hp1.le (Nat.pos_of_ne_zero fun h => hnd (h ▸ dvd_zero p))
      (hp.coprime_iff_not_dvd.2 hnd) (order_X_pow p)
      (order_eq_nat.2 ⟨hr, fun i hi => hv i (hi.trans hrp) hi⟩)
  · have hle : (p : ℕ∞) ≤ y.order := nat_le_order _ _ fun i hi => hv i hi (hi.trans hrp)
    obtain ⟨z, hz⟩ : ∃ z, z = divXPow y p - C (constantCoeff (divXPow y p)) := ⟨_, rfl⟩
    have hc : ∀ j ≠ 0, coeff j z = coeff (j + p) y := fun j hj => by
      simp [hz, divXPow, coeff_C, hj]
    have hs : blowupStep (X ^ p, y) = (X ^ p, z) := by
      simp only [blowupStep, order_X_pow, if_pos hle, psd_X, hz]
    rw [count_lt p r hp1 hrp]
    refine peel hs (by simp [order_X_pow, hp.ne_one]) ((Nat.one_lt_cast.2 hp1).trans_le hle).ne'
      (part2_aux p (r - p) z hp (by simp [hz])
        (fun h => hnd ((Nat.dvd_sub_iff_left hrp.le dvd_rfl).1 h)) ?_ fun j hj hpj => ?_)
    · rw [hc _ (by omega), Nat.sub_add_cancel hrp.le]; exact hr
    · rw [hc j fun h => hpj (h ▸ dvd_zero p)]
      exact hvan _ (by omega) fun hd => hpj ((Nat.dvd_add_left dvd_rfl).1 hd)
termination_by r

theorem part3 (m : ℕ) (hm : 1 ≤ m) :
    ((X : PowerSeries K) ^ 2).order = 2 ∧ ((X : PowerSeries K) ^ 2 + X ^ (2 * m + 1)).order = 2 ∧
      E ((X : PowerSeries K) ^ 2, X ^ 2 + X ^ (2 * m + 1)) m := by
  have h2 : ((X : PowerSeries K) ^ 2).order = 2 := order_X_pow 2
  have hc : ∀ k, euclidBlowupCount 2 (2 * k + 1) = k := fun k => by
    induction k with
    | zero => simp [euclidBlowupCount]
    | succ k ih =>
      rw [count_lt 2 _ one_lt_two (by omega), show 2 * (k + 1) + 1 - 2 = 2 * k + 1 by omega, ih,
        add_comm]
  refine ⟨h2, ?_, ?_⟩
  · rw [order_add_of_order_ne, h2, order_X_pow]
    · exact inf_of_le_left (Nat.cast_le.2 (by omega : 2 ≤ 2 * m + 1))
    · rw [h2, order_X_pow]; exact Nat.cast_injective.ne (by omega : 2 ≠ 2 * m + 1)
  · have := part2_aux 2 (2 * m + 1) ((X : PowerSeries K) ^ 2 + X ^ (2 * m + 1)) Nat.prime_two
      (by simp) (by omega) (by simp [coeff_X_pow, show 2 * m + 1 ≠ 2 by omega]) fun j hj hj2 => by
      rw [map_add, coeff_X_pow, coeff_X_pow, if_neg (by omega), if_neg hj.ne, add_zero]
    rwa [hc] at this

def P (d : ℕ) (f : PowerSeries K) : Prop := f = 0 ∨ ∃ k, 1 ≤ k ∧ f = X ^ (d * k)

theorem pd_order {d : ℕ} (hd : 2 ≤ d) {f : PowerSeries K} (hf : P d f) : f.order ≠ 1 := by
  rcases hf with rfl | ⟨k, hk, rfl⟩
  · simp
  · rw [order_X_pow, Ne, Nat.cast_eq_one, mul_eq_one]; omega

theorem pd_key {d : ℕ} (hd : 2 ≤ d) {f g : PowerSeries K} (hf : P d f) (hg : P d g)
    (h : f.order ≤ g.order) : P d (powerSeriesDiv g f - C (constantCoeff (powerSeriesDiv g f))) := by
  rcases hg with rfl | ⟨β, hβ, rfl⟩
  · have : divXPow (0 : PowerSeries K) f.order.toNat = 0 := by ext; simp [divXPow]
    exact Or.inl (by simp [powerSeriesDiv, this])
  · rcases hf with rfl | ⟨α, hα, rfl⟩
    · rw [order_zero, order_X_pow, top_le_iff] at h
      exact absurd h (ENat.natCast_ne_top _)
    · rw [order_X_pow, order_X_pow, Nat.cast_le] at h
      rw [psd_X, divXPow_X_pow _ _ h, ← Nat.mul_sub]
      rcases (β - α).eq_zero_or_pos with h' | h'
      · exact Or.inl (by simp [h'])
      · exact Or.inr ⟨_, h', by simp [h'.ne', (show d ≠ 0 by omega)]⟩

theorem part4 (d a b : ℕ) (hd : 2 ≤ d) (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    ¬ IsSmoothBranch (blowupStep^[n] ((X : PowerSeries K) ^ (d * a), X ^ (d * b))) := by
  have := Function.Iterate.rec (fun s : PowerSeries K × PowerSeries K => P d s.1 ∧ P d s.2)
    (a := (X ^ (d * a), X ^ (d * b))) ⟨Or.inr ⟨a, ha, rfl⟩, Or.inr ⟨b, hb, rfl⟩⟩ (f := blowupStep)
    (fun s h => by
      unfold blowupStep
      split_ifs with h'
      · exact ⟨h.1, pd_key hd h.1 h.2 h'⟩
      · exact ⟨pd_key hd h.2 h.1 (not_le.1 h').le, h.2⟩) n
  exact not_or.2 ⟨pd_order hd this.1, pd_order hd this.2⟩

end OMA.Aux_mo_277305

open OMA.Aux_mo_277305 in
theorem OMA.solution : type_of% @OMA.S_mo_277305.main := by
  exact ⟨fun _ _ => part1_aux, fun _ _ => part2_aux, fun _ _ => part3, fun _ _ => part4⟩
