import OMAStatements.S_oeis_a382237
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open OMA.S_oeis_a382237 Filter

private theorem z_mem_sums (l : List ℕ) : 0 ∈ sums l := by
  induction l with
  | nil => simp [sums]
  | cons e es ih => simp only [sums, Finset.mem_union]; exact Or.inl ih

private theorem d_mem_sums (l : List ℕ) (d : ℕ) (h : d ∈ l) : d ∈ sums l := by
  induction l with
  | nil => simp at h
  | cons e es ih =>
    simp only [sums, Finset.mem_union]
    rcases List.mem_cons.1 h with h | h
    · exact Or.inr (Finset.mem_image.2 ⟨0, z_mem_sums es, h.symm⟩)
    · exact Or.inl (ih h)

private theorem fam (k : ℕ) : admissible (2*10^(k+1)+3) := by
  have hz : ∀ j, sums (List.replicate j 0 ++ [2]) = {0, 2} := by
    intro j
    induction j with
    | zero => decide
    | succ j ih => simp [List.replicate_succ, sums, ih]
  have hd : Nat.digits 10 (2*10^(k+1)+3) = 3 :: (List.replicate k 0 ++ [2]) := by
    have e : 2*10^(k+1)+3 = 3 + 10*(10^k*2) := by ring
    rw [e, Nat.digits_add 10 (by norm_num) 3 _ (by norm_num) (Or.inl (by norm_num)),
      Nat.digits_base_pow_mul (by norm_num) (by norm_num)]
    norm_num
  refine ⟨by positivity, fun s hs h0 => ?_⟩
  rw [hd, sums, hz] at hs
  have h4 : s = 0 ∨ s = 2 ∨ s = 3 ∨ s = 5 := by
    simp [Finset.image_insert] at hs
    omega
  have h3 : 10^(k+1) % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have h5 : 10^(k+1) = 10 * 10^k := pow_succ' 10 k
  rcases h4 with rfl | rfl | rfl | rfl
  · exact absurd rfl h0
  all_goals omega

private theorem cnt (k : ℕ) :
    ((Finset.range (10^k)).filter (fun n => 1 ∉ Nat.digits 10 n)).card ≤ 9^k := by
  induction k with
  | zero => exact (Finset.card_filter_le _ _).trans (by simp)
  | succ k ih =>
    have hsub : (Finset.range (10^(k+1))).filter (fun n => 1 ∉ Nat.digits 10 n) ⊆
        (((Finset.range (10^k)).filter (fun n => 1 ∉ Nat.digits 10 n)) ×ˢ
          (Finset.range 10).erase 1).image (fun x => 10 * x.1 + x.2) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_range, pow_succ] at hn
      have key : 1 ∉ Nat.digits 10 (n/10) ∧ n % 10 ≠ 1 := by
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h; simp
        · rw [Nat.digits_def' (by norm_num) h, List.mem_cons, not_or] at hn
          exact ⟨hn.2.2, Ne.symm hn.2.1⟩
      rw [Finset.mem_image]
      refine ⟨(n/10, n%10), ?_, Nat.div_add_mod n 10⟩
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_erase,
        Finset.mem_range]
      exact ⟨⟨by omega, key.1⟩, key.2, by omega⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_product, pow_succ]
    exact Nat.mul_le_mul ih (by decide)

-- Two digits give at most 81 choices. The first 90^k integers eventually
-- contain enough primes for every index below 81^(k+1).
private lemma primes : ∀ᶠ k : ℕ in atTop, 81^(k+1) ≤ Nat.primeCounting (90^k) := by
  have h₉ := Real.log_pos (by norm_num : (1:ℝ)<90)
  have h₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  have t := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ)<90/81)
  filter_upwards [eventually_ge_atTop 1,
    t.eventually (gt_mem_nhds (show 0 < Real.log 2/(83*Real.log 90) by positivity))]
    with k hk h
  have hx : (2:ℝ) ≤ 90^k := by
    exact le_trans (by norm_num : (2:ℝ) ≤ 90^1) (pow_le_pow_right₀ (by norm_num) hk)
  have hl : Real.log (90^k+1) ≤ 2*(k*Real.log 90) := by
    calc
      _ ≤ Real.log (((90:ℝ)^k)^2) := Real.log_le_log (by positivity) (by nlinarith)
      _ = _ := by rw [Real.log_pow,Real.log_pow]; norm_num
  have hb : (81:ℝ)^(k+1) ≤ Nat.primeCounting (90^k) := by
    refine le_trans ?_ (Chebyshev.pi_ge _)
    push_cast
    rw [le_div_iff₀ (Real.log_pos (by linarith)),Real.log_pow,pow_succ]
    change (k:ℝ)^1/(90/81)^k < Real.log 2/(83*Real.log 90) at h
    rw [pow_one,div_pow] at h
    field_simp at h
    have H : (1:ℝ) ≤ 81^k := one_le_pow₀ (by norm_num)
    have hkl : 0 ≤ (k:ℝ)*Real.log 90 := by positivity
    nlinarith only [h,hl,mul_le_mul_of_nonneg_right H hkl]
  exact_mod_cast hb

theorem OMA.solution : type_of% @OMA.S_oeis_a382237.main := by
  have hinf : (Set.ofPred admissible).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2*10^(k+1)+3) ?_
      (fun k => fam k)
    intro a b h
    change 2*10^(a+1)+3 = 2*10^(b+1)+3 at h
    have h' : 10^(a+1) = 10^(b+1) := by omega
    have := Nat.pow_right_injective (by norm_num : 2 ≤ 10) h'
    omega
  classical
  refine ⟨hinf,tendsto_atTop.2 fun B => ?_⟩
  obtain ⟨M,hM⟩ := eventually_atTop.1 (primes.and
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<100/90)).eventually
      (eventually_ge_atTop B)))
  filter_upwards [eventually_ge_atTop (81^M)] with n hn
  let k := Nat.log 81 n
  obtain ⟨hp,hB⟩ := hM k (Nat.le_log_of_pow_le (by norm_num) hn)
  have hu : Nat.nth Nat.Prime n ≤ 90^k :=
    Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count
      ((Nat.lt_pow_succ_log_self (by norm_num : 1<81) n).trans_le hp))
  have ha : 100^k ≤ Nat.nth admissible n := by
    rw [← Nat.count_le_iff_le_nth hinf,Nat.count_eq_card_filter_range]
    have hc := cnt (2*k)
    rw [pow_mul,pow_mul] at hc
    refine (Finset.card_le_card ?_).trans (hc.trans (Nat.pow_log_le_self 81
      (ne_of_gt (lt_of_lt_of_le (by positivity) hn))))
    intro m hm
    rw [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, fun h => hm.2.2 1 (d_mem_sums _ _ h) one_ne_zero (one_dvd _)⟩
  have hp0 : (0:ℝ) < Nat.nth Nat.Prime n := by
    exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOf_prime n).pos
  refine le_trans hB ?_
  rw [div_pow]
  exact div_le_div₀ (by positivity) (by exact_mod_cast ha) hp0 (by exact_mod_cast hu)
