import OMAReductions.R_wp_are_there_infinitely_many_palindromic_primes_to_every_base_R1

/-!
# Palindromic prime powers from two divisor estimates

At X = 2^(6t) use a cutoff U = 2^t in both factors of the convolution
identity for the logarithmic prime-power weight. Restrict to palindromes
coprime to b(b+1) to remove the local obstruction from even digit lengths.

The first estimate concerns divisors up to U and products of two such
divisors. The second concerns a bilinear sum in which both variables
exceed U. Only a one-sided bound along a subsequence is needed there.
The square-root scale leaves an exponential margin over the cost of
removing higher powers in the parent reduction.
-/

namespace OMA.R_wp_are_there_infinitely_many_palindromic_primes_to_every_base_R1_H1_R1

open ArithmeticFunction Finset Filter

noncomputable section

private def short (u : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ u then f n else 0, by simp⟩

private def block (b t : ℕ) : Finset ℕ :=
  (Ioo (2 ^ t) (2 ^ (6*t))).filter fun n =>
    (Nat.digits b n).reverse = Nat.digits b n ∧ n.Coprime (b * (b+1))

private def smallWeight (u : ℕ) : ArithmeticFunction ℝ :=
  short u (moebius : ArithmeticFunction ℝ) * log -
    short u (moebius : ArithmeticFunction ℝ) * short u vonMangoldt * zeta

private def tailWeight (u : ℕ) : ArithmeticFunction ℝ :=
  ((moebius : ArithmeticFunction ℝ) - short u moebius) * zeta

private def pairs (b t : ℕ) : Finset (ℕ × ℕ) :=
  let s := Ioo (2 ^ t) (2 ^ (6*t))
  (s ×ˢ s).filter fun x => x.1 * x.2 ∈ block b t

private lemma identity (u : ℕ) :
    vonMangoldt = short u vonMangoldt + smallWeight u +
      tailWeight u * (vonMangoldt - short u vonMangoldt) := by
  unfold smallWeight tailWeight
  rw [← vonMangoldt_mul_zeta, sub_mul, coe_moebius_mul_coe_zeta]
  ring

private lemma tail_zero {d u : ℕ} (hd : d ≤ u) : tailWeight u d = 0 := by
  rw [tailWeight, ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun x hx => ?_
  obtain ⟨he, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  have hxu : x.1 ≤ u := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ⟨x.2, he.symm⟩).trans hd
  have hz : ((moebius : ArithmeticFunction ℝ) - short u moebius) x.1 = 0 := by
    change (moebius : ArithmeticFunction ℝ) x.1 -
      (if x.1 ≤ u then (moebius : ArithmeticFunction ℝ) x.1 else 0) = 0
    rw [if_pos hxu, sub_self]
  rw [hz, zero_mul]

private def factors (t n : ℕ) : Finset (ℕ × ℕ) :=
  n.divisorsAntidiagonal.filter fun x => 2 ^ t < x.1 ∧ 2 ^ t < x.2

private lemma decompose (t n : ℕ) (hn : 2 ^ t < n) :
    vonMangoldt n = smallWeight (2 ^ t) n +
      ∑ x ∈ factors t n, tailWeight (2 ^ t) x.1 * vonMangoldt x.2 := by
  have h := DFunLike.congr_fun (identity (2 ^ t)) n
  have hs : short (2 ^ t) vonMangoldt n = 0 := if_neg hn.not_ge
  rw [ArithmeticFunction.add_apply, ArithmeticFunction.add_apply, hs, zero_add,
    ArithmeticFunction.mul_apply] at h
  refine h.trans (congrArg (_ + ·) ?_)
  let w := fun x : ℕ × ℕ => tailWeight (2 ^ t) x.1 *
    (vonMangoldt - short (2 ^ t) vonMangoldt) x.2
  have cut : ∑ x ∈ factors t n, w x = ∑ x ∈ n.divisorsAntidiagonal, w x := by
    apply sum_filter_of_ne
    intro x _ hx
    constructor
    · by_contra! hle
      exact hx (by simp [w, tail_zero hle])
    · by_contra! hle
      have hz : (vonMangoldt - short (2 ^ t) vonMangoldt) x.2 = 0 := by
        change vonMangoldt x.2 - (if x.2 ≤ 2 ^ t then vonMangoldt x.2 else 0) = 0
        rw [if_pos hle, sub_self]
      exact hx (by simp [w, hz])
  refine cut.symm.trans (sum_congr rfl fun x hx => ?_)
  have hgt := (mem_filter.mp hx).2.2
  change _ * (vonMangoldt x.2 - (if x.2 ≤ 2 ^ t then vonMangoldt x.2 else 0)) = _
  rw [if_neg hgt.not_ge, sub_zero]

private lemma reindex (b t : ℕ) :
    (∑ n ∈ block b t, ∑ x ∈ factors t n, tailWeight (2 ^ t) x.1 * vonMangoldt x.2) =
    ∑ x ∈ pairs b t, tailWeight (2 ^ t) x.1 * vonMangoldt x.2 := by
  rw [sum_sigma']
  refine sum_nbij' (fun z => z.2) (fun x => ⟨x.1 * x.2, x⟩) ?_ ?_ ?_ (fun _ _ => rfl)
    (fun _ _ => rfl)
  · rintro ⟨n, x⟩ hx
    obtain ⟨hn, hf⟩ := mem_sigma.mp hx
    obtain ⟨hd, hl, hr⟩ := mem_filter.mp hf
    obtain ⟨he, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hd
    have hu := (mem_Ioo.mp (mem_filter.mp hn).1).2
    have ha := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (show x.1 ∣ n from ⟨x.2, he.symm⟩)
    have hb := Nat.le_of_dvd (Nat.pos_of_ne_zero hne)
      (show x.2 ∣ n from ⟨x.1, he.symm.trans (mul_comm _ _)⟩)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ioo.mpr ⟨hl, ha.trans_lt hu⟩,
      mem_Ioo.mpr ⟨hr, hb.trans_lt hu⟩⟩, he.symm ▸ hn⟩
  · intro x hx
    obtain ⟨hp, hn⟩ := mem_filter.mp hx
    obtain ⟨hl, hr⟩ := mem_product.mp hp
    have hpos := (mem_Ioo.mp (mem_filter.mp hn).1).1
    exact mem_sigma.mpr ⟨hn, mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
      ⟨rfl, (Nat.zero_lt_of_lt hpos).ne'⟩, (mem_Ioo.mp hl).1, (mem_Ioo.mp hr).1⟩⟩
  · rintro ⟨n, x⟩ hx
    have he : x.1 * x.2 = n :=
      (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp (mem_sigma.mp hx).2).1).1
    exact congrArg (fun m => Sigma.mk (β := fun _ : ℕ => ℕ × ℕ) m x) he

private def powers (b t : ℕ) : Finset ℕ :=
  (range (2 ^ (3 * (2*t)))).filter fun n =>
    IsPrimePow n ∧ (Nat.digits b n).reverse = Nat.digits b n

private lemma mass_le (b t : ℕ) :
    (∑ n ∈ block b t, vonMangoldt n) ≤ ((powers b t).card : ℝ) * (6 * (t : ℝ)) := by
  let s := (block b t).filter IsPrimePow
  have hs : s ⊆ powers b t := by
    intro n hn
    obtain ⟨hm, hp⟩ := mem_filter.mp hn
    obtain ⟨hi, hpal, _⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨mem_range.mpr ?_, hp, hpal⟩
    rw [show 3 * (2*t) = 6*t by omega]
    exact (mem_Ioo.mp hi).2
  have he : ∑ n ∈ s, vonMangoldt n = ∑ n ∈ block b t, vonMangoldt n := by
    apply sum_filter_of_ne
    intro n _ hn
    by_contra hnp
    exact hn (by rw [vonMangoldt_apply, if_neg hnp])
  rw [← he]
  have hu : ∀ n ∈ s, vonMangoldt n ≤ 6 * (t : ℝ) := by
    intro n hn
    have hi := mem_Ioo.mp (mem_filter.mp (mem_filter.mp hn).1).1
    have hpos : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hi.1
    have hlt : (n : ℝ) ≤ 2 ^ (6*t) := by exact_mod_cast hi.2.le
    refine vonMangoldt_le_log.trans ((Real.log_le_log hpos hlt).trans ?_)
    rw [Real.log_pow]
    push_cast
    have hlog : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_of_le_one_right (by positivity) hlog
  refine (sum_le_card_nsmul s vonMangoldt _ hu).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (by positivity)

private lemma margin (c : ℝ) (hc : 0 < c) (B : ℕ) :
    ∀ᶠ t : ℕ in atTop,
      (↑((3 * (2*t) + 1) * 2 ^ (2*t) + B) : ℝ) * (6 * (t : ℝ)) <
        c / 2 * (2 : ℝ) ^ (3*t) := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2))
    |>.eventually (gt_mem_nhds (show 0 < c / 96 by positivity))
  filter_upwards [ht, eventually_ge_atTop B, eventually_ge_atTop 1] with t h hB h1
  have ht1 : 1 ≤ (t : ℝ) := by exact_mod_cast h1
  have hb : (B : ℝ) ≤ (t : ℝ) * 2 ^ (2*t) :=
    (Nat.cast_le.mpr hB).trans (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by norm_num)))
  have hb' : (↑((3 * (2*t) + 1) * 2 ^ (2*t) + B) : ℝ) ≤
      8 * (t : ℝ) * 2 ^ (2*t) := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right ht1 (show (0 : ℝ) ≤ 2 ^ (2*t) by positivity)]
  have hsmall := (div_lt_iff₀ (show (0 : ℝ) < 2 ^ t by positivity)).mp h
  refine (mul_le_mul_of_nonneg_right hb' (show (0 : ℝ) ≤ 6 * (t : ℝ) by positivity)).trans_lt ?_
  rw [show 3*t = t + 2*t by omega, pow_add]
  linarith only [mul_lt_mul_of_pos_right hsmall (show (0 : ℝ) < 2 ^ (2*t) by positivity)]

/-- Positive main term for the two short divisor sums. -/
def H1 : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop,
    c * (2 : ℝ) ^ (3*t) ≤ ∑ n ∈ block b t, smallWeight (2 ^ t) n

/-- At arbitrarily large scales the normalized bilinear sum exceeds any fixed negative bound. -/
def H2 : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ ε : ℝ, 0 < ε → ∀ T : ℕ, ∃ t ≥ T,
    -ε * (2 : ℝ) ^ (3*t) ≤
      ∑ x ∈ pairs b t, tailWeight (2 ^ t) x.1 * vonMangoldt x.2

theorem main : H1 → H2 → OMA.R_wp_are_there_infinitely_many_palindromic_primes_to_every_base_R1.H1 := by
  intro hI hII b hb B
  obtain ⟨c, hc, hmain⟩ := hI b hb
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((hmain.and (margin c hc B)).and (eventually_ge_atTop B))
  obtain ⟨t, ht, hbil⟩ := hII b hb (c / 2) (by positivity) T
  obtain ⟨⟨hlo, hgap⟩, hB⟩ := hT t ht
  have he : (∑ n ∈ block b t, vonMangoldt n) =
      (∑ n ∈ block b t, smallWeight (2 ^ t) n) +
        ∑ x ∈ pairs b t, tailWeight (2 ^ t) x.1 * vonMangoldt x.2 := by
    rw [← reindex, ← sum_add_distrib]
    exact sum_congr rfl fun n hn => decompose t n (mem_Ioo.mp (mem_filter.mp hn).1).1
  have hm := mass_le b t
  rw [he] at hm
  refine ⟨2*t, by omega, ?_⟩
  change (3 * (2*t) + 1) * 2 ^ (2*t) + B < (powers b t).card
  by_contra! hle
  have hle' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hle)
    (show (0 : ℝ) ≤ 6 * (t : ℝ) by positivity)
  linarith only [hlo, hbil, hm, hgap, hle']

end

end OMA.R_wp_are_there_infinitely_many_palindromic_primes_to_every_base_R1_H1_R1
