import OMAReductions.R_Erdos913_erdos_913_variants_infinite_many_8p_sq_add_one_primes_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos913.erdos_913.variants.infinite_many_8p_sq_add_one_primes.R1.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos913.erdos_913.variants.infinite_many_8p_sq_add_one_primes.R1.H2.R1.H2.R1.H2.R1
-- Credit: @ebastos

namespace Erdos913H2Proof

open Finset
open scoped Classical

private noncomputable def fWeight (p : ℕ) : ℝ :=
  if p % 8 = 1 ∨ p % 8 = 7 then (5 * (p : ℝ) - 3) / (p * (p + 1 : ℝ)) else (p : ℝ)⁻¹

private noncomputable def gWeight (p : ℕ) : ℝ :=
  fWeight p / (1 - fWeight p)

private lemma odd_harmonic_dyadic (q : ℕ) :
    (q : ℝ) / 4 ≤ ∑ a ∈ (Finset.Icc (1 : ℕ) (2 ^ q)).filter Odd, ((a : ℝ)⁻¹) := by
  induction q with
  | zero =>
    have hnonneg : 0 ≤ ∑ a ∈ (Finset.Icc (1 : ℕ) (2 ^ 0)).filter Odd, ((a : ℝ)⁻¹) :=
      Finset.sum_nonneg (fun a _ => by positivity)
    simp only [Nat.cast_zero, zero_div]
    exact hnonneg
  | succ q ih =>
    by_cases hq0 : q = 0
    · subst hq0
      have h1 : (1 : ℕ) ∈ (Finset.Icc (1 : ℕ) (2 ^ 1)).filter Odd := by simp
      have hle : ((1 : ℕ) : ℝ)⁻¹ ≤ ∑ a ∈ (Finset.Icc (1 : ℕ) (2 ^ 1)).filter Odd, ((a : ℝ)⁻¹) :=
        Finset.single_le_sum (f := fun a : ℕ => ((a : ℝ)⁻¹)) (fun a _ => by positivity) h1
      norm_num at hle ⊢
      linarith
    · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
      set S1 := (Finset.Icc (1 : ℕ) (2 ^ q)).filter Odd
      set S2 := (Finset.Ioc (2 ^ q) (2 ^ (q + 1))).filter Odd
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [S1, S2, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2
        omega
      have hunion : S1 ∪ S2 = (Finset.Icc (1 : ℕ) (2 ^ (q + 1))).filter Odd := by
        ext x
        simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
        have hpow : 2 ^ q ≤ 2 ^ (q + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        constructor
        · rintro (⟨⟨h1, h2⟩, ho⟩ | ⟨⟨h1, h2⟩, ho⟩)
          · exact ⟨⟨h1, le_trans h2 hpow⟩, ho⟩
          · exact ⟨⟨by omega, h2⟩, ho⟩
        · rintro ⟨⟨h1, h2⟩, ho⟩
          by_cases hx : x ≤ 2 ^ q
          · exact Or.inl ⟨⟨h1, hx⟩, ho⟩
          · exact Or.inr ⟨⟨by omega, h2⟩, ho⟩
      rw [← hunion, Finset.sum_union hdisj]
      have hS2 : (1 : ℝ) / 4 ≤ ∑ a ∈ S2, ((a : ℝ)⁻¹) := by
        let φ : ℕ → ℕ := fun t => 2 ^ q + 2 * t + 1
        have hmaps : ∀ t ∈ Finset.range (2 ^ (q - 1)), φ t ∈ S2 := by
          intro t ht
          simp only [Finset.mem_range] at ht
          simp only [S2, Finset.mem_filter, Finset.mem_Ioc]
          have h2q : 2 ^ q = 2 * 2 ^ (q - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hq1, pow_succ']
          have h2q1 : 2 ^ (q + 1) = 2 * 2 ^ q := by rw [pow_succ']
          dsimp only [φ]
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          exact ⟨2 ^ (q - 1) + t, by omega⟩
        have hinj : Set.InjOn φ (Finset.range (2 ^ (q - 1))) := by
          intro t1 _ t2 _ h
          dsimp only [φ] at h
          omega
        have hsub : (Finset.range (2 ^ (q - 1))).image φ ⊆ S2 := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
          exact hmaps t ht
        have h1 : ∑ a ∈ (Finset.range (2 ^ (q - 1))).image φ, ((a : ℝ)⁻¹) ≤ ∑ a ∈ S2, ((a : ℝ)⁻¹) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => by positivity)
        rw [Finset.sum_image hinj] at h1
        have h2 : ∑ _t ∈ Finset.range (2 ^ (q - 1)), ((2 ^ (q + 1) : ℕ) : ℝ)⁻¹ ≤
            ∑ t ∈ Finset.range (2 ^ (q - 1)), ((φ t : ℝ)⁻¹) := by
          apply Finset.sum_le_sum
          intro t ht
          have hmem := hmaps t ht
          simp only [S2, Finset.mem_filter, Finset.mem_Ioc] at hmem
          have hpos : (0 : ℝ) < (φ t : ℝ) := by positivity
          have hle : (φ t : ℝ) ≤ ((2 ^ (q + 1) : ℕ) : ℝ) := by exact_mod_cast hmem.1.2
          exact inv_anti₀ hpos hle
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
        have hpow_eq : ((2 ^ (q + 1) : ℕ) : ℝ) = 4 * ((2 ^ (q - 1) : ℕ) : ℝ) := by
          have : 2 ^ (q + 1) = 4 * 2 ^ (q - 1) := by
            have hq2 : q + 1 = (q - 1) + 2 := by omega
            rw [hq2, pow_add]
            ring
          exact_mod_cast this
        have hpos_r : (0 : ℝ) < ((2 ^ (q - 1) : ℕ) : ℝ) := by positivity
        have heq : ((2 ^ (q - 1) : ℕ) : ℝ) * ((2 ^ (q + 1) : ℕ) : ℝ)⁻¹ = 1 / 4 := by
          rw [hpow_eq]
          field_simp [hpos_r.ne']
        linarith
      push_cast
      linarith

private lemma sum_inv_sq_le_two_sub (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc (1 : ℕ) n, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 - 1 / (n : ℝ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      norm_num
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hsplit : Finset.Icc (1 : ℕ) (n + 1) = insert (n + 1) (Finset.Icc (1 : ℕ) n) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : n + 1 ∉ Finset.Icc (1 : ℕ) n := by simp
      rw [hsplit, Finset.sum_insert hnotmem]
      have hih := ih hn1
      have hpos1 : (0 : ℝ) < (n : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hstep : 1 / (((n + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
        rw [div_sub_div _ _ hpos1.ne' hpos2.ne']
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        nlinarith
      linarith

private lemma sum_inv_sq_le_two (n : ℕ) :
    ∑ k ∈ Finset.Icc (1 : ℕ) n, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
  by_cases hn : n = 0
  · subst hn
    norm_num
  · have h := sum_inv_sq_le_two_sub n (Nat.one_le_iff_ne_zero.mpr hn)
    have hpos : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    linarith

private lemma odd_totient_sq_lower (s : ℕ) :
    (s : ℝ) / 8 ≤ 1 + ∑ x ∈ (Finset.Icc (3 : ℕ) (2 ^ s)).filter Odd,
      (Nat.totient x : ℝ) / ((x : ℝ) ^ 2) := by
  set X := 2 ^ s
  set O := (Finset.Icc (1 : ℕ) X).filter Odd
  have hharm : (s : ℝ) / 4 ≤ ∑ m ∈ O, ((m : ℝ)⁻¹) := odd_harmonic_dyadic s
  have hexpand : ∑ m ∈ O, ((m : ℝ)⁻¹) =
      ∑ p ∈ O.sigma Nat.divisors, (Nat.totient p.2 : ℝ) / ((p.1 : ℝ) ^ 2) := by
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro m hm
    simp only [O, Finset.mem_filter, Finset.mem_Icc] at hm
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    dsimp only
    rw [← Finset.sum_div]
    have htot : (∑ d ∈ m.divisors, (Nat.totient d : ℝ)) = (m : ℝ) := by
      exact_mod_cast Nat.sum_totient m
    rw [htot]
    field_simp [hmpos.ne']
  let g : (Σ _m : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 / p.2)
  have hmaps : ∀ p ∈ O.sigma Nat.divisors, g p ∈ O ×ˢ Finset.Icc (1 : ℕ) X := by
    intro ⟨m, d⟩ hp
    simp only [Finset.mem_sigma, O, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hp
    rcases hp with ⟨⟨⟨hm1, hmX⟩, hmodd⟩, hdvd, hm0⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hdle : d ≤ m := Nat.le_of_dvd (by omega) hdvd
    have hdodd : Odd d := hmodd.of_dvd_nat hdvd
    have hqpos : 0 < m / d := Nat.div_pos hdle hdpos
    have hqle : m / d ≤ m := Nat.div_le_self m d
    simp only [g, Finset.mem_product, O, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨⟨hdpos, le_trans hdle hmX⟩, hdodd⟩, ⟨hqpos, le_trans hqle hmX⟩⟩
  have hinj : Set.InjOn g (O.sigma Nat.divisors) := by
    intro ⟨m1, d1⟩ hp1 ⟨m2, d2⟩ hp2 heq
    rw [Finset.mem_coe] at hp1 hp2
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hp1 hp2
    simp only [g, Prod.mk.injEq] at heq
    rcases heq with ⟨hd, hq⟩
    subst hd
    have hm : m1 = m2 := by
      have h1 := Nat.mul_div_cancel' hp1.2.1
      have h2 := Nat.mul_div_cancel' hp2.2.1
      rw [← h1, ← h2, hq]
    subst hm
    rfl
  have hval : ∀ p ∈ O.sigma Nat.divisors,
      (Nat.totient p.2 : ℝ) / ((p.1 : ℝ) ^ 2) =
        ((Nat.totient (g p).1 : ℝ) / (((g p).1 : ℝ) ^ 2)) * (1 / (((g p).2 : ℝ) ^ 2)) := by
    intro ⟨m, d⟩ hp
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
    have hmul : (m : ℝ) = (d : ℝ) * ((m / d : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hp.2.1).symm
    simp only [g]
    rw [hmul]
    ring
  have hsum_le : ∑ p ∈ O.sigma Nat.divisors, (Nat.totient p.2 : ℝ) / ((p.1 : ℝ) ^ 2) ≤
      ∑ xy ∈ O ×ˢ Finset.Icc (1 : ℕ) X,
        ((Nat.totient xy.1 : ℝ) / ((xy.1 : ℝ) ^ 2)) * (1 / ((xy.2 : ℝ) ^ 2)) := by
    calc ∑ p ∈ O.sigma Nat.divisors, (Nat.totient p.2 : ℝ) / ((p.1 : ℝ) ^ 2)
        = ∑ p ∈ O.sigma Nat.divisors,
            ((Nat.totient (g p).1 : ℝ) / (((g p).1 : ℝ) ^ 2)) * (1 / (((g p).2 : ℝ) ^ 2)) :=
          Finset.sum_congr rfl hval
      _ = ∑ xy ∈ (O.sigma Nat.divisors).image g,
            ((Nat.totient xy.1 : ℝ) / ((xy.1 : ℝ) ^ 2)) * (1 / ((xy.2 : ℝ) ^ 2)) := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑ xy ∈ O ×ˢ Finset.Icc (1 : ℕ) X,
            ((Nat.totient xy.1 : ℝ) / ((xy.1 : ℝ) ^ 2)) * (1 / ((xy.2 : ℝ) ^ 2)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro xy hxy
            rcases Finset.mem_image.mp hxy with ⟨p, hp, rfl⟩
            exact hmaps p hp
          · intro xy _ _
            positivity
  have hprod : ∑ xy ∈ O ×ˢ Finset.Icc (1 : ℕ) X,
      ((Nat.totient xy.1 : ℝ) / ((xy.1 : ℝ) ^ 2)) * (1 / ((xy.2 : ℝ) ^ 2)) =
      (∑ d ∈ O, (Nat.totient d : ℝ) / ((d : ℝ) ^ 2)) *
        (∑ q ∈ Finset.Icc (1 : ℕ) X, (1 : ℝ) / ((q : ℝ) ^ 2)) := by
    rw [Finset.sum_product, Finset.sum_mul_sum]
  have hO_split : O = insert 1 ((Finset.Icc (3 : ℕ) X).filter Odd) := by
    ext x
    simp only [O, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    have hX1 : 1 ≤ X := Nat.one_le_pow s 2 (by norm_num)
    constructor
    · rintro ⟨⟨hx1, hxX⟩, hxodd⟩
      by_cases hx : x = 1
      · exact Or.inl hx
      · refine Or.inr ⟨⟨?_, hxX⟩, hxodd⟩
        rcases hxodd with ⟨k, hk⟩
        omega
    · rintro (rfl | ⟨⟨hx3, hxX⟩, hxodd⟩)
      · exact ⟨⟨le_rfl, hX1⟩, ⟨0, rfl⟩⟩
      · exact ⟨⟨by omega, hxX⟩, hxodd⟩
  have h1_notmem : (1 : ℕ) ∉ (Finset.Icc (3 : ℕ) X).filter Odd := by simp
  have hO_sum : ∑ d ∈ O, (Nat.totient d : ℝ) / ((d : ℝ) ^ 2) =
      1 + ∑ d ∈ (Finset.Icc (3 : ℕ) X).filter Odd, (Nat.totient d : ℝ) / ((d : ℝ) ^ 2) := by
    rw [hO_split, Finset.sum_insert h1_notmem]
    norm_num
  have hO_nonneg : 0 ≤ ∑ d ∈ O, (Nat.totient d : ℝ) / ((d : ℝ) ^ 2) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hsq : ∑ q ∈ Finset.Icc (1 : ℕ) X, (1 : ℝ) / ((q : ℝ) ^ 2) ≤ 2 := sum_inv_sq_le_two X
  have hmul_le : (∑ d ∈ O, (Nat.totient d : ℝ) / ((d : ℝ) ^ 2)) *
      (∑ q ∈ Finset.Icc (1 : ℕ) X, (1 : ℝ) / ((q : ℝ) ^ 2)) ≤
      (∑ d ∈ O, (Nat.totient d : ℝ) / ((d : ℝ) ^ 2)) * 2 :=
    mul_le_mul_of_nonneg_left hsq hO_nonneg
  linarith

private lemma card_sq_eq_two_zmod_prime_pow_le (p e : ℕ) [NeZero (p ^ e)]
    (hp : p.Prime) (hodd : p ≠ 2) :
    (Finset.univ.filter (fun t : ZMod (p ^ e) => t ^ 2 = 2)).card ≤ 2 := by
  by_cases he : e = 0
  · subst he
    have hcard : (Finset.univ : Finset (ZMod (p ^ 0))).card = 1 := by
      rw [Finset.card_univ, ZMod.card]
      norm_num
    calc (Finset.univ.filter (fun t : ZMod (p ^ 0) => t ^ 2 = 2)).card
        ≤ (Finset.univ : Finset (ZMod (p ^ 0))).card := Finset.card_filter_le _ _
      _ = 1 := hcard
      _ ≤ 2 := by omega
  · set S := Finset.univ.filter (fun t : ZMod (p ^ e) => t ^ 2 = 2)
    by_cases hne : S.Nonempty
    · rcases hne with ⟨t0, ht0⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht0
      have hsub : S ⊆ ({t0, -t0} : Finset (ZMod (p ^ e))) := by
        intro t ht
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp only [Finset.mem_insert, Finset.mem_singleton]
        set u : ZMod (p ^ e) := t - t0
        set v : ZMod (p ^ e) := t + t0
        have huv : u * v = 0 := by
          dsimp only [u, v]
          linear_combination ht - ht0
        have hdvd_mul : p ^ e ∣ u.val * v.val := by
          rw [← ZMod.natCast_eq_zero_iff]
          push_cast
          simpa using huv
        have hnot_both : ¬ (p ∣ u.val ∧ p ∣ v.val) := by
          rintro ⟨hpu, hpv⟩
          let φ : ZMod (p ^ e) →+* ZMod p := ZMod.castHom (dvd_pow_self p he) (ZMod p)
          have hφu : φ u = 0 := by
            have hu : ((u.val : ℕ) : ZMod (p ^ e)) = u := ZMod.natCast_zmod_val u
            rw [← hu, map_natCast, ZMod.natCast_eq_zero_iff]
            exact hpu
          have hφv : φ v = 0 := by
            have hv : ((v.val : ℕ) : ZMod (p ^ e)) = v := ZMod.natCast_zmod_val v
            rw [← hv, map_natCast, ZMod.natCast_eq_zero_iff]
            exact hpv
          have h2t : (2 : ZMod p) * φ t = 0 := by
            have hadd : u + v = 2 * t := by dsimp only [u, v]; ring
            have := congrArg φ hadd
            rw [map_add, hφu, hφv, zero_add, map_mul, map_ofNat] at this
            exact this.symm
          have h2ne : (2 : ZMod p) ≠ 0 := by
            intro h20
            have h2dvd : p ∣ 2 := by
              rw [← ZMod.natCast_eq_zero_iff]
              simpa using h20
            have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2dvd
            exact hodd this
          have : Fact p.Prime := ⟨hp⟩
          have hφt : φ t = 0 := (mul_eq_zero.mp h2t).resolve_left h2ne
          have h2eq0 : (2 : ZMod p) = 0 := by
            have := congrArg φ ht
            rw [map_pow, hφt, zero_pow (by norm_num), map_ofNat] at this
            exact this.symm
          exact h2ne h2eq0
        by_cases hpu : p ∣ u.val
        · have hpv : ¬ p ∣ v.val := fun h => hnot_both ⟨hpu, h⟩
          have hcop : Nat.Coprime (p ^ e) v.val :=
            (hp.coprime_iff_not_dvd.mpr hpv).pow_left e
          have hdu : p ^ e ∣ u.val := hcop.dvd_of_dvd_mul_right hdvd_mul
          have hu0 : u = 0 := by
            rw [← ZMod.natCast_zmod_val u, ZMod.natCast_eq_zero_iff]
            exact hdu
          left
          exact sub_eq_zero.mp hu0
        · have hcop : Nat.Coprime (p ^ e) u.val :=
            (hp.coprime_iff_not_dvd.mpr hpu).pow_left e
          have hdv : p ^ e ∣ v.val := hcop.dvd_of_dvd_mul_left hdvd_mul
          have hv0 : v = 0 := by
            rw [← ZMod.natCast_zmod_val v, ZMod.natCast_eq_zero_iff]
            exact hdv
          right
          exact eq_neg_of_add_eq_zero_left hv0
      calc S.card ≤ ({t0, -t0} : Finset (ZMod (p ^ e))).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp

private lemma card_sq_eq_two_zmod_le_aux :
    ∀ k b : ℕ, [NeZero b] → Odd b → b.primeFactors.card = k →
      (Finset.univ.filter (fun t : ZMod b => t ^ 2 = 2)).card ≤ 2 ^ k := by
  intro k
  induction k with
  | zero =>
    intro b _ hodd hk
    have hb0 : b ≠ 0 := NeZero.ne b
    have hb1 : b = 1 := by
      by_contra h1
      have hne : b.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
      have := hne.card_pos
      omega
    subst hb1
    have hcard : (Finset.univ : Finset (ZMod 1)).card = 1 := by
      rw [Finset.card_univ, ZMod.card]
    calc (Finset.univ.filter (fun t : ZMod 1 => t ^ 2 = 2)).card
        ≤ (Finset.univ : Finset (ZMod 1)).card := Finset.card_filter_le _ _
      _ = 1 := hcard
      _ = 2 ^ 0 := by norm_num
  | succ k ih =>
    intro b _ hodd hk
    have hb0 : b ≠ 0 := NeZero.ne b
    have hne : b.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨p, hp_mem⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpdvd : p ∣ b := Nat.dvd_of_mem_primeFactors hp_mem
    have hp_ne2 : p ≠ 2 := by
      intro h2
      subst h2
      rcases hodd with ⟨m, hm⟩
      rcases hpdvd with ⟨c, hc⟩
      omega
    set e := b.factorization p
    have he_pos : 0 < e := hp.factorization_pos_of_dvd hb0 hpdvd
    have hpe_dvd : p ^ e ∣ b := Nat.ordProj_dvd b p
    set m := b / p ^ e
    have hbm : p ^ e * m = b := Nat.mul_div_cancel' hpe_dvd
    have hm0 : m ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hbm
      exact hb0 hbm.symm
    have hmdvd : m ∣ b := ⟨p ^ e, by rw [mul_comm, hbm]⟩
    have hmodd : Odd m := hodd.of_dvd_nat hmdvd
    have hp_not_dvd_m : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hb0
    have hcop : Nat.Coprime (p ^ e) m := (hp.coprime_iff_not_dvd.mpr hp_not_dvd_m).pow_left e
    have hpf_eq : b.primeFactors = insert p m.primeFactors := by
      rw [← hbm, Nat.primeFactors_mul (pow_ne_zero e hp.ne_zero) hm0,
        Nat.primeFactors_pow p he_pos.ne', hp.primeFactors]
      simp
    have hp_not_mem : p ∉ m.primeFactors := by
      intro hm_mem
      exact hp_not_dvd_m (Nat.dvd_of_mem_primeFactors hm_mem)
    have hmk : m.primeFactors.card = k := by
      rw [hpf_eq, Finset.card_insert_of_notMem hp_not_mem] at hk
      omega
    have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
    have : NeZero m := ⟨hm0⟩
    let eCRT : ZMod b ≃+* ZMod (p ^ e) × ZMod m :=
      (ZMod.ringEquivCongr hbm.symm).trans (ZMod.chineseRemainder hcop)
    set Sb := Finset.univ.filter (fun t : ZMod b => t ^ 2 = 2)
    set Sp := Finset.univ.filter (fun t : ZMod (p ^ e) => t ^ 2 = 2)
    set Sm := Finset.univ.filter (fun t : ZMod m => t ^ 2 = 2)
    have hbij : Sb.card = (Sp ×ˢ Sm).card := by
      refine Finset.card_bij (fun t _ => eCRT t) ?_ ?_ ?_
      · intro t ht
        simp only [Sb, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp only [Sp, Sm, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        have hsq := congrArg eCRT ht
        rw [map_pow, map_ofNat] at hsq
        exact ⟨congrArg Prod.fst hsq, congrArg Prod.snd hsq⟩
      · intro t1 _ t2 _ h
        exact eCRT.injective h
      · intro ab hab
        simp only [Sp, Sm, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hab
        refine ⟨eCRT.symm ab, ?_, eCRT.apply_symm_apply ab⟩
        simp only [Sb, Finset.mem_filter, Finset.mem_univ, true_and]
        apply eCRT.injective
        rw [map_pow, map_ofNat, eCRT.apply_symm_apply]
        exact Prod.ext hab.1 hab.2
    rw [hbij, Finset.card_product]
    have h1 := card_sq_eq_two_zmod_prime_pow_le p e hp hp_ne2
    have h2 := ih m hmodd hmk
    calc Sp.card * Sm.card ≤ 2 * 2 ^ k := Nat.mul_le_mul h1 h2
      _ = 2 ^ (k + 1) := by ring

private lemma card_sq_eq_two_zmod_le (b : ℕ) [NeZero b] (hb : Odd b) :
    (Finset.univ.filter (fun t : ZMod b => t ^ 2 = 2)).card ≤ 2 ^ b.primeFactors.card :=
  card_sq_eq_two_zmod_le_aux b.primeFactors.card b hb rfl

private lemma card_half_coprime_odd (x : ℕ) (hx : 3 ≤ x) (hodd : Odd x) :
    2 * ((Finset.Icc (1 : ℕ) x).filter (fun y => 2 * y < x ∧ Nat.Coprime x y)).card = x.totient := by
  set L := (Finset.Icc (1 : ℕ) x).filter (fun y => 2 * y < x ∧ Nat.Coprime x y)
  set R := (Finset.Icc (1 : ℕ) x).filter (fun y => x < 2 * y ∧ Nat.Coprime x y)
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro y hyL hyR
    simp only [L, R, Finset.mem_filter] at hyL hyR
    omega
  have hcard_eq : L.card = R.card := by
    refine Finset.card_bij (fun y _ => x - y) ?_ ?_ ?_
    · intro y hy
      simp only [L, Finset.mem_filter, Finset.mem_Icc] at hy
      simp only [R, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
      exact (Nat.coprime_self_sub_right (by omega : y ≤ x)).mpr hy.2.2
    · intro y1 hy1 y2 hy2 heq
      simp only [L, Finset.mem_filter, Finset.mem_Icc] at hy1 hy2
      omega
    · intro y hy
      simp only [R, Finset.mem_filter, Finset.mem_Icc] at hy
      have hy_lt : y < x := by
        by_contra hge
        have hyx : y = x := by omega
        have hcop_self : Nat.Coprime x x := hyx ▸ hy.2.2
        have h1 : x = 1 := by simpa using hcop_self
        omega
      refine ⟨x - y, ?_, by omega⟩
      simp only [L, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
      exact (Nat.coprime_self_sub_right (by omega : y ≤ x)).mpr hy.2.2
  have hunion : L ∪ R = (Finset.range x).filter x.Coprime := by
    ext y
    simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro (⟨⟨hy1, hyx⟩, hlt, hcop⟩ | ⟨⟨hy1, hyx⟩, hgt, hcop⟩)
      · exact ⟨by omega, hcop⟩
      · have hy_lt : y < x := by
          by_contra hge
          have heq : y = x := by omega
          have hcop_self : Nat.Coprime x x := heq ▸ hcop
          have : x = 1 := by simpa using hcop_self
          omega
        exact ⟨hy_lt, hcop⟩
    · rintro ⟨hyx, hcop⟩
      have hy0 : y ≠ 0 := by
        intro h0
        subst h0
        have : x = 1 := by simpa using hcop
        omega
      have hne : 2 * y ≠ x := by
        rcases hodd with ⟨m, hm⟩
        omega
      by_cases hlt : 2 * y < x
      · exact Or.inl ⟨⟨by omega, by omega⟩, hlt, hcop⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, by omega, hcop⟩
  have htot : ((Finset.range x).filter x.Coprime).card = x.totient :=
    (Nat.totient_eq_card_coprime x).symm
  rw [← htot, ← hunion, Finset.card_union_of_disjoint hdisj, ← hcard_eq]
  ring

private noncomputable def splitSet (M : ℕ) : Finset ℕ :=
  (Finset.Icc (1 : ℕ) M).filter
    (fun b => Odd b ∧ ∀ p ∈ b.primeFactors, p % 8 = 1 ∨ p % 8 = 7)

private noncomputable def quadSet (X : ℕ) : Finset (ℕ × ℕ) :=
  (((Finset.Icc (3 : ℕ) X).filter Odd) ×ˢ Finset.Icc (1 : ℕ) X).filter
    (fun xy => 2 * xy.2 < xy.1 ∧ Nat.Coprime xy.1 xy.2)

private def quadPhi (xy : ℕ × ℕ) : ℕ := xy.1 ^ 2 - 2 * xy.2 ^ 2

private lemma quad_maps_to (M X : ℕ) (hX2_le : X ^ 2 ≤ M) :
    ∀ xy ∈ quadSet X, quadPhi xy ∈ splitSet M := by
  intro ⟨x, y⟩ hxy
  simp only [quadSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hxy
  rcases hxy with ⟨⟨⟨⟨hx3, hxX⟩, hxodd⟩, ⟨hy1, hyX⟩⟩, h2yx, hcop⟩
  have h2y2_lt : 2 * y ^ 2 < x ^ 2 := by nlinarith
  have hb_pos : 1 ≤ x ^ 2 - 2 * y ^ 2 := by omega
  have hb_le : x ^ 2 - 2 * y ^ 2 ≤ M := by
    have : x ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hxX 2
    omega
  have hb_odd : Odd (x ^ 2 - 2 * y ^ 2) := by
    rcases hxodd with ⟨k, hk⟩
    have hsq : x ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by rw [hk]; ring
    refine ⟨2 * k ^ 2 + 2 * k - y ^ 2, ?_⟩
    omega
  simp only [splitSet, quadPhi, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨hb_pos, hb_le⟩, hb_odd, ?_⟩
  intro p hp_mem
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hpdvd : p ∣ x ^ 2 - 2 * y ^ 2 := Nat.dvd_of_mem_primeFactors hp_mem
  have hp_ne2 : p ≠ 2 := by
    intro h2
    subst h2
    rcases hb_odd with ⟨m, hm⟩
    rcases hpdvd with ⟨c, hc⟩
    omega
  have hp_not_dvd_y : ¬ p ∣ y := by
    intro hpy
    have hpy2 : p ∣ 2 * y ^ 2 := dvd_mul_of_dvd_right (dvd_pow hpy (by norm_num)) 2
    have hpx2 : p ∣ x ^ 2 := by
      have hadd : x ^ 2 = (x ^ 2 - 2 * y ^ 2) + 2 * y ^ 2 := by omega
      rw [hadd]
      exact dvd_add hpdvd hpy2
    have hpx : p ∣ x := hp.dvd_of_dvd_pow hpx2
    have : p ∣ Nat.gcd x y := Nat.dvd_gcd hpx hpy
    rw [hcop.gcd_eq_one] at this
    exact hp.not_dvd_one this
  have : Fact p.Prime := ⟨hp⟩
  have hy_ne : (y : ZMod p) ≠ 0 := by
    intro h0
    exact hp_not_dvd_y ((ZMod.natCast_eq_zero_iff y p).mp h0)
  have hsq_eq : (x : ZMod p) ^ 2 = 2 * (y : ZMod p) ^ 2 := by
    have hadd : x ^ 2 = (x ^ 2 - 2 * y ^ 2) + 2 * y ^ 2 := by omega
    have hcast : ((x ^ 2 : ℕ) : ZMod p) =
        (((x ^ 2 - 2 * y ^ 2) + 2 * y ^ 2 : ℕ) : ZMod p) :=
      congrArg (Nat.cast : ℕ → ZMod p) hadd
    rw [Nat.cast_add] at hcast
    have h0 : (((x ^ 2 - 2 * y ^ 2 : ℕ) : ZMod p)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr hpdvd
    rw [h0, zero_add] at hcast
    push_cast at hcast
    exact hcast
  have hissq : IsSquare (2 : ZMod p) := by
    refine ⟨(x : ZMod p) * (y : ZMod p)⁻¹, ?_⟩
    field_simp [hy_ne]
    linear_combination -hsq_eq
  exact (ZMod.exists_sq_eq_two_iff hp_ne2).mp hissq

private lemma quad_fiber_card_le (X b : ℕ) (hb1 : 1 ≤ b) (hbodd : Odd b) :
    ((quadSet X).filter (fun xy => quadPhi xy = b)).card ≤ 2 ^ b.primeFactors.card := by
  have : NeZero b := ⟨by omega⟩
  have hcop_y : ∀ xy ∈ (quadSet X).filter (fun xy => quadPhi xy = b), Nat.Coprime xy.2 b := by
    intro ⟨x, y⟩ hxy
    rcases Finset.mem_filter.mp hxy with ⟨hxyQ, hbeq⟩
    dsimp only [quadPhi] at hbeq
    simp only [quadSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hxyQ
    rcases hxyQ with ⟨_, h2yx, hcop⟩
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpy : p ∣ y := dvd_trans hpdvd (Nat.gcd_dvd_left y b)
    have hpb : p ∣ b := dvd_trans hpdvd (Nat.gcd_dvd_right y b)
    have hadd : x ^ 2 = b + 2 * y ^ 2 := by
      have : 2 * y ^ 2 < x ^ 2 := by nlinarith
      omega
    have hpx2 : p ∣ x ^ 2 := by
      rw [hadd]
      exact dvd_add hpb (dvd_mul_of_dvd_right (dvd_pow hpy (by norm_num)) 2)
    have hpx : p ∣ x := hp.dvd_of_dvd_pow hpx2
    have hpg : p ∣ Nat.gcd x y := Nat.dvd_gcd hpx hpy
    rw [hcop.gcd_eq_one] at hpg
    exact hp.not_dvd_one hpg
  let ψ : (xy : ℕ × ℕ) → xy ∈ (quadSet X).filter (fun xy => quadPhi xy = b) → ZMod b :=
    fun xy hxy => (xy.1 : ZMod b) * (((ZMod.unitOfCoprime xy.2 (hcop_y xy hxy))⁻¹ : (ZMod b)ˣ) : ZMod b)
  have hcard_le : ((quadSet X).filter (fun xy => quadPhi xy = b)).card ≤
      (Finset.univ.filter (fun t : ZMod b => t ^ 2 = 2)).card := by
    refine Finset.card_le_card_of_injOn
      (fun xy => if h : xy ∈ (quadSet X).filter (fun xy => quadPhi xy = b) then ψ xy h else 0) ?_ ?_
    · intro ⟨x, y⟩ hxy
      rw [Finset.mem_coe] at hxy ⊢
      dsimp only
      rw [dif_pos hxy]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [ψ]
      have hxy' := hxy
      rcases Finset.mem_filter.mp hxy' with ⟨hxyQ, hbeq⟩
      dsimp only [quadPhi] at hbeq
      simp only [quadSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hxyQ
      rcases hxyQ with ⟨_, h2yx, _⟩
      have hadd : x ^ 2 = b + 2 * y ^ 2 := by
        have : 2 * y ^ 2 < x ^ 2 := by nlinarith
        omega
      set u : (ZMod b)ˣ := ZMod.unitOfCoprime y (hcop_y (x, y) hxy)
      have hu_val : (u : ZMod b) = (y : ZMod b) := ZMod.coe_unitOfCoprime y _
      have hsq : ((x : ZMod b) ^ 2) = 2 * (u : ZMod b) ^ 2 := by
        rw [hu_val]
        have hcast : ((x ^ 2 : ℕ) : ZMod b) = ((b + 2 * y ^ 2 : ℕ) : ZMod b) :=
          congrArg (Nat.cast : ℕ → ZMod b) hadd
        push_cast at hcast
        simpa using hcast
      calc ((x : ZMod b) * ((u⁻¹ : (ZMod b)ˣ) : ZMod b)) ^ 2
          = (x : ZMod b) ^ 2 * (((u⁻¹ : (ZMod b)ˣ) : ZMod b) ^ 2) := by ring
        _ = 2 * ((u : ZMod b) * ((u⁻¹ : (ZMod b)ˣ) : ZMod b)) ^ 2 := by rw [hsq]; ring
        _ = 2 := by
            have : (u : ZMod b) * ((u⁻¹ : (ZMod b)ˣ) : ZMod b) = 1 := by
              exact_mod_cast Units.mul_inv u
            rw [this]
            ring
    · intro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
      rw [Finset.mem_coe] at h1 h2
      simp only [dif_pos h1, dif_pos h2, ψ] at heq
      set u1 : (ZMod b)ˣ := ZMod.unitOfCoprime y1 (hcop_y (x1, y1) h1)
      set u2 : (ZMod b)ˣ := ZMod.unitOfCoprime y2 (hcop_y (x2, y2) h2)
      have hmul_eq : (x1 : ZMod b) * (y2 : ZMod b) = (x2 : ZMod b) * (y1 : ZMod b) := by
        have h1' : (u1 : ZMod b) * ((u1⁻¹ : (ZMod b)ˣ) : ZMod b) = 1 := by
          exact_mod_cast Units.mul_inv u1
        have h2' : (u2 : ZMod b) * ((u2⁻¹ : (ZMod b)ˣ) : ZMod b) = 1 := by
          exact_mod_cast Units.mul_inv u2
        have hu1 : (u1 : ZMod b) = (y1 : ZMod b) := ZMod.coe_unitOfCoprime y1 _
        have hu2 : (u2 : ZMod b) = (y2 : ZMod b) := ZMod.coe_unitOfCoprime y2 _
        rw [← hu1, ← hu2]
        have hmul := congrArg (fun z => z * ((u1 : ZMod b) * (u2 : ZMod b))) heq
        calc (x1 : ZMod b) * (u2 : ZMod b)
            = ((x1 : ZMod b) * ((u1⁻¹ : (ZMod b)ˣ) : ZMod b)) * ((u1 : ZMod b) * (u2 : ZMod b)) := by
                calc (x1 : ZMod b) * (u2 : ZMod b)
                    = (x1 : ZMod b) * (u2 : ZMod b) * 1 := by ring
                  _ = (x1 : ZMod b) * (u2 : ZMod b) * ((u1 : ZMod b) * ((u1⁻¹ : (ZMod b)ˣ) : ZMod b)) := by rw [h1']
                  _ = _ := by ring
          _ = ((x2 : ZMod b) * ((u2⁻¹ : (ZMod b)ˣ) : ZMod b)) * ((u1 : ZMod b) * (u2 : ZMod b)) := hmul
          _ = (x2 : ZMod b) * (u1 : ZMod b) * ((u2 : ZMod b) * ((u2⁻¹ : (ZMod b)ˣ) : ZMod b)) := by ring
          _ = (x2 : ZMod b) * (u1 : ZMod b) := by rw [h2']; ring
      rcases Finset.mem_filter.mp h1 with ⟨h1Q, hb1_eq⟩
      rcases Finset.mem_filter.mp h2 with ⟨h2Q, hb2_eq⟩
      dsimp only [quadPhi] at hb1_eq hb2_eq
      simp only [quadSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1Q h2Q
      rcases h1Q with ⟨⟨⟨⟨hx1_3, _⟩, _⟩, ⟨hy1_1, _⟩⟩, h2y1x1, hcop1⟩
      rcases h2Q with ⟨⟨⟨⟨hx2_3, _⟩, _⟩, ⟨hy2_1, _⟩⟩, h2y2x2, hcop2⟩
      have hx1_sq : x1 ^ 2 < 2 * b := by
        have : 2 * y1 ^ 2 < x1 ^ 2 := by nlinarith
        have : x1 ^ 2 = b + 2 * y1 ^ 2 := by omega
        nlinarith
      have hx2_sq : x2 ^ 2 < 2 * b := by
        have : 2 * y2 ^ 2 < x2 ^ 2 := by nlinarith
        have : x2 ^ 2 = b + 2 * y2 ^ 2 := by omega
        nlinarith
      have hx1x2 : x1 * x2 < 2 * b := by nlinarith
      have hlt1 : x1 * y2 < b := by nlinarith
      have hlt2 : x2 * y1 < b := by nlinarith
      have hmod : x1 * y2 ≡ x2 * y1 [MOD b] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        push_cast
        exact hmul_eq
      have hprod_eq : x1 * y2 = x2 * y1 := by
        rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
        exact hmod
      have hx1_dvd : x1 ∣ x2 := by
        have : x1 ∣ x2 * y1 := ⟨y2, hprod_eq.symm⟩
        exact hcop1.dvd_of_dvd_mul_right this
      have hx2_dvd : x2 ∣ x1 := by
        have : x2 ∣ x1 * y2 := ⟨y1, hprod_eq⟩
        exact hcop2.dvd_of_dvd_mul_right this
      have hx_eq : x1 = x2 := Nat.dvd_antisymm hx1_dvd hx2_dvd
      subst hx_eq
      have hy_eq : y1 = y2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < x1) hprod_eq.symm
      subst hy_eq
      rfl
  exact le_trans hcard_le (card_sq_eq_two_zmod_le b hbodd)

private lemma quad_sum_eq_tot (X : ℕ) :
    ∑ xy ∈ quadSet X, (1 : ℝ) / ((xy.1 : ℝ) ^ 2) =
      (1 / 2 : ℝ) * ∑ x ∈ (Finset.Icc (3 : ℕ) X).filter Odd, (Nat.totient x : ℝ) / ((x : ℝ) ^ 2) := by
  dsimp only [quadSet]
  rw [Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_Icc] at hx
  rw [← Finset.sum_filter]
  have hfilt : (Finset.Icc (1 : ℕ) X).filter (fun y => 2 * y < x ∧ Nat.Coprime x y) =
      (Finset.Icc (1 : ℕ) x).filter (fun y => 2 * y < x ∧ Nat.Coprime x y) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hfilt]
  dsimp only
  rw [Finset.sum_const, nsmul_eq_mul]
  set C := ((Finset.Icc (1 : ℕ) x).filter (fun y => 2 * y < x ∧ Nat.Coprime x y)).card
  have hcard : 2 * C = x.totient := by
    dsimp only [C]
    convert card_half_coprime_odd x hx.1.1 hx.2
  have hcardR : 2 * (C : ℝ) = (Nat.totient x : ℝ) := by exact_mod_cast hcard
  calc (C : ℝ) * (1 / (x : ℝ) ^ 2)
      = (1 / 2 : ℝ) * ((2 * (C : ℝ)) / (x : ℝ) ^ 2) := by ring
    _ = (1 / 2 : ℝ) * ((Nat.totient x : ℝ) / (x : ℝ) ^ 2) := by rw [hcardR]

private lemma split_sum_lower (q : ℕ) :
    ((q / 2 : ℕ) : ℝ) / 16 - 1 / 2 ≤
      ∑ b ∈ splitSet (2 ^ q), (2 : ℝ) ^ b.primeFactors.card / (b : ℝ) := by
  set M := 2 ^ q
  set s := q / 2
  set X := 2 ^ s
  have hX2_le : X ^ 2 ≤ M := by
    dsimp only [X, M, s]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmaps : ∀ xy ∈ quadSet X, quadPhi xy ∈ splitSet M := quad_maps_to M X hX2_le
  have hQ_le_B : ∑ xy ∈ quadSet X, (1 : ℝ) / ((xy.1 : ℝ) ^ 2) ≤
      ∑ b ∈ splitSet M, (2 : ℝ) ^ b.primeFactors.card / (b : ℝ) := by
    calc ∑ xy ∈ quadSet X, (1 : ℝ) / ((xy.1 : ℝ) ^ 2)
        ≤ ∑ xy ∈ quadSet X, (1 : ℝ) / ((quadPhi xy : ℝ)) := by
          apply Finset.sum_le_sum
          intro ⟨x, y⟩ hxy
          have hmem := hmaps (x, y) hxy
          simp only [splitSet, Finset.mem_filter, Finset.mem_Icc] at hmem
          have hpos : (0 : ℝ) < (quadPhi (x, y) : ℝ) := by
            exact_mod_cast (show 0 < quadPhi (x, y) by omega)
          have hle : (quadPhi (x, y) : ℝ) ≤ (x : ℝ) ^ 2 := by
            dsimp only [quadPhi]
            exact_mod_cast Nat.sub_le (x ^ 2) (2 * y ^ 2)
          exact one_div_le_one_div_of_le hpos hle
      _ = ∑ b ∈ splitSet M, ∑ xy ∈ (quadSet X).filter (fun xy => quadPhi xy = b), (1 : ℝ) / (b : ℝ) := by
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          apply Finset.sum_congr rfl
          intro b _
          apply Finset.sum_congr rfl
          intro xy hxy
          simp only [Finset.mem_filter] at hxy
          rw [hxy.2]
      _ = ∑ b ∈ splitSet M, (((quadSet X).filter (fun xy => quadPhi xy = b)).card : ℝ) / (b : ℝ) := by
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ ∑ b ∈ splitSet M, (2 : ℝ) ^ b.primeFactors.card / (b : ℝ) := by
          apply Finset.sum_le_sum
          intro b hb
          simp only [splitSet, Finset.mem_filter, Finset.mem_Icc] at hb
          have hcard : (((quadSet X).filter (fun xy => quadPhi xy = b)).card : ℝ) ≤
              (2 : ℝ) ^ b.primeFactors.card := by
            exact_mod_cast quad_fiber_card_le X b hb.1.1 hb.2.1
          exact div_le_div_of_nonneg_right hcard (by positivity)
  have hQ_eq_tot := quad_sum_eq_tot X
  have htot_low := odd_totient_sq_lower s
  linarith

private lemma geom_sum_inv_le (p E : ℕ) (hp : 2 ≤ p) :
    ∑ e ∈ Finset.Icc (1 : ℕ) E, ((p : ℝ) ^ e)⁻¹ ≤ 1 / ((p : ℝ) - 1) := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hmul : ((p : ℝ) - 1) * ∑ e ∈ Finset.Icc (1 : ℕ) E, ((p : ℝ) ^ e)⁻¹ = 1 - ((p : ℝ) ^ E)⁻¹ := by
    induction E with
    | zero => simp
    | succ E ih =>
      have hsplit : Finset.Icc (1 : ℕ) (E + 1) = insert (E + 1) (Finset.Icc (1 : ℕ) E) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnm : E + 1 ∉ Finset.Icc (1 : ℕ) E := by simp
      rw [hsplit, Finset.sum_insert hnm, mul_add, ih]
      have hp_ne : (p : ℝ) ≠ 0 := by linarith
      have hpow_ne : (p : ℝ) ^ E ≠ 0 := pow_ne_zero E hp_ne
      rw [pow_succ]
      field_simp [hp_ne, hpow_ne]
      ring
  have hle1 : 1 - ((p : ℝ) ^ E)⁻¹ ≤ 1 := by
    have : (0 : ℝ) ≤ ((p : ℝ) ^ E)⁻¹ := by positivity
    linarith
  rw [le_div_iff₀ hp1, mul_comm]
  linarith

private noncomputable def tripleWeight (p : ℕ) (t : ℕ × ℕ × ℕ) : ℝ :=
  (if t.2.1 = 0 then (1 : ℝ) else 2) * (if t.2.2 = 0 then (1 : ℝ) else 2) /
    ((p : ℝ) ^ (t.1 + t.2.1 + t.2.2))

private def allowedTriples (p E : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  if p % 8 = 1 ∨ p % 8 = 7 then
    ((Finset.Icc (0 : ℕ) E) ×ˢ (Finset.Icc (0 : ℕ) E) ×ˢ (Finset.Icc (0 : ℕ) E)).filter
      (fun t => 1 ≤ t.1 + t.2.1 + t.2.2)
  else
    (Finset.Icc (1 : ℕ) E) ×ˢ {(0 : ℕ)} ×ˢ {(0 : ℕ)}

private lemma local_factor_bound (p E : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) :
    ∑ t ∈ allowedTriples p E, tripleWeight p t ≤ gWeight p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp2 : 2 ≤ p := by omega
  by_cases hmod : p % 8 = 1 ∨ p % 8 = 7
  · have h7 : 7 ≤ p := by
      have hp_ne3 : p ≠ 3 := by intro h; subst h; omega
      have hp_ne4 : p ≠ 4 := by intro h; subst h; exact (by norm_num : ¬ Nat.Prime 4) hp
      have hp_ne5 : p ≠ 5 := by intro h; subst h; omega
      have hp_ne6 : p ≠ 6 := by intro h; subst h; exact (by norm_num : ¬ Nat.Prime 6) hp
      omega
    have hpR : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h7
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hp3 : (0 : ℝ) < (p : ℝ) - 3 := by linarith
    have hg_eq : gWeight p = (5 * (p : ℝ) - 3) / (((p : ℝ) - 1) * ((p : ℝ) - 3)) := by
      dsimp only [gWeight, fWeight]
      rw [if_pos hmod]
      have h1 : (p : ℝ) * ((p : ℝ) + 1) ≠ 0 := by nlinarith
      have h2 : ((p : ℝ) - 1) * ((p : ℝ) - 3) ≠ 0 := by nlinarith
      have hsub : 1 - (5 * (p : ℝ) - 3) / ((p : ℝ) * ((p : ℝ) + 1)) =
          (((p : ℝ) - 1) * ((p : ℝ) - 3)) / ((p : ℝ) * ((p : ℝ) + 1)) := by
        field_simp [h1]; ring
      rw [hsub]
      field_simp [h1, h2]
    dsimp only [allowedTriples]
    rw [if_pos hmod, hg_eq]
    set Box := (Finset.Icc (0 : ℕ) E) ×ˢ (Finset.Icc (0 : ℕ) E) ×ˢ (Finset.Icc (0 : ℕ) E)
    have h0mem : ((0 : ℕ), (0 : ℕ), (0 : ℕ)) ∈ Box := by
      simp [Box]
    have hfilt_eq : Box.filter (fun t => 1 ≤ t.1 + t.2.1 + t.2.2) = Box.erase (0, 0, 0) := by
      ext ⟨u, v, w⟩
      simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, Prod.mk.injEq]
      constructor
      · rintro ⟨hm, hge⟩
        refine ⟨?_, hm⟩
        rintro ⟨rfl, rfl, rfl⟩
        omega
      · rintro ⟨hne, hm⟩
        refine ⟨hm, ?_⟩
        by_contra hlt
        exact hne ⟨by omega, by omega, by omega⟩
    rw [hfilt_eq, Finset.sum_erase_eq_sub h0mem]
    have h0val : tripleWeight p (0, 0, 0) = 1 := by
      simp [tripleWeight]
    rw [h0val]
    have hbox_prod : ∑ t ∈ Box, tripleWeight p t =
        (∑ u ∈ Finset.Icc (0 : ℕ) E, ((p : ℝ) ^ u)⁻¹) *
        (∑ v ∈ Finset.Icc (0 : ℕ) E, (if v = 0 then (1 : ℝ) else 2) * ((p : ℝ) ^ v)⁻¹) *
        (∑ w ∈ Finset.Icc (0 : ℕ) E, (if w = 0 then (1 : ℝ) else 2) * ((p : ℝ) ^ w)⁻¹) := by
      dsimp only [Box]
      rw [Finset.sum_product]
      have h1 : ∑ u ∈ Finset.Icc (0 : ℕ) E,
          ∑ vw ∈ (Finset.Icc (0 : ℕ) E) ×ˢ (Finset.Icc (0 : ℕ) E), tripleWeight p (u, vw) =
          ∑ u ∈ Finset.Icc (0 : ℕ) E, ∑ v ∈ Finset.Icc (0 : ℕ) E, ∑ w ∈ Finset.Icc (0 : ℕ) E,
            (((p : ℝ) ^ u)⁻¹ * ((if v = 0 then (1 : ℝ) else 2) * ((p : ℝ) ^ v)⁻¹)) *
              ((if w = 0 then (1 : ℝ) else 2) * ((p : ℝ) ^ w)⁻¹) := by
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl
        intro v _
        apply Finset.sum_congr rfl
        intro w _
        dsimp only [tripleWeight]
        rw [pow_add, pow_add]
        field_simp [hp_pos.ne']
      rw [h1]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hbox_prod]
    have hIcc0 : Finset.Icc (0 : ℕ) E = insert 0 (Finset.Icc (1 : ℕ) E) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h0nm : (0 : ℕ) ∉ Finset.Icc (1 : ℕ) E := by simp
    have hS_u : ∑ u ∈ Finset.Icc (0 : ℕ) E, ((p : ℝ) ^ u)⁻¹ ≤ (p : ℝ) / ((p : ℝ) - 1) := by
      rw [hIcc0, Finset.sum_insert h0nm]
      have hgeom := geom_sum_inv_le p E hp2
      have heq : 1 + 1 / ((p : ℝ) - 1) = (p : ℝ) / ((p : ℝ) - 1) := by
        field_simp [hp1.ne']; ring
      simp only [pow_zero, inv_one]
      linarith
    have hS_v : ∑ v ∈ Finset.Icc (0 : ℕ) E, (if v = 0 then (1 : ℝ) else 2) * ((p : ℝ) ^ v)⁻¹ ≤
        ((p : ℝ) + 1) / ((p : ℝ) - 1) := by
      rw [hIcc0, Finset.sum_insert h0nm]
      have hsum2 : ∑ v ∈ Finset.Icc (1 : ℕ) E, (if v = 0 then (1 : ℝ) else 2) * ((p : ℝ) ^ v)⁻¹ =
          2 * ∑ v ∈ Finset.Icc (1 : ℕ) E, ((p : ℝ) ^ v)⁻¹ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v hv
        simp only [Finset.mem_Icc] at hv
        rw [if_neg (by omega)]
      rw [hsum2]
      have hgeom := geom_sum_inv_le p E hp2
      have heq : 1 + 2 * (1 / ((p : ℝ) - 1)) = ((p : ℝ) + 1) / ((p : ℝ) - 1) := by
        field_simp [hp1.ne']; ring
      simp only [ite_true, pow_zero, inv_one, mul_one]
      linarith
    have hv_nn : 0 ≤ ∑ v ∈ Finset.Icc (0 : ℕ) E, (if v = 0 then (1 : ℝ) else 2) * ((p : ℝ) ^ v)⁻¹ :=
      Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)
    have hprod_le : (∑ u ∈ Finset.Icc (0 : ℕ) E, ((p : ℝ) ^ u)⁻¹) *
        (∑ v ∈ Finset.Icc (0 : ℕ) E, (if v = 0 then (1 : ℝ) else 2) * ((p : ℝ) ^ v)⁻¹) *
        (∑ w ∈ Finset.Icc (0 : ℕ) E, (if w = 0 then (1 : ℝ) else 2) * ((p : ℝ) ^ w)⁻¹) ≤
        ((p : ℝ) / ((p : ℝ) - 1)) * (((p : ℝ) + 1) / ((p : ℝ) - 1)) *
          (((p : ℝ) + 1) / ((p : ℝ) - 1)) := by
      have h12 : (∑ u ∈ Finset.Icc (0 : ℕ) E, ((p : ℝ) ^ u)⁻¹) *
          (∑ v ∈ Finset.Icc (0 : ℕ) E, (if v = 0 then (1 : ℝ) else 2) * ((p : ℝ) ^ v)⁻¹) ≤
          ((p : ℝ) / ((p : ℝ) - 1)) * (((p : ℝ) + 1) / ((p : ℝ) - 1)) :=
        mul_le_mul hS_u hS_v hv_nn (div_nonneg hp_pos.le hp1.le)
      exact mul_le_mul h12 hS_v hv_nn (mul_nonneg (div_nonneg hp_pos.le hp1.le) (div_nonneg (by linarith) hp1.le))
    have hrat : ((p : ℝ) / ((p : ℝ) - 1)) * (((p : ℝ) + 1) / ((p : ℝ) - 1)) *
        (((p : ℝ) + 1) / ((p : ℝ) - 1)) - 1 ≤
        (5 * (p : ℝ) - 3) / (((p : ℝ) - 1) * ((p : ℝ) - 3)) := by
      rw [sub_le_iff_le_add]
      have hcomb : (5 * (p : ℝ) - 3) / (((p : ℝ) - 1) * ((p : ℝ) - 3)) + 1 =
          ((p : ℝ) ^ 2 + (p : ℝ)) / (((p : ℝ) - 1) * ((p : ℝ) - 3)) := by
        field_simp [hp1.ne', hp3.ne']; ring
      rw [hcomb]
      have hmul : ((p : ℝ) / ((p : ℝ) - 1)) * (((p : ℝ) + 1) / ((p : ℝ) - 1)) *
          (((p : ℝ) + 1) / ((p : ℝ) - 1)) =
          ((p : ℝ) * ((p : ℝ) + 1) ^ 2) / (((p : ℝ) - 1) ^ 3) := by
        field_simp [hp1.ne']
      rw [hmul, div_le_div_iff₀ (pow_pos hp1 3) (mul_pos hp1 hp3)]
      nlinarith
    linarith
  · have hg_eq : gWeight p = 1 / ((p : ℝ) - 1) := by
      dsimp only [gWeight, fWeight]
      rw [if_neg hmod]
      have hp1 : (p : ℝ) - 1 ≠ 0 := by
        have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h3
        linarith
      field_simp [hp_pos.ne', hp1]
    dsimp only [allowedTriples]
    rw [if_neg hmod, hg_eq]
    rw [Finset.sum_product]
    have hsimpl : ∑ u ∈ Finset.Icc (1 : ℕ) E,
        ∑ vw ∈ ({(0 : ℕ)} : Finset ℕ) ×ˢ {(0 : ℕ)}, tripleWeight p (u, vw) =
        ∑ u ∈ Finset.Icc (1 : ℕ) E, ((p : ℝ) ^ u)⁻¹ := by
      apply Finset.sum_congr rfl
      intro u _
      simp [tripleWeight]
    rw [hsimpl]
    exact geom_sum_inv_le p E hp2

private lemma prod_tripleWeight_eq (S : Finset ℕ) (a b1 b2 : ℕ)
    (ha : a ≠ 0) (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0)
    (hsub : (a * b1 * b2).primeFactors = S) :
    ∏ p ∈ S, tripleWeight p (a.factorization p, b1.factorization p, b2.factorization p) =
      (2 : ℝ) ^ b1.primeFactors.card * (2 : ℝ) ^ b2.primeFactors.card /
        ((a : ℝ) * (b1 : ℝ) * (b2 : ℝ)) := by
  have ha_sub : a.primeFactors ⊆ S := by
    rw [← hsub, Nat.primeFactors_mul (mul_ne_zero ha hb1) hb2, Nat.primeFactors_mul ha hb1]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  have hb1_sub : b1.primeFactors ⊆ S := by
    rw [← hsub, Nat.primeFactors_mul (mul_ne_zero ha hb1) hb2, Nat.primeFactors_mul ha hb1]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  have hb2_sub : b2.primeFactors ⊆ S := by
    rw [← hsub, Nat.primeFactors_mul (mul_ne_zero ha hb1) hb2]
    exact Finset.subset_union_right
  have hprod_ind : ∀ m : ℕ, m ≠ 0 → m.primeFactors ⊆ S →
      ∏ p ∈ S, (if m.factorization p = 0 then (1 : ℝ) else 2) = (2 : ℝ) ^ m.primeFactors.card := by
    intro m hm hmsub
    have hsplit : ∏ p ∈ S, (if m.factorization p = 0 then (1 : ℝ) else 2) =
        ∏ p ∈ m.primeFactors, (if m.factorization p = 0 then (1 : ℝ) else 2) := by
      symm
      apply Finset.prod_subset hmsub
      intro p _ hp_nm
      have : m.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
        exact hp_nm
      rw [if_pos this]
    rw [hsplit]
    have h2 : ∏ p ∈ m.primeFactors, (if m.factorization p = 0 then (1 : ℝ) else 2) =
        ∏ _p ∈ m.primeFactors, (2 : ℝ) := by
      apply Finset.prod_congr rfl
      intro p hp_m
      have : m.factorization p ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]
        exact hp_m
      rw [if_neg this]
    rw [h2, Finset.prod_const]
  have hprod_pow : ∀ m : ℕ, m ≠ 0 → m.primeFactors ⊆ S →
      ∏ p ∈ S, (p : ℝ) ^ m.factorization p = (m : ℝ) := by
    intro m hm hmsub
    have hnat : ∏ p ∈ S, p ^ m.factorization p = m := by
      have h1 : ∏ p ∈ S, p ^ m.factorization p = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
        symm
        apply Finset.prod_subset hmsub
        intro p _ hp_nm
        have : m.factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
          exact hp_nm
        rw [this, pow_zero]
      rw [h1]
      exact Nat.prod_factorization_pow_eq_self hm
    exact_mod_cast hnat
  dsimp only [tripleWeight]
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
  rw [hprod_ind b1 hb1 hb1_sub, hprod_ind b2 hb2 hb2_sub]
  have hden : ∏ p ∈ S, (p : ℝ) ^ (a.factorization p + b1.factorization p + b2.factorization p) =
      (a : ℝ) * (b1 : ℝ) * (b2 : ℝ) := by
    calc ∏ p ∈ S, (p : ℝ) ^ (a.factorization p + b1.factorization p + b2.factorization p)
        = ∏ p ∈ S, ((p : ℝ) ^ a.factorization p * (p : ℝ) ^ b1.factorization p *
            (p : ℝ) ^ b2.factorization p) := by
          apply Finset.prod_congr rfl
          intro p _
          rw [pow_add, pow_add]
      _ = (∏ p ∈ S, (p : ℝ) ^ a.factorization p) * (∏ p ∈ S, (p : ℝ) ^ b1.factorization p) *
            (∏ p ∈ S, (p : ℝ) ^ b2.factorization p) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      _ = (a : ℝ) * (b1 : ℝ) * (b2 : ℝ) := by
          rw [hprod_pow a ha ha_sub, hprod_pow b1 hb1 hb1_sub, hprod_pow b2 hb2 hb2_sub]
  rw [hden]

private lemma prod_primes_primeFactors (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  induction S using Finset.induction with
  | empty => simp
  | @insert p S hp_nm ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hprod_ne : ∏ q ∈ S, q ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      exact fun q hq => (hS' q hq).ne_zero
    rw [Finset.prod_insert hp_nm, Nat.primeFactors_mul hp.ne_zero hprod_ne, hp.primeFactors, ih hS']
    simp

private lemma triple_sum_le_sieve (L M : ℕ) (hM1 : 1 ≤ M) (hM3 : M ^ 3 ≤ L) :
    let P := (Finset.Icc (3 : ℕ) L).filter Nat.Prime
    let N := ∏ p ∈ P, p
    let A := (Finset.Icc (1 : ℕ) M).filter Odd
    let B := splitSet M
    (∑ a ∈ A, ((a : ℝ)⁻¹)) *
      (∑ b ∈ B, (2 : ℝ) ^ b.primeFactors.card / (b : ℝ)) ^ 2 ≤
      ∑ d ∈ N.divisors.filter (· ≤ L), ∏ p ∈ d.primeFactors, gWeight p := by
  intro P N A B
  let rad : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors, p
  let D := N.divisors.filter (· ≤ L)
  have hN_ne : N ≠ 0 := by
    dsimp only [N]
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    simp only [P, Finset.mem_filter] at hp
    exact hp.2.ne_zero
  have hmaps : ∀ x ∈ A ×ˢ B ×ˢ B, rad (x.1 * x.2.1 * x.2.2) ∈ D := by
    intro ⟨a, b1, b2⟩ hx
    simp only [Finset.mem_product, A, B, splitSet, Finset.mem_filter, Finset.mem_Icc] at hx
    rcases hx with ⟨⟨⟨ha1, haM⟩, haodd⟩, ⟨⟨hb1_1, hb1_M⟩, hb1_odd, _⟩, ⟨⟨hb2_1, hb2_M⟩, hb2_odd, _⟩⟩
    set n := a * b1 * b2
    have hn_pos : 0 < n := by positivity
    have hn_le : n ≤ L := by
      have : a * b1 * b2 ≤ M * M * M := Nat.mul_le_mul (Nat.mul_le_mul haM hb1_M) hb2_M
      have hM3' : M * M * M = M ^ 3 := by ring
      omega
    have hn_odd : Odd n := (haodd.mul hb1_odd).mul hb2_odd
    have hpf_sub : n.primeFactors ⊆ P := by
      intro p hp_mem
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
      have hp_le : p ≤ L := le_trans (Nat.le_of_dvd hn_pos hpdvd) hn_le
      have hp_ne2 : p ≠ 2 := by
        intro h2; subst h2
        rcases hn_odd with ⟨m, hm⟩
        rcases hpdvd with ⟨c, hc⟩
        omega
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      simp only [P, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp3, hp_le⟩, hp⟩
    have hrad_dvd_N : rad n ∣ N := Finset.prod_dvd_prod_of_subset _ _ _ hpf_sub
    have hrad_dvd_n : rad n ∣ n := Nat.prod_primeFactors_dvd n
    have hrad_le : rad n ≤ L := le_trans (Nat.le_of_dvd hn_pos hrad_dvd_n) hn_le
    simp only [D, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨hrad_dvd_N, hN_ne⟩, hrad_le⟩
  have hLHS_eq : (∑ a ∈ A, ((a : ℝ)⁻¹)) *
      (∑ b ∈ B, (2 : ℝ) ^ b.primeFactors.card / (b : ℝ)) ^ 2 =
      ∑ x ∈ A ×ˢ B ×ˢ B,
        (2 : ℝ) ^ x.2.1.primeFactors.card * (2 : ℝ) ^ x.2.2.primeFactors.card /
          ((x.1 : ℝ) * (x.2.1 : ℝ) * (x.2.2 : ℝ)) := by
    rw [sq, ← mul_assoc]
    symm
    rw [Finset.sum_product]
    have h1 : ∑ a ∈ A, ∑ bc ∈ B ×ˢ B,
        (2 : ℝ) ^ bc.1.primeFactors.card * (2 : ℝ) ^ bc.2.primeFactors.card /
          ((a : ℝ) * (bc.1 : ℝ) * (bc.2 : ℝ)) =
        ∑ a ∈ A, ∑ b1 ∈ B, ∑ b2 ∈ B,
          (((a : ℝ)⁻¹) * ((2 : ℝ) ^ b1.primeFactors.card / (b1 : ℝ))) *
            ((2 : ℝ) ^ b2.primeFactors.card / (b2 : ℝ)) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro b1 _
      apply Finset.sum_congr rfl
      intro b2 _
      ring
    rw [h1]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hLHS_eq, ← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_le_sum
  intro d hd
  simp only [D, Finset.mem_filter, Nat.mem_divisors] at hd
  rcases hd with ⟨⟨hd_dvd_N, _⟩, _⟩
  have hd_pf_sub : d.primeFactors ⊆ P := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpdvd : p ∣ N := dvd_trans (Nat.dvd_of_mem_primeFactors hp_mem) hd_dvd_N
    have hmem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hN_ne⟩
    have hN_pf : N.primeFactors = P :=
      prod_primes_primeFactors P (fun q hq => (Finset.mem_filter.mp hq).2)
    rwa [hN_pf] at hmem
  set Fd := (A ×ˢ B ×ˢ B).filter (fun x => rad (x.1 * x.2.1 * x.2.2) = d)
  let ι : ℕ × ℕ × ℕ → (p : ℕ) → p ∈ d.primeFactors → ℕ × ℕ × ℕ :=
    fun x p _ => (x.1.factorization p, x.2.1.factorization p, x.2.2.factorization p)
  have hmaps_pi : ∀ x ∈ Fd, ι x ∈ d.primeFactors.pi (fun p => allowedTriples p L) := by
    intro ⟨a, b1, b2⟩ hx
    simp only [Fd, Finset.mem_filter, Finset.mem_product, A, B, splitSet, Finset.mem_Icc] at hx
    rcases hx with ⟨⟨⟨⟨ha1, haM⟩, _⟩, ⟨⟨hb1_1, hb1_M⟩, _, hb1_mod⟩, ⟨⟨hb2_1, hb2_M⟩, _, hb2_mod⟩⟩, hrad⟩
    have ha0 : a ≠ 0 := by omega
    have hb1_0 : b1 ≠ 0 := by omega
    have hb2_0 : b2 ≠ 0 := by omega
    have hn0 : a * b1 * b2 ≠ 0 := mul_ne_zero (mul_ne_zero ha0 hb1_0) hb2_0
    have hpf_eq : (a * b1 * b2).primeFactors = d.primeFactors := by
      rw [← hrad]
      exact (prod_primes_primeFactors _ (fun q hq => Nat.prime_of_mem_primeFactors hq)).symm
    have hM_le_L : M ≤ L := by
      calc M = M ^ 1 := (pow_one M).symm
        _ ≤ M ^ 3 := Nat.pow_le_pow_right hM1 (by omega)
        _ ≤ L := hM3
    rw [Finset.mem_pi]
    intro p hp_d
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_d
    have hfact_le : ∀ m : ℕ, m ≠ 0 → m ≤ M → m.factorization p ≤ L := by
      intro m hm0 hmM
      have h1 : m.factorization p ≤ m := by
        have hlt : m.factorization p < 2 ^ m.factorization p := Nat.lt_two_pow_self
        have h2 : 2 ^ m.factorization p ≤ p ^ m.factorization p :=
          Nat.pow_le_pow_left hp.two_le _
        have h3 : p ^ m.factorization p ≤ m :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.ordProj_dvd m p)
        omega
      omega
    have hfa : a.factorization p ≤ L := hfact_le a ha0 haM
    have hfb1 : b1.factorization p ≤ L := hfact_le b1 hb1_0 hb1_M
    have hfb2 : b2.factorization p ≤ L := hfact_le b2 hb2_0 hb2_M
    have hsum_pos : 1 ≤ a.factorization p + b1.factorization p + b2.factorization p := by
      have hp_n : p ∈ (a * b1 * b2).primeFactors := hpf_eq.symm ▸ hp_d
      have hpos : 0 < (a * b1 * b2).factorization p :=
        hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp_n)
      rw [Nat.factorization_mul (mul_ne_zero ha0 hb1_0) hb2_0, Nat.factorization_mul ha0 hb1_0] at hpos
      simp only [Finsupp.coe_add, Pi.add_apply] at hpos
      omega
    dsimp only [ι, allowedTriples]
    by_cases hmod : p % 8 = 1 ∨ p % 8 = 7
    · rw [if_pos hmod]
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨Nat.zero_le _, hfa⟩, ⟨Nat.zero_le _, hfb1⟩, ⟨Nat.zero_le _, hfb2⟩⟩, hsum_pos⟩
    · rw [if_neg hmod]
      have hfb1_0 : b1.factorization p = 0 := by
        by_contra hne
        have hp_b1 : p ∈ b1.primeFactors := by
          rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hne
        exact hmod (hb1_mod p hp_b1)
      have hfb2_0 : b2.factorization p = 0 := by
        by_contra hne
        have hp_b2 : p ∈ b2.primeFactors := by
          rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hne
        exact hmod (hb2_mod p hp_b2)
      simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton]
      exact ⟨⟨by omega, hfa⟩, hfb1_0, hfb2_0⟩
  have hinj_pi : Set.InjOn ι Fd := by
    intro ⟨a1, b11, b12⟩ hx1 ⟨a2, b21, b22⟩ hx2 heq
    rw [Finset.mem_coe] at hx1 hx2
    simp only [Fd, Finset.mem_filter, Finset.mem_product, A, B, splitSet, Finset.mem_Icc] at hx1 hx2
    have hpf1 : (a1 * b11 * b12).primeFactors = d.primeFactors := by
      rw [← hx1.2]
      exact (prod_primes_primeFactors _ (fun q hq => Nat.prime_of_mem_primeFactors hq)).symm
    have hpf2 : (a2 * b21 * b22).primeFactors = d.primeFactors := by
      rw [← hx2.2]
      exact (prod_primes_primeFactors _ (fun q hq => Nat.prime_of_mem_primeFactors hq)).symm
    have hrec : ∀ (m1 m2 : ℕ), m1 ≠ 0 → m2 ≠ 0 →
        m1.primeFactors ⊆ d.primeFactors → m2.primeFactors ⊆ d.primeFactors →
        (∀ p ∈ d.primeFactors, m1.factorization p = m2.factorization p) → m1 = m2 := by
      intro m1 m2 hm1 hm2 hs1 hs2 hfeq
      have h1 : ∏ p ∈ d.primeFactors, p ^ m1.factorization p = m1 := by
        have := Finset.prod_subset hs1 (f := fun p => p ^ m1.factorization p) (fun p _ hp_nm => by
          have : m1.factorization p = 0 := by
            rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hp_nm
          rw [this, pow_zero])
        rw [← this]
        exact Nat.prod_factorization_pow_eq_self hm1
      have h2 : ∏ p ∈ d.primeFactors, p ^ m2.factorization p = m2 := by
        have := Finset.prod_subset hs2 (f := fun p => p ^ m2.factorization p) (fun p _ hp_nm => by
          have : m2.factorization p = 0 := by
            rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hp_nm
          rw [this, pow_zero])
        rw [← this]
        exact Nat.prod_factorization_pow_eq_self hm2
      rw [← h1, ← h2]
      exact Finset.prod_congr rfl (fun p hp => by rw [hfeq p hp])
    have ha1_0 : a1 ≠ 0 := by omega
    have hb11_0 : b11 ≠ 0 := by omega
    have hb12_0 : b12 ≠ 0 := by omega
    have ha2_0 : a2 ≠ 0 := by omega
    have hb21_0 : b21 ≠ 0 := by omega
    have hb22_0 : b22 ≠ 0 := by omega
    have hsub_of : ∀ (x y z : ℕ), x ≠ 0 → y ≠ 0 → z ≠ 0 → (x * y * z).primeFactors = d.primeFactors →
        x.primeFactors ⊆ d.primeFactors ∧ y.primeFactors ⊆ d.primeFactors ∧ z.primeFactors ⊆ d.primeFactors := by
      intro x y z hx hy hz hpf
      rw [← hpf, Nat.primeFactors_mul (mul_ne_zero hx hy) hz, Nat.primeFactors_mul hx hy]
      exact ⟨Finset.subset_union_left.trans Finset.subset_union_left,
        Finset.subset_union_right.trans Finset.subset_union_left,
        Finset.subset_union_right⟩
    rcases hsub_of a1 b11 b12 ha1_0 hb11_0 hb12_0 hpf1 with ⟨hs1a, hs1b1, hs1b2⟩
    rcases hsub_of a2 b21 b22 ha2_0 hb21_0 hb22_0 hpf2 with ⟨hs2a, hs2b1, hs2b2⟩
    have hpt : ∀ p (hp : p ∈ d.primeFactors),
        (a1.factorization p, b11.factorization p, b12.factorization p) =
        (a2.factorization p, b21.factorization p, b22.factorization p) := fun p hp =>
      congrFun (congrFun heq p) hp
    have ha_eq : a1 = a2 := hrec a1 a2 ha1_0 ha2_0 hs1a hs2a (fun p hp => (Prod.mk.inj (hpt p hp)).1)
    have hb1_eq : b11 = b21 := hrec b11 b21 hb11_0 hb21_0 hs1b1 hs2b1
      (fun p hp => (Prod.mk.inj (Prod.mk.inj (hpt p hp)).2).1)
    have hb2_eq : b12 = b22 := hrec b12 b22 hb12_0 hb22_0 hs1b2 hs2b2
      (fun p hp => (Prod.mk.inj (Prod.mk.inj (hpt p hp)).2).2)
    rw [ha_eq, hb1_eq, hb2_eq]
  calc ∑ x ∈ Fd,
        (2 : ℝ) ^ x.2.1.primeFactors.card * (2 : ℝ) ^ x.2.2.primeFactors.card /
          ((x.1 : ℝ) * (x.2.1 : ℝ) * (x.2.2 : ℝ))
      = ∑ x ∈ Fd, ∏ p ∈ d.primeFactors.attach, tripleWeight p.1 (ι x p.1 p.2) := by
        apply Finset.sum_congr rfl
        intro ⟨a, b1, b2⟩ hx
        simp only [Fd, Finset.mem_filter, Finset.mem_product, A, B, splitSet, Finset.mem_Icc] at hx
        have hpf : (a * b1 * b2).primeFactors = d.primeFactors := by
          rw [← hx.2]
          exact (prod_primes_primeFactors _ (fun q hq => Nat.prime_of_mem_primeFactors hq)).symm
        rw [Finset.prod_attach d.primeFactors (fun p => tripleWeight p (a.factorization p, b1.factorization p, b2.factorization p))]
        exact (prod_tripleWeight_eq d.primeFactors a b1 b2 (by omega) (by omega) (by omega) hpf).symm
    _ = ∑ φ ∈ Fd.image ι, ∏ p ∈ d.primeFactors.attach, tripleWeight p.1 (φ p.1 p.2) := by
        rw [Finset.sum_image hinj_pi]
    _ ≤ ∑ φ ∈ d.primeFactors.pi (fun p => allowedTriples p L),
          ∏ p ∈ d.primeFactors.attach, tripleWeight p.1 (φ p.1 p.2) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro φ hφ
          rcases Finset.mem_image.mp hφ with ⟨x, hx, rfl⟩
          exact hmaps_pi x hx
        · intro φ _ _
          apply Finset.prod_nonneg
          intro p _
          dsimp only [tripleWeight]
          split_ifs <;> positivity
    _ = ∏ p ∈ d.primeFactors, ∑ t ∈ allowedTriples p L, tripleWeight p t := by
        symm
        exact Finset.prod_sum d.primeFactors (fun p => allowedTriples p L) (fun p t => tripleWeight p t)
    _ ≤ ∏ p ∈ d.primeFactors, gWeight p := by
        apply Finset.prod_le_prod
        · intro p _
          apply Finset.sum_nonneg
          intro t _
          dsimp only [tripleWeight]
          split_ifs <;> positivity
        · intro p hp
          have hpP := hd_pf_sub hp
          simp only [P, Finset.mem_filter, Finset.mem_Icc] at hpP
          exact local_factor_bound p L hpP.2 hpP.1.1

private lemma final_algebra (B k r q s S : ℝ)
    (hB_eq : B = 4 * (32 : ℝ) ^ 2 * (10 * r) * (20 * r) ^ 2)
    (hr : 0 ≤ r) (hk : 0 ≤ k) (hq : 0 ≤ q)
    (hkq : k + 1 ≤ 10 * r * q) (hks : k + 1 ≤ 20 * r * s)
    (hS : (q / 4) * (s / 32) ^ 2 ≤ S) :
    (k + 1) ^ 3 ≤ B * S := by
  have hB_nn : 0 ≤ B := by rw [hB_eq]; positivity
  have hcube : (k + 1) ^ 3 ≤ B * ((q / 4) * (s / 32) ^ 2) := by
    have hk1 : 0 ≤ k + 1 := by linarith
    have h2 : (k + 1) ^ 2 ≤ (20 * r * s) ^ 2 := pow_le_pow_left₀ hk1 hks 2
    have h3 : (k + 1) * (k + 1) ^ 2 ≤ (10 * r * q) * (20 * r * s) ^ 2 :=
      mul_le_mul hkq h2 (by positivity) (by positivity)
    calc (k + 1) ^ 3 = (k + 1) * (k + 1) ^ 2 := by ring
      _ ≤ (10 * r * q) * (20 * r * s) ^ 2 := h3
      _ = B * ((q / 4) * (s / 32) ^ 2) := by rw [hB_eq]; ring
  exact le_trans hcube (mul_le_mul_of_nonneg_left hS hB_nn)

theorem main_proof :
    ∀ r : ℕ, 2 ≤ r → ∃ (B : ℝ) (K : ℕ), 0 ≤ B ∧ ∀ k : ℕ, K ≤ k →
      let L : ℕ := 2 ^ (k / r)
      let P := (Finset.Icc 3 L).filter Nat.Prime
      let N := ∏ p ∈ P, p
      let f := fun p : ℕ => if p % 8 = 1 ∨ p % 8 = 7 then (5 * (p : ℝ) - 3) / (p * (p + 1 : ℝ)) else (p : ℝ)⁻¹
      (((k : ℝ) + 1) ^ 3 ≤ B * ∑ d ∈ N.divisors.filter (· ≤ L),
        ∏ p ∈ d.primeFactors, f p / (1 - f p)) := by
  intro r hr
  refine ⟨4 * (32 : ℝ) ^ 2 * (10 * (r : ℝ)) * (20 * (r : ℝ)) ^ 2, 200 * r, by positivity, ?_⟩
  intro k hk
  dsimp only
  set L : ℕ := 2 ^ (k / r)
  set P := (Finset.Icc (3 : ℕ) L).filter Nat.Prime
  set N := ∏ p ∈ P, p
  set q : ℕ := (k / r) / 3
  set s : ℕ := q / 2
  set M : ℕ := 2 ^ q
  have hM1 : 1 ≤ M := Nat.one_le_pow q 2 (by norm_num)
  have hM3 : M ^ 3 ≤ L := by
    dsimp only [M, L, q]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hs16 : 16 ≤ s := by
    have hkr : 200 ≤ k / r := (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr (by omega)
    omega
  have hk_le_q : (k : ℝ) + 1 ≤ 10 * (r : ℝ) * (q : ℝ) := by
    have h1 : k + 1 ≤ 10 * r * q := by
      have hdiv : k < r * (k / r + 1) := by
        have := Nat.div_add_mod k r
        have := Nat.mod_lt k (by omega : 0 < r)
        nlinarith
      have hq_ge : 66 ≤ q := by
        have hkr : 200 ≤ k / r := (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr (by omega)
        omega
      have hkr_le : k / r ≤ 3 * q + 2 := by omega
      nlinarith
    exact_mod_cast h1
  have hk_le_s : (k : ℝ) + 1 ≤ 20 * (r : ℝ) * (s : ℝ) := by
    have h1 : k + 1 ≤ 20 * r * s := by
      have hdiv : k < r * (k / r + 1) := by
        have := Nat.div_add_mod k r
        have := Nat.mod_lt k (by omega : 0 < r)
        nlinarith
      have hkr_le : k / r ≤ 6 * s + 5 := by omega
      nlinarith
    exact_mod_cast h1
  set S1 := ∑ a ∈ (Finset.Icc (1 : ℕ) M).filter Odd, ((a : ℝ)⁻¹)
  set S2 := ∑ b ∈ splitSet M,
    (2 : ℝ) ^ b.primeFactors.card / (b : ℝ)
  have hS1 : (q : ℝ) / 4 ≤ S1 := odd_harmonic_dyadic q
  have hS2_raw : (s : ℝ) / 16 - 1 / 2 ≤ S2 := split_sum_lower q
  have hS2 : (s : ℝ) / 32 ≤ S2 := by
    have hsR : (16 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs16
    linarith
  have hS2_sq : ((s : ℝ) / 32) ^ 2 ≤ S2 ^ 2 :=
    pow_le_pow_left₀ (by positivity) hS2 2
  have hS12 : ((q : ℝ) / 4) * ((s : ℝ) / 32) ^ 2 ≤ S1 * S2 ^ 2 :=
    mul_le_mul hS1 hS2_sq (by positivity) (by linarith [show (0 : ℝ) ≤ (q : ℝ) / 4 by positivity])
  have hmain := triple_sum_le_sieve L M hM1 hM3
  have hchain : ((q : ℝ) / 4) * ((s : ℝ) / 32) ^ 2 ≤
      ∑ d ∈ N.divisors.filter (· ≤ L), ∏ p ∈ d.primeFactors, gWeight p :=
    le_trans hS12 hmain
  have hfinal := final_algebra
    (4 * (32 : ℝ) ^ 2 * (10 * (r : ℝ)) * (20 * (r : ℝ)) ^ 2)
    (k : ℝ) (r : ℝ) (q : ℝ) (s : ℝ)
    (∑ d ∈ N.divisors.filter (· ≤ L), ∏ p ∈ d.primeFactors, gWeight p)
    rfl (by positivity) (by positivity) (by positivity)
    hk_le_q hk_le_s hchain
  exact hfinal

end Erdos913H2Proof

theorem OMA.solution : OMA.R_Erdos913_erdos_913_variants_infinite_many_8p_sq_add_one_primes_R1_H2_R1_H2_R1_H2_R1.H2 := by
  exact Erdos913H2Proof.main_proof
