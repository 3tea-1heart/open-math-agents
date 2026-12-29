import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1
import Mathlib

/-!
Self-contained proof of `ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2.H1.R1.H2.R1.H2` (lower share bound `49 * |s(j)| ≤ 99 * |T(j)|` for midpoint bit `1`) via elementary analytic number theory:
1. Harmonic sum and divisor-square bound `∑_{n ≤ X} τ(n)^2 ≤ X (1 + log X)^3`.
2. Chebyshev dyadic prime count lower bound `2^j ≤ 4 (j + 1) |s(j)|` via Erdős's central binomial argument.
3. Fejér kernel majorant on `[1/2, 1)` reducing the bit share to `499999` exponential sums modulo `Q = 2^(j/2 + 1)`.
4. Vaughan's identity (`U = V = 2^(j/3)`) with Type I and dyadic Type II exponential sum bounds and Abel summation.
-/

namespace OMA_BitHalf

open Finset BigOperators

/- Section 1: Harmonic sum and divisor-square sum -/

private lemma sum_inv_Icc_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Icc 1 N, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hmem : k + 1 ∉ Icc 1 k := by simp
    have hsplit : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext m; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, sum_insert hmem]
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hratio_pos : (0 : ℝ) < (k : ℝ) / ((k + 1 : ℕ) : ℝ) := div_pos hkpos hk1pos
    have hlog := Real.log_le_sub_one_of_pos hratio_pos
    rw [Real.log_div hkpos.ne' hk1pos.ne'] at hlog
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have heq : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp
        ring
      linarith
    linarith

private lemma sum_divisors_sq_le (X : ℕ) (hX : 1 ≤ X) :
    ∑ n ∈ Icc 1 X, ((n.divisors.card : ℝ) ^ 2) ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 3 := by
  let S := Icc 1 X
  let Q := ((S ×ˢ S) ×ˢ (S ×ˢ S)).filter
    (fun q => q.1.1 * q.1.2 * q.2.1 * q.2.2 ≤ X)
  have hcard_le : ∑ n ∈ S, n.divisors.card ^ 2 ≤ Q.card := by
    let T := S.sigma (fun n => n.divisors ×ˢ n.divisors)
    have hT_card : T.card = ∑ n ∈ S, n.divisors.card ^ 2 := by
      simp [T, card_sigma, sq]
    rw [← hT_card]
    let φ : Sigma (fun _ : ℕ => ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) := fun x =>
      let n := x.1
      let a := x.2.1
      let b := x.2.2
      let g := Nat.gcd a b
      ((g, a / g), (b / g, n / Nat.lcm a b))
    refine card_le_card_of_injOn φ ?_ ?_
    · intro x hx
      rcases x with ⟨n, ⟨a, b⟩⟩
      simp only [mem_coe, T, mem_sigma, mem_product, Nat.mem_divisors] at hx
      obtain ⟨hnS, ⟨han, hn0⟩, ⟨hbn, _⟩⟩ := hx
      have hn1 : 1 ≤ n := (mem_Icc.mp hnS).1
      have hnX : n ≤ X := (mem_Icc.mp hnS).2
      have ha0 : 0 < a := Nat.pos_of_dvd_of_pos han (by omega)
      have hb0 : 0 < b := Nat.pos_of_dvd_of_pos hbn (by omega)
      have hg0 : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha0
      have hga : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
      have hgb : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
      have hlcm_dvd : Nat.lcm a b ∣ n := Nat.lcm_dvd han hbn
      have hlcm_pos : 0 < Nat.lcm a b := Nat.lcm_pos ha0 hb0
      have hprod_lcm : Nat.gcd a b * (a / Nat.gcd a b) * (b / Nat.gcd a b) = Nat.lcm a b := by
        have h1 : Nat.gcd a b * (a / Nat.gcd a b) = a := Nat.mul_div_cancel' hga
        have h2 : Nat.gcd a b * (b / Nat.gcd a b) = b := Nat.mul_div_cancel' hgb
        have h3 := Nat.gcd_mul_lcm a b
        nlinarith
      have hprod_n : Nat.gcd a b * (a / Nat.gcd a b) * (b / Nat.gcd a b) * (n / Nat.lcm a b) = n := by
        rw [hprod_lcm, Nat.mul_div_cancel' hlcm_dvd]
      have ha_le : a ≤ X := le_trans (Nat.le_of_dvd (by omega) han) hnX
      have hb_le : b ≤ X := le_trans (Nat.le_of_dvd (by omega) hbn) hnX
      have h1 : 1 ≤ Nat.gcd a b ∧ Nat.gcd a b ≤ X :=
        ⟨hg0, le_trans (Nat.le_of_dvd ha0 hga) ha_le⟩
      have h2 : 1 ≤ a / Nat.gcd a b ∧ a / Nat.gcd a b ≤ X := by
        have hpos : 0 < a / Nat.gcd a b := Nat.div_pos (Nat.le_of_dvd ha0 hga) hg0
        exact ⟨hpos, le_trans (Nat.div_le_self a _) ha_le⟩
      have h3 : 1 ≤ b / Nat.gcd a b ∧ b / Nat.gcd a b ≤ X := by
        have hpos : 0 < b / Nat.gcd a b := Nat.div_pos (Nat.le_of_dvd hb0 hgb) hg0
        exact ⟨hpos, le_trans (Nat.div_le_self b _) hb_le⟩
      have h4 : 1 ≤ n / Nat.lcm a b ∧ n / Nat.lcm a b ≤ X := by
        have hpos : 0 < n / Nat.lcm a b := Nat.div_pos (Nat.le_of_dvd (by omega) hlcm_dvd) hlcm_pos
        exact ⟨hpos, le_trans (Nat.div_le_self n _) hnX⟩
      simp only [mem_coe, Q, mem_filter, mem_product, S, mem_Icc, φ]
      refine ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ?_⟩
      omega
    · intro x hx y hy hxy
      rcases x with ⟨n1, ⟨a1, b1⟩⟩
      rcases y with ⟨n2, ⟨a2, b2⟩⟩
      simp only [mem_coe, T, mem_sigma, mem_product, Nat.mem_divisors] at hx hy
      obtain ⟨hn1S, ⟨ha1n, hn10⟩, ⟨hb1n, _⟩⟩ := hx
      obtain ⟨hn2S, ⟨ha2n, hn20⟩, ⟨hb2n, _⟩⟩ := hy
      have hn1_pos : 0 < n1 := by have := (mem_Icc.mp hn1S).1; omega
      have hn2_pos : 0 < n2 := by have := (mem_Icc.mp hn2S).1; omega
      have ha1_pos : 0 < a1 := Nat.pos_of_dvd_of_pos ha1n hn1_pos
      have hb1_pos : 0 < b1 := Nat.pos_of_dvd_of_pos hb1n hn1_pos
      have ha2_pos : 0 < a2 := Nat.pos_of_dvd_of_pos ha2n hn2_pos
      have hb2_pos : 0 < b2 := Nat.pos_of_dvd_of_pos hb2n hn2_pos
      simp only [φ, Prod.mk.injEq] at hxy
      obtain ⟨⟨hg, hda⟩, ⟨hdb, hdq⟩⟩ := hxy
      have ha_eq : a1 = a2 := by
        calc a1 = Nat.gcd a1 b1 * (a1 / Nat.gcd a1 b1) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
          _ = Nat.gcd a2 b2 * (a2 / Nat.gcd a2 b2) := by rw [hda, hg]
          _ = a2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have hb_eq : b1 = b2 := by
        calc b1 = Nat.gcd a1 b1 * (b1 / Nat.gcd a1 b1) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
          _ = Nat.gcd a2 b2 * (b2 / Nat.gcd a2 b2) := by rw [hdb, hg]
          _ = b2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
      have hn_eq : n1 = n2 := by
        calc n1 = Nat.lcm a1 b1 * (n1 / Nat.lcm a1 b1) := (Nat.mul_div_cancel' (Nat.lcm_dvd ha1n hb1n)).symm
          _ = Nat.lcm a2 b2 * (n2 / Nat.lcm a2 b2) := by rw [hdq, ha_eq, hb_eq]
          _ = n2 := Nat.mul_div_cancel' (Nat.lcm_dvd ha2n hb2n)
      subst ha_eq; subst hb_eq; subst hn_eq; rfl
  have hQ_real : (Q.card : ℝ) ≤ (X : ℝ) * (∑ m ∈ S, (1 : ℝ) / (m : ℝ)) ^ 3 := by
    have hQ_eq : Q.card = ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, (S.filter (fun d => a * b * c * d ≤ X)).card := by
      simp only [Q, card_filter, sum_product]
    rw [hQ_eq]
    push_cast
    have hinner : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
        ((S.filter (fun d => a * b * c * d ≤ X)).card : ℝ) ≤
          (X : ℝ) / ((a : ℝ) * (b : ℝ) * (c : ℝ)) := by
      intro a ha b hb c hc
      have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
      have hb1 : 1 ≤ b := (mem_Icc.mp hb).1
      have hc1 : 1 ≤ c := (mem_Icc.mp hc).1
      have habc_pos : 0 < a * b * c := by positivity
      have hsub : S.filter (fun d => a * b * c * d ≤ X) ⊆ Icc 1 (X / (a * b * c)) := by
        intro d hd
        rw [mem_filter, mem_Icc] at hd
        rw [mem_Icc]
        exact ⟨hd.1.1, (Nat.le_div_iff_mul_le habc_pos).mpr (by linarith [hd.2])⟩
      have hcle : (S.filter (fun d => a * b * c * d ≤ X)).card ≤ X / (a * b * c) := by
        calc (S.filter (fun d => a * b * c * d ≤ X)).card
            ≤ (Icc 1 (X / (a * b * c))).card := card_le_card hsub
          _ = X / (a * b * c) := by simp
      have hdiv_real : ((X / (a * b * c) : ℕ) : ℝ) ≤ (X : ℝ) / ((a : ℝ) * (b : ℝ) * (c : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hmul : X / (a * b * c) * (a * b * c) ≤ X := Nat.div_mul_le_self X (a * b * c)
        exact_mod_cast hmul
      exact le_trans (by exact_mod_cast hcle) hdiv_real
    calc ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ((S.filter (fun d => a * b * c * d ≤ X)).card : ℝ)
        ≤ ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, (X : ℝ) / ((a : ℝ) * (b : ℝ) * (c : ℝ)) := by
          refine sum_le_sum fun a ha => sum_le_sum fun b hb => sum_le_sum fun c hc =>
            hinner a ha b hb c hc
      _ = (X : ℝ) * (∑ m ∈ S, (1 : ℝ) / (m : ℝ)) ^ 3 := by
          rw [pow_three]
          simp only [sum_mul, mul_sum]
          refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
          ring
  have hsum_cast : ∑ n ∈ S, ((n.divisors.card : ℝ) ^ 2) = ((∑ n ∈ S, n.divisors.card ^ 2 : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hsum_cast]
  have hinv := sum_inv_Icc_le X hX
  have hinv_nn : 0 ≤ ∑ m ∈ S, (1 : ℝ) / (m : ℝ) := sum_nonneg fun m _ => by positivity
  calc ((∑ n ∈ S, n.divisors.card ^ 2 : ℕ) : ℝ)
      ≤ (Q.card : ℝ) := by exact_mod_cast hcard_le
    _ ≤ (X : ℝ) * (∑ m ∈ S, (1 : ℝ) / (m : ℝ)) ^ 3 := hQ_real
    _ ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 3 := by
        gcongr

/- Section 2: Elementary Chebyshev dyadic prime lower bound -/

private lemma prod_primes_dvd_of_dvd {s : Finset ℕ} {M : ℕ}
    (hprime : ∀ p ∈ s, p.Prime) (hdvd : ∀ p ∈ s, p ∣ M) :
    (∏ p ∈ s, p) ∣ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p t hp ih =>
    rw [prod_insert hp]
    have hpP : p.Prime := hprime p (mem_insert_self p t)
    have h1 : p ∣ M := hdvd p (mem_insert_self p t)
    have h2 : (∏ q ∈ t, q) ∣ M := ih (fun q hq => hprime q (mem_insert_of_mem hq))
      (fun q hq => hdvd q (mem_insert_of_mem hq))
    have hcop : Nat.Coprime p (∏ q ∈ t, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqP : q.Prime := hprime q (mem_insert_of_mem hq)
      exact (Nat.coprime_primes hpP hqP).mpr (fun heq => hp (heq ▸ hq))
    exact hcop.mul_dvd_of_dvd_of_dvd h1 h2

private lemma primorial_le_four_pow : ∀ n : ℕ, ∏ p ∈ (n + 1).primesBelow, p ≤ 4 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | 2 =>
      have h3 : (3 : ℕ).primesBelow = {2} := by decide
      rw [h3]; norm_num
    | k + 3 =>
      by_cases heven : Even (k + 3)
      · obtain ⟨m, hm⟩ := heven
        have hnotp : ¬ Nat.Prime (k + 3) := by
          intro hp
          have h2dvd : 2 ∣ k + 3 := ⟨m, by omega⟩
          rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h | h <;> omega
        have hsub : (k + 4).primesBelow = (k + 3).primesBelow := by
          ext p
          simp only [Nat.mem_primesBelow]
          constructor
          · rintro ⟨hlt, hp⟩
            refine ⟨?_, hp⟩
            by_contra hge
            have heq : p = k + 3 := by omega
            exact hnotp (heq ▸ hp)
          · rintro ⟨hlt, hp⟩; exact ⟨by omega, hp⟩
        rw [hsub]
        calc ∏ p ∈ (k + 3).primesBelow, p ≤ 4 ^ (k + 2) := ih (k + 2) (by omega)
          _ ≤ 4 ^ (k + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      · have hodd : (k + 3) % 2 = 1 := by
          rw [Nat.even_iff] at heven; omega
        set m := (k + 3) / 2
        have hkm : k + 3 = 2 * m + 1 := by omega
        have hm1 : 1 ≤ m := by omega
        have hsplit : (2 * m + 2).primesBelow =
            (m + 2).primesBelow ∪ ((2 * m + 2).primesBelow \ (m + 2).primesBelow) := by
          ext p; simp only [mem_union, mem_sdiff, Nat.mem_primesBelow]
          constructor
          · intro ⟨hlt, hp⟩; by_cases h : p < m + 2
            · exact Or.inl ⟨h, hp⟩
            · exact Or.inr ⟨⟨hlt, hp⟩, fun h' => h h'.1⟩
          · rintro (⟨hlt, hp⟩ | ⟨⟨hlt, hp⟩, _⟩)
            · exact ⟨by omega, hp⟩
            · exact ⟨hlt, hp⟩
        have hdisj : Disjoint (m + 2).primesBelow ((2 * m + 2).primesBelow \ (m + 2).primesBelow) :=
          disjoint_sdiff
        have hdvd_choose :
            (∏ p ∈ (2 * m + 2).primesBelow \ (m + 2).primesBelow, p) ∣ Nat.choose (2 * m + 1) m := by
          refine prod_primes_dvd_of_dvd ?_ ?_
          · intro p hp
            exact (Nat.mem_primesBelow.mp (mem_sdiff.mp hp).1).2
          · intro p hp
            rw [mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesBelow] at hp
            obtain ⟨⟨hlt, hpP⟩, hnot⟩ := hp
            have hgt : m + 1 < p := by by_contra hle; exact hnot ⟨by omega, hpP⟩
            have hmul := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m + 1 by omega)
            have hsubeq : 2 * m + 1 - m = m + 1 := by omega
            rw [hsubeq] at hmul
            have hdvd_fac : p ∣ (2 * m + 1).factorial := hpP.dvd_factorial.mpr (by omega)
            rw [← hmul] at hdvd_fac
            have hndvd1 : ¬ p ∣ m.factorial := by
              rw [hpP.dvd_factorial]; omega
            have hndvd2 : ¬ p ∣ (m + 1).factorial := by
              rw [hpP.dvd_factorial]; omega
            rcases hpP.dvd_mul.mp hdvd_fac with h1 | h2
            · rcases hpP.dvd_mul.mp h1 with hc | hf
              · exact hc
              · exact absurd hf hndvd1
            · exact absurd h2 hndvd2
        have hchoose_pos : 0 < Nat.choose (2 * m + 1) m :=
          Nat.choose_pos (by omega)
        have hchoose_le : Nat.choose (2 * m + 1) m ≤ 4 ^ m := by
          have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
            have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
            have hsubeq : 2 * m + 1 - m = m + 1 := by omega
            rwa [hsubeq] at this
          have hsum := Nat.sum_range_choose (2 * m + 1)
          have hsub2 : ({m, m + 1} : Finset ℕ) ⊆ range (2 * m + 2) := by
            intro x hx; simp only [mem_insert, mem_singleton, mem_range] at hx ⊢; omega
          have hle2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => Nat.choose (2 * m + 1) k) hsub2 (fun _ _ _ => Nat.zero_le _)
          rw [sum_pair (by omega : m ≠ m + 1), hsym, hsum] at hle2
          have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
            rw [pow_succ, pow_mul]; norm_num; ring
          omega
        have hprod2_le : ∏ p ∈ (2 * m + 2).primesBelow \ (m + 2).primesBelow, p ≤ 4 ^ m :=
          le_trans (Nat.le_of_dvd hchoose_pos hdvd_choose) hchoose_le
        have hprod1_le : ∏ p ∈ (m + 2).primesBelow, p ≤ 4 ^ (m + 1) :=
          ih (m + 1) (by omega)
        rw [hkm, show 2 * m + 1 + 1 = 2 * m + 2 by omega, hsplit, prod_union hdisj]
        calc (∏ p ∈ (m + 2).primesBelow, p) * (∏ p ∈ (2 * m + 2).primesBelow \ (m + 2).primesBelow, p)
            ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul hprod1_le hprod2_le
          _ = 4 ^ (2 * m + 1) := by rw [← pow_add]; congr 1; omega

private lemma factorization_choose_two_mul_zero {n p : ℕ} (hn : 5 ≤ n) (hp : p.Prime)
    (hle : p ≤ n) (hgt : 2 * n < 3 * p) :
    (Nat.choose (2 * n) n).factorization p = 0 := by
  have hp2 : 2 * n < p ^ 2 := by
    have : 9 * (2 * n) < 9 * p ^ 2 := by nlinarith
    nlinarith
  have hlog : Nat.log p (2 * n) < 2 := Nat.log_lt_of_lt_pow (by omega) hp2
  rw [Nat.factorization_choose hp (by omega : n ≤ 2 * n) hlog]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi
  simp only [mem_Ico] at hi
  have hi1 : i = 1 := by omega
  subst hi1
  rw [pow_one, show 2 * n - n = n by omega]
  have hlt2p : n < 2 * p := by omega
  have hmod : n % p = n - p := by
    have hdm := Nat.div_add_mod n p
    have hdiv : n / p = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [hdiv, mul_one] at hdm
    omega
  have hmod2 : (2 * n) % p = 2 * n - 2 * p := by
    have hdm := Nat.div_add_mod (2 * n) p
    have hdiv : (2 * n) / p = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [hdiv] at hdm
    omega
  try rw [hmod]
  try rw [hmod2]
  omega

private lemma dyadic_primes_lower :
    ∃ J : ℕ, ∀ j ≥ J,
      (2 ^ j : ℝ) ≤ 4 * ((j + 1 : ℕ) : ℝ) *
        (((2 * 2 ^ j).primesBelow \ (2 ^ j).primesBelow).card : ℝ) := by
  refine ⟨40, fun j hj => ?_⟩
  set n := 2 ^ j
  have hn5 : 5 ≤ n := by
    have : 2 ^ 3 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hn_pos : 0 < n := by omega
  set M := Nat.choose (2 * n) n
  have hM_pos : 0 < M := Nat.choose_pos (by omega)
  have hM_lower : 4 ^ n ≤ (2 * n + 1) * M := by
    have hsum := Nat.sum_range_choose (2 * n)
    have hle : ∑ k ∈ range (2 * n + 1), Nat.choose (2 * n) k ≤ (2 * n + 1) * M := by
      calc ∑ k ∈ range (2 * n + 1), Nat.choose (2 * n) k
          ≤ ∑ _k ∈ range (2 * n + 1), M := by
            refine sum_le_sum fun k _ => ?_
            simpa [M, Nat.mul_div_cancel_left n (by norm_num : 0 < 2)] using
              Nat.choose_le_middle k (2 * n)
        _ = (2 * n + 1) * M := by simp
    have h4 : 4 ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
    omega
  have hfac := Nat.prod_factorization_pow_eq_self hM_pos.ne'
  set S1 := M.primeFactors.filter (fun p => p ≤ Nat.sqrt (2 * n))
  set S2 := M.primeFactors.filter (fun p => Nat.sqrt (2 * n) < p ∧ p ≤ n)
  set S3 := M.primeFactors.filter (fun p => n < p)
  have hM_eq : M = (∏ p ∈ S1, p ^ M.factorization p) *
      (∏ p ∈ S2, p ^ M.factorization p) * (∏ p ∈ S3, p ^ M.factorization p) := by
    have h12 : Disjoint S1 S2 := by
      rw [disjoint_filter]; intro p _ h1 h2; omega
    have h123 : Disjoint (S1 ∪ S2) S3 := by
      rw [disjoint_left]; intro p hp h3
      simp only [mem_union, S1, S2, S3, mem_filter] at hp h3
      rcases hp with ⟨_, h1⟩ | ⟨_, _, h2⟩
      · have : Nat.sqrt (2 * n) ≤ n := by
          by_contra hlt
          have h1 : n + 1 ≤ Nat.sqrt (2 * n) := by omega
          have h2 : Nat.sqrt (2 * n) * Nat.sqrt (2 * n) ≤ 2 * n := Nat.sqrt_le (2 * n)
          nlinarith
        omega
      · omega
    have hunion : S1 ∪ S2 ∪ S3 = M.primeFactors := by
      ext p; simp only [mem_union, S1, S2, S3, mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases h1 : p ≤ Nat.sqrt (2 * n)
        · exact Or.inl (Or.inl ⟨h, h1⟩)
        · by_cases h2 : p ≤ n
          · exact Or.inl (Or.inr ⟨h, by omega, h2⟩)
          · exact Or.inr ⟨h, by omega⟩
    rw [← prod_union h12, ← prod_union h123, hunion]
    simpa [Finsupp.prod, Nat.support_factorization] using hfac.symm
  have hS1 : ∏ p ∈ S1, p ^ M.factorization p ≤ (2 * n) ^ (Nat.sqrt (2 * n) + 1) := by
    have hcard : S1.card ≤ Nat.sqrt (2 * n) + 1 := by
      calc S1.card ≤ (range (Nat.sqrt (2 * n) + 1)).card := by
            refine card_le_card fun p hp => ?_
            rw [mem_range]
            exact Nat.lt_succ_of_le (mem_filter.mp hp).2
        _ = Nat.sqrt (2 * n) + 1 := card_range _
    calc ∏ p ∈ S1, p ^ M.factorization p
        ≤ ∏ _p ∈ S1, (2 * n) := by
          refine prod_le_prod' fun p _ => Nat.pow_factorization_choose_le (by omega)
      _ = (2 * n) ^ S1.card := by simp
      _ ≤ (2 * n) ^ (Nat.sqrt (2 * n) + 1) := Nat.pow_le_pow_right (by omega) hcard
  have hS2 : ∏ p ∈ S2, p ^ M.factorization p ≤ 4 ^ (2 * n / 3) := by
    have hsub : S2 ⊆ (2 * n / 3 + 1).primesBelow := by
      intro p hp
      rw [mem_filter, Nat.mem_primeFactors] at hp
      obtain ⟨⟨hpP, hdvd, _⟩, _, hle⟩ := hp
      rw [Nat.mem_primesBelow]
      refine ⟨?_, hpP⟩
      by_contra hge
      have hgt : 2 * n < 3 * p := by omega
      have hz := factorization_choose_two_mul_zero hn5 hpP hle hgt
      have hne : M.factorization p ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]
        exact Nat.mem_primeFactors.mpr ⟨hpP, hdvd, hM_pos.ne'⟩
      exact hne hz
    have he1 : ∀ p ∈ S2, p ^ M.factorization p ≤ p := by
      intro p hp
      rw [mem_filter, Nat.mem_primeFactors] at hp
      have hsq : 2 * n < p ^ 2 := by
        have := Nat.lt_succ_sqrt (2 * n)
        have hgt : Nat.sqrt (2 * n) < p := hp.2.1
        have hle' : Nat.sqrt (2 * n) + 1 ≤ p := hgt
        have hsq1 : 2 * n < (Nat.sqrt (2 * n) + 1) ^ 2 := by
          have := Nat.lt_succ_sqrt (2 * n)
          nlinarith
        nlinarith
      have hpow_le : p ^ M.factorization p ≤ 2 * n := Nat.pow_factorization_choose_le (by omega)
      have hfac_lt : M.factorization p < 2 := by
        by_contra hge
        have : p ^ 2 ≤ p ^ M.factorization p := Nat.pow_le_pow_right hp.1.1.pos (by omega)
        omega
      have hfac_le : M.factorization p ≤ 1 := by omega
      calc p ^ M.factorization p ≤ p ^ 1 := Nat.pow_le_pow_right hp.1.1.pos hfac_le
        _ = p := pow_one p
    calc ∏ p ∈ S2, p ^ M.factorization p
        ≤ ∏ p ∈ S2, p := prod_le_prod' he1
      _ ≤ ∏ p ∈ (2 * n / 3 + 1).primesBelow, p := by
          refine prod_le_prod_of_subset_of_one_le' hsub fun p hp _ => ?_
          exact (Nat.mem_primesBelow.mp hp).2.one_le
      _ ≤ 4 ^ (2 * n / 3) := primorial_le_four_pow (2 * n / 3)
  have hS3 : ∏ p ∈ S3, p ^ M.factorization p ≤
      (2 * n) ^ (((2 * n).primesBelow \ n.primesBelow).card) := by
    have hsub : S3 ⊆ (2 * n).primesBelow \ n.primesBelow := by
      intro p hp
      rw [mem_filter, Nat.mem_primeFactors] at hp
      obtain ⟨⟨hpP, hdvd, _⟩, hgt⟩ := hp
      have hp_le : p ≤ 2 * n := by
        have hfac_dvd : p ∣ (2 * n).factorial :=
          dvd_trans hdvd (by
            have hmul := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
            exact ⟨n.factorial * (2 * n - n).factorial, by rw [← mul_assoc]; exact hmul.symm⟩)
        exact hpP.dvd_factorial.mp hfac_dvd
      have hp_ne : p ≠ 2 * n := by
        intro heq
        have h2dvd : 2 ∣ p := ⟨n, heq⟩
        rcases hpP.eq_one_or_self_of_dvd 2 h2dvd with h | h <;> omega
      rw [mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesBelow]
      exact ⟨⟨by omega, hpP⟩, fun h => by omega⟩
    calc ∏ p ∈ S3, p ^ M.factorization p
        ≤ ∏ _p ∈ S3, (2 * n) := prod_le_prod' fun p _ => Nat.pow_factorization_choose_le (by omega)
      _ = (2 * n) ^ S3.card := by simp
      _ ≤ (2 * n) ^ (((2 * n).primesBelow \ n.primesBelow).card) :=
          Nat.pow_le_pow_right (by omega) (card_le_card hsub)
  have hcomb : 4 ^ n ≤ (2 * n + 1) * ((2 * n) ^ (Nat.sqrt (2 * n) + 1) * 4 ^ (2 * n / 3) *
      (2 * n) ^ (((2 * n).primesBelow \ n.primesBelow).card)) := by
    calc 4 ^ n ≤ (2 * n + 1) * M := hM_lower
      _ = (2 * n + 1) * ((∏ p ∈ S1, p ^ M.factorization p) *
            (∏ p ∈ S2, p ^ M.factorization p) * (∏ p ∈ S3, p ^ M.factorization p)) :=
          congrArg ((2 * n + 1) * ·) hM_eq
      _ ≤ (2 * n + 1) * ((2 * n) ^ (Nat.sqrt (2 * n) + 1) * 4 ^ (2 * n / 3) *
            (2 * n) ^ (((2 * n).primesBelow \ n.primesBelow).card)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hS1 hS2) hS3)
  have hsub_pow : 4 ^ (n - 2 * n / 3) * 4 ^ (2 * n / 3) = 4 ^ n := by
    have hle : 2 * n / 3 ≤ n := by omega
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hcancel : 4 ^ (n - 2 * n / 3) ≤
      (2 * n + 1) * (2 * n) ^ (Nat.sqrt (2 * n) + 1 + ((2 * n).primesBelow \ n.primesBelow).card) := by
    have h4pos : 0 < 4 ^ (2 * n / 3) := by positivity
    have hrew : (2 * n + 1) * ((2 * n) ^ (Nat.sqrt (2 * n) + 1) * 4 ^ (2 * n / 3) *
        (2 * n) ^ (((2 * n).primesBelow \ n.primesBelow).card)) =
        ((2 * n + 1) * (2 * n) ^ (Nat.sqrt (2 * n) + 1 + ((2 * n).primesBelow \ n.primesBelow).card)) *
          4 ^ (2 * n / 3) := by
      rw [pow_add]; ring
    rw [← hsub_pow, hrew] at hcomb
    exact Nat.le_of_mul_le_mul_right hcomb h4pos
  have h2n : 2 * n = 2 ^ (j + 1) := by dsimp only [n]; rw [pow_succ']
  have h2n1 : 2 * n + 1 ≤ 2 ^ (j + 2) := by
    have h2 : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by rw [pow_succ']
    have h1 : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
    omega
  have hpow2 : 2 ^ (2 * (n - 2 * n / 3)) ≤
      2 ^ (j + 2 + (j + 1) * (Nat.sqrt (2 * n) + 1 + ((2 * n).primesBelow \ n.primesBelow).card)) := by
    calc 2 ^ (2 * (n - 2 * n / 3)) = 4 ^ (n - 2 * n / 3) := by rw [pow_mul]; norm_num
      _ ≤ (2 * n + 1) * (2 * n) ^ (Nat.sqrt (2 * n) + 1 + ((2 * n).primesBelow \ n.primesBelow).card) := hcancel
      _ ≤ 2 ^ (j + 2) * (2 ^ (j + 1)) ^ (Nat.sqrt (2 * n) + 1 + ((2 * n).primesBelow \ n.primesBelow).card) := by
          have hbase : (2 * n) ^ (Nat.sqrt (2 * n) + 1 + ((2 * n).primesBelow \ n.primesBelow).card) =
              (2 ^ (j + 1)) ^ (Nat.sqrt (2 * n) + 1 + ((2 * n).primesBelow \ n.primesBelow).card) := by rw [h2n]
          rw [← hbase]
          exact Nat.mul_le_mul_right _ h2n1
      _ = 2 ^ (j + 2 + (j + 1) * (Nat.sqrt (2 * n) + 1 + ((2 * n).primesBelow \ n.primesBelow).card)) := by
          rw [← pow_mul, ← pow_add]
  have hexp : 2 * (n - 2 * n / 3) ≤
      j + 2 + (j + 1) * (Nat.sqrt (2 * n) + 1 + ((2 * n).primesBelow \ n.primesBelow).card) :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow2
  have hsqrt_le : Nat.sqrt (2 * n) ≤ 2 ^ (j / 2 + 1) := by
    by_contra hlt
    have h1 : 2 ^ (j / 2 + 1) + 1 ≤ Nat.sqrt (2 * n) := by omega
    have h2 : Nat.sqrt (2 * n) * Nat.sqrt (2 * n) ≤ 2 * n := Nat.sqrt_le (2 * n)
    have h3 : 2 * n ≤ 2 ^ (j / 2 + 1) * 2 ^ (j / 2 + 1) := by
      rw [h2n, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h12 : (2 ^ (j / 2 + 1) + 1) * (2 ^ (j / 2 + 1) + 1) ≤ Nat.sqrt (2 * n) * Nat.sqrt (2 * n) :=
      Nat.mul_le_mul h1 h1
    have hsq : (2 ^ (j / 2 + 1) + 1) * (2 ^ (j / 2 + 1) + 1) =
        2 ^ (j / 2 + 1) * 2 ^ (j / 2 + 1) + 2 * 2 ^ (j / 2 + 1) + 1 := by ring
    omega
  have hj_pow : 6 * (j + 1) * (2 ^ (j / 2 + 1) + 1) + 6 * (j + 2) ≤ 2 ^ j := by
    have hpow_lin : ∀ k ≥ 20, 12 * (2 * k + 3) ≤ 2 ^ (k - 2) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have : m + 1 - 2 = (m - 2) + 1 := by omega
        rw [this, pow_succ]
        omega
    have hk20 : 20 ≤ j / 2 := by omega
    have hlin := hpow_lin (j / 2) hk20
    have hmul := Nat.mul_le_mul_right (2 ^ (j / 2 + 2)) hlin
    have hpow_sum : 2 ^ (j / 2 - 2) * 2 ^ (j / 2 + 2) ≤ 2 ^ j := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hj2 : j ≤ 2 * (j / 2) + 1 := by omega
    have h2ge : 2 ^ (j / 2 + 2) = 2 * 2 ^ (j / 2 + 1) := by rw [pow_succ']
    have h1le : 1 ≤ 2 ^ (j / 2 + 1) := Nat.one_le_two_pow
    have hstep1 : 6 * (j + 1) * (2 ^ (j / 2 + 1) + 1) + 6 * (j + 2) ≤
        12 * (2 * (j / 2) + 3) * 2 ^ (j / 2 + 2) := by nlinarith
    exact le_trans hstep1 (le_trans hmul hpow_sum)
  have hnat_final : 2 ^ j ≤ 4 * (j + 1) * ((2 * 2 ^ j).primesBelow \ (2 ^ j).primesBelow).card := by
    have hsub_ge : 3 * (n - 2 * n / 3) ≥ n := by omega
    have hsqrt_bound : 6 * (j + 1) * (Nat.sqrt (2 * n) + 1) + 6 * (j + 2) ≤ n := by
      calc 6 * (j + 1) * (Nat.sqrt (2 * n) + 1) + 6 * (j + 2)
          ≤ 6 * (j + 1) * (2 ^ (j / 2 + 1) + 1) + 6 * (j + 2) := by gcongr
        _ ≤ n := hj_pow
    have hmul6 : 6 * (2 * (n - 2 * n / 3)) ≤
        6 * (j + 2) + 6 * (j + 1) * (Nat.sqrt (2 * n) + 1) +
        6 * (j + 1) * ((2 * n).primesBelow \ n.primesBelow).card := by
      have := Nat.mul_le_mul_left 6 hexp
      linarith
    dsimp only [n] at hsub_ge hsqrt_bound hmul6
    linarith
  exact_mod_cast hnat_final

/- Section 3: Exponential kernel, distToInt, geometric sums, Fejér majorant -/

private noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

private lemma e_zero : e 0 = 1 := by simp [e]

private lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma e_neg (x : ℝ) : e (-x) = starRingEnd ℂ (e x) := by
  simp only [e]
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

private lemma norm_e (x : ℝ) : ‖e x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma e_add_int (x : ℝ) (m : ℤ) : e (x + (m : ℝ)) = e x := by
  rw [e_add]
  have hm : e (m : ℝ) = 1 := by
    simp only [e]
    have h : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [h, Complex.exp_int_mul_two_pi_mul_I]
  rw [hm, mul_one]

private lemma e_fract (x : ℝ) : e x = e (Int.fract x) := by
  have hx : x = Int.fract x + (⌊x⌋ : ℝ) := by rw [Int.fract]; ring
  conv_lhs => rw [hx]
  exact e_add_int (Int.fract x) ⌊x⌋

private noncomputable def distToInt (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

private lemma distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x :=
  le_min (Int.fract_nonneg x) (by linarith [Int.fract_lt_one x])

private lemma distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := by
  unfold distToInt
  by_cases h : Int.fract x ≤ 1 / 2
  · exact le_trans (min_le_left _ _) h
  · exact le_trans (min_le_right _ _) (by linarith)

private lemma distToInt_add_int (x : ℝ) (m : ℤ) : distToInt (x + (m : ℝ)) = distToInt x := by
  simp [distToInt, Int.fract_add_intCast]

private lemma distToInt_neg (x : ℝ) : distToInt (-x) = distToInt x := by
  unfold distToInt
  by_cases h : Int.fract x = 0
  · have hneg : Int.fract (-x) = 0 := by
      rw [Int.fract_eq_zero_iff] at h ⊢
      obtain ⟨m, hm⟩ := h
      exact ⟨-m, by push_cast; linarith⟩
    rw [h, hneg]
  · rw [Int.fract_neg h, sub_sub_cancel, min_comm]

private lemma distToInt_of_Icc {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    distToInt x = min x (1 - x) := by
  unfold distToInt
  rw [Int.fract_eq_self.mpr ⟨h0, h1⟩]

private lemma norm_e_sub_one_ge (x : ℝ) : 4 * distToInt x ≤ ‖e x - 1‖ := by
  rw [e_fract x]
  set t := Int.fract x
  have ht0 : 0 ≤ t := Int.fract_nonneg x
  have ht1 : t < 1 := Int.fract_lt_one x
  have hfact : e t - 1 = e (t / 2) * (e (t / 2) - e (-(t / 2))) := by
    rw [mul_sub, ← e_add, ← e_add, add_halves, add_neg_cancel, e_zero]
  have hdiff : e (t / 2) - e (-(t / 2)) = (2 * Real.sin (Real.pi * t) : ℝ) * Complex.I := by
    simp only [e]
    have h1 : (((2 * Real.pi * (t / 2) : ℝ) : ℂ) * Complex.I) = ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : (((2 * Real.pi * (-(t / 2)) : ℝ) : ℂ) * Complex.I) = ((-(Real.pi * t) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hnorm : ‖e t - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
    rw [hfact, norm_mul, norm_e, one_mul, hdiff, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hnorm]
  have hsin_nn : 0 ≤ Real.sin (Real.pi * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  rw [abs_of_nonneg hsin_nn]
  unfold distToInt
  by_cases hhalf : t ≤ 1 / 2
  · have hmin : min t (1 - t) = t := min_eq_left (by linarith)
    rw [hmin]
    have hsin := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * t)
      (by nlinarith [Real.pi_pos] : Real.pi * t ≤ Real.pi / 2)
    have hpi : 2 / Real.pi * (Real.pi * t) = 2 * t := by field_simp [Real.pi_ne_zero]
    linarith
  · have hmin : min t (1 - t) = 1 - t := min_eq_right (by linarith)
    rw [hmin]
    have hsym : Real.sin (Real.pi * t) = Real.sin (Real.pi * (1 - t)) := by
      rw [show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring, Real.sin_pi_sub]
    rw [hsym]
    have hsin := Real.mul_le_sin (by nlinarith [Real.pi_pos] : 0 ≤ Real.pi * (1 - t))
      (by nlinarith [Real.pi_pos] : Real.pi * (1 - t) ≤ Real.pi / 2)
    have hpi : 2 / Real.pi * (Real.pi * (1 - t)) = 2 * (1 - t) := by field_simp [Real.pi_ne_zero]
    linarith

private lemma norm_sum_e_Ico_le_card (α : ℝ) (M N : ℕ) :
    ‖∑ n ∈ Ico M N, e (α * (n : ℝ))‖ ≤ ((N - M : ℕ) : ℝ) := by
  calc ‖∑ n ∈ Ico M N, e (α * (n : ℝ))‖
      ≤ ∑ n ∈ Ico M N, ‖e (α * (n : ℝ))‖ := norm_sum_le _ _
    _ = ((N - M : ℕ) : ℝ) := by simp [norm_e]

private lemma norm_sum_e_Ico_le_inv (α : ℝ) (hα : 0 < distToInt α) (M N : ℕ) :
    ‖∑ n ∈ Ico M N, e (α * (n : ℝ))‖ ≤ 1 / (2 * distToInt α) := by
  by_cases hMN : N ≤ M
  · rw [Ico_eq_empty_of_le hMN, sum_empty, norm_zero]; positivity
  · have hlt : M < N := by omega
    have htel : (e α - 1) * ∑ n ∈ Ico M N, e (α * (n : ℝ)) = e (α * (N : ℝ)) - e (α * (M : ℝ)) := by
      rw [mul_sum]
      have hterm : ∀ n : ℕ, (e α - 1) * e (α * (n : ℝ)) =
          e (α * ((n + 1 : ℕ) : ℝ)) - e (α * (n : ℝ)) := by
        intro n
        rw [sub_mul, one_mul, ← e_add]
        congr 2; push_cast; ring
      simp_rw [hterm]
      exact Finset.sum_Ico_sub (fun k => e (α * (k : ℝ))) hlt.le
    have hden : 4 * distToInt α ≤ ‖e α - 1‖ := norm_e_sub_one_ge α
    have hden_pos : 0 < ‖e α - 1‖ := by linarith
    have hnum : ‖e (α * (N : ℝ)) - e (α * (M : ℝ))‖ ≤ 2 := by
      calc ‖e (α * (N : ℝ)) - e (α * (M : ℝ))‖
          ≤ ‖e (α * (N : ℝ))‖ + ‖e (α * (M : ℝ))‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_e, norm_e]; norm_num
    have hmul_le : (4 * distToInt α) * ‖∑ n ∈ Ico M N, e (α * (n : ℝ))‖ ≤ 2 := by
      calc (4 * distToInt α) * ‖∑ n ∈ Ico M N, e (α * (n : ℝ))‖
          ≤ ‖e α - 1‖ * ‖∑ n ∈ Ico M N, e (α * (n : ℝ))‖ :=
            mul_le_mul_of_nonneg_right hden (norm_nonneg _)
        _ = ‖(e α - 1) * ∑ n ∈ Ico M N, e (α * (n : ℝ))‖ := (norm_mul _ _).symm
        _ = ‖e (α * (N : ℝ)) - e (α * (M : ℝ))‖ := by rw [htel]
        _ ≤ 2 := hnum
    rw [le_div_iff₀ (by positivity : 0 < 2 * distToInt α)]
    linarith

private noncomputable def fejerK (K : ℕ) (t : ℝ) : ℝ :=
  (1 / (K : ℝ)) * ‖∑ r ∈ range K, e ((r : ℝ) * t)‖ ^ 2

private lemma fejerK_nonneg (K : ℕ) (t : ℝ) : 0 ≤ fejerK K t := by
  unfold fejerK; positivity

private lemma fejerK_add_int (K : ℕ) (t : ℝ) (m : ℤ) : fejerK K (t + (m : ℝ)) = fejerK K t := by
  unfold fejerK
  refine congrArg (fun z : ℂ => (1 / (K : ℝ)) * ‖z‖ ^ 2) (sum_congr rfl fun r _ => ?_)
  rw [mul_add, show (r : ℝ) * (m : ℝ) = ((r * m : ℤ) : ℝ) by push_cast; ring, e_add_int]

private lemma fejerK_le_inv (K : ℕ) (hK : 1 ≤ K) {t : ℝ} (ht : 0 < distToInt t) :
    fejerK K t ≤ 1 / (4 * (K : ℝ) * distToInt t ^ 2) := by
  unfold fejerK
  have hsum : ‖∑ r ∈ range K, e ((r : ℝ) * t)‖ ≤ 1 / (2 * distToInt t) := by
    have heq : ∑ r ∈ range K, e ((r : ℝ) * t) = ∑ r ∈ Ico 0 K, e (t * (r : ℝ)) := by
      rw [Nat.Ico_zero_eq_range]
      refine sum_congr rfl fun r _ => by rw [mul_comm]
    rw [heq]
    exact norm_sum_e_Ico_le_inv t ht 0 K
  have hsq : ‖∑ r ∈ range K, e ((r : ℝ) * t)‖ ^ 2 ≤ (1 / (2 * distToInt t)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hsum 2
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  calc (1 / (K : ℝ)) * ‖∑ r ∈ range K, e ((r : ℝ) * t)‖ ^ 2
      ≤ (1 / (K : ℝ)) * (1 / (2 * distToInt t)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 1 / (4 * (K : ℝ) * distToInt t ^ 2) := by ring

private lemma fejerK_fourier (K : ℕ) (hK : 1 ≤ K) (t : ℝ) :
    ((fejerK K t : ℝ) : ℂ) =
      ∑ h ∈ Ioo (-(K : ℤ)) (K : ℤ),
        (((1 - (|h| : ℝ) / (K : ℝ) : ℝ) : ℂ)) * e ((h : ℝ) * t) := by
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hnorm_sq : ((‖∑ r ∈ range K, e ((r : ℝ) * t)‖ ^ 2 : ℝ) : ℂ) =
      ∑ r ∈ range K, ∑ s ∈ range K, e ((((r : ℤ) - (s : ℤ) : ℤ) : ℝ) * t) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [← e_neg, ← e_add]
    congr 1; push_cast; ring
  have hgroup : ∑ r ∈ range K, ∑ s ∈ range K, e ((((r : ℤ) - (s : ℤ) : ℤ) : ℝ) * t) =
      ∑ h ∈ Ioo (-(K : ℤ)) (K : ℤ), (((K : ℝ) - (|h| : ℝ) : ℝ) : ℂ) * e ((h : ℝ) * t) := by
    rw [← sum_product']
    have hmap : ∀ p ∈ range K ×ˢ range K, (p.1 : ℤ) - (p.2 : ℤ) ∈ Ioo (-(K : ℤ)) (K : ℤ) := by
      intro p hp
      rw [mem_product, mem_range, mem_range] at hp
      rw [mem_Ioo]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine sum_congr rfl fun h hh => ?_
    rw [mem_Ioo] at hh
    have hcongr : ∑ p ∈ (range K ×ˢ range K).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h),
        e ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * t) =
        ((((range K ×ˢ range K).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).card : ℕ) : ℂ) *
          e ((h : ℝ) * t) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
    rw [hcongr]
    congr 1
    have hcard : ((range K ×ˢ range K).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).card =
        K - h.natAbs := by
      by_cases h0 : 0 ≤ h
      · set d := h.toNat
        have hd : (d : ℤ) = h := Int.toNat_of_nonneg h0
        have hd_abs : h.natAbs = d := by omega
        rw [hd_abs]
        have hbij : ((range K ×ˢ range K).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).card =
            (range (K - d)).card := by
          refine card_bij (fun p _ => p.2) ?_ ?_ ?_
          · intro p hp
            rw [mem_filter, mem_product, mem_range, mem_range] at hp
            rw [mem_range]; omega
          · intro p1 hp1 p2 hp2 heq
            rw [mem_filter] at hp1 hp2
            ext
            · omega
            · exact heq
          · intro s hs
            rw [mem_range] at hs
            refine ⟨(s + d, s), ?_, rfl⟩
            rw [mem_filter, mem_product, mem_range, mem_range]
            exact ⟨⟨by omega, by omega⟩, by omega⟩
        rw [hbij, card_range]
      · set d := (-h).toNat
        have hd : (d : ℤ) = -h := Int.toNat_of_nonneg (by omega)
        have hd_abs : h.natAbs = d := by omega
        rw [hd_abs]
        have hbij : ((range K ×ˢ range K).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).card =
            (range (K - d)).card := by
          refine card_bij (fun p _ => p.1) ?_ ?_ ?_
          · intro p hp
            rw [mem_filter, mem_product, mem_range, mem_range] at hp
            rw [mem_range]; omega
          · intro p1 hp1 p2 hp2 heq
            rw [mem_filter] at hp1 hp2
            ext
            · exact heq
            · omega
          · intro r hr
            rw [mem_range] at hr
            refine ⟨(r, r + d), ?_, rfl⟩
            rw [mem_filter, mem_product, mem_range, mem_range]
            exact ⟨⟨by omega, by omega⟩, by omega⟩
        rw [hbij, card_range]
    rw [hcard]
    have hleK : h.natAbs ≤ K := by omega
    have hcast : ((K - h.natAbs : ℕ) : ℝ) = (K : ℝ) - (|h| : ℝ) := by
      rw [Nat.cast_sub hleK]
      congr 1
      rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
    exact_mod_cast hcast
  simp only [fejerK, Complex.ofReal_mul, hnorm_sq, hgroup, mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [← mul_assoc]
  congr 1
  have hK0C : (K : ℂ) ≠ 0 := by exact_mod_cast hK0
  push_cast
  field_simp [hK0C]

private lemma fejerK_continuous (K : ℕ) : Continuous (fejerK K) := by
  unfold fejerK e
  fun_prop

private lemma integral_e_int_unit (h : ℤ) (hh : h ≠ 0) :
    ∫ u in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), e ((h : ℝ) * u) = 0 := by
  set c : ℂ := ((2 * Real.pi * (h : ℝ) : ℝ) : ℂ) * Complex.I
  have hc : c ≠ 0 := by
    simp only [c, ne_eq, mul_eq_zero, Complex.ofReal_eq_zero, Complex.I_ne_zero, or_false]
    have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh
    rintro ((h2 | hpi) | hh0)
    · norm_num at h2
    · exact Real.pi_ne_zero hpi
    · exact hh' hh0
  have hderiv : ∀ u ∈ Set.uIcc (-(1 / 2) : ℝ) (1 / 2),
      HasDerivAt (fun x : ℝ => e ((h : ℝ) * x) / c) (e ((h : ℝ) * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => (((2 * Real.pi * ((h : ℝ) * x) : ℝ) : ℂ) * Complex.I)) c u := by
      have hlin : (fun x : ℝ => (((2 * Real.pi * ((h : ℝ) * x) : ℝ) : ℂ) * Complex.I)) =
          (fun x : ℝ => (x : ℂ) * c) := by
        ext x; simp only [c]; push_cast; ring
      rw [hlin]
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const c
    have h2 : HasDerivAt (fun x : ℝ => e ((h : ℝ) * x)) (e ((h : ℝ) * u) * c) u :=
      (Complex.hasDerivAt_exp _).comp u h1
    simpa [mul_div_cancel_right₀ _ hc] using h2.div_const c
  have hint : IntervalIntegrable (fun x : ℝ => e ((h : ℝ) * x)) MeasureTheory.volume (-(1 / 2)) (1 / 2) := by
    have hcont : Continuous (fun x : ℝ => e ((h : ℝ) * x)) := by unfold e; fun_prop
    exact hcont.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have heq : e ((h : ℝ) * (1 / 2)) = e ((h : ℝ) * (-(1 / 2))) := by
    have : (h : ℝ) * (1 / 2) = (h : ℝ) * (-(1 / 2)) + (h : ℝ) := by ring
    rw [this, e_add_int]
  rw [heq, sub_self]

private lemma integral_fejerK_unit (K : ℕ) (hK : 1 ≤ K) :
    ∫ u in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), fejerK K u = 1 := by
  have hC : ((∫ u in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), fejerK K u : ℝ) : ℂ) = 1 := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [fejerK_fourier K hK]
    rw [intervalIntegral.integral_finsetSum]
    · have h0 : (0 : ℤ) ∈ Ioo (-(K : ℤ)) (K : ℤ) := by rw [mem_Ioo]; omega
      rw [Finset.sum_eq_single (0 : ℤ)]
      · simp [e_zero]; norm_num
      · intro h _ hh0
        rw [intervalIntegral.integral_const_mul, integral_e_int_unit h hh0, mul_zero]
      · intro hnot; exact absurd h0 hnot
    · intro h _
      have hcont : Continuous (fun x : ℝ =>
          (((1 - (|h| : ℝ) / (K : ℝ) : ℝ) : ℂ)) * e ((h : ℝ) * x)) := by
        unfold e; fun_prop
      exact hcont.intervalIntegrable _ _
  exact Complex.ofReal_injective hC

private lemma integral_fejerK_central (K : ℕ) (hK : 1 ≤ K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    1 - 1 / (2 * (K : ℝ) * δ) ≤ ∫ u in (-δ)..δ, fejerK K u := by
  have hcont := fejerK_continuous K
  have hsplit : ∫ u in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), fejerK K u =
      (∫ u in (-(1 / 2) : ℝ)..(-δ), fejerK K u) +
      (∫ u in (-δ)..δ, fejerK K u) +
      (∫ u in δ..(1 / 2 : ℝ), fejerK K u) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
        intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  rw [integral_fejerK_unit K hK] at hsplit
  have hright : ∫ u in δ..(1 / 2 : ℝ), fejerK K u ≤ 1 / (4 * (K : ℝ) * δ) := by
    have hinv_cont : ContinuousOn (fun u : ℝ => 1 / (4 * (K : ℝ) * u ^ 2)) (Set.uIcc δ (1 / 2)) := by
      rw [Set.uIcc_of_le hδ1.le]
      refine continuousOn_const.div (continuousOn_const.mul (continuousOn_pow 2)) ?_
      intro u hu
      have hu0 : 0 < u := lt_of_lt_of_le hδ0 hu.1
      have hK0 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
      positivity
    have hle : ∫ u in δ..(1 / 2 : ℝ), fejerK K u ≤
        ∫ u in δ..(1 / 2 : ℝ), 1 / (4 * (K : ℝ) * u ^ 2) := by
      refine intervalIntegral.integral_mono_on hδ1.le (hcont.intervalIntegrable _ _)
        hinv_cont.intervalIntegrable ?_
      intro u hu
      have hdu : distToInt u = u := by
        rw [distToInt_of_Icc (by linarith [hu.1]) (by linarith [hu.2])]
        exact min_eq_left (by linarith [hu.2])
      have hpos : 0 < distToInt u := by rw [hdu]; linarith [hu.1]
      simpa [hdu] using fejerK_le_inv K hK hpos
    have heval : ∫ u in δ..(1 / 2 : ℝ), 1 / (4 * (K : ℝ) * u ^ 2) =
        1 / (4 * (K : ℝ)) * (1 / δ - 2) := by
      have hrew : (fun u : ℝ => 1 / (4 * (K : ℝ) * u ^ 2)) =
          (fun u : ℝ => (1 / (4 * (K : ℝ))) * (u ^ 2)⁻¹) := by
        ext u; ring
      rw [hrew, intervalIntegral.integral_const_mul]
      congr 1
      have hderiv : ∀ u ∈ Set.uIcc δ (1 / 2 : ℝ),
          HasDerivAt (fun x : ℝ => -x⁻¹) (u ^ 2)⁻¹ u := by
        intro u hu
        rw [Set.uIcc_of_le hδ1.le] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hδ0 hu.1).ne'
        have h1 : HasDerivAt (fun x : ℝ => -x⁻¹) (-(-(u ^ 2)⁻¹)) u := (hasDerivAt_inv hu0).neg
        rwa [neg_neg] at h1
      have hint2 : IntervalIntegrable (fun x : ℝ => (x ^ 2)⁻¹) MeasureTheory.volume δ (1 / 2) := by
        refine (ContinuousOn.inv₀ (continuousOn_pow 2) ?_).intervalIntegrable
        intro u hu
        rw [Set.uIcc_of_le hδ1.le] at hu
        have hu0 : 0 < u := lt_of_lt_of_le hδ0 hu.1
        positivity
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2]
      ring
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    calc ∫ u in δ..(1 / 2 : ℝ), fejerK K u
        ≤ 1 / (4 * (K : ℝ)) * (1 / δ - 2) := by linarith
      _ ≤ 1 / (4 * (K : ℝ) * δ) := by
          have : 1 / (4 * (K : ℝ)) * (1 / δ - 2) = 1 / (4 * (K : ℝ) * δ) - 1 / (2 * (K : ℝ)) := by
            field_simp; ring
          have : 0 ≤ 1 / (2 * (K : ℝ)) := by positivity
          linarith
  have hleft : ∫ u in (-(1 / 2) : ℝ)..(-δ), fejerK K u ≤ 1 / (4 * (K : ℝ) * δ) := by
    have heven : ∀ u : ℝ, fejerK K (-u) = fejerK K u := by
      intro u
      unfold fejerK
      refine congrArg (fun x : ℝ => (1 / (K : ℝ)) * x ^ 2) ?_
      have hconj : ∑ r ∈ range K, e ((r : ℝ) * (-u)) =
          starRingEnd ℂ (∑ r ∈ range K, e ((r : ℝ) * u)) := by
        rw [map_sum]
        refine sum_congr rfl fun r _ => by rw [mul_neg, e_neg]
      rw [hconj, Complex.norm_conj]
    have hchg : ∫ u in (-(1 / 2) : ℝ)..(-δ), fejerK K u = ∫ u in δ..(1 / 2 : ℝ), fejerK K u := by
      have := intervalIntegral.integral_comp_neg (a := δ) (b := (1 / 2 : ℝ)) (f := fejerK K)
      simpa [heven] using this.symm
    rw [hchg]
    exact hright
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hsum2 : 1 / (4 * (K : ℝ) * δ) + 1 / (4 * (K : ℝ) * δ) = 1 / (2 * (K : ℝ) * δ) := by
    field_simp; ring
  linarith

private lemma fejer_half_bound_aux (S : Finset ℕ) (Q K : ℕ) (hKeq : K = 500000)
    (hQ : 0 < Q) (hQeven : Even Q) (b : Bool) :
    ((S.filter (fun p => decide (Q / 2 ≤ p % Q) = b)).card : ℝ) ≤
      (502 / 999 : ℝ) * (S.card : ℝ) +
        4 * ∑ h ∈ Ico (1 : ℕ) K, ‖∑ p ∈ S, e ((h : ℝ) * (p : ℝ) / (Q : ℝ))‖ := by
  have hK : 1 ≤ K := by omega
  set δ : ℝ := 1 / 1000
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 / 2 := by norm_num [δ]
  set a : ℝ := 1 / 2 - δ
  set c : ℝ := 1 + δ
  have hac : a ≤ c := by norm_num [a, c, δ]
  let P : ℝ → ℝ := fun t => (1000 / 999 : ℝ) * ∫ u in a..c, fejerK K (t - u)
  have hP_nonneg : ∀ t : ℝ, 0 ≤ P t := by
    intro t
    refine mul_nonneg (by positivity) ?_
    exact intervalIntegral.integral_nonneg hac fun u _ => fejerK_nonneg K (t - u)
  have hP_ge_one : ∀ t : ℝ, 1 / 2 ≤ Int.fract t → 1 ≤ P t := by
    intro t ht
    set x := Int.fract t
    have hx1 : x < 1 := Int.fract_lt_one t
    have hshift : ∫ u in a..c, fejerK K (t - u) = ∫ u in a..c, fejerK K (x - u) := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      have htx : t - u = (x - u) + (⌊t⌋ : ℝ) := by dsimp only [x]; rw [Int.fract]; ring
      rw [htx, fejerK_add_int]
    have hcont := fejerK_continuous K
    have hcont_sub : Continuous (fun u : ℝ => fejerK K (x - u)) :=
      hcont.comp (continuous_const.sub continuous_id)
    have hsub1 : a ≤ x - δ := by dsimp only [a]; linarith
    have hsub2 : x + δ ≤ c := by dsimp only [c]; linarith
    have hmono : ∫ u in (x - δ)..(x + δ), fejerK K (x - u) ≤ ∫ u in a..c, fejerK K (x - u) := by
      have h1 : ∫ u in a..c, fejerK K (x - u) =
          (∫ u in a..(x - δ), fejerK K (x - u)) +
          (∫ u in (x - δ)..(x + δ), fejerK K (x - u)) +
          (∫ u in (x + δ)..c, fejerK K (x - u)) := by
        rw [intervalIntegral.integral_add_adjacent_intervals
              (hcont_sub.intervalIntegrable _ _) (hcont_sub.intervalIntegrable _ _),
            intervalIntegral.integral_add_adjacent_intervals
              (hcont_sub.intervalIntegrable _ _) (hcont_sub.intervalIntegrable _ _)]
      have hnn1 : 0 ≤ ∫ u in a..(x - δ), fejerK K (x - u) :=
        intervalIntegral.integral_nonneg hsub1 fun u _ => fejerK_nonneg K _
      have hnn2 : 0 ≤ ∫ u in (x + δ)..c, fejerK K (x - u) :=
        intervalIntegral.integral_nonneg hsub2 fun u _ => fejerK_nonneg K _
      linarith
    have hcomp : ∫ u in (x - δ)..(x + δ), fejerK K (x - u) = ∫ v in (-δ)..δ, fejerK K v := by
      rw [intervalIntegral.integral_comp_sub_left (fejerK K) x]
      congr 1 <;> ring
    have hcent := integral_fejerK_central K hK hδ0 hδ1
    have hnum : (1 : ℝ) - 1 / (2 * (K : ℝ) * δ) = 999 / 1000 := by
      rw [hKeq]; norm_num [δ]
    rw [hnum] at hcent
    rw [hcomp] at hmono
    have hge : (999 / 1000 : ℝ) ≤ ∫ u in a..c, fejerK K (x - u) := le_trans hcent hmono
    dsimp only [P]
    rw [hshift]
    linarith
  let shift : ℝ := if b then 0 else 1 / 2
  have hcard_le : ((S.filter (fun p => decide (Q / 2 ≤ p % Q) = b)).card : ℝ) ≤
      ∑ p ∈ S, P ((p : ℝ) / (Q : ℝ) + shift) := by
    rw [Finset.card_filter]
    push_cast
    refine sum_le_sum fun p _ => ?_
    by_cases hcond : decide (Q / 2 ≤ p % Q) = b
    · rw [if_pos hcond]
      apply hP_ge_one
      have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
      obtain ⟨m, hm⟩ := hQeven
      have hQ2 : Q / 2 = m := by omega
      have hmod_lt : p % Q < Q := Nat.mod_lt p hQ
      have hdiv_eq : (p : ℝ) / (Q : ℝ) = ((p / Q : ℕ) : ℝ) + ((p % Q : ℕ) : ℝ) / (Q : ℝ) := by
        have hdm : p = Q * (p / Q) + p % Q := (Nat.div_add_mod p Q).symm
        have hdmR : (p : ℝ) = (Q : ℝ) * ((p / Q : ℕ) : ℝ) + ((p % Q : ℕ) : ℝ) := by exact_mod_cast hdm
        rw [hdmR]; field_simp [hQpos.ne']
      have hr0 : (0 : ℝ) ≤ ((p % Q : ℕ) : ℝ) / (Q : ℝ) := by positivity
      have hr1 : ((p % Q : ℕ) : ℝ) / (Q : ℝ) < 1 := by
        rw [div_lt_one hQpos]; exact_mod_cast hmod_lt
      cases b
      · simp only [decide_eq_false_iff_not, not_le] at hcond
        have hr_half : ((p % Q : ℕ) : ℝ) / (Q : ℝ) < 1 / 2 := by
          rw [div_lt_iff₀ hQpos]
          have : 2 * (p % Q) < Q := by omega
          have : (2 : ℝ) * ((p % Q : ℕ) : ℝ) < (Q : ℝ) := by exact_mod_cast this
          linarith
        have hfr : Int.fract ((p : ℝ) / (Q : ℝ) + shift) = ((p % Q : ℕ) : ℝ) / (Q : ℝ) + 1 / 2 := by
          dsimp only [shift]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hdiv_eq, add_assoc, add_comm ((p / Q : ℕ) : ℝ), Int.fract_add_natCast]
          exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
        rw [hfr]; linarith
      · simp only [decide_eq_true_eq] at hcond
        have hr_half : (1 / 2 : ℝ) ≤ ((p % Q : ℕ) : ℝ) / (Q : ℝ) := by
          rw [le_div_iff₀ hQpos]
          have : Q ≤ 2 * (p % Q) := by omega
          have : (Q : ℝ) ≤ 2 * ((p % Q : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        have hfr : Int.fract ((p : ℝ) / (Q : ℝ) + shift) = ((p % Q : ℕ) : ℝ) / (Q : ℝ) := by
          dsimp only [shift]; simp only [↓reduceIte, add_zero]
          rw [hdiv_eq, add_comm, Int.fract_add_natCast]
          exact Int.fract_eq_self.mpr ⟨hr0, hr1⟩
        rw [hfr]; exact hr_half
    · rw [if_neg hcond]
      exact hP_nonneg _
  have hP_expand : ∀ t : ℝ, ((P t : ℝ) : ℂ) =
      ((502 / 999 : ℝ) : ℂ) +
        ∑ h ∈ (Ioo (-(K : ℤ)) (K : ℤ)).erase 0,
          (((1000 / 999 : ℝ) * (1 - (|h| : ℝ) / (K : ℝ)) : ℝ) : ℂ) *
            (∫ u in a..c, e (-((h : ℝ) * u))) * e ((h : ℝ) * t) := by
    intro t
    dsimp only [P]
    rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
    simp_rw [fejerK_fourier K hK]
    rw [intervalIntegral.integral_finsetSum]
    · rw [mul_sum, ← Finset.add_sum_erase _ _ (show (0 : ℤ) ∈ Ioo (-(K : ℤ)) (K : ℤ) by rw [mem_Ioo]; omega)]
      congr 1
      · simp only [Int.cast_zero, abs_zero, zero_div, sub_zero, zero_mul, e_zero, mul_one,
          intervalIntegral.integral_const]
        norm_num [a, c, δ]
      · refine sum_congr rfl fun h _ => ?_
        have hsplit_e : (fun u : ℝ => (((1 - (|h| : ℝ) / (K : ℝ) : ℝ) : ℂ)) * e ((h : ℝ) * (t - u))) =
            (fun u : ℝ => (((1 - (|h| : ℝ) / (K : ℝ) : ℝ) : ℂ) * e ((h : ℝ) * t)) * e (-((h : ℝ) * u))) := by
          ext u
          rw [mul_sub (h : ℝ), sub_eq_add_neg ((h : ℝ) * t), e_add]; ring
        rw [hsplit_e, intervalIntegral.integral_const_mul]
        push_cast; ring
    · intro h _
      have hcont : Continuous (fun u : ℝ =>
          (((1 - (|h| : ℝ) / (K : ℝ) : ℝ) : ℂ)) * e ((h : ℝ) * (t - u))) := by
        unfold e; fun_prop
      exact hcont.intervalIntegrable _ _
  have hsum_P : ((∑ p ∈ S, P ((p : ℝ) / (Q : ℝ) + shift) : ℝ) : ℂ) =
      ((502 / 999 : ℝ) : ℂ) * (S.card : ℂ) +
        ∑ h ∈ (Ioo (-(K : ℤ)) (K : ℤ)).erase 0,
          (((1000 / 999 : ℝ) * (1 - (|h| : ℝ) / (K : ℝ)) : ℝ) : ℂ) *
            (∫ u in a..c, e (-((h : ℝ) * u))) * e ((h : ℝ) * shift) *
            ∑ p ∈ S, e ((h : ℝ) * (p : ℝ) / (Q : ℝ)) := by
    rw [Complex.ofReal_sum]
    simp_rw [hP_expand]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm (S.card : ℂ)]
    congr 1
    rw [Finset.sum_comm]
    refine sum_congr rfl fun h _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    have he : e ((h : ℝ) * ((p : ℝ) / (Q : ℝ) + shift)) =
        e ((h : ℝ) * shift) * e ((h : ℝ) * (p : ℝ) / (Q : ℝ)) := by
      rw [← e_add]; congr 1; ring
    rw [he]; ring
  have hreal_bound : ∑ p ∈ S, P ((p : ℝ) / (Q : ℝ) + shift) ≤
      (502 / 999 : ℝ) * (S.card : ℝ) +
        ∑ h ∈ (Ioo (-(K : ℤ)) (K : ℤ)).erase 0,
          2 * ‖∑ p ∈ S, e ((h : ℝ) * (p : ℝ) / (Q : ℝ))‖ := by
    have hre : ∑ p ∈ S, P ((p : ℝ) / (Q : ℝ) + shift) =
        (((∑ p ∈ S, P ((p : ℝ) / (Q : ℝ) + shift) : ℝ) : ℂ)).re := by simp
    rw [hre, hsum_P, Complex.add_re]
    have hre1 : (((502 / 999 : ℝ) : ℂ) * (S.card : ℂ)).re = (502 / 999 : ℝ) * (S.card : ℝ) := by
      simp
    rw [hre1]
    gcongr
    calc (∑ h ∈ (Ioo (-(K : ℤ)) (K : ℤ)).erase 0,
            (((1000 / 999 : ℝ) * (1 - (|h| : ℝ) / (K : ℝ)) : ℝ) : ℂ) *
              (∫ u in a..c, e (-((h : ℝ) * u))) * e ((h : ℝ) * shift) *
              ∑ p ∈ S, e ((h : ℝ) * (p : ℝ) / (Q : ℝ))).re
        ≤ ‖∑ h ∈ (Ioo (-(K : ℤ)) (K : ℤ)).erase 0,
            (((1000 / 999 : ℝ) * (1 - (|h| : ℝ) / (K : ℝ)) : ℝ) : ℂ) *
              (∫ u in a..c, e (-((h : ℝ) * u))) * e ((h : ℝ) * shift) *
              ∑ p ∈ S, e ((h : ℝ) * (p : ℝ) / (Q : ℝ))‖ := Complex.re_le_norm _
      _ ≤ ∑ h ∈ (Ioo (-(K : ℤ)) (K : ℤ)).erase 0,
            ‖(((1000 / 999 : ℝ) * (1 - (|h| : ℝ) / (K : ℝ)) : ℝ) : ℂ) *
              (∫ u in a..c, e (-((h : ℝ) * u))) * e ((h : ℝ) * shift) *
              ∑ p ∈ S, e ((h : ℝ) * (p : ℝ) / (Q : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ h ∈ (Ioo (-(K : ℤ)) (K : ℤ)).erase 0,
            2 * ‖∑ p ∈ S, e ((h : ℝ) * (p : ℝ) / (Q : ℝ))‖ := by
          refine sum_le_sum fun h hh => ?_
          rw [mem_erase, mem_Ioo] at hh
          rw [norm_mul, norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
          have hcoef : |1000 / 999 * (1 - (|h| : ℝ) / (K : ℝ))| ≤ 2 := by
            have hle1 : (|h| : ℝ) / (K : ℝ) ≤ 1 := by
              rw [div_le_one (by positivity : (0 : ℝ) < (K : ℝ))]
              have : |h| ≤ (K : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
              exact_mod_cast this
            have hnn : 0 ≤ 1 - (|h| : ℝ) / (K : ℝ) := by linarith
            rw [abs_of_nonneg (by positivity)]
            have : 0 ≤ (|h| : ℝ) / (K : ℝ) := by positivity
            linarith
          have hint_le : ‖∫ u in a..c, e (-((h : ℝ) * u))‖ ≤ 1 := by
            calc ‖∫ u in a..c, e (-((h : ℝ) * u))‖
                ≤ 1 * |c - a| := intervalIntegral.norm_integral_le_of_norm_le_const
                    (fun u _ => (norm_e _).le)
              _ ≤ 1 := by norm_num [a, c, δ]
          have hprod_le : |1000 / 999 * (1 - (|h| : ℝ) / (K : ℝ))| *
              ‖∫ u in a..c, e (-((h : ℝ) * u))‖ ≤ 2 :=
            le_trans (mul_le_mul hcoef hint_le (norm_nonneg _) (by norm_num)) (by norm_num)
          exact mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
  have hpair : ∑ h ∈ (Ioo (-(K : ℤ)) (K : ℤ)).erase 0,
      2 * ‖∑ p ∈ S, e ((h : ℝ) * (p : ℝ) / (Q : ℝ))‖ =
      4 * ∑ h ∈ Ico 1 K, ‖∑ p ∈ S, e ((h : ℝ) * (p : ℝ) / (Q : ℝ))‖ := by
    set posS := ((Ioo (-(K : ℤ)) (K : ℤ)).erase 0).filter (fun h => 0 < h)
    set negS := ((Ioo (-(K : ℤ)) (K : ℤ)).erase 0).filter (fun h => ¬ 0 < h)
    rw [← sum_filter_add_sum_filter_not ((Ioo (-(K : ℤ)) (K : ℤ)).erase 0) (fun h => 0 < h)]
    have hpos_eq : ∑ h ∈ posS, 2 * ‖∑ p ∈ S, e ((h : ℝ) * (p : ℝ) / (Q : ℝ))‖ =
        2 * ∑ h ∈ Ico 1 K, ‖∑ p ∈ S, e ((h : ℝ) * (p : ℝ) / (Q : ℝ))‖ := by
      rw [mul_sum]
      refine sum_bij (fun h _ => h.toNat) ?_ ?_ ?_ ?_
      · intro h hh
        simp only [posS, mem_filter, mem_erase, mem_Ioo] at hh
        rw [mem_Ico]; omega
      · intro h1 hh1 h2 hh2 heq
        simp only [posS, mem_filter] at hh1 hh2; omega
      · intro h hh
        rw [mem_Ico] at hh
        refine ⟨(h : ℤ), ?_, by simp⟩
        simp only [posS, mem_filter, mem_erase, mem_Ioo]; omega
      · intro h hh
        simp only [posS, mem_filter] at hh
        have hcast : ((h.toNat : ℕ) : ℝ) = (h : ℝ) := by
          have : (h.toNat : ℤ) = h := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        rw [hcast]
    have hneg_eq : ∑ h ∈ negS, 2 * ‖∑ p ∈ S, e ((h : ℝ) * (p : ℝ) / (Q : ℝ))‖ =
        2 * ∑ h ∈ Ico 1 K, ‖∑ p ∈ S, e ((h : ℝ) * (p : ℝ) / (Q : ℝ))‖ := by
      rw [mul_sum]
      refine sum_bij (fun h _ => (-h).toNat) ?_ ?_ ?_ ?_
      · intro h hh
        simp only [negS, mem_filter, mem_erase, mem_Ioo] at hh
        rw [mem_Ico]; omega
      · intro h1 hh1 h2 hh2 heq
        simp only [negS, mem_filter, mem_erase] at hh1 hh2; omega
      · intro h hh
        rw [mem_Ico] at hh
        refine ⟨-(h : ℤ), ?_, by simp⟩
        simp only [negS, mem_filter, mem_erase, mem_Ioo]; omega
      · intro h hh
        simp only [negS, mem_filter, mem_erase] at hh
        have hcast : (((-h).toNat : ℕ) : ℝ) = -(h : ℝ) := by
          have : ((-h).toNat : ℤ) = -h := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        have hconj : ∑ p ∈ S, e ((h : ℝ) * (p : ℝ) / (Q : ℝ)) =
            starRingEnd ℂ (∑ p ∈ S, e (-(h : ℝ) * (p : ℝ) / (Q : ℝ))) := by
          rw [map_sum]
          refine sum_congr rfl fun p _ => by
            rw [← e_neg]; congr 1; ring
        rw [hcast, hconj, Complex.norm_conj]
    linarith
  linarith

private lemma fejer_half_bound (S : Finset ℕ) (Q : ℕ) (hQ : 0 < Q) (hQeven : Even Q) (b : Bool) :
    ((S.filter (fun p => decide (Q / 2 ≤ p % Q) = b)).card : ℝ) ≤
      (502 / 999 : ℝ) * (S.card : ℝ) +
        4 * ∑ h ∈ Ico (1 : ℕ) 500000, ‖∑ p ∈ S, e ((h : ℝ) * (p : ℝ) / (Q : ℝ))‖ :=
  fejer_half_bound_aux S Q 500000 rfl hQ hQeven b

/- Section 4: Modular reciprocal sum, block sum, Vaughan's identity, exponential sum bound -/

private lemma sum_inv_distToInt_mod (q : ℕ) (hq : 1 ≤ q) :
    ∑ r ∈ Ico 1 q, 1 / (2 * distToInt ((r : ℝ) / (q : ℝ))) ≤
      (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  by_cases hq1 : q = 1
  · subst hq1; simp
  · have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hpt : ∀ r ∈ Ico 1 q,
        1 / (2 * distToInt ((r : ℝ) / (q : ℝ))) ≤
          (q : ℝ) / 2 * (1 / (r : ℝ) + 1 / ((q - r : ℕ) : ℝ)) := by
      intro r hr
      rw [mem_Ico] at hr
      have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr.1
      have hqrpos : (0 : ℝ) < ((q - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - r)
      have h1sub : 1 - (r : ℝ) / (q : ℝ) = ((q - r : ℕ) : ℝ) / (q : ℝ) := by
        rw [Nat.cast_sub hr.2.le]; field_simp [hqpos.ne']
      have hdist : distToInt ((r : ℝ) / (q : ℝ)) =
          min ((r : ℝ) / (q : ℝ)) (((q - r : ℕ) : ℝ) / (q : ℝ)) := by
        rw [distToInt_of_Icc (by positivity) ((div_lt_one hqpos).mpr (by exact_mod_cast hr.2)), h1sub]
      rw [hdist]
      by_cases hle : (r : ℝ) / (q : ℝ) ≤ ((q - r : ℕ) : ℝ) / (q : ℝ)
      · rw [min_eq_left hle]
        have h1 : 1 / (2 * ((r : ℝ) / (q : ℝ))) = (q : ℝ) / 2 * (1 / (r : ℝ)) := by
          field_simp [hqpos.ne', hrpos.ne']
        have hnn : 0 ≤ (q : ℝ) / 2 * (1 / ((q - r : ℕ) : ℝ)) := by positivity
        linarith
      · rw [min_eq_right (le_of_not_ge hle)]
        have h1 : 1 / (2 * (((q - r : ℕ) : ℝ) / (q : ℝ))) = (q : ℝ) / 2 * (1 / ((q - r : ℕ) : ℝ)) := by
          field_simp [hqpos.ne', hqrpos.ne']
        have hnn : 0 ≤ (q : ℝ) / 2 * (1 / (r : ℝ)) := by positivity
        linarith
    have hrev : ∑ r ∈ Ico 1 q, (1 : ℝ) / ((q - r : ℕ) : ℝ) = ∑ r ∈ Ico 1 q, (1 : ℝ) / (r : ℝ) := by
      refine sum_bij (fun r _ => q - r) ?_ ?_ ?_ ?_
      · intro r hr; rw [mem_Ico] at hr ⊢; omega
      · intro r1 hr1 r2 hr2 heq; rw [mem_Ico] at hr1 hr2; omega
      · intro r hr; rw [mem_Ico] at hr; exact ⟨q - r, by rw [mem_Ico]; omega, by omega⟩
      · intro _ _; rfl
    have hIco_le : ∑ r ∈ Ico 1 q, (1 : ℝ) / (r : ℝ) ≤ 1 + Real.log (q : ℝ) := by
      have hsub : Ico 1 q ⊆ Icc 1 q := fun r hr => by rw [mem_Ico] at hr; rw [mem_Icc]; omega
      exact le_trans (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
        (sum_inv_Icc_le q hq)
    calc ∑ r ∈ Ico 1 q, 1 / (2 * distToInt ((r : ℝ) / (q : ℝ)))
        ≤ ∑ r ∈ Ico 1 q, (q : ℝ) / 2 * (1 / (r : ℝ) + 1 / ((q - r : ℕ) : ℝ)) := sum_le_sum hpt
      _ = (q : ℝ) / 2 * (∑ r ∈ Ico 1 q, (1 : ℝ) / (r : ℝ) + ∑ r ∈ Ico 1 q, (1 : ℝ) / ((q - r : ℕ) : ℝ)) := by
          rw [← mul_sum, sum_add_distrib]
      _ = (q : ℝ) * ∑ r ∈ Ico 1 q, (1 : ℝ) / (r : ℝ) := by rw [hrev]; ring
      _ ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) := mul_le_mul_of_nonneg_left hIco_le hqpos.le

private lemma sum_min_geom_block (L a q : ℕ) (shift : ℤ) (B : ℝ)
    (hq : 1 ≤ q) (hB : 0 ≤ B) (hcop : Nat.Coprime a q)
    (F : ℕ → ℝ) (hF0 : ∀ m : ℕ, 0 ≤ F m) (hFB : ∀ m : ℕ, (q : ℤ) ∣ (m : ℤ) + shift → F m ≤ B)
    (hFdist : ∀ m : ℕ, ¬ ((q : ℤ) ∣ (m : ℤ) + shift) →
      F m ≤ 1 / (2 * distToInt ((a : ℝ) * ((m : ℤ) + shift : ℝ) / (q : ℝ)))) :
    ∑ m ∈ Icc 1 L, F m ≤
      ((L / q + 1 : ℕ) : ℝ) * (B + (q : ℝ) * (1 + Real.log (q : ℝ))) := by
  have hcover : Icc 1 L ⊆ (range (L / q + 1)).biUnion (fun t => Ico (t * q + 1) ((t + 1) * q + 1)) := by
    intro m hm
    rw [mem_Icc] at hm
    rw [mem_biUnion]
    refine ⟨(m - 1) / q, ?_, ?_⟩
    · rw [mem_range]
      have : (m - 1) / q ≤ L / q := Nat.div_le_div_right (by omega)
      omega
    · rw [mem_Ico]
      have hdm := Nat.div_add_mod (m - 1) q
      have hmod := Nat.mod_lt (m - 1) hq
      have hsub1 : m - 1 + 1 = m := Nat.sub_add_cancel hm.1
      have hcomm : (m - 1) / q * q = q * ((m - 1) / q) := mul_comm _ _
      have hcomm2 : ((m - 1) / q + 1) * q = q * ((m - 1) / q) + q := by ring
      constructor <;> omega
  have hblock : ∀ s : ℕ, ∑ m ∈ Ico s (s + q), F m ≤ B + (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    intro s
    let rem : ℕ → ℕ := fun m => (((a : ℤ) * ((m : ℤ) + shift)) % (q : ℤ)).toNat
    have hrem_lt : ∀ m, rem m < q := by
      intro m
      have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
      have h1 := Int.emod_nonneg ((a : ℤ) * ((m : ℤ) + shift)) hqZ.ne'
      have h2 := Int.emod_lt_of_pos ((a : ℤ) * ((m : ℤ) + shift)) hqZ
      dsimp only [rem]; omega
    have hrem_inj : Set.InjOn rem (Ico s (s + q) : Set ℕ) := by
      intro m1 hm1 m2 hm2 heq
      rw [mem_coe, mem_Ico] at hm1 hm2
      have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
      have hnn1 := Int.emod_nonneg ((a : ℤ) * ((m1 : ℤ) + shift)) hqZ.ne'
      have hnn2 := Int.emod_nonneg ((a : ℤ) * ((m2 : ℤ) + shift)) hqZ.ne'
      have hmod_eq : (a : ℤ) * ((m1 : ℤ) + shift) % (q : ℤ) =
          (a : ℤ) * ((m2 : ℤ) + shift) % (q : ℤ) := by
        dsimp only [rem] at heq; omega
      have hdvd : (q : ℤ) ∣ (a : ℤ) * ((m1 : ℤ) - (m2 : ℤ)) := by
        have hdm1 := Int.mul_ediv_add_emod ((a : ℤ) * ((m1 : ℤ) + shift)) (q : ℤ)
        have hdm2 := Int.mul_ediv_add_emod ((a : ℤ) * ((m2 : ℤ) + shift)) (q : ℤ)
        refine ⟨((a : ℤ) * ((m1 : ℤ) + shift)) / (q : ℤ) - ((a : ℤ) * ((m2 : ℤ) + shift)) / (q : ℤ), ?_⟩
        linarith
      have hcopZ : IsCoprime (q : ℤ) (a : ℤ) := by
        rw [Int.isCoprime_iff_nat_coprime]; exact hcop.symm
      have hdvd_m : (q : ℤ) ∣ (m1 : ℤ) - (m2 : ℤ) := hcopZ.dvd_of_dvd_mul_left hdvd
      obtain ⟨c, hc⟩ := hdvd_m
      have hm1Z : (s : ℤ) ≤ (m1 : ℤ) ∧ (m1 : ℤ) < (s : ℤ) + (q : ℤ) := by exact_mod_cast hm1
      have hm2Z : (s : ℤ) ≤ (m2 : ℤ) ∧ (m2 : ℤ) < (s : ℤ) + (q : ℤ) := by exact_mod_cast hm2
      have hc0 : c = 0 := by nlinarith
      have heqZ : (m1 : ℤ) = (m2 : ℤ) := by nlinarith
      exact_mod_cast heqZ
    have hrem_bij : (Ico s (s + q)).image rem = range q := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro r hr
        obtain ⟨m, _, rfl⟩ := mem_image.mp hr
        exact mem_range.mpr (hrem_lt m)
      · rw [card_image_of_injOn hrem_inj, Nat.card_Ico, Nat.add_sub_cancel_left, card_range]
    rw [← sum_filter_add_sum_filter_not (Ico s (s + q)) (fun m => rem m = 0)]
    have hzero_le : ∑ m ∈ (Ico s (s + q)).filter (fun m => rem m = 0), F m ≤ B := by
      have hcard1 : ((Ico s (s + q)).filter (fun m => rem m = 0)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro m1 hm1 m2 hm2
        rw [mem_filter] at hm1 hm2
        exact hrem_inj hm1.1 hm2.1 (hm1.2.trans hm2.2.symm)
      calc ∑ m ∈ (Ico s (s + q)).filter (fun m => rem m = 0), F m
          ≤ ∑ _m ∈ (Ico s (s + q)).filter (fun m => rem m = 0), B := by
            refine sum_le_sum fun m hm => hFB m ?_
            have hrem0 : rem m = 0 := (mem_filter.mp hm).2
            have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
            have hnn := Int.emod_nonneg ((a : ℤ) * ((m : ℤ) + shift)) hqZ.ne'
            have hmod0 : (a : ℤ) * ((m : ℤ) + shift) % (q : ℤ) = 0 := by
              dsimp only [rem] at hrem0; omega
            have hdvd : (q : ℤ) ∣ (a : ℤ) * ((m : ℤ) + shift) := Int.dvd_of_emod_eq_zero hmod0
            have hcopZ : IsCoprime (q : ℤ) (a : ℤ) := by
              rw [Int.isCoprime_iff_nat_coprime]; exact hcop.symm
            exact hcopZ.dvd_of_dvd_mul_left hdvd
        _ = (((Ico s (s + q)).filter (fun m => rem m = 0)).card : ℝ) * B := by simp
        _ ≤ 1 * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard1) hB
        _ = B := one_mul B
    have hnz_le : ∑ m ∈ (Ico s (s + q)).filter (fun m => ¬ rem m = 0), F m ≤
        (q : ℝ) * (1 + Real.log (q : ℝ)) := by
      have hpt : ∀ m ∈ (Ico s (s + q)).filter (fun m => ¬ rem m = 0),
          F m ≤ 1 / (2 * distToInt ((rem m : ℝ) / (q : ℝ))) := by
        intro m hm
        rw [mem_filter] at hm
        have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
        have hndvd : ¬ ((q : ℤ) ∣ (m : ℤ) + shift) := by
          intro hd
          have hd2 : (q : ℤ) ∣ (a : ℤ) * ((m : ℤ) + shift) := dvd_mul_of_dvd_right hd _
          have h0 : (a : ℤ) * ((m : ℤ) + shift) % (q : ℤ) = 0 := Int.emod_eq_zero_of_dvd hd2
          apply hm.2; dsimp only [rem]; omega
        have hdist_eq : distToInt ((a : ℝ) * ((m : ℤ) + shift : ℝ) / (q : ℝ)) =
            distToInt ((rem m : ℝ) / (q : ℝ)) := by
          set z : ℤ := (a : ℤ) * ((m : ℤ) + shift)
          have hnn := Int.emod_nonneg z hqZ.ne'
          have hrem_cast : (rem m : ℤ) = z % (q : ℤ) := Int.toNat_of_nonneg hnn
          have hdm := Int.mul_ediv_add_emod z (q : ℤ)
          have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
          have hrew : (a : ℝ) * ((m : ℤ) + shift : ℝ) / (q : ℝ) =
              (rem m : ℝ) / (q : ℝ) + ((z / (q : ℤ) : ℤ) : ℝ) := by
            have h1 : ((z : ℤ) : ℝ) = (q : ℝ) * ((z / (q : ℤ) : ℤ) : ℝ) + (rem m : ℝ) := by
              have hZ : z = (q : ℤ) * (z / (q : ℤ)) + (rem m : ℤ) := by
                rw [hrem_cast]; exact hdm.symm
              exact_mod_cast hZ
            have h2 : (a : ℝ) * ((m : ℤ) + shift : ℝ) = (z : ℝ) := by simp [z]
            rw [h2, h1]; field_simp [hqR]; ring
          rw [hrew, distToInt_add_int]
        rw [← hdist_eq]
        exact hFdist m hndvd
      calc ∑ m ∈ (Ico s (s + q)).filter (fun m => ¬ rem m = 0), F m
          ≤ ∑ m ∈ (Ico s (s + q)).filter (fun m => ¬ rem m = 0),
              1 / (2 * distToInt ((rem m : ℝ) / (q : ℝ))) := sum_le_sum hpt
        _ = ∑ r ∈ ((Ico s (s + q)).filter (fun m => ¬ rem m = 0)).image rem,
              1 / (2 * distToInt ((r : ℝ) / (q : ℝ))) := by
            rw [Finset.sum_image]
            intro m1 hm1 m2 hm2 heq
            exact hrem_inj (mem_filter.mp hm1).1 (mem_filter.mp hm2).1 heq
        _ ≤ ∑ r ∈ Ico 1 q, 1 / (2 * distToInt ((r : ℝ) / (q : ℝ))) := by
            refine sum_le_sum_of_subset_of_nonneg ?_ fun r _ _ => by
              have := distToInt_nonneg ((r : ℝ) / (q : ℝ)); positivity
            intro r hr
            obtain ⟨m, hm, rfl⟩ := mem_image.mp hr
            rw [mem_filter] at hm
            rw [mem_Ico]
            exact ⟨Nat.pos_of_ne_zero hm.2, hrem_lt m⟩
        _ ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) := sum_inv_distToInt_mod q hq
    linarith
  have hdisj_blk : Set.PairwiseDisjoint (range (L / q + 1) : Set ℕ)
      (fun t => Ico (t * q + 1) ((t + 1) * q + 1)) := by
    intro t1 _ t2 _ hne
    change Disjoint (Ico (t1 * q + 1) ((t1 + 1) * q + 1)) (Ico (t2 * q + 1) ((t2 + 1) * q + 1))
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rw [mem_Ico] at hm1 hm2
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  calc ∑ m ∈ Icc 1 L, F m
      ≤ ∑ m ∈ (range (L / q + 1)).biUnion (fun t => Ico (t * q + 1) ((t + 1) * q + 1)), F m :=
        sum_le_sum_of_subset_of_nonneg hcover fun m _ _ => hF0 m
    _ = ∑ t ∈ range (L / q + 1), ∑ m ∈ Ico (t * q + 1) ((t + 1) * q + 1), F m :=
        Finset.sum_biUnion hdisj_blk
    _ ≤ ∑ _t ∈ range (L / q + 1), (B + (q : ℝ) * (1 + Real.log (q : ℝ))) := by
        refine sum_le_sum fun t _ => ?_
        have heq : (t + 1) * q + 1 = (t * q + 1) + q := by ring
        rw [heq]
        exact hblock (t * q + 1)
    _ = ((L / q + 1 : ℕ) : ℝ) * (B + (q : ℝ) * (1 + Real.log (q : ℝ))) := by
        rw [sum_const, card_range, nsmul_eq_mul]

private lemma sum_moebius_divisors_real (n : ℕ) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) = if n = 1 then 1 else 0 := by
  have hZ : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) = if n = 1 then 1 else 0 := by
    have h := congr_arg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
    have hsum : ∑ x ∈ n.divisorsAntidiagonal,
        (ArithmeticFunction.moebius x.1 : ℤ) * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2) =
        ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) := by
      rw [Nat.sum_divisorsAntidiagonal (f := fun a b =>
        (ArithmeticFunction.moebius a : ℤ) * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) b))]
      refine sum_congr rfl fun d hd => ?_
      rw [Nat.mem_divisors] at hd
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (Nat.pos_of_ne_zero hd.2)
      have hdiv0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd.2) hd.1) hd0).ne'
      simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hdiv0]
    rw [hsum] at h
    exact h
  have hcast : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) =
      ((∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) : ℤ) : ℝ) := by push_cast; rfl
  rw [hcast, hZ]
  split_ifs <;> simp

private lemma moebius_abs_le_one (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  have h : |(ArithmeticFunction.moebius n : ℤ)| ≤ 1 := by
    change |if Squarefree n then (-1 : ℤ) ^ ArithmeticFunction.cardFactors n else 0| ≤ 1
    split_ifs <;> simp [abs_pow]
  exact_mod_cast h

private noncomputable def vC (U V m : ℕ) : ℝ :=
  ∑ d ∈ m.divisors with d ≤ V ∧ m / d ≤ U,
    (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt (m / d)

private noncomputable def vB (V n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors with V < d, (ArithmeticFunction.moebius d : ℝ)

private lemma vC_abs_le (U V m : ℕ) : |vC U V m| ≤ Real.log (m : ℝ) := by
  unfold vC
  calc |∑ d ∈ m.divisors with d ≤ V ∧ m / d ≤ U,
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt (m / d)|
      ≤ ∑ d ∈ m.divisors with d ≤ V ∧ m / d ≤ U,
          |(ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt (m / d)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ m.divisors with d ≤ V ∧ m / d ≤ U, ArithmeticFunction.vonMangoldt (m / d) := by
        refine sum_le_sum fun d _ => ?_
        rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (moebius_abs_le_one d)
    _ ≤ ∑ d ∈ m.divisors, ArithmeticFunction.vonMangoldt (m / d) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
    _ = ∑ d ∈ m.divisors, ArithmeticFunction.vonMangoldt d := by
        refine sum_bij (fun d _ => m / d) ?_ ?_ ?_ ?_
        · intro d hd
          rw [Nat.mem_divisors] at hd ⊢
          exact ⟨Nat.div_dvd_of_dvd hd.1, hd.2⟩
        · intro d1 hd1 d2 hd2 heq
          rw [Nat.mem_divisors] at hd1 hd2
          have h1 := Nat.mul_div_cancel' hd1.1
          have h2 := Nat.mul_div_cancel' hd2.1
          have hd_pos : 0 < m / d1 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd1.2) hd1.1)
            (Nat.pos_of_dvd_of_pos hd1.1 (Nat.pos_of_ne_zero hd1.2))
          rw [heq] at h1
          exact Nat.eq_of_mul_eq_mul_right (heq ▸ hd_pos) (h1.trans h2.symm)
        · intro d hd
          rw [Nat.mem_divisors] at hd
          refine ⟨m / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd.1, hd.2⟩,
            Nat.div_div_self hd.1 hd.2⟩
        · intro _ _; rfl
    _ = Real.log (m : ℝ) := ArithmeticFunction.vonMangoldt_sum

private lemma vB_abs_le (V n : ℕ) : |vB V n| ≤ (n.divisors.card : ℝ) := by
  unfold vB
  calc |∑ d ∈ n.divisors with V < d, (ArithmeticFunction.moebius d : ℝ)|
      ≤ ∑ d ∈ n.divisors with V < d, |(ArithmeticFunction.moebius d : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ n.divisors with V < _d, (1 : ℝ) := sum_le_sum fun d _ => moebius_abs_le_one d
    _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun _ _ _ => by norm_num
    _ = (n.divisors.card : ℝ) := by simp

private lemma vB_eq_zero_of_le {V n : ℕ} (hn : n ≤ V) : vB V n = 0 := by
  unfold vB
  refine sum_eq_zero fun d hd => ?_
  rw [mem_filter, Nat.mem_divisors] at hd
  have hle : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hd.1.2) hd.1.1
  omega

private lemma vaughan_identity (U V d : ℕ) (hd : U < d) :
    ArithmeticFunction.vonMangoldt d =
      (∑ m ∈ d.divisors with m ≤ V,
        (ArithmeticFunction.moebius m : ℝ) * Real.log ((d / m : ℕ) : ℝ)) -
      (∑ m ∈ d.divisors with m ≤ U * V, vC U V m) +
      (∑ m ∈ d.divisors with U < m, ArithmeticFunction.vonMangoldt m * vB V (d / m)) := by
  have hd0 : d ≠ 0 := by omega
  have hB_split : ∀ m ∈ d.divisors,
      vB V (d / m) =
        (if d / m = 1 then (1 : ℝ) else 0) -
          ∑ c ∈ (d / m).divisors with c ≤ V, (ArithmeticFunction.moebius c : ℝ) := by
    intro m _
    have hsum := sum_moebius_divisors_real (d / m)
    have hpart := Finset.sum_filter_add_sum_filter_not (d / m).divisors (fun c => c ≤ V)
      (fun c => (ArithmeticFunction.moebius c : ℝ))
    have hgt : ((d / m).divisors.filter fun c => ¬ c ≤ V) =
        (d / m).divisors.filter fun c => V < c := by
      ext c; simp only [mem_filter, not_le]
    rw [hgt] at hpart
    dsimp only [vB]
    linarith
  have hT3 : ∑ m ∈ d.divisors with U < m, ArithmeticFunction.vonMangoldt m * vB V (d / m) =
      ArithmeticFunction.vonMangoldt d -
        ∑ m ∈ d.divisors with U < m, ArithmeticFunction.vonMangoldt m *
          ∑ c ∈ (d / m).divisors with c ≤ V, (ArithmeticFunction.moebius c : ℝ) := by
    have hcongr : ∑ m ∈ d.divisors with U < m, ArithmeticFunction.vonMangoldt m * vB V (d / m) =
        ∑ m ∈ d.divisors with U < m,
          (ArithmeticFunction.vonMangoldt m * (if d / m = 1 then (1 : ℝ) else 0) -
            ArithmeticFunction.vonMangoldt m *
              ∑ c ∈ (d / m).divisors with c ≤ V, (ArithmeticFunction.moebius c : ℝ)) :=
      sum_congr rfl fun m hm => by rw [hB_split m (mem_filter.mp hm).1, mul_sub]
    rw [hcongr, sum_sub_distrib]
    congr 1
    have hd_mem : d ∈ d.divisors.filter (U < ·) := by
      rw [mem_filter, Nat.mem_divisors]; exact ⟨⟨dvd_refl d, hd0⟩, hd⟩
    rw [Finset.sum_eq_single d]
    · simp [Nat.div_self (Nat.pos_of_ne_zero hd0)]
    · intro m hm hne
      rw [mem_filter, Nat.mem_divisors] at hm
      have hne1 : d / m ≠ 1 := by
        intro h1
        have := Nat.mul_div_cancel' hm.1.1
        rw [h1, mul_one] at this
        exact hne this
      simp [hne1]
    · intro hnot; exact absurd hd_mem hnot
  have hT1 : ∑ m ∈ d.divisors with m ≤ V,
      (ArithmeticFunction.moebius m : ℝ) * Real.log ((d / m : ℕ) : ℝ) =
      ∑ m ∈ d.divisors with m ≤ V, (ArithmeticFunction.moebius m : ℝ) *
        ∑ k ∈ (d / m).divisors, ArithmeticFunction.vonMangoldt k := by
    refine sum_congr rfl fun m _ => ?_
    rw [ArithmeticFunction.vonMangoldt_sum]
  have hswap : ∀ P : ℕ → Prop, [DecidablePred P] →
      ∑ c ∈ d.divisors with c ≤ V, (ArithmeticFunction.moebius c : ℝ) *
        ∑ k ∈ (d / c).divisors with P k, ArithmeticFunction.vonMangoldt k =
      ∑ k ∈ d.divisors with P k, ArithmeticFunction.vonMangoldt k *
        ∑ c ∈ (d / k).divisors with c ≤ V, (ArithmeticFunction.moebius c : ℝ) := by
    intro P _
    simp_rw [mul_sum]
    have hL : ∑ c ∈ d.divisors with c ≤ V, ∑ k ∈ (d / c).divisors with P k,
          (ArithmeticFunction.moebius c : ℝ) * ArithmeticFunction.vonMangoldt k =
        ∑ p ∈ (d.divisors ×ˢ d.divisors).filter (fun p => p.1 * p.2 ∣ d ∧ p.1 ≤ V ∧ P p.2),
          (ArithmeticFunction.moebius p.1 : ℝ) * ArithmeticFunction.vonMangoldt p.2 := by
      rw [sum_sigma']
      refine sum_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
      · intro x hx
        rcases x with ⟨c, k⟩
        simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hx
        simp only [mem_filter, mem_product, Nat.mem_divisors]
        obtain ⟨⟨⟨hc, _⟩, hcV⟩, ⟨hk, _⟩, hPk⟩ := hx
        have hck : c * k ∣ d := by
          obtain ⟨q, hq⟩ := hk
          have h1 := Nat.mul_div_cancel' hc
          exact ⟨q, by rw [← h1, hq]; ring⟩
        have hkd : k ∣ d := dvd_trans (dvd_mul_left k c) hck
        exact ⟨⟨⟨hc, hd0⟩, ⟨hkd, hd0⟩⟩, hck, hcV, hPk⟩
      · intro x1 _ x2 _ h; rcases x1; rcases x2; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
      · intro p hp
        rcases p with ⟨c, k⟩
        simp only [mem_filter, mem_product, Nat.mem_divisors] at hp
        obtain ⟨⟨⟨hc, _⟩, ⟨hk, _⟩⟩, hck, hcV, hPk⟩ := hp
        have hc0 : 0 < c := Nat.pos_of_dvd_of_pos hc (Nat.pos_of_ne_zero hd0)
        have hkd : k ∣ d / c := by
          obtain ⟨q, hq⟩ := hck
          refine ⟨q, ?_⟩
          have : c * (d / c) = c * (k * q) := by
            rw [Nat.mul_div_cancel' hc, hq]; ring
          exact Nat.eq_of_mul_eq_mul_left hc0 this
        have hdc0 : d / c ≠ 0 := by
          have := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hc) hc0; omega
        refine ⟨⟨c, k⟩, ?_, rfl⟩
        simp only [mem_sigma, mem_filter, Nat.mem_divisors]
        exact ⟨⟨⟨hc, hd0⟩, hcV⟩, ⟨hkd, hdc0⟩, hPk⟩
      · intro _ _; rfl
    have hR : ∑ k ∈ d.divisors with P k, ∑ c ∈ (d / k).divisors with c ≤ V,
          ArithmeticFunction.vonMangoldt k * (ArithmeticFunction.moebius c : ℝ) =
        ∑ p ∈ (d.divisors ×ˢ d.divisors).filter (fun p => p.1 * p.2 ∣ d ∧ p.1 ≤ V ∧ P p.2),
          (ArithmeticFunction.moebius p.1 : ℝ) * ArithmeticFunction.vonMangoldt p.2 := by
      rw [sum_sigma']
      refine sum_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
      · intro x hx
        rcases x with ⟨k, c⟩
        simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hx
        simp only [mem_filter, mem_product, Nat.mem_divisors]
        obtain ⟨⟨⟨hk, _⟩, hPk⟩, ⟨hc, _⟩, hcV⟩ := hx
        have hck : c * k ∣ d := by
          obtain ⟨q, hq⟩ := hc
          have h1 := Nat.mul_div_cancel' hk
          exact ⟨q, by rw [← h1, hq]; ring⟩
        have hcd : c ∣ d := dvd_trans (dvd_mul_right c k) hck
        exact ⟨⟨⟨hcd, hd0⟩, ⟨hk, hd0⟩⟩, hck, hcV, hPk⟩
      · intro x1 _ x2 _ h; rcases x1; rcases x2; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
      · intro p hp
        rcases p with ⟨c, k⟩
        simp only [mem_filter, mem_product, Nat.mem_divisors] at hp
        obtain ⟨⟨⟨hc, _⟩, ⟨hk, _⟩⟩, hck, hcV, hPk⟩ := hp
        have hk0 : 0 < k := Nat.pos_of_dvd_of_pos hk (Nat.pos_of_ne_zero hd0)
        have hcd : c ∣ d / k := by
          obtain ⟨q, hq⟩ := hck
          refine ⟨q, ?_⟩
          have : k * (d / k) = k * (c * q) := by
            rw [Nat.mul_div_cancel' hk, hq]; ring
          exact Nat.eq_of_mul_eq_mul_left hk0 this
        have hdk0 : d / k ≠ 0 := by
          have := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hk) hk0; omega
        refine ⟨⟨k, c⟩, ?_, rfl⟩
        simp only [mem_sigma, mem_filter, Nat.mem_divisors]
        exact ⟨⟨⟨hk, hd0⟩, hPk⟩, ⟨hcd, hdk0⟩, hcV⟩
      · intro x _; ring
    rw [hL, hR]
  have hT2 : ∑ m ∈ d.divisors with m ≤ U * V, vC U V m =
      ∑ c ∈ d.divisors with c ≤ V, (ArithmeticFunction.moebius c : ℝ) *
        ∑ k ∈ (d / c).divisors with k ≤ U, ArithmeticFunction.vonMangoldt k := by
    unfold vC
    rw [sum_sigma']
    have hR : ∑ c ∈ d.divisors with c ≤ V, (ArithmeticFunction.moebius c : ℝ) *
          ∑ k ∈ (d / c).divisors with k ≤ U, ArithmeticFunction.vonMangoldt k =
        ∑ p ∈ (d.divisors ×ˢ d.divisors).filter (fun p => p.1 * p.2 ∣ d ∧ p.1 ≤ V ∧ p.2 ≤ U),
          (ArithmeticFunction.moebius p.1 : ℝ) * ArithmeticFunction.vonMangoldt p.2 := by
      simp_rw [mul_sum]
      rw [sum_sigma']
      refine sum_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
      · intro x hx
        rcases x with ⟨c, k⟩
        simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hx
        simp only [mem_filter, mem_product, Nat.mem_divisors]
        obtain ⟨⟨⟨hc, _⟩, hcV⟩, ⟨hk, _⟩, hkU⟩ := hx
        have hck : c * k ∣ d := by
          obtain ⟨q, hq⟩ := hk
          have h1 := Nat.mul_div_cancel' hc
          exact ⟨q, by rw [← h1, hq]; ring⟩
        exact ⟨⟨⟨hc, hd0⟩, ⟨dvd_trans (dvd_mul_left k c) hck, hd0⟩⟩, hck, hcV, hkU⟩
      · intro x1 _ x2 _ h; rcases x1; rcases x2; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
      · intro p hp
        rcases p with ⟨c, k⟩
        simp only [mem_filter, mem_product, Nat.mem_divisors] at hp
        obtain ⟨⟨⟨hc, _⟩, ⟨hk, _⟩⟩, hck, hcV, hkU⟩ := hp
        have hc0 : 0 < c := Nat.pos_of_dvd_of_pos hc (Nat.pos_of_ne_zero hd0)
        have hkd : k ∣ d / c := by
          obtain ⟨q, hq⟩ := hck
          refine ⟨q, ?_⟩
          have : c * (d / c) = c * (k * q) := by rw [Nat.mul_div_cancel' hc, hq]; ring
          exact Nat.eq_of_mul_eq_mul_left hc0 this
        have hdc0 : d / c ≠ 0 := by
          have := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hc) hc0; omega
        refine ⟨⟨c, k⟩, ?_, rfl⟩
        simp only [mem_sigma, mem_filter, Nat.mem_divisors]
        exact ⟨⟨⟨hc, hd0⟩, hcV⟩, ⟨hkd, hdc0⟩, hkU⟩
      · intro _ _; rfl
    rw [hR]
    refine sum_bij (fun x _ => (x.2, x.1 / x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      rcases x with ⟨m, c⟩
      simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hx
      obtain ⟨⟨⟨hm, _⟩, _⟩, ⟨hcm, _⟩, hcV, hmcU⟩ := hx
      have hmul : c * (m / c) = m := Nat.mul_div_cancel' hcm
      have hck : c * (m / c) ∣ d := by rwa [hmul]
      simp only [mem_filter, mem_product, Nat.mem_divisors]
      exact ⟨⟨⟨dvd_trans hcm hm, hd0⟩, ⟨dvd_trans (dvd_mul_left (m / c) c) hck, hd0⟩⟩, hck, hcV, hmcU⟩
    · intro x1 hx1 x2 hx2 h
      rcases x1 with ⟨m1, c1⟩; rcases x2 with ⟨m2, c2⟩
      simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hx1 hx2
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, hdiv⟩ := h
      have hm1 : m1 = c1 * (m1 / c1) := (Nat.mul_div_cancel' hx1.2.1.1).symm
      have hm2 : m2 = c1 * (m2 / c1) := (Nat.mul_div_cancel' hx2.2.1.1).symm
      rw [hm1, hm2, hdiv]
    · intro p hp
      rcases p with ⟨c, k⟩
      simp only [mem_filter, mem_product, Nat.mem_divisors] at hp
      obtain ⟨⟨⟨hc, _⟩, ⟨hk, _⟩⟩, hck, hcV, hkU⟩ := hp
      have hc0 : 0 < c := Nat.pos_of_dvd_of_pos hc (Nat.pos_of_ne_zero hd0)
      have hk0 : 0 < k := Nat.pos_of_dvd_of_pos hk (Nat.pos_of_ne_zero hd0)
      have hck_ne : c * k ≠ 0 := Nat.mul_ne_zero hc0.ne' hk0.ne'
      have hck_le : c * k ≤ U * V := by
        calc c * k ≤ V * U := Nat.mul_le_mul hcV hkU
          _ = U * V := mul_comm V U
      refine ⟨⟨c * k, c⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_filter, Nat.mem_divisors]
        exact ⟨⟨⟨hck, hd0⟩, hck_le⟩, ⟨dvd_mul_right c k, hck_ne⟩, hcV, by rwa [Nat.mul_div_cancel_left k hc0]⟩
      · simp [Nat.mul_div_cancel_left k hc0]
    · intro _ _; rfl
  have hT1_split : ∑ c ∈ d.divisors with c ≤ V, (ArithmeticFunction.moebius c : ℝ) *
        ∑ k ∈ (d / c).divisors, ArithmeticFunction.vonMangoldt k =
      (∑ c ∈ d.divisors with c ≤ V, (ArithmeticFunction.moebius c : ℝ) *
        ∑ k ∈ (d / c).divisors with k ≤ U, ArithmeticFunction.vonMangoldt k) +
      (∑ c ∈ d.divisors with c ≤ V, (ArithmeticFunction.moebius c : ℝ) *
        ∑ k ∈ (d / c).divisors with U < k, ArithmeticFunction.vonMangoldt k) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [← mul_add]
    congr 1
    have hp := Finset.sum_filter_add_sum_filter_not (d / c).divisors (fun k => k ≤ U)
      ArithmeticFunction.vonMangoldt
    have hgt : ((d / c).divisors.filter fun k => ¬ k ≤ U) =
        (d / c).divisors.filter fun k => U < k := by
      ext k; simp only [mem_filter, not_le]
    rw [hgt] at hp
    exact hp.symm
  rw [hT1, hT1_split, hT2, hT3, hswap (fun k => U < k)]
  ring

private lemma abel_sum_Icc_mono {L : ℕ} (hL1 : 1 ≤ L) (w : ℕ → ℝ) (hw_nn : ∀ k ∈ Icc 1 L, 0 ≤ w k)
    (hw_mono : ∀ k, 1 ≤ k → k < L → w k ≤ w (k + 1))
    (g : ℕ → ℂ) (B : ℝ) (_hB : 0 ≤ B)
    (hpart : ∀ a b, 1 ≤ a → a ≤ b → b ≤ L → ‖∑ k ∈ Icc a b, g k‖ ≤ B) :
    ‖∑ k ∈ Icc 1 L, (w k : ℂ) * g k‖ ≤ w L * B := by
  let S : ℕ → ℂ := fun n => ∑ k ∈ Icc 1 n, g k
  have hS0 : S 0 = 0 := by simp [S]
  have hS_step : ∀ k ≥ 1, g k = S k - S (k - 1) := by
    intro k hk
    simp only [S]
    have hsplit : Icc 1 k = insert k (Icc 1 (k - 1)) := by
      ext m; simp only [mem_Icc, mem_insert]; omega
    have hnot : k ∉ Icc 1 (k - 1) := by simp; omega
    rw [hsplit, sum_insert hnot]; ring
  have htel : ∑ k ∈ Icc 1 L, (w k : ℂ) * g k =
      (w L : ℂ) * S L - ∑ k ∈ Ico 1 L, (((w (k + 1) - w k : ℝ) : ℂ)) * S k := by
    have hrew : ∑ k ∈ Icc 1 L, (w k : ℂ) * g k =
        (∑ k ∈ Icc 1 L, (w k : ℂ) * S k) - (∑ k ∈ Icc 1 L, (w k : ℂ) * S (k - 1)) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun k hk => ?_
      rw [hS_step k (mem_Icc.mp hk).1, mul_sub]
    rw [hrew]
    have h1 : ∑ k ∈ Icc 1 L, (w k : ℂ) * S k = (w L : ℂ) * S L + ∑ k ∈ Ico 1 L, (w k : ℂ) * S k := by
      have hs : Icc 1 L = insert L (Ico 1 L) := by
        ext m; simp only [mem_Icc, mem_insert, mem_Ico]; omega
      rw [hs, sum_insert (by simp)]
    have h2 : ∑ k ∈ Icc 1 L, (w k : ℂ) * S (k - 1) = ∑ k ∈ Ico 1 L, (w (k + 1) : ℂ) * S k := by
      have hs : Icc 1 L = insert 1 (Icc 2 L) := by
        ext m; simp only [mem_Icc, mem_insert]; omega
      rw [hs, sum_insert (by simp), show 1 - 1 = 0 by omega, hS0, mul_zero, zero_add]
      refine sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [mem_Icc] at hk; rw [mem_Ico]; omega
      · intro k1 hk1 k2 hk2 heq; rw [mem_Icc] at hk1 hk2; omega
      · intro k hk; rw [mem_Ico] at hk; refine ⟨k + 1, by rw [mem_Icc]; omega, by omega⟩
      · intro k hk; rw [mem_Icc] at hk; rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
    rw [h1, h2]
    have hdiff : ∑ k ∈ Ico 1 L, (((w (k + 1) - w k : ℝ) : ℂ)) * S k =
        (∑ k ∈ Ico 1 L, (w (k + 1) : ℂ) * S k) - (∑ k ∈ Ico 1 L, (w k : ℂ) * S k) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun k _ => by push_cast; ring
    rw [hdiff]; ring
  have hS_bound : ∀ k ∈ Icc 1 L, ‖S k‖ ≤ B := fun k hk =>
    hpart 1 k (by omega) (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
  have htel2 : ∑ k ∈ Icc 1 L, (w k : ℂ) * g k =
      (w 1 : ℂ) * S L + ∑ k ∈ Ico 1 L, (((w (k + 1) - w k : ℝ) : ℂ)) * (S L - S k) := by
    have hdiff_sum : ∑ k ∈ Ico 1 L, (((w (k + 1) - w k : ℝ) : ℂ)) = ((w L - w 1 : ℝ) : ℂ) := by
      have hR : ∑ k ∈ Ico 1 L, (w (k + 1) - w k) = w L - w 1 :=
        Finset.sum_Ico_sub w hL1
      rw [← Complex.ofReal_sum, hR]
    calc ∑ k ∈ Icc 1 L, (w k : ℂ) * g k
        = (w L : ℂ) * S L - ∑ k ∈ Ico 1 L, (((w (k + 1) - w k : ℝ) : ℂ)) * S k := htel
      _ = (w 1 : ℂ) * S L + ((w L - w 1 : ℝ) : ℂ) * S L -
            ∑ k ∈ Ico 1 L, (((w (k + 1) - w k : ℝ) : ℂ)) * S k := by push_cast; ring
      _ = (w 1 : ℂ) * S L + (∑ k ∈ Ico 1 L, (((w (k + 1) - w k : ℝ) : ℂ))) * S L -
            ∑ k ∈ Ico 1 L, (((w (k + 1) - w k : ℝ) : ℂ)) * S k := by rw [hdiff_sum]
      _ = (w 1 : ℂ) * S L + ∑ k ∈ Ico 1 L, (((w (k + 1) - w k : ℝ) : ℂ)) * (S L - S k) := by
            rw [sum_mul, add_sub_assoc, ← sum_sub_distrib]
            congr 1; refine sum_congr rfl fun k _ => by ring
  rw [htel2]
  have hSL_sub : ∀ k ∈ Ico 1 L, ‖S L - S k‖ ≤ B := by
    intro k hk
    rw [mem_Ico] at hk
    have hdiff : S L - S k = ∑ m ∈ Icc (k + 1) L, g m := by
      simp only [S]
      have hsplit : Icc 1 L = Icc 1 k ∪ Icc (k + 1) L := by
        ext m; simp only [mem_Icc, mem_union]; omega
      have hdisj : Disjoint (Icc 1 k) (Icc (k + 1) L) := by
        rw [disjoint_left]; intro m hm1 hm2; rw [mem_Icc] at hm1 hm2; omega
      rw [hsplit, sum_union hdisj]; ring
    rw [hdiff]
    exact hpart (k + 1) L (by omega) (by omega) le_rfl
  have hw1_nn : 0 ≤ w 1 := hw_nn 1 (by rw [mem_Icc]; omega)
  calc ‖(w 1 : ℂ) * S L + ∑ k ∈ Ico 1 L, (((w (k + 1) - w k : ℝ) : ℂ)) * (S L - S k)‖
      ≤ ‖(w 1 : ℂ) * S L‖ + ‖∑ k ∈ Ico 1 L, (((w (k + 1) - w k : ℝ) : ℂ)) * (S L - S k)‖ :=
        norm_add_le _ _
    _ ≤ w 1 * B + ∑ k ∈ Ico 1 L, (w (k + 1) - w k) * B := by
        gcongr
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw1_nn]
          exact mul_le_mul_of_nonneg_left (hS_bound L (by rw [mem_Icc]; omega)) hw1_nn
        · calc ‖∑ k ∈ Ico 1 L, (((w (k + 1) - w k : ℝ) : ℂ)) * (S L - S k)‖
              ≤ ∑ k ∈ Ico 1 L, ‖(((w (k + 1) - w k : ℝ) : ℂ)) * (S L - S k)‖ := norm_sum_le _ _
            _ ≤ ∑ k ∈ Ico 1 L, (w (k + 1) - w k) * B := by
                refine sum_le_sum fun k hk => ?_
                rw [mem_Ico] at hk
                have hdn : 0 ≤ w (k + 1) - w k := sub_nonneg.mpr (hw_mono k hk.1 hk.2)
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdn]
                exact mul_le_mul_of_nonneg_left (hSL_sub k (mem_Ico.mpr hk)) hdn
    _ = w 1 * B + (w L - w 1) * B := by
        rw [← sum_mul, Finset.sum_Ico_sub w hL1]
    _ = w L * B := by ring

private lemma abel_sum_Ico_antitone {M N : ℕ} (hM : 1 ≤ M) (hMN : M < N)
    (w : ℕ → ℝ) (hw_nn : ∀ k ∈ Ico M N, 0 ≤ w k)
    (hw_anti : ∀ k, M ≤ k → k + 1 < N → w (k + 1) ≤ w k)
    (g : ℕ → ℂ) (B : ℝ) (_hB : 0 ≤ B)
    (hpart : ∀ n, M ≤ n → n ≤ N → ‖∑ k ∈ Ico M n, g k‖ ≤ B) :
    ‖∑ k ∈ Ico M N, (w k : ℂ) * g k‖ ≤ w M * B := by
  have hlt : M < N := hMN
  let S : ℕ → ℂ := fun n => ∑ k ∈ Ico M n, g k
  have hSM : S M = 0 := by simp [S]
  have hstep : ∀ k, M ≤ k → g k = S (k + 1) - S k := by
    intro k hk
    simp only [S]
    have hsplit : Ico M (k + 1) = insert k (Ico M k) := by
      ext m; simp only [mem_Ico, mem_insert]; omega
    rw [hsplit, sum_insert (by simp)]; ring
  have htel : ∑ k ∈ Ico M N, (w k : ℂ) * g k =
      (w (N - 1) : ℂ) * S N + ∑ k ∈ Ico M (N - 1), (((w k - w (k + 1) : ℝ) : ℂ)) * S (k + 1) := by
    have hrew : ∑ k ∈ Ico M N, (w k : ℂ) * g k =
        (∑ k ∈ Ico M N, (w k : ℂ) * S (k + 1)) - (∑ k ∈ Ico M N, (w k : ℂ) * S k) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun k hk => by rw [hstep k (mem_Ico.mp hk).1, mul_sub]
    rw [hrew]
    have h1 : ∑ k ∈ Ico M N, (w k : ℂ) * S (k + 1) =
        (w (N - 1) : ℂ) * S N + ∑ k ∈ Ico M (N - 1), (w k : ℂ) * S (k + 1) := by
      have hs : Ico M N = insert (N - 1) (Ico M (N - 1)) := by
        ext m; simp only [mem_Ico, mem_insert]; omega
      rw [hs, sum_insert (by simp), show N - 1 + 1 = N by omega]
    have h2 : ∑ k ∈ Ico M N, (w k : ℂ) * S k = ∑ k ∈ Ico M (N - 1), (w (k + 1) : ℂ) * S (k + 1) := by
      have hs : Ico M N = insert M (Ico (M + 1) N) := by
        ext m; simp only [mem_Ico, mem_insert]; omega
      rw [hs, sum_insert (by simp), hSM, mul_zero, zero_add]
      refine sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [mem_Ico] at hk ⊢; omega
      · intro k1 hk1 k2 hk2 heq; rw [mem_Ico] at hk1 hk2; omega
      · intro k hk; rw [mem_Ico] at hk; refine ⟨k + 1, by rw [mem_Ico]; omega, by omega⟩
      · intro k hk; rw [mem_Ico] at hk; rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
    rw [h1, h2]
    have hdiff : ∑ k ∈ Ico M (N - 1), (((w k - w (k + 1) : ℝ) : ℂ)) * S (k + 1) =
        (∑ k ∈ Ico M (N - 1), (w k : ℂ) * S (k + 1)) -
        (∑ k ∈ Ico M (N - 1), (w (k + 1) : ℂ) * S (k + 1)) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun k _ => by push_cast; ring
    rw [hdiff]; ring
  rw [htel]
  have hwN_nn : 0 ≤ w (N - 1) := hw_nn (N - 1) (by rw [mem_Ico]; omega)
  calc ‖(w (N - 1) : ℂ) * S N + ∑ k ∈ Ico M (N - 1), (((w k - w (k + 1) : ℝ) : ℂ)) * S (k + 1)‖
      ≤ ‖(w (N - 1) : ℂ) * S N‖ +
          ‖∑ k ∈ Ico M (N - 1), (((w k - w (k + 1) : ℝ) : ℂ)) * S (k + 1)‖ := norm_add_le _ _
    _ ≤ w (N - 1) * B + ∑ k ∈ Ico M (N - 1), (w k - w (k + 1)) * B := by
        gcongr
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwN_nn]
          exact mul_le_mul_of_nonneg_left (hpart N hlt.le le_rfl) hwN_nn
        · calc ‖∑ k ∈ Ico M (N - 1), (((w k - w (k + 1) : ℝ) : ℂ)) * S (k + 1)‖
              ≤ ∑ k ∈ Ico M (N - 1), ‖(((w k - w (k + 1) : ℝ) : ℂ)) * S (k + 1)‖ := norm_sum_le _ _
            _ ≤ ∑ k ∈ Ico M (N - 1), (w k - w (k + 1)) * B := by
                refine sum_le_sum fun k hk => ?_
                rw [mem_Ico] at hk
                have hdn : 0 ≤ w k - w (k + 1) := sub_nonneg.mpr (hw_anti k hk.1 (by omega))
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdn]
                exact mul_le_mul_of_nonneg_left (hpart (k + 1) (by omega) (by omega)) hdn
    _ = w (N - 1) * B + (w M - w (N - 1)) * B := by
        rw [← sum_mul]
        have hsub : ∑ k ∈ Ico M (N - 1), (w k - w (k + 1)) = w M - w (N - 1) := by
          have := Finset.sum_Ico_sub w (show M ≤ N - 1 by omega)
          have hneg : ∑ k ∈ Ico M (N - 1), (w k - w (k + 1)) =
              -(∑ k ∈ Ico M (N - 1), (w (k + 1) - w k)) := by
            rw [← Finset.sum_neg_distrib]; refine sum_congr rfl fun k _ => by ring
          rw [hneg, this]; ring
        rw [hsub]
    _ = w M * B := by ring

private lemma sum_Ioc_divisors_swap (U M : ℕ) (F : ℕ → ℕ → ℂ) :
    ∑ d ∈ Ioc U M, ∑ m ∈ d.divisors, F m (d / m) =
      ∑ m ∈ Icc 1 M, ∑ k ∈ Icc (U / m + 1) (M / m), F m k := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij (fun x _ => ⟨x.2, x.1 / x.2⟩) ?_ ?_ ?_ ?_
  · intro x hx
    rcases x with ⟨d, m⟩
    simp only [mem_sigma, mem_Ioc, Nat.mem_divisors, mem_Icc] at hx ⊢
    obtain ⟨⟨hUd, hdM⟩, hmd, hd0⟩ := hx
    have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hmd (by omega)
    have hmul : m * (d / m) = d := Nat.mul_div_cancel' hmd
    have hdm_gt : U / m < d / m := by
      by_contra hle
      have h1 : d / m ≤ U / m := by omega
      have h2 : m * (d / m) ≤ m * (U / m) := Nat.mul_le_mul_left m h1
      have h3 : m * (U / m) ≤ U := by rw [mul_comm]; exact Nat.div_mul_le_self U m
      omega
    have hdm_le : d / m ≤ M / m := (Nat.le_div_iff_mul_le hm_pos).mpr (by rw [mul_comm, hmul]; exact hdM)
    exact ⟨⟨hm_pos, le_trans (Nat.le_of_dvd (by omega) hmd) hdM⟩, by omega, hdm_le⟩
  · intro x1 hx1 x2 hx2 h
    rcases x1 with ⟨d1, m1⟩; rcases x2 with ⟨d2, m2⟩
    simp only [mem_sigma, Nat.mem_divisors] at hx1 hx2
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    obtain ⟨rfl, hdiv⟩ := h
    have hd1 : d1 = m1 * (d1 / m1) := (Nat.mul_div_cancel' hx1.2.1).symm
    have hd2 : d2 = m1 * (d2 / m1) := (Nat.mul_div_cancel' hx2.2.1).symm
    rw [hd1, hd2, hdiv]
  · intro y hy
    rcases y with ⟨m, k⟩
    simp only [mem_sigma, mem_Icc] at hy
    obtain ⟨⟨hm1, hmM⟩, hk1, hk2⟩ := hy
    have hmk_gt : U < m * k := by
      have h1 : U < m * (U / m + 1) := by
        have hdm := Nat.div_add_mod U m
        have hmod := Nat.mod_lt U hm1
        nlinarith
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left m hk1)
    have hmk_le : m * k ≤ M := by
      calc m * k ≤ m * (M / m) := Nat.mul_le_mul_left m hk2
        _ ≤ M := by rw [mul_comm]; exact Nat.div_mul_le_self M m
    refine ⟨⟨m * k, m⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_Ioc, Nat.mem_divisors]
      exact ⟨⟨hmk_gt, hmk_le⟩, dvd_mul_right m k, by omega⟩
    · simp [Nat.mul_div_cancel_left k hm1]
  · intro _ _; rfl

private lemma vaughan_exp_sum_split (α : ℝ) {U V M : ℕ} (_hU : U ≤ M) :
    ∑ d ∈ Ioc U M, (ArithmeticFunction.vonMangoldt d : ℂ) * e (α * (d : ℝ)) =
      (∑ m ∈ Icc 1 (min V M), ((ArithmeticFunction.moebius m : ℝ) : ℂ) *
        ∑ k ∈ Icc (U / m + 1) (M / m), ((Real.log (k : ℝ) : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ))) -
      (∑ m ∈ Icc 1 (min (U * V) M), ((vC U V m : ℝ) : ℂ) *
        ∑ k ∈ Icc (U / m + 1) (M / m), e (α * (m : ℝ) * (k : ℝ))) +
      (∑ m ∈ Ioc U M, (ArithmeticFunction.vonMangoldt m : ℂ) *
        ∑ k ∈ Ioc V (M / m), ((vB V k : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ))) := by
  have hpt : ∀ d ∈ Ioc U M, (ArithmeticFunction.vonMangoldt d : ℂ) * e (α * (d : ℝ)) =
      (∑ m ∈ d.divisors, (if m ≤ V then ((ArithmeticFunction.moebius m : ℝ) : ℂ) *
          ((Real.log ((d / m : ℕ) : ℝ) : ℝ) : ℂ) * e (α * (m : ℝ) * ((d / m : ℕ) : ℝ)) else 0)) -
      (∑ m ∈ d.divisors, (if m ≤ U * V then ((vC U V m : ℝ) : ℂ) *
          e (α * (m : ℝ) * ((d / m : ℕ) : ℝ)) else 0)) +
      (∑ m ∈ d.divisors, (if U < m then (ArithmeticFunction.vonMangoldt m : ℂ) *
          ((vB V (d / m) : ℝ) : ℂ) * e (α * (m : ℝ) * ((d / m : ℕ) : ℝ)) else 0)) := by
    intro d hd
    have hUd : U < d := (mem_Ioc.mp hd).1
    have hv := vaughan_identity U V d hUd
    have hvC : (ArithmeticFunction.vonMangoldt d : ℂ) =
        (∑ m ∈ d.divisors with m ≤ V, ((ArithmeticFunction.moebius m : ℝ) : ℂ) *
          ((Real.log ((d / m : ℕ) : ℝ) : ℝ) : ℂ)) -
        (∑ m ∈ d.divisors with m ≤ U * V, ((vC U V m : ℝ) : ℂ)) +
        (∑ m ∈ d.divisors with U < m, (ArithmeticFunction.vonMangoldt m : ℂ) *
          ((vB V (d / m) : ℝ) : ℂ)) := by exact_mod_cast hv
    rw [hvC, add_mul, sub_mul]
    have hmul_e : ∀ m ∈ d.divisors, (m : ℝ) * ((d / m : ℕ) : ℝ) = (d : ℝ) := by
      intro m hm
      exact_mod_cast Nat.mul_div_cancel' (Nat.mem_divisors.mp hm).1
    congr 1
    · congr 1
      · rw [sum_mul, sum_filter]
        refine sum_congr rfl fun m hm => ?_
        split_ifs
        · rw [mul_assoc α, hmul_e m hm]
        · rfl
      · rw [sum_mul, sum_filter]
        refine sum_congr rfl fun m hm => ?_
        split_ifs
        · rw [mul_assoc α, hmul_e m hm]
        · rfl
    · rw [sum_mul, sum_filter]
      refine sum_congr rfl fun m hm => ?_
      split_ifs
      · rw [mul_assoc α, hmul_e m hm]
      · rfl
  rw [sum_congr rfl hpt, sum_add_distrib, sum_sub_distrib]
  rw [sum_Ioc_divisors_swap U M (fun m k => if m ≤ V then ((ArithmeticFunction.moebius m : ℝ) : ℂ) *
        ((Real.log (k : ℝ) : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ)) else 0),
      sum_Ioc_divisors_swap U M (fun m k => if m ≤ U * V then ((vC U V m : ℝ) : ℂ) *
        e (α * (m : ℝ) * (k : ℝ)) else 0),
      sum_Ioc_divisors_swap U M (fun m k => if U < m then (ArithmeticFunction.vonMangoldt m : ℂ) *
        ((vB V k : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ)) else 0)]
  congr 1
  · congr 1
    · have h1 : ∑ m ∈ Icc 1 M, ∑ k ∈ Icc (U / m + 1) (M / m),
          (if m ≤ V then ((ArithmeticFunction.moebius m : ℝ) : ℂ) *
            ((Real.log (k : ℝ) : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ)) else 0) =
          ∑ m ∈ (Icc 1 M).filter (· ≤ V), ((ArithmeticFunction.moebius m : ℝ) : ℂ) *
            ∑ k ∈ Icc (U / m + 1) (M / m), ((Real.log (k : ℝ) : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ)) := by
        rw [sum_filter]
        refine sum_congr rfl fun m _ => ?_
        split_ifs
        · rw [mul_sum]; refine sum_congr rfl fun k _ => by ring
        · simp
      rw [h1]
      congr 1
      ext m; simp only [mem_filter, mem_Icc]; omega
    · have h2 : ∑ m ∈ Icc 1 M, ∑ k ∈ Icc (U / m + 1) (M / m),
          (if m ≤ U * V then ((vC U V m : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ)) else 0) =
          ∑ m ∈ (Icc 1 M).filter (· ≤ U * V), ((vC U V m : ℝ) : ℂ) *
            ∑ k ∈ Icc (U / m + 1) (M / m), e (α * (m : ℝ) * (k : ℝ)) := by
        rw [sum_filter]
        refine sum_congr rfl fun m _ => ?_
        split_ifs
        · rw [mul_sum]
        · simp
      rw [h2]
      congr 1
      ext m; simp only [mem_filter, mem_Icc]; omega
  · have h3 : ∑ m ∈ Icc 1 M, ∑ k ∈ Icc (U / m + 1) (M / m),
        (if U < m then (ArithmeticFunction.vonMangoldt m : ℂ) *
          ((vB V k : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ)) else 0) =
        ∑ m ∈ (Icc 1 M).filter (U < ·), (ArithmeticFunction.vonMangoldt m : ℂ) *
          ∑ k ∈ Icc (U / m + 1) (M / m), ((vB V k : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ)) := by
      rw [sum_filter]
      refine sum_congr rfl fun m _ => ?_
      split_ifs
      · rw [mul_sum]; refine sum_congr rfl fun k _ => by ring
      · simp
    rw [h3]
    have hset : (Icc 1 M).filter (U < ·) = Ioc U M := by
      ext m; simp only [mem_filter, mem_Icc, mem_Ioc]; omega
    rw [hset]
    refine sum_congr rfl fun m hm => ?_
    congr 1
    rw [mem_Ioc] at hm
    have hdiv0 : U / m = 0 := Nat.div_eq_of_lt hm.1
    rw [hdiv0, zero_add]
    have hsplit : Icc 1 (M / m) = (Icc 1 (M / m)).filter (· ≤ V) ∪ (Icc 1 (M / m)).filter (V < ·) := by
      ext k; simp only [mem_union, mem_filter, mem_Icc]; omega
    have hdisj : Disjoint ((Icc 1 (M / m)).filter (· ≤ V)) ((Icc 1 (M / m)).filter (V < ·)) := by
      rw [disjoint_filter]; intro k _ h1 h2; omega
    rw [hsplit, sum_union hdisj]
    have hz : ∑ k ∈ (Icc 1 (M / m)).filter (· ≤ V), ((vB V k : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ)) = 0 := by
      refine sum_eq_zero fun k hk => by rw [vB_eq_zero_of_le (mem_filter.mp hk).2]; simp
    rw [hz, zero_add]
    congr 1
    ext k; simp only [mem_filter, mem_Icc, mem_Ioc]; omega

private lemma vaughan_typeII_block_bound (α : ℝ) {a q M D V : ℕ}
    (hα : α = (a : ℝ) / (q : ℝ)) (hM : 2 ≤ M) (hD : 1 ≤ D) (hV : 1 ≤ V)
    (hq : 1 ≤ q) (hcop : Nat.Coprime a q) :
    let L := M / D
    ‖∑ m ∈ Ioc D (min (2 * D) M), (ArithmeticFunction.vonMangoldt m : ℂ) *
        ∑ k ∈ Ioc V (M / m), ((vB V k : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ))‖ ^ 2 ≤
      ((D : ℝ) * Real.log (M : ℝ) ^ 2) *
        ((L : ℝ) * (1 + Real.log ((max L 1 : ℕ) : ℝ)) ^ 3) *
        (((L / q + 1 : ℕ) : ℝ) * ((D : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) := by
  intro L
  set S_m := Ioc D (min (2 * D) M)
  have hCS : ‖∑ m ∈ S_m, (ArithmeticFunction.vonMangoldt m : ℂ) *
        ∑ k ∈ Ioc V (M / m), ((vB V k : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ))‖ ^ 2 ≤
      (∑ m ∈ S_m, ArithmeticFunction.vonMangoldt m ^ 2) *
        (∑ m ∈ S_m, ‖∑ k ∈ Ioc V (M / m), ((vB V k : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ))‖ ^ 2) := by
    have htri : ‖∑ m ∈ S_m, (ArithmeticFunction.vonMangoldt m : ℂ) *
          ∑ k ∈ Ioc V (M / m), ((vB V k : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ))‖ ≤
        ∑ m ∈ S_m, ArithmeticFunction.vonMangoldt m *
          ‖∑ k ∈ Ioc V (M / m), ((vB V k : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ))‖ := by
      calc _ ≤ ∑ m ∈ S_m, ‖(ArithmeticFunction.vonMangoldt m : ℂ) *
                ∑ k ∈ Ioc V (M / m), ((vB V k : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ))‖ := norm_sum_le _ _
        _ = _ := by
            refine sum_congr rfl fun m _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) htri 2)
      (Finset.sum_mul_sq_le_sq_mul_sq S_m _ _)
  have hfirst : ∑ m ∈ S_m, ArithmeticFunction.vonMangoldt m ^ 2 ≤ (D : ℝ) * Real.log (M : ℝ) ^ 2 := by
    have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
    have hcard : S_m.card ≤ D := by
      simp only [S_m, Nat.card_Ioc]; omega
    calc ∑ m ∈ S_m, ArithmeticFunction.vonMangoldt m ^ 2
        ≤ ∑ _m ∈ S_m, Real.log (M : ℝ) ^ 2 := by
          refine sum_le_sum fun m hm => ?_
          have hmM : m ≤ M := le_trans (mem_Ioc.mp hm).2 (min_le_right _ _)
          have hm1 : 1 ≤ m := by have := (mem_Ioc.mp hm).1; omega
          have h1 : ArithmeticFunction.vonMangoldt m ≤ Real.log (M : ℝ) :=
            le_trans ArithmeticFunction.vonMangoldt_le_log
              (Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hmM))
          exact pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg h1 2
      _ = (S_m.card : ℝ) * Real.log (M : ℝ) ^ 2 := by simp
      _ ≤ (D : ℝ) * Real.log (M : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
  -- Expand the second factor
  have hsecond : ∑ m ∈ S_m, ‖∑ k ∈ Ioc V (M / m), ((vB V k : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ))‖ ^ 2 ≤
      ((L : ℝ) * (1 + Real.log ((max L 1 : ℕ) : ℝ)) ^ 3) *
        (((L / q + 1 : ℕ) : ℝ) * ((D : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) := by
    by_cases hL0 : L = 0
    · have hzero : ∀ m ∈ S_m, Ioc V (M / m) = ∅ := by
        intro m hm
        have hmD : D < m := (mem_Ioc.mp hm).1
        have hdm : M / m ≤ L := Nat.div_le_div_left hmD.le hD
        rw [hL0] at hdm
        exact Ioc_eq_empty (by omega)
      have hsum0 : ∑ m ∈ S_m, ‖∑ k ∈ Ioc V (M / m), ((vB V k : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ))‖ ^ 2 = 0 := by
        refine sum_eq_zero fun m hm => by rw [hzero m hm]; simp
      rw [hsum0, hL0]; simp
    · have hL1 : 1 ≤ L := Nat.pos_of_ne_zero hL0
      have hmaxL : max L 1 = L := max_eq_left hL1
      rw [hmaxL]
      have hC_expand : ((∑ m ∈ S_m, ‖∑ k ∈ Ioc V (M / m), ((vB V k : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ))‖ ^ 2 : ℝ) : ℂ) =
          ∑ k1 ∈ Ioc V L, ∑ k2 ∈ Ioc V L,
            ((vB V k1 * vB V k2 : ℝ) : ℂ) *
              ∑ m ∈ Ico (D + 1) (min (min (2 * D) M) (min (M / k1) (M / k2)) + 1),
                e (α * (((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * (m : ℝ)) := by
        rw [Complex.ofReal_sum]
        have hstep1 : ∀ m ∈ S_m,
            ((‖∑ k ∈ Ioc V (M / m), ((vB V k : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ))‖ ^ 2 : ℝ) : ℂ) =
            ∑ k1 ∈ Ioc V L, ∑ k2 ∈ Ioc V L,
              if m ≤ M / k1 ∧ m ≤ M / k2 then
                ((vB V k1 * vB V k2 : ℝ) : ℂ) * e (α * (((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * (m : ℝ))
              else 0 := by
          intro m hm
          have hmD : D < m := (mem_Ioc.mp hm).1
          have hm0 : 0 < m := by omega
          have hsub : Ioc V (M / m) ⊆ Ioc V L := by
            intro k hk; rw [mem_Ioc] at hk ⊢
            exact ⟨hk.1, le_trans hk.2 (Nat.div_le_div_left hmD.le hD)⟩
          have hsq : ((‖∑ k ∈ Ioc V (M / m), ((vB V k : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ))‖ ^ 2 : ℝ) : ℂ) =
              ∑ k1 ∈ Ioc V (M / m), ∑ k2 ∈ Ioc V (M / m),
                ((vB V k1 * vB V k2 : ℝ) : ℂ) * e (α * (((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * (m : ℝ)) := by
            rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul]
            refine sum_congr rfl fun k1 _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun k2 _ => ?_
            rw [map_mul, Complex.conj_ofReal, ← e_neg]
            have he : e (α * (m : ℝ) * (k1 : ℝ)) * e (-(α * (m : ℝ) * (k2 : ℝ))) =
                e (α * (((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * (m : ℝ)) := by
              rw [← e_add]; congr 1; push_cast; ring
            calc ((vB V k1 : ℝ) : ℂ) * e (α * (m : ℝ) * (k1 : ℝ)) *
                    (((vB V k2 : ℝ) : ℂ) * e (-(α * (m : ℝ) * (k2 : ℝ))))
                = ((vB V k1 * vB V k2 : ℝ) : ℂ) *
                    (e (α * (m : ℝ) * (k1 : ℝ)) * e (-(α * (m : ℝ) * (k2 : ℝ)))) := by push_cast; ring
              _ = _ := by rw [he]
          rw [hsq]
          have hiff : ∀ k ∈ Ioc V L, k ≤ M / m ↔ m ≤ M / k := by
            intro k hk
            have hk0 : 0 < k := by have := (mem_Ioc.mp hk).1; omega
            rw [Nat.le_div_iff_mul_le hm0, Nat.le_div_iff_mul_le hk0, mul_comm]
          rw [← Finset.sum_subset hsub (fun k1 hk1 hnot => by
            refine sum_eq_zero fun k2 hk2 => ?_
            have : ¬ k1 ≤ M / m := fun h => hnot (mem_Ioc.mpr ⟨(mem_Ioc.mp hk1).1, h⟩)
            rw [if_neg (fun h => this ((hiff k1 hk1).mpr h.1))]) ]
          refine sum_congr rfl fun k1 hk1 => ?_
          have hk1_le : m ≤ M / k1 := (hiff k1 (hsub hk1)).mp (mem_Ioc.mp hk1).2
          rw [← Finset.sum_subset hsub (fun k2 hk2 hnot => by
            have : ¬ k2 ≤ M / m := fun h => hnot (mem_Ioc.mpr ⟨(mem_Ioc.mp hk2).1, h⟩)
            rw [if_neg (fun h => this ((hiff k2 hk2).mpr h.2))]) ]
          refine sum_congr rfl fun k2 hk2 => ?_
          have hk2_le : m ≤ M / k2 := (hiff k2 (hsub hk2)).mp (mem_Ioc.mp hk2).2
          rw [if_pos ⟨hk1_le, hk2_le⟩]
        rw [sum_congr rfl hstep1, Finset.sum_comm]
        refine sum_congr rfl fun k1 _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun k2 _ => ?_
        rw [← sum_filter, ← mul_sum]
        have hdom : S_m.filter (fun m => m ≤ M / k1 ∧ m ≤ M / k2) =
            Ico (D + 1) (min (min (2 * D) M) (min (M / k1) (M / k2)) + 1) := by
          ext m; simp only [S_m, mem_filter, mem_Ioc, mem_Ico]; omega
        rw [hdom]
      let G : ℕ → ℕ → ℝ := fun k1 k2 =>
        ‖∑ m ∈ Ico (D + 1) (min (min (2 * D) M) (min (M / k1) (M / k2)) + 1),
          e (α * (((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * (m : ℝ))‖
      have hG_symm : ∀ k1 k2, G k1 k2 = G k2 k1 := by
        intro k1 k2
        dsimp only [G]
        rw [min_comm (M / k1) (M / k2)]
        have hconj : ∑ m ∈ Ico (D + 1) (min (min (2 * D) M) (min (M / k2) (M / k1)) + 1),
            e (α * (((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * (m : ℝ)) =
            starRingEnd ℂ (∑ m ∈ Ico (D + 1) (min (min (2 * D) M) (min (M / k2) (M / k1)) + 1),
              e (α * (((k2 : ℤ) - (k1 : ℤ) : ℤ) : ℝ) * (m : ℝ))) := by
          rw [map_sum]
          refine sum_congr rfl fun m _ => by
            rw [← e_neg]; congr 1; push_cast; ring
        rw [hconj, Complex.norm_conj]
      have hG_le_D : ∀ k1 k2, G k1 k2 ≤ (D : ℝ) := by
        intro k1 k2
        have h1 := norm_sum_e_Ico_le_card (α * (((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ))
          (D + 1) (min (min (2 * D) M) (min (M / k1) (M / k2)) + 1)
        have h2 : min (min (2 * D) M) (min (M / k1) (M / k2)) + 1 - (D + 1) ≤ D := by omega
        exact le_trans h1 (by exact_mod_cast h2)
      have hG_dist : ∀ k1 k2 : ℕ, ¬ ((q : ℤ) ∣ (k2 : ℤ) + (-(k1 : ℤ))) →
          G k1 k2 ≤ 1 / (2 * distToInt ((a : ℝ) * ((k2 : ℤ) + (-(k1 : ℤ)) : ℝ) / (q : ℝ))) := by
        intro k1 k2 hndvd
        have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
        have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
        have hdist_eq : distToInt (α * (((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ)) =
            distToInt ((a : ℝ) * ((k2 : ℤ) + (-(k1 : ℤ)) : ℝ) / (q : ℝ)) := by
          rw [hα, ← distToInt_neg]
          congr 1; push_cast; ring
        have hdist_pos : 0 < distToInt (α * (((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ)) := by
          rw [hdist_eq]
          by_contra hle
          have h0 : distToInt ((a : ℝ) * ((k2 : ℤ) + (-(k1 : ℤ)) : ℝ) / (q : ℝ)) = 0 :=
            le_antisymm (not_lt.mp hle) (distToInt_nonneg _)
          have hfr0 : Int.fract ((a : ℝ) * ((k2 : ℤ) + (-(k1 : ℤ)) : ℝ) / (q : ℝ)) = 0 := by
            unfold distToInt at h0
            have hlt1 := Int.fract_lt_one ((a : ℝ) * ((k2 : ℤ) + (-(k1 : ℤ)) : ℝ) / (q : ℝ))
            have hnn := Int.fract_nonneg ((a : ℝ) * ((k2 : ℤ) + (-(k1 : ℤ)) : ℝ) / (q : ℝ))
            rcases min_cases (Int.fract ((a : ℝ) * ((k2 : ℤ) + (-(k1 : ℤ)) : ℝ) / (q : ℝ)))
              (1 - Int.fract ((a : ℝ) * ((k2 : ℤ) + (-(k1 : ℤ)) : ℝ) / (q : ℝ))) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
          rw [Int.fract_eq_zero_iff] at hfr0
          obtain ⟨z, hz⟩ := hfr0
          have heqZ : (a : ℤ) * ((k2 : ℤ) + (-(k1 : ℤ))) = (q : ℤ) * z := by
            have hR : (a : ℝ) * ((k2 : ℤ) + (-(k1 : ℤ)) : ℝ) = (q : ℝ) * (z : ℝ) := by
              have := (div_eq_iff hqR.ne').mp hz.symm
              linarith
            exact_mod_cast hR
          have hdvd_a : (q : ℤ) ∣ (a : ℤ) * ((k2 : ℤ) + (-(k1 : ℤ))) := ⟨z, heqZ⟩
          have hcopZ : IsCoprime (q : ℤ) (a : ℤ) := by
            rw [Int.isCoprime_iff_nat_coprime]; exact hcop.symm
          exact hndvd (hcopZ.dvd_of_dvd_mul_left hdvd_a)
        rw [← hdist_eq]
        exact norm_sum_e_Ico_le_inv _ hdist_pos _ _
      have hre_le : ∑ m ∈ S_m, ‖∑ k ∈ Ioc V (M / m), ((vB V k : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ))‖ ^ 2 ≤
          ∑ k1 ∈ Ioc V L, ∑ k2 ∈ Ioc V L, |vB V k1| * |vB V k2| * G k1 k2 := by
        have hre : ∑ m ∈ S_m, ‖∑ k ∈ Ioc V (M / m), ((vB V k : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ))‖ ^ 2 =
            (((∑ m ∈ S_m, ‖∑ k ∈ Ioc V (M / m), ((vB V k : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ))‖ ^ 2 : ℝ) : ℂ)).re :=
          (Complex.ofReal_re _).symm
        rw [hre, hC_expand]
        calc _ ≤ ‖∑ k1 ∈ Ioc V L, ∑ k2 ∈ Ioc V L, ((vB V k1 * vB V k2 : ℝ) : ℂ) *
                ∑ m ∈ Ico (D + 1) (min (min (2 * D) M) (min (M / k1) (M / k2)) + 1),
                  e (α * (((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * (m : ℝ))‖ := Complex.re_le_norm _
          _ ≤ ∑ k1 ∈ Ioc V L, ‖∑ k2 ∈ Ioc V L, ((vB V k1 * vB V k2 : ℝ) : ℂ) *
                ∑ m ∈ Ico (D + 1) (min (min (2 * D) M) (min (M / k1) (M / k2)) + 1),
                  e (α * (((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * (m : ℝ))‖ := norm_sum_le _ _
          _ ≤ ∑ k1 ∈ Ioc V L, ∑ k2 ∈ Ioc V L, |vB V k1| * |vB V k2| * G k1 k2 := by
              refine sum_le_sum fun k1 _ => le_trans (norm_sum_le _ _) ?_
              refine sum_le_sum fun k2 _ => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hAMGM : ∑ k1 ∈ Ioc V L, ∑ k2 ∈ Ioc V L, |vB V k1| * |vB V k2| * G k1 k2 ≤
          ∑ k1 ∈ Ioc V L, vB V k1 ^ 2 * ∑ k2 ∈ Ioc V L, G k1 k2 := by
        have hstep : ∑ k1 ∈ Ioc V L, ∑ k2 ∈ Ioc V L, |vB V k1| * |vB V k2| * G k1 k2 ≤
            ∑ k1 ∈ Ioc V L, ∑ k2 ∈ Ioc V L, ((vB V k1 ^ 2 + vB V k2 ^ 2) / 2) * G k1 k2 := by
          refine sum_le_sum fun k1 _ => sum_le_sum fun k2 _ => ?_
          have hsq : |vB V k1| * |vB V k2| ≤ (vB V k1 ^ 2 + vB V k2 ^ 2) / 2 := by
            have := sq_nonneg (|vB V k1| - |vB V k2|)
            have h1 : |vB V k1| ^ 2 = vB V k1 ^ 2 := sq_abs _
            have h2 : |vB V k2| ^ 2 = vB V k2 ^ 2 := sq_abs _
            linarith
          exact mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
        have hsplit : ∑ k1 ∈ Ioc V L, ∑ k2 ∈ Ioc V L, ((vB V k1 ^ 2 + vB V k2 ^ 2) / 2) * G k1 k2 =
            ∑ k1 ∈ Ioc V L, vB V k1 ^ 2 * ∑ k2 ∈ Ioc V L, G k1 k2 := by
          have h1 : ∑ k1 ∈ Ioc V L, ∑ k2 ∈ Ioc V L, (vB V k2 ^ 2 / 2) * G k1 k2 =
              ∑ k1 ∈ Ioc V L, ∑ k2 ∈ Ioc V L, (vB V k1 ^ 2 / 2) * G k1 k2 := by
            rw [Finset.sum_comm]
            refine sum_congr rfl fun k1 _ => sum_congr rfl fun k2 _ => by rw [hG_symm k2 k1]
          have h2 : ∑ k1 ∈ Ioc V L, ∑ k2 ∈ Ioc V L, ((vB V k1 ^ 2 + vB V k2 ^ 2) / 2) * G k1 k2 =
              (∑ k1 ∈ Ioc V L, ∑ k2 ∈ Ioc V L, (vB V k1 ^ 2 / 2) * G k1 k2) +
              (∑ k1 ∈ Ioc V L, ∑ k2 ∈ Ioc V L, (vB V k2 ^ 2 / 2) * G k1 k2) := by
            simp_rw [add_div, add_mul, sum_add_distrib]
          rw [h2, h1, ← two_mul, mul_sum]
          refine sum_congr rfl fun k1 _ => ?_
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun k2 _ => by ring
        linarith
      have hinner : ∀ k1 ∈ Ioc V L, ∑ k2 ∈ Ioc V L, G k1 k2 ≤
          ((L / q + 1 : ℕ) : ℝ) * ((D : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))) := by
        intro k1 _
        have hsub : Ioc V L ⊆ Icc 1 L := fun k hk => by rw [mem_Ioc] at hk; rw [mem_Icc]; omega
        calc ∑ k2 ∈ Ioc V L, G k1 k2
            ≤ ∑ k2 ∈ Icc 1 L, G k1 k2 := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _
          _ ≤ ((L / q + 1 : ℕ) : ℝ) * ((D : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))) :=
              sum_min_geom_block L a q (-(k1 : ℤ)) (D : ℝ) hq (Nat.cast_nonneg D) hcop
                (G k1) (fun _ => norm_nonneg _) (fun k2 _ => hG_le_D k1 k2)
                (fun k2 hk2 => by simpa only [Int.cast_neg] using hG_dist k1 k2 hk2)
      have hvB_sq : ∑ k1 ∈ Ioc V L, vB V k1 ^ 2 ≤ (L : ℝ) * (1 + Real.log (L : ℝ)) ^ 3 := by
        have hsub : Ioc V L ⊆ Icc 1 L := fun k hk => by rw [mem_Ioc] at hk; rw [mem_Icc]; omega
        calc ∑ k1 ∈ Ioc V L, vB V k1 ^ 2
            ≤ ∑ k1 ∈ Ioc V L, (k1.divisors.card : ℝ) ^ 2 := by
              refine sum_le_sum fun k1 _ => ?_
              rw [← sq_abs (vB V k1)]
              exact pow_le_pow_left₀ (abs_nonneg _) (vB_abs_le V k1) 2
          _ ≤ ∑ k1 ∈ Icc 1 L, (k1.divisors.card : ℝ) ^ 2 :=
              sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
          _ ≤ (L : ℝ) * (1 + Real.log (L : ℝ)) ^ 3 := sum_divisors_sq_le L hL1
      calc ∑ m ∈ S_m, ‖∑ k ∈ Ioc V (M / m), ((vB V k : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ))‖ ^ 2
          ≤ ∑ k1 ∈ Ioc V L, vB V k1 ^ 2 * ∑ k2 ∈ Ioc V L, G k1 k2 := le_trans hre_le hAMGM
        _ ≤ ∑ k1 ∈ Ioc V L, vB V k1 ^ 2 *
              (((L / q + 1 : ℕ) : ℝ) * ((D : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) :=
            sum_le_sum fun k1 hk1 => mul_le_mul_of_nonneg_left (hinner k1 hk1) (sq_nonneg _)
        _ = (∑ k1 ∈ Ioc V L, vB V k1 ^ 2) *
              (((L / q + 1 : ℕ) : ℝ) * ((D : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) :=
            (sum_mul _ _ _).symm
        _ ≤ ((L : ℝ) * (1 + Real.log (L : ℝ)) ^ 3) *
              (((L / q + 1 : ℕ) : ℝ) * ((D : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) := by
            refine mul_le_mul_of_nonneg_right hvB_sq ?_
            have hq_log : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
            positivity
  have h1_nn : 0 ≤ ∑ m ∈ S_m, ArithmeticFunction.vonMangoldt m ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have h2_nn : 0 ≤ ∑ m ∈ S_m, ‖∑ k ∈ Ioc V (M / m), ((vB V k : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ))‖ ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hr_nn : 0 ≤ (D : ℝ) * Real.log (M : ℝ) ^ 2 := by positivity
  calc _ ≤ (∑ m ∈ S_m, ArithmeticFunction.vonMangoldt m ^ 2) *
            (∑ m ∈ S_m, ‖∑ k ∈ Ioc V (M / m), ((vB V k : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ))‖ ^ 2) := hCS
    _ ≤ ((D : ℝ) * Real.log (M : ℝ) ^ 2) *
          (((L : ℝ) * (1 + Real.log ((max L 1 : ℕ) : ℝ)) ^ 3) *
            (((L / q + 1 : ℕ) : ℝ) * ((D : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))))) :=
        mul_le_mul hfirst hsecond h2_nn hr_nn
    _ = _ := by ring

private lemma distToInt_mul_pos_of_not_dvd {a q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime a q)
    {m : ℕ} (hndvd : ¬ ((q : ℤ) ∣ (m : ℤ))) :
    0 < distToInt ((a : ℝ) * (m : ℝ) / (q : ℝ)) := by
  by_contra hle
  have h0 : distToInt ((a : ℝ) * (m : ℝ) / (q : ℝ)) = 0 :=
    le_antisymm (not_lt.mp hle) (distToInt_nonneg _)
  have hfr0 : Int.fract ((a : ℝ) * (m : ℝ) / (q : ℝ)) = 0 := by
    unfold distToInt at h0
    have hlt1 := Int.fract_lt_one ((a : ℝ) * (m : ℝ) / (q : ℝ))
    have hnn := Int.fract_nonneg ((a : ℝ) * (m : ℝ) / (q : ℝ))
    rcases min_cases (Int.fract ((a : ℝ) * (m : ℝ) / (q : ℝ)))
      (1 - Int.fract ((a : ℝ) * (m : ℝ) / (q : ℝ))) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  rw [Int.fract_eq_zero_iff] at hfr0
  obtain ⟨z, hz⟩ := hfr0
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hR : (a : ℝ) * (m : ℝ) = (q : ℝ) * (z : ℝ) := by
    have := (div_eq_iff hqR).mp hz.symm; linarith
  have hZ : (a : ℤ) * (m : ℤ) = (q : ℤ) * z := by exact_mod_cast hR
  have hcopZ : IsCoprime (q : ℤ) (a : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]; exact hcop.symm
  exact hndvd (hcopZ.dvd_of_dvd_mul_left ⟨z, hZ⟩)

private lemma vaughan_sum1_bound {a q U V M : ℕ}
    (hUM : U < M) (hUV : V = U) (hq_pos : 1 ≤ q) (hV_lt_q : V < q)
    (hcop : Nat.Coprime a q) :
    let α : ℝ := (a : ℝ) / (q : ℝ)
    ‖∑ m ∈ Icc 1 (min V M), ((ArithmeticFunction.moebius m : ℝ) : ℂ) *
        ∑ k ∈ Icc (U / m + 1) (M / m), ((Real.log (k : ℝ) : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ))‖ ≤
      Real.log (M : ℝ) * ((q : ℝ) * (1 + Real.log (q : ℝ))) := by
  intro α
  have hM1 : 1 ≤ M := by omega
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
  have hminV : min V M = V := min_eq_left (by omega)
  rw [hminV]
  have hterm : ∀ m ∈ Icc 1 V,
      ‖((ArithmeticFunction.moebius m : ℝ) : ℂ) *
        ∑ k ∈ Icc (U / m + 1) (M / m), ((Real.log (k : ℝ) : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ))‖ ≤
      Real.log (M : ℝ) * (1 / (2 * distToInt ((a : ℝ) * (m : ℝ) / (q : ℝ)))) := by
    intro m hm
    rw [mem_Icc] at hm
    have hndvd : ¬ ((q : ℤ) ∣ (m : ℤ)) := by
      intro hd
      have hmpos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm.1
      have hle : (q : ℤ) ≤ (m : ℤ) := Int.le_of_dvd hmpos hd
      omega
    have hdist_eq : distToInt (α * (m : ℝ)) = distToInt ((a : ℝ) * (m : ℝ) / (q : ℝ)) := by
      dsimp only [α]; congr 1; ring
    have hdist_pos : 0 < distToInt (α * (m : ℝ)) := by
      rw [hdist_eq]; exact distToInt_mul_pos_of_not_dvd hq_pos hcop hndvd
    have hBpos : 0 ≤ 1 / (2 * distToInt (α * (m : ℝ))) := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (moebius_abs_le_one m)) ?_
    by_cases hMm0 : M / m = 0
    · have hemp : Icc (U / m + 1) (M / m) = ∅ := by
        rw [hMm0]; exact Icc_eq_empty (Nat.not_succ_le_zero (U / m))
      rw [hemp, sum_empty, norm_zero, ← hdist_eq]
      exact mul_nonneg hlogM_nn hBpos
    · have hMm1 : 1 ≤ M / m := Nat.pos_of_ne_zero hMm0
      set g : ℕ → ℂ := fun k => if U / m + 1 ≤ k then e ((α * (m : ℝ)) * (k : ℝ)) else 0
      have hrew : ∑ k ∈ Icc (U / m + 1) (M / m), ((Real.log (k : ℝ) : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ)) =
          ∑ k ∈ Icc 1 (M / m), ((Real.log (k : ℝ) : ℝ) : ℂ) * g k := by
        have hsub : Icc (U / m + 1) (M / m) ⊆ Icc 1 (M / m) := by
          intro k hk; rw [mem_Icc] at hk ⊢; exact ⟨le_trans (Nat.succ_le_succ (Nat.zero_le _)) hk.1, hk.2⟩
        have h1 : ∑ k ∈ Icc (U / m + 1) (M / m), ((Real.log (k : ℝ) : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ)) =
            ∑ k ∈ Icc (U / m + 1) (M / m), ((Real.log (k : ℝ) : ℝ) : ℂ) * g k :=
          sum_congr rfl fun k hk => by dsimp only [g]; rw [if_pos (mem_Icc.mp hk).1]
        rw [h1]
        refine Finset.sum_subset hsub fun k hk hnot => ?_
        rw [mem_Icc] at hk
        have hneg : ¬ U / m + 1 ≤ k := fun h => hnot (mem_Icc.mpr ⟨h, hk.2⟩)
        dsimp only [g]; rw [if_neg hneg, mul_zero]
      rw [hrew]
      have habel := abel_sum_Icc_mono hMm1 (fun k => Real.log (k : ℝ))
        (fun k hk => Real.log_nonneg (by exact_mod_cast (mem_Icc.mp hk).1))
        (fun k hk _ => Real.log_le_log (by exact_mod_cast hk) (by exact_mod_cast Nat.le_succ k))
        g (1 / (2 * distToInt (α * (m : ℝ)))) hBpos
        (fun a1 b1 ha1 hab1 hb1 => by
          have heq_sub : ∑ k ∈ Icc a1 b1, g k =
              ∑ k ∈ Ico (max a1 (U / m + 1)) (b1 + 1), e ((α * (m : ℝ)) * (k : ℝ)) := by
            have hsub : Ico (max a1 (U / m + 1)) (b1 + 1) ⊆ Icc a1 b1 := by
              intro k hk; rw [mem_Ico] at hk; rw [mem_Icc]; exact ⟨le_trans (le_max_left _ _) hk.1, Nat.lt_succ_iff.mp hk.2⟩
            have h1 : ∑ k ∈ Ico (max a1 (U / m + 1)) (b1 + 1), e ((α * (m : ℝ)) * (k : ℝ)) =
                ∑ k ∈ Ico (max a1 (U / m + 1)) (b1 + 1), g k :=
              sum_congr rfl fun k hk => by
                rw [mem_Ico] at hk
                dsimp only [g]; rw [if_pos (le_trans (le_max_right _ _) hk.1)]
            rw [h1]
            symm
            refine Finset.sum_subset hsub fun k hk hnot => ?_
            rw [mem_Icc] at hk
            have hneg : ¬ U / m + 1 ≤ k := fun h => hnot (mem_Ico.mpr ⟨max_le hk.1 h, Nat.lt_succ_of_le hk.2⟩)
            dsimp only [g]; rw [if_neg hneg]
          rw [heq_sub]
          exact norm_sum_e_Ico_le_inv (α * (m : ℝ)) hdist_pos _ _)
      have hlog_div : Real.log ((M / m : ℕ) : ℝ) ≤ Real.log (M : ℝ) :=
        Real.log_le_log (by exact_mod_cast hMm1) (by exact_mod_cast Nat.div_le_self M m)
      rw [hdist_eq] at habel hBpos
      exact le_trans habel (mul_le_mul_of_nonneg_right hlog_div hBpos)
  calc _ ≤ ∑ m ∈ Icc 1 V, ‖((ArithmeticFunction.moebius m : ℝ) : ℂ) *
            ∑ k ∈ Icc (U / m + 1) (M / m), ((Real.log (k : ℝ) : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ m ∈ Icc 1 V, Real.log (M : ℝ) * (1 / (2 * distToInt ((a : ℝ) * (m : ℝ) / (q : ℝ)))) :=
        sum_le_sum hterm
    _ = Real.log (M : ℝ) * ∑ m ∈ Icc 1 V, 1 / (2 * distToInt ((a : ℝ) * (m : ℝ) / (q : ℝ))) :=
        (mul_sum _ _ _).symm
    _ ≤ Real.log (M : ℝ) * ((q : ℝ) * (1 + Real.log (q : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ hlogM_nn
        have h0 : V / q = 0 := Nat.div_eq_of_lt hV_lt_q
        let F1 : ℕ → ℝ := fun m =>
          if (q : ℤ) ∣ (m : ℤ) then 0 else 1 / (2 * distToInt ((a : ℝ) * (m : ℝ) / (q : ℝ)))
        have hblk := sum_min_geom_block V a q 0 0 hq_pos le_rfl hcop F1
          (fun m => by
            dsimp only [F1]
            by_cases h : (q : ℤ) ∣ (m : ℤ)
            · simp [h]
            · simp only [h, ↓reduceIte]; have := distToInt_nonneg ((a : ℝ) * (m : ℝ) / (q : ℝ)); positivity)
          (fun m hd => by rw [add_zero] at hd; simp [F1, hd])
          (fun m hnd => by rw [add_zero] at hnd; simp [F1, hnd])
        rw [h0] at hblk
        have hcongr : ∑ m ∈ Icc 1 V, 1 / (2 * distToInt ((a : ℝ) * (m : ℝ) / (q : ℝ))) =
            ∑ m ∈ Icc 1 V, F1 m := by
          refine sum_congr rfl fun m hm => ?_
          rw [mem_Icc] at hm
          have hndvd : ¬ ((q : ℤ) ∣ (m : ℤ)) := by
            intro hd
            have hmpos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm.1
            have hle : (q : ℤ) ≤ (m : ℤ) := Int.le_of_dvd hmpos hd
            omega
          simp [F1, hndvd]
        rw [hcongr]
        simpa using hblk

private lemma vaughan_sum2_bound {a q U V M : ℕ}
    (hM1 : 1 ≤ M) (hq_pos : 1 ≤ q) (hcop : Nat.Coprime a q) :
    let α : ℝ := (a : ℝ) / (q : ℝ)
    ‖∑ m ∈ Icc 1 (min (U * V) M), ((vC U V m : ℝ) : ℂ) *
        ∑ k ∈ Icc (U / m + 1) (M / m), e (α * (m : ℝ) * (k : ℝ))‖ ≤
      Real.log (M : ℝ) * (((M : ℝ) / (q : ℝ)) * (1 + Real.log (M : ℝ)) +
        (((U * V / q + 1 : ℕ) : ℝ) * ((q : ℝ) * (1 + Real.log (q : ℝ))))) := by
  intro α
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
  set L2 := min (U * V) M
  have hL2_le_M : L2 ≤ M := min_le_right _ _
  have hL2_le_UV : L2 ≤ U * V := min_le_left _ _
  have htri : ‖∑ m ∈ Icc 1 L2, ((vC U V m : ℝ) : ℂ) *
        ∑ k ∈ Icc (U / m + 1) (M / m), e (α * (m : ℝ) * (k : ℝ))‖ ≤
      Real.log (M : ℝ) * ∑ m ∈ Icc 1 L2,
        ‖∑ k ∈ Icc (U / m + 1) (M / m), e (α * (m : ℝ) * (k : ℝ))‖ := by
    rw [mul_sum]
    calc _ ≤ ∑ m ∈ Icc 1 L2, ‖((vC U V m : ℝ) : ℂ) *
              ∑ k ∈ Icc (U / m + 1) (M / m), e (α * (m : ℝ) * (k : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Icc 1 L2, Real.log (M : ℝ) *
            ‖∑ k ∈ Icc (U / m + 1) (M / m), e (α * (m : ℝ) * (k : ℝ))‖ := by
          refine sum_le_sum fun m hm => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hv := vC_abs_le U V m
          have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
          have hmM : m ≤ M := le_trans (mem_Icc.mp hm).2 hL2_le_M
          have hlm : Real.log (m : ℝ) ≤ Real.log (M : ℝ) :=
            Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hmM)
          exact mul_le_mul_of_nonneg_right (le_trans hv hlm) (norm_nonneg _)
  refine le_trans htri (mul_le_mul_of_nonneg_left ?_ hlogM_nn)
  rw [← sum_filter_add_sum_filter_not (Icc 1 L2) (fun m : ℕ => (q : ℤ) ∣ (m : ℤ))]
  have hmult : ∑ m ∈ (Icc 1 L2).filter (fun m : ℕ => (q : ℤ) ∣ (m : ℤ)),
        ‖∑ k ∈ Icc (U / m + 1) (M / m), e (α * (m : ℝ) * (k : ℝ))‖ ≤
      ((M : ℝ) / (q : ℝ)) * (1 + Real.log (M : ℝ)) := by
    have hpt : ∀ m ∈ (Icc 1 L2).filter (fun m : ℕ => (q : ℤ) ∣ (m : ℤ)),
        ‖∑ k ∈ Icc (U / m + 1) (M / m), e (α * (m : ℝ) * (k : ℝ))‖ ≤ (M : ℝ) / (m : ℝ) := by
      intro m hm
      have hm1 : 1 ≤ m := (mem_Icc.mp (mem_filter.mp hm).1).1
      have hcard_le : (Icc (U / m + 1) (M / m)).card ≤ M / m := by
        rw [Nat.card_Icc, Nat.add_sub_add_right]
        exact Nat.sub_le (M / m) (U / m)
      have hnorm : ‖∑ k ∈ Icc (U / m + 1) (M / m), e (α * (m : ℝ) * (k : ℝ))‖ ≤ (M / m : ℕ) := by
        calc _ ≤ ∑ _k ∈ Icc (U / m + 1) (M / m), (1 : ℝ) := by
              refine le_trans (norm_sum_le _ _) (sum_le_sum fun _ _ => (norm_e _).le)
          _ = ((Icc (U / m + 1) (M / m)).card : ℝ) := by simp
          _ ≤ ((M / m : ℕ) : ℝ) := by exact_mod_cast hcard_le
      have hdiv : ((M / m : ℕ) : ℝ) ≤ (M : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hm1 : (0 : ℝ) < (m : ℝ))]
        exact_mod_cast Nat.div_mul_le_self M m
      exact le_trans hnorm hdiv
    have hbij : ∑ m ∈ (Icc 1 L2).filter (fun m : ℕ => (q : ℤ) ∣ (m : ℤ)), (M : ℝ) / (m : ℝ) =
        ∑ t ∈ Icc 1 (L2 / q), (M : ℝ) / ((t : ℝ) * (q : ℝ)) := by
      refine sum_bij (fun m _ => m / q) ?_ ?_ ?_ ?_
      · intro m hm
        rw [mem_filter, mem_Icc] at hm
        have hdN : q ∣ m := Int.ofNat_dvd.mp hm.2
        have hpos : 1 ≤ m / q := Nat.div_pos (Nat.le_of_dvd hm.1.1 hdN) hq_pos
        rw [mem_Icc]; exact ⟨hpos, Nat.div_le_div_right hm.1.2⟩
      · intro m1 hm1 m2 hm2 heq
        rw [mem_filter] at hm1 hm2
        have h1 := Nat.mul_div_cancel' (Int.ofNat_dvd.mp hm1.2)
        have h2 := Nat.mul_div_cancel' (Int.ofNat_dvd.mp hm2.2)
        rw [← h1, ← h2, heq]
      · intro t ht
        rw [mem_Icc] at ht
        refine ⟨t * q, ?_, Nat.mul_div_cancel t hq_pos⟩
        rw [mem_filter, mem_Icc]
        have hle : t * q ≤ L2 := by
          calc t * q ≤ (L2 / q) * q := Nat.mul_le_mul_right q ht.2
            _ ≤ L2 := Nat.div_mul_le_self L2 q
        exact ⟨⟨by nlinarith, hle⟩, ⟨(t : ℤ), by push_cast; ring⟩⟩
      · intro m hm
        rw [mem_filter] at hm
        have h1 : (m : ℝ) = ((m / q : ℕ) : ℝ) * (q : ℝ) := by
          have := Nat.mul_div_cancel' (Int.ofNat_dvd.mp hm.2)
          rw [mul_comm] at this
          exact_mod_cast this.symm
        rw [h1]
    calc _ ≤ ∑ m ∈ (Icc 1 L2).filter (fun m : ℕ => (q : ℤ) ∣ (m : ℤ)), (M : ℝ) / (m : ℝ) := sum_le_sum hpt
      _ = ∑ t ∈ Icc 1 (L2 / q), (M : ℝ) / ((t : ℝ) * (q : ℝ)) := hbij
      _ = ((M : ℝ) / (q : ℝ)) * ∑ t ∈ Icc 1 (L2 / q), (1 : ℝ) / (t : ℝ) := by
          rw [mul_sum]; refine sum_congr rfl fun t _ => by ring
      _ ≤ ((M : ℝ) / (q : ℝ)) * (1 + Real.log (M : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          by_cases h0 : L2 / q = 0
          · rw [h0]; simp; linarith
          · have hpos : 1 ≤ L2 / q := Nat.pos_of_ne_zero h0
            have hleM : L2 / q ≤ M := le_trans (Nat.div_le_self L2 q) hL2_le_M
            calc ∑ t ∈ Icc 1 (L2 / q), (1 : ℝ) / (t : ℝ)
                ≤ 1 + Real.log ((L2 / q : ℕ) : ℝ) := sum_inv_Icc_le (L2 / q) hpos
              _ ≤ 1 + Real.log (M : ℝ) := by gcongr
  have hnonmult : ∑ m ∈ (Icc 1 L2).filter (fun m : ℕ => ¬ ((q : ℤ) ∣ (m : ℤ))),
        ‖∑ k ∈ Icc (U / m + 1) (M / m), e (α * (m : ℝ) * (k : ℝ))‖ ≤
      ((U * V / q + 1 : ℕ) : ℝ) * ((q : ℝ) * (1 + Real.log (q : ℝ))) := by
    let F2 : ℕ → ℝ := fun m =>
      if (q : ℤ) ∣ (m : ℤ) then 0 else ‖∑ k ∈ Icc (U / m + 1) (M / m), e (α * (m : ℝ) * (k : ℝ))‖
    have hF2_nn : ∀ m : ℕ, 0 ≤ F2 m := fun m => by
      dsimp only [F2]
      by_cases h : (q : ℤ) ∣ (m : ℤ)
      · simp [h]
      · simp only [h, ↓reduceIte]; exact norm_nonneg _
    have hF2_dist : ∀ m : ℕ, ¬ ((q : ℤ) ∣ (m : ℤ) + 0) →
        F2 m ≤ 1 / (2 * distToInt ((a : ℝ) * ((m : ℤ) + (0 : ℤ) : ℝ) / (q : ℝ))) := by
      intro m hnd
      rw [add_zero] at hnd
      simp only [F2, if_neg hnd, Int.cast_zero, add_zero, Int.cast_natCast]
      have hdist_eq : distToInt (α * (m : ℝ)) = distToInt ((a : ℝ) * (m : ℝ) / (q : ℝ)) := by
        dsimp only [α]; congr 1; ring
      have hdist_pos : 0 < distToInt (α * (m : ℝ)) := by
        rw [hdist_eq]; exact distToInt_mul_pos_of_not_dvd hq_pos hcop hnd
      have hIco : Icc (U / m + 1) (M / m) = Ico (U / m + 1) (M / m + 1) := by
        ext k; simp only [mem_Icc, mem_Ico]; omega
      rw [hIco, ← hdist_eq]
      exact norm_sum_e_Ico_le_inv (α * (m : ℝ)) hdist_pos _ _
    have hblk := sum_min_geom_block (U * V) a q 0 0 hq_pos le_rfl hcop F2 hF2_nn
      (fun m hd => by rw [add_zero] at hd; simp [F2, hd])
      hF2_dist
    have hsub : (Icc 1 L2).filter (fun m : ℕ => ¬ ((q : ℤ) ∣ (m : ℤ))) ⊆ Icc 1 (U * V) := by
      intro m hm; rw [mem_filter, mem_Icc] at hm; rw [mem_Icc]; omega
    calc ∑ m ∈ (Icc 1 L2).filter (fun m : ℕ => ¬ ((q : ℤ) ∣ (m : ℤ))),
          ‖∑ k ∈ Icc (U / m + 1) (M / m), e (α * (m : ℝ) * (k : ℝ))‖
        = ∑ m ∈ (Icc 1 L2).filter (fun m : ℕ => ¬ ((q : ℤ) ∣ (m : ℤ))), F2 m :=
          sum_congr rfl fun m hm => by simp [F2, (mem_filter.mp hm).2]
      _ ≤ ∑ m ∈ Icc 1 (U * V), F2 m :=
          sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => hF2_nn m
      _ ≤ ((U * V / q + 1 : ℕ) : ℝ) * ((q : ℝ) * (1 + Real.log (q : ℝ))) := by simpa using hblk
  linarith only [hmult, hnonmult]

private lemma vaughan_sum3_block_bound {j a q M r : ℕ} (hj : 150 ≤ j) (hM2 : 2 ≤ M)
    (hM : M ≤ 2 * 2 ^ j) (hq_lo : 2 ^ (j / 2 - 18) ≤ q) (hq_hi : q ≤ 2 ^ (j / 2 + 1))
    (hcop : Nat.Coprime a q) :
    let α : ℝ := (a : ℝ) / (q : ℝ)
    let U : ℕ := 2 ^ (j / 3)
    let D : ℕ := U * 2 ^ r
    ‖∑ m ∈ Ioc D (min (2 * D) M), (ArithmeticFunction.vonMangoldt m : ℂ) *
        ∑ k ∈ Ioc U (M / m), ((vB U k : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ))‖ ≤
      2 ^ 15 * ((j + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ (5 * (j / 6) + 5) := by
  intro α U D
  have hU_pos : 1 ≤ U := Nat.one_le_two_pow
  have hq_pos : 1 ≤ q := le_trans Nat.one_le_two_pow hq_lo
  have hD1 : 1 ≤ D := Nat.mul_pos hU_pos (Nat.two_pow_pos r)
  set L := M / D
  by_cases hLV : L ≤ U
  · have hz : ∑ m ∈ Ioc D (min (2 * D) M), (ArithmeticFunction.vonMangoldt m : ℂ) *
        ∑ k ∈ Ioc U (M / m), ((vB U k : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ)) = 0 := by
      refine sum_eq_zero fun m hm => ?_
      have hmD : D < m := (mem_Ioc.mp hm).1
      have hdm : M / m ≤ L := Nat.div_le_div_left hmD.le hD1
      have hemp : Ioc U (M / m) = ∅ := Ioc_eq_empty (by omega)
      rw [hemp]; simp
    rw [hz, norm_zero]; positivity
  · have hVL : U < L := by omega
    have hL1 : 1 ≤ L := by omega
    have hsq := vaughan_typeII_block_bound α rfl hM2 hD1 hU_pos hq_pos hcop (D := D) (V := U)
    dsimp only at hsq
    have hlogM_le : Real.log (M : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
      have h1 : Real.log (M : ℝ) ≤ Real.log ((2 * 2 ^ j : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) (by exact_mod_cast hM)
      have hp : ((2 * 2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ (j + 1) := by push_cast; rw [pow_succ']
      rw [hp, Real.log_pow] at h1
      have hl2 : Real.log 2 ≤ 1 := le_trans (le_of_lt Real.log_two_lt_d9) (by norm_num)
      nlinarith only [h1, hl2]
    have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
    have hlogq_le : 1 + Real.log (q : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
      have h1 : Real.log (q : ℝ) ≤ Real.log ((2 ^ (j / 2 + 1) : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast hq_pos) (by exact_mod_cast hq_hi)
      have hp : ((2 ^ (j / 2 + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (j / 2 + 1) := by push_cast; rfl
      rw [hp, Real.log_pow] at h1
      have hl2 : Real.log 2 ≤ 1 := le_trans (le_of_lt Real.log_two_lt_d9) (by norm_num)
      have hj_half : ((j / 2 + 1 : ℕ) : ℝ) + 1 ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j / 2 + 2 ≤ j + 1)
      nlinarith only [h1, hl2, hj_half]
    have hDL : D * L ≤ M := by rw [mul_comm]; exact Nat.div_mul_le_self M D
    have hD_le : D ≤ M / U := (Nat.le_div_iff_mul_le hU_pos).mpr
      (le_trans (Nat.mul_le_mul_left D hVL.le) hDL)
    have hL_le : L ≤ M / U := Nat.div_le_div_left (Nat.le_mul_of_pos_right U (Nat.two_pow_pos r)) hU_pos
    have hMU_le : M / U ≤ 2 ^ (2 * (j / 3) + 3) := by
      apply Nat.div_le_of_le_mul
      have h2 : 2 * 2 ^ j ≤ 2 ^ (j / 3) * 2 ^ (2 * (j / 3) + 3) := by
        rw [← pow_add, show 2 * 2 ^ j = 2 ^ (j + 1) by rw [pow_succ']]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      exact le_trans hM h2
    have hD_real : (D : ℝ) ≤ 8 * (2 : ℝ) ^ (2 * (j / 3)) := by
      have h1 : D ≤ 2 ^ (2 * (j / 3) + 3) := le_trans hD_le hMU_le
      have h2 : ((2 ^ (2 * (j / 3) + 3) : ℕ) : ℝ) = 8 * (2 : ℝ) ^ (2 * (j / 3)) := by
        push_cast; rw [pow_add]; norm_num; ring
      exact le_trans (by exact_mod_cast h1) h2.le
    have hL_real : (L : ℝ) ≤ 8 * (2 : ℝ) ^ (2 * (j / 3)) := by
      have h1 : L ≤ 2 ^ (2 * (j / 3) + 3) := le_trans hL_le hMU_le
      have h2 : ((2 ^ (2 * (j / 3) + 3) : ℕ) : ℝ) = 8 * (2 : ℝ) ^ (2 * (j / 3)) := by
        push_cast; rw [pow_add]; norm_num; ring
      exact le_trans (by exact_mod_cast h1) h2.le
    have hDL_real : (D : ℝ) * (L : ℝ) ≤ 2 * (2 : ℝ) ^ j := by
      have : D * L ≤ 2 * 2 ^ j := le_trans hDL hM
      exact_mod_cast this
    have hlogL : 1 + Real.log ((max L 1 : ℕ) : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) := by
      rw [max_eq_left hL1]
      have hLM : L ≤ M := Nat.div_le_self M D
      have h1 : Real.log (L : ℝ) ≤ Real.log (M : ℝ) :=
        Real.log_le_log (by exact_mod_cast hL1) (by exact_mod_cast hLM)
      have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 1)
      linarith only [h1, hlogM_le, hj1]
    have hq_real_lo : (2 : ℝ) ^ (j / 2 - 18) ≤ (q : ℝ) := by exact_mod_cast hq_lo
    have hq_real_hi : (q : ℝ) ≤ 2 * (2 : ℝ) ^ (2 * (j / 3)) := by
      have : q ≤ 2 ^ (2 * (j / 3) + 1) :=
        le_trans hq_hi (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h2 : ((2 ^ (2 * (j / 3) + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ (2 * (j / 3)) := by
        push_cast; rw [pow_succ]; ring
      exact le_trans (by exact_mod_cast this) h2.le
    have hDL_div_q : (D : ℝ) * (L : ℝ) / (q : ℝ) ≤ 2 ^ 20 * (2 : ℝ) ^ (2 * (j / 3)) := by
      rw [div_le_iff₀ (by exact_mod_cast hq_pos : (0 : ℝ) < (q : ℝ))]
      have hpow : 2 * (2 : ℝ) ^ j ≤ 2 ^ 20 * (2 : ℝ) ^ (2 * (j / 3)) * (2 : ℝ) ^ (j / 2 - 18) := by
        have hnat : 2 * 2 ^ j ≤ 2 ^ 20 * 2 ^ (2 * (j / 3)) * 2 ^ (j / 2 - 18) := by
          rw [show 2 * 2 ^ j = 2 ^ (j + 1) by rw [pow_succ'], mul_assoc, ← pow_add, ← pow_add]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast hnat
      calc (D : ℝ) * (L : ℝ) ≤ 2 * (2 : ℝ) ^ j := hDL_real
        _ ≤ 2 ^ 20 * (2 : ℝ) ^ (2 * (j / 3)) * (2 : ℝ) ^ (j / 2 - 18) := hpow
        _ ≤ 2 ^ 20 * (2 : ℝ) ^ (2 * (j / 3)) * (q : ℝ) :=
            mul_le_mul_of_nonneg_left hq_real_lo (by positivity)
    have hLq1 : ((L / q + 1 : ℕ) : ℝ) ≤ (L : ℝ) / (q : ℝ) + 1 := by
      push_cast
      have h1 : ((L / q : ℕ) : ℝ) ≤ (L : ℝ) / (q : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hq_pos : (0 : ℝ) < (q : ℝ))]
        exact_mod_cast Nat.div_mul_le_self L q
      linarith only [h1]
    have hinner_fac : ((L / q + 1 : ℕ) : ℝ) * ((D : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))) ≤
        2 ^ 21 * ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * (j / 3)) := by
      have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
      have hqlog_nn : 0 ≤ 1 + Real.log (q : ℝ) := by
        have := Real.log_nonneg (by exact_mod_cast hq_pos : (1 : ℝ) ≤ (q : ℝ)); linarith only [this]
      have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 1)
      have hstep1 : ((L / q + 1 : ℕ) : ℝ) * ((D : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))) ≤
          ((L : ℝ) / (q : ℝ) + 1) * ((D : ℝ) + (q : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
        refine mul_le_mul hLq1 (by gcongr) (by positivity) (by positivity)
      have hexp : ((L : ℝ) / (q : ℝ) + 1) * ((D : ℝ) + (q : ℝ) * ((j + 1 : ℕ) : ℝ)) =
          (D : ℝ) * (L : ℝ) / (q : ℝ) + (D : ℝ) + (L : ℝ) * ((j + 1 : ℕ) : ℝ) +
          (q : ℝ) * ((j + 1 : ℕ) : ℝ) := by
        field_simp [hqposR.ne']; ring
      rw [hexp] at hstep1
      have h2pow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * (j / 3)) := by positivity
      have hj_nn : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by positivity
      have ht1 : (D : ℝ) * (L : ℝ) / (q : ℝ) ≤ 2 ^ 20 * ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * (j / 3)) :=
        le_trans hDL_div_q (by nlinarith only [hj1, h2pow_nn])
      have ht2 : (D : ℝ) ≤ 8 * ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * (j / 3)) :=
        le_trans hD_real (by nlinarith only [hj1, h2pow_nn])
      have ht3 : (L : ℝ) * ((j + 1 : ℕ) : ℝ) ≤ 8 * ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * (j / 3)) := by
        have := mul_le_mul_of_nonneg_right hL_real hj_nn; linarith only [this]
      have ht4 : (q : ℝ) * ((j + 1 : ℕ) : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * (j / 3)) := by
        have := mul_le_mul_of_nonneg_right hq_real_hi hj_nn; linarith only [this]
      have hcoeff : (2 ^ 20 + 8 + 8 + 2 : ℝ) * ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * (j / 3)) ≤
          2 ^ 21 * ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * (j / 3)) := by
        have hmul_nn : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * (j / 3)) := by positivity
        nlinarith only [hmul_nn]
      linarith only [hstep1, ht1, ht2, ht3, ht4, hcoeff]
    have hprod_le : ((D : ℝ) * Real.log (M : ℝ) ^ 2) *
          ((L : ℝ) * (1 + Real.log ((max L 1 : ℕ) : ℝ)) ^ 3) *
          (((L / q + 1 : ℕ) : ℝ) * ((D : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) ≤
        (2 ^ 15 * ((j + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ (5 * (j / 6) + 5)) ^ 2 := by
      have h2 : Real.log (M : ℝ) ^ 2 ≤ ((j + 1 : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ hlogM_nn hlogM_le 2
      have hlogL_nn : 0 ≤ 1 + Real.log ((max L 1 : ℕ) : ℝ) := by
        have := Real.log_nonneg (by exact_mod_cast (le_max_right L 1) : (1 : ℝ) ≤ ((max L 1 : ℕ) : ℝ))
        linarith only [this]
      have h3 : (1 + Real.log ((max L 1 : ℕ) : ℝ)) ^ 3 ≤ 8 * ((j + 1 : ℕ) : ℝ) ^ 3 := by
        calc (1 + Real.log ((max L 1 : ℕ) : ℝ)) ^ 3
            ≤ (2 * ((j + 1 : ℕ) : ℝ)) ^ 3 := pow_le_pow_left₀ hlogL_nn hlogL 3
          _ = 8 * ((j + 1 : ℕ) : ℝ) ^ 3 := by ring
      have hpow_comb : (2 : ℝ) ^ j * (2 : ℝ) ^ (2 * (j / 3)) ≤
          ((2 : ℝ) ^ (5 * (j / 6) + 5)) ^ 2 := by
        have hnat : 2 ^ j * 2 ^ (2 * (j / 3)) ≤ (2 ^ (5 * (j / 6) + 5)) ^ 2 := by
          rw [← pow_add, ← pow_mul]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast hnat
      have hrearr : ((D : ℝ) * Real.log (M : ℝ) ^ 2) *
          ((L : ℝ) * (1 + Real.log ((max L 1 : ℕ) : ℝ)) ^ 3) *
          (((L / q + 1 : ℕ) : ℝ) * ((D : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) =
          ((D : ℝ) * (L : ℝ)) * Real.log (M : ℝ) ^ 2 *
          (1 + Real.log ((max L 1 : ℕ) : ℝ)) ^ 3 *
          (((L / q + 1 : ℕ) : ℝ) * ((D : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) := by ring
      rw [hrearr]
      have hqlog_nn : 0 ≤ 1 + Real.log (q : ℝ) := by
        have := Real.log_nonneg (by exact_mod_cast hq_pos : (1 : ℝ) ≤ (q : ℝ)); linarith only [this]
      have hstep : ((D : ℝ) * (L : ℝ)) * Real.log (M : ℝ) ^ 2 *
          (1 + Real.log ((max L 1 : ℕ) : ℝ)) ^ 3 *
          (((L / q + 1 : ℕ) : ℝ) * ((D : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) ≤
          (2 * (2 : ℝ) ^ j) * ((j + 1 : ℕ) : ℝ) ^ 2 * (8 * ((j + 1 : ℕ) : ℝ) ^ 3) *
          (2 ^ 21 * ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * (j / 3))) := by
        gcongr
      refine le_trans hstep ?_
      have hrew2 : (2 * (2 : ℝ) ^ j) * ((j + 1 : ℕ) : ℝ) ^ 2 * (8 * ((j + 1 : ℕ) : ℝ) ^ 3) *
          (2 ^ 21 * ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * (j / 3))) =
          2 ^ 25 * ((j + 1 : ℕ) : ℝ) ^ 6 * ((2 : ℝ) ^ j * (2 : ℝ) ^ (2 * (j / 3))) := by ring
      rw [hrew2]
      have hrhs : (2 ^ 15 * ((j + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ (5 * (j / 6) + 5)) ^ 2 =
          2 ^ 30 * ((j + 1 : ℕ) : ℝ) ^ 6 * ((2 : ℝ) ^ (5 * (j / 6) + 5)) ^ 2 := by ring
      rw [hrhs]
      have h25 : (2 ^ 25 : ℝ) ≤ 2 ^ 30 := by norm_num
      gcongr
    have hsq2 : ‖∑ m ∈ Ioc D (min (2 * D) M), (ArithmeticFunction.vonMangoldt m : ℂ) *
        ∑ k ∈ Ioc U (M / m), ((vB U k : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ))‖ ^ 2 ≤
        (2 ^ 15 * ((j + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ (5 * (j / 6) + 5)) ^ 2 :=
      le_trans hsq hprod_le
    have hnnL : 0 ≤ ‖∑ m ∈ Ioc D (min (2 * D) M), (ArithmeticFunction.vonMangoldt m : ℂ) *
        ∑ k ∈ Ioc U (M / m), ((vB U k : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ))‖ := norm_nonneg _
    have hnnR : 0 ≤ 2 ^ 15 * ((j + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ (5 * (j / 6) + 5) := by positivity
    nlinarith only [hsq2, hnnL, hnnR]

private lemma vaughan_sum3_bound {j a q M : ℕ} (hj : 150 ≤ j) (hM2 : 2 ≤ M)
    (hM : M ≤ 2 * 2 ^ j) (hq_lo : 2 ^ (j / 2 - 18) ≤ q) (hq_hi : q ≤ 2 ^ (j / 2 + 1))
    (hcop : Nat.Coprime a q) :
    let α : ℝ := (a : ℝ) / (q : ℝ)
    let U : ℕ := 2 ^ (j / 3)
    ‖∑ m ∈ Ioc U M, (ArithmeticFunction.vonMangoldt m : ℂ) *
        ∑ k ∈ Ioc U (M / m), ((vB U k : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ))‖ ≤
      ((j + 1 : ℕ) : ℝ) * (2 ^ 15 * ((j + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ (5 * (j / 6) + 5)) := by
  intro α U
  have hU_pos : 1 ≤ U := Nat.one_le_two_pow
  let B : ℕ → Finset ℕ := fun r => Ioc (U * 2 ^ r) (min (2 * (U * 2 ^ r)) M)
  have hdisj : Set.PairwiseDisjoint (range (j + 1) : Set ℕ) B := by
    intro r1 _ r2 _ hne
    change Disjoint (B r1) (B r2)
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [B, mem_Ioc] at hm1 hm2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : 2 * (U * 2 ^ r1) ≤ U * 2 ^ r2 := by
        have : 2 ^ (r1 + 1) ≤ 2 ^ r2 := Nat.pow_le_pow_right (by norm_num) hlt
        have h2 : 2 * (U * 2 ^ r1) = U * 2 ^ (r1 + 1) := by rw [pow_succ]; ring
        rw [h2]; exact Nat.mul_le_mul_left U this
      omega
    · have h1 : 2 * (U * 2 ^ r2) ≤ U * 2 ^ r1 := by
        have : 2 ^ (r2 + 1) ≤ 2 ^ r1 := Nat.pow_le_pow_right (by norm_num) hgt
        have h2 : 2 * (U * 2 ^ r2) = U * 2 ^ (r2 + 1) := by rw [pow_succ]; ring
        rw [h2]; exact Nat.mul_le_mul_left U this
      omega
  have hunion : (range (j + 1)).biUnion B = Ioc U M := by
    ext m
    simp only [mem_biUnion, mem_range, B, mem_Ioc]
    constructor
    · rintro ⟨r, _, h1, h2⟩
      have hUle : U ≤ U * 2 ^ r := Nat.le_mul_of_pos_right U (Nat.two_pow_pos r)
      exact ⟨by omega, le_trans h2 (min_le_right _ _)⟩
    · rintro ⟨hUm, hmM⟩
      set t := (m - 1) / U
      have ht1 : 1 ≤ t := Nat.div_pos (by omega) hU_pos
      set r := Nat.log 2 t
      have hr_lo : 2 ^ r ≤ t := Nat.pow_log_le_self 2 (by omega)
      have hr_hi : t < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) t
      have hr_lt : r < j + 1 := by
        have h2r : 2 ^ r < 2 ^ (j + 1) := by
          have ht_le : t ≤ m - 1 := Nat.div_le_self _ _
          have h2j1 : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ']
          omega
        exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2r
      refine ⟨r, hr_lt, ?_, le_min ?_ hmM⟩
      · have h1 : U * 2 ^ r ≤ U * t := Nat.mul_le_mul_left U hr_lo
        have h2 : U * t ≤ m - 1 := by rw [mul_comm]; exact Nat.div_mul_le_self (m - 1) U
        omega
      · have h1 : m - 1 < U * (t + 1) := by
          have hdm := Nat.div_add_mod (m - 1) U
          have hmod := Nat.mod_lt (m - 1) hU_pos
          dsimp only [t]
          nlinarith only [hdm, hmod]
        have h2 : U * (t + 1) ≤ U * 2 ^ (r + 1) := Nat.mul_le_mul_left U hr_hi
        have h3 : U * 2 ^ (r + 1) = 2 * (U * 2 ^ r) := by rw [pow_succ]; ring
        omega
  rw [← hunion, Finset.sum_biUnion hdisj]
  calc ‖∑ r ∈ range (j + 1), ∑ m ∈ B r, (ArithmeticFunction.vonMangoldt m : ℂ) *
          ∑ k ∈ Ioc U (M / m), ((vB U k : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ))‖
      ≤ ∑ r ∈ range (j + 1), ‖∑ m ∈ B r, (ArithmeticFunction.vonMangoldt m : ℂ) *
          ∑ k ∈ Ioc U (M / m), ((vB U k : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ range (j + 1), (2 ^ 15 * ((j + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ (5 * (j / 6) + 5)) :=
        sum_le_sum fun r _ => vaughan_sum3_block_bound hj hM2 hM hq_lo hq_hi hcop (r := r)
    _ = ((j + 1 : ℕ) : ℝ) * (2 ^ 15 * ((j + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ (5 * (j / 6) + 5)) := by simp

private lemma mangoldt_exp_sum_bound {j a q M : ℕ} (hj : 150 ≤ j) (hM : M ≤ 2 * 2 ^ j)
    (hq_lo : 2 ^ (j / 2 - 18) ≤ q) (hq_hi : q ≤ 2 ^ (j / 2 + 1)) (hcop : Nat.Coprime a q) :
    ‖∑ n ∈ Icc 1 M, (ArithmeticFunction.vonMangoldt n : ℂ) * e ((a : ℝ) * (n : ℝ) / (q : ℝ))‖ ≤
      2 ^ 17 * ((j + 1 : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ (5 * (j / 6) + 5) := by
  set α : ℝ := (a : ℝ) / (q : ℝ)
  have hrew_arg : ∀ n : ℕ, (a : ℝ) * (n : ℝ) / (q : ℝ) = α * (n : ℝ) := fun n => by
    dsimp only [α]; ring
  simp_rw [hrew_arg]
  set U : ℕ := 2 ^ (j / 3)
  have hU_pos : 1 ≤ U := Nat.one_le_two_pow
  have hq_pos : 1 ≤ q := le_trans Nat.one_le_two_pow hq_lo
  have hV_lt_q : U < q := by
    have : 2 ^ (j / 3) < 2 ^ (j / 2 - 18) :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  by_cases hMU : M ≤ U
  · have h1 : ‖∑ n ∈ Icc 1 M, (ArithmeticFunction.vonMangoldt n : ℂ) * e (α * (n : ℝ))‖ ≤
        (U : ℝ) * Real.log ((2 * 2 ^ j : ℕ) : ℝ) := by
      calc _ ≤ ∑ n ∈ Icc 1 M, ‖(ArithmeticFunction.vonMangoldt n : ℂ) * e (α * (n : ℝ))‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Icc 1 M, Real.log ((2 * 2 ^ j : ℕ) : ℝ) := by
            refine sum_le_sum fun n hn => ?_
            rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact le_trans ArithmeticFunction.vonMangoldt_le_log
              (Real.log_le_log (by exact_mod_cast (mem_Icc.mp hn).1)
                (by exact_mod_cast le_trans (mem_Icc.mp hn).2 hM))
        _ = (M : ℝ) * Real.log ((2 * 2 ^ j : ℕ) : ℝ) := by simp
        _ ≤ (U : ℝ) * Real.log ((2 * 2 ^ j : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hMU)
              (Real.log_nonneg (by exact_mod_cast (by have : 1 ≤ 2 ^ j := Nat.one_le_two_pow; omega : 1 ≤ 2 * 2 ^ j)))
    have hlog_le : Real.log ((2 * 2 ^ j : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
      have hp : ((2 * 2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ (j + 1) := by push_cast; rw [pow_succ']
      rw [hp, Real.log_pow]
      have hl2 : Real.log 2 ≤ 1 := le_trans (le_of_lt Real.log_two_lt_d9) (by norm_num)
      nlinarith only [hl2]
    have hU_le : (U : ℝ) ≤ (2 : ℝ) ^ (5 * (j / 6) + 5) := by
      have : 2 ^ (j / 3) ≤ 2 ^ (5 * (j / 6) + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 1)
    have hj4 : ((j + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 4 := by
      simpa using pow_le_pow_right₀ hj1 (by norm_num : 1 ≤ 4)
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (5 * (j / 6) + 5) := by positivity
    calc _ ≤ (U : ℝ) * Real.log ((2 * 2 ^ j : ℕ) : ℝ) := h1
      _ ≤ (2 : ℝ) ^ (5 * (j / 6) + 5) * ((j + 1 : ℕ) : ℝ) :=
          mul_le_mul hU_le hlog_le (Real.log_nonneg (by exact_mod_cast (by have : 1 ≤ 2 ^ j := Nat.one_le_two_pow; omega : 1 ≤ 2 * 2 ^ j))) h2pos
      _ ≤ 2 ^ 17 * ((j + 1 : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ (5 * (j / 6) + 5) := by
          nlinarith only [hj4, h2pos]
  · have hUM : U < M := by omega
    have hM2 : 2 ≤ M := by
      have h2U : 2 ≤ 2 ^ (j / 3) := by
        simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 1 ≤ j / 3)
      omega
    have hlogM_le : Real.log (M : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
      have h1 : Real.log (M : ℝ) ≤ Real.log ((2 * 2 ^ j : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) (by exact_mod_cast hM)
      have hp : ((2 * 2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ (j + 1) := by push_cast; rw [pow_succ']
      rw [hp, Real.log_pow] at h1
      have hl2 : Real.log 2 ≤ 1 := le_trans (le_of_lt Real.log_two_lt_d9) (by norm_num)
      nlinarith only [h1, hl2]
    have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
    have hlogq_le : 1 + Real.log (q : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
      have h1 : Real.log (q : ℝ) ≤ Real.log ((2 ^ (j / 2 + 1) : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast hq_pos) (by exact_mod_cast hq_hi)
      have hp : ((2 ^ (j / 2 + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (j / 2 + 1) := by push_cast; rfl
      rw [hp, Real.log_pow] at h1
      have hl2 : Real.log 2 ≤ 1 := le_trans (le_of_lt Real.log_two_lt_d9) (by norm_num)
      have hj_half : ((j / 2 + 1 : ℕ) : ℝ) + 1 ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j / 2 + 2 ≤ j + 1)
      nlinarith only [h1, hl2, hj_half]
    have h1logM_le : 1 + Real.log (M : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 1)
      linarith only [hlogM_le, this]
    have hsplit0 : Icc 1 M = Icc 1 U ∪ Ioc U M := by
      ext n; simp only [mem_Icc, mem_union, mem_Ioc]; omega
    have hdisj0 : Disjoint (Icc 1 U) (Ioc U M) := by
      rw [disjoint_left]; intro n h1 h2; rw [mem_Icc] at h1; rw [mem_Ioc] at h2; omega
    rw [hsplit0, sum_union hdisj0, vaughan_exp_sum_split α (le_of_lt hUM) (V := U)]
    have hS0 : ‖∑ n ∈ Icc 1 U, (ArithmeticFunction.vonMangoldt n : ℂ) * e (α * (n : ℝ))‖ ≤
        (U : ℝ) * ((j + 1 : ℕ) : ℝ) := by
      calc _ ≤ ∑ n ∈ Icc 1 U, ‖(ArithmeticFunction.vonMangoldt n : ℂ) * e (α * (n : ℝ))‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Icc 1 U, Real.log (M : ℝ) := by
            refine sum_le_sum fun n hn => ?_
            rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact le_trans ArithmeticFunction.vonMangoldt_le_log
              (Real.log_le_log (by exact_mod_cast (mem_Icc.mp hn).1)
                (by exact_mod_cast le_trans (mem_Icc.mp hn).2 hUM.le))
        _ = (U : ℝ) * Real.log (M : ℝ) := by simp
        _ ≤ (U : ℝ) * ((j + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hlogM_le (Nat.cast_nonneg _)
    have hS1 := vaughan_sum1_bound hUM rfl hq_pos hV_lt_q hcop
    have hS2 := vaughan_sum2_bound (by omega : 1 ≤ M) hq_pos hcop (U := U) (V := U)
    have hS3 := vaughan_sum3_bound hj hM2 hM hq_lo hq_hi hcop
    dsimp only at hS1 hS2 hS3
    have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 1)
    have hpow_big : (0 : ℝ) ≤ (2 : ℝ) ^ (5 * (j / 6) + 5) := by positivity
    have hj2_le_4 : ((j + 1 : ℕ) : ℝ) ^ 2 ≤ ((j + 1 : ℕ) : ℝ) ^ 4 :=
      pow_le_pow_right₀ hj1 (by norm_num)
    have hS0_le : (U : ℝ) * ((j + 1 : ℕ) : ℝ) ≤
        ((j + 1 : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ (5 * (j / 6) + 5) := by
      have h1 : (U : ℝ) ≤ (2 : ℝ) ^ (5 * (j / 6) + 5) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : j / 3 ≤ 5 * (j / 6) + 5)
      have h2 : ((j + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 4 := by
        simpa using pow_le_pow_right₀ hj1 (by norm_num : 1 ≤ 4)
      exact le_trans (mul_le_mul h1 h2 (by positivity) hpow_big) (by rw [mul_comm])
    have hS1_le : Real.log (M : ℝ) * ((q : ℝ) * (1 + Real.log (q : ℝ))) ≤
        ((j + 1 : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ (5 * (j / 6) + 5) := by
      have hq_le : (q : ℝ) ≤ (2 : ℝ) ^ (5 * (j / 6) + 5) := by
        exact_mod_cast le_trans hq_hi (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hqlog_nn : 0 ≤ 1 + Real.log (q : ℝ) := by
        have := Real.log_nonneg (by exact_mod_cast hq_pos : (1 : ℝ) ≤ (q : ℝ)); linarith only [this]
      have h1 : Real.log (M : ℝ) * ((q : ℝ) * (1 + Real.log (q : ℝ))) ≤
          ((j + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (5 * (j / 6) + 5) * ((j + 1 : ℕ) : ℝ)) := by gcongr
      have hrew : ((j + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (5 * (j / 6) + 5) * ((j + 1 : ℕ) : ℝ)) =
          ((j + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (5 * (j / 6) + 5) := by ring
      rw [hrew] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_right hj2_le_4 hpow_big)
    have hS2_le : Real.log (M : ℝ) * (((M : ℝ) / (q : ℝ)) * (1 + Real.log (M : ℝ)) +
          (((U * U / q + 1 : ℕ) : ℝ) * ((q : ℝ) * (1 + Real.log (q : ℝ))))) ≤
        2 ^ 15 * ((j + 1 : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ (5 * (j / 6) + 5) := by
      have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
      have hM_div_q : (M : ℝ) / (q : ℝ) ≤ (2 : ℝ) ^ (5 * (j / 6) + 5) := by
        rw [div_le_iff₀ hqposR]
        have hnat : 2 * 2 ^ j ≤ 2 ^ (5 * (j / 6) + 5) * 2 ^ (j / 2 - 18) := by
          rw [show 2 * 2 ^ j = 2 ^ (j + 1) by rw [pow_succ'], ← pow_add]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        have hR : (M : ℝ) ≤ (2 : ℝ) ^ (5 * (j / 6) + 5) * (2 : ℝ) ^ (j / 2 - 18) := by
          have hMnat : M ≤ 2 ^ (5 * (j / 6) + 5) * 2 ^ (j / 2 - 18) := le_trans hM hnat
          exact_mod_cast hMnat
        exact le_trans hR (mul_le_mul_of_nonneg_left (by exact_mod_cast hq_lo) hpow_big)
      have hUVq : ((U * U / q + 1 : ℕ) : ℝ) * (q : ℝ) ≤ 2 * (2 : ℝ) ^ (5 * (j / 6) + 5) := by
        have h1 : (U * U / q + 1) * q ≤ U * U + q := by
          have := Nat.div_mul_le_self (U * U) q
          nlinarith only [this]
        have hUV_le : U * U ≤ 2 ^ (5 * (j / 6) + 5) := by
          dsimp only [U]; rw [← pow_add]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        have hq_le : q ≤ 2 ^ (5 * (j / 6) + 5) :=
          le_trans hq_hi (Nat.pow_le_pow_right (by norm_num) (by omega))
        have hnat : (U * U / q + 1) * q ≤ 2 * 2 ^ (5 * (j / 6) + 5) := by omega
        exact_mod_cast hnat
      have hqlog_nn : 0 ≤ 1 + Real.log (q : ℝ) := by
        have := Real.log_nonneg (by exact_mod_cast hq_pos : (1 : ℝ) ≤ (q : ℝ)); linarith only [this]
      have hpart1 : ((M : ℝ) / (q : ℝ)) * (1 + Real.log (M : ℝ)) ≤
          2 * ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (5 * (j / 6) + 5) := by
        have := mul_le_mul hM_div_q h1logM_le (by linarith only [hlogM_nn]) hpow_big
        linarith only [this]
      have hpart2 : ((U * U / q + 1 : ℕ) : ℝ) * ((q : ℝ) * (1 + Real.log (q : ℝ))) ≤
          2 * ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (5 * (j / 6) + 5) := by
        rw [← mul_assoc]
        have := mul_le_mul hUVq hlogq_le hqlog_nn (by positivity)
        linarith only [this]
      have hinner : ((M : ℝ) / (q : ℝ)) * (1 + Real.log (M : ℝ)) +
          (((U * U / q + 1 : ℕ) : ℝ) * ((q : ℝ) * (1 + Real.log (q : ℝ)))) ≤
          4 * ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (5 * (j / 6) + 5) := by linarith only [hpart1, hpart2]
      have hmul : Real.log (M : ℝ) * (((M : ℝ) / (q : ℝ)) * (1 + Real.log (M : ℝ)) +
          (((U * U / q + 1 : ℕ) : ℝ) * ((q : ℝ) * (1 + Real.log (q : ℝ))))) ≤
          ((j + 1 : ℕ) : ℝ) * (4 * ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (5 * (j / 6) + 5)) :=
        mul_le_mul hlogM_le hinner (by positivity) (by positivity)
      have hrew : ((j + 1 : ℕ) : ℝ) * (4 * ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (5 * (j / 6) + 5)) =
          4 * (((j + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (5 * (j / 6) + 5)) := by ring
      have hstep : 4 * (((j + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (5 * (j / 6) + 5)) ≤
          2 ^ 15 * ((j + 1 : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ (5 * (j / 6) + 5) := by
        have hstep1 := mul_le_mul_of_nonneg_right hj2_le_4 hpow_big
        have hnn4 : 0 ≤ ((j + 1 : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ (5 * (j / 6) + 5) := by positivity
        nlinarith only [hstep1, hnn4]
      exact le_trans hmul (by rw [hrew]; exact hstep)
    have htri_all :
        ‖(∑ n ∈ Icc 1 U, (ArithmeticFunction.vonMangoldt n : ℂ) * e (α * (n : ℝ))) +
          ((∑ m ∈ Icc 1 (min U M), ((ArithmeticFunction.moebius m : ℝ) : ℂ) *
              ∑ k ∈ Icc (U / m + 1) (M / m), ((Real.log (k : ℝ) : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ))) -
            (∑ m ∈ Icc 1 (min (U * U) M), ((vC U U m : ℝ) : ℂ) *
              ∑ k ∈ Icc (U / m + 1) (M / m), e (α * (m : ℝ) * (k : ℝ))) +
            (∑ m ∈ Ioc U M, (ArithmeticFunction.vonMangoldt m : ℂ) *
              ∑ k ∈ Ioc U (M / m), ((vB U k : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ))))‖ ≤
        ‖∑ n ∈ Icc 1 U, (ArithmeticFunction.vonMangoldt n : ℂ) * e (α * (n : ℝ))‖ +
        ‖∑ m ∈ Icc 1 (min U M), ((ArithmeticFunction.moebius m : ℝ) : ℂ) *
            ∑ k ∈ Icc (U / m + 1) (M / m), ((Real.log (k : ℝ) : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ))‖ +
        ‖∑ m ∈ Icc 1 (min (U * U) M), ((vC U U m : ℝ) : ℂ) *
            ∑ k ∈ Icc (U / m + 1) (M / m), e (α * (m : ℝ) * (k : ℝ))‖ +
        ‖∑ m ∈ Ioc U M, (ArithmeticFunction.vonMangoldt m : ℂ) *
            ∑ k ∈ Ioc U (M / m), ((vB U k : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ))‖ := by
      have h1 := norm_add_le
        (∑ n ∈ Icc 1 U, (ArithmeticFunction.vonMangoldt n : ℂ) * e (α * (n : ℝ)))
        ((∑ m ∈ Icc 1 (min U M), ((ArithmeticFunction.moebius m : ℝ) : ℂ) *
            ∑ k ∈ Icc (U / m + 1) (M / m), ((Real.log (k : ℝ) : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ))) -
          (∑ m ∈ Icc 1 (min (U * U) M), ((vC U U m : ℝ) : ℂ) *
            ∑ k ∈ Icc (U / m + 1) (M / m), e (α * (m : ℝ) * (k : ℝ))) +
          (∑ m ∈ Ioc U M, (ArithmeticFunction.vonMangoldt m : ℂ) *
            ∑ k ∈ Ioc U (M / m), ((vB U k : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ))))
      have h2 := norm_add_le
        ((∑ m ∈ Icc 1 (min U M), ((ArithmeticFunction.moebius m : ℝ) : ℂ) *
            ∑ k ∈ Icc (U / m + 1) (M / m), ((Real.log (k : ℝ) : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ))) -
          (∑ m ∈ Icc 1 (min (U * U) M), ((vC U U m : ℝ) : ℂ) *
            ∑ k ∈ Icc (U / m + 1) (M / m), e (α * (m : ℝ) * (k : ℝ))))
        (∑ m ∈ Ioc U M, (ArithmeticFunction.vonMangoldt m : ℂ) *
          ∑ k ∈ Ioc U (M / m), ((vB U k : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ)))
      have h3 := norm_sub_le
        (∑ m ∈ Icc 1 (min U M), ((ArithmeticFunction.moebius m : ℝ) : ℂ) *
          ∑ k ∈ Icc (U / m + 1) (M / m), ((Real.log (k : ℝ) : ℝ) : ℂ) * e (α * (m : ℝ) * (k : ℝ)))
        (∑ m ∈ Icc 1 (min (U * U) M), ((vC U U m : ℝ) : ℂ) *
          ∑ k ∈ Icc (U / m + 1) (M / m), e (α * (m : ℝ) * (k : ℝ)))
      linarith only [h1, h2, h3]
    have hS3_rew : ((j + 1 : ℕ) : ℝ) * (2 ^ 15 * ((j + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ (5 * (j / 6) + 5)) =
        2 ^ 15 * ((j + 1 : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ (5 * (j / 6) + 5) := by ring
    rw [hS3_rew] at hS3
    have hj4_nn : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ (5 * (j / 6) + 5) := by positivity
    linarith only [htri_all, hS0, hS1, hS2, hS3, hS0_le, hS1_le, hS2_le, hj4_nn]

private lemma prime_exp_sum_bound {j a q : ℕ} (hj : 150 ≤ j)
    (hq_lo : 2 ^ (j / 2 - 18) ≤ q) (hq_hi : q ≤ 2 ^ (j / 2 + 1)) (hcop : Nat.Coprime a q) :
    ‖∑ p ∈ ((2 * 2 ^ j).primesBelow \ (2 ^ j).primesBelow : Finset ℕ),
        e ((a : ℝ) * ((p : ℕ) : ℝ) / (q : ℝ))‖ ≤
      2 ^ 19 * ((j + 1 : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ (5 * (j / 6) + 5) := by
  set X := 2 ^ j
  have hX4 : 4 ≤ X := by
    have : 2 ^ 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  set B : ℝ := 2 ^ 17 * ((j + 1 : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ (5 * (j / 6) + 5)
  have hB_nn : 0 ≤ B := by positivity
  -- Step 1: Abel summation on Ico X (2*X) with weight w(n) = 1 / log n
  have hpart : ∀ n, X ≤ n → n ≤ 2 * X →
      ‖∑ k ∈ Ico X n, (ArithmeticFunction.vonMangoldt k : ℂ) * e ((a : ℝ) * (k : ℝ) / (q : ℝ))‖ ≤ 2 * B := by
    intro n hXn hn2X
    have hsplit : ∑ k ∈ Ico X n, (ArithmeticFunction.vonMangoldt k : ℂ) * e ((a : ℝ) * (k : ℝ) / (q : ℝ)) =
        (∑ k ∈ Icc 1 (n - 1), (ArithmeticFunction.vonMangoldt k : ℂ) * e ((a : ℝ) * (k : ℝ) / (q : ℝ))) -
        (∑ k ∈ Icc 1 (X - 1), (ArithmeticFunction.vonMangoldt k : ℂ) * e ((a : ℝ) * (k : ℝ) / (q : ℝ))) := by
      have hu : Icc 1 (n - 1) = Icc 1 (X - 1) ∪ Ico X n := by
        ext k; simp only [mem_Icc, mem_union, mem_Ico]; omega
      have hd : Disjoint (Icc 1 (X - 1)) (Ico X n) := by
        rw [disjoint_left]; intro k h1 h2; rw [mem_Icc] at h1; rw [mem_Ico] at h2; omega
      rw [hu, sum_union hd]; ring
    rw [hsplit]
    have h1 := mangoldt_exp_sum_bound hj (show n - 1 ≤ 2 * 2 ^ j by omega) hq_lo hq_hi hcop
    have h2 := mangoldt_exp_sum_bound hj (show X - 1 ≤ 2 * 2 ^ j by omega) hq_lo hq_hi hcop
    calc _ ≤ ‖∑ k ∈ Icc 1 (n - 1), (ArithmeticFunction.vonMangoldt k : ℂ) * e ((a : ℝ) * (k : ℝ) / (q : ℝ))‖ +
            ‖∑ k ∈ Icc 1 (X - 1), (ArithmeticFunction.vonMangoldt k : ℂ) * e ((a : ℝ) * (k : ℝ) / (q : ℝ))‖ :=
          norm_sub_le _ _
      _ ≤ B + B := add_le_add h1 h2
      _ = 2 * B := by ring
  have habel := abel_sum_Ico_antitone (M := X) (N := 2 * X) (by omega) (by omega)
    (fun k => 1 / Real.log (k : ℝ))
    (fun k hk => by
      have hk2 : 2 ≤ k := by have := (mem_Ico.mp hk).1; omega
      have : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      positivity)
    (fun k hk _ => by
      have hl1 : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      have hle : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast Nat.le_succ k)
      exact one_div_le_one_div_of_le hl1 hle)
    (fun k => (ArithmeticFunction.vonMangoldt k : ℂ) * e ((a : ℝ) * (k : ℝ) / (q : ℝ)))
    (2 * B) (by positivity) hpart
  have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
    have hX_ge_4 : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX4
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    calc (1 : ℝ) = 2 * (1 / 2) := by norm_num
      _ ≤ 2 * Real.log 2 := by linarith
      _ = Real.log (4 : ℝ) := by rw [h4, Real.log_pow]; norm_num
      _ ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) hX_ge_4
  have habel2 : ‖∑ k ∈ Ico X (2 * X),
      (((1 / Real.log (k : ℝ)) : ℝ) : ℂ) * ((ArithmeticFunction.vonMangoldt k : ℂ) * e ((a : ℝ) * (k : ℝ) / (q : ℝ)))‖ ≤ 2 * B := by
    have hw : 1 / Real.log (X : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hlogX_ge1
    calc _ ≤ (1 / Real.log (X : ℝ)) * (2 * B) := habel
      _ ≤ 1 * (2 * B) := mul_le_mul_of_nonneg_right hw (by positivity)
      _ = 2 * B := one_mul _
  -- Step 2: Split Ico X (2*X) into primes (which equals s j) and non-primes (proper prime powers)
  set S_p := (2 * X).primesBelow \ X.primesBelow
  have hSp_eq : (Ico X (2 * X)).filter Nat.Prime = S_p := by
    ext p
    simp only [mem_filter, mem_Ico, S_p, mem_sdiff, Nat.mem_primesBelow]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨h2, hp⟩, fun h => by omega⟩
    · rintro ⟨⟨h2, hp⟩, hnot⟩; exact ⟨⟨by by_contra hlt; exact hnot ⟨by omega, hp⟩, h2⟩, hp⟩
  have hsplit_p : ∑ k ∈ Ico X (2 * X),
        (((1 / Real.log (k : ℝ)) : ℝ) : ℂ) * ((ArithmeticFunction.vonMangoldt k : ℂ) * e ((a : ℝ) * (k : ℝ) / (q : ℝ))) =
      (∑ p ∈ S_p, e ((a : ℝ) * (p : ℝ) / (q : ℝ))) +
      ∑ k ∈ (Ico X (2 * X)).filter (fun k => ¬ Nat.Prime k),
        (((1 / Real.log (k : ℝ)) : ℝ) : ℂ) * ((ArithmeticFunction.vonMangoldt k : ℂ) * e ((a : ℝ) * (k : ℝ) / (q : ℝ))) := by
    rw [← sum_filter_add_sum_filter_not (Ico X (2 * X)) Nat.Prime, hSp_eq]
    congr 1
    refine sum_congr rfl fun p hp => ?_
    have hpP : p.Prime := (Nat.mem_primesBelow.mp (mem_sdiff.mp hp).1).2
    have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hpP.one_lt)).ne'
    rw [ArithmeticFunction.vonMangoldt_apply_prime hpP, ← mul_assoc]
    have h1 : (((1 / Real.log (p : ℝ)) : ℝ) : ℂ) * ((Real.log (p : ℝ) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, one_div_mul_cancel hlogp]; simp
    rw [h1, one_mul]
  -- Bound the non-prime proper prime powers
  set PP := ((Ico X (2 * X)).filter (fun k => ¬ Nat.Prime k)).filter (fun k => IsPrimePow k)
  have hpp_eq : ∑ k ∈ (Ico X (2 * X)).filter (fun k => ¬ Nat.Prime k),
        (((1 / Real.log (k : ℝ)) : ℝ) : ℂ) * ((ArithmeticFunction.vonMangoldt k : ℂ) * e ((a : ℝ) * (k : ℝ) / (q : ℝ))) =
      ∑ k ∈ PP, (((1 / Real.log (k : ℝ)) : ℝ) : ℂ) * ((ArithmeticFunction.vonMangoldt k : ℂ) * e ((a : ℝ) * (k : ℝ) / (q : ℝ))) := by
    rw [← sum_filter_add_sum_filter_not ((Ico X (2 * X)).filter (fun k => ¬ Nat.Prime k)) IsPrimePow]
    have hz : ∑ k ∈ ((Ico X (2 * X)).filter (fun k => ¬ Nat.Prime k)).filter (fun k => ¬ IsPrimePow k),
        (((1 / Real.log (k : ℝ)) : ℝ) : ℂ) * ((ArithmeticFunction.vonMangoldt k : ℂ) * e ((a : ℝ) * (k : ℝ) / (q : ℝ))) = 0 := by
      refine sum_eq_zero fun k hk => ?_
      have hnp : ¬ IsPrimePow k := (mem_filter.mp hk).2
      rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp]; simp
    rw [hz, add_zero]
  have hPP_sub : PP ⊆ ((range (2 ^ (j / 2 + 1) + 1)) ×ˢ (range (j + 2))).image (fun pr => pr.1 ^ pr.2) := by
    intro k hk
    simp only [PP, mem_filter, mem_Ico] at hk
    obtain ⟨⟨⟨hXk, hk2X⟩, hnotp⟩, hpp⟩ := hk
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, r, hpP, hr0, rfl⟩ := hpp
    have hr2 : 2 ≤ r := by
      by_contra hlt
      have hr1 : r = 1 := by omega
      subst hr1; rw [pow_one] at hnotp; exact hnotp hpP
    have hp_le : p ≤ 2 ^ (j / 2 + 1) := by
      have hp2 : p ^ 2 ≤ p ^ r := Nat.pow_le_pow_right hpP.pos hr2
      have hsq : p ^ 2 < (2 ^ (j / 2 + 1)) ^ 2 := by
        rw [← pow_mul]
        have h2X : 2 * X = 2 ^ (j + 1) := by dsimp only [X]; rw [pow_succ']
        have hpow : 2 ^ (j + 1) ≤ 2 ^ ((j / 2 + 1) * 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      by_contra hlt
      have : (2 ^ (j / 2 + 1)) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hr_lt : r < j + 2 := by
      have h2r : 2 ^ r < 2 ^ (j + 1) := by
        have h1 : 2 ^ r ≤ p ^ r := Nat.pow_le_pow_left hpP.two_le r
        have h2X : 2 * X = 2 ^ (j + 1) := by dsimp only [X]; rw [pow_succ']
        omega
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2r
      omega
    exact mem_image.mpr ⟨(p, r), mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr hr_lt⟩, rfl⟩
  have hPP_card : PP.card ≤ (2 ^ (j / 2 + 1) + 1) * (j + 2) := by
    calc PP.card ≤ (((range (2 ^ (j / 2 + 1) + 1)) ×ˢ (range (j + 2))).image (fun pr => pr.1 ^ pr.2)).card :=
          card_le_card hPP_sub
      _ ≤ ((range (2 ^ (j / 2 + 1) + 1)) ×ˢ (range (j + 2))).card := card_image_le
      _ = (2 ^ (j / 2 + 1) + 1) * (j + 2) := by simp
  have hPP_norm : ‖∑ k ∈ PP, (((1 / Real.log (k : ℝ)) : ℝ) : ℂ) *
      ((ArithmeticFunction.vonMangoldt k : ℂ) * e ((a : ℝ) * (k : ℝ) / (q : ℝ)))‖ ≤ B := by
    have h1 : ‖∑ k ∈ PP, (((1 / Real.log (k : ℝ)) : ℝ) : ℂ) *
        ((ArithmeticFunction.vonMangoldt k : ℂ) * e ((a : ℝ) * (k : ℝ) / (q : ℝ)))‖ ≤ (PP.card : ℝ) := by
      calc _ ≤ ∑ k ∈ PP, ‖(((1 / Real.log (k : ℝ)) : ℝ) : ℂ) *
                ((ArithmeticFunction.vonMangoldt k : ℂ) * e ((a : ℝ) * (k : ℝ) / (q : ℝ)))‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ PP, (1 : ℝ) := by
            refine sum_le_sum fun k hk => ?_
            have hkX : X ≤ k := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hk).1).1).1
            have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
            rw [norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos (one_div_pos.mpr hlog_pos),
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, one_div_mul_eq_div]
            exact (div_le_one hlog_pos).mpr ArithmeticFunction.vonMangoldt_le_log
        _ = (PP.card : ℝ) := by simp
    have h2 : ((2 ^ (j / 2 + 1) + 1) * (j + 2) : ℕ) ≤ 2 ^ 17 * (j + 1) ^ 4 * 2 ^ (5 * (j / 6) + 5) := by
      have hpow : 2 ^ (j / 2 + 1) + 1 ≤ 2 * 2 ^ (5 * (j / 6) + 5) := by
        have hle : 2 ^ (j / 2 + 1) ≤ 2 ^ (5 * (j / 6) + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hpos : 1 ≤ 2 ^ (5 * (j / 6) + 5) := Nat.one_le_two_pow
        omega
      have hj2 : j + 2 ≤ 2 * (j + 1) ^ 4 := by
        have h1 : j + 1 ≤ (j + 1) ^ 4 := Nat.le_self_pow (by norm_num) (j + 1)
        omega
      calc (2 ^ (j / 2 + 1) + 1) * (j + 2)
          ≤ (2 * 2 ^ (5 * (j / 6) + 5)) * (2 * (j + 1) ^ 4) := Nat.mul_le_mul hpow hj2
        _ = 4 * (j + 1) ^ 4 * 2 ^ (5 * (j / 6) + 5) := by ring
        _ ≤ 2 ^ 17 * (j + 1) ^ 4 * 2 ^ (5 * (j / 6) + 5) := by
            have : (4 : ℕ) ≤ 2 ^ 17 := by norm_num
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
    have h2R : ((PP.card : ℕ) : ℝ) ≤ B := by
      have hnat := le_trans hPP_card h2
      dsimp only [B]
      exact_mod_cast hnat
    exact le_trans h1 h2R
  -- Combine Step 1 and Step 2
  have hfinal_eq : ∑ p ∈ S_p, e ((a : ℝ) * (p : ℝ) / (q : ℝ)) =
      (∑ k ∈ Ico X (2 * X),
        (((1 / Real.log (k : ℝ)) : ℝ) : ℂ) * ((ArithmeticFunction.vonMangoldt k : ℂ) * e ((a : ℝ) * (k : ℝ) / (q : ℝ)))) -
      (∑ k ∈ PP, (((1 / Real.log (k : ℝ)) : ℝ) : ℂ) *
        ((ArithmeticFunction.vonMangoldt k : ℂ) * e ((a : ℝ) * (k : ℝ) / (q : ℝ)))) := by
    rw [hsplit_p, hpp_eq]; ring
  rw [hfinal_eq]
  have hsub_le := norm_sub_le
    (∑ k ∈ Ico X (2 * X),
      (((1 / Real.log (k : ℝ)) : ℝ) : ℂ) * ((ArithmeticFunction.vonMangoldt k : ℂ) * e ((a : ℝ) * (k : ℝ) / (q : ℝ))))
    (∑ k ∈ PP, (((1 / Real.log (k : ℝ)) : ℝ) : ℂ) *
      ((ArithmeticFunction.vonMangoldt k : ℂ) * e ((a : ℝ) * (k : ℝ) / (q : ℝ))))
  calc _ ≤ 2 * B + B := le_trans hsub_le (add_le_add habel2 hPP_norm)
    _ ≤ 4 * B := by linarith only [hB_nn]
    _ = 2 ^ 19 * ((j + 1 : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ (5 * (j / 6) + 5) := by dsimp only [B]; ring

/- Section 5: Final assembly for testBit (j / 2) equidistribution -/

private lemma testBit_eq_decide_mod (p k : ℕ) :
    p.testBit k = decide (2 ^ k ≤ p % (2 * 2 ^ k)) := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hdiv_mod : p % (2 * 2 ^ k) = p % 2 ^ k + 2 ^ k * ((p / 2 ^ k) % 2) := by
    have h1 := Nat.div_add_mod p (2 ^ k)
    have h2 := Nat.div_add_mod (p / 2 ^ k) 2
    have h3 : p = (2 * 2 ^ k) * (p / 2 ^ k / 2) + (p % 2 ^ k + 2 ^ k * ((p / 2 ^ k) % 2)) := by
      nlinarith
    have hlt : p % 2 ^ k + 2 ^ k * ((p / 2 ^ k) % 2) < 2 * 2 ^ k := by
      have hm1 := Nat.mod_lt p hpos
      have hm2 := Nat.mod_lt (p / 2 ^ k) (by norm_num : 0 < 2)
      nlinarith
    conv_lhs => rw [h3]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod, hdiv_mod]
  have hm1 := Nat.mod_lt p hpos
  have hm2 := Nat.mod_lt (p / 2 ^ k) (by norm_num : 0 < 2)
  rcases Nat.mod_two_eq_zero_or_one (p / 2 ^ k) with h0 | h1
  · rw [h0]; simp; omega
  · rw [h1]; simp

private lemma pow_dom_final : ∀ m ≥ 195, 2 ^ 57 * (6 * m + 37) ^ 5 ≤ 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    have hstep : (6 * (k + 1) + 37) ^ 5 ≤ 2 * (6 * k + 37) ^ 5 := by
      have h1 : 100 * (6 * (k + 1) + 37) ≤ 101 * (6 * k + 37) := by omega
      have h2 : (100 * (6 * (k + 1) + 37)) ^ 5 ≤ (101 * (6 * k + 37)) ^ 5 :=
        Nat.pow_le_pow_left h1 5
      rw [mul_pow, mul_pow] at h2
      have h3 : 101 ^ 5 ≤ 2 * 100 ^ 5 := by norm_num
      have h4 : 100 ^ 5 * (6 * (k + 1) + 37) ^ 5 ≤ (2 * 100 ^ 5) * (6 * k + 37) ^ 5 :=
        le_trans h2 (Nat.mul_le_mul_right _ h3)
      have h5 : 100 ^ 5 * (6 * (k + 1) + 37) ^ 5 ≤ 100 ^ 5 * (2 * (6 * k + 37) ^ 5) := by linarith
      exact Nat.le_of_mul_le_mul_left h5 (by positivity)
    calc 2 ^ 57 * (6 * (k + 1) + 37) ^ 5
        ≤ 2 ^ 57 * (2 * (6 * k + 37) ^ 5) := Nat.mul_le_mul_left _ hstep
      _ = 2 * (2 ^ 57 * (6 * k + 37) ^ 5) := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ k * 2 := mul_comm _ _

theorem bit_half_equidistrib :
    ∃ J : ℕ, ∀ j ≥ J,
      let s := (2 * 2 ^ j).primesBelow \ (2 ^ j).primesBelow
      let T := s.filter (fun p : ℕ => p.testBit (j / 2) = true)
      let F := s.filter (fun p : ℕ => p.testBit (j / 2) = false)
      101 * T.card ≤ 51 * s.card ∧ 101 * F.card ≤ 51 * s.card := by
  obtain ⟨J0, hJ0⟩ := dyadic_primes_lower
  refine ⟨max J0 1200, fun j hj => ?_⟩
  have hj0 : J0 ≤ j := le_trans (le_max_left _ _) hj
  have hj1200 : 1200 ≤ j := le_trans (le_max_right _ _) hj
  set s := (2 * 2 ^ j).primesBelow \ (2 ^ j).primesBelow
  set Q := 2 * 2 ^ (j / 2)
  have hQpos : 0 < Q := by have : 0 < 2 ^ (j / 2) := Nat.two_pow_pos _; omega
  have hQeven : Even Q := ⟨2 ^ (j / 2), by dsimp only [Q]; ring⟩
  have hQdiv2 : Q / 2 = 2 ^ (j / 2) := Nat.mul_div_cancel_left _ (by norm_num)
  have hboth : ∀ b : Bool, 101 * (s.filter (fun p => p.testBit (j / 2) = b)).card ≤ 51 * s.card := by
    intro b
    have hfilt : s.filter (fun p => p.testBit (j / 2) = b) =
        s.filter (fun p => decide (Q / 2 ≤ p % Q) = b) := by
      refine filter_congr fun p _ => ?_
      rw [hQdiv2, testBit_eq_decide_mod]
    rw [hfilt]
    have hfej := fejer_half_bound s Q hQpos hQeven b
    have hsum_h : 4 * ∑ h ∈ Ico (1 : ℕ) 500000, ‖∑ p ∈ s, e ((h : ℝ) * (p : ℝ) / (Q : ℝ))‖ ≤
        (1 / 1000 : ℝ) * (s.card : ℝ) := by
      have hterm : ∀ h ∈ Ico (1 : ℕ) 500000,
          ‖∑ p ∈ s, e ((h : ℝ) * (p : ℝ) / (Q : ℝ))‖ ≤
            2 ^ 19 * ((j + 1 : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ (5 * (j / 6) + 5) := by
        intro h hh
        rw [mem_Ico] at hh
        set g := Nat.gcd h Q
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left Q hh.1
        set a := h / g
        set q := Q / g
        have hcop : Nat.Coprime a q := Nat.coprime_div_gcd_div_gcd hg_pos
        have hg_le : g ≤ h := Nat.le_of_dvd hh.1 (Nat.gcd_dvd_left h Q)
        have hq_hi : q ≤ 2 ^ (j / 2 + 1) := by
          have : Q = 2 ^ (j / 2 + 1) := by dsimp only [Q]; rw [pow_succ']
          exact le_trans (Nat.div_le_self Q g) this.le
        have hq_lo : 2 ^ (j / 2 - 18) ≤ q := by
          have hg_lt : g < 2 ^ 19 := by
            have h500 : (500000 : ℕ) < 2 ^ 19 := by norm_num
            omega
          have hmul : 2 ^ (j / 2 - 18) * g ≤ Q := by
            have hQeq : Q = 2 ^ (j / 2 + 1) := by dsimp only [Q]; rw [pow_succ']
            calc 2 ^ (j / 2 - 18) * g ≤ 2 ^ (j / 2 - 18) * 2 ^ 19 := Nat.mul_le_mul_left _ hg_lt.le
              _ = 2 ^ (j / 2 + 1) := by rw [← pow_add]; congr 1; omega
              _ = Q := hQeq.symm
          exact (Nat.le_div_iff_mul_le hg_pos).mpr hmul
        have harg : ∀ p : ℕ, (h : ℝ) * (p : ℝ) / (Q : ℝ) = (a : ℝ) * (p : ℝ) / (q : ℝ) := by
          intro p
          have hh_eq : (h : ℝ) = (g : ℝ) * (a : ℝ) := by
            exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left h Q)).symm
          have hQ_eq : (Q : ℝ) = (g : ℝ) * (q : ℝ) := by
            exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right h Q)).symm
          have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
          rw [hh_eq, hQ_eq]; field_simp [hgR]
        simp_rw [harg]
        exact prime_exp_sum_bound (by omega) hq_lo hq_hi hcop
      have hcard_Ico : ((Ico (1 : ℕ) 500000).card : ℝ) ≤ 2 ^ 19 := by
        rw [Nat.card_Ico]; norm_num
      have hsum_le : 4 * ∑ h ∈ Ico (1 : ℕ) 500000, ‖∑ p ∈ s, e ((h : ℝ) * (p : ℝ) / (Q : ℝ))‖ ≤
          2 ^ 40 * ((j + 1 : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ (5 * (j / 6) + 5) := by
        calc 4 * ∑ h ∈ Ico (1 : ℕ) 500000, ‖∑ p ∈ s, e ((h : ℝ) * (p : ℝ) / (Q : ℝ))‖
            ≤ 4 * ∑ _h ∈ Ico (1 : ℕ) 500000, (2 ^ 19 * ((j + 1 : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ (5 * (j / 6) + 5)) :=
              mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by norm_num)
          _ = 4 * ((Ico (1 : ℕ) 500000).card : ℝ) * (2 ^ 19 * ((j + 1 : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ (5 * (j / 6) + 5)) := by
              simp [mul_assoc]
          _ ≤ 4 * (2 ^ 19) * (2 ^ 19 * ((j + 1 : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ (5 * (j / 6) + 5)) := by gcongr
          _ = 2 ^ 40 * ((j + 1 : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ (5 * (j / 6) + 5) := by ring
      have hcheb : (2 : ℝ) ^ j ≤ 4 * ((j + 1 : ℕ) : ℝ) * (s.card : ℝ) := hJ0 j hj0
      have hdom : 4000 * ((j + 1 : ℕ) : ℝ) * (2 ^ 40 * ((j + 1 : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ (5 * (j / 6) + 5)) ≤
          (2 : ℝ) ^ j := by
        set m := j / 6 - 5
        have hm195 : 195 ≤ m := by omega
        have hpm := pow_dom_final m hm195
        have hj1_le : j + 1 ≤ 6 * m + 37 := by omega
        have hpow_le : 2 ^ m * 2 ^ (5 * (j / 6) + 5) ≤ 2 ^ j := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        have hnat : 4000 * (j + 1) * (2 ^ 40 * (j + 1) ^ 4 * 2 ^ (5 * (j / 6) + 5)) ≤ 2 ^ j := by
          have h4000 : 4000 * 2 ^ 40 ≤ 2 ^ 57 := by norm_num
          calc 4000 * (j + 1) * (2 ^ 40 * (j + 1) ^ 4 * 2 ^ (5 * (j / 6) + 5))
              = (4000 * 2 ^ 40) * (j + 1) ^ 5 * 2 ^ (5 * (j / 6) + 5) := by ring
            _ ≤ 2 ^ 57 * (6 * m + 37) ^ 5 * 2 ^ (5 * (j / 6) + 5) := by
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h4000 (Nat.pow_le_pow_left hj1_le 5))
            _ ≤ 2 ^ m * 2 ^ (5 * (j / 6) + 5) := Nat.mul_le_mul_right _ hpm
            _ ≤ 2 ^ j := hpow_le
        exact_mod_cast hnat
      have hj1_pos : (0 : ℝ) < 4 * ((j + 1 : ℕ) : ℝ) := by positivity
      have hmul : 4 * ((j + 1 : ℕ) : ℝ) * (2 ^ 40 * ((j + 1 : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ (5 * (j / 6) + 5)) ≤
          4 * ((j + 1 : ℕ) : ℝ) * ((1 / 1000 : ℝ) * (s.card : ℝ)) := by
        linarith
      exact le_trans hsum_le (le_of_mul_le_mul_left hmul hj1_pos)
    have hreal : ((s.filter (fun p => decide (Q / 2 ≤ p % Q) = b)).card : ℝ) ≤
        (502 / 999 + 1 / 1000 : ℝ) * (s.card : ℝ) := by linarith
    have hnatR : (101 : ℝ) * ((s.filter (fun p => decide (Q / 2 ≤ p % Q) = b)).card : ℝ) ≤
        (51 : ℝ) * (s.card : ℝ) := by
      have hsnn : (0 : ℝ) ≤ (s.card : ℝ) := Nat.cast_nonneg _
      linarith
    exact_mod_cast hnatR
  exact ⟨hboth true, hboth false⟩

end OMA_BitHalf


theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1.H2 := by
  obtain ⟨J, hJ⟩ := OMA_BitHalf.bit_half_equidistrib
  refine ⟨J, fun j hj => ?_⟩
  have hF := (hJ j hj).2
  have hpart : (((2 * 2 ^ j).primesBelow \ (2 ^ j).primesBelow).filter (fun p : ℕ => p.testBit (j / 2) = true)).card +
      (((2 * 2 ^ j).primesBelow \ (2 ^ j).primesBelow).filter (fun p : ℕ => p.testBit (j / 2) = false)).card =
      ((2 * 2 ^ j).primesBelow \ (2 ^ j).primesBelow).card := by
    have h := Finset.card_filter_add_card_filter_not (s := (2 * 2 ^ j).primesBelow \ (2 ^ j).primesBelow)
      (fun p : ℕ => p.testBit (j / 2) = true)
    have hnot : (((2 * 2 ^ j).primesBelow \ (2 ^ j).primesBelow).filter fun p : ℕ => ¬ p.testBit (j / 2) = true) =
        ((2 * 2 ^ j).primesBelow \ (2 ^ j).primesBelow).filter fun p : ℕ => p.testBit (j / 2) = false := by
      ext p; cases hp : p.testBit (j / 2) <;> simp [hp]
    rwa [hnot] at h
  dsimp only
  omega
