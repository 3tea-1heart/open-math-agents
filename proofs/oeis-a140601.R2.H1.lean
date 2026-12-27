import OMAReductions.R_oeis_a140601_R2

/-!
# Proof of `oeis-a140601.R2.H1`

Proves the local Kummer carry criterion for `((r + x).choose x).factorization p`:
either `c` carries already occur in levels `1 ≤ i ≤ Nat.log p x`, or the top-window
carry condition `q ≤ r % q + x` (with `q = p^(j + (e - c))`) forces a carry at every
level `i ∈ [j + 1, j + (e - c)]`, yielding at least `e` carries in total.
-/

namespace OMA.P_oeis_a140601_R2_H1

open Finset

private lemma div_succ_eq (m d : ℕ) (hd : 0 < d) :
    (m + 1) / d = m / d + if d ∣ m + 1 then 1 else 0 := by
  by_cases h : d ∣ m + 1
  · rw [if_pos h]
    rcases h with ⟨k, hk⟩
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hp
      · omega
      · exact hp
    have h1 : (m + 1) / d = k := by rw [hk, Nat.mul_div_cancel_left k hd]
    have h2 : m / d = k - 1 := by
      have hm : m = d * (k - 1) + (d - 1) := by
        have : d * k = d * (k - 1) + d := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega]
          rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [hm, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    omega
  · rw [if_neg h, Nat.add_zero]
    have hrem : (m + 1) % d ≠ 0 := fun h0 => h (Nat.dvd_of_mod_eq_zero h0)
    have hmod_lt : m % d + 1 < d := by
      have hlt : m % d < d := Nat.mod_lt m hd
      have hmod1 : (m + 1) % d = (m % d + 1) % d := by
        have hm := Nat.div_add_mod m d
        conv_lhs => rw [show m + 1 = d * (m / d) + (m % d + 1) by omega]
        exact Nat.mul_add_mod d (m / d) (m % d + 1)
      by_contra hge
      have heq : m % d + 1 = d := by omega
      rw [heq, Nat.mod_self] at hmod1
      exact hrem hmod1
    have hdiv : (m + 1) = d * (m / d) + (m % d + 1) := by
      have := Nat.div_add_mod m d; omega
    conv_lhs => rw [hdiv]
    rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hmod_lt, Nat.add_zero]

private lemma factorization_eq_card_dvd {p n b : ℕ} (hp : p.Prime) (hn : 0 < n) (hb : n < p ^ b) :
    n.factorization p = ((Ico 1 b).filter fun i => p ^ i ∣ n).card := by
  have hle : n.factorization p < b := by
    by_contra hge
    have h1 : p ^ b ≤ p ^ (n.factorization p) := Nat.pow_le_pow_right hp.pos (by omega)
    have h2 : p ^ (n.factorization p) ≤ n :=
      Nat.le_of_dvd hn (Nat.ordProj_dvd n p)
    omega
  have hset : ((Ico 1 b).filter fun i => p ^ i ∣ n) = Icc 1 (n.factorization p) := by
    ext i
    simp only [mem_filter, mem_Ico, mem_Icc, hp.pow_dvd_iff_le_factorization hn.ne']
    omega
  rw [hset, Nat.card_Icc]
  omega

private lemma legendre_factorial {p n b : ℕ} (hp : p.Prime) (hb : n < p ^ b) :
    n.factorial.factorization p = ∑ i ∈ Ico 1 b, n / p ^ i := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm_lt : m < p ^ b := by omega
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m),
      Finsupp.add_apply, ih hm_lt, factorization_eq_card_dvd hp (Nat.succ_pos m) hb]
    have hstep : ∑ i ∈ Ico 1 b, (m + 1) / p ^ i =
        (∑ i ∈ Ico 1 b, m / p ^ i) + ∑ i ∈ Ico 1 b, if p ^ i ∣ m + 1 then 1 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact div_succ_eq m (p ^ i) (pow_pos hp.pos i)
    rw [hstep, ← Finset.card_filter, Nat.add_comm]

private lemma add_div_eq_carry (r x d : ℕ) (hd : 0 < d) :
    (r + x) / d = r / d + x / d + if d ≤ r % d + x % d then 1 else 0 := by
  have hr := Nat.div_add_mod r d
  have hx := Nat.div_add_mod x d
  have hrm : r % d < d := Nat.mod_lt r hd
  have hxm : x % d < d := Nat.mod_lt x hd
  have hsum : r + x = d * (r / d + x / d) + (r % d + x % d) := by
    rw [Nat.mul_add]; omega
  rw [hsum, Nat.mul_add_div hd]
  congr 1
  by_cases hc : d ≤ r % d + x % d
  · rw [if_pos hc]
    have hrem : r % d + x % d = d * 1 + (r % d + x % d - d) := by omega
    rw [hrem, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  · rw [if_neg hc]
    exact Nat.div_eq_of_lt (by omega)

private lemma kummer_choose {p r x b : ℕ} (hp : p.Prime) (hb : r + x < p ^ b) :
    ((r + x).choose x).factorization p =
      ((Ico 1 b).filter fun i => p ^ i ≤ r % p ^ i + x % p ^ i).card := by
  have hcho := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left x r)
  rw [Nat.add_sub_cancel] at hcho
  have hne1 : (r + x).choose x ≠ 0 := (Nat.choose_pos (Nat.le_add_left x r)).ne'
  have hne2 : x.factorial ≠ 0 := Nat.factorial_ne_zero x
  have hne3 : r.factorial ≠ 0 := Nat.factorial_ne_zero r
  have hfac : ((r + x).choose x).factorization p + x.factorial.factorization p +
      r.factorial.factorization p = (r + x).factorial.factorization p := by
    have h := congrArg (fun k : ℕ => k.factorization p) hcho
    rw [Nat.factorization_mul (Nat.mul_ne_zero hne1 hne2) hne3,
      Nat.factorization_mul hne1 hne2, Finsupp.add_apply, Finsupp.add_apply] at h
    exact h
  rw [legendre_factorial hp hb, legendre_factorial hp (by omega : r < p ^ b),
    legendre_factorial hp (by omega : x < p ^ b)] at hfac
  have hdiff : ∑ i ∈ Ico 1 b, (r + x) / p ^ i =
      (∑ i ∈ Ico 1 b, r / p ^ i) + (∑ i ∈ Ico 1 b, x / p ^ i) +
      ((Ico 1 b).filter fun i => p ^ i ≤ r % p ^ i + x % p ^ i).card := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact add_div_eq_carry r x (p ^ i) (pow_pos hp.pos i)
  omega

private lemma h1_proof : OMA.R_oeis_a140601_R2.H1 := by
  intro p r x e hp
  dsimp only
  set j : ℕ := Nat.log p x
  set S₁ : Finset ℕ := (Icc 1 j).filter fun i => p ^ i ≤ r % p ^ i + x % p ^ i
  set c : ℕ := S₁.card
  set q : ℕ := p ^ (j + (e - c))
  intro hcond
  set b : ℕ := max (r + x + 1) (j + (e - c) + 1)
  have hb_lt : r + x < p ^ b := by
    have h1 : r + x < b := by omega
    have h2 : b < p ^ b := Nat.lt_pow_self hp.one_lt
    exact h1.trans h2
  rw [kummer_choose hp hb_lt]
  rcases hcond with hec | hq
  · have hsub : S₁ ⊆ (Ico 1 b).filter fun i => p ^ i ≤ r % p ^ i + x % p ^ i := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiI, hcar⟩
      rcases Finset.mem_Icc.mp hiI with ⟨hi1, hij⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi1, by omega⟩, hcar⟩
    exact hec.trans (Finset.card_le_card hsub)
  · by_cases hec : e ≤ c
    · have hsub : S₁ ⊆ (Ico 1 b).filter fun i => p ^ i ≤ r % p ^ i + x % p ^ i := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiI, hcar⟩
        rcases Finset.mem_Icc.mp hiI with ⟨hi1, hij⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi1, by omega⟩, hcar⟩
      exact hec.trans (Finset.card_le_card hsub)
    · have hx_pos : 0 < x := by
        by_contra h0
        have hx0 : x = 0 := by omega
        subst hx0
        have hq_pos : 0 < q := pow_pos hp.pos _
        have hmod_lt : r % q < q := Nat.mod_lt r hq_pos
        omega
      set S₂ : Finset ℕ := Icc (j + 1) (j + (e - c))
      have hS₂_sub : S₂ ⊆ (Ico 1 b).filter fun i => p ^ i ≤ r % p ^ i + x % p ^ i := by
        intro i hi
        rcases Finset.mem_Icc.mp hi with ⟨hij1, hi_top⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
        have hx_lt : x < p ^ i := Nat.lt_pow_of_log_lt hp.one_lt (by omega : Nat.log p x < i)
        rw [Nat.mod_eq_of_lt hx_lt]
        have hdvd : p ^ i ∣ q := Nat.pow_dvd_pow p hi_top
        have hpi_pos : 0 < p ^ i := pow_pos hp.pos i
        have hq_pos : 0 < q := pow_pos hp.pos _
        have hmod_eq : (r % q) % p ^ i = r % p ^ i := Nat.mod_mod_of_dvd r hdvd
        have hdiv_add : p ^ i * ((r % q) / p ^ i) + r % p ^ i = r % q := by
          rw [← hmod_eq]; exact Nat.div_add_mod (r % q) (p ^ i)
        have hdiv_lt : (r % q) / p ^ i < q / p ^ i := by
          rw [Nat.div_lt_iff_lt_mul hpi_pos, Nat.mul_comm, Nat.mul_div_cancel' hdvd]
          exact Nat.mod_lt r hq_pos
        have hmul_le : p ^ i * ((r % q) / p ^ i) + p ^ i ≤ q := by
          have h1 : (r % q) / p ^ i + 1 ≤ q / p ^ i := hdiv_lt
          calc p ^ i * ((r % q) / p ^ i) + p ^ i
              = p ^ i * ((r % q) / p ^ i + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ ≤ p ^ i * (q / p ^ i) := Nat.mul_le_mul_left (p ^ i) h1
            _ = q := Nat.mul_div_cancel' hdvd
        omega
      have hS₁_sub : S₁ ⊆ (Ico 1 b).filter fun i => p ^ i ≤ r % p ^ i + x % p ^ i := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiI, hcar⟩
        rcases Finset.mem_Icc.mp hiI with ⟨hi1, hij⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi1, by omega⟩, hcar⟩
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi1).1).2
        have h2 := (Finset.mem_Icc.mp hi2).1
        omega
      have hcard_union : (S₁ ∪ S₂).card ≤
          ((Ico 1 b).filter fun i => p ^ i ≤ r % p ^ i + x % p ^ i).card :=
        Finset.card_le_card (Finset.union_subset hS₁_sub hS₂_sub)
      rw [Finset.card_union_of_disjoint hdisj, Nat.card_Icc] at hcard_union
      omega

end OMA.P_oeis_a140601_R2_H1

theorem OMA.solution : OMA.R_oeis_a140601_R2.H1 :=
  OMA.P_oeis_a140601_R2_H1.h1_proof
