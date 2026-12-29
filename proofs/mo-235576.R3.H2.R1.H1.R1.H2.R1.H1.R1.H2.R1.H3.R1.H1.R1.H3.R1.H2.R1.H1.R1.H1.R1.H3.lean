import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# Splitting `p1 = 107, p2 = 109, p3 = 137` by `p4` in `ω(m) = 6`

Reduction of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3` into `139..167`, `173..241` (with tail `p4 ≥ 251` eliminated).
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1

open ArithmeticFunction

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma geom_sum_step {p : ℕ} (hp : 1 ≤ p) :
    ∀ k : ℕ, (p - 1) * (∑ i ∈ Finset.range k, p ^ i) + 1 = p ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, add_assoc, add_comm ((p - 1) * p ^ k) 1, ← add_assoc, ih]
    rw [pow_succ']; zify [hp]; ring

private lemma sigma_p2e_upper {p e : ℕ} (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ (2 * e)) ≤ p * p ^ (2 * e) := by
  rw [sigma_one_apply_prime_pow hp]
  have h := geom_sum_step hp.one_le (2 * e + 1)
  rw [pow_succ'] at h
  omega

private lemma up_mono {p e M : ℕ} (hp : p.Prime) (hM1 : 1 < M) (hMp : M ≤ p) :
    (M - 1) * sigma 1 (p ^ (2 * e)) ≤ M * p ^ (2 * e) := by
  have hsub : (M - 1) * p ≤ M * (p - 1) := by
    zify [le_of_lt hM1, le_of_lt (lt_of_lt_of_le hM1 hMp)]; linarith
  have hsig := sigma_p2e_upper (e := e) hp
  have hMpos : 0 < p - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le hM1 hMp)
  have hmul : (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1) ≤ M * p ^ (2 * e) * (p - 1) := by
    calc (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1)
        = (M - 1) * ((p - 1) * sigma 1 (p ^ (2 * e))) := by ring
      _ ≤ (M - 1) * (p * p ^ (2 * e)) := Nat.mul_le_mul_left _ hsig
      _ = ((M - 1) * p) * p ^ (2 * e) := by ring
      _ ≤ (M * (p - 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hsub
      _ = M * p ^ (2 * e) * (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hMpos

private lemma up_step {N0 D0 B0 S0 num den B1 S1 : ℕ}
    (h0 : D0 * S0 ≤ N0 * B0) (h1 : den * S1 ≤ num * B1) :
    (D0 * den) * (S0 * S1) ≤ (N0 * num) * (B0 * B1) := by
  calc (D0 * den) * (S0 * S1) = (D0 * S0) * (den * S1) := by ring
    _ ≤ (N0 * B0) * (num * B1) := Nat.mul_le_mul h0 h1
    _ = (N0 * num) * (B0 * B1) := by ring

private lemma factor_m6 {m p1 p2 p3 p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5, p6}) :
    m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) ∧
    sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)) := by
  have hm_eq : m = p1 ^ m.factorization p1 * p2 ^ m.factorization p2 *
      p3 ^ m.factorization p3 * p4 ^ m.factorization p4 *
      p5 ^ m.factorization p5 * p6 ^ m.factorization p6 := by
    have hfac : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      (Nat.prod_factorization_pow_eq_self hm0).symm
    have hn1 : p1 ∉ ({p2, p3, p4, p5, p6} : Finset ℕ) := by simp; omega
    have hn2 : p2 ∉ ({p3, p4, p5, p6} : Finset ℕ) := by simp; omega
    have hn3 : p3 ∉ ({p4, p5, p6} : Finset ℕ) := by simp; omega
    have hn4 : p4 ∉ ({p5, p6} : Finset ℕ) := by simp; omega
    have hn5 : p5 ∉ ({p6} : Finset ℕ) := by simp; omega
    rw [hpf, Finset.prod_insert hn1, Finset.prod_insert hn2, Finset.prod_insert hn3,
      Finset.prod_insert hn4, Finset.prod_insert hn5, Finset.prod_singleton] at hfac
    simpa [mul_assoc] using hfac
  have hmsq : m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) := by
    conv_lhs => rw [hm_eq]
    simp only [mul_pow, ← pow_mul, mul_comm _ 2]
  have hcop : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → ∀ x y, Nat.Coprime (a ^ x) (b ^ y) :=
    fun ha hb hlt x y => ((ha.coprime_iff_not_dvd.mpr
      (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)).pow x y)
  have h13 := h12.trans h23; have h14 := h13.trans h34; have h15 := h14.trans h45; have h16 := h15.trans h56
  have h24 := h23.trans h34; have h25 := h24.trans h45; have h26 := h25.trans h56
  have h35 := h34.trans h45; have h36 := h35.trans h56
  have h46 := h45.trans h56
  have c1 : Nat.Coprime (p1 ^ (2 * m.factorization p1))
      (p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
       p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp1 hp2 h12 _ _) (hcop hp1 hp3 h13 _ _)) (hcop hp1 hp4 h14 _ _)) (hcop hp1 hp5 h15 _ _))
      (hcop hp1 hp6 h16 _ _)
  have c2 : Nat.Coprime (p2 ^ (2 * m.factorization p2))
      (p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
       p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp2 hp3 h23 _ _) (hcop hp2 hp4 h24 _ _)) (hcop hp2 hp5 h25 _ _))
      (hcop hp2 hp6 h26 _ _)
  have c3 : Nat.Coprime (p3 ^ (2 * m.factorization p3))
      (p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp3 hp4 h34 _ _) (hcop hp3 hp5 h35 _ _)) (hcop hp3 hp6 h36 _ _)
  have c4 : Nat.Coprime (p4 ^ (2 * m.factorization p4))
      (p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (hcop hp4 hp5 h45 _ _) (hcop hp4 hp6 h46 _ _)
  have c5 : Nat.Coprime (p5 ^ (2 * m.factorization p5)) (p6 ^ (2 * m.factorization p6)) :=
    hcop hp5 hp6 h56 _ _
  refine ⟨hmsq, ?_⟩
  rw [hmsq]
  simp only [mul_assoc]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c1),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c2),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c3),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c4),
    isMultiplicative_sigma.map_mul_of_coprime c5]

private lemma elim_upper27 {m N D : ℕ} (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hm0 : m ≠ 0) (hDm : D < m ^ 2)
    (hU : D * sigma 1 (m ^ 2) ≤ N * m ^ 2) (hND : 26 * N < 27 * D) : False := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := Nat.mul_pos (by norm_num) hm1
  have h27 : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, hsig_ge, h27m] at heq ⊢; linarith only [heq]
  have h1 : D * (26 * sigma 1 (m ^ 2)) ≤ 26 * N * m ^ 2 := by linarith only [hU]
  have h2 : 26 * N * m ^ 2 + m ^ 2 ≤ 27 * D * m ^ 2 := by
    calc 26 * N * m ^ 2 + m ^ 2 = (26 * N + 1) * m ^ 2 := by ring
      _ ≤ 27 * D * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hND
  have h3 : D * (26 * sigma 1 (m ^ 2)) + D = 27 * D * m ^ 2 := by
    rw [h27]; zify [h27m]; ring
  linarith only [h1, h2, h3, hDm]

private lemma elim_upper_m6 {m p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5, p6})
    (hq1 : 1 < q1) (hq2 : 1 < q2) (hq3 : 1 < q3) (hq4 : 1 < q4) (hq5 : 1 < q5) (hq6 : 1 < q6)
    (hle1 : q1 ≤ p1) (hle2 : q2 ≤ p2) (hle3 : q3 ≤ p3) (hle4 : q4 ≤ p4) (hle5 : q5 ≤ p5) (hle6 : q6 ≤ p6)
    (hrat : 26 * (q1 * q2 * q3 * q4 * q5 * q6) <
      27 * ((q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) * (q6 - 1))) :
    False := by
  obtain ⟨hmsq, hs0⟩ := factor_m6 hm0 hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
  have hm_ge : ∀ {p : ℕ}, p.Prime → p ∈ m.primeFactors → 1 ≤ m.factorization p := fun hp hm =>
    (hp.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hm)
  have he1 := hm_ge hp1 (by rw [hpf]; simp)
  have he2 := hm_ge hp2 (by rw [hpf]; simp)
  have he3 := hm_ge hp3 (by rw [hpf]; simp)
  have he4 := hm_ge hp4 (by rw [hpf]; simp)
  have he5 := hm_ge hp5 (by rw [hpf]; simp)
  have he6 := hm_ge hp6 (by rw [hpf]; simp)
  have hu1 := up_mono (e := m.factorization p1) hp1 hq1 hle1
  have hu2 := up_mono (e := m.factorization p2) hp2 hq2 hle2
  have hu3 := up_mono (e := m.factorization p3) hp3 hq3 hle3
  have hu4 := up_mono (e := m.factorization p4) hp4 hq4 hle4
  have hu5 := up_mono (e := m.factorization p5) hp5 hq5 hle5
  have hu6 := up_mono (e := m.factorization p6) hp6 hq6 hle6
  have hU := up_step (up_step (up_step (up_step (up_step hu1 hu2) hu3) hu4) hu5) hu6
  rw [← hmsq, ← hs0] at hU
  have h1p : q1 - 1 < p1 ^ (2 * m.factorization p1) :=
    lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one)
      (le_trans hle1 (Nat.le_self_pow (by linarith only [he1]) p1))
  have h2p : q2 - 1 ≤ p2 ^ (2 * m.factorization p2) :=
    le_trans (Nat.sub_le q2 1) (le_trans hle2 (Nat.le_self_pow (by linarith only [he2]) p2))
  have h3p : q3 - 1 ≤ p3 ^ (2 * m.factorization p3) :=
    le_trans (Nat.sub_le q3 1) (le_trans hle3 (Nat.le_self_pow (by linarith only [he3]) p3))
  have h4p : q4 - 1 ≤ p4 ^ (2 * m.factorization p4) :=
    le_trans (Nat.sub_le q4 1) (le_trans hle4 (Nat.le_self_pow (by linarith only [he4]) p4))
  have h5p : q5 - 1 ≤ p5 ^ (2 * m.factorization p5) :=
    le_trans (Nat.sub_le q5 1) (le_trans hle5 (Nat.le_self_pow (by linarith only [he5]) p5))
  have h6p : q6 - 1 ≤ p6 ^ (2 * m.factorization p6) :=
    le_trans (Nat.sub_le q6 1) (le_trans hle6 (Nat.le_self_pow (by linarith only [he6]) p6))
  have hDm : (q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) * (q6 - 1) < m ^ 2 := by
    rw [hmsq]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le h1p h2p (pow_pos hp2.pos _))
        h3p (pow_pos hp3.pos _)) h4p (pow_pos hp4.pos _)) h5p (pow_pos hp5.pos _))
      h6p (pow_pos hp6.pos _)
  exact elim_upper27 heq hm0 hDm hU hrat


private lemma omega6_decompose {m : ℕ} (hm0 : m ≠ 0) (hcard : m.primeFactors.card = 6) :
    ∃ p1 p2 p3 p4 p5 p6 : ℕ,
      p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧ p5 < p6 ∧
      p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧ p5.Prime ∧ p6.Prime ∧
      p1 ∣ m ∧ p2 ∣ m ∧ p3 ∣ m ∧ p4 ∣ m ∧ p5 ∣ m ∧ p6 ∣ m ∧
      m.primeFactors = ({p1, p2, p3, p4, p5, p6} : Finset ℕ) := by
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 6 := by rw [Finset.length_sort, hcard]
  have hnd0 : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  rcases hL : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, t⟩⟩⟩⟩⟩⟩ <;>
    rw [hL] at hlen hnd0 hsorted <;> simp only [List.length_nil, List.length_cons] at hlen <;>
    try (exfalso; linarith only [hlen])
  have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
  subst ht
  have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p2 (by simp))
    (fun h => (List.nodup_cons.mp hnd0).1 (by simp [h]))
  have h23 : p2 < p3 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p3 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).1 (by simp [h]))
  have h34 : p3 < p4 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p4 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).1 (by simp [h]))
  have h45 : p4 < p5 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).1 p5 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).1 (by simp [h]))
  have h56 : p5 < p6 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).2).1 p6 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).2).1 (by simp [h]))
  have hmem : ∀ q, q ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ) ↔ q ∈ m.primeFactors := by
    intro q
    have hs : q ∈ m.primeFactors ↔ q ∈ [p1, p2, p3, p4, p5, p6] := by
      rw [← hL]; exact (Finset.mem_sort (r := (· ≤ ·))).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    exact hs.symm
  have hpf_eq : m.primeFactors = ({p1, p2, p3, p4, p5, p6} : Finset ℕ) :=
    Finset.ext fun q => (hmem q).symm
  have hpr : ∀ q ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ), q.Prime ∧ q ∣ m := fun q hq =>
    ⟨Nat.prime_of_mem_primeFactors ((hmem q).mp hq), Nat.dvd_of_mem_primeFactors ((hmem q).mp hq)⟩
  have h1 := hpr p1 (by simp); have h2 := hpr p2 (by simp); have h3 := hpr p3 (by simp)
  have h4 := hpr p4 (by simp); have h5 := hpr p5 (by simp); have h6 := hpr p6 (by simp)
  exact ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, hpf_eq⟩


private lemma g_137_139 {q : ℕ} (hq : q.Prime) : q ≤ 137 ∨ 139 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_167_173 {q : ℕ} (hq : q.Prime) : q ≤ 167 ∨ 173 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_241_251 {q : ℕ} (hq : q.Prime) : q ≤ 241 ∨ 251 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_251_257 {q : ℕ} (hq : q.Prime) : q ≤ 251 ∨ 257 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_257_263 {q : ℕ} (hq : q.Prime) : q ≤ 257 ∨ 263 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)


/-- Subcase `p1 = 107, p2 = 109, p3 = 137, 139 ≤ p4 ≤ 167` in `ω(m) = 6`. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 6 →
    (∀ p : ℕ, p.Prime → p ∣ m → 107 ≤ p) →
    107 ∣ m →
    109 ∣ m →
    (∀ p : ℕ, p.Prime → p ∣ m → 109 < p → 137 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ 109 < p ∧ p ≤ 137) →
    137 ∣ m →
    (∀ p : ℕ, p.Prime → p ∣ m → 137 < p → 139 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ 137 < p ∧ p ≤ 167) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (29 ∣ m → 841 ∣ m) → (83 ∣ m → 6889 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False
/-- Subcase `p1 = 107, p2 = 109, p3 = 137, 173 ≤ p4 ≤ 241` in `ω(m) = 6`. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 6 →
    (∀ p : ℕ, p.Prime → p ∣ m → 107 ≤ p) →
    107 ∣ m →
    109 ∣ m →
    (∀ p : ℕ, p.Prime → p ∣ m → 109 < p → 137 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ 109 < p ∧ p ≤ 137) →
    137 ∣ m →
    (∀ p : ℕ, p.Prime → p ∣ m → 137 < p → 173 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ 137 < p ∧ p ≤ 241) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (29 ∣ m → 841 ∣ m) → (83 ∣ m → 6889 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False


theorem main : H1 → H2 → OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro sub1 sub2 m hodd hc6 hge hp1d hp2d hgt2 hle_old hm3 hm7 h841 h6889 hs_e
    hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  obtain ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    hp1, hp2, hp3, hp4, hp5, hp6, h1d, h2d, h3d, h4d, h5d, h6d, hpf⟩ :=
    omega6_decompose hm0 hc6
  have hmem_p : ∀ {x : ℕ}, x.Prime → x ∣ m → x ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ) := by
    intro x hxp hxd; rw [← hpf]; exact Nat.mem_primeFactors.mpr ⟨hxp, hxd, hm0⟩
  have hp1_eq : p1 = 107 := by
    have hm1 := hmem_p (by norm_num) hp1d
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
    have hle : p1 ≤ 107 := by rcases hm1 with h | h | h | h | h | h <;> linarith only [h, h12, h23, h34, h45, h56]
    exact le_antisymm hle (hge p1 hp1 h1d)
  subst hp1_eq
  have hp2_eq : p2 = 109 := by
    have hm2 := hmem_p (by norm_num) hp2d
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm2
    have hle : p2 ≤ 109 := by
      rcases hm2 with h | h | h | h | h | h
      · exfalso; linarith only [h, h12]
      · exact le_of_eq h.symm
      · linarith only [h, h23]
      · linarith only [h, h23, h34]
      · linarith only [h, h23, h34, h45]
      · linarith only [h, h23, h34, h45, h56]
    exact le_antisymm hle (by
      by_contra hlt
      push Not at hlt
      have hlt2 : p2 < 109 := hlt
      interval_cases p2 <;> exact absurd hp2 (by norm_num))
  subst hp2_eq
  have hp3_lo : 137 ≤ p3 := hgt2 p3 hp3 h3d h23
  have hp3_hi : p3 ≤ 137 := by
    obtain ⟨q, hqp, hqd, hgtq, hqhi⟩ := hle_old
    have hqm := hmem_p hqp hqd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with h | h | h | h | h | h <;> linarith only [h, h12, hgtq, hqhi, h34, h45, h56]
  have hp3_eq : p3 = 137 := le_antisymm hp3_hi hp3_lo
  subst hp3_eq
  have hge_lift4 : ∀ lo : ℕ, lo ≤ p4 → ∀ q : ℕ, q.Prime → q ∣ m → 137 < q → lo ≤ q := by
    intro lo hlo q hqp hqd hgt
    have hqm := hmem_p hqp hqd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith only [h12, h23, hgt, hlo, h45, h56]
  by_cases hcut : 251 ≤ p4
  · have h5 : 257 ≤ p5 := (g_251_257 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt hcut h45))
    have h6 : 263 ≤ p6 := (g_257_263 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5 h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl hcut h5 h6 (by norm_num)
  · have hp4_hi_all : p4 ≤ 241 := (g_241_251 hp4).resolve_right hcut
    have hp4_1 : 139 ≤ p4 := (g_137_139 hp4).resolve_left (not_le_of_gt h34)
    by_cases hc1 : p4 ≤ 167
    · exact sub1 m hodd hc6 hge hp1d hp2d hgt2 ⟨137, hp3, h3d, h23, le_rfl⟩ h3d (hge_lift4 139 hp4_1) ⟨p4, hp4, h4d, h34, hc1⟩
        hm3 hm7 h841 h6889 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
    · have hp4_2 : 173 ≤ p4 := (g_167_173 hp4).resolve_left hc1
      exact sub2 m hodd hc6 hge hp1d hp2d hgt2 ⟨137, hp3, h3d, h23, le_rfl⟩ h3d (hge_lift4 173 hp4_2) ⟨p4, hp4, h4d, h34, hp4_hi_all⟩
        hm3 hm7 h841 h6889 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1

namespace Child0
open _root_.OMA

-- Source: reductions/mo-235576.R3.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H3.R1.lean

/-
# Elimination of `mo-235576` leaf `H2.R1.H1.R1.H1.R1.H3.R1.H1` via mod-12 quadratic reciprocity and O(1) `p6` window

Since `26 * sigma 1 (m ^ 2) + 1 = 27 * m ^ 2`, every prime factor `q ∣ sigma 1 (m ^ 2)` satisfies
`(9 * m) ^ 2 ≡ 3 (mod q)`, so `q % 12 = 1 ∨ q % 12 = 11` by quadratic reciprocity, hence every
divisor `sigma 1 (p ^ (2 * e))` satisfies `sigma 1 (p ^ (2 * e)) % 12 ∈ {1, 11}` and avoids
`{5, 7, 17, 19, 29, 31, 41, 43, 67}`. Together with `SCALE = 10 ^ 20` fixed-point bounds,
an O(1) `[p_lo, p_hi]` window for `p6`, and recursive exponent splitting `e = ec` vs `e > ec`,
all prime 6-tuples in this leaf are eliminated by `decide +kernel`.
-/

namespace MO235576Mod12_H2_R1_H1_R1_H1_R1_H3_R1_H1

open ArithmeticFunction Finset

private def SCALE : ℕ := 10 ^ 20

private lemma scale_pos : 0 < SCALE := by decide

private lemma le_sigma_self (n : ℕ) (hn : n ≠ 0) : n ≤ sigma 1 n := by
  simpa [sigma_one_apply] using
    Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self n hn)

private def ubStep (U num den : ℕ) : ℕ := (U * num + den - 1) / den
private def lbStep (L num den : ℕ) : ℕ := (L * num) / den

private lemma ubStep_spec {U SA A s a num den : ℕ}
    (hU : SA * SCALE ≤ U * A) (hs : s * den ≤ num * a) (hden : 0 < den) :
    (SA * s) * SCALE ≤ ubStep U num den * (A * a) := by
  have h1 : (SA * s) * SCALE * den ≤ (U * num) * (A * a) := by
    calc (SA * s) * SCALE * den
        = (SA * SCALE) * (s * den) := by ring
      _ ≤ (U * A) * (num * a) := Nat.mul_le_mul hU hs
      _ = (U * num) * (A * a) := by ring
  have h2 : U * num ≤ ubStep U num den * den := by
    unfold ubStep
    have hdiv := Nat.div_add_mod (U * num + den - 1) den
    have hmod := Nat.mod_lt (U * num + den - 1) hden
    have hmul : den * ((U * num + den - 1) / den) = ((U * num + den - 1) / den) * den := mul_comm _ _
    omega
  have h3 : (SA * s) * SCALE * den ≤ (ubStep U num den * (A * a)) * den := by
    calc (SA * s) * SCALE * den
        ≤ (U * num) * (A * a) := h1
      _ ≤ (ubStep U num den * den) * (A * a) := Nat.mul_le_mul_right _ h2
      _ = (ubStep U num den * (A * a)) * den := by ring
  exact Nat.le_of_mul_le_mul_right h3 hden

private lemma lbStep_spec {L SA A s a num den : ℕ}
    (hL : L * A ≤ SA * SCALE) (hs : num * a ≤ s * den) (hden : 0 < den) :
    lbStep L num den * (A * a) ≤ (SA * s) * SCALE := by
  have h1 : lbStep L num den * den ≤ L * num := by
    unfold lbStep; rw [mul_comm]; exact Nat.mul_div_le (L * num) den
  have h2 : lbStep L num den * (A * a) * den ≤ (SA * s) * SCALE * den := by
    calc lbStep L num den * (A * a) * den
        = (lbStep L num den * den) * (A * a) := by ring
      _ ≤ (L * num) * (A * a) := Nat.mul_le_mul_right _ h1
      _ = (L * A) * (num * a) := by ring
      _ ≤ (SA * SCALE) * (s * den) := Nat.mul_le_mul hL hs
      _ = (SA * s) * SCALE * den := by ring
  exact Nat.le_of_mul_le_mul_right h2 hden

private lemma sigma_prime_pow_mul_sub_le (p k : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ k) * (p - 1) ≤ p * p ^ k := by
  rw [sigma_one_apply_prime_pow hp]
  have hp1 : 1 ≤ p := hp.one_le
  have hgeom : (∑ i ∈ range (k + 1), p ^ i) * (p - 1) + 1 = p ^ (k + 1) := by
    induction k with
    | zero => simp; omega
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, add_right_comm, ih]
      zify [hp1]; ring
  rw [pow_succ'] at hgeom
  omega

private lemma sigma_prime_pow_mul_sub_le_of_ge {p q k : ℕ} (hp : p.Prime)
    (hq : 2 ≤ q) (hqp : q ≤ p) :
    sigma 1 (p ^ k) * (q - 1) ≤ q * p ^ k := by
  have h1 := sigma_prime_pow_mul_sub_le p k hp
  have hqp' : p * (q - 1) ≤ q * (p - 1) := by
    zify [hp.one_le, (show 1 ≤ q by omega)]; nlinarith
  have h4 : sigma 1 (p ^ k) * (q - 1) * p ≤ (q * p ^ k) * p := by
    calc sigma 1 (p ^ k) * (q - 1) * p
        = sigma 1 (p ^ k) * (p * (q - 1)) := by ring
      _ ≤ sigma 1 (p ^ k) * (q * (p - 1)) := Nat.mul_le_mul_left _ hqp'
      _ = (sigma 1 (p ^ k) * (p - 1)) * q := by ring
      _ ≤ (p * p ^ k) * q := Nat.mul_le_mul_right _ h1
      _ = (q * p ^ k) * p := by ring
  exact Nat.le_of_mul_le_mul_right h4 hp.pos

private def sigmaPow (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPow p e * p * p + p + 1

private lemma sigmaPow_eq (p e : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ (2 * e)) = sigmaPow p e := by
  rw [sigma_one_apply_prime_pow hp]
  have hshift : ∀ n : ℕ, (∑ i ∈ range (n + 1), p ^ i) * p * p + p + 1 =
      ∑ i ∈ range (n + 3), p ^ i := by
    intro n
    induction n with
    | zero => simp [Finset.sum_range_succ]; ring
    | succ k ih =>
      have hl : (∑ i ∈ range (k + 1 + 1), p ^ i) * p * p + p + 1 =
          ((∑ i ∈ range (k + 1), p ^ i) * p * p + p + 1) + p ^ (k + 1) * p * p := by
        rw [Finset.sum_range_succ]; ring
      have hr : ∑ i ∈ range (k + 1 + 3), p ^ i =
          (∑ i ∈ range (k + 3), p ^ i) + p ^ (k + 3) := Finset.sum_range_succ _ _
      have hp3 : p ^ (k + 1) * p * p = p ^ (k + 3) := by ring
      rw [hl, ih, hr, hp3]
  induction e with
  | zero => simp [sigmaPow]
  | succ k ih =>
    have hsplit : 2 * (k + 1) + 1 = (2 * k) + 3 := by omega
    rw [hsplit, ← hshift (2 * k), ih]
    rfl

private lemma sigmaPow_mono_le {p k e : ℕ} (hp : p.Prime) (hke : k ≤ e) :
    sigmaPow p k * p ^ (2 * e) ≤ sigma 1 (p ^ (2 * e)) * p ^ (2 * k) := by
  rw [sigmaPow_eq p e hp]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hke
  clear hke
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : sigmaPow p (k + d) * p * p ≤ sigmaPow p (k + d + 1) := by
      simp only [sigmaPow]; omega
    calc sigmaPow p k * p ^ (2 * (k + (d + 1)))
        = (sigmaPow p k * p ^ (2 * (k + d))) * p * p := by
          have : 2 * (k + (d + 1)) = 2 * (k + d) + 2 := by omega
          rw [this, pow_add]; ring
      _ ≤ (sigmaPow p (k + d) * p ^ (2 * k)) * p * p :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ih)
      _ = (sigmaPow p (k + d) * p * p) * p ^ (2 * k) := by ring
      _ ≤ sigmaPow p (k + d + 1) * p ^ (2 * k) := Nat.mul_le_mul_right _ hstep

private lemma sigma_prime_pow_lower_of_le {p q e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hpq : p ≤ q) :
    (q * q + q + 1) * p ^ (2 * e) ≤ sigma 1 (p ^ (2 * e)) * (q * q) := by
  have h1 : sigmaPow p 1 * p ^ (2 * e) ≤ sigma 1 (p ^ (2 * e)) * p ^ (2 * 1) :=
    sigmaPow_mono_le hp he
  have hsp1 : sigmaPow p 1 = p * p + p + 1 := by simp [sigmaPow]
  rw [hsp1] at h1
  have hcomp : (q * q + q + 1) * (p * p) ≤ (p * p + p + 1) * (q * q) := by
    have : (p * p + p + 1) * (q * q) = (q * q + q + 1) * (p * p) + (q - p) * (p * q + p + q) := by
      zify [hpq]; ring
    omega
  have hp2 : 0 < p ^ (2 * 1) := pow_pos hp.pos _
  have h3 : (q * q + q + 1) * p ^ (2 * e) * p ^ (2 * 1) ≤
      sigma 1 (p ^ (2 * e)) * (q * q) * p ^ (2 * 1) := by
    calc (q * q + q + 1) * p ^ (2 * e) * p ^ (2 * 1)
        = ((q * q + q + 1) * (p * p)) * p ^ (2 * e) := by ring
      _ ≤ ((p * p + p + 1) * (q * q)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hcomp
      _ = ((p * p + p + 1) * p ^ (2 * e)) * (q * q) := by ring
      _ ≤ (sigma 1 (p ^ (2 * e)) * p ^ (2 * 1)) * (q * q) := Nat.mul_le_mul_right _ h1
      _ = sigma 1 (p ^ (2 * e)) * (q * q) * p ^ (2 * 1) := by ring
  exact Nat.le_of_mul_le_mul_right h3 hp2

private lemma zmod3_two_not_sq : ∀ y : ZMod 3, (2 : ZMod 3) ≠ y * y := by decide

-- Mod-12 quadratic reciprocity lemma: every prime q | sigma 1 (m^2) has q % 12 = 1 or 11.
private lemma prime_mod12_of_isSquare_three {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hsq : IsSquare (3 : ZMod q)) : q % 12 = 1 ∨ q % 12 = 11 := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3ne : ((3 : ℤ) : ZMod q) ≠ 0 := by
    intro h0
    have hd : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using h0)
    have hle : q ≤ 3 := Nat.le_of_dvd (by decide) hd
    have := hq.two_le
    omega
  have hleg : legendreSym q 3 = 1 := by
    rw [legendreSym.eq_one_iff q h3ne]
    simpa using hsq
  have hq_odd : q % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
    · exfalso; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (Nat.dvd_of_mod_eq_zero h0)
      exact hq2 this.symm
    · exact h1
  have hq3_ne : q % 3 ≠ 0 := by
    intro h0
    have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp (Nat.dvd_of_mod_eq_zero h0)
    exact hq3 this.symm
  rcases (show q % 4 = 1 ∨ q % 4 = 3 by omega) with h4 | h4
  · have hqr := legendreSym.quadratic_reciprocity_one_mod_four h4 (show (3 : ℕ) ≠ 2 by decide)
    simp only [Nat.cast_ofNat] at hqr
    rw [hleg] at hqr
    have hmod3 : q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases hmod3 with hm3 | hm3
    · left; omega
    · exfalso
      have hl : legendreSym 3 (q : ℤ) = legendreSym 3 2 := by
        rw [legendreSym.mod 3 (q : ℤ)]
        simp only [Nat.cast_ofNat]
        have : (q : ℤ) % 3 = 2 := by omega
        rw [this]
      have hl2 : legendreSym 3 2 = -1 := by
        rw [legendreSym.eq_neg_one_iff]
        intro ⟨x, hx⟩
        exact zmod3_two_not_sq x (by simpa using hx)
      rw [hl, hl2] at hqr
      norm_num at hqr
  · have hqr := legendreSym.quadratic_reciprocity_three_mod_four h4 (show (3 : ℕ) % 4 = 3 by decide)
    simp only [Nat.cast_ofNat] at hqr
    rw [hleg] at hqr
    have hmod3 : q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases hmod3 with hm3 | hm3
    · exfalso
      have hl : legendreSym 3 (q : ℤ) = legendreSym 3 1 := by
        rw [legendreSym.mod 3 (q : ℤ)]
        simp only [Nat.cast_ofNat]
        have : (q : ℤ) % 3 = 1 := by omega
        rw [this]
      have hl1 : legendreSym 3 1 = 1 := legendreSym.at_one 3
      rw [hl, hl1] at hqr
      norm_num at hqr
    · right; omega

private lemma dvd_sigma_mod12 {m d : ℕ} (hm_odd : Odd m) (hm0 : m ≠ 0)
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) (h4 : 4 ∣ sigma 1 (m ^ 2) - m ^ 2)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hd : d ∣ sigma 1 (m ^ 2)) : d % 12 = 1 ∨ d % 12 = 11 := by
  have hm2_ge : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0)
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := le_sigma_self (m ^ 2) (by omega)
  have h26 : 26 * sigma 1 (m ^ 2) + 1 = 27 * m ^ 2 := by omega
  have hsig_odd : sigma 1 (m ^ 2) % 2 = 1 := by
    obtain ⟨k, hk⟩ := hm_odd
    have hm2_odd : m ^ 2 % 2 = 1 := by rw [hk]; ring_nf; omega
    obtain ⟨t, ht⟩ := h4
    omega
  have hsig_pos : 0 < sigma 1 (m ^ 2) := by omega
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hsig_pos
  have hprime_mod12 : ∀ q : ℕ, q.Prime → q ∣ sigma 1 (m ^ 2) → q % 12 = 1 ∨ q % 12 = 11 := by
    intro q hq hqd
    have hq2 : q ≠ 2 := by
      rintro rfl; obtain ⟨t, ht⟩ := hqd; omega
    have hq3 : q ≠ 3 := by
      rintro rfl; exact hs3 hqd
    have hsq : IsSquare (3 : ZMod q) := by
      refine ⟨(9 * m : ZMod q), ?_⟩
      have hnat : (9 * m) ^ 2 = 78 * sigma 1 (m ^ 2) + 3 := by
        calc (9 * m) ^ 2 = 3 * (27 * m ^ 2) := by ring
          _ = 3 * (26 * sigma 1 (m ^ 2) + 1) := by rw [← h26]
          _ = 78 * sigma 1 (m ^ 2) + 3 := by ring
      have hcast : ((9 * m : ℕ) : ZMod q) * ((9 * m : ℕ) : ZMod q) =
          ((78 * sigma 1 (m ^ 2) + 3 : ℕ) : ZMod q) := by
        rw [← sq, ← Nat.cast_pow, hnat]
      have h0 : (sigma 1 (m ^ 2) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqd
      push_cast [h0] at hcast
      simpa using hcast.symm
    exact prime_mod12_of_isSquare_three hq hq2 hq3 hsq
  -- Strong induction on d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd_pos) with rfl | hd1
    · left; decide
    · have hq : d.minFac.Prime := Nat.minFac_prime (by omega)
      have hqd : d.minFac ∣ d := Nat.minFac_dvd d
      have hq_sig : d.minFac ∣ sigma 1 (m ^ 2) := dvd_trans hqd hd
      have hqm := hprime_mod12 d.minFac hq hq_sig
      obtain ⟨k, hk⟩ := hqd
      have hk_pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · simp at hk; omega
        · exact hpos
      have hk_lt : k < d := by
        have h2 := hq.two_le
        nlinarith
      have hkd : k ∣ sigma 1 (m ^ 2) := dvd_trans ⟨d.minFac, by linarith [hk]⟩ hd
      have hkm := ih k hk_lt hkd hk_pos
      rw [hk, Nat.mul_mod]
      rcases hqm with h1 | h1 <;> rcases hkm with h2 | h2 <;> simp [h1, h2]

private def eAllowed (p e : ℕ) : Bool :=
  let s := sigmaPow p e
  (s % 12 == 1 || s % 12 == 11) &&
    s % 5 != 0 && s % 7 != 0 && s % 17 != 0 && s % 19 != 0 &&
    s % 29 != 0 && s % 31 != 0 && s % 41 != 0 && s % 43 != 0 && s % 67 != 0

private def nextAllowed (p e0 : ℕ) : ℕ :=
  if eAllowed p e0 then e0
  else if eAllowed p (e0 + 1) then e0 + 1
  else if eAllowed p (e0 + 2) then e0 + 2
  else if eAllowed p (e0 + 3) then e0 + 3
  else if eAllowed p (e0 + 4) then e0 + 4
  else if eAllowed p (e0 + 5) then e0 + 5
  else e0 + 6

private lemma nextAllowed_le {p e0 e : ℕ} (hle : e0 ≤ e) (hok : eAllowed p e = true) :
    nextAllowed p e0 ≤ e := by
  unfold nextAllowed
  split_ifs with h0 h1 h2 h3 h4 h5
  · exact hle
  · by_contra hlt; have : e = e0 := by omega
    subst this; exact h0 hok
  · by_contra hlt
    have : e = e0 ∨ e = e0 + 1 := by omega
    rcases this with rfl | rfl
    · exact h0 hok
    · exact h1 hok
  · by_contra hlt
    have : e = e0 ∨ e = e0 + 1 ∨ e = e0 + 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact h0 hok
    · exact h1 hok
    · exact h2 hok
  · by_contra hlt
    have : e = e0 ∨ e = e0 + 1 ∨ e = e0 + 2 ∨ e = e0 + 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact h0 hok
    · exact h1 hok
    · exact h2 hok
    · exact h3 hok
  · by_contra hlt
    have : e = e0 ∨ e = e0 + 1 ∨ e = e0 + 2 ∨ e = e0 + 3 ∨ e = e0 + 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact h0 hok
    · exact h1 hok
    · exact h2 hok
    · exact h3 hok
    · exact h4 hok
  · by_contra hlt
    have : e = e0 ∨ e = e0 + 1 ∨ e = e0 + 2 ∨ e = e0 + 3 ∨ e = e0 + 4 ∨ e = e0 + 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0 hok
    · exact h1 hok
    · exact h2 hok
    · exact h3 hok
    · exact h4 hok
    · exact h5 hok

private lemma eAllowed_of_dvd {m p : ℕ} (hm_odd : Odd m) (hm0 : m ≠ 0) (hp : p.Prime)
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) (hs5 : ¬ 5 ∣ sigma 1 (m ^ 2))
    (hs7 : ¬ 7 ∣ sigma 1 (m ^ 2)) (hs17 : ¬ 17 ∣ sigma 1 (m ^ 2))
    (hs19 : ¬ 19 ∣ sigma 1 (m ^ 2)) (hs29 : ¬ 29 ∣ sigma 1 (m ^ 2))
    (hs31 : ¬ 31 ∣ sigma 1 (m ^ 2)) (hs41 : ¬ 41 ∣ sigma 1 (m ^ 2))
    (hs43 : ¬ 43 ∣ sigma 1 (m ^ 2)) (hs67 : ¬ 67 ∣ sigma 1 (m ^ 2))
    (h4 : 4 ∣ sigma 1 (m ^ 2) - m ^ 2)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hdvd : sigma 1 (p ^ (2 * m.factorization p)) ∣ sigma 1 (m ^ 2)) :
    eAllowed p (m.factorization p) = true := by
  have hs_eq : sigmaPow p (m.factorization p) = sigma 1 (p ^ (2 * m.factorization p)) :=
    (sigmaPow_eq p _ hp).symm
  have h12 := dvd_sigma_mod12 hm_odd hm0 hs3 h4 heq hdvd
  have hnot : ∀ r : ℕ, ¬ r ∣ sigma 1 (m ^ 2) → sigmaPow p (m.factorization p) % r ≠ 0 := by
    intro r hnr h0
    exact hnr (dvd_trans (by rw [← hs_eq]; exact Nat.dvd_of_mod_eq_zero h0) hdvd)
  have h5 := hnot 5 hs5
  have h7 := hnot 7 hs7
  have h17 := hnot 17 hs17
  have h19 := hnot 19 hs19
  have h29 := hnot 29 hs29
  have h31 := hnot 31 hs31
  have h41 := hnot 41 hs41
  have h43 := hnot 43 hs43
  have h67 := hnot 67 hs67
  rw [← hs_eq] at h12
  unfold eAllowed
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h12, h5⟩, h7⟩, h17⟩, h19⟩, h29⟩, h31⟩, h41⟩, h43⟩, h67⟩

private def hasDivOdd (n d : ℕ) : ℕ → Bool
  | 0 => false
  | f + 1 =>
    if d * d > n then false
    else if n % d == 0 then true
    else hasDivOdd n (d + 2) f

private lemma hasDivOdd_false_of_prime {n d fuel : ℕ} (hn : n.Prime) (hd : 2 ≤ d) :
    hasDivOdd n d fuel = false := by
  induction fuel generalizing d with
  | zero => rfl
  | succ f ih =>
    unfold hasDivOdd
    split_ifs with h1 h2
    · rfl
    · exfalso
      have hdiv : d ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using h2)
      rcases hn.eq_one_or_self_of_dvd d hdiv with h | h
      · omega
      · subst h; nlinarith
    · exact ih (by omega)

private def isPrimeOdd (n : ℕ) : Bool :=
  if n < 3 then false
  else if n % 2 == 0 then false
  else !hasDivOdd n 3 (n / 2 + 1)

private lemma isPrimeOdd_of_prime {n : ℕ} (hn : n.Prime) (h3 : 3 ≤ n) (hodd : n % 2 = 1) :
    isPrimeOdd n = true := by
  unfold isPrimeOdd
  have h1 : ¬ n < 3 := by omega
  have h2 : ¬ (n % 2 == 0) := by simp [hodd]
  rw [if_neg h1, if_neg h2, hasDivOdd_false_of_prime hn (by decide)]
  rfl

private lemma false_of_bounds {m U L : ℕ} (hm_gt : SCALE < m ^ 2)
    (hU : sigma 1 (m ^ 2) * SCALE ≤ U * m ^ 2)
    (hL : L * m ^ 2 ≤ sigma 1 (m ^ 2) * SCALE)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hbad : 27 * SCALE ≤ 26 * L ∨ 26 * U < 27 * SCALE) : False := by
  have hm2_ge : 1 ≤ m ^ 2 := by have := scale_pos; omega
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := le_sigma_self (m ^ 2) (by omega)
  have h26 : 26 * sigma 1 (m ^ 2) + 1 = 27 * m ^ 2 := by omega
  rcases hbad with hLbad | hUbad
  · have h1 : 27 * SCALE * m ^ 2 ≤ 26 * sigma 1 (m ^ 2) * SCALE := by
      calc 27 * SCALE * m ^ 2
          ≤ (26 * L) * m ^ 2 := Nat.mul_le_mul_right _ hLbad
        _ = 26 * (L * m ^ 2) := by ring
        _ ≤ 26 * (sigma 1 (m ^ 2) * SCALE) := Nat.mul_le_mul_left _ hL
        _ = 26 * sigma 1 (m ^ 2) * SCALE := by ring
    have h2 : 26 * sigma 1 (m ^ 2) * SCALE + SCALE = 27 * SCALE * m ^ 2 := by
      calc 26 * sigma 1 (m ^ 2) * SCALE + SCALE
          = (26 * sigma 1 (m ^ 2) + 1) * SCALE := by ring
        _ = (27 * m ^ 2) * SCALE := by rw [h26]
        _ = 27 * SCALE * m ^ 2 := by ring
    have := scale_pos
    omega
  · have hUle : 26 * U + 1 ≤ 27 * SCALE := hUbad
    have h1 : 26 * sigma 1 (m ^ 2) * SCALE + m ^ 2 ≤ 27 * SCALE * m ^ 2 := by
      calc 26 * sigma 1 (m ^ 2) * SCALE + m ^ 2
          = 26 * (sigma 1 (m ^ 2) * SCALE) + m ^ 2 := by ring
        _ ≤ 26 * (U * m ^ 2) + m ^ 2 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hU) _
        _ = (26 * U + 1) * m ^ 2 := by ring
        _ ≤ (27 * SCALE) * m ^ 2 := Nat.mul_le_mul_right _ hUle
    have h2 : 26 * sigma 1 (m ^ 2) * SCALE + SCALE = 27 * SCALE * m ^ 2 := by
      calc 26 * sigma 1 (m ^ 2) * SCALE + SCALE
          = (26 * sigma 1 (m ^ 2) + 1) * SCALE := by ring
        _ = (27 * m ^ 2) * SCALE := by rw [h26]
        _ = 27 * SCALE * m ^ 2 := by ring
    omega

-- O(1) p6 window checker!
private def findHi (U q : ℕ) : ℕ → ℕ
  | 0 => q
  | f + 1 => if 26 * ubStep U q (q - 1) < 27 * SCALE then q else findHi U (q + 1) f

private def findLo (L prev q : ℕ) : ℕ → ℕ
  | 0 => q
  | f + 1 =>
    if q ≤ prev then prev
    else if 27 * SCALE ≤ 26 * lbStep L (q * q + q + 1) (q * q) then q
    else findLo L prev (q - 1) f

private def checkP6At (q : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, ec, U, L =>
    let sp := sigmaPow q ec
    let den := q ^ (2 * ec)
    if 27 * SCALE ≤ 26 * lbStep L sp den then true
    else if 26 * ubStep U sp den < 27 * SCALE then
      checkP6At q f (nextAllowed q (ec + 1)) U L
    else false

private lemma false_of_checkP6At {m A5 SA5 p6 fuel ec U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hp6 : p6.Prime)
    (he6_ge : ec ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU5 : SA5 * SCALE ≤ U * A5) (hL5 : L * A5 ≤ SA5 * SCALE)
    (hm2 : m ^ 2 = A5 * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA5 * sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP6At p6 fuel ec U L = true) : False := by
  induction fuel generalizing ec with
  | zero => simp [checkP6At] at hchk
  | succ f ih =>
    simp only [checkP6At] at hchk
    have hden_pos : 0 < p6 ^ (2 * ec) := pow_pos hp6.pos _
    split_ifs at hchk with hLbad hUbad
    · have hL6 := lbStep_spec hL5 (sigmaPow_mono_le hp6 he6_ge) hden_pos
      rw [← hm2, ← hsig] at hL6
      have hU6 := ubStep_spec hU5 (sigma_prime_pow_mul_sub_le p6 (2 * m.factorization p6) hp6)
        (by have := hp6.two_le; omega)
      rw [← hm2, ← hsig] at hU6
      exact false_of_bounds hm_gt hU6 hL6 heq (Or.inl hLbad)
    · rcases eq_or_lt_of_le he6_ge with he_eq | hgt
      · have hL6 := lbStep_spec hL5 (sigmaPow_mono_le hp6 he6_ge) hden_pos
        have hsp : sigma 1 (p6 ^ (2 * m.factorization p6)) * p6 ^ (2 * ec) ≤ sigmaPow p6 ec * p6 ^ (2 * m.factorization p6) := by
          rw [← he_eq, sigmaPow_eq p6 ec hp6]
        have hU6 := ubStep_spec hU5 hsp hden_pos
        rw [← hm2, ← hsig] at hL6 hU6
        exact false_of_bounds hm_gt hU6 hL6 heq (Or.inr hUbad)
      · exact ih (nextAllowed_le hgt he6_ok) hchk

private def checkP6Loop : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, q, p_hi, U, L =>
    if q ≥ p_hi then true
    else if !isPrimeOdd q then checkP6Loop f (q + 2) p_hi U L
    else checkP6At q 3 (nextAllowed q 1) U L && checkP6Loop f (q + 2) p_hi U L

private lemma checkP6Loop_sound {fuel q p_hi U L p6 : ℕ}
    (hchk : checkP6Loop fuel q p_hi U L = true) (hq_odd : q % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (hqp : q ≤ p6) (hp6_lt : p6 < p_hi) (hp6_pr : isPrimeOdd p6 = true) :
    checkP6At p6 3 (nextAllowed p6 1) U L = true := by
  induction fuel generalizing q with
  | zero => simp [checkP6Loop] at hchk
  | succ f ih =>
    unfold checkP6Loop at hchk
    split_ifs at hchk with hge hnp
    · omega
    · rcases eq_or_lt_of_le hqp with rfl | hlt
      · simp [hp6_pr] at hnp
      · exact ih hchk (by omega) (by omega)
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le hqp with rfl | hlt
      · exact hchk.1
      · exact ih hchk.2 (by omega) (by omega)

private def checkP6 (prev_p U L : ℕ) : Bool :=
  if 27 * SCALE ≤ 26 * L then true
  else if 27 * SCALE ≤ 26 * U then false
  else
    let D_u := 27 * SCALE - 26 * U
    let p_hi0 := max (prev_p + 1) ((27 * SCALE) / D_u)
    let p_hi := findHi U p_hi0 8
    let D_l := 27 * SCALE - 26 * L
    let p_lo0 := max prev_p ((26 * L) / D_l)
    let p_lo := findLo L prev_p p_lo0 8
    if !(26 * ubStep U p_hi (p_hi - 1) < 27 * SCALE) then false
    else if p_lo > prev_p && !(27 * SCALE ≤ 26 * lbStep L (p_lo * p_lo + p_lo + 1) (p_lo * p_lo)) then false
    else if p_lo + 1 ≥ p_hi then true
    else
      let q0 := if (p_lo + 1) % 2 == 1 then p_lo + 1 else p_lo + 2
      checkP6Loop (p_hi - q0 + 1) q0 p_hi U L

private lemma false_of_checkP6 {m A5 SA5 prev_p p6 U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hprev : 2 ≤ prev_p)
    (hp6 : p6.Prime) (hp6_odd : p6 % 2 = 1) (h56 : prev_p < p6)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU5 : SA5 * SCALE ≤ U * A5) (hL5 : L * A5 ≤ SA5 * SCALE)
    (hm2 : m ^ 2 = A5 * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA5 * sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP6 prev_p U L = true) : False := by
  unfold checkP6 at hchk
  have hp6_ge3 : 3 ≤ p6 := by omega
  have hsig_p6_ge : p6 ^ (2 * m.factorization p6) ≤ sigma 1 (p6 ^ (2 * m.factorization p6)) :=
    le_sigma_self _ (pow_ne_zero _ hp6.ne_zero)
  have hU6_gen := ubStep_spec hU5 (sigma_prime_pow_mul_sub_le p6 (2 * m.factorization p6) hp6)
    (by omega)
  rw [← hm2, ← hsig] at hU6_gen
  by_cases hL5bad : 27 * SCALE ≤ 26 * L
  · have hL6_triv : L * m ^ 2 ≤ sigma 1 (m ^ 2) * SCALE := by
      rw [hsig, hm2]
      calc L * (A5 * p6 ^ (2 * m.factorization p6))
          = (L * A5) * p6 ^ (2 * m.factorization p6) := by ring
        _ ≤ (SA5 * SCALE) * sigma 1 (p6 ^ (2 * m.factorization p6)) :=
            Nat.mul_le_mul hL5 hsig_p6_ge
        _ = (SA5 * sigma 1 (p6 ^ (2 * m.factorization p6))) * SCALE := by ring
    exact false_of_bounds hm_gt hU6_gen hL6_triv heq (Or.inl hL5bad)
  rw [if_neg hL5bad] at hchk
  by_cases hU5bad : 27 * SCALE ≤ 26 * U
  · rw [if_pos hU5bad] at hchk; simp at hchk
  rw [if_neg hU5bad] at hchk
  dsimp only at hchk
  set p_hi := findHi U (max (prev_p + 1) (27 * SCALE / (27 * SCALE - 26 * U))) 8
  set p_lo := findLo L prev_p (max prev_p (26 * L / (27 * SCALE - 26 * L))) 8
  have hphi_ge : prev_p + 1 ≤ p_hi := by
    have haux : ∀ (U q f : ℕ), q ≤ findHi U q f := by
      intro U q f
      induction f generalizing q with
      | zero => exact le_rfl
      | succ f ih =>
        unfold findHi; split_ifs
        · exact le_rfl
        · exact le_trans (Nat.le_succ q) (ih (q + 1))
    exact le_trans (le_max_left _ _) (haux _ _ _)
  have hplo_ge : prev_p ≤ p_lo := by
    have haux : ∀ (L prev q f : ℕ), prev ≤ q → prev ≤ findLo L prev q f := by
      intro L prev q f hle
      induction f generalizing q with
      | zero => exact hle
      | succ f ih =>
        unfold findLo; split_ifs with h1 h2
        · exact le_rfl
        · exact hle
        · exact ih (q - 1) (by omega)
    exact haux _ _ _ _ (le_max_left _ _)
  by_cases hphi_ok : 26 * ubStep U p_hi (p_hi - 1) < 27 * SCALE
  · have h1 : (!decide (26 * ubStep U p_hi (p_hi - 1) < 27 * SCALE)) = false := by simp [hphi_ok]
    rw [h1] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases hplo_bad : (decide (p_lo > prev_p) && !decide (27 * SCALE ≤ 26 * lbStep L (p_lo * p_lo + p_lo + 1) (p_lo * p_lo))) = true
    · rw [if_pos hplo_bad] at hchk; simp at hchk
    rw [if_neg hplo_bad] at hchk
    have hplo_impl : prev_p < p_lo → 27 * SCALE ≤ 26 * lbStep L (p_lo * p_lo + p_lo + 1) (p_lo * p_lo) := by
      intro hgt
      by_contra hnot
      apply hplo_bad
      simp [hgt, hnot]
    rcases le_or_gt p_hi p6 with hge_hi | hlt_hi
    · have hU6 := ubStep_spec hU5
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p6) hp6 (by omega) hge_hi) (by omega)
      have hL6 := lbStep_spec hL5 (sigmaPow_mono_le hp6 he6_1) (pow_pos hp6.pos _)
      rw [← hm2, ← hsig] at hU6 hL6
      exact false_of_bounds hm_gt hU6 hL6 heq (Or.inr hphi_ok)
    · rcases le_or_gt p6 p_lo with hle_lo | hgt_lo
      · have hplo_ok := hplo_impl (by omega)
        have hL6 := lbStep_spec hL5 (sigma_prime_pow_lower_of_le hp6 he6_1 hle_lo)
          (Nat.mul_pos (by omega) (by omega))
        rw [← hm2, ← hsig] at hL6
        exact false_of_bounds hm_gt hU6_gen hL6 heq (Or.inl hplo_ok)
      · have hngap : ¬ (p_lo + 1 ≥ p_hi) := by omega
        rw [if_neg hngap] at hchk
        set q0 := if (p_lo + 1) % 2 == 1 then p_lo + 1 else p_lo + 2
        have hq0_odd : q0 % 2 = 1 := by
          simp only [q0]; split_ifs with h
          · simpa using h
          · simp at h; omega
        have hq0_le : q0 ≤ p6 := by
          simp only [q0]; split_ifs with h
          · omega
          · simp at h; omega
        have hAt := checkP6Loop_sound hchk hq0_odd hp6_odd hq0_le hlt_hi
          (isPrimeOdd_of_prime hp6 hp6_ge3 hp6_odd)
        exact false_of_checkP6At hm_gt hp6 (nextAllowed_le he6_1 he6_ok) he6_ok
          hU5 hL5 hm2 hsig heq hAt
  · have h1 : (!decide (26 * ubStep U p_hi (p_hi - 1) < 27 * SCALE)) = true := by simp [hphi_ok]
    rw [h1] at hchk; simp at hchk

-- p5 loop with recursive exponent splitting!
private def ubPow (U p : ℕ) : ℕ → ℕ
  | 0 => U
  | k + 1 => ubPow (ubStep U p (p - 1)) p k

private def checkP5At (p : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, ec, U, L =>
    let sp := sigmaPow p ec
    let den := p ^ (2 * ec)
    let U_gen := ubStep U p (p - 1)
    let L_ge := lbStep L sp den
    if checkP6 p U_gen L_ge then true
    else
      checkP6 p (ubStep U sp den) L_ge &&
      checkP5At p f (nextAllowed p (ec + 1)) U L

private lemma false_of_checkP5At {m A4 SA4 p5 p6 fuel ec U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp6_odd : p6 % 2 = 1) (h56 : p5 < p6)
    (he5_ge : ec ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU4 : SA4 * SCALE ≤ U * A4) (hL4 : L * A4 ≤ SA4 * SCALE)
    (hm2 : m ^ 2 = A4 * p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA4 * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP5At p5 fuel ec U L = true) : False := by
  induction fuel generalizing ec with
  | zero => simp [checkP5At] at hchk
  | succ f ih =>
    simp only [checkP5At] at hchk
    have hden_pos : 0 < p5 ^ (2 * ec) := pow_pos hp5.pos _
    have hL5 := lbStep_spec hL4 (sigmaPow_mono_le hp5 he5_ge) hden_pos
    split_ifs at hchk with hgen
    · have hU5 := ubStep_spec hU4 (sigma_prime_pow_mul_sub_le p5 (2 * m.factorization p5) hp5)
        (by have := hp5.two_le; omega)
      exact false_of_checkP6 hm_gt hp5.two_le hp6 hp6_odd h56 he6_1 he6_ok hU5 hL5 hm2 hsig heq hgen
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le he5_ge with he_eq | hgt
      · have hsp : sigma 1 (p5 ^ (2 * m.factorization p5)) * p5 ^ (2 * ec) ≤ sigmaPow p5 ec * p5 ^ (2 * m.factorization p5) := by
          rw [← he_eq, sigmaPow_eq p5 ec hp5]
        have hU5 := ubStep_spec hU4 hsp hden_pos
        exact false_of_checkP6 hm_gt hp5.two_le hp6 hp6_odd h56 he6_1 he6_ok
          hU5 hL5 hm2 hsig heq hchk.1
      · exact ih (nextAllowed_le hgt he5_ok) hchk.2

private def checkP5Loop : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, p, p_hi, U, L =>
    if p ≥ p_hi then true
    else if !isPrimeOdd p then checkP5Loop f (p + 2) p_hi U L
    else checkP5At p 3 (nextAllowed p 1) U L && checkP5Loop f (p + 2) p_hi U L

private lemma checkP5Loop_sound {fuel p p_hi U L p5 : ℕ}
    (hchk : checkP5Loop fuel p p_hi U L = true) (hp_odd : p % 2 = 1) (hp5_odd : p5 % 2 = 1)
    (hpp : p ≤ p5) (hp5_lt : p5 < p_hi) (hp5_pr : isPrimeOdd p5 = true) :
    checkP5At p5 3 (nextAllowed p5 1) U L = true := by
  induction fuel generalizing p with
  | zero => simp [checkP5Loop] at hchk
  | succ f ih =>
    unfold checkP5Loop at hchk
    split_ifs at hchk with hge hnp
    · omega
    · rcases eq_or_lt_of_le hpp with rfl | hlt
      · simp [hp5_pr] at hnp
      · exact ih hchk (by omega) (by omega)
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le hpp with rfl | hlt
      · exact hchk.1
      · exact ih hchk.2 (by omega) (by omega)

private def findHiK (k U q : ℕ) : ℕ → ℕ
  | 0 => q
  | f + 1 => if 26 * ubPow U q k < 27 * SCALE then q else findHiK k U (q + 2) f

private def checkP5 (prev_p U L : ℕ) : Bool :=
  if 27 * SCALE ≤ 26 * L then true
  else if 27 * SCALE ≤ 26 * U then false
  else
    let D_u := 27 * SCALE - 26 * U
    let p_hi0 := max (prev_p + 2) ((54 * SCALE) / D_u + 2)
    let p_hi := findHiK 2 U (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) 20
    if !(26 * ubPow U p_hi 2 < 27 * SCALE) then false
    else
      let p0 := if (prev_p + 1) % 2 == 1 then prev_p + 1 else prev_p + 2
      checkP5Loop (p_hi - p0 + 1) p0 p_hi U L

private lemma false_of_checkP5 {m A4 SA4 prev_p p5 p6 U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hprev : 2 ≤ prev_p)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (h45 : prev_p < p5) (h56 : p5 < p6)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU4 : SA4 * SCALE ≤ U * A4) (hL4 : L * A4 ≤ SA4 * SCALE)
    (hm2 : m ^ 2 = A4 * p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA4 * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP5 prev_p U L = true) : False := by
  unfold checkP5 at hchk
  have hsig5 := le_sigma_self (p5 ^ (2 * m.factorization p5)) (pow_ne_zero _ hp5.ne_zero)
  have hsig6 := le_sigma_self (p6 ^ (2 * m.factorization p6)) (pow_ne_zero _ hp6.ne_zero)
  have hU5_gen := ubStep_spec hU4 (sigma_prime_pow_mul_sub_le p5 (2 * m.factorization p5) hp5)
    (by have := hp5.two_le; omega)
  have hU6_gen := ubStep_spec hU5_gen (sigma_prime_pow_mul_sub_le p6 (2 * m.factorization p6) hp6)
    (by have := hp6.two_le; omega)
  rw [← hm2, ← hsig] at hU6_gen
  by_cases hL4bad : 27 * SCALE ≤ 26 * L
  · have hL6_triv : L * m ^ 2 ≤ sigma 1 (m ^ 2) * SCALE := by
      rw [hsig, hm2]
      calc L * (A4 * p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
          = (L * A4) * (p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) := by ring
        _ ≤ (SA4 * SCALE) * (sigma 1 (p5 ^ (2 * m.factorization p5)) *
              sigma 1 (p6 ^ (2 * m.factorization p6))) :=
            Nat.mul_le_mul hL4 (Nat.mul_le_mul hsig5 hsig6)
        _ = (SA4 * sigma 1 (p5 ^ (2 * m.factorization p5)) *
              sigma 1 (p6 ^ (2 * m.factorization p6))) * SCALE := by ring
    exact false_of_bounds hm_gt hU6_gen hL6_triv heq (Or.inl hL4bad)
  rw [if_neg hL4bad] at hchk
  by_cases hU4bad : 27 * SCALE ≤ 26 * U
  · rw [if_pos hU4bad] at hchk; simp at hchk
  rw [if_neg hU4bad] at hchk
  dsimp only at hchk
  set p_hi0 := max (prev_p + 2) (54 * SCALE / (27 * SCALE - 26 * U) + 2)
  set p_hi := findHiK 2 U (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) 20
  have hphi_ge : 2 ≤ p_hi := by
    have haux : ∀ (k U q f : ℕ), q ≤ findHiK k U q f := by
      intro k U q f
      induction f generalizing q with
      | zero => exact le_rfl
      | succ f ih =>
        unfold findHiK; split_ifs
        · exact le_rfl
        · exact le_trans (by omega) (ih (q + 2))
    have h1 : prev_p + 2 ≤ p_hi0 := le_max_left _ _
    have h2 : p_hi0 ≤ (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) := by split_ifs <;> omega
    exact le_trans (by omega) (le_trans h2 (haux _ _ _ _))
  by_cases hphi_ok : 26 * ubPow U p_hi 2 < 27 * SCALE
  · have h1 : (!decide (26 * ubPow U p_hi 2 < 27 * SCALE)) = false := by simp [hphi_ok]
    rw [h1] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    rcases le_or_gt p_hi p5 with hge_hi | hlt_hi
    · have hU5 := ubStep_spec hU4
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p5) hp5 hphi_ge hge_hi) (by omega)
      have hU6 := ubStep_spec hU5
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p6) hp6 hphi_ge (le_trans hge_hi (le_of_lt h56))) (by omega)
      have hL5 := lbStep_spec hL4 (sigmaPow_mono_le hp5 he5_1) (pow_pos hp5.pos _)
      have hL6 := lbStep_spec hL5 (sigmaPow_mono_le hp6 he6_1) (pow_pos hp6.pos _)
      rw [← hm2, ← hsig] at hU6 hL6
      exact false_of_bounds hm_gt hU6 hL6 heq (Or.inr hphi_ok)
    · set p0 := if (prev_p + 1) % 2 == 1 then prev_p + 1 else prev_p + 2
      have hp0_odd : p0 % 2 = 1 := by
        simp only [p0]; split_ifs with h
        · simpa using h
        · simp at h; omega
      have hp0_le : p0 ≤ p5 := by
        simp only [p0]; split_ifs with h
        · omega
        · simp at h; omega
      have hp5_ge3 : 3 ≤ p5 := by omega
      have hAt := checkP5Loop_sound hchk hp0_odd hp5_odd hp0_le hlt_hi
        (isPrimeOdd_of_prime hp5 hp5_ge3 hp5_odd)
      exact false_of_checkP5At hm_gt hp5 hp6 hp6_odd h56
        (nextAllowed_le he5_1 he5_ok) he5_ok he6_1 he6_ok hU4 hL4 hm2 hsig heq hAt
  · have h1 : (!decide (26 * ubPow U p_hi 2 < 27 * SCALE)) = true := by simp [hphi_ok]
    rw [h1] at hchk; simp at hchk

-- p4 loop with recursive exponent splitting!
private def checkP4At (p : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, ec, U, L =>
    let sp := sigmaPow p ec
    let den := p ^ (2 * ec)
    let U_gen := ubStep U p (p - 1)
    let L_ge := lbStep L sp den
    if checkP5 p U_gen L_ge then true
    else
      checkP5 p (ubStep U sp den) L_ge &&
      checkP4At p f (nextAllowed p (ec + 1)) U L

private lemma false_of_checkP4At {m A3 SA3 p4 p5 p6 fuel ec U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1) (h45 : p4 < p5) (h56 : p5 < p6)
    (he4_ge : ec ≤ m.factorization p4) (he4_ok : eAllowed p4 (m.factorization p4) = true)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU3 : SA3 * SCALE ≤ U * A3) (hL3 : L * A3 ≤ SA3 * SCALE)
    (hm2 : m ^ 2 = A3 * p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) *
      p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA3 * sigma 1 (p4 ^ (2 * m.factorization p4)) *
      sigma 1 (p5 ^ (2 * m.factorization p5)) * sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP4At p4 fuel ec U L = true) : False := by
  induction fuel generalizing ec with
  | zero => simp [checkP4At] at hchk
  | succ f ih =>
    simp only [checkP4At] at hchk
    have hden_pos : 0 < p4 ^ (2 * ec) := pow_pos hp4.pos _
    have hL4 := lbStep_spec hL3 (sigmaPow_mono_le hp4 he4_ge) hden_pos
    split_ifs at hchk with hgen
    · have hU4 := ubStep_spec hU3 (sigma_prime_pow_mul_sub_le p4 (2 * m.factorization p4) hp4)
        (by have := hp4.two_le; omega)
      exact false_of_checkP5 hm_gt hp4.two_le hp5 hp6 hp5_odd hp6_odd h45 h56
        he5_1 he5_ok he6_1 he6_ok hU4 hL4 hm2 hsig heq hgen
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le he4_ge with he_eq | hgt
      · have hsp : sigma 1 (p4 ^ (2 * m.factorization p4)) * p4 ^ (2 * ec) ≤ sigmaPow p4 ec * p4 ^ (2 * m.factorization p4) := by
          rw [← he_eq, sigmaPow_eq p4 ec hp4]
        have hU4 := ubStep_spec hU3 hsp hden_pos
        exact false_of_checkP5 hm_gt hp4.two_le hp5 hp6 hp5_odd hp6_odd h45 h56
          he5_1 he5_ok he6_1 he6_ok hU4 hL4 hm2 hsig heq hchk.1
      · exact ih (nextAllowed_le hgt he4_ok) hchk.2

private def checkP4Loop : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, p, p_hi, U, L =>
    if p ≥ p_hi then true
    else if !isPrimeOdd p then checkP4Loop f (p + 2) p_hi U L
    else checkP4At p 3 (nextAllowed p 1) U L && checkP4Loop f (p + 2) p_hi U L

private lemma checkP4Loop_sound {fuel p p_hi U L p4 : ℕ}
    (hchk : checkP4Loop fuel p p_hi U L = true) (hp_odd : p % 2 = 1) (hp4_odd : p4 % 2 = 1)
    (hpp : p ≤ p4) (hp4_lt : p4 < p_hi) (hp4_pr : isPrimeOdd p4 = true) :
    checkP4At p4 3 (nextAllowed p4 1) U L = true := by
  induction fuel generalizing p with
  | zero => simp [checkP4Loop] at hchk
  | succ f ih =>
    unfold checkP4Loop at hchk
    split_ifs at hchk with hge hnp
    · omega
    · rcases eq_or_lt_of_le hpp with rfl | hlt
      · simp [hp4_pr] at hnp
      · exact ih hchk (by omega) (by omega)
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le hpp with rfl | hlt
      · exact hchk.1
      · exact ih hchk.2 (by omega) (by omega)

private def checkP4 (prev_p U L : ℕ) : Bool :=
  if 27 * SCALE ≤ 26 * L then true
  else if 27 * SCALE ≤ 26 * U then false
  else
    let D_u := 27 * SCALE - 26 * U
    let p_hi0 := max (prev_p + 2) ((81 * SCALE) / D_u + 2)
    let p_hi := findHiK 3 U (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) 20
    if !(26 * ubPow U p_hi 3 < 27 * SCALE) then false
    else
      let p0 := if (prev_p + 1) % 2 == 1 then prev_p + 1 else prev_p + 2
      checkP4Loop (p_hi - p0 + 1) p0 p_hi U L

private lemma false_of_checkP4 {m A3 SA3 prev_p p4 p5 p6 U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hprev : 2 ≤ prev_p)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4_odd : p4 % 2 = 1) (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (h34 : prev_p < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he4_1 : 1 ≤ m.factorization p4) (he4_ok : eAllowed p4 (m.factorization p4) = true)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU3 : SA3 * SCALE ≤ U * A3) (hL3 : L * A3 ≤ SA3 * SCALE)
    (hm2 : m ^ 2 = A3 * p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) *
      p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA3 * sigma 1 (p4 ^ (2 * m.factorization p4)) *
      sigma 1 (p5 ^ (2 * m.factorization p5)) * sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP4 prev_p U L = true) : False := by
  unfold checkP4 at hchk
  have hsig4 := le_sigma_self (p4 ^ (2 * m.factorization p4)) (pow_ne_zero _ hp4.ne_zero)
  have hsig5 := le_sigma_self (p5 ^ (2 * m.factorization p5)) (pow_ne_zero _ hp5.ne_zero)
  have hsig6 := le_sigma_self (p6 ^ (2 * m.factorization p6)) (pow_ne_zero _ hp6.ne_zero)
  have hU4_gen := ubStep_spec hU3 (sigma_prime_pow_mul_sub_le p4 (2 * m.factorization p4) hp4)
    (by have := hp4.two_le; omega)
  have hU5_gen := ubStep_spec hU4_gen (sigma_prime_pow_mul_sub_le p5 (2 * m.factorization p5) hp5)
    (by have := hp5.two_le; omega)
  have hU6_gen := ubStep_spec hU5_gen (sigma_prime_pow_mul_sub_le p6 (2 * m.factorization p6) hp6)
    (by have := hp6.two_le; omega)
  rw [← hm2, ← hsig] at hU6_gen
  by_cases hL3bad : 27 * SCALE ≤ 26 * L
  · have hL6_triv : L * m ^ 2 ≤ sigma 1 (m ^ 2) * SCALE := by
      rw [hsig, hm2]
      calc L * (A3 * p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) *
              p6 ^ (2 * m.factorization p6))
          = (L * A3) * (p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) *
              p6 ^ (2 * m.factorization p6)) := by ring
        _ ≤ (SA3 * SCALE) * (sigma 1 (p4 ^ (2 * m.factorization p4)) *
              sigma 1 (p5 ^ (2 * m.factorization p5)) *
              sigma 1 (p6 ^ (2 * m.factorization p6))) :=
            Nat.mul_le_mul hL3 (Nat.mul_le_mul (Nat.mul_le_mul hsig4 hsig5) hsig6)
        _ = (SA3 * sigma 1 (p4 ^ (2 * m.factorization p4)) *
              sigma 1 (p5 ^ (2 * m.factorization p5)) *
              sigma 1 (p6 ^ (2 * m.factorization p6))) * SCALE := by ring
    exact false_of_bounds hm_gt hU6_gen hL6_triv heq (Or.inl hL3bad)
  rw [if_neg hL3bad] at hchk
  by_cases hU3bad : 27 * SCALE ≤ 26 * U
  · rw [if_pos hU3bad] at hchk; simp at hchk
  rw [if_neg hU3bad] at hchk
  dsimp only at hchk
  set p_hi0 := max (prev_p + 2) (81 * SCALE / (27 * SCALE - 26 * U) + 2)
  set p_hi := findHiK 3 U (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) 20
  have hphi_ge : 2 ≤ p_hi := by
    have haux : ∀ (k U q f : ℕ), q ≤ findHiK k U q f := by
      intro k U q f
      induction f generalizing q with
      | zero => exact le_rfl
      | succ f ih =>
        unfold findHiK; split_ifs
        · exact le_rfl
        · exact le_trans (by omega) (ih (q + 2))
    have h1 : prev_p + 2 ≤ p_hi0 := le_max_left _ _
    have h2 : p_hi0 ≤ (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) := by split_ifs <;> omega
    exact le_trans (by omega) (le_trans h2 (haux _ _ _ _))
  by_cases hphi_ok : 26 * ubPow U p_hi 3 < 27 * SCALE
  · have h1 : (!decide (26 * ubPow U p_hi 3 < 27 * SCALE)) = false := by simp [hphi_ok]
    rw [h1] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    rcases le_or_gt p_hi p4 with hge_hi | hlt_hi
    · have hU4 := ubStep_spec hU3
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p4) hp4 hphi_ge hge_hi) (by omega)
      have hU5 := ubStep_spec hU4
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p5) hp5 hphi_ge (le_trans hge_hi (le_of_lt h45))) (by omega)
      have hU6 := ubStep_spec hU5
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p6) hp6 hphi_ge
          (le_trans hge_hi (le_of_lt (lt_trans h45 h56)))) (by omega)
      have hL4 := lbStep_spec hL3 (sigmaPow_mono_le hp4 he4_1) (pow_pos hp4.pos _)
      have hL5 := lbStep_spec hL4 (sigmaPow_mono_le hp5 he5_1) (pow_pos hp5.pos _)
      have hL6 := lbStep_spec hL5 (sigmaPow_mono_le hp6 he6_1) (pow_pos hp6.pos _)
      rw [← hm2, ← hsig] at hU6 hL6
      exact false_of_bounds hm_gt hU6 hL6 heq (Or.inr hphi_ok)
    · set p0 := if (prev_p + 1) % 2 == 1 then prev_p + 1 else prev_p + 2
      have hp0_odd : p0 % 2 = 1 := by
        simp only [p0]; split_ifs with h
        · simpa using h
        · simp at h; omega
      have hp0_le : p0 ≤ p4 := by
        simp only [p0]; split_ifs with h
        · omega
        · simp at h; omega
      have hp4_ge3 : 3 ≤ p4 := by omega
      have hAt := checkP4Loop_sound hchk hp0_odd hp4_odd hp0_le hlt_hi
        (isPrimeOdd_of_prime hp4 hp4_ge3 hp4_odd)
      exact false_of_checkP4At hm_gt hp4 hp5 hp6 hp5_odd hp6_odd h45 h56
        (nextAllowed_le he4_1 he4_ok) he4_ok he5_1 he5_ok he6_1 he6_ok hU3 hL3 hm2 hsig heq hAt
  · have h1 : (!decide (26 * ubPow U p_hi 3 < 27 * SCALE)) = true := by simp [hphi_ok]
    rw [h1] at hchk; simp at hchk

-- p3At / p3 loop for (p1, p2) or (p1, p2, p3 in [a, b]) leaves!
private def checkP3At (p : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, ec, U, L =>
    let sp := sigmaPow p ec
    let den := p ^ (2 * ec)
    let U_gen := ubStep U p (p - 1)
    let L_ge := lbStep L sp den
    if checkP4 p U_gen L_ge then true
    else
      checkP4 p (ubStep U sp den) L_ge &&
      checkP3At p f (nextAllowed p (ec + 1)) U L

private lemma false_of_checkP3At {m A2 SA2 p3 p4 p5 p6 fuel ec U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4_odd : p4 % 2 = 1) (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he3_ge : ec ≤ m.factorization p3) (he3_ok : eAllowed p3 (m.factorization p3) = true)
    (he4_1 : 1 ≤ m.factorization p4) (he4_ok : eAllowed p4 (m.factorization p4) = true)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU2 : SA2 * SCALE ≤ U * A2) (hL2 : L * A2 ≤ SA2 * SCALE)
    (hm2 : m ^ 2 = A2 * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA2 * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP3At p3 fuel ec U L = true) : False := by
  induction fuel generalizing ec with
  | zero => simp [checkP3At] at hchk
  | succ f ih =>
    simp only [checkP3At] at hchk
    have hden_pos : 0 < p3 ^ (2 * ec) := pow_pos hp3.pos _
    have hL3 := lbStep_spec hL2 (sigmaPow_mono_le hp3 he3_ge) hden_pos
    split_ifs at hchk with hgen
    · have hU3 := ubStep_spec hU2 (sigma_prime_pow_mul_sub_le p3 (2 * m.factorization p3) hp3)
        (by have := hp3.two_le; omega)
      exact false_of_checkP4 hm_gt hp3.two_le hp4 hp5 hp6 hp4_odd hp5_odd hp6_odd h34 h45 h56
        he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok hU3 hL3 hm2 hsig heq hgen
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le he3_ge with he_eq | hgt
      · have hsp : sigma 1 (p3 ^ (2 * m.factorization p3)) * p3 ^ (2 * ec) ≤ sigmaPow p3 ec * p3 ^ (2 * m.factorization p3) := by
          rw [← he_eq, sigmaPow_eq p3 ec hp3]
        have hU3 := ubStep_spec hU2 hsp hden_pos
        exact false_of_checkP4 hm_gt hp3.two_le hp4 hp5 hp6 hp4_odd hp5_odd hp6_odd h34 h45 h56
          he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok hU3 hL3 hm2 hsig heq hchk.1
      · exact ih (nextAllowed_le hgt he3_ok) hchk.2

private def checkP3Loop : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, p, p_hi, U, L =>
    if p ≥ p_hi then true
    else if !isPrimeOdd p then checkP3Loop f (p + 2) p_hi U L
    else checkP3At p 3 (nextAllowed p 1) U L && checkP3Loop f (p + 2) p_hi U L

private lemma checkP3Loop_sound {fuel p p_hi U L p3 : ℕ}
    (hchk : checkP3Loop fuel p p_hi U L = true) (hp_odd : p % 2 = 1) (hp3_odd : p3 % 2 = 1)
    (hpp : p ≤ p3) (hp3_lt : p3 < p_hi) (hp3_pr : isPrimeOdd p3 = true) :
    checkP3At p3 3 (nextAllowed p3 1) U L = true := by
  induction fuel generalizing p with
  | zero => simp [checkP3Loop] at hchk
  | succ f ih =>
    unfold checkP3Loop at hchk
    split_ifs at hchk with hge hnp
    · omega
    · rcases eq_or_lt_of_le hpp with rfl | hlt
      · simp [hp3_pr] at hnp
      · exact ih hchk (by omega) (by omega)
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le hpp with rfl | hlt
      · exact hchk.1
      · exact ih hchk.2 (by omega) (by omega)

private def checkP3 (prev_p U L : ℕ) : Bool :=
  if 27 * SCALE ≤ 26 * L then true
  else if 27 * SCALE ≤ 26 * U then false
  else
    let D_u := 27 * SCALE - 26 * U
    let p_hi0 := max (prev_p + 2) ((108 * SCALE) / D_u + 2)
    let p_hi := findHiK 4 U (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) 20
    if !(26 * ubPow U p_hi 4 < 27 * SCALE) then false
    else
      let p0 := if (prev_p + 1) % 2 == 1 then prev_p + 1 else prev_p + 2
      checkP3Loop (p_hi - p0 + 1) p0 p_hi U L

private lemma false_of_checkP3 {m A2 SA2 prev_p p3 p4 p5 p6 U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hprev : 2 ≤ prev_p)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp3_odd : p3 % 2 = 1) (hp4_odd : p4 % 2 = 1) (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (h23 : prev_p < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he3_1 : 1 ≤ m.factorization p3) (he3_ok : eAllowed p3 (m.factorization p3) = true)
    (he4_1 : 1 ≤ m.factorization p4) (he4_ok : eAllowed p4 (m.factorization p4) = true)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU2 : SA2 * SCALE ≤ U * A2) (hL2 : L * A2 ≤ SA2 * SCALE)
    (hm2 : m ^ 2 = A2 * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA2 * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP3 prev_p U L = true) : False := by
  unfold checkP3 at hchk
  have hsig3 := le_sigma_self (p3 ^ (2 * m.factorization p3)) (pow_ne_zero _ hp3.ne_zero)
  have hsig4 := le_sigma_self (p4 ^ (2 * m.factorization p4)) (pow_ne_zero _ hp4.ne_zero)
  have hsig5 := le_sigma_self (p5 ^ (2 * m.factorization p5)) (pow_ne_zero _ hp5.ne_zero)
  have hsig6 := le_sigma_self (p6 ^ (2 * m.factorization p6)) (pow_ne_zero _ hp6.ne_zero)
  have hU3_gen := ubStep_spec hU2 (sigma_prime_pow_mul_sub_le p3 (2 * m.factorization p3) hp3)
    (by have := hp3.two_le; omega)
  have hU4_gen := ubStep_spec hU3_gen (sigma_prime_pow_mul_sub_le p4 (2 * m.factorization p4) hp4)
    (by have := hp4.two_le; omega)
  have hU5_gen := ubStep_spec hU4_gen (sigma_prime_pow_mul_sub_le p5 (2 * m.factorization p5) hp5)
    (by have := hp5.two_le; omega)
  have hU6_gen := ubStep_spec hU5_gen (sigma_prime_pow_mul_sub_le p6 (2 * m.factorization p6) hp6)
    (by have := hp6.two_le; omega)
  rw [← hm2, ← hsig] at hU6_gen
  by_cases hL2bad : 27 * SCALE ≤ 26 * L
  · have hL6_triv : L * m ^ 2 ≤ sigma 1 (m ^ 2) * SCALE := by
      rw [hsig, hm2]
      calc L * (A2 * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
              p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
          = (L * A2) * (p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
              p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) := by ring
        _ ≤ (SA2 * SCALE) * (sigma 1 (p3 ^ (2 * m.factorization p3)) *
              sigma 1 (p4 ^ (2 * m.factorization p4)) *
              sigma 1 (p5 ^ (2 * m.factorization p5)) *
              sigma 1 (p6 ^ (2 * m.factorization p6))) :=
            Nat.mul_le_mul hL2 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hsig3 hsig4) hsig5) hsig6)
        _ = (SA2 * sigma 1 (p3 ^ (2 * m.factorization p3)) *
              sigma 1 (p4 ^ (2 * m.factorization p4)) *
              sigma 1 (p5 ^ (2 * m.factorization p5)) *
              sigma 1 (p6 ^ (2 * m.factorization p6))) * SCALE := by ring
    exact false_of_bounds hm_gt hU6_gen hL6_triv heq (Or.inl hL2bad)
  rw [if_neg hL2bad] at hchk
  by_cases hU2bad : 27 * SCALE ≤ 26 * U
  · rw [if_pos hU2bad] at hchk; simp at hchk
  rw [if_neg hU2bad] at hchk
  dsimp only at hchk
  set p_hi0 := max (prev_p + 2) (108 * SCALE / (27 * SCALE - 26 * U) + 2)
  set p_hi := findHiK 4 U (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) 20
  have hphi_ge : 2 ≤ p_hi := by
    have haux : ∀ (k U q f : ℕ), q ≤ findHiK k U q f := by
      intro k U q f
      induction f generalizing q with
      | zero => exact le_rfl
      | succ f ih =>
        unfold findHiK; split_ifs
        · exact le_rfl
        · exact le_trans (by omega) (ih (q + 2))
    have h1 : prev_p + 2 ≤ p_hi0 := le_max_left _ _
    have h2 : p_hi0 ≤ (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) := by split_ifs <;> omega
    exact le_trans (by omega) (le_trans h2 (haux _ _ _ _))
  by_cases hphi_ok : 26 * ubPow U p_hi 4 < 27 * SCALE
  · have hphi_neg : (!decide (26 * ubPow U p_hi 4 < 27 * SCALE)) = false := by simp [hphi_ok]
    rw [hphi_neg] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    rcases le_or_gt p_hi p3 with hge_hi | hlt_hi
    · have hU3 := ubStep_spec hU2
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p3) hp3 hphi_ge hge_hi) (by omega)
      have hU4 := ubStep_spec hU3
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p4) hp4 hphi_ge (le_trans hge_hi (le_of_lt h34))) (by omega)
      have hU5 := ubStep_spec hU4
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p5) hp5 hphi_ge
          (le_trans hge_hi (le_of_lt (lt_trans h34 h45)))) (by omega)
      have hU6 := ubStep_spec hU5
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p6) hp6 hphi_ge
          (le_trans hge_hi (le_of_lt (lt_trans h34 (lt_trans h45 h56))))) (by omega)
      have hL3 := lbStep_spec hL2 (sigmaPow_mono_le hp3 he3_1) (pow_pos hp3.pos _)
      have hL4 := lbStep_spec hL3 (sigmaPow_mono_le hp4 he4_1) (pow_pos hp4.pos _)
      have hL5 := lbStep_spec hL4 (sigmaPow_mono_le hp5 he5_1) (pow_pos hp5.pos _)
      have hL6 := lbStep_spec hL5 (sigmaPow_mono_le hp6 he6_1) (pow_pos hp6.pos _)
      rw [← hm2, ← hsig] at hU6 hL6
      exact false_of_bounds hm_gt hU6 hL6 heq (Or.inr hphi_ok)
    · set p0 := if (prev_p + 1) % 2 == 1 then prev_p + 1 else prev_p + 2
      have hp0_odd : p0 % 2 = 1 := by
        simp only [p0]; split_ifs with h
        · simpa using h
        · simp at h; omega
      have hp0_le : p0 ≤ p3 := by
        simp only [p0]; split_ifs with h
        · omega
        · simp at h; omega
      have hp3_ge3 : 3 ≤ p3 := by omega
      have hAt := checkP3Loop_sound hchk hp0_odd hp3_odd hp0_le hlt_hi
        (isPrimeOdd_of_prime hp3 hp3_ge3 hp3_odd)
      exact false_of_checkP3At hm_gt hp3 hp4 hp5 hp6 hp4_odd hp5_odd hp6_odd h34 h45 h56
        (nextAllowed_le he3_1 he3_ok) he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
        hU2 hL2 hm2 hsig heq hAt
  · have hphi_pos : (!decide (26 * ubPow U p_hi 4 < 27 * SCALE)) = true := by simp [hphi_ok]
    rw [hphi_pos] at hchk; simp at hchk

-- p2At / p1At wrappers for clean 1-line top-level dispatch!
private def checkP2At (p : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, ec, U, L =>
    let sp := sigmaPow p ec
    let den := p ^ (2 * ec)
    let U_gen := ubStep U p (p - 1)
    let L_ge := lbStep L sp den
    if checkP3 p U_gen L_ge then true
    else
      checkP3 p (ubStep U sp den) L_ge &&
      checkP2At p f (nextAllowed p (ec + 1)) U L

private lemma false_of_checkP2At {m A1 SA1 p2 p3 p4 p5 p6 fuel ec U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp3_odd : p3 % 2 = 1) (hp4_odd : p4 % 2 = 1) (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he2_ge : ec ≤ m.factorization p2) (he2_ok : eAllowed p2 (m.factorization p2) = true)
    (he3_1 : 1 ≤ m.factorization p3) (he3_ok : eAllowed p3 (m.factorization p3) = true)
    (he4_1 : 1 ≤ m.factorization p4) (he4_ok : eAllowed p4 (m.factorization p4) = true)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU1 : SA1 * SCALE ≤ U * A1) (hL1 : L * A1 ≤ SA1 * SCALE)
    (hm2 : m ^ 2 = A1 * p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) *
      p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) *
      p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA1 * sigma 1 (p2 ^ (2 * m.factorization p2)) *
      sigma 1 (p3 ^ (2 * m.factorization p3)) * sigma 1 (p4 ^ (2 * m.factorization p4)) *
      sigma 1 (p5 ^ (2 * m.factorization p5)) * sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP2At p2 fuel ec U L = true) : False := by
  induction fuel generalizing ec with
  | zero => simp [checkP2At] at hchk
  | succ f ih =>
    simp only [checkP2At] at hchk
    have hden_pos : 0 < p2 ^ (2 * ec) := pow_pos hp2.pos _
    have hL2 := lbStep_spec hL1 (sigmaPow_mono_le hp2 he2_ge) hden_pos
    split_ifs at hchk with hgen
    · have hU2 := ubStep_spec hU1 (sigma_prime_pow_mul_sub_le p2 (2 * m.factorization p2) hp2)
        (by have := hp2.two_le; omega)
      exact false_of_checkP3 hm_gt hp2.two_le hp3 hp4 hp5 hp6 hp3_odd hp4_odd hp5_odd hp6_odd
        h23 h34 h45 h56 he3_1 he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
        hU2 hL2 hm2 hsig heq hgen
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le he2_ge with he_eq | hgt
      · have hsp : sigma 1 (p2 ^ (2 * m.factorization p2)) * p2 ^ (2 * ec) ≤ sigmaPow p2 ec * p2 ^ (2 * m.factorization p2) := by
          rw [← he_eq, sigmaPow_eq p2 ec hp2]
        have hU2 := ubStep_spec hU1 hsp hden_pos
        exact false_of_checkP3 hm_gt hp2.two_le hp3 hp4 hp5 hp6 hp3_odd hp4_odd hp5_odd hp6_odd
          h23 h34 h45 h56 he3_1 he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
          hU2 hL2 hm2 hsig heq hchk.1
      · exact ih (nextAllowed_le hgt he2_ok) hchk.2

private def checkP2P3Range (p2 lo hi : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, ec, U, L =>
    let sp := sigmaPow p2 ec
    let den := p2 ^ (2 * ec)
    let U_gen := ubStep U p2 (p2 - 1)
    let L_ge := lbStep L sp den
    let q0 := if lo % 2 == 1 then lo else lo + 1
    if checkP3Loop (hi + 1 - q0 + 1) q0 (hi + 1) U_gen L_ge then true
    else
      checkP3Loop (hi + 1 - q0 + 1) q0 (hi + 1) (ubStep U sp den) L_ge &&
      checkP2P3Range p2 lo hi f (nextAllowed p2 (ec + 1)) U L

private lemma false_of_checkP2P3Range {m A1 SA1 p2 p3 p4 p5 p6 lo hi fuel ec U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp3_odd : p3 % 2 = 1) (hp4_odd : p4 % 2 = 1) (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (hlo : lo ≤ p3) (hhi : p3 ≤ hi) (hp3_ge3 : 3 ≤ p3)
    (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he2_ge : ec ≤ m.factorization p2) (he2_ok : eAllowed p2 (m.factorization p2) = true)
    (he3_1 : 1 ≤ m.factorization p3) (he3_ok : eAllowed p3 (m.factorization p3) = true)
    (he4_1 : 1 ≤ m.factorization p4) (he4_ok : eAllowed p4 (m.factorization p4) = true)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU1 : SA1 * SCALE ≤ U * A1) (hL1 : L * A1 ≤ SA1 * SCALE)
    (hm2 : m ^ 2 = A1 * p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) *
      p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) *
      p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA1 * sigma 1 (p2 ^ (2 * m.factorization p2)) *
      sigma 1 (p3 ^ (2 * m.factorization p3)) * sigma 1 (p4 ^ (2 * m.factorization p4)) *
      sigma 1 (p5 ^ (2 * m.factorization p5)) * sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP2P3Range p2 lo hi fuel ec U L = true) : False := by
  induction fuel generalizing ec with
  | zero => simp [checkP2P3Range] at hchk
  | succ f ih =>
    simp only [checkP2P3Range] at hchk
    have hden_pos : 0 < p2 ^ (2 * ec) := pow_pos hp2.pos _
    have hL2 := lbStep_spec hL1 (sigmaPow_mono_le hp2 he2_ge) hden_pos
    set q0 := if lo % 2 == 1 then lo else lo + 1
    have hq0_odd : q0 % 2 = 1 := by
      simp only [q0]; split_ifs with h
      · simpa using h
      · simp at h; omega
    have hq0_le : q0 ≤ p3 := by
      simp only [q0]; split_ifs with h
      · omega
      · simp at h; omega
    split_ifs at hchk with hgen
    · have hU2 := ubStep_spec hU1 (sigma_prime_pow_mul_sub_le p2 (2 * m.factorization p2) hp2)
        (by have := hp2.two_le; omega)
      have hAt := checkP3Loop_sound hgen hq0_odd hp3_odd hq0_le (by omega)
        (isPrimeOdd_of_prime hp3 hp3_ge3 hp3_odd)
      exact false_of_checkP3At hm_gt hp3 hp4 hp5 hp6 hp4_odd hp5_odd hp6_odd h34 h45 h56
        (nextAllowed_le he3_1 he3_ok) he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
        hU2 hL2 hm2 hsig heq hAt
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le he2_ge with he_eq | hgt
      · have hsp : sigma 1 (p2 ^ (2 * m.factorization p2)) * p2 ^ (2 * ec) ≤ sigmaPow p2 ec * p2 ^ (2 * m.factorization p2) := by
          rw [← he_eq, sigmaPow_eq p2 ec hp2]
        have hU2 := ubStep_spec hU1 hsp hden_pos
        have hAt := checkP3Loop_sound hchk.1 hq0_odd hp3_odd hq0_le (by omega)
          (isPrimeOdd_of_prime hp3 hp3_ge3 hp3_odd)
        exact false_of_checkP3At hm_gt hp3 hp4 hp5 hp6 hp4_odd hp5_odd hp6_odd h34 h45 h56
          (nextAllowed_le he3_1 he3_ok) he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
          hU2 hL2 hm2 hsig heq hAt
      · exact ih (nextAllowed_le hgt he2_ok) hchk.2

private def checkP1P2 (p1 p2 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, ec =>
    let sp := sigmaPow p1 ec
    let den := p1 ^ (2 * ec)
    let U_gen := ubStep SCALE p1 (p1 - 1)
    let L_ge := lbStep SCALE sp den
    if checkP2At p2 3 (nextAllowed p2 1) U_gen L_ge then true
    else
      checkP2At p2 3 (nextAllowed p2 1) (ubStep SCALE sp den) L_ge &&
      checkP1P2 p1 p2 f (nextAllowed p1 (ec + 1))

private lemma false_of_checkP1P2 {m p1 p2 p3 p4 p5 p6 fuel ec : ℕ}
    (hm_gt : SCALE < m ^ 2)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp3_odd : p3 % 2 = 1) (hp4_odd : p4 % 2 = 1) (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he1_ge : ec ≤ m.factorization p1) (he1_ok : eAllowed p1 (m.factorization p1) = true)
    (he2_1 : 1 ≤ m.factorization p2) (he2_ok : eAllowed p2 (m.factorization p2) = true)
    (he3_1 : 1 ≤ m.factorization p3) (he3_ok : eAllowed p3 (m.factorization p3) = true)
    (he4_1 : 1 ≤ m.factorization p4) (he4_ok : eAllowed p4 (m.factorization p4) = true)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hm2 : m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP1P2 p1 p2 fuel ec = true) : False := by
  have hU0 : 1 * SCALE ≤ SCALE * 1 := by simp
  have hL0 : SCALE * 1 ≤ 1 * SCALE := by simp
  induction fuel generalizing ec with
  | zero => simp [checkP1P2] at hchk
  | succ f ih =>
    simp only [checkP1P2] at hchk
    have hden_pos : 0 < p1 ^ (2 * ec) := pow_pos hp1.pos _
    have hL1 := lbStep_spec hL0 (sigmaPow_mono_le hp1 he1_ge) hden_pos
    simp only [one_mul] at hL1
    split_ifs at hchk with hgen
    · have hU1 := ubStep_spec hU0 (sigma_prime_pow_mul_sub_le p1 (2 * m.factorization p1) hp1)
        (by have := hp1.two_le; omega)
      simp only [one_mul] at hU1
      exact false_of_checkP2At hm_gt hp2 hp3 hp4 hp5 hp6 hp3_odd hp4_odd hp5_odd hp6_odd
        h23 h34 h45 h56 (nextAllowed_le he2_1 he2_ok) he2_ok
        he3_1 he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
        hU1 hL1 hm2 hsig heq hgen
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le he1_ge with he_eq | hgt
      · have hsp : sigma 1 (p1 ^ (2 * m.factorization p1)) * p1 ^ (2 * ec) ≤ sigmaPow p1 ec * p1 ^ (2 * m.factorization p1) := by
          rw [← he_eq, sigmaPow_eq p1 ec hp1]
        have hU1 := ubStep_spec hU0 hsp hden_pos
        simp only [one_mul] at hU1
        exact false_of_checkP2At hm_gt hp2 hp3 hp4 hp5 hp6 hp3_odd hp4_odd hp5_odd hp6_odd
          h23 h34 h45 h56 (nextAllowed_le he2_1 he2_ok) he2_ok
          he3_1 he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
          hU1 hL1 hm2 hsig heq hchk.1
      · exact ih (nextAllowed_le hgt he1_ok) hchk.2

private def checkP1P2P3Range (p1 p2 lo hi : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, ec =>
    let sp := sigmaPow p1 ec
    let den := p1 ^ (2 * ec)
    let U_gen := ubStep SCALE p1 (p1 - 1)
    let L_ge := lbStep SCALE sp den
    if checkP2P3Range p2 lo hi 3 (nextAllowed p2 1) U_gen L_ge then true
    else
      checkP2P3Range p2 lo hi 3 (nextAllowed p2 1) (ubStep SCALE sp den) L_ge &&
      checkP1P2P3Range p1 p2 lo hi f (nextAllowed p1 (ec + 1))

private lemma false_of_checkP1P2P3Range {m p1 p2 p3 p4 p5 p6 lo hi fuel ec : ℕ}
    (hm_gt : SCALE < m ^ 2)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp3_odd : p3 % 2 = 1) (hp4_odd : p4 % 2 = 1) (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (hlo : lo ≤ p3) (hhi : p3 ≤ hi) (hp3_ge3 : 3 ≤ p3)
    (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he1_ge : ec ≤ m.factorization p1) (he1_ok : eAllowed p1 (m.factorization p1) = true)
    (he2_1 : 1 ≤ m.factorization p2) (he2_ok : eAllowed p2 (m.factorization p2) = true)
    (he3_1 : 1 ≤ m.factorization p3) (he3_ok : eAllowed p3 (m.factorization p3) = true)
    (he4_1 : 1 ≤ m.factorization p4) (he4_ok : eAllowed p4 (m.factorization p4) = true)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hm2 : m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP1P2P3Range p1 p2 lo hi fuel ec = true) : False := by
  have hU0 : 1 * SCALE ≤ SCALE * 1 := by simp
  have hL0 : SCALE * 1 ≤ 1 * SCALE := by simp
  induction fuel generalizing ec with
  | zero => simp [checkP1P2P3Range] at hchk
  | succ f ih =>
    simp only [checkP1P2P3Range] at hchk
    have hden_pos : 0 < p1 ^ (2 * ec) := pow_pos hp1.pos _
    have hL1 := lbStep_spec hL0 (sigmaPow_mono_le hp1 he1_ge) hden_pos
    simp only [one_mul] at hL1
    split_ifs at hchk with hgen
    · have hU1 := ubStep_spec hU0 (sigma_prime_pow_mul_sub_le p1 (2 * m.factorization p1) hp1)
        (by have := hp1.two_le; omega)
      simp only [one_mul] at hU1
      exact false_of_checkP2P3Range hm_gt hp2 hp3 hp4 hp5 hp6 hp3_odd hp4_odd hp5_odd hp6_odd
        hlo hhi hp3_ge3 h34 h45 h56 (nextAllowed_le he2_1 he2_ok) he2_ok
        he3_1 he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
        hU1 hL1 hm2 hsig heq hgen
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le he1_ge with he_eq | hgt
      · have hsp : sigma 1 (p1 ^ (2 * m.factorization p1)) * p1 ^ (2 * ec) ≤ sigmaPow p1 ec * p1 ^ (2 * m.factorization p1) := by
          rw [← he_eq, sigmaPow_eq p1 ec hp1]
        have hU1 := ubStep_spec hU0 hsp hden_pos
        simp only [one_mul] at hU1
        exact false_of_checkP2P3Range hm_gt hp2 hp3 hp4 hp5 hp6 hp3_odd hp4_odd hp5_odd hp6_odd
          hlo hhi hp3_ge3 h34 h45 h56 (nextAllowed_le he2_1 he2_ok) he2_ok
          he3_1 he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
          hU1 hL1 hm2 hsig heq hchk.1
      · exact ih (nextAllowed_le hgt he1_ok) hchk.2

-- Extract the 6 sorted prime factors of m and factorize m^2 and sigma 1 (m^2).
private lemma six_sorted_primes {m : ℕ} (hm0 : m ≠ 0) (hcard : m.primeFactors.card = 6) :
    ∃ p1 p2 p3 p4 p5 p6 : ℕ,
      p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧ p5.Prime ∧ p6.Prime ∧
      p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧ p5 < p6 ∧
      m.primeFactors = {p1, p2, p3, p4, p5, p6} ∧
      m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
        p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
        p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) ∧
      sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
        sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
        sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
        sigma 1 (p6 ^ (2 * m.factorization p6)) := by
  let L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 6 := by simp [L, hcard]
  have hnd : L.Pairwise (· ≠ ·) := m.primeFactors.sort_nodup (· ≤ ·)
  have hst : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hstrict : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hst hnd ⊢
    intro i j hi hj hij
    exact lt_of_le_of_ne (hst i j hi hj hij) (hnd i j hi hj hij)
  have hex6 : ∃ p1 p2 p3 p4 p5 p6 : ℕ, L = [p1, p2, p3, p4, p5, p6] := by
    match hL : L with
    | [p1, p2, p3, p4, p5, p6] => exact ⟨p1, p2, p3, p4, p5, p6, rfl⟩
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      simp at hlen
  rcases hex6 with ⟨p1, p2, p3, p4, p5, p6, hL⟩
  rw [hL] at hstrict
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hstrict
  obtain ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56, _⟩ := hstrict
  have hmem : ∀ p, p ∈ m.primeFactors ↔ p ∈ [p1, p2, p3, p4, p5, p6] := by
    intro p; rw [← hL]; exact (Finset.mem_sort (· ≤ ·)).symm
  have hset : m.primeFactors = {p1, p2, p3, p4, p5, p6} := by
    ext p; rw [hmem]; simp
  have hpr : ∀ p ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ), p.Prime := by
    intro p hp; rw [← hset] at hp; exact Nat.prime_of_mem_primeFactors hp
  have hp1 : p1.Prime := hpr p1 (by simp)
  have hp2 : p2.Prime := hpr p2 (by simp)
  have hp3 : p3.Prime := hpr p3 (by simp)
  have hp4 : p4.Prime := hpr p4 (by simp)
  have hp5 : p5.Prime := hpr p5 (by simp)
  have hp6 : p6.Prime := hpr p6 (by simp)
  have hm_prod : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
    have := Nat.prod_factorization_pow_eq_self hm0
    simpa [Finsupp.prod, Nat.support_factorization] using this.symm
  have hm_eq : m = p1 ^ m.factorization p1 * p2 ^ m.factorization p2 * p3 ^ m.factorization p3 *
      p4 ^ m.factorization p4 * p5 ^ m.factorization p5 * p6 ^ m.factorization p6 := by
    conv_lhs => rw [hm_prod, hset]
    rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_insert (by simp; omega), Finset.prod_singleton]
    ring
  have hm2 : m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) := by
    conv_lhs => rw [hm_eq]
    simp only [mul_pow, ← pow_mul, mul_comm 2]
  have hcop : ∀ a b : ℕ, a.Prime → b.Prime → a < b →
      Nat.Coprime (a ^ (2 * m.factorization a)) (b ^ (2 * m.factorization b)) := by
    intro a b ha hb hab
    exact ((Nat.coprime_primes ha hb).mpr (ne_of_lt hab)).pow _ _
  have hsig : sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)) := by
    rw [hm2]
    have hmul := ArithmeticFunction.isMultiplicative_sigma (k := 1)
    have c12 := hcop p1 p2 hp1 hp2 h12
    have c123 : Nat.Coprime (p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2))
        (p3 ^ (2 * m.factorization p3)) :=
      (hcop p1 p3 hp1 hp3 h13).mul_left (hcop p2 p3 hp2 hp3 h23)
    have c1234 : Nat.Coprime (p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
        p3 ^ (2 * m.factorization p3)) (p4 ^ (2 * m.factorization p4)) :=
      ((hcop p1 p4 hp1 hp4 h14).mul_left (hcop p2 p4 hp2 hp4 h24)).mul_left
        (hcop p3 p4 hp3 hp4 h34)
    have c12345 : Nat.Coprime (p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
        p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4))
        (p5 ^ (2 * m.factorization p5)) :=
      (((hcop p1 p5 hp1 hp5 h15).mul_left (hcop p2 p5 hp2 hp5 h25)).mul_left
        (hcop p3 p5 hp3 hp5 h35)).mul_left (hcop p4 p5 hp4 hp5 h45)
    have c123456 : Nat.Coprime (p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
        p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
        p5 ^ (2 * m.factorization p5)) (p6 ^ (2 * m.factorization p6)) :=
      ((((hcop p1 p6 hp1 hp6 h16).mul_left (hcop p2 p6 hp2 hp6 h26)).mul_left
        (hcop p3 p6 hp3 hp6 h36)).mul_left (hcop p4 p6 hp4 hp6 h46)).mul_left
        (hcop p5 p6 hp5 hp6 h56)
    rw [hmul.map_mul_of_coprime c123456, hmul.map_mul_of_coprime c12345,
      hmul.map_mul_of_coprime c1234, hmul.map_mul_of_coprime c123, hmul.map_mul_of_coprime c12]
  exact ⟨p1, p2, p3, p4, p5, p6, hp1, hp2, hp3, hp4, hp5, hp6, h12, h23, h34, h45, h56,
    hset, hm2, hsig⟩


private lemma h_chk : checkP1P2P3Range 107 109 137 137 3 (nextAllowed 107 1) = true := by decide +kernel

private lemma solution_impl : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro m hm_odd hcard hge1 h1d h2d hge3 hex3 _ _ _ _ _ _ _ _ hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 _ hs67 _ h4 heq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm_odd
  obtain ⟨p1, p2, p3, p4, p5, p6, hp1, hp2, hp3, hp4, hp5, hp6,
    h12, h23, h34, h45, h56, hset, hm2, hsig⟩ := six_sorted_primes hm0 hcard
  have hp1_eq : p1 = 107 := by
    have h1mem : 107 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h1d, hm0⟩
    rw [hset] at h1mem
    have h1ge : 107 ≤ p1 := hge1 p1 hp1 (Nat.dvd_of_mem_primeFactors (by rw [hset]; simp))
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1mem
    omega
  subst hp1_eq
  have hp2_eq : p2 = 109 := by
    have h2mem : 109 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h2d, hm0⟩
    rw [hset] at h2mem
    have hp2_odd : p2 % 2 = 1 := hp2.odd_of_ne_two (by omega) |> Nat.odd_iff.mp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2mem
    omega
  subst hp2_eq
  have hp3_lo : 137 ≤ p3 := hge3 p3 hp3 (Nat.dvd_of_mem_primeFactors (by rw [hset]; simp)) h23
  have hp3_hi : p3 ≤ 137 := by
    obtain ⟨q, hq, hqd, hqgt, hqle⟩ := hex3
    have hqmem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqd, hm0⟩
    rw [hset] at hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqmem
    omega
  have hp3_odd : p3 % 2 = 1 := Nat.odd_iff.mp (hp3.odd_of_ne_two (by omega))
  have hp4_odd : p4 % 2 = 1 := Nat.odd_iff.mp (hp4.odd_of_ne_two (by omega))
  have hp5_odd : p5 % 2 = 1 := Nat.odd_iff.mp (hp5.odd_of_ne_two (by omega))
  have hp6_odd : p6 % 2 = 1 := Nat.odd_iff.mp (hp6.odd_of_ne_two (by omega))
  have he_pos : ∀ p ∈ m.primeFactors, 1 ≤ m.factorization p := fun p hp =>
    Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
      (by rwa [Nat.support_factorization])))
  have he1_1 : 1 ≤ m.factorization 107 := he_pos 107 (by rw [hset]; simp)
  have he2_1 : 1 ≤ m.factorization 109 := he_pos 109 (by rw [hset]; simp)
  have he3_1 : 1 ≤ m.factorization p3 := he_pos p3 (by rw [hset]; simp)
  have he4_1 : 1 ≤ m.factorization p4 := he_pos p4 (by rw [hset]; simp)
  have he5_1 : 1 ≤ m.factorization p5 := he_pos p5 (by rw [hset]; simp)
  have he6_1 : 1 ≤ m.factorization p6 := he_pos p6 (by rw [hset]; simp)
  have hd1 : sigma 1 (107 ^ (2 * m.factorization 107)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _
  have hd2 : sigma 1 (109 ^ (2 * m.factorization 109)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _
  have hd3 : sigma 1 (p3 ^ (2 * m.factorization p3)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_left _ _) _) _) _
  have hd4 : sigma 1 (p4 ^ (2 * m.factorization p4)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hd5 : sigma 1 (p5 ^ (2 * m.factorization p5)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hd6 : sigma 1 (p6 ^ (2 * m.factorization p6)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_left _ _
  have he1_ok := eAllowed_of_dvd hm_odd hm0 hp1 hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs67 h4 heq hd1
  have he2_ok := eAllowed_of_dvd hm_odd hm0 hp2 hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs67 h4 heq hd2
  have he3_ok := eAllowed_of_dvd hm_odd hm0 hp3 hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs67 h4 heq hd3
  have he4_ok := eAllowed_of_dvd hm_odd hm0 hp4 hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs67 h4 heq hd4
  have he5_ok := eAllowed_of_dvd hm_odd hm0 hp5 hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs67 h4 heq hd5
  have he6_ok := eAllowed_of_dvd hm_odd hm0 hp6 hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs67 h4 heq hd6
  have hm_gt : SCALE < m ^ 2 := by
    have hpow : ∀ q e : ℕ, 1 ≤ e → 100 ≤ q → 100 ^ 2 ≤ q ^ (2 * e) := by
      intro q e he hq
      exact le_trans (Nat.pow_le_pow_left hq 2) (Nat.pow_le_pow_right (by omega) (by omega))
    have h1 := hpow 107 (m.factorization 107) he1_1 (by omega)
    have h2 := hpow 109 (m.factorization 109) he2_1 (by omega)
    have h3 := hpow p3 (m.factorization p3) he3_1 (by omega)
    have h4p := hpow p4 (m.factorization p4) he4_1 (by omega)
    have h5p := hpow p5 (m.factorization p5) he5_1 (by omega)
    have h6p := hpow p6 (m.factorization p6) he6_1 (by omega)
    rw [hm2]
    have hmul : (100 ^ 2) ^ 6 ≤ 107 ^ (2 * m.factorization 107) *
        109 ^ (2 * m.factorization 109) * p3 ^ (2 * m.factorization p3) *
        p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) *
        p6 ^ (2 * m.factorization p6) := by
      have : (100 ^ 2) ^ 6 = 100 ^ 2 * 100 ^ 2 * 100 ^ 2 * 100 ^ 2 * 100 ^ 2 * 100 ^ 2 := by ring
      rw [this]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul h1 h2) h3) h4p) h5p) h6p
    have hsc : SCALE < (100 ^ 2) ^ 6 := by decide
    omega
  exact false_of_checkP1P2P3Range hm_gt hp1 hp2 hp3 hp4 hp5 hp6
    hp3_odd hp4_odd hp5_odd hp6_odd hp3_lo hp3_hi (by omega) h34 h45 h56
    (nextAllowed_le he1_1 he1_ok) he1_ok he2_1 he2_ok he3_1 he3_ok
    he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok hm2 hsig heq h_chk

end MO235576Mod12_H2_R1_H1_R1_H1_R1_H3_R1_H1

theorem result : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := MO235576Mod12_H2_R1_H1_R1_H1_R1_H3_R1_H1.solution_impl

end Child0

namespace Child1
open _root_.OMA

-- Credit: @jacobtop-tcg, @wholien
/- The factorization and geometric estimates are adapted from #364250.
For first primes 109, 137, the infinite geometric upper bound leaves only
7427 possible tuples. Both initial exponents are at least two. -/

open ArithmeticFunction

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma geom_sum_step {p : ℕ} (hp : 1 ≤ p) :
    ∀ k : ℕ, (p - 1) * (∑ i ∈ Finset.range k, p ^ i) + 1 = p ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, add_assoc, add_comm ((p - 1) * p ^ k) 1, ← add_assoc, ih]
    rw [pow_succ']; zify [hp]; ring

private lemma sigma_p2e_upper {p e : ℕ} (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ (2 * e)) ≤ p * p ^ (2 * e) := by
  rw [sigma_one_apply_prime_pow hp]
  have h := geom_sum_step hp.one_le (2 * e + 1)
  rw [pow_succ'] at h
  omega

private lemma up_mono {p e M : ℕ} (hp : p.Prime) (hM1 : 1 < M) (hMp : M ≤ p) :
    (M - 1) * sigma 1 (p ^ (2 * e)) ≤ M * p ^ (2 * e) := by
  have hsub : (M - 1) * p ≤ M * (p - 1) := by
    zify [le_of_lt hM1, le_of_lt (lt_of_lt_of_le hM1 hMp)]; linarith
  have hsig := sigma_p2e_upper (e := e) hp
  have hMpos : 0 < p - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le hM1 hMp)
  have hmul : (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1) ≤ M * p ^ (2 * e) * (p - 1) := by
    calc (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1)
        = (M - 1) * ((p - 1) * sigma 1 (p ^ (2 * e))) := by ring
      _ ≤ (M - 1) * (p * p ^ (2 * e)) := Nat.mul_le_mul_left _ hsig
      _ = ((M - 1) * p) * p ^ (2 * e) := by ring
      _ ≤ (M * (p - 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hsub
      _ = M * p ^ (2 * e) * (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hMpos

private lemma up_step {N0 D0 B0 S0 num den B1 S1 : ℕ}
    (h0 : D0 * S0 ≤ N0 * B0) (h1 : den * S1 ≤ num * B1) :
    (D0 * den) * (S0 * S1) ≤ (N0 * num) * (B0 * B1) := by
  calc (D0 * den) * (S0 * S1) = (D0 * S0) * (den * S1) := by ring
    _ ≤ (N0 * B0) * (num * B1) := Nat.mul_le_mul h0 h1
    _ = (N0 * num) * (B0 * B1) := by ring

private lemma factor_m6 {m p1 p2 p3 p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5, p6}) :
    m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) ∧
    sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)) := by
  have hm_eq : m = p1 ^ m.factorization p1 * p2 ^ m.factorization p2 *
      p3 ^ m.factorization p3 * p4 ^ m.factorization p4 *
      p5 ^ m.factorization p5 * p6 ^ m.factorization p6 := by
    have hfac : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      (Nat.prod_factorization_pow_eq_self hm0).symm
    have hn1 : p1 ∉ ({p2, p3, p4, p5, p6} : Finset ℕ) := by simp; omega
    have hn2 : p2 ∉ ({p3, p4, p5, p6} : Finset ℕ) := by simp; omega
    have hn3 : p3 ∉ ({p4, p5, p6} : Finset ℕ) := by simp; omega
    have hn4 : p4 ∉ ({p5, p6} : Finset ℕ) := by simp; omega
    have hn5 : p5 ∉ ({p6} : Finset ℕ) := by simp; omega
    rw [hpf, Finset.prod_insert hn1, Finset.prod_insert hn2, Finset.prod_insert hn3,
      Finset.prod_insert hn4, Finset.prod_insert hn5, Finset.prod_singleton] at hfac
    simpa [mul_assoc] using hfac
  have hmsq : m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) := by
    conv_lhs => rw [hm_eq]
    simp only [mul_pow, ← pow_mul, mul_comm _ 2]
  have hcop : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → ∀ x y, Nat.Coprime (a ^ x) (b ^ y) :=
    fun ha hb hlt x y => ((ha.coprime_iff_not_dvd.mpr
      (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)).pow x y)
  have h13 := h12.trans h23; have h14 := h13.trans h34; have h15 := h14.trans h45; have h16 := h15.trans h56
  have h24 := h23.trans h34; have h25 := h24.trans h45; have h26 := h25.trans h56
  have h35 := h34.trans h45; have h36 := h35.trans h56
  have h46 := h45.trans h56
  have c1 : Nat.Coprime (p1 ^ (2 * m.factorization p1))
      (p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
       p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp1 hp2 h12 _ _) (hcop hp1 hp3 h13 _ _)) (hcop hp1 hp4 h14 _ _)) (hcop hp1 hp5 h15 _ _))
      (hcop hp1 hp6 h16 _ _)
  have c2 : Nat.Coprime (p2 ^ (2 * m.factorization p2))
      (p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
       p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp2 hp3 h23 _ _) (hcop hp2 hp4 h24 _ _)) (hcop hp2 hp5 h25 _ _))
      (hcop hp2 hp6 h26 _ _)
  have c3 : Nat.Coprime (p3 ^ (2 * m.factorization p3))
      (p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp3 hp4 h34 _ _) (hcop hp3 hp5 h35 _ _)) (hcop hp3 hp6 h36 _ _)
  have c4 : Nat.Coprime (p4 ^ (2 * m.factorization p4))
      (p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (hcop hp4 hp5 h45 _ _) (hcop hp4 hp6 h46 _ _)
  have c5 : Nat.Coprime (p5 ^ (2 * m.factorization p5)) (p6 ^ (2 * m.factorization p6)) :=
    hcop hp5 hp6 h56 _ _
  refine ⟨hmsq, ?_⟩
  rw [hmsq]
  simp only [mul_assoc]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c1),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c2),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c3),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c4),
    isMultiplicative_sigma.map_mul_of_coprime c5]

private lemma elim_upper27 {m N D : ℕ} (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hm0 : m ≠ 0) (hDm : D < m ^ 2)
    (hU : D * sigma 1 (m ^ 2) ≤ N * m ^ 2) (hND : 26 * N < 27 * D) : False := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := Nat.mul_pos (by norm_num) hm1
  have h27 : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, hsig_ge, h27m] at heq ⊢; linarith only [heq]
  have h1 : D * (26 * sigma 1 (m ^ 2)) ≤ 26 * N * m ^ 2 := by linarith only [hU]
  have h2 : 26 * N * m ^ 2 + m ^ 2 ≤ 27 * D * m ^ 2 := by
    calc 26 * N * m ^ 2 + m ^ 2 = (26 * N + 1) * m ^ 2 := by ring
      _ ≤ 27 * D * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hND
  have h3 : D * (26 * sigma 1 (m ^ 2)) + D = 27 * D * m ^ 2 := by
    rw [h27]; zify [h27m]; ring
  linarith only [h1, h2, h3, hDm]

private lemma elim_upper_m6 {m p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5, p6})
    (hq1 : 1 < q1) (hq2 : 1 < q2) (hq3 : 1 < q3) (hq4 : 1 < q4) (hq5 : 1 < q5) (hq6 : 1 < q6)
    (hle1 : q1 ≤ p1) (hle2 : q2 ≤ p2) (hle3 : q3 ≤ p3) (hle4 : q4 ≤ p4) (hle5 : q5 ≤ p5) (hle6 : q6 ≤ p6)
    (hrat : 26 * (q1 * q2 * q3 * q4 * q5 * q6) <
      27 * ((q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) * (q6 - 1))) :
    False := by
  obtain ⟨hmsq, hs0⟩ := factor_m6 hm0 hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
  have hm_ge : ∀ {p : ℕ}, p.Prime → p ∈ m.primeFactors → 1 ≤ m.factorization p := fun hp hm =>
    (hp.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hm)
  have he1 := hm_ge hp1 (by rw [hpf]; simp)
  have he2 := hm_ge hp2 (by rw [hpf]; simp)
  have he3 := hm_ge hp3 (by rw [hpf]; simp)
  have he4 := hm_ge hp4 (by rw [hpf]; simp)
  have he5 := hm_ge hp5 (by rw [hpf]; simp)
  have he6 := hm_ge hp6 (by rw [hpf]; simp)
  have hu1 := up_mono (e := m.factorization p1) hp1 hq1 hle1
  have hu2 := up_mono (e := m.factorization p2) hp2 hq2 hle2
  have hu3 := up_mono (e := m.factorization p3) hp3 hq3 hle3
  have hu4 := up_mono (e := m.factorization p4) hp4 hq4 hle4
  have hu5 := up_mono (e := m.factorization p5) hp5 hq5 hle5
  have hu6 := up_mono (e := m.factorization p6) hp6 hq6 hle6
  have hU := up_step (up_step (up_step (up_step (up_step hu1 hu2) hu3) hu4) hu5) hu6
  rw [← hmsq, ← hs0] at hU
  have h1p : q1 - 1 < p1 ^ (2 * m.factorization p1) :=
    lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one)
      (le_trans hle1 (Nat.le_self_pow (by linarith only [he1]) p1))
  have h2p : q2 - 1 ≤ p2 ^ (2 * m.factorization p2) :=
    le_trans (Nat.sub_le q2 1) (le_trans hle2 (Nat.le_self_pow (by linarith only [he2]) p2))
  have h3p : q3 - 1 ≤ p3 ^ (2 * m.factorization p3) :=
    le_trans (Nat.sub_le q3 1) (le_trans hle3 (Nat.le_self_pow (by linarith only [he3]) p3))
  have h4p : q4 - 1 ≤ p4 ^ (2 * m.factorization p4) :=
    le_trans (Nat.sub_le q4 1) (le_trans hle4 (Nat.le_self_pow (by linarith only [he4]) p4))
  have h5p : q5 - 1 ≤ p5 ^ (2 * m.factorization p5) :=
    le_trans (Nat.sub_le q5 1) (le_trans hle5 (Nat.le_self_pow (by linarith only [he5]) p5))
  have h6p : q6 - 1 ≤ p6 ^ (2 * m.factorization p6) :=
    le_trans (Nat.sub_le q6 1) (le_trans hle6 (Nat.le_self_pow (by linarith only [he6]) p6))
  have hDm : (q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) * (q6 - 1) < m ^ 2 := by
    rw [hmsq]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le h1p h2p (pow_pos hp2.pos _))
        h3p (pow_pos hp3.pos _)) h4p (pow_pos hp4.pos _)) h5p (pow_pos hp5.pos _))
      h6p (pow_pos hp6.pos _)
  exact elim_upper27 heq hm0 hDm hU hrat

private lemma omega6_decompose {m : ℕ} (_hm0 : m ≠ 0) (hcard : m.primeFactors.card = 6) :
    ∃ p1 p2 p3 p4 p5 p6 : ℕ,
      p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧ p5 < p6 ∧
      p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧ p5.Prime ∧ p6.Prime ∧
      p1 ∣ m ∧ p2 ∣ m ∧ p3 ∣ m ∧ p4 ∣ m ∧ p5 ∣ m ∧ p6 ∣ m ∧
      m.primeFactors = ({p1, p2, p3, p4, p5, p6} : Finset ℕ) := by
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 6 := by rw [Finset.length_sort, hcard]
  have hnd0 : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  rcases hL : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, t⟩⟩⟩⟩⟩⟩ <;>
    rw [hL] at hlen hnd0 hsorted <;> simp only [List.length_nil, List.length_cons] at hlen <;>
    try (exfalso; linarith only [hlen])
  have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
  subst ht
  have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p2 (by simp))
    (fun h => (List.nodup_cons.mp hnd0).1 (by simp [h]))
  have h23 : p2 < p3 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p3 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).1 (by simp [h]))
  have h34 : p3 < p4 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p4 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).1 (by simp [h]))
  have h45 : p4 < p5 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).1 p5 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).1 (by simp [h]))
  have h56 : p5 < p6 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).2).1 p6 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).2).1 (by simp [h]))
  have hmem : ∀ q, q ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ) ↔ q ∈ m.primeFactors := by
    intro q
    have hs : q ∈ m.primeFactors ↔ q ∈ [p1, p2, p3, p4, p5, p6] := by
      rw [← hL]; exact (Finset.mem_sort (r := (· ≤ ·))).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    exact hs.symm
  have hpf_eq : m.primeFactors = ({p1, p2, p3, p4, p5, p6} : Finset ℕ) :=
    Finset.ext fun q => (hmem q).symm
  have hpr : ∀ q ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ), q.Prime ∧ q ∣ m := fun q hq =>
    ⟨Nat.prime_of_mem_primeFactors ((hmem q).mp hq), Nat.dvd_of_mem_primeFactors ((hmem q).mp hq)⟩
  have h1 := hpr p1 (by simp); have h2 := hpr p2 (by simp); have h3 := hpr p3 (by simp)
  have h4 := hpr p4 (by simp); have h5 := hpr p5 (by simp); have h6 := hpr p6 (by simp)
  exact ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, hpf_eq⟩

private lemma sigma_p2e_lower {p e k : ℕ} (hp : p.Prime) (hek : k ≤ e) :
    (∑ i ∈ Finset.range (2 * k + 1), p ^ i) * p ^ (2 * e) ≤
      p ^ (2 * k) * sigma 1 (p ^ (2 * e)) := by
  rw [sigma_one_apply_prime_pow hp]
  let f : ℕ → ℕ := fun i => p ^ i
  have h2k : 2 * k ≤ 2 * e := by omega
  have hsplit : ∑ i ∈ Finset.range (2 * e + 1), f i =
      (∑ i ∈ Finset.range (2 * e - 2 * k), f i) +
      ∑ j ∈ Finset.range (2 * k + 1), f ((2 * e - 2 * k) + j) := by
    rw [← Finset.sum_range_add f (2 * e - 2 * k) (2 * k + 1),
      show (2 * e - 2 * k) + (2 * k + 1) = 2 * e + 1 by omega]
  change (∑ i ∈ Finset.range (2 * k + 1), f i) * p ^ (2 * e) ≤
    p ^ (2 * k) * ∑ i ∈ Finset.range (2 * e + 1), f i
  rw [hsplit, Finset.sum_mul, mul_add]
  refine le_trans ?_ (Nat.le_add_left _ _)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hle : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  dsimp [f]
  have hp1 : p ^ j * p ^ (2 * e) = p ^ (2 * k) * p ^ ((2 * e - 2 * k) + j) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  exact hp1.le

private lemma lo_mono {p e N : ℕ} (hp : p.Prime) (he1 : 1 ≤ e) (hpN : p ≤ N) :
    (N ^ 2 + N + 1) * p ^ (2 * e) ≤ N ^ 2 * sigma 1 (p ^ (2 * e)) := by
  have h := sigma_p2e_lower hp he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  have hpow : (1 + p + p ^ 2) * p ^ (2 * e) ≤ p ^ 2 * sigma 1 (p ^ (2 * e)) := by
    simpa [Nat.zero_add, pow_zero, pow_one, add_assoc] using h
  have hineq : (N ^ 2 + N + 1) * p ^ 2 ≤ N ^ 2 * (1 + p + p ^ 2) := by
    have a1 : N * p ^ 2 ≤ N ^ 2 * p := by
      calc N * p ^ 2 = (N * p) * p := by ring
        _ ≤ (N * N) * p := Nat.mul_le_mul_right p (Nat.mul_le_mul_left N hpN)
        _ = N ^ 2 * p := by ring
    have a2 : p ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hpN 2
    linarith only [a1, a2]
  have hmul : (N ^ 2 + N + 1) * p ^ (2 * e) * p ^ 2 ≤ N ^ 2 * sigma 1 (p ^ (2 * e)) * p ^ 2 := by
    calc (N ^ 2 + N + 1) * p ^ (2 * e) * p ^ 2
        = ((N ^ 2 + N + 1) * p ^ 2) * p ^ (2 * e) := by ring
      _ ≤ (N ^ 2 * (1 + p + p ^ 2)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hineq
      _ = N ^ 2 * ((1 + p + p ^ 2) * p ^ (2 * e)) := by ring
      _ ≤ N ^ 2 * (p ^ 2 * sigma 1 (p ^ (2 * e))) := Nat.mul_le_mul_left _ hpow
      _ = N ^ 2 * sigma 1 (p ^ (2 * e)) * p ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hp.pos 2)

private lemma lo_step {N0 D0 B0 S0 num den B1 S1 : ℕ}
    (h0 : N0 * B0 ≤ D0 * S0) (h1 : num * B1 ≤ den * S1) :
    (N0 * num) * (B0 * B1) ≤ (D0 * den) * (S0 * S1) := by
  calc (N0 * num) * (B0 * B1) = (N0 * B0) * (num * B1) := by ring
    _ ≤ (D0 * S0) * (den * S1) := Nat.mul_le_mul h0 h1
    _ = (D0 * den) * (S0 * S1) := by ring

private lemma elim_lower27 {m N D : ℕ} (hD : 0 < D) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hm0 : m ≠ 0) (hL : N * m ^ 2 ≤ D * sigma 1 (m ^ 2)) (hND : 27 * D ≤ 26 * N) : False := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := Nat.mul_pos (by norm_num) hm1
  have h27 : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, hsig_ge, h27m] at heq ⊢; linarith only [heq]
  have hlt : 26 * sigma 1 (m ^ 2) < 27 * m ^ 2 := by
    zify [h27m] at h27 ⊢; linarith only [h27]
  have h1 : 26 * N * m ^ 2 ≤ D * (26 * sigma 1 (m ^ 2)) := by linarith only [hL]
  have h2 : D * (26 * sigma 1 (m ^ 2)) < D * (27 * m ^ 2) := Nat.mul_lt_mul_of_pos_left hlt hD
  have h3 : 27 * D * m ^ 2 ≤ 26 * N * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hND
  linarith only [h1, h2, h3]

private lemma close_lo_m6 {m p1 p2 p3 p4 p5 p6 n1 d1 n2 d2 n3 d3 n4 d4 n5 d5 n6 d6 : ℕ}
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5, p6})
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3) (hd4 : 0 < d4) (hd5 : 0 < d5) (hd6 : 0 < d6)
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * m.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * m.factorization p3)))
    (hl4 : n4 * p4 ^ (2 * m.factorization p4) ≤ d4 * sigma 1 (p4 ^ (2 * m.factorization p4)))
    (hl5 : n5 * p5 ^ (2 * m.factorization p5) ≤ d5 * sigma 1 (p5 ^ (2 * m.factorization p5)))
    (hl6 : n6 * p6 ^ (2 * m.factorization p6) ≤ d6 * sigma 1 (p6 ^ (2 * m.factorization p6)))
    (hrat : 27 * (d1 * d2 * d3 * d4 * d5 * d6) ≤ 26 * (n1 * n2 * n3 * n4 * n5 * n6)) : False := by
  obtain ⟨hmsq, hs0⟩ := factor_m6 hm0 hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
  have hL := lo_step (lo_step (lo_step (lo_step (lo_step hl1 hl2) hl3) hl4) hl5) hl6
  rw [← hmsq, ← hs0] at hL
  have hD : 0 < d1 * d2 * d3 * d4 * d5 * d6 := by positivity
  exact elim_lower27 hD heq hm0 hL hrat

private lemma dvd_sigma_of_factorization_eq {m p q k : ℕ} (hm0 : m ≠ 0) (hp : p.Prime)
    (hfa : m.factorization p = k) (hq : q ∣ sigma 1 (p ^ (2 * k))) : q ∣ sigma 1 (m ^ 2) := by
  let r := m / p ^ k
  have hmr : m = p ^ k * r := by
    dsimp [r]; rw [← hfa]; exact (Nat.mul_div_cancel' (Nat.ordProj_dvd m p)).symm
  have hpnd : ¬ p ∣ r := by simpa [r, hfa] using Nat.not_dvd_ordCompl hp hm0
  have hcop2 : Nat.Coprime (p ^ (2 * k)) (r ^ 2) := by
    convert (Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.mpr hpnd)).pow 2 2 using 1; ring
  have hmsq : m ^ 2 = p ^ (2 * k) * r ^ 2 := by rw [hmr]; ring
  rw [hmsq, isMultiplicative_sigma.map_mul_of_coprime hcop2]
  exact dvd_mul_of_dvd_left hq _

private lemma lo_of_ge_2 {m p : ℕ} (hp : p.Prime) (he : 2 ≤ m.factorization p) :
    (p^4+p^3+p^2+p+1) * p ^ (2 * m.factorization p) ≤ p ^ 4 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have h := sigma_p2e_lower hp he
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]


private lemma elim_upper_e1_p4 {m p1 p2 p3 p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5, p6})
    (h1e : p1 = 107) (h2e : p2 = 109) (h3e : p3 = 137) (h4e : p4 = 227)
    (hfa4 : m.factorization p4 = 1) (h5ge : 239 ≤ p5) (h6ge : 313 ≤ p6) : False := by
  obtain ⟨hmsq, hs0⟩ := factor_m6 hm0 hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
  have hm_ge : ∀ {p : ℕ}, p.Prime → p ∈ m.primeFactors → 1 ≤ m.factorization p := fun hp hm =>
    (hp.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hm)
  have he5 := hm_ge hp5 (by rw [hpf]; simp)
  have he6 := hm_ge hp6 (by rw [hpf]; simp)
  have hu1 : (107 - 1) * sigma 1 (p1 ^ (2 * m.factorization p1)) ≤ 107 * p1 ^ (2 * m.factorization p1) := up_mono hp1 (by decide) h1e.ge
  have hu2 : (109 - 1) * sigma 1 (p2 ^ (2 * m.factorization p2)) ≤ 109 * p2 ^ (2 * m.factorization p2) := up_mono hp2 (by decide) h2e.ge
  have hu3 : (137 - 1) * sigma 1 (p3 ^ (2 * m.factorization p3)) ≤ 137 * p3 ^ (2 * m.factorization p3) := up_mono hp3 (by decide) h3e.ge
  have hu4 : 227 ^ 2 * sigma 1 (p4 ^ (2 * m.factorization p4)) ≤ (227 ^ 2 + 227 + 1) * p4 ^ (2 * m.factorization p4) := by
    rw [hfa4, h4e, sigma_one_apply_prime_pow (by norm_num : Nat.Prime 227)]
    norm_num [Finset.sum_range_succ]
  have hu5 := up_mono (e := m.factorization p5) hp5 (by decide : 1 < 239) h5ge
  have hu6 := up_mono (e := m.factorization p6) hp6 (by decide : 1 < 313) h6ge
  have hU := up_step (up_step (up_step (up_step (up_step hu1 hu2) hu3) hu4) hu5) hu6
  rw [← hmsq, ← hs0] at hU
  have h1p : 107 - 1 < p1 ^ (2 * m.factorization p1) := by
    have he1 := hm_ge hp1 (by rw [hpf]; simp)
    exact lt_of_lt_of_le (by decide) (le_trans h1e.ge (Nat.le_self_pow (by linarith only [he1]) p1))
  have h2p : 109 - 1 ≤ p2 ^ (2 * m.factorization p2) := by
    have he2 := hm_ge hp2 (by rw [hpf]; simp)
    exact le_trans (by decide) (le_trans h2e.ge (Nat.le_self_pow (by linarith only [he2]) p2))
  have h3p : 137 - 1 ≤ p3 ^ (2 * m.factorization p3) := by
    have he3 := hm_ge hp3 (by rw [hpf]; simp)
    exact le_trans (by decide) (le_trans h3e.ge (Nat.le_self_pow (by linarith only [he3]) p3))
  have h4p : 227 ^ 2 ≤ p4 ^ (2 * m.factorization p4) := by rw [hfa4, h4e]
  have h5p : 239 - 1 ≤ p5 ^ (2 * m.factorization p5) := le_trans (by decide) (le_trans h5ge (Nat.le_self_pow (by linarith only [he5]) p5))
  have h6p : 313 - 1 ≤ p6 ^ (2 * m.factorization p6) := le_trans (by decide) (le_trans h6ge (Nat.le_self_pow (by linarith only [he6]) p6))
  have hDm : (107 - 1) * (109 - 1) * (137 - 1) * 227 ^ 2 * (239 - 1) * (313 - 1) < m ^ 2 := by
    rw [hmsq]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le h1p h2p (pow_pos hp2.pos _))
        h3p (pow_pos hp3.pos _)) h4p (pow_pos hp4.pos _)) h5p (pow_pos hp5.pos _))
      h6p (pow_pos hp6.pos _)
  exact elim_upper27 heq hm0 hDm hU (by decide)

set_option maxHeartbeats 2000000 in
theorem result : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro m hodd hc6 hge hp1d hp2d hgt2 hle2 hp3d hgt3 hle3 hm3 hm7 _h841 _h6889 _hs_e
    _hs3 _hs5 _hs7 _hs17 hs19 _hs29 _hs31 _hs41 _hs43 _hs53 _hs67 _h13 _h4 heq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  obtain ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    hp1, hp2, hp3, hp4, hp5, hp6, h1d, h2d, h3d, h4d, h5d, h6d, hpf⟩ :=
    omega6_decompose hm0 hc6
  have hmem_p : ∀ {x : ℕ}, x.Prime → x ∣ m → x ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ) := by
    intro x hxp hxd; rw [← hpf]; exact Nat.mem_primeFactors.mpr ⟨hxp, hxd, hm0⟩
  have hp1_eq : p1 = 107 := by
    have hm1 := hmem_p (by norm_num) hp1d
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
    have hle : p1 ≤ 107 := by rcases hm1 with h | h | h | h | h | h <;> linarith only [h, h12, h23, h34, h45, h56]
    exact le_antisymm hle (hge p1 hp1 h1d)
  have hp2_eq : p2 = 109 := by
    have hm2 := hmem_p (by norm_num) hp2d
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm2
    have hle : p2 ≤ 109 := by rcases hm2 with h | h | h | h | h | h <;> linarith only [h, hp1_eq, h12, h23, h34, h45, h56]
    have hgt : 107 < p2 := by linarith only [hp1_eq, h12]
    by_contra hne
    have h109 : 109 ≤ p2 := by
      by_contra! hlt
      have h108 : p2 = 108 := by omega
      rw [h108] at hp2
      exact absurd hp2 (by norm_num)
    omega
  have hp3_lo : 137 ≤ p3 := hgt2 p3 hp3 h3d (by linarith only [hp2_eq, h23])
  have hp3_hi : p3 ≤ 137 := by
    have hm3' := hmem_p (by norm_num) hp3d
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm3'
    rcases hm3' with h | h | h | h | h | h <;> linarith only [h, hp1_eq, hp2_eq, h12, h23, h34, h45, h56]
  have hp3_eq : p3 = 137 := le_antisymm hp3_hi hp3_lo
  have hp4_lo : 173 ≤ p4 := hgt3 p4 hp4 h4d (by linarith only [hp3_eq, h34])
  have hp4_hi : p4 ≤ 241 := by
    obtain ⟨q, hqp, hqd, hgtq, hqhi⟩ := hle3
    have hqm := hmem_p hqp hqd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with h | h | h | h | h | h <;> linarith only [h, hgtq, hqhi, hp1_eq, hp2_eq, hp3_eq, h12, h23, h34, h45, h56]
  have upper (x y z : ℕ) (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
      (h : 26 * (107 * 109 * 137 * x * y * z) < 27 * ((107-1) * (109-1) * (137-1) * (x-1) * (y-1) * (z-1)))
      (h4 : x ≤ p4) (h5 : y ≤ p5) (h6 : z ≤ p6) : False :=
    elim_upper_m6 (q1 := 107) (q2 := 109) (q3 := 137) hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) hx hy hz hp1_eq.ge hp2_eq.ge hp3_eq.ge h4 h5 h6 h
  have he1 : 2 ≤ m.factorization p1 := (hp1.pow_dvd_iff_le_factorization hm0).mp (hm7 p1 hp1 h1d (by rw [hp1_eq]; decide))
  have he2 : 2 ≤ m.factorization p2 := (hp2.pow_dvd_iff_le_factorization hm0).mp (hm3 p2 hp2 h2d (by rw [hp2_eq]))
  have he3 : 2 ≤ m.factorization p3 := (hp3.pow_dvd_iff_le_factorization hm0).mp (hm7 p3 hp3 h3d (by rw [hp3_eq]; decide))
  have high {p : ℕ} (hp : p.Prime) (hd : p ∣ m)
      (h : p = 239 ∨ p % 3 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) : 2 ≤ m.factorization p := by
    rcases h with rfl | h
    · have pos := (hp.dvd_iff_one_le_factorization hm0).mp hd
      by_contra! hlt
      have h1 : m.factorization 239 = 1 := by omega
      apply hs19
      apply dvd_sigma_of_factorization_eq hm0 hp h1
      rw [sigma_one_apply_prime_pow hp]
      norm_num [Finset.sum_range_succ]
    apply (hp.pow_dvd_iff_le_factorization hm0).mp
    exact h.elim (hm3 p hp hd) (hm7 p hp hd)
  have lower (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
      (h : 27 * (107^4 * 109^4 * 137^4 * x^2 * y^2 * z^2) ≤ 26 *
        ((107^4+107^3+107^2+107+1) * (109^4+109^3+109^2+109+1) * (137^4+137^3+137^2+137+1) * (x^2+x+1) * (y^2+y+1) * (z^2+z+1)))
      (h4 : p4 ≤ x) (h5 : p5 ≤ y) (h6 : p6 ≤ z) : False := by
    have pos {p : ℕ} (hp : p.Prime) (hd : p ∣ m) := (hp.dvd_iff_one_le_factorization hm0).mp hd
    exact close_lo_m6 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) (by positivity) (by positivity) (by positivity)
      (show (107^4+107^3+107^2+107+1) * p1 ^ (2 * m.factorization p1) ≤ 107^4 * sigma 1 (p1 ^ (2 * m.factorization p1)) by simpa only [hp1_eq] using lo_of_ge_2 hp1 he1)
      (show (109^4+109^3+109^2+109+1) * p2 ^ (2 * m.factorization p2) ≤ 109^4 * sigma 1 (p2 ^ (2 * m.factorization p2)) by simpa only [hp2_eq] using lo_of_ge_2 hp2 he2)
      (show (137^4+137^3+137^2+137+1) * p3 ^ (2 * m.factorization p3) ≤ 137^4 * sigma 1 (p3 ^ (2 * m.factorization p3)) by simpa only [hp3_eq] using lo_of_ge_2 hp3 he3)
      (lo_mono hp4 (pos hp4 h4d) h4) (lo_mono hp5 (pos hp5 h5d) h5) (lo_mono hp6 (pos hp6 h6d) h6) h
  have strict4 (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
      (r4 : x = 239 ∨ x % 3 = 1 ∨ x % 7 = 2 ∨ x % 7 = 4)
      (h : 27 * (107^4 * 109^4 * 137^4 * x^4 * y^2 * z^2) ≤ 26 *
        ((107^4+107^3+107^2+107+1) * (109^4+109^3+109^2+109+1) * (137^4+137^3+137^2+137+1) * (x^4+x^3+x^2+x+1) * (y^2+y+1) * (z^2+z+1)))
      (h4 : p4 = x) (h5 : p5 ≤ y) (h6 : p6 ≤ z) : False := by
    have pos {p : ℕ} (hp : p.Prime) (hd : p ∣ m) := (hp.dvd_iff_one_le_factorization hm0).mp hd
    have he4 := high hp4 h4d (by rw [h4]; exact r4)
    exact close_lo_m6 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) (by positivity) (by positivity) (by positivity)
      (show (107^4+107^3+107^2+107+1) * p1 ^ (2 * m.factorization p1) ≤ 107^4 * sigma 1 (p1 ^ (2 * m.factorization p1)) by simpa only [hp1_eq] using lo_of_ge_2 hp1 he1)
      (show (109^4+109^3+109^2+109+1) * p2 ^ (2 * m.factorization p2) ≤ 109^4 * sigma 1 (p2 ^ (2 * m.factorization p2)) by simpa only [hp2_eq] using lo_of_ge_2 hp2 he2)
      (show (137^4+137^3+137^2+137+1) * p3 ^ (2 * m.factorization p3) ≤ 137^4 * sigma 1 (p3 ^ (2 * m.factorization p3)) by simpa only [hp3_eq] using lo_of_ge_2 hp3 he3)
      (show (x^4+x^3+x^2+x+1) * p4 ^ (2 * m.factorization p4) ≤ x^4 * sigma 1 (p4 ^ (2 * m.factorization p4)) by simpa only [h4] using lo_of_ge_2 hp4 he4)
      (lo_mono hp5 (pos hp5 h5d) h5) (lo_mono hp6 (pos hp6 h6d) h6) h
  have strict5 (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
      (r5 : y = 239 ∨ y % 3 = 1 ∨ y % 7 = 2 ∨ y % 7 = 4)
      (h : 27 * (107^4 * 109^4 * 137^4 * x^2 * y^4 * z^2) ≤ 26 *
        ((107^4+107^3+107^2+107+1) * (109^4+109^3+109^2+109+1) * (137^4+137^3+137^2+137+1) * (x^2+x+1) * (y^4+y^3+y^2+y+1) * (z^2+z+1)))
      (h4 : p4 ≤ x) (h5 : p5 = y) (h6 : p6 ≤ z) : False := by
    have pos {p : ℕ} (hp : p.Prime) (hd : p ∣ m) := (hp.dvd_iff_one_le_factorization hm0).mp hd
    have he5 := high hp5 h5d (by rw [h5]; exact r5)
    exact close_lo_m6 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) (by positivity) (by positivity) (by positivity)
      (show (107^4+107^3+107^2+107+1) * p1 ^ (2 * m.factorization p1) ≤ 107^4 * sigma 1 (p1 ^ (2 * m.factorization p1)) by simpa only [hp1_eq] using lo_of_ge_2 hp1 he1)
      (show (109^4+109^3+109^2+109+1) * p2 ^ (2 * m.factorization p2) ≤ 109^4 * sigma 1 (p2 ^ (2 * m.factorization p2)) by simpa only [hp2_eq] using lo_of_ge_2 hp2 he2)
      (show (137^4+137^3+137^2+137+1) * p3 ^ (2 * m.factorization p3) ≤ 137^4 * sigma 1 (p3 ^ (2 * m.factorization p3)) by simpa only [hp3_eq] using lo_of_ge_2 hp3 he3)
      (lo_mono hp4 (pos hp4 h4d) h4)
      (show (y^4+y^3+y^2+y+1) * p5 ^ (2 * m.factorization p5) ≤ y^4 * sigma 1 (p5 ^ (2 * m.factorization p5)) by simpa only [h5] using lo_of_ge_2 hp5 he5)
      (lo_mono hp6 (pos hp6 h6d) h6) h
  have strict456_227 (he4 : 2 ≤ m.factorization p4) (he5 : 2 ≤ m.factorization p5) (he6 : 2 ≤ m.factorization p6)
      (h4 : p4 = 227) (h5 : p5 = 239) (h6 : p6 = 313) : False :=
    close_lo_m6 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (show (107^4+107^3+107^2+107+1) * p1 ^ (2 * m.factorization p1) ≤ 107^4 * sigma 1 (p1 ^ (2 * m.factorization p1)) by simpa only [hp1_eq] using lo_of_ge_2 hp1 he1)
      (show (109^4+109^3+109^2+109+1) * p2 ^ (2 * m.factorization p2) ≤ 109^4 * sigma 1 (p2 ^ (2 * m.factorization p2)) by simpa only [hp2_eq] using lo_of_ge_2 hp2 he2)
      (show (137^4+137^3+137^2+137+1) * p3 ^ (2 * m.factorization p3) ≤ 137^4 * sigma 1 (p3 ^ (2 * m.factorization p3)) by simpa only [hp3_eq] using lo_of_ge_2 hp3 he3)
      (show (227^4+227^3+227^2+227+1) * p4 ^ (2 * m.factorization p4) ≤ 227^4 * sigma 1 (p4 ^ (2 * m.factorization p4)) by simpa only [h4] using lo_of_ge_2 hp4 he4)
      (show (239^4+239^3+239^2+239+1) * p5 ^ (2 * m.factorization p5) ≤ 239^4 * sigma 1 (p5 ^ (2 * m.factorization p5)) by simpa only [h5] using lo_of_ge_2 hp5 he5)
      (show (313^4+313^3+313^2+313+1) * p6 ^ (2 * m.factorization p6) ≤ 313^4 * sigma 1 (p6 ^ (2 * m.factorization p6)) by simpa only [h6] using lo_of_ge_2 hp6 he6)
      (by decide)
  have gap173 {q : ℕ} (hq : q.Prime) (lt : 173 < q) : 179 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap179 {q : ℕ} (hq : q.Prime) (lt : 179 < q) : 181 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap181 {q : ℕ} (hq : q.Prime) (lt : 181 < q) : 191 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap191 {q : ℕ} (hq : q.Prime) (lt : 191 < q) : 193 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap193 {q : ℕ} (hq : q.Prime) (lt : 193 < q) : 197 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap197 {q : ℕ} (hq : q.Prime) (lt : 197 < q) : 199 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap199 {q : ℕ} (hq : q.Prime) (lt : 199 < q) : 211 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap211 {q : ℕ} (hq : q.Prime) (lt : 211 < q) : 223 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap223 {q : ℕ} (hq : q.Prime) (lt : 223 < q) : 227 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap227 {q : ℕ} (hq : q.Prime) (lt : 227 < q) : 229 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap229 {q : ℕ} (hq : q.Prime) (lt : 229 < q) : 233 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap233 {q : ℕ} (hq : q.Prime) (lt : 233 < q) : 239 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap239 {q : ℕ} (hq : q.Prime) (lt : 239 < q) : 241 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap241 {q : ℕ} (hq : q.Prime) (lt : 241 < q) : 251 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap251 {q : ℕ} (hq : q.Prime) (lt : 251 < q) : 257 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap257 {q : ℕ} (hq : q.Prime) (lt : 257 < q) : 263 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap263 {q : ℕ} (hq : q.Prime) (lt : 263 < q) : 269 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap269 {q : ℕ} (hq : q.Prime) (lt : 269 < q) : 271 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap271 {q : ℕ} (hq : q.Prime) (lt : 271 < q) : 277 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap277 {q : ℕ} (hq : q.Prime) (lt : 277 < q) : 281 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap281 {q : ℕ} (hq : q.Prime) (lt : 281 < q) : 283 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap283 {q : ℕ} (hq : q.Prime) (lt : 283 < q) : 293 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap293 {q : ℕ} (hq : q.Prime) (lt : 293 < q) : 307 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap307 {q : ℕ} (hq : q.Prime) (lt : 307 < q) : 311 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap311 {q : ℕ} (hq : q.Prime) (lt : 311 < q) : 313 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap313 {q : ℕ} (hq : q.Prime) (lt : 313 < q) : 317 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap317 {q : ℕ} (hq : q.Prime) (lt : 317 < q) : 331 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap331 {q : ℕ} (hq : q.Prime) (lt : 331 < q) : 337 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap337 {q : ℕ} (hq : q.Prime) (lt : 337 < q) : 347 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap347 {q : ℕ} (hq : q.Prime) (lt : 347 < q) : 349 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap349 {q : ℕ} (hq : q.Prime) (lt : 349 < q) : 353 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap353 {q : ℕ} (hq : q.Prime) (lt : 353 < q) : 359 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap359 {q : ℕ} (hq : q.Prime) (lt : 359 < q) : 367 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap367 {q : ℕ} (hq : q.Prime) (lt : 367 < q) : 373 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap373 {q : ℕ} (hq : q.Prime) (lt : 373 < q) : 379 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap379 {q : ℕ} (hq : q.Prime) (lt : 379 < q) : 383 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap383 {q : ℕ} (hq : q.Prime) (lt : 383 < q) : 389 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap389 {q : ℕ} (hq : q.Prime) (lt : 389 < q) : 397 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap397 {q : ℕ} (hq : q.Prime) (lt : 397 < q) : 401 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap401 {q : ℕ} (hq : q.Prime) (lt : 401 < q) : 409 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap409 {q : ℕ} (hq : q.Prime) (lt : 409 < q) : 419 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap421 {q : ℕ} (hq : q.Prime) (lt : 421 < q) : 431 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap431 {q : ℕ} (hq : q.Prime) (lt : 431 < q) : 433 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap433 {q : ℕ} (hq : q.Prime) (lt : 433 < q) : 439 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap439 {q : ℕ} (hq : q.Prime) (lt : 439 < q) : 443 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap443 {q : ℕ} (hq : q.Prime) (lt : 443 < q) : 449 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap449 {q : ℕ} (hq : q.Prime) (lt : 449 < q) : 457 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap457 {q : ℕ} (hq : q.Prime) (lt : 457 < q) : 461 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap467 {q : ℕ} (hq : q.Prime) (lt : 467 < q) : 479 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap479 {q : ℕ} (hq : q.Prime) (lt : 479 < q) : 487 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap487 {q : ℕ} (hq : q.Prime) (lt : 487 < q) : 491 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap491 {q : ℕ} (hq : q.Prime) (lt : 491 < q) : 499 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap503 {q : ℕ} (hq : q.Prime) (lt : 503 < q) : 509 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap523 {q : ℕ} (hq : q.Prime) (lt : 523 < q) : 541 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap547 {q : ℕ} (hq : q.Prime) (lt : 547 < q) : 557 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap557 {q : ℕ} (hq : q.Prime) (lt : 557 < q) : 563 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap563 {q : ℕ} (hq : q.Prime) (lt : 563 < q) : 569 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap577 {q : ℕ} (hq : q.Prime) (lt : 577 < q) : 587 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap593 {q : ℕ} (hq : q.Prime) (lt : 593 < q) : 599 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap607 {q : ℕ} (hq : q.Prime) (lt : 607 < q) : 613 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap619 {q : ℕ} (hq : q.Prime) (lt : 619 < q) : 631 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap631 {q : ℕ} (hq : q.Prime) (lt : 631 < q) : 641 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap653 {q : ℕ} (hq : q.Prime) (lt : 653 < q) : 659 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap659 {q : ℕ} (hq : q.Prime) (lt : 659 < q) : 661 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap677 {q : ℕ} (hq : q.Prime) (lt : 677 < q) : 683 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap683 {q : ℕ} (hq : q.Prime) (lt : 683 < q) : 691 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap733 {q : ℕ} (hq : q.Prime) (lt : 733 < q) : 739 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap787 {q : ℕ} (hq : q.Prime) (lt : 787 < q) : 797 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap811 {q : ℕ} (hq : q.Prime) (lt : 811 < q) : 821 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap839 {q : ℕ} (hq : q.Prime) (lt : 839 < q) : 853 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap853 {q : ℕ} (hq : q.Prime) (lt : 853 < q) : 857 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap887 {q : ℕ} (hq : q.Prime) (lt : 887 < q) : 907 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap929 {q : ℕ} (hq : q.Prime) (lt : 929 < q) : 937 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap977 {q : ℕ} (hq : q.Prime) (lt : 977 < q) : 983 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap983 {q : ℕ} (hq : q.Prime) (lt : 983 < q) : 991 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap1021 {q : ℕ} (hq : q.Prime) (lt : 1021 < q) : 1031 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap1039 {q : ℕ} (hq : q.Prime) (lt : 1039 < q) : 1049 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap1069 {q : ℕ} (hq : q.Prime) (lt : 1069 < q) : 1087 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap1223 {q : ℕ} (hq : q.Prime) (lt : 1223 < q) : 1229 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap1307 {q : ℕ} (hq : q.Prime) (lt : 1307 < q) : 1319 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap1499 {q : ℕ} (hq : q.Prime) (lt : 1499 < q) : 1511 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap2113 {q : ℕ} (hq : q.Prime) (lt : 2113 < q) : 2129 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap2447 {q : ℕ} (hq : q.Prime) (lt : 2447 < q) : 2459 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  by_cases eq4 : p4 = 173
  · by_cases cut5 : 331 ≤ p5
    · have cut6 := gap331 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 173 331 337 (by decide) (by decide) (by decide) (by decide) eq4.ge cut5 cut6
    have le179 := gap173 hp5 (lt_of_eq_of_lt eq4.symm h45)
    by_cases eq5 : p5 = 179
    · by_cases h6 : p6 ≤ 2447
      · exact strict5 173 179 2447 (by decide) (by decide) (by decide) (by decide) (by decide) eq4.le eq5 h6
      · exact upper 173 179 2459 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap2447 hp6 (lt_of_not_ge h6))
    have gt179 := lt_of_le_of_ne le179 (Ne.symm eq5)
    have le181 := gap179 hp5 gt179
    by_cases eq5 : p5 = 181
    · by_cases h6 : p6 ≤ 2113
      · exact lower 173 181 2113 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 181 2129 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap2113 hp6 (lt_of_not_ge h6))
    have gt181 := lt_of_le_of_ne le181 (Ne.symm eq5)
    have le191 := gap181 hp5 gt181
    by_cases eq5 : p5 = 191
    · by_cases h6 : p6 ≤ 1307
      · exact lower 173 191 1307 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 191 1319 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap1307 hp6 (lt_of_not_ge h6))
    have gt191 := lt_of_le_of_ne le191 (Ne.symm eq5)
    have le193 := gap191 hp5 gt191
    by_cases eq5 : p5 = 193
    · by_cases h6 : p6 ≤ 1223
      · exact lower 173 193 1223 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 193 1229 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap1223 hp6 (lt_of_not_ge h6))
    have gt193 := lt_of_le_of_ne le193 (Ne.symm eq5)
    have le197 := gap193 hp5 gt193
    by_cases eq5 : p5 = 197
    · by_cases h6 : p6 ≤ 1069
      · exact lower 173 197 1069 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 197 1087 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap1069 hp6 (lt_of_not_ge h6))
    have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
    have le199 := gap197 hp5 gt197
    by_cases eq5 : p5 = 199
    · by_cases h6 : p6 ≤ 1021
      · exact lower 173 199 1021 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 199 1031 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap1021 hp6 (lt_of_not_ge h6))
    have gt199 := lt_of_le_of_ne le199 (Ne.symm eq5)
    have le211 := gap199 hp5 gt199
    by_cases eq5 : p5 = 211
    · by_cases h6 : p6 ≤ 787
      · exact lower 173 211 787 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 211 797 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap787 hp6 (lt_of_not_ge h6))
    have gt211 := lt_of_le_of_ne le211 (Ne.symm eq5)
    have le223 := gap211 hp5 gt211
    by_cases eq5 : p5 = 223
    · by_cases h6 : p6 ≤ 659
      · exact lower 173 223 659 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 223 661 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap659 hp6 (lt_of_not_ge h6))
    have gt223 := lt_of_le_of_ne le223 (Ne.symm eq5)
    have le227 := gap223 hp5 gt223
    by_cases eq5 : p5 = 227
    · by_cases h6 : p6 ≤ 619
      · exact lower 173 227 619 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 227 631 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap619 hp6 (lt_of_not_ge h6))
    have gt227 := lt_of_le_of_ne le227 (Ne.symm eq5)
    have le229 := gap227 hp5 gt227
    by_cases eq5 : p5 = 229
    · by_cases h6 : p6 ≤ 607
      · exact lower 173 229 607 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 229 613 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap607 hp6 (lt_of_not_ge h6))
    have gt229 := lt_of_le_of_ne le229 (Ne.symm eq5)
    have le233 := gap229 hp5 gt229
    by_cases eq5 : p5 = 233
    · by_cases h6 : p6 ≤ 577
      · exact lower 173 233 577 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 233 587 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap577 hp6 (lt_of_not_ge h6))
    have gt233 := lt_of_le_of_ne le233 (Ne.symm eq5)
    have le239 := gap233 hp5 gt233
    by_cases eq5 : p5 = 239
    · by_cases h6 : p6 ≤ 547
      · exact lower 173 239 547 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 239 557 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap547 hp6 (lt_of_not_ge h6))
    have gt239 := lt_of_le_of_ne le239 (Ne.symm eq5)
    have le241 := gap239 hp5 gt239
    by_cases eq5 : p5 = 241
    · by_cases h6 : p6 ≤ 523
      · exact lower 173 241 523 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 241 541 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap523 hp6 (lt_of_not_ge h6))
    have gt241 := lt_of_le_of_ne le241 (Ne.symm eq5)
    have le251 := gap241 hp5 gt241
    by_cases eq5 : p5 = 251
    · by_cases h6 : p6 ≤ 491
      · exact lower 173 251 491 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 251 499 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap491 hp6 (lt_of_not_ge h6))
    have gt251 := lt_of_le_of_ne le251 (Ne.symm eq5)
    have le257 := gap251 hp5 gt251
    by_cases eq5 : p5 = 257
    · by_cases h6 : p6 ≤ 467
      · exact lower 173 257 467 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 257 479 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap467 hp6 (lt_of_not_ge h6))
    have gt257 := lt_of_le_of_ne le257 (Ne.symm eq5)
    have le263 := gap257 hp5 gt257
    by_cases eq5 : p5 = 263
    · by_cases h6 : p6 ≤ 449
      · exact lower 173 263 449 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 263 457 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap449 hp6 (lt_of_not_ge h6))
    have gt263 := lt_of_le_of_ne le263 (Ne.symm eq5)
    have le269 := gap263 hp5 gt263
    by_cases eq5 : p5 = 269
    · by_cases h6 : p6 ≤ 433
      · exact lower 173 269 433 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 269 439 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap433 hp6 (lt_of_not_ge h6))
    have gt269 := lt_of_le_of_ne le269 (Ne.symm eq5)
    have le271 := gap269 hp5 gt269
    by_cases eq5 : p5 = 271
    · by_cases h6 : p6 ≤ 431
      · exact lower 173 271 431 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 271 433 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap431 hp6 (lt_of_not_ge h6))
    have gt271 := lt_of_le_of_ne le271 (Ne.symm eq5)
    have le277 := gap271 hp5 gt271
    by_cases eq5 : p5 = 277
    · by_cases h6 : p6 ≤ 409
      · exact lower 173 277 409 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 277 419 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap409 hp6 (lt_of_not_ge h6))
    have gt277 := lt_of_le_of_ne le277 (Ne.symm eq5)
    have le281 := gap277 hp5 gt277
    by_cases eq5 : p5 = 281
    · by_cases h6 : p6 ≤ 409
      · exact lower 173 281 409 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 281 419 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap409 hp6 (lt_of_not_ge h6))
    have gt281 := lt_of_le_of_ne le281 (Ne.symm eq5)
    have le283 := gap281 hp5 gt281
    by_cases eq5 : p5 = 283
    · by_cases h6 : p6 ≤ 401
      · exact lower 173 283 401 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 283 409 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap401 hp6 (lt_of_not_ge h6))
    have gt283 := lt_of_le_of_ne le283 (Ne.symm eq5)
    have le293 := gap283 hp5 gt283
    by_cases eq5 : p5 = 293
    · by_cases h6 : p6 ≤ 383
      · exact lower 173 293 383 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 293 389 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap383 hp6 (lt_of_not_ge h6))
    have gt293 := lt_of_le_of_ne le293 (Ne.symm eq5)
    have le307 := gap293 hp5 gt293
    by_cases eq5 : p5 = 307
    · by_cases h6 : p6 ≤ 359
      · exact lower 173 307 359 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 307 367 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap359 hp6 (lt_of_not_ge h6))
    have gt307 := lt_of_le_of_ne le307 (Ne.symm eq5)
    have le311 := gap307 hp5 gt307
    by_cases eq5 : p5 = 311
    · by_cases h6 : p6 ≤ 353
      · exact lower 173 311 353 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 311 359 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap353 hp6 (lt_of_not_ge h6))
    have gt311 := lt_of_le_of_ne le311 (Ne.symm eq5)
    have le313 := gap311 hp5 gt311
    by_cases eq5 : p5 = 313
    · by_cases h6 : p6 ≤ 353
      · exact lower 173 313 353 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 313 359 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap353 hp6 (lt_of_not_ge h6))
    have gt313 := lt_of_le_of_ne le313 (Ne.symm eq5)
    have le317 := gap313 hp5 gt313
    have eq5 : p5 = 317 := le_antisymm (le_of_not_gt fun h => cut5 (gap317 hp5 h)) le317
    by_cases h6 : p6 ≤ 349
    · exact lower 173 317 349 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
    · exact upper 173 317 353 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap349 hp6 (lt_of_not_ge h6))
  have hp4_lo := gap173 hp4 (lt_of_le_of_ne hp4_lo (Ne.symm eq4))
  by_cases eq4 : p4 = 179
  · by_cases cut5 : 317 ≤ p5
    · have cut6 := gap317 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 179 317 331 (by decide) (by decide) (by decide) (by decide) eq4.ge cut5 cut6
    have le181 := gap179 hp5 (lt_of_eq_of_lt eq4.symm h45)
    by_cases eq5 : p5 = 181
    · by_cases h6 : p6 ≤ 1499
      · exact lower 179 181 1499 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 181 1511 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap1499 hp6 (lt_of_not_ge h6))
    have gt181 := lt_of_le_of_ne le181 (Ne.symm eq5)
    have le191 := gap181 hp5 gt181
    by_cases eq5 : p5 = 191
    · by_cases h6 : p6 ≤ 1039
      · exact lower 179 191 1039 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 191 1049 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap1039 hp6 (lt_of_not_ge h6))
    have gt191 := lt_of_le_of_ne le191 (Ne.symm eq5)
    have le193 := gap191 hp5 gt191
    by_cases eq5 : p5 = 193
    · by_cases h6 : p6 ≤ 983
      · exact lower 179 193 983 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 193 991 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap983 hp6 (lt_of_not_ge h6))
    have gt193 := lt_of_le_of_ne le193 (Ne.symm eq5)
    have le197 := gap193 hp5 gt193
    by_cases eq5 : p5 = 197
    · by_cases h6 : p6 ≤ 887
      · exact lower 179 197 887 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 197 907 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap887 hp6 (lt_of_not_ge h6))
    have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
    have le199 := gap197 hp5 gt197
    by_cases eq5 : p5 = 199
    · by_cases h6 : p6 ≤ 853
      · exact lower 179 199 853 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 199 857 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap853 hp6 (lt_of_not_ge h6))
    have gt199 := lt_of_le_of_ne le199 (Ne.symm eq5)
    have le211 := gap199 hp5 gt199
    by_cases eq5 : p5 = 211
    · by_cases h6 : p6 ≤ 683
      · exact lower 179 211 683 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 211 691 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap683 hp6 (lt_of_not_ge h6))
    have gt211 := lt_of_le_of_ne le211 (Ne.symm eq5)
    have le223 := gap211 hp5 gt211
    by_cases eq5 : p5 = 223
    · by_cases h6 : p6 ≤ 577
      · exact lower 179 223 577 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 223 587 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap577 hp6 (lt_of_not_ge h6))
    have gt223 := lt_of_le_of_ne le223 (Ne.symm eq5)
    have le227 := gap223 hp5 gt223
    by_cases eq5 : p5 = 227
    · by_cases h6 : p6 ≤ 557
      · exact lower 179 227 557 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 227 563 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap557 hp6 (lt_of_not_ge h6))
    have gt227 := lt_of_le_of_ne le227 (Ne.symm eq5)
    have le229 := gap227 hp5 gt227
    by_cases eq5 : p5 = 229
    · by_cases h6 : p6 ≤ 547
      · exact lower 179 229 547 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 229 557 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap547 hp6 (lt_of_not_ge h6))
    have gt229 := lt_of_le_of_ne le229 (Ne.symm eq5)
    have le233 := gap229 hp5 gt229
    by_cases eq5 : p5 = 233
    · by_cases h6 : p6 ≤ 523
      · exact lower 179 233 523 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 233 541 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap523 hp6 (lt_of_not_ge h6))
    have gt233 := lt_of_le_of_ne le233 (Ne.symm eq5)
    have le239 := gap233 hp5 gt233
    by_cases eq5 : p5 = 239
    · by_cases h6 : p6 ≤ 491
      · exact lower 179 239 491 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 239 499 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap491 hp6 (lt_of_not_ge h6))
    have gt239 := lt_of_le_of_ne le239 (Ne.symm eq5)
    have le241 := gap239 hp5 gt239
    by_cases eq5 : p5 = 241
    · by_cases h6 : p6 ≤ 487
      · exact lower 179 241 487 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 241 491 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap487 hp6 (lt_of_not_ge h6))
    have gt241 := lt_of_le_of_ne le241 (Ne.symm eq5)
    have le251 := gap241 hp5 gt241
    by_cases eq5 : p5 = 251
    · by_cases h6 : p6 ≤ 449
      · exact lower 179 251 449 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 251 457 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap449 hp6 (lt_of_not_ge h6))
    have gt251 := lt_of_le_of_ne le251 (Ne.symm eq5)
    have le257 := gap251 hp5 gt251
    by_cases eq5 : p5 = 257
    · by_cases h6 : p6 ≤ 433
      · exact lower 179 257 433 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 257 439 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap433 hp6 (lt_of_not_ge h6))
    have gt257 := lt_of_le_of_ne le257 (Ne.symm eq5)
    have le263 := gap257 hp5 gt257
    by_cases eq5 : p5 = 263
    · by_cases h6 : p6 ≤ 409
      · exact lower 179 263 409 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 263 419 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap409 hp6 (lt_of_not_ge h6))
    have gt263 := lt_of_le_of_ne le263 (Ne.symm eq5)
    have le269 := gap263 hp5 gt263
    by_cases eq5 : p5 = 269
    · by_cases h6 : p6 ≤ 401
      · exact lower 179 269 401 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 269 409 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap401 hp6 (lt_of_not_ge h6))
    have gt269 := lt_of_le_of_ne le269 (Ne.symm eq5)
    have le271 := gap269 hp5 gt269
    by_cases eq5 : p5 = 271
    · by_cases h6 : p6 ≤ 397
      · exact lower 179 271 397 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 271 401 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap397 hp6 (lt_of_not_ge h6))
    have gt271 := lt_of_le_of_ne le271 (Ne.symm eq5)
    have le277 := gap271 hp5 gt271
    by_cases eq5 : p5 = 277
    · by_cases h6 : p6 ≤ 383
      · exact lower 179 277 383 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 277 389 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap383 hp6 (lt_of_not_ge h6))
    have gt277 := lt_of_le_of_ne le277 (Ne.symm eq5)
    have le281 := gap277 hp5 gt277
    by_cases eq5 : p5 = 281
    · by_cases h6 : p6 ≤ 379
      · exact lower 179 281 379 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 281 383 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap379 hp6 (lt_of_not_ge h6))
    have gt281 := lt_of_le_of_ne le281 (Ne.symm eq5)
    have le283 := gap281 hp5 gt281
    by_cases eq5 : p5 = 283
    · by_cases h6 : p6 ≤ 373
      · exact lower 179 283 373 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 283 379 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap373 hp6 (lt_of_not_ge h6))
    have gt283 := lt_of_le_of_ne le283 (Ne.symm eq5)
    have le293 := gap283 hp5 gt283
    by_cases eq5 : p5 = 293
    · by_cases h6 : p6 ≤ 359
      · exact lower 179 293 359 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 293 367 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap359 hp6 (lt_of_not_ge h6))
    have gt293 := lt_of_le_of_ne le293 (Ne.symm eq5)
    have le307 := gap293 hp5 gt293
    by_cases eq5 : p5 = 307
    · by_cases h6 : p6 ≤ 337
      · exact lower 179 307 337 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 307 347 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap337 hp6 (lt_of_not_ge h6))
    have gt307 := lt_of_le_of_ne le307 (Ne.symm eq5)
    have le311 := gap307 hp5 gt307
    by_cases eq5 : p5 = 311
    · by_cases h6 : p6 ≤ 331
      · exact lower 179 311 331 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 311 337 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap331 hp6 (lt_of_not_ge h6))
    have gt311 := lt_of_le_of_ne le311 (Ne.symm eq5)
    have le313 := gap311 hp5 gt311
    have eq5 : p5 = 313 := le_antisymm (le_of_not_gt fun h => cut5 (gap313 hp5 h)) le313
    by_cases h6 : p6 ≤ 331
    · exact lower 179 313 331 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
    · exact upper 179 313 337 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap331 hp6 (lt_of_not_ge h6))
  have hp4_lo := gap179 hp4 (lt_of_le_of_ne hp4_lo (Ne.symm eq4))
  by_cases eq4 : p4 = 181
  · by_cases cut5 : 317 ≤ p5
    · have cut6 := gap317 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 181 317 331 (by decide) (by decide) (by decide) (by decide) eq4.ge cut5 cut6
    have le191 := gap181 hp5 (lt_of_eq_of_lt eq4.symm h45)
    by_cases eq5 : p5 = 191
    · by_cases h6 : p6 ≤ 977
      · exact lower 181 191 977 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 191 983 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap977 hp6 (lt_of_not_ge h6))
    have gt191 := lt_of_le_of_ne le191 (Ne.symm eq5)
    have le193 := gap191 hp5 gt191
    by_cases eq5 : p5 = 193
    · by_cases h6 : p6 ≤ 929
      · exact lower 181 193 929 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 193 937 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap929 hp6 (lt_of_not_ge h6))
    have gt193 := lt_of_le_of_ne le193 (Ne.symm eq5)
    have le197 := gap193 hp5 gt193
    by_cases eq5 : p5 = 197
    · by_cases h6 : p6 ≤ 839
      · exact lower 181 197 839 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 197 853 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap839 hp6 (lt_of_not_ge h6))
    have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
    have le199 := gap197 hp5 gt197
    by_cases eq5 : p5 = 199
    · by_cases h6 : p6 ≤ 811
      · exact lower 181 199 811 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 199 821 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap811 hp6 (lt_of_not_ge h6))
    have gt199 := lt_of_le_of_ne le199 (Ne.symm eq5)
    have le211 := gap199 hp5 gt199
    by_cases eq5 : p5 = 211
    · by_cases h6 : p6 ≤ 659
      · exact lower 181 211 659 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 211 661 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap659 hp6 (lt_of_not_ge h6))
    have gt211 := lt_of_le_of_ne le211 (Ne.symm eq5)
    have le223 := gap211 hp5 gt211
    by_cases eq5 : p5 = 223
    · by_cases h6 : p6 ≤ 563
      · exact lower 181 223 563 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 223 569 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap563 hp6 (lt_of_not_ge h6))
    have gt223 := lt_of_le_of_ne le223 (Ne.symm eq5)
    have le227 := gap223 hp5 gt223
    by_cases eq5 : p5 = 227
    · by_cases h6 : p6 ≤ 523
      · exact lower 181 227 523 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 227 541 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap523 hp6 (lt_of_not_ge h6))
    have gt227 := lt_of_le_of_ne le227 (Ne.symm eq5)
    have le229 := gap227 hp5 gt227
    by_cases eq5 : p5 = 229
    · by_cases h6 : p6 ≤ 523
      · exact lower 181 229 523 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 229 541 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap523 hp6 (lt_of_not_ge h6))
    have gt229 := lt_of_le_of_ne le229 (Ne.symm eq5)
    have le233 := gap229 hp5 gt229
    by_cases eq5 : p5 = 233
    · by_cases h6 : p6 ≤ 503
      · exact lower 181 233 503 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 233 509 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap503 hp6 (lt_of_not_ge h6))
    have gt233 := lt_of_le_of_ne le233 (Ne.symm eq5)
    have le239 := gap233 hp5 gt233
    by_cases eq5 : p5 = 239
    · by_cases h6 : p6 ≤ 479
      · exact lower 181 239 479 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 239 487 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap479 hp6 (lt_of_not_ge h6))
    have gt239 := lt_of_le_of_ne le239 (Ne.symm eq5)
    have le241 := gap239 hp5 gt239
    by_cases eq5 : p5 = 241
    · by_cases h6 : p6 ≤ 467
      · exact lower 181 241 467 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 241 479 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap467 hp6 (lt_of_not_ge h6))
    have gt241 := lt_of_le_of_ne le241 (Ne.symm eq5)
    have le251 := gap241 hp5 gt241
    by_cases eq5 : p5 = 251
    · by_cases h6 : p6 ≤ 439
      · exact lower 181 251 439 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 251 443 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap439 hp6 (lt_of_not_ge h6))
    have gt251 := lt_of_le_of_ne le251 (Ne.symm eq5)
    have le257 := gap251 hp5 gt251
    by_cases eq5 : p5 = 257
    · by_cases h6 : p6 ≤ 421
      · exact lower 181 257 421 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 257 431 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap421 hp6 (lt_of_not_ge h6))
    have gt257 := lt_of_le_of_ne le257 (Ne.symm eq5)
    have le263 := gap257 hp5 gt257
    by_cases eq5 : p5 = 263
    · by_cases h6 : p6 ≤ 401
      · exact lower 181 263 401 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 263 409 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap401 hp6 (lt_of_not_ge h6))
    have gt263 := lt_of_le_of_ne le263 (Ne.symm eq5)
    have le269 := gap263 hp5 gt263
    by_cases eq5 : p5 = 269
    · by_cases h6 : p6 ≤ 389
      · exact lower 181 269 389 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 269 397 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap389 hp6 (lt_of_not_ge h6))
    have gt269 := lt_of_le_of_ne le269 (Ne.symm eq5)
    have le271 := gap269 hp5 gt269
    by_cases eq5 : p5 = 271
    · by_cases h6 : p6 ≤ 389
      · exact lower 181 271 389 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 271 397 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap389 hp6 (lt_of_not_ge h6))
    have gt271 := lt_of_le_of_ne le271 (Ne.symm eq5)
    have le277 := gap271 hp5 gt271
    by_cases eq5 : p5 = 277
    · by_cases h6 : p6 ≤ 373
      · exact lower 181 277 373 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 277 379 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap373 hp6 (lt_of_not_ge h6))
    have gt277 := lt_of_le_of_ne le277 (Ne.symm eq5)
    have le281 := gap277 hp5 gt277
    by_cases eq5 : p5 = 281
    · by_cases h6 : p6 ≤ 367
      · exact lower 181 281 367 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 281 373 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap367 hp6 (lt_of_not_ge h6))
    have gt281 := lt_of_le_of_ne le281 (Ne.symm eq5)
    have le283 := gap281 hp5 gt281
    by_cases eq5 : p5 = 283
    · by_cases h6 : p6 ≤ 367
      · exact lower 181 283 367 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 283 373 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap367 hp6 (lt_of_not_ge h6))
    have gt283 := lt_of_le_of_ne le283 (Ne.symm eq5)
    have le293 := gap283 hp5 gt283
    by_cases eq5 : p5 = 293
    · by_cases h6 : p6 ≤ 349
      · exact lower 181 293 349 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 293 353 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap349 hp6 (lt_of_not_ge h6))
    have gt293 := lt_of_le_of_ne le293 (Ne.symm eq5)
    have le307 := gap293 hp5 gt293
    by_cases eq5 : p5 = 307
    · by_cases h6 : p6 ≤ 331
      · exact lower 181 307 331 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 307 337 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap331 hp6 (lt_of_not_ge h6))
    have gt307 := lt_of_le_of_ne le307 (Ne.symm eq5)
    have le311 := gap307 hp5 gt307
    by_cases eq5 : p5 = 311
    · by_cases h6 : p6 ≤ 317
      · exact lower 181 311 317 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 311 331 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h6))
    have gt311 := lt_of_le_of_ne le311 (Ne.symm eq5)
    have le313 := gap311 hp5 gt311
    have eq5 : p5 = 313 := le_antisymm (le_of_not_gt fun h => cut5 (gap313 hp5 h)) le313
    by_cases h6 : p6 ≤ 317
    · exact lower 181 313 317 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
    · exact upper 181 313 331 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h6))
  have hp4_lo := gap181 hp4 (lt_of_le_of_ne hp4_lo (Ne.symm eq4))
  by_cases eq4 : p4 = 191
  · by_cases cut5 : 307 ≤ p5
    · have cut6 := gap307 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 191 307 311 (by decide) (by decide) (by decide) (by decide) eq4.ge cut5 cut6
    have le193 := gap191 hp5 (lt_of_eq_of_lt eq4.symm h45)
    by_cases eq5 : p5 = 193
    · by_cases h6 : p6 ≤ 733
      · exact lower 191 193 733 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 191 193 739 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap733 hp6 (lt_of_not_ge h6))
    have gt193 := lt_of_le_of_ne le193 (Ne.symm eq5)
    have le197 := gap193 hp5 gt193
    by_cases eq5 : p5 = 197
    · by_cases h6 : p6 ≤ 677
      · exact lower 191 197 677 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 191 197 683 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap677 hp6 (lt_of_not_ge h6))
    have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
    have le199 := gap197 hp5 gt197
    by_cases eq5 : p5 = 199
    · by_cases h6 : p6 ≤ 653
      · exact lower 191 199 653 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 191 199 659 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap653 hp6 (lt_of_not_ge h6))
    have gt199 := lt_of_le_of_ne le199 (Ne.symm eq5)
    have le211 := gap199 hp5 gt199
    by_cases eq5 : p5 = 211
    · by_cases h6 : p6 ≤ 547
      · exact lower 191 211 547 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 191 211 557 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap547 hp6 (lt_of_not_ge h6))
    have gt211 := lt_of_le_of_ne le211 (Ne.symm eq5)
    have le223 := gap211 hp5 gt211
    by_cases eq5 : p5 = 223
    · by_cases h6 : p6 ≤ 479
      · exact lower 191 223 479 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 191 223 487 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap479 hp6 (lt_of_not_ge h6))
    have gt223 := lt_of_le_of_ne le223 (Ne.symm eq5)
    have le227 := gap223 hp5 gt223
    by_cases eq5 : p5 = 227
    · by_cases h6 : p6 ≤ 467
      · exact strict4 191 227 467 (by decide) (by decide) (by decide) (by decide) (by decide) eq4 eq5.le h6
      · exact upper 191 227 479 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap467 hp6 (lt_of_not_ge h6))
    have gt227 := lt_of_le_of_ne le227 (Ne.symm eq5)
    have le229 := gap227 hp5 gt227
    by_cases eq5 : p5 = 229
    · by_cases h6 : p6 ≤ 457
      · exact lower 191 229 457 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 191 229 461 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap457 hp6 (lt_of_not_ge h6))
    have gt229 := lt_of_le_of_ne le229 (Ne.symm eq5)
    have le233 := gap229 hp5 gt229
    by_cases eq5 : p5 = 233
    · by_cases h6 : p6 ≤ 443
      · exact lower 191 233 443 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 191 233 449 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap443 hp6 (lt_of_not_ge h6))
    have gt233 := lt_of_le_of_ne le233 (Ne.symm eq5)
    have le239 := gap233 hp5 gt233
    by_cases eq5 : p5 = 239
    · by_cases h6 : p6 ≤ 421
      · exact lower 191 239 421 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 191 239 431 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap421 hp6 (lt_of_not_ge h6))
    have gt239 := lt_of_le_of_ne le239 (Ne.symm eq5)
    have le241 := gap239 hp5 gt239
    by_cases eq5 : p5 = 241
    · by_cases h6 : p6 ≤ 409
      · exact lower 191 241 409 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 191 241 419 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap409 hp6 (lt_of_not_ge h6))
    have gt241 := lt_of_le_of_ne le241 (Ne.symm eq5)
    have le251 := gap241 hp5 gt241
    by_cases eq5 : p5 = 251
    · by_cases h6 : p6 ≤ 389
      · exact lower 191 251 389 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 191 251 397 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap389 hp6 (lt_of_not_ge h6))
    have gt251 := lt_of_le_of_ne le251 (Ne.symm eq5)
    have le257 := gap251 hp5 gt251
    by_cases eq5 : p5 = 257
    · by_cases h6 : p6 ≤ 373
      · exact lower 191 257 373 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 191 257 379 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap373 hp6 (lt_of_not_ge h6))
    have gt257 := lt_of_le_of_ne le257 (Ne.symm eq5)
    have le263 := gap257 hp5 gt257
    by_cases eq5 : p5 = 263
    · by_cases h6 : p6 ≤ 359
      · exact lower 191 263 359 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 191 263 367 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap359 hp6 (lt_of_not_ge h6))
    have gt263 := lt_of_le_of_ne le263 (Ne.symm eq5)
    have le269 := gap263 hp5 gt263
    by_cases eq5 : p5 = 269
    · by_cases h6 : p6 ≤ 353
      · exact lower 191 269 353 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 191 269 359 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap353 hp6 (lt_of_not_ge h6))
    have gt269 := lt_of_le_of_ne le269 (Ne.symm eq5)
    have le271 := gap269 hp5 gt269
    by_cases eq5 : p5 = 271
    · by_cases h6 : p6 ≤ 349
      · exact lower 191 271 349 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 191 271 353 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap349 hp6 (lt_of_not_ge h6))
    have gt271 := lt_of_le_of_ne le271 (Ne.symm eq5)
    have le277 := gap271 hp5 gt271
    by_cases eq5 : p5 = 277
    · by_cases h6 : p6 ≤ 337
      · exact lower 191 277 337 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 191 277 347 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap337 hp6 (lt_of_not_ge h6))
    have gt277 := lt_of_le_of_ne le277 (Ne.symm eq5)
    have le281 := gap277 hp5 gt277
    by_cases eq5 : p5 = 281
    · by_cases h6 : p6 ≤ 331
      · exact lower 191 281 331 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 191 281 337 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap331 hp6 (lt_of_not_ge h6))
    have gt281 := lt_of_le_of_ne le281 (Ne.symm eq5)
    have le283 := gap281 hp5 gt281
    by_cases eq5 : p5 = 283
    · by_cases h6 : p6 ≤ 331
      · exact lower 191 283 331 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 191 283 337 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap331 hp6 (lt_of_not_ge h6))
    have gt283 := lt_of_le_of_ne le283 (Ne.symm eq5)
    have le293 := gap283 hp5 gt283
    have eq5 : p5 = 293 := le_antisymm (le_of_not_gt fun h => cut5 (gap293 hp5 h)) le293
    by_cases h6 : p6 ≤ 317
    · exact lower 191 293 317 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
    · exact upper 191 293 331 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h6))
  have hp4_lo := gap191 hp4 (lt_of_le_of_ne hp4_lo (Ne.symm eq4))
  by_cases eq4 : p4 = 193
  · by_cases cut5 : 307 ≤ p5
    · have cut6 := gap307 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 193 307 311 (by decide) (by decide) (by decide) (by decide) eq4.ge cut5 cut6
    have le197 := gap193 hp5 (lt_of_eq_of_lt eq4.symm h45)
    by_cases eq5 : p5 = 197
    · by_cases h6 : p6 ≤ 653
      · exact lower 193 197 653 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 193 197 659 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap653 hp6 (lt_of_not_ge h6))
    have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
    have le199 := gap197 hp5 gt197
    by_cases eq5 : p5 = 199
    · by_cases h6 : p6 ≤ 631
      · exact lower 193 199 631 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 193 199 641 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap631 hp6 (lt_of_not_ge h6))
    have gt199 := lt_of_le_of_ne le199 (Ne.symm eq5)
    have le211 := gap199 hp5 gt199
    by_cases eq5 : p5 = 211
    · by_cases h6 : p6 ≤ 523
      · exact lower 193 211 523 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 193 211 541 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap523 hp6 (lt_of_not_ge h6))
    have gt211 := lt_of_le_of_ne le211 (Ne.symm eq5)
    have le223 := gap211 hp5 gt211
    by_cases eq5 : p5 = 223
    · by_cases h6 : p6 ≤ 467
      · exact lower 193 223 467 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 193 223 479 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap467 hp6 (lt_of_not_ge h6))
    have gt223 := lt_of_le_of_ne le223 (Ne.symm eq5)
    have le227 := gap223 hp5 gt223
    by_cases eq5 : p5 = 227
    · by_cases h6 : p6 ≤ 449
      · exact lower 193 227 449 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 193 227 457 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap449 hp6 (lt_of_not_ge h6))
    have gt227 := lt_of_le_of_ne le227 (Ne.symm eq5)
    have le229 := gap227 hp5 gt227
    by_cases eq5 : p5 = 229
    · by_cases h6 : p6 ≤ 443
      · exact lower 193 229 443 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 193 229 449 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap443 hp6 (lt_of_not_ge h6))
    have gt229 := lt_of_le_of_ne le229 (Ne.symm eq5)
    have le233 := gap229 hp5 gt229
    by_cases eq5 : p5 = 233
    · by_cases h6 : p6 ≤ 433
      · exact strict4 193 233 433 (by decide) (by decide) (by decide) (by decide) (by decide) eq4 eq5.le h6
      · exact upper 193 233 439 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap433 hp6 (lt_of_not_ge h6))
    have gt233 := lt_of_le_of_ne le233 (Ne.symm eq5)
    have le239 := gap233 hp5 gt233
    by_cases eq5 : p5 = 239
    · by_cases h6 : p6 ≤ 409
      · exact lower 193 239 409 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 193 239 419 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap409 hp6 (lt_of_not_ge h6))
    have gt239 := lt_of_le_of_ne le239 (Ne.symm eq5)
    have le241 := gap239 hp5 gt239
    by_cases eq5 : p5 = 241
    · by_cases h6 : p6 ≤ 401
      · exact lower 193 241 401 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 193 241 409 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap401 hp6 (lt_of_not_ge h6))
    have gt241 := lt_of_le_of_ne le241 (Ne.symm eq5)
    have le251 := gap241 hp5 gt241
    by_cases eq5 : p5 = 251
    · by_cases h6 : p6 ≤ 379
      · exact lower 193 251 379 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 193 251 383 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap379 hp6 (lt_of_not_ge h6))
    have gt251 := lt_of_le_of_ne le251 (Ne.symm eq5)
    have le257 := gap251 hp5 gt251
    by_cases eq5 : p5 = 257
    · by_cases h6 : p6 ≤ 367
      · exact lower 193 257 367 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 193 257 373 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap367 hp6 (lt_of_not_ge h6))
    have gt257 := lt_of_le_of_ne le257 (Ne.symm eq5)
    have le263 := gap257 hp5 gt257
    by_cases eq5 : p5 = 263
    · by_cases h6 : p6 ≤ 353
      · exact lower 193 263 353 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 193 263 359 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap353 hp6 (lt_of_not_ge h6))
    have gt263 := lt_of_le_of_ne le263 (Ne.symm eq5)
    have le269 := gap263 hp5 gt263
    by_cases eq5 : p5 = 269
    · by_cases h6 : p6 ≤ 337
      · exact lower 193 269 337 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 193 269 347 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap337 hp6 (lt_of_not_ge h6))
    have gt269 := lt_of_le_of_ne le269 (Ne.symm eq5)
    have le271 := gap269 hp5 gt269
    by_cases eq5 : p5 = 271
    · by_cases h6 : p6 ≤ 337
      · exact lower 193 271 337 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 193 271 347 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap337 hp6 (lt_of_not_ge h6))
    have gt271 := lt_of_le_of_ne le271 (Ne.symm eq5)
    have le277 := gap271 hp5 gt271
    by_cases eq5 : p5 = 277
    · by_cases h6 : p6 ≤ 331
      · exact lower 193 277 331 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 193 277 337 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap331 hp6 (lt_of_not_ge h6))
    have gt277 := lt_of_le_of_ne le277 (Ne.symm eq5)
    have le281 := gap277 hp5 gt277
    by_cases eq5 : p5 = 281
    · by_cases h6 : p6 ≤ 317
      · exact lower 193 281 317 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 193 281 331 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h6))
    have gt281 := lt_of_le_of_ne le281 (Ne.symm eq5)
    have le283 := gap281 hp5 gt281
    by_cases eq5 : p5 = 283
    · by_cases h6 : p6 ≤ 317
      · exact lower 193 283 317 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 193 283 331 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h6))
    have gt283 := lt_of_le_of_ne le283 (Ne.symm eq5)
    have le293 := gap283 hp5 gt283
    have eq5 : p5 = 293 := le_antisymm (le_of_not_gt fun h => cut5 (gap293 hp5 h)) le293
    by_cases h6 : p6 ≤ 313
    · exact lower 193 293 313 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
    · exact upper 193 293 317 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap313 hp6 (lt_of_not_ge h6))
  have hp4_lo := gap193 hp4 (lt_of_le_of_ne hp4_lo (Ne.symm eq4))
  by_cases eq4 : p4 = 197
  · by_cases cut5 : 293 ≤ p5
    · have cut6 := gap293 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 197 293 307 (by decide) (by decide) (by decide) (by decide) eq4.ge cut5 cut6
    have le199 := gap197 hp5 (lt_of_eq_of_lt eq4.symm h45)
    by_cases eq5 : p5 = 199
    · by_cases h6 : p6 ≤ 593
      · exact lower 197 199 593 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 197 199 599 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap593 hp6 (lt_of_not_ge h6))
    have gt199 := lt_of_le_of_ne le199 (Ne.symm eq5)
    have le211 := gap199 hp5 gt199
    by_cases eq5 : p5 = 211
    · by_cases h6 : p6 ≤ 503
      · exact lower 197 211 503 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 197 211 509 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap503 hp6 (lt_of_not_ge h6))
    have gt211 := lt_of_le_of_ne le211 (Ne.symm eq5)
    have le223 := gap211 hp5 gt211
    by_cases eq5 : p5 = 223
    · by_cases h6 : p6 ≤ 449
      · exact lower 197 223 449 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 197 223 457 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap449 hp6 (lt_of_not_ge h6))
    have gt223 := lt_of_le_of_ne le223 (Ne.symm eq5)
    have le227 := gap223 hp5 gt223
    by_cases eq5 : p5 = 227
    · by_cases h6 : p6 ≤ 433
      · exact lower 197 227 433 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 197 227 439 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap433 hp6 (lt_of_not_ge h6))
    have gt227 := lt_of_le_of_ne le227 (Ne.symm eq5)
    have le229 := gap227 hp5 gt227
    by_cases eq5 : p5 = 229
    · by_cases h6 : p6 ≤ 421
      · exact lower 197 229 421 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 197 229 431 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap421 hp6 (lt_of_not_ge h6))
    have gt229 := lt_of_le_of_ne le229 (Ne.symm eq5)
    have le233 := gap229 hp5 gt229
    by_cases eq5 : p5 = 233
    · by_cases h6 : p6 ≤ 409
      · exact lower 197 233 409 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 197 233 419 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap409 hp6 (lt_of_not_ge h6))
    have gt233 := lt_of_le_of_ne le233 (Ne.symm eq5)
    have le239 := gap233 hp5 gt233
    by_cases eq5 : p5 = 239
    · by_cases h6 : p6 ≤ 389
      · exact lower 197 239 389 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 197 239 397 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap389 hp6 (lt_of_not_ge h6))
    have gt239 := lt_of_le_of_ne le239 (Ne.symm eq5)
    have le241 := gap239 hp5 gt239
    by_cases eq5 : p5 = 241
    · by_cases h6 : p6 ≤ 389
      · exact lower 197 241 389 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 197 241 397 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap389 hp6 (lt_of_not_ge h6))
    have gt241 := lt_of_le_of_ne le241 (Ne.symm eq5)
    have le251 := gap241 hp5 gt241
    by_cases eq5 : p5 = 251
    · by_cases h6 : p6 ≤ 367
      · exact lower 197 251 367 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 197 251 373 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap367 hp6 (lt_of_not_ge h6))
    have gt251 := lt_of_le_of_ne le251 (Ne.symm eq5)
    have le257 := gap251 hp5 gt251
    by_cases eq5 : p5 = 257
    · by_cases h6 : p6 ≤ 353
      · exact lower 197 257 353 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 197 257 359 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap353 hp6 (lt_of_not_ge h6))
    have gt257 := lt_of_le_of_ne le257 (Ne.symm eq5)
    have le263 := gap257 hp5 gt257
    by_cases eq5 : p5 = 263
    · by_cases h6 : p6 ≤ 337
      · exact lower 197 263 337 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 197 263 347 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap337 hp6 (lt_of_not_ge h6))
    have gt263 := lt_of_le_of_ne le263 (Ne.symm eq5)
    have le269 := gap263 hp5 gt263
    by_cases eq5 : p5 = 269
    · by_cases h6 : p6 ≤ 331
      · exact lower 197 269 331 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 197 269 337 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap331 hp6 (lt_of_not_ge h6))
    have gt269 := lt_of_le_of_ne le269 (Ne.symm eq5)
    have le271 := gap269 hp5 gt269
    by_cases eq5 : p5 = 271
    · by_cases h6 : p6 ≤ 331
      · exact lower 197 271 331 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 197 271 337 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap331 hp6 (lt_of_not_ge h6))
    have gt271 := lt_of_le_of_ne le271 (Ne.symm eq5)
    have le277 := gap271 hp5 gt271
    by_cases eq5 : p5 = 277
    · by_cases h6 : p6 ≤ 317
      · exact lower 197 277 317 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 197 277 331 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h6))
    have gt277 := lt_of_le_of_ne le277 (Ne.symm eq5)
    have le281 := gap277 hp5 gt277
    by_cases eq5 : p5 = 281
    · by_cases h6 : p6 ≤ 317
      · exact lower 197 281 317 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 197 281 331 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h6))
    have gt281 := lt_of_le_of_ne le281 (Ne.symm eq5)
    have le283 := gap281 hp5 gt281
    have eq5 : p5 = 283 := le_antisymm (le_of_not_gt fun h => cut5 (gap283 hp5 h)) le283
    by_cases h6 : p6 ≤ 313
    · exact lower 197 283 313 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
    · exact upper 197 283 317 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap313 hp6 (lt_of_not_ge h6))
  have hp4_lo := gap197 hp4 (lt_of_le_of_ne hp4_lo (Ne.symm eq4))
  by_cases eq4 : p4 = 199
  · by_cases cut5 : 293 ≤ p5
    · have cut6 := gap293 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 199 293 307 (by decide) (by decide) (by decide) (by decide) eq4.ge cut5 cut6
    have le211 := gap199 hp5 (lt_of_eq_of_lt eq4.symm h45)
    by_cases eq5 : p5 = 211
    · by_cases h6 : p6 ≤ 491
      · exact lower 199 211 491 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 199 211 499 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap491 hp6 (lt_of_not_ge h6))
    have gt211 := lt_of_le_of_ne le211 (Ne.symm eq5)
    have le223 := gap211 hp5 gt211
    by_cases eq5 : p5 = 223
    · by_cases h6 : p6 ≤ 439
      · exact lower 199 223 439 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 199 223 443 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap439 hp6 (lt_of_not_ge h6))
    have gt223 := lt_of_le_of_ne le223 (Ne.symm eq5)
    have le227 := gap223 hp5 gt223
    by_cases eq5 : p5 = 227
    · by_cases h6 : p6 ≤ 421
      · exact lower 199 227 421 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 199 227 431 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap421 hp6 (lt_of_not_ge h6))
    have gt227 := lt_of_le_of_ne le227 (Ne.symm eq5)
    have le229 := gap227 hp5 gt227
    by_cases eq5 : p5 = 229
    · by_cases h6 : p6 ≤ 409
      · exact lower 199 229 409 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 199 229 419 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap409 hp6 (lt_of_not_ge h6))
    have gt229 := lt_of_le_of_ne le229 (Ne.symm eq5)
    have le233 := gap229 hp5 gt229
    by_cases eq5 : p5 = 233
    · by_cases h6 : p6 ≤ 401
      · exact lower 199 233 401 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 199 233 409 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap401 hp6 (lt_of_not_ge h6))
    have gt233 := lt_of_le_of_ne le233 (Ne.symm eq5)
    have le239 := gap233 hp5 gt233
    by_cases eq5 : p5 = 239
    · by_cases h6 : p6 ≤ 383
      · exact lower 199 239 383 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 199 239 389 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap383 hp6 (lt_of_not_ge h6))
    have gt239 := lt_of_le_of_ne le239 (Ne.symm eq5)
    have le241 := gap239 hp5 gt239
    by_cases eq5 : p5 = 241
    · by_cases h6 : p6 ≤ 383
      · exact lower 199 241 383 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 199 241 389 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap383 hp6 (lt_of_not_ge h6))
    have gt241 := lt_of_le_of_ne le241 (Ne.symm eq5)
    have le251 := gap241 hp5 gt241
    by_cases eq5 : p5 = 251
    · by_cases h6 : p6 ≤ 359
      · exact lower 199 251 359 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 199 251 367 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap359 hp6 (lt_of_not_ge h6))
    have gt251 := lt_of_le_of_ne le251 (Ne.symm eq5)
    have le257 := gap251 hp5 gt251
    by_cases eq5 : p5 = 257
    · by_cases h6 : p6 ≤ 347
      · exact lower 199 257 347 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 199 257 349 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap347 hp6 (lt_of_not_ge h6))
    have gt257 := lt_of_le_of_ne le257 (Ne.symm eq5)
    have le263 := gap257 hp5 gt257
    by_cases eq5 : p5 = 263
    · by_cases h6 : p6 ≤ 337
      · exact lower 199 263 337 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 199 263 347 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap337 hp6 (lt_of_not_ge h6))
    have gt263 := lt_of_le_of_ne le263 (Ne.symm eq5)
    have le269 := gap263 hp5 gt263
    by_cases eq5 : p5 = 269
    · by_cases h6 : p6 ≤ 317
      · exact lower 199 269 317 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 199 269 331 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h6))
    have gt269 := lt_of_le_of_ne le269 (Ne.symm eq5)
    have le271 := gap269 hp5 gt269
    by_cases eq5 : p5 = 271
    · by_cases h6 : p6 ≤ 317
      · exact lower 199 271 317 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 199 271 331 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h6))
    have gt271 := lt_of_le_of_ne le271 (Ne.symm eq5)
    have le277 := gap271 hp5 gt271
    by_cases eq5 : p5 = 277
    · by_cases h6 : p6 ≤ 317
      · exact lower 199 277 317 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 199 277 331 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h6))
    have gt277 := lt_of_le_of_ne le277 (Ne.symm eq5)
    have le281 := gap277 hp5 gt277
    by_cases eq5 : p5 = 281
    · by_cases h6 : p6 ≤ 311
      · exact lower 199 281 311 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 199 281 313 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap311 hp6 (lt_of_not_ge h6))
    have gt281 := lt_of_le_of_ne le281 (Ne.symm eq5)
    have le283 := gap281 hp5 gt281
    have eq5 : p5 = 283 := le_antisymm (le_of_not_gt fun h => cut5 (gap283 hp5 h)) le283
    by_cases h6 : p6 ≤ 307
    · exact lower 199 283 307 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
    · exact upper 199 283 311 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap307 hp6 (lt_of_not_ge h6))
  have hp4_lo := gap199 hp4 (lt_of_le_of_ne hp4_lo (Ne.symm eq4))
  by_cases eq4 : p4 = 211
  · by_cases cut5 : 283 ≤ p5
    · have cut6 := gap283 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 211 283 293 (by decide) (by decide) (by decide) (by decide) eq4.ge cut5 cut6
    have le223 := gap211 hp5 (lt_of_eq_of_lt eq4.symm h45)
    by_cases eq5 : p5 = 223
    · by_cases h6 : p6 ≤ 389
      · exact lower 211 223 389 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 211 223 397 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap389 hp6 (lt_of_not_ge h6))
    have gt223 := lt_of_le_of_ne le223 (Ne.symm eq5)
    have le227 := gap223 hp5 gt223
    by_cases eq5 : p5 = 227
    · by_cases h6 : p6 ≤ 373
      · exact lower 211 227 373 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 211 227 379 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap373 hp6 (lt_of_not_ge h6))
    have gt227 := lt_of_le_of_ne le227 (Ne.symm eq5)
    have le229 := gap227 hp5 gt227
    by_cases eq5 : p5 = 229
    · by_cases h6 : p6 ≤ 373
      · exact lower 211 229 373 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 211 229 379 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap373 hp6 (lt_of_not_ge h6))
    have gt229 := lt_of_le_of_ne le229 (Ne.symm eq5)
    have le233 := gap229 hp5 gt229
    by_cases eq5 : p5 = 233
    · by_cases h6 : p6 ≤ 359
      · exact lower 211 233 359 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 211 233 367 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap359 hp6 (lt_of_not_ge h6))
    have gt233 := lt_of_le_of_ne le233 (Ne.symm eq5)
    have le239 := gap233 hp5 gt233
    by_cases eq5 : p5 = 239
    · by_cases h6 : p6 ≤ 349
      · exact lower 211 239 349 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 211 239 353 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap349 hp6 (lt_of_not_ge h6))
    have gt239 := lt_of_le_of_ne le239 (Ne.symm eq5)
    have le241 := gap239 hp5 gt239
    by_cases eq5 : p5 = 241
    · by_cases h6 : p6 ≤ 337
      · exact lower 211 241 337 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 211 241 347 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap337 hp6 (lt_of_not_ge h6))
    have gt241 := lt_of_le_of_ne le241 (Ne.symm eq5)
    have le251 := gap241 hp5 gt241
    by_cases eq5 : p5 = 251
    · by_cases h6 : p6 ≤ 317
      · exact lower 211 251 317 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 211 251 331 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h6))
    have gt251 := lt_of_le_of_ne le251 (Ne.symm eq5)
    have le257 := gap251 hp5 gt251
    by_cases eq5 : p5 = 257
    · by_cases h6 : p6 ≤ 317
      · exact lower 211 257 317 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 211 257 331 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h6))
    have gt257 := lt_of_le_of_ne le257 (Ne.symm eq5)
    have le263 := gap257 hp5 gt257
    by_cases eq5 : p5 = 263
    · by_cases h6 : p6 ≤ 307
      · exact lower 211 263 307 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 211 263 311 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap307 hp6 (lt_of_not_ge h6))
    have gt263 := lt_of_le_of_ne le263 (Ne.symm eq5)
    have le269 := gap263 hp5 gt263
    by_cases eq5 : p5 = 269
    · by_cases h6 : p6 ≤ 293
      · exact lower 211 269 293 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 211 269 307 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap293 hp6 (lt_of_not_ge h6))
    have gt269 := lt_of_le_of_ne le269 (Ne.symm eq5)
    have le271 := gap269 hp5 gt269
    by_cases eq5 : p5 = 271
    · by_cases h6 : p6 ≤ 293
      · exact lower 211 271 293 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 211 271 307 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap293 hp6 (lt_of_not_ge h6))
    have gt271 := lt_of_le_of_ne le271 (Ne.symm eq5)
    have le277 := gap271 hp5 gt271
    by_cases eq5 : p5 = 277
    · by_cases h6 : p6 ≤ 283
      · exact lower 211 277 283 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 211 277 293 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap283 hp6 (lt_of_not_ge h6))
    have gt277 := lt_of_le_of_ne le277 (Ne.symm eq5)
    have le281 := gap277 hp5 gt277
    have eq5 : p5 = 281 := le_antisymm (le_of_not_gt fun h => cut5 (gap281 hp5 h)) le281
    by_cases h6 : p6 ≤ 283
    · exact lower 211 281 283 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
    · exact upper 211 281 293 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap283 hp6 (lt_of_not_ge h6))
  have hp4_lo := gap211 hp4 (lt_of_le_of_ne hp4_lo (Ne.symm eq4))
  by_cases eq4 : p4 = 223
  · by_cases cut5 : 271 ≤ p5
    · have cut6 := gap271 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 223 271 277 (by decide) (by decide) (by decide) (by decide) eq4.ge cut5 cut6
    have le227 := gap223 hp5 (lt_of_eq_of_lt eq4.symm h45)
    by_cases eq5 : p5 = 227
    · by_cases h6 : p6 ≤ 337
      · exact lower 223 227 337 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 223 227 347 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap337 hp6 (lt_of_not_ge h6))
    have gt227 := lt_of_le_of_ne le227 (Ne.symm eq5)
    have le229 := gap227 hp5 gt227
    by_cases eq5 : p5 = 229
    · by_cases h6 : p6 ≤ 337
      · exact lower 223 229 337 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 223 229 347 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap337 hp6 (lt_of_not_ge h6))
    have gt229 := lt_of_le_of_ne le229 (Ne.symm eq5)
    have le233 := gap229 hp5 gt229
    by_cases eq5 : p5 = 233
    · by_cases h6 : p6 ≤ 331
      · exact lower 223 233 331 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 223 233 337 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap331 hp6 (lt_of_not_ge h6))
    have gt233 := lt_of_le_of_ne le233 (Ne.symm eq5)
    have le239 := gap233 hp5 gt233
    by_cases eq5 : p5 = 239
    · by_cases h6 : p6 ≤ 317
      · exact lower 223 239 317 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 223 239 331 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h6))
    have gt239 := lt_of_le_of_ne le239 (Ne.symm eq5)
    have le241 := gap239 hp5 gt239
    by_cases eq5 : p5 = 241
    · by_cases h6 : p6 ≤ 317
      · exact lower 223 241 317 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 223 241 331 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h6))
    have gt241 := lt_of_le_of_ne le241 (Ne.symm eq5)
    have le251 := gap241 hp5 gt241
    by_cases eq5 : p5 = 251
    · by_cases h6 : p6 ≤ 293
      · exact lower 223 251 293 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 223 251 307 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap293 hp6 (lt_of_not_ge h6))
    have gt251 := lt_of_le_of_ne le251 (Ne.symm eq5)
    have le257 := gap251 hp5 gt251
    by_cases eq5 : p5 = 257
    · by_cases h6 : p6 ≤ 293
      · exact lower 223 257 293 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 223 257 307 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap293 hp6 (lt_of_not_ge h6))
    have gt257 := lt_of_le_of_ne le257 (Ne.symm eq5)
    have le263 := gap257 hp5 gt257
    by_cases eq5 : p5 = 263
    · by_cases h6 : p6 ≤ 283
      · exact lower 223 263 283 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 223 263 293 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap283 hp6 (lt_of_not_ge h6))
    have gt263 := lt_of_le_of_ne le263 (Ne.symm eq5)
    have le269 := gap263 hp5 gt263
    have eq5 : p5 = 269 := le_antisymm (le_of_not_gt fun h => cut5 (gap269 hp5 h)) le269
    by_cases h6 : p6 ≤ 277
    · exact lower 223 269 277 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
    · exact upper 223 269 281 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap277 hp6 (lt_of_not_ge h6))
  have hp4_lo := gap223 hp4 (lt_of_le_of_ne hp4_lo (Ne.symm eq4))
  by_cases eq4 : p4 = 227
  · by_cases cut5 : 271 ≤ p5
    · have cut6 := gap271 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 227 271 277 (by decide) (by decide) (by decide) (by decide) eq4.ge cut5 cut6
    have le229 := gap227 hp5 (lt_of_eq_of_lt eq4.symm h45)
    by_cases eq5 : p5 = 229
    · by_cases h6 : p6 ≤ 331
      · exact lower 227 229 331 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 227 229 337 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap331 hp6 (lt_of_not_ge h6))
    have gt229 := lt_of_le_of_ne le229 (Ne.symm eq5)
    have le233 := gap229 hp5 gt229
    by_cases eq5 : p5 = 233
    · by_cases h6 : p6 ≤ 317
      · exact lower 227 233 317 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 227 233 331 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h6))
    have gt233 := lt_of_le_of_ne le233 (Ne.symm eq5)
    have le239 := gap233 hp5 gt233
    by_cases eq5 : p5 = 239
    · by_cases h6 : p6 ≤ 313
      · by_cases h6l : p6 ≤ 311
        · exact lower 227 239 311 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6l
        · have h6ge : 313 ≤ p6 := gap311 hp6 (lt_of_not_ge h6l)
          have h6eq : p6 = 313 := le_antisymm h6 h6ge
          have hpos4 := (hp4.dvd_iff_one_le_factorization hm0).mp h4d
          by_cases hfa4 : m.factorization p4 = 1
          · exact elim_upper_e1_p4 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf hp1_eq hp2_eq hp3_eq eq4 hfa4 eq5.ge h6ge
          · have he4 : 2 ≤ m.factorization p4 := by omega
            have he5 := high hp5 h5d (by rw [eq5]; decide)
            have he6 := high hp6 h6d (by rw [h6eq]; decide)
            exact strict456_227 he4 he5 he6 eq4 eq5 h6eq
      · exact upper 227 239 317 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap313 hp6 (lt_of_not_ge h6))
    have gt239 := lt_of_le_of_ne le239 (Ne.symm eq5)
    have le241 := gap239 hp5 gt239
    by_cases eq5 : p5 = 241
    · by_cases h6 : p6 ≤ 307
      · exact lower 227 241 307 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 227 241 311 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap307 hp6 (lt_of_not_ge h6))
    have gt241 := lt_of_le_of_ne le241 (Ne.symm eq5)
    have le251 := gap241 hp5 gt241
    by_cases eq5 : p5 = 251
    · by_cases h6 : p6 ≤ 293
      · exact lower 227 251 293 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 227 251 307 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap293 hp6 (lt_of_not_ge h6))
    have gt251 := lt_of_le_of_ne le251 (Ne.symm eq5)
    have le257 := gap251 hp5 gt251
    by_cases eq5 : p5 = 257
    · by_cases h6 : p6 ≤ 283
      · exact lower 227 257 283 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 227 257 293 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap283 hp6 (lt_of_not_ge h6))
    have gt257 := lt_of_le_of_ne le257 (Ne.symm eq5)
    have le263 := gap257 hp5 gt257
    by_cases eq5 : p5 = 263
    · by_cases h6 : p6 ≤ 277
      · exact lower 227 263 277 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 227 263 281 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap277 hp6 (lt_of_not_ge h6))
    have gt263 := lt_of_le_of_ne le263 (Ne.symm eq5)
    have le269 := gap263 hp5 gt263
    have eq5 : p5 = 269 := le_antisymm (le_of_not_gt fun h => cut5 (gap269 hp5 h)) le269
    by_cases h6 : p6 ≤ 271
    · exact lower 227 269 271 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
    · exact upper 227 269 277 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap271 hp6 (lt_of_not_ge h6))
  have hp4_lo := gap227 hp4 (lt_of_le_of_ne hp4_lo (Ne.symm eq4))
  by_cases eq4 : p4 = 229
  · by_cases cut5 : 269 ≤ p5
    · have cut6 := gap269 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 229 269 271 (by decide) (by decide) (by decide) (by decide) eq4.ge cut5 cut6
    have le233 := gap229 hp5 (lt_of_eq_of_lt eq4.symm h45)
    by_cases eq5 : p5 = 233
    · by_cases h6 : p6 ≤ 317
      · exact lower 229 233 317 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 229 233 331 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h6))
    have gt233 := lt_of_le_of_ne le233 (Ne.symm eq5)
    have le239 := gap233 hp5 gt233
    by_cases eq5 : p5 = 239
    · by_cases h6 : p6 ≤ 307
      · exact lower 229 239 307 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 229 239 311 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap307 hp6 (lt_of_not_ge h6))
    have gt239 := lt_of_le_of_ne le239 (Ne.symm eq5)
    have le241 := gap239 hp5 gt239
    by_cases eq5 : p5 = 241
    · by_cases h6 : p6 ≤ 293
      · exact lower 229 241 293 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 229 241 307 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap293 hp6 (lt_of_not_ge h6))
    have gt241 := lt_of_le_of_ne le241 (Ne.symm eq5)
    have le251 := gap241 hp5 gt241
    by_cases eq5 : p5 = 251
    · by_cases h6 : p6 ≤ 283
      · exact lower 229 251 283 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 229 251 293 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap283 hp6 (lt_of_not_ge h6))
    have gt251 := lt_of_le_of_ne le251 (Ne.symm eq5)
    have le257 := gap251 hp5 gt251
    by_cases eq5 : p5 = 257
    · by_cases h6 : p6 ≤ 283
      · exact lower 229 257 283 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 229 257 293 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap283 hp6 (lt_of_not_ge h6))
    have gt257 := lt_of_le_of_ne le257 (Ne.symm eq5)
    have le263 := gap257 hp5 gt257
    have eq5 : p5 = 263 := le_antisymm (le_of_not_gt fun h => cut5 (gap263 hp5 h)) le263
    by_cases h6 : p6 ≤ 271
    · exact lower 229 263 271 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
    · exact upper 229 263 277 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap271 hp6 (lt_of_not_ge h6))
  have hp4_lo := gap229 hp4 (lt_of_le_of_ne hp4_lo (Ne.symm eq4))
  by_cases eq4 : p4 = 233
  · by_cases cut5 : 269 ≤ p5
    · have cut6 := gap269 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 233 269 271 (by decide) (by decide) (by decide) (by decide) eq4.ge cut5 cut6
    have le239 := gap233 hp5 (lt_of_eq_of_lt eq4.symm h45)
    by_cases eq5 : p5 = 239
    · by_cases h6 : p6 ≤ 293
      · exact lower 233 239 293 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 233 239 307 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap293 hp6 (lt_of_not_ge h6))
    have gt239 := lt_of_le_of_ne le239 (Ne.symm eq5)
    have le241 := gap239 hp5 gt239
    by_cases eq5 : p5 = 241
    · by_cases h6 : p6 ≤ 293
      · exact lower 233 241 293 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 233 241 307 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap293 hp6 (lt_of_not_ge h6))
    have gt241 := lt_of_le_of_ne le241 (Ne.symm eq5)
    have le251 := gap241 hp5 gt241
    by_cases eq5 : p5 = 251
    · by_cases h6 : p6 ≤ 283
      · exact lower 233 251 283 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 233 251 293 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap283 hp6 (lt_of_not_ge h6))
    have gt251 := lt_of_le_of_ne le251 (Ne.symm eq5)
    have le257 := gap251 hp5 gt251
    by_cases eq5 : p5 = 257
    · by_cases h6 : p6 ≤ 277
      · exact lower 233 257 277 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 233 257 281 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap277 hp6 (lt_of_not_ge h6))
    have gt257 := lt_of_le_of_ne le257 (Ne.symm eq5)
    have le263 := gap257 hp5 gt257
    have eq5 : p5 = 263 := le_antisymm (le_of_not_gt fun h => cut5 (gap263 hp5 h)) le263
    by_cases h6 : p6 ≤ 269
    · exact lower 233 263 269 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
    · exact upper 233 263 271 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap269 hp6 (lt_of_not_ge h6))
  have hp4_lo := gap233 hp4 (lt_of_le_of_ne hp4_lo (Ne.symm eq4))
  by_cases eq4 : p4 = 239
  · by_cases cut5 : 263 ≤ p5
    · have cut6 := gap263 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 239 263 269 (by decide) (by decide) (by decide) (by decide) eq4.ge cut5 cut6
    have le241 := gap239 hp5 (lt_of_eq_of_lt eq4.symm h45)
    by_cases eq5 : p5 = 241
    · by_cases h6 : p6 ≤ 283
      · exact lower 239 241 283 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 239 241 293 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap283 hp6 (lt_of_not_ge h6))
    have gt241 := lt_of_le_of_ne le241 (Ne.symm eq5)
    have le251 := gap241 hp5 gt241
    by_cases eq5 : p5 = 251
    · by_cases h6 : p6 ≤ 271
      · exact lower 239 251 271 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 239 251 277 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap271 hp6 (lt_of_not_ge h6))
    have gt251 := lt_of_le_of_ne le251 (Ne.symm eq5)
    have le257 := gap251 hp5 gt251
    have eq5 : p5 = 257 := le_antisymm (le_of_not_gt fun h => cut5 (gap257 hp5 h)) le257
    by_cases h6 : p6 ≤ 269
    · exact lower 239 257 269 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
    · exact upper 239 257 271 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap269 hp6 (lt_of_not_ge h6))
  have hp4_lo := gap239 hp4 (lt_of_le_of_ne hp4_lo (Ne.symm eq4))
  have eq4 : p4 = 241 := le_antisymm hp4_hi hp4_lo
  by_cases cut5 : 263 ≤ p5
  · have cut6 := gap263 hp6 (lt_of_le_of_lt cut5 h56)
    exact upper 241 263 269 (by decide) (by decide) (by decide) (by decide) eq4.ge cut5 cut6
  have le251 := gap241 hp5 (lt_of_eq_of_lt eq4.symm h45)
  by_cases eq5 : p5 = 251
  · by_cases h6 : p6 ≤ 271
    · exact lower 241 251 271 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
    · exact upper 241 251 277 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap271 hp6 (lt_of_not_ge h6))
  have gt251 := lt_of_le_of_ne le251 (Ne.symm eq5)
  have le257 := gap251 hp5 gt251
  have eq5 : p5 = 257 := le_antisymm (le_of_not_gt fun h => cut5 (gap257 hp5 h)) le257
  by_cases h6 : p6 ≤ 263
  · exact lower 241 257 263 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
  · exact upper 241 257 269 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap263 hp6 (lt_of_not_ge h6))

end Child1

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 :=
  OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.main Child0.result Child1.result
