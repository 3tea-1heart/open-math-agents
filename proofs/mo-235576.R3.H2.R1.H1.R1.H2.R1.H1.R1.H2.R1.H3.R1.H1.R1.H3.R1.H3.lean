import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
import Mathlib

/-!
# Splitting `113 ≤ p1 ≤ 127` in `ω(m) = 6`

Reduction of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3`:
1. `H1`: `p1 = 113, p2 = 127`
2. `H2`: `p1 = 113, 131 ≤ p2`
3. `H3`: `p1 = 127`
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1

open ArithmeticFunction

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


private lemma g_113_127 {q : ℕ} (hq : q.Prime) : q ≤ 113 ∨ 127 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_127_131 {q : ℕ} (hq : q.Prime) : q ≤ 127 ∨ 131 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

/-- Subcase `p1 = 113, p2 = 127` in `ω(m) = 6`. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 6 →
    (∀ p : ℕ, p.Prime → p ∣ m → 113 ≤ p) →
    113 ∣ m →
    127 ∣ m →
    (∀ p : ℕ, p.Prime → p ∣ m → 113 < p → 127 ≤ p) →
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

/-- Subcase `p1 = 113, 131 ≤ p2` in `ω(m) = 6`. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 6 →
    (∀ p : ℕ, p.Prime → p ∣ m → 113 ≤ p) →
    113 ∣ m →
    (∀ p : ℕ, p.Prime → p ∣ m → 113 < p → 131 ≤ p) →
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

/-- Subcase `p1 = 127` in `ω(m) = 6`. -/
def H3 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 6 →
    (∀ p : ℕ, p.Prime → p ∣ m → 127 ≤ p) →
    127 ∣ m →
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

theorem main : H1 → H2 → H3 → OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro h1 h2 h3 m hodd hc6 hge hle hm3 hm7 h841 h6889 hs_e
    hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  obtain ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    hp1, hp2, hp3, hp4, hp5, hp6, h1d, h2d, h3d, h4d, h5d, h6d, hpf⟩ :=
    omega6_decompose hm0 hc6
  have hp1_lo : 113 ≤ p1 := hge p1 hp1 h1d
  have hp1_hi : p1 ≤ 127 := by
    obtain ⟨q, hqp, hqd, hqhi⟩ := hle
    have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩
    rw [hpf] at hqm; simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith only [h12, h23, h34, h45, h56, hqhi]
  by_cases hp1_eq : p1 = 113
  · subst hp1_eq
    have hp2_ge : 127 ≤ p2 := (g_113_127 hp2).resolve_left (not_le_of_gt h12)
    have hge_p2 : ∀ lo : ℕ, lo ≤ p2 → ∀ q : ℕ, q.Prime → q ∣ m → 113 < q → lo ≤ q := by
      intro lo hlo q hqp hqd hgt
      have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩
      rw [hpf] at hqm; simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
      rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith only [hgt, hlo, h23, h34, h45, h56]
    by_cases hp2_eq : p2 = 127
    · subst hp2_eq
      exact h1 m hodd hc6 hge h1d h2d (hge_p2 127 hp2_ge)
        hm3 hm7 h841 h6889 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
    · have hp2_gt : 131 ≤ p2 := (g_127_131 hp2).resolve_left (not_le_of_gt (lt_of_le_of_ne hp2_ge (Ne.symm hp2_eq)))
      exact h2 m hodd hc6 hge h1d (hge_p2 131 hp2_gt)
        hm3 hm7 h841 h6889 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
  · have hp1_ge : 127 ≤ p1 := (g_113_127 hp1).resolve_left (not_le_of_gt (lt_of_le_of_ne hp1_lo (Ne.symm hp1_eq)))
    have hp1_eq2 : p1 = 127 := le_antisymm hp1_hi hp1_ge
    subst hp1_eq2
    exact h3 m hodd hc6 (fun q hqp hqd => by
      have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩
      rw [hpf] at hqm; simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
      rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith only [h12, h23, h34, h45, h56])
      h1d hm3 hm7 h841 h6889 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1

namespace Child0

open ArithmeticFunction

private abbrev B : ℕ := 1000000000000

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma zmul_step {q a b c : ℕ} (h : (a * b) % q = c) :
    (a : ZMod q) * (b : ZMod q) = (c : ZMod q) := by
  calc ((a : ZMod q) * (b : ZMod q)) = (((a * b : ℕ) : ZMod q)) := by push_cast; rfl
    _ = (((((a * b) % q : ℕ) : ZMod q))) := (ZMod.natCast_mod (a * b) q).symm
    _ = (c : ZMod q) := by rw [h]

private lemma euler_bad_991 : (3 : ZMod 991) ^ ((991 - 1) / 2) ≠ 1 := by
  have : NeZero 991 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 991) ^ 2 = (9 : ZMod 991) := by
    rw [sq]; exact zmul_step (by decide : (3 * 3) % 991 = 9)
  have p_4 : (3 : ZMod 991) ^ 4 = (81 : ZMod 991) := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, p_2]
    exact zmul_step (by decide : (9 * 9) % 991 = 81)
  have p_8 : (3 : ZMod 991) ^ 8 = (615 : ZMod 991) := by
    rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, p_4]
    exact zmul_step (by decide : (81 * 81) % 991 = 615)
  have p_16 : (3 : ZMod 991) ^ 16 = (654 : ZMod 991) := by
    rw [show (16 : ℕ) = 8 + 8 by rfl, pow_add, p_8]
    exact zmul_step (by decide : (615 * 615) % 991 = 654)
  have p_32 : (3 : ZMod 991) ^ 32 = (595 : ZMod 991) := by
    rw [show (32 : ℕ) = 16 + 16 by rfl, pow_add, p_16]
    exact zmul_step (by decide : (654 * 654) % 991 = 595)
  have p_64 : (3 : ZMod 991) ^ 64 = (238 : ZMod 991) := by
    rw [show (64 : ℕ) = 32 + 32 by rfl, pow_add, p_32]
    exact zmul_step (by decide : (595 * 595) % 991 = 238)
  have p_128 : (3 : ZMod 991) ^ 128 = (157 : ZMod 991) := by
    rw [show (128 : ℕ) = 64 + 64 by rfl, pow_add, p_64]
    exact zmul_step (by decide : (238 * 238) % 991 = 157)
  have p_256 : (3 : ZMod 991) ^ 256 = (865 : ZMod 991) := by
    rw [show (256 : ℕ) = 128 + 128 by rfl, pow_add, p_128]
    exact zmul_step (by decide : (157 * 157) % 991 = 865)
  have hval : (3 : ZMod 991) ^ ((991 - 1) / 2) = (990 : ZMod 991) := by
    have hexp : (991 - 1) / 2 = 1 + 2 + 4 + 8 + 32 + 64 + 128 + 256 := by decide
    rw [hexp, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add,
      pow_one, p_2, p_4, p_8, p_32, p_64, p_128, p_256]
    rw [show (3 : ZMod 991) * (9 : ZMod 991) = (27 : ZMod 991) from
      zmul_step (by decide : (3 * 9) % 991 = 27)]
    rw [show (27 : ZMod 991) * (81 : ZMod 991) = (205 : ZMod 991) from
      zmul_step (by decide : (27 * 81) % 991 = 205)]
    rw [show (205 : ZMod 991) * (615 : ZMod 991) = (218 : ZMod 991) from
      zmul_step (by decide : (205 * 615) % 991 = 218)]
    rw [show (218 : ZMod 991) * (595 : ZMod 991) = (880 : ZMod 991) from
      zmul_step (by decide : (218 * 595) % 991 = 880)]
    rw [show (880 : ZMod 991) * (238 : ZMod 991) = (339 : ZMod 991) from
      zmul_step (by decide : (880 * 238) % 991 = 339)]
    rw [show (339 : ZMod 991) * (157 : ZMod 991) = (700 : ZMod 991) from
      zmul_step (by decide : (339 * 157) % 991 = 700)]
    exact zmul_step (by decide : (700 * 865) % 991 = 990)
  intro h
  rw [hval] at h
  change ((990 : ℕ) : ZMod 991) = ((1 : ℕ) : ZMod 991) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma mul_sub_one_sigma_prime_pow (p k : ℕ) (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ k) = p ^ (k + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction k with
  | zero =>
    simp only [Nat.reduceAdd, Finset.sum_range_one, pow_zero, mul_one, pow_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hp1 : 1 ≤ p := hp.one_le
    have hpk : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
    have hpk2 : 1 ≤ p ^ (k + 2) := Nat.one_le_pow _ _ hp.pos
    zify [hp1, hpk, hpk2]
    ring

private lemma sigma_prime_pow_val (p k v : ℕ) (hp : p.Prime)
    (hv : (p - 1) * v = p ^ (k + 1) - 1) : sigma 1 (p ^ k) = v := by
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  exact Nat.eq_of_mul_eq_mul_left hpos ((mul_sub_one_sigma_prime_pow p k hp).trans hv.symm)

private lemma sigma_prime_pow_mul_sub_lt (p k : ℕ) (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ k) < p * p ^ k := by
  rw [mul_sub_one_sigma_prime_pow p k hp, pow_succ']
  have hpos : 0 < p * p ^ k := Nat.mul_pos hp.pos (pow_pos hp.pos k)
  omega

private lemma sigma_prime_pow_mul_sub_le (p k : ℕ) (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ k) ≤ p * p ^ k :=
  (sigma_prime_pow_mul_sub_lt p k hp).le

private lemma up_mono {p e M : ℕ} (hp : p.Prime) (hM1 : 1 < M) (hMp : M ≤ p) :
    (M - 1) * sigma 1 (p ^ (2 * e)) ≤ M * p ^ (2 * e) := by
  have hsub : (M - 1) * p ≤ M * (p - 1) := by
    zify [le_of_lt hM1, le_of_lt (lt_of_lt_of_le hM1 hMp)]; linarith
  have hsig := sigma_prime_pow_mul_sub_le p (2 * e) hp
  have hMpos : 0 < p - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le hM1 hMp)
  have hmul : (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1) ≤ M * p ^ (2 * e) * (p - 1) := by
    calc (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1)
        = (M - 1) * ((p - 1) * sigma 1 (p ^ (2 * e))) := by ring
      _ ≤ (M - 1) * (p * p ^ (2 * e)) := Nat.mul_le_mul_left _ hsig
      _ = ((M - 1) * p) * p ^ (2 * e) := by ring
      _ ≤ (M * (p - 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hsub
      _ = M * p ^ (2 * e) * (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hMpos

private lemma sigma_prime_pow_mono (p a b : ℕ) (hp : p.Prime) (hab : a ≤ b) :
    sigma 1 (p ^ a) * p ^ b ≤ sigma 1 (p ^ b) * p ^ a := by
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  apply Nat.le_of_mul_le_mul_left _ hpos
  have ha := mul_sub_one_sigma_prime_pow p a hp
  have hb := mul_sub_one_sigma_prime_pow p b hp
  rw [← mul_assoc, ha, ← mul_assoc, hb]
  have hpow_le : p ^ a ≤ p ^ b := Nat.pow_le_pow_right hp.pos hab
  have h1a : 1 ≤ p ^ (a + 1) := Nat.one_le_pow _ _ hp.pos
  have h1b : 1 ≤ p ^ (b + 1) := Nat.one_le_pow _ _ hp.pos
  zify [h1a, h1b]
  have hpow_le_z : (p : ℤ) ^ a ≤ (p : ℤ) ^ b := by exact_mod_cast hpow_le
  have hring : (p : ℤ) ^ (a + 1) * (p : ℤ) ^ b = (p : ℤ) ^ (b + 1) * (p : ℤ) ^ a := by ring
  nlinarith

private lemma prime_pow_sigma_lb {p e a v : ℕ} (hp : p.Prime) (hae : a ≤ e)
    (hv : (p - 1) * v = p ^ (2 * a + 1) - 1) :
    v * p ^ (2 * e) ≤ p ^ (2 * a) * sigma 1 (p ^ (2 * e)) := by
  have h := sigma_prime_pow_mono p (2 * a) (2 * e) hp (by omega)
  rw [sigma_prime_pow_val p (2 * a) v hp hv] at h
  linarith only [h]

private lemma prime_pow_sigma_lower2 {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 2 * sigma 1 (p ^ (2 * e)) := by
  refine prime_pow_sigma_lb hp he ?_
  have hp1 : 1 ≤ p := hp.one_le
  have hp3 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
  zify [hp1, hp3]
  ring

private lemma prime_pow_sigma_lower4 {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 4 * sigma 1 (p ^ (2 * e)) := by
  refine prime_pow_sigma_lb hp he ?_
  have hp1 : 1 ≤ p := hp.one_le
  have hp5 : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p hp.pos
  zify [hp1, hp5]
  ring

private lemma prime_pow_sigma_ub1 {p e : ℕ} (hp : p.Prime) (he : e = 1) :
    p ^ 2 * sigma 1 (p ^ (2 * e)) ≤ (p ^ 2 + p + 1) * p ^ (2 * e) := by
  subst he
  have hval : sigma 1 (p ^ (2 * 1)) = p ^ 2 + p + 1 := by
    refine sigma_prime_pow_val p 2 _ hp ?_
    have hp1 : 1 ≤ p := hp.one_le
    have hp3 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
    zify [hp1, hp3]
    ring
  rw [hval, mul_comm]

private lemma quad_ratio_mono {p u : ℕ} (hpu : p ≤ u) :
    (u ^ 2 + u + 1) * p ^ 2 ≤ u ^ 2 * (p ^ 2 + p + 1) := by
  have hA : u * p ^ 2 ≤ u ^ 2 * p := by
    calc u * p ^ 2 = (u * p) * p := by ring
      _ ≤ (u * p) * u := Nat.mul_le_mul_left _ hpu
      _ = u ^ 2 * p := by ring
  have hB : p ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hpu 2
  linarith only [hA, hB]

private def lbStep (L num den : ℕ) : ℕ := (L * num) / den

private def ubStep (U num den : ℕ) : ℕ := (U * num + den - 1) / den

private lemma lbStep_spec {L A SA num den X SX : ℕ}
    (hL : L * A ≤ B * SA) (hX : num * X ≤ den * SX) (hden : 0 < den) :
    lbStep L num den * (A * X) ≤ B * (SA * SX) := by
  have hdiv : lbStep L num den * den ≤ L * num := Nat.div_mul_le_self (L * num) den
  have hmul : lbStep L num den * (A * X) * den ≤ B * (SA * SX) * den := by
    calc lbStep L num den * (A * X) * den
        = (lbStep L num den * den) * (A * X) := by ring
      _ ≤ (L * num) * (A * X) := Nat.mul_le_mul_right _ hdiv
      _ = (L * A) * (num * X) := by ring
      _ ≤ (B * SA) * (den * SX) := Nat.mul_le_mul hL hX
      _ = B * (SA * SX) * den := by ring
  exact Nat.le_of_mul_le_mul_right hmul hden

private lemma ubStep_spec {U A SA num den X SX : ℕ}
    (hU : B * SA ≤ U * A) (hX : den * SX ≤ num * X) (hden : 0 < den) :
    B * (SA * SX) ≤ ubStep U num den * (A * X) := by
  have hdiv : U * num ≤ ubStep U num den * den := by
    unfold ubStep
    have hdm := Nat.div_add_mod (U * num + den - 1) den
    have hlt := Nat.mod_lt (U * num + den - 1) hden
    have hcomm : den * ((U * num + den - 1) / den) = ((U * num + den - 1) / den) * den := mul_comm _ _
    omega
  have hmul : B * (SA * SX) * den ≤ ubStep U num den * (A * X) * den := by
    calc B * (SA * SX) * den
        = (B * SA) * (den * SX) := by ring
      _ ≤ (U * A) * (num * X) := Nat.mul_le_mul hU hX
      _ = (U * num) * (A * X) := by ring
      _ ≤ (ubStep U num den * den) * (A * X) := Nat.mul_le_mul_right _ hdiv
      _ = ubStep U num den * (A * X) * den := by ring
  exact Nat.le_of_mul_le_mul_right hmul hden

private lemma elim_lower27 {m N D : ℕ} (hm0 : m ≠ 0) (hD : 0 < D)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hL : N * m ^ 2 ≤ D * sigma 1 (m ^ 2)) (hND : 27 * D ≤ 26 * N) : False := by
  have h27m : 1 ≤ 27 * m ^ 2 := by
    have := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0); omega
  have hlt : 26 * sigma 1 (m ^ 2) < 27 * m ^ 2 := by omega
  have h1 : 26 * N * m ^ 2 ≤ D * (26 * sigma 1 (m ^ 2)) := by linarith only [hL]
  have h2 : D * (26 * sigma 1 (m ^ 2)) < D * (27 * m ^ 2) := Nat.mul_lt_mul_of_pos_left hlt hD
  have h3 : 27 * D * m ^ 2 ≤ 26 * N * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hND
  linarith only [h1, h2, h3]

private lemma elim_upper27 {m N D : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hDm : D < m ^ 2)
    (hU : D * sigma 1 (m ^ 2) ≤ N * m ^ 2) (hND : 26 * N < 27 * D) : False := by
  have h27m : 1 ≤ 27 * m ^ 2 := by
    have := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0); omega
  have h1 : D * (26 * sigma 1 (m ^ 2)) ≤ 26 * N * m ^ 2 := by linarith only [hU]
  have h2 : 26 * N * m ^ 2 + m ^ 2 ≤ 27 * D * m ^ 2 := by
    calc 26 * N * m ^ 2 + m ^ 2 = (26 * N + 1) * m ^ 2 := by ring
      _ ≤ 27 * D * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hND
  have h3 : D * (26 * sigma 1 (m ^ 2)) + D = 27 * D * m ^ 2 := by
    rw [heq]; zify [h27m]; ring
  linarith only [h1, h2, h3, hDm]

private lemma upper_ratio_of_strict {m M N : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hM_lt : M < m ^ 2)
    (hbound : M * sigma 1 (m ^ 2) < N * m ^ 2) :
    27 * M ≤ 26 * N := by
  have h27m : 1 ≤ 27 * m ^ 2 := by
    have := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0); omega
  have h1 : M * (27 * m ^ 2 - 1) < 26 * N * m ^ 2 := by
    calc M * (27 * m ^ 2 - 1) = M * (26 * sigma 1 (m ^ 2)) := by rw [heq]
      _ = 26 * (M * sigma 1 (m ^ 2)) := by ring
      _ < 26 * (N * m ^ 2) := Nat.mul_lt_mul_of_pos_left hbound (by decide)
      _ = 26 * N * m ^ 2 := by ring
  by_contra hbad
  have hge : 26 * N + 1 ≤ 27 * M := by omega
  have hge_m : 26 * N * m ^ 2 + m ^ 2 ≤ 27 * M * m ^ 2 := by
    have := Nat.mul_le_mul_right (m ^ 2) hge
    linarith only [this]
  have hdiff : M * (27 * m ^ 2 - 1) + M = 27 * M * m ^ 2 := by
    zify [h27m]; ring
  linarith only [h1, hge_m, hdiff, hM_lt]

private def hasSmallDiv (n : ℕ) : List ℕ → Bool
  | [] => false
  | d :: ds => (d < n && n % d == 0) || hasSmallDiv n ds

private lemma not_prime_of_hasSmallDiv {n : ℕ} {ds : List ℕ}
    (h : hasSmallDiv n ds = true) (hds : ∀ d ∈ ds, 2 ≤ d) : ¬ n.Prime := by
  induction ds with
  | nil => simp [hasSmallDiv] at h
  | cons d ds ih =>
    simp only [hasSmallDiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    rcases h with ⟨hlt, hmod⟩ | hrest
    · intro hp
      have hd2 : 2 ≤ d := hds d (by simp)
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
    · exact ih hrest (fun x hx => hds x (by simp [hx]))

private def smallDivs : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 79]

private lemma smallDivs_ge2 : ∀ d ∈ smallDivs, 2 ≤ d := by decide

private def expGe2Mod (p : ℕ) : Bool :=
  (p % 3 == 1) || (p % 7 == 2) || (p % 7 == 4)

private def allOdd (f : ℕ → Bool) (hi : ℕ) : ℕ → ℕ → Bool
  | 0, lo => if lo < hi then f lo else true
  | d + 1, lo =>
    if hi ≤ lo then true
    else allOdd f hi d lo && allOdd f hi d (lo + 2 ^ (d + 1))

private lemma of_allOdd {f : ℕ → Bool} {hi : ℕ} :
    ∀ (d lo p : ℕ), allOdd f hi d lo = true →
      lo ≤ p → p < lo + 2 ^ (d + 1) → lo % 2 = p % 2 → p < hi →
      f p = true := by
  intro d
  induction d with
  | zero =>
    intro lo p h hlo hpow hpar hhi
    have heq : p = lo := by omega
    subst heq
    simp only [allOdd, hhi, ↓reduceIte] at h
    exact h
  | succ d ih =>
    intro lo p h hlo hpow hpar hhi
    have hnot : ¬ hi ≤ lo := by omega
    simp only [allOdd, hnot, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hlt : p < lo + 2 ^ (d + 1)
    · exact ih lo p h.1 hlo hlt hpar hhi
    · have hpow' : p < (lo + 2 ^ (d + 1)) + 2 ^ (d + 1) := by
        have : 2 ^ (d + 1 + 1) = 2 ^ (d + 1) + 2 ^ (d + 1) := by ring
        omega
      have hpar' : (lo + 2 ^ (d + 1)) % 2 = p % 2 := by
        have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        omega
      exact ih (lo + 2 ^ (d + 1)) p h.2 (by omega) hpow' hpar' hhi

private def checkP6Loop (L p5 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, u =>
    if u ≤ p5 then true
    else if decide (27 * B * u ^ 2 ≤ 26 * L * (u ^ 2 + u + 1)) then true
    else hasSmallDiv u smallDivs && checkP6Loop L p5 fuel (u - 2)

private lemma false_of_checkP6Loop {L p5 p6 : ℕ}
    (hp6 : p6.Prime) (hp6o : p6 % 2 = 1) (h56 : p5 < p6)
    (hlo : 26 * L * (p6 ^ 2 + p6 + 1) < 27 * B * p6 ^ 2) :
    ∀ (fuel u : ℕ), p6 ≤ u → u % 2 = 1 → checkP6Loop L p5 fuel u = true → False := by
  intro fuel
  induction fuel with
  | zero => intro u _ _ h; simp [checkP6Loop] at h
  | succ fuel ih =>
    intro u hpu huo hchk
    unfold checkP6Loop at hchk
    have hnotle : ¬ u ≤ p5 := by omega
    simp only [hnotle, ↓reduceIte] at hchk
    have hfail : ¬ (27 * B * u ^ 2 ≤ 26 * L * (u ^ 2 + u + 1)) := by
      apply not_le_of_gt
      have hq := quad_ratio_mono hpu
      have h1 : 26 * L * (u ^ 2 + u + 1) * p6 ^ 2 ≤ 26 * L * (p6 ^ 2 + p6 + 1) * u ^ 2 := by
        calc 26 * L * (u ^ 2 + u + 1) * p6 ^ 2
            = (26 * L) * ((u ^ 2 + u + 1) * p6 ^ 2) := by ring
          _ ≤ (26 * L) * (u ^ 2 * (p6 ^ 2 + p6 + 1)) := Nat.mul_le_mul_left _ hq
          _ = 26 * L * (p6 ^ 2 + p6 + 1) * u ^ 2 := by ring
      have h2 : 26 * L * (p6 ^ 2 + p6 + 1) * u ^ 2 < 27 * B * p6 ^ 2 * u ^ 2 :=
        Nat.mul_lt_mul_of_pos_right hlo (pow_pos (lt_of_lt_of_le hp6.pos hpu) 2)
      have h3 : 26 * L * (u ^ 2 + u + 1) * p6 ^ 2 < 27 * B * u ^ 2 * p6 ^ 2 := by
        have : 27 * B * p6 ^ 2 * u ^ 2 = 27 * B * u ^ 2 * p6 ^ 2 := by ring
        exact lt_of_le_of_lt h1 (this ▸ h2)
      exact Nat.lt_of_mul_lt_mul_right h3
    have hfail' : decide (27 * B * u ^ 2 ≤ 26 * L * (u ^ 2 + u + 1)) = false :=
      decide_eq_false hfail
    rw [hfail'] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
    have hne : p6 ≠ u := fun h => not_prime_of_hasSmallDiv hchk.1 smallDivs_ge2 (h ▸ hp6)
    have h2u : 2 < u := by have := hp6.two_le; omega
    exact ih (u - 2) (by omega) (by omega) hchk.2

private def checkP6 (U L p5 : ℕ) : Bool :=
  if decide (27 * B ≤ 26 * L) then true
  else if decide (27 * B ≤ 26 * U) then false
  else
    let hi := (27 * B) / (27 * B - 26 * U)
    let u := if hi % 2 == 0 then hi - 1 else hi
    checkP6Loop L p5 8 u

private lemma false_of_checkP6 {m A SA p5 p6 e6 U L : ℕ}
    (hm0 : m ≠ 0) (hp6 : p6.Prime) (hp6o : p6 % 2 = 1) (h56 : p5 < p6) (he6 : 1 ≤ e6)
    (hBA : B < A)
    (hU : B * SA ≤ U * A) (hL : L * A ≤ B * SA)
    (hm2 : m ^ 2 = A * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) = SA * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hchk : checkP6 U L p5 = true) : False := by
  unfold checkP6 at hchk
  by_cases hlb_imm : 27 * B ≤ 26 * L
  · have hself : p6 ^ (2 * e6) ≤ sigma 1 (p6 ^ (2 * e6)) :=
      self_le_sigma_one (pow_ne_zero _ hp6.ne_zero)
    have hcomb : L * m ^ 2 ≤ B * sigma 1 (m ^ 2) := by
      calc L * m ^ 2 = (L * A) * p6 ^ (2 * e6) := by rw [hm2]; ring
        _ ≤ (B * SA) * sigma 1 (p6 ^ (2 * e6)) := Nat.mul_le_mul hL hself
        _ = B * sigma 1 (m ^ 2) := by rw [hsig]; ring
    exact elim_lower27 hm0 (by decide) heq hcomb hlb_imm
  have hlb_imm' : decide (27 * B ≤ 26 * L) = false := decide_eq_false hlb_imm
  rw [hlb_imm'] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases hub_bad : 27 * B ≤ 26 * U
  · simp [hub_bad] at hchk
  have hub_bad' : decide (27 * B ≤ 26 * U) = false := decide_eq_false hub_bad
  rw [hub_bad'] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hApos : 0 < A := by omega
  have hUpos : 0 < U := by
    by_contra h0
    have hU0 : U = 0 := by omega
    rw [hU0, zero_mul] at hU
    have hSApos : 0 < SA := by
      have hm2pos : 0 < m ^ 2 := pow_pos (Nat.pos_of_ne_zero hm0) 2
      have hsigpos : 0 < sigma 1 (m ^ 2) := lt_of_lt_of_le hm2pos (self_le_sigma_one (pow_ne_zero 2 hm0))
      rw [hsig] at hsigpos
      exact Nat.pos_of_mul_pos_right hsigpos
    have : 0 < B * SA := Nat.mul_pos (by decide) hSApos
    omega
  have hstrict : (B * (p6 - 1)) * sigma 1 (m ^ 2) < (U * p6) * m ^ 2 := by
    have hlt6 := sigma_prime_pow_mul_sub_lt p6 (2 * e6) hp6
    calc (B * (p6 - 1)) * sigma 1 (m ^ 2)
        = (B * SA) * ((p6 - 1) * sigma 1 (p6 ^ (2 * e6))) := by rw [hsig]; ring
      _ ≤ (U * A) * ((p6 - 1) * sigma 1 (p6 ^ (2 * e6))) := Nat.mul_le_mul_right _ hU
      _ < (U * A) * (p6 * p6 ^ (2 * e6)) :=
          Nat.mul_lt_mul_of_pos_left hlt6 (Nat.mul_pos hUpos hApos)
      _ = (U * p6) * m ^ 2 := by rw [hm2]; ring
  have hMlt : B * (p6 - 1) < m ^ 2 := by
    have h6le : p6 - 1 ≤ p6 ^ (2 * e6) :=
      le_trans (Nat.sub_le p6 1) (Nat.le_self_pow (by omega) p6)
    rw [hm2]
    exact Nat.mul_lt_mul_of_lt_of_le hBA h6le (pow_pos hp6.pos _)
  have hup : 27 * B * (p6 - 1) ≤ 26 * U * p6 := by
    have := upper_ratio_of_strict hm0 heq hMlt hstrict
    linarith only [this]
  have hden_pos : 0 < 27 * B - 26 * U := by omega
  have hmul : (27 * B - 26 * U) * p6 ≤ 27 * B := by
    have hp6_1 : 1 ≤ p6 := hp6.one_le
    have hgt : 26 * U ≤ 27 * B := by omega
    zify [hp6_1, hgt] at hup ⊢
    nlinarith only [hup]
  set hi := (27 * B) / (27 * B - 26 * U)
  have hp6_hi : p6 ≤ hi := (Nat.le_div_iff_mul_le hden_pos).mpr (by rw [mul_comm]; exact hmul)
  set u := if hi % 2 == 0 then hi - 1 else hi
  have hp6_u : p6 ≤ u := by
    dsimp only [u]
    split_ifs with hev
    · simp only [beq_iff_eq] at hev; omega
    · exact hp6_hi
  have hu_odd : u % 2 = 1 := by
    have : 2 ≤ hi := le_trans hp6.two_le hp6_hi
    dsimp only [u]
    split_ifs with hev
    · simp only [beq_iff_eq] at hev; omega
    · simp only [beq_iff_eq] at hev; omega
  have hlo : 26 * L * (p6 ^ 2 + p6 + 1) < 27 * B * p6 ^ 2 := by
    by_contra hge
    have hl6 := prime_pow_sigma_lower2 hp6 he6
    have hcomb : (L * (p6 ^ 2 + p6 + 1)) * m ^ 2 ≤ (B * p6 ^ 2) * sigma 1 (m ^ 2) := by
      calc (L * (p6 ^ 2 + p6 + 1)) * m ^ 2
          = (L * A) * ((p6 ^ 2 + p6 + 1) * p6 ^ (2 * e6)) := by rw [hm2]; ring
        _ ≤ (B * SA) * (p6 ^ 2 * sigma 1 (p6 ^ (2 * e6))) := Nat.mul_le_mul hL hl6
        _ = (B * p6 ^ 2) * sigma 1 (m ^ 2) := by rw [hsig]; ring
    exact elim_lower27 hm0 (Nat.mul_pos (by decide) (pow_pos hp6.pos 2)) heq hcomb
      (by linarith only [Nat.le_of_not_lt hge])
  exact false_of_checkP6Loop hp6 hp6o h56 hlo 8 u hp6_u hu_odd hchk

private def p5Elim (U4 L4 p5 : ℕ) : Bool :=
  if hasSmallDiv p5 smallDivs then true
  else
    let s1 := p5 ^ 2 + p5 + 1
    let k1 := p5 ^ 2
    let s2 := p5 ^ 4 + p5 ^ 3 + p5 ^ 2 + p5 + 1
    let k2 := p5 ^ 4
    if expGe2Mod p5 then
      checkP6 (ubStep U4 p5 (p5 - 1)) (lbStep L4 s2 k2) p5
    else
      let U5 := ubStep U4 p5 (p5 - 1)
      let L5 := lbStep L4 s1 k1
      if checkP6 U5 L5 p5 then true
      else
        checkP6 (ubStep U4 s1 k1) L5 p5 &&
        checkP6 U5 (lbStep L4 s2 k2) p5

private lemma false_of_p5Elim {m A SA p5 p6 e5 e6 U4 L4 : ℕ}
    (hm0 : m ≠ 0) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp6o : p6 % 2 = 1)
    (h56 : p5 < p6) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hge2_5 : expGe2Mod p5 = true → 2 ≤ e5)
    (hBA : B < A)
    (hU4 : B * SA ≤ U4 * A) (hL4 : L4 * A ≤ B * SA)
    (hm2 : m ^ 2 = (A * p5 ^ (2 * e5)) * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) = (SA * sigma 1 (p5 ^ (2 * e5))) * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hchk : p5Elim U4 L4 p5 = true) : False := by
  unfold p5Elim at hchk
  by_cases hdiv : hasSmallDiv p5 smallDivs = true
  · exact absurd hp5 (not_prime_of_hasSmallDiv hdiv smallDivs_ge2)
  have hdiv' : hasSmallDiv p5 smallDivs = false := Bool.eq_false_iff.mpr hdiv
  rw [hdiv'] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hBA5 : B < A * p5 ^ (2 * e5) :=
    lt_of_lt_of_le hBA (Nat.le_mul_of_pos_right A (pow_pos hp5.pos _))
  have hp5_sub_pos : 0 < p5 - 1 := by have := hp5.two_le; omega
  have hU5_gen := ubStep_spec hU4 (sigma_prime_pow_mul_sub_le p5 (2 * e5) hp5) hp5_sub_pos
  by_cases hmod : expGe2Mod p5 = true
  · rw [hmod] at hchk
    simp only [↓reduceIte] at hchk
    have he5_2 := hge2_5 hmod
    have hL5_2 := lbStep_spec hL4 (prime_pow_sigma_lower4 hp5 he5_2) (pow_pos hp5.pos 4)
    exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hBA5 hU5_gen hL5_2 hm2 hsig heq hchk
  · have hmod' : expGe2Mod p5 = false := Bool.eq_false_iff.mpr hmod
    rw [hmod'] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hL5_1 := lbStep_spec hL4 (prime_pow_sigma_lower2 hp5 he5) (pow_pos hp5.pos 2)
    by_cases hfast : checkP6 (ubStep U4 p5 (p5 - 1))
        (lbStep L4 (p5 ^ 2 + p5 + 1) (p5 ^ 2)) p5 = true
    · exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hBA5 hU5_gen hL5_1 hm2 hsig heq hfast
    have hfast' : checkP6 (ubStep U4 p5 (p5 - 1))
        (lbStep L4 (p5 ^ 2 + p5 + 1) (p5 ^ 2)) p5 = false := Bool.eq_false_iff.mpr hfast
    simp only [hfast', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
    by_cases he5_1 : e5 = 1
    · have hU5_1 := ubStep_spec hU4 (prime_pow_sigma_ub1 hp5 he5_1) (pow_pos hp5.pos 2)
      exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hBA5 hU5_1 hL5_1 hm2 hsig heq hchk.1
    · have he5_2 : 2 ≤ e5 := by omega
      have hL5_2 := lbStep_spec hL4 (prime_pow_sigma_lower4 hp5 he5_2) (pow_pos hp5.pos 4)
      exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hBA5 hU5_gen hL5_2 hm2 hsig heq hchk.2

private def checkP5Range (U4 L4 p4 : ℕ) : Bool :=
  if decide (27 * B ≤ 26 * L4) then true
  else if decide (27 * B ≤ 26 * U4) then false
  else
    let h := 27 * B - 26 * U4
    let M0 := max (p4 + 2) ((52 * U4) / h + 2)
    let M1 := if M0 % 2 == 0 then M0 + 1 else M0
    let M := if decide (26 * U4 * M1 * (M1 + 2) < 27 * B * (M1 - 1) * (M1 + 1)) then M1 else M1 + 2
    decide (2 ≤ M) &&
    decide (26 * U4 * M * (M + 2) < 27 * B * (M - 1) * (M + 1)) &&
    decide (M ≤ p4 + 2 + 2 ^ 8) &&
    allOdd (p5Elim U4 L4) M 7 (p4 + 2)

private lemma false_of_checkP5Range {m A SA p4 p5 p6 e5 e6 U4 L4 : ℕ}
    (hm0 : m ≠ 0) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4o : p4 % 2 = 1) (hp5o : p5 % 2 = 1) (hp6o : p6 % 2 = 1)
    (h45 : p4 < p5) (h56 : p5 < p6) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hge2_5 : expGe2Mod p5 = true → 2 ≤ e5)
    (hBA : B < A)
    (hU4 : B * SA ≤ U4 * A) (hL4 : L4 * A ≤ B * SA)
    (hm2 : m ^ 2 = (A * p5 ^ (2 * e5)) * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) = (SA * sigma 1 (p5 ^ (2 * e5))) * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hchk : checkP5Range U4 L4 p4 = true) : False := by
  unfold checkP5Range at hchk
  by_cases hlb_imm : 27 * B ≤ 26 * L4
  · have h5 := self_le_sigma_one (pow_ne_zero (2 * e5) hp5.ne_zero)
    have h6 := self_le_sigma_one (pow_ne_zero (2 * e6) hp6.ne_zero)
    have hcomb : L4 * m ^ 2 ≤ B * sigma 1 (m ^ 2) := by
      calc L4 * m ^ 2 = ((L4 * A) * p5 ^ (2 * e5)) * p6 ^ (2 * e6) := by rw [hm2]; ring
        _ ≤ ((B * SA) * sigma 1 (p5 ^ (2 * e5))) * sigma 1 (p6 ^ (2 * e6)) :=
            Nat.mul_le_mul (Nat.mul_le_mul hL4 h5) h6
        _ = B * sigma 1 (m ^ 2) := by rw [hsig]; ring
    exact elim_lower27 hm0 (by decide) heq hcomb hlb_imm
  have hlb_imm' : decide (27 * B ≤ 26 * L4) = false := decide_eq_false hlb_imm
  rw [hlb_imm'] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases hub_bad : 27 * B ≤ 26 * U4
  · simp [hub_bad] at hchk
  have hub_bad' : decide (27 * B ≤ 26 * U4) = false := decide_eq_false hub_bad
  rw [hub_bad'] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  set h := 27 * B - 26 * U4
  set M0 := max (p4 + 2) ((52 * U4) / h + 2)
  set M1 := if M0 % 2 == 0 then M0 + 1 else M0
  set M := if decide (26 * U4 * M1 * (M1 + 2) < 27 * B * (M1 - 1) * (M1 + 1)) then M1 else M1 + 2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hM2, hMub⟩, hMcov⟩, hall⟩
  have hp5_lt : p5 < M := by
    by_contra hge
    have hp5M : M ≤ p5 := by omega
    have hp6M : M + 2 ≤ p6 := by omega
    have hu5 := up_mono (e := e5) hp5 (by omega) hp5M
    have hu6 := up_mono (e := e6) hp6 (by omega) hp6M
    have hU : (B * (M - 1) * (M + 1)) * sigma 1 (m ^ 2) ≤ (U4 * M * (M + 2)) * m ^ 2 := by
      calc (B * (M - 1) * (M + 1)) * sigma 1 (m ^ 2)
          = ((B * SA) * ((M - 1) * sigma 1 (p5 ^ (2 * e5)))) *
              ((M + 1) * sigma 1 (p6 ^ (2 * e6))) := by rw [hsig]; ring
        _ ≤ ((U4 * A) * (M * p5 ^ (2 * e5))) * ((M + 2) * p6 ^ (2 * e6)) :=
            Nat.mul_le_mul (Nat.mul_le_mul hU4 hu5) hu6
        _ = (U4 * M * (M + 2)) * m ^ 2 := by rw [hm2]; ring
    have hDm : B * (M - 1) * (M + 1) < m ^ 2 := by
      have h5le : M - 1 ≤ p5 ^ (2 * e5) :=
        le_trans (le_trans (Nat.sub_le M 1) hp5M) (Nat.le_self_pow (by omega) p5)
      have h6le : M + 1 ≤ p6 ^ (2 * e6) :=
        le_trans (by omega) (Nat.le_self_pow (by omega) p6)
      rw [hm2]
      exact Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le hBA h5le (pow_pos hp5.pos _))
        h6le (pow_pos hp6.pos _)
    exact elim_upper27 hm0 heq hDm hU (by linarith only [hMub])
  have helim := of_allOdd 7 (p4 + 2) p5 hall (by omega)
    (lt_of_lt_of_le hp5_lt hMcov) (by omega) hp5_lt
  exact false_of_p5Elim hm0 hp5 hp6 hp6o h56 he5 he6 hge2_5 hBA hU4 hL4 hm2 hsig heq helim

private def p4Elim (U3 L3 p4 : ℕ) : Bool :=
  if hasSmallDiv p4 smallDivs then true
  else
    let s1 := p4 ^ 2 + p4 + 1
    let k1 := p4 ^ 2
    let s2 := p4 ^ 4 + p4 ^ 3 + p4 ^ 2 + p4 + 1
    let k2 := p4 ^ 4
    if expGe2Mod p4 then
      checkP5Range (ubStep U3 p4 (p4 - 1)) (lbStep L3 s2 k2) p4
    else
      let U4 := ubStep U3 p4 (p4 - 1)
      let L4 := lbStep L3 s1 k1
      if checkP5Range U4 L4 p4 then true
      else
        checkP5Range (ubStep U3 s1 k1) L4 p4 &&
        checkP5Range U4 (lbStep L3 s2 k2) p4

private lemma false_of_p4Elim {m A SA p4 p5 p6 e4 e5 e6 U3 L3 : ℕ}
    (hm0 : m ≠ 0) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4o : p4 % 2 = 1) (hp5o : p5 % 2 = 1) (hp6o : p6 % 2 = 1)
    (h45 : p4 < p5) (h56 : p5 < p6) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hge2_4 : expGe2Mod p4 = true → 2 ≤ e4)
    (hge2_5 : expGe2Mod p5 = true → 2 ≤ e5)
    (hBA : B < A)
    (hU3 : B * SA ≤ U3 * A) (hL3 : L3 * A ≤ B * SA)
    (hm2 : m ^ 2 = ((A * p4 ^ (2 * e4)) * p5 ^ (2 * e5)) * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) =
      ((SA * sigma 1 (p4 ^ (2 * e4))) * sigma 1 (p5 ^ (2 * e5))) * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hchk : p4Elim U3 L3 p4 = true) : False := by
  unfold p4Elim at hchk
  by_cases hdiv : hasSmallDiv p4 smallDivs = true
  · exact absurd hp4 (not_prime_of_hasSmallDiv hdiv smallDivs_ge2)
  have hdiv' : hasSmallDiv p4 smallDivs = false := Bool.eq_false_iff.mpr hdiv
  rw [hdiv'] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hBA4 : B < A * p4 ^ (2 * e4) :=
    lt_of_lt_of_le hBA (Nat.le_mul_of_pos_right A (pow_pos hp4.pos _))
  have hp4_sub_pos : 0 < p4 - 1 := by have := hp4.two_le; omega
  have hU4_gen := ubStep_spec hU3 (sigma_prime_pow_mul_sub_le p4 (2 * e4) hp4) hp4_sub_pos
  by_cases hmod : expGe2Mod p4 = true
  · rw [hmod] at hchk
    simp only [↓reduceIte] at hchk
    have he4_2 := hge2_4 hmod
    have hL4_2 := lbStep_spec hL3 (prime_pow_sigma_lower4 hp4 he4_2) (pow_pos hp4.pos 4)
    exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hge2_5
      hBA4 hU4_gen hL4_2 hm2 hsig heq hchk
  · have hmod' : expGe2Mod p4 = false := Bool.eq_false_iff.mpr hmod
    rw [hmod'] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hL4_1 := lbStep_spec hL3 (prime_pow_sigma_lower2 hp4 he4) (pow_pos hp4.pos 2)
    by_cases hfast : checkP5Range (ubStep U3 p4 (p4 - 1))
        (lbStep L3 (p4 ^ 2 + p4 + 1) (p4 ^ 2)) p4 = true
    · exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hge2_5
        hBA4 hU4_gen hL4_1 hm2 hsig heq hfast
    have hfast' : checkP5Range (ubStep U3 p4 (p4 - 1))
        (lbStep L3 (p4 ^ 2 + p4 + 1) (p4 ^ 2)) p4 = false := Bool.eq_false_iff.mpr hfast
    simp only [hfast', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
    by_cases he4_1 : e4 = 1
    · have hU4_1 := ubStep_spec hU3 (prime_pow_sigma_ub1 hp4 he4_1) (pow_pos hp4.pos 2)
      exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hge2_5
        hBA4 hU4_1 hL4_1 hm2 hsig heq hchk.1
    · have he4_2 : 2 ≤ e4 := by omega
      have hL4_2 := lbStep_spec hL3 (prime_pow_sigma_lower4 hp4 he4_2) (pow_pos hp4.pos 4)
      exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hge2_5
        hBA4 hU4_gen hL4_2 hm2 hsig heq hchk.2

private def checkP4Range (U3 L3 p3 : ℕ) : Bool :=
  if decide (27 * B ≤ 26 * L3) then true
  else if decide (27 * B ≤ 26 * U3) then false
  else
    let h := 27 * B - 26 * U3
    let M0 := max (p3 + 2) ((78 * U3) / h + 2)
    let M1 := if M0 % 2 == 0 then M0 + 1 else M0
    let M := if decide (26 * U3 * M1 * (M1 + 2) * (M1 + 4) < 27 * B * (M1 - 1) * (M1 + 1) * (M1 + 3))
             then M1 else M1 + 2
    decide (2 ≤ M) &&
    decide (26 * U3 * M * (M + 2) * (M + 4) < 27 * B * (M - 1) * (M + 1) * (M + 3)) &&
    decide (M ≤ p3 + 2 + 2 ^ 7) &&
    allOdd (p4Elim U3 L3) M 6 (p3 + 2)

private lemma false_of_checkP4Range {m A SA p3 p4 p5 p6 e4 e5 e6 U3 L3 : ℕ}
    (hm0 : m ≠ 0) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1) (hp5o : p5 % 2 = 1) (hp6o : p6 % 2 = 1)
    (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hge2_4 : expGe2Mod p4 = true → 2 ≤ e4)
    (hge2_5 : expGe2Mod p5 = true → 2 ≤ e5)
    (hBA : B < A)
    (hU3 : B * SA ≤ U3 * A) (hL3 : L3 * A ≤ B * SA)
    (hm2 : m ^ 2 = ((A * p4 ^ (2 * e4)) * p5 ^ (2 * e5)) * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) =
      ((SA * sigma 1 (p4 ^ (2 * e4))) * sigma 1 (p5 ^ (2 * e5))) * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hchk : checkP4Range U3 L3 p3 = true) : False := by
  unfold checkP4Range at hchk
  by_cases hlb_imm : 27 * B ≤ 26 * L3
  · have h4 := self_le_sigma_one (pow_ne_zero (2 * e4) hp4.ne_zero)
    have h5 := self_le_sigma_one (pow_ne_zero (2 * e5) hp5.ne_zero)
    have h6 := self_le_sigma_one (pow_ne_zero (2 * e6) hp6.ne_zero)
    have hcomb : L3 * m ^ 2 ≤ B * sigma 1 (m ^ 2) := by
      calc L3 * m ^ 2
          = (((L3 * A) * p4 ^ (2 * e4)) * p5 ^ (2 * e5)) * p6 ^ (2 * e6) := by rw [hm2]; ring
        _ ≤ (((B * SA) * sigma 1 (p4 ^ (2 * e4))) * sigma 1 (p5 ^ (2 * e5))) *
              sigma 1 (p6 ^ (2 * e6)) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hL3 h4) h5) h6
        _ = B * sigma 1 (m ^ 2) := by rw [hsig]; ring
    exact elim_lower27 hm0 (by decide) heq hcomb hlb_imm
  have hlb_imm' : decide (27 * B ≤ 26 * L3) = false := decide_eq_false hlb_imm
  rw [hlb_imm'] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases hub_bad : 27 * B ≤ 26 * U3
  · simp [hub_bad] at hchk
  have hub_bad' : decide (27 * B ≤ 26 * U3) = false := decide_eq_false hub_bad
  rw [hub_bad'] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  set h := 27 * B - 26 * U3
  set M0 := max (p3 + 2) ((78 * U3) / h + 2)
  set M1 := if M0 % 2 == 0 then M0 + 1 else M0
  set M := if decide (26 * U3 * M1 * (M1 + 2) * (M1 + 4) < 27 * B * (M1 - 1) * (M1 + 1) * (M1 + 3))
           then M1 else M1 + 2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hM2, hMub⟩, hMcov⟩, hall⟩
  have hp4_lt : p4 < M := by
    by_contra hge
    have hp4M : M ≤ p4 := by omega
    have hp5M : M + 2 ≤ p5 := by omega
    have hp6M : M + 4 ≤ p6 := by omega
    have hu4 := up_mono (e := e4) hp4 (by omega) hp4M
    have hu5 := up_mono (e := e5) hp5 (by omega) hp5M
    have hu6 := up_mono (e := e6) hp6 (by omega) hp6M
    have hU : (B * (M - 1) * (M + 1) * (M + 3)) * sigma 1 (m ^ 2) ≤
        (U3 * M * (M + 2) * (M + 4)) * m ^ 2 := by
      calc (B * (M - 1) * (M + 1) * (M + 3)) * sigma 1 (m ^ 2)
          = (((B * SA) * ((M - 1) * sigma 1 (p4 ^ (2 * e4)))) *
              ((M + 1) * sigma 1 (p5 ^ (2 * e5)))) *
              ((M + 3) * sigma 1 (p6 ^ (2 * e6))) := by rw [hsig]; ring
        _ ≤ (((U3 * A) * (M * p4 ^ (2 * e4))) * ((M + 2) * p5 ^ (2 * e5))) *
              ((M + 4) * p6 ^ (2 * e6)) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hU3 hu4) hu5) hu6
        _ = (U3 * M * (M + 2) * (M + 4)) * m ^ 2 := by rw [hm2]; ring
    have hDm : B * (M - 1) * (M + 1) * (M + 3) < m ^ 2 := by
      have h4le : M - 1 ≤ p4 ^ (2 * e4) :=
        le_trans (le_trans (Nat.sub_le M 1) hp4M) (Nat.le_self_pow (by omega) p4)
      have h5le : M + 1 ≤ p5 ^ (2 * e5) :=
        le_trans (by omega) (Nat.le_self_pow (by omega) p5)
      have h6le : M + 3 ≤ p6 ^ (2 * e6) :=
        le_trans (by omega) (Nat.le_self_pow (by omega) p6)
      rw [hm2]
      exact Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le
          (Nat.mul_lt_mul_of_lt_of_le hBA h4le (pow_pos hp4.pos _))
          h5le (pow_pos hp5.pos _))
        h6le (pow_pos hp6.pos _)
    exact elim_upper27 hm0 heq hDm hU (by linarith only [hMub])
  have helim := of_allOdd 6 (p3 + 2) p4 hall (by omega)
    (lt_of_lt_of_le hp4_lt hMcov) (by omega) hp4_lt
  exact false_of_p4Elim hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4 he5 he6 hge2_4 hge2_5
    hBA hU3 hL3 hm2 hsig heq helim

private def p3Elim (U0 L0 p3 : ℕ) : Bool :=
  let s1 := p3 ^ 2 + p3 + 1
  let k1 := p3 ^ 2
  let s2 := p3 ^ 4 + p3 ^ 3 + p3 ^ 2 + p3 + 1
  let k2 := p3 ^ 4
  if expGe2Mod p3 then
    checkP4Range (ubStep U0 p3 (p3 - 1)) (lbStep L0 s2 k2) p3
  else
    let U3 := ubStep U0 p3 (p3 - 1)
    let L3 := lbStep L0 s1 k1
    if checkP4Range U3 L3 p3 then true
    else
      checkP4Range (ubStep U0 s1 k1) L3 p3 &&
      checkP4Range U3 (lbStep L0 s2 k2) p3

private lemma false_of_p3Elim {m A SA p3 p4 p5 p6 e3 e4 e5 e6 U0 L0 : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1) (hp5o : p5 % 2 = 1) (hp6o : p6 % 2 = 1)
    (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hge2_3 : expGe2Mod p3 = true → 2 ≤ e3)
    (hge2_4 : expGe2Mod p4 = true → 2 ≤ e4)
    (hge2_5 : expGe2Mod p5 = true → 2 ≤ e5)
    (hBA : B < A)
    (hU0 : B * SA ≤ U0 * A) (hL0 : L0 * A ≤ B * SA)
    (hm2 : m ^ 2 = (((A * p3 ^ (2 * e3)) * p4 ^ (2 * e4)) * p5 ^ (2 * e5)) * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) =
      (((SA * sigma 1 (p3 ^ (2 * e3))) * sigma 1 (p4 ^ (2 * e4))) *
        sigma 1 (p5 ^ (2 * e5))) * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hchk : p3Elim U0 L0 p3 = true) : False := by
  unfold p3Elim at hchk
  have hBA3 : B < A * p3 ^ (2 * e3) :=
    lt_of_lt_of_le hBA (Nat.le_mul_of_pos_right A (pow_pos hp3.pos _))
  have hp3_sub_pos : 0 < p3 - 1 := by have := hp3.two_le; omega
  have hU3_gen := ubStep_spec hU0 (sigma_prime_pow_mul_sub_le p3 (2 * e3) hp3) hp3_sub_pos
  by_cases hmod : expGe2Mod p3 = true
  · rw [hmod] at hchk
    simp only [↓reduceIte] at hchk
    have he3_2 := hge2_3 hmod
    have hL3_2 := lbStep_spec hL0 (prime_pow_sigma_lower4 hp3 he3_2) (pow_pos hp3.pos 4)
    exact false_of_checkP4Range hm0 hp4 hp5 hp6 hp3o hp4o hp5o hp6o h34 h45 h56 he4 he5 he6
      hge2_4 hge2_5 hBA3 hU3_gen hL3_2 hm2 hsig heq hchk
  · have hmod' : expGe2Mod p3 = false := Bool.eq_false_iff.mpr hmod
    rw [hmod'] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hL3_1 := lbStep_spec hL0 (prime_pow_sigma_lower2 hp3 he3) (pow_pos hp3.pos 2)
    by_cases hfast : checkP4Range (ubStep U0 p3 (p3 - 1))
        (lbStep L0 (p3 ^ 2 + p3 + 1) (p3 ^ 2)) p3 = true
    · exact false_of_checkP4Range hm0 hp4 hp5 hp6 hp3o hp4o hp5o hp6o h34 h45 h56 he4 he5 he6
        hge2_4 hge2_5 hBA3 hU3_gen hL3_1 hm2 hsig heq hfast
    have hfast' : checkP4Range (ubStep U0 p3 (p3 - 1))
        (lbStep L0 (p3 ^ 2 + p3 + 1) (p3 ^ 2)) p3 = false := Bool.eq_false_iff.mpr hfast
    simp only [hfast', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
    by_cases he3_1 : e3 = 1
    · have hU3_1 := ubStep_spec hU0 (prime_pow_sigma_ub1 hp3 he3_1) (pow_pos hp3.pos 2)
      exact false_of_checkP4Range hm0 hp4 hp5 hp6 hp3o hp4o hp5o hp6o h34 h45 h56 he4 he5 he6
        hge2_4 hge2_5 hBA3 hU3_1 hL3_1 hm2 hsig heq hchk.1
    · have he3_2 : 2 ≤ e3 := by omega
      have hL3_2 := lbStep_spec hL0 (prime_pow_sigma_lower4 hp3 he3_2) (pow_pos hp3.pos 4)
      exact false_of_checkP4Range hm0 hp4 hp5 hp6 hp3o hp4o hp5o hp6o h34 h45 h56 he4 he5 he6
        hge2_4 hge2_5 hBA3 hU3_gen hL3_2 hm2 hsig heq hchk.2

private lemma factor_m6 {m p1 p2 p3 p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5, p6}) :
    m ^ 2 = ((((p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2)) *
      p3 ^ (2 * m.factorization p3)) * p4 ^ (2 * m.factorization p4)) *
      p5 ^ (2 * m.factorization p5)) * p6 ^ (2 * m.factorization p6) ∧
    sigma 1 (m ^ 2) = ((((sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2))) * sigma 1 (p3 ^ (2 * m.factorization p3))) *
      sigma 1 (p4 ^ (2 * m.factorization p4))) * sigma 1 (p5 ^ (2 * m.factorization p5))) *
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
  have hmsq : m ^ 2 = ((((p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2)) *
      p3 ^ (2 * m.factorization p3)) * p4 ^ (2 * m.factorization p4)) *
      p5 ^ (2 * m.factorization p5)) * p6 ^ (2 * m.factorization p6) := by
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

private lemma omega6_decompose {m : ℕ} (hcard : m.primeFactors.card = 6) :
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

private lemma p3_cases_127_189 {p : ℕ} (hp : p.Prime) (hlo : 127 < p) (hhi : p < 189) :
    p = 131 ∨ p = 137 ∨ p = 139 ∨ p = 149 ∨ p = 151 ∨ p = 157 ∨
    p = 163 ∨ p = 167 ∨ p = 173 ∨ p = 179 ∨ p = 181 := by
  by_contra h
  simp only [not_or] at h
  interval_cases p <;> first | omega | exact absurd hp (by norm_num)

private lemma h_p3_131 : p3Elim 1016935941044 1016935940956 131 = true := by decide
private lemma h_p3_137 : p3Elim 1016935941044 1016935940956 137 = true := by decide
private lemma h_p3_139 : p3Elim 1016935941044 1016935940956 139 = true := by decide
private lemma h_p3_149 : p3Elim 1016935941044 1016935940956 149 = true := by decide
private lemma h_p3_151 : p3Elim 1016935941044 1016935940956 151 = true := by decide
private lemma h_p3_157 : p3Elim 1016935941044 1016935940956 157 = true := by decide
private lemma h_p3_163 : p3Elim 1016935941044 1016935940956 163 = true := by decide
private lemma h_p3_167 : p3Elim 1016935941044 1016935940956 167 = true := by decide
private lemma h_p3_173 : p3Elim 1016935941044 1016935940956 173 = true := by decide
private lemma h_p3_179 : p3Elim 1016935941044 1016935940956 179 = true := by decide
private lemma h_p3_181 : p3Elim 1016935941044 1016935940956 181 = true := by decide

theorem result : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro m hodd hc6 hge113 h113d h127d hge127 hm3 hm7 _h841 _h6889 hs_e
    _hs3 _hs5 _hs7 _hs17 _hs19 _hs29 _hs31 _hs41 _hs43 _hs53 _hs67 _h13 _h4 heq_raw
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := by omega
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, h27m, hsig_ge] at heq_raw ⊢
    linarith only [heq_raw]
  obtain ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    hp1, hp2, hp3, hp4, hp5, hp6, h1d, h2d, h3d, h4d, h5d, h6d, hpf⟩ :=
    omega6_decompose hc6
  have hodd_p : ∀ {p : ℕ}, p.Prime → p ∣ m → p % 2 = 1 := fun hp hd =>
    Nat.odd_iff.mp (Odd.of_dvd_nat hodd hd)
  have hp3_o := hodd_p hp3 h3d
  have hp4_o := hodd_p hp4 h4d
  have hp5_o := hodd_p hp5 h5d
  have hp6_o := hodd_p hp6 h6d
  have hp1_eq : p1 = 113 := by
    have hmem : 113 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h113d, hm0⟩
    rw [hpf] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hlo : 113 ≤ p1 := hge113 p1 hp1 h1d
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith only [hlo, h12, h23, h34, h45, h56]
  subst hp1_eq
  have hp2_eq : p2 = 127 := by
    have hmem : 127 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h127d, hm0⟩
    rw [hpf] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hlo : 127 ≤ p2 := hge127 p2 hp2 h2d h12
    rcases hmem with h | rfl | rfl | rfl | rfl | rfl
    · linarith only [h, h12]
    · rfl
    · linarith only [hlo, h23]
    · linarith only [hlo, h23, h34]
    · linarith only [hlo, h23, h34, h45]
    · linarith only [hlo, h23, h34, h45, h56]
  subst hp2_eq
  obtain ⟨hm2, hsig⟩ := factor_m6 hm0 hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
  have he_ge1 : ∀ {p : ℕ}, p.Prime → p ∣ m → 1 ≤ m.factorization p := fun hp hd =>
    (hp.dvd_iff_one_le_factorization hm0).mp hd
  have he1_1 := he_ge1 hp1 h1d
  have he3_1 := he_ge1 hp3 h3d
  have he4_1 := he_ge1 hp4 h4d
  have he5_1 := he_ge1 hp5 h5d
  have he6_1 := he_ge1 hp6 h6d
  have he1_2 : 2 ≤ m.factorization 113 := by
    by_contra hlt
    have he1_eq : m.factorization 113 = 1 := by omega
    have hnot991 : ¬ 991 ∣ sigma 1 (m ^ 2) :=
      hs_e 991 (by norm_num) (by norm_num) euler_bad_991
    have hd1 : sigma 1 (113 ^ (2 * m.factorization 113)) ∣ sigma 1 (m ^ 2) := by
      rw [hsig]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _
    rw [he1_eq] at hd1
    have hval : sigma 1 (113 ^ (2 * 1)) = 12883 :=
      sigma_prime_pow_val 113 2 12883 hp1 (by norm_num)
    rw [hval] at hd1
    exact hnot991 (dvd_trans ⟨13, by norm_num⟩ hd1)
  have he2_2 : 2 ≤ m.factorization 127 :=
    (hp2.pow_dvd_iff_le_factorization hm0).mp (hm3 127 hp2 h2d (by decide))
  have hge2_p : ∀ {p : ℕ}, p.Prime → p ∣ m → expGe2Mod p = true → 2 ≤ m.factorization p := by
    intro p hp hd hmod
    simp only [expGe2Mod, Bool.or_eq_true, beq_iff_eq] at hmod
    have hsq : p ^ 2 ∣ m := by
      rcases hmod with (h3 | h72) | h74
      · exact hm3 p hp hd h3
      · exact hm7 p hp hd (Or.inl h72)
      · exact hm7 p hp hd (Or.inr h74)
    exact (hp.pow_dvd_iff_le_factorization hm0).mp hsq
  have hge2_3 := hge2_p hp3 h3d
  have hge2_4 := hge2_p hp4 h4d
  have hge2_5 := hge2_p hp5 h5d
  set A0 := 113 ^ (2 * m.factorization 113) * 127 ^ (2 * m.factorization 127)
  set SA0 := sigma 1 (113 ^ (2 * m.factorization 113)) * sigma 1 (127 ^ (2 * m.factorization 127))
  have hBA0 : B < A0 := by
    have h1 : 113 ^ 4 ≤ 113 ^ (2 * m.factorization 113) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 127 ^ 4 ≤ 127 ^ (2 * m.factorization 127) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hprod : 113 ^ 4 * 127 ^ 4 ≤ A0 := Nat.mul_le_mul h1 h2
    have hB_lt : B < 113 ^ 4 * 127 ^ 4 := by norm_num
    exact lt_of_lt_of_le hB_lt hprod
  have hU0 : B * SA0 ≤ 1016935941044 * A0 := by
    have h0 : B * 1 ≤ B * 1 := le_rfl
    have h1 := ubStep_spec h0 (sigma_prime_pow_mul_sub_le 113 (2 * m.factorization 113) hp1) (by decide)
    have h2 := ubStep_spec h1 (sigma_prime_pow_mul_sub_le 127 (2 * m.factorization 127) hp2) (by decide)
    have heval : ubStep (ubStep B 113 (113 - 1)) 127 (127 - 1) = 1016935941044 := by decide
    rw [heval] at h2
    simpa [A0, SA0, one_mul] using h2
  have hL0 : 1016935940956 * A0 ≤ B * SA0 := by
    have h0 : B * 1 ≤ B * 1 := le_rfl
    have h1 := lbStep_spec h0 (prime_pow_sigma_lower4 hp1 he1_2) (by decide)
    have h2 := lbStep_spec h1 (prime_pow_sigma_lower4 hp2 he2_2) (by decide)
    have heval : lbStep (lbStep B (113 ^ 4 + 113 ^ 3 + 113 ^ 2 + 113 + 1) (113 ^ 4))
        (127 ^ 4 + 127 ^ 3 + 127 ^ 2 + 127 + 1) (127 ^ 4) = 1016935940956 := by decide
    rw [heval] at h2
    simpa [A0, SA0, one_mul] using h2
  have hp3_lt : p3 < 189 := by
    by_contra hge
    clear h1d h2d h3d h4d h5d h6d h113d h127d hge113 hge127 hm3 hm7 hs_e hge2_p hge2_3 hge2_4 hge2_5
    have hp3M : 189 ≤ p3 := by omega
    have hp4M : 191 ≤ p4 := by omega
    have hp5M : 193 ≤ p5 := by omega
    have hp6M : 195 ≤ p6 := by omega
    have hu3 := up_mono (e := m.factorization p3) hp3 (by decide) hp3M
    have hu4 := up_mono (e := m.factorization p4) hp4 (by decide) hp4M
    have hu5 := up_mono (e := m.factorization p5) hp5 (by decide) hp5M
    have hu6 := up_mono (e := m.factorization p6) hp6 (by decide) hp6M
    have hU : (B * 188 * 190 * 192 * 194) * sigma 1 (m ^ 2) ≤
        (1016935941044 * 189 * 191 * 193 * 195) * m ^ 2 := by
      calc (B * 188 * 190 * 192 * 194) * sigma 1 (m ^ 2)
          = ((((B * SA0) * (188 * sigma 1 (p3 ^ (2 * m.factorization p3)))) *
              (190 * sigma 1 (p4 ^ (2 * m.factorization p4)))) *
              (192 * sigma 1 (p5 ^ (2 * m.factorization p5)))) *
              (194 * sigma 1 (p6 ^ (2 * m.factorization p6))) := by rw [hsig]; ring
        _ ≤ ((((1016935941044 * A0) * (189 * p3 ^ (2 * m.factorization p3))) *
              (191 * p4 ^ (2 * m.factorization p4))) *
              (193 * p5 ^ (2 * m.factorization p5))) *
              (195 * p6 ^ (2 * m.factorization p6)) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hU0 hu3) hu4) hu5) hu6
        _ = (1016935941044 * 189 * 191 * 193 * 195) * m ^ 2 := by rw [hm2]; ring
    have hDm : B * 188 * 190 * 192 * 194 < m ^ 2 := by
      have h3le : 188 ≤ p3 ^ (2 * m.factorization p3) :=
        le_trans (by omega) (Nat.le_self_pow (by omega) p3)
      have h4le : 190 ≤ p4 ^ (2 * m.factorization p4) :=
        le_trans (by omega) (Nat.le_self_pow (by omega) p4)
      have h5le : 192 ≤ p5 ^ (2 * m.factorization p5) :=
        le_trans (by omega) (Nat.le_self_pow (by omega) p5)
      have h6le : 194 ≤ p6 ^ (2 * m.factorization p6) :=
        le_trans (by omega) (Nat.le_self_pow (by omega) p6)
      rw [hm2]
      exact Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le
          (Nat.mul_lt_mul_of_lt_of_le
            (Nat.mul_lt_mul_of_lt_of_le hBA0 h3le (pow_pos hp3.pos _))
            h4le (pow_pos hp4.pos _))
          h5le (pow_pos hp5.pos _))
        h6le (pow_pos hp6.pos _)
    exact elim_upper27 hm0 heq hDm hU (by norm_num)
  have hchk : p3Elim 1016935941044 1016935940956 p3 = true := by
    rcases p3_cases_127_189 hp3 h23 hp3_lt with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h_p3_131
    · exact h_p3_137
    · exact h_p3_139
    · exact h_p3_149
    · exact h_p3_151
    · exact h_p3_157
    · exact h_p3_163
    · exact h_p3_167
    · exact h_p3_173
    · exact h_p3_179
    · exact h_p3_181
  exact false_of_p3Elim hm0 hp3 hp4 hp5 hp6 hp3_o hp4_o hp5_o hp6_o h34 h45 h56
    he3_1 he4_1 he5_1 he6_1 hge2_3 hge2_4 hge2_5 hBA0 hU0 hL0 hm2 hsig heq hchk

end Child0

namespace Child1

open ArithmeticFunction

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma mul_sub_one_sigma_prime_pow (p k : ℕ) (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ k) = p ^ (k + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction k with
  | zero =>
    simp only [Nat.reduceAdd, Finset.sum_range_one, pow_zero, mul_one, pow_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hp1 : 1 ≤ p := hp.one_le
    have hpk : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
    have hpk2 : 1 ≤ p ^ (k + 2) := Nat.one_le_pow _ _ hp.pos
    zify [hp1, hpk, hpk2]
    ring

private lemma sigma_prime_pow_val (p k v : ℕ) (hp : p.Prime)
    (hv : (p - 1) * v = p ^ (k + 1) - 1) : sigma 1 (p ^ k) = v := by
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  exact Nat.eq_of_mul_eq_mul_left hpos ((mul_sub_one_sigma_prime_pow p k hp).trans hv.symm)

private lemma sigma_p2e_upper {p e : ℕ} (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ (2 * e)) ≤ p * p ^ (2 * e) := by
  rw [mul_sub_one_sigma_prime_pow p (2 * e) hp, pow_succ']
  exact Nat.sub_le _ _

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

private lemma up_exact1 {p e : ℕ} (hp : p.Prime) (he : e = 1) :
    p ^ 2 * sigma 1 (p ^ (2 * e)) ≤ (p ^ 2 + p + 1) * p ^ (2 * e) := by
  subst he
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [Nat.zero_add, pow_zero, pow_one, mul_one]
  ring_nf; exact le_rfl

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

private lemma lo_e1 {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 2 * sigma 1 (p ^ (2 * e)) := by
  have h := sigma_p2e_lower hp he
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero] at h
  simp only [Nat.zero_add, pow_zero, pow_one, mul_one] at h
  ring_nf at h ⊢; exact h

private lemma lo_e2 {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 4 * sigma 1 (p ^ (2 * e)) := by
  have h := sigma_p2e_lower hp he
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  simp only [Nat.zero_add, pow_zero, pow_one, show (2 : ℕ) * 2 = 4 by rfl] at h
  ring_nf at h ⊢; exact h

private lemma quad_ratio_mono {a b : ℕ} (hab : a ≤ b) :
    (b ^ 2 + b + 1) * a ^ 2 ≤ b ^ 2 * (a ^ 2 + a + 1) := by
  have a1 : b * a ^ 2 ≤ b ^ 2 * a := by
    calc b * a ^ 2 = (b * a) * a := by ring
      _ ≤ (b * b) * a := Nat.mul_le_mul_right a (Nat.mul_le_mul_left b hab)
      _ = b ^ 2 * a := by ring
  have a2 : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab 2
  linarith only [a1, a2]

private lemma lo_step {N0 D0 B0 S0 num den B1 S1 : ℕ}
    (h0 : N0 * B0 ≤ D0 * S0) (h1 : num * B1 ≤ den * S1) :
    (N0 * num) * (B0 * B1) ≤ (D0 * den) * (S0 * S1) := by
  calc (N0 * num) * (B0 * B1) = (N0 * B0) * (num * B1) := by ring
    _ ≤ (D0 * S0) * (den * S1) := Nat.mul_le_mul h0 h1
    _ = (D0 * den) * (S0 * S1) := by ring

private lemma up_step {N0 D0 B0 S0 num den B1 S1 : ℕ}
    (h0 : D0 * S0 ≤ N0 * B0) (h1 : den * S1 ≤ num * B1) :
    (D0 * den) * (S0 * S1) ≤ (N0 * num) * (B0 * B1) := by
  calc (D0 * den) * (S0 * S1) = (D0 * S0) * (den * S1) := by ring
    _ ≤ (N0 * B0) * (num * B1) := Nat.mul_le_mul h0 h1
    _ = (N0 * num) * (B0 * B1) := by ring

private lemma elim_lower27 {m N D : ℕ} (hD : 0 < D)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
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

private lemma elim_upper27 {m N D : ℕ}
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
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

private lemma omega6_decompose {m : ℕ} (hcard : m.primeFactors.card = 6) :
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
      (le_trans hle1 (Nat.le_self_pow (by omega) p1))
  have h2p : q2 - 1 ≤ p2 ^ (2 * m.factorization p2) :=
    le_trans (Nat.sub_le q2 1) (le_trans hle2 (Nat.le_self_pow (by omega) p2))
  have h3p : q3 - 1 ≤ p3 ^ (2 * m.factorization p3) :=
    le_trans (Nat.sub_le q3 1) (le_trans hle3 (Nat.le_self_pow (by omega) p3))
  have h4p : q4 - 1 ≤ p4 ^ (2 * m.factorization p4) :=
    le_trans (Nat.sub_le q4 1) (le_trans hle4 (Nat.le_self_pow (by omega) p4))
  have h5p : q5 - 1 ≤ p5 ^ (2 * m.factorization p5) :=
    le_trans (Nat.sub_le q5 1) (le_trans hle5 (Nat.le_self_pow (by omega) p5))
  have h6p : q6 - 1 ≤ p6 ^ (2 * m.factorization p6) :=
    le_trans (Nat.sub_le q6 1) (le_trans hle6 (Nat.le_self_pow (by omega) p6))
  have hDm : (q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) * (q6 - 1) < m ^ 2 := by
    rw [hmsq]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le h1p h2p (pow_pos hp2.pos _))
        h3p (pow_pos hp3.pos _)) h4p (pow_pos hp4.pos _)) h5p (pow_pos hp5.pos _))
      h6p (pow_pos hp6.pos _)
  exact elim_upper27 heq hm0 hDm hU hrat

private def modPowAux (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e == 0 then 1 % m
    else
      let half := modPowAux a m fuel (e / 2)
      let sq := (half * half) % m
      if e % 2 == 0 then sq else (sq * a) % m

private lemma modPowAux_cast (a m : ℕ) :
    ∀ fuel e : ℕ, e < 2 ^ fuel → ((modPowAux a m fuel e : ℕ) : ZMod m) = (a : ZMod m) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have he0 : e = 0 := by omega
    subst he0
    simp [modPowAux]
  | succ fuel ih =>
    intro e he
    unfold modPowAux
    split_ifs with h0 hev
    · simp only [beq_iff_eq] at h0; subst h0; simp
    · simp only [beq_iff_eq] at hev
      have hhalf : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      have h2 : e / 2 + e / 2 = e := by omega
      rw [ZMod.natCast_mod, Nat.cast_mul, ih (e / 2) hhalf, ← pow_add, h2]
    · simp only [beq_iff_eq] at hev
      have hhalf : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      have h2 : e / 2 + e / 2 + 1 = e := by omega
      rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul,
        ih (e / 2) hhalf, ← pow_add, ← pow_succ, h2]

private lemma euler_bad_991 : (3 : ZMod 991) ^ ((991 - 1) / 2) ≠ 1 := by
  have : NeZero 991 := ⟨by decide⟩
  have hcast := modPowAux_cast 3 991 10 ((991 - 1) / 2) (by decide)
  have hval : modPowAux 3 991 10 ((991 - 1) / 2) = 990 := by decide
  rw [hval] at hcast
  intro h
  change ((3 : ℕ) : ZMod 991) ^ ((991 - 1) / 2) = 1 at h
  rw [← hcast] at h
  change ((990 : ℕ) : ZMod 991) = ((1 : ℕ) : ZMod 991) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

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

private def hasSmallDiv (n : ℕ) : List ℕ → Bool
  | [] => false
  | d :: ds => (d < n && n % d == 0) || hasSmallDiv n ds

private lemma not_prime_of_hasSmallDiv {n : ℕ} {ds : List ℕ}
    (h : hasSmallDiv n ds = true) (hds : ∀ d ∈ ds, 2 ≤ d) : ¬ n.Prime := by
  induction ds with
  | nil => simp [hasSmallDiv] at h
  | cons d ds ih =>
    simp only [hasSmallDiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    rcases h with ⟨hlt, hmod⟩ | hrest
    · intro hp
      have hd2 : 2 ≤ d := hds d (by simp)
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
    · exact ih hrest (fun x hx => hds x (by simp [hx]))

private def smallDivs17 : List ℕ := [2, 3, 5, 7, 11, 13, 17]
private def p6SmallDivs : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

private lemma smallDivs17_ge2 : ∀ d ∈ smallDivs17, 2 ≤ d := by decide
private lemma p6SmallDivs_ge2 : ∀ d ∈ p6SmallDivs, 2 ≤ d := by decide

private def P293 : List ℕ :=
  [131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
   211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]

private def P2 : List ℕ := P293.filter (· ≤ 163)
private def P3 : List ℕ := P293.filter (· ≤ 179)
private def P4 : List ℕ := P293.filter (· ≤ 199)

private lemma all_P293_ok :
    (List.range 163).all (fun i => P293.contains (131 + i) || hasSmallDiv (131 + i) smallDivs17) = true := by
  decide

private lemma mem_P293 {p : ℕ} (hp : p.Prime) (hlo : 131 ≤ p) (hhi : p ≤ 293) : p ∈ P293 := by
  have hi : p - 131 ∈ List.range 163 := List.mem_range.mpr (by omega)
  have h := (List.all_eq_true.mp all_P293_ok) (p - 131) hi
  have heq : 131 + (p - 131) = p := by omega
  rw [heq] at h
  simp only [Bool.or_eq_true] at h
  rcases h with hmem | hdiv
  · exact List.contains_iff_mem.mp hmem
  · exact absurd hp (not_prime_of_hasSmallDiv hdiv smallDivs17_ge2)

private def isForced2 (p : ℕ) : Bool :=
  p == 113 || p % 3 == 1 || p % 7 == 2 || p % 7 == 4

private def loN (p : ℕ) : ℕ :=
  if isForced2 p then p ^ 4 + p ^ 3 + p ^ 2 + p + 1 else p ^ 2 + p + 1

private def loD (p : ℕ) : ℕ :=
  if isForced2 p then p ^ 4 else p ^ 2

private lemma loD_pos {p : ℕ} (hp : p.Prime) : 0 < loD p := by
  unfold loD
  split_ifs <;> exact pow_pos hp.pos _

private lemma lo_bound_prime {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime) (hd : p ∣ m)
    (he113 : p = 113 → 2 ≤ m.factorization p)
    (hm3 : ∀ q : ℕ, q.Prime → q ∣ m → q % 3 = 1 → q ^ 2 ∣ m)
    (hm7 : ∀ q : ℕ, q.Prime → q ∣ m → (q % 7 = 2 ∨ q % 7 = 4) → q ^ 2 ∣ m) :
    loN p * p ^ (2 * m.factorization p) ≤ loD p * sigma 1 (p ^ (2 * m.factorization p)) := by
  unfold loN loD
  split_ifs with hf
  · have he2 : 2 ≤ m.factorization p := by
      unfold isForced2 at hf
      simp only [Bool.or_eq_true, beq_iff_eq] at hf
      rcases hf with ((h113 | h3) | h72) | h74
      · exact he113 h113
      · exact (hp.pow_dvd_iff_le_factorization hm0).mp (hm3 p hp hd h3)
      · exact (hp.pow_dvd_iff_le_factorization hm0).mp (hm7 p hp hd (Or.inl h72))
      · exact (hp.pow_dvd_iff_le_factorization hm0).mp (hm7 p hp hd (Or.inr h74))
    exact lo_e2 hp he2
  · have he1 : 1 ≤ m.factorization p := (hp.dvd_iff_one_le_factorization hm0).mp hd
    exact lo_e1 hp he1

private def survivors : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(131, 137, 139, 167, 1571),
   (131, 137, 139, 277, 331),
   (131, 137, 149, 211, 421),
   (131, 151, 157, 181, 383)]

private def checkP6 (L5 D5 p2 p3 p4 p5 : ℕ) (S : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, u =>
    if u ≤ p5 then true
    else if decide (27 * (D5 * u ^ 2) ≤ 26 * (L5 * (u ^ 2 + u + 1))) then true
    else if hasSmallDiv u p6SmallDivs then checkP6 L5 D5 p2 p3 p4 p5 S fuel (u - 1)
    else if S.contains (p2, p3, p4, p5, u) then checkP6 L5 D5 p2 p3 p4 p5 S fuel (u - 1)
    else false

private lemma mem_of_checkP6 {L5 D5 p2 p3 p4 p5 p6 : ℕ} {S : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hp6 : p6.Prime) (h56 : p5 < p6)
    (hlo : 26 * (L5 * (p6 ^ 2 + p6 + 1)) < 27 * (D5 * p6 ^ 2)) :
    ∀ fuel u : ℕ, p6 ≤ u → checkP6 L5 D5 p2 p3 p4 p5 S fuel u = true →
      (p2, p3, p4, p5, p6) ∈ S := by
  intro fuel
  induction fuel with
  | zero =>
    intro u _ h
    simp [checkP6] at h
  | succ fuel ih =>
    intro u hle h
    unfold checkP6 at h
    split_ifs at h with hup hlb hdiv hmem
    · omega
    · simp only [decide_eq_true_eq] at hlb
      have hq := quad_ratio_mono hle
      have h1 : 27 * (D5 * u ^ 2) * p6 ^ 2 ≤ 26 * (L5 * (u ^ 2 + u + 1)) * p6 ^ 2 :=
        Nat.mul_le_mul_right _ hlb
      have h2 : 26 * (L5 * (u ^ 2 + u + 1)) * p6 ^ 2 ≤
          26 * (L5 * (p6 ^ 2 + p6 + 1)) * u ^ 2 := by
        calc 26 * (L5 * (u ^ 2 + u + 1)) * p6 ^ 2
            = (26 * L5) * ((u ^ 2 + u + 1) * p6 ^ 2) := by ring
          _ ≤ (26 * L5) * (u ^ 2 * (p6 ^ 2 + p6 + 1)) := Nat.mul_le_mul_left _ hq
          _ = 26 * (L5 * (p6 ^ 2 + p6 + 1)) * u ^ 2 := by ring
      have h3 : 26 * (L5 * (p6 ^ 2 + p6 + 1)) * u ^ 2 < 27 * (D5 * p6 ^ 2) * u ^ 2 :=
        Nat.mul_lt_mul_of_pos_right hlo (pow_pos (lt_of_lt_of_le hp6.pos hle) 2)
      have h4 : 27 * (D5 * u ^ 2) * p6 ^ 2 = 27 * (D5 * p6 ^ 2) * u ^ 2 := by ring
      omega
    · have hne : p6 ≠ u := fun heq => not_prime_of_hasSmallDiv hdiv p6SmallDivs_ge2 (heq ▸ hp6)
      exact ih (u - 1) (by omega) h
    · by_cases heq : p6 = u
      · rw [heq]; exact List.contains_iff_mem.mp hmem
      · exact ih (u - 1) (by omega) h

private def check4 (p2 p3 p4 p5 : ℕ) : Bool :=
  let U5 := 113 * p2 * p3 * p4 * p5
  let V5 := 112 * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)
  if 26 * U5 * (p5 + 2) < 27 * V5 * (p5 + 1) then true
  else
    let L5 := loN 113 * loN p2 * loN p3 * loN p4 * loN p5
    let D5 := loD 113 * loD p2 * loD p3 * loD p4 * loD p5
    if 27 * D5 ≤ 26 * L5 then true
    else
      let num := 27 * V5
      let prod := 26 * U5
      if num ≤ prod then false
      else checkP6 L5 D5 p2 p3 p4 p5 survivors 10 (num / (num - prod))

private def checkAll : Bool :=
  P2.all fun p2 =>
    P3.all fun p3 =>
      if p2 < p3 then
        P4.all fun p4 =>
          if p3 < p4 then
            P293.all fun p5 =>
              if p4 < p5 then check4 p2 p3 p4 p5 else true
          else true
      else true

private lemma checkAll_true : checkAll = true := by decide

private lemma gap_131_137 {q : ℕ} (hq : q.Prime) (h : 131 < q) : 137 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_137_139 {q : ℕ} (hq : q.Prime) (h : 137 < q) : 139 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q; exact absurd hq (by norm_num)

private lemma gap_163_167 {q : ℕ} (hq : q.Prime) (h : 163 < q) : 167 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_167_173 {q : ℕ} (hq : q.Prime) (h : 167 < q) : 173 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_173_179 {q : ℕ} (hq : q.Prime) (h : 173 < q) : 179 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_179_181 {q : ℕ} (hq : q.Prime) (h : 179 < q) : 181 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q; exact absurd hq (by norm_num)

private lemma gap_181_191 {q : ℕ} (hq : q.Prime) (h : 181 < q) : 191 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_191_193 {q : ℕ} (hq : q.Prime) (h : 191 < q) : 193 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q; exact absurd hq (by norm_num)

private lemma gap_193_197 {q : ℕ} (hq : q.Prime) (h : 193 < q) : 197 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_199_211 {q : ℕ} (hq : q.Prime) (h : 199 < q) : 211 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_211_223 {q : ℕ} (hq : q.Prime) (h : 211 < q) : 223 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_223_227 {q : ℕ} (hq : q.Prime) (h : 223 < q) : 227 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_293_307 {q : ℕ} (hq : q.Prime) (h : 293 < q) : 307 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_307_311 {q : ℕ} (hq : q.Prime) (h : 307 < q) : 311 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q <;> exact absurd hq (by norm_num)

private lemma close_split_p2 {m p3 p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h23 : 131 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : m.primeFactors = {113, 131, p3, p4, p5, p6})
    (he1 : 2 ≤ m.factorization 113) (he3 : 2 ≤ m.factorization p3)
    (he4 : 2 ≤ m.factorization p4) (he5 : 2 ≤ m.factorization p5)
    (he6 : 1 ≤ m.factorization p6)
    (hlo_ok : 27 * (113 ^ 4 * 131 ^ 4 * p3 ^ 4 * p4 ^ 4 * p5 ^ 4 * p6 ^ 2) ≤
      26 * ((113 ^ 4 + 113 ^ 3 + 113 ^ 2 + 113 + 1) * (131 ^ 4 + 131 ^ 3 + 131 ^ 2 + 131 + 1) *
        (p3 ^ 4 + p3 ^ 3 + p3 ^ 2 + p3 + 1) * (p4 ^ 4 + p4 ^ 3 + p4 ^ 2 + p4 + 1) *
        (p5 ^ 4 + p5 ^ 3 + p5 ^ 2 + p5 + 1) * (p6 ^ 2 + p6 + 1)))
    (hup_ok : 26 * (113 * (131 ^ 2 + 131 + 1) * p3 * p4 * p5 * p6) <
      27 * (112 * 131 ^ 2 * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1))) : False := by
  have hp1 : Nat.Prime 113 := by norm_num
  have hp2 : Nat.Prime 131 := by norm_num
  obtain ⟨hmsq, hs0⟩ := factor_m6 hm0 hp1 hp2 hp3 hp4 hp5 hp6 (by decide) h23 h34 h45 h56 hpf
  have he2_1 : 1 ≤ m.factorization 131 :=
    (hp2.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp))
  by_cases he2 : m.factorization 131 = 1
  · have hu1 := up_mono (e := m.factorization 113) hp1 (by decide : 1 < 113) le_rfl
    have hu2 := up_exact1 hp2 he2
    have hu3 := up_mono (e := m.factorization p3) hp3 hp3.one_lt le_rfl
    have hu4 := up_mono (e := m.factorization p4) hp4 hp4.one_lt le_rfl
    have hu5 := up_mono (e := m.factorization p5) hp5 hp5.one_lt le_rfl
    have hu6 := up_mono (e := m.factorization p6) hp6 hp6.one_lt le_rfl
    have hU := up_step (up_step (up_step (up_step (up_step hu1 hu2) hu3) hu4) hu5) hu6
    rw [← hmsq, ← hs0] at hU
    have h1p : 112 < 113 ^ (2 * m.factorization 113) :=
      lt_of_lt_of_le (by decide) (Nat.le_self_pow (by omega) 113)
    have h2p : 131 ^ 2 ≤ 131 ^ (2 * m.factorization 131) := by rw [he2]
    have h3p : p3 - 1 ≤ p3 ^ (2 * m.factorization p3) :=
      le_trans (Nat.sub_le p3 1) (Nat.le_self_pow (by omega) p3)
    have h4p : p4 - 1 ≤ p4 ^ (2 * m.factorization p4) :=
      le_trans (Nat.sub_le p4 1) (Nat.le_self_pow (by omega) p4)
    have h5p : p5 - 1 ≤ p5 ^ (2 * m.factorization p5) :=
      le_trans (Nat.sub_le p5 1) (Nat.le_self_pow (by omega) p5)
    have h6p : p6 - 1 ≤ p6 ^ (2 * m.factorization p6) :=
      le_trans (Nat.sub_le p6 1) (Nat.le_self_pow (by omega) p6)
    have hDm : 112 * 131 ^ 2 * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) < m ^ 2 := by
      rw [hmsq]
      exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
          (Nat.mul_lt_mul_of_lt_of_le h1p h2p (pow_pos hp2.pos _))
          h3p (pow_pos hp3.pos _)) h4p (pow_pos hp4.pos _)) h5p (pow_pos hp5.pos _))
        h6p (pow_pos hp6.pos _)
    exact elim_upper27 heq hm0 hDm hU hup_ok
  · have he2_2 : 2 ≤ m.factorization 131 := by omega
    have hl1 := lo_e2 hp1 he1
    have hl2 := lo_e2 hp2 he2_2
    have hl3 := lo_e2 hp3 he3
    have hl4 := lo_e2 hp4 he4
    have hl5 := lo_e2 hp5 he5
    have hl6 := lo_e1 hp6 he6
    have hL := lo_step (lo_step (lo_step (lo_step (lo_step hl1 hl2) hl3) hl4) hl5) hl6
    rw [← hmsq, ← hs0] at hL
    have hDpos : 0 < 113 ^ 4 * 131 ^ 4 * p3 ^ 4 * p4 ^ 4 * p5 ^ 4 * p6 ^ 2 := by
      have := hp3.pos; have := hp4.pos; have := hp5.pos; have := hp6.pos
      positivity
    exact elim_lower27 hDpos heq hm0 hL hlo_ok

private lemma close_case1 {m : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hpf : m.primeFactors = {113, 131, 137, 139, 167, 1571})
    (he1 : 2 ≤ m.factorization 113) (he3 : 2 ≤ m.factorization 137)
    (he4 : 2 ≤ m.factorization 139) : False := by
  have hp1 : Nat.Prime 113 := by norm_num
  have hp2 : Nat.Prime 131 := by norm_num
  have hp3 : Nat.Prime 137 := by norm_num
  have hp4 : Nat.Prime 139 := by norm_num
  have hp5 : Nat.Prime 167 := by norm_num
  have hp6 : Nat.Prime 1571 := by norm_num
  obtain ⟨hmsq, hs0⟩ := factor_m6 hm0 hp1 hp2 hp3 hp4 hp5 hp6
    (by decide) (by decide) (by decide) (by decide) (by decide) hpf
  have he2_1 : 1 ≤ m.factorization 131 :=
    (hp2.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp))
  have he5_1 : 1 ≤ m.factorization 167 :=
    (hp5.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp))
  have he6_1 : 1 ≤ m.factorization 1571 :=
    (hp6.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp))
  by_cases he2 : m.factorization 131 = 1
  · by_cases he5 : m.factorization 167 = 1
    · have hu1 := up_mono (e := m.factorization 113) hp1 (by decide : 1 < 113) le_rfl
      have hu2 := up_exact1 hp2 he2
      have hu3 := up_mono (e := m.factorization 137) hp3 (by decide : 1 < 137) le_rfl
      have hu4 := up_mono (e := m.factorization 139) hp4 (by decide : 1 < 139) le_rfl
      have hu5 := up_exact1 hp5 he5
      have hu6 := up_mono (e := m.factorization 1571) hp6 (by decide : 1 < 1571) le_rfl
      have hU := up_step (up_step (up_step (up_step (up_step hu1 hu2) hu3) hu4) hu5) hu6
      rw [← hmsq, ← hs0] at hU
      have h1p : 112 < 113 ^ (2 * m.factorization 113) :=
        lt_of_lt_of_le (by decide) (Nat.le_self_pow (by omega) 113)
      have h2p : 131 ^ 2 ≤ 131 ^ (2 * m.factorization 131) := by rw [he2]
      have h3p : 136 ≤ 137 ^ (2 * m.factorization 137) :=
        le_trans (by decide) (Nat.le_self_pow (by omega) 137)
      have h4p : 138 ≤ 139 ^ (2 * m.factorization 139) :=
        le_trans (by decide) (Nat.le_self_pow (by omega) 139)
      have h5p : 167 ^ 2 ≤ 167 ^ (2 * m.factorization 167) := by rw [he5]
      have h6p : 1570 ≤ 1571 ^ (2 * m.factorization 1571) :=
        le_trans (by decide) (Nat.le_self_pow (by omega) 1571)
      have hDm : 112 * 131 ^ 2 * 136 * 138 * 167 ^ 2 * 1570 < m ^ 2 := by
        rw [hmsq]
        exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
          (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
            (Nat.mul_lt_mul_of_lt_of_le h1p h2p (pow_pos hp2.pos _))
            h3p (pow_pos hp3.pos _)) h4p (pow_pos hp4.pos _)) h5p (pow_pos hp5.pos _))
          h6p (pow_pos hp6.pos _)
      exact elim_upper27 heq hm0 hDm hU (by decide)
    · have he5_2 : 2 ≤ m.factorization 167 := by omega
      have hL := lo_step (lo_step (lo_step (lo_step (lo_step
        (lo_e2 hp1 he1) (lo_e1 hp2 he2_1)) (lo_e2 hp3 he3)) (lo_e2 hp4 he4))
        (lo_e2 hp5 he5_2)) (lo_e1 hp6 he6_1)
      rw [← hmsq, ← hs0] at hL
      exact elim_lower27 (by decide) heq hm0 hL (by decide)
  · have he2_2 : 2 ≤ m.factorization 131 := by omega
    have hL := lo_step (lo_step (lo_step (lo_step (lo_step
      (lo_e2 hp1 he1) (lo_e2 hp2 he2_2)) (lo_e2 hp3 he3)) (lo_e2 hp4 he4))
      (lo_e1 hp5 he5_1)) (lo_e1 hp6 he6_1)
    rw [← hmsq, ← hs0] at hL
    exact elim_lower27 (by decide) heq hm0 hL (by decide)

theorem result : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro m hodd hc6 hge h113 hge131 hm3 hm7 _h841 _h6889 hs_e
    _hs3 _hs5 _hs7 _hs17 _hs19 _hs29 _hs31 _hs41 _hs43 _hs53 _hs67 _h13 _h4 heq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  obtain ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    hp1, hp2, hp3, hp4, hp5, hp6, h1d, h2d, h3d, h4d, h5d, h6d, hpf⟩ :=
    omega6_decompose hc6
  have hp1_113 : p1 = 113 := by
    have hlo : 113 ≤ p1 := hge p1 hp1 h1d
    have hmem : 113 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h113, hm0⟩
    rw [hpf] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  subst hp1_113
  have hp2_ge : 131 ≤ p2 := hge131 p2 hp2 h2d h12
  have he113 : 2 ≤ m.factorization 113 := by
    have h1 : 1 ≤ m.factorization 113 := (hp1.dvd_iff_one_le_factorization hm0).mp h1d
    have hne : m.factorization 113 ≠ 1 := by
      intro hfa
      have hbad991 : ¬ 991 ∣ sigma 1 (m ^ 2) := hs_e 991 (by norm_num) (by decide) euler_bad_991
      have hsig : sigma 1 (113 ^ (2 * 1)) = 991 * 13 :=
        sigma_prime_pow_val 113 2 (991 * 13) hp1 (by decide)
      exact hbad991 (dvd_sigma_of_factorization_eq hm0 hp1 hfa (hsig ▸ ⟨13, rfl⟩))
    omega
  have hp2_le : p2 ≤ 163 := by
    by_contra hgt
    have q2 : 167 ≤ p2 := gap_163_167 hp2 (by omega)
    have q3 : 173 ≤ p3 := gap_167_173 hp3 (by omega)
    have q4 : 179 ≤ p4 := gap_173_179 hp4 (by omega)
    have q5 : 181 ≤ p5 := gap_179_181 hp5 (by omega)
    have q6 : 191 ≤ p6 := gap_181_191 hp6 (by omega)
    exact elim_upper_m6 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      le_rfl q2 q3 q4 q5 q6 (by decide)
  have hp3_le : p3 ≤ 179 := by
    by_contra hgt
    have q3 : 181 ≤ p3 := gap_179_181 hp3 (by omega)
    have q4 : 191 ≤ p4 := gap_181_191 hp4 (by omega)
    have q5 : 193 ≤ p5 := gap_191_193 hp5 (by omega)
    have q6 : 197 ≤ p6 := gap_193_197 hp6 (by omega)
    exact elim_upper_m6 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      le_rfl hp2_ge q3 q4 q5 q6 (by decide)
  have hp4_le : p4 ≤ 199 := by
    by_contra hgt
    have q3 : 137 ≤ p3 := gap_131_137 hp3 (by omega)
    have q4 : 211 ≤ p4 := gap_199_211 hp4 (by omega)
    have q5 : 223 ≤ p5 := gap_211_223 hp5 (by omega)
    have q6 : 227 ≤ p6 := gap_223_227 hp6 (by omega)
    exact elim_upper_m6 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      le_rfl hp2_ge q3 q4 q5 q6 (by decide)
  have hp5_le : p5 ≤ 293 := by
    by_contra hgt
    have q3 : 137 ≤ p3 := gap_131_137 hp3 (by omega)
    have q4 : 139 ≤ p4 := gap_137_139 hp4 (by omega)
    have q5 : 307 ≤ p5 := gap_293_307 hp5 (by omega)
    have q6 : 311 ≤ p6 := gap_307_311 hp6 (by omega)
    exact elim_upper_m6 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      le_rfl hp2_ge q3 q4 q5 q6 (by decide)
  have hp2_mem : p2 ∈ P2 :=
    List.mem_filter.mpr ⟨mem_P293 hp2 hp2_ge (by omega), decide_eq_true hp2_le⟩
  have hp3_mem : p3 ∈ P3 :=
    List.mem_filter.mpr ⟨mem_P293 hp3 (by omega) (by omega), decide_eq_true hp3_le⟩
  have hp4_mem : p4 ∈ P4 :=
    List.mem_filter.mpr ⟨mem_P293 hp4 (by omega) (by omega), decide_eq_true hp4_le⟩
  have hp5_mem : p5 ∈ P293 := mem_P293 hp5 (by omega) hp5_le
  have hchk : check4 p2 p3 p4 p5 = true := by
    have h1 := (List.all_eq_true.mp checkAll_true) p2 hp2_mem
    have h2 := (List.all_eq_true.mp h1) p3 hp3_mem
    simp only [h23, ↓reduceIte] at h2
    have h3 := (List.all_eq_true.mp h2) p4 hp4_mem
    simp only [h34, ↓reduceIte] at h3
    have h4 := (List.all_eq_true.mp h3) p5 hp5_mem
    simp only [h45, ↓reduceIte] at h4
    exact h4
  have hp5_odd : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
  have hp6_odd : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
  have hp52_le : p5 + 2 ≤ p6 := by omega
  have hU_not : ¬ (26 * (113 * p2 * p3 * p4 * p5) * (p5 + 2) <
      27 * (112 * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)) * (p5 + 1)) := by
    intro hlt
    have hrat : 26 * (113 * p2 * p3 * p4 * p5 * (p5 + 2)) <
        27 * ((113 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * ((p5 + 2) - 1)) := by
      simpa only [mul_assoc, show (113 : ℕ) - 1 = 112 by rfl,
        show p5 + 2 - 1 = p5 + 1 by omega] using hlt
    exact elim_upper_m6 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by decide) hp2.one_lt hp3.one_lt hp4.one_lt hp5.one_lt (by omega)
      le_rfl le_rfl le_rfl le_rfl le_rfl hp52_le hrat
  have hup6 : 27 * ((112 * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)) * (p6 - 1)) ≤
      26 * ((113 * p2 * p3 * p4 * p5) * p6) := by
    by_contra hlt
    have hrat : 26 * (113 * p2 * p3 * p4 * p5 * p6) <
        27 * ((113 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1)) := by
      have : 113 - 1 = 112 := rfl
      rw [this]
      omega
    exact elim_upper_m6 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by decide) hp2.one_lt hp3.one_lt hp4.one_lt hp5.one_lt hp6.one_lt
      le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl hrat
  set L5 := loN 113 * loN p2 * loN p3 * loN p4 * loN p5
  set D5 := loD 113 * loD p2 * loD p3 * loD p4 * loD p5
  have hD5_pos : 0 < D5 := by
    have := loD_pos hp1; have := loD_pos hp2; have := loD_pos hp3
    have := loD_pos hp4; have := loD_pos hp5
    positivity
  have hlo6 : 26 * (L5 * (p6 ^ 2 + p6 + 1)) < 27 * (D5 * p6 ^ 2) := by
    by_contra hge_lo
    obtain ⟨hmsq, hs0⟩ := factor_m6 hm0 hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
    have hl1 := lo_bound_prime hm0 hp1 h1d (fun _ => he113) hm3 hm7
    have hl2 := lo_bound_prime hm0 hp2 h2d (fun h => by omega) hm3 hm7
    have hl3 := lo_bound_prime hm0 hp3 h3d (fun h => by omega) hm3 hm7
    have hl4 := lo_bound_prime hm0 hp4 h4d (fun h => by omega) hm3 hm7
    have hl5 := lo_bound_prime hm0 hp5 h5d (fun h => by omega) hm3 hm7
    have he6 : 1 ≤ m.factorization p6 := (hp6.dvd_iff_one_le_factorization hm0).mp h6d
    have hl6 := lo_e1 hp6 he6
    have hL := lo_step (lo_step (lo_step (lo_step (lo_step hl1 hl2) hl3) hl4) hl5) hl6
    rw [← hmsq, ← hs0] at hL
    have hDp : 0 < D5 * p6 ^ 2 := Nat.mul_pos hD5_pos (pow_pos hp6.pos 2)
    exact elim_lower27 hDp heq hm0 hL (not_lt.mp hge_lo)
  have hL5_lt : ¬ (27 * D5 ≤ 26 * L5) := by
    intro hle
    have h1 : 27 * (D5 * p6 ^ 2) ≤ 26 * (L5 * p6 ^ 2) := by
      calc 27 * (D5 * p6 ^ 2) = (27 * D5) * p6 ^ 2 := by ring
        _ ≤ (26 * L5) * p6 ^ 2 := Nat.mul_le_mul_right _ hle
        _ = 26 * (L5 * p6 ^ 2) := by ring
    have h2 : 26 * (L5 * p6 ^ 2) ≤ 26 * (L5 * (p6 ^ 2 + p6 + 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    omega
  have hsurv : (p2, p3, p4, p5, p6) ∈ survivors := by
    unfold check4 at hchk
    dsimp only at hchk
    rw [if_neg hU_not, if_neg hL5_lt] at hchk
    set U5 := 113 * p2 * p3 * p4 * p5
    set V5 := 112 * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)
    by_cases hnp : 27 * V5 ≤ 26 * U5
    · rw [if_pos hnp] at hchk; simp at hchk
    · rw [if_neg hnp] at hchk
      have hgt : 26 * U5 < 27 * V5 := Nat.lt_of_not_ge hnp
      have hden_pos : 0 < 27 * V5 - 26 * U5 := by omega
      have hmul : (27 * V5 - 26 * U5) * p6 ≤ 27 * V5 := by
        have hp6_1 : 1 ≤ p6 := hp6.one_le
        zify [hp6_1, hgt.le] at hup6 ⊢
        nlinarith only [hup6]
      have hp6_le : p6 ≤ (27 * V5) / (27 * V5 - 26 * U5) :=
        (Nat.le_div_iff_mul_le hden_pos).mpr (by rw [mul_comm]; exact hmul)
      exact mem_of_checkP6 hp6 h56 hlo6 10 _ hp6_le hchk
  simp only [survivors, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hsurv
  rcases hsurv with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · have he3 : 2 ≤ m.factorization 137 :=
      (hp3.pow_dvd_iff_le_factorization hm0).mp (hm7 137 hp3 h3d (Or.inr (by decide)))
    have he4 : 2 ≤ m.factorization 139 :=
      (hp4.pow_dvd_iff_le_factorization hm0).mp (hm3 139 hp4 h4d (by decide))
    exact close_case1 hm0 heq hpf he113 he3 he4
  · have he3 : 2 ≤ m.factorization 137 :=
      (hp3.pow_dvd_iff_le_factorization hm0).mp (hm7 137 hp3 h3d (Or.inr (by decide)))
    have he4 : 2 ≤ m.factorization 139 :=
      (hp4.pow_dvd_iff_le_factorization hm0).mp (hm3 139 hp4 h4d (by decide))
    have he5 : 2 ≤ m.factorization 277 :=
      (hp5.pow_dvd_iff_le_factorization hm0).mp (hm3 277 hp5 h5d (by decide))
    have he6 : 1 ≤ m.factorization 331 := (hp6.dvd_iff_one_le_factorization hm0).mp h6d
    exact close_split_p2 hm0 heq hp3 hp4 hp5 hp6 h23 h34 h45 h56 hpf
      he113 he3 he4 he5 he6 (by decide) (by decide)
  · have he3 : 2 ≤ m.factorization 137 :=
      (hp3.pow_dvd_iff_le_factorization hm0).mp (hm7 137 hp3 h3d (Or.inr (by decide)))
    have he4 : 2 ≤ m.factorization 149 :=
      (hp4.pow_dvd_iff_le_factorization hm0).mp (hm7 149 hp4 h4d (Or.inl (by decide)))
    have he5 : 2 ≤ m.factorization 211 :=
      (hp5.pow_dvd_iff_le_factorization hm0).mp (hm3 211 hp5 h5d (by decide))
    have he6 : 1 ≤ m.factorization 421 := (hp6.dvd_iff_one_le_factorization hm0).mp h6d
    exact close_split_p2 hm0 heq hp3 hp4 hp5 hp6 h23 h34 h45 h56 hpf
      he113 he3 he4 he5 he6 (by decide) (by decide)
  · have he3 : 2 ≤ m.factorization 151 :=
      (hp3.pow_dvd_iff_le_factorization hm0).mp (hm3 151 hp3 h3d (by decide))
    have he4 : 2 ≤ m.factorization 157 :=
      (hp4.pow_dvd_iff_le_factorization hm0).mp (hm3 157 hp4 h4d (by decide))
    have he5 : 2 ≤ m.factorization 181 :=
      (hp5.pow_dvd_iff_le_factorization hm0).mp (hm3 181 hp5 h5d (by decide))
    have he6 : 1 ≤ m.factorization 383 := (hp6.dvd_iff_one_le_factorization hm0).mp h6d
    exact close_split_p2 hm0 heq hp3 hp4 hp5 hp6 h23 h34 h45 h56 hpf
      he113 he3 he4 he5 he6 (by decide) (by decide)

end Child1

namespace Child2

open ArithmeticFunction

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma mul_sub_one_sigma_prime_pow (p k : ℕ) (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ k) = p ^ (k + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction k with
  | zero =>
    simp only [Nat.reduceAdd, Finset.sum_range_one, pow_zero, mul_one, pow_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hp1 : 1 ≤ p := hp.one_le
    have hpk : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
    have hpk2 : 1 ≤ p ^ (k + 2) := Nat.one_le_pow _ _ hp.pos
    zify [hp1, hpk, hpk2]
    ring

private lemma sigma_prime_pow_val (p k v : ℕ) (hp : p.Prime)
    (hv : (p - 1) * v = p ^ (k + 1) - 1) : sigma 1 (p ^ k) = v := by
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  exact Nat.eq_of_mul_eq_mul_left hpos ((mul_sub_one_sigma_prime_pow p k hp).trans hv.symm)

private lemma sigma_prime_pow_mul_sub_le (p k : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ k) * (p - 1) ≤ p * p ^ k := by
  rw [mul_comm, mul_sub_one_sigma_prime_pow p k hp, pow_succ']
  exact Nat.sub_le _ _

private lemma sigma_prime_pow_mono (p a b : ℕ) (hp : p.Prime) (hab : a ≤ b) :
    sigma 1 (p ^ a) * p ^ b ≤ sigma 1 (p ^ b) * p ^ a := by
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  apply Nat.le_of_mul_le_mul_left _ hpos
  have ha : (p - 1) * sigma 1 (p ^ a) = p ^ (a + 1) - 1 := mul_sub_one_sigma_prime_pow p a hp
  have hb : (p - 1) * sigma 1 (p ^ b) = p ^ (b + 1) - 1 := mul_sub_one_sigma_prime_pow p b hp
  rw [← mul_assoc, ha, ← mul_assoc, hb]
  have hpow_le : p ^ a ≤ p ^ b := Nat.pow_le_pow_right hp.pos hab
  have h1a : 1 ≤ p ^ (a + 1) := Nat.one_le_pow _ _ hp.pos
  have h1b : 1 ≤ p ^ (b + 1) := Nat.one_le_pow _ _ hp.pos
  zify [h1a, h1b]
  have hpow_le_z : (p : ℤ) ^ a ≤ (p : ℤ) ^ b := by exact_mod_cast hpow_le
  have hring : (p : ℤ) ^ (a + 1) * (p : ℤ) ^ b = (p : ℤ) ^ (b + 1) * (p : ℤ) ^ a := by ring
  nlinarith

private lemma quad_ratio_mono {a b : ℕ} (hab : a ≤ b) :
    (b ^ 2 + b + 1) * a ^ 2 ≤ b ^ 2 * (a ^ 2 + a + 1) := by
  have a1 : b * a ^ 2 ≤ b ^ 2 * a := by
    calc b * a ^ 2 = (b * a) * a := by ring
      _ ≤ (b * b) * a := Nat.mul_le_mul_right a (Nat.mul_le_mul_left b hab)
      _ = b ^ 2 * a := by ring
  have a2 : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab 2
  linarith only [a1, a2]

private lemma ub_gen_factor (p e : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ (2 * e)) * (p - 1) ≤ p * p ^ (2 * e) :=
  sigma_prime_pow_mul_sub_le p (2 * e) hp

private lemma ub_eq1_factor {p e : ℕ} (hp : p.Prime) (he : e = 1) :
    sigma 1 (p ^ (2 * e)) * p ^ 2 ≤ (p ^ 2 + p + 1) * p ^ (2 * e) := by
  rw [he, mul_one]
  have hsig : sigma 1 (p ^ 2) = p ^ 2 + p + 1 := by
    apply sigma_prime_pow_val p 2 (p ^ 2 + p + 1) hp
    have hp1 : 1 ≤ p := hp.one_le
    have hp3 : 1 ≤ p ^ 3 := Nat.one_le_pow _ _ hp.pos
    zify [hp1, hp3]; ring
  rw [hsig]

private lemma lb_ge1_factor {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 2 * sigma 1 (p ^ (2 * e)) := by
  have hsig : sigma 1 (p ^ 2) = p ^ 2 + p + 1 := by
    apply sigma_prime_pow_val p 2 (p ^ 2 + p + 1) hp
    have hp1 : 1 ≤ p := hp.one_le
    have hp3 : 1 ≤ p ^ 3 := Nat.one_le_pow _ _ hp.pos
    zify [hp1, hp3]; ring
  have hm := sigma_prime_pow_mono p 2 (2 * e) hp (by omega)
  rw [hsig] at hm
  simpa [mul_comm] using hm

private lemma lb_ge2_factor {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 4 * sigma 1 (p ^ (2 * e)) := by
  have hsig : sigma 1 (p ^ 4) = p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
    apply sigma_prime_pow_val p 4 (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) hp
    have hp1 : 1 ≤ p := hp.one_le
    have hp5 : 1 ≤ p ^ 5 := Nat.one_le_pow _ _ hp.pos
    zify [hp1, hp5]; ring
  have hm := sigma_prime_pow_mono p 4 (2 * e) hp (by omega)
  rw [hsig] at hm
  simpa [mul_comm] using hm

private lemma lo_step {N0 D0 B0 S0 num den B1 S1 : ℕ}
    (h0 : N0 * B0 ≤ D0 * S0) (h1 : num * B1 ≤ den * S1) :
    (N0 * num) * (B0 * B1) ≤ (D0 * den) * (S0 * S1) := by
  calc (N0 * num) * (B0 * B1) = (N0 * B0) * (num * B1) := by ring
    _ ≤ (D0 * S0) * (den * S1) := Nat.mul_le_mul h0 h1
    _ = (D0 * den) * (S0 * S1) := by ring

private lemma up_step {U0 M0 B0 S0 num den B1 S1 : ℕ}
    (h0 : S0 * M0 ≤ U0 * B0) (h1 : S1 * den ≤ num * B1) :
    (S0 * S1) * (M0 * den) ≤ (U0 * num) * (B0 * B1) := by
  calc (S0 * S1) * (M0 * den) = (S0 * M0) * (S1 * den) := by ring
    _ ≤ (U0 * B0) * (num * B1) := Nat.mul_le_mul h0 h1
    _ = (U0 * num) * (B0 * B1) := by ring

private lemma elim_lower27 {m N D : ℕ} (hD : 0 < D)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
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

private lemma elim_upper27 {m N D : ℕ}
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hm0 : m ≠ 0) (hDm : D < m ^ 2)
    (hU : sigma 1 (m ^ 2) * D ≤ N * m ^ 2) (hND : 26 * N < 27 * D) : False := by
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

private lemma omega6_decompose {m : ℕ} (hcard : m.primeFactors.card = 6) :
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

private abbrev Dscale : ℕ := 1000000000000

private def lbNum (p : ℕ) : ℕ :=
  if p % 3 == 1 || p % 7 == 2 || p % 7 == 4 then p ^ 4 + p ^ 3 + p ^ 2 + p + 1
  else p ^ 2 + p + 1

private def lbDen (p : ℕ) : ℕ :=
  if p % 3 == 1 || p % 7 == 2 || p % 7 == 4 then p ^ 4
  else p ^ 2

private def lbStep (N p : ℕ) : ℕ := (N * lbNum p) / lbDen p

private lemma lbDen_pos {p : ℕ} (hp : 0 < p) : 0 < lbDen p := by
  unfold lbDen
  split_ifs <;> positivity

private lemma lb_prime_dvd {m p : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ q : ℕ, q.Prime → q ∣ m → q % 3 = 1 → q ^ 2 ∣ m)
    (hm7 : ∀ q : ℕ, q.Prime → q ∣ m → (q % 7 = 2 ∨ q % 7 = 4) → q ^ 2 ∣ m)
    (hp : p.Prime) (hd : p ∣ m) :
    lbNum p * p ^ (2 * m.factorization p) ≤ lbDen p * sigma 1 (p ^ (2 * m.factorization p)) := by
  unfold lbNum lbDen
  split_ifs with hcond
  · simp only [Bool.or_eq_true, beq_iff_eq] at hcond
    have hsq : p ^ 2 ∣ m := by
      rcases hcond with (h3 | h72) | h74
      · exact hm3 p hp hd h3
      · exact hm7 p hp hd (Or.inl h72)
      · exact hm7 p hp hd (Or.inr h74)
    have he2 : 2 ≤ m.factorization p := (hp.pow_dvd_iff_le_factorization hm0).mp hsq
    exact lb_ge2_factor hp he2
  · have he1 : 1 ≤ m.factorization p := (hp.dvd_iff_one_le_factorization hm0).mp hd
    exact lb_ge1_factor hp he1

private lemma lb_step_trunc {N B S B1 S1 n1 d1 : ℕ} (hd1 : 0 < d1)
    (h0 : N * B ≤ Dscale * S) (h1 : n1 * B1 ≤ d1 * S1) :
    ((N * n1) / d1) * (B * B1) ≤ Dscale * (S * S1) := by
  have hdiv : ((N * n1) / d1) * d1 ≤ N * n1 := Nat.div_mul_le_self (N * n1) d1
  have hmul : ((N * n1) / d1) * (B * B1) * d1 ≤ Dscale * (S * S1) * d1 := by
    calc ((N * n1) / d1) * (B * B1) * d1
        = (((N * n1) / d1) * d1) * (B * B1) := by ring
      _ ≤ (N * n1) * (B * B1) := Nat.mul_le_mul_right _ hdiv
      _ = (N * B) * (n1 * B1) := by ring
      _ ≤ (Dscale * S) * (d1 * S1) := Nat.mul_le_mul h0 h1
      _ = Dscale * (S * S1) * d1 := by ring
  exact Nat.le_of_mul_le_mul_right hmul hd1

private def hasSmallDiv (n : ℕ) : List ℕ → Bool
  | [] => false
  | d :: ds => (d < n && n % d == 0) || hasSmallDiv n ds

private lemma not_prime_of_hasSmallDiv {n : ℕ} {ds : List ℕ}
    (h : hasSmallDiv n ds = true) (hds : ∀ d ∈ ds, 2 ≤ d) : ¬ n.Prime := by
  induction ds with
  | nil => simp [hasSmallDiv] at h
  | cons d ds ih =>
    simp only [hasSmallDiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨hlt, hmod⟩ | hrest
    · intro hp
      have hd2 : 2 ≤ d := hds d (by simp)
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
    · exact ih hrest (fun x hx => hds x (by simp [hx]))

private def smallDivs : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private lemma smallDivs_ge2 : ∀ d ∈ smallDivs, 2 ≤ d := by decide

private def survivors : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(131, 137, 139, 151, 1019),
   (131, 137, 157, 199, 293),
   (131, 139, 167, 191, 271)]

private def checkP6 (p2 p3 p4 p5 N5 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, w =>
    if w ≤ p5 then true
    else if 27 * Dscale * w ^ 2 ≤ 26 * N5 * (w ^ 2 + w + 1) then true
    else if (hasSmallDiv w smallDivs || survivors.contains (p2, p3, p4, p5, w)) && 2 ≤ w then
      checkP6 p2 p3 p4 p5 N5 fuel (w - 2)
    else false

private def elimP5 (p2 p3 p4 U4 V4 N4 p5 : ℕ) : Bool :=
  if hasSmallDiv p5 smallDivs then true
  else
    let N5 := lbStep N4 p5
    if 27 * Dscale ≤ 26 * N5 then true
    else
      let U5 := U4 * p5
      let V5 := V4 * (p5 - 1)
      let num := 27 * V5
      let prod := 26 * U5
      if num ≤ prod then false
      else
        let den := num - prod
        let u0 := num / den
        let u := if u0 % 2 == 0 then u0 - 1 else u0
        checkP6 p2 p3 p4 p5 N5 6 u

private def checkOdd (P : ℕ → Bool) (stop : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, x =>
    if stop x then true
    else P x && checkOdd P stop fuel (x + 2)

private def stop5 (U4 V4 p5 : ℕ) : Bool :=
  decide (26 * U4 * p5 * (p5 + 2) < 27 * V4 * (p5 - 1) * (p5 + 1))

private def elimP4 (p2 p3 U3 V3 N3 p4 : ℕ) : Bool :=
  if hasSmallDiv p4 smallDivs then true
  else
    let U4 := U3 * p4
    let V4 := V3 * (p4 - 1)
    let N4 := lbStep N3 p4
    checkOdd (elimP5 p2 p3 p4 U4 V4 N4) (stop5 U4 V4) 65 (p4 + 2)

private def stop4 (U3 V3 p4 : ℕ) : Bool :=
  decide (26 * U3 * p4 * (p4 + 2) * (p4 + 4) < 27 * V3 * (p4 - 1) * (p4 + 1) * (p4 + 3))

private def elimP3 (p2 U2 V2 N2 p3 : ℕ) : Bool :=
  if hasSmallDiv p3 smallDivs then true
  else
    let U3 := U2 * p3
    let V3 := V2 * (p3 - 1)
    let N3 := lbStep N2 p3
    checkOdd (elimP4 p2 p3 U3 V3 N3) (stop4 U3 V3) 35 (p3 + 2)

private def stop3 (U2 V2 p3 : ℕ) : Bool :=
  decide (26 * U2 * p3 * (p3 + 2) * (p3 + 4) * (p3 + 6) <
    27 * V2 * (p3 - 1) * (p3 + 1) * (p3 + 3) * (p3 + 5))

private def elimP2 (p2 : ℕ) : Bool :=
  if hasSmallDiv p2 smallDivs then true
  else
    let U2 := 127 * p2
    let V2 := 126 * (p2 - 1)
    let N2 := lbStep (lbStep Dscale 127) p2
    checkOdd (elimP3 p2 U2 V2 N2) (stop3 U2 V2) 25 (p2 + 2)

private def stop2 (p2 : ℕ) : Bool :=
  decide (26 * 127 * p2 * (p2 + 2) * (p2 + 4) * (p2 + 6) * (p2 + 8) <
    27 * 126 * (p2 - 1) * (p2 + 1) * (p2 + 3) * (p2 + 5) * (p2 + 7))

private lemma checkAll_true : checkOdd elimP2 stop2 20 129 = true := by decide

private lemma frac_mono {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : (a - 1) * b ≤ a * (b - 1) := by
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  zify [ha1, hb1]
  nlinarith

private lemma up_weaken_one {A B a q : ℕ} (ha : 2 ≤ a) (haq : a ≤ q)
    (h : A * (q - 1) ≤ B * q) : A * (a - 1) ≤ B * a := by
  have hfm := frac_mono ha haq
  have hmul : A * (a - 1) * q ≤ B * a * q := by
    calc A * (a - 1) * q = A * ((a - 1) * q) := by ring
      _ ≤ A * (a * (q - 1)) := Nat.mul_le_mul_left A hfm
      _ = a * (A * (q - 1)) := by ring
      _ ≤ a * (B * q) := Nat.mul_le_mul_left a h
      _ = B * a * q := by ring
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

private lemma of_checkOdd {P stop : ℕ → Bool} {y : ℕ} :
    ∀ (fuel x : ℕ), checkOdd P stop fuel x = true →
      x ≤ y → x % 2 = 1 → y % 2 = 1 →
      (∀ z : ℕ, x ≤ z → z ≤ y → stop z = false) →
      P y = true := by
  intro fuel
  induction fuel with
  | zero => intro x h; simp [checkOdd] at h
  | succ fuel ih =>
    intro x h hxy hxo hyo hstop
    unfold checkOdd at h
    have hsx : stop x = false := hstop x le_rfl hxy
    rw [hsx] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : x = y
    · exact heq ▸ h.1
    · exact ih (x + 2) h.2 (by omega) (by omega) hyo
        (fun z hz1 hz2 => hstop z (by omega) hz2)

private lemma of_checkP6 {p2 p3 p4 p5 p6 N5 : ℕ}
    (hp6 : p6.Prime) (hp6o : p6 % 2 = 1) (h56 : p5 < p6)
    (hlo : 26 * N5 * (p6 ^ 2 + p6 + 1) < 27 * Dscale * p6 ^ 2) :
    ∀ (fuel w : ℕ), checkP6 p2 p3 p4 p5 N5 fuel w = true →
      p6 ≤ w → w % 2 = 1 → (p2, p3, p4, p5, p6) ∈ survivors := by
  intro fuel
  induction fuel with
  | zero => intro w h; simp [checkP6] at h
  | succ fuel ih =>
    intro w h hpw hwo
    unfold checkP6 at h
    have hnot1 : ¬ (w ≤ p5) := by omega
    simp only [hnot1, ↓reduceIte] at h
    have hnot2 : ¬ (27 * Dscale * w ^ 2 ≤ 26 * N5 * (w ^ 2 + w + 1)) := by
      have hq := quad_ratio_mono hpw
      have h1 : 26 * N5 * (w ^ 2 + w + 1) * p6 ^ 2 ≤ 26 * N5 * (p6 ^ 2 + p6 + 1) * w ^ 2 := by
        calc 26 * N5 * (w ^ 2 + w + 1) * p6 ^ 2
            = (26 * N5) * ((w ^ 2 + w + 1) * p6 ^ 2) := by ring
          _ ≤ (26 * N5) * (w ^ 2 * (p6 ^ 2 + p6 + 1)) := Nat.mul_le_mul_left _ hq
          _ = 26 * N5 * (p6 ^ 2 + p6 + 1) * w ^ 2 := by ring
      have h2 : 26 * N5 * (p6 ^ 2 + p6 + 1) * w ^ 2 < 27 * Dscale * p6 ^ 2 * w ^ 2 :=
        Nat.mul_lt_mul_of_pos_right hlo (pow_pos (lt_of_lt_of_le hp6.pos hpw) 2)
      have h3 : 26 * N5 * (w ^ 2 + w + 1) * p6 ^ 2 < 27 * Dscale * w ^ 2 * p6 ^ 2 := by
        have : 27 * Dscale * p6 ^ 2 * w ^ 2 = 27 * Dscale * w ^ 2 * p6 ^ 2 := by ring
        exact lt_of_le_of_lt h1 (this ▸ h2)
      have h4 := Nat.lt_of_mul_lt_mul_right h3
      omega
    simp only [hnot2, ↓reduceIte] at h
    by_cases hcond : ((hasSmallDiv w smallDivs || survivors.contains (p2, p3, p4, p5, w)) && decide (2 ≤ w)) = true
    · rw [hcond] at h
      simp only [↓reduceIte] at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcond
      by_cases heq : p6 = w
      · subst heq
        rcases hcond.1 with hdiv | hmem
        · exact absurd hp6 (not_prime_of_hasSmallDiv hdiv smallDivs_ge2)
        · exact List.contains_iff_mem.mp hmem
      · exact ih (w - 2) h (by omega) (by omega)
    · have hf : ((hasSmallDiv w smallDivs || survivors.contains (p2, p3, p4, p5, w)) && decide (2 ≤ w)) = false :=
        Bool.eq_false_iff.mpr hcond
      rw [hf] at h
      simp at h

private lemma of_elimP5 {p2 p3 p4 p5 p6 U4 V4 N4 : ℕ}
    (hp5 : p5.Prime) (hp6 : p6.Prime) (h56 : p5 < p6) (hp6o : p6 % 2 = 1)
    (hup : 27 * (V4 * (p5 - 1)) * (p6 - 1) ≤ 26 * (U4 * p5) * p6)
    (hlo : 26 * lbStep N4 p5 * (p6 ^ 2 + p6 + 1) < 27 * Dscale * p6 ^ 2)
    (hcheck : elimP5 p2 p3 p4 U4 V4 N4 p5 = true) :
    (p2, p3, p4, p5, p6) ∈ survivors := by
  unfold elimP5 at hcheck
  by_cases hdiv : hasSmallDiv p5 smallDivs = true
  · exact absurd hp5 (not_prime_of_hasSmallDiv hdiv smallDivs_ge2)
  have hdiv' : hasSmallDiv p5 smallDivs = false := Bool.eq_false_iff.mpr hdiv
  rw [hdiv'] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  set N5 := lbStep N4 p5
  have hlo5 : 26 * N5 < 27 * Dscale := by
    have hmul : 26 * N5 * p6 ^ 2 < 27 * Dscale * p6 ^ 2 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (show p6 ^ 2 ≤ p6 ^ 2 + p6 + 1 by omega)) hlo
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hnot5 : ¬ (27 * Dscale ≤ 26 * N5) := by omega
  simp only [hnot5, ↓reduceIte] at hcheck
  set U5 := U4 * p5
  set V5 := V4 * (p5 - 1)
  set num := 27 * V5
  set prod := 26 * U5
  by_cases hle : num ≤ prod
  · simp [hle] at hcheck
  simp only [hle, ↓reduceIte] at hcheck
  have hgt : prod < num := Nat.lt_of_not_ge hle
  set den := num - prod
  have hden_pos : 0 < den := by omega
  have hmul : den * p6 ≤ num := by
    have hp6_1 : 1 ≤ p6 := hp6.one_le
    have hmul' : (num - prod) * p6 ≤ num := by
      zify [hp6_1, hgt.le] at hup ⊢
      nlinarith only [hup]
    exact hmul'
  set u0 := num / den
  have hp6_le_u0 : p6 ≤ u0 :=
    (Nat.le_div_iff_mul_le hden_pos).mpr (by rw [mul_comm]; exact hmul)
  set u := if u0 % 2 == 0 then u0 - 1 else u0
  have hp6_le_u : p6 ≤ u := by
    dsimp only [u]
    split_ifs with hev
    · simp only [beq_iff_eq] at hev; omega
    · exact hp6_le_u0
  have hu_odd : u % 2 = 1 := by
    dsimp only [u]
    split_ifs with hev
    · simp only [beq_iff_eq] at hev
      have : 1 ≤ u0 := le_trans hp6.one_le hp6_le_u0
      omega
    · simp only [beq_iff_eq] at hev; omega
  exact of_checkP6 hp6 hp6o h56 hlo 6 u hcheck hp6_le_u hu_odd

private lemma mem_survivors_of_bounds {p2 p3 p4 p5 p6 : ℕ}
    (h12 : 127 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hup : 27 * (126 * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1)) ≤
      26 * (127 * p2 * p3 * p4 * p5 * p6))
    (hlo : 26 * lbStep (lbStep (lbStep (lbStep (lbStep Dscale 127) p2) p3) p4) p5 *
      (p6 ^ 2 + p6 + 1) < 27 * Dscale * p6 ^ 2) :
    (p2, p3, p4, p5, p6) ∈ survivors := by
  have hp2o : p2 % 2 = 1 := hp2.eq_two_or_odd.resolve_left (by omega)
  have hp3o : p3 % 2 = 1 := hp3.eq_two_or_odd.resolve_left (by omega)
  have hp4o : p4 % 2 = 1 := hp4.eq_two_or_odd.resolve_left (by omega)
  have hp5o : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
  have hp6o : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
  have hup_p5 : ∀ z, z ≤ p5 → 27 * (126 * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (z - 1) * (z + 1) ≤
      26 * (127 * p2 * p3 * p4) * z * (z + 2) := by
    intro z hz
    by_cases hz2 : 2 ≤ z
    · have h1 : (27 * (126 * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1))) * (z + 2 - 1) ≤
          (26 * (127 * p2 * p3 * p4 * p5)) * (z + 2) :=
        up_weaken_one (by omega) (show z + 2 ≤ p6 by omega) (by linarith only [hup])
      have h2 : (27 * (126 * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (z + 1)) * (z - 1) ≤
          (26 * (127 * p2 * p3 * p4) * (z + 2)) * z :=
        up_weaken_one hz2 hz (by
          have hl : (27 * (126 * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (z + 1)) * (p5 - 1) =
              27 * (126 * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)) * (z + 2 - 1) := by
            have : z + 2 - 1 = z + 1 := by omega
            rw [this]; ring
          have hr : (26 * (127 * p2 * p3 * p4) * (z + 2)) * p5 =
              26 * (127 * p2 * p3 * p4 * p5) * (z + 2) := by ring
          linarith only [h1, hl, hr])
      linarith only [h2]
    · have : z - 1 = 0 := by omega
      rw [this]; simp
  have hup_p4 : ∀ z, 2 ≤ z → z ≤ p4 →
      27 * (126 * (p2 - 1) * (p3 - 1)) * (z - 1) * (z + 1) * (z + 3) ≤
      26 * (127 * p2 * p3) * z * (z + 2) * (z + 4) := by
    intro z hz2 hz
    have ha := hup_p5 (z + 2) (by omega)
    have ha' : (27 * (126 * (p2 - 1) * (p3 - 1)) * (z + 1) * (z + 3)) * (p4 - 1) ≤
        (26 * (127 * p2 * p3) * (z + 2) * (z + 4)) * p4 := by
      have hsub : z + 2 - 1 = z + 1 := by omega
      have hadd1 : z + 2 + 1 = z + 3 := by omega
      have hadd2 : z + 2 + 2 = z + 4 := by omega
      rw [hsub, hadd1, hadd2] at ha
      have hl : (27 * (126 * (p2 - 1) * (p3 - 1)) * (z + 1) * (z + 3)) * (p4 - 1) =
          27 * (126 * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (z + 1) * (z + 3) := by ring
      have hr : (26 * (127 * p2 * p3) * (z + 2) * (z + 4)) * p4 =
          26 * (127 * p2 * p3 * p4) * (z + 2) * (z + 4) := by ring
      linarith only [ha, hl, hr]
    have hb := up_weaken_one hz2 hz ha'
    linarith only [hb]
  have hup_p3 : ∀ z, 2 ≤ z → z ≤ p3 →
      27 * (126 * (p2 - 1)) * (z - 1) * (z + 1) * (z + 3) * (z + 5) ≤
      26 * (127 * p2) * z * (z + 2) * (z + 4) * (z + 6) := by
    intro z hz2 hz
    have ha := hup_p4 (z + 2) (by omega) (by omega)
    have ha' : (27 * (126 * (p2 - 1)) * (z + 1) * (z + 3) * (z + 5)) * (p3 - 1) ≤
        (26 * (127 * p2) * (z + 2) * (z + 4) * (z + 6)) * p3 := by
      have hsub : z + 2 - 1 = z + 1 := by omega
      have hadd1 : z + 2 + 1 = z + 3 := by omega
      have hadd2 : z + 2 + 2 = z + 4 := by omega
      have hadd3 : z + 2 + 3 = z + 5 := by omega
      have hadd4 : z + 2 + 4 = z + 6 := by omega
      rw [hsub, hadd1, hadd2, hadd3, hadd4] at ha
      have hl : (27 * (126 * (p2 - 1)) * (z + 1) * (z + 3) * (z + 5)) * (p3 - 1) =
          27 * (126 * (p2 - 1) * (p3 - 1)) * (z + 1) * (z + 3) * (z + 5) := by ring
      have hr : (26 * (127 * p2) * (z + 2) * (z + 4) * (z + 6)) * p3 =
          26 * (127 * p2 * p3) * (z + 2) * (z + 4) * (z + 6) := by ring
      linarith only [ha, hl, hr]
    have hb := up_weaken_one hz2 hz ha'
    linarith only [hb]
  have hup_p2 : ∀ z, 2 ≤ z → z ≤ p2 →
      27 * 126 * (z - 1) * (z + 1) * (z + 3) * (z + 5) * (z + 7) ≤
      26 * 127 * z * (z + 2) * (z + 4) * (z + 6) * (z + 8) := by
    intro z hz2 hz
    have ha := hup_p3 (z + 2) (by omega) (by omega)
    have ha' : (27 * 126 * (z + 1) * (z + 3) * (z + 5) * (z + 7)) * (p2 - 1) ≤
        (26 * 127 * (z + 2) * (z + 4) * (z + 6) * (z + 8)) * p2 := by
      have hsub : z + 2 - 1 = z + 1 := by omega
      have hadd1 : z + 2 + 1 = z + 3 := by omega
      have hadd2 : z + 2 + 2 = z + 4 := by omega
      have hadd3 : z + 2 + 3 = z + 5 := by omega
      have hadd4 : z + 2 + 4 = z + 6 := by omega
      have hadd5 : z + 2 + 5 = z + 7 := by omega
      have hadd6 : z + 2 + 6 = z + 8 := by omega
      rw [hsub, hadd1, hadd2, hadd3, hadd4, hadd5, hadd6] at ha
      have hl : (27 * 126 * (z + 1) * (z + 3) * (z + 5) * (z + 7)) * (p2 - 1) =
          27 * (126 * (p2 - 1)) * (z + 1) * (z + 3) * (z + 5) * (z + 7) := by ring
      have hr : (26 * 127 * (z + 2) * (z + 4) * (z + 6) * (z + 8)) * p2 =
          26 * (127 * p2) * (z + 2) * (z + 4) * (z + 6) * (z + 8) := by ring
      linarith only [ha, hl, hr]
    have hb := up_weaken_one hz2 hz ha'
    linarith only [hb]
  have he2 : elimP2 p2 = true :=
    of_checkOdd 20 129 checkAll_true (by omega) (by decide) hp2o (fun z hz1 hz2 => by
      simp only [stop2, decide_eq_false_iff_not, not_lt]
      exact hup_p2 z (by omega) hz2)
  unfold elimP2 at he2
  have hd2 : hasSmallDiv p2 smallDivs = false :=
    Bool.eq_false_iff.mpr (fun h => not_prime_of_hasSmallDiv h smallDivs_ge2 hp2)
  rw [hd2] at he2; simp only [Bool.false_eq_true, ↓reduceIte] at he2
  have he3 : elimP3 p2 (127 * p2) (126 * (p2 - 1)) (lbStep (lbStep Dscale 127) p2) p3 = true :=
    of_checkOdd 25 (p2 + 2) he2 (by omega) (by omega) hp3o (fun z hz1 hz2 => by
      simp only [stop3, decide_eq_false_iff_not, not_lt]
      exact hup_p3 z (by omega) hz2)
  unfold elimP3 at he3
  have hd3 : hasSmallDiv p3 smallDivs = false :=
    Bool.eq_false_iff.mpr (fun h => not_prime_of_hasSmallDiv h smallDivs_ge2 hp3)
  rw [hd3] at he3; simp only [Bool.false_eq_true, ↓reduceIte] at he3
  have he4 : elimP4 p2 p3 (127 * p2 * p3) (126 * (p2 - 1) * (p3 - 1))
      (lbStep (lbStep (lbStep Dscale 127) p2) p3) p4 = true :=
    of_checkOdd 35 (p3 + 2) he3 (by omega) (by omega) hp4o (fun z hz1 hz2 => by
      simp only [stop4, decide_eq_false_iff_not, not_lt]
      exact hup_p4 z (by omega) hz2)
  unfold elimP4 at he4
  have hd4 : hasSmallDiv p4 smallDivs = false :=
    Bool.eq_false_iff.mpr (fun h => not_prime_of_hasSmallDiv h smallDivs_ge2 hp4)
  rw [hd4] at he4; simp only [Bool.false_eq_true, ↓reduceIte] at he4
  have he5 : elimP5 p2 p3 p4 (127 * p2 * p3 * p4) (126 * (p2 - 1) * (p3 - 1) * (p4 - 1))
      (lbStep (lbStep (lbStep (lbStep Dscale 127) p2) p3) p4) p5 = true :=
    of_checkOdd 65 (p4 + 2) he4 (by omega) (by omega) hp5o (fun z hz1 hz2 => by
      simp only [stop5, decide_eq_false_iff_not, not_lt]
      exact hup_p5 z hz2)
  exact of_elimP5 hp5 hp6 h56 hp6o (by linarith only [hup]) hlo he5

private lemma sub_one_le_pow {p e : ℕ} (he : 1 ≤ e) : p - 1 ≤ p ^ (2 * e) :=
  le_trans (Nat.sub_le p 1) (Nat.le_self_pow (by omega) p)

private lemma sub_one_lt_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) : p - 1 < p ^ (2 * e) :=
  lt_of_lt_of_le (Nat.sub_lt hp.pos zero_lt_one) (Nat.le_self_pow (by omega) p)

private lemma close_ub_e2_eq1 {m p1 p2 p3 p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (he1 : 1 ≤ m.factorization p1) (he2 : m.factorization p2 = 1)
    (he3 : 1 ≤ m.factorization p3) (he4 : 1 ≤ m.factorization p4)
    (he5 : 1 ≤ m.factorization p5) (he6 : 1 ≤ m.factorization p6)
    (hmsq : m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)))
    (hrat : 26 * (p1 * (p2 ^ 2 + p2 + 1) * p3 * p4 * p5 * p6) <
      27 * ((p1 - 1) * p2 ^ 2 * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1))) : False := by
  have hU := up_step (up_step (up_step (up_step (up_step
    (ub_gen_factor p1 (m.factorization p1) hp1) (ub_eq1_factor hp2 he2))
    (ub_gen_factor p3 (m.factorization p3) hp3)) (ub_gen_factor p4 (m.factorization p4) hp4))
    (ub_gen_factor p5 (m.factorization p5) hp5)) (ub_gen_factor p6 (m.factorization p6) hp6)
  rw [← hmsq, ← hsig] at hU
  have h1 : p1 - 1 < p1 ^ (2 * m.factorization p1) := sub_one_lt_pow hp1 he1
  have h2 : p2 ^ 2 ≤ p2 ^ (2 * m.factorization p2) := by rw [he2, mul_one]
  have h3 : p3 - 1 ≤ p3 ^ (2 * m.factorization p3) := sub_one_le_pow he3
  have h4 : p4 - 1 ≤ p4 ^ (2 * m.factorization p4) := sub_one_le_pow he4
  have h5 : p5 - 1 ≤ p5 ^ (2 * m.factorization p5) := sub_one_le_pow he5
  have h6 : p6 - 1 ≤ p6 ^ (2 * m.factorization p6) := sub_one_le_pow he6
  have hDm : (p1 - 1) * p2 ^ 2 * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) < m ^ 2 := by
    rw [hmsq]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le h1 h2 (pow_pos hp2.pos _))
        h3 (pow_pos hp3.pos _)) h4 (pow_pos hp4.pos _)) h5 (pow_pos hp5.pos _))
      h6 (pow_pos hp6.pos _)
  exact elim_upper27 heq hm0 hDm hU hrat

private lemma close_ub_e4_eq1 {m p1 p2 p3 p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (he1 : 1 ≤ m.factorization p1) (he2 : 1 ≤ m.factorization p2)
    (he3 : 1 ≤ m.factorization p3) (he4 : m.factorization p4 = 1)
    (he5 : 1 ≤ m.factorization p5) (he6 : 1 ≤ m.factorization p6)
    (hmsq : m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)))
    (hrat : 26 * (p1 * p2 * p3 * (p4 ^ 2 + p4 + 1) * p5 * p6) <
      27 * ((p1 - 1) * (p2 - 1) * (p3 - 1) * p4 ^ 2 * (p5 - 1) * (p6 - 1))) : False := by
  have hU := up_step (up_step (up_step (up_step (up_step
    (ub_gen_factor p1 (m.factorization p1) hp1) (ub_gen_factor p2 (m.factorization p2) hp2))
    (ub_gen_factor p3 (m.factorization p3) hp3)) (ub_eq1_factor hp4 he4))
    (ub_gen_factor p5 (m.factorization p5) hp5)) (ub_gen_factor p6 (m.factorization p6) hp6)
  rw [← hmsq, ← hsig] at hU
  have h1 : p1 - 1 < p1 ^ (2 * m.factorization p1) := sub_one_lt_pow hp1 he1
  have h2 : p2 - 1 ≤ p2 ^ (2 * m.factorization p2) := sub_one_le_pow he2
  have h3 : p3 - 1 ≤ p3 ^ (2 * m.factorization p3) := sub_one_le_pow he3
  have h4 : p4 ^ 2 ≤ p4 ^ (2 * m.factorization p4) := by rw [he4, mul_one]
  have h5 : p5 - 1 ≤ p5 ^ (2 * m.factorization p5) := sub_one_le_pow he5
  have h6 : p6 - 1 ≤ p6 ^ (2 * m.factorization p6) := sub_one_le_pow he6
  have hDm : (p1 - 1) * (p2 - 1) * (p3 - 1) * p4 ^ 2 * (p5 - 1) * (p6 - 1) < m ^ 2 := by
    rw [hmsq]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le h1 h2 (pow_pos hp2.pos _))
        h3 (pow_pos hp3.pos _)) h4 (pow_pos hp4.pos _)) h5 (pow_pos hp5.pos _))
      h6 (pow_pos hp6.pos _)
  exact elim_upper27 heq hm0 hDm hU hrat

theorem result : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro m hodd hc6 hge h127d hm3 hm7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ heq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  obtain ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    hp1, hp2, hp3, hp4, hp5, hp6, h1d, h2d, h3d, h4d, h5d, h6d, hpf⟩ := omega6_decompose hc6
  have hp1_eq : p1 = 127 := by
    have hlo : 127 ≤ p1 := hge p1 hp1 h1d
    have hmem : 127 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h127d, hm0⟩
    rw [hpf] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  subst hp1_eq
  obtain ⟨hmsq, hsig⟩ := factor_m6 hm0 hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
  have he1 : 1 ≤ m.factorization 127 := (hp1.dvd_iff_one_le_factorization hm0).mp h1d
  have he2 : 1 ≤ m.factorization p2 := (hp2.dvd_iff_one_le_factorization hm0).mp h2d
  have he3 : 1 ≤ m.factorization p3 := (hp3.dvd_iff_one_le_factorization hm0).mp h3d
  have he4 : 1 ≤ m.factorization p4 := (hp4.dvd_iff_one_le_factorization hm0).mp h4d
  have he5 : 1 ≤ m.factorization p5 := (hp5.dvd_iff_one_le_factorization hm0).mp h5d
  have he6 : 1 ≤ m.factorization p6 := (hp6.dvd_iff_one_le_factorization hm0).mp h6d
  have hup : 27 * (126 * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1)) ≤
      26 * (127 * p2 * p3 * p4 * p5 * p6) := by
    by_contra hlt
    have hU := up_step (up_step (up_step (up_step (up_step
      (ub_gen_factor 127 (m.factorization 127) hp1) (ub_gen_factor p2 (m.factorization p2) hp2))
      (ub_gen_factor p3 (m.factorization p3) hp3)) (ub_gen_factor p4 (m.factorization p4) hp4))
      (ub_gen_factor p5 (m.factorization p5) hp5)) (ub_gen_factor p6 (m.factorization p6) hp6)
    rw [← hmsq, ← hsig] at hU
    have hDm : 126 * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) < m ^ 2 := by
      rw [hmsq]
      exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
          (Nat.mul_lt_mul_of_lt_of_le (sub_one_lt_pow hp1 he1) (sub_one_le_pow he2) (pow_pos hp2.pos _))
          (sub_one_le_pow he3) (pow_pos hp3.pos _)) (sub_one_le_pow he4) (pow_pos hp4.pos _))
        (sub_one_le_pow he5) (pow_pos hp5.pos _)) (sub_one_le_pow he6) (pow_pos hp6.pos _)
    exact elim_upper27 heq hm0 hDm hU (Nat.lt_of_not_ge hlt)
  have hL0 : Dscale * 1 ≤ Dscale * 1 := le_rfl
  have hL1 := lb_step_trunc (lbDen_pos hp1.pos) hL0 (lb_prime_dvd hm0 hm3 hm7 hp1 h1d)
  have hL2 := lb_step_trunc (lbDen_pos hp2.pos) hL1 (lb_prime_dvd hm0 hm3 hm7 hp2 h2d)
  have hL3 := lb_step_trunc (lbDen_pos hp3.pos) hL2 (lb_prime_dvd hm0 hm3 hm7 hp3 h3d)
  have hL4 := lb_step_trunc (lbDen_pos hp4.pos) hL3 (lb_prime_dvd hm0 hm3 hm7 hp4 h4d)
  have hL5 := lb_step_trunc (lbDen_pos hp5.pos) hL4 (lb_prime_dvd hm0 hm3 hm7 hp5 h5d)
  simp only [one_mul] at hL5
  have hlo : 26 * lbStep (lbStep (lbStep (lbStep (lbStep Dscale 127) p2) p3) p4) p5 *
      (p6 ^ 2 + p6 + 1) < 27 * Dscale * p6 ^ 2 := by
    by_contra hge_lo
    have hL6 := lo_step hL5 (lb_ge1_factor hp6 he6)
    rw [← hmsq, ← hsig] at hL6
    have hDpos : 0 < Dscale * p6 ^ 2 := Nat.mul_pos (by norm_num) (pow_pos hp6.pos 2)
    have hge' : 27 * (Dscale * p6 ^ 2) ≤
        26 * (lbStep (lbStep (lbStep (lbStep (lbStep Dscale 127) p2) p3) p4) p5 * (p6 ^ 2 + p6 + 1)) := by
      have hl : 27 * (Dscale * p6 ^ 2) = 27 * Dscale * p6 ^ 2 := by ring
      have hr : 26 * (lbStep (lbStep (lbStep (lbStep (lbStep Dscale 127) p2) p3) p4) p5 * (p6 ^ 2 + p6 + 1)) =
          26 * lbStep (lbStep (lbStep (lbStep (lbStep Dscale 127) p2) p3) p4) p5 * (p6 ^ 2 + p6 + 1) := by ring
      rw [hl, hr]
      exact Nat.le_of_not_lt hge_lo
    exact elim_lower27 hDpos heq hm0 hL6 hge'
  have hmem := mem_survivors_of_bounds h12 h23 h34 h45 h56 hp2 hp3 hp4 hp5 hp6 hup hlo
  simp only [survivors, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · by_cases he2_1 : m.factorization 131 = 1
    · exact close_ub_e2_eq1 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 he1 he2_1 he3 he4 he5 he6 hmsq hsig (by decide)
    · have h2_2 : 2 ≤ m.factorization 131 := Nat.lt_of_le_of_ne he2 (Ne.symm he2_1)
      have hB1 := lb_step_trunc (lbDen_pos hp1.pos) hL0 (lb_prime_dvd hm0 hm3 hm7 hp1 h1d)
      have hB2 := lb_step_trunc (show 0 < 131 ^ 4 by norm_num) hB1 (lb_ge2_factor hp2 h2_2)
      have hB3 := lb_step_trunc (lbDen_pos hp3.pos) hB2 (lb_prime_dvd hm0 hm3 hm7 hp3 h3d)
      have hB4 := lb_step_trunc (lbDen_pos hp4.pos) hB3 (lb_prime_dvd hm0 hm3 hm7 hp4 h4d)
      have hB5 := lb_step_trunc (lbDen_pos hp5.pos) hB4 (lb_prime_dvd hm0 hm3 hm7 hp5 h5d)
      have hB6 := lb_step_trunc (lbDen_pos hp6.pos) hB5 (lb_prime_dvd hm0 hm3 hm7 hp6 h6d)
      simp only [one_mul] at hB6
      rw [← hmsq, ← hsig] at hB6
      exact elim_lower27 (by norm_num) heq hm0 hB6 (by decide)
  · by_cases he2_1 : m.factorization 131 = 1
    · exact close_ub_e2_eq1 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 he1 he2_1 he3 he4 he5 he6 hmsq hsig (by decide)
    · have h2_2 : 2 ≤ m.factorization 131 := Nat.lt_of_le_of_ne he2 (Ne.symm he2_1)
      have hB1 := lb_step_trunc (lbDen_pos hp1.pos) hL0 (lb_prime_dvd hm0 hm3 hm7 hp1 h1d)
      have hB2 := lb_step_trunc (show 0 < 131 ^ 4 by norm_num) hB1 (lb_ge2_factor hp2 h2_2)
      have hB3 := lb_step_trunc (lbDen_pos hp3.pos) hB2 (lb_prime_dvd hm0 hm3 hm7 hp3 h3d)
      have hB4 := lb_step_trunc (lbDen_pos hp4.pos) hB3 (lb_prime_dvd hm0 hm3 hm7 hp4 h4d)
      have hB5 := lb_step_trunc (lbDen_pos hp5.pos) hB4 (lb_prime_dvd hm0 hm3 hm7 hp5 h5d)
      have hB6 := lb_step_trunc (lbDen_pos hp6.pos) hB5 (lb_prime_dvd hm0 hm3 hm7 hp6 h6d)
      simp only [one_mul] at hB6
      rw [← hmsq, ← hsig] at hB6
      exact elim_lower27 (by norm_num) heq hm0 hB6 (by decide)
  · by_cases he2_1 : m.factorization 131 = 1
    · exact close_ub_e2_eq1 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 he1 he2_1 he3 he4 he5 he6 hmsq hsig (by decide)
    · by_cases he4_1 : m.factorization 167 = 1
      · exact close_ub_e4_eq1 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 he1 he2 he3 he4_1 he5 he6 hmsq hsig (by decide)
      · have h2_2 : 2 ≤ m.factorization 131 := Nat.lt_of_le_of_ne he2 (Ne.symm he2_1)
        have h4_2 : 2 ≤ m.factorization 167 := Nat.lt_of_le_of_ne he4 (Ne.symm he4_1)
        have hB1 := lb_step_trunc (lbDen_pos hp1.pos) hL0 (lb_prime_dvd hm0 hm3 hm7 hp1 h1d)
        have hB2 := lb_step_trunc (show 0 < 131 ^ 4 by norm_num) hB1 (lb_ge2_factor hp2 h2_2)
        have hB3 := lb_step_trunc (lbDen_pos hp3.pos) hB2 (lb_prime_dvd hm0 hm3 hm7 hp3 h3d)
        have hB4 := lb_step_trunc (show 0 < 167 ^ 4 by norm_num) hB3 (lb_ge2_factor hp4 h4_2)
        have hB5 := lb_step_trunc (lbDen_pos hp5.pos) hB4 (lb_prime_dvd hm0 hm3 hm7 hp5 h5d)
        have hB6 := lb_step_trunc (lbDen_pos hp6.pos) hB5 (lb_prime_dvd hm0 hm3 hm7 hp6 h6d)
        simp only [one_mul] at hB6
        rw [← hmsq, ← hsig] at hB6
        exact elim_lower27 (by norm_num) heq hm0 hB6 (by decide)

end Child2

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 :=
  OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.main Child0.result Child1.result Child2.result
