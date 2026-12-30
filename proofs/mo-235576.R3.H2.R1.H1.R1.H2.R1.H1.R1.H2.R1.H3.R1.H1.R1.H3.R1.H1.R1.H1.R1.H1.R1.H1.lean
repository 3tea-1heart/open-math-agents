import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Splitting `p1 = 101, p2 = 103, 107 ≤ p3 ≤ 109` in `ω(m) = 6`

Reduction of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1` into `107..107`, `109..109`.
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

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


private lemma g_107_109 {q : ℕ} (hq : q.Prime) : q ≤ 107 ∨ 109 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)


/-- Subcase `p1 = 101, p2 = 103, 107 ≤ p3 ≤ 107` in `ω(m) = 6`. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 6 →
    (∀ p : ℕ, p.Prime → p ∣ m → 101 ≤ p) →
    101 ∣ m →
    103 ∣ m →
    (∀ p : ℕ, p.Prime → p ∣ m → 103 < p → 107 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ 103 < p ∧ p ≤ 107) →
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
/-- Subcase `p1 = 101, p2 = 103, 109 ≤ p3 ≤ 109` in `ω(m) = 6`. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 6 →
    (∀ p : ℕ, p.Prime → p ∣ m → 101 ≤ p) →
    101 ∣ m →
    103 ∣ m →
    (∀ p : ℕ, p.Prime → p ∣ m → 103 < p → 109 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ 103 < p ∧ p ≤ 109) →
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


theorem main : H1 → H2 → OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro sub1 sub2 m hodd hc6 hge hp1d hp2d hgt2 hle_old hm3 hm7 h841 h6889 hs_e
    hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  obtain ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    hp1, hp2, hp3, hp4, hp5, hp6, h1d, h2d, h3d, h4d, h5d, h6d, hpf⟩ :=
    omega6_decompose hm0 hc6
  have hmem_p : ∀ {x : ℕ}, x.Prime → x ∣ m → x ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ) := by
    intro x hxp hxd; rw [← hpf]; exact Nat.mem_primeFactors.mpr ⟨hxp, hxd, hm0⟩
  have hp1_eq : p1 = 101 := by
    have hm1 := hmem_p (by norm_num) hp1d
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
    have hle : p1 ≤ 101 := by rcases hm1 with h | h | h | h | h | h <;> linarith only [h, h12, h23, h34, h45, h56]
    exact le_antisymm hle (hge p1 hp1 h1d)
  subst hp1_eq
  have hp2_eq : p2 = 103 := by
    have hm2 := hmem_p (by norm_num) hp2d
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm2
    have hle : p2 ≤ 103 := by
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
      have hlt2 : p2 < 103 := hlt
      interval_cases p2 <;> exact absurd hp2 (by norm_num))
  subst hp2_eq
  have hp3_lo : 107 ≤ p3 := hgt2 p3 hp3 h3d h23
  have hp3_hi : p3 ≤ 109 := by
    obtain ⟨q, hqp, hqd, hgtq, hqhi⟩ := hle_old
    have hqm := hmem_p hqp hqd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with h | h | h | h | h | h <;> linarith only [h, h12, hgtq, hqhi, h34, h45, h56]
  have hge_lift3 : ∀ lo : ℕ, lo ≤ p3 → ∀ q : ℕ, q.Prime → q ∣ m → 103 < q → lo ≤ q := by
    intro lo hlo q hqp hqd hgt
    have hqm := hmem_p hqp hqd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith only [h12, hgt, hlo, h34, h45, h56]
  by_cases hc1 : p3 ≤ 107
  · exact sub1 m hodd hc6 hge hp1d hp2d hgt2 ⟨p3, hp3, h3d, h23, hc1⟩
      hm3 hm7 h841 h6889 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
  · have hp3_2 : 109 ≤ p3 := (g_107_109 hp3).resolve_left hc1
    exact sub2 m hodd hc6 hge hp1d hp2d (hge_lift3 109 hp3_2) ⟨p3, hp3, h3d, h23, hp3_hi⟩
      hm3 hm7 h841 h6889 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

namespace Child0

-- Credit: @longvvy

/-!
# Eliminating `p1 = 101, p2 = 103, p3 = 107` in `ω(m) = 6`

Proof of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1`.

Key deductions:
* For `p1 = 101`, `e1 = 1` gives `10303 ∣ σ(m^2)` with `10303` prime and `3^5151 ≡ -1 (mod 10303)`,
  and `e1 = 2` gives `5 ∣ σ(101^4) ∣ σ(m^2)`. Thus `e1 ≥ 3`.
* For `p2 = 103`, `103 ≡ 1 (mod 3)` forces `e2 ≥ 2`, and `e2 = 3` gives `29 ∣ σ(103^6) ∣ σ(m^2)`.
  Thus `e2 = 2 ∨ e2 ≥ 4`.
* For `p3 = 107`, `107 ≡ 2 (mod 7)` forces `e3 ≥ 2`, `e3 = 2` gives `211 ∣ σ(107^4) ∣ σ(m^2)` with
  `3^105 ≡ -1 (mod 211)`, and `e3 = 3` gives `29 ∣ σ(107^6) ∣ σ(m^2)`. Thus `e3 ≥ 4`.
* Splitting into the two cases `e2 = 2` and `e2 ≥ 4` traps the abundance product of `{101, 103, 107}`
  within width `3 × 10^{-14}` at fixed-point scale `B = 10^14`, forcing `109 ≤ p4 ≤ 337`.
* A kernel-verified fixed-point branch-and-bound certificate over all `(p4, p5, p6)` eliminates
  both cases completely, using `p ≡ 1 (mod 5) ⇒ e ≠ 2` (`5 ∣ σ(p^4)`),
  `p4 = 127 ⇒ e4 = 2 ∨ e4 ≥ 4` (`7 ∣ σ(127^6)`), and `p4 = 137 ⇒ e4 ≥ 3` (`101 ∣ σ(137^4)`,
  `3^50 ≡ -1 (mod 101)`).
-/

open ArithmeticFunction

private abbrev B : ℕ := 100000000000000

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma zmul_mod {q a b c : ℕ} (h : (a * b) % q = c) :
    (a : ZMod q) * (b : ZMod q) = (c : ZMod q) := by
  calc ((a : ZMod q) * (b : ZMod q)) = (((a * b : ℕ) : ZMod q)) := by push_cast; rfl
    _ = ((((a * b) % q : ℕ) : ZMod q)) := (ZMod.natCast_mod (a * b) q).symm
    _ = (c : ZMod q) := by rw [h]

private lemma euler_bad_10303 : (3 : ZMod 10303) ^ ((10303 - 1) / 2) ≠ 1 := by
  have : NeZero 10303 := ⟨by norm_num⟩
  have p2 : (3 : ZMod 10303) ^ 2 = (9 : ZMod 10303) := by
    rw [sq]; exact zmul_mod (by decide : (3 * 3) % 10303 = 9)
  have p4 : (3 : ZMod 10303) ^ 4 = (81 : ZMod 10303) := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, p2]
    exact zmul_mod (by decide : (9 * 9) % 10303 = 81)
  have p8 : (3 : ZMod 10303) ^ 8 = (6561 : ZMod 10303) := by
    rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, p4]
    exact zmul_mod (by decide : (81 * 81) % 10303 = 6561)
  have p16 : (3 : ZMod 10303) ^ 16 = (787 : ZMod 10303) := by
    rw [show (16 : ℕ) = 8 + 8 by rfl, pow_add, p8]
    exact zmul_mod (by decide : (6561 * 6561) % 10303 = 787)
  have p32 : (3 : ZMod 10303) ^ 32 = (1189 : ZMod 10303) := by
    rw [show (32 : ℕ) = 16 + 16 by rfl, pow_add, p16]
    exact zmul_mod (by decide : (787 * 787) % 10303 = 1189)
  have p64 : (3 : ZMod 10303) ^ 64 = (2210 : ZMod 10303) := by
    rw [show (64 : ℕ) = 32 + 32 by rfl, pow_add, p32]
    exact zmul_mod (by decide : (1189 * 1189) % 10303 = 2210)
  have p128 : (3 : ZMod 10303) ^ 128 = (478 : ZMod 10303) := by
    rw [show (128 : ℕ) = 64 + 64 by rfl, pow_add, p64]
    exact zmul_mod (by decide : (2210 * 2210) % 10303 = 478)
  have p256 : (3 : ZMod 10303) ^ 256 = (1818 : ZMod 10303) := by
    rw [show (256 : ℕ) = 128 + 128 by rfl, pow_add, p128]
    exact zmul_mod (by decide : (478 * 478) % 10303 = 1818)
  have p512 : (3 : ZMod 10303) ^ 512 = (8164 : ZMod 10303) := by
    rw [show (512 : ℕ) = 256 + 256 by rfl, pow_add, p256]
    exact zmul_mod (by decide : (1818 * 1818) % 10303 = 8164)
  have p1024 : (3 : ZMod 10303) ^ 1024 = (789 : ZMod 10303) := by
    rw [show (1024 : ℕ) = 512 + 512 by rfl, pow_add, p512]
    exact zmul_mod (by decide : (8164 * 8164) % 10303 = 789)
  have p2048 : (3 : ZMod 10303) ^ 2048 = (4341 : ZMod 10303) := by
    rw [show (2048 : ℕ) = 1024 + 1024 by rfl, pow_add, p1024]
    exact zmul_mod (by decide : (789 * 789) % 10303 = 4341)
  have p4096 : (3 : ZMod 10303) ^ 4096 = (94 : ZMod 10303) := by
    rw [show (4096 : ℕ) = 2048 + 2048 by rfl, pow_add, p2048]
    exact zmul_mod (by decide : (4341 * 4341) % 10303 = 94)
  have hval : (3 : ZMod 10303) ^ ((10303 - 1) / 2) = (10302 : ZMod 10303) := by
    have hexp : (10303 - 1) / 2 = 1 + 2 + 4 + 8 + 16 + 1024 + 4096 := by decide
    rw [hexp, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add,
      pow_one, p2, p4, p8, p16, p1024, p4096]
    rw [show (3 : ZMod 10303) * (9 : ZMod 10303) = (27 : ZMod 10303) from
      zmul_mod (by decide : (3 * 9) % 10303 = 27)]
    rw [show (27 : ZMod 10303) * (81 : ZMod 10303) = (2187 : ZMod 10303) from
      zmul_mod (by decide : (27 * 81) % 10303 = 2187)]
    rw [show (2187 : ZMod 10303) * (6561 : ZMod 10303) = (7131 : ZMod 10303) from
      zmul_mod (by decide : (2187 * 6561) % 10303 = 7131)]
    rw [show (7131 : ZMod 10303) * (787 : ZMod 10303) = (7265 : ZMod 10303) from
      zmul_mod (by decide : (7131 * 787) % 10303 = 7265)]
    rw [show (7265 : ZMod 10303) * (789 : ZMod 10303) = (3617 : ZMod 10303) from
      zmul_mod (by decide : (7265 * 789) % 10303 = 3617)]
    exact zmul_mod (by decide : (3617 * 94) % 10303 = 10302)
  intro h
  rw [hval] at h
  change ((10302 : ℕ) : ZMod 10303) = ((1 : ℕ) : ZMod 10303) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_211 : (3 : ZMod 211) ^ ((211 - 1) / 2) ≠ 1 := by
  have : NeZero 211 := ⟨by norm_num⟩
  have p2 : (3 : ZMod 211) ^ 2 = (9 : ZMod 211) := by
    rw [sq]; exact zmul_mod (by decide : (3 * 3) % 211 = 9)
  have p4 : (3 : ZMod 211) ^ 4 = (81 : ZMod 211) := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, p2]
    exact zmul_mod (by decide : (9 * 9) % 211 = 81)
  have p8 : (3 : ZMod 211) ^ 8 = (20 : ZMod 211) := by
    rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, p4]
    exact zmul_mod (by decide : (81 * 81) % 211 = 20)
  have p16 : (3 : ZMod 211) ^ 16 = (189 : ZMod 211) := by
    rw [show (16 : ℕ) = 8 + 8 by rfl, pow_add, p8]
    exact zmul_mod (by decide : (20 * 20) % 211 = 189)
  have p32 : (3 : ZMod 211) ^ 32 = (62 : ZMod 211) := by
    rw [show (32 : ℕ) = 16 + 16 by rfl, pow_add, p16]
    exact zmul_mod (by decide : (189 * 189) % 211 = 62)
  have p64 : (3 : ZMod 211) ^ 64 = (46 : ZMod 211) := by
    rw [show (64 : ℕ) = 32 + 32 by rfl, pow_add, p32]
    exact zmul_mod (by decide : (62 * 62) % 211 = 46)
  have hval : (3 : ZMod 211) ^ ((211 - 1) / 2) = (210 : ZMod 211) := by
    have hexp : (211 - 1) / 2 = 1 + 8 + 32 + 64 := by decide
    rw [hexp, pow_add, pow_add, pow_add, pow_one, p8, p32, p64]
    rw [show (3 : ZMod 211) * (20 : ZMod 211) = (60 : ZMod 211) from
      zmul_mod (by decide : (3 * 20) % 211 = 60)]
    rw [show (60 : ZMod 211) * (62 : ZMod 211) = (133 : ZMod 211) from
      zmul_mod (by decide : (60 * 62) % 211 = 133)]
    exact zmul_mod (by decide : (133 * 46) % 211 = 210)
  intro h
  rw [hval] at h
  change ((210 : ℕ) : ZMod 211) = ((1 : ℕ) : ZMod 211) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_101 : (3 : ZMod 101) ^ ((101 - 1) / 2) ≠ 1 := by
  have : NeZero 101 := ⟨by norm_num⟩
  have p2 : (3 : ZMod 101) ^ 2 = (9 : ZMod 101) := by
    rw [sq]; exact zmul_mod (by decide : (3 * 3) % 101 = 9)
  have p4 : (3 : ZMod 101) ^ 4 = (81 : ZMod 101) := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, p2]
    exact zmul_mod (by decide : (9 * 9) % 101 = 81)
  have p8 : (3 : ZMod 101) ^ 8 = (97 : ZMod 101) := by
    rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, p4]
    exact zmul_mod (by decide : (81 * 81) % 101 = 97)
  have p16 : (3 : ZMod 101) ^ 16 = (16 : ZMod 101) := by
    rw [show (16 : ℕ) = 8 + 8 by rfl, pow_add, p8]
    exact zmul_mod (by decide : (97 * 97) % 101 = 16)
  have p32 : (3 : ZMod 101) ^ 32 = (54 : ZMod 101) := by
    rw [show (32 : ℕ) = 16 + 16 by rfl, pow_add, p16]
    exact zmul_mod (by decide : (16 * 16) % 101 = 54)
  have hval : (3 : ZMod 101) ^ ((101 - 1) / 2) = (100 : ZMod 101) := by
    have hexp : (101 - 1) / 2 = 2 + 16 + 32 := by decide
    rw [hexp, pow_add, pow_add, p2, p16, p32]
    rw [show (9 : ZMod 101) * (16 : ZMod 101) = (43 : ZMod 101) from
      zmul_mod (by decide : (9 * 16) % 101 = 43)]
    exact zmul_mod (by decide : (43 * 54) % 101 = 100)
  intro h
  rw [hval] at h
  change ((100 : ℕ) : ZMod 101) = ((1 : ℕ) : ZMod 101) at h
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

private lemma five_dvd_sigma_four {p : ℕ} (hp : p.Prime) (hmod : p % 5 = 1) :
    5 ∣ sigma 1 (p ^ 4) := by
  have hval : sigma 1 (p ^ 4) = p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
    refine sigma_prime_pow_val p 4 _ hp ?_
    have hp1 : 1 ≤ p := hp.one_le
    have hp5 : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p hp.pos
    zify [hp1, hp5]
    ring
  rw [hval]
  have hpow : ∀ k : ℕ, p ^ k % 5 = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hmod]
  apply Nat.dvd_of_mod_eq_zero
  have h2 := hpow 2
  have h3 := hpow 3
  have h4 := hpow 4
  omega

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
  zify [hp1, hp3]; ring

private lemma prime_pow_sigma_lower4 {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 4 * sigma 1 (p ^ (2 * e)) := by
  refine prime_pow_sigma_lb hp he ?_
  have hp1 : 1 ≤ p := hp.one_le
  have hp5 : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p hp.pos
  zify [hp1, hp5]; ring

private lemma prime_pow_sigma_lower6 {p e : ℕ} (hp : p.Prime) (he : 3 ≤ e) :
    (p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤
      p ^ 6 * sigma 1 (p ^ (2 * e)) := by
  refine prime_pow_sigma_lb hp he ?_
  have hp1 : 1 ≤ p := hp.one_le
  have hp7 : 1 ≤ p ^ 7 := Nat.one_le_pow 7 p hp.pos
  zify [hp1, hp7]; ring

private lemma prime_pow_sigma_lower8 {p e : ℕ} (hp : p.Prime) (he : 4 ≤ e) :
    (p ^ 8 + p ^ 7 + p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤
      p ^ 8 * sigma 1 (p ^ (2 * e)) := by
  refine prime_pow_sigma_lb hp he ?_
  have hp1 : 1 ≤ p := hp.one_le
  have hp9 : 1 ≤ p ^ 9 := Nat.one_le_pow 9 p hp.pos
  zify [hp1, hp9]; ring

private lemma prime_pow_sigma_ub1 {p e : ℕ} (hp : p.Prime) (he : e = 1) :
    p ^ 2 * sigma 1 (p ^ (2 * e)) ≤ (p ^ 2 + p + 1) * p ^ (2 * e) := by
  subst he
  have hval : sigma 1 (p ^ (2 * 1)) = p ^ 2 + p + 1 := by
    refine sigma_prime_pow_val p 2 _ hp ?_
    have hp1 : 1 ≤ p := hp.one_le
    have hp3 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
    zify [hp1, hp3]; ring
  rw [hval, mul_comm]

private lemma prime_pow_sigma_ub2 {p e : ℕ} (hp : p.Prime) (he : e = 2) :
    p ^ 4 * sigma 1 (p ^ (2 * e)) ≤ (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) := by
  subst he
  have hval : sigma 1 (p ^ (2 * 2)) = p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
    refine sigma_prime_pow_val p 4 _ hp ?_
    have hp1 : 1 ≤ p := hp.one_le
    have hp5 : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p hp.pos
    zify [hp1, hp5]; ring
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
    have hcomm : den * ((U * num + den - 1) / den) = ((U * num + den - 1) / den) * den :=
      mul_comm _ _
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

private def smallDivs : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 37]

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
    rw [decide_eq_false hfail] at hchk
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
    checkP6Loop L p5 4 u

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
  rw [decide_eq_false hlb_imm] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases hub_bad : 27 * B ≤ 26 * U
  · simp [hub_bad] at hchk
  rw [decide_eq_false hub_bad] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hApos : 0 < A := by omega
  have hUpos : 0 < U := by
    by_contra h0
    have hU0 : U = 0 := by omega
    rw [hU0, zero_mul] at hU
    have hSApos : 0 < SA := by
      have hm2pos : 0 < m ^ 2 := pow_pos (Nat.pos_of_ne_zero hm0) 2
      have hsigpos : 0 < sigma 1 (m ^ 2) :=
        lt_of_lt_of_le hm2pos (self_le_sigma_one (pow_ne_zero 2 hm0))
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
    dsimp only [u]; split_ifs with hev
    · simp only [beq_iff_eq] at hev; omega
    · exact hp6_hi
  have hu_odd : u % 2 = 1 := by
    have : 2 ≤ hi := le_trans hp6.two_le hp6_hi
    dsimp only [u]; split_ifs with hev <;> (simp only [beq_iff_eq] at hev; omega)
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
  exact false_of_checkP6Loop hp6 hp6o h56 hlo 4 u hp6_u hu_odd hchk

private def p5Elim (U4 L4 p5 : ℕ) : Bool :=
  if hasSmallDiv p5 smallDivs then true
  else
    let s1 := p5 ^ 2 + p5 + 1
    let k1 := p5 ^ 2
    let s2 := p5 ^ 4 + p5 ^ 3 + p5 ^ 2 + p5 + 1
    let k2 := p5 ^ 4
    let s3 := p5 ^ 6 + p5 ^ 5 + p5 ^ 4 + p5 ^ 3 + p5 ^ 2 + p5 + 1
    let k3 := p5 ^ 6
    let U5 := ubStep U4 p5 (p5 - 1)
    if expGe2Mod p5 then
      if p5 % 5 == 1 then
        checkP6 U5 (lbStep L4 s3 k3) p5
      else
        checkP6 U5 (lbStep L4 s2 k2) p5
    else
      let L5 := lbStep L4 s1 k1
      if checkP6 U5 L5 p5 then true
      else if p5 % 5 == 1 then
        checkP6 (ubStep U4 s1 k1) L5 p5 &&
        checkP6 U5 (lbStep L4 s3 k3) p5
      else
        checkP6 (ubStep U4 s1 k1) L5 p5 &&
        checkP6 U5 (lbStep L4 s2 k2) p5

private lemma false_of_p5Elim {m A SA p5 p6 e5 e6 U4 L4 : ℕ}
    (hm0 : m ≠ 0) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp6o : p6 % 2 = 1)
    (h56 : p5 < p6) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hge2_5 : expGe2Mod p5 = true → 2 ≤ e5)
    (hne2_5 : p5 % 5 = 1 → e5 ≠ 2)
    (hBA : B < A)
    (hU4 : B * SA ≤ U4 * A) (hL4 : L4 * A ≤ B * SA)
    (hm2 : m ^ 2 = (A * p5 ^ (2 * e5)) * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) = (SA * sigma 1 (p5 ^ (2 * e5))) * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hchk : p5Elim U4 L4 p5 = true) : False := by
  unfold p5Elim at hchk
  by_cases hdiv : hasSmallDiv p5 smallDivs = true
  · exact absurd hp5 (not_prime_of_hasSmallDiv hdiv smallDivs_ge2)
  rw [Bool.eq_false_iff.mpr hdiv] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hBA5 : B < A * p5 ^ (2 * e5) :=
    lt_of_lt_of_le hBA (Nat.le_mul_of_pos_right A (pow_pos hp5.pos _))
  have hU5_gen := ubStep_spec hU4 (sigma_prime_pow_mul_sub_le p5 (2 * e5) hp5)
    (Nat.sub_pos_of_lt hp5.one_lt)
  by_cases hmod : expGe2Mod p5 = true
  · rw [hmod] at hchk; simp only [↓reduceIte] at hchk
    have he5_2 : 2 ≤ e5 := hge2_5 hmod
    by_cases h5 : p5 % 5 = 1
    · have h5b : (p5 % 5 == 1) = true := beq_iff_eq.mpr h5
      rw [h5b] at hchk; simp only [↓reduceIte] at hchk
      have he5_3 : 3 ≤ e5 := by have := hne2_5 h5; omega
      have hL5_3 := lbStep_spec hL4 (prime_pow_sigma_lower6 hp5 he5_3) (pow_pos hp5.pos 6)
      exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hBA5 hU5_gen hL5_3 hm2 hsig heq hchk
    · have h5b : (p5 % 5 == 1) = false := beq_eq_false_iff_ne.mpr h5
      rw [h5b] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      have hL5_2 := lbStep_spec hL4 (prime_pow_sigma_lower4 hp5 he5_2) (pow_pos hp5.pos 4)
      exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hBA5 hU5_gen hL5_2 hm2 hsig heq hchk
  · rw [Bool.eq_false_iff.mpr hmod] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hL5_1 := lbStep_spec hL4 (prime_pow_sigma_lower2 hp5 he5) (pow_pos hp5.pos 2)
    by_cases hfast : checkP6 (ubStep U4 p5 (p5 - 1))
        (lbStep L4 (p5 ^ 2 + p5 + 1) (p5 ^ 2)) p5 = true
    · exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hBA5 hU5_gen hL5_1 hm2 hsig heq hfast
    rw [Bool.eq_false_iff.mpr hfast] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases h5 : p5 % 5 = 1
    · have h5b : (p5 % 5 == 1) = true := beq_iff_eq.mpr h5
      rw [h5b] at hchk; simp only [↓reduceIte, Bool.and_eq_true] at hchk
      by_cases he5_1 : e5 = 1
      · have hU5_1 := ubStep_spec hU4 (prime_pow_sigma_ub1 hp5 he5_1) (pow_pos hp5.pos 2)
        exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hBA5 hU5_1 hL5_1 hm2 hsig heq hchk.1
      · have he5_3 : 3 ≤ e5 := by have := hne2_5 h5; omega
        have hL5_3 := lbStep_spec hL4 (prime_pow_sigma_lower6 hp5 he5_3) (pow_pos hp5.pos 6)
        exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hBA5 hU5_gen hL5_3 hm2 hsig heq hchk.2
    · have h5b : (p5 % 5 == 1) = false := beq_eq_false_iff_ne.mpr h5
      rw [h5b] at hchk; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
      by_cases he5_1 : e5 = 1
      · have hU5_1 := ubStep_spec hU4 (prime_pow_sigma_ub1 hp5 he5_1) (pow_pos hp5.pos 2)
        exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hBA5 hU5_1 hL5_1 hm2 hsig heq hchk.1
      · have hL5_2 := lbStep_spec hL4 (prime_pow_sigma_lower4 (e := e5) hp5 (by omega))
          (pow_pos hp5.pos 4)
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
    decide (M ≤ p4 + 2 + 2 ^ 12) &&
    allOdd (p5Elim U4 L4) M 11 (p4 + 2)

private lemma false_of_checkP5Range {m A SA p4 p5 p6 e5 e6 U4 L4 : ℕ}
    (hm0 : m ≠ 0) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4o : p4 % 2 = 1) (hp5o : p5 % 2 = 1) (hp6o : p6 % 2 = 1)
    (h45 : p4 < p5) (h56 : p5 < p6) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hge2_5 : expGe2Mod p5 = true → 2 ≤ e5)
    (hne2_5 : p5 % 5 = 1 → e5 ≠ 2)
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
  rw [decide_eq_false hlb_imm] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases hub_bad : 27 * B ≤ 26 * U4
  · simp [hub_bad] at hchk
  rw [decide_eq_false hub_bad] at hchk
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
  have helim := of_allOdd 11 (p4 + 2) p5 hall (by omega)
    (lt_of_lt_of_le hp5_lt hMcov) (by omega) hp5_lt
  exact false_of_p5Elim hm0 hp5 hp6 hp6o h56 he5 he6 hge2_5 hne2_5 hBA hU4 hL4 hm2 hsig heq helim

private def p4Elim (U3 L3 p4 : ℕ) : Bool :=
  let s1 := p4 ^ 2 + p4 + 1
  let k1 := p4 ^ 2
  let s2 := p4 ^ 4 + p4 ^ 3 + p4 ^ 2 + p4 + 1
  let k2 := p4 ^ 4
  let s3 := p4 ^ 6 + p4 ^ 5 + p4 ^ 4 + p4 ^ 3 + p4 ^ 2 + p4 + 1
  let k3 := p4 ^ 6
  let s4 := p4 ^ 8 + p4 ^ 7 + p4 ^ 6 + p4 ^ 5 + p4 ^ 4 + p4 ^ 3 + p4 ^ 2 + p4 + 1
  let k4 := p4 ^ 8
  let U4 := ubStep U3 p4 (p4 - 1)
  if p4 == 127 then
    checkP5Range (ubStep U3 s2 k2) (lbStep L3 s2 k2) p4 &&
    checkP5Range U4 (lbStep L3 s4 k4) p4
  else if p4 == 137 then
    checkP5Range U4 (lbStep L3 s3 k3) p4
  else if expGe2Mod p4 then
    if p4 % 5 == 1 then
      checkP5Range U4 (lbStep L3 s3 k3) p4
    else
      checkP5Range U4 (lbStep L3 s2 k2) p4
  else
    let L4 := lbStep L3 s1 k1
    if checkP5Range U4 L4 p4 then true
    else if p4 % 5 == 1 then
      checkP5Range (ubStep U3 s1 k1) L4 p4 &&
      checkP5Range U4 (lbStep L3 s3 k3) p4
    else
      checkP5Range (ubStep U3 s1 k1) L4 p4 &&
      checkP5Range U4 (lbStep L3 s2 k2) p4

private lemma false_of_p4Elim {m A SA p4 p5 p6 e4 e5 e6 U3 L3 : ℕ}
    (hm0 : m ≠ 0) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4o : p4 % 2 = 1) (hp5o : p5 % 2 = 1) (hp6o : p6 % 2 = 1)
    (h45 : p4 < p5) (h56 : p5 < p6) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hge2_4 : expGe2Mod p4 = true → 2 ≤ e4)
    (hne2_4 : p4 % 5 = 1 → e4 ≠ 2)
    (h127 : p4 = 127 → e4 = 2 ∨ 4 ≤ e4)
    (h137 : p4 = 137 → 3 ≤ e4)
    (hge2_5 : expGe2Mod p5 = true → 2 ≤ e5)
    (hne2_5 : p5 % 5 = 1 → e5 ≠ 2)
    (hBA : B < A)
    (hU3 : B * SA ≤ U3 * A) (hL3 : L3 * A ≤ B * SA)
    (hm2 : m ^ 2 = ((A * p4 ^ (2 * e4)) * p5 ^ (2 * e5)) * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) =
      ((SA * sigma 1 (p4 ^ (2 * e4))) * sigma 1 (p5 ^ (2 * e5))) * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hchk : p4Elim U3 L3 p4 = true) : False := by
  unfold p4Elim at hchk
  have hBA4 : B < A * p4 ^ (2 * e4) :=
    lt_of_lt_of_le hBA (Nat.le_mul_of_pos_right A (pow_pos hp4.pos _))
  have hU4_gen := ubStep_spec hU3 (sigma_prime_pow_mul_sub_le p4 (2 * e4) hp4)
    (Nat.sub_pos_of_lt hp4.one_lt)
  by_cases h127c : p4 = 127
  · have hb : (p4 == 127) = true := beq_iff_eq.mpr h127c
    rw [hb] at hchk; simp only [↓reduceIte, Bool.and_eq_true] at hchk
    rcases h127 h127c with he2 | he4_4
    · have hU4_2 := ubStep_spec hU3 (prime_pow_sigma_ub2 hp4 he2) (pow_pos hp4.pos 4)
      have hL4_2 := lbStep_spec hL3 (prime_pow_sigma_lower4 (e := e4) hp4 (by omega))
        (pow_pos hp4.pos 4)
      exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hge2_5 hne2_5
        hBA4 hU4_2 hL4_2 hm2 hsig heq hchk.1
    · have hL4_4 := lbStep_spec hL3 (prime_pow_sigma_lower8 hp4 he4_4) (pow_pos hp4.pos 8)
      exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hge2_5 hne2_5
        hBA4 hU4_gen hL4_4 hm2 hsig heq hchk.2
  rw [beq_eq_false_iff_ne.mpr h127c] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases h137c : p4 = 137
  · have hb : (p4 == 137) = true := beq_iff_eq.mpr h137c
    rw [hb] at hchk; simp only [↓reduceIte] at hchk
    have hL4_3 := lbStep_spec hL3 (prime_pow_sigma_lower6 hp4 (h137 h137c)) (pow_pos hp4.pos 6)
    exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hge2_5 hne2_5
      hBA4 hU4_gen hL4_3 hm2 hsig heq hchk
  rw [beq_eq_false_iff_ne.mpr h137c] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases hmod : expGe2Mod p4 = true
  · rw [hmod] at hchk; simp only [↓reduceIte] at hchk
    have he4_2 : 2 ≤ e4 := hge2_4 hmod
    by_cases h5 : p4 % 5 = 1
    · have h5b : (p4 % 5 == 1) = true := beq_iff_eq.mpr h5
      rw [h5b] at hchk; simp only [↓reduceIte] at hchk
      have he4_3 : 3 ≤ e4 := by have := hne2_4 h5; omega
      have hL4_3 := lbStep_spec hL3 (prime_pow_sigma_lower6 hp4 he4_3) (pow_pos hp4.pos 6)
      exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hge2_5 hne2_5
        hBA4 hU4_gen hL4_3 hm2 hsig heq hchk
    · have h5b : (p4 % 5 == 1) = false := beq_eq_false_iff_ne.mpr h5
      rw [h5b] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      have hL4_2 := lbStep_spec hL3 (prime_pow_sigma_lower4 hp4 he4_2) (pow_pos hp4.pos 4)
      exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hge2_5 hne2_5
        hBA4 hU4_gen hL4_2 hm2 hsig heq hchk
  · rw [Bool.eq_false_iff.mpr hmod] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hL4_1 := lbStep_spec hL3 (prime_pow_sigma_lower2 hp4 he4) (pow_pos hp4.pos 2)
    by_cases hfast : checkP5Range (ubStep U3 p4 (p4 - 1))
        (lbStep L3 (p4 ^ 2 + p4 + 1) (p4 ^ 2)) p4 = true
    · exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hge2_5 hne2_5
        hBA4 hU4_gen hL4_1 hm2 hsig heq hfast
    rw [Bool.eq_false_iff.mpr hfast] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases h5 : p4 % 5 = 1
    · have h5b : (p4 % 5 == 1) = true := beq_iff_eq.mpr h5
      rw [h5b] at hchk; simp only [↓reduceIte, Bool.and_eq_true] at hchk
      by_cases he4_1 : e4 = 1
      · have hU4_1 := ubStep_spec hU3 (prime_pow_sigma_ub1 hp4 he4_1) (pow_pos hp4.pos 2)
        exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hge2_5 hne2_5
          hBA4 hU4_1 hL4_1 hm2 hsig heq hchk.1
      · have he4_3 : 3 ≤ e4 := by have := hne2_4 h5; omega
        have hL4_3 := lbStep_spec hL3 (prime_pow_sigma_lower6 hp4 he4_3) (pow_pos hp4.pos 6)
        exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hge2_5 hne2_5
          hBA4 hU4_gen hL4_3 hm2 hsig heq hchk.2
    · have h5b : (p4 % 5 == 1) = false := beq_eq_false_iff_ne.mpr h5
      rw [h5b] at hchk; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
      by_cases he4_1 : e4 = 1
      · have hU4_1 := ubStep_spec hU3 (prime_pow_sigma_ub1 hp4 he4_1) (pow_pos hp4.pos 2)
        exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hge2_5 hne2_5
          hBA4 hU4_1 hL4_1 hm2 hsig heq hchk.1
      · have hL4_2 := lbStep_spec hL3 (prime_pow_sigma_lower4 (e := e4) hp4 (by omega))
          (pow_pos hp4.pos 4)
        exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hge2_5 hne2_5
          hBA4 hU4_gen hL4_2 hm2 hsig heq hchk.2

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

private lemma split_sigma6 {m p1 p2 p3 p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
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
  have hcop : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b →
      Nat.Coprime (a ^ (2 * m.factorization a)) (b ^ (2 * m.factorization b)) :=
    fun ha hb hlt => (ha.coprime_iff_not_dvd.mpr
      (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)).pow _ _
  have h13 := h12.trans h23; have h14 := h13.trans h34; have h15 := h14.trans h45; have h16 := h15.trans h56
  have h24 := h23.trans h34; have h25 := h24.trans h45; have h26 := h25.trans h56
  have h35 := h34.trans h45; have h36 := h35.trans h56
  have h46 := h45.trans h56
  have c1 := Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp1 hp2 h12) (hcop hp1 hp3 h13)) (hcop hp1 hp4 h14)) (hcop hp1 hp5 h15)) (hcop hp1 hp6 h16)
  have c2 := Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp2 hp3 h23) (hcop hp2 hp4 h24)) (hcop hp2 hp5 h25)) (hcop hp2 hp6 h26)
  have c3 := Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp3 hp4 h34) (hcop hp3 hp5 h35)) (hcop hp3 hp6 h36)
  have c4 := Nat.Coprime.mul_right (hcop hp4 hp5 h45) (hcop hp4 hp6 h46)
  have c5 := hcop hp5 hp6 h56
  refine ⟨hmsq, ?_⟩
  rw [hmsq]
  simp only [mul_assoc]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c1),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c2),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c3),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c4),
    isMultiplicative_sigma.map_mul_of_coprime c5]

private lemma p4_cases {p : ℕ} (hp : p.Prime) (hlo : 107 < p) (hhi : p < 347) :
    p = 109 ∨ p = 113 ∨ p = 127 ∨ p = 131 ∨ p = 137 ∨ p = 139 ∨
    p = 149 ∨ p = 151 ∨ p = 157 ∨ p = 163 ∨ p = 167 ∨ p = 173 ∨
    p = 179 ∨ p = 181 ∨ p = 191 ∨ p = 193 ∨ p = 197 ∨ p = 199 ∨
    p = 211 ∨ p = 223 ∨ p = 227 ∨ p = 229 ∨ p = 233 ∨ p = 239 ∨
    p = 241 ∨ p = 251 ∨ p = 257 ∨ p = 263 ∨ p = 269 ∨ p = 271 ∨
    p = 277 ∨ p = 281 ∨ p = 283 ∨ p = 293 ∨ p = 307 ∨ p = 311 ∨
    p = 313 ∨ p = 317 ∨ p = 331 ∨ p = 337 := by
  by_contra h
  simp only [not_or] at h
  interval_cases p <;> first | omega | exact absurd hp (by norm_num)

/-! ### Case A: `e2 = 2, e3 ≥ 4` -/

private abbrev UA : ℕ := 102952367730669
private abbrev LA : ℕ := 102952367730666

private lemma certA_109 : p4Elim UA LA 109 = true := by decide
private lemma certA_113 : p4Elim UA LA 113 = true := by decide
private lemma certA_127 : p4Elim UA LA 127 = true := by decide
private lemma certA_131 : p4Elim UA LA 131 = true := by decide
private lemma certA_137 : p4Elim UA LA 137 = true := by decide
private lemma certA_139 : p4Elim UA LA 139 = true := by decide
private lemma certA_149 : p4Elim UA LA 149 = true := by decide
private lemma certA_151 : p4Elim UA LA 151 = true := by decide
private lemma certA_157 : p4Elim UA LA 157 = true := by decide
private lemma certA_163 : p4Elim UA LA 163 = true := by decide
private lemma certA_167 : p4Elim UA LA 167 = true := by decide
private lemma certA_173 : p4Elim UA LA 173 = true := by decide
private lemma certA_179 : p4Elim UA LA 179 = true := by decide
private lemma certA_181 : p4Elim UA LA 181 = true := by decide
private lemma certA_191 : p4Elim UA LA 191 = true := by decide
private lemma certA_193 : p4Elim UA LA 193 = true := by decide
private lemma certA_197 : p4Elim UA LA 197 = true := by decide
private lemma certA_199 : p4Elim UA LA 199 = true := by decide
private lemma certA_211 : p4Elim UA LA 211 = true := by decide
private lemma certA_223 : p4Elim UA LA 223 = true := by decide
private lemma certA_227 : p4Elim UA LA 227 = true := by decide
private lemma certA_229 : p4Elim UA LA 229 = true := by decide
private lemma certA_233 : p4Elim UA LA 233 = true := by decide
private lemma certA_239 : p4Elim UA LA 239 = true := by decide
private lemma certA_241 : p4Elim UA LA 241 = true := by decide
private lemma certA_251 : p4Elim UA LA 251 = true := by decide
private lemma certA_257 : p4Elim UA LA 257 = true := by decide
private lemma certA_263 : p4Elim UA LA 263 = true := by decide
private lemma certA_269 : p4Elim UA LA 269 = true := by decide
private lemma certA_271 : p4Elim UA LA 271 = true := by decide
private lemma certA_277 : p4Elim UA LA 277 = true := by decide
private lemma certA_281 : p4Elim UA LA 281 = true := by decide
private lemma certA_283 : p4Elim UA LA 283 = true := by decide
private lemma certA_293 : p4Elim UA LA 293 = true := by decide
private lemma certA_307 : p4Elim UA LA 307 = true := by decide
private lemma certA_311 : p4Elim UA LA 311 = true := by decide
private lemma certA_313 : p4Elim UA LA 313 = true := by decide
private lemma certA_317 : p4Elim UA LA 317 = true := by decide
private lemma certA_331 : p4Elim UA LA 331 = true := by decide
private lemma certA_337 : p4Elim UA LA 337 = true := by decide

private lemma certA_all {p : ℕ} (hp : p.Prime) (hlo : 107 < p) (hhi : p < 347) :
    p4Elim UA LA p = true := by
  rcases p4_cases hp hlo hhi with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certA_109
  · exact certA_113
  · exact certA_127
  · exact certA_131
  · exact certA_137
  · exact certA_139
  · exact certA_149
  · exact certA_151
  · exact certA_157
  · exact certA_163
  · exact certA_167
  · exact certA_173
  · exact certA_179
  · exact certA_181
  · exact certA_191
  · exact certA_193
  · exact certA_197
  · exact certA_199
  · exact certA_211
  · exact certA_223
  · exact certA_227
  · exact certA_229
  · exact certA_233
  · exact certA_239
  · exact certA_241
  · exact certA_251
  · exact certA_257
  · exact certA_263
  · exact certA_269
  · exact certA_271
  · exact certA_277
  · exact certA_281
  · exact certA_283
  · exact certA_293
  · exact certA_307
  · exact certA_311
  · exact certA_313
  · exact certA_317
  · exact certA_331
  · exact certA_337

/-! ### Case B: `e2 ≥ 4, e3 ≥ 4` -/

private abbrev UB : ℕ := 102952367739550
private abbrev LB : ℕ := 102952367739547

private lemma certB_109 : p4Elim UB LB 109 = true := by decide
private lemma certB_113 : p4Elim UB LB 113 = true := by decide
private lemma certB_127 : p4Elim UB LB 127 = true := by decide
private lemma certB_131 : p4Elim UB LB 131 = true := by decide
private lemma certB_137 : p4Elim UB LB 137 = true := by decide
private lemma certB_139 : p4Elim UB LB 139 = true := by decide
private lemma certB_149 : p4Elim UB LB 149 = true := by decide
private lemma certB_151 : p4Elim UB LB 151 = true := by decide
private lemma certB_157 : p4Elim UB LB 157 = true := by decide
private lemma certB_163 : p4Elim UB LB 163 = true := by decide
private lemma certB_167 : p4Elim UB LB 167 = true := by decide
private lemma certB_173 : p4Elim UB LB 173 = true := by decide
private lemma certB_179 : p4Elim UB LB 179 = true := by decide
private lemma certB_181 : p4Elim UB LB 181 = true := by decide
private lemma certB_191 : p4Elim UB LB 191 = true := by decide
private lemma certB_193 : p4Elim UB LB 193 = true := by decide
private lemma certB_197 : p4Elim UB LB 197 = true := by decide
private lemma certB_199 : p4Elim UB LB 199 = true := by decide
private lemma certB_211 : p4Elim UB LB 211 = true := by decide
private lemma certB_223 : p4Elim UB LB 223 = true := by decide
private lemma certB_227 : p4Elim UB LB 227 = true := by decide
private lemma certB_229 : p4Elim UB LB 229 = true := by decide
private lemma certB_233 : p4Elim UB LB 233 = true := by decide
private lemma certB_239 : p4Elim UB LB 239 = true := by decide
private lemma certB_241 : p4Elim UB LB 241 = true := by decide
private lemma certB_251 : p4Elim UB LB 251 = true := by decide
private lemma certB_257 : p4Elim UB LB 257 = true := by decide
private lemma certB_263 : p4Elim UB LB 263 = true := by decide
private lemma certB_269 : p4Elim UB LB 269 = true := by decide
private lemma certB_271 : p4Elim UB LB 271 = true := by decide
private lemma certB_277 : p4Elim UB LB 277 = true := by decide
private lemma certB_281 : p4Elim UB LB 281 = true := by decide
private lemma certB_283 : p4Elim UB LB 283 = true := by decide
private lemma certB_293 : p4Elim UB LB 293 = true := by decide
private lemma certB_307 : p4Elim UB LB 307 = true := by decide
private lemma certB_311 : p4Elim UB LB 311 = true := by decide
private lemma certB_313 : p4Elim UB LB 313 = true := by decide
private lemma certB_317 : p4Elim UB LB 317 = true := by decide
private lemma certB_331 : p4Elim UB LB 331 = true := by decide
private lemma certB_337 : p4Elim UB LB 337 = true := by decide

private lemma certB_all {p : ℕ} (hp : p.Prime) (hlo : 107 < p) (hhi : p < 347) :
    p4Elim UB LB p = true := by
  rcases p4_cases hp hlo hhi with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certB_109
  · exact certB_113
  · exact certB_127
  · exact certB_131
  · exact certB_137
  · exact certB_139
  · exact certB_149
  · exact certB_151
  · exact certB_157
  · exact certB_163
  · exact certB_167
  · exact certB_173
  · exact certB_179
  · exact certB_181
  · exact certB_191
  · exact certB_193
  · exact certB_197
  · exact certB_199
  · exact certB_211
  · exact certB_223
  · exact certB_227
  · exact certB_229
  · exact certB_233
  · exact certB_239
  · exact certB_241
  · exact certB_251
  · exact certB_257
  · exact certB_263
  · exact certB_269
  · exact certB_271
  · exact certB_277
  · exact certB_281
  · exact certB_283
  · exact certB_293
  · exact certB_307
  · exact certB_311
  · exact certB_313
  · exact certB_317
  · exact certB_331
  · exact certB_337

private lemma p4_lt_347 {m A SA p4 p5 p6 e4 e5 e6 U0 : ℕ}
    (hm0 : m ≠ 0) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4o : p4 % 2 = 1) (hp5o : p5 % 2 = 1) (hp6o : p6 % 2 = 1)
    (h45 : p4 < p5) (h56 : p5 < p6) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hBA : B < A) (hU0 : B * SA ≤ U0 * A)
    (hm2 : m ^ 2 = ((A * p4 ^ (2 * e4)) * p5 ^ (2 * e5)) * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) =
      ((SA * sigma 1 (p4 ^ (2 * e4))) * sigma 1 (p5 ^ (2 * e5))) * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hU0_le : 26 * U0 * 347 * 349 * 351 < 27 * B * 346 * 348 * 350) :
    p4 < 347 := by
  by_contra hge
  have hp4M : 347 ≤ p4 := by omega
  have hp5M : 349 ≤ p5 := by omega
  have hp6M : 351 ≤ p6 := by omega
  have hu4 := up_mono (e := e4) hp4 (by decide) hp4M
  have hu5 := up_mono (e := e5) hp5 (by decide) hp5M
  have hu6 := up_mono (e := e6) hp6 (by decide) hp6M
  have hU : (B * 346 * 348 * 350) * sigma 1 (m ^ 2) ≤
      (U0 * 347 * 349 * 351) * m ^ 2 := by
    calc (B * 346 * 348 * 350) * sigma 1 (m ^ 2)
        = (((B * SA) * (346 * sigma 1 (p4 ^ (2 * e4)))) *
            (348 * sigma 1 (p5 ^ (2 * e5)))) *
            (350 * sigma 1 (p6 ^ (2 * e6))) := by rw [hsig]; ring
      _ ≤ (((U0 * A) * (347 * p4 ^ (2 * e4))) *
            (349 * p5 ^ (2 * e5))) *
            (351 * p6 ^ (2 * e6)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hU0 hu4) hu5) hu6
      _ = (U0 * 347 * 349 * 351) * m ^ 2 := by rw [hm2]; ring
  have hDm : B * 346 * 348 * 350 < m ^ 2 := by
    have h4le : 346 ≤ p4 ^ (2 * e4) := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
    have h5le : 348 ≤ p5 ^ (2 * e5) := le_trans (by omega) (Nat.le_self_pow (by omega) p5)
    have h6le : 350 ≤ p6 ^ (2 * e6) := le_trans (by omega) (Nat.le_self_pow (by omega) p6)
    rw [hm2]
    exact Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le hBA h4le (pow_pos hp4.pos _))
        h5le (pow_pos hp5.pos _))
      h6le (pow_pos hp6.pos _)
  exact elim_upper27 hm0 heq hDm hU (by linarith only [hU0_le])

private lemma hev_UA :
    ubStep (ubStep (ubStep B 101 (101 - 1))
      (103 ^ 4 + 103 ^ 3 + 103 ^ 2 + 103 + 1) (103 ^ 4)) 107 (107 - 1) = UA := by
  norm_num [ubStep]

private lemma hev_LA :
    lbStep (lbStep (lbStep B (101 ^ 6 + 101 ^ 5 + 101 ^ 4 + 101 ^ 3 + 101 ^ 2 + 101 + 1)
      (101 ^ 6)) (103 ^ 4 + 103 ^ 3 + 103 ^ 2 + 103 + 1) (103 ^ 4))
      (107 ^ 8 + 107 ^ 7 + 107 ^ 6 + 107 ^ 5 + 107 ^ 4 + 107 ^ 3 + 107 ^ 2 + 107 + 1)
      (107 ^ 8) = LA := by
  norm_num [lbStep]

private lemma hev_UB :
    ubStep (ubStep (ubStep B 101 (101 - 1)) 103 (103 - 1)) 107 (107 - 1) = UB := by
  norm_num [ubStep]

private lemma hev_LB :
    lbStep (lbStep (lbStep B (101 ^ 6 + 101 ^ 5 + 101 ^ 4 + 101 ^ 3 + 101 ^ 2 + 101 + 1)
      (101 ^ 6)) (103 ^ 8 + 103 ^ 7 + 103 ^ 6 + 103 ^ 5 + 103 ^ 4 + 103 ^ 3 + 103 ^ 2 + 103 + 1)
      (103 ^ 8)) (107 ^ 8 + 107 ^ 7 + 107 ^ 6 + 107 ^ 5 + 107 ^ 4 + 107 ^ 3 + 107 ^ 2 + 107 + 1)
      (107 ^ 8) = LB := by
  norm_num [lbStep]

private lemma dvd_29_103_6 :
    29 ∣ 103 ^ 6 + 103 ^ 5 + 103 ^ 4 + 103 ^ 3 + 103 ^ 2 + 103 + 1 := by norm_num

private lemma dvd_211_107_4 :
    211 ∣ 107 ^ 4 + 107 ^ 3 + 107 ^ 2 + 107 + 1 := by norm_num

private lemma dvd_29_107_6 :
    29 ∣ 107 ^ 6 + 107 ^ 5 + 107 ^ 4 + 107 ^ 3 + 107 ^ 2 + 107 + 1 := by norm_num

private lemma dvd_7_127_6 :
    7 ∣ 127 ^ 6 + 127 ^ 5 + 127 ^ 4 + 127 ^ 3 + 127 ^ 2 + 127 + 1 := by norm_num

private lemma dvd_101_137_4 :
    101 ∣ 137 ^ 4 + 137 ^ 3 + 137 ^ 2 + 137 + 1 := by norm_num

private lemma p4_lt_347_A : 26 * UA * 347 * 349 * 351 < 27 * B * 346 * 348 * 350 := by norm_num

private lemma p4_lt_347_B : 26 * UB * 347 * 349 * 351 < 27 * B * 346 * 348 * 350 := by norm_num

private lemma B_lt_base : B < (101 ^ 6 * 103 ^ 4) * 107 ^ 8 := by norm_num

private lemma elim_caseA {m p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hp1 : (101 : ℕ).Prime) (hp2 : (103 : ℕ).Prime) (hp3 : (107 : ℕ).Prime)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4o : p4 % 2 = 1) (hp5o : p5 % 2 = 1) (hp6o : p6 % 2 = 1)
    (h34 : 107 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he1_3 : 3 ≤ m.factorization 101) (he2_eq : m.factorization 103 = 2)
    (he3_4 : 4 ≤ m.factorization 107)
    (he4_1 : 1 ≤ m.factorization p4) (he5_1 : 1 ≤ m.factorization p5) (he6_1 : 1 ≤ m.factorization p6)
    (hge2_4 : expGe2Mod p4 = true → 2 ≤ m.factorization p4)
    (hne2_4 : p4 % 5 = 1 → m.factorization p4 ≠ 2)
    (h127 : p4 = 127 → m.factorization p4 = 2 ∨ 4 ≤ m.factorization p4)
    (h137 : p4 = 137 → 3 ≤ m.factorization p4)
    (hge2_5 : expGe2Mod p5 = true → 2 ≤ m.factorization p5)
    (hne2_5 : p5 % 5 = 1 → m.factorization p5 ≠ 2)
    (hm2 : m ^ 2 = ((((101 ^ (2 * m.factorization 101) * 103 ^ (2 * m.factorization 103)) *
      107 ^ (2 * m.factorization 107)) * p4 ^ (2 * m.factorization p4)) *
      p5 ^ (2 * m.factorization p5)) * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = ((((sigma 1 (101 ^ (2 * m.factorization 101)) *
      sigma 1 (103 ^ (2 * m.factorization 103))) * sigma 1 (107 ^ (2 * m.factorization 107))) *
      sigma 1 (p4 ^ (2 * m.factorization p4))) * sigma 1 (p5 ^ (2 * m.factorization p5))) *
      sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1) : False := by
  set A0 := (101 ^ (2 * m.factorization 101) * 103 ^ (2 * m.factorization 103)) *
    107 ^ (2 * m.factorization 107)
  set SA0 := (sigma 1 (101 ^ (2 * m.factorization 101)) * sigma 1 (103 ^ (2 * m.factorization 103))) *
    sigma 1 (107 ^ (2 * m.factorization 107))
  have hBA0 : B < A0 := by
    have h1 : 101 ^ 6 ≤ 101 ^ (2 * m.factorization 101) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 103 ^ 4 ≤ 103 ^ (2 * m.factorization 103) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 107 ^ 8 ≤ 107 ^ (2 * m.factorization 107) := Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_lt_of_le B_lt_base (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3)
  have hU0 : B * SA0 ≤ UA * A0 := by
    have h1 := ubStep_spec (le_rfl : B * 1 ≤ B * 1)
      (sigma_prime_pow_mul_sub_le 101 (2 * m.factorization 101) hp1) (by decide)
    have h2 := ubStep_spec h1 (prime_pow_sigma_ub2 hp2 he2_eq) (by decide)
    have h3 := ubStep_spec h2 (sigma_prime_pow_mul_sub_le 107 (2 * m.factorization 107) hp3) (by decide)
    rw [hev_UA] at h3
    simpa [A0, SA0, one_mul, mul_assoc] using h3
  have hL0 : LA * A0 ≤ B * SA0 := by
    have h1 := lbStep_spec (le_rfl : B * 1 ≤ B * 1) (prime_pow_sigma_lower6 hp1 he1_3) (by decide)
    have h2 := lbStep_spec h1 (prime_pow_sigma_lower4 (e := m.factorization 103) hp2 (le_of_eq he2_eq.symm)) (by decide)
    have h3 := lbStep_spec h2 (prime_pow_sigma_lower8 hp3 he3_4) (by decide)
    rw [hev_LA] at h3
    simpa [A0, SA0, one_mul, mul_assoc] using h3
  have hp4_lt : p4 < 347 :=
    p4_lt_347 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hBA0 hU0 hm2 hsig heq p4_lt_347_A
  exact false_of_p4Elim hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1
    hge2_4 hne2_4 h127 h137 hge2_5 hne2_5 hBA0 hU0 hL0 hm2 hsig heq
    (certA_all hp4 h34 hp4_lt)

private lemma elim_caseB {m p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hp1 : (101 : ℕ).Prime) (hp2 : (103 : ℕ).Prime) (hp3 : (107 : ℕ).Prime)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4o : p4 % 2 = 1) (hp5o : p5 % 2 = 1) (hp6o : p6 % 2 = 1)
    (h34 : 107 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he1_3 : 3 ≤ m.factorization 101) (he2_4 : 4 ≤ m.factorization 103)
    (he3_4 : 4 ≤ m.factorization 107)
    (he4_1 : 1 ≤ m.factorization p4) (he5_1 : 1 ≤ m.factorization p5) (he6_1 : 1 ≤ m.factorization p6)
    (hge2_4 : expGe2Mod p4 = true → 2 ≤ m.factorization p4)
    (hne2_4 : p4 % 5 = 1 → m.factorization p4 ≠ 2)
    (h127 : p4 = 127 → m.factorization p4 = 2 ∨ 4 ≤ m.factorization p4)
    (h137 : p4 = 137 → 3 ≤ m.factorization p4)
    (hge2_5 : expGe2Mod p5 = true → 2 ≤ m.factorization p5)
    (hne2_5 : p5 % 5 = 1 → m.factorization p5 ≠ 2)
    (hm2 : m ^ 2 = ((((101 ^ (2 * m.factorization 101) * 103 ^ (2 * m.factorization 103)) *
      107 ^ (2 * m.factorization 107)) * p4 ^ (2 * m.factorization p4)) *
      p5 ^ (2 * m.factorization p5)) * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = ((((sigma 1 (101 ^ (2 * m.factorization 101)) *
      sigma 1 (103 ^ (2 * m.factorization 103))) * sigma 1 (107 ^ (2 * m.factorization 107))) *
      sigma 1 (p4 ^ (2 * m.factorization p4))) * sigma 1 (p5 ^ (2 * m.factorization p5))) *
      sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1) : False := by
  set A0 := (101 ^ (2 * m.factorization 101) * 103 ^ (2 * m.factorization 103)) *
    107 ^ (2 * m.factorization 107)
  set SA0 := (sigma 1 (101 ^ (2 * m.factorization 101)) * sigma 1 (103 ^ (2 * m.factorization 103))) *
    sigma 1 (107 ^ (2 * m.factorization 107))
  have hBA0 : B < A0 := by
    have h1 : 101 ^ 6 ≤ 101 ^ (2 * m.factorization 101) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 103 ^ 4 ≤ 103 ^ (2 * m.factorization 103) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 107 ^ 8 ≤ 107 ^ (2 * m.factorization 107) := Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_lt_of_le B_lt_base (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3)
  have hU0 : B * SA0 ≤ UB * A0 := by
    have h1 := ubStep_spec (le_rfl : B * 1 ≤ B * 1)
      (sigma_prime_pow_mul_sub_le 101 (2 * m.factorization 101) hp1) (by decide)
    have h2 := ubStep_spec h1 (sigma_prime_pow_mul_sub_le 103 (2 * m.factorization 103) hp2) (by decide)
    have h3 := ubStep_spec h2 (sigma_prime_pow_mul_sub_le 107 (2 * m.factorization 107) hp3) (by decide)
    rw [hev_UB] at h3
    simpa [A0, SA0, one_mul, mul_assoc] using h3
  have hL0 : LB * A0 ≤ B * SA0 := by
    have h1 := lbStep_spec (le_rfl : B * 1 ≤ B * 1) (prime_pow_sigma_lower6 hp1 he1_3) (by decide)
    have h2 := lbStep_spec h1 (prime_pow_sigma_lower8 hp2 he2_4) (by decide)
    have h3 := lbStep_spec h2 (prime_pow_sigma_lower8 hp3 he3_4) (by decide)
    rw [hev_LB] at h3
    simpa [A0, SA0, one_mul, mul_assoc] using h3
  have hp4_lt : p4 < 347 :=
    p4_lt_347 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hBA0 hU0 hm2 hsig heq p4_lt_347_B
  exact false_of_p4Elim hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1
    hge2_4 hne2_4 h127 h137 hge2_5 hne2_5 hBA0 hU0 hL0 hm2 hsig heq
    (certB_all hp4 h34 hp4_lt)

theorem result :
    OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro m hodd hc6 hge101 h101d h103d hge107 hle107 hm3 hm7 _h841 _h6889 hs_e
    _hs3 hs5 hs7 _hs17 _hs19 hs29 _hs31 _hs41 _hs43 _hs53 _hs67 _h13 _h4 heq_raw
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := by omega
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, h27m, hsig_ge] at heq_raw ⊢
    linarith only [heq_raw]
  obtain ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    hp1, hp2, hp3, hp4, hp5, hp6, h1d, h2d, h3d, h4d, h5d, h6d, hpf⟩ := omega6_decompose hc6
  have hodd_p : ∀ {p : ℕ}, p.Prime → p ∣ m → p % 2 = 1 := fun _ hd =>
    Nat.odd_iff.mp (Odd.of_dvd_nat hodd hd)
  have hp4o := hodd_p hp4 h4d
  have hp5o := hodd_p hp5 h5d
  have hp6o := hodd_p hp6 h6d
  have hmem_p : ∀ {x : ℕ}, x.Prime → x ∣ m → x ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ) := by
    intro x hxp hxd; rw [← hpf]; exact Nat.mem_primeFactors.mpr ⟨hxp, hxd, hm0⟩
  have hp1_eq : p1 = 101 := by
    have hm1' := hmem_p (by norm_num) h101d
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1'
    have hle : p1 ≤ 101 := by
      rcases hm1' with h | h | h | h | h | h <;> linarith only [h, h12, h23, h34, h45, h56]
    exact le_antisymm hle (hge101 p1 hp1 h1d)
  subst hp1_eq
  have hp2_eq : p2 = 103 := by
    have hm2' := hmem_p (by norm_num) h103d
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm2'
    have hle : p2 ≤ 103 := by
      rcases hm2' with h | h | h | h | h | h <;> linarith only [h, h12, h23, h34, h45, h56]
    refine le_antisymm hle ?_
    by_contra hlt; push Not at hlt
    interval_cases p2; exact absurd hp2 (by norm_num)
  subst hp2_eq
  have hp3_eq : p3 = 107 := by
    have hlo : 107 ≤ p3 := hge107 p3 hp3 h3d h23
    obtain ⟨q, hqp, hqd, hgtq, hqhi⟩ := hle107
    have hqm := hmem_p hqp hqd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    have hhi : p3 ≤ 107 := by
      rcases hqm with h | h | h | h | h | h <;> linarith only [h, h12, hgtq, hqhi, h34, h45, h56]
    exact le_antisymm hhi hlo
  subst hp3_eq
  obtain ⟨hm2, hsig⟩ := split_sigma6 hm0 hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
  have he_ge1 : ∀ {p : ℕ}, p.Prime → p ∣ m → 1 ≤ m.factorization p := fun hp hd =>
    (hp.dvd_iff_one_le_factorization hm0).mp hd
  have he1_1 := he_ge1 hp1 h1d
  have he4_1 := he_ge1 hp4 h4d
  have he5_1 := he_ge1 hp5 h5d
  have he6_1 := he_ge1 hp6 h6d
  have hsig1_dvd : sigma 1 (101 ^ (2 * m.factorization 101)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _
  have hsig2_dvd : sigma 1 (103 ^ (2 * m.factorization 103)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _
  have hsig3_dvd : sigma 1 (107 ^ (2 * m.factorization 107)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
  have hsig4_dvd : sigma 1 (p4 ^ (2 * m.factorization p4)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hsig5_dvd : sigma 1 (p5 ^ (2 * m.factorization p5)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hne2_mod5 : ∀ {p : ℕ}, p.Prime → p % 5 = 1 →
      sigma 1 (p ^ (2 * m.factorization p)) ∣ sigma 1 (m ^ 2) → m.factorization p ≠ 2 := by
    intro p hp hmod hdvd he2
    have h5d : 5 ∣ sigma 1 (p ^ 4) := five_dvd_sigma_four hp hmod
    rw [he2] at hdvd
    exact hs5 (dvd_trans h5d hdvd)
  have he1_3 : 3 ≤ m.factorization 101 := by
    have hne1 : m.factorization 101 ≠ 1 := by
      intro he1_eq
      have hnot : ¬ 10303 ∣ sigma 1 (m ^ 2) :=
        hs_e 10303 (by norm_num) (by norm_num) euler_bad_10303
      have hd1 := hsig1_dvd
      rw [he1_eq] at hd1
      have hval : sigma 1 (101 ^ (2 * 1)) = 10303 :=
        sigma_prime_pow_val 101 2 10303 hp1 (by norm_num)
      rw [hval] at hd1
      exact hnot hd1
    have hne2 : m.factorization 101 ≠ 2 := hne2_mod5 hp1 (by decide) hsig1_dvd
    omega
  have he2_2 : 2 ≤ m.factorization 103 :=
    (hp2.pow_dvd_iff_le_factorization hm0).mp (hm3 103 hp2 h2d (by decide))
  have he2_ne3 : m.factorization 103 ≠ 3 := by
    intro he2_eq
    have hd2 := hsig2_dvd
    rw [he2_eq] at hd2
    have hval : sigma 1 (103 ^ (2 * 3)) = 103 ^ 6 + 103 ^ 5 + 103 ^ 4 + 103 ^ 3 + 103 ^ 2 + 103 + 1 :=
      sigma_prime_pow_val 103 6 _ hp2 (by norm_num)
    rw [hval] at hd2
    exact hs29 (dvd_trans dvd_29_103_6 hd2)
  have he3_2 : 2 ≤ m.factorization 107 :=
    (hp3.pow_dvd_iff_le_factorization hm0).mp (hm7 107 hp3 h3d (Or.inl (by decide)))
  have he3_4 : 4 ≤ m.factorization 107 := by
    have hne2 : m.factorization 107 ≠ 2 := by
      intro he3_eq
      have hnot : ¬ 211 ∣ sigma 1 (m ^ 2) :=
        hs_e 211 (by norm_num) (by norm_num) euler_bad_211
      have hd3 := hsig3_dvd
      rw [he3_eq] at hd3
      have hval : sigma 1 (107 ^ (2 * 2)) = 107 ^ 4 + 107 ^ 3 + 107 ^ 2 + 107 + 1 :=
        sigma_prime_pow_val 107 4 _ hp3 (by norm_num)
      rw [hval] at hd3
      exact hnot (dvd_trans dvd_211_107_4 hd3)
    have hne3 : m.factorization 107 ≠ 3 := by
      intro he3_eq
      have hd3 := hsig3_dvd
      rw [he3_eq] at hd3
      have hval : sigma 1 (107 ^ (2 * 3)) = 107 ^ 6 + 107 ^ 5 + 107 ^ 4 + 107 ^ 3 + 107 ^ 2 + 107 + 1 :=
        sigma_prime_pow_val 107 6 _ hp3 (by norm_num)
      rw [hval] at hd3
      exact hs29 (dvd_trans dvd_29_107_6 hd3)
    omega
  have hge2_p : ∀ {p : ℕ}, p.Prime → p ∣ m → expGe2Mod p = true → 2 ≤ m.factorization p := by
    intro p hp hd hmod
    simp only [expGe2Mod, Bool.or_eq_true, beq_iff_eq] at hmod
    have hsq : p ^ 2 ∣ m := by
      rcases hmod with (h3 | h72) | h74
      · exact hm3 p hp hd h3
      · exact hm7 p hp hd (Or.inl h72)
      · exact hm7 p hp hd (Or.inr h74)
    exact (hp.pow_dvd_iff_le_factorization hm0).mp hsq
  have hge2_4 := hge2_p hp4 h4d
  have hge2_5 := hge2_p hp5 h5d
  have hne2_4 : p4 % 5 = 1 → m.factorization p4 ≠ 2 := fun hmod => hne2_mod5 hp4 hmod hsig4_dvd
  have hne2_5 : p5 % 5 = 1 → m.factorization p5 ≠ 2 := fun hmod => hne2_mod5 hp5 hmod hsig5_dvd
  have h127 : p4 = 127 → m.factorization p4 = 2 ∨ 4 ≤ m.factorization p4 := by
    intro hp4_eq
    have he4_2 : 2 ≤ m.factorization p4 := hge2_4 (by rw [hp4_eq]; decide)
    have hne3 : m.factorization p4 ≠ 3 := by
      intro he4_3
      have hd4 := hsig4_dvd
      rw [he4_3, hp4_eq] at hd4
      have hval : sigma 1 (127 ^ (2 * 3)) =
          127 ^ 6 + 127 ^ 5 + 127 ^ 4 + 127 ^ 3 + 127 ^ 2 + 127 + 1 :=
        sigma_prime_pow_val 127 6 _ (hp4_eq ▸ hp4) (by norm_num)
      rw [hval] at hd4
      exact hs7 (dvd_trans dvd_7_127_6 hd4)
    omega
  have h137 : p4 = 137 → 3 ≤ m.factorization p4 := by
    intro hp4_eq
    have he4_2 : 2 ≤ m.factorization p4 := hge2_4 (by rw [hp4_eq]; decide)
    have hne2 : m.factorization p4 ≠ 2 := by
      intro he4_2eq
      have hnot : ¬ 101 ∣ sigma 1 (m ^ 2) :=
        hs_e 101 (by norm_num) (by norm_num) euler_bad_101
      have hd4 := hsig4_dvd
      rw [he4_2eq, hp4_eq] at hd4
      have hval : sigma 1 (137 ^ (2 * 2)) = 137 ^ 4 + 137 ^ 3 + 137 ^ 2 + 137 + 1 :=
        sigma_prime_pow_val 137 4 _ (hp4_eq ▸ hp4) (by norm_num)
      rw [hval] at hd4
      exact hnot (dvd_trans dvd_101_137_4 hd4)
    omega
  by_cases he2_eq : m.factorization 103 = 2
  · exact elim_caseA hm0 hp1 hp2 hp3 hp4 hp5 hp6 hp4o hp5o hp6o h34 h45 h56
      he1_3 he2_eq he3_4 he4_1 he5_1 he6_1 hge2_4 hne2_4 h127 h137 hge2_5 hne2_5 hm2 hsig heq
  · have he2_4 : 4 ≤ m.factorization 103 := by omega
    exact elim_caseB hm0 hp1 hp2 hp3 hp4 hp5 hp6 hp4o hp5o hp6o h34 h45 h56
      he1_3 he2_4 he3_4 he4_1 he5_1 he6_1 hge2_4 hne2_4 h127 h137 hge2_5 hne2_5 hm2 hsig heq

end Child0

namespace Child1
-- Credit: @longvvy

/-!
# Ruling out `p₁ = 101, p₂ = 103, p₃ = 109` for `ω(m) = 6`

Proof of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2`.

Key deductions:
* For `p₁ = 101`, `σ(101²) = 10303` is prime with `3^5151 ≡ -1 (mod 10303)` and
  `5 ∣ σ(101⁴)`, forcing `e₁ ≥ 3`.
* For `p₂ = 103`, `103 ≡ 1 (mod 3)` forces `e₂ ≥ 2`.
* For `p₃ = 109`, `109 ≡ 1 (mod 3)` forces `e₃ ≥ 2` and `31 ∣ σ(109⁴)` forces `e₃ ≥ 3`.
* With fixed-point scale `B = 10¹³`, the combined abundance product lies in
  `[10293454973693/B, 10293454974584/B]`, forcing `113 ≤ p₄ ≤ 337`. Splitting
  `p₂ = 103` into `e₂ = 2` vs `e₂ ≥ 3` only on the six primes `{127, 137, 151, 191, 193, 197}`
  and using the elementary divisibilities `5 ∣ σ(p⁴)` for `p ≡ 1 (mod 5)`,
  `7 ∣ σ(127⁶)`, and `19 ∣ σ(197²)` eliminates every triple `(p₄, p₅, p₆)` via
  a kernel-verified fixed-point branch-and-bound certificate with no Euler-criterion
  checks beyond `10303`.
-/

open ArithmeticFunction

private abbrev Scale : ℕ := 10000000000000

private lemma le_sigma_self {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma zmod_mul_mod {q a b c : ℕ} (h : (a * b) % q = c) :
    (a : ZMod q) * (b : ZMod q) = (c : ZMod q) := by
  calc (a : ZMod q) * (b : ZMod q)
      = ((a * b : ℕ) : ZMod q) := by push_cast; rfl
    _ = (((a * b) % q : ℕ) : ZMod q) := (ZMod.natCast_mod (a * b) q).symm
    _ = (c : ZMod q) := by rw [h]

private lemma euler_bad_10303 : (3 : ZMod 10303) ^ ((10303 - 1) / 2) ≠ 1 := by
  have : NeZero 10303 := ⟨by norm_num⟩
  have h2 : (3 : ZMod 10303) ^ 2 = (9 : ZMod 10303) := by
    rw [sq]; exact zmod_mul_mod (by decide : (3 * 3) % 10303 = 9)
  have h4 : (3 : ZMod 10303) ^ 4 = (81 : ZMod 10303) := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, h2]
    exact zmod_mul_mod (by decide : (9 * 9) % 10303 = 81)
  have h8 : (3 : ZMod 10303) ^ 8 = (6561 : ZMod 10303) := by
    rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, h4]
    exact zmod_mul_mod (by decide : (81 * 81) % 10303 = 6561)
  have h16 : (3 : ZMod 10303) ^ 16 = (787 : ZMod 10303) := by
    rw [show (16 : ℕ) = 8 + 8 by rfl, pow_add, h8]
    exact zmod_mul_mod (by decide : (6561 * 6561) % 10303 = 787)
  have h32 : (3 : ZMod 10303) ^ 32 = (1189 : ZMod 10303) := by
    rw [show (32 : ℕ) = 16 + 16 by rfl, pow_add, h16]
    exact zmod_mul_mod (by decide : (787 * 787) % 10303 = 1189)
  have h64 : (3 : ZMod 10303) ^ 64 = (2210 : ZMod 10303) := by
    rw [show (64 : ℕ) = 32 + 32 by rfl, pow_add, h32]
    exact zmod_mul_mod (by decide : (1189 * 1189) % 10303 = 2210)
  have h128 : (3 : ZMod 10303) ^ 128 = (478 : ZMod 10303) := by
    rw [show (128 : ℕ) = 64 + 64 by rfl, pow_add, h64]
    exact zmod_mul_mod (by decide : (2210 * 2210) % 10303 = 478)
  have h256 : (3 : ZMod 10303) ^ 256 = (1818 : ZMod 10303) := by
    rw [show (256 : ℕ) = 128 + 128 by rfl, pow_add, h128]
    exact zmod_mul_mod (by decide : (478 * 478) % 10303 = 1818)
  have h512 : (3 : ZMod 10303) ^ 512 = (8164 : ZMod 10303) := by
    rw [show (512 : ℕ) = 256 + 256 by rfl, pow_add, h256]
    exact zmod_mul_mod (by decide : (1818 * 1818) % 10303 = 8164)
  have h1024 : (3 : ZMod 10303) ^ 1024 = (789 : ZMod 10303) := by
    rw [show (1024 : ℕ) = 512 + 512 by rfl, pow_add, h512]
    exact zmod_mul_mod (by decide : (8164 * 8164) % 10303 = 789)
  have h2048 : (3 : ZMod 10303) ^ 2048 = (4341 : ZMod 10303) := by
    rw [show (2048 : ℕ) = 1024 + 1024 by rfl, pow_add, h1024]
    exact zmod_mul_mod (by decide : (789 * 789) % 10303 = 4341)
  have h4096 : (3 : ZMod 10303) ^ 4096 = (94 : ZMod 10303) := by
    rw [show (4096 : ℕ) = 2048 + 2048 by rfl, pow_add, h2048]
    exact zmod_mul_mod (by decide : (4341 * 4341) % 10303 = 94)
  have hval : (3 : ZMod 10303) ^ ((10303 - 1) / 2) = (10302 : ZMod 10303) := by
    have hexp : (10303 - 1) / 2 = 1 + 2 + 4 + 8 + 16 + 1024 + 4096 := by decide
    rw [hexp, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add,
      pow_one, h2, h4, h8, h16, h1024, h4096]
    rw [show (3 : ZMod 10303) * (9 : ZMod 10303) = (27 : ZMod 10303) from
      zmod_mul_mod (by decide : (3 * 9) % 10303 = 27)]
    rw [show (27 : ZMod 10303) * (81 : ZMod 10303) = (2187 : ZMod 10303) from
      zmod_mul_mod (by decide : (27 * 81) % 10303 = 2187)]
    rw [show (2187 : ZMod 10303) * (6561 : ZMod 10303) = (7131 : ZMod 10303) from
      zmod_mul_mod (by decide : (2187 * 6561) % 10303 = 7131)]
    rw [show (7131 : ZMod 10303) * (787 : ZMod 10303) = (7265 : ZMod 10303) from
      zmod_mul_mod (by decide : (7131 * 787) % 10303 = 7265)]
    rw [show (7265 : ZMod 10303) * (789 : ZMod 10303) = (3617 : ZMod 10303) from
      zmod_mul_mod (by decide : (7265 * 789) % 10303 = 3617)]
    exact zmod_mul_mod (by decide : (3617 * 94) % 10303 = 10302)
  intro h
  rw [hval] at h
  change ((10302 : ℕ) : ZMod 10303) = ((1 : ℕ) : ZMod 10303) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

/-! ### Prime-power sigma inequalities -/

private lemma sigma_geom (p k : ℕ) (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ k) = p ^ (k + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hp1 : 1 ≤ p := hp.one_le
    have hk1 : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
    have hk2 : 1 ≤ p ^ (k + 2) := Nat.one_le_pow _ _ hp.pos
    zify [hp1, hk1, hk2]
    ring

private lemma sigma_eval (p k v : ℕ) (hp : p.Prime)
    (hv : (p - 1) * v = p ^ (k + 1) - 1) : sigma 1 (p ^ k) = v := by
  have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  exact Nat.eq_of_mul_eq_mul_left hpos ((sigma_geom p k hp).trans hv.symm)

private lemma dvd_sigma_pow_of_mod_eq_one {p k q : ℕ} (hp : p.Prime) (hq1 : 1 < q)
    (hq : p % q = 1) (hk : q ∣ k + 1) : q ∣ sigma 1 (p ^ k) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  have h1q : 1 % q = 1 := Nat.mod_eq_of_lt hq1
  have hpow : ∀ i : ℕ, p ^ i % q = 1 := by
    intro i
    induction i with
    | zero => simpa using h1q
    | succ i ih => rw [pow_succ, Nat.mul_mod, ih, hq, mul_one, h1q]
  have hsum : (∑ i ∈ Finset.range (k + 1), p ^ i) % q = (∑ _i ∈ Finset.range (k + 1), 1) % q := by
    rw [Finset.sum_nat_mod, Finset.sum_nat_mod]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hpow i, h1q]
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hsum
  exact Nat.dvd_of_mod_eq_zero (hsum.trans (Nat.mod_eq_zero_of_dvd hk))

private lemma sigma_ub_strict (p k : ℕ) (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ k) < p * p ^ k := by
  rw [sigma_geom p k hp, pow_succ']
  have : 0 < p * p ^ k := Nat.mul_pos hp.pos (pow_pos hp.pos k)
  omega

private lemma sigma_ub_le (p k : ℕ) (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ k) ≤ p * p ^ k :=
  (sigma_ub_strict p k hp).le

private lemma sigma_ub_at {p e M : ℕ} (hp : p.Prime) (hM1 : 1 < M) (hMp : M ≤ p) :
    (M - 1) * sigma 1 (p ^ (2 * e)) ≤ M * p ^ (2 * e) := by
  have hsub : (M - 1) * p ≤ M * (p - 1) := by
    zify [hM1.le, (lt_of_lt_of_le hM1 hMp).le]; linarith
  have hsig := sigma_ub_le p (2 * e) hp
  have hpos : 0 < p - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le hM1 hMp)
  have hmul : (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1) ≤ M * p ^ (2 * e) * (p - 1) := by
    calc (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1)
        = (M - 1) * ((p - 1) * sigma 1 (p ^ (2 * e))) := by ring
      _ ≤ (M - 1) * (p * p ^ (2 * e)) := Nat.mul_le_mul_left _ hsig
      _ = ((M - 1) * p) * p ^ (2 * e) := by ring
      _ ≤ (M * (p - 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hsub
      _ = M * p ^ (2 * e) * (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hpos

private lemma sigma_ratio_mono (p a b : ℕ) (hp : p.Prime) (hab : a ≤ b) :
    sigma 1 (p ^ a) * p ^ b ≤ sigma 1 (p ^ b) * p ^ a := by
  have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  apply Nat.le_of_mul_le_mul_left _ hpos
  rw [← mul_assoc, sigma_geom p a hp, ← mul_assoc, sigma_geom p b hp]
  have hpa : 1 ≤ p ^ (a + 1) := Nat.one_le_pow _ _ hp.pos
  have hpb : 1 ≤ p ^ (b + 1) := Nat.one_le_pow _ _ hp.pos
  have hle : (p : ℤ) ^ a ≤ (p : ℤ) ^ b := by exact_mod_cast Nat.pow_le_pow_right hp.pos hab
  zify [hpa, hpb]
  have hr : (p : ℤ) ^ (a + 1) * (p : ℤ) ^ b = (p : ℤ) ^ (b + 1) * (p : ℤ) ^ a := by ring
  nlinarith

private lemma sigma_lb_val {p e a v : ℕ} (hp : p.Prime) (hae : a ≤ e)
    (hv : (p - 1) * v = p ^ (2 * a + 1) - 1) :
    v * p ^ (2 * e) ≤ p ^ (2 * a) * sigma 1 (p ^ (2 * e)) := by
  have hm := sigma_ratio_mono p (2 * a) (2 * e) hp (by omega)
  rw [sigma_eval p (2 * a) v hp hv] at hm
  linarith only [hm]

private lemma sigma_lb_ge1 {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 2 * sigma 1 (p ^ (2 * e)) := by
  refine sigma_lb_val hp he ?_
  have h1 : 1 ≤ p := hp.one_le
  have h3 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
  zify [h1, h3]; ring

private lemma sigma_lb_ge2 {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 4 * sigma 1 (p ^ (2 * e)) := by
  refine sigma_lb_val hp he ?_
  have h1 : 1 ≤ p := hp.one_le
  have h5 : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p hp.pos
  zify [h1, h5]; ring

private lemma sigma_lb_ge3 {p e : ℕ} (hp : p.Prime) (he : 3 ≤ e) :
    (p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤
      p ^ 6 * sigma 1 (p ^ (2 * e)) := by
  refine sigma_lb_val hp he ?_
  have h1 : 1 ≤ p := hp.one_le
  have h7 : 1 ≤ p ^ 7 := Nat.one_le_pow 7 p hp.pos
  zify [h1, h7]; ring

private lemma sigma_lb_ge4 {p e : ℕ} (hp : p.Prime) (he : 4 ≤ e) :
    (p ^ 8 + p ^ 7 + p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤
      p ^ 8 * sigma 1 (p ^ (2 * e)) := by
  refine sigma_lb_val hp he ?_
  have h1 : 1 ≤ p := hp.one_le
  have h9 : 1 ≤ p ^ 9 := Nat.one_le_pow 9 p hp.pos
  zify [h1, h9]; ring

private lemma sigma_ub_eq1 {p e : ℕ} (hp : p.Prime) (he : e = 1) :
    p ^ 2 * sigma 1 (p ^ (2 * e)) ≤ (p ^ 2 + p + 1) * p ^ (2 * e) := by
  subst he
  have hv : sigma 1 (p ^ (2 * 1)) = p ^ 2 + p + 1 := by
    refine sigma_eval p 2 _ hp ?_
    have h1 : 1 ≤ p := hp.one_le
    have h3 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
    zify [h1, h3]; ring
  rw [hv, mul_comm]

private lemma sigma_ub_eq2 {p e : ℕ} (hp : p.Prime) (he : e = 2) :
    p ^ 4 * sigma 1 (p ^ (2 * e)) ≤ (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) := by
  subst he
  have hv : sigma 1 (p ^ (2 * 2)) = p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
    refine sigma_eval p 4 _ hp ?_
    have h1 : 1 ≤ p := hp.one_le
    have h5 : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p hp.pos
    zify [h1, h5]; ring
  rw [hv, mul_comm]

private lemma quad_mono {p u : ℕ} (hpu : p ≤ u) :
    (u ^ 2 + u + 1) * p ^ 2 ≤ u ^ 2 * (p ^ 2 + p + 1) := by
  have h1 : u * p ^ 2 ≤ u ^ 2 * p := by
    calc u * p ^ 2 = (u * p) * p := by ring
      _ ≤ (u * p) * u := Nat.mul_le_mul_left _ hpu
      _ = u ^ 2 * p := by ring
  have h2 : p ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hpu 2
  linarith only [h1, h2]

/-! ### Fixed-point arithmetic steps -/

private def mulLo (L num den : ℕ) : ℕ := (L * num) / den
private def mulHi (U num den : ℕ) : ℕ := (U * num + den - 1) / den

private lemma mulLo_sound {L A SA num den X SX : ℕ}
    (hL : L * A ≤ Scale * SA) (hX : num * X ≤ den * SX) (hd : 0 < den) :
    mulLo L num den * (A * X) ≤ Scale * (SA * SX) := by
  have hdiv : mulLo L num den * den ≤ L * num := Nat.div_mul_le_self (L * num) den
  have hmul : mulLo L num den * (A * X) * den ≤ Scale * (SA * SX) * den := by
    calc mulLo L num den * (A * X) * den
        = (mulLo L num den * den) * (A * X) := by ring
      _ ≤ (L * num) * (A * X) := Nat.mul_le_mul_right _ hdiv
      _ = (L * A) * (num * X) := by ring
      _ ≤ (Scale * SA) * (den * SX) := Nat.mul_le_mul hL hX
      _ = Scale * (SA * SX) * den := by ring
  exact Nat.le_of_mul_le_mul_right hmul hd

private lemma mulHi_sound {U A SA num den X SX : ℕ}
    (hU : Scale * SA ≤ U * A) (hX : den * SX ≤ num * X) (hd : 0 < den) :
    Scale * (SA * SX) ≤ mulHi U num den * (A * X) := by
  have hdiv : U * num ≤ mulHi U num den * den := by
    unfold mulHi
    have hdm := Nat.div_add_mod (U * num + den - 1) den
    have hlt := Nat.mod_lt (U * num + den - 1) hd
    have hcm : den * ((U * num + den - 1) / den) = ((U * num + den - 1) / den) * den := mul_comm _ _
    omega
  have hmul : Scale * (SA * SX) * den ≤ mulHi U num den * (A * X) * den := by
    calc Scale * (SA * SX) * den
        = (Scale * SA) * (den * SX) := by ring
      _ ≤ (U * A) * (num * X) := Nat.mul_le_mul hU hX
      _ = (U * num) * (A * X) := by ring
      _ ≤ (mulHi U num den * den) * (A * X) := Nat.mul_le_mul_right _ hdiv
      _ = mulHi U num den * (A * X) * den := by ring
  exact Nat.le_of_mul_le_mul_right hmul hd

/-! ### Target contradiction lemmas -/

private lemma elim_lb_target {m N D : ℕ} (hm0 : m ≠ 0) (hD : 0 < D)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hL : N * m ^ 2 ≤ D * sigma 1 (m ^ 2)) (hND : 27 * D ≤ 26 * N) : False := by
  have hm2 : 1 ≤ 27 * m ^ 2 := by
    have := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0); omega
  have hlt : 26 * sigma 1 (m ^ 2) < 27 * m ^ 2 := by omega
  have h1 : 26 * N * m ^ 2 ≤ D * (26 * sigma 1 (m ^ 2)) := by linarith only [hL]
  have h2 : D * (26 * sigma 1 (m ^ 2)) < D * (27 * m ^ 2) := Nat.mul_lt_mul_of_pos_left hlt hD
  have h3 : 27 * D * m ^ 2 ≤ 26 * N * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hND
  linarith only [h1, h2, h3]

private lemma elim_ub_target {m N D : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hDm : D < m ^ 2)
    (hU : D * sigma 1 (m ^ 2) ≤ N * m ^ 2) (hND : 26 * N < 27 * D) : False := by
  have hm2 : 1 ≤ 27 * m ^ 2 := by
    have := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0); omega
  have h1 : D * (26 * sigma 1 (m ^ 2)) ≤ 26 * N * m ^ 2 := by linarith only [hU]
  have h2 : 26 * N * m ^ 2 + m ^ 2 ≤ 27 * D * m ^ 2 := by
    calc 26 * N * m ^ 2 + m ^ 2 = (26 * N + 1) * m ^ 2 := by ring
      _ ≤ 27 * D * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hND
  have h3 : D * (26 * sigma 1 (m ^ 2)) + D = 27 * D * m ^ 2 := by
    rw [heq]; zify [hm2]; ring
  linarith only [h1, h2, h3, hDm]

private lemma ub_ratio_strict {m M N : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hM_lt : M < m ^ 2) (hbound : M * sigma 1 (m ^ 2) < N * m ^ 2) :
    27 * M ≤ 26 * N := by
  have hm2 : 1 ≤ 27 * m ^ 2 := by
    have := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0); omega
  have h1 : M * (27 * m ^ 2 - 1) < 26 * N * m ^ 2 := by
    calc M * (27 * m ^ 2 - 1) = M * (26 * sigma 1 (m ^ 2)) := by rw [heq]
      _ = 26 * (M * sigma 1 (m ^ 2)) := by ring
      _ < 26 * (N * m ^ 2) := Nat.mul_lt_mul_of_pos_left hbound (by decide)
      _ = 26 * N * m ^ 2 := by ring
  by_contra hbad
  have hge : 26 * N + 1 ≤ 27 * M := by omega
  have hgem : 26 * N * m ^ 2 + m ^ 2 ≤ 27 * M * m ^ 2 := by
    have := Nat.mul_le_mul_right (m ^ 2) hge; linarith only [this]
  have hdiff : M * (27 * m ^ 2 - 1) + M = 27 * M * m ^ 2 := by zify [hm2]; ring
  linarith only [h1, hgem, hdiff, hM_lt]

/-! ### Verified composite & congruence filters -/

private def hasDiv (n : ℕ) : List ℕ → Bool
  | [] => false
  | d :: ds => (d < n && n % d == 0) || hasDiv n ds

private lemma not_prime_of_hasDiv {n : ℕ} {ds : List ℕ}
    (h : hasDiv n ds = true) (hds : ∀ d ∈ ds, 2 ≤ d) : ¬ n.Prime := by
  induction ds with
  | nil => simp [hasDiv] at h
  | cons d ds ih =>
    simp only [hasDiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨hlt, hmod⟩ | hrest
    · intro hp
      have hd2 : 2 ≤ d := hds d (by simp)
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | hs <;> omega
    · exact ih hrest (fun x hx => hds x (by simp [hx]))

private def checkDivs : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23]

private lemma checkDivs_ge2 : ∀ d ∈ checkDivs, 2 ≤ d := by decide

private def forcedSq (p : ℕ) : Bool :=
  (p % 3 == 1) || (p % 7 == 2) || (p % 7 == 4)

private def oddTree (f : ℕ → Bool) (hi : ℕ) : ℕ → ℕ → Bool
  | 0, lo => if lo < hi then f lo else true
  | d + 1, lo =>
    if hi ≤ lo then true
    else oddTree f hi d lo && oddTree f hi d (lo + 2 ^ (d + 1))

private lemma oddTree_sound {f : ℕ → Bool} {hi : ℕ} :
    ∀ (d lo p : ℕ), oddTree f hi d lo = true →
      lo ≤ p → p < lo + 2 ^ (d + 1) → lo % 2 = p % 2 → p < hi →
      f p = true := by
  intro d
  induction d with
  | zero =>
    intro lo p h hlo hpow hpar hhi
    have heq : p = lo := by omega
    subst heq
    simp only [oddTree, hhi, ↓reduceIte] at h
    exact h
  | succ d ih =>
    intro lo p h hlo hpow hpar hhi
    have hnot : ¬ hi ≤ lo := by omega
    simp only [oddTree, hnot, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hlt : p < lo + 2 ^ (d + 1)
    · exact ih lo p h.1 hlo hlt hpar hhi
    · have hpow' : p < (lo + 2 ^ (d + 1)) + 2 ^ (d + 1) := by
        have : 2 ^ (d + 1 + 1) = 2 ^ (d + 1) + 2 ^ (d + 1) := by ring
        omega
      have hpar' : (lo + 2 ^ (d + 1)) % 2 = p % 2 := by
        have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        omega
      exact ih (lo + 2 ^ (d + 1)) p h.2 (by omega) hpow' hpar' hhi

/-! ### Branch-and-bound checker over `(p₄, p₅, p₆)` -/

private def p6Walk (L p5 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, u =>
    if u ≤ p5 then true
    else if decide (27 * Scale * u ^ 2 ≤ 26 * L * (u ^ 2 + u + 1)) then true
    else hasDiv u checkDivs && p6Walk L p5 fuel (u - 2)

private lemma false_of_p6Walk {L p5 p6 : ℕ}
    (hp6 : p6.Prime) (hp6o : p6 % 2 = 1) (h56 : p5 < p6)
    (hlo : 26 * L * (p6 ^ 2 + p6 + 1) < 27 * Scale * p6 ^ 2) :
    ∀ (fuel u : ℕ), p6 ≤ u → u % 2 = 1 → p6Walk L p5 fuel u = true → False := by
  intro fuel
  induction fuel with
  | zero => intro u _ _ h; simp [p6Walk] at h
  | succ fuel ih =>
    intro u hpu huo hchk
    unfold p6Walk at hchk
    have hnotle : ¬ u ≤ p5 := by omega
    simp only [hnotle, ↓reduceIte] at hchk
    have hfail : ¬ (27 * Scale * u ^ 2 ≤ 26 * L * (u ^ 2 + u + 1)) := by
      apply not_le_of_gt
      have hq := quad_mono hpu
      have h1 : 26 * L * (u ^ 2 + u + 1) * p6 ^ 2 ≤ 26 * L * (p6 ^ 2 + p6 + 1) * u ^ 2 := by
        calc 26 * L * (u ^ 2 + u + 1) * p6 ^ 2
            = (26 * L) * ((u ^ 2 + u + 1) * p6 ^ 2) := by ring
          _ ≤ (26 * L) * (u ^ 2 * (p6 ^ 2 + p6 + 1)) := Nat.mul_le_mul_left _ hq
          _ = 26 * L * (p6 ^ 2 + p6 + 1) * u ^ 2 := by ring
      have h2 : 26 * L * (p6 ^ 2 + p6 + 1) * u ^ 2 < 27 * Scale * p6 ^ 2 * u ^ 2 :=
        Nat.mul_lt_mul_of_pos_right hlo (pow_pos (lt_of_lt_of_le hp6.pos hpu) 2)
      have h3 : 26 * L * (u ^ 2 + u + 1) * p6 ^ 2 < 27 * Scale * u ^ 2 * p6 ^ 2 := by
        have : 27 * Scale * p6 ^ 2 * u ^ 2 = 27 * Scale * u ^ 2 * p6 ^ 2 := by ring
        exact lt_of_le_of_lt h1 (this ▸ h2)
      exact Nat.lt_of_mul_lt_mul_right h3
    rw [decide_eq_false hfail] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
    have hne : p6 ≠ u := fun h => not_prime_of_hasDiv hchk.1 checkDivs_ge2 (h ▸ hp6)
    have h2u : 2 < u := by have := hp6.two_le; omega
    exact ih (u - 2) (by omega) (by omega) hchk.2

private def checkP6 (U L p5 : ℕ) : Bool :=
  if decide (27 * Scale ≤ 26 * L) then true
  else if decide (27 * Scale ≤ 26 * U) then false
  else
    let hi := (27 * Scale) / (27 * Scale - 26 * U)
    let u := if hi % 2 == 0 then hi - 1 else hi
    p6Walk L p5 6 u

private lemma false_of_checkP6 {m A SA p5 p6 e6 U L : ℕ}
    (hm0 : m ≠ 0) (hp6 : p6.Prime) (hp6o : p6 % 2 = 1) (h56 : p5 < p6) (he6 : 1 ≤ e6)
    (hSA_lt : Scale < A)
    (hU : Scale * SA ≤ U * A) (hL : L * A ≤ Scale * SA)
    (hm2 : m ^ 2 = A * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) = SA * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hchk : checkP6 U L p5 = true) : False := by
  unfold checkP6 at hchk
  by_cases hlb : 27 * Scale ≤ 26 * L
  · have hcomb : L * m ^ 2 ≤ Scale * sigma 1 (m ^ 2) := by
      calc L * m ^ 2 = (L * A) * p6 ^ (2 * e6) := by rw [hm2]; ring
        _ ≤ (Scale * SA) * sigma 1 (p6 ^ (2 * e6)) :=
            Nat.mul_le_mul hL (le_sigma_self (pow_ne_zero _ hp6.ne_zero))
        _ = Scale * sigma 1 (m ^ 2) := by rw [hsig]; ring
    exact elim_lb_target hm0 (by decide) heq hcomb hlb
  rw [decide_eq_false hlb] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases hub : 27 * Scale ≤ 26 * U
  · simp [hub] at hchk
  rw [decide_eq_false hub] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hApos : 0 < A := by omega
  have hUpos : 0 < U := by
    by_contra h0
    have hU0 : U = 0 := by omega
    rw [hU0, zero_mul] at hU
    have hsigpos : 0 < sigma 1 (m ^ 2) :=
      lt_of_lt_of_le (pow_pos (Nat.pos_of_ne_zero hm0) 2) (le_sigma_self (pow_ne_zero 2 hm0))
    rw [hsig] at hsigpos
    have : 0 < Scale * SA := Nat.mul_pos (by decide) (Nat.pos_of_mul_pos_right hsigpos)
    omega
  have hstrict : (Scale * (p6 - 1)) * sigma 1 (m ^ 2) < (U * p6) * m ^ 2 := by
    calc (Scale * (p6 - 1)) * sigma 1 (m ^ 2)
        = (Scale * SA) * ((p6 - 1) * sigma 1 (p6 ^ (2 * e6))) := by rw [hsig]; ring
      _ ≤ (U * A) * ((p6 - 1) * sigma 1 (p6 ^ (2 * e6))) := Nat.mul_le_mul_right _ hU
      _ < (U * A) * (p6 * p6 ^ (2 * e6)) :=
          Nat.mul_lt_mul_of_pos_left (sigma_ub_strict p6 (2 * e6) hp6) (Nat.mul_pos hUpos hApos)
      _ = (U * p6) * m ^ 2 := by rw [hm2]; ring
  have hMlt : Scale * (p6 - 1) < m ^ 2 := by
    have hle : p6 - 1 ≤ p6 ^ (2 * e6) :=
      le_trans (Nat.sub_le p6 1) (Nat.le_self_pow (by omega) p6)
    rw [hm2]
    exact Nat.mul_lt_mul_of_lt_of_le hSA_lt hle (pow_pos hp6.pos _)
  have hup : 27 * Scale * (p6 - 1) ≤ 26 * U * p6 := by
    have := ub_ratio_strict hm0 heq hMlt hstrict; linarith only [this]
  have hden : 0 < 27 * Scale - 26 * U := by omega
  have hmul : (27 * Scale - 26 * U) * p6 ≤ 27 * Scale := by
    zify [hp6.one_le, (show 26 * U ≤ 27 * Scale by omega)] at hup ⊢
    nlinarith only [hup]
  set hi := (27 * Scale) / (27 * Scale - 26 * U)
  have hp6_hi : p6 ≤ hi := (Nat.le_div_iff_mul_le hden).mpr (by rw [mul_comm]; exact hmul)
  set u := if hi % 2 == 0 then hi - 1 else hi
  have hp6_u : p6 ≤ u := by
    dsimp only [u]; split_ifs with h
    · simp only [beq_iff_eq] at h; omega
    · exact hp6_hi
  have hu_odd : u % 2 = 1 := by
    have : 2 ≤ hi := le_trans hp6.two_le hp6_hi
    dsimp only [u]; split_ifs with h <;> (simp only [beq_iff_eq] at h; omega)
  have hlo : 26 * L * (p6 ^ 2 + p6 + 1) < 27 * Scale * p6 ^ 2 := by
    by_contra hge
    have hcomb : (L * (p6 ^ 2 + p6 + 1)) * m ^ 2 ≤ (Scale * p6 ^ 2) * sigma 1 (m ^ 2) := by
      calc (L * (p6 ^ 2 + p6 + 1)) * m ^ 2
          = (L * A) * ((p6 ^ 2 + p6 + 1) * p6 ^ (2 * e6)) := by rw [hm2]; ring
        _ ≤ (Scale * SA) * (p6 ^ 2 * sigma 1 (p6 ^ (2 * e6))) :=
            Nat.mul_le_mul hL (sigma_lb_ge1 hp6 he6)
        _ = (Scale * p6 ^ 2) * sigma 1 (m ^ 2) := by rw [hsig]; ring
    exact elim_lb_target hm0 (Nat.mul_pos (by decide) (pow_pos hp6.pos 2)) heq hcomb
      (by linarith only [Nat.le_of_not_lt hge])
  exact false_of_p6Walk hp6 hp6o h56 hlo 6 u hp6_u hu_odd hchk

private def checkP5 (U4 L4 p5 : ℕ) : Bool :=
  if hasDiv p5 checkDivs then true
  else
    let s1 := p5 ^ 2 + p5 + 1
    let k1 := p5 ^ 2
    let s2 := p5 ^ 4 + p5 ^ 3 + p5 ^ 2 + p5 + 1
    let k2 := p5 ^ 4
    let s3 := p5 ^ 6 + p5 ^ 5 + p5 ^ 4 + p5 ^ 3 + p5 ^ 2 + p5 + 1
    let k3 := p5 ^ 6
    let U5 := mulHi U4 p5 (p5 - 1)
    if forcedSq p5 then
      if p5 % 5 == 1 then checkP6 U5 (mulLo L4 s3 k3) p5
      else checkP6 U5 (mulLo L4 s2 k2) p5
    else
      let L5_1 := mulLo L4 s1 k1
      if checkP6 U5 L5_1 p5 then true
      else
        checkP6 (mulHi U4 s1 k1) L5_1 p5 &&
        (if p5 % 5 == 1 then checkP6 U5 (mulLo L4 s3 k3) p5
         else checkP6 U5 (mulLo L4 s2 k2) p5)

private lemma false_of_checkP5 {m A SA p5 p6 e5 e6 U4 L4 : ℕ}
    (hm0 : m ≠ 0) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp6o : p6 % 2 = 1)
    (h56 : p5 < p6) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hsq5 : forcedSq p5 = true → 2 ≤ e5)
    (hne2_5 : p5 % 5 = 1 → e5 ≠ 2)
    (hSA_lt : Scale < A)
    (hU4 : Scale * SA ≤ U4 * A) (hL4 : L4 * A ≤ Scale * SA)
    (hm2 : m ^ 2 = (A * p5 ^ (2 * e5)) * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) = (SA * sigma 1 (p5 ^ (2 * e5))) * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hchk : checkP5 U4 L4 p5 = true) : False := by
  unfold checkP5 at hchk
  by_cases hdiv : hasDiv p5 checkDivs = true
  · exact absurd hp5 (not_prime_of_hasDiv hdiv checkDivs_ge2)
  rw [Bool.eq_false_iff.mpr hdiv] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hSA5 : Scale < A * p5 ^ (2 * e5) :=
    lt_of_lt_of_le hSA_lt (Nat.le_mul_of_pos_right A (pow_pos hp5.pos _))
  have hU5 := mulHi_sound hU4 (sigma_ub_le p5 (2 * e5) hp5) (Nat.sub_pos_of_lt hp5.one_lt)
  by_cases hmod : forcedSq p5 = true
  · rw [hmod] at hchk; simp only [↓reduceIte] at hchk
    have he5_2 : 2 ≤ e5 := hsq5 hmod
    by_cases h5 : p5 % 5 = 1
    · rw [beq_iff_eq.mpr h5] at hchk; simp only [↓reduceIte] at hchk
      have he5_3 : 3 ≤ e5 := by have := hne2_5 h5; omega
      have hL5 := mulLo_sound hL4 (sigma_lb_ge3 hp5 he5_3) (pow_pos hp5.pos 6)
      exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hSA5 hU5 hL5 hm2 hsig heq hchk
    · rw [beq_eq_false_iff_ne.mpr h5] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      have hL5 := mulLo_sound hL4 (sigma_lb_ge2 hp5 he5_2) (pow_pos hp5.pos 4)
      exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hSA5 hU5 hL5 hm2 hsig heq hchk
  · rw [Bool.eq_false_iff.mpr hmod] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hL5_1 := mulLo_sound hL4 (sigma_lb_ge1 hp5 he5) (pow_pos hp5.pos 2)
    by_cases hfast : checkP6 (mulHi U4 p5 (p5 - 1))
        (mulLo L4 (p5 ^ 2 + p5 + 1) (p5 ^ 2)) p5 = true
    · exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hSA5 hU5 hL5_1 hm2 hsig heq hfast
    rw [Bool.eq_false_iff.mpr hfast] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
    by_cases he1 : e5 = 1
    · have hU5_1 := mulHi_sound hU4 (sigma_ub_eq1 hp5 he1) (pow_pos hp5.pos 2)
      exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hSA5 hU5_1 hL5_1 hm2 hsig heq hchk.1
    · have he5_2 : 2 ≤ e5 := by omega
      have hchk2 := hchk.2
      by_cases h5 : p5 % 5 = 1
      · rw [beq_iff_eq.mpr h5] at hchk2; simp only [↓reduceIte] at hchk2
        have he5_3 : 3 ≤ e5 := by have := hne2_5 h5; omega
        have hL5_3 := mulLo_sound hL4 (sigma_lb_ge3 hp5 he5_3) (pow_pos hp5.pos 6)
        exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hSA5 hU5 hL5_3 hm2 hsig heq hchk2
      · rw [beq_eq_false_iff_ne.mpr h5] at hchk2
        simp only [Bool.false_eq_true, ↓reduceIte] at hchk2
        have hL5_2 := mulLo_sound hL4 (sigma_lb_ge2 hp5 he5_2) (pow_pos hp5.pos 4)
        exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hSA5 hU5 hL5_2 hm2 hsig heq hchk2

private def checkP5Range (U4 L4 p4 : ℕ) : Bool :=
  if decide (27 * Scale ≤ 26 * L4) then true
  else if decide (27 * Scale ≤ 26 * U4) then false
  else
    let h := 27 * Scale - 26 * U4
    let M0 := max (p4 + 2) ((52 * U4) / h + 2)
    let M1 := if M0 % 2 == 0 then M0 + 1 else M0
    let M := if decide (26 * U4 * M1 * (M1 + 2) < 27 * Scale * (M1 - 1) * (M1 + 1)) then M1 else M1 + 2
    decide (2 ≤ M) &&
    decide (26 * U4 * M * (M + 2) < 27 * Scale * (M - 1) * (M + 1)) &&
    decide (M ≤ p4 + 2 + 2 ^ 12) &&
    oddTree (checkP5 U4 L4) M 11 (p4 + 2)

private lemma false_of_checkP5Range {m A SA p4 p5 p6 e5 e6 U4 L4 : ℕ}
    (hm0 : m ≠ 0) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4o : p4 % 2 = 1) (hp5o : p5 % 2 = 1) (hp6o : p6 % 2 = 1)
    (h45 : p4 < p5) (h56 : p5 < p6) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hsq5 : forcedSq p5 = true → 2 ≤ e5)
    (hne2_5 : p5 % 5 = 1 → e5 ≠ 2)
    (hSA_lt : Scale < A)
    (hU4 : Scale * SA ≤ U4 * A) (hL4 : L4 * A ≤ Scale * SA)
    (hm2 : m ^ 2 = (A * p5 ^ (2 * e5)) * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) = (SA * sigma 1 (p5 ^ (2 * e5))) * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hchk : checkP5Range U4 L4 p4 = true) : False := by
  unfold checkP5Range at hchk
  by_cases hlb : 27 * Scale ≤ 26 * L4
  · have h5 := le_sigma_self (pow_ne_zero (2 * e5) hp5.ne_zero)
    have h6 := le_sigma_self (pow_ne_zero (2 * e6) hp6.ne_zero)
    have hcomb : L4 * m ^ 2 ≤ Scale * sigma 1 (m ^ 2) := by
      calc L4 * m ^ 2 = ((L4 * A) * p5 ^ (2 * e5)) * p6 ^ (2 * e6) := by rw [hm2]; ring
        _ ≤ ((Scale * SA) * sigma 1 (p5 ^ (2 * e5))) * sigma 1 (p6 ^ (2 * e6)) :=
            Nat.mul_le_mul (Nat.mul_le_mul hL4 h5) h6
        _ = Scale * sigma 1 (m ^ 2) := by rw [hsig]; ring
    exact elim_lb_target hm0 (by decide) heq hcomb hlb
  rw [decide_eq_false hlb] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases hub : 27 * Scale ≤ 26 * U4
  · simp [hub] at hchk
  rw [decide_eq_false hub] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  set h := 27 * Scale - 26 * U4
  set M0 := max (p4 + 2) ((52 * U4) / h + 2)
  set M1 := if M0 % 2 == 0 then M0 + 1 else M0
  set M := if decide (26 * U4 * M1 * (M1 + 2) < 27 * Scale * (M1 - 1) * (M1 + 1)) then M1 else M1 + 2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hM2, hMub⟩, hMcov⟩, hall⟩
  have hp5_lt : p5 < M := by
    by_contra hge
    have hp5M : M ≤ p5 := by omega
    have hp6M : M + 2 ≤ p6 := by omega
    have hu5 := sigma_ub_at (e := e5) hp5 (by omega) hp5M
    have hu6 := sigma_ub_at (e := e6) hp6 (by omega) hp6M
    have hU : (Scale * (M - 1) * (M + 1)) * sigma 1 (m ^ 2) ≤ (U4 * M * (M + 2)) * m ^ 2 := by
      calc (Scale * (M - 1) * (M + 1)) * sigma 1 (m ^ 2)
          = ((Scale * SA) * ((M - 1) * sigma 1 (p5 ^ (2 * e5)))) *
              ((M + 1) * sigma 1 (p6 ^ (2 * e6))) := by rw [hsig]; ring
        _ ≤ ((U4 * A) * (M * p5 ^ (2 * e5))) * ((M + 2) * p6 ^ (2 * e6)) :=
            Nat.mul_le_mul (Nat.mul_le_mul hU4 hu5) hu6
        _ = (U4 * M * (M + 2)) * m ^ 2 := by rw [hm2]; ring
    have hDm : Scale * (M - 1) * (M + 1) < m ^ 2 := by
      have h5le : M - 1 ≤ p5 ^ (2 * e5) :=
        le_trans (le_trans (Nat.sub_le M 1) hp5M) (Nat.le_self_pow (by omega) p5)
      have h6le : M + 1 ≤ p6 ^ (2 * e6) :=
        le_trans (by omega) (Nat.le_self_pow (by omega) p6)
      rw [hm2]
      exact Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le hSA_lt h5le (pow_pos hp5.pos _))
        h6le (pow_pos hp6.pos _)
    exact elim_ub_target hm0 heq hDm hU (by linarith only [hMub])
  have helim := oddTree_sound 11 (p4 + 2) p5 hall (by omega)
    (lt_of_lt_of_le hp5_lt hMcov) (by omega) hp5_lt
  exact false_of_checkP5 hm0 hp5 hp6 hp6o h56 he5 he6 hsq5 hne2_5 hSA_lt hU4 hL4 hm2 hsig heq helim

private def checkP4 (U0 L0 p4 : ℕ) : Bool :=
  let s1 := p4 ^ 2 + p4 + 1
  let k1 := p4 ^ 2
  let s2 := p4 ^ 4 + p4 ^ 3 + p4 ^ 2 + p4 + 1
  let k2 := p4 ^ 4
  let s3 := p4 ^ 6 + p4 ^ 5 + p4 ^ 4 + p4 ^ 3 + p4 ^ 2 + p4 + 1
  let k3 := p4 ^ 6
  let s4 := p4 ^ 8 + p4 ^ 7 + p4 ^ 6 + p4 ^ 5 + p4 ^ 4 + p4 ^ 3 + p4 ^ 2 + p4 + 1
  let k4 := p4 ^ 8
  let U4 := mulHi U0 p4 (p4 - 1)
  if p4 == 127 then
    checkP5Range (mulHi U0 s2 k2) (mulLo L0 s2 k2) p4 &&
    checkP5Range U4 (mulLo L0 s4 k4) p4
  else if p4 == 197 then
    checkP5Range U4 (mulLo L0 s2 k2) p4
  else if forcedSq p4 then
    if p4 % 5 == 1 then checkP5Range U4 (mulLo L0 s3 k3) p4
    else checkP5Range U4 (mulLo L0 s2 k2) p4
  else
    let L4_1 := mulLo L0 s1 k1
    if checkP5Range U4 L4_1 p4 then true
    else
      checkP5Range (mulHi U0 s1 k1) L4_1 p4 &&
      (if p4 % 5 == 1 then checkP5Range U4 (mulLo L0 s3 k3) p4
       else checkP5Range U4 (mulLo L0 s2 k2) p4)

private lemma false_of_checkP4 {m A SA p4 p5 p6 e4 e5 e6 U0 L0 : ℕ}
    (hm0 : m ≠ 0) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4o : p4 % 2 = 1) (hp5o : p5 % 2 = 1) (hp6o : p6 % 2 = 1)
    (h45 : p4 < p5) (h56 : p5 < p6) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hsq4 : forcedSq p4 = true → 2 ≤ e4)
    (hne2_4 : p4 % 5 = 1 → e4 ≠ 2)
    (h127 : p4 = 127 → e4 = 2 ∨ 4 ≤ e4)
    (h197 : p4 = 197 → 2 ≤ e4)
    (hsq5 : forcedSq p5 = true → 2 ≤ e5)
    (hne2_5 : p5 % 5 = 1 → e5 ≠ 2)
    (hSA_lt : Scale < A)
    (hU0 : Scale * SA ≤ U0 * A) (hL0 : L0 * A ≤ Scale * SA)
    (hm2 : m ^ 2 = ((A * p4 ^ (2 * e4)) * p5 ^ (2 * e5)) * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) =
      ((SA * sigma 1 (p4 ^ (2 * e4))) * sigma 1 (p5 ^ (2 * e5))) * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hchk : checkP4 U0 L0 p4 = true) : False := by
  unfold checkP4 at hchk
  have hSA4 : Scale < A * p4 ^ (2 * e4) :=
    lt_of_lt_of_le hSA_lt (Nat.le_mul_of_pos_right A (pow_pos hp4.pos _))
  have hU4 := mulHi_sound hU0 (sigma_ub_le p4 (2 * e4) hp4) (Nat.sub_pos_of_lt hp4.one_lt)
  by_cases h127_eq : p4 = 127
  · rw [beq_iff_eq.mpr h127_eq] at hchk
    simp only [↓reduceIte, Bool.and_eq_true] at hchk
    rcases h127 h127_eq with he2 | he4_4
    · have hU4_2 := mulHi_sound hU0 (sigma_ub_eq2 hp4 he2) (pow_pos hp4.pos 4)
      have hL4_2 := mulLo_sound hL0 (sigma_lb_ge2 (e := e4) hp4 (by omega)) (pow_pos hp4.pos 4)
      exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hsq5 hne2_5
        hSA4 hU4_2 hL4_2 hm2 hsig heq hchk.1
    · have hL4_4 := mulLo_sound hL0 (sigma_lb_ge4 hp4 he4_4) (pow_pos hp4.pos 8)
      exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hsq5 hne2_5
        hSA4 hU4 hL4_4 hm2 hsig heq hchk.2
  rw [beq_eq_false_iff_ne.mpr h127_eq] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases h197_eq : p4 = 197
  · rw [beq_iff_eq.mpr h197_eq] at hchk; simp only [↓reduceIte] at hchk
    have hL4_2 := mulLo_sound hL0 (sigma_lb_ge2 hp4 (h197 h197_eq)) (pow_pos hp4.pos 4)
    exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hsq5 hne2_5
      hSA4 hU4 hL4_2 hm2 hsig heq hchk
  rw [beq_eq_false_iff_ne.mpr h197_eq] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases hmod : forcedSq p4 = true
  · rw [hmod] at hchk; simp only [↓reduceIte] at hchk
    have he4_2 : 2 ≤ e4 := hsq4 hmod
    by_cases h5 : p4 % 5 = 1
    · rw [beq_iff_eq.mpr h5] at hchk; simp only [↓reduceIte] at hchk
      have he4_3 : 3 ≤ e4 := by have := hne2_4 h5; omega
      have hL4_3 := mulLo_sound hL0 (sigma_lb_ge3 hp4 he4_3) (pow_pos hp4.pos 6)
      exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hsq5 hne2_5
        hSA4 hU4 hL4_3 hm2 hsig heq hchk
    · rw [beq_eq_false_iff_ne.mpr h5] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      have hL4_2 := mulLo_sound hL0 (sigma_lb_ge2 hp4 he4_2) (pow_pos hp4.pos 4)
      exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hsq5 hne2_5
        hSA4 hU4 hL4_2 hm2 hsig heq hchk
  · rw [Bool.eq_false_iff.mpr hmod] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hL4_1 := mulLo_sound hL0 (sigma_lb_ge1 hp4 he4) (pow_pos hp4.pos 2)
    by_cases hfast : checkP5Range (mulHi U0 p4 (p4 - 1))
        (mulLo L0 (p4 ^ 2 + p4 + 1) (p4 ^ 2)) p4 = true
    · exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hsq5 hne2_5
        hSA4 hU4 hL4_1 hm2 hsig heq hfast
    rw [Bool.eq_false_iff.mpr hfast] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
    by_cases he1 : e4 = 1
    · have hU4_1 := mulHi_sound hU0 (sigma_ub_eq1 hp4 he1) (pow_pos hp4.pos 2)
      exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hsq5 hne2_5
        hSA4 hU4_1 hL4_1 hm2 hsig heq hchk.1
    · have he4_2 : 2 ≤ e4 := by omega
      have hchk2 := hchk.2
      by_cases h5 : p4 % 5 = 1
      · rw [beq_iff_eq.mpr h5] at hchk2; simp only [↓reduceIte] at hchk2
        have he4_3 : 3 ≤ e4 := by have := hne2_4 h5; omega
        have hL4_3 := mulLo_sound hL0 (sigma_lb_ge3 hp4 he4_3) (pow_pos hp4.pos 6)
        exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hsq5 hne2_5
          hSA4 hU4 hL4_3 hm2 hsig heq hchk2
      · rw [beq_eq_false_iff_ne.mpr h5] at hchk2
        simp only [Bool.false_eq_true, ↓reduceIte] at hchk2
        have hL4_2 := mulLo_sound hL0 (sigma_lb_ge2 hp4 he4_2) (pow_pos hp4.pos 4)
        exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hsq5 hne2_5
          hSA4 hU4 hL4_2 hm2 hsig heq hchk2

/-! ### Six-prime factorization helpers -/

private lemma decompose6 {m : ℕ} (hcard : m.primeFactors.card = 6) :
    ∃ p1 p2 p3 p4 p5 p6 : ℕ,
      p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧ p5 < p6 ∧
      p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧ p5.Prime ∧ p6.Prime ∧
      p1 ∣ m ∧ p2 ∣ m ∧ p3 ∣ m ∧ p4 ∣ m ∧ p5 ∣ m ∧ p6 ∣ m ∧
      m.primeFactors = ({p1, p2, p3, p4, p5, p6} : Finset ℕ) := by
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 6 := by rw [Finset.length_sort, hcard]
  have hnd : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hst : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  rcases hL : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, t⟩⟩⟩⟩⟩⟩ <;>
    rw [hL] at hlen hnd hst <;> simp only [List.length_nil, List.length_cons] at hlen <;>
    try (exfalso; linarith only [hlen])
  have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
  subst ht
  have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp hst).1 p2 (by simp))
    (fun h => (List.nodup_cons.mp hnd).1 (by simp [h]))
  have h23 : p2 < p3 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp hst).2).1 p3 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h]))
  have h34 : p3 < p4 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hst).2).2).1 p4 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).1 (by simp [h]))
  have h45 : p4 < p5 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hst).2).2).2).1 p5 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).2).1 (by simp [h]))
  have h56 : p5 < p6 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hst).2).2).2).2).1 p6 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).2).2).1 (by simp [h]))
  have hmem : ∀ q, q ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ) ↔ q ∈ m.primeFactors := by
    intro q
    have hs : q ∈ m.primeFactors ↔ q ∈ [p1, p2, p3, p4, p5, p6] := by
      rw [← hL]; exact (Finset.mem_sort (r := (· ≤ ·))).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    exact hs.symm
  have hpf : m.primeFactors = ({p1, p2, p3, p4, p5, p6} : Finset ℕ) :=
    Finset.ext fun q => (hmem q).symm
  have hpr : ∀ q ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ), q.Prime ∧ q ∣ m := fun q hq =>
    ⟨Nat.prime_of_mem_primeFactors ((hmem q).mp hq), Nat.dvd_of_mem_primeFactors ((hmem q).mp hq)⟩
  have h1 := hpr p1 (by simp); have h2 := hpr p2 (by simp); have h3 := hpr p3 (by simp)
  have h4 := hpr p4 (by simp); have h5 := hpr p5 (by simp); have h6 := hpr p6 (by simp)
  exact ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, hpf⟩

private lemma split_sigma6 {m p1 p2 p3 p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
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
  have hcop : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b →
      Nat.Coprime (a ^ (2 * m.factorization a)) (b ^ (2 * m.factorization b)) :=
    fun ha hb hlt => (ha.coprime_iff_not_dvd.mpr
      (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)).pow _ _
  have h13 := h12.trans h23; have h14 := h13.trans h34; have h15 := h14.trans h45; have h16 := h15.trans h56
  have h24 := h23.trans h34; have h25 := h24.trans h45; have h26 := h25.trans h56
  have h35 := h34.trans h45; have h36 := h35.trans h56
  have h46 := h45.trans h56
  have c1 := Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp1 hp2 h12) (hcop hp1 hp3 h13)) (hcop hp1 hp4 h14)) (hcop hp1 hp5 h15)) (hcop hp1 hp6 h16)
  have c2 := Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp2 hp3 h23) (hcop hp2 hp4 h24)) (hcop hp2 hp5 h25)) (hcop hp2 hp6 h26)
  have c3 := Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp3 hp4 h34) (hcop hp3 hp5 h35)) (hcop hp3 hp6 h36)
  have c4 := Nat.Coprime.mul_right (hcop hp4 hp5 h45) (hcop hp4 hp6 h46)
  have c5 := hcop hp5 hp6 h56
  refine ⟨hmsq, ?_⟩
  rw [hmsq]
  simp only [mul_assoc]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c1),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c2),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c3),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c4),
    isMultiplicative_sigma.map_mul_of_coprime c5]

/-! ### Verified `p₄ ∈ [113, 331]` certificate -/

private lemma p4_cases {p : ℕ} (hp : p.Prime) (hlo : 109 < p) (hhi : p < 337) :
    p = 113 ∨ p = 127 ∨ p = 131 ∨ p = 137 ∨ p = 139 ∨ p = 149 ∨
    p = 151 ∨ p = 157 ∨ p = 163 ∨ p = 167 ∨ p = 173 ∨ p = 179 ∨
    p = 181 ∨ p = 191 ∨ p = 193 ∨ p = 197 ∨ p = 199 ∨ p = 211 ∨
    p = 223 ∨ p = 227 ∨ p = 229 ∨ p = 233 ∨ p = 239 ∨ p = 241 ∨
    p = 251 ∨ p = 257 ∨ p = 263 ∨ p = 269 ∨ p = 271 ∨ p = 277 ∨
    p = 281 ∨ p = 283 ∨ p = 293 ∨ p = 307 ∨ p = 311 ∨ p = 313 ∨
    p = 317 ∨ p = 331 := by
  by_contra h
  simp only [not_or] at h
  interval_cases p <;> first | omega | exact absurd hp (by norm_num)

private abbrev LA : ℕ := 10293454973693
private abbrev UA : ℕ := 10293454973696
private abbrev LB : ℕ := 10293454974581
private abbrev UB : ℕ := 10293454974584

private lemma cert_113 : checkP4 UB LA 113 = true := by decide
private lemma cert_127A : checkP4 UA LA 127 = true := by decide
private lemma cert_127B : checkP4 UB LB 127 = true := by decide
private lemma cert_131 : checkP4 UB LA 131 = true := by decide
private lemma cert_137A : checkP4 UA LA 137 = true := by decide
private lemma cert_137B : checkP4 UB LB 137 = true := by decide
private lemma cert_139 : checkP4 UB LA 139 = true := by decide
private lemma cert_149 : checkP4 UB LA 149 = true := by decide
private lemma cert_151A : checkP4 UA LA 151 = true := by decide
private lemma cert_151B : checkP4 UB LB 151 = true := by decide
private lemma cert_157 : checkP4 UB LA 157 = true := by decide
private lemma cert_163 : checkP4 UB LA 163 = true := by decide
private lemma cert_167 : checkP4 UB LA 167 = true := by decide
private lemma cert_173 : checkP4 UB LA 173 = true := by decide
private lemma cert_179 : checkP4 UB LA 179 = true := by decide
private lemma cert_181 : checkP4 UB LA 181 = true := by decide
private lemma cert_191A : checkP4 UA LA 191 = true := by decide
private lemma cert_191B : checkP4 UB LB 191 = true := by decide
private lemma cert_193A : checkP4 UA LA 193 = true := by decide
private lemma cert_193B : checkP4 UB LB 193 = true := by decide
private lemma cert_197A : checkP4 UA LA 197 = true := by decide
private lemma cert_197B : checkP4 UB LB 197 = true := by decide
private lemma cert_199 : checkP4 UB LA 199 = true := by decide
private lemma cert_211 : checkP4 UB LA 211 = true := by decide
private lemma cert_223 : checkP4 UB LA 223 = true := by decide
private lemma cert_227 : checkP4 UB LA 227 = true := by decide
private lemma cert_229 : checkP4 UB LA 229 = true := by decide
private lemma cert_233 : checkP4 UB LA 233 = true := by decide
private lemma cert_239 : checkP4 UB LA 239 = true := by decide
private lemma cert_241 : checkP4 UB LA 241 = true := by decide
private lemma cert_251 : checkP4 UB LA 251 = true := by decide
private lemma cert_257 : checkP4 UB LA 257 = true := by decide
private lemma cert_263 : checkP4 UB LA 263 = true := by decide
private lemma cert_269 : checkP4 UB LA 269 = true := by decide
private lemma cert_271 : checkP4 UB LA 271 = true := by decide
private lemma cert_277 : checkP4 UB LA 277 = true := by decide
private lemma cert_281 : checkP4 UB LA 281 = true := by decide
private lemma cert_283 : checkP4 UB LA 283 = true := by decide
private lemma cert_293 : checkP4 UB LA 293 = true := by decide
private lemma cert_307 : checkP4 UB LA 307 = true := by decide
private lemma cert_311 : checkP4 UB LA 311 = true := by decide
private lemma cert_313 : checkP4 UB LA 313 = true := by decide
private lemma cert_317 : checkP4 UB LA 317 = true := by decide
private lemma cert_331 : checkP4 UB LA 331 = true := by decide

private lemma prime_ge_347 {p : ℕ} (hp : p.Prime) (hgt : 337 < p) : 347 ≤ p := by
  by_contra hlt; push Not at hlt
  interval_cases p <;> exact absurd hp (by norm_num)

private lemma ub_337_ok :
    26 * (UB * 337 * 347 * 349) < 27 * (Scale * (337 - 1) * (347 - 1) * (349 - 1)) := by decide

private lemma ub_339_ok :
    26 * (UB * 339 * 341 * 343) < 27 * (Scale * (339 - 1) * (341 - 1) * (343 - 1)) := by decide

theorem result :
    OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro m hodd hc6 hge101 h101d h103d hge109 hle109 hm3 hm7 _h841 _h6889 hs_e
    _hs3 hs5 hs7 _hs17 hs19 _hs29 hs31 _hs41 _hs43 _hs53 _hs67 _h13 _h4 heq_raw
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := by omega
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := le_sigma_self (pow_ne_zero 2 hm0)
  have heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, h27m, hsig_ge] at heq_raw ⊢
    linarith only [heq_raw]
  obtain ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    hp1, hp2, hp3, hp4, hp5, hp6, h1d, h2d, h3d, h4d, h5d, h6d, hpf⟩ := decompose6 hc6
  have hodd_p : ∀ {p : ℕ}, p.Prime → p ∣ m → p % 2 = 1 := fun _ hd =>
    Nat.odd_iff.mp (Odd.of_dvd_nat hodd hd)
  have hp4o := hodd_p hp4 h4d
  have hp5o := hodd_p hp5 h5d
  have hp6o := hodd_p hp6 h6d
  have hmem_p : ∀ {x : ℕ}, x.Prime → x ∣ m → x ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ) := by
    intro x hxp hxd; rw [← hpf]; exact Nat.mem_primeFactors.mpr ⟨hxp, hxd, hm0⟩
  have hp1_eq : p1 = 101 := by
    have hm1' := hmem_p (by norm_num) h101d
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1'
    have hle : p1 ≤ 101 := by
      rcases hm1' with h | h | h | h | h | h <;> linarith only [h, h12, h23, h34, h45, h56]
    exact le_antisymm hle (hge101 p1 hp1 h1d)
  subst hp1_eq
  have hp2_eq : p2 = 103 := by
    have hm2' := hmem_p (by norm_num) h103d
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm2'
    have hle : p2 ≤ 103 := by
      rcases hm2' with h | h | h | h | h | h <;> linarith only [h, h12, h23, h34, h45, h56]
    refine le_antisymm hle ?_
    by_contra hlt; push Not at hlt
    interval_cases p2; exact absurd hp2 (by norm_num)
  subst hp2_eq
  have hp3_eq : p3 = 109 := by
    have hlo : 109 ≤ p3 := hge109 p3 hp3 h3d h23
    obtain ⟨q, hqp, hqd, hgtq, hqhi⟩ := hle109
    have hqm := hmem_p hqp hqd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    have hhi : p3 ≤ 109 := by
      rcases hqm with h | h | h | h | h | h <;> linarith only [h, h12, hgtq, hqhi, h34, h45, h56]
    exact le_antisymm hhi hlo
  subst hp3_eq
  obtain ⟨hm2, hsig⟩ := split_sigma6 hm0 hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
  have hdvd_sig : ∀ {p : ℕ}, p ∈ ({101, 103, 109, p4, p5, p6} : Finset ℕ) →
      sigma 1 (p ^ (2 * m.factorization p)) ∣ sigma 1 (m ^ 2) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rw [hsig]
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_left _ _) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · exact dvd_mul_left _ _
  have he_ge1 : ∀ {p : ℕ}, p.Prime → p ∣ m → 1 ≤ m.factorization p := fun hp hd =>
    (hp.dvd_iff_one_le_factorization hm0).mp hd
  have he1_1 := he_ge1 hp1 h1d
  have he4_1 := he_ge1 hp4 h4d
  have he5_1 := he_ge1 hp5 h5d
  have he6_1 := he_ge1 hp6 h6d
  have hne2_mod5 : ∀ {p : ℕ}, p.Prime → p ∈ ({101, 103, 109, p4, p5, p6} : Finset ℕ) →
      p % 5 = 1 → m.factorization p ≠ 2 := by
    intro p hp hmem h5 he2
    have hdiv5 : 5 ∣ sigma 1 (p ^ 4) := dvd_sigma_pow_of_mod_eq_one hp (by decide) h5 (by decide)
    have hds : sigma 1 (p ^ (2 * m.factorization p)) ∣ sigma 1 (m ^ 2) := hdvd_sig hmem
    rw [he2] at hds
    exact hs5 (dvd_trans hdiv5 hds)
  have he1_3 : 3 ≤ m.factorization 101 := by
    have he1_2 : 2 ≤ m.factorization 101 := by
      by_contra hlt
      have he1_eq : m.factorization 101 = 1 := by omega
      have hnot : ¬ 10303 ∣ sigma 1 (m ^ 2) :=
        hs_e 10303 (by norm_num) (by norm_num) euler_bad_10303
      have hd1 := hdvd_sig (p := 101) (by simp)
      rw [he1_eq, sigma_eval 101 2 10303 hp1 (by norm_num)] at hd1
      exact hnot hd1
    have hne2 := hne2_mod5 hp1 (by simp) (by decide)
    omega
  have he2_2 : 2 ≤ m.factorization 103 :=
    (hp2.pow_dvd_iff_le_factorization hm0).mp (hm3 103 hp2 h2d (by decide))
  have he3_3 : 3 ≤ m.factorization 109 := by
    have he3_2 : 2 ≤ m.factorization 109 :=
      (hp3.pow_dvd_iff_le_factorization hm0).mp (hm3 109 hp3 h3d (by decide))
    have hne2 : m.factorization 109 ≠ 2 := by
      intro he2
      have hdiv31 : 31 ∣ sigma 1 (109 ^ 4) := by
        rw [sigma_eval 109 4 142465181 hp3 (by norm_num)]
        exact ⟨4595651, by norm_num⟩
      have hds := hdvd_sig (p := 109) (by simp)
      rw [he2] at hds
      exact hs31 (dvd_trans hdiv31 hds)
    omega
  have hsq_p : ∀ {p : ℕ}, p.Prime → p ∣ m → forcedSq p = true → 2 ≤ m.factorization p := by
    intro p hp hd hmod
    simp only [forcedSq, Bool.or_eq_true, beq_iff_eq] at hmod
    have hsq : p ^ 2 ∣ m := by
      rcases hmod with (h3 | h72) | h74
      · exact hm3 p hp hd h3
      · exact hm7 p hp hd (Or.inl h72)
      · exact hm7 p hp hd (Or.inr h74)
    exact (hp.pow_dvd_iff_le_factorization hm0).mp hsq
  have hsq4 := hsq_p hp4 h4d
  have hsq5 := hsq_p hp5 h5d
  have hne2_4 : p4 % 5 = 1 → m.factorization p4 ≠ 2 := hne2_mod5 hp4 (by simp)
  have hne2_5 : p5 % 5 = 1 → m.factorization p5 ≠ 2 := hne2_mod5 hp5 (by simp)
  have h127 : p4 = 127 → m.factorization p4 = 2 ∨ 4 ≤ m.factorization p4 := by
    intro h
    have h2 : 2 ≤ m.factorization p4 := hsq4 (by rw [h]; decide)
    have hne3 : m.factorization p4 ≠ 3 := by
      intro h3
      have hdiv7 : 7 ∣ sigma 1 (p4 ^ 6) := dvd_sigma_pow_of_mod_eq_one hp4 (by decide) (by rw [h]) (by decide)
      have hds := hdvd_sig (p := p4) (by simp)
      rw [h3] at hds
      exact hs7 (dvd_trans hdiv7 hds)
    omega
  have h197 : p4 = 197 → 2 ≤ m.factorization p4 := by
    intro h
    by_contra hlt
    have he1 : m.factorization p4 = 1 := by omega
    have hdiv19 : 19 ∣ sigma 1 (p4 ^ 2) := by
      rw [h, sigma_eval 197 2 39007 (h ▸ hp4) (by norm_num)]
      exact ⟨2053, by norm_num⟩
    have hds := hdvd_sig (p := p4) (by simp)
    rw [he1] at hds
    exact hs19 (dvd_trans hdiv19 hds)
  set A0 := (101 ^ (2 * m.factorization 101) * 103 ^ (2 * m.factorization 103)) *
    109 ^ (2 * m.factorization 109)
  set SA0 := (sigma 1 (101 ^ (2 * m.factorization 101)) * sigma 1 (103 ^ (2 * m.factorization 103))) *
    sigma 1 (109 ^ (2 * m.factorization 109))
  have hSA0_lt : Scale < A0 := by
    have h1 : 101 ^ 6 ≤ 101 ^ (2 * m.factorization 101) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 103 ^ 4 ≤ 103 ^ (2 * m.factorization 103) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 109 ^ 6 ≤ 109 ^ (2 * m.factorization 109) := Nat.pow_le_pow_right (by decide) (by omega)
    have hprod : (101 ^ 6 * 103 ^ 4) * 109 ^ 6 ≤ A0 :=
      Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    exact lt_of_lt_of_le (by norm_num : Scale < (101 ^ 6 * 103 ^ 4) * 109 ^ 6) hprod
  have hU0B : Scale * SA0 ≤ UB * A0 := by
    have h0 : Scale * 1 ≤ Scale * 1 := le_rfl
    have h1 := mulHi_sound h0 (sigma_ub_le 101 (2 * m.factorization 101) hp1) (by decide)
    have h2 := mulHi_sound h1 (sigma_ub_le 103 (2 * m.factorization 103) hp2) (by decide)
    have h3 := mulHi_sound h2 (sigma_ub_le 109 (2 * m.factorization 109) hp3) (by decide)
    have hev : mulHi (mulHi (mulHi Scale 101 (101 - 1)) 103 (103 - 1)) 109 (109 - 1) = UB := by
      decide
    rw [hev] at h3
    simpa [A0, SA0, one_mul, mul_assoc] using h3
  have hL0A : LA * A0 ≤ Scale * SA0 := by
    have h0 : Scale * 1 ≤ Scale * 1 := le_rfl
    have h1 := mulLo_sound h0 (sigma_lb_ge3 hp1 he1_3) (by decide)
    have h2 := mulLo_sound h1 (sigma_lb_ge2 hp2 he2_2) (by decide)
    have h3 := mulLo_sound h2 (sigma_lb_ge3 hp3 he3_3) (by decide)
    have hev : mulLo (mulLo (mulLo Scale
        (101 ^ 6 + 101 ^ 5 + 101 ^ 4 + 101 ^ 3 + 101 ^ 2 + 101 + 1) (101 ^ 6))
        (103 ^ 4 + 103 ^ 3 + 103 ^ 2 + 103 + 1) (103 ^ 4))
        (109 ^ 6 + 109 ^ 5 + 109 ^ 4 + 109 ^ 3 + 109 ^ 2 + 109 + 1) (109 ^ 6) = LA := by decide
    rw [hev] at h3
    simpa [A0, SA0, one_mul, mul_assoc] using h3
  have hub_triple : ∀ M4 M5 M6 : ℕ, 1 < M4 → 1 < M5 → 1 < M6 →
      M4 ≤ p4 → M5 ≤ p5 → M6 ≤ p6 →
      26 * (UB * M4 * M5 * M6) < 27 * (Scale * (M4 - 1) * (M5 - 1) * (M6 - 1)) → False := by
    intro M4 M5 M6 hM4_1 hM5_1 hM6_1 h4M h5M h6M hND
    have hu4 := sigma_ub_at (e := m.factorization p4) hp4 hM4_1 h4M
    have hu5 := sigma_ub_at (e := m.factorization p5) hp5 hM5_1 h5M
    have hu6 := sigma_ub_at (e := m.factorization p6) hp6 hM6_1 h6M
    have hU : (Scale * (M4 - 1) * (M5 - 1) * (M6 - 1)) * sigma 1 (m ^ 2) ≤
        (UB * M4 * M5 * M6) * m ^ 2 := by
      calc (Scale * (M4 - 1) * (M5 - 1) * (M6 - 1)) * sigma 1 (m ^ 2)
          = (((Scale * SA0) * ((M4 - 1) * sigma 1 (p4 ^ (2 * m.factorization p4)))) *
              ((M5 - 1) * sigma 1 (p5 ^ (2 * m.factorization p5)))) *
              ((M6 - 1) * sigma 1 (p6 ^ (2 * m.factorization p6))) := by rw [hsig]; ring
        _ ≤ (((UB * A0) * (M4 * p4 ^ (2 * m.factorization p4))) *
              (M5 * p5 ^ (2 * m.factorization p5))) *
              (M6 * p6 ^ (2 * m.factorization p6)) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hU0B hu4) hu5) hu6
        _ = (UB * M4 * M5 * M6) * m ^ 2 := by rw [hm2]; ring
    have hDm : Scale * (M4 - 1) * (M5 - 1) * (M6 - 1) < m ^ 2 := by
      have h4le : M4 - 1 ≤ p4 ^ (2 * m.factorization p4) :=
        le_trans (le_trans (Nat.sub_le M4 1) h4M) (Nat.le_self_pow (by omega) p4)
      have h5le : M5 - 1 ≤ p5 ^ (2 * m.factorization p5) :=
        le_trans (le_trans (Nat.sub_le M5 1) h5M) (Nat.le_self_pow (by omega) p5)
      have h6le : M6 - 1 ≤ p6 ^ (2 * m.factorization p6) :=
        le_trans (le_trans (Nat.sub_le M6 1) h6M) (Nat.le_self_pow (by omega) p6)
      rw [hm2]
      exact Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le
          (Nat.mul_lt_mul_of_lt_of_le hSA0_lt h4le (pow_pos hp4.pos _))
          h5le (pow_pos hp5.pos _))
        h6le (pow_pos hp6.pos _)
    exact elim_ub_target hm0 heq hDm hU hND
  have hp4_lt : p4 < 337 := by
    by_contra hge
    have hp4_ge : 337 ≤ p4 := by omega
    by_cases h337 : p4 = 337
    · have hp5_ge : 347 ≤ p5 := prime_ge_347 hp5 (by omega)
      exact hub_triple 337 347 349 (by decide) (by decide) (by decide)
        (by omega) hp5_ge (by omega) ub_337_ok
    · have hp4_ge2 : 339 ≤ p4 := by
        by_contra hlt4; have : p4 = 338 := by omega
        subst this; exact absurd hp4 (by norm_num)
      exact hub_triple 339 341 343 (by decide) (by decide) (by decide)
        hp4_ge2 (by omega) (by omega) ub_339_ok
  have hrun_comb : checkP4 UB LA p4 = true → False := fun hchk =>
    false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1
      hsq4 hne2_4 h127 h197 hsq5 hne2_5 hSA0_lt hU0B hL0A hm2 hsig heq hchk
  have hrun_split : checkP4 UA LA p4 = true → checkP4 UB LB p4 = true → False := by
    intro hA hB
    by_cases he2_eq : m.factorization 103 = 2
    · have hU0A : Scale * SA0 ≤ UA * A0 := by
        have h0 : Scale * 1 ≤ Scale * 1 := le_rfl
        have h1 := mulHi_sound h0 (sigma_ub_le 101 (2 * m.factorization 101) hp1) (by decide)
        have h2 := mulHi_sound h1 (sigma_ub_eq2 hp2 he2_eq) (by decide)
        have h3 := mulHi_sound h2 (sigma_ub_le 109 (2 * m.factorization 109) hp3) (by decide)
        have hev : mulHi (mulHi (mulHi Scale 101 (101 - 1))
            (103 ^ 4 + 103 ^ 3 + 103 ^ 2 + 103 + 1) (103 ^ 4)) 109 (109 - 1) = UA := by decide
        rw [hev] at h3
        simpa [A0, SA0, one_mul, mul_assoc] using h3
      exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1
        hsq4 hne2_4 h127 h197 hsq5 hne2_5 hSA0_lt hU0A hL0A hm2 hsig heq hA
    · have he2_3 : 3 ≤ m.factorization 103 := by omega
      have hL0B : LB * A0 ≤ Scale * SA0 := by
        have h0 : Scale * 1 ≤ Scale * 1 := le_rfl
        have h1 := mulLo_sound h0 (sigma_lb_ge3 hp1 he1_3) (by decide)
        have h2 := mulLo_sound h1 (sigma_lb_ge3 hp2 he2_3) (by decide)
        have h3 := mulLo_sound h2 (sigma_lb_ge3 hp3 he3_3) (by decide)
        have hev : mulLo (mulLo (mulLo Scale
            (101 ^ 6 + 101 ^ 5 + 101 ^ 4 + 101 ^ 3 + 101 ^ 2 + 101 + 1) (101 ^ 6))
            (103 ^ 6 + 103 ^ 5 + 103 ^ 4 + 103 ^ 3 + 103 ^ 2 + 103 + 1) (103 ^ 6))
            (109 ^ 6 + 109 ^ 5 + 109 ^ 4 + 109 ^ 3 + 109 ^ 2 + 109 + 1) (109 ^ 6) = LB := by decide
        rw [hev] at h3
        simpa [A0, SA0, one_mul, mul_assoc] using h3
      exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1
        hsq4 hne2_4 h127 h197 hsq5 hne2_5 hSA0_lt hU0B hL0B hm2 hsig heq hB
  rcases p4_cases hp4 h34 hp4_lt with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · exact hrun_comb cert_113
  · exact hrun_split cert_127A cert_127B
  · exact hrun_comb cert_131
  · exact hrun_split cert_137A cert_137B
  · exact hrun_comb cert_139
  · exact hrun_comb cert_149
  · exact hrun_split cert_151A cert_151B
  · exact hrun_comb cert_157
  · exact hrun_comb cert_163
  · exact hrun_comb cert_167
  · exact hrun_comb cert_173
  · exact hrun_comb cert_179
  · exact hrun_comb cert_181
  · exact hrun_split cert_191A cert_191B
  · exact hrun_split cert_193A cert_193B
  · exact hrun_split cert_197A cert_197B
  · exact hrun_comb cert_199
  · exact hrun_comb cert_211
  · exact hrun_comb cert_223
  · exact hrun_comb cert_227
  · exact hrun_comb cert_229
  · exact hrun_comb cert_233
  · exact hrun_comb cert_239
  · exact hrun_comb cert_241
  · exact hrun_comb cert_251
  · exact hrun_comb cert_257
  · exact hrun_comb cert_263
  · exact hrun_comb cert_269
  · exact hrun_comb cert_271
  · exact hrun_comb cert_277
  · exact hrun_comb cert_281
  · exact hrun_comb cert_283
  · exact hrun_comb cert_293
  · exact hrun_comb cert_307
  · exact hrun_comb cert_311
  · exact hrun_comb cert_313
  · exact hrun_comb cert_317
  · exact hrun_comb cert_331

end Child1

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 :=
  OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.main Child0.result Child1.result
