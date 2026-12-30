import OMAReductions.R_OeisA259667_conjecture_1_R1_H2_R1_H1_R1_H2_R1

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if e = 0 then 1 % m
    else
      let r := powModAux fuel (b * b % m) (e / 2) m
      if e % 2 = 0 then r else b * r % m

private lemma powModAux_eq : ∀ fuel b e m, e < 2 ^ fuel → powModAux fuel b e m = b ^ e % m
  | 0, _, e, m, h => by
    have he : e = 0 := by omega
    subst he
    simp [powModAux]
  | fuel + 1, b, e, m, h => by
    unfold powModAux
    split_ifs with he0 he2
    · subst he0
      simp
    · dsimp only
      have ih := powModAux_eq fuel (b * b % m) (e / 2) m (by rw [pow_succ] at h; omega)
      rw [ih, ← Nat.pow_mod, ← sq, ← pow_mul]
      have hmul : 2 * (e / 2) = e := by omega
      rw [hmul]
    · dsimp only
      have ih := powModAux_eq fuel (b * b % m) (e / 2) m (by rw [pow_succ] at h; omega)
      rw [ih, ← Nat.pow_mod, ← sq, ← pow_mul, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ']
      have hmul : 2 * (e / 2) + 1 = e := by omega
      rw [hmul]

private lemma bounded_digits :
    ∀ t ∈ List.range 300,
      let k := t + 301
      (k % 18 = 5 ∨ k % 18 = 17) →
      let r := powModAux 10 2 k (3 ^ 13)
      0 < r ∧ ∃ i ∈ List.range 13, (r - 1) / 3 ^ i % 3 = 2 := by
  decide +kernel

private lemma digit_from_mod {N i : ℕ} (hi : i < 13) (hr : 0 < N % 3 ^ 13)
    (hd : (N % 3 ^ 13 - 1) / 3 ^ i % 3 = 2) :
    (N - 1) / 3 ^ i % 3 = 2 := by
  have hdiv : N = 3 ^ 13 * (N / 3 ^ 13) + N % 3 ^ 13 := (Nat.div_add_mod N (3 ^ 13)).symm
  have hsub : N - 1 = (N % 3 ^ 13 - 1) + 3 ^ 13 * (N / 3 ^ 13) := by omega
  have hpow : 3 ^ 13 = 3 ^ i * (3 * 3 ^ (12 - i)) := by
    rw [← pow_succ', ← pow_add, show i + (12 - i + 1) = 13 by omega]
  rw [hsub]
  have hmul : 3 ^ 13 * (N / 3 ^ 13) = 3 ^ i * (3 * (3 ^ (12 - i) * (N / 3 ^ 13))) := by
    rw [hpow]
    ring
  rw [hmul, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
  exact hd

open OMA.R_OeisA259667_conjecture_1_R1_H2_R1 in
theorem OMA.solution : OMA.R_OeisA259667_conjecture_1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro k hlo hle hmod hk
  exfalso
  have hcheck := bounded_digits (k - 301) (List.mem_range.mpr (by omega))
  dsimp only at hcheck
  rw [show k - 301 + 301 = k by omega] at hcheck
  obtain ⟨hr, i, hi, hd⟩ := hcheck hmod
  have hpm : powModAux 10 2 k (3 ^ 13) = 2 ^ k % 3 ^ 13 :=
    powModAux_eq 10 2 k (3 ^ 13) (by omega)
  rw [hpm] at hr hd
  have hdig := digit_from_mod (List.mem_range.mp hi) hr hd
  exact (odd_and_no_two hk (by omega)).2 (two_mem_digits i _ hdig)
