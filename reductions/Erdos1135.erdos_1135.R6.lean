import FormalConjectures.ErdosProblems.«1135»

-- Reduction Erdos1135.erdos_1135.R6 of Erdos Problem 1135 (Collatz Conjecture)
-- Credit: @LiamQuatrevaux
-- The affine lifting lemmas accelerated_step, accelerated_iterate and residue_affine are reused
-- from reductions/Erdos1135.erdos_1135.R1.lean (Credit: @STARDUSTLC666).
-- A depth-ten two-adic forward sieve for the n = 3 mod 4 branch. Every residue class modulo 1024
-- that leaves the 64 depth-ten resistant residues is shown to descend below its starting value
-- by an affine lift of a kernel-checked short orbit certificate; the resistant residues are split
-- by their class modulo 16 into three hypotheses.

namespace OMA.R_Erdos1135_erdos_1135_R6

open CollatzConjecture Function

/-- Depth-ten resistant residues congruent to 7 modulo 16. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 1024 ∈ ([71, 103, 167, 231, 327, 359, 487, 615, 679, 743, 839, 871, 935] : List ℕ) → ∃ m : ℕ, collatzStep^[m] n < n

/-- Depth-ten resistant residues congruent to 11 modulo 16. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 1024 ∈ ([27, 91, 155, 251, 283, 411, 539, 603, 667, 763, 795, 859, 1019] : List ℕ) → ∃ m : ℕ, collatzStep^[m] n < n

/-- Depth-ten resistant residues congruent to 15 modulo 16. -/
def H3 : Prop :=
  ∀ n : ℕ, n % 1024 ∈ ([31, 47, 63, 111, 127, 159, 191, 207, 223, 239, 255, 303, 319, 383, 415, 447, 463, 479, 495, 511, 543, 559, 623, 639, 671, 703, 719, 751, 767, 799, 831, 879, 895, 927, 959, 991, 1007, 1023] : List ℕ) → ∃ m : ℕ, collatzStep^[m] n < n

theorem collatzStep_pos {x : ℕ} (hx : 0 < x) : 0 < collatzStep x := by
  unfold collatzStep
  split_ifs with he
  · obtain ⟨r, hr⟩ := he
    omega
  · omega

theorem collatzStep_iter_pos : ∀ k x : ℕ, 0 < x → 0 < collatzStep^[k] x := by
  intro k
  induction k with
  | zero => intro x hx; simpa using hx
  | succ k ihk =>
    intro x hx
    rw [Function.iterate_succ_apply']
    exact collatzStep_pos (ihk x hx)

theorem accelerated_step (T : ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (n : ℕ) :
    ∃ k, collatzStep^[k] n = T n := by
  by_cases he : n % 2 = 0
  · exact ⟨1, by simp [hT, collatzStep, Nat.even_iff, he]⟩
  · have h3 : (3 * n + 1) % 2 = 0 := by omega
    refine ⟨2, ?_⟩
    change collatzStep (collatzStep n) = T n
    simp [hT, collatzStep, Nat.even_iff, he, h3]

theorem accelerated_iterate (T : ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (n j : ℕ) :
    ∃ k, collatzStep^[k] n = T^[j] n := by
  induction j generalizing n with
  | zero => exact ⟨0, rfl⟩
  | succ j ih =>
    obtain ⟨a, ha⟩ := accelerated_step T hT n
    obtain ⟨b, hb⟩ := ih (T n)
    exact ⟨b + a, by rw [iterate_add_apply, ha, iterate_succ_apply, hb]⟩

theorem residue_affine (T : ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (j r : ℕ) :
    ∃ a : ℕ, ∀ x : ℕ, T^[j] (2 ^ j * x + r) = a * x + T^[j] r := by
  have one_step (x b : ℕ) : T (2 * x + b) = (if b % 2 = 0 then 1 else 3) * x + T b := by
    simp only [hT]
    split_ifs <;> omega
  induction j generalizing r with
  | zero => exact ⟨1, by simp⟩
  | succ j ih =>
    obtain ⟨a, ha⟩ := ih (T r)
    let b : ℕ := if r % 2 = 0 then 1 else 3
    refine ⟨a * b, fun x => ?_⟩
    rw [iterate_succ_apply, iterate_succ_apply T j r]
    rw [show 2 ^ (j + 1) * x + r = 2 * (2 ^ j * x) + r by ring, one_step]
    change T^[j] (b * (2 ^ j * x) + T r) = _
    rw [show b * (2 ^ j * x) = 2 ^ j * (b * x) by ring, ha, Nat.mul_assoc]

theorem not_mem_three_append {x : ℕ} {a b c : List ℕ}
    (ha : x ∉ a) (hb : x ∉ b) (hc : x ∉ c) : x ∉ a ++ b ++ c := by
  intro h
  simp only [List.mem_append] at h
  tauto

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
theorem certificate1024 (T : ℕ → ℕ)
    (hT : T = fun n => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) :
    ∀ r : Fin 256, (4 * r.val + 3) ∉ (([71, 103, 167, 231, 327, 359, 487, 615, 679, 743, 839, 871, 935] : List ℕ) ++ ([27, 91, 155, 251, 283, 411, 539, 603, 667, 763, 795, 859, 1019] : List ℕ) ++ ([31, 47, 63, 111, 127, 159, 191, 207, 223, 239, 255, 303, 319, 383, 415, 447, 463, 479, 495, 511, 543, 559, 623, 639, 671, 703, 719, 751, 767, 799, 831, 879, 895, 927, 959, 991, 1007, 1023] : List ℕ)) →
      ∃ j : Fin 11, T^[j.val] (4 * r.val + 3) < 4 * r.val + 3 ∧
        T^[j.val] (1024 + (4 * r.val + 3)) ≤ 1024 + T^[j.val] (4 * r.val + 3) := by
  subst T
  decide +kernel

theorem forward_descent1024 {n : ℕ} (hn4 : n % 4 = 3)
    (hres : n % 1024 ∉ (([71, 103, 167, 231, 327, 359, 487, 615, 679, 743, 839, 871, 935] : List ℕ) ++ ([27, 91, 155, 251, 283, 411, 539, 603, 667, 763, 795, 859, 1019] : List ℕ) ++ ([31, 47, 63, 111, 127, 159, 191, 207, 223, 239, 255, 303, 319, 383, 415, 447, 463, 479, 495, 511, 543, 559, 623, 639, 671, 703, 719, 751, 767, 799, 831, 879, 895, 927, 959, 991, 1007, 1023] : List ℕ))) : ∃ k, collatzStep^[k] n < n := by
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  let b := n % 1024
  let q := n / 1024
  have hnq : n = 1024 * q + b := by dsimp [q, b]; omega
  have hb4 : b % 4 = 3 := by dsimp [b]; omega
  have hb3 : 3 ≤ b := by omega
  let i : Fin 256 := ⟨(b - 3) / 4, by omega⟩
  have hbi : 4 * i.val + 3 = b := by dsimp [i]; omega
  obtain ⟨j, hdrop, hslope⟩ := certificate1024 T rfl i (by rw [hbi]; exact hres)
  rw [hbi] at hdrop hslope
  change T^[j.val] b < b at hdrop
  change T^[j.val] (1024 + b) ≤ 1024 + T^[j.val] b at hslope
  let d := 2 ^ (10 - j.val)
  have hj : j.val ≤ 10 := by omega
  have hd : 2 ^ j.val * d = 1024 := by
    dsimp [d]
    rw [← pow_add, show j.val + (10 - j.val) = 10 by omega]
    decide
  obtain ⟨a, ha⟩ := residue_affine T (fun _ => rfl) j.val b
  have ha' := ha d
  rw [hd] at ha'
  have had : a * d ≤ 1024 := by omega
  have hcalc : T^[j.val] n = a * d * q + T^[j.val] b := by
    calc T^[j.val] n = T^[j.val] (2 ^ j.val * (d * q) + b) := by rw [← Nat.mul_assoc, hd, ← hnq]
         _ = _ := by rw [ha, Nat.mul_assoc]
  obtain ⟨k, hk⟩ := accelerated_iterate T (fun _ => rfl) n j.val
  exact ⟨k, by rw [hk, hcalc]; have := Nat.mul_le_mul_right q had; omega⟩

theorem main : H1 → H2 → H3 → type_of% @Erdos1135.erdos_1135 := by
  intro hA hB hC n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hne : n = 1
    · exact ⟨0, by simp [hne]⟩
    have hgt : 1 < n := by omega
    have hdrop : ∃ m : ℕ, collatzStep^[m] n < n ∧ 0 < collatzStep^[m] n := by
      have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases hmod with hm0 | hm1 | hm2 | hm3
      · let T : ℕ → ℕ := fun v => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
        obtain ⟨k, hk⟩ := accelerated_step T (fun _ => rfl) n
        refine ⟨k, ?_, collatzStep_iter_pos k n (by omega)⟩
        rw [hk]
        dsimp [T]
        rw [if_pos (show n % 2 = 0 by omega)]
        omega
      · have c1 : collatzStep n = 3 * n + 1 := by
          have ho : ¬ Even n := by rw [Nat.even_iff]; omega
          simp [collatzStep, ho]
        have c2 : collatzStep (3 * n + 1) = (3 * n + 1) / 2 := by
          have he : Even (3 * n + 1) := Nat.even_iff.mpr (by omega)
          simp [collatzStep, he]
        have c3 : collatzStep ((3 * n + 1) / 2) = ((3 * n + 1) / 2) / 2 := by
          have he : Even ((3 * n + 1) / 2) := Nat.even_iff.mpr (by omega)
          simp [collatzStep, he]
        refine ⟨3, ?_, collatzStep_iter_pos 3 n (by omega)⟩
        change collatzStep (collatzStep (collatzStep n)) < n
        rw [c1, c2, c3]
        omega
      · let T : ℕ → ℕ := fun v => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
        obtain ⟨k, hk⟩ := accelerated_step T (fun _ => rfl) n
        refine ⟨k, ?_, collatzStep_iter_pos k n (by omega)⟩
        rw [hk]
        dsimp [T]
        rw [if_pos (show n % 2 = 0 by omega)]
        omega
      · by_cases hA' : n % 1024 ∈ ([71, 103, 167, 231, 327, 359, 487, 615, 679, 743, 839, 871, 935] : List ℕ)
        · obtain ⟨m, hm⟩ := hA n hA'
          exact ⟨m, hm, collatzStep_iter_pos m n (by omega)⟩
        by_cases hB' : n % 1024 ∈ ([27, 91, 155, 251, 283, 411, 539, 603, 667, 763, 795, 859, 1019] : List ℕ)
        · obtain ⟨m, hm⟩ := hB n hB'
          exact ⟨m, hm, collatzStep_iter_pos m n (by omega)⟩
        by_cases hC' : n % 1024 ∈ ([31, 47, 63, 111, 127, 159, 191, 207, 223, 239, 255, 303, 319, 383, 415, 447, 463, 479, 495, 511, 543, 559, 623, 639, 671, 703, 719, 751, 767, 799, 831, 879, 895, 927, 959, 991, 1007, 1023] : List ℕ)
        · obtain ⟨m, hm⟩ := hC n hC'
          exact ⟨m, hm, collatzStep_iter_pos m n (by omega)⟩
        · obtain ⟨m, hm⟩ := forward_descent1024 hm3 (not_mem_three_append hA' hB' hC')
          exact ⟨m, hm, collatzStep_iter_pos m n (by omega)⟩
    obtain ⟨m1, hlt, hpos⟩ := hdrop
    obtain ⟨m2, hm2⟩ := ih (collatzStep^[m1] n) hlt hpos
    refine ⟨m2 + m1, ?_⟩
    rw [Function.iterate_add_apply, hm2]

end OMA.R_Erdos1135_erdos_1135_R6
