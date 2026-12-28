import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H4_R1_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H3.R3.H3.R1.H1.R1.H4.R1.H1.R1.H4.lean (via LTS Wiki)
-- Credit: @para1lel (reused seed_cover/extend/scale/Good/smallmod/early_sound framework, adapted for 3⁴·5^b·31^c).

/-
Both branches of H3 have prefix 3⁴·5^b·31^c with b ≥ 2, c ≥ 1, and all tail primes ≥ 83.
1. Subset sums from 62775 = 3⁴·5²·31 (extended from seed 0..117 to 20925 = 62775/3)
   leave only excesses t ∈ {2, 7, 11, 22}.
2. Since 11 ∣ σ(81) = 121 and 11 ∤ n, we cannot have 11 ∣ t, killing 11 and 22.
   At least one prime has odd exponent (otherwise n > 10²¹), so 2 ∣ σ(n), killing 7.
   Thus t = 2 is the only possible excess.
3. Because 3 ∣ n and 31 ∣ n while 3, 31 ∤ 2, we get 3 ∤ σ(n) and 31 ∤ σ(n).
   - 31 ∤ σ(5²) = 31 kills b = 2, forcing b even with b ≥ 4.
   - 3 ∣ σ(31²) kills c ≡ 2 (mod 3), and c ≥ 3 exceeds 10²¹, forcing c = 1.
   - Every tail prime p ≡ 2 (mod 3) has even exponent ≥ 2.
   - Every tail prime p ≡ 1 (mod 3) has exponent 1 (e = 2 gives 3 ∣ σ, e ≥ 3 exceeds 10²¹).
4. Part 1 (q₀ = 83, five tail primes ≥ 89):
   Forces b = 4, c = 1, d = 2, and all five tail primes ≡ 1 (mod 3) with exponent 1.
   Level-1 Euclidean congruence check (`smallmod`) eliminates every first prime x < 157.
5. Part 2 (six tail primes ≥ 101):
   Forces (b, c) ∈ {(4, 1), (6, 1)}.
   - b = 6, c = 1: all six primes ≡ 1 (mod 3) with exponent 1; level-2 `smallmod` closes all pairs.
   - b = 4, c = 1, one prime p ≡ 2 (mod 3) with exponent 2: level-1 `smallmod` closes all p < 235.
   - b = 4, c = 1, all six primes ≡ 1 (mod 3) with exponent 1: level-3 `smallmod` closes all cases
     (only (163, 241) survives level 2, and level 3 eliminates every z < 359).
-/

namespace OddWeird31H3

open Finset ArithmeticFunction

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton,
    add_comm]

private def Limited (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 37 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 118) : List ℕ :=
  [[], [1], [], [3], [1,3], [5], [1,5], [], [3,5], [1,3,5], [1,9], [], [3,9], [1,3,9], [5,9], 
    [1,5,9], [1,15], [3,5,9], [1,3,5,9], [1,3,15], [5,15], [1,5,15], [], [3,5,15], [1,3,5,15], 
    [1,9,15], [1,25], [3,9,15], [1,3,9,15], [5,9,15], [1,5,9,15], [1,5,25], [3,5,9,15], 
    [1,3,5,9,15], [1,3,5,25], [1,9,25], [1,3,5,27], [3,9,25], [1,3,9,25], [5,9,25], [1,5,9,25], 
    [1,15,25], [3,5,9,25], [1,3,5,9,25], [1,3,15,25], [5,15,25], [1,5,15,25], [5,15,27], 
    [3,5,15,25], [1,3,5,15,25], [1,9,15,25], [1,3,5,15,27], [3,9,15,25], [1,3,9,15,25], 
    [5,9,15,25], [1,5,9,15,25], [5,9,15,27], [3,5,9,15,25], [1,3,5,9,15,25], [3,5,9,15,27], 
    [1,3,5,9,15,27], [1,3,5,25,27], [1,9,25,27], [3,5,9,15,31], [3,9,25,27], [1,3,9,25,27], 
    [5,9,25,27], [1,5,9,25,27], [1,15,25,27], [3,5,9,25,27], [1,3,5,9,25,27], [1,3,15,25,27], 
    [5,15,25,27], [1,5,15,25,27], [1,3,5,9,25,31], [3,5,15,25,27], [1,3,5,15,25,27], 
    [1,9,15,25,27], [5,15,27,31], [3,9,15,25,27], [1,3,9,15,25,27], [5,9,15,25,27], 
    [1,5,9,15,25,27], [3,9,15,25,31], [3,5,9,15,25,27], [1,3,5,9,15,25,27], [1,5,9,15,25,31], 
    [5,9,15,27,31], [3,5,9,15,25,31], [1,3,5,9,15,25,31], [3,5,9,15,27,31], [1,3,5,9,15,27,31], 
    [1,3,5,25,27,31], [1,9,25,27,31], [1,3,5,15,25,45], [3,9,25,27,31], [1,3,9,25,27,31], 
    [5,9,25,27,31], [1,5,9,25,27,31], [1,15,25,27,31], [3,5,9,25,27,31], [1,3,5,9,25,27,31], 
    [1,3,15,25,27,31], [5,15,25,27,31], [1,5,15,25,27,31], [1,3,5,9,15,27,45], [3,5,15,25,27,31], 
    [1,3,5,15,25,27,31], [1,9,15,25,27,31], [3,9,25,27,45], [3,9,15,25,27,31], [1,3,9,15,25,27,31], 
    [5,9,15,25,27,31], [1,5,9,15,25,27,31], [3,5,9,25,27,45], [3,5,9,15,25,27,31], 
    [1,3,5,9,15,25,27,31], [5,15,25,27,45]][i.val]!

private lemma seed_cover (t : ℕ) (ht : t ≤ 117) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 62775 ∧ d ≤ 75) ∧ ∑ d ∈ s, d = t := by
  have check : ∀ i : Fin 118, (i.val ≠ 2 ∧ i.val ≠ 7 ∧ i.val ≠ 11 ∧ i.val ≠ 22) →
      (seed i).Nodup ∧ (∀ d ∈ seed i, d ∣ 62775 ∧ d ≤ 75) ∧ (seed i).sum = i.val := by
    decide +kernel
  let i : Fin 118 := ⟨t, by omega⟩
  obtain ⟨hn, hd, hs⟩ := check i hg
  refine ⟨(seed i).toFinset, fun d h => hd d (List.mem_toFinset.mp h), ?_⟩
  change (seed i).toFinset.sum id = t
  rw [List.sum_toFinset id hn, List.map_id, hs]

private lemma extend {m cap hi : ℕ} (h : Limited m cap hi) (a : ℕ)
    (ha : a ∣ m ∧ cap < a ∧ a + 36 ≤ hi) : Limited m a (hi + a) := by
  intro t hlo hhi
  by_cases ht : t ≤ hi
  · obtain ⟨s, hd, hs⟩ := h t hlo ht
    exact ⟨s, fun d hds => ⟨(hd d hds).1, (hd d hds).2.trans ha.2.1.le⟩, hs⟩
  obtain ⟨s, hd, hs⟩ := h (t - a) (by omega) (by omega)
  have hnot : a ∉ s := fun hm => ha.2.1.not_ge (hd a hm).2
  refine ⟨insert a s, ?_, ?_⟩
  · intro d hds
    rcases mem_insert.mp hds with rfl | hm
    · exact ⟨ha.1, le_rfl⟩
    · exact ⟨(hd d hm).1, (hd d hm).2.trans ha.2.1.le⟩
  · rw [sum_insert hnot, hs]
    omega

private def Represents (m t : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m) ∧ ∑ d ∈ s, d = t

private def Covers (m hi : ℕ) : Prop :=
  ∀ t : ℕ, 37 ≤ t → t ≤ hi → Represents m t

private lemma base_cover : Covers 62775 20925 := by
  have h : Limited 62775 75 117 := fun t hl hu => seed_cover t hu (by omega)
  have h := extend h 81 (by decide)
  have h := extend h 93 (by decide)
  have h := extend h 135 (by decide)
  have h := extend h 155 (by decide)
  have h := extend h 225 (by decide)
  have h := extend h 279 (by decide)
  have h := extend h 405 (by decide)
  have h := extend h 465 (by decide)
  have h := extend h 675 (by decide)
  have h := extend h 775 (by decide)
  have h := extend h 837 (by decide)
  have h := extend h 1395 (by decide)
  have h := extend h 2025 (by decide)
  have h := extend h 2325 (by decide)
  have h := extend h 2511 (by decide)
  have h := extend h 4185 (by decide)
  have h := extend h 6975 (by decide)
  intro t hl hu
  obtain ⟨s, hd, hs⟩ := h t hl (le_trans hu (by decide))
  exact ⟨s, fun d hds => (hd d hds).1, hs⟩

private lemma Represents.lift {m n t : ℕ} (ht : Represents m t) (hd : m ∣ n) :
    Represents n t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, fun d hds => (hs d hds).trans hd, he⟩

private lemma small {m t : ℕ} (hm : 62775 ∣ m) (ht : t ≤ 117)
    (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22) : Represents m t := by
  obtain ⟨s, hd, hs⟩ := seed_cover t ht hg
  exact ⟨s, fun d hds => (hd d hds).1.trans hm, hs⟩

private lemma combine {m v p x y : ℕ} (hp : 0 < p) (hv : v ∣ m) (hvp : ¬p ∣ v)
    (hx : Represents v x) (hy : Represents m y) : Represents (m * p) (x + p * y) := by
  obtain ⟨s, hd, hs⟩ := hx
  obtain ⟨u, hu, ht⟩ := hy
  have hdisj : Disjoint s (u.image (· * p)) := by
    refine disjoint_left.mpr fun d hds hdu => ?_
    obtain ⟨a, _, rfl⟩ := mem_image.mp hdu
    exact hvp (dvd_trans (dvd_mul_left _ _) (hd _ hds))
  refine ⟨s ∪ u.image (· * p), ?_, ?_⟩
  · intro d hds
    rcases mem_union.mp hds with hm | hm
    · exact dvd_mul_of_dvd_left ((hd d hm).trans hv) _
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hm
    exact Nat.mul_dvd_mul_right (hu a ha) p
  · rw [sum_union hdisj, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hp h),
      ← sum_mul, hs, ht, mul_comm]

private def Digits (p m : ℕ) : Prop :=
  ∀ t : ℕ, ∃ d, d ≤ 77 ∧ d % p = t % p ∧ Represents m d

private lemma digits5 : Digits 5 81 := by
  let f : Fin 5 → List ℕ := fun i =>
    [[], [1], [27], [3], [9]][i.val]!
  have h : ∀ i : Fin 5, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 81) ∧
      (f i).sum ≤ 77 ∧ (f i).sum % 5 = i.val := by decide +kernel
  intro t
  let i : Fin 5 := ⟨t % 5, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn, hd, hl, he⟩ := h i
  refine ⟨_, hl, he, (f i).toFinset, fun d hd' => hd d (List.mem_toFinset.mp hd'), ?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits31 : Digits 31 2025 := by
  let f : Fin 31 → List ℕ := fun i =>
    [[], [1], [1,3,5,9,15], [3], [1,3], [5], [1,5], [1,3,9,25], [3,5], [1,3,5], [1,9], [3,5,9,25], 
      [3,9], [1,3,9], [5,9], [1,5,9], [1,15], [3,5,9], [1,3,5,9], [1,3,15], [5,15], [1,5,15], 
      [1,3,9,15,25], [3,5,15], [1,3,5,15], [1,9,15], [1,25], [3,9,15], [1,3,9,15], [5,9,15], 
      [1,5,9,15]][i.val]!
  have h : ∀ i : Fin 31, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 2025) ∧
      (f i).sum ≤ 77 ∧ (f i).sum % 31 = i.val := by decide +kernel
  intro t
  let i : Fin 31 := ⟨t % 31, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn, hd, hl, he⟩ := h i
  refine ⟨_, hl, he, (f i).toFinset, fun d hd' => hd d (List.mem_toFinset.mp hd'), ?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma scale_initial {m hi p v : ℕ} (h : Covers m hi) (hp : 0 < p)
    (hd : Digits p v) (hv : v ∣ m) (hvp : ¬p ∣ v) (hl : 37 * p + 77 ≤ hi) (e : ℕ) :
    Covers (m * p ^ e) (hi * p ^ e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro t lo hu
    by_cases sm : t ≤ hi
    · exact (h t lo sm).lift (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    obtain ⟨d, dl, de, ds⟩ := hd t
    obtain ⟨u, he⟩ := (Nat.modEq_iff_dvd' (by omega : d ≤ t)).mp de
    have ht : d + p * u = t := by omega
    have low : 37 ≤ u := Nat.le_of_mul_le_mul_left (by rw [mul_comm p 37]; omega) hp
    have high : u ≤ hi * p ^ e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi * p ^ e)]; omega) hp
    rw [← ht]
    exact combine hp (dvd_mul_of_dvd_left hv _) hvp ds (ih u low high)

private lemma scale {m hi p : ℕ} (h : Covers m hi) (hm : 62775 ∣ m)
    (hp : 0 < p) (hm' : ¬p ∣ m) (hl : 2 * p + 37 ≤ hi) (e : ℕ) :
    Covers (m * p ^ e) (hi * p ^ e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro t lo hu
    by_cases sm : t ≤ hi
    · exact (h t lo sm).lift (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    let u := (t - 37) / p
    let d := (t - 37) % p + 37
    have hd : d < p + 37 := Nat.add_lt_add_right (Nat.mod_lt _ hp) _
    have ld : 37 ≤ d := by unfold d; omega
    have ht : d + p * u = t := by
      unfold d u
      have := Nat.mod_add_div (t - 37) p
      omega
    have high : u ≤ hi * p ^ e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi * p ^ e)]; omega) hp
    have step {w : ℕ} (hw : w ≤ u) (hg : w ≠ 2 ∧ w ≠ 7 ∧ w ≠ 11 ∧ w ≠ 22) :
        Represents (m * p ^ e) w := by
      by_cases low : 37 ≤ w
      · exact ih w low (hw.trans high)
      exact small (dvd_mul_of_dvd_left hm _) (by omega) hg
    by_cases hg : u ≠ 2 ∧ u ≠ 7 ∧ u ≠ 11 ∧ u ≠ 22
    · rw [← ht]
      exact combine hp (dvd_mul_right _ _) hm' (h d ld (by omega)) (step le_rfl hg)
    · have he : d + p + p * (u - 1) = t := by
        rw [Nat.mul_sub, mul_one]
        have : p ≤ p * u := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [← he]
      exact combine hp (dvd_mul_right _ _) hm' (h (d + p) (by omega) (by omega))
        (step (Nat.sub_le _ _) (by omega))

private def Good (m : ℕ) := 62775 ∣ m ∧ ∃ hi, Covers m hi ∧ 3 * hi = m

private lemma Good.mul {m p : ℕ} (h : Good m) (hp : p.Prime) (cp : p.Coprime m)
    (hl : 3 * (2 * p + 37) ≤ m) (e : ℕ) : Good (m * p ^ e) := by
  obtain ⟨hm, hi, h, he⟩ := h
  refine ⟨dvd_mul_of_dvd_left hm _, hi * p ^ e,
    scale h hm hp.pos (hp.coprime_iff_not_dvd.mp cp) (by omega) e, ?_⟩
  rw [← mul_assoc, he]

private def base3 (b c : ℕ) := 81 * 5 ^ b * 31 ^ c

private lemma base3_good {b c : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) : Good (base3 b c) := by
  have h₁ := scale_initial base_cover (by decide : 0 < 5) digits5
    (by decide) (by decide) (by decide) (b - 2)
  have h₂ := scale_initial h₁ (by decide : 0 < 31) digits31
    (dvd_mul_of_dvd_left (by decide) _) (by decide)
    (le_trans (by decide : 37 * 31 + 77 ≤ 20925) (Nat.le_mul_of_pos_right _ (by positivity))) (c - 1)
  have hm : 62775 * 5 ^ (b - 2) * 31 ^ (c - 1) = base3 b c := by
    unfold base3
    have h₅ : 5 ^ b = 5 ^ 2 * 5 ^ (b - 2) := by rw [← pow_add, Nat.add_sub_of_le hb]
    have h₃₁ : 31 ^ c = 31 ^ 1 * 31 ^ (c - 1) := by rw [← pow_add, Nat.add_sub_of_le hc]
    rw [h₅, h₃₁]; ring
  rw [hm] at h₂
  have hd : 62775 ∣ base3 b c := by
    rw [← hm]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  exact ⟨hd, _, h₂, by rw [← hm]; ring⟩

private lemma base3_coprime {p : ℕ} (hp : p.Prime) (hl : 31 < p) (b c : ℕ) :
    p.Coprime (base3 b c) := by
  apply hp.coprime_iff_not_dvd.mpr
  unfold base3
  simp only [hp.dvd_mul]
  rintro ((h | h) | h)
  · have : p ∣ 3 := hp.dvd_of_dvd_pow (show p ∣ 3 ^ 4 from h)
    have := Nat.le_of_dvd (by decide) this; omega
  · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h); omega

private lemma represented_excess {n t : ℕ} (hn : n.Weird) (h : sigma 1 n = 2 * n + t)
    {s : Finset ℕ} (hd : s ⊆ n.properDivisors) (hs : ∑ d ∈ s, d = t) : False := by
  apply hn.2
  refine ⟨hn.1.pos, n.properDivisors \ s, sdiff_subset, ?_⟩
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  have := sum_sdiff (f := fun d => d) hd
  omega

private lemma upper_one {p : ℕ} (hp : p.Prime) (u : ℕ) (pl : u + 1 ≤ p) (e : ℕ) :
    u * sigma 1 (p ^ e) ≤ (u + 1) * p ^ e := by
  have bound : sigma 1 (p ^ e) * (p - 1) ≤ p ^ e * p := by
    rw [sigma_one_apply_prime_pow hp, geom_sum_mul_of_one_le hp.one_le, pow_succ]
    exact Nat.sub_le _ _
  apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt hp.one_lt)
  have coeff : u * p ≤ (u + 1) * (p - 1) := by
    have : p - 1 + 1 = p := by omega
    nlinarith [congrArg (fun x => u * x) this]
  calc
    _ = u * (sigma 1 (p ^ e) * (p - 1)) := by ring
    _ ≤ u * (p ^ e * p) := Nat.mul_le_mul_left _ bound
    _ = u * p * p ^ e := by ring
    _ ≤ (u + 1) * (p - 1) * p ^ e := Nat.mul_le_mul_right _ coeff
    _ = _ := by ring

private lemma deficient_bound {n x : ℕ} (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hx : x ∣ n) (lt : x < n) : sigma 1 x < 2 * x := by
  have hs : ∑ i ∈ x.properDivisors, i < x := hd x (Nat.mem_properDivisors.mpr ⟨hx, lt⟩)
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private def smallmod (M L : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, u, v, a, b =>
    decide (0 < b ∧ b + v * L < M) ||
      smallmod M L fuel v (u % v) b ((a + M - (u / v * b) % M) % M)

private lemma smallmod_sound {M L z : ℕ} (hm : 0 < M) (hz : z ≤ L) (k u v a b : ℕ)
    (hu : M ∣ u * z + a) (hv : M ∣ v * z + b) (hc : smallmod M L k u v a b = true) : False := by
  induction k generalizing u v a b with
  | zero => simp [smallmod] at hc
  | succ k ih =>
    rw [smallmod, Bool.or_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨bp, lt⟩ | h
    · have hl := Nat.le_of_dvd (Nat.add_pos_right _ bp) hv
      exact lt.not_ge (hl.trans (by rw [add_comm]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hz) _))
    refine ih _ _ _ _ hv ?_ h
    let w := (u / v * b) % M
    have wl : w ≤ a + M := (Nat.mod_lt _ hm).le.trans (by omega)
    have hw : M ∣ u % v * z + (a + M - w) := by
      apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hv (u / v))).mpr
      have h₁ := congrArg (fun t => t * z) (Nat.mod_add_div u v)
      have h₂ : w + M * (u / v * b / M) = u / v * b := Nat.mod_add_div _ _
      have h₃ := Nat.sub_add_cancel wl
      have h₄ : u % v * z + (a + M - w) + u / v * (v * z + b) = u * z + a + M * (1 + u / v * b / M) := by
        linarith only [h₁, h₂, h₃]
      rw [h₄]
      exact dvd_add hu (dvd_mul_right _ _)
    rw [Nat.dvd_iff_mod_eq_zero] at hw ⊢
    rw [Nat.add_mod, Nat.mod_mod]
    rw [Nat.add_mod] at hw
    exact hw

private lemma twice {a : ℕ} (o : Odd a) : 2 ∣ a + 1 := by
  obtain ⟨k, h⟩ := o
  omega

private def early (a b : ℕ) := smallmod b (10 ^ 21 / a) 32 b a 0 1

private lemma early_sound {a b z : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : a * z < 10 ^ 21)
    (hd : b ∣ a * z + 1) (h : early a b = true) : False := by
  have hz : z ≤ 10 ^ 21 / a := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact hn.le)
  have hu : b ∣ b * z + 0 := by rw [add_zero]; exact dvd_mul_right _ _
  exact smallmod_sound hb hz _ _ _ _ _ hu hd h

private lemma no_factor {a : ℕ} (ha : a.Prime) (hl : 39 ≤ a) : ¬11 ∣ a := by
  intro h
  exact (by omega : 11 ≠ a) ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) ha).mp h)

private lemma sigma_pe_odd_dvd3 {p e : ℕ} (hp : p.Prime) (hp2 : p % 3 = 2) (hodd : Odd e) :
    3 ∣ sigma 1 (p ^ e) := by
  rw [sigma_one_apply_prime_pow hp]
  obtain ⟨k, rfl⟩ := hodd
  have hpair : ∀ m : ℕ, 3 ∣ p ^ (2 * m) + p ^ (2 * m + 1) := fun m => by
    have : p ^ (2 * m) + p ^ (2 * m + 1) = p ^ (2 * m) * (p + 1) := by ring
    rw [this]
    exact dvd_mul_of_dvd_right (by omega) _
  have ind : ∀ n : ℕ, 3 ∣ ∑ i ∈ range (2 * (n + 1)), p ^ i := by
    intro n
    induction n with
    | zero => simpa [sum_range_succ] using hpair 0
    | succ n ih =>
      rw [show 2 * (n + 1 + 1) = 2 * (n + 1) + 1 + 1 by omega, sum_range_succ, sum_range_succ,
        add_assoc]
      exact dvd_add ih (by simpa [add_assoc] using hpair (n + 1))
  simpa [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] using ind k

private lemma sigma_p2_dvd3 {p : ℕ} (hp : p.Prime) (hp1 : p % 3 = 1) :
    3 ∣ sigma 1 (p ^ 2) := by
  rw [sigma_one_apply_prime_pow hp]
  simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, zero_add]
  have hp2 : p ^ 2 % 3 = 1 := by rw [Nat.pow_mod, hp1]
  omega

private lemma sigma_base3 (b c : ℕ) : sigma 1 (base3 b c) = 121 * sigma 1 (5 ^ b) * sigma 1 (31 ^ c) := by
  have cp : (81 * 5 ^ b).Coprime (31 ^ c) :=
    ((by decide : Nat.Coprime 81 31).mul_left ((by decide : Nat.Coprime 5 31).pow_left b)).pow_right c
  have sq : sigma 1 81 = 121 :=
    (sigma_one_apply_prime_pow (i := 4) (by decide : Nat.Prime 3)).trans (by decide)
  unfold base3
  rw [isMultiplicative_sigma.map_mul_of_coprime cp,
    isMultiplicative_sigma.map_mul_of_coprime ((by decide : Nat.Coprime 81 5).pow_right b), sq]

private lemma sigma_5_4 : sigma 1 (5 ^ 4) = 781 := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
  simp [sum_range_succ]

private lemma sigma_5_6 : sigma 1 (5 ^ 6) = 19531 := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
  simp [sum_range_succ]

private lemma sigma_31_1 : sigma 1 31 = 32 := by
  rw [sigma_prime (by decide : Nat.Prime 31)]

private lemma sigma_83_2 : sigma 1 (83 ^ 2) = 6973 := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 83)]
  simp [sum_range_succ]

private lemma prime_mod3_cases {p : ℕ} (hp : p.Prime) (hl : 5 ≤ p) : p % 3 = 1 ∨ p % 3 = 2 := by
  have : p % 3 ≠ 0 := fun h =>
    (by omega : 3 ≠ p) ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp (Nat.dvd_of_mod_eq_zero h))
  omega

private lemma odd_not_dvd_sigma_even {p e : ℕ} (hp : p.Prime) (ho : Odd p) (he : Odd e) :
    2 ∣ sigma 1 (p ^ e) := by
  rw [sigma_one_apply_prime_pow hp]
  obtain ⟨k, rfl⟩ := he
  have hpair : ∀ m : ℕ, 2 ∣ p ^ (2 * m) + p ^ (2 * m + 1) := fun m => by
    have : p ^ (2 * m) + p ^ (2 * m + 1) = p ^ (2 * m) * (p + 1) := by ring
    rw [this]
    exact dvd_mul_of_dvd_right (twice ho) _
  have ind : ∀ n : ℕ, 2 ∣ ∑ i ∈ range (2 * (n + 1)), p ^ i := by
    intro n
    induction n with
    | zero => simpa [sum_range_succ] using hpair 0
    | succ n ih =>
      rw [show 2 * (n + 1 + 1) = 2 * (n + 1) + 1 + 1 by omega, sum_range_succ, sum_range_succ,
        add_assoc]
      exact dvd_add ih (by simpa [add_assoc] using hpair (n + 1))
  simpa [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] using ind k

-- ============================================================
-- Kernel-verified early_sound screens
-- ============================================================

private lemma screen_p1 :
    (List.range 60).all (fun i =>
      let x := 97 + i
      decide (x % 3 ≠ 1) || decide (10 ^ 21 ≤ 10811424375 * x ^ 5) ||
        decide (¬x.Prime) ||
        early (10811424375 * x) (168692601088 * (x + 1))) = true := by
  decide +kernel

private lemma screen_p2a :
    (List.range 134).all (fun i =>
      let x := 101 + i
      decide (x % 3 ≠ 2) || decide (10 ^ 21 ≤ 1569375 * x ^ 2 * 103 ^ 5) ||
        decide (¬x.Prime) ||
        early (1569375 * x ^ 2) (48384512 * (1 + x + x ^ 2))) = true := by
  decide +kernel

private lemma screen_p2c :
    (List.range 70).all (fun i =>
      let x := 103 + i
      decide (x % 3 ≠ 1) || decide (10 ^ 21 ≤ 39234375 * x ^ 6) ||
        decide (¬x.Prime) ||
        early (39234375 * x) (1209984512 * (x + 1)) ||
        (List.range 90).all (fun j =>
          let y := x + 2 + j
          decide (y % 3 ≠ 1) || decide (10 ^ 21 ≤ 39234375 * x * y ^ 5) ||
            decide (¬y.Prime) ||
            early (39234375 * x * y) (604992256 * (x + 1) * (y + 1)))) = true := by
  decide +kernel

private def p2b_fail_x : List ℕ :=
  [103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271, 277, 283]

private lemma screen_p2b_x :
    (List.range 198).all (fun i =>
      let x := 103 + i
      decide (x % 3 ≠ 1) || decide (10 ^ 21 ≤ 1569375 * x ^ 6) ||
        decide (¬x.Prime) ||
        early (1569375 * x) (48384512 * (x + 1)) ||
        decide (x ∈ p2b_fail_x)) = true := by
  decide +kernel

private lemma screen_p2b_xy :
    p2b_fail_x.all (fun x =>
      (List.range 260).all (fun j =>
        let y := x + 2 + j
        decide (y % 3 ≠ 1) || decide (10 ^ 21 ≤ 1569375 * x * y ^ 5) ||
          decide (¬y.Prime) ||
          early (1569375 * x * y) (24192256 * (x + 1) * (y + 1)) ||
          decide (x = 163 ∧ y = 241))) = true := by
  decide +kernel

private lemma screen_p2b_xyz :
    (List.range 120).all (fun k =>
      let z := 241 + 2 + k
      decide (z % 3 ≠ 1) || decide (10 ^ 21 ≤ 1569375 * 163 * 241 * z ^ 4) ||
        decide (¬z.Prime) ||
        early (1569375 * 163 * 241 * z) (12096128 * (163 + 1) * (241 + 1) * (z + 1))) = true := by
  decide +kernel

private lemma p2b_l3_finish {x2 x3 x4 x5 : ℕ}
    (hp2 : x2.Prime) (hm2 : x2 % 3 = 1) (h23 : x2 < x3) (h34 : x3 < x4) (h45 : x4 < x5)
    (h12 : 241 < x2) (oo3 : Odd x3) (oo4 : Odd x4) (oo5 : Odd x5)
    (hn : 1569375 * 163 * 241 * x2 * x3 * x4 * x5 < 10 ^ 21)
    (eq : 3024032 * (163 + 1) * (241 + 1) * (x2 + 1) * (x3 + 1) * (x4 + 1) * (x5 + 1) =
      2 * (1569375 * 163 * 241 * x2 * x3 * x4 * x5) + 2) : False := by
  have h2u : x2 < 241 + 2 + 120 := by
    by_contra! hge
    have big : 1569375 * 163 * 241 * 363 ^ 4 ≤ 1569375 * 163 * 241 * x2 * x3 * x4 * x5 := by
      calc 1569375 * 163 * 241 * 363 ^ 4
          = 1569375 * 163 * 241 * 363 * 363 * 363 * 363 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hge)
            (by omega)) (by omega)) (by omega)
    exact (by decide : ¬1569375 * 163 * 241 * 363 ^ 4 < 10 ^ 21) (lt_of_le_of_lt big hn)
  have hc2 := List.all_eq_true.mp screen_p2b_xyz (x2 - (241 + 2)) (List.mem_range.mpr (by omega))
  rw [show 241 + 2 + (x2 - (241 + 2)) = x2 by omega] at hc2
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hc2
  rcases hc2 with ((hnm | hbig) | hnp) | hearly2
  · exact hnm hm2
  · have : 1569375 * 163 * 241 * x2 ^ 4 ≤ 1569375 * 163 * 241 * x2 * x3 * x4 * x5 := by
      calc 1569375 * 163 * 241 * x2 ^ 4
          = 1569375 * 163 * 241 * x2 * x2 * x2 * x2 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_refl _))
            (by omega)) (by omega)) (by omega)
    omega
  · exact hnp hp2
  · have hdvd : 2 * (12096128 * (163 + 1) * (241 + 1) * (x2 + 1)) ∣
        2 * (1569375 * 163 * 241 * x2 * (x3 * x4 * x5) + 1) := by
      have heq' : 2 * (1569375 * 163 * 241 * x2 * (x3 * x4 * x5) + 1) =
          3024032 * (163 + 1) * (241 + 1) * (x2 + 1) * (x3 + 1) * (x4 + 1) * (x5 + 1) := by
        linarith only [eq]
      rw [heq']
      have h8 := Nat.mul_dvd_mul (Nat.mul_dvd_mul (twice oo3) (twice oo4)) (twice oo5)
      have hcoeff : 3024032 * (163 + 1) * (241 + 1) * (x2 + 1) * (2 * 2 * 2) =
          2 * (12096128 * (163 + 1) * (241 + 1) * (x2 + 1)) := by ring
      have hprod : 3024032 * (163 + 1) * (241 + 1) * (x2 + 1) * ((x3 + 1) * (x4 + 1) * (x5 + 1)) =
          3024032 * (163 + 1) * (241 + 1) * (x2 + 1) * (x3 + 1) * (x4 + 1) * (x5 + 1) := by ring
      rw [← hcoeff, ← hprod]
      exact Nat.mul_dvd_mul_left _ h8
    exact early_sound (Nat.mul_pos (by decide) hp2.pos) (Nat.mul_pos (by decide) (Nat.succ_pos _))
      (by simpa only [← mul_assoc] using hn)
      (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdvd) hearly2

private lemma p2b_finish {x0 x1 x2 x3 x4 x5 : ℕ}
    (hp0 : x0.Prime) (hp1 : x1.Prime) (hp2 : x2.Prime)
    (hm0 : x0 % 3 = 1) (hm1 : x1 % 3 = 1) (hm2 : x2 % 3 = 1)
    (h0l : 103 ≤ x0) (h01 : x0 < x1) (h12 : x1 < x2) (h23 : x2 < x3) (h34 : x3 < x4) (h45 : x4 < x5)
    (oo1 : Odd x1) (oo2 : Odd x2) (oo3 : Odd x3) (oo4 : Odd x4) (oo5 : Odd x5)
    (hn : 1569375 * x0 * x1 * x2 * x3 * x4 * x5 < 10 ^ 21)
    (eq : 3024032 * (x0 + 1) * (x1 + 1) * (x2 + 1) * (x3 + 1) * (x4 + 1) * (x5 + 1) =
      2 * (1569375 * x0 * x1 * x2 * x3 * x4 * x5) + 2) : False := by
  have h0u : x0 < 301 := by
    by_contra! hge
    have big : 1569375 * 301 ^ 6 ≤ 1569375 * x0 * x1 * x2 * x3 * x4 * x5 := by
      calc 1569375 * 301 ^ 6
          = 1569375 * 301 * 301 * 301 * 301 * 301 * 301 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_left _ hge) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
    exact (by decide : ¬1569375 * 301 ^ 6 < 10 ^ 21) (lt_of_le_of_lt big hn)
  have hc0 := List.all_eq_true.mp screen_p2b_x (x0 - 103) (List.mem_range.mpr (by omega))
  rw [show 103 + (x0 - 103) = x0 by omega] at hc0
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hc0
  rcases hc0 with (((hnm | hbig) | hnp) | hearly0) | hx_mem
  · exact hnm hm0
  · have : 1569375 * x0 ^ 6 ≤ 1569375 * x0 * x1 * x2 * x3 * x4 * x5 := by
      calc 1569375 * x0 ^ 6
          = 1569375 * x0 * x0 * x0 * x0 * x0 * x0 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_left _ (le_refl _)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · exact hnp hp0
  · have hdvd : 2 * (48384512 * (x0 + 1)) ∣ 2 * (1569375 * x0 * (x1 * x2 * x3 * x4 * x5) + 1) := by
      have heq' : 2 * (1569375 * x0 * (x1 * x2 * x3 * x4 * x5) + 1) =
          3024032 * (x0 + 1) * (x1 + 1) * (x2 + 1) * (x3 + 1) * (x4 + 1) * (x5 + 1) := by
        linarith only [eq]
      rw [heq']
      have h32 := Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
        (twice oo1) (twice oo2)) (twice oo3)) (twice oo4)) (twice oo5)
      have hcoeff : 3024032 * (x0 + 1) * (2 * 2 * 2 * 2 * 2) = 2 * (48384512 * (x0 + 1)) := by ring
      have hprod : 3024032 * (x0 + 1) * ((x1 + 1) * (x2 + 1) * (x3 + 1) * (x4 + 1) * (x5 + 1)) =
          3024032 * (x0 + 1) * (x1 + 1) * (x2 + 1) * (x3 + 1) * (x4 + 1) * (x5 + 1) := by ring
      rw [← hcoeff, ← hprod]
      exact Nat.mul_dvd_mul_left _ h32
    exact early_sound (Nat.mul_pos (by decide) hp0.pos) (Nat.mul_pos (by decide) (Nat.succ_pos _))
      (by simpa only [← mul_assoc] using hn)
      (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdvd) hearly0
  · have h1u : x1 < x0 + 2 + 260 := by
      by_contra! hge
      have big : 1569375 * 103 * 365 ^ 5 ≤ 1569375 * x0 * x1 * x2 * x3 * x4 * x5 := by
        calc 1569375 * 103 * 365 ^ 5
            = 1569375 * 103 * 365 * 365 * 365 * 365 * 365 := by ring
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul_left _ h0l) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
      exact (by decide : ¬1569375 * 103 * 365 ^ 5 < 10 ^ 21) (lt_of_le_of_lt big hn)
    have hall1 := List.all_eq_true.mp screen_p2b_xy x0 hx_mem
    have hc1 := List.all_eq_true.mp hall1 (x1 - (x0 + 2)) (List.mem_range.mpr (by omega))
    rw [show x0 + 2 + (x1 - (x0 + 2)) = x1 by omega] at hc1
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hc1
    rcases hc1 with (((hnm | hbig) | hnp) | hearly1) | ⟨hx0e, hx1e⟩
    · exact hnm hm1
    · have : 1569375 * x0 * x1 ^ 5 ≤ 1569375 * x0 * x1 * x2 * x3 * x4 * x5 := by
        calc 1569375 * x0 * x1 ^ 5
            = 1569375 * x0 * x1 * x1 * x1 * x1 * x1 := by ring
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul_left _ (le_refl _)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
      omega
    · exact hnp hp1
    · have hdvd : 2 * (24192256 * (x0 + 1) * (x1 + 1)) ∣ 2 * (1569375 * x0 * x1 * (x2 * x3 * x4 * x5) + 1) := by
        have heq' : 2 * (1569375 * x0 * x1 * (x2 * x3 * x4 * x5) + 1) =
            3024032 * (x0 + 1) * (x1 + 1) * (x2 + 1) * (x3 + 1) * (x4 + 1) * (x5 + 1) := by
          linarith only [eq]
        rw [heq']
        have h16 := Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
          (twice oo2) (twice oo3)) (twice oo4)) (twice oo5)
        have hcoeff : 3024032 * (x0 + 1) * (x1 + 1) * (2 * 2 * 2 * 2) =
            2 * (24192256 * (x0 + 1) * (x1 + 1)) := by ring
        have hprod : 3024032 * (x0 + 1) * (x1 + 1) * ((x2 + 1) * (x3 + 1) * (x4 + 1) * (x5 + 1)) =
            3024032 * (x0 + 1) * (x1 + 1) * (x2 + 1) * (x3 + 1) * (x4 + 1) * (x5 + 1) := by ring
        rw [← hcoeff, ← hprod]
        exact Nat.mul_dvd_mul_left _ h16
      exact early_sound (Nat.mul_pos (Nat.mul_pos (by decide) hp0.pos) hp1.pos)
        (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _))
        (by simpa only [← mul_assoc] using hn)
        (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdvd) hearly1
    · rw [hx0e] at hn eq
      rw [hx1e] at hn eq h12
      exact p2b_l3_finish hp2 hm2 h23 h34 h45 h12 oo3 oo4 oo5 hn eq

private lemma p2a_one_sq {b x y1 y2 y3 y4 y5 e f1 f2 f3 f4 f5 : ℕ}
    (hb : b = 4 ∨ b = 6)
    (he2 : 2 ≤ e) (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4) (hf5 : 0 < f5)
    (hx : x.Prime) (hxl : 101 ≤ x)
    (hy1 : y1.Prime) (hy2 : y2.Prime) (hy3 : y3.Prime) (hy4 : y4.Prime) (hy5 : y5.Prime)
    (oy1 : Odd y1) (oy2 : Odd y2) (oy3 : Odd y3) (oy4 : Odd y4) (oy5 : Odd y5)
    (ly1 : 101 ≤ y1) (ly2 : 101 ≤ y2) (ly3 : 101 ≤ y3) (ly4 : 101 ≤ y4) (ly5 : 101 ≤ y5)
    (hn : base3 b 1 * x ^ e * y1 ^ f1 * y2 ^ f2 * y3 ^ f3 * y4 ^ f4 * y5 ^ f5 < 10 ^ 21)
    (eq : 121 * sigma 1 (5 ^ b) * sigma 1 31 * sigma 1 (x ^ e) *
      sigma 1 (y1 ^ f1) * sigma 1 (y2 ^ f2) * sigma 1 (y3 ^ f3) * sigma 1 (y4 ^ f4) * sigma 1 (y5 ^ f5) =
      2 * (base3 b 1 * x ^ e * y1 ^ f1 * y2 ^ f2 * y3 ^ f3 * y4 ^ f4 * y5 ^ f5) + 2)
    (n3 : ¬3 ∣ (121 * sigma 1 (5 ^ b) * sigma 1 31 * sigma 1 (x ^ e) *
      sigma 1 (y1 ^ f1) * sigma 1 (y2 ^ f2) * sigma 1 (y3 ^ f3) * sigma 1 (y4 ^ f4) * sigma 1 (y5 ^ f5))) :
    False := by
  have h101_5 : (101 : ℕ) ^ 5 = 101 * 101 * 101 * 101 * 101 := by decide
  have h101_4 : (101 : ℕ) ^ 4 = 101 * 101 * 101 * 101 := by decide
  have p1 := ly1.trans (Nat.le_self_pow hf1.ne' y1)
  have p2 := ly2.trans (Nat.le_self_pow hf2.ne' y2)
  have p3 := ly3.trans (Nat.le_self_pow hf3.ne' y3)
  have p4 := ly4.trans (Nat.le_self_pow hf4.ne' y4)
  have p5 := ly5.trans (Nat.le_self_pow hf5.ne' y5)
  have px2 : 101 ^ 2 ≤ x ^ e :=
    (Nat.pow_le_pow_left hxl 2).trans (Nat.pow_le_pow_right (by linarith) he2)
  have big_bound (h1 : base3 6 1 * x ^ e * y1 ^ f1 * y2 ^ f2 * y3 ^ f3 * y4 ^ f4 * y5 ^ f5 < 10 ^ 21) : False := by
    have big : base3 6 1 * 101 ^ 2 * 101 ^ 5 ≤
        base3 6 1 * x ^ e * y1 ^ f1 * y2 ^ f2 * y3 ^ f3 * y4 ^ f4 * y5 ^ f5 := by
      rw [h101_5]
      calc base3 6 1 * 101 ^ 2 * (101 * 101 * 101 * 101 * 101)
          = base3 6 1 * 101 ^ 2 * 101 * 101 * 101 * 101 * 101 := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_left (base3 6 1) px2) p1) p2) p3) p4) p5
    exact (by decide : ¬base3 6 1 * 101 ^ 2 * 101 ^ 5 < 10 ^ 21) (lt_of_le_of_lt big h1)
  have hb4 : b = 4 := by
    rcases hb with rfl | rfl
    · rfl
    · exact (big_bound hn).elim
  subst hb4
  have he_eq2 : e = 2 := by
    by_contra! hne
    have he3 : 3 ≤ e := by omega
    have px3 : 101 ^ 3 ≤ x ^ e :=
      (Nat.pow_le_pow_left hxl 3).trans (Nat.pow_le_pow_right (by linarith) he3)
    have big : base3 4 1 * 101 ^ 3 * 101 ^ 5 ≤
        base3 4 1 * x ^ e * y1 ^ f1 * y2 ^ f2 * y3 ^ f3 * y4 ^ f4 * y5 ^ f5 := by
      rw [h101_5]
      calc base3 4 1 * 101 ^ 3 * (101 * 101 * 101 * 101 * 101)
          = base3 4 1 * 101 ^ 3 * 101 * 101 * 101 * 101 * 101 := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_left (base3 4 1) px3) p1) p2) p3) p4) p5
    exact (by decide : ¬base3 4 1 * 101 ^ 3 * 101 ^ 5 < 10 ^ 21) (lt_of_le_of_lt big hn)
  have no_other_sq {z g : ℕ} (hz : 101 ≤ z) (hg2 : 2 ≤ g)
      (hbd : base3 4 1 * x ^ e * z ^ g * 101 ^ 4 < 10 ^ 21) : False := by
    have pz2 : 101 ^ 2 ≤ z ^ g :=
      (Nat.pow_le_pow_left hz 2).trans (Nat.pow_le_pow_right (by linarith) hg2)
    have big : base3 4 1 * 101 ^ 2 * 101 ^ 2 * 101 ^ 4 ≤ base3 4 1 * x ^ e * z ^ g * 101 ^ 4 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ px2) pz2)
    exact (by decide : ¬base3 4 1 * 101 ^ 2 * 101 ^ 2 * 101 ^ 4 < 10 ^ 21) (lt_of_le_of_lt big hbd)
  have hf1_1 : f1 = 1 := by
    by_contra! hne
    apply no_other_sq (g := f1) ly1 (by omega)
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left
      (base3 4 1 * x ^ e * y1 ^ f1) p2) p3) p4) p5
    rw [h101_4]
    exact lt_of_le_of_lt (by simpa only [← mul_assoc] using h) hn
  have hf2_1 : f2 = 1 := by
    by_contra! hne
    apply no_other_sq (g := f2) ly2 (by omega)
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right (y2 ^ f2)
      (Nat.mul_le_mul_left (base3 4 1 * x ^ e) p1)) p3) p4) p5
    have heq_l : base3 4 1 * x ^ e * y2 ^ f2 * 101 ^ 4 =
        base3 4 1 * x ^ e * 101 * y2 ^ f2 * 101 * 101 * 101 := by rw [h101_4]; ring
    exact lt_of_le_of_lt (heq_l.symm ▸ h) hn
  have hf3_1 : f3 = 1 := by
    by_contra! hne
    apply no_other_sq (g := f3) ly3 (by omega)
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right (y3 ^ f3)
      (Nat.mul_le_mul (Nat.mul_le_mul_left (base3 4 1 * x ^ e) p1) p2)) p4) p5
    have heq_l : base3 4 1 * x ^ e * y3 ^ f3 * 101 ^ 4 =
        base3 4 1 * x ^ e * 101 * 101 * y3 ^ f3 * 101 * 101 := by rw [h101_4]; ring
    exact lt_of_le_of_lt (heq_l.symm ▸ h) hn
  have hf4_1 : f4 = 1 := by
    by_contra! hne
    apply no_other_sq (g := f4) ly4 (by omega)
    have h := Nat.mul_le_mul (Nat.mul_le_mul_right (y4 ^ f4)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (base3 4 1 * x ^ e) p1) p2) p3)) p5
    have heq_l : base3 4 1 * x ^ e * y4 ^ f4 * 101 ^ 4 =
        base3 4 1 * x ^ e * 101 * 101 * 101 * y4 ^ f4 * 101 := by rw [h101_4]; ring
    exact lt_of_le_of_lt (heq_l.symm ▸ h) hn
  have hf5_1 : f5 = 1 := by
    by_contra! hne
    apply no_other_sq (g := f5) ly5 (by omega)
    have h := Nat.mul_le_mul_right (y5 ^ f5)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (base3 4 1 * x ^ e) p1) p2) p3) p4)
    have heq_l : base3 4 1 * x ^ e * y5 ^ f5 * 101 ^ 4 =
        base3 4 1 * x ^ e * 101 * 101 * 101 * 101 * y5 ^ f5 := by rw [h101_4]; ring
    exact lt_of_le_of_lt (heq_l.symm ▸ h) hn
  subst he_eq2 hf1_1 hf2_1 hf3_1 hf4_1 hf5_1
  simp only [pow_one] at hn eq n3
  have hx2 : x % 3 = 2 := by
    rcases prime_mod3_cases hx (by omega) with h | h
    · exfalso; apply n3
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (sigma_p2_dvd3 hx h) _) _) _) _) _) _
    · exact h
  have hy1m : y1 % 3 = 1 := by
    rcases prime_mod3_cases hy1 (by omega) with h | h
    · exact h
    · exfalso; apply n3
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (by rw [sigma_prime hy1]; omega) _) _) _) _) _
  have hy2m : y2 % 3 = 1 := by
    rcases prime_mod3_cases hy2 (by omega) with h | h
    · exact h
    · exfalso; apply n3
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (by rw [sigma_prime hy2]; omega) _) _) _) _
  have hy3m : y3 % 3 = 1 := by
    rcases prime_mod3_cases hy3 (by omega) with h | h
    · exact h
    · exfalso; apply n3
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (by rw [sigma_prime hy3]; omega) _) _) _
  have hy4m : y4 % 3 = 1 := by
    rcases prime_mod3_cases hy4 (by omega) with h | h
    · exact h
    · exfalso; apply n3
      exact dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (by rw [sigma_prime hy4]; omega) _) _
  have hy5m : y5 % 3 = 1 := by
    rcases prime_mod3_cases hy5 (by omega) with h | h
    · exact h
    · exfalso; apply n3
      exact dvd_mul_of_dvd_right (by rw [sigma_prime hy5]; omega) _
  have ly1' : 103 ≤ y1 := by omega
  have ly2' : 103 ≤ y2 := by omega
  have ly3' : 103 ≤ y3 := by omega
  have ly4' : 103 ≤ y4 := by omega
  have ly5' : 103 ≤ y5 := by omega
  have hba : base3 4 1 = 1569375 := by decide +kernel
  have hsig : 121 * sigma 1 (5 ^ 4) * sigma 1 31 = 3024032 := by rw [sigma_5_4, sigma_31_1]
  have hsx : sigma 1 (x ^ 2) = 1 + x + x ^ 2 := by
    rw [sigma_one_apply_prime_pow hx]
    simp [sum_range_succ]
  rw [hba] at hn eq
  rw [hsig, hsx, sigma_prime hy1, sigma_prime hy2, sigma_prime hy3, sigma_prime hy4, sigma_prime hy5] at eq
  have hxu : x < 235 := by
    by_contra! hge
    have big : 1569375 * 235 ^ 2 * 103 ^ 5 ≤ 1569375 * x ^ 2 * y1 * y2 * y3 * y4 * y5 := by
      calc 1569375 * 235 ^ 2 * 103 ^ 5
          = 1569375 * 235 ^ 2 * 103 * 103 * 103 * 103 * 103 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hge 2)) ly1') ly2') ly3') ly4') ly5'
    exact (by decide : ¬1569375 * 235 ^ 2 * 103 ^ 5 < 10 ^ 21) (lt_of_le_of_lt big hn)
  have hchk := List.all_eq_true.mp screen_p2a (x - 101) (List.mem_range.mpr (by omega))
  rw [show 101 + (x - 101) = x by omega] at hchk
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ((hnm | hbig) | hnp) | hearly
  · exact hnm hx2
  · have : 1569375 * x ^ 2 * 103 ^ 5 ≤ 1569375 * x ^ 2 * y1 * y2 * y3 * y4 * y5 := by
      calc 1569375 * x ^ 2 * 103 ^ 5
          = 1569375 * x ^ 2 * 103 * 103 * 103 * 103 * 103 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_left _ (le_refl _)) ly1') ly2') ly3') ly4') ly5'
    omega
  · exact hnp hx
  · have hdvd : 2 * (48384512 * (1 + x + x ^ 2)) ∣
        2 * (1569375 * x ^ 2 * (y1 * y2 * y3 * y4 * y5) + 1) := by
      have heq' : 2 * (1569375 * x ^ 2 * (y1 * y2 * y3 * y4 * y5) + 1) =
          3024032 * (1 + x + x ^ 2) * (y1 + 1) * (y2 + 1) * (y3 + 1) * (y4 + 1) * (y5 + 1) := by
        linarith only [eq]
      rw [heq']
      have h32 := Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
        (twice oy1) (twice oy2)) (twice oy3)) (twice oy4)) (twice oy5)
      have hcoeff : 3024032 * (1 + x + x ^ 2) * (2 * 2 * 2 * 2 * 2) =
          2 * (48384512 * (1 + x + x ^ 2)) := by ring
      have hprod : 3024032 * (1 + x + x ^ 2) * ((y1 + 1) * (y2 + 1) * (y3 + 1) * (y4 + 1) * (y5 + 1)) =
          3024032 * (1 + x + x ^ 2) * (y1 + 1) * (y2 + 1) * (y3 + 1) * (y4 + 1) * (y5 + 1) := by ring
      rw [← hcoeff, ← hprod]
      exact Nat.mul_dvd_mul_left _ h32
    exact early_sound (Nat.mul_pos (by decide) (Nat.pow_pos hx.pos))
      (Nat.mul_pos (by decide) (by omega))
      (by simpa only [← mul_assoc] using hn)
      (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdvd) hearly

private lemma p2c_finish {x0 x1 x2 x3 x4 x5 : ℕ}
    (hp0 : x0.Prime) (hp1 : x1.Prime)
    (hm0 : x0 % 3 = 1) (hm1 : x1 % 3 = 1)
    (h0l : 103 ≤ x0) (h01 : x0 < x1) (h12 : x1 < x2) (h23 : x2 < x3) (h34 : x3 < x4) (h45 : x4 < x5)
    (oo1 : Odd x1) (oo2 : Odd x2) (oo3 : Odd x3) (oo4 : Odd x4) (oo5 : Odd x5)
    (hn : 39234375 * x0 * x1 * x2 * x3 * x4 * x5 < 10 ^ 21)
    (eq : 75624032 * (x0 + 1) * (x1 + 1) * (x2 + 1) * (x3 + 1) * (x4 + 1) * (x5 + 1) =
      2 * (39234375 * x0 * x1 * x2 * x3 * x4 * x5) + 2) : False := by
  have h0u : x0 < 173 := by
    by_contra! hge
    have big : 39234375 * 173 ^ 6 ≤ 39234375 * x0 * x1 * x2 * x3 * x4 * x5 := by
      calc 39234375 * 173 ^ 6
          = 39234375 * 173 * 173 * 173 * 173 * 173 * 173 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_left _ hge) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
    exact (by decide : ¬39234375 * 173 ^ 6 < 10 ^ 21) (lt_of_le_of_lt big hn)
  have hc0 := List.all_eq_true.mp screen_p2c (x0 - 103) (List.mem_range.mpr (by omega))
  rw [show 103 + (x0 - 103) = x0 by omega] at hc0
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hc0
  rcases hc0 with (((hnm | hbig) | hnp) | hearly0) | hall1
  · exact hnm hm0
  · have : 39234375 * x0 ^ 6 ≤ 39234375 * x0 * x1 * x2 * x3 * x4 * x5 := by
      calc 39234375 * x0 ^ 6
          = 39234375 * x0 * x0 * x0 * x0 * x0 * x0 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_left _ (le_refl _)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · exact hnp hp0
  · have hdvd : 2 * (1209984512 * (x0 + 1)) ∣ 2 * (39234375 * x0 * (x1 * x2 * x3 * x4 * x5) + 1) := by
      have heq' : 2 * (39234375 * x0 * (x1 * x2 * x3 * x4 * x5) + 1) =
          75624032 * (x0 + 1) * (x1 + 1) * (x2 + 1) * (x3 + 1) * (x4 + 1) * (x5 + 1) := by
        linarith only [eq]
      rw [heq']
      have h32 := Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
        (twice oo1) (twice oo2)) (twice oo3)) (twice oo4)) (twice oo5)
      have hcoeff : 75624032 * (x0 + 1) * (2 * 2 * 2 * 2 * 2) = 2 * (1209984512 * (x0 + 1)) := by ring
      have hprod : 75624032 * (x0 + 1) * ((x1 + 1) * (x2 + 1) * (x3 + 1) * (x4 + 1) * (x5 + 1)) =
          75624032 * (x0 + 1) * (x1 + 1) * (x2 + 1) * (x3 + 1) * (x4 + 1) * (x5 + 1) := by ring
      rw [← hcoeff, ← hprod]
      exact Nat.mul_dvd_mul_left _ h32
    exact early_sound (Nat.mul_pos (by decide) hp0.pos) (Nat.mul_pos (by decide) (Nat.succ_pos _))
      (by simpa only [← mul_assoc] using hn)
      (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdvd) hearly0
  · have h1u : x1 < x0 + 2 + 90 := by
      by_contra! hge
      have big : 39234375 * 103 * 195 ^ 5 ≤ 39234375 * x0 * x1 * x2 * x3 * x4 * x5 := by
        calc 39234375 * 103 * 195 ^ 5
            = 39234375 * 103 * 195 * 195 * 195 * 195 * 195 := by ring
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul_left _ h0l) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
      exact (by decide : ¬39234375 * 103 * 195 ^ 5 < 10 ^ 21) (lt_of_le_of_lt big hn)
    have hc1 := List.all_eq_true.mp hall1 (x1 - (x0 + 2)) (List.mem_range.mpr (by omega))
    rw [show x0 + 2 + (x1 - (x0 + 2)) = x1 by omega] at hc1
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hc1
    rcases hc1 with ((hnm | hbig) | hnp) | hearly1
    · exact hnm hm1
    · have : 39234375 * x0 * x1 ^ 5 ≤ 39234375 * x0 * x1 * x2 * x3 * x4 * x5 := by
        calc 39234375 * x0 * x1 ^ 5
            = 39234375 * x0 * x1 * x1 * x1 * x1 * x1 := by ring
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul_left _ (le_refl _)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
      omega
    · exact hnp hp1
    · have hdvd : 2 * (604992256 * (x0 + 1) * (x1 + 1)) ∣ 2 * (39234375 * x0 * x1 * (x2 * x3 * x4 * x5) + 1) := by
        have heq' : 2 * (39234375 * x0 * x1 * (x2 * x3 * x4 * x5) + 1) =
            75624032 * (x0 + 1) * (x1 + 1) * (x2 + 1) * (x3 + 1) * (x4 + 1) * (x5 + 1) := by
          linarith only [eq]
        rw [heq']
        have h16 := Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
          (twice oo2) (twice oo3)) (twice oo4)) (twice oo5)
        have hcoeff : 75624032 * (x0 + 1) * (x1 + 1) * (2 * 2 * 2 * 2) =
            2 * (604992256 * (x0 + 1) * (x1 + 1)) := by ring
        have hprod : 75624032 * (x0 + 1) * (x1 + 1) * ((x2 + 1) * (x3 + 1) * (x4 + 1) * (x5 + 1)) =
            75624032 * (x0 + 1) * (x1 + 1) * (x2 + 1) * (x3 + 1) * (x4 + 1) * (x5 + 1) := by ring
        rw [← hcoeff, ← hprod]
        exact Nat.mul_dvd_mul_left _ h16
      exact early_sound (Nat.mul_pos (Nat.mul_pos (by decide) hp0.pos) hp1.pos)
        (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _))
        (by simpa only [← mul_assoc] using hn)
        (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdvd) hearly1

private lemma p1_finish {x p q r s : ℕ}
    (hx : x.Prime) (hx1 : x % 3 = 1) (x97 : 97 ≤ x)
    (xp : x < p) (pq : p < q) (qr : q < r) (rs : r < s)
    (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (hn : 10811424375 * x * p * q * r * s < 10 ^ 21)
    (eq : 21086575136 * (x + 1) * (p + 1) * (q + 1) * (r + 1) * (s + 1) =
      2 * (10811424375 * x * p * q * r * s) + 2) : False := by
  have xu : x < 157 := by
    by_contra! hge
    have big : 10811424375 * 157 ^ 5 ≤ 10811424375 * x * p * q * r * s := by
      calc 10811424375 * 157 ^ 5
          = 10811424375 * 157 * 157 * 157 * 157 * 157 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_left _ hge) (by omega)) (by omega)) (by omega)) (by omega)
    exact (by decide : ¬10811424375 * 157 ^ 5 < 10 ^ 21) (lt_of_le_of_lt big hn)
  have hc := List.all_eq_true.mp screen_p1 (x - 97) (List.mem_range.mpr (by omega))
  rw [show 97 + (x - 97) = x by omega] at hc
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with ((hnm | hbd) | hnp) | hearly
  · exact hnm hx1
  · have : 10811424375 * x ^ 5 ≤ 10811424375 * x * p * q * r * s := by
      calc 10811424375 * x ^ 5
          = 10811424375 * x * x * x * x * x := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_left _ (le_refl x)) (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · exact hnp hx
  · have hdvd : 2 * (168692601088 * (x + 1)) ∣ 2 * (10811424375 * x * (p * q * r * s) + 1) := by
      have heq' : 2 * (10811424375 * x * (p * q * r * s) + 1) =
          21086575136 * (x + 1) * (p + 1) * (q + 1) * (r + 1) * (s + 1) := by
        linarith only [eq]
      rw [heq']
      have h16 := Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (twice op) (twice oq)) (twice or')) (twice os)
      have hcoeff : 21086575136 * (x + 1) * (2 * 2 * 2 * 2) = 2 * (168692601088 * (x + 1)) := by ring
      have hprod : 21086575136 * (x + 1) * ((p + 1) * (q + 1) * (r + 1) * (s + 1)) =
          21086575136 * (x + 1) * (p + 1) * (q + 1) * (r + 1) * (s + 1) := by ring
      rw [← hcoeff, ← hprod]
      exact Nat.mul_dvd_mul_left _ h16
    exact early_sound (Nat.mul_pos (by decide) hx.pos) (Nat.mul_pos (by decide) (Nat.succ_pos _))
      (by simpa only [← mul_assoc] using hn)
      (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdvd) hearly

-- ============================================================
-- Part 1: [(3,4,true),(5,2,false),(31,1,false),(83,1,false)] 85 5 (10^21)
-- ============================================================

private lemma part1_core {b c d x p q r s f i j k l : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (xl : 89 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (rs : r < s)
    (hn : base3 b c * 83 ^ d * x ^ f * p ^ i * q ^ j * r ^ k * s ^ l < 10 ^ 21)
    (hw : (base3 b c * 83 ^ d * x ^ f * p ^ i * q ^ j * r ^ k * s ^ l).Weird)
    (hdef : ∀ u ∈ (base3 b c * 83 ^ d * x ^ f * p ^ i * q ^ j * r ^ k * s ^ l).properDivisors,
      u.Deficient) : False := by
  have h83 : Nat.Prime 83 := by decide
  have c83 := base3_coprime h83 (by decide) b c
  have cx := (base3_coprime hx (by omega) b c).mul_right
    (((Nat.coprime_primes hx h83).mpr (by omega)).pow_right d)
  have cp := ((base3_coprime hp (by omega) b c).mul_right
    (((Nat.coprime_primes hp h83).mpr (by omega)).pow_right d)).mul_right
    (((Nat.coprime_primes hp hx).mpr xp.ne').pow_right f)
  have cq := (((base3_coprime hq (by omega) b c).mul_right
    (((Nat.coprime_primes hq h83).mpr (by omega)).pow_right d)).mul_right
    (((Nat.coprime_primes hq hx).mpr (by omega)).pow_right f)).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := ((((base3_coprime hr (by omega) b c).mul_right
    (((Nat.coprime_primes hr h83).mpr (by omega)).pow_right d)).mul_right
    (((Nat.coprime_primes hr hx).mpr (by omega)).pow_right f)).mul_right
    (((Nat.coprime_primes hr hp).mpr (by omega)).pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  have cs := (((((base3_coprime hs (by omega) b c).mul_right
    (((Nat.coprime_primes hs h83).mpr (by omega)).pow_right d)).mul_right
    (((Nat.coprime_primes hs hx).mpr (by omega)).pow_right f)).mul_right
    (((Nat.coprime_primes hs hp).mpr (by omega)).pow_right i)).mul_right
    (((Nat.coprime_primes hs hq).mpr (by omega)).pow_right j)).mul_right
    (((Nat.coprime_primes hs hr).mpr rs.ne').pow_right k)
  let m := base3 b c * 83 ^ d * x ^ f * p ^ i * q ^ j * r ^ k
  have lbase : 62775 ≤ base3 b c := Nat.mul_le_mul (Nat.mul_le_mul_left 81
    (Nat.pow_le_pow_right (by decide : 0 < 5) hb)) (Nat.pow_le_pow_right (by decide : 0 < 31) hc)
  have l83 := (show 83 ≤ 83 ^ d by exact (show 83 = 83 ^ 1 by decide) ▸ Nat.pow_le_pow_right (by decide) hd)
  have lx := (show 89 ≤ x by omega).trans (Nat.le_self_pow hf.ne' x)
  have lp := (show 89 ≤ p by omega).trans (Nat.le_self_pow hi.ne' p)
  have lq := (show 89 ≤ q by omega).trans (Nat.le_self_pow hj.ne' q)
  have lr := (show 89 ≤ r by omega).trans (Nat.le_self_pow hk.ne' r)
  have m83 := Nat.mul_le_mul lbase l83
  have mx := Nat.mul_le_mul m83 lx
  have mp := Nat.mul_le_mul mx lp
  have mq := Nat.mul_le_mul mp lq
  have mr := Nat.mul_le_mul mq lr
  have qu : q < 10000 := by
    by_contra! ge
    have qq := ge.trans (Nat.le_self_pow hj.ne' q)
    have rr := (ge.trans qr.le).trans (Nat.le_self_pow hk.ne' r)
    have ss := (ge.trans (qr.trans rs).le).trans (Nat.le_self_pow hl.ne' s)
    exact (by decide : ¬62775 * 83 * 89 * 89 * 10000 * 10000 * 10000 < 10 ^ 21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul mp qq) rr) ss) hn)
  have ru : r < 20000 := by
    by_contra! ge
    have rr := ge.trans (Nat.le_self_pow hk.ne' r)
    have ss := (ge.trans rs.le).trans (Nat.le_self_pow hl.ne' s)
    exact (by decide : ¬62775 * 83 * 89 * 89 * 89 * 20000 * 20000 < 10 ^ 21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul mq rr) ss) hn)
  have su : s < 20000000 := by
    by_contra! ge
    exact (by decide : ¬62775 * 83 * 89 * 89 * 89 * 89 * 20000000 < 10 ^ 21)
      (lt_of_le_of_lt (Nat.mul_le_mul mr (ge.trans (Nat.le_self_pow hl.ne' _))) hn)
  have g83 := (base3_good hb hc).mul h83 c83 (by omega) d
  have gx := g83.mul hx cx (by omega) f
  have gp := gx.mul hp cp (by omega) i
  have gq := gp.mul hq cq (by omega) j
  have gr := gq.mul hr cr (by omega) k
  have gs : Good (m * s ^ l) := gr.mul hs cs (by omega) l
  obtain ⟨t, ht, he⟩ : ∃ t, 0 < t ∧ sigma 1 (m * s ^ l) = 2 * (m * s ^ l) + t := by
    have ab : m * s ^ l < ∑ u ∈ (m * s ^ l).properDivisors, u := hw.1
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact ⟨(∑ u ∈ (m * s ^ l).properDivisors, u) - m * s ^ l, by omega, by omega⟩
  have eq := he
  rw [isMultiplicative_sigma.map_mul_of_coprime (cs.symm.pow_right l)] at eq
  have mp' : 0 < m := lt_of_lt_of_le (by decide) mr
  have ms := deficient_bound hdef (dvd_mul_right m (s ^ l))
    (lt_mul_of_one_lt_right mp' (hs.one_lt.trans_le (Nat.le_self_pow hl.ne' s)))
  have hu : 3 * t ≤ m * s ^ l := by
    have upper := Nat.mul_le_mul ms.le (upper_one hs 88 (by omega) l)
    change sigma 1 m * (88 * sigma 1 (s ^ l)) ≤ 2 * m * (89 * s ^ l) at upper
    change sigma 1 m * sigma 1 (s ^ l) = 2 * (m * s ^ l) + t at eq
    linarith only [eq, upper, Nat.zero_le (m * s ^ l)]
  have gaps : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22 := by
    by_contra! exc
    have hrep : Represents (m * s ^ l) t := by
      by_cases ge : 37 ≤ t
      · obtain ⟨_, hi', cover, hhi⟩ := gs
        exact cover t ge (by omega)
      exact small gs.1 (by omega) (by omega)
    obtain ⟨z, dz, st⟩ := hrep
    apply represented_excess hw he _ st
    intro u h
    have ul : u ≤ t := by
      rw [← st]
      exact single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) h
    exact Nat.mem_properDivisors.mpr ⟨dz u h, lt_of_le_of_lt ul (by omega : t < m * s ^ l)⟩
  unfold m at eq
  rw [isMultiplicative_sigma.map_mul_of_coprime (cr.symm.pow_right k),
    isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
    isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i),
    isMultiplicative_sigma.map_mul_of_coprime (cx.symm.pow_right f),
    isMultiplicative_sigma.map_mul_of_coprime (c83.symm.pow_right d),
    sigma_base3 b c] at eq
  -- Step 1: 11 | sigma(81) = 121 kills t = 11 and t = 22
  have t_ne11 : t ≠ 11 ∧ t ≠ 22 := by
    have pr : Nat.Prime 11 := by decide
    have ds11 : 11 ∣ 2 * (base3 b c * 83 ^ d * x ^ f * p ^ i * q ^ j * r ^ k * s ^ l) + t := by
      rw [← eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (by decide : 11 ∣ 121) _) _) _) _) _) _) _) _
    have bad11 (h11 : 11 ∣ t) : False := by
      have n11 := (Nat.dvd_add_left h11).mp ds11
      simp only [base3, pr.dvd_mul, or_assoc] at n11
      rcases n11 with a | a | a | a | a | a | a | a | a | a
      · exact (by decide : ¬11 ∣ 2) a
      · exact (by decide : ¬11 ∣ 81) a
      · exact (by decide : ¬11 ∣ 5) (pr.dvd_of_dvd_pow a)
      · exact (by decide : ¬11 ∣ 31) (pr.dvd_of_dvd_pow a)
      · exact no_factor h83 (by decide) (pr.dvd_of_dvd_pow a)
      · exact no_factor hx (by omega) (pr.dvd_of_dvd_pow a)
      · exact no_factor hp (by omega) (pr.dvd_of_dvd_pow a)
      · exact no_factor hq (by omega) (pr.dvd_of_dvd_pow a)
      · exact no_factor hr (by omega) (pr.dvd_of_dvd_pow a)
      · exact no_factor hs (by omega) (pr.dvd_of_dvd_pow a)
    exact ⟨fun h => bad11 (by rw [h]), fun h => bad11 (by rw [h]; decide)⟩
  -- Step 2: 2 | sigma(n) kills t = 7 (not all exponents can be even under 10^21)
  have tt : t = 2 := by
    have h2 : 2 ∣ 2 * (base3 b c * 83 ^ d * x ^ f * p ^ i * q ^ j * r ^ k * s ^ l) + t := by
      rw [← eq]
      by_cases hf1 : Odd f
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (odd_not_dvd_sigma_even hx ox hf1) _) _) _) _) _
      by_cases hp1 : Odd i
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (odd_not_dvd_sigma_even hp op hp1) _) _) _) _
      by_cases hq1 : Odd j
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (odd_not_dvd_sigma_even hq oq hq1) _) _) _
      by_cases hr1 : Odd k
      · exact dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (odd_not_dvd_sigma_even hr or' hr1) _) _
      by_cases hs1 : Odd l
      · exact dvd_mul_of_dvd_right (odd_not_dvd_sigma_even hs os hs1) _
      exfalso
      have f2 : 2 ≤ f := by rw [Nat.not_odd_iff_even] at hf1; obtain ⟨u, rfl⟩ := hf1; omega
      have i2 : 2 ≤ i := by rw [Nat.not_odd_iff_even] at hp1; obtain ⟨u, rfl⟩ := hp1; omega
      have j2 : 2 ≤ j := by rw [Nat.not_odd_iff_even] at hq1; obtain ⟨u, rfl⟩ := hq1; omega
      have k2 : 2 ≤ k := by rw [Nat.not_odd_iff_even] at hr1; obtain ⟨u, rfl⟩ := hr1; omega
      have l2 : 2 ≤ l := by rw [Nat.not_odd_iff_even] at hs1; obtain ⟨u, rfl⟩ := hs1; omega
      have big : 62775 * 83 * 89 ^ 2 * 89 ^ 2 * 89 ^ 2 * 89 ^ 2 * 89 ^ 2 ≤
          base3 b c * 83 ^ d * x ^ f * p ^ i * q ^ j * r ^ k * s ^ l :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul m83
          ((Nat.pow_le_pow_left xl 2).trans (Nat.pow_le_pow_right (by omega) f2)))
          ((Nat.pow_le_pow_left (by omega : 89 ≤ p) 2).trans (Nat.pow_le_pow_right (by omega) i2)))
          ((Nat.pow_le_pow_left (by omega : 89 ≤ q) 2).trans (Nat.pow_le_pow_right (by omega) j2)))
          ((Nat.pow_le_pow_left (by omega : 89 ≤ r) 2).trans (Nat.pow_le_pow_right (by omega) k2)))
          ((Nat.pow_le_pow_left (by omega : 89 ≤ s) 2).trans (Nat.pow_le_pow_right (by omega) l2))
      exact (by decide : ¬62775 * 83 * 89 ^ 2 * 89 ^ 2 * 89 ^ 2 * 89 ^ 2 * 89 ^ 2 < 10 ^ 21)
        (lt_of_le_of_lt big hn)
    have h2t : 2 ∣ t := (Nat.dvd_add_right (dvd_mul_right 2 _)).mp h2
    omega
  subst tt
  -- Step 3: 3 ∤ sigma(n) and 31 ∤ sigma(n)
  have n3 : ¬3 ∣ sigma 1 (base3 b c * 83 ^ d * x ^ f * p ^ i * q ^ j * r ^ k * s ^ l) := by
    intro dv
    rw [he] at dv
    have : 3 ∣ base3 b c * 83 ^ d * x ^ f * p ^ i * q ^ j * r ^ k * s ^ l :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (by decide : 3 ∣ 81) _) _) _) _) _) _) _) _
    have := (Nat.dvd_add_right (dvd_mul_of_dvd_right this 2)).mp dv
    omega
  have n31 : ¬31 ∣ sigma 1 (base3 b c * 83 ^ d * x ^ f * p ^ i * q ^ j * r ^ k * s ^ l) := by
    intro dv
    rw [he] at dv
    have h31d : 31 ∣ base3 b c * 83 ^ d * x ^ f * p ^ i * q ^ j * r ^ k * s ^ l :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
          (dvd_pow_self 31 (by omega)) _) _) _) _) _) _) _
    have := (Nat.dvd_add_right (dvd_mul_of_dvd_right h31d 2)).mp dv
    omega
  have hsig_eq := eq.trans he.symm
  dsimp only [m] at hsig_eq
  have nb2 : b ≠ 2 := by
    rintro rfl
    apply n31
    rw [← hsig_eq]
    have s25 : sigma 1 (5 ^ 2) = 31 :=
      (sigma_one_apply_prime_pow (by decide : Nat.Prime 5)).trans (by decide)
    rw [s25]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_refl 31) _) _) _) _) _) _) _) _
  have b_even : Even b := by
    rw [← Nat.not_odd_iff_even]
    intro ho
    apply n3
    rw [← hsig_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (sigma_pe_odd_dvd3 (by decide) (by decide) ho) _) _) _) _) _) _) _) _
  have b4 : 4 ≤ b := by obtain ⟨u, rfl⟩ := b_even; omega
  have d_even : Even d := by
    rw [← Nat.not_odd_iff_even]
    intro ho
    apply n3
    rw [← hsig_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (sigma_pe_odd_dvd3 h83 (by decide) ho) _) _) _) _) _) _
  have d2 : 2 ≤ d := by obtain ⟨u, rfl⟩ := d_even; omega
  have c_ne2 : c ≠ 2 := by
    rintro rfl
    apply n3
    rw [← hsig_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (sigma_p2_dvd3 (by decide) (by decide)) _) _) _) _) _) _) _
  -- Lower bound with b ≥ 4, d ≥ 2 forces b = 4, c = 1, d = 2, and all 5 tail primes ≡ 1 (mod 3) with exp 1!
  have b_eq4 : b = 4 := by
    by_contra! hne
    have b6 : 6 ≤ b := by obtain ⟨u, rfl⟩ := b_even; omega
    have big : base3 6 1 * 83 ^ 2 * 89 * 89 * 89 * 89 * 89 ≤
        base3 b c * 83 ^ d * x ^ f * p ^ i * q ^ j * r ^ k * s ^ l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 81 (Nat.pow_le_pow_right (by decide) b6))
          (Nat.pow_le_pow_right (by decide) hc)) (Nat.pow_le_pow_right (by decide) d2))
        lx) lp) lq) lr) ((show 89 ≤ s by omega).trans (Nat.le_self_pow hl.ne' s))
    exact (by decide : ¬base3 6 1 * 83 ^ 2 * 89 * 89 * 89 * 89 * 89 < 10 ^ 21) (lt_of_le_of_lt big hn)
  have c_eq1 : c = 1 := by
    by_contra! hne
    have c3 : 3 ≤ c := by omega
    have big : base3 4 3 * 83 ^ 2 * 89 * 89 * 89 * 89 * 89 ≤
        base3 b c * 83 ^ d * x ^ f * p ^ i * q ^ j * r ^ k * s ^ l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 81 (Nat.pow_le_pow_right (by decide) b4))
          (Nat.pow_le_pow_right (by decide) c3)) (Nat.pow_le_pow_right (by decide) d2))
        lx) lp) lq) lr) ((show 89 ≤ s by omega).trans (Nat.le_self_pow hl.ne' s))
    exact (by decide : ¬base3 4 3 * 83 ^ 2 * 89 * 89 * 89 * 89 * 89 < 10 ^ 21) (lt_of_le_of_lt big hn)
  have d_eq2 : d = 2 := by
    by_contra! hne
    have d4 : 4 ≤ d := by obtain ⟨u, rfl⟩ := d_even; omega
    have big : base3 4 1 * 83 ^ 4 * 89 * 89 * 89 * 89 * 89 ≤
        base3 b c * 83 ^ d * x ^ f * p ^ i * q ^ j * r ^ k * s ^ l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 81 (Nat.pow_le_pow_right (by decide) b4))
          (Nat.pow_le_pow_right (by decide) hc)) (Nat.pow_le_pow_right (by decide) d4))
        lx) lp) lq) lr) ((show 89 ≤ s by omega).trans (Nat.le_self_pow hl.ne' s))
    exact (by decide : ¬base3 4 1 * 83 ^ 4 * 89 * 89 * 89 * 89 * 89 < 10 ^ 21) (lt_of_le_of_lt big hn)
  subst b_eq4 c_eq1 d_eq2
  -- No tail prime can have exponent >= 2 (since 89^2 exceeds remaining room!)
  have no_exp2 {v e : ℕ} (hv : 89 ≤ v) (he2 : 2 ≤ e)
      (hbd : base3 4 1 * 83 ^ 2 * v ^ e * 89 ^ 4 < 10 ^ 21) : False := by
    have big : base3 4 1 * 83 ^ 2 * 89 ^ 2 * 89 ^ 4 ≤ base3 4 1 * 83 ^ 2 * v ^ e * 89 ^ 4 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hv 2).trans (Nat.pow_le_pow_right (by linarith) he2)))
    exact (by decide : ¬base3 4 1 * 83 ^ 2 * 89 ^ 2 * 89 ^ 4 < 10 ^ 21) (lt_of_le_of_lt big hbd)
  have hf1 : f = 1 := by
    by_contra! hne
    apply no_exp2 xl (by omega : 2 ≤ f)
    have hle : base3 4 1 * 83 ^ 2 * x ^ f * 89 ^ 4 ≤ base3 4 1 * 83 ^ 2 * x ^ f * p ^ i * q ^ j * r ^ k * s ^ l := by
      have : (89 : ℕ) ^ 4 = 89 * 89 * 89 * 89 := by ring
      rw [this]
      calc base3 4 1 * 83 ^ 2 * x ^ f * (89 * 89 * 89 * 89)
          = base3 4 1 * 83 ^ 2 * x ^ f * 89 * 89 * 89 * 89 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ lp) lq) lr)
            ((show 89 ≤ s by omega).trans (Nat.le_self_pow hl.ne' s))
    exact lt_of_le_of_lt hle hn
  have hi1 : i = 1 := by
    by_contra! hne
    apply no_exp2 (by omega : 89 ≤ p) (by omega : 2 ≤ i)
    have hle : base3 4 1 * 83 ^ 2 * p ^ i * 89 ^ 4 ≤ base3 4 1 * 83 ^ 2 * x ^ f * p ^ i * q ^ j * r ^ k * s ^ l := by
      calc base3 4 1 * 83 ^ 2 * p ^ i * 89 ^ 4
          = base3 4 1 * 83 ^ 2 * 89 * p ^ i * 89 * 89 * 89 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left _ lx)) lq) lr) ((show 89 ≤ s by omega).trans (Nat.le_self_pow hl.ne' s))
    exact lt_of_le_of_lt hle hn
  have hj1 : j = 1 := by
    by_contra! hne
    apply no_exp2 (by omega : 89 ≤ q) (by omega : 2 ≤ j)
    have hle : base3 4 1 * 83 ^ 2 * q ^ j * 89 ^ 4 ≤ base3 4 1 * 83 ^ 2 * x ^ f * p ^ i * q ^ j * r ^ k * s ^ l := by
      calc base3 4 1 * 83 ^ 2 * q ^ j * 89 ^ 4
          = base3 4 1 * 83 ^ 2 * 89 * 89 * q ^ j * 89 * 89 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _
            (Nat.mul_le_mul (Nat.mul_le_mul_left _ lx) lp)) lr) ((show 89 ≤ s by omega).trans (Nat.le_self_pow hl.ne' s))
    exact lt_of_le_of_lt hle hn
  have hk1 : k = 1 := by
    by_contra! hne
    apply no_exp2 (by omega : 89 ≤ r) (by omega : 2 ≤ k)
    have hle : base3 4 1 * 83 ^ 2 * r ^ k * 89 ^ 4 ≤ base3 4 1 * 83 ^ 2 * x ^ f * p ^ i * q ^ j * r ^ k * s ^ l := by
      calc base3 4 1 * 83 ^ 2 * r ^ k * 89 ^ 4
          = base3 4 1 * 83 ^ 2 * 89 * 89 * 89 * r ^ k * 89 := by ring
        _ ≤ base3 4 1 * 83 ^ 2 * x ^ f * p ^ i * q ^ j * r ^ k * 89 :=
            Nat.mul_le_mul_right 89 (Nat.mul_le_mul_right (r ^ k)
              (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ lx) lp) lq))
        _ ≤ _ := Nat.mul_le_mul_left _ ((show 89 ≤ s by omega).trans (Nat.le_self_pow hl.ne' s))
    exact lt_of_le_of_lt hle hn
  have hl1 : l = 1 := by
    by_contra! hne
    apply no_exp2 (by omega : 89 ≤ s) (by omega : 2 ≤ l)
    have hle : base3 4 1 * 83 ^ 2 * s ^ l * 89 ^ 4 ≤ base3 4 1 * 83 ^ 2 * x ^ f * p ^ i * q ^ j * r ^ k * s ^ l := by
      calc base3 4 1 * 83 ^ 2 * s ^ l * 89 ^ 4
          = base3 4 1 * 83 ^ 2 * 89 * 89 * 89 * 89 * s ^ l := by ring
        _ ≤ _ := Nat.mul_le_mul_right (s ^ l)
            (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ lx) lp) lq) lr)
    exact lt_of_le_of_lt hle hn
  subst hf1 hi1 hj1 hk1 hl1
  simp only [pow_one] at hn eq hsig_eq n3
  -- Every tail prime must be ≡ 1 (mod 3) since exp = 1 and 3 ∤ sigma(n)
  have hx1 : x % 3 = 1 := by
    rcases prime_mod3_cases hx (by omega) with h | h
    · exact h
    · exfalso; apply n3; rw [← hsig_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (by rw [sigma_prime hx]; omega) _) _) _) _) _
  have x97 : 97 ≤ x := by
    by_contra! hlt
    rcases (show x = 89 ∨ x = 90 ∨ x = 91 ∨ x = 92 ∨ x = 93 ∨ x = 94 ∨ x = 95 ∨ x = 96 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | (exact absurd hx (by decide)) | omega
  have hba : base3 4 1 * 83 ^ 2 = 10811424375 := by decide +kernel
  have h1 : 21086575136 * (x + 1) * (p + 1) * (q + 1) * (r + 1) * (s + 1) =
      2 * (10811424375 * x * p * q * r * s) + 2 := by
    rw [← sigma_prime hx, ← sigma_prime hp, ← sigma_prime hq, ← sigma_prime hr, ← sigma_prime hs]
    have hc : 21086575136 = 121 * sigma 1 (5 ^ 4) * sigma 1 31 * sigma 1 (83 ^ 2) := by
      rw [sigma_5_4, sigma_31_1, sigma_83_2]
    rw [hc, eq, hba]
  rw [hba] at hn
  exact p1_finish hx hx1 x97 xp pq qr rs op oq or' os hn h1

-- ============================================================
-- Part 2: [(3,4,true),(5,2,false),(31,1,false)] 99 6 (10^21)
-- ============================================================

private lemma part2_core {b c x0 x1 x2 x3 x4 x5 e0 e1 e2 e3 e4 e5 : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c)
    (he0 : 0 < e0) (he1 : 0 < e1) (he2 : 0 < e2) (he3 : 0 < e3) (he4 : 0 < e4) (he5 : 0 < e5)
    (hp0 : x0.Prime) (hp1 : x1.Prime) (hp2 : x2.Prime) (hp3 : x3.Prime) (hp4 : x4.Prime) (hp5 : x5.Prime)
    (oo0 : Odd x0) (oo1 : Odd x1) (oo2 : Odd x2) (oo3 : Odd x3) (oo4 : Odd x4) (oo5 : Odd x5)
    (xl : 101 ≤ x0) (h01 : x0 < x1) (h12 : x1 < x2) (h23 : x2 < x3) (h34 : x3 < x4) (h45 : x4 < x5)
    (hn : base3 b c * x0 ^ e0 * x1 ^ e1 * x2 ^ e2 * x3 ^ e3 * x4 ^ e4 * x5 ^ e5 < 10 ^ 21)
    (hw : (base3 b c * x0 ^ e0 * x1 ^ e1 * x2 ^ e2 * x3 ^ e3 * x4 ^ e4 * x5 ^ e5).Weird)
    (hdef : ∀ u ∈ (base3 b c * x0 ^ e0 * x1 ^ e1 * x2 ^ e2 * x3 ^ e3 * x4 ^ e4 * x5 ^ e5).properDivisors,
      u.Deficient) : False := by
  have c0 := base3_coprime hp0 (by omega) b c
  have c1 := (base3_coprime hp1 (by omega) b c).mul_right
    (((Nat.coprime_primes hp1 hp0).mpr h01.ne').pow_right e0)
  have c2 := ((base3_coprime hp2 (by omega) b c).mul_right
    (((Nat.coprime_primes hp2 hp0).mpr (by omega)).pow_right e0)).mul_right
    (((Nat.coprime_primes hp2 hp1).mpr h12.ne').pow_right e1)
  have c3 := (((base3_coprime hp3 (by omega) b c).mul_right
    (((Nat.coprime_primes hp3 hp0).mpr (by omega)).pow_right e0)).mul_right
    (((Nat.coprime_primes hp3 hp1).mpr (by omega)).pow_right e1)).mul_right
    (((Nat.coprime_primes hp3 hp2).mpr h23.ne').pow_right e2)
  have c4 := ((((base3_coprime hp4 (by omega) b c).mul_right
    (((Nat.coprime_primes hp4 hp0).mpr (by omega)).pow_right e0)).mul_right
    (((Nat.coprime_primes hp4 hp1).mpr (by omega)).pow_right e1)).mul_right
    (((Nat.coprime_primes hp4 hp2).mpr (by omega)).pow_right e2)).mul_right
    (((Nat.coprime_primes hp4 hp3).mpr h34.ne').pow_right e3)
  have c5 := (((((base3_coprime hp5 (by omega) b c).mul_right
    (((Nat.coprime_primes hp5 hp0).mpr (by omega)).pow_right e0)).mul_right
    (((Nat.coprime_primes hp5 hp1).mpr (by omega)).pow_right e1)).mul_right
    (((Nat.coprime_primes hp5 hp2).mpr (by omega)).pow_right e2)).mul_right
    (((Nat.coprime_primes hp5 hp3).mpr (by omega)).pow_right e3)).mul_right
    (((Nat.coprime_primes hp5 hp4).mpr h45.ne').pow_right e4)
  let m := base3 b c * x0 ^ e0 * x1 ^ e1 * x2 ^ e2 * x3 ^ e3 * x4 ^ e4
  have lbase : 62775 ≤ base3 b c := Nat.mul_le_mul (Nat.mul_le_mul_left 81
    (Nat.pow_le_pow_right (by decide : 0 < 5) hb)) (Nat.pow_le_pow_right (by decide : 0 < 31) hc)
  have l0 := (show 101 ≤ x0 by omega).trans (Nat.le_self_pow he0.ne' x0)
  have l1 := (show 101 ≤ x1 by omega).trans (Nat.le_self_pow he1.ne' x1)
  have l2 := (show 101 ≤ x2 by omega).trans (Nat.le_self_pow he2.ne' x2)
  have l3 := (show 101 ≤ x3 by omega).trans (Nat.le_self_pow he3.ne' x3)
  have l4 := (show 101 ≤ x4 by omega).trans (Nat.le_self_pow he4.ne' x4)
  have l5 := (show 101 ≤ x5 by omega).trans (Nat.le_self_pow he5.ne' x5)
  have m0 := Nat.mul_le_mul lbase l0
  have m1 := Nat.mul_le_mul m0 l1
  have m2 := Nat.mul_le_mul m1 l2
  have m3 := Nat.mul_le_mul m2 l3
  have m4 := Nat.mul_le_mul m3 l4
  have x0u : x0 < 1000 := by
    by_contra! ge
    have g0' := ge.trans (Nat.le_self_pow he0.ne' x0)
    have g1' := (ge.trans h01.le).trans (Nat.le_self_pow he1.ne' x1)
    have g2' := (ge.trans (h01.trans h12).le).trans (Nat.le_self_pow he2.ne' x2)
    have g3' := (ge.trans (h01.trans (h12.trans h23)).le).trans (Nat.le_self_pow he3.ne' x3)
    have g4' := (ge.trans (h01.trans (h12.trans (h23.trans h34))).le).trans (Nat.le_self_pow he4.ne' x4)
    have g5' := (ge.trans (h01.trans (h12.trans (h23.trans (h34.trans h45)))).le).trans (Nat.le_self_pow he5.ne' x5)
    exact (by decide : ¬62775 * 1000 * 1000 * 1000 * 1000 * 1000 * 1000 < 10 ^ 21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul lbase g0') g1') g2') g3') g4') g5') hn)
  have x1u : x1 < 2000 := by
    by_contra! ge
    have g1' := ge.trans (Nat.le_self_pow he1.ne' x1)
    have g2' := (ge.trans h12.le).trans (Nat.le_self_pow he2.ne' x2)
    have g3' := (ge.trans (h12.trans h23).le).trans (Nat.le_self_pow he3.ne' x3)
    have g4' := (ge.trans (h12.trans (h23.trans h34)).le).trans (Nat.le_self_pow he4.ne' x4)
    have g5' := (ge.trans (h12.trans (h23.trans (h34.trans h45))).le).trans (Nat.le_self_pow he5.ne' x5)
    exact (by decide : ¬62775 * 101 * 2000 * 2000 * 2000 * 2000 * 2000 < 10 ^ 21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul m0 g1') g2') g3') g4') g5') hn)
  have x2u : x2 < 4000 := by
    by_contra! ge
    have g2' := ge.trans (Nat.le_self_pow he2.ne' x2)
    have g3' := (ge.trans h23.le).trans (Nat.le_self_pow he3.ne' x3)
    have g4' := (ge.trans (h23.trans h34).le).trans (Nat.le_self_pow he4.ne' x4)
    have g5' := (ge.trans (h23.trans (h34.trans h45)).le).trans (Nat.le_self_pow he5.ne' x5)
    exact (by decide : ¬62775 * 101 * 101 * 4000 * 4000 * 4000 * 4000 < 10 ^ 21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul m1 g2') g3') g4') g5') hn)
  have x3u : x3 < 10000 := by
    by_contra! ge
    have g3' := ge.trans (Nat.le_self_pow he3.ne' x3)
    have g4' := (ge.trans h34.le).trans (Nat.le_self_pow he4.ne' x4)
    have g5' := (ge.trans (h34.trans h45).le).trans (Nat.le_self_pow he5.ne' x5)
    exact (by decide : ¬62775 * 101 * 101 * 101 * 10000 * 10000 * 10000 < 10 ^ 21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul m2 g3') g4') g5') hn)
  have x4u : x4 < 500000 := by
    by_contra! ge
    have g4' := ge.trans (Nat.le_self_pow he4.ne' x4)
    have g5' := (ge.trans h45.le).trans (Nat.le_self_pow he5.ne' x5)
    exact (by decide : ¬62775 * 101 * 101 * 101 * 101 * 500000 * 500000 < 10 ^ 21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul m3 g4') g5') hn)
  have x5u : x5 < 2000000000 := by
    by_contra! ge
    exact (by decide : ¬62775 * 101 * 101 * 101 * 101 * 101 * 2000000000 < 10 ^ 21)
      (lt_of_le_of_lt (Nat.mul_le_mul m4 (ge.trans (Nat.le_self_pow he5.ne' _))) hn)
  have g0 := (base3_good hb hc).mul hp0 c0 (by omega) e0
  have g1 := g0.mul hp1 c1 (by omega) e1
  have g2 := g1.mul hp2 c2 (by omega) e2
  have g3 := g2.mul hp3 c3 (by omega) e3
  have g4 := g3.mul hp4 c4 (by omega) e4
  have gs : Good (m * x5 ^ e5) := g4.mul hp5 c5 (by omega) e5
  obtain ⟨t, ht, he⟩ : ∃ t, 0 < t ∧ sigma 1 (m * x5 ^ e5) = 2 * (m * x5 ^ e5) + t := by
    have ab : m * x5 ^ e5 < ∑ u ∈ (m * x5 ^ e5).properDivisors, u := hw.1
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact ⟨(∑ u ∈ (m * x5 ^ e5).properDivisors, u) - m * x5 ^ e5, by omega, by omega⟩
  have eq := he
  rw [isMultiplicative_sigma.map_mul_of_coprime (c5.symm.pow_right e5)] at eq
  have mp' : 0 < m := lt_of_lt_of_le (by decide) m4
  have ms := deficient_bound hdef (dvd_mul_right m (x5 ^ e5))
    (lt_mul_of_one_lt_right mp' (hp5.one_lt.trans_le (Nat.le_self_pow he5.ne' x5)))
  have hu : 3 * t ≤ m * x5 ^ e5 := by
    have upper := Nat.mul_le_mul ms.le (upper_one hp5 100 (by omega) e5)
    change sigma 1 m * (100 * sigma 1 (x5 ^ e5)) ≤ 2 * m * (101 * x5 ^ e5) at upper
    change sigma 1 m * sigma 1 (x5 ^ e5) = 2 * (m * x5 ^ e5) + t at eq
    linarith only [eq, upper, Nat.zero_le (m * x5 ^ e5)]
  have gaps : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22 := by
    by_contra! exc
    have hrep : Represents (m * x5 ^ e5) t := by
      by_cases ge : 37 ≤ t
      · obtain ⟨_, hi', cover, hhi⟩ := gs
        exact cover t ge (by omega)
      exact small gs.1 (by omega) (by omega)
    obtain ⟨z, dz, st⟩ := hrep
    apply represented_excess hw he _ st
    intro u h
    have ul : u ≤ t := by
      rw [← st]
      exact single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) h
    exact Nat.mem_properDivisors.mpr ⟨dz u h, lt_of_le_of_lt ul (by omega : t < m * x5 ^ e5)⟩
  unfold m at eq
  rw [isMultiplicative_sigma.map_mul_of_coprime (c4.symm.pow_right e4),
    isMultiplicative_sigma.map_mul_of_coprime (c3.symm.pow_right e3),
    isMultiplicative_sigma.map_mul_of_coprime (c2.symm.pow_right e2),
    isMultiplicative_sigma.map_mul_of_coprime (c1.symm.pow_right e1),
    isMultiplicative_sigma.map_mul_of_coprime (c0.symm.pow_right e0),
    sigma_base3 b c] at eq
  -- 11 | sigma(81) = 121 kills t = 11, 22
  have t_ne11 : t ≠ 11 ∧ t ≠ 22 := by
    have pr : Nat.Prime 11 := by decide
    have ds11 : 11 ∣ 2 * (base3 b c * x0 ^ e0 * x1 ^ e1 * x2 ^ e2 * x3 ^ e3 * x4 ^ e4 * x5 ^ e5) + t := by
      rw [← eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (by decide : 11 ∣ 121) _) _) _) _) _) _) _) _
    have bad11 (h11 : 11 ∣ t) : False := by
      have n11 := (Nat.dvd_add_left h11).mp ds11
      simp only [base3, pr.dvd_mul, or_assoc] at n11
      rcases n11 with a | a | a | a | a | a | a | a | a | a
      · exact (by decide : ¬11 ∣ 2) a
      · exact (by decide : ¬11 ∣ 81) a
      · exact (by decide : ¬11 ∣ 5) (pr.dvd_of_dvd_pow a)
      · exact (by decide : ¬11 ∣ 31) (pr.dvd_of_dvd_pow a)
      · exact no_factor hp0 (by omega) (pr.dvd_of_dvd_pow a)
      · exact no_factor hp1 (by omega) (pr.dvd_of_dvd_pow a)
      · exact no_factor hp2 (by omega) (pr.dvd_of_dvd_pow a)
      · exact no_factor hp3 (by omega) (pr.dvd_of_dvd_pow a)
      · exact no_factor hp4 (by omega) (pr.dvd_of_dvd_pow a)
      · exact no_factor hp5 (by omega) (pr.dvd_of_dvd_pow a)
    exact ⟨fun h => bad11 (by rw [h]), fun h => bad11 (by rw [h]; decide)⟩
  -- 2 | sigma(n) kills t = 7
  have tt : t = 2 := by
    have h2 : 2 ∣ 2 * (base3 b c * x0 ^ e0 * x1 ^ e1 * x2 ^ e2 * x3 ^ e3 * x4 ^ e4 * x5 ^ e5) + t := by
      rw [← eq]
      by_cases h0 : Odd e0
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (odd_not_dvd_sigma_even hp0 oo0 h0) _) _) _) _) _) _
      by_cases h1 : Odd e1
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (odd_not_dvd_sigma_even hp1 oo1 h1) _) _) _) _) _
      by_cases h2 : Odd e2
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (odd_not_dvd_sigma_even hp2 oo2 h2) _) _) _) _
      by_cases h3 : Odd e3
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (odd_not_dvd_sigma_even hp3 oo3 h3) _) _) _
      by_cases h4 : Odd e4
      · exact dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (odd_not_dvd_sigma_even hp4 oo4 h4) _) _
      by_cases h5 : Odd e5
      · exact dvd_mul_of_dvd_right (odd_not_dvd_sigma_even hp5 oo5 h5) _
      exfalso
      have f0 : 2 ≤ e0 := by rw [Nat.not_odd_iff_even] at h0; obtain ⟨u, rfl⟩ := h0; omega
      have f1 : 2 ≤ e1 := by rw [Nat.not_odd_iff_even] at h1; obtain ⟨u, rfl⟩ := h1; omega
      have f2 : 2 ≤ e2 := by rw [Nat.not_odd_iff_even] at h2; obtain ⟨u, rfl⟩ := h2; omega
      have f3 : 2 ≤ e3 := by rw [Nat.not_odd_iff_even] at h3; obtain ⟨u, rfl⟩ := h3; omega
      have f4 : 2 ≤ e4 := by rw [Nat.not_odd_iff_even] at h4; obtain ⟨u, rfl⟩ := h4; omega
      have f5 : 2 ≤ e5 := by rw [Nat.not_odd_iff_even] at h5; obtain ⟨u, rfl⟩ := h5; omega
      have big : 62775 * 101 ^ 12 ≤ base3 b c * x0 ^ e0 * x1 ^ e1 * x2 ^ e2 * x3 ^ e3 * x4 ^ e4 * x5 ^ e5 := by
        calc 62775 * 101 ^ 12
            = 62775 * 101 ^ 2 * 101 ^ 2 * 101 ^ 2 * 101 ^ 2 * 101 ^ 2 * 101 ^ 2 := by ring
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul lbase ((Nat.pow_le_pow_left xl 2).trans (Nat.pow_le_pow_right (by omega) f0)))
              ((Nat.pow_le_pow_left (by omega : 101 ≤ x1) 2).trans (Nat.pow_le_pow_right (by omega) f1)))
              ((Nat.pow_le_pow_left (by omega : 101 ≤ x2) 2).trans (Nat.pow_le_pow_right (by omega) f2)))
              ((Nat.pow_le_pow_left (by omega : 101 ≤ x3) 2).trans (Nat.pow_le_pow_right (by omega) f3)))
              ((Nat.pow_le_pow_left (by omega : 101 ≤ x4) 2).trans (Nat.pow_le_pow_right (by omega) f4)))
              ((Nat.pow_le_pow_left (by omega : 101 ≤ x5) 2).trans (Nat.pow_le_pow_right (by omega) f5))
      exact (by decide : ¬62775 * 101 ^ 12 < 10 ^ 21) (lt_of_le_of_lt big hn)
    have h2t : 2 ∣ t := (Nat.dvd_add_right (dvd_mul_right 2 _)).mp h2
    omega
  subst tt
  -- 3 ∤ sigma(n) and 31 ∤ sigma(n)
  have n3 : ¬3 ∣ sigma 1 (base3 b c * x0 ^ e0 * x1 ^ e1 * x2 ^ e2 * x3 ^ e3 * x4 ^ e4 * x5 ^ e5) := by
    intro dv
    rw [he] at dv
    have : 3 ∣ base3 b c * x0 ^ e0 * x1 ^ e1 * x2 ^ e2 * x3 ^ e3 * x4 ^ e4 * x5 ^ e5 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (by decide : 3 ∣ 81) _) _) _) _) _) _) _) _
    have := (Nat.dvd_add_right (dvd_mul_of_dvd_right this 2)).mp dv
    omega
  have n31 : ¬31 ∣ sigma 1 (base3 b c * x0 ^ e0 * x1 ^ e1 * x2 ^ e2 * x3 ^ e3 * x4 ^ e4 * x5 ^ e5) := by
    intro dv
    rw [he] at dv
    have h31d : 31 ∣ base3 b c * x0 ^ e0 * x1 ^ e1 * x2 ^ e2 * x3 ^ e3 * x4 ^ e4 * x5 ^ e5 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
          (dvd_pow_self 31 (by omega)) _) _) _) _) _) _) _
    have := (Nat.dvd_add_right (dvd_mul_of_dvd_right h31d 2)).mp dv
    omega
  have hsig_eq := eq.trans he.symm
  dsimp only [m] at hsig_eq
  have nb2 : b ≠ 2 := by
    rintro rfl
    apply n31
    rw [← hsig_eq]
    have s25 : sigma 1 (5 ^ 2) = 31 :=
      (sigma_one_apply_prime_pow (by decide : Nat.Prime 5)).trans (by decide)
    rw [s25]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_refl 31) _) _) _) _) _) _) _) _
  have b_even : Even b := by
    rw [← Nat.not_odd_iff_even]
    intro ho
    apply n3
    rw [← hsig_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (sigma_pe_odd_dvd3 (by decide) (by decide) ho) _) _) _) _) _) _) _) _
  have b4 : 4 ≤ b := by obtain ⟨u, rfl⟩ := b_even; omega
  have c_ne2 : c ≠ 2 := by
    rintro rfl
    apply n3
    rw [← hsig_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (sigma_p2_dvd3 (by decide) (by decide)) _) _) _) _) _) _) _
  have c_eq1 : c = 1 := by
    by_contra! hne
    have c3 : 3 ≤ c := by omega
    have big : base3 4 3 * 101 ^ 6 ≤ base3 b c * x0 ^ e0 * x1 ^ e1 * x2 ^ e2 * x3 ^ e3 * x4 ^ e4 * x5 ^ e5 := by
      calc base3 4 3 * 101 ^ 6
          = base3 4 3 * 101 * 101 * 101 * 101 * 101 * 101 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 81 (Nat.pow_le_pow_right (by decide) b4))
              (Nat.pow_le_pow_right (by decide) c3)) l0) l1) l2) l3) l4) l5
    exact (by decide : ¬base3 4 3 * 101 ^ 6 < 10 ^ 21) (lt_of_le_of_lt big hn)
  have b_le6 : b ≤ 6 := by
    by_contra! hgt
    have b8 : 8 ≤ b := by obtain ⟨u, rfl⟩ := b_even; omega
    have big : base3 8 1 * 101 ^ 6 ≤ base3 b c * x0 ^ e0 * x1 ^ e1 * x2 ^ e2 * x3 ^ e3 * x4 ^ e4 * x5 ^ e5 := by
      calc base3 8 1 * 101 ^ 6
          = base3 8 1 * 101 * 101 * 101 * 101 * 101 * 101 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 81 (Nat.pow_le_pow_right (by decide) b8))
              (Nat.pow_le_pow_right (by decide) hc)) l0) l1) l2) l3) l4) l5
    exact (by decide : ¬base3 8 1 * 101 ^ 6 < 10 ^ 21) (lt_of_le_of_lt big hn)
  subst c_eq1
  -- Helper: any tail prime with e >= 2 implies b = 4, e = 2, and all other 5 tail primes have e = 1 and ≡ 1 (mod 3)
  have hB41 : base3 4 1 = 1569375 := by decide +kernel
  have b_cases : b = 4 ∨ b = 6 := by obtain ⟨u, rfl⟩ := b_even; omega
  -- Helper: rule out a single prime x ≡ 2 (mod 3) with exponent 2 when b = 4
  have kill_2m3_sq {x y1 y2 y3 y4 y5 : ℕ} (hx : x.Prime) (hx2 : x % 3 = 2) (hxl : 101 ≤ x)
      (oy1 : Odd y1) (oy2 : Odd y2) (oy3 : Odd y3) (oy4 : Odd y4) (oy5 : Odd y5)
      (ly1 : 103 ≤ y1) (ly2 : 103 ≤ y2) (ly3 : 103 ≤ y3) (ly4 : 103 ≤ y4) (ly5 : 103 ≤ y5)
      (hbd : base3 4 1 * x ^ 2 * y1 * y2 * y3 * y4 * y5 < 10 ^ 21)
      (heq : 121 * sigma 1 (5 ^ 4) * sigma 1 31 * sigma 1 (x ^ 2) *
        (y1 + 1) * (y2 + 1) * (y3 + 1) * (y4 + 1) * (y5 + 1) =
        2 * (base3 4 1 * x ^ 2 * y1 * y2 * y3 * y4 * y5) + 2) : False := by
    have hxu : x < 235 := by
      by_contra! hge
      have big : 1569375 * 235 ^ 2 * 103 ^ 5 ≤ base3 4 1 * x ^ 2 * y1 * y2 * y3 * y4 * y5 := by
        calc 1569375 * 235 ^ 2 * 103 ^ 5
            = base3 4 1 * 235 ^ 2 * 103 * 103 * 103 * 103 * 103 := by rw [show base3 4 1 = 1569375 by decide +kernel]; ring
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hge 2)) ly1) ly2) ly3) ly4) ly5
      exact (by decide : ¬1569375 * 235 ^ 2 * 103 ^ 5 < 10 ^ 21) (lt_of_le_of_lt big hbd)
    have hchk := List.all_eq_true.mp screen_p2a (x - 101) (List.mem_range.mpr (by omega))
    rw [show 101 + (x - 101) = x by omega] at hchk
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ((hnm | hbig) | hnp) | hearly
    · exact hnm hx2
    · have : 1569375 * x ^ 2 * 103 ^ 5 ≤ base3 4 1 * x ^ 2 * y1 * y2 * y3 * y4 * y5 := by
        calc 1569375 * x ^ 2 * 103 ^ 5
            = base3 4 1 * x ^ 2 * 103 * 103 * 103 * 103 * 103 := by rw [show base3 4 1 = 1569375 by decide +kernel]; ring
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
              (le_refl _)) ly1) ly2) ly3) ly4 |> fun h => Nat.mul_le_mul h ly5
      omega
    · exact hnp hx
    · have hsig : 121 * sigma 1 (5 ^ 4) * sigma 1 31 = 3024032 := by
        rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
          sigma_prime (by decide : Nat.Prime 31)]
        decide +kernel
      have hsx : sigma 1 (x ^ 2) = 1 + x + x ^ 2 := by
        rw [sigma_one_apply_prime_pow hx]
        simp [sum_range_succ]
      rw [hsig, hsx] at heq
      have hba : base3 4 1 = 1569375 := by decide +kernel
      rw [hba] at heq hbd
      have hdvd : 2 * (48384512 * (1 + x + x ^ 2)) ∣ 2 * (1569375 * x ^ 2 * (y1 * y2 * y3 * y4 * y5) + 1) := by
        have heq' : 2 * (1569375 * x ^ 2 * (y1 * y2 * y3 * y4 * y5) + 1) =
            3024032 * (1 + x + x ^ 2) * (y1 + 1) * (y2 + 1) * (y3 + 1) * (y4 + 1) * (y5 + 1) := by
          linarith only [heq]
        rw [heq']
        have h32 := Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
          (twice oy1) (twice oy2)) (twice oy3)) (twice oy4)) (twice oy5)
        have hcoeff : 3024032 * (1 + x + x ^ 2) * (2 * 2 * 2 * 2 * 2) = 2 * (48384512 * (1 + x + x ^ 2)) := by ring
        have hprod : 3024032 * (1 + x + x ^ 2) * ((y1 + 1) * (y2 + 1) * (y3 + 1) * (y4 + 1) * (y5 + 1)) = 3024032 * (1 + x + x ^ 2) * (y1 + 1) * (y2 + 1) * (y3 + 1) * (y4 + 1) * (y5 + 1) := by ring
        rw [← hcoeff, ← hprod]
        exact Nat.mul_dvd_mul_left _ h32
      have hdvd' := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdvd
      have hn' : 1569375 * x ^ 2 * (y1 * y2 * y3 * y4 * y5) < 10 ^ 21 := by linarith only [hbd]
      exact early_sound (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) (Nat.mul_pos (by decide) (by omega)) hn' hdvd' hearly
  -- Helper: if e ≥ 2 for a prime p ≥ 101 and 3 ∤ sigma(p^e), then p ≡ 2 (mod 3) and e = 2 (since e≥3 > 10^21)
  have h101_5 : (101 : ℕ) ^ 5 = 101 * 101 * 101 * 101 * 101 := by decide
  have h101_4 : (101 : ℕ) ^ 4 = 101 * 101 * 101 * 101 := by decide
  have no_e3 {v e : ℕ} (hv : 101 ≤ v) (he3 : 3 ≤ e)
      (hbd : base3 4 1 * v ^ e * 101 ^ 5 < 10 ^ 21) : False := by
    have big : base3 4 1 * 101 ^ 3 * 101 ^ 5 ≤ base3 4 1 * v ^ e * 101 ^ 5 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hv 3).trans (Nat.pow_le_pow_right (by linarith) he3)))
    exact (by decide : ¬base3 4 1 * 101 ^ 3 * 101 ^ 5 < 10 ^ 21) (lt_of_le_of_lt big hbd)
  -- Helper: no two tail primes can have exponent >= 2
  have no_two_sq {u v e f : ℕ} (hu : 101 ≤ u) (hv : 101 ≤ v) (he2 : 2 ≤ e) (hf2 : 2 ≤ f)
      (hbd : base3 4 1 * u ^ e * v ^ f * 101 ^ 4 < 10 ^ 21) : False := by
    have big : base3 4 1 * 101 ^ 2 * 101 ^ 2 * 101 ^ 4 ≤ base3 4 1 * u ^ e * v ^ f * 101 ^ 4 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hu 2).trans (Nat.pow_le_pow_right (by linarith) he2)))
        ((Nat.pow_le_pow_left hv 2).trans (Nat.pow_le_pow_right (by linarith) hf2)))
    exact (by decide : ¬base3 4 1 * 101 ^ 2 * 101 ^ 2 * 101 ^ 4 < 10 ^ 21) (lt_of_le_of_lt big hbd)
  -- Helper: b = 6 forbids any tail prime having exponent >= 2
  have b6_no_sq {v e : ℕ} (hv : 101 ≤ v) (he2 : 2 ≤ e)
      (hbd : base3 6 1 * v ^ e * 101 ^ 5 < 10 ^ 21) : False := by
    have big : base3 6 1 * 101 ^ 2 * 101 ^ 5 ≤ base3 6 1 * v ^ e * 101 ^ 5 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hv 2).trans (Nat.pow_le_pow_right (by linarith) he2)))
    exact (by decide : ¬base3 6 1 * 101 ^ 2 * 101 ^ 5 < 10 ^ 21) (lt_of_le_of_lt big hbd)
  -- For any prime p ≥ 101 with 3 ∤ sigma(p^e) and e = 1, p % 3 = 1 and 103 ≤ p
  have mod1_ge103 {p : ℕ} (hp : p.Prime) (hl : 101 ≤ p) (h1 : p % 3 = 1) : 103 ≤ p := by omega
  -- Case split on whether all six exponents equal 1
  by_cases hall1 : e0 = 1 ∧ e1 = 1 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 1 ∧ e5 = 1
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hall1
    simp only [pow_one] at hn eq hsig_eq n3
    have hm0 : x0 % 3 = 1 := by
      rcases prime_mod3_cases hp0 (by omega) with h | h
      · exact h
      · exfalso; apply n3; rw [← hsig_eq]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by rw [sigma_prime hp0]; omega) _) _) _) _) _) _
    have hm1 : x1 % 3 = 1 := by
      rcases prime_mod3_cases hp1 (by omega) with h | h
      · exact h
      · exfalso; apply n3; rw [← hsig_eq]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (by rw [sigma_prime hp1]; omega) _) _) _) _) _
    have hm2 : x2 % 3 = 1 := by
      rcases prime_mod3_cases hp2 (by omega) with h | h
      · exact h
      · exfalso; apply n3; rw [← hsig_eq]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (by rw [sigma_prime hp2]; omega) _) _) _) _
    have h0l : 103 ≤ x0 := mod1_ge103 hp0 xl hm0
    rw [sigma_prime hp0, sigma_prime hp1, sigma_prime hp2, sigma_prime hp3, sigma_prime hp4, sigma_prime hp5] at eq
    rcases b_cases with rfl | rfl
    · -- Subcase 2b: b = 4, c = 1, all 6 primes ≡ 1 (mod 3), exp = 1
      have hsig : 121 * sigma 1 (5 ^ 4) * sigma 1 31 = 3024032 := by
        rw [sigma_5_4, sigma_31_1]
      have hba : base3 4 1 = 1569375 := by decide +kernel
      rw [hsig] at eq
      rw [hba] at hn eq
      exact p2b_finish hp0 hp1 hp2 hm0 hm1 hm2 h0l h01 h12 h23 h34 h45 oo1 oo2 oo3 oo4 oo5 hn eq
    · -- Subcase 2c: b = 6, c = 1, all 6 primes ≡ 1 (mod 3), exp = 1
      have hsig : 121 * sigma 1 (5 ^ 6) * sigma 1 31 = 75624032 := by
        rw [sigma_5_6, sigma_31_1]
      have hba : base3 6 1 = 39234375 := by decide +kernel
      rw [hsig] at eq
      rw [hba] at hn eq
      exact p2c_finish hp0 hp1 hm0 hm1 h0l h01 h12 h23 h34 h45 oo1 oo2 oo3 oo4 oo5 hn eq
  · -- Subcase 2a: At least one exponent is ≥ 2! Call p2a_one_sq for whichever exponent is ≥ 2.
    simp only [pow_one] at eq hsig_eq
    have n3' : ¬3 ∣ (121 * sigma 1 (5 ^ b) * sigma 1 31 * sigma 1 (x0 ^ e0) *
        sigma 1 (x1 ^ e1) * sigma 1 (x2 ^ e2) * sigma 1 (x3 ^ e3) * sigma 1 (x4 ^ e4) * sigma 1 (x5 ^ e5)) := by
      rwa [hsig_eq]
    by_cases h0g : 2 ≤ e0
    · exact p2a_one_sq b_cases h0g he1 he2 he3 he4 he5 hp0 xl hp1 hp2 hp3 hp4 hp5
        oo1 oo2 oo3 oo4 oo5 (by omega) (by omega) (by omega) (by omega) (by omega) hn eq n3'
    by_cases h1g : 2 ≤ e1
    · have p1n : base3 b 1 * x1 ^ e1 * x0 ^ e0 * x2 ^ e2 * x3 ^ e3 * x4 ^ e4 * x5 ^ e5 =
          base3 b 1 * x0 ^ e0 * x1 ^ e1 * x2 ^ e2 * x3 ^ e3 * x4 ^ e4 * x5 ^ e5 := by ac_rfl
      have p1s : 121 * sigma 1 (5 ^ b) * sigma 1 31 * sigma 1 (x1 ^ e1) * sigma 1 (x0 ^ e0) *
          sigma 1 (x2 ^ e2) * sigma 1 (x3 ^ e3) * sigma 1 (x4 ^ e4) * sigma 1 (x5 ^ e5) =
          121 * sigma 1 (5 ^ b) * sigma 1 31 * sigma 1 (x0 ^ e0) * sigma 1 (x1 ^ e1) *
          sigma 1 (x2 ^ e2) * sigma 1 (x3 ^ e3) * sigma 1 (x4 ^ e4) * sigma 1 (x5 ^ e5) := by ac_rfl
      exact p2a_one_sq b_cases h1g he0 he2 he3 he4 he5 hp1 (by omega) hp0 hp2 hp3 hp4 hp5
        oo0 oo2 oo3 oo4 oo5 xl (by omega) (by omega) (by omega) (by omega)
        (p1n.symm ▸ hn) (by rw [p1s, p1n]; exact eq) (by rwa [p1s])
    by_cases h2g : 2 ≤ e2
    · have p2n : base3 b 1 * x2 ^ e2 * x0 ^ e0 * x1 ^ e1 * x3 ^ e3 * x4 ^ e4 * x5 ^ e5 =
          base3 b 1 * x0 ^ e0 * x1 ^ e1 * x2 ^ e2 * x3 ^ e3 * x4 ^ e4 * x5 ^ e5 := by ac_rfl
      have p2s : 121 * sigma 1 (5 ^ b) * sigma 1 31 * sigma 1 (x2 ^ e2) * sigma 1 (x0 ^ e0) *
          sigma 1 (x1 ^ e1) * sigma 1 (x3 ^ e3) * sigma 1 (x4 ^ e4) * sigma 1 (x5 ^ e5) =
          121 * sigma 1 (5 ^ b) * sigma 1 31 * sigma 1 (x0 ^ e0) * sigma 1 (x1 ^ e1) *
          sigma 1 (x2 ^ e2) * sigma 1 (x3 ^ e3) * sigma 1 (x4 ^ e4) * sigma 1 (x5 ^ e5) := by ac_rfl
      exact p2a_one_sq b_cases h2g he0 he1 he3 he4 he5 hp2 (by omega) hp0 hp1 hp3 hp4 hp5
        oo0 oo1 oo3 oo4 oo5 xl (by omega) (by omega) (by omega) (by omega)
        (p2n.symm ▸ hn) (by rw [p2s, p2n]; exact eq) (by rwa [p2s])
    by_cases h3g : 2 ≤ e3
    · have p3n : base3 b 1 * x3 ^ e3 * x0 ^ e0 * x1 ^ e1 * x2 ^ e2 * x4 ^ e4 * x5 ^ e5 =
          base3 b 1 * x0 ^ e0 * x1 ^ e1 * x2 ^ e2 * x3 ^ e3 * x4 ^ e4 * x5 ^ e5 := by ac_rfl
      have p3s : 121 * sigma 1 (5 ^ b) * sigma 1 31 * sigma 1 (x3 ^ e3) * sigma 1 (x0 ^ e0) *
          sigma 1 (x1 ^ e1) * sigma 1 (x2 ^ e2) * sigma 1 (x4 ^ e4) * sigma 1 (x5 ^ e5) =
          121 * sigma 1 (5 ^ b) * sigma 1 31 * sigma 1 (x0 ^ e0) * sigma 1 (x1 ^ e1) *
          sigma 1 (x2 ^ e2) * sigma 1 (x3 ^ e3) * sigma 1 (x4 ^ e4) * sigma 1 (x5 ^ e5) := by ac_rfl
      exact p2a_one_sq b_cases h3g he0 he1 he2 he4 he5 hp3 (by omega) hp0 hp1 hp2 hp4 hp5
        oo0 oo1 oo2 oo4 oo5 xl (by omega) (by omega) (by omega) (by omega)
        (p3n.symm ▸ hn) (by rw [p3s, p3n]; exact eq) (by rwa [p3s])
    by_cases h4g : 2 ≤ e4
    · have p4n : base3 b 1 * x4 ^ e4 * x0 ^ e0 * x1 ^ e1 * x2 ^ e2 * x3 ^ e3 * x5 ^ e5 =
          base3 b 1 * x0 ^ e0 * x1 ^ e1 * x2 ^ e2 * x3 ^ e3 * x4 ^ e4 * x5 ^ e5 := by ac_rfl
      have p4s : 121 * sigma 1 (5 ^ b) * sigma 1 31 * sigma 1 (x4 ^ e4) * sigma 1 (x0 ^ e0) *
          sigma 1 (x1 ^ e1) * sigma 1 (x2 ^ e2) * sigma 1 (x3 ^ e3) * sigma 1 (x5 ^ e5) =
          121 * sigma 1 (5 ^ b) * sigma 1 31 * sigma 1 (x0 ^ e0) * sigma 1 (x1 ^ e1) *
          sigma 1 (x2 ^ e2) * sigma 1 (x3 ^ e3) * sigma 1 (x4 ^ e4) * sigma 1 (x5 ^ e5) := by ac_rfl
      exact p2a_one_sq b_cases h4g he0 he1 he2 he3 he5 hp4 (by omega) hp0 hp1 hp2 hp3 hp5
        oo0 oo1 oo2 oo3 oo5 xl (by omega) (by omega) (by omega) (by omega)
        (p4n.symm ▸ hn) (by rw [p4s, p4n]; exact eq) (by rwa [p4s])
    have h5g : 2 ≤ e5 := by omega
    have p5n : base3 b 1 * x5 ^ e5 * x0 ^ e0 * x1 ^ e1 * x2 ^ e2 * x3 ^ e3 * x4 ^ e4 =
        base3 b 1 * x0 ^ e0 * x1 ^ e1 * x2 ^ e2 * x3 ^ e3 * x4 ^ e4 * x5 ^ e5 := by ac_rfl
    have p5s : 121 * sigma 1 (5 ^ b) * sigma 1 31 * sigma 1 (x5 ^ e5) * sigma 1 (x0 ^ e0) *
        sigma 1 (x1 ^ e1) * sigma 1 (x2 ^ e2) * sigma 1 (x3 ^ e3) * sigma 1 (x4 ^ e4) =
        121 * sigma 1 (5 ^ b) * sigma 1 31 * sigma 1 (x0 ^ e0) * sigma 1 (x1 ^ e1) *
        sigma 1 (x2 ^ e2) * sigma 1 (x3 ^ e3) * sigma 1 (x4 ^ e4) * sigma 1 (x5 ^ e5) := by ac_rfl
    exact p2a_one_sq b_cases h5g he0 he1 he2 he3 he4 hp5 (by omega) hp0 hp1 hp2 hp3 hp4
      oo0 oo1 oo2 oo3 oo4 xl (by omega) (by omega) (by omega) (by omega)
      (p5n.symm ▸ hn) (by rw [p5s, p5n]; exact eq) (by rwa [p5s])

-- ============================================================
-- Top-level slot wrappers
-- ============================================================

private lemma close_part1 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3,4,true),(5,2,false),(31,1,false),(83,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 85) ∧ ys.length = 5 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys h _
  obtain ⟨slot, hy, hl⟩ := h
  rcases ys with _ | ⟨⟨x, f⟩, ys⟩
  · simp at hl
  rcases ys with _ | ⟨⟨p, i⟩, ys⟩
  · simp at hl
  have hlen : ys.length = 3 := by simpa using hl
  obtain ⟨⟨q, j⟩, ⟨r, k⟩, ⟨s, l⟩, rfl⟩ := List.length_eq_three.mp hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨xl, _, hx, ox, hf, xp, _, hp, op, hi, pq, _, hq, oq, hj, qr, _, hr, or', hk, rs, _, hs, os, hl', _⟩ := hy
  obtain ⟨⟨a, u⟩, xs, ha, s₁, rfl⟩ := List.forall₂_cons_left_iff.mp slot
  obtain ⟨⟨v, b⟩, xs, hb, s₂, rfl⟩ := List.forall₂_cons_left_iff.mp s₁
  obtain ⟨⟨w, c⟩, xs, hc, s₃, rfl⟩ := List.forall₂_cons_left_iff.mp s₂
  obtain ⟨⟨y, d⟩, xs, hd, s₄, rfl⟩ := List.forall₂_cons_left_iff.mp s₃
  obtain rfl := List.forall₂_nil_left_iff.mp s₄
  obtain rfl : 3 = a := ha.2.1
  obtain rfl : 5 = v := hb.2.1
  obtain rfl : 31 = w := hc.2.1
  obtain rfl : 83 = y := hd.2.1
  obtain rfl : 4 = u := ha.2.2.2 rfl
  intro n hn hw hdef
  have hn' : n = base3 b c * 83 ^ d * x ^ f * p ^ i * q ^ j * r ^ k * s ^ l := by
    simp only [n, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  have x89 : 89 ≤ x := by
    by_contra! hlt
    rcases (show x = 85 ∨ x = 86 ∨ x = 87 ∨ x = 88 by omega) with rfl | rfl | rfl | rfl <;>
      exact (by decide : ¬Nat.Prime _) hx
  exact part1_core hb.2.2.1 hc.2.2.1 hd.2.2.1 hf hi hj hk hl' hx hp hq hr hs ox op oq or' os
    x89 (by omega) (by omega) (by omega) (by omega) hn hw hdef

private lemma close_part2 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3,4,true),(5,2,false),(31,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 99) ∧ ys.length = 6 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys h _
  obtain ⟨slot, hy, hl⟩ := h
  rcases ys with _ | ⟨⟨x0, e0⟩, ys⟩
  · simp at hl
  rcases ys with _ | ⟨⟨x1, e1⟩, ys⟩
  · simp at hl
  rcases ys with _ | ⟨⟨x2, e2⟩, ys⟩
  · simp at hl
  have hlen : ys.length = 3 := by simpa using hl
  obtain ⟨⟨x3, e3⟩, ⟨x4, e4⟩, ⟨x5, e5⟩, rfl⟩ := List.length_eq_three.mp hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨xl, _, hp0, oo0, he0, h01, _, hp1, oo1, he1, h12, _, hp2, oo2, he2,
    h23, _, hp3, oo3, he3, h34, _, hp4, oo4, he4, h45, _, hp5, oo5, he5, _⟩ := hy
  obtain ⟨⟨a, u⟩, xs, ha, s₁, rfl⟩ := List.forall₂_cons_left_iff.mp slot
  obtain ⟨⟨v, b⟩, xs, hb, s₂, rfl⟩ := List.forall₂_cons_left_iff.mp s₁
  obtain ⟨⟨w, c⟩, xs, hc, s₃, rfl⟩ := List.forall₂_cons_left_iff.mp s₂
  obtain rfl := List.forall₂_nil_left_iff.mp s₃
  obtain rfl : 3 = a := ha.2.1
  obtain rfl : 5 = v := hb.2.1
  obtain rfl : 31 = w := hc.2.1
  obtain rfl : 4 = u := ha.2.2.2 rfl
  intro n hn hw hdef
  have hn' : n = base3 b c * x0 ^ e0 * x1 ^ e1 * x2 ^ e2 * x3 ^ e3 * x4 ^ e4 * x5 ^ e5 := by
    simp only [n, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  have x101 : 101 ≤ x0 := by
    by_contra! hlt
    rcases (show x0 = 99 ∨ x0 = 100 by omega) with rfl | rfl <;>
      exact (by decide : ¬Nat.Prime _) hp0
  exact part2_core hb.2.2.1 hc.2.2.1 he0 he1 he2 he3 he4 he5 hp0 hp1 hp2 hp3 hp4 hp5
    oo0 oo1 oo2 oo3 oo4 oo5 x101 (by omega) (by omega) (by omega) (by omega) (by omega) hn hw hdef

end OddWeird31H3

open OddWeird31H3

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H4_R1_H1_R1.H3 :=
  ⟨close_part1, close_part2⟩
