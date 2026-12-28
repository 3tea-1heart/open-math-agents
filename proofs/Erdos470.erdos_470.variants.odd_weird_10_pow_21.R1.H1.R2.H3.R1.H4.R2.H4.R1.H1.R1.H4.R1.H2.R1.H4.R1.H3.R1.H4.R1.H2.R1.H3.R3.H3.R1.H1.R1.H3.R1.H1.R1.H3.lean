import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H3_R1_H1_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H3.R3.H3.R1.H1.R1.H3.R1.H1.R1.H4.lean (via LTS Wiki)
-- Credit: @para1lel (reused seed_cover/extend/scale/Good/smallmod framework, adapted for H3: [3⁴,5^b,41^c,59^d] + 5 tail primes ≥ 61, and [3⁴,5^b,41^c] + 6 tail primes ≥ 63).

/-
For H3 we close two cases:
1. [3⁴, 5^b, 41^c, 59^d] with five tail primes ≥ 61:
   - Subset sums from 9225 and 9+27 leave only excesses t ∈ {2, 7, 11, 22}.
   - Since 3 ∣ σ(n) contradicts t ∉ 3ℕ, we get b even, c ≥ 2, and d ≥ 2.
   - n < 10²¹ leaves only (b=2,c=2,d=2) and (b=4,c=2,d=2), with at most one
     squared tail prime (only when b=2).
   - 11 ∣ σ(81) = 121 and 2 ∣ σ(n) force t = 2.
   - Placing the squared prime first (if any) fails `smallmod` for every prime.
2. [3⁴, 5^b, 41^c] with six tail primes ≥ 63 (hence ≥ 67):
   - The same Good/subset-sum bound gives t ∈ {2, 7, 11, 22} and 3 ∤ σ(n).
   - For primes p > 3, 3 ∤ σ(p^e) rules out odd e when p ≡ 2 (mod 3) and
     rules out e = 2 when p ≡ 1 (mod 3).
   - n < 10²¹ forces c = 2, b ∈ {2, 4, 6}, and at most one tail prime ≡ 2 (mod 3)
     (only when b = 2, with exponent 2; all other tail primes ≡ 1 (mod 3) have
     exponent 1).
   - 11 ∣ σ(81) and 2 ∣ σ(n) force t = 2.
   - Abundance upper bounds restrict the first two primes (or (q₂, p₁)) to tiny
     finite boxes, and every surviving pair fails `smallmod`.
-/

namespace CaseH3

open Finset ArithmeticFunction

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton,
    add_comm]

private def Limited (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 37 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 160) : List ℕ :=
  [[], [1], [], [3], [1,3], [5], [1,5], [], [3,5], [1,3,5], [1,9], [], [3,9], [1,3,9], [5,9], [1,5,9],
    [1,15], [3,5,9], [1,3,5,9], [1,3,15], [5,15], [1,5,15], [], [3,5,15], [1,3,5,15], [1,9,15], [1,25],
    [3,9,15], [1,3,9,15], [5,9,15], [1,5,9,15], [1,5,25], [3,5,9,15], [1,3,5,9,15], [1,3,5,25],
    [1,9,25], [], [3,9,25], [1,3,9,25], [5,9,25], [1,5,9,25], [1,15,25], [3,5,9,25], [1,3,5,9,25],
    [1,3,15,25], [5,15,25], [1,5,15,25], [1,5,41], [3,5,15,25], [1,3,5,15,25], [1,9,15,25], [1,9,41],
    [3,9,15,25], [1,3,9,15,25], [5,9,15,25], [1,5,9,15,25], [1,5,9,41], [3,5,9,15,25], [1,3,5,9,15,25],
    [1,3,5,9,41], [1,3,15,41], [5,15,41], [1,5,15,41], [1,3,5,9,45], [3,5,15,41], [1,3,5,15,41],
    [1,9,15,41], [1,25,41], [3,9,15,41], [1,3,9,15,41], [5,9,15,41], [1,5,9,15,41], [1,5,25,41],
    [3,5,9,15,41], [1,3,5,9,15,41], [1,3,5,25,41], [1,9,25,41], [3,5,9,15,45], [3,9,25,41],
    [1,3,9,25,41], [5,9,25,41], [1,5,9,25,41], [1,15,25,41], [3,5,9,25,41], [1,3,5,9,25,41],
    [1,3,15,25,41], [5,15,25,41], [1,5,15,25,41], [1,3,5,9,25,45], [3,5,15,25,41], [1,3,5,15,25,41],
    [1,9,15,25,41], [1,5,41,45], [3,9,15,25,41], [1,3,9,15,25,41], [5,9,15,25,41], [1,5,9,15,25,41],
    [3,9,15,25,45], [3,5,9,15,25,41], [1,3,5,9,15,25,41], [1,5,9,15,25,45], [1,5,9,41,45],
    [3,5,9,15,25,45], [1,3,5,9,15,25,45], [1,3,5,9,41,45], [1,3,15,41,45], [5,15,41,45],
    [1,5,15,41,45], [1,3,5,9,15,75], [3,5,15,41,45], [1,3,5,15,41,45], [1,9,15,41,45], [1,25,41,45],
    [3,9,15,41,45], [1,3,9,15,41,45], [5,9,15,41,45], [1,5,9,15,41,45], [1,5,25,41,45],
    [3,5,9,15,41,45], [1,3,5,9,15,41,45], [1,3,5,25,41,45], [1,9,25,41,45], [1,5,41,75],
    [3,9,25,41,45], [1,3,9,25,41,45], [5,9,25,41,45], [1,5,9,25,41,45], [1,15,25,41,45],
    [3,5,9,25,41,45], [1,3,5,9,25,41,45], [1,3,15,25,41,45], [5,15,25,41,45], [1,5,15,25,41,45],
    [1,3,5,9,15,25,75], [3,5,15,25,41,45], [1,3,5,15,25,41,45], [1,9,15,25,41,45], [1,5,15,41,75],
    [3,9,15,25,41,45], [1,3,9,15,25,41,45], [5,9,15,25,41,45], [1,5,9,15,25,41,45], [1,25,41,75],
    [3,5,9,15,25,41,45], [1,3,5,9,15,25,41,45], [5,9,15,41,75], [1,5,9,15,41,75], [1,5,25,41,75],
    [3,5,9,15,41,75], [1,3,5,9,15,41,75], [1,3,5,25,41,75], [1,9,25,41,75], [3,5,9,15,45,75],
    [3,9,25,41,75], [1,3,9,25,41,75], [5,9,25,41,75], [1,5,9,25,41,75], [1,15,25,41,75],
    [3,5,9,25,41,75], [1,3,5,9,25,41,75]][i.val]!

private lemma seed_cover (t : ℕ) (ht : t ≤ 159) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22 ∧ t ≠ 36) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 9225 ∧ d ≤ 75) ∧ ∑ d ∈ s, d = t := by
  have check : ∀ i : Fin 160, (i.val ≠ 2 ∧ i.val ≠ 7 ∧ i.val ≠ 11 ∧ i.val ≠ 22 ∧ i.val ≠ 36) →
      (seed i).Nodup ∧ (∀ d ∈ seed i, d ∣ 9225 ∧ d ≤ 75) ∧ (seed i).sum = i.val := by
    decide +kernel
  let i : Fin 160 := ⟨t, by omega⟩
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

private lemma base_cover : Covers 9225 3075 := by
  have h : Limited 9225 75 159 := fun t hl hu => seed_cover t hu (by omega)
  have h := extend h 123 (by decide)
  have h := extend h 205 (by decide)
  have h := extend h 225 (by decide)
  have h := extend h 369 (by decide)
  have h := extend h 615 (by decide)
  have h := extend h 1025 (by decide)
  have h := extend h 1845 (by decide)
  intro t hl hu
  obtain ⟨s, hd, hs⟩ := h t hl (le_trans hu (by decide))
  exact ⟨s, fun d hds => (hd d hds).1, hs⟩

private lemma Represents.lift {m n t : ℕ} (ht : Represents m t) (hd : m ∣ n) :
    Represents n t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, fun d hds => (hs d hds).trans hd, he⟩

private lemma small {m t : ℕ} (hm : 9225 ∣ m) (ht : t ≤ 159) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22 ∧ t ≠ 36) :
    Represents m t := by
  obtain ⟨s, hd, hs⟩ := seed_cover t ht hg
  exact ⟨s, fun d hds => (hd d hds).1.trans hm, hs⟩

private lemma combine {m v p x y : ℕ} (hp : 0 < p) (hv : v ∣ m) (hvp : ¬p ∣ v)
    (hx : Represents v x) (hy : Represents m y) : Represents (m*p) (x+p*y) := by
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

private lemma digits3 : Digits 3 5 := by
  let f : Fin 3 → List ℕ := fun i =>
    [[], [1], [5]][i.val]!
  have h : ∀ i : Fin 3, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 5) ∧
      (f i).sum ≤ 77 ∧ (f i).sum % 3 = i.val := by decide +kernel
  intro t
  let i : Fin 3 := ⟨t % 3, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits5 : Digits 5 9 := by
  let f : Fin 5 → List ℕ := fun i =>
    [[], [1], [3,9], [3], [1,3]][i.val]!
  have h : ∀ i : Fin 5, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 9) ∧
      (f i).sum ≤ 77 ∧ (f i).sum % 5 = i.val := by decide +kernel
  intro t
  let i : Fin 5 := ⟨t % 5, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits41 : Digits 41 225 := by
  let f : Fin 41 → List ℕ := fun i =>
    [[], [1], [1,3,5,9,25], [3], [1,3], [5], [1,5], [3,5,15,25], [3,5], [1,3,5], [1,9], [3,9,15,25], [3,9],
    [1,3,9], [5,9], [1,5,9], [1,15], [3,5,9], [1,3,5,9], [1,3,15], [5,15], [1,5,15], [1,3,5,9,45],
    [3,5,15], [1,3,5,15], [1,9,15], [1,25], [3,9,15], [1,3,9,15], [5,9,15], [1,5,9,15], [1,5,25],
    [3,5,9,15], [1,3,5,9,15], [1,3,5,25], [1,9,25], [3,5,9,15,45], [3,9,25], [1,3,9,25], [5,9,25],
    [1,5,9,25]][i.val]!
  have h : ∀ i : Fin 41, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 225) ∧
      (f i).sum ≤ 77 ∧ (f i).sum % 41 = i.val := by decide +kernel
  intro t
  let i : Fin 41 := ⟨t % 41, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma scale_initial {m hi p v : ℕ} (h : Covers m hi) (hp : 0 < p)
    (hd : Digits p v) (hv : v ∣ m) (hvp : ¬ p ∣ v) (hl : 37*p + 77 ≤ hi) (e : ℕ) :
    Covers (m * p^e) (hi * p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro t lo hu
    by_cases sm : t ≤ hi
    · exact (h t lo sm).lift (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    obtain ⟨d,dl,de,ds⟩ := hd t
    obtain ⟨u,he⟩ := (Nat.modEq_iff_dvd' (by omega : d ≤ t)).mp de
    have ht : d + p*u = t := by omega
    have low : 37 ≤ u := Nat.le_of_mul_le_mul_left (by rw [mul_comm p 37]; omega) hp
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    rw [← ht]
    exact combine hp (dvd_mul_of_dvd_left hv _) hvp ds (ih u low high)

private lemma scale {m hi p : ℕ} (h : Covers m hi) (hm : 9225 ∣ m)
    (hp : 0 < p) (hm' : ¬ p ∣ m) (hl : 2*p + 37 ≤ hi) (e : ℕ) :
    Covers (m * p^e) (hi * p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro t lo hu
    by_cases sm : t ≤ hi
    · exact (h t lo sm).lift (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    let u := (t-37)/p
    let d := (t-37)%p + 37
    have hd : d < p+37 := Nat.add_lt_add_right (Nat.mod_lt _ hp) _
    have ld : 37 ≤ d := by unfold d; omega
    have ht : d + p*u = t := by
      unfold d u
      have := Nat.mod_add_div (t-37) p
      omega
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    have step {w : ℕ} (hw : w ≤ u) (hg : w ≠ 2 ∧ w ≠ 7 ∧ w ≠ 11 ∧ w ≠ 22 ∧ w ≠ 36) :
        Represents (m*p^e) w := by
      by_cases low : 37 ≤ w
      · exact ih w low (hw.trans high)
      exact small (dvd_mul_of_dvd_left hm _) (by omega) hg
    by_cases hg : u ≠ 2 ∧ u ≠ 7 ∧ u ≠ 11 ∧ u ≠ 22 ∧ u ≠ 36
    · rw [← ht]
      exact combine hp (dvd_mul_right _ _) hm' (h d ld (by omega)) (step le_rfl hg)
    · have he : d+p+p*(u-1) = t := by
        rw [Nat.mul_sub, mul_one]
        have : p ≤ p*u := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [← he]
      exact combine hp (dvd_mul_right _ _) hm' (h (d+p) (by omega) (by omega))
        (step (Nat.sub_le _ _) (by omega))

private def Good (m : ℕ) := 9225 ∣ m ∧ ∃ hi, Covers m hi ∧ 3 * hi = m

private lemma Good.mul {m p : ℕ} (h : Good m) (hp : p.Prime) (cp : p.Coprime m)
    (hl : 3*(2*p + 37) ≤ m) (e : ℕ) : Good (m*p^e) := by
  obtain ⟨hm,hi,h,he⟩ := h
  refine ⟨dvd_mul_of_dvd_left hm _, hi*p^e,
    scale h hm hp.pos (hp.coprime_iff_not_dvd.mp cp) (by omega) e, ?_⟩
  rw [← mul_assoc, he]

private lemma base3_good {b c : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) : Good (81 * 5^b * 41^c) := by
  have h₀ := scale_initial base_cover (by decide : 0 < 3) digits3
    (by decide) (by decide) (by decide) 2
  have h₁ := scale_initial h₀ (by decide : 0 < 5) digits5 (by decide) (by decide)
    (by decide) (b-2)
  have h₂ := scale_initial h₁ (by decide : 0 < 41) digits41
    (dvd_mul_of_dvd_left (by decide) _) (by decide)
    (le_trans (by decide : 37*41+77 ≤ 3075*3^2) (Nat.le_mul_of_pos_right _ (by positivity))) (c-1)
  have hm : 9225 * 3^2 * 5^(b-2) * 41^(c-1) = 81 * 5^b * 41^c := by
    have h₅ : 5^b = 5^2*5^(b-2) := by rw [← pow_add, Nat.add_sub_of_le hb]
    have h₄₁ : 41^c = 41^1*41^(c-1) := by rw [← pow_add, Nat.add_sub_of_le hc]
    rw [h₅,h₄₁]; ring
  rw [hm] at h₂
  have hd : 9225 ∣ 81*5^b*41^c := by
    rw [← hm]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  exact ⟨hd,_,h₂,by rw [← hm]; ring⟩

private lemma base3_coprime {p : ℕ} (hp : p.Prime) (hl : 41 < p) (b c : ℕ) :
    p.Coprime (81 * 5^b * 41^c) := by
  apply hp.coprime_iff_not_dvd.mpr
  simp only [hp.dvd_mul]
  rintro ((h|h)|h)
  · change p ∣ 3^4 at h
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) hl (hp.dvd_of_dvd_pow h)

private lemma sigma_base3 (b c : ℕ) :
    sigma 1 (81 * 5^b * 41^c) = 121 * sigma 1 (5^b) * sigma 1 (41^c) := by
  have cp : (81*5^b).Coprime (41^c) := ((by decide : Nat.Coprime 81 41).mul_left
    ((by decide : Nat.Coprime 5 41).pow_left b)).pow_right c
  have sq : sigma 1 81 = 121 :=
    (sigma_one_apply_prime_pow (i := 4) (by decide : Nat.Prime 3)).trans (by decide)
  rw [isMultiplicative_sigma.map_mul_of_coprime cp,
    isMultiplicative_sigma.map_mul_of_coprime ((by decide : Nat.Coprime 81 5).pow_right b), sq]

private lemma represented_excess {n t : ℕ} (hn : n.Weird) (h : sigma 1 n = 2 * n + t)
    {s : Finset ℕ} (hd : s ⊆ n.properDivisors) (hs : ∑ d ∈ s, d = t) : False := by
  apply hn.2
  refine ⟨hn.1.pos, n.properDivisors \ s, sdiff_subset, ?_⟩
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  have := sum_sdiff (f := fun d => d) hd
  omega

private lemma upper_one {p : ℕ} (hp : p.Prime) (u : ℕ) (pl : u + 1 ≤ p) (e : ℕ) :
    u * sigma 1 (p ^ e) ≤ (u+1) * p ^ e := by
  have bound : sigma 1 (p ^ e) * (p - 1) ≤ p ^ e * p := by
    rw [sigma_one_apply_prime_pow hp, geom_sum_mul_of_one_le hp.one_le, pow_succ]
    exact Nat.sub_le _ _
  apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt hp.one_lt)
  have coeff : u * p ≤ (u+1) * (p - 1) := by
    have : p - 1 + 1 = p := by omega
    nlinarith [congrArg (fun x => u*x) this]
  calc
    _ = u * (sigma 1 (p ^ e) * (p - 1)) := by ring
    _ ≤ u * (p ^ e * p) := Nat.mul_le_mul_left _ bound
    _ = u * p * p ^ e := by ring
    _ ≤ (u+1) * (p - 1) * p ^ e := Nat.mul_le_mul_right _ coeff
    _ = _ := by ring

private lemma deficient_bound {n x : ℕ} (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hx : x ∣ n) (lt : x < n) : sigma 1 x < 2*x := by
  have hs : ∑ i ∈ x.properDivisors, i < x := hd x (Nat.mem_properDivisors.mpr ⟨hx,lt⟩)
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private def smallmod (M L : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_,_ => false
  | fuel+1,u,v,a,b =>
    decide (0 < b ∧ b + v*L < M) ||
      smallmod M L fuel v (u%v) b ((a+M-(u/v*b)%M)%M)

private lemma smallmod_sound {M L z : ℕ} (hm : 0 < M) (hz : z ≤ L) (k u v a b : ℕ)
    (hu : M ∣ u*z+a) (hv : M ∣ v*z+b) (hc : smallmod M L k u v a b = true) : False := by
  induction k generalizing u v a b with
  | zero => simp [smallmod] at hc
  | succ k ih =>
    rw [smallmod,Bool.or_eq_true,decide_eq_true_eq] at hc
    rcases hc with ⟨bp,lt⟩|h
    · have hl := Nat.le_of_dvd (Nat.add_pos_right _ bp) hv
      exact lt.not_ge (hl.trans (by rw [add_comm]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hz) _))
    refine ih _ _ _ _ hv ?_ h
    let w := (u/v*b)%M
    have wl : w ≤ a+M := (Nat.mod_lt _ hm).le.trans (by omega)
    have hw : M ∣ u%v*z+(a+M-w) := by
      apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hv (u/v))).mpr
      have h₁ := congrArg (fun t => t*z) (Nat.mod_add_div u v)
      have h₂ : w+M*(u/v*b/M) = u/v*b := Nat.mod_add_div _ _
      have h₃ := Nat.sub_add_cancel wl
      have h₄ : u%v*z+(a+M-w)+u/v*(v*z+b) = u*z+a + M*(1+u/v*b/M) := by
        linarith only [h₁,h₂,h₃]
      rw [h₄]
      exact dvd_add hu (dvd_mul_right _ _)
    rw [Nat.dvd_iff_mod_eq_zero] at hw ⊢
    rw [Nat.add_mod,Nat.mod_mod]
    rw [Nat.add_mod] at hw
    exact hw

private lemma twice {a : ℕ} (o : Odd a) : 2 ∣ a+1 := by
  obtain ⟨k,h⟩ := o
  omega

private def early (a b : ℕ) := smallmod b (10^21/a) 32 b a 0 1

private lemma early_sound {a b z : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : a*z < 10^21)
    (hd : b ∣ a*z+1) (h : early a b = true) : False := by
  have hz : z ≤ 10^21/a := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact hn.le)
  have hu : b ∣ b*z + 0 := by rw [add_zero]; exact dvd_mul_right _ _
  exact smallmod_sound hb hz _ _ _ _ _ hu hd h

private def geom (x e : ℕ) := if e=1 then x+1 else 1+x+x^2

private lemma sq_sigma {p : ℕ} (hp : p.Prime) : sigma 1 (p^2) = geom p 2 := by
  rw [sigma_one_apply_prime_pow hp]
  simp [geom,sum_range_succ]

private lemma no_factor {a : ℕ} (ha : a.Prime) (hl : 39 ≤ a) : ¬11 ∣ a := by
  intro h
  exact (by omega : 11 ≠ a) ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) ha).mp h)

private lemma gaps_of_good {m s l t : ℕ} (gs : Good (m * s^l))
    (hw : (m * s^l).Weird) (he : sigma 1 (m * s^l) = 2 * (m * s^l) + t)
    (ht : 0 < t) (hu : 3 * t ≤ m * s^l) (h81 : 81 ∣ m * s^l) :
    t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22 := by
  by_contra! exc
  have hrep : Represents (m * s^l) t := by
    by_cases ge : 37 ≤ t
    · obtain ⟨_, hi', cover, hhi⟩ := gs
      exact cover t ge (by omega)
    by_cases sm : t = 36
    · have h₀ : Represents 81 36 := ⟨{9, 27}, by decide, by decide⟩
      rw [sm]
      exact h₀.lift h81
    exact small gs.1 (by omega) (by omega)
  obtain ⟨z, dz, st⟩ := hrep
  apply represented_excess hw he _ st
  intro u h
  have ul : u ≤ t := by
    rw [← st]
    exact single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) h
  exact Nat.mem_properDivisors.mpr ⟨dz u h, lt_of_le_of_lt ul (by omega : t < m * s^l)⟩

/-! ### Part 1: [3⁴, 5^b, 41^c, 59^d] with 5 tail primes ≥ 61 -/

private def core59 (b c d : ℕ) := 81 * 5^b * 41^c * 59^d

private lemma lower59 {u v w b c d : ℕ} (hb : u ≤ b) (hc : v ≤ c) (hd : w ≤ d) :
    core59 u v w ≤ core59 b c d :=
  Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left 81 (Nat.pow_le_pow_right (by decide : 0 < 5) hb))
    (Nat.pow_le_pow_right (by decide) hc)) (Nat.pow_le_pow_right (by decide) hd)

private lemma core59_good {b c : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) (d : ℕ) : Good (core59 b c d) := by
  have good := base3_good hb hc
  have hl := Nat.le_of_dvd (by positivity) good.1
  exact good.mul (by decide : Nat.Prime 59) (base3_coprime (by decide) (by decide) b c) (by omega) d

private lemma core59_coprime {p : ℕ} (hp : p.Prime) (hl : 59 < p) (b c d : ℕ) :
    p.Coprime (core59 b c d) :=
  (base3_coprime hp (by omega) b c).mul_right
    (((Nat.coprime_primes hp (by decide : Nat.Prime 59)).mpr (by omega)).pow_right d)

private lemma sigma_core59 (b c d : ℕ) :
    sigma 1 (core59 b c d) = 121 * sigma 1 (5^b) * sigma 1 (41^c) * sigma 1 (59^d) := by
  unfold core59
  rw [isMultiplicative_sigma.map_mul_of_coprime
    ((base3_coprime (by decide : Nat.Prime 59) (by decide) b c).symm.pow_right d), sigma_base3]

private def Pairs59 (A B : ℕ) : Prop :=
  (A = 11849411025 ∧ B = 22885387393) ∨ (A = 296235275625 ∧ B = 576564114643)

private lemma prefix_cases59 {b c d : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (sm : core59 b c d * 61^5 < 10^21) (bad : ¬ 3 ∣ sigma 1 (core59 b c d)) :
    Pairs59 (core59 b c d) (sigma 1 (core59 b c d)) := by
  have bc : b < 6 := by
    by_contra! ge
    exact (by decide : ¬ core59 6 2 2 * 61^5 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower59 ge hc hd)) sm)
  have cc : c < 4 := by
    by_contra! ge
    exact (by decide : ¬ core59 2 4 2 * 61^5 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower59 hb ge hd)) sm)
  have dc : d < 4 := by
    by_contra! ge
    exact (by decide : ¬ core59 2 2 4 * 61^5 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower59 hb hc ge)) sm)
  have ce : c = 2 := by
    by_contra! ne
    rw [sigma_core59, show c = 3 by omega,
      sigma_one_apply_prime_pow (by decide : Nat.Prime 41)] at bad
    exact bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _)
  have de : d = 2 := by
    by_contra! ne
    rw [sigma_core59, show d = 3 by omega,
      sigma_one_apply_prime_pow (by decide : Nat.Prime 59)] at bad
    exact bad (dvd_mul_of_dvd_right (by decide) _)
  subst c d
  rw [sigma_core59,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 41),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 59)] at bad ⊢
  rcases (show b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 by omega) with rfl | rfl | rfl | rfl
  · left; decide
  · exact (bad (by decide)).elim
  · right; decide
  · exact (bad (by decide)).elim

private def screen59 (A B e : ℕ) := (List.range 100).all fun i =>
  let x := 61 + i
  let a := A * x^e
  decide (10^21 ≤ a * 61^4 ∨ (e = 1 ∧ 10^21 ≤ a * x^4)) ||
    early a (8 * (B * geom x e)) || decide (¬ x.Prime)

private lemma checked59 {A B e : ℕ} (pair : Pairs59 A B) (ee : e = 1 ∨ e = 2)
    (small : e = 2 → A < 296235275625) : screen59 A B e = true := by
  rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases ee with rfl | rfl <;> decide +kernel
  · have he : e = 1 := by omega
    subst e
    decide +kernel

private lemma screened59 {A B x e p q r s : ℕ} (pair : Pairs59 A B) (ee : e = 1 ∨ e = 2)
    (small : e = 2 → A < 296235275625) (hp : x.Prime)
    (xl : 61 ≤ x) (pl : 61 ≤ p) (xp : e = 1 → x < p) (pq : p < q) (qr : q < r) (rs : r < s)
    (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (hn : A * x^e * p * q * r * s < 10^21)
    (eq : B * geom x e * (p+1) * (q+1) * (r+1) * (s+1) = 2 * (A * x^e * p * q * r * s) + 2) :
    False := by
  have check := checked59 pair ee small
  obtain ⟨al, bl⟩ : 11849411025 ≤ A ∧ 0 < B := by rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  let a := A * x^e
  let b := B * geom x e
  have ha : 0 < a := Nat.mul_pos (by omega) (by positivity)
  have hb : 0 < b := by unfold b geom; split <;> positivity
  have bound (v : ℕ) (vp : v ≤ p) : a * v^4 < 10^21 := by
    rw [show a * v^4 = a * v * v * v * v by ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left a vp) (by omega)) (by omega)) (by omega)) hn
  have bx := bound 61 pl
  have xu : x < 161 := by
    by_contra! ge
    rcases ee with he | he
    · have big : 11849411025 * 161 ≤ a := by
        unfold a; rw [he, pow_one]; exact Nat.mul_le_mul al ge
      exact (by decide : ¬ 11849411025 * 161 * 161^4 < 10^21)
        (lt_of_le_of_lt (Nat.mul_le_mul big (Nat.pow_le_pow_left ge _)) (bound x (xp he).le))
    · have big : 11849411025 * 161^2 ≤ a := by
        unfold a; rw [he]; exact Nat.mul_le_mul al (Nat.pow_le_pow_left ge 2)
      exact (by decide : ¬ 11849411025 * 161^2 * 61^4 < 10^21)
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ big) bx)
  have c := List.all_eq_true.mp check (x - 61) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le xl] at c
  simp only [Bool.or_eq_true, decide_eq_true_eq] at c
  rcases c with ((cc | ⟨e1, cc⟩) | cc) | cc
  · exact bx.not_ge cc
  · exact (bound x (xp e1).le).not_ge cc
  case inr => exact cc hp
  have dv : b * 2 * 2 * 2 * 2 ∣ b * (p+1) * (q+1) * (r+1) * (s+1) := Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl _)
      (twice op)) (twice oq)) (twice or')) (twice os)
  change b * (p+1) * (q+1) * (r+1) * (s+1) = 2 * (a * p * q * r * s) + 2 at eq
  rw [eq, show b * 2 * 2 * 2 * 2 = 2 * (8 * b) by ring,
    show 2 * (a * p * q * r * s) + 2 = 2 * (a * (p * q * r * s) + 1) by ring] at dv
  have hd := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) dv
  have hn' : a * (p * q * r * s) < 10^21 := by simpa only [← mul_assoc] using hn
  exact early_sound ha (by positivity) hn' hd cc

private lemma by_powers59 {A B x p q r s f i j k l t : ℕ} (pair : Pairs59 A B)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (xl : 61 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (rs : r < s)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (deg : f+i+j+k+l ≤ 6) (dg : 296235275625 ≤ A → f+i+j+k+l ≤ 5)
    (gaps : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22)
    (hn : A*x^f*p^i*q^j*r^k*s^l < 10^21)
    (eq : B*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)*sigma 1 (s^l) =
      2*(A*x^f*p^i*q^j*r^k*s^l)+t) : False := by
  obtain ⟨na, db11⟩ : ¬11 ∣ A ∧ 11 ∣ B := by rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have ds11 : 11 ∣ 2*(A*x^f*p^i*q^j*r^k*s^l) + t := by
    rw [← eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left db11 (sigma 1 (x^f))) (sigma 1 (p^i)))
      (sigma 1 (q^j))) (sigma 1 (r^k))) (sigma 1 (s^l))
  have t_ne11 : t ≠ 11 ∧ t ≠ 22 := by
    have pr : Nat.Prime 11 := by decide
    have bad11 (hd : 11 ∣ t) : False := by
      have n11 : 11 ∣ 2*(A*x^f*p^i*q^j*r^k*s^l) := (Nat.dvd_add_left hd).mp ds11
      simp only [pr.dvd_mul] at n11
      rcases n11 with a|(((((a|a)|a)|a)|a)|a)
      · exact (by decide : ¬11 ∣ 2) a
      · exact na a
      · exact no_factor hx (by omega) (pr.dvd_of_dvd_pow a)
      · exact no_factor hp (by omega) (pr.dvd_of_dvd_pow a)
      · exact no_factor hq (by omega) (pr.dvd_of_dvd_pow a)
      · exact no_factor hr (by omega) (pr.dvd_of_dvd_pow a)
      · exact no_factor hs (by omega) (pr.dvd_of_dvd_pow a)
    exact ⟨fun h => bad11 (by rw [h]), fun h => bad11 (by rw [h]; decide)⟩
  have tt : t = 2 := by
    have h2 : 2 ∣ 2*(A*x^f*p^i*q^j*r^k*s^l) + t := by
      rw [← eq]
      by_cases hf1 : f = 1
      · rw [hf1, pow_one, sigma_prime hx]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (twice ox) B) _) _) _) _
      · have hp1 : i = 1 := by omega
        rw [hp1, pow_one, sigma_prime hp]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (twice op) _) _) _) _
    omega
  subst t
  rcases (show f=2 ∨ i=2 ∨ j=2 ∨ k=2 ∨ l=2 ∨ f+i+j+k+l=5 by omega) with e|e|e|e|e|e
  · rw [show f=2 by omega, show i=1 by omega, show j=1 by omega, show k=1 by omega, show l=1 by omega] at eq hn
    simp only [pow_one, sq_sigma hx, sigma_prime hp, sigma_prime hq, sigma_prime hr, sigma_prime hs] at eq hn
    exact screened59 pair (Or.inr rfl) (by omega) hx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) op oq or' os hn eq
  · rw [show f=1 by omega, show i=2 by omega, show j=1 by omega, show k=1 by omega, show l=1 by omega] at eq hn
    simp only [pow_one, sigma_prime hx, sq_sigma hp, sigma_prime hq, sigma_prime hr, sigma_prime hs] at eq hn
    exact screened59 pair (Or.inr rfl) (by omega) hp (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ox oq or' os (by convert hn using 1; ring) (by convert eq using 1 <;> ring)
  · rw [show f=1 by omega, show i=1 by omega, show j=2 by omega, show k=1 by omega, show l=1 by omega] at eq hn
    simp only [pow_one, sigma_prime hx, sigma_prime hp, sq_sigma hq, sigma_prime hr, sigma_prime hs] at eq hn
    exact screened59 pair (Or.inr rfl) (by omega) hq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ox op or' os (by convert hn using 1; ring) (by convert eq using 1 <;> ring)
  · rw [show f=1 by omega, show i=1 by omega, show j=1 by omega, show k=2 by omega, show l=1 by omega] at eq hn
    simp only [pow_one, sigma_prime hx, sigma_prime hp, sigma_prime hq, sq_sigma hr, sigma_prime hs] at eq hn
    exact screened59 pair (Or.inr rfl) (by omega) hr (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ox op oq os (by convert hn using 1; ring) (by convert eq using 1 <;> ring)
  · rw [show f=1 by omega, show i=1 by omega, show j=1 by omega, show k=1 by omega, show l=2 by omega] at eq hn
    simp only [pow_one, sigma_prime hx, sigma_prime hp, sigma_prime hq, sigma_prime hr, sq_sigma hs] at eq hn
    exact screened59 pair (Or.inr rfl) (by omega) hs (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ox op oq or' (by convert hn using 1; ring) (by convert eq using 1 <;> ring)
  · rw [show f=1 by omega, show i=1 by omega, show j=1 by omega, show k=1 by omega, show l=1 by omega] at eq hn
    simp only [pow_one, sigma_prime hx, sigma_prime hp, sigma_prime hq, sigma_prime hr, sigma_prime hs] at eq hn
    exact screened59 pair (Or.inl rfl) (by omega) hx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) op oq or' os (by simpa only [pow_one] using hn) (by simpa only [pow_one, geom, if_true] using eq)

private lemma exclude59 {b c d x p q r s f i j k l : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (xl : 61 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (rs : r < s)
    (hn : core59 b c d * x^f * p^i * q^j * r^k * s^l < 10^21)
    (hw : (core59 b c d * x^f * p^i * q^j * r^k * s^l).Weird)
    (hdef : ∀ u ∈ (core59 b c d * x^f * p^i * q^j * r^k * s^l).properDivisors, u.Deficient) : False := by
  have cx := core59_coprime hx (by omega) b c d
  have cp := (core59_coprime hp (by omega) b c d).mul_right
    (((Nat.coprime_primes hp hx).mpr xp.ne').pow_right f)
  have cq := ((core59_coprime hq (by omega) b c d).mul_right
    (((Nat.coprime_primes hq hx).mpr (xp.trans pq).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := (((core59_coprime hr (by omega) b c d).mul_right
    (((Nat.coprime_primes hr hx).mpr (xp.trans (pq.trans qr)).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  have cs := ((((core59_coprime hs (by omega) b c d).mul_right
    (((Nat.coprime_primes hs hx).mpr (by omega)).pow_right f)).mul_right
    (((Nat.coprime_primes hs hp).mpr (by omega)).pow_right i)).mul_right
    (((Nat.coprime_primes hs hq).mpr (by omega)).pow_right j)).mul_right
    (((Nat.coprime_primes hs hr).mpr rs.ne').pow_right k)
  let m := core59 b c d * x^f * p^i * q^j * r^k
  have lx := xl.trans (Nat.le_self_pow hf.ne' x)
  have lp := (show 61 ≤ p by omega).trans (Nat.le_self_pow hi.ne' p)
  have lq := (show 61 ≤ q by omega).trans (Nat.le_self_pow hj.ne' q)
  have lr := (show 61 ≤ r by omega).trans (Nat.le_self_pow hk.ne' r)
  have lm : 4898475 ≤ core59 b c d := lower59 hb hc hd
  have mx := Nat.mul_le_mul lm lx
  have mp := Nat.mul_le_mul mx lp
  have mq := Nat.mul_le_mul mp lq
  have mr := Nat.mul_le_mul mq lr
  have qu : q < 20000 := by
    by_contra! ge
    have qq := ge.trans (Nat.le_self_pow hj.ne' q)
    have rr := (ge.trans qr.le).trans (Nat.le_self_pow hk.ne' r)
    have ss := (ge.trans (qr.trans rs).le).trans (Nat.le_self_pow hl.ne' s)
    exact (by decide : ¬4898475*61*61*20000*20000*20000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul mp qq) rr) ss) hn)
  have ru : r < 1000000 := by
    by_contra! ge
    have rr := ge.trans (Nat.le_self_pow hk.ne' r)
    have ss := (ge.trans rs.le).trans (Nat.le_self_pow hl.ne' s)
    exact (by decide : ¬4898475*61*61*61*1000000*1000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul mq rr) ss) hn)
  have su : s < 1000000000 := by
    by_contra! ge
    exact (by decide : ¬4898475*61*61*61*61*1000000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul mr (ge.trans (Nat.le_self_pow hl.ne' _))) hn)
  have gx := (core59_good hb hc d).mul hx cx (by omega) f
  have gp := gx.mul hp cp (by omega) i
  have gq := gp.mul hq cq (by omega) j
  have gr := gq.mul hr cr (by omega) k
  have gs : Good (m * s^l) := gr.mul hs cs (by omega) l
  have ab : m * s^l < ∑ u ∈ (m * s^l).properDivisors, u := hw.1
  obtain ⟨t, ht, he⟩ : ∃ t, 0 < t ∧ sigma 1 (m * s^l) = 2 * (m * s^l) + t := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact ⟨(∑ u ∈ (m * s^l).properDivisors, u) - m * s^l, by omega, by omega⟩
  have eq := he
  rw [isMultiplicative_sigma.map_mul_of_coprime (cs.symm.pow_right l)] at eq
  have mp' : 0 < m := lt_of_lt_of_le (by decide) mr
  have ms := deficient_bound hdef (dvd_mul_right m (s^l))
    (lt_mul_of_one_lt_right mp' (hs.one_lt.trans_le (Nat.le_self_pow hl.ne' s)))
  have hu : 3 * t ≤ m * s^l := by
    have upper := Nat.mul_le_mul ms.le (upper_one hs 52 (by omega) l)
    change sigma 1 m * (52 * sigma 1 (s^l)) ≤ 2 * m * (53 * s^l) at upper
    change sigma 1 m * sigma 1 (s^l) = 2 * (m * s^l) + t at eq
    linarith only [eq, upper, Nat.zero_le (m * s^l)]
  have h81 : 81 ∣ m * s^l := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _) _) _) _
  have gaps := gaps_of_good gs hw he ht hu h81
  unfold m at eq
  rw [isMultiplicative_sigma.map_mul_of_coprime (cr.symm.pow_right k),
    isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
    isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i),
    isMultiplicative_sigma.map_mul_of_coprime (cx.symm.pow_right f)] at eq
  have bad : ¬ 3 ∣ sigma 1 (core59 b c d) := by
    intro dv
    have a : 3 ∣ core59 b c d := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (by decide : 3 ∣ 81) _) _) _
    have := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left a (x^f)) (p^i)) (q^j)) (r^k)) (s^l)
    have := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dv (sigma 1 (x^f))) (sigma 1 (p^i)))
      (sigma 1 (q^j))) (sigma 1 (r^k))) (sigma 1 (s^l))
    omega
  have c2 : 2 ≤ c := by
    by_contra! sm
    rw [sigma_core59, show c = 1 by omega, pow_one, sigma_prime (by decide : Nat.Prime 41)] at bad
    exact bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _)
  have d2 : 2 ≤ d := by
    by_contra! sm
    rw [sigma_core59, show d = 1 by omega, pow_one, sigma_prime (by decide : Nat.Prime 59)] at bad
    exact bad (dvd_mul_of_dvd_right (by decide : 3 ∣ 59 + 1) _)
  have al : 11849411025 ≤ core59 b c d := lower59 hb c2 d2
  have bd : core59 b c d * 61^(f+i+j+k+l) < 10^21 := by
    simp only [pow_add, ← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left xl _))
        (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _))
        (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _)) hn
  have smallA : core59 b c d * 61^5 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))) bd
  have deg : f+i+j+k+l ≤ 6 := by
    by_contra! ge
    exact (by decide : ¬11849411025 * 61^7 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul al (Nat.pow_le_pow_right (by decide) (by omega))) bd)
  have dg : 296235275625 ≤ core59 b c d → f+i+j+k+l ≤ 5 := by
    intro big
    by_contra! ge
    exact (by decide : ¬296235275625 * 61^6 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul big (Nat.pow_le_pow_right (by decide) (by omega))) bd)
  exact by_powers59 (prefix_cases59 hb c2 d2 smallA bad) hx hp hq hr hs ox op oq or' os
    xl xp pq qr rs hf hi hj hk hl deg dg gaps hn eq

private lemma close_part1 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3,4,true),(5,2,false),(41,1,false),(59,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 61) ∧ ys.length = 5 →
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
  obtain ⟨xl, xl', hx, ox, hf, xp, pl', hp, op, hi, pq, ql, hq, oq, hj, qr, rl, hr, or', hk, rs, sl, hs, os, hl', hnil⟩ := hy
  obtain ⟨⟨a, u⟩, xs, ha, s₁, rfl⟩ := List.forall₂_cons_left_iff.mp slot
  obtain ⟨⟨v, b⟩, xs, hb, s₂, rfl⟩ := List.forall₂_cons_left_iff.mp s₁
  obtain ⟨⟨w, c⟩, xs, hc, s₃, rfl⟩ := List.forall₂_cons_left_iff.mp s₂
  obtain ⟨⟨y, d⟩, xs, hd, s₄, rfl⟩ := List.forall₂_cons_left_iff.mp s₃
  obtain rfl := List.forall₂_nil_left_iff.mp s₄
  obtain rfl : 3 = a := ha.2.1
  obtain rfl : 5 = v := hb.2.1
  obtain rfl : 41 = w := hc.2.1
  obtain rfl : 59 = y := hd.2.1
  obtain rfl : 4 = u := ha.2.2.2 rfl
  intro n hn hw hdef
  have hn' : n = core59 b c d * x^f * p^i * q^j * r^k * s^l := by
    simp only [n, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude59 hb.2.2.1 hc.2.2.1 hd.2.2.1 hf hi hj hk hl' hx hp hq hr hs ox op oq or' os
    xl (by omega) (by omega) (by omega) (by omega) hn hw hdef

/-! ### Part 2: [3⁴, 5^b, 41^c] with 6 tail primes ≥ 63 (hence ≥ 67) -/

private lemma mod3_exp_cases {p e : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (he : 0 < e) (h3 : ¬ 3 ∣ sigma 1 (p^e)) :
    (p % 3 = 1 ∧ (e = 1 ∨ 3 ≤ e)) ∨ (p % 3 = 2 ∧ (e = 2 ∨ 4 ≤ e)) := by
  have hmod : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · exfalso
    have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp this
    exact hp3 this.symm
  · left
    refine ⟨h1, ?_⟩
    by_contra! hne
    have : e = 2 := by omega
    rw [this, sigma_one_apply_prime_pow hp] at h3
    apply h3
    simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one]
    apply Nat.dvd_of_mod_eq_zero
    rw [show p^2 = p*p by ring, Nat.add_mod, Nat.add_mod, Nat.mul_mod, h1]
    omega
  · right
    refine ⟨h2, ?_⟩
    by_contra! hne
    rcases (show e = 1 ∨ e = 3 by omega) with rfl | rfl
    · rw [pow_one, sigma_prime hp] at h3
      exact h3 (by omega)
    · rw [sigma_one_apply_prime_pow hp] at h3
      apply h3
      simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one]
      apply Nat.dvd_of_mod_eq_zero
      rw [show p^2 = p*p by ring, show p^3 = p*p*p by ring]
      rw [Nat.add_mod, Nat.add_mod, Nat.add_mod, Nat.mul_mod, Nat.mul_mod, h2]
      norm_num; omega

private lemma next_mod1_gt {a : ℕ} (ha : a.Prime) (hm : a % 3 = 1) (hl : 67 ≤ a) :
    (67 < a → 73 ≤ a) ∧ (73 < a → 79 ≤ a) ∧ (79 < a → 97 ≤ a) ∧
    (97 < a → 103 ≤ a) ∧ (103 < a → 109 ≤ a) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; by_contra! lt
    rcases (show a = 70 by omega) with rfl; exact (by decide : ¬Nat.Prime 70) ha
  · intro h; by_contra! lt
    rcases (show a = 76 by omega) with rfl; exact (by decide : ¬Nat.Prime 76) ha
  · intro h; by_contra! lt
    rcases (show a = 82 ∨ a = 85 ∨ a = 88 ∨ a = 91 ∨ a = 94 by omega) with rfl|rfl|rfl|rfl|rfl <;>
      exact (by decide : ¬Nat.Prime _) ha
  · intro h; by_contra! lt
    rcases (show a = 100 by omega) with rfl; exact (by decide : ¬Nat.Prime 100) ha
  · intro h; by_contra! lt
    rcases (show a = 106 by omega) with rfl; exact (by decide : ¬Nat.Prime 106) ha

private lemma mod1_chain_6 {a b c d e f : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (hf : f.Prime)
    (ma : a % 3 = 1) (mb : b % 3 = 1) (mc : c % 3 = 1) (md : d % 3 = 1) (me : e % 3 = 1) (mf : f % 3 = 1)
    (hl : 67 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (hef : e < f) :
    67 * 73 * 79 * 97 * 103 * 109 ≤ a * b * c * d * e * f := by
  have lb : 73 ≤ b := (next_mod1_gt hb mb (by omega)).1 (by omega)
  have lc : 79 ≤ c := (next_mod1_gt hc mc (by omega)).2.1 (by omega)
  have ld : 97 ≤ d := (next_mod1_gt hd md (by omega)).2.2.1 (by omega)
  have le_ : 103 ≤ e := (next_mod1_gt he me (by omega)).2.2.2.1 (by omega)
  have lf : 109 ≤ f := (next_mod1_gt hf mf (by omega)).2.2.2.2 (by omega)
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul hl lb) lc) ld) le_) lf

private lemma mod1_chain_5 {a b c d e : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime)
    (ma : a % 3 = 1) (mb : b % 3 = 1) (mc : c % 3 = 1) (md : d % 3 = 1) (me : e % 3 = 1)
    (hl : 67 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) :
    67 * 73 * 79 * 97 * 103 ≤ a * b * c * d * e := by
  have lb : 73 ≤ b := (next_mod1_gt hb mb (by omega)).1 (by omega)
  have lc : 79 ≤ c := (next_mod1_gt hc mc (by omega)).2.1 (by omega)
  have ld : 97 ≤ d := (next_mod1_gt hd md (by omega)).2.2.1 (by omega)
  have le_ : 103 ≤ e := (next_mod1_gt he me (by omega)).2.2.2.1 (by omega)
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hl lb) lc) ld) le_

private lemma mod1_chain_4 {a b c d : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (ma : a % 3 = 1) (mb : b % 3 = 1) (mc : c % 3 = 1) (md : d % 3 = 1)
    (hl : 67 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    67 * 73 * 79 * 97 ≤ a * b * c * d := by
  have lb : 73 ≤ b := (next_mod1_gt hb mb (by omega)).1 (by omega)
  have lc : 79 ≤ c := (next_mod1_gt hc mc (by omega)).2.1 (by omega)
  have ld : 97 ≤ d := (next_mod1_gt hd md (by omega)).2.2.1 (by omega)
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hl lb) lc) ld

private lemma mod2_ge71 {a : ℕ} (ha : a.Prime) (hm : a % 3 = 2) (hl : 67 ≤ a) : 71 ≤ a := by
  by_contra! lt
  rcases (show a = 68 by omega) with rfl
  exact (by decide : ¬Nat.Prime 68) ha

private lemma mod2_pair_ge {a b : ℕ} (ha : a.Prime) (hb : b.Prime)
    (ma : a % 3 = 2) (mb : b % 3 = 2) (hl : 67 ≤ a) (hab : a < b) :
    71 * 83 ≤ a * b := by
  have la := mod2_ge71 ha ma hl
  have lb : 83 ≤ b := by
    by_contra! lt
    rcases (show b = 74 ∨ b = 77 ∨ b = 80 by omega) with rfl | rfl | rfl <;>
      exact (by decide : ¬Nat.Prime _) hb
  exact Nat.mul_le_mul la lb

private lemma mod1_chain_any {L : List ℕ} (hP : ∀ x ∈ L, x.Prime ∧ x % 3 = 1 ∧ 67 ≤ x)
    (hS : L.Pairwise (· < ·)) (hL : 4 ≤ L.length) :
    (L.length = 4 → 67 * 73 * 79 * 97 ≤ L.prod) ∧
    (L.length = 5 → 67 * 73 * 79 * 97 * 103 ≤ L.prod) ∧
    (L.length = 6 → 67 * 73 * 79 * 97 * 103 * 109 ≤ L.prod) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hP
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hS
    simpa [List.prod_cons, List.prod_nil, mul_one, mul_assoc] using
      mod1_chain_4 hP.1.1 hP.2.1.1 hP.2.2.1.1 hP.2.2.2.1 hP.1.2.1 hP.2.1.2.1 hP.2.2.1.2.1 hP.2.2.2.2.1 hP.1.2.2 hS.1.1 hS.2.1.1 hS.2.2.1
  · intro h
    rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | _⟩⟩⟩⟩⟩ <;> simp at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hP
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hS
    simpa [List.prod_cons, List.prod_nil, mul_one, mul_assoc] using
      mod1_chain_5 hP.1.1 hP.2.1.1 hP.2.2.1.1 hP.2.2.2.1.1 hP.2.2.2.2.1 hP.1.2.1 hP.2.1.2.1 hP.2.2.1.2.1 hP.2.2.2.1.2.1 hP.2.2.2.2.2.1 hP.1.2.2 hS.1.1 hS.2.1.1 hS.2.2.1.1 hS.2.2.2.1
  · intro h
    rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hP
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hS
    simpa [List.prod_cons, List.prod_nil, mul_one, mul_assoc] using
      mod1_chain_6 hP.1.1 hP.2.1.1 hP.2.2.1.1 hP.2.2.2.1.1 hP.2.2.2.2.1.1 hP.2.2.2.2.2.1
        hP.1.2.1 hP.2.1.2.1 hP.2.2.1.2.1 hP.2.2.2.1.2.1 hP.2.2.2.2.1.2.1 hP.2.2.2.2.2.2.1
        hP.1.2.2 hS.1.1 hS.2.1.1 hS.2.2.1.1 hS.2.2.2.1.1 hS.2.2.2.2.1

private def primesMod1 : List ℕ := [67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163]
private def primesMod2 : List ℕ := [71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269]

private def screen_k20 (A B : ℕ) : Bool :=
  primesMod1.all fun u =>
    decide (136 ≤ u) ||
    primesMod1.all fun v =>
      decide (v ≤ u ∨ B * (u+1) * (v+1)^5 ≤ 2 * A * u * v^5) ||
      early (A * u * v) (8 * B * (u+1) * (v+1))

private def screen_k21 (A B : ℕ) : Bool :=
  primesMod2.all fun q =>
    primesMod1.all fun p =>
      decide (B * (1 + q + q^2) * (p+1)^5 ≤ 2 * A * q^2 * p^5) ||
      early (A * q^2 * p) (8 * B * (1 + q + q^2) * (p+1))

private lemma checked_k20_2 : screen_k20 3404025 6462973 = true := by decide +kernel
private lemma checked_k20_4 : screen_k20 85100625 162825223 = true := by decide +kernel
private lemma checked_k20_6 : screen_k20 2127515625 4071881473 = true := by decide +kernel
private lemma checked_k21_2 : screen_k21 3404025 6462973 = true := by decide +kernel

private lemma mem_primesMod1 {p : ℕ} (hp : p.Prime) (hm : p % 3 = 1) (hl : 67 ≤ p) (hu : p < 171) :
    p ∈ primesMod1 := by
  have : ∀ x : Fin 171, x.val.Prime → x.val % 3 = 1 → 67 ≤ x.val → x.val ∈ primesMod1 := by
    decide +kernel
  exact this ⟨p, hu⟩ hp hm hl

private lemma mem_primesMod2 {q : ℕ} (hq : q.Prime) (hm : q % 3 = 2) (hl : 67 ≤ q) (hu : q < 276) :
    q ∈ primesMod2 := by
  have : ∀ x : Fin 276, x.val.Prime → x.val % 3 = 2 → 67 ≤ x.val → x.val ∈ primesMod2 := by
    decide +kernel
  exact this ⟨q, hu⟩ hq hm hl

private lemma ratio_le_step {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : (b + 1) * a ≤ (a + 1) * b := by
  nlinarith

private lemma close_k20 {A B p1 p2 p3 p4 p5 p6 : ℕ}
    (hcheck : screen_k20 A B = true)
    (hA_le : A ≤ 2127515625) (hB_le : B ≤ 4071881473)
    (hA_pos : 0 < A) (hB_pos : 0 < B)
    (hB_ge : 2 * A * 136^6 ≥ B * 137^6)
    (hB_ge2 : 2 * A * 67 * 171^5 ≥ B * 68 * 172^5)
    (hp1 : p1.Prime) (hp2 : p2.Prime)
    (m1 : p1 % 3 = 1) (m2 : p2 % 3 = 1)
    (hl : 67 ≤ p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (o3 : Odd p3) (o4 : Odd p4) (o5 : Odd p5) (o6 : Odd p6)
    (hn : A * p1 * p2 * p3 * p4 * p5 * p6 < 10^21)
    (heq : B * (p1+1) * (p2+1) * (p3+1) * (p4+1) * (p5+1) * (p6+1) =
      2 * (A * p1 * p2 * p3 * p4 * p5 * p6) + 2) : False := by
  have hab : 2 * A * p1 * p2 * p3 * p4 * p5 * p6 <
      B * (p1+1) * (p2+1) * (p3+1) * (p4+1) * (p5+1) * (p6+1) := by
    rw [heq]
    have : 2 * A * p1 * p2 * p3 * p4 * p5 * p6 = 2 * (A * p1 * p2 * p3 * p4 * p5 * p6) := by ring
    omega
  have hbound : 2 * A * p1 * p2^5 < B * (p1+1) * (p2+1)^5 := by
    have r3 := ratio_le_step (by omega : 0 < p2) h23.le
    have r4 := ratio_le_step (by omega : 0 < p2) (h23.trans h34).le
    have r5 := ratio_le_step (by omega : 0 < p2) (h23.trans (h34.trans h45)).le
    have r6 := ratio_le_step (by omega : 0 < p2) (h23.trans (h34.trans (h45.trans h56))).le
    have hprod : (p3+1)*(p4+1)*(p5+1)*(p6+1) * p2^4 ≤ (p2+1)^4 * (p3*p4*p5*p6) := by
      calc (p3+1)*(p4+1)*(p5+1)*(p6+1) * p2^4
          = ((p3+1)*p2) * ((p4+1)*p2) * ((p5+1)*p2) * ((p6+1)*p2) := by ring
        _ ≤ ((p2+1)*p3) * ((p2+1)*p4) * ((p2+1)*p5) * ((p2+1)*p6) := by
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r3 r4) r5) r6
        _ = (p2+1)^4 * (p3*p4*p5*p6) := by ring
    have hmul := Nat.mul_le_mul_left (B * (p1+1) * (p2+1)) hprod
    have hpos : 0 < p3 * p4 * p5 * p6 := by
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
    apply Nat.lt_of_mul_lt_mul_right (a := p3 * p4 * p5 * p6)
    calc 2 * A * p1 * p2^5 * (p3*p4*p5*p6)
        = (2 * A * p1 * p2 * p3 * p4 * p5 * p6) * p2^4 := by ring
      _ < (B * (p1+1) * (p2+1) * (p3+1) * (p4+1) * (p5+1) * (p6+1)) * p2^4 :=
          Nat.mul_lt_mul_of_pos_right hab (Nat.pow_pos (by omega))
      _ = B * (p1+1) * (p2+1) * ((p3+1)*(p4+1)*(p5+1)*(p6+1) * p2^4) := by ring
      _ ≤ B * (p1+1) * (p2+1) * ((p2+1)^4 * (p3*p4*p5*p6)) := hmul
      _ = B * (p1+1) * (p2+1)^5 * (p3*p4*p5*p6) := by ring
  have hu1 : p1 < 136 := by
    by_contra! ge
    have r12 : (p2+1) * p1 ≤ (p1+1) * p2 := ratio_le_step (by omega) h12.le
    have h1 : B * (p1+1) * (p2+1)^5 * p1^5 ≤ B * (p1+1)^6 * p2^5 := by
      calc B * (p1+1) * (p2+1)^5 * p1^5
          = B * (p1+1) * ((p2+1) * p1)^5 := by ring
        _ ≤ B * (p1+1) * ((p1+1) * p2)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left r12 5)
        _ = B * (p1+1)^6 * p2^5 := by ring
    have r_ge : (p1+1) * 136 ≤ 137 * p1 := ratio_le_step (by decide : 0 < 136) ge
    have h2 : B * (p1+1)^6 * 136^6 ≤ 2 * A * 136^6 * p1^6 := by
      calc B * (p1+1)^6 * 136^6
          = B * ((p1+1) * 136)^6 := by ring
        _ ≤ B * (137 * p1)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left r_ge 6)
        _ = B * 137^6 * p1^6 := by ring
        _ ≤ 2 * A * 136^6 * p1^6 := Nat.mul_le_mul_right _ hB_ge
    have h2' : B * (p1+1)^6 ≤ 2 * A * p1^6 :=
      Nat.le_of_mul_le_mul_right (by linarith only [h2]) (by positivity : 0 < 136^6)
    have : B * (p1+1) * (p2+1)^5 * p1^5 ≤ 2 * A * p1 * p2^5 * p1^5 :=
      le_trans h1 (by calc B * (p1+1)^6 * p2^5 ≤ 2 * A * p1^6 * p2^5 := Nat.mul_le_mul_right _ h2'
        _ = 2 * A * p1 * p2^5 * p1^5 := by ring)
    have hpos1 : 0 < p1 := by omega
    exact (Nat.le_of_mul_le_mul_right this (Nat.pow_pos hpos1)).not_gt hbound
  have hu2 : p2 < 171 := by
    by_contra! ge
    have r1 : (p1+1) * 67 ≤ 68 * p1 := ratio_le_step (by decide : 0 < 67) hl
    have r2 : (p2+1) * 171 ≤ 172 * p2 := ratio_le_step (by decide : 0 < 171) ge
    have h1 : B * (p1+1) * (p2+1)^5 * (67 * 171^5) ≤ 2 * A * p1 * p2^5 * (67 * 171^5) := by
      calc B * (p1+1) * (p2+1)^5 * (67 * 171^5)
          = B * ((p1+1) * 67) * ((p2+1) * 171)^5 := by ring
        _ ≤ B * (68 * p1) * (172 * p2)^5 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ r1) (Nat.pow_le_pow_left r2 5)
        _ = (B * 68 * 172^5) * (p1 * p2^5) := by ring
        _ ≤ (2 * A * 67 * 171^5) * (p1 * p2^5) := Nat.mul_le_mul_right _ hB_ge2
        _ = 2 * A * p1 * p2^5 * (67 * 171^5) := by ring
    exact (Nat.le_of_mul_le_mul_right h1 (by positivity : 0 < 67 * 171^5)).not_gt hbound
  have hm1 := mem_primesMod1 hp1 m1 hl (by omega)
  have hm2 := mem_primesMod1 hp2 m2 (by omega) hu2
  have c1 := List.all_eq_true.mp hcheck p1 hm1
  simp only [Bool.or_eq_true, decide_eq_true_eq] at c1
  rcases c1 with h | c1
  · omega
  have c2 := List.all_eq_true.mp c1 p2 hm2
  simp only [Bool.or_eq_true, decide_eq_true_eq] at c2
  rcases c2 with (h | h) | ce
  · omega
  · omega
  have dv : B * (p1+1) * (p2+1) * 2 * 2 * 2 * 2 ∣
      B * (p1+1) * (p2+1) * (p3+1) * (p4+1) * (p5+1) * (p6+1) :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl _)
      (twice o3)) (twice o4)) (twice o5)) (twice o6)
  rw [heq,
    show B * (p1+1) * (p2+1) * 2 * 2 * 2 * 2 = 2 * (8 * B * (p1+1) * (p2+1)) by ring,
    show 2 * (A * p1 * p2 * p3 * p4 * p5 * p6) + 2 = 2 * (A * p1 * p2 * (p3 * p4 * p5 * p6) + 1) by ring] at dv
  have hd := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) dv
  have hn' : (A * p1 * p2) * (p3 * p4 * p5 * p6) < 10^21 := by simpa only [← mul_assoc] using hn
  exact early_sound (Nat.mul_pos (Nat.mul_pos hA_pos (by omega)) (by omega))
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hB_pos) (by omega)) (by omega)) hn' hd ce

private lemma close_k21 {q p1 p2 p3 p4 p5 : ℕ}
    (hq : q.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (mq : q % 3 = 2)
    (m1 : p1 % 3 = 1) (m2 : p2 % 3 = 1) (m3 : p3 % 3 = 1) (m4 : p4 % 3 = 1) (m5 : p5 % 3 = 1)
    (hlq : 67 ≤ q) (hl1 : 67 ≤ p1)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (o2 : Odd p2) (o3 : Odd p3) (o4 : Odd p4) (o5 : Odd p5)
    (hn : 3404025 * q^2 * p1 * p2 * p3 * p4 * p5 < 10^21)
    (heq : 6462973 * (1 + q + q^2) * (p1+1) * (p2+1) * (p3+1) * (p4+1) * (p5+1) =
      2 * (3404025 * q^2 * p1 * p2 * p3 * p4 * p5) + 2) : False := by
  have lq71 : 71 ≤ q := mod2_ge71 hq mq hlq
  have hp_prod : 67 * 73 * 79 * 97 * 103 ≤ p1 * p2 * p3 * p4 * p5 :=
    mod1_chain_5 hp1 hp2 hp3 hp4 hp5 m1 m2 m3 m4 m5 hl1 h12 h23 h34 h45
  have hqu : q < 276 := by
    by_contra! ge
    have : 3404025 * 276^2 * (67 * 73 * 79 * 97 * 103) ≤
        3404025 * q^2 * (p1 * p2 * p3 * p4 * p5) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ge 2)) hp_prod
    exact (by decide : ¬3404025 * 276^2 * (67 * 73 * 79 * 97 * 103) < 10^21)
      (lt_of_le_of_lt this (by simpa only [← mul_assoc] using hn))
  have hab : 2 * 3404025 * q^2 * p1 * p2 * p3 * p4 * p5 <
      6462973 * (1 + q + q^2) * (p1+1) * (p2+1) * (p3+1) * (p4+1) * (p5+1) := by
    rw [heq]
    have : 2 * 3404025 * q^2 * p1 * p2 * p3 * p4 * p5 =
        2 * (3404025 * q^2 * p1 * p2 * p3 * p4 * p5) := by ring
    omega
  have hbound : 2 * 3404025 * q^2 * p1^5 < 6462973 * (1 + q + q^2) * (p1+1)^5 := by
    have r2 := ratio_le_step (by omega : 0 < p1) h12.le
    have r3 := ratio_le_step (by omega : 0 < p1) (h12.trans h23).le
    have r4 := ratio_le_step (by omega : 0 < p1) (h12.trans (h23.trans h34)).le
    have r5 := ratio_le_step (by omega : 0 < p1) (h12.trans (h23.trans (h34.trans h45))).le
    have hpr : (p2+1)*(p3+1)*(p4+1)*(p5+1) * p1^4 ≤ (p1+1)^4 * (p2*p3*p4*p5) := by
      calc (p2+1)*(p3+1)*(p4+1)*(p5+1) * p1^4
          = ((p2+1)*p1) * ((p3+1)*p1) * ((p4+1)*p1) * ((p5+1)*p1) := by ring
        _ ≤ ((p1+1)*p2) * ((p1+1)*p3) * ((p1+1)*p4) * ((p1+1)*p5) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r2 r3) r4) r5
        _ = (p1+1)^4 * (p2*p3*p4*p5) := by ring
    apply Nat.lt_of_mul_lt_mul_right (a := p2 * p3 * p4 * p5)
    calc 2 * 3404025 * q^2 * p1^5 * (p2*p3*p4*p5)
        = (2 * 3404025 * q^2 * p1 * p2 * p3 * p4 * p5) * p1^4 := by ring
      _ < (6462973 * (1 + q + q^2) * (p1+1) * (p2+1) * (p3+1) * (p4+1) * (p5+1)) * p1^4 :=
          Nat.mul_lt_mul_of_pos_right hab (Nat.pow_pos (by omega))
      _ = 6462973 * (1 + q + q^2) * (p1+1) * ((p2+1)*(p3+1)*(p4+1)*(p5+1) * p1^4) := by ring
      _ ≤ 6462973 * (1 + q + q^2) * (p1+1) * ((p1+1)^4 * (p2*p3*p4*p5)) :=
          Nat.mul_le_mul_left _ hpr
      _ = 6462973 * (1 + q + q^2) * (p1+1)^5 * (p2*p3*p4*p5) := by ring
  have hpu : p1 < 171 := by
    by_contra! ge
    have rq : (1 + q + q^2) * 71^2 ≤ (1 + 71 + 71^2) * q^2 := by nlinarith
    have rp : (p1+1) * 171 ≤ 172 * p1 := ratio_le_step (by decide : 0 < 171) ge
    have h1 : 6462973 * (1 + q + q^2) * (p1+1)^5 * (71^2 * 171^5) ≤
        2 * 3404025 * q^2 * p1^5 * (71^2 * 171^5) := by
      calc 6462973 * (1 + q + q^2) * (p1+1)^5 * (71^2 * 171^5)
          = 6462973 * ((1 + q + q^2) * 71^2) * ((p1+1) * 171)^5 := by ring
        _ ≤ 6462973 * ((1 + 71 + 71^2) * q^2) * (172 * p1)^5 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ rq) (Nat.pow_le_pow_left rp 5)
        _ = (6462973 * (1 + 71 + 71^2) * 172^5) * (q^2 * p1^5) := by ring
        _ ≤ (2 * 3404025 * 71^2 * 171^5) * (q^2 * p1^5) :=
            Nat.mul_le_mul_right _ (by decide)
        _ = 2 * 3404025 * q^2 * p1^5 * (71^2 * 171^5) := by ring
    exact (Nat.le_of_mul_le_mul_right h1 (by positivity : 0 < 71^2 * 171^5)).not_gt hbound
  have hmq := mem_primesMod2 hq mq hlq hqu
  have hm1 := mem_primesMod1 hp1 m1 hl1 hpu
  have c1 := List.all_eq_true.mp checked_k21_2 q hmq
  have c2 := List.all_eq_true.mp c1 p1 hm1
  simp only [Bool.or_eq_true, decide_eq_true_eq] at c2
  rcases c2 with h | ce
  · exact hbound.not_ge h
  have dv : 6462973 * (1 + q + q^2) * (p1+1) * 2 * 2 * 2 * 2 ∣
      6462973 * (1 + q + q^2) * (p1+1) * (p2+1) * (p3+1) * (p4+1) * (p5+1) :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl _)
      (twice o2)) (twice o3)) (twice o4)) (twice o5)
  rw [heq,
    show 6462973 * (1 + q + q^2) * (p1+1) * 2 * 2 * 2 * 2 =
      2 * (8 * 6462973 * (1 + q + q^2) * (p1+1)) by ring,
    show 2 * (3404025 * q^2 * p1 * p2 * p3 * p4 * p5) + 2 =
      2 * (3404025 * q^2 * p1 * (p2 * p3 * p4 * p5) + 1) by ring] at dv
  have hd := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) dv
  have hn' : (3404025 * q^2 * p1) * (p2 * p3 * p4 * p5) < 10^21 := by
    simpa only [← mul_assoc] using hn
  exact early_sound (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) (by omega))
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) (by omega)) hn' hd ce

private lemma handle_k21 {q p1 p2 p3 p4 p5 eq_ qp1 qp2 qp3 qp4 qp5 t : ℕ}
    (hq : q.Prime) (hp1_ : p1.Prime) (hp2_ : p2.Prime) (hp3_ : p3.Prime) (hp4_ : p4.Prime) (hp5_ : p5.Prime)
    (op1 : Odd p1) (op2 : Odd p2) (op3 : Odd p3) (op4 : Odd p4) (op5 : Odd p5)
    (hqe : 0 < eq_) (he1_ : 0 < qp1) (he2_ : 0 < qp2) (he3_ : 0 < qp3) (he4_ : 0 < qp4) (he5_ : 0 < qp5)
    (mq : q % 3 = 2) (m1 : p1 % 3 = 1) (m2 : p2 % 3 = 1) (m3 : p3 % 3 = 1) (m4 : p4 % 3 = 1) (m5 : p5 % 3 = 1)
    (hlq : 67 ≤ q) (hl1_ : 67 ≤ p1) (h12_ : p1 < p2) (h23_ : p2 < p3) (h34_ : p3 < p4) (h45_ : p4 < p5)
    (nq3 : ¬ 3 ∣ sigma 1 (q^eq_))
    (np1 : ¬ 3 ∣ sigma 1 (p1^qp1)) (np2 : ¬ 3 ∣ sigma 1 (p2^qp2)) (np3 : ¬ 3 ∣ sigma 1 (p3^qp3))
    (np4 : ¬ 3 ∣ sigma 1 (p4^qp4)) (np5 : ¬ 3 ∣ sigma 1 (p5^qp5))
    (gaps : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22) (t_ne11 : t ≠ 11 ∧ t ≠ 22)
    (hn_ : 3404025 * q^eq_ * p1^qp1 * p2^qp2 * p3^qp3 * p4^qp4 * p5^qp5 < 10^21)
    (heq_ : 6462973 * sigma 1 (q^eq_) * sigma 1 (p1^qp1) * sigma 1 (p2^qp2) *
      sigma 1 (p3^qp3) * sigma 1 (p4^qp4) * sigma 1 (p5^qp5) =
      2 * (3404025 * q^eq_ * p1^qp1 * p2^qp2 * p3^qp3 * p4^qp4 * p5^qp5) + t) : False := by
  have rest_p : 67 * 73 * 79 * 97 * 103 ≤ p1 * p2 * p3 * p4 * p5 :=
    mod1_chain_5 hp1_ hp2_ hp3_ hp4_ hp5_ m1 m2 m3 m4 m5 hl1_ h12_ h23_ h34_ h45_
  have hqe2 : eq_ = 2 := by
    by_contra! hne
    have h4e : 4 ≤ eq_ := by
      rcases mod3_exp_cases hq (by omega) hqe nq3 with ⟨h, _⟩ | ⟨_, h | h⟩
      · omega
      · exact absurd h hne
      · exact h
    have hq4 : 71^4 ≤ q^eq_ :=
      (Nat.pow_le_pow_left (mod2_ge71 hq mq hlq) 4).trans (Nat.pow_le_pow_right (by omega) h4e)
    have hrest_pow : p1 * p2 * p3 * p4 * p5 ≤ p1^qp1 * p2^qp2 * p3^qp3 * p4^qp4 * p5^qp5 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.le_self_pow he1_.ne' p1) (Nat.le_self_pow he2_.ne' p2))
        (Nat.le_self_pow he3_.ne' p3)) (Nat.le_self_pow he4_.ne' p4))
        (Nat.le_self_pow he5_.ne' p5)
    have hbig : 3404025 * 71^4 * (67 * 73 * 79 * 97 * 103) < 10^21 :=
      lt_of_le_of_lt (by
        calc 3404025 * 71^4 * (67 * 73 * 79 * 97 * 103)
            ≤ 3404025 * q^eq_ * (p1 * p2 * p3 * p4 * p5) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hq4) rest_p
          _ ≤ 3404025 * q^eq_ * (p1^qp1 * p2^qp2 * p3^qp3 * p4^qp4 * p5^qp5) :=
              Nat.mul_le_mul_left _ hrest_pow
          _ = 3404025 * q^eq_ * p1^qp1 * p2^qp2 * p3^qp3 * p4^qp4 * p5^qp5 := by ring) hn_
    exact (by decide : ¬ 3404025 * 71^4 * (67 * 73 * 79 * 97 * 103) < 10^21) hbig
  have no_high_p : ∀ (a e : ℕ), a.Prime → 67 ≤ a → a % 3 = 1 → 0 < e → ¬ 3 ∣ sigma 1 (a^e) →
      a^e * 71^2 * 67^4 * 3404025 < 10^21 → e = 1 := by
    intro a e ha hl hm he h3 hsz
    by_contra! hne
    have h3e : 3 ≤ e := by
      rcases mod3_exp_cases ha (by omega) he h3 with ⟨_, h | h⟩ | ⟨h, _⟩
      · exact absurd h hne
      · exact h
      · omega
    have : 67^3 ≤ a^e := (Nat.pow_le_pow_left hl 3).trans (Nat.pow_le_pow_right (by omega) h3e)
    have hbig : 3404025 * 67^3 * 71^2 * 67^4 < 10^21 :=
      lt_of_le_of_lt (by
        calc 3404025 * 67^3 * 71^2 * 67^4
            = 67^3 * 71^2 * 67^4 * 3404025 := by ring
          _ ≤ a^e * 71^2 * 67^4 * 3404025 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this))) hsz
    exact (by decide : ¬ 3404025 * 67^3 * 71^2 * 67^4 < 10^21) hbig
  have hq71 : 71^2 ≤ q^eq_ := by rw [hqe2]; exact Nat.pow_le_pow_left (mod2_ge71 hq mq hlq) 2
  have hqp1_1 : qp1 = 1 := no_high_p p1 qp1 hp1_ hl1_ m1 he1_ np1 (by
    calc p1^qp1 * 71^2 * 67^4 * 3404025
        = 3404025 * 71^2 * p1^qp1 * (67 * 67 * 67 * 67) := by ring
      _ ≤ 3404025 * q^eq_ * p1^qp1 * (p2^qp2 * p3^qp3 * p4^qp4 * p5^qp5) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq71))
            (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              ((by omega : 67 ≤ p2).trans (Nat.le_self_pow he2_.ne' p2))
              ((by omega : 67 ≤ p3).trans (Nat.le_self_pow he3_.ne' p3)))
              ((by omega : 67 ≤ p4).trans (Nat.le_self_pow he4_.ne' p4)))
              ((by omega : 67 ≤ p5).trans (Nat.le_self_pow he5_.ne' p5)))
      _ = 3404025 * q^eq_ * p1^qp1 * p2^qp2 * p3^qp3 * p4^qp4 * p5^qp5 := by ring
      _ < 10^21 := hn_)
  have hqp2_1 : qp2 = 1 := no_high_p p2 qp2 hp2_ (by omega) m2 he2_ np2 (by
    calc p2^qp2 * 71^2 * 67^4 * 3404025
        = 3404025 * 71^2 * p2^qp2 * (67 * 67 * 67 * 67) := by ring
      _ ≤ 3404025 * q^eq_ * p2^qp2 * (p1^qp1 * p3^qp3 * p4^qp4 * p5^qp5) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq71))
            (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (hl1_.trans (Nat.le_self_pow he1_.ne' p1))
              ((by omega : 67 ≤ p3).trans (Nat.le_self_pow he3_.ne' p3)))
              ((by omega : 67 ≤ p4).trans (Nat.le_self_pow he4_.ne' p4)))
              ((by omega : 67 ≤ p5).trans (Nat.le_self_pow he5_.ne' p5)))
      _ = 3404025 * q^eq_ * p1^qp1 * p2^qp2 * p3^qp3 * p4^qp4 * p5^qp5 := by ring
      _ < 10^21 := hn_)
  have hqp3_1 : qp3 = 1 := no_high_p p3 qp3 hp3_ (by omega) m3 he3_ np3 (by
    calc p3^qp3 * 71^2 * 67^4 * 3404025
        = 3404025 * 71^2 * p3^qp3 * (67 * 67 * 67 * 67) := by ring
      _ ≤ 3404025 * q^eq_ * p3^qp3 * (p1^qp1 * p2^qp2 * p4^qp4 * p5^qp5) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq71))
            (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (hl1_.trans (Nat.le_self_pow he1_.ne' p1))
              ((by omega : 67 ≤ p2).trans (Nat.le_self_pow he2_.ne' p2)))
              ((by omega : 67 ≤ p4).trans (Nat.le_self_pow he4_.ne' p4)))
              ((by omega : 67 ≤ p5).trans (Nat.le_self_pow he5_.ne' p5)))
      _ = 3404025 * q^eq_ * p1^qp1 * p2^qp2 * p3^qp3 * p4^qp4 * p5^qp5 := by ring
      _ < 10^21 := hn_)
  have hqp4_1 : qp4 = 1 := no_high_p p4 qp4 hp4_ (by omega) m4 he4_ np4 (by
    calc p4^qp4 * 71^2 * 67^4 * 3404025
        = 3404025 * 71^2 * p4^qp4 * (67 * 67 * 67 * 67) := by ring
      _ ≤ 3404025 * q^eq_ * p4^qp4 * (p1^qp1 * p2^qp2 * p3^qp3 * p5^qp5) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq71))
            (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (hl1_.trans (Nat.le_self_pow he1_.ne' p1))
              ((by omega : 67 ≤ p2).trans (Nat.le_self_pow he2_.ne' p2)))
              ((by omega : 67 ≤ p3).trans (Nat.le_self_pow he3_.ne' p3)))
              ((by omega : 67 ≤ p5).trans (Nat.le_self_pow he5_.ne' p5)))
      _ = 3404025 * q^eq_ * p1^qp1 * p2^qp2 * p3^qp3 * p4^qp4 * p5^qp5 := by ring
      _ < 10^21 := hn_)
  have hqp5_1 : qp5 = 1 := no_high_p p5 qp5 hp5_ (by omega) m5 he5_ np5 (by
    calc p5^qp5 * 71^2 * 67^4 * 3404025
        = 3404025 * 71^2 * p5^qp5 * (67 * 67 * 67 * 67) := by ring
      _ ≤ 3404025 * q^eq_ * p5^qp5 * (p1^qp1 * p2^qp2 * p3^qp3 * p4^qp4) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq71))
            (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (hl1_.trans (Nat.le_self_pow he1_.ne' p1))
              ((by omega : 67 ≤ p2).trans (Nat.le_self_pow he2_.ne' p2)))
              ((by omega : 67 ≤ p3).trans (Nat.le_self_pow he3_.ne' p3)))
              ((by omega : 67 ≤ p4).trans (Nat.le_self_pow he4_.ne' p4)))
      _ = 3404025 * q^eq_ * p1^qp1 * p2^qp2 * p3^qp3 * p4^qp4 * p5^qp5 := by ring
      _ < 10^21 := hn_)
  subst hqe2 hqp1_1 hqp2_1 hqp3_1 hqp4_1 hqp5_1
  simp only [pow_one, sq_sigma hq, geom, (by decide : ¬ 2 = 1), if_false,
    sigma_prime hp1_, sigma_prime hp2_, sigma_prime hp3_, sigma_prime hp4_, sigma_prime hp5_] at hn_ heq_
  have tt : t = 2 := by
    have h2 : 2 ∣ 2 * (3404025 * q^2 * p1 * p2 * p3 * p4 * p5) + t := by
      rw [← heq_]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (twice op1) _) _) _) _) _
    omega
  subst tt
  exact close_k21 hq hp1_ hp2_ hp3_ hp4_ hp5_ mq m1 m2 m3 m4 m5 hlq hl1_ h12_ h23_ h34_ h45_
    op2 op3 op4 op5 hn_ heq_

set_option maxHeartbeats 800000 in
private lemma exclude_part2 {b c x₁ x₂ x₃ x₄ x₅ x₆ e₁ e₂ e₃ e₄ e₅ e₆ : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c)
    (he1 : 0 < e₁) (he2 : 0 < e₂) (he3 : 0 < e₃) (he4 : 0 < e₄) (he5 : 0 < e₅) (he6 : 0 < e₆)
    (hp1 : x₁.Prime) (hp2 : x₂.Prime) (hp3 : x₃.Prime) (hp4 : x₄.Prime) (hp5 : x₅.Prime) (hp6 : x₆.Prime)
    (o1 : Odd x₁) (o2 : Odd x₂) (o3 : Odd x₃) (o4 : Odd x₄) (o5 : Odd x₅) (o6 : Odd x₆)
    (xl : 67 ≤ x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃) (h34 : x₃ < x₄) (h45 : x₄ < x₅) (h56 : x₅ < x₆)
    (hn : 81 * 5^b * 41^c * x₁^e₁ * x₂^e₂ * x₃^e₃ * x₄^e₄ * x₅^e₅ * x₆^e₆ < 10^21)
    (hw : (81 * 5^b * 41^c * x₁^e₁ * x₂^e₂ * x₃^e₃ * x₄^e₄ * x₅^e₅ * x₆^e₆).Weird)
    (hdef : ∀ u ∈ (81 * 5^b * 41^c * x₁^e₁ * x₂^e₂ * x₃^e₃ * x₄^e₄ * x₅^e₅ * x₆^e₆).properDivisors, u.Deficient) :
    False := by
  let base := 81 * 5^b * 41^c
  have c1 := base3_coprime hp1 (by omega) b c
  have c2 := (base3_coprime hp2 (by omega) b c).mul_right
    (((Nat.coprime_primes hp2 hp1).mpr h12.ne').pow_right e₁)
  have c3 := ((base3_coprime hp3 (by omega) b c).mul_right
    (((Nat.coprime_primes hp3 hp1).mpr (by omega)).pow_right e₁)).mul_right
    (((Nat.coprime_primes hp3 hp2).mpr h23.ne').pow_right e₂)
  have c4 := (((base3_coprime hp4 (by omega) b c).mul_right
    (((Nat.coprime_primes hp4 hp1).mpr (by omega)).pow_right e₁)).mul_right
    (((Nat.coprime_primes hp4 hp2).mpr (by omega)).pow_right e₂)).mul_right
    (((Nat.coprime_primes hp4 hp3).mpr h34.ne').pow_right e₃)
  have c5 := ((((base3_coprime hp5 (by omega) b c).mul_right
    (((Nat.coprime_primes hp5 hp1).mpr (by omega)).pow_right e₁)).mul_right
    (((Nat.coprime_primes hp5 hp2).mpr (by omega)).pow_right e₂)).mul_right
    (((Nat.coprime_primes hp5 hp3).mpr (by omega)).pow_right e₃)).mul_right
    (((Nat.coprime_primes hp5 hp4).mpr h45.ne').pow_right e₄)
  have c6 := (((((base3_coprime hp6 (by omega) b c).mul_right
    (((Nat.coprime_primes hp6 hp1).mpr (by omega)).pow_right e₁)).mul_right
    (((Nat.coprime_primes hp6 hp2).mpr (by omega)).pow_right e₂)).mul_right
    (((Nat.coprime_primes hp6 hp3).mpr (by omega)).pow_right e₃)).mul_right
    (((Nat.coprime_primes hp6 hp4).mpr (by omega)).pow_right e₄)).mul_right
    (((Nat.coprime_primes hp6 hp5).mpr h56.ne').pow_right e₅)
  let m := base * x₁^e₁ * x₂^e₂ * x₃^e₃ * x₄^e₄ * x₅^e₅
  have lbase : 83025 ≤ base := by
    unfold base
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 81 (Nat.pow_le_pow_right (by decide : 0 < 5) hb))
      (Nat.pow_le_pow_right (by decide : 0 < 41) hc)
  have l1 := xl.trans (Nat.le_self_pow he1.ne' x₁)
  have l2 := (show 67 ≤ x₂ by omega).trans (Nat.le_self_pow he2.ne' x₂)
  have l3 := (show 67 ≤ x₃ by omega).trans (Nat.le_self_pow he3.ne' x₃)
  have l4 := (show 67 ≤ x₄ by omega).trans (Nat.le_self_pow he4.ne' x₄)
  have l5 := (show 67 ≤ x₅ by omega).trans (Nat.le_self_pow he5.ne' x₅)
  have m1 : 83025 * 67 ≤ base * x₁^e₁ := Nat.mul_le_mul lbase l1
  have m2 : 83025 * 67 * 67 ≤ base * x₁^e₁ * x₂^e₂ := Nat.mul_le_mul m1 l2
  have m3 : 83025 * 67 * 67 * 67 ≤ base * x₁^e₁ * x₂^e₂ * x₃^e₃ := Nat.mul_le_mul m2 l3
  have m4 : 83025 * 67 * 67 * 67 * 67 ≤ base * x₁^e₁ * x₂^e₂ * x₃^e₃ * x₄^e₄ := Nat.mul_le_mul m3 l4
  have m5 : 83025 * 67 * 67 * 67 * 67 * 67 ≤ base * x₁^e₁ * x₂^e₂ * x₃^e₃ * x₄^e₄ * x₅^e₅ := Nat.mul_le_mul m4 l5
  have g1 := (base3_good hb hc).mul hp1 c1 (by
    have : 67 ≤ x₁ := xl
    have : x₁ < 1000 := by
      by_contra! ge
      have h1 := ge.trans (Nat.le_self_pow he1.ne' x₁)
      have h2 := (show 1000 ≤ x₂ by omega).trans (Nat.le_self_pow he2.ne' x₂)
      have h3 := (show 1000 ≤ x₃ by omega).trans (Nat.le_self_pow he3.ne' x₃)
      have h4 := (show 1000 ≤ x₄ by omega).trans (Nat.le_self_pow he4.ne' x₄)
      have h5 := (show 1000 ≤ x₅ by omega).trans (Nat.le_self_pow he5.ne' x₅)
      have h6 := (show 1000 ≤ x₆ by omega).trans (Nat.le_self_pow he6.ne' x₆)
      have : 83025 * 1000^6 ≤ base * x₁^e₁ * x₂^e₂ * x₃^e₃ * x₄^e₄ * x₅^e₅ * x₆^e₆ := by
        calc 83025 * 1000^6 = 83025 * 1000 * 1000 * 1000 * 1000 * 1000 * 1000 := by ring
          _ ≤ base * x₁^e₁ * x₂^e₂ * x₃^e₃ * x₄^e₄ * x₅^e₅ * x₆^e₆ :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul lbase h1) h2) h3) h4) h5) h6
      exact (by decide : ¬83025 * 1000^6 < 10^21) (lt_of_le_of_lt this hn)
    omega) e₁
  have g2 := g1.mul hp2 c2 (by
    have : x₂ < 2000 := by
      by_contra! ge
      have h2 := ge.trans (Nat.le_self_pow he2.ne' x₂)
      have h3 := (show 2000 ≤ x₃ by omega).trans (Nat.le_self_pow he3.ne' x₃)
      have h4 := (show 2000 ≤ x₄ by omega).trans (Nat.le_self_pow he4.ne' x₄)
      have h5 := (show 2000 ≤ x₅ by omega).trans (Nat.le_self_pow he5.ne' x₅)
      have h6 := (show 2000 ≤ x₆ by omega).trans (Nat.le_self_pow he6.ne' x₆)
      have : 83025 * 67 * 2000^5 ≤ base * x₁^e₁ * x₂^e₂ * x₃^e₃ * x₄^e₄ * x₅^e₅ * x₆^e₆ := by
        calc 83025 * 67 * 2000^5 = (83025 * 67) * 2000 * 2000 * 2000 * 2000 * 2000 := by ring
          _ ≤ base * x₁^e₁ * x₂^e₂ * x₃^e₃ * x₄^e₄ * x₅^e₅ * x₆^e₆ :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul m1 h2) h3) h4) h5) h6
      exact (by decide : ¬83025 * 67 * 2000^5 < 10^21) (lt_of_le_of_lt this hn)
    have h_m1 : 83025 * 67 ≤ 81 * 5^b * 41^c * x₁^e₁ := m1
    omega) e₂
  have g3 := g2.mul hp3 c3 (by
    have : x₃ < 10000 := by
      by_contra! ge
      have h3 := ge.trans (Nat.le_self_pow he3.ne' x₃)
      have h4 := (show 10000 ≤ x₄ by omega).trans (Nat.le_self_pow he4.ne' x₄)
      have h5 := (show 10000 ≤ x₅ by omega).trans (Nat.le_self_pow he5.ne' x₅)
      have h6 := (show 10000 ≤ x₆ by omega).trans (Nat.le_self_pow he6.ne' x₆)
      have : 83025 * 67^2 * 10000^4 ≤ base * x₁^e₁ * x₂^e₂ * x₃^e₃ * x₄^e₄ * x₅^e₅ * x₆^e₆ := by
        calc 83025 * 67^2 * 10000^4 = (83025 * 67 * 67) * 10000 * 10000 * 10000 * 10000 := by ring
          _ ≤ base * x₁^e₁ * x₂^e₂ * x₃^e₃ * x₄^e₄ * x₅^e₅ * x₆^e₆ :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul m2 h3) h4) h5) h6
      exact (by decide : ¬83025 * 67^2 * 10000^4 < 10^21) (lt_of_le_of_lt this hn)
    have h_m2 : 83025 * 67 * 67 ≤ 81 * 5^b * 41^c * x₁^e₁ * x₂^e₂ := m2
    omega) e₃
  have g4 := g3.mul hp4 c4 (by
    have : x₄ < 50000 := by
      by_contra! ge
      have h4 := ge.trans (Nat.le_self_pow he4.ne' x₄)
      have h5 := (show 50000 ≤ x₅ by omega).trans (Nat.le_self_pow he5.ne' x₅)
      have h6 := (show 50000 ≤ x₆ by omega).trans (Nat.le_self_pow he6.ne' x₆)
      have : 83025 * 67^3 * 50000^3 ≤ base * x₁^e₁ * x₂^e₂ * x₃^e₃ * x₄^e₄ * x₅^e₅ * x₆^e₆ := by
        calc 83025 * 67^3 * 50000^3 = (83025 * 67 * 67 * 67) * 50000 * 50000 * 50000 := by ring
          _ ≤ base * x₁^e₁ * x₂^e₂ * x₃^e₃ * x₄^e₄ * x₅^e₅ * x₆^e₆ :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul m3 h4) h5) h6
      exact (by decide : ¬83025 * 67^3 * 50000^3 < 10^21) (lt_of_le_of_lt this hn)
    have h_m3 : 83025 * 67 * 67 * 67 ≤ 81 * 5^b * 41^c * x₁^e₁ * x₂^e₂ * x₃^e₃ := m3
    omega) e₄
  have g5 := g4.mul hp5 c5 (by
    have : x₅ < 1000000 := by
      by_contra! ge
      have h5 := ge.trans (Nat.le_self_pow he5.ne' x₅)
      have h6 := (show 1000000 ≤ x₆ by omega).trans (Nat.le_self_pow he6.ne' x₆)
      have : 83025 * 67^4 * 1000000^2 ≤ base * x₁^e₁ * x₂^e₂ * x₃^e₃ * x₄^e₄ * x₅^e₅ * x₆^e₆ := by
        calc 83025 * 67^4 * 1000000^2 = (83025 * 67 * 67 * 67 * 67) * 1000000 * 1000000 := by ring
          _ ≤ base * x₁^e₁ * x₂^e₂ * x₃^e₃ * x₄^e₄ * x₅^e₅ * x₆^e₆ :=
            Nat.mul_le_mul (Nat.mul_le_mul m4 h5) h6
      exact (by decide : ¬83025 * 67^4 * 1000000^2 < 10^21) (lt_of_le_of_lt this hn)
    have h_m4 : 83025 * 67 * 67 * 67 * 67 ≤ 81 * 5^b * 41^c * x₁^e₁ * x₂^e₂ * x₃^e₃ * x₄^e₄ := m4
    omega) e₅
  have gs : Good (m * x₆^e₆) := g5.mul hp6 c6 (by
    have : x₆ < 1000000000 := by
      by_contra! ge
      have h6 := ge.trans (Nat.le_self_pow he6.ne' x₆)
      have : 83025 * 67^5 * 1000000000 ≤ base * x₁^e₁ * x₂^e₂ * x₃^e₃ * x₄^e₄ * x₅^e₅ * x₆^e₆ := by
        calc 83025 * 67^5 * 1000000000 = (83025 * 67 * 67 * 67 * 67 * 67) * 1000000000 := by ring
          _ ≤ base * x₁^e₁ * x₂^e₂ * x₃^e₃ * x₄^e₄ * x₅^e₅ * x₆^e₆ := Nat.mul_le_mul m5 h6
      exact (by decide : ¬83025 * 67^5 * 1000000000 < 10^21) (lt_of_le_of_lt this hn)
    have h_m5 : 83025 * 67 * 67 * 67 * 67 * 67 ≤ 81 * 5^b * 41^c * x₁^e₁ * x₂^e₂ * x₃^e₃ * x₄^e₄ * x₅^e₅ := m5
    omega) e₆
  have ab : m * x₆^e₆ < ∑ u ∈ (m * x₆^e₆).properDivisors, u := hw.1
  obtain ⟨t, ht, he⟩ : ∃ t, 0 < t ∧ sigma 1 (m * x₆^e₆) = 2 * (m * x₆^e₆) + t := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact ⟨(∑ u ∈ (m * x₆^e₆).properDivisors, u) - m * x₆^e₆, by omega, by omega⟩
  have eq := he
  rw [isMultiplicative_sigma.map_mul_of_coprime (c6.symm.pow_right e₆)] at eq
  have mp' : 0 < m := lt_of_lt_of_le (by decide) m5
  have ms := deficient_bound hdef (dvd_mul_right m (x₆^e₆))
    (lt_mul_of_one_lt_right mp' (hp6.one_lt.trans_le (Nat.le_self_pow he6.ne' x₆)))
  have hu : 3 * t ≤ m * x₆^e₆ := by
    have upper := Nat.mul_le_mul ms.le (upper_one hp6 52 (by omega) e₆)
    change sigma 1 m * (52 * sigma 1 (x₆^e₆)) ≤ 2 * m * (53 * x₆^e₆) at upper
    change sigma 1 m * sigma 1 (x₆^e₆) = 2 * (m * x₆^e₆) + t at eq
    linarith only [eq, upper, Nat.zero_le (m * x₆^e₆)]
  have h81 : 81 ∣ m * x₆^e₆ := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _) _) _) _
  have gaps := gaps_of_good gs hw he ht hu h81
  unfold m at eq
  rw [isMultiplicative_sigma.map_mul_of_coprime (c5.symm.pow_right e₅),
    isMultiplicative_sigma.map_mul_of_coprime (c4.symm.pow_right e₄),
    isMultiplicative_sigma.map_mul_of_coprime (c3.symm.pow_right e₃),
    isMultiplicative_sigma.map_mul_of_coprime (c2.symm.pow_right e₂),
    isMultiplicative_sigma.map_mul_of_coprime (c1.symm.pow_right e₁),
    sigma_base3] at eq
  have not3_n : ¬ 3 ∣ 121 * sigma 1 (5^b) * sigma 1 (41^c) *
      sigma 1 (x₁^e₁) * sigma 1 (x₂^e₂) * sigma 1 (x₃^e₃) *
      sigma 1 (x₄^e₄) * sigma 1 (x₅^e₅) * sigma 1 (x₆^e₆) := by
    intro dv
    rw [eq] at dv
    have h3n : 3 ∣ 2 * (base * x₁^e₁ * x₂^e₂ * x₃^e₃ * x₄^e₄ * x₅^e₅ * x₆^e₆) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 81) _) _) _) _) _) _) _) _) 2
    have h3t : 3 ∣ t := (Nat.dvd_add_right h3n).mp dv
    omega
  have pr3 : Nat.Prime 3 := by decide
  have n3_5 : ¬ 3 ∣ sigma 1 (5^b) := fun h => not3_n (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h 121) _) _) _) _) _) _) _)
  have n3_41 : ¬ 3 ∣ sigma 1 (41^c) := fun h => not3_n (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _) _) _)
  have n3_1 : ¬ 3 ∣ sigma 1 (x₁^e₁) := fun h => not3_n (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _) _)
  have n3_2 : ¬ 3 ∣ sigma 1 (x₂^e₂) := fun h => not3_n (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _)
  have n3_3 : ¬ 3 ∣ sigma 1 (x₃^e₃) := fun h => not3_n (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _)
  have n3_4 : ¬ 3 ∣ sigma 1 (x₄^e₄) := fun h => not3_n (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)
  have n3_5' : ¬ 3 ∣ sigma 1 (x₅^e₅) := fun h => not3_n (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  have n3_6 : ¬ 3 ∣ sigma 1 (x₆^e₆) := fun h => not3_n (dvd_mul_of_dvd_right h _)
  have c2_ge : 2 ≤ c := by
    by_contra! sm
    rw [show c = 1 by omega, pow_one, sigma_prime (by decide : Nat.Prime 41)] at n3_41
    exact n3_41 (by decide)
  have mc1 := mod3_exp_cases hp1 (by omega) he1 n3_1
  have mc2 := mod3_exp_cases hp2 (by omega) he2 n3_2
  have mc3 := mod3_exp_cases hp3 (by omega) he3 n3_3
  have mc4 := mod3_exp_cases hp4 (by omega) he4 n3_4
  have mc5 := mod3_exp_cases hp5 (by omega) he5 n3_5'
  have mc6 := mod3_exp_cases hp6 (by omega) he6 n3_6
  -- Factor tail into mod1 and mod2 lists
  let tail := [x₁, x₂, x₃, x₄, x₅, x₆]
  let exps := [(x₁, e₁), (x₂, e₂), (x₃, e₃), (x₄, e₄), (x₅, e₅), (x₆, e₆)]
  let L1 := tail.filter (fun p => p % 3 == 1)
  let L2 := tail.filter (fun p => p % 3 == 2)
  have hP_tail : ∀ p ∈ tail, p.Prime ∧ 67 ≤ p ∧ (p % 3 = 1 ∨ p % 3 = 2) := by
    intro p hp
    simp only [tail, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hp1, xl, by omega⟩
    · exact ⟨hp2, by omega, by omega⟩
    · exact ⟨hp3, by omega, by omega⟩
    · exact ⟨hp4, by omega, by omega⟩
    · exact ⟨hp5, by omega, by omega⟩
    · exact ⟨hp6, by omega, by omega⟩
  have hS_tail : tail.Pairwise (· < ·) := by
    simp [tail, List.pairwise_cons, List.Pairwise.nil]; omega
  have hL1_P : ∀ p ∈ L1, p.Prime ∧ p % 3 = 1 ∧ 67 ≤ p := by
    intro p hp
    have ⟨hmem, hmod⟩ := List.mem_filter.mp hp
    have ⟨hpr, hge, _⟩ := hP_tail p hmem
    exact ⟨hpr, by simpa using hmod, hge⟩
  have hL2_P : ∀ p ∈ L2, p.Prime ∧ p % 3 = 2 ∧ 67 ≤ p := by
    intro p hp
    have ⟨hmem, hmod⟩ := List.mem_filter.mp hp
    have ⟨hpr, hge, _⟩ := hP_tail p hmem
    exact ⟨hpr, by simpa using hmod, hge⟩
  have hL1_S : L1.Pairwise (· < ·) := hS_tail.filter _
  have hL2_S : L2.Pairwise (· < ·) := hS_tail.filter _
  have hlen_sum : L1.length + L2.length = 6 := by
    have : ∀ p ∈ tail, (p % 3 == 1) = true ∨ (p % 3 == 2) = true := by
      intro p hp
      rcases (hP_tail p hp).2.2 with h | h <;> [left; right] <;> simp [h]
    have hd : ∀ p ∈ tail, ¬((p % 3 == 1) = true ∧ (p % 3 == 2) = true) := by
      intro p _ ⟨h1, h2⟩; simp at h1 h2; omega
    have hsplit : ∀ (xs : List ℕ), (∀ p ∈ xs, (p % 3 == 1) = true ∨ (p % 3 == 2) = true) →
        (xs.filter (fun p => p % 3 == 1)).length + (xs.filter (fun p => p % 3 == 2)).length = xs.length := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons a tl ih =>
        have ha := hxs a (List.mem_cons_self ..)
        have htl := ih (fun p hp => hxs p (List.mem_cons_of_mem _ hp))
        rcases ha with h1 | h2
        · have h2f : (a % 3 == 2) = false := by simp at h1 ⊢; omega
          simp [List.filter_cons, h1, h2f]; omega
        · have h1f : (a % 3 == 1) = false := by simp at h2 ⊢; omega
          simp [List.filter_cons, h1f, h2]; omega
    simpa [L1, L2, tail] using hsplit tail this
  -- Every prime in tail has p^e >= p, and if p % 3 = 2 then p^e >= p^2
  have h_min_pow : ∀ (a e : ℕ), a.Prime → 0 < e → ¬ 3 ∣ sigma 1 (a^e) → 67 ≤ a →
      (if a % 3 == 2 then a^2 else a) ≤ a^e := by
    intro a e ha he h3 hl
    by_cases hm : a % 3 = 2
    · simp [hm]
      have : 2 ≤ e := by
        by_contra! hlt
        rw [show e = 1 by omega, pow_one, sigma_prime ha] at h3
        exact h3 (by omega)
      exact Nat.pow_le_pow_right (by omega) this
    · simp [hm]
      exact Nat.le_self_pow he.ne' a
  have hprod_le : (L2.prod)^2 * L1.prod ≤ x₁^e₁ * x₂^e₂ * x₃^e₃ * x₄^e₄ * x₅^e₅ * x₆^e₆ := by
    have hpow_prod : (exps.map fun (p, e) => if p % 3 == 2 then p^2 else p).prod = (L2.prod)^2 * L1.prod := by
      have hgen : ∀ (xs : List ℕ), (∀ p ∈ xs, p % 3 = 1 ∨ p % 3 = 2) →
          (xs.map fun p => if p % 3 == 2 then p^2 else p).prod =
          ((xs.filter (fun p => p % 3 == 2)).prod)^2 * (xs.filter (fun p => p % 3 == 1)).prod := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons a tl ih =>
          have htl := ih (fun p hp => hxs p (List.mem_cons_of_mem _ hp))
          rcases hxs a (List.mem_cons_self ..) with h1 | h2
          · have h1f : (a % 3 == 2) = false := by simp [h1]
            have h1t : (a % 3 == 1) = true := by simp [h1]
            simp only [List.map_cons, List.filter_cons, h1f, h1t, Bool.false_eq_true, if_false, if_true,
              List.prod_cons, htl]
            ring
          · have h2t : (a % 3 == 2) = true := by simp [h2]
            have h2f : (a % 3 == 1) = false := by simp [h2]
            simp only [List.map_cons, List.filter_cons, h2t, h2f, Bool.false_eq_true, if_false, if_true,
              List.prod_cons, htl]
            ring
      simpa [exps, L1, L2, tail] using hgen tail (fun p hp => (hP_tail p hp).2.2)
    rw [← hpow_prod]
    simp only [exps, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (h_min_pow x₁ e₁ hp1 he1 n3_1 xl)
      (h_min_pow x₂ e₂ hp2 he2 n3_2 (by omega)))
      (h_min_pow x₃ e₃ hp3 he3 n3_3 (by omega)))
      (h_min_pow x₄ e₄ hp4 he4 n3_4 (by omega)))
      (h_min_pow x₅ e₅ hp5 he5 n3_5' (by omega)))
      (h_min_pow x₆ e₆ hp6 he6 n3_6 (by omega))
  have hbase_le : 3404025 ≤ base := by
    unfold base
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 81 (Nat.pow_le_pow_right (by decide : 0 < 5) hb))
      (Nat.pow_le_pow_right (by decide : 0 < 41) c2_ge)
  -- Lower bound for L2.prod based on L2.length
  have hL2_ge : ∀ (xs : List ℕ), (∀ p ∈ xs, p.Prime ∧ p % 3 = 2 ∧ 67 ≤ p) →
      xs.Pairwise (· < ·) →
      (xs.length = 1 → 71 ≤ xs.prod) ∧
      (xs.length = 2 → 71 * 83 ≤ xs.prod) ∧
      (2 ≤ xs.length → 71 * 83 * 67^(xs.length - 2) ≤ xs.prod) := by
    intro xs hP hS
    refine ⟨?_, ?_, ?_⟩
    · intro h
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h
      have := hP a (List.mem_cons_self ..)
      simpa using mod2_ge71 this.1 this.2.1 this.2.2
    · intro h
      obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp h
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hP
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq, List.Pairwise.nil, and_true] at hS
      simpa [List.prod_cons, mul_one] using mod2_pair_ge hP.1.1 hP.2.1 hP.1.2.1 hP.2.2.1 hP.1.2.2 hS.1
    · intro h
      rcases xs with _ | ⟨a, _ | ⟨b, tl⟩⟩
      · simp at h
      · simp at h
      simp only [List.mem_cons, forall_eq_or_imp] at hP
      simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hS
      have hab : 71 * 83 ≤ a * b := mod2_pair_ge hP.1.1 hP.2.1.1 hP.1.2.1 hP.2.1.2.1 hP.1.2.2 hS.1.1
      have htl : 67 ^ tl.length ≤ tl.prod := by
        have hrec : ∀ (zs : List ℕ), (∀ p ∈ zs, p.Prime ∧ p % 3 = 2 ∧ 67 ≤ p) →
            67 ^ zs.length ≤ zs.prod := by
          intro zs hzs
          induction zs with
          | nil => simp
          | cons z zs' ih =>
            simp only [List.length_cons, pow_succ', List.prod_cons]
            exact Nat.mul_le_mul (hzs z (List.mem_cons_self ..)).2.2
              (ih (fun p hp => hzs p (List.mem_cons_of_mem _ hp)))
        exact hrec tl hP.2.2
      simp only [List.length_cons, List.prod_cons]
      have hsub : tl.length + 1 + 1 - 2 = tl.length := by omega
      rw [hsub, ← mul_assoc]
      exact Nat.mul_le_mul hab htl
  have hL1_ge : ∀ (xs : List ℕ), (∀ p ∈ xs, p.Prime ∧ p % 3 = 1 ∧ 67 ≤ p) →
      67 ^ xs.length ≤ xs.prod := by
    intro xs hP
    induction xs with
    | nil => simp
    | cons a tl ih =>
      simp only [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (hP a (List.mem_cons_self ..)).2.2
        (ih (fun p hp => hP p (List.mem_cons_of_mem _ hp)))
  have hk2_lt2 : L2.length ≤ 1 := by
    by_contra! ge2
    have h2 := (hL2_ge L2 hL2_P hL2_S).2.2 ge2
    have h1 := hL1_ge L1 hL1_P
    have hbig : 3404025 * (71 * 83)^2 * 67^4 ≤ base * (L2.prod^2 * L1.prod) := by
      have hpow4 : 67^4 ≤ 67^(2*(L2.length - 2)) * 67^L1.length := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide : 0 < 67) (by omega)
      calc 3404025 * (71 * 83)^2 * 67^4
          ≤ 3404025 * (71 * 83)^2 * (67^(2*(L2.length - 2)) * 67^L1.length) :=
            Nat.mul_le_mul_left _ hpow4
        _ = 3404025 * ((71*83*67^(L2.length-2))^2 * 67^L1.length) := by ring
        _ ≤ base * (L2.prod^2 * L1.prod) :=
            Nat.mul_le_mul hbase_le (Nat.mul_le_mul (Nat.pow_le_pow_left h2 2) h1)
    exact (by decide : ¬ 3404025 * (71 * 83)^2 * 67^4 < 10^21)
      (lt_of_le_of_lt (hbig.trans (Nat.mul_le_mul_left base hprod_le))
        (by simpa only [← mul_assoc] using hn))
  -- Also rule out c ≥ 4 and b ≥ 8 (using L2.length ≤ 1)
  have hprod_floor : 67 * 73 * 79 * 97 * 103 * 109 ≤ L2.prod^2 * L1.prod := by
    rcases (show L2.length = 0 ∨ L2.length = 1 by omega) with hl2 | hl2
    · have hl1 : L1.length = 6 := by omega
      have h1 := (mod1_chain_any hL1_P hL1_S (by omega)).2.2 hl1
      simp only [List.eq_nil_of_length_eq_zero hl2, List.prod_nil, one_pow, one_mul]
      exact h1
    · have hl1 : L1.length = 5 := by omega
      have h1 := (mod1_chain_any hL1_P hL1_S (by omega)).2.1 hl1
      have h2 := (hL2_ge L2 hL2_P hL2_S).1 hl2
      calc 67 * 73 * 79 * 97 * 103 * 109
          ≤ 71^2 * (67 * 73 * 79 * 97 * 103) := by decide
        _ ≤ L2.prod^2 * L1.prod := Nat.mul_le_mul (Nat.pow_le_pow_left h2 2) h1
  have hn_floor : base * (67 * 73 * 79 * 97 * 103 * 109) < 10^21 :=
    lt_of_le_of_lt ((Nat.mul_le_mul_left base hprod_floor).trans (Nat.mul_le_mul_left base hprod_le))
      (by simpa only [← mul_assoc] using hn)
  have ce2 : c = 2 := by
    by_contra! ne
    have c4 : 4 ≤ c := by
      by_contra! hlt
      rw [show c = 3 by omega, sigma_one_apply_prime_pow (by decide : Nat.Prime 41)] at n3_41
      exact n3_41 (by decide)
    have : 81 * 5^2 * 41^4 * (67 * 73 * 79 * 97 * 103 * 109) ≤
        base * (67 * 73 * 79 * 97 * 103 * 109) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 81
        (Nat.pow_le_pow_right (by decide : 0 < 5) hb)) (Nat.pow_le_pow_right (by decide) c4))
    exact (by decide : ¬81 * 5^2 * 41^4 * (67 * 73 * 79 * 97 * 103 * 109) < 10^21)
      (lt_of_le_of_lt this hn_floor)
  have b_cases : b = 2 ∨ b = 4 ∨ b = 6 := by
    have bu : b < 8 := by
      by_contra! ge
      have : 81 * 5^8 * 41^2 * (67 * 73 * 79 * 97 * 103 * 109) ≤
          base * (67 * 73 * 79 * 97 * 103 * 109) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul
          (Nat.mul_le_mul_left 81 (Nat.pow_le_pow_right (by decide : 0 < 5) ge))
          (Nat.pow_le_pow_right (by decide : 0 < 41) c2_ge))
      exact (by decide : ¬81 * 5^8 * 41^2 * (67 * 73 * 79 * 97 * 103 * 109) < 10^21)
        (lt_of_le_of_lt this hn_floor)
    rcases (show b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inl rfl
    · exfalso; exact n3_5 (by rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]; decide)
    · exact Or.inr (Or.inl rfl)
    · exfalso; exact n3_5 (by rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]; decide)
    · exact Or.inr (Or.inr rfl)
    · exfalso; exact n3_5 (by rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]; decide)
  -- Show t = 2 using 11 ∣ 121 and 2 ∣ sigma(p)
  have not11_base : ¬ 11 ∣ base := by
    unfold base
    rw [ce2]
    rcases b_cases with rfl | rfl | rfl <;> decide
  have ds11 : 11 ∣ 2 * (base * x₁^e₁ * x₂^e₂ * x₃^e₃ * x₄^e₄ * x₅^e₅ * x₆^e₆) + t := by
    rw [← eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (by decide : 11 ∣ 121) _) _) _) _) _) _) _) _
  have t_ne11 : t ≠ 11 ∧ t ≠ 22 := by
    have pr : Nat.Prime 11 := by decide
    have bad11 (hd : 11 ∣ t) : False := by
      have n11 : 11 ∣ 2 * (base * x₁^e₁ * x₂^e₂ * x₃^e₃ * x₄^e₄ * x₅^e₅ * x₆^e₆) :=
        (Nat.dvd_add_left hd).mp ds11
      simp only [pr.dvd_mul] at n11
      rcases n11 with a|((((((a|a)|a)|a)|a)|a)|a)
      · exact (by decide : ¬11 ∣ 2) a
      · exact not11_base a
      · exact no_factor hp1 (by omega) (pr.dvd_of_dvd_pow a)
      · exact no_factor hp2 (by omega) (pr.dvd_of_dvd_pow a)
      · exact no_factor hp3 (by omega) (pr.dvd_of_dvd_pow a)
      · exact no_factor hp4 (by omega) (pr.dvd_of_dvd_pow a)
      · exact no_factor hp5 (by omega) (pr.dvd_of_dvd_pow a)
      · exact no_factor hp6 (by omega) (pr.dvd_of_dvd_pow a)
    exact ⟨fun h => bad11 (by rw [h]), fun h => bad11 (by rw [h]; decide)⟩
  -- Since L2.length ≤ 1, at least one prime has mod 3 = 1; and we force all mod 1 primes to have e = 1
  have e_eq_1_of_mod1 : ∀ (a e : ℕ), a.Prime → 67 ≤ a → a % 3 = 1 → 0 < e → ¬ 3 ∣ sigma 1 (a^e) →
      a^e * (67 * 73 * 79 * 97 * 103) * 3404025 < 10^21 → e = 1 := by
    intro a e ha hl hm he h3 hsz
    by_contra! hne
    have h3e : 3 ≤ e := by
      rcases mod3_exp_cases ha (by omega) he h3 with ⟨_, h | h⟩ | ⟨h, _⟩
      · exact absurd h hne
      · exact h
      · omega
    have : 67^3 ≤ a^e := (Nat.pow_le_pow_left hl 3).trans (Nat.pow_le_pow_right (by omega) h3e)
    have hbig : 3404025 * 67^3 * (67 * 73 * 79 * 97 * 103) < 10^21 :=
      lt_of_le_of_lt (by
        calc 3404025 * 67^3 * (67 * 73 * 79 * 97 * 103)
            = 67^3 * (67 * 73 * 79 * 97 * 103) * 3404025 := by ring
          _ ≤ a^e * (67 * 73 * 79 * 97 * 103) * 3404025 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)) hsz
    exact (by decide : ¬ 3404025 * 67^3 * (67 * 73 * 79 * 97 * 103) < 10^21) hbig
  have e_eq_2_of_mod2 : ∀ (a e : ℕ), a.Prime → 67 ≤ a → a % 3 = 2 → 0 < e → ¬ 3 ∣ sigma 1 (a^e) →
      a^e * (67 * 73 * 79 * 97 * 103) * 3404025 < 10^21 → e = 2 := by
    intro a e ha hl hm he h3 hsz
    by_contra! hne
    have h4e : 4 ≤ e := by
      rcases mod3_exp_cases ha (by omega) he h3 with ⟨h, _⟩ | ⟨_, h | h⟩
      · omega
      · exact absurd h hne
      · exact h
    have : 71^4 ≤ a^e := (Nat.pow_le_pow_left (mod2_ge71 ha hm hl) 4).trans (Nat.pow_le_pow_right (by omega) h4e)
    have hbig : 3404025 * 71^4 * (67 * 73 * 79 * 97 * 103) < 10^21 :=
      lt_of_le_of_lt (by
        calc 3404025 * 71^4 * (67 * 73 * 79 * 97 * 103)
            = 71^4 * (67 * 73 * 79 * 97 * 103) * 3404025 := by ring
          _ ≤ a^e * (67 * 73 * 79 * 97 * 103) * 3404025 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)) hsz
    exact (by decide : ¬ 3404025 * 71^4 * (67 * 73 * 79 * 97 * 103) < 10^21) hbig
  -- Split into L2.length = 0 and L2.length = 1
  rcases (show L2.length = 0 ∨ L2.length = 1 by omega) with hl2 | hl2
  · -- Case k2 = 0: all 6 tail primes ≡ 1 (mod 3), all exponents = 1
    have hL2_nil : L2 = [] := List.eq_nil_of_length_eq_zero hl2
    have hm1 : x₁ % 3 = 1 := by
      rcases (hP_tail x₁ (by simp [tail])).2.2 with h | h; exact h
      exfalso; have : x₁ ∈ L2 := List.mem_filter.mpr ⟨by simp [tail], by simp [h]⟩; simp [hL2_nil] at this
    have hm2 : x₂ % 3 = 1 := by
      rcases (hP_tail x₂ (by simp [tail])).2.2 with h | h; exact h
      exfalso; have : x₂ ∈ L2 := List.mem_filter.mpr ⟨by simp [tail], by simp [h]⟩; simp [hL2_nil] at this
    have hm3 : x₃ % 3 = 1 := by
      rcases (hP_tail x₃ (by simp [tail])).2.2 with h | h; exact h
      exfalso; have : x₃ ∈ L2 := List.mem_filter.mpr ⟨by simp [tail], by simp [h]⟩; simp [hL2_nil] at this
    have hm4 : x₄ % 3 = 1 := by
      rcases (hP_tail x₄ (by simp [tail])).2.2 with h | h; exact h
      exfalso; have : x₄ ∈ L2 := List.mem_filter.mpr ⟨by simp [tail], by simp [h]⟩; simp [hL2_nil] at this
    have hm5 : x₅ % 3 = 1 := by
      rcases (hP_tail x₅ (by simp [tail])).2.2 with h | h; exact h
      exfalso; have : x₅ ∈ L2 := List.mem_filter.mpr ⟨by simp [tail], by simp [h]⟩; simp [hL2_nil] at this
    have hm6 : x₆ % 3 = 1 := by
      rcases (hP_tail x₆ (by simp [tail])).2.2 with h | h; exact h
      exfalso; have : x₆ ∈ L2 := List.mem_filter.mpr ⟨by simp [tail], by simp [h]⟩; simp [hL2_nil] at this
    have he1_1 : e₁ = 1 := by
      have rest : 67 * 73 * 79 * 97 * 103 ≤ x₂ * x₃ * x₄ * x₅ * x₆ :=
        mod1_chain_5 hp2 hp3 hp4 hp5 hp6 hm2 hm3 hm4 hm5 hm6 (by omega) h23 h34 h45 h56
      have hsz : x₁^e₁ * (67 * 73 * 79 * 97 * 103) * 3404025 < 10^21 := by
        have h1 : x₁^e₁ * (x₂ * x₃ * x₄ * x₅ * x₆) * base ≤
            base * x₁^e₁ * x₂^e₂ * x₃^e₃ * x₄^e₄ * x₅^e₅ * x₆^e₆ := by
          have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.le_self_pow he2.ne' x₂) (Nat.le_self_pow he3.ne' x₃))
            (Nat.le_self_pow he4.ne' x₄)) (Nat.le_self_pow he5.ne' x₅))
            (Nat.le_self_pow he6.ne' x₆)
          calc x₁^e₁ * (x₂ * x₃ * x₄ * x₅ * x₆) * base
              = base * x₁^e₁ * (x₂ * x₃ * x₄ * x₅ * x₆) := by ring
            _ ≤ base * x₁^e₁ * (x₂^e₂ * x₃^e₃ * x₄^e₄ * x₅^e₅ * x₆^e₆) :=
                Nat.mul_le_mul_left _ this
            _ = base * x₁^e₁ * x₂^e₂ * x₃^e₃ * x₄^e₄ * x₅^e₅ * x₆^e₆ := by ring
        exact lt_of_le_of_lt ((Nat.mul_le_mul (Nat.mul_le_mul_left _ rest) hbase_le).trans h1) hn
      exact e_eq_1_of_mod1 x₁ e₁ hp1 xl hm1 he1 n3_1 hsz
    have he2_1 : e₂ = 1 := by
      have rest : 67 * 73 * 79 * 97 * 103 ≤ x₁ * x₃ * x₄ * x₅ * x₆ :=
        mod1_chain_5 hp1 hp3 hp4 hp5 hp6 hm1 hm3 hm4 hm5 hm6 xl (by omega) h34 h45 h56
      have hsz : x₂^e₂ * (67 * 73 * 79 * 97 * 103) * 3404025 < 10^21 := by
        have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.le_self_pow he1.ne' x₁) (Nat.le_self_pow he3.ne' x₃))
          (Nat.le_self_pow he4.ne' x₄)) (Nat.le_self_pow he5.ne' x₅))
          (Nat.le_self_pow he6.ne' x₆)
        calc x₂^e₂ * (67 * 73 * 79 * 97 * 103) * 3404025
            ≤ x₂^e₂ * (x₁ * x₃ * x₄ * x₅ * x₆) * base :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ rest) hbase_le
          _ ≤ x₂^e₂ * (x₁^e₁ * x₃^e₃ * x₄^e₄ * x₅^e₅ * x₆^e₆) * base :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
          _ = base * x₁^e₁ * x₂^e₂ * x₃^e₃ * x₄^e₄ * x₅^e₅ * x₆^e₆ := by ring
          _ < 10^21 := hn
      exact e_eq_1_of_mod1 x₂ e₂ hp2 (by omega) hm2 he2 n3_2 hsz
    have he3_1 : e₃ = 1 := by
      have rest : 67 * 73 * 79 * 97 * 103 ≤ x₁ * x₂ * x₄ * x₅ * x₆ :=
        mod1_chain_5 hp1 hp2 hp4 hp5 hp6 hm1 hm2 hm4 hm5 hm6 xl h12 (by omega) h45 h56
      have hsz : x₃^e₃ * (67 * 73 * 79 * 97 * 103) * 3404025 < 10^21 := by
        have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.le_self_pow he1.ne' x₁) (Nat.le_self_pow he2.ne' x₂))
          (Nat.le_self_pow he4.ne' x₄)) (Nat.le_self_pow he5.ne' x₅))
          (Nat.le_self_pow he6.ne' x₆)
        calc x₃^e₃ * (67 * 73 * 79 * 97 * 103) * 3404025
            ≤ x₃^e₃ * (x₁ * x₂ * x₄ * x₅ * x₆) * base :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ rest) hbase_le
          _ ≤ x₃^e₃ * (x₁^e₁ * x₂^e₂ * x₄^e₄ * x₅^e₅ * x₆^e₆) * base :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
          _ = base * x₁^e₁ * x₂^e₂ * x₃^e₃ * x₄^e₄ * x₅^e₅ * x₆^e₆ := by ring
          _ < 10^21 := hn
      exact e_eq_1_of_mod1 x₃ e₃ hp3 (by omega) hm3 he3 n3_3 hsz
    have he4_1 : e₄ = 1 := by
      have rest : 67 * 73 * 79 * 97 * 103 ≤ x₁ * x₂ * x₃ * x₅ * x₆ :=
        mod1_chain_5 hp1 hp2 hp3 hp5 hp6 hm1 hm2 hm3 hm5 hm6 xl h12 h23 (by omega) h56
      have hsz : x₄^e₄ * (67 * 73 * 79 * 97 * 103) * 3404025 < 10^21 := by
        have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.le_self_pow he1.ne' x₁) (Nat.le_self_pow he2.ne' x₂))
          (Nat.le_self_pow he3.ne' x₃)) (Nat.le_self_pow he5.ne' x₅))
          (Nat.le_self_pow he6.ne' x₆)
        calc x₄^e₄ * (67 * 73 * 79 * 97 * 103) * 3404025
            ≤ x₄^e₄ * (x₁ * x₂ * x₃ * x₅ * x₆) * base :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ rest) hbase_le
          _ ≤ x₄^e₄ * (x₁^e₁ * x₂^e₂ * x₃^e₃ * x₅^e₅ * x₆^e₆) * base :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
          _ = base * x₁^e₁ * x₂^e₂ * x₃^e₃ * x₄^e₄ * x₅^e₅ * x₆^e₆ := by ring
          _ < 10^21 := hn
      exact e_eq_1_of_mod1 x₄ e₄ hp4 (by omega) hm4 he4 n3_4 hsz
    have he5_1 : e₅ = 1 := by
      have rest : 67 * 73 * 79 * 97 * 103 ≤ x₁ * x₂ * x₃ * x₄ * x₆ :=
        mod1_chain_5 hp1 hp2 hp3 hp4 hp6 hm1 hm2 hm3 hm4 hm6 xl h12 h23 h34 (by omega)
      have hsz : x₅^e₅ * (67 * 73 * 79 * 97 * 103) * 3404025 < 10^21 := by
        have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.le_self_pow he1.ne' x₁) (Nat.le_self_pow he2.ne' x₂))
          (Nat.le_self_pow he3.ne' x₃)) (Nat.le_self_pow he4.ne' x₄))
          (Nat.le_self_pow he6.ne' x₆)
        calc x₅^e₅ * (67 * 73 * 79 * 97 * 103) * 3404025
            ≤ x₅^e₅ * (x₁ * x₂ * x₃ * x₄ * x₆) * base :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ rest) hbase_le
          _ ≤ x₅^e₅ * (x₁^e₁ * x₂^e₂ * x₃^e₃ * x₄^e₄ * x₆^e₆) * base :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
          _ = base * x₁^e₁ * x₂^e₂ * x₃^e₃ * x₄^e₄ * x₅^e₅ * x₆^e₆ := by ring
          _ < 10^21 := hn
      exact e_eq_1_of_mod1 x₅ e₅ hp5 (by omega) hm5 he5 n3_5' hsz
    have he6_1 : e₆ = 1 := by
      have rest : 67 * 73 * 79 * 97 * 103 ≤ x₁ * x₂ * x₃ * x₄ * x₅ :=
        mod1_chain_5 hp1 hp2 hp3 hp4 hp5 hm1 hm2 hm3 hm4 hm5 xl h12 h23 h34 h45
      have hsz : x₆^e₆ * (67 * 73 * 79 * 97 * 103) * 3404025 < 10^21 := by
        have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.le_self_pow he1.ne' x₁) (Nat.le_self_pow he2.ne' x₂))
          (Nat.le_self_pow he3.ne' x₃)) (Nat.le_self_pow he4.ne' x₄))
          (Nat.le_self_pow he5.ne' x₅)
        calc x₆^e₆ * (67 * 73 * 79 * 97 * 103) * 3404025
            ≤ x₆^e₆ * (x₁ * x₂ * x₃ * x₄ * x₅) * base :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ rest) hbase_le
          _ ≤ x₆^e₆ * (x₁^e₁ * x₂^e₂ * x₃^e₃ * x₄^e₄ * x₅^e₅) * base :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
          _ = base * x₁^e₁ * x₂^e₂ * x₃^e₃ * x₄^e₄ * x₅^e₅ * x₆^e₆ := by ring
          _ < 10^21 := hn
      exact e_eq_1_of_mod1 x₆ e₆ hp6 (by omega) hm6 he6 n3_6 hsz
    subst he1_1 he2_1 he3_1 he4_1 he5_1 he6_1
    simp only [pow_one, sigma_prime hp1, sigma_prime hp2, sigma_prime hp3,
      sigma_prime hp4, sigma_prime hp5, sigma_prime hp6] at hn eq
    have tt : t = 2 := by
      have h2 : 2 ∣ 2 * (base * x₁ * x₂ * x₃ * x₄ * x₅ * x₆) + t := by
        rw [← eq]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (twice o1) _) _) _) _) _) _
      omega
    subst tt
    dsimp only [base] at eq
    rw [ce2] at hn eq
    rcases b_cases with rfl | rfl | rfl
    · have hsig : 121 * sigma 1 (5^2) * sigma 1 (41^2) = 6462973 := by
        rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
          sigma_one_apply_prime_pow (by decide : Nat.Prime 41)]; decide
      rw [hsig] at eq
      have hn2 : 3404025 * x₁ * x₂ * x₃ * x₄ * x₅ * x₆ < 10^21 := hn
      exact close_k20 checked_k20_2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hp1 hp2 hm1 hm2 xl h12 h23 h34 h45 h56 o3 o4 o5 o6 hn2 eq
    · have hsig : 121 * sigma 1 (5^4) * sigma 1 (41^2) = 162825223 := by
        rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
          sigma_one_apply_prime_pow (by decide : Nat.Prime 41)]; decide
      rw [hsig] at eq
      have hn4 : 85100625 * x₁ * x₂ * x₃ * x₄ * x₅ * x₆ < 10^21 := hn
      exact close_k20 checked_k20_4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hp1 hp2 hm1 hm2 xl h12 h23 h34 h45 h56 o3 o4 o5 o6 hn4 eq
    · have hsig : 121 * sigma 1 (5^6) * sigma 1 (41^2) = 4071881473 := by
        rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
          sigma_one_apply_prime_pow (by decide : Nat.Prime 41)]; decide
      rw [hsig] at eq
      have hn6 : 2127515625 * x₁ * x₂ * x₃ * x₄ * x₅ * x₆ < 10^21 := hn
      exact close_k20 checked_k20_6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hp1 hp2 hm1 hm2 xl h12 h23 h34 h45 h56 o3 o4 o5 o6 hn6 eq
  · -- Case k2 = 1: b = 2, c = 2, exactly one tail prime q ≡ 2 (mod 3) with exp 2, other 5 ≡ 1 (mod 3) with exp 1
    have hl1 : L1.length = 5 := by omega
    have hL2_ge71 : 71 ≤ L2.prod := (hL2_ge L2 hL2_P hL2_S).1 hl2
    have hL1_ge5 : 67 * 73 * 79 * 97 * 103 ≤ L1.prod := (mod1_chain_any hL1_P hL1_S (by omega)).2.1 hl1
    have hb2 : b = 2 := by
      rcases b_cases with h | h | h
      · exact h
      · exfalso
        have : 81 * 5^4 * 41^2 * (71^2 * (67 * 73 * 79 * 97 * 103)) ≤
            base * (L2.prod^2 * L1.prod) := by
          dsimp only [base]; rw [h, ce2]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hL2_ge71 2) hL1_ge5)
        exact (by decide : ¬ 81 * 5^4 * 41^2 * (71^2 * (67 * 73 * 79 * 97 * 103)) < 10^21)
          (lt_of_le_of_lt (this.trans (Nat.mul_le_mul_left base hprod_le))
            (by simpa only [← mul_assoc] using hn))
      · exfalso
        have : 81 * 5^6 * 41^2 * (71^2 * (67 * 73 * 79 * 97 * 103)) ≤
            base * (L2.prod^2 * L1.prod) := by
          dsimp only [base]; rw [h, ce2]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hL2_ge71 2) hL1_ge5)
        exact (by decide : ¬ 81 * 5^6 * 41^2 * (71^2 * (67 * 73 * 79 * 97 * 103)) < 10^21)
          (lt_of_le_of_lt (this.trans (Nat.mul_le_mul_left base hprod_le))
            (by simpa only [← mul_assoc] using hn))
    have hbase_eq : base = 3404025 := by dsimp only [base]; rw [hb2, ce2]; decide
    have hsig_eq : 121 * sigma 1 (5^b) * sigma 1 (41^c) = 6462973 := by
      rw [hb2, ce2, sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
        sigma_one_apply_prime_pow (by decide : Nat.Prime 41)]
      decide
    rw [show 81 * 5^b * 41^c = 3404025 from hbase_eq] at hn
    rw [hbase_eq, hsig_eq] at eq
    -- Identify which of x₁..x₆ is the unique element of L2
    have mem_L2_iff : ∀ p ∈ tail, p ∈ L2 ↔ p % 3 = 2 := fun p hp => by
      simp [L2, hp]
    have only_one : ∀ a b : ℕ, a ∈ tail → b ∈ tail → a % 3 = 2 → b % 3 = 2 → a = b := by
      intro a b ha hb hma hmb
      obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp hl2
      have haz : a = z := by simpa [hz] using (mem_L2_iff a ha).mpr hma
      have hbz : b = z := by simpa [hz] using (mem_L2_iff b hb).mpr hmb
      exact haz.trans hbz.symm
    have get_m1 (a : ℕ) (ha : a ∈ tail) (hnot : a % 3 ≠ 2) : a % 3 = 1 := by
      rcases (hP_tail a ha).2.2 with h | h; exact h; exact absurd h hnot
    obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp hl2
    have hz_in : z ∈ L2 := by rw [hz]; exact List.mem_cons_self ..
    have hz_mem : z ∈ tail := (List.mem_filter.mp hz_in).1
    have hmq_z : z % 3 = 2 := by simpa using (List.mem_filter.mp hz_in).2
    simp only [tail, List.mem_cons, List.not_mem_nil, or_false] at hz_mem
    rcases hz_mem with hzx | hzx | hzx | hzx | hzx | hzx
    · have mq : x₁ % 3 = 2 := hzx ▸ hmq_z
      exact handle_k21 hp1 hp2 hp3 hp4 hp5 hp6 o2 o3 o4 o5 o6
        he1 he2 he3 he4 he5 he6 mq
        (get_m1 x₂ (by simp [tail]) (fun h => by have := only_one x₁ x₂ (by simp [tail]) (by simp [tail]) mq h; omega))
        (get_m1 x₃ (by simp [tail]) (fun h => by have := only_one x₁ x₃ (by simp [tail]) (by simp [tail]) mq h; omega))
        (get_m1 x₄ (by simp [tail]) (fun h => by have := only_one x₁ x₄ (by simp [tail]) (by simp [tail]) mq h; omega))
        (get_m1 x₅ (by simp [tail]) (fun h => by have := only_one x₁ x₅ (by simp [tail]) (by simp [tail]) mq h; omega))
        (get_m1 x₆ (by simp [tail]) (fun h => by have := only_one x₁ x₆ (by simp [tail]) (by simp [tail]) mq h; omega))
        xl (by omega) h23 h34 h45 h56 n3_1 n3_2 n3_3 n3_4 n3_5' n3_6 gaps t_ne11 hn eq
    · have mq : x₂ % 3 = 2 := hzx ▸ hmq_z
      exact handle_k21 hp2 hp1 hp3 hp4 hp5 hp6 o1 o3 o4 o5 o6
        he2 he1 he3 he4 he5 he6 mq
        (get_m1 x₁ (by simp [tail]) (fun h => by have := only_one x₂ x₁ (by simp [tail]) (by simp [tail]) mq h; omega))
        (get_m1 x₃ (by simp [tail]) (fun h => by have := only_one x₂ x₃ (by simp [tail]) (by simp [tail]) mq h; omega))
        (get_m1 x₄ (by simp [tail]) (fun h => by have := only_one x₂ x₄ (by simp [tail]) (by simp [tail]) mq h; omega))
        (get_m1 x₅ (by simp [tail]) (fun h => by have := only_one x₂ x₅ (by simp [tail]) (by simp [tail]) mq h; omega))
        (get_m1 x₆ (by simp [tail]) (fun h => by have := only_one x₂ x₆ (by simp [tail]) (by simp [tail]) mq h; omega))
        (by omega) xl (by omega) h34 h45 h56 n3_2 n3_1 n3_3 n3_4 n3_5' n3_6 gaps t_ne11
        (by convert hn using 1; ring) (by convert eq using 1 <;> ring)
    · have mq : x₃ % 3 = 2 := hzx ▸ hmq_z
      exact handle_k21 hp3 hp1 hp2 hp4 hp5 hp6 o1 o2 o4 o5 o6
        he3 he1 he2 he4 he5 he6 mq
        (get_m1 x₁ (by simp [tail]) (fun h => by have := only_one x₃ x₁ (by simp [tail]) (by simp [tail]) mq h; omega))
        (get_m1 x₂ (by simp [tail]) (fun h => by have := only_one x₃ x₂ (by simp [tail]) (by simp [tail]) mq h; omega))
        (get_m1 x₄ (by simp [tail]) (fun h => by have := only_one x₃ x₄ (by simp [tail]) (by simp [tail]) mq h; omega))
        (get_m1 x₅ (by simp [tail]) (fun h => by have := only_one x₃ x₅ (by simp [tail]) (by simp [tail]) mq h; omega))
        (get_m1 x₆ (by simp [tail]) (fun h => by have := only_one x₃ x₆ (by simp [tail]) (by simp [tail]) mq h; omega))
        (by omega) xl h12 (by omega) h45 h56 n3_3 n3_1 n3_2 n3_4 n3_5' n3_6 gaps t_ne11
        (by convert hn using 1; ring) (by convert eq using 1 <;> ring)
    · have mq : x₄ % 3 = 2 := hzx ▸ hmq_z
      exact handle_k21 hp4 hp1 hp2 hp3 hp5 hp6 o1 o2 o3 o5 o6
        he4 he1 he2 he3 he5 he6 mq
        (get_m1 x₁ (by simp [tail]) (fun h => by have := only_one x₄ x₁ (by simp [tail]) (by simp [tail]) mq h; omega))
        (get_m1 x₂ (by simp [tail]) (fun h => by have := only_one x₄ x₂ (by simp [tail]) (by simp [tail]) mq h; omega))
        (get_m1 x₃ (by simp [tail]) (fun h => by have := only_one x₄ x₃ (by simp [tail]) (by simp [tail]) mq h; omega))
        (get_m1 x₅ (by simp [tail]) (fun h => by have := only_one x₄ x₅ (by simp [tail]) (by simp [tail]) mq h; omega))
        (get_m1 x₆ (by simp [tail]) (fun h => by have := only_one x₄ x₆ (by simp [tail]) (by simp [tail]) mq h; omega))
        (by omega) xl h12 h23 (by omega) h56 n3_4 n3_1 n3_2 n3_3 n3_5' n3_6 gaps t_ne11
        (by convert hn using 1; ring) (by convert eq using 1 <;> ring)
    · have mq : x₅ % 3 = 2 := hzx ▸ hmq_z
      exact handle_k21 hp5 hp1 hp2 hp3 hp4 hp6 o1 o2 o3 o4 o6
        he5 he1 he2 he3 he4 he6 mq
        (get_m1 x₁ (by simp [tail]) (fun h => by have := only_one x₅ x₁ (by simp [tail]) (by simp [tail]) mq h; omega))
        (get_m1 x₂ (by simp [tail]) (fun h => by have := only_one x₅ x₂ (by simp [tail]) (by simp [tail]) mq h; omega))
        (get_m1 x₃ (by simp [tail]) (fun h => by have := only_one x₅ x₃ (by simp [tail]) (by simp [tail]) mq h; omega))
        (get_m1 x₄ (by simp [tail]) (fun h => by have := only_one x₅ x₄ (by simp [tail]) (by simp [tail]) mq h; omega))
        (get_m1 x₆ (by simp [tail]) (fun h => by have := only_one x₅ x₆ (by simp [tail]) (by simp [tail]) mq h; omega))
        (by omega) xl h12 h23 h34 (by omega) n3_5' n3_1 n3_2 n3_3 n3_4 n3_6 gaps t_ne11
        (by convert hn using 1; ring) (by convert eq using 1 <;> ring)
    · have mq : x₆ % 3 = 2 := hzx ▸ hmq_z
      exact handle_k21 hp6 hp1 hp2 hp3 hp4 hp5 o1 o2 o3 o4 o5
        he6 he1 he2 he3 he4 he5 mq
        (get_m1 x₁ (by simp [tail]) (fun h => by have := only_one x₆ x₁ (by simp [tail]) (by simp [tail]) mq h; omega))
        (get_m1 x₂ (by simp [tail]) (fun h => by have := only_one x₆ x₂ (by simp [tail]) (by simp [tail]) mq h; omega))
        (get_m1 x₃ (by simp [tail]) (fun h => by have := only_one x₆ x₃ (by simp [tail]) (by simp [tail]) mq h; omega))
        (get_m1 x₄ (by simp [tail]) (fun h => by have := only_one x₆ x₄ (by simp [tail]) (by simp [tail]) mq h; omega))
        (get_m1 x₅ (by simp [tail]) (fun h => by have := only_one x₆ x₅ (by simp [tail]) (by simp [tail]) mq h; omega))
        (by omega) xl h12 h23 h34 h45 n3_6 n3_1 n3_2 n3_3 n3_4 n3_5' gaps t_ne11
        (by convert hn using 1; ring) (by convert eq using 1 <;> ring)

private lemma close_part2 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3,4,true),(5,2,false),(41,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 63) ∧ ys.length = 6 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys h _
  obtain ⟨slot, hy, hl⟩ := h
  rcases ys with _ | ⟨⟨x₁, e₁⟩, _ | ⟨⟨x₂, e₂⟩, _ | ⟨⟨x₃, e₃⟩, _ | ⟨⟨x₄, e₄⟩, _ | ⟨⟨x₅, e₅⟩, _ | ⟨⟨x₆, e₆⟩, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hl
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨xl, _, hp1, o1, he1, h12, _, hp2, o2, he2, h23, _, hp3, o3, he3, h34, _, hp4, o4, he4,
    h45, _, hp5, o5, he5, h56, _, hp6, o6, he6, _⟩ := hy
  obtain ⟨⟨a, u⟩, xs, ha, s₁, rfl⟩ := List.forall₂_cons_left_iff.mp slot
  obtain ⟨⟨v, b⟩, xs, hb, s₂, rfl⟩ := List.forall₂_cons_left_iff.mp s₁
  obtain ⟨⟨w, c⟩, xs, hc, s₃, rfl⟩ := List.forall₂_cons_left_iff.mp s₂
  obtain rfl := List.forall₂_nil_left_iff.mp s₃
  obtain rfl : 3 = a := ha.2.1
  obtain rfl : 5 = v := hb.2.1
  obtain rfl : 41 = w := hc.2.1
  obtain rfl : 4 = u := ha.2.2.2 rfl
  intro n hn hw hdef
  have hn' : n = 81 * 5^b * 41^c * x₁^e₁ * x₂^e₂ * x₃^e₃ * x₄^e₄ * x₅^e₅ * x₆^e₆ := by
    simp only [n, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  have low : 67 ≤ x₁ := by
    by_contra! ge
    rcases (show x₁ = 63 ∨ x₁ = 64 ∨ x₁ = 65 ∨ x₁ = 66 by omega) with rfl | rfl | rfl | rfl <;>
      exact (by decide : ¬Nat.Prime _) hp1
  exact exclude_part2 hb.2.2.1 hc.2.2.1 he1 he2 he3 he4 he5 he6 hp1 hp2 hp3 hp4 hp5 hp6
    o1 o2 o3 o4 o5 o6 low (by omega) (by omega) (by omega) (by omega) (by omega) hn hw hdef

end CaseH3

open CaseH3

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H3_R1_H1_R1.H3 :=
  ⟨close_part1, close_part2⟩
