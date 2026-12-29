import OMAStatements.S_oeis_a230494

-- Reduction oeis-a230494.R2 of Sun's square and triangular representations
-- Credit: @winsid96

/-!
For y ≥ 2 the forbidden values are given by two linear congruences.
Their common modulus is the absolute norm d of a pair in ℤ[√2]. There
is no primality or coprimality constraint on d. Every composite gives
a witness with both coordinates strictly smaller than √d in absolute
value, by pigeonholing modulo its least prime factor. Conversely the
norm of the two linear forms gives divisibility after cancellation.

H1 and H2 are the remaining square and triangular avoidance problems.
The converse proves necessity as well. The first square assertion alone
also forces quantitative lower bounds on the number of admissible y.
-/

namespace OMA.R_oeis_a230494_R2

open OMA.S_oeis_a230494

/-- Avoiding the two lines along positive square shifts. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≠ 2 → n ≠ 69 → n ≠ 76 →
    ∃ x y : ℕ, 0 < x ∧ 2 ≤ y ∧ x ^ 2 + y = n ∧
      ¬ ∃ a b : ℤ, let d := |a ^ 2 - 2 * b ^ 2|
          1 < d ∧ d ^ 2 < 2 * (y : ℤ) ^ 2 ∧ a ^ 2 < d ∧ b ^ 2 < d ∧
            d ∣ a - 2 * (y : ℤ) * b ∧ d ∣ b - (y : ℤ) * a

/-- Avoiding the same lines along positive triangular shifts. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n ≠ 2 → n ≠ 15 →
    ∃ x y : ℕ, 0 < x ∧ 2 ≤ y ∧ x * (x + 1) / 2 + y = n ∧
      ¬ ∃ a b : ℤ, let d := |a ^ 2 - 2 * b ^ 2|
          1 < d ∧ d ^ 2 < 2 * (y : ℤ) ^ 2 ∧ a ^ 2 < d ∧ b ^ 2 < d ∧
            d ∣ a - 2 * (y : ℤ) * b ∧ d ∣ b - (y : ℤ) * a

section

open Finset in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0544cdb7c3c10532412c982c964015c50fb00e1/proofs/mo-98278.lean#L1093-L1130 (via LTS Wiki)
theorem thue_pigeonhole {p : ℕ} (hp : p.Prime) (u : ℤ) :
    ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ |x| ≤ (Nat.sqrt p : ℤ) ∧ |y| ≤ (Nat.sqrt p : ℤ) ∧
      (p : ℤ) ∣ (x - u * y) := by
  have hp_pos : 0 < p := hp.pos
  set k : ℕ := Nat.sqrt p
  have hk_lt : p < (k + 1) * (k + 1) := Nat.lt_succ_sqrt p
  let I : Finset ℕ := Finset.range (k + 1)
  have hcard : p < (I ×ˢ I).card := by
    simp [I, card_product, card_range, hk_lt]
  let f : ℕ × ℕ → Fin p := fun q =>
    ⟨(((q.1 : ℤ) - u * (q.2 : ℤ)).emod (p : ℤ)).toNat, by
      have hpz : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos
      have hnn := Int.emod_nonneg ((q.1 : ℤ) - u * (q.2 : ℤ)) hpz.ne'
      have hlt := Int.emod_lt_of_pos ((q.1 : ℤ) - u * (q.2 : ℤ)) hpz
      exact (Int.toNat_lt hnn).mpr hlt⟩
  have hcard' : (Finset.univ : Finset (Fin p)).card < (I ×ˢ I).card := by simpa using hcard
  obtain ⟨q₁, hq₁, q₂, hq₂, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard' (f := f) fun _ _ => mem_univ _
  simp only [I, mem_product, mem_range] at hq₁ hq₂
  refine ⟨(q₁.1 : ℤ) - (q₂.1 : ℤ), (q₁.2 : ℤ) - (q₂.2 : ℤ), ?_, ?_, ?_, ?_⟩
  · by_contra h
    apply hne
    ext <;> omega
  · rw [abs_le]; constructor <;> omega
  · rw [abs_le]; constructor <;> omega
  · have hpz : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos
    have hval : (((q₁.1 : ℤ) - u * (q₁.2 : ℤ)) % (p : ℤ)).toNat =
        (((q₂.1 : ℤ) - u * (q₂.2 : ℤ)) % (p : ℤ)).toNat := by
      exact congrArg Fin.val hfeq
    have hn1 := Int.emod_nonneg ((q₁.1 : ℤ) - u * (q₁.2 : ℤ)) hpz.ne'
    have hn2 := Int.emod_nonneg ((q₂.1 : ℤ) - u * (q₂.2 : ℤ)) hpz.ne'
    have hmod : ((q₁.1 : ℤ) - u * (q₁.2 : ℤ)) % (p : ℤ) =
        ((q₂.1 : ℤ) - u * (q₂.2 : ℤ)) % (p : ℤ) := by
      have := congrArg (fun n : ℕ => (n : ℤ)) hval
      rwa [Int.toNat_of_nonneg hn1, Int.toNat_of_nonneg hn2] at this
    have hdvd : (p : ℤ) ∣ (((q₁.1 : ℤ) - u * (q₁.2 : ℤ)) - ((q₂.1 : ℤ) - u * (q₂.2 : ℤ))) := by
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, hmod, sub_self, Int.zero_emod]
    convert hdvd using 1; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0544cdb7c3c10532412c982c964015c50fb00e1/reductions/mo-152689.R3.lean#L3458-L3473 (via LTS Wiki)
lemma int_eq_zero_of_sq_eq_two_mul_sq {x y : ℤ} (h : x ^ 2 = 2 * y ^ 2) : x = 0 := by
  by_contra hx
  have hy : y ≠ 0 := by
    intro hy
    subst hy
    simp at h
    exact hx h
  have hq : ((x : ℚ) / (y : ℚ)) ^ 2 = 2 := by
    have hQ : (x : ℚ) ^ 2 = 2 * (y : ℚ) ^ 2 := by exact_mod_cast h
    have hyQ : (y : ℚ) ≠ 0 := by exact_mod_cast hy
    field_simp [hyQ]
    rw [hQ]
    ring
  have hsquare : IsSquare ((2 : ℤ) : ℚ) :=
    ⟨(x : ℚ) / (y : ℚ), by simpa [sq] using hq.symm⟩
  exact (Int.prime_two.not_isSquare) (Rat.isSquare_intCast_iff.mp hsquare)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0544cdb7c3c10532412c982c964015c50fb00e1/proofs/oeis-a255350.lean#L196-L202 (via LTS Wiki)
theorem eq_of_dvd_of_lt_two_mul {m v : ℤ} (hm : 0 < m) (hv : m ∣ v)
    (h0 : 0 < v) (h2 : v < 2 * m) : v = m := by
  obtain ⟨k, rfl⟩ := hv
  have h1 : 1 ≤ k := by nlinarith
  have hk2 : k < 2 := by nlinarith
  have hk : k = 1 := by omega
  rw [hk, mul_one]

theorem short_pair {q : ℕ} (hq : q.Prime) (u : ℤ) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a ^ 2 < (q : ℤ) ∧ b ^ 2 < (q : ℤ) ∧
      (q : ℤ) ∣ a - u * b := by
  obtain ⟨a, b, hab, ha, hb, hd⟩ := thue_pigeonhole hq u
  have hlt : q.sqrt ^ 2 < q := (Nat.sqrt_le' q).lt_of_ne (by
    intro he
    exact (Nat.prime_iff.mp hq).not_isSquare ⟨q.sqrt, by rw [← sq]; exact he.symm⟩)
  have bound (z : ℤ) (hz : |z| ≤ (q.sqrt : ℤ)) : z ^ 2 < (q : ℤ) := by
    rw [← sq_abs z]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (abs_nonneg _) hz 2) (by exact_mod_cast hlt)
  exact ⟨a, b, hab, bound a ha, bound b hb, hd⟩

end

section

/-- Every prime divisor is an absolute norm of a short vector on both lines. -/
theorem short_norm {q : ℕ} (hq : q.Prime) {y : ℤ} (hy : (q : ℤ) ∣ 2 * y ^ 2 - 1) :
    ∃ a b : ℤ, |a ^ 2 - 2 * b ^ 2| = (q : ℤ) ∧ a ^ 2 < (q : ℤ) ∧ b ^ 2 < (q : ℤ) ∧
      (q : ℤ) ∣ a - 2 * y * b ∧ (q : ℤ) ∣ b - y * a := by
  obtain ⟨a, b, hn, ha, hb, h₁⟩ := short_pair hq (2 * y)
  have h₂ : (q : ℤ) ∣ b - y * a := by
    rw [show b - y * a = -((2 * y ^ 2 - 1) * b + y * (a - 2 * y * b)) by ring]
    exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_left hy _) (dvd_mul_of_dvd_right h₁ _))
  have hd : (q : ℤ) ∣ a ^ 2 - 2 * b ^ 2 := by
    rw [show a ^ 2 - 2 * b ^ 2 = a * (a - 2 * y * b) - 2 * b * (b - y * a) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _)
  have hne : a ^ 2 - 2 * b ^ 2 ≠ 0 := by
    intro he
    have haz := int_eq_zero_of_sq_eq_two_mul_sq (sub_eq_zero.mp he)
    have hbz : b = 0 := by nlinarith [sq_nonneg b]
    exact hn.elim (· haz) (· hbz)
  refine ⟨a, b, ?_, ha, hb, h₁, h₂⟩
  apply eq_of_dvd_of_lt_two_mul (by exact_mod_cast hq.pos) ((dvd_abs _ _).mpr hd) (abs_pos.mpr hne)
  rw [abs_lt]
  constructor <;> linarith [sq_nonneg a, sq_nonneg b]

theorem composite_short_norm {y : ℕ} (hy : 2 ≤ y) (hc : ¬ (2 * y ^ 2 - 1).Prime) :
    ∃ a b : ℤ, let d := |a ^ 2 - 2 * b ^ 2|
      1 < d ∧ d ^ 2 < 2 * (y : ℤ) ^ 2 ∧ a ^ 2 < d ∧ b ^ 2 < d ∧
        d ∣ a - 2 * (y : ℤ) * b ∧ d ∣ b - (y : ℤ) * a := by
  have hy2 : 4 ≤ y ^ 2 := by nlinarith
  let q := (2 * y ^ 2 - 1).minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hsq : q ^ 2 < 2 * y ^ 2 :=
    lt_of_le_of_lt (Nat.minFac_sq_le_self (by omega) hc) (by omega)
  have hd : (q : ℤ) ∣ 2 * (y : ℤ) ^ 2 - 1 := by
    have hn : q ∣ 2 * y ^ 2 - 1 := Nat.minFac_dvd _
    have hz : (q : ℤ) ∣ (↑(2 * y ^ 2 - 1 : ℕ) : ℤ) := by exact_mod_cast hn
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * y ^ 2)] at hz
    push_cast at hz
    exact hz
  obtain ⟨a, b, he, ha, hb, h₁, h₂⟩ := short_norm hq hd
  refine ⟨a, b, ?_⟩
  dsimp only
  rw [he]
  exact ⟨by exact_mod_cast hq.one_lt, by exact_mod_cast hsq, ha, hb, h₁, h₂⟩

end

section

/-- The two congruences force divisibility even for a composite absolute norm. -/
theorem norm_divides {a b y : ℤ} (h : 1 < |a ^ 2 - 2 * b ^ 2|)
    (h₁ : |a ^ 2 - 2 * b ^ 2| ∣ a - 2 * y * b)
    (h₂ : |a ^ 2 - 2 * b ^ 2| ∣ b - y * a) :
    |a ^ 2 - 2 * b ^ 2| ∣ 2 * y ^ 2 - 1 := by
  let t := a ^ 2 - 2 * b ^ 2
  have ht : t ≠ 0 := abs_pos.mp (lt_trans (by decide : (0 : ℤ) < 1) h)
  apply (abs_dvd _ _).mpr
  apply (mul_dvd_mul_iff_left ht).mp
  have he : t * (2 * y ^ 2 - 1) = 2 * (b - y * a) ^ 2 - (a - 2 * y * b) ^ 2 := by
    dsimp [t]
    ring
  change t * t ∣ t * (2 * y ^ 2 - 1)
  rw [he, ← sq]
  exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ((abs_dvd _ _).mp h₂) 2) _)
    (pow_dvd_pow_of_dvd ((abs_dvd _ _).mp h₁) 2)

/-- Exact sieve for the residual variable in both additive problems. -/
theorem prime_iff_avoids {y : ℕ} (hy : 2 ≤ y) :
    (2 * y ^ 2 - 1).Prime ↔ ¬ ∃ a b : ℤ, let d := |a ^ 2 - 2 * b ^ 2|
      1 < d ∧ d ^ 2 < 2 * (y : ℤ) ^ 2 ∧ a ^ 2 < d ∧ b ^ 2 < d ∧
        d ∣ a - 2 * (y : ℤ) * b ∧ d ∣ b - (y : ℤ) * a := by
  refine ⟨?_, fun hav => Classical.byContradiction fun hc => hav (composite_short_norm hy hc)⟩
  rintro hp ⟨a, b, h, hs, _, _, h₁, h₂⟩
  let d := |a ^ 2 - 2 * b ^ 2|
  have hd : 1 < d := h
  have hsq : d ^ 2 < 2 * (y : ℤ) ^ 2 := hs
  have hy2 : 4 ≤ y ^ 2 := by nlinarith
  have hdvd : d.toNat ∣ 2 * y ^ 2 - 1 := by
    rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ d),
      Nat.cast_sub (by omega : 1 ≤ 2 * y ^ 2)]
    push_cast
    exact norm_divides h h₁ h₂
  have he := (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left (by omega)
  have hsq' : d.toNat ^ 2 < 2 * y ^ 2 := by
    have ht : (d.toNat : ℤ) = d := Int.toNat_of_nonneg (by omega)
    rw [← ht] at hsq
    exact_mod_cast hsq
  have hlt : d.toNat < d.toNat ^ 2 := by nlinarith [show 2 ≤ d.toNat by omega]
  omega

end

section

open Finset

theorem prime_arg {y : ℕ} (hp : (2 * y ^ 2 - 1).Prime) : 2 ≤ y := by
  by_contra hy
  have he : y = 0 ∨ y = 1 := by omega
  rcases he with rfl | rfl <;> norm_num at hp

/-- A necessary counting inequality for the first assertion. Split the square
shifts at r and s, then use the collision 0² + 3 = 1² + 2 for strictness. -/
theorem three_ranges (h : ∀ n : ℕ, 1 < n → 0 < a n)
    (r s t : ℕ) (hr : 2 ≤ r) (hrs : r ≤ s) (hst : s ≤ t) (ht : t ^ 2 ≤ r ^ 2 + s ^ 2) :
    let A := fun k : ℕ => ((Icc 2 (k ^ 2 + 1)).filter fun y => (2 * y ^ 2 - 1).Prime).card
    t ^ 2 < r * A t + (s - r) * A s + (t - s) * A r := by
  let P := fun k : ℕ => (Icc 2 (k ^ 2 + 1)).filter fun y => (2 * y ^ 2 - 1).Prime
  let U := range r ×ˢ P t
  let V := Ico r s ×ˢ P s
  let W := Ico s t ×ˢ P r
  let f := fun p : ℕ × ℕ => p.1 ^ 2 + p.2
  have hcov : Icc 2 (t ^ 2 + 1) ⊆ (U ∪ V ∪ W).image f := by
    intro n hn
    obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
    obtain ⟨x, hx⟩ := card_pos.mp (h n hn₁)
    obtain ⟨_, hxn, hp⟩ := mem_filter.mp hx
    let y := n - x ^ 2
    have hy : 2 ≤ y := prime_arg hp
    have he : x ^ 2 + y = n := by omega
    have memP (k : ℕ) (hk : y ≤ k ^ 2 + 1) : y ∈ P k :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hy, hk⟩, hp⟩
    refine mem_image.mpr ⟨(x, y), ?_, he⟩
    simp only [U, V, W, mem_union, mem_product, mem_range, mem_Ico]
    by_cases hx₁ : x < r
    · exact Or.inl (Or.inl ⟨hx₁, memP t (by omega)⟩)
    by_cases hx₂ : x < s
    · have hh : r ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left (by omega) _
      exact Or.inl (Or.inr ⟨⟨by omega, hx₂⟩, memP s (by omega)⟩)
    have hh : s ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left (by omega) _
    have hxt : x < t := by
      by_contra!
      have := Nat.pow_le_pow_left this 2
      omega
    exact Or.inr ⟨⟨by omega, hxt⟩, memP r (by omega)⟩
  have hcol : ((U ∪ V ∪ W).image f).card < (U ∪ V ∪ W).card := by
    refine lt_of_le_of_ne card_image_le ?_
    intro he
    have ht2 : 4 ≤ t ^ 2 := by nlinarith [show 2 ≤ t by omega]
    have hu : (0, 3) ∈ U := by
      exact mem_product.mpr ⟨mem_range.mpr (by omega),
        mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide, by omega⟩, by norm_num⟩⟩
    have hv : (1, 2) ∈ U := by
      exact mem_product.mpr ⟨mem_range.mpr (by omega),
        mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide, by omega⟩, by norm_num⟩⟩
    have emb : U ⊆ U ∪ V ∪ W := fun _ hi => mem_union_left _ (mem_union_left _ hi)
    have heq : (0, 3) = (1, 2) := card_image_iff.mp he (emb hu) (emb hv) rfl
    exact absurd heq (by decide)
  have hsize := (lt_of_le_of_lt (card_le_card hcov) hcol).trans_le
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le U V) _))
  simp only [U, V, W, card_product, card_range, Nat.card_Icc, Nat.card_Ico] at hsize
  rw [show t ^ 2 + 1 + 1 - 2 = t ^ 2 by omega] at hsize
  exact hsize

end

section

open Finset

theorem count_lower (h : ∀ n : ℕ, 1 < n → 0 < a n) (k : ℕ) (hk : 2 ≤ k) :
    k + 1 ≤ ((Icc 2 (k ^ 2 + 1)).filter fun y => (2 * y ^ 2 - 1).Prime).card := by
  have hlt := three_ranges h k k k hk le_rfl le_rfl (by omega)
  simp only [Nat.sub_self, zero_mul, add_zero] at hlt
  conv at hlt => lhs; rw [sq]
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- At one of every three scales 3k, 4k, 5k, the lower bound improves by a
factor of 25/22. This uses only the nonnegative square assertion. -/
theorem count_three_scales (h : ∀ n : ℕ, 1 < n → 0 < a n) (k : ℕ) (hk : 1 ≤ k) :
    ∃ j : ℕ, (j = 3 * k ∨ j = 4 * k ∨ j = 5 * k) ∧
      25 * j < 22 * ((Icc 2 (j ^ 2 + 1)).filter fun y => (2 * y ^ 2 - 1).Prime).card := by
  let A := fun j : ℕ => ((Icc 2 (j ^ 2 + 1)).filter fun y => (2 * y ^ 2 - 1).Prime).card
  have hs := three_ranges h (3*k) (4*k) (5*k) (by omega) (by omega) (by omega) (by nlinarith)
  change (5*k)^2 < 3*k*A (5*k) + (4*k-3*k)*A (4*k) + (5*k-4*k)*A (3*k) at hs
  rw [show 4*k-3*k = k by omega, show 5*k-4*k = k by omega] at hs
  have hb : 25*k < 3*A (5*k) + A (4*k) + A (3*k) := by
    have hu : k * (25*k) < k * (3*A (5*k) + A (4*k) + A (3*k)) := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left hu
  by_cases h₁ : 25 * (3*k) < 22 * A (3*k)
  · exact ⟨3*k, Or.inl rfl, h₁⟩
  by_cases h₂ : 25 * (4*k) < 22 * A (4*k)
  · exact ⟨4*k, Or.inr (Or.inl rfl), h₂⟩
  exact ⟨5*k, Or.inr (Or.inr rfl), show 25 * (5*k) < 22 * A (5*k) by omega⟩

end

section

-- Credit: @perturbedmuffin
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0544cdb7c3c10532412c982c964015c50fb00e1/reductions/oeis-a230494.R1.lean#L42-L49 (via LTS Wiki)
theorem count_pos_of_solution {n x y : ℕ} (he : x ^ 2 + y = n)
    (hp : (2 * y ^ 2 - 1).Prime) : 0 < a n := by
  apply Finset.card_pos.mpr
  refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_, ?_⟩⟩
  · have := Nat.le_self_pow (by decide : 2 ≠ 0) x
    omega
  · omega
  · rwa [show n - x^2 = y by omega]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0544cdb7c3c10532412c982c964015c50fb00e1/reductions/oeis-a230494.R1.lean#L51-L83 (via LTS Wiki)
theorem finish_from_positive
    (hsq : ∀ n : ℕ, 1 < n → n ≠ 2 → n ≠ 69 → n ≠ 76 →
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ^ 2 + y = n ∧ (2 * y ^ 2 - 1).Prime)
    (htri : ∀ n : ℕ, 1 < n → n ≠ 2 → n ≠ 15 →
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x * (x + 1) / 2 + y = n ∧ (2 * y ^ 2 - 1).Prime) :
    (∀ n : ℕ, 1 < n → 0 < a n) ∧
      (∀ n : ℕ, 1 < n → n ≠ 2 → n ≠ 69 → n ≠ 76 →
        ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ^ 2 + y = n ∧ (2 * y ^ 2 - 1).Prime) ∧
      (∀ n : ℕ, 1 < n → ∃ x y : ℕ, x * (x + 1) / 2 + y = n ∧ (2 * y ^ 2 - 1).Prime) ∧
      ∀ n : ℕ, 1 < n → n ≠ 2 → n ≠ 15 →
        ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x * (x + 1) / 2 + y = n ∧ (2 * y ^ 2 - 1).Prime := by
  refine ⟨?_, hsq, ?_, htri⟩
  · intro n hn
    by_cases h2 : n = 2
    · subst n
      exact count_pos_of_solution (x := 0) (y := 2) rfl (by norm_num)
    by_cases h69 : n = 69
    · subst n
      exact count_pos_of_solution (x := 0) (y := 69) rfl (by norm_num)
    by_cases h76 : n = 76
    · subst n
      exact count_pos_of_solution (x := 0) (y := 76) rfl (by norm_num)
    obtain ⟨x, y, _, _, he, hp⟩ := hsq n hn h2 h69 h76
    exact count_pos_of_solution he hp
  · intro n hn
    by_cases h2 : n = 2
    · subst n
      exact ⟨0, 2, rfl, by norm_num⟩
    by_cases h15 : n = 15
    · subst n
      exact ⟨0, 15, rfl, by norm_num⟩
    obtain ⟨x, y, _, _, he, hp⟩ := htri n hn h2 h15
    exact ⟨x, y, he, hp⟩

end

theorem converse (h : type_of% @OMA.S_oeis_a230494.main) : H1 ∧ H2 := by
  constructor
  · intro n hn h2 h69 h76
    obtain ⟨x, y, hx, _, he, hp⟩ := h.2.1 n hn h2 h69 h76
    exact ⟨x, y, hx, prime_arg hp, he, (prime_iff_avoids (prime_arg hp)).mp hp⟩
  · intro n hn h2 h15
    obtain ⟨x, y, hx, _, he, hp⟩ := h.2.2.2 n hn h2 h15
    exact ⟨x, y, hx, prime_arg hp, he, (prime_iff_avoids (prime_arg hp)).mp hp⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a230494.main := by
  intro hs ht
  apply finish_from_positive
  · intro n hn h2 h69 h76
    obtain ⟨x, y, hx, hy, he, ha⟩ := hs n hn h2 h69 h76
    exact ⟨x, y, hx, by omega, he, (prime_iff_avoids hy).mpr ha⟩
  · intro n hn h2 h15
    obtain ⟨x, y, hx, hy, he, ha⟩ := ht n hn h2 h15
    exact ⟨x, y, hx, by omega, he, (prime_iff_avoids hy).mpr ha⟩

end OMA.R_oeis_a230494_R2
