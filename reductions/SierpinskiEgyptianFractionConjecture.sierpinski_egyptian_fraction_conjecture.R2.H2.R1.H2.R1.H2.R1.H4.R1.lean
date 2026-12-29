import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1_H2_R1_H2_R1

/-! Composite-modulus Type II sieve reduction and (10^18, 2*10^18] frontier split for
Sierpinski R2.H2.R1.H2.R1.H2.R1.H4. Proves the full M6 (354 classes), M7 (4035 classes),
and M8 = 84235405854600 (8431 classes) hierarchical progression collapse, 128-adic
exclusions p % 128 not in {93, 117}, six composite-modulus prime masks
{139, 149, 157, 167, 179, 269} (5.2055x extra CRT cut; 6314.81x combined density cut),
and four composite-shift divisor-rigidity laws (shifts 24, 34, 69, 99), splitting
(10^18, 2*10^18] into 2 low-RAM finite bands plus the tightened tail above 2*10^18. -/

namespace OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1_H2_R1_H2_R1_H4_R1

private def Goal (p : ℕ) : Prop :=
  ∃ x : ℕ, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ a b : ℕ,
    a ∣ x ∧ b ∣ x ∧ ((5 * x - p) ∣ a + b ∨ (5 * x - p) ∣ a + p * b)

private def NoneNested1 (p : ℕ) : Prop :=
  ∀ s d : ℕ, 0 < s → 0 < d → d ∣ s * p + 1 → ¬ 5 * s ∣ d + 1

private def NoneNested2 (p : ℕ) : Prop :=
  ∀ s d : ℕ, 0 < s → 0 < d → d ∣ s * p + 1 → ¬ 5 * s ∣ p + d

-- Section 1. Universal Branch-1, Branch-2, fixed-shift, lcm, and NoneNested covers

private theorem branch1_cover_requested {p a B c : ℕ} (ha : 0 < a) (hB : 0 < B) (hc : 0 < c)
    (hap : a ≤ p) (hdvd : 5 * (a * B * c) - 1 ∣ p * c + a) : Goal p := by
  obtain ⟨b, hb⟩ := hdvd
  let u := a * B * c
  have hu : 0 < u := Nat.mul_pos (Nat.mul_pos ha hB) hc
  let R := 5 * u - 1
  have hR1 : R + 1 = 5 * u := by dsimp [R]; omega
  have hR_pos : 0 < R := by dsimp [R]; omega
  let x := a * b * B
  have hRx : R * (5 * x) = R * p + (p + 5 * a ^ 2 * B) := by
    have h1 : R * b = p * c + a := hb.symm
    have h2 : R * (5 * x) = 5 * a * B * (R * b) := by dsimp [x]; ring
    rw [h2, h1]
    calc
      5 * a * B * (p * c + a) = (5 * u) * p + 5 * a ^ 2 * B := by dsimp [u]; ring
      _ = (R + 1) * p + 5 * a ^ 2 * B := by rw [hR1]
      _ = R * p + (p + 5 * a ^ 2 * B) := by ring
  have hlo : p < 5 * x := by
    by_contra hle
    have hle2 : 5 * x ≤ p := Nat.le_of_not_lt hle
    have := Nat.mul_le_mul_left R hle2
    omega
  have hmul : R * (5 * x - p) = p + 5 * a ^ 2 * B := by
    rw [Nat.mul_sub_left_distrib]
    omega
  have hhi : 5 * x ≤ 3 * p := by
    have hab_le : a * B ≤ u := by dsimp [u]; exact Nat.le_mul_of_pos_right _ hc
    have h1 : a * (a * B) ≤ p * u := Nat.mul_le_mul hap hab_le
    have hcap : 5 * a ^ 2 * B ≤ 5 * (p * u) := by
      rw [show 5 * a ^ 2 * B = 5 * (a * (a * B)) by ring]
      exact Nat.mul_le_mul_left 5 h1
    have hRu : 5 * u + 1 ≤ 2 * R := by dsimp [R]; omega
    have hmul_p : (5 * u + 1) * p ≤ (2 * R) * p := Nat.mul_le_mul_right p hRu
    have h2R : p + 5 * a ^ 2 * B ≤ R * (2 * p) := by
      have hr1 : 5 * (p * u) = 5 * u * p := by ring
      have hr2 : (5 * u + 1) * p = p + 5 * u * p := by ring
      have hr3 : (2 * R) * p = R * (2 * p) := by ring
      omega
    have hsub_le : 5 * x - p ≤ 2 * p :=
      Nat.le_of_mul_le_mul_left (hmul ▸ h2R) hR_pos
    omega
  have hsum : R * (a + b) = R * ((5 * x - p) * c) := by
    have h1 : R * b = p * c + a := hb.symm
    calc
      R * (a + b) = R * a + R * b := by ring
      _ = R * a + (p * c + a) := by rw [h1]
      _ = (R + 1) * a + p * c := by ring
      _ = (5 * u) * a + p * c := by rw [hR1]
      _ = (p + 5 * a ^ 2 * B) * c := by dsimp [u]; ring
      _ = (R * (5 * x - p)) * c := by rw [← hmul]
      _ = R * ((5 * x - p) * c) := by ring
  have hab_eq : a + b = (5 * x - p) * c := Nat.eq_of_mul_eq_mul_left hR_pos hsum
  exact ⟨x, hlo, hhi, a, b, ⟨b * B, by dsimp [x]; ring⟩, ⟨a * B, by dsimp [x]; ring⟩,
    Or.inl ⟨c, hab_eq⟩⟩

private theorem branch2_cover_linear_requested {p s a b c : ℕ} (ha : 0 < a) (_hb : 0 < b)
    (hc : 0 < c) (hsum : b + c = a * s) (hlt : b < 2 * c) (hap : a ≤ p)
    (hdvd : 5 * b * c ∣ s * p + 1) : Goal p := by
  obtain ⟨B, hB⟩ := hdvd
  let x := a * b * B
  have hcx : c * (5 * x) = c * p + (b * p + a) := by
    calc
      c * (5 * x) = a * (5 * b * c * B) := by dsimp [x]; ring
      _ = a * (s * p + 1) := by rw [← hB]
      _ = (a * s) * p + a := by ring
      _ = (b + c) * p + a := by rw [← hsum]
      _ = c * p + (b * p + a) := by ring
  have hlo : p < 5 * x := by
    by_contra hle
    have hle2 : 5 * x ≤ p := Nat.le_of_not_lt hle
    have := Nat.mul_le_mul_left c hle2
    omega
  have hcr : c * (5 * x - p) = b * p + a := by
    rw [Nat.mul_sub_left_distrib]
    omega
  have hhi : 5 * x ≤ 3 * p := by
    have hb1 : b + 1 ≤ 2 * c := by omega
    have hmp : (b + 1) * p ≤ (2 * c) * p := Nat.mul_le_mul_right p hb1
    have h2 : b * p + a ≤ c * (2 * p) := by
      have hr1 : (b + 1) * p = b * p + p := by ring
      have hr2 : (2 * c) * p = c * (2 * p) := by ring
      omega
    have h3 : 5 * x - p ≤ 2 * p := Nat.le_of_mul_le_mul_left (hcr ▸ h2) hc
    omega
  exact ⟨x, hlo, hhi, a, b, ⟨b * B, by dsimp [x]; ring⟩, ⟨a * B, by dsimp [x]; ring⟩,
    Or.inr ⟨c, by rw [Nat.mul_comm (5 * x - p) c, hcr]; ring⟩⟩

private theorem branch2_cover_quad_general_requested {p r a B : ℕ} (ha : 0 < a) (hB : 0 < B)
    (hr : 0 < r) (hhi_r : r ≤ 2 * p)
    (hlin : 5 * a * B ∣ p + r)
    (hquad : 5 * a * B * r ∣ p ^ 2 + p * r + 5 * a ^ 2 * B) : Goal p := by
  obtain ⟨b, hb⟩ := hlin
  obtain ⟨k, hk⟩ := hquad
  let x := a * b * B
  have h5x : 5 * x = p + r := by
    dsimp [x]
    calc
      5 * (a * b * B) = 5 * a * B * b := by ring
      _ = p + r := hb.symm
  have h5ab_pos : 0 < 5 * a * B := Nat.mul_pos (Nat.mul_pos (by decide) ha) hB
  have hmul : (5 * a * B) * (a + p * b) = (5 * a * B) * (r * k) := by
    calc
      (5 * a * B) * (a + p * b) = 5 * a ^ 2 * B + p * (5 * a * B * b) := by ring
      _ = 5 * a ^ 2 * B + p * (p + r) := by rw [← hb]
      _ = p ^ 2 + p * r + 5 * a ^ 2 * B := by ring
      _ = 5 * a * B * r * k := hk
      _ = (5 * a * B) * (r * k) := by ring
  have hab_eq : a + p * b = r * k := Nat.eq_of_mul_eq_mul_left h5ab_pos hmul
  have hsub : 5 * x - p = r := by omega
  exact ⟨x, by omega, by omega, a, b, ⟨b * B, by dsimp [x]; ring⟩,
    ⟨a * B, by dsimp [x]; ring⟩, Or.inr (hsub.symm ▸ ⟨k, hab_eq⟩)⟩

private theorem branch1_cover_shift {p r a B : ℕ} (ha : 0 < a) (hB : 0 < B)
    (hr : 0 < r) (hhi_r : r ≤ 2 * p)
    (hlin : 5 * a * B ∣ p + r)
    (hshift : 5 * a * B * r ∣ p + r + 5 * a ^ 2 * B) : Goal p := by
  obtain ⟨b, hb⟩ := hlin
  obtain ⟨c, hc⟩ := hshift
  let x := a * b * B
  have h5x : 5 * x = p + r := by
    dsimp [x]
    calc
      5 * (a * b * B) = 5 * a * B * b := by ring
      _ = p + r := hb.symm
  have h5ab_pos : 0 < 5 * a * B := Nat.mul_pos (Nat.mul_pos (by decide) ha) hB
  have hmul : (5 * a * B) * (a + b) = (5 * a * B) * (r * c) := by
    calc
      (5 * a * B) * (a + b) = 5 * a ^ 2 * B + 5 * a * B * b := by ring
      _ = 5 * a ^ 2 * B + (p + r) := by rw [← hb]
      _ = p + r + 5 * a ^ 2 * B := by ring
      _ = 5 * a * B * r * c := hc
      _ = (5 * a * B) * (r * c) := by ring
  have hab_eq : a + b = r * c := Nat.eq_of_mul_eq_mul_left h5ab_pos hmul
  have hsub : 5 * x - p = r := by omega
  exact ⟨x, by omega, by omega, a, b, ⟨b * B, by dsimp [x]; ring⟩,
    ⟨a * B, by dsimp [x]; ring⟩, Or.inl (hsub.symm ▸ ⟨c, hab_eq⟩)⟩

private theorem cover_lcm00_b1 {p r a b L0 : ℕ} (hr : 0 < r) (hhi_r : r ≤ 2 * p)
    (haL : a ∣ L0) (hbL : b ∣ L0) (hlin : 5 * L0 ∣ p + r) (hdvd : r ∣ a + b) : Goal p := by
  obtain ⟨t, ht⟩ := hlin
  obtain ⟨qa, hqa⟩ := haL
  obtain ⟨qb, hqb⟩ := hbL
  let x := L0 * t
  have h5x : 5 * x = p + r := by
    dsimp [x]
    calc
      5 * (L0 * t) = 5 * L0 * t := by ring
      _ = p + r := ht.symm
  have hsub : 5 * x - p = r := by omega
  exact ⟨x, by omega, by omega, a, b,
    ⟨qa * t, by dsimp [x]; rw [hqa]; ring⟩,
    ⟨qb * t, by dsimp [x]; rw [hqb]; ring⟩,
    Or.inl (hsub.symm ▸ hdvd)⟩

private theorem cover_lcm00_b2 {p r a b L0 : ℕ} (hr : 0 < r) (hhi_r : r ≤ 2 * p)
    (haL : a ∣ L0) (hbL : b ∣ L0) (hlin : 5 * L0 ∣ p + r) (hdvd : r ∣ a + p * b) : Goal p := by
  obtain ⟨t, ht⟩ := hlin
  obtain ⟨qa, hqa⟩ := haL
  obtain ⟨qb, hqb⟩ := hbL
  let x := L0 * t
  have h5x : 5 * x = p + r := by
    dsimp [x]
    calc
      5 * (L0 * t) = 5 * L0 * t := by ring
      _ = p + r := ht.symm
  have hsub : 5 * x - p = r := by omega
  exact ⟨x, by omega, by omega, a, b,
    ⟨qa * t, by dsimp [x]; rw [hqa]; ring⟩,
    ⟨qb * t, by dsimp [x]; rw [hqb]; ring⟩,
    Or.inr (hsub.symm ▸ hdvd)⟩

private theorem nested_excludes_linear1 {p s t : ℕ} (hn : NoneNested1 p)
    (hs : 0 < s) (ht : 0 < t) : ¬ (5 * s * t - 1 ∣ s * p + 1) := by
  intro hdvd
  have hst : 1 ≤ s * t := Nat.mul_pos hs ht
  have h5 : 5 ≤ 5 * s * t := by rw [Nat.mul_assoc]; omega
  exact hn s (5 * s * t - 1) hs (by omega) hdvd ⟨t, by omega⟩

private theorem nested_excludes_linear2 {p s e : ℕ} (hn2 : NoneNested2 p)
    (hs : 0 < s) : ¬ (5 * e * s ∣ (s + e) * p + 1) := by
  rintro ⟨t, hEq⟩
  have h1 : 5 * e * s * t = e * p + (s * p + 1) := by
    calc
      5 * e * s * t = (s + e) * p + 1 := hEq.symm
      _ = e * p + (s * p + 1) := by ring
  have hgt : p < 5 * s * t := by
    by_contra hle
    have hle2 : 5 * s * t ≤ p := Nat.le_of_not_lt hle
    have := Nat.mul_le_mul_left e hle2
    have hrew : e * (5 * s * t) = 5 * e * s * t := by ring
    omega
  let d := 5 * s * t - p
  have hd_pos : 0 < d := by dsimp [d]; omega
  have hde : d * e = s * p + 1 := by
    dsimp [d]
    rw [Nat.sub_mul]
    have hrew1 : 5 * s * t * e = 5 * e * s * t := by ring
    have hrew2 : p * e = e * p := Nat.mul_comm p e
    omega
  exact hn2 s d hs hd_pos ⟨e, hde.symm⟩ ⟨t, by dsimp [d]; omega⟩

private theorem sol_mod128_93_117 {p : ℕ} (hp : 11 ≤ p) (h3 : p % 3 = 1)
    (hn1 : NoneNested1 p) (h128 : p % 128 = 93 ∨ p % 128 = 117) : Goal p := by
  rcases h128 with h93 | h117
  · have h384 : 384 ∣ 11 * p + 1 :=
      (by decide : Nat.Coprime 3 128).mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
    exact (nested_excludes_linear1 hn1 (s := 11) (t := 7) (by decide) (by decide) h384).elim
  · have h384 : 384 ∣ p * 1 + 11 :=
      (by decide : Nat.Coprime 3 128).mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
    exact branch1_cover_requested (a := 11) (B := 7) (c := 1)
      (by decide) (by decide) (by decide) hp h384

-- Section 2. M6Rule checker & soundness

private inductive M6Rule where
  | nested1 (s t : ℕ)
  | nested2 (s e : ℕ)
  | nestedFixd2 (s d : ℕ)
  | branch1 (a B cp : ℕ)
  | branch2Lin (s a b cp : ℕ)
  | branch2Quad (r a B : ℕ)
  | branch1Shift (r a B : ℕ)
  | lcm00B1 (r a b L0 : ℕ)
  | lcm00B2 (r a b L0 : ℕ)

private def checkM6Rule (M cand : ℕ) : M6Rule → Bool
  | .nested1 s t =>
    let R := 5 * s * t - 1
    (0 < s) && (0 < t) && (0 < R) && (M % R == 0) && ((s * cand + 1) % R == 0)
  | .nested2 s e =>
    let L := 5 * e * s
    (0 < s) && (0 < e) && (M % L == 0) && (((s + e) * cand + 1) % L == 0)
  | .nestedFixd2 s d =>
    (0 < s) && (0 < d) && (M % d == 0) && (M % (5 * s) == 0) &&
      ((s * cand + 1) % d == 0) && ((cand + d) % (5 * s) == 0)
  | .branch1 a B cp =>
    let R := 5 * (a * B * cp) - 1
    (0 < a) && (0 < B) && (0 < cp) && (a ≤ 100000000000000000) &&
      (M % R == 0) && ((cand * cp + a) % R == 0)
  | .branch2Lin s a b cp =>
    let L := 5 * b * cp
    (0 < a) && (0 < b) && (0 < cp) && (a ≤ 100000000000000000) &&
      (b + cp == a * s) && (b < 2 * cp) && (M % L == 0) && ((s * cand + 1) % L == 0)
  | .branch2Quad r a B =>
    let L := 5 * a * B * r
    (0 < a) && (0 < B) && (0 < r) && (r ≤ 200000000000000000) &&
      (M % L == 0) && ((cand + r) % (5 * a * B) == 0) &&
      ((cand ^ 2 + cand * r + 5 * a ^ 2 * B) % L == 0)
  | .branch1Shift r a B =>
    let L := 5 * a * B * r
    (0 < a) && (0 < B) && (0 < r) && (r ≤ 200000000000000000) &&
      (M % L == 0) && ((cand + r) % (5 * a * B) == 0) &&
      ((cand + r + 5 * a ^ 2 * B) % L == 0)
  | .lcm00B1 r a b L0 =>
    let L := 5 * L0
    (0 < r) && (r ≤ 200000000000000000) && (0 < L0) &&
      (L0 % a == 0) && (L0 % b == 0) && (M % L == 0) &&
      ((cand + r) % L == 0) && ((a + b) % r == 0)
  | .lcm00B2 r a b L0 =>
    let L1 := 5 * L0
    (0 < r) && (r ≤ 200000000000000000) && (0 < L0) &&
      (L0 % a == 0) && (L0 % b == 0) && (M % L1 == 0) && (M % r == 0) &&
      ((cand + r) % L1 == 0) && ((a + cand * b) % r == 0)

private theorem mod_cong_linear {p M cand d u v : ℕ} (hpM : p % M = cand % M) (hdM : d ∣ M)
    (h0 : (u * cand + v) % d = 0) : d ∣ u * p + v := by
  have hpd : p % d = cand % d := by
    have h1 := congrArg (· % d) hpM
    rw [Nat.mod_mod_of_dvd p hdM, Nat.mod_mod_of_dvd cand hdM] at h1
    exact h1
  apply Nat.dvd_of_mod_eq_zero
  calc
    (u * p + v) % d = ((u * p) % d + v % d) % d := Nat.add_mod _ _ _
    _ = (((u % d) * (p % d)) % d + v % d) % d := by rw [Nat.mul_mod]
    _ = (((u % d) * (cand % d)) % d + v % d) % d := by rw [hpd]
    _ = ((u * cand) % d + v % d) % d := by rw [← Nat.mul_mod]
    _ = (u * cand + v) % d := (Nat.add_mod _ _ _).symm
    _ = 0 := h0

private theorem mod_cong_quad {p M cand L r c0 : ℕ} (hpM : p % M = cand % M) (hLM : L ∣ M)
    (h0 : (cand ^ 2 + cand * r + c0) % L = 0) : L ∣ p ^ 2 + p * r + c0 := by
  have hpL : p % L = cand % L := by
    have h1 := congrArg (· % L) hpM
    rw [Nat.mod_mod_of_dvd p hLM, Nat.mod_mod_of_dvd cand hLM] at h1
    exact h1
  apply Nat.dvd_of_mod_eq_zero
  calc
    (p ^ 2 + p * r + c0) % L = ((p ^ 2 + p * r) % L + c0 % L) % L := Nat.add_mod _ _ _
    _ = ((p ^ 2 % L + (p * r) % L) % L + c0 % L) % L := by rw [Nat.add_mod (p ^ 2)]
    _ = (((p % L) ^ 2 % L + ((p % L) * (r % L)) % L) % L + c0 % L) % L := by
      rw [Nat.pow_mod, Nat.mul_mod]
    _ = (((cand % L) ^ 2 % L + ((cand % L) * (r % L)) % L) % L + c0 % L) % L := by rw [hpL]
    _ = ((cand ^ 2 % L + (cand * r) % L) % L + c0 % L) % L := by
      rw [← Nat.pow_mod, ← Nat.mul_mod]
    _ = ((cand ^ 2 + cand * r) % L + c0 % L) % L := by rw [← Nat.add_mod (cand ^ 2)]
    _ = (cand ^ 2 + cand * r + c0) % L := (Nat.add_mod _ _ _).symm
    _ = 0 := h0

private theorem sound_checkM6Rule {M cand p : ℕ} {ru : M6Rule}
    (hlow : 100000000000000000 < p)
    (hn1 : NoneNested1 p) (hn2 : NoneNested2 p)
    (hpM : p % M = cand % M) (hok : checkM6Rule M cand ru = true) : Goal p := by
  cases ru with
  | nested1 s t =>
    simp only [checkM6Rule, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨⟨hs, ht⟩, _⟩, hdM⟩, h0⟩
    have hdvd := mod_cong_linear hpM (Nat.dvd_of_mod_eq_zero hdM) h0
    exact (nested_excludes_linear1 hn1 hs ht hdvd).elim
  | nested2 s e =>
    simp only [checkM6Rule, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨hs, _⟩, hdM⟩, h0⟩
    have hdvd := mod_cong_linear hpM (Nat.dvd_of_mod_eq_zero hdM) h0
    exact (nested_excludes_linear2 hn2 hs hdvd).elim
  | nestedFixd2 s d =>
    simp only [checkM6Rule, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨hs, hd⟩, hdM1⟩, hdM2⟩, h01⟩, h02⟩
    have hdvd1 := mod_cong_linear hpM (Nat.dvd_of_mod_eq_zero hdM1) h01
    have hdvd2 := mod_cong_linear (u := 1) (v := d) hpM (Nat.dvd_of_mod_eq_zero hdM2)
      (by simpa only [one_mul] using h02)
    rw [one_mul] at hdvd2
    exact (hn2 s d hs hd hdvd1 hdvd2).elim
  | branch1 a B cp =>
    simp only [checkM6Rule, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨ha, hB⟩, hcp⟩, ha_le⟩, hdM⟩, h0⟩
    have hdvd := mod_cong_linear (u := cp) (v := a) hpM (Nat.dvd_of_mod_eq_zero hdM)
      (by simpa only [Nat.mul_comm] using h0)
    rw [Nat.mul_comm cp p] at hdvd
    exact branch1_cover_requested ha hB hcp (by omega) hdvd
  | branch2Lin s a b cp =>
    simp only [checkM6Rule, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hcp⟩, ha_le⟩, hsum⟩, hlt⟩, hdM⟩, h0⟩
    have hdvd := mod_cong_linear hpM (Nat.dvd_of_mod_eq_zero hdM) h0
    exact branch2_cover_linear_requested ha hb hcp hsum hlt (by omega) hdvd
  | branch2Quad r a B =>
    simp only [checkM6Rule, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨ha, hB⟩, hr⟩, hr_le⟩, hLM⟩, h0_lin⟩, h0_quad⟩
    have hLM_dvd : 5 * a * B * r ∣ M := Nat.dvd_of_mod_eq_zero hLM
    have hlinM : 5 * a * B ∣ M := dvd_trans ⟨r, rfl⟩ hLM_dvd
    have hlin := mod_cong_linear (u := 1) (v := r) hpM hlinM (by simpa only [one_mul] using h0_lin)
    rw [one_mul] at hlin
    have hquad := mod_cong_quad hpM hLM_dvd h0_quad
    exact branch2_cover_quad_general_requested ha hB hr (by omega) hlin hquad
  | branch1Shift r a B =>
    simp only [checkM6Rule, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨ha, hB⟩, hr⟩, hr_le⟩, hLM⟩, h0_lin⟩, h0_sh⟩
    have hLM_dvd : 5 * a * B * r ∣ M := Nat.dvd_of_mod_eq_zero hLM
    have hlinM : 5 * a * B ∣ M := dvd_trans ⟨r, rfl⟩ hLM_dvd
    have hlin := mod_cong_linear (u := 1) (v := r) hpM hlinM (by simpa only [one_mul] using h0_lin)
    rw [one_mul] at hlin
    have hsh := mod_cong_linear (u := 1) (v := r + 5 * a ^ 2 * B) hpM hLM_dvd
      (by simpa only [one_mul, Nat.add_assoc] using h0_sh)
    rw [one_mul, ← Nat.add_assoc] at hsh
    exact branch1_cover_shift ha hB hr (by omega) hlin hsh
  | lcm00B1 r a b L0 =>
    simp only [checkM6Rule, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨⟨hr, hr_le⟩, _⟩, haL⟩, hbL⟩, hLM⟩, h0_lin⟩, h0_ab⟩
    have hlin := mod_cong_linear (u := 1) (v := r) hpM (Nat.dvd_of_mod_eq_zero hLM)
      (by simpa only [one_mul] using h0_lin)
    rw [one_mul] at hlin
    exact cover_lcm00_b1 hr (by omega) (Nat.dvd_of_mod_eq_zero haL)
      (Nat.dvd_of_mod_eq_zero hbL) hlin (Nat.dvd_of_mod_eq_zero h0_ab)
  | lcm00B2 r a b L0 =>
    simp only [checkM6Rule, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨hr, hr_le⟩, _⟩, haL⟩, hbL⟩, hL1M⟩, hrM⟩, h0_lin⟩, h0_ab⟩
    have hlin := mod_cong_linear (u := 1) (v := r) hpM (Nat.dvd_of_mod_eq_zero hL1M)
      (by simpa only [one_mul] using h0_lin)
    rw [one_mul] at hlin
    have hab := mod_cong_linear (u := b) (v := a) hpM (Nat.dvd_of_mod_eq_zero hrM)
      (by simpa only [Nat.add_comm, Nat.mul_comm] using h0_ab)
    rw [Nat.mul_comm b p, Nat.add_comm (p * b) a] at hab
    exact cover_lcm00_b2 hr (by omega) (Nat.dvd_of_mod_eq_zero haL)
      (Nat.dvd_of_mod_eq_zero hbL) hlin hab

private def checkM6RuleList (M cand : ℕ) : List M6Rule → Bool
  | [] => false
  | ru :: rs => checkM6Rule M cand ru || checkM6RuleList M cand rs

private theorem sound_checkM6RuleList {M cand p : ℕ} {rs : List M6Rule}
    (hlow : 100000000000000000 < p)
    (hn1 : NoneNested1 p) (hn2 : NoneNested2 p)
    (hpM : p % M = cand % M) (hok : checkM6RuleList M cand rs = true) : Goal p := by
  induction rs with
  | nil => contradiction
  | cons ru tl ih =>
    simp only [checkM6RuleList, Bool.or_eq_true] at hok
    rcases hok with h1 | h2
    · exact sound_checkM6Rule hlow hn1 hn2 hpM h1
    · exact ih h2

private def stepPrunedM6Aux (M q modQ mask : ℕ) (useMask : Bool)
    (rules : List M6Rule) (r0 : ℕ) : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | j + 1, acc =>
    let cand := M * j + r0
    if useMask && !(mask.testBit (cand % modQ)) then
      stepPrunedM6Aux M q modQ mask useMask rules r0 j acc
    else if checkM6RuleList (M * q) cand rules then
      stepPrunedM6Aux M q modQ mask useMask rules r0 j acc
    else
      stepPrunedM6Aux M q modQ mask useMask rules r0 j (cand :: acc)

private def extendPrunedM6 (M q modQ mask : ℕ) (useMask : Bool)
    (rules : List M6Rule) : List ℕ → List ℕ
  | [] => []
  | r0 :: rs =>
    stepPrunedM6Aux M q modQ mask useMask rules r0 q (extendPrunedM6 M q modQ mask useMask rules rs)

private theorem stepPrunedM6Aux_append (M q modQ mask : ℕ) (useMask : Bool)
    (rules : List M6Rule) (r0 : ℕ) :
    ∀ (n : ℕ) (a b : List ℕ),
      stepPrunedM6Aux M q modQ mask useMask rules r0 n (a ++ b) =
      stepPrunedM6Aux M q modQ mask useMask rules r0 n a ++ b
  | 0, _, _ => rfl
  | j + 1, a, b => by
    simp only [stepPrunedM6Aux]
    split
    · exact stepPrunedM6Aux_append M q modQ mask useMask rules r0 j a b
    · split
      · exact stepPrunedM6Aux_append M q modQ mask useMask rules r0 j a b
      · exact stepPrunedM6Aux_append M q modQ mask useMask rules r0 j ((M * j + r0) :: a) b

private theorem extendPrunedM6_append (M q modQ mask : ℕ) (useMask : Bool)
    (rules : List M6Rule) :
    ∀ (a b : List ℕ),
      extendPrunedM6 M q modQ mask useMask rules (a ++ b) =
      extendPrunedM6 M q modQ mask useMask rules a ++ extendPrunedM6 M q modQ mask useMask rules b
  | [], _ => rfl
  | r0 :: rs, b => by
    simp only [List.cons_append, extendPrunedM6,
      extendPrunedM6_append M q modQ mask useMask rules rs b]
    exact stepPrunedM6Aux_append M q modQ mask useMask rules r0 q
      (extendPrunedM6 M q modQ mask useMask rules rs)
      (extendPrunedM6 M q modQ mask useMask rules b)

private theorem mem_stepPrunedM6Aux_acc (M q modQ mask : ℕ) (useMask : Bool)
    (rules : List M6Rule) (r0 : ℕ) :
    ∀ (n : ℕ) (acc : List ℕ) (y : ℕ),
      y ∈ acc → y ∈ stepPrunedM6Aux M q modQ mask useMask rules r0 n acc
  | 0, _, _, hy => hy
  | j + 1, acc, y, hy => by
    simp only [stepPrunedM6Aux]
    split
    · exact mem_stepPrunedM6Aux_acc M q modQ mask useMask rules r0 j acc y hy
    · split
      · exact mem_stepPrunedM6Aux_acc M q modQ mask useMask rules r0 j acc y hy
      · exact mem_stepPrunedM6Aux_acc M q modQ mask useMask rules r0 j _ y (List.mem_cons_of_mem _ hy)

private theorem stepPrunedM6Aux_hit (M q modQ mask : ℕ) (useMask : Bool)
    (rules : List M6Rule) (r0 p : ℕ)
    (hlow : 100000000000000000 < p) (hM : 0 < M) (hq : 0 < q)
    (hn1 : NoneNested1 p) (hn2 : NoneNested2 p) :
    ∀ (n : ℕ) (acc : List ℕ) (j : ℕ),
      j < n →
      (useMask = true → mask.testBit ((M * j + r0) % modQ) = true) →
      p % (M * q) = M * j + r0 →
      Goal p ∨ (M * j + r0) ∈ stepPrunedM6Aux M q modQ mask useMask rules r0 n acc
  | 0, _, _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, acc, j, hj, hmk, hpMq => by
    simp only [stepPrunedM6Aux]
    by_cases hjn : j = n
    · subst hjn
      have hcond1 : (useMask && !(mask.testBit ((M * j + r0) % modQ))) = false := by
        cases hum : useMask
        · rfl
        · simp [hmk hum]
      rw [hcond1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · next hpr =>
        have hcand_lt : M * j + r0 < M * q := hpMq ▸ Nat.mod_lt p (Nat.mul_pos hM hq)
        have hpM_cong : p % (M * q) = (M * j + r0) % (M * q) := by
          rw [hpMq, Nat.mod_eq_of_lt hcand_lt]
        exact Or.inl (sound_checkM6RuleList hlow hn1 hn2 hpM_cong hpr)
      · exact Or.inr (mem_stepPrunedM6Aux_acc M q modQ mask useMask rules r0 j _ _ (.head _))
    · have hlt : j < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjn
      split
      · exact stepPrunedM6Aux_hit M q modQ mask useMask rules r0 p hlow hM hq hn1 hn2 n acc j hlt hmk hpMq
      · split <;> exact stepPrunedM6Aux_hit M q modQ mask useMask rules r0 p hlow hM hq hn1 hn2 n _ j hlt hmk hpMq

private theorem sound_extendPrunedM6 (M q modQ mask : ℕ) (useMask : Bool)
    (rules : List M6Rule) (rs : List ℕ) (p : ℕ)
    (hlow : 100000000000000000 < p) (hM : 0 < M) (hq : 0 < q) (hdvd : modQ ∣ M * q)
    (hn1 : NoneNested1 p) (hn2 : NoneNested2 p)
    (hmask : useMask = true → mask.testBit (p % modQ) = true) :
    (∃ r0 ∈ rs, r0 < M ∧ p % M = r0) →
    Goal p ∨
      (∃ c ∈ extendPrunedM6 M q modQ mask useMask rules rs, c < M * q ∧ p % (M * q) = c) := by
  induction rs with
  | nil =>
    rintro ⟨_, hmem, _⟩
    nomatch hmem
  | cons r0 tl ih =>
    rintro ⟨r, hmem, hrlt, hpM⟩
    cases hmem with
    | tail _ htl =>
      rcases ih ⟨r, htl, hrlt, hpM⟩ with hg | ⟨c, hcmem, hclt, hpc⟩
      · exact Or.inl hg
      · exact Or.inr ⟨c, mem_stepPrunedM6Aux_acc M q modQ mask useMask rules r0 q _ c hcmem, hclt, hpc⟩
    | head =>
      let j := (p / M) % q
      have hj : j < q := Nat.mod_lt (p / M) hq
      have hcand_lt : M * j + r0 < M * q := by
        have hj1 : j + 1 ≤ q := hj
        have hmul : M * (j + 1) ≤ M * q := Nat.mul_le_mul_left M hj1
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
      have hp_decomp : p = (M * j + r0) + (M * q) * ((p / M) / q) := by
        have hd1 := Nat.div_add_mod p M
        have hd2 := Nat.div_add_mod (p / M) q
        have hsub : M * (p / M) = M * (q * ((p / M) / q) + j) := by
          dsimp [j]; rw [hd2]
        calc
          p = M * (p / M) + p % M := hd1.symm
          _ = M * (q * ((p / M) / q) + j) + r0 := by rw [hsub, hpM]
          _ = (M * j + r0) + (M * q) * ((p / M) / q) := by
            rw [Nat.mul_add]; ring
      have hpMq : p % (M * q) = M * j + r0 := by
        conv => lhs; rw [hp_decomp]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcand_lt]
      have hcand_q : (M * j + r0) % modQ = p % modQ := by
        rw [← hpMq, Nat.mod_mod_of_dvd p hdvd]
      have hmk_cand : useMask = true → mask.testBit ((M * j + r0) % modQ) = true := by
        intro hum; rw [hcand_q]; exact hmask hum
      simp only [extendPrunedM6]
      rcases stepPrunedM6Aux_hit M q modQ mask useMask rules r0 p hlow hM hq hn1 hn2 q
          (extendPrunedM6 M q modQ mask useMask rules tl) j hj hmk_cand hpMq with hg | hmem_step
      · exact Or.inl hg
      · exact Or.inr ⟨M * j + r0, hmem_step, hcand_lt, hpMq⟩

-- Section 3. Staged M6 = 247024650600 collapse (4500 -> 354 classes, 12 chunks)

private def M0 : ℕ := 278460
private def M1 : ℕ := M0 * 5
private def M2 : ℕ := M1 * 7
private def M3 : ℕ := M2 * 2
private def M4 : ℕ := M3 * 23
private def M5 : ℕ := M4 * 19
private def M6 : ℕ := M5 * 29
private def M7 : ℕ := M6 * 31
private def M8 : ℕ := M7 * 11

private def m6Rules1 : List M6Rule := []
private def m6Rules2 : List M6Rule := [.branch2Quad 49 2 1, .branch2Quad 49 5 1, .branch2Quad 294 5 1]
private def m6Rules3 : List M6Rule := [.branch1Shift 104 7 7]
private def m6Rules4 : List M6Rule := [.branch2Quad 1449 5 1, .branch2Quad 2254 5 1, .branch2Quad 69 5 1, .branch2Quad 69 35 1]
private def m6Rules5 : List M6Rule := [.nestedFixd2 46 19, .branch1Shift 19 23 2, .branch2Quad 19 92 2, .branch1Shift 19 4 2, .nested2 171 8, .branch1Shift 104 19 7, .branch2Quad 104 147 19, .branch1Shift 294 19 1, .branch2Quad 104 35 19, .branch2Lin 69 2 5 133, .branch2Quad 69 133 1, .branch2Quad 69 95 1, .branch2Quad 19 1 10, .branch2Lin 104 9 5 931]
private def m6Rules6 : List M6Rule := [.branch2Quad 174 5 1, .nested1 8 124, .branch1Shift 3059 348 1, .branch1 8 124 1, .branch2Lin 224 3 5 667, .branch2Quad 1449 58 1, .branch1 7 12 27, .lcm00B1 594 203 391 79373, .lcm00B2 2204 7 69 483, .branch2Quad 29 5 1, .branch2Quad 29 15 1, .branch1Shift 29 5 2, .branch2Quad 29 3 5, .branch2Quad 29 1 5, .branch2Quad 29 10 1, .nestedFixd2 203 69, .branch2Lin 79 3 5 232, .branch2Quad 69 1015 1]

private def r1Lit : List ℕ := [1,556921,835381]
private def r2Lit : List ℕ := [1,4176901,5569201,556921,1949221,6126121,7518421,2227681,3619981,7796881]
private def r3Lit : List ℕ := [1,9746101,13923001,5569201,15315301,556921,10303021,1949221,11695321,6126121,7518421,17264521,2227681,3619981,13366081,7796881,17542981]
private def r4Lit : List ℕ := [1,389844001,165683701,224160301,325798201,384274801,5569201,64045801,229729501,288206101,351416521,409893121,127256221,185732821,216363421,255347821,313824421,31187521,89664121,440523721,25618321,376477921,415462321,280409221,319393621,377870221,56248921,95233321,153709921,294610681,198541981,422702281,358656481,134496181]
private def r5s0 : List ℕ := [1,448320601,2689923601,4034885401,4483206001,2183126401,6666332401,7114653001,2407286701,2855607301,4259045701,4707366301,3015721801,3464042401,832595401,4867480801,5315801401,7557404401,1798851601,2247172201]
private def r5s1 : List ℕ := [3650610601,4098931201,6340534201,8133816601,6057897301,6506217901,7909656301,8357976901,6179584321,6627904921,2203175521,8031343321,8479663921,1920538621,2368859221,3772297621,4220618221,5147890021,5596210621,703668421]
private def r5s2 : List ℕ := [1151989021,2555427421,3003748021,4962714121,5411034721,986305321,6814473121,7262793721,888844321,1337164921,3163862521,3612183121,5853786121,5756325121,6204645721,1312103521,1760424121,280409221,728729821,4354279021]
private def r5s3 : List ℕ := [4802599621,6206038021,6654358621,4539454921,4987775521,95233321,543553921,1946992321,2395312921,4636915921,6571099081,7019419681,1095183181,5354228881,1703618281,2151938881,5738503681,5962663981,6410984581]
private def r6s0 : List ℕ := [1,59626639801,68144731201,119253279601,136289462401,144807553801,221470376401,229988467801,238506559201,448320601,8966412001,17484503401,26002594801,85629234601,94147326001,145255874401,162292057201,170810148601,28244197801,45280380601,53798472001,130461294601,138979386001,147497477401,156015568801,224160300001,46625342401,55143433801,106251982201,131806256401,208469079001,216987170401,225505261801,234023353201,4483206001,13001297401,72627937201,81146028601,132254577001,149290759801,157808851201,234471673801,2183126401,87364040401,138472588801,164026863001,240689685601,15184423801,100365337801,151473886201,177028160401,32668927201,41187018601,126367932601,177476481001,203030755201,27961560901,53515835101,138696749101,223877663101,2855607301,53964155701,79518429901,156181252501,164699343901,12777137101,21295228501,97958051101,106476142501,114994233901,123512325301,183138965101,191657056501,242765604901,21743549101,38779731901,47297823301,123960645901,132478737301,140996828701,149514920101,209141559901,217659651301,45606178801,71160453001,156341367001,241522281001,20500225201,71608773601,97163047801,173825870401,182343961801,26386869601,43423052401,51941143801,128603966401,145640149201,154158240601,213784880401,222302971801,13385572201,30421755001,38939846401,115602669001,124120760401,132638851801,141156943201,200783583001,209301674401,39388167001,56424349801,64942441201,141605263801,150123355201,158641446601,167159538001,226786177801,235304269201,24593587201,33111678601,41629770001,50147861401,118292592601,169401141001,186437323801,194955415201,10316943001,35871217201,121052131201,206233045201,36319537801,61873812001,138536634601,147054726001,232235640001]
private def r6s1 : List ℕ := [3650610601,80313433201,88831524601,97349616001,105867707401,165494347201,174012438601,225120987001,242157169801,4098931201,21135114001,29653205401,106316028001,114834119401,123352210801,131870302201,191496942001,200015033401,6340534201,14858625601,83003356801,134111905201,151148088001,159666179401,236329002001,244847093401,8133816601,16651908001,93314730601,110350913401,118869004801,178495644601,187013736001,238122284401,82720719901,133829268301,159383542501,244564456501,15024309301,23542400701,108723314701,159831863101,185386137301,41982021901,50500113301,101608661701,118644844501,127162935901,203825758501,212343849901,220861941301,229380032701,8357976901,67984616701,76502708101,127611256501,144647439301,153165530701,229828353301,238346444701,246864536101,14697675721,40700270521,138492637921,240709734721,84694165921,144320805721,229501719721,8479663921,110696760721,170323400521,138210001021,164212595821,20808480421,105989394421,208206491221,46811075221,131991989221,234209086021,124401169621,226618266421,5596210621,150403764421,102920765221]
private def r6s2 : List ℕ := [128923360021,70700158621,172917255421,232543895221,11521839421,96702753421,198919850221,226433090521,5411034721,103203402121,205420498921,49404930121,109031569921,194212483921,75407524921,135034164721,220215078721,888844321,103105941121,26891439121,129108535921,3163862521,88344776521,190561873321,29166457321,114347371321,216564468121,99552791521,244360345321,142045787521,244262884321,23240828521,168048382321,120565383121,146567977921,85461323221,230268877021,9246821221,111463918021,208788472621]
private def r6s3 : List ℕ := [234791067421,31760312221,91386952021,176567866021,57762907021,117389546821,202570460821,106756551721,208973648521,132759146521,234976243321,85276147321,111278742121,53055540721,155272637521,214899277321,79058135521,181275232321,240901872121,64263555721,209071109521,49161556081,66197738881,74715830281,91752013081,159896744281,211005292681,228041475481,236559566881,7019419681,15537511081,75164150881,92200333681,100718425081,117754607881,185899339081,237007887481,1095183181,52203731581,69239914381,77758005781,137384645581,154420828381,162938919781,171457011181,179975102581,13872320281,30908503081,39426594481,56462777281,124607508481,175716056881,192752239681,201270331081,18739801081,69848349481,86884532281,95402623681,155029263481,172065446281,180583537681,197619720481,44742395881,95850944281,112887127081,121405218481,181031858281,198068041081,206586132481,223622315281,5738503681,56847052081,82401326281,142027966081,159064148881,167582240281,184618423081,31516938181,48553120981,57071212381,65589303781,74107395181,142252126381,193360674781,210396857581,218914948981,57519532981,74555715781,83073807181,91591898581,100109989981,168254721181,219363269581,236399452381,244917543781]
private def remChunk0 : List ℕ := [1,59626639801,68144731201,119253279601,136289462401,144807553801,221470376401,229988467801,238506559201,448320601,8966412001,17484503401,26002594801,85629234601,94147326001,145255874401,162292057201,170810148601,28244197801,45280380601,53798472001,130461294601,138979386001,147497477401,156015568801,224160300001,46625342401,55143433801,106251982201,131806256401]
private def remChunk1 : List ℕ := [208469079001,216987170401,225505261801,234023353201,4483206001,13001297401,72627937201,81146028601,132254577001,149290759801,157808851201,234471673801,2183126401,87364040401,138472588801,164026863001,240689685601,15184423801,100365337801,151473886201,177028160401,32668927201,41187018601,126367932601,177476481001,203030755201,27961560901,53515835101,138696749101,223877663101]
private def remChunk2 : List ℕ := [2855607301,53964155701,79518429901,156181252501,164699343901,12777137101,21295228501,97958051101,106476142501,114994233901,123512325301,183138965101,191657056501,242765604901,21743549101,38779731901,47297823301,123960645901,132478737301,140996828701,149514920101,209141559901,217659651301,45606178801,71160453001,156341367001,241522281001,20500225201,71608773601,97163047801]
private def remChunk3 : List ℕ := [173825870401,182343961801,26386869601,43423052401,51941143801,128603966401,145640149201,154158240601,213784880401,222302971801,13385572201,30421755001,38939846401,115602669001,124120760401,132638851801,141156943201,200783583001,209301674401,39388167001,56424349801,64942441201,141605263801,150123355201,158641446601,167159538001,226786177801,235304269201,24593587201,33111678601]
private def remChunk4 : List ℕ := [41629770001,50147861401,118292592601,169401141001,186437323801,194955415201,10316943001,35871217201,121052131201,206233045201,36319537801,61873812001,138536634601,147054726001,232235640001,3650610601,80313433201,88831524601,97349616001,105867707401,165494347201,174012438601,225120987001,242157169801,4098931201,21135114001,29653205401,106316028001,114834119401,123352210801]
private def remChunk5 : List ℕ := [131870302201,191496942001,200015033401,6340534201,14858625601,83003356801,134111905201,151148088001,159666179401,236329002001,244847093401,8133816601,16651908001,93314730601,110350913401,118869004801,178495644601,187013736001,238122284401,82720719901,133829268301,159383542501,244564456501,15024309301,23542400701,108723314701,159831863101,185386137301,41982021901,50500113301]
private def remChunk6 : List ℕ := [101608661701,118644844501,127162935901,203825758501,212343849901,220861941301,229380032701,8357976901,67984616701,76502708101,127611256501,144647439301,153165530701,229828353301,238346444701,246864536101,14697675721,40700270521,138492637921,240709734721,84694165921,144320805721,229501719721,8479663921,110696760721,170323400521,138210001021,164212595821,20808480421,105989394421]
private def remChunk7 : List ℕ := [208206491221,46811075221,131991989221,234209086021,124401169621,226618266421,5596210621,150403764421,102920765221,128923360021,70700158621,172917255421,232543895221,11521839421,96702753421,198919850221,226433090521,5411034721,103203402121,205420498921,49404930121,109031569921,194212483921,75407524921,135034164721,220215078721,888844321,103105941121,26891439121,129108535921]
private def remChunk8 : List ℕ := [3163862521,88344776521,190561873321,29166457321,114347371321,216564468121,99552791521,244360345321,142045787521,244262884321,23240828521,168048382321,120565383121,146567977921,85461323221,230268877021,9246821221,111463918021,208788472621,234791067421,31760312221,91386952021,176567866021,57762907021,117389546821,202570460821,106756551721,208973648521,132759146521,234976243321]
private def remChunk9 : List ℕ := [85276147321,111278742121,53055540721,155272637521,214899277321,79058135521,181275232321,240901872121,64263555721,209071109521,49161556081,66197738881,74715830281,91752013081,159896744281,211005292681,228041475481,236559566881,7019419681,15537511081,75164150881,92200333681,100718425081,117754607881,185899339081,237007887481,1095183181,52203731581,69239914381,77758005781]
private def remChunk10 : List ℕ := [137384645581,154420828381,162938919781,171457011181,179975102581,13872320281,30908503081,39426594481,56462777281,124607508481,175716056881,192752239681,201270331081,18739801081,69848349481,86884532281,95402623681,155029263481,172065446281,180583537681,197619720481,44742395881,95850944281,112887127081,121405218481,181031858281,198068041081,206586132481,223622315281,5738503681]
private def remChunk11 : List ℕ := [56847052081,82401326281,142027966081,159064148881,167582240281,184618423081,31516938181,48553120981,57071212381,65589303781,74107395181,142252126381,193360674781,210396857581,218914948981,57519532981,74555715781,83073807181,91591898581,100109989981,168254721181,219363269581,236399452381,244917543781]

private theorem r1_eq : extendPrunedM6 M0 5 25 33486847 true m6Rules1 [1] = r1Lit := by decide +kernel
private theorem r2_eq : extendPrunedM6 M1 7 49 562949412356095 true m6Rules2 r1Lit = r2Lit := by decide +kernel
private theorem r3_eq : extendPrunedM6 M2 2 2 0 false m6Rules3 r2Lit = r3Lit := by decide +kernel
private theorem r4_eq : extendPrunedM6 M3 23 23 82 true m6Rules4 r3Lit = r4Lit := by decide +kernel
private theorem r5_eq : extendPrunedM6 M4 19 19 3206 true m6Rules5 r4Lit = r5s0 ++ r5s1 ++ r5s2 ++ r5s3 := by decide +kernel
private theorem r6_s0 : extendPrunedM6 M5 29 29 6588774 true m6Rules6 r5s0 = r6s0 := by decide +kernel
private theorem r6_s1 : extendPrunedM6 M5 29 29 6588774 true m6Rules6 r5s1 = r6s1 := by decide +kernel
private theorem r6_s2 : extendPrunedM6 M5 29 29 6588774 true m6Rules6 r5s2 = r6s2 := by decide +kernel
private theorem r6_s3 : extendPrunedM6 M5 29 29 6588774 true m6Rules6 r5s3 = r6s3 := by decide +kernel
private theorem r6_rechunk :
    r6s0 ++ r6s1 ++ r6s2 ++ r6s3 =
    remChunk0 ++ remChunk1 ++ remChunk2 ++ remChunk3 ++ remChunk4 ++ remChunk5 ++
    remChunk6 ++ remChunk7 ++ remChunk8 ++ remChunk9 ++ remChunk10 ++ remChunk11 := by decide +kernel

private theorem m6_cover_354 {p : ℕ} (hlow : 100000000000000000 < p)
    (hbase : p % 278460 = 1)
    (hn25_11 : p % 25 ≠ 11) (hn25_16 : p % 25 ≠ 16)
    (hn49_22 : p % 49 ≠ 22) (hn49_29 : p % 49 ≠ 29)
    (hm19 : Nat.testBit 3206 (p % 19) = true)
    (hm23 : Nat.testBit 82 (p % 23) = true)
    (hm29 : Nat.testBit 6588774 (p % 29) = true)
    (hn1 : NoneNested1 p) (hn2 : NoneNested2 p) :
    Goal p ∨ p % M6 ∈
      remChunk0 ++ remChunk1 ++ remChunk2 ++ remChunk3 ++ remChunk4 ++ remChunk5 ++
      remChunk6 ++ remChunk7 ++ remChunk8 ++ remChunk9 ++ remChunk10 ++ remChunk11 := by
  have hm25 : (33486847 : ℕ).testBit (p % 25) = true := by
    have h5 : p % 5 = 1 := by
      rw [← Nat.mod_mod_of_dvd p (by decide : 5 ∣ 278460), hbase]
    have hcases : p % 25 = 1 ∨ p % 25 = 6 ∨ p % 25 = 21 := by clear * - h5 hn25_11 hn25_16; omega
    rcases hcases with h | h | h <;> rw [h] <;> decide +kernel
  have hm49 : (562949412356095 : ℕ).testBit (p % 49) = true := by
    have h7 : p % 7 = 1 := by
      rw [← Nat.mod_mod_of_dvd p (by decide : 7 ∣ 278460), hbase]
    have hcases : p % 49 = 1 ∨ p % 49 = 8 ∨ p % 49 = 15 ∨ p % 49 = 36 ∨ p % 49 = 43 := by
      clear * - h7 hn49_22 hn49_29; omega
    rcases hcases with h | h | h | h | h <;> rw [h] <;> decide +kernel
  have hr0 : ∃ c ∈ ([1] : List ℕ), c < M0 ∧ p % M0 = c := ⟨1, .head _, by decide, hbase⟩
  rcases sound_extendPrunedM6 M0 5 25 33486847 true m6Rules1 _ p hlow (by decide) (by decide) (by decide) hn1 hn2 (fun _ => hm25) hr0 with hg | hr1
  · exact Or.inl hg
  rw [r1_eq] at hr1
  rcases sound_extendPrunedM6 M1 7 49 562949412356095 true m6Rules2 _ p hlow (by decide) (by decide) (by decide) hn1 hn2 (fun _ => hm49) hr1 with hg | hr2
  · exact Or.inl hg
  rw [r2_eq] at hr2
  rcases sound_extendPrunedM6 M2 2 2 0 false m6Rules3 _ p hlow (by decide) (by decide) (by decide) hn1 hn2 (fun h => nomatch h) hr2 with hg | hr3
  · exact Or.inl hg
  rw [r3_eq] at hr3
  rcases sound_extendPrunedM6 M3 23 23 82 true m6Rules4 _ p hlow (by decide) (by decide) (by decide) hn1 hn2 (fun _ => hm23) hr3 with hg | hr4
  · exact Or.inl hg
  rw [r4_eq] at hr4
  rcases sound_extendPrunedM6 M4 19 19 3206 true m6Rules5 _ p hlow (by decide) (by decide) (by decide) hn1 hn2 (fun _ => hm19) hr4 with hg | hr5
  · exact Or.inl hg
  rw [r5_eq] at hr5
  rcases sound_extendPrunedM6 M5 29 29 6588774 true m6Rules6 _ p hlow (by decide) (by decide) (by decide) hn1 hn2 (fun _ => hm29) hr5 with hg | hr6
  · exact Or.inl hg
  rcases hr6 with ⟨c, hcmem, _, hpc⟩
  repeat rw [extendPrunedM6_append] at hcmem
  rw [r6_s0, r6_s1, r6_s2, r6_s3, r6_rechunk] at hcmem
  change p % M6 = c at hpc
  rw [hpc]
  exact Or.inr hcmem

-- Section 4. M7 (4035 classes) and M8 = 84235405854600 (8431 classes) 12-slice collapse

private def getM7Rule (idx : ℕ) : M6Rule :=
  if idx < 49 then
    if idx < 24 then
      if idx < 12 then
        if idx < 6 then
          if idx < 3 then
            if idx < 1 then
              .branch1 9 1 20
            else
              if idx < 2 then
                .branch1 20 1 9
              else
                .branch2Quad 1519 152 29
          else
            if idx < 4 then
              .branch1Shift 1519 152 29
            else
              if idx < 5 then
                .branch1 4 15 3
              else
                .branch2Quad 29 186 1
        else
          if idx < 9 then
            if idx < 7 then
              .nestedFixd2 2204 1519
            else
              if idx < 8 then
                .branch1 18 2 5
              else
                .branch1 5 12 3
          else
            if idx < 10 then
              .branch2Quad 899 15 6
            else
              if idx < 11 then
                .branch2Quad 29 62 1
              else
                .branch1 4 5 9
      else
        if idx < 18 then
          if idx < 15 then
            if idx < 13 then
              .branch2Quad 5394 1 13
            else
              if idx < 14 then
                .branch2Quad 899 6 6
              else
                .branch1 12 3 5
          else
            if idx < 16 then
              .branch1Shift 1624 1 403
            else
              if idx < 17 then
                .branch2Quad 899 2 6
              else
                .branch1 9 5 4
        else
          if idx < 21 then
            if idx < 19 then
              .nestedFixd2 2015 1624
            else
              if idx < 20 then
                .branch1 5 3 12
              else
                .branch2Quad 899 5 6
          else
            if idx < 22 then
              .branch1Shift 29 62 3
            else
              if idx < 23 then
                .branch1 3 15 4
              else
                .branch2Lin 649 3 62 1885
    else
      if idx < 36 then
        if idx < 30 then
          if idx < 27 then
            if idx < 25 then
              .nestedFixd2 1519 2204
            else
              if idx < 26 then
                .branch2Quad 279 2 58
              else
                .branch2Quad 279 4 406
          else
            if idx < 28 then
              .branch1Shift 279 7 58
            else
              if idx < 29 then
                .branch2Quad 279 7 58
              else
                .branch1 5 2 18
        else
          if idx < 33 then
            if idx < 31 then
              .branch1 3 12 5
            else
              if idx < 32 then
                .branch2Quad 114 29 31
              else
                .branch2Lin 104 17 1 1767
          else
            if idx < 34 then
              .branch1 7 1 101
            else
              if idx < 35 then
                .branch1Shift 5394 1 19
              else
                .branch1Shift 114 31 1
      else
        if idx < 42 then
          if idx < 39 then
            if idx < 37 then
              .branch2Lin 199 3 8 589
            else
              if idx < 38 then
                .lcm00B2 2204 3 217 651
              else
                .branch1Shift 3059 1054 2
          else
            if idx < 40 then
              .lcm00B1 449 29 1767 51243
            else
              if idx < 41 then
                .lcm00B1 259 13 17081 222053
              else
                .nested2 1767 17
        else
          if idx < 45 then
            if idx < 43 then
              .branch1 101 1 7
            else
              if idx < 44 then
                .branch2Lin 74 8 3 589
              else
                .branch1Shift 2204 7 651
          else
            if idx < 47 then
              if idx < 46 then
                .branch1Shift 114 899 1
              else
                .branch2Quad 3059 1054 2
            else
              if idx < 48 then
                .branch2Lin 259 66 13 17081
              else
                .branch2Lin 449 4 29 1767
  else
    if idx < 74 then
      if idx < 61 then
        if idx < 55 then
          if idx < 52 then
            if idx < 50 then
              .nested1 17 151
            else
              if idx < 51 then
                .branch1Shift 18879 1 46
              else
                .lcm00B2 644 19 93 1767
          else
            if idx < 53 then
              .branch1Shift 2204 279 23
            else
              if idx < 54 then
                .branch1Shift 899 20 6
              else
                .nestedFixd2 24 899
        else
          if idx < 58 then
            if idx < 56 then
              .nestedFixd2 155 24
            else
              if idx < 57 then
                .lcm00B2 899 3 40 120
              else
                .branch1Shift 1224 217 7
          else
            if idx < 59 then
              .lcm00B1 74 3 589 1767
            else
              if idx < 60 then
                .branch1Shift 899 24 3
              else
                .branch1Shift 899 20 2
      else
        if idx < 67 then
          if idx < 64 then
            if idx < 62 then
              .branch2Lin 4899 9 40 44051
            else
              if idx < 63 then
                .branch1Shift 899 36 10
              else
                .branch1Shift 104 1 31
          else
            if idx < 65 then
              .nestedFixd2 72 899
            else
              if idx < 66 then
                .branch2Quad 899 12 30
              else
                .branch2Quad 899 12 6
        else
          if idx < 70 then
            if idx < 68 then
              .lcm00B2 899 5 24 120
            else
              if idx < 69 then
                .branch1Shift 2204 147 31
              else
                .lcm00B2 2204 1953 23 44919
          else
            if idx < 72 then
              if idx < 71 then
                .lcm00B2 1519 76 29 2204
              else
                .branch1Shift 1519 38 58
            else
              if idx < 73 then
                .branch2Quad 1519 19 29
              else
                .nested1 2099 11
    else
      if idx < 86 then
        if idx < 80 then
          if idx < 77 then
            if idx < 75 then
              .branch2Quad 1519 4 58
            else
              if idx < 76 then
                .lcm00B2 1519 2 551 1102
              else
                .branch1Shift 26999 72 155
          else
            if idx < 78 then
              .branch2Quad 335699 4 58
            else
              if idx < 79 then
                .lcm00B2 899 9 40 360
              else
                .branch1Shift 279 5 1
        else
          if idx < 83 then
            if idx < 81 then
              .branch1Shift 279 10 7
            else
              if idx < 82 then
                .branch2Quad 29 310 1
              else
                .lcm00B2 1519 19 58 1102
          else
            if idx < 84 then
              .branch1Shift 279 40 1
            else
              if idx < 85 then
                .branch1Shift 1519 19 29
              else
                .lcm00B2 2204 217 15 3255
      else
        if idx < 92 then
          if idx < 89 then
            if idx < 87 then
              .nestedFixd2 899 24
            else
              if idx < 88 then
                .branch1Shift 24 1 31
              else
                .branch2Quad 3059 1 186
          else
            if idx < 90 then
              .branch1 17 151 1
            else
              if idx < 91 then
                .lcm00B2 644 93 19 1767
              else
                .lcm00B2 2204 31 45 1395
        else
          if idx < 95 then
            if idx < 93 then
              .nested1 83 13
            else
              if idx < 94 then
                .branch1 6 6 5
              else
                .branch2Quad 899 3 6
          else
            if idx < 97 then
              if idx < 96 then
                .branch1Shift 5394 1235 1
              else
                .nested2 155 24
            else
              if idx < 98 then
                .lcm00B2 899 72 1 72
              else
                .branch2Lin 804 6 155 4669

private def getM8Rule (idx : ℕ) : M6Rule :=
  if idx < 76 then
    if idx < 38 then
      if idx < 19 then
        if idx < 9 then
          if idx < 4 then
            if idx < 2 then
              if idx < 1 then
                .nested1 6 18
              else
                .branch2Quad 209 7 2
            else
              if idx < 3 then
                .branch1Shift 19 1 11
              else
                .branch1Shift 44 5 3
          else
            if idx < 6 then
              if idx < 5 then
                .branch1 6 18 1
              else
                .branch2Quad 264 1 19
            else
              if idx < 7 then
                .branch2Lin 29 2 3 55
              else
                if idx < 8 then
                  .nested2 11 8
                else
                  .branch2Quad 99 4 10
        else
          if idx < 14 then
            if idx < 11 then
              if idx < 10 then
                .branch2Lin 139 3 11 406
              else
                .branch2Quad 29 1 22
            else
              if idx < 12 then
                .branch2Quad 29 3 22
              else
                if idx < 13 then
                  .nestedFixd2 11 24
                else
                  .nestedFixd2 132 3059
          else
            if idx < 16 then
              if idx < 15 then
                .branch1Shift 19 44 2
              else
                .branch1Shift 29 1 22
            else
              if idx < 17 then
                .lcm00B1 259 116 143 16588
              else
                if idx < 18 then
                  .branch1Shift 429 1 31
                else
                  .branch1Shift 44 1 31
      else
        if idx < 28 then
          if idx < 23 then
            if idx < 21 then
              if idx < 20 then
                .branch2Quad 29 11 1
              else
                .nested2 2277 17
            else
              if idx < 22 then
                .branch2Lin 19 3 2 55
              else
                .nested2 348 11
          else
            if idx < 25 then
              if idx < 24 then
                .branch1Shift 2639 627 2
              else
                .branch2Quad 8294 7 7
            else
              if idx < 26 then
                .branch2Lin 134 17 1 2277
              else
                if idx < 27 then
                  .branch1 35 19 4
                else
                  .branch1Shift 3224 15 11
        else
          if idx < 33 then
            if idx < 30 then
              if idx < 29 then
                .branch2Lin 54 6 5 319
              else
                .nested2 143 116
            else
              if idx < 31 then
                .branch2Quad 644 1 627
              else
                if idx < 32 then
                  .branch2Quad 19 22 2
                else
                  .nested1 8 8
          else
            if idx < 35 then
              if idx < 34 then
                .branch1Shift 319 10 2
              else
                .branch1Shift 319 1 10
            else
              if idx < 36 then
                .branch1Shift 19 253 2
              else
                if idx < 37 then
                  .branch1Shift 3059 12 561
                else
                  .branch1Shift 1364 7 7
    else
      if idx < 57 then
        if idx < 47 then
          if idx < 42 then
            if idx < 40 then
              if idx < 39 then
                .branch1 4 19 35
              else
                .nestedFixd2 62 99
            else
              if idx < 41 then
                .branch1Shift 539 4 2
              else
                .nested2 155 44
          else
            if idx < 44 then
              if idx < 43 then
                .branch1Shift 99 31 10
              else
                .branch1Shift 2639 76 11
            else
              if idx < 45 then
                .branch1Shift 539 1 186
              else
                if idx < 46 then
                  .lcm00B2 1364 13 147 1911
                else
                  .nested2 1519 55
        else
          if idx < 52 then
            if idx < 49 then
              if idx < 48 then
                .lcm00B2 1364 39 49 1911
              else
                .branch1Shift 264 1 31
            else
              if idx < 50 then
                .lcm00B2 299 11 2 22
              else
                if idx < 51 then
                  .branch2Quad 589 1 22
                else
                  .branch1Shift 1519 2 22
          else
            if idx < 54 then
              if idx < 53 then
                .lcm00B2 3059 132 29 3828
              else
                .lcm00B2 539 18 31 558
            else
              if idx < 55 then
                .branch1Shift 1364 49 3
              else
                if idx < 56 then
                  .nested2 77 62
                else
                  .branch2Quad 899 5 22
      else
        if idx < 66 then
          if idx < 61 then
            if idx < 59 then
              if idx < 58 then
                .nested2 1144 155
              else
                .lcm00B2 99 62 1 62
            else
              if idx < 60 then
                .lcm00B1 139 62 77 4774
              else
                .nested1 362 13
          else
            if idx < 63 then
              if idx < 62 then
                .branch2Quad 209 7 21
              else
                .branch1Shift 1519 8 11
            else
              if idx < 64 then
                .nested1 43 46
              else
                if idx < 65 then
                  .branch1Shift 589 1 11
                else
                  .branch1Shift 1519 1 11
        else
          if idx < 71 then
            if idx < 68 then
              if idx < 67 then
                .branch1Shift 15939 38 58
              else
                .lcm00B1 74 55 93 5115
            else
              if idx < 69 then
                .branch2Quad 539 6 186
              else
                if idx < 70 then
                  .nested2 55 19
                else
                  .branch2Lin 74 2 55 93
          else
            if idx < 73 then
              if idx < 72 then
                .branch2Quad 899 2 110
              else
                .branch1Shift 1044 11 31
            else
              if idx < 74 then
                .branch2Quad 899 18 22
              else
                if idx < 75 then
                  .branch1Shift 264 31 19
                else
                  .branch2Quad 1519 76 11
  else
    if idx < 114 then
      if idx < 95 then
        if idx < 85 then
          if idx < 80 then
            if idx < 78 then
              if idx < 77 then
                .branch1Shift 494 341 15
              else
                .branch1Shift 1144 1 31
            else
              if idx < 79 then
                .lcm00B2 1364 3 637 1911
              else
                .branch1Shift 6479 24 5
          else
            if idx < 82 then
              if idx < 81 then
                .branch2Quad 899 165 6
              else
                .lcm00B2 1519 19 44 836
            else
              if idx < 83 then
                .branch1Shift 1519 836 2
              else
                if idx < 84 then
                  .lcm00B1 79 29 682 19778
                else
                  .nestedFixd2 198 899
        else
          if idx < 90 then
            if idx < 87 then
              if idx < 86 then
                .nestedFixd2 1672 1519
              else
                .branch2Lin 1999 9 11 17980
            else
              if idx < 88 then
                .branch2Quad 899 1 22
              else
                if idx < 89 then
                  .branch2Quad 899 1 110
                else
                  .branch2Quad 899 6 110
          else
            if idx < 92 then
              if idx < 91 then
                .branch2Quad 899 9 22
              else
                .branch1Shift 899 1 22
            else
              if idx < 93 then
                .branch1Shift 899 2 55
              else
                if idx < 94 then
                  .branch1Shift 899 10 66
                else
                  .branch1Shift 899 11 2
      else
        if idx < 104 then
          if idx < 99 then
            if idx < 97 then
              if idx < 96 then
                .branch1Shift 899 18 11
              else
                .branch1Shift 899 22 15
            else
              if idx < 98 then
                .branch1Shift 899 110 3
              else
                .branch1Shift 899 165 6
          else
            if idx < 101 then
              if idx < 100 then
                .branch1Shift 9384 209 31
              else
                .lcm00B2 899 5 198 990
            else
              if idx < 102 then
                .lcm00B2 899 9 220 1980
              else
                if idx < 103 then
                  .lcm00B2 899 20 99 1980
                else
                  .lcm00B2 1519 44 19 836
        else
          if idx < 109 then
            if idx < 106 then
              if idx < 105 then
                .branch2Lin 79 9 29 682
              else
                .branch2Quad 539 1116 2
            else
              if idx < 107 then
                .branch1Shift 759 1 31
              else
                if idx < 108 then
                  .branch1Shift 899 44 3
                else
                  .lcm00B2 899 11 1 11
          else
            if idx < 111 then
              if idx < 110 then
                .branch1 12 108 1
              else
                .branch2Quad 539 1 186
            else
              if idx < 112 then
                .branch1Shift 899 18 22
              else
                if idx < 113 then
                  .branch1Shift 9269 9 110
                else
                  .nested2 264 155
    else
      if idx < 133 then
        if idx < 123 then
          if idx < 118 then
            if idx < 116 then
              if idx < 115 then
                .branch2Quad 899 110 6
              else
                .branch2Quad 9269 9 110
            else
              if idx < 117 then
                .branch2Quad 16709 2 57
              else
                .branch1Shift 494 55 93
          else
            if idx < 120 then
              if idx < 119 then
                .branch1Shift 899 36 11
              else
                .branch1Shift 899 495 2
            else
              if idx < 121 then
                .branch1Shift 1519 29 11
              else
                if idx < 122 then
                  .branch1Shift 1519 44 29
                else
                  .lcm00B2 899 3 110 330
        else
          if idx < 128 then
            if idx < 125 then
              if idx < 124 then
                .nested2 930 539
              else
                .branch1Shift 539 31 2
            else
              if idx < 126 then
                .branch1Shift 539 124 1
              else
                if idx < 127 then
                  .branch1Shift 539 558 1
                else
                  .branch1Shift 1044 31 55
          else
            if idx < 130 then
              if idx < 129 then
                .branch1Shift 1364 91 7
              else
                .branch1Shift 3289 1 31
            else
              if idx < 131 then
                .lcm00B2 1044 19 341 6479
              else
                if idx < 132 then
                  .branch2Lin 34 45 11 1519
                else
                  .lcm00B2 1519 1672 1 1672
      else
        if idx < 142 then
          if idx < 137 then
            if idx < 135 then
              if idx < 134 then
                .branch2Lin 369 3 62 1045
              else
                .branch2Quad 1519 29 11
            else
              if idx < 136 then
                .branch1Shift 899 20 11
              else
                .lcm00B2 294 11 31 341
          else
            if idx < 139 then
              if idx < 138 then
                .lcm00B2 8294 31 21 651
              else
                .lcm00B2 24244 13 31 403
            else
              if idx < 140 then
                .branch1 43 46 1
              else
                if idx < 141 then
                  .branch1Shift 899 33 15
                else
                  .branch1Shift 1519 19 638
        else
          if idx < 147 then
            if idx < 144 then
              if idx < 143 then
                .branch1Shift 1519 2204 11
              else
                .lcm00B2 1519 209 232 48488
            else
              if idx < 145 then
                .lcm00B2 2254 55 589 32395
              else
                if idx < 146 then
                  .lcm00B2 2254 589 55 32395
                else
                  .branch2Quad 1519 551 22
          else
            if idx < 149 then
              if idx < 148 then
                .branch1Shift 1519 836 58
              else
                .branch1Shift 9889 437 2
            else
              if idx < 150 then
                .branch1Shift 32984 29 11
              else
                if idx < 151 then
                  .lcm00B2 1519 232 209 48488
                else
                  .lcm00B2 2254 899 11 9889

private def stepCertM7Aux (r0 i : ℕ) : ℕ → ℕ → List ℕ → List ℕ → Option (ℕ × List ℕ × List ℕ)
  | 0, w, ws, acc => some (w, ws, acc)
  | j + 1, w, ws, acc =>
    let cand := M6 * j + r0
    if !((1916651182 : ℕ).testBit (cand % 31)) then
      stepCertM7Aux r0 i j w ws acc
    else
      let code := 31 * i + j
      if w == 0 then
        match ws with
        | [] => stepCertM7Aux r0 i j 0 [] (cand :: acc)
        | w1 :: ws1 =>
          let pr := (w1 &&& 262143) - 1
          if code == (pr >>> 7) then
            if checkM6Rule M7 cand (getM7Rule (pr &&& 127)) then
              stepCertM7Aux r0 i j (w1 >>> 18) ws1 acc
            else none
          else
            stepCertM7Aux r0 i j w1 ws1 (cand :: acc)
      else
        let pr := (w &&& 262143) - 1
        if code == (pr >>> 7) then
          if checkM6Rule M7 cand (getM7Rule (pr &&& 127)) then
            stepCertM7Aux r0 i j (w >>> 18) ws acc
          else none
        else
          stepCertM7Aux r0 i j w ws (cand :: acc)

private def extendCertM7 : ℕ → List ℕ → ℕ → List ℕ → List ℕ → Option (List ℕ)
  | _, [], _, _, acc => some acc
  | i, r0 :: rs, w, ws, acc =>
    match stepCertM7Aux r0 i 31 w ws acc with
    | none => none
    | some (w1, ws1, acc1) => extendCertM7 (i + 1) rs w1 ws1 acc1

private theorem mem_stepCertM7Aux_acc (r0 i : ℕ) :
    ∀ (n w : ℕ) (ws acc : List ℕ) (wOut : ℕ) (wsOut accOut : List ℕ) (y : ℕ),
      stepCertM7Aux r0 i n w ws acc = some (wOut, wsOut, accOut) →
      y ∈ acc → y ∈ accOut
  | 0, _, _, _, _, _, _, _, h, hy => by
    simp only [stepCertM7Aux, Option.some.injEq, Prod.mk.injEq] at h
    exact h.2.2 ▸ hy
  | j + 1, w, ws, acc, wOut, wsOut, accOut, y, h, hy => by
    unfold stepCertM7Aux at h
    dsimp only at h
    split at h
    · exact mem_stepCertM7Aux_acc r0 i j w ws acc wOut wsOut accOut y h hy
    · split at h
      · cases ws with
        | nil =>
          exact mem_stepCertM7Aux_acc r0 i j 0 [] _ wOut wsOut accOut y h (List.mem_cons_of_mem _ hy)
        | cons w1 ws1 =>
          dsimp only at h
          split at h
          · split at h
            · exact mem_stepCertM7Aux_acc r0 i j (w1 >>> 18) ws1 acc wOut wsOut accOut y h hy
            · cases h
          · exact mem_stepCertM7Aux_acc r0 i j w1 ws1 _ wOut wsOut accOut y h (List.mem_cons_of_mem _ hy)
      · split at h
        · split at h
          · exact mem_stepCertM7Aux_acc r0 i j (w >>> 18) ws acc wOut wsOut accOut y h hy
          · cases h
        · exact mem_stepCertM7Aux_acc r0 i j w ws _ wOut wsOut accOut y h (List.mem_cons_of_mem _ hy)

private theorem stepCertM7Aux_hit (r0 i p : ℕ)
    (hlow : 100000000000000000 < p)
    (hn1 : NoneNested1 p) (hn2 : NoneNested2 p) :
    ∀ (n w : ℕ) (ws acc : List ℕ) (wOut : ℕ) (wsOut accOut : List ℕ) (j : ℕ),
      stepCertM7Aux r0 i n w ws acc = some (wOut, wsOut, accOut) →
      j < n →
      (1916651182 : ℕ).testBit ((M6 * j + r0) % 31) = true →
      p % M7 = M6 * j + r0 →
      Goal p ∨ (M6 * j + r0) ∈ accOut
  | 0, _, _, _, _, _, _, _, _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, w, ws, acc, wOut, wsOut, accOut, j, h, hj, hmk, hpM7 => by
    unfold stepCertM7Aux at h
    dsimp only at h
    by_cases hjn : j = n
    · subst hjn
      have hcond : (!((1916651182 : ℕ).testBit ((M6 * j + r0) % 31))) = false := by
        rw [hmk]; rfl
      rw [hcond] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases ws with
        | nil =>
          exact Or.inr (mem_stepCertM7Aux_acc r0 i j 0 [] _ wOut wsOut accOut _ h (.head _))
        | cons w1 ws1 =>
          dsimp only at h
          split at h
          · cases hchk : checkM6Rule M7 (M6 * j + r0) (getM7Rule (((w1 &&& 262143) - 1) &&& 127)) with
            | false => rw [hchk] at h; cases h
            | true =>
              have hcand_lt : M6 * j + r0 < M7 := hpM7 ▸ Nat.mod_lt p (by decide : 0 < M7)
              have hpM_cong : p % M7 = (M6 * j + r0) % M7 := by rw [hpM7, Nat.mod_eq_of_lt hcand_lt]
              exact Or.inl (sound_checkM6Rule hlow hn1 hn2 hpM_cong hchk)
          · exact Or.inr (mem_stepCertM7Aux_acc r0 i j w1 ws1 _ wOut wsOut accOut _ h (.head _))
      · split at h
        · cases hchk : checkM6Rule M7 (M6 * j + r0) (getM7Rule (((w &&& 262143) - 1) &&& 127)) with
          | false => rw [hchk] at h; cases h
          | true =>
            have hcand_lt : M6 * j + r0 < M7 := hpM7 ▸ Nat.mod_lt p (by decide : 0 < M7)
            have hpM_cong : p % M7 = (M6 * j + r0) % M7 := by rw [hpM7, Nat.mod_eq_of_lt hcand_lt]
            exact Or.inl (sound_checkM6Rule hlow hn1 hn2 hpM_cong hchk)
        · exact Or.inr (mem_stepCertM7Aux_acc r0 i j w ws _ wOut wsOut accOut _ h (.head _))
    · have hlt : j < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjn
      split at h
      · exact stepCertM7Aux_hit r0 i p hlow hn1 hn2 n w ws acc wOut wsOut accOut j h hlt hmk hpM7
      · split at h
        · cases ws with
          | nil =>
            exact stepCertM7Aux_hit r0 i p hlow hn1 hn2 n 0 [] _ wOut wsOut accOut j h hlt hmk hpM7
          | cons w1 ws1 =>
            dsimp only at h
            split at h
            · split at h
              · exact stepCertM7Aux_hit r0 i p hlow hn1 hn2 n (w1 >>> 18) ws1 acc wOut wsOut accOut j h hlt hmk hpM7
              · cases h
            · exact stepCertM7Aux_hit r0 i p hlow hn1 hn2 n w1 ws1 _ wOut wsOut accOut j h hlt hmk hpM7
        · split at h
          · split at h
            · exact stepCertM7Aux_hit r0 i p hlow hn1 hn2 n (w >>> 18) ws acc wOut wsOut accOut j h hlt hmk hpM7
            · cases h
          · exact stepCertM7Aux_hit r0 i p hlow hn1 hn2 n w ws _ wOut wsOut accOut j h hlt hmk hpM7

private theorem mem_extendCertM7_acc :
    ∀ (rs : List ℕ) (i w : ℕ) (ws acc out : List ℕ) (y : ℕ),
      extendCertM7 i rs w ws acc = some out → y ∈ acc → y ∈ out
  | [], _, _, _, acc, out, y, h, hy => by
    simp only [extendCertM7, Option.some.injEq] at h
    exact h ▸ hy
  | r0 :: rs, i, w, ws, acc, out, y, h, hy => by
    unfold extendCertM7 at h
    cases hs : stepCertM7Aux r0 i 31 w ws acc with
    | none => rw [hs] at h; cases h
    | some res =>
      rcases res with ⟨w1, ws1, acc1⟩
      rw [hs] at h
      exact mem_extendCertM7_acc rs (i + 1) w1 ws1 acc1 out y h
        (mem_stepCertM7Aux_acc r0 i 31 w ws acc w1 ws1 acc1 y hs hy)

private theorem sound_extendCertM7 (p : ℕ)
    (hlow : 100000000000000000 < p)
    (hn1 : NoneNested1 p) (hn2 : NoneNested2 p)
    (hm31 : (1916651182 : ℕ).testBit (p % 31) = true) :
    ∀ (rs : List ℕ) (i w : ℕ) (ws acc out : List ℕ),
      extendCertM7 i rs w ws acc = some out →
      (∃ r0 ∈ rs, r0 < M6 ∧ p % M6 = r0) →
      Goal p ∨ (∃ c ∈ out, c < M7 ∧ p % M7 = c)
  | [], _, _, _, _, _, _, ⟨_, hmem, _⟩ => nomatch hmem
  | r0 :: rs, i, w, ws, acc, out, h, ⟨r, hmem, hrlt, hpM6⟩ => by
    unfold extendCertM7 at h
    cases hs : stepCertM7Aux r0 i 31 w ws acc with
    | none => rw [hs] at h; cases h
    | some res =>
      rcases res with ⟨w1, ws1, acc1⟩
      rw [hs] at h
      cases hmem with
      | tail _ htl =>
        exact sound_extendCertM7 p hlow hn1 hn2 hm31 rs (i + 1) w1 ws1 acc1 out h ⟨r, htl, hrlt, hpM6⟩
      | head =>
        let j := (p / M6) % 31
        have hj : j < 31 := Nat.mod_lt _ (by decide)
        have hcand_lt : M6 * j + r0 < M7 := by
          have hj1 : j + 1 ≤ 31 := hj
          have hmul : M6 * (j + 1) ≤ M6 * 31 := Nat.mul_le_mul_left _ hj1
          rw [Nat.mul_add, Nat.mul_one] at hmul
          change M6 * j + r0 < M6 * 31
          omega
        have hp_decomp : p = (M6 * j + r0) + M7 * ((p / M6) / 31) := by
          have hd1 := Nat.div_add_mod p M6
          have hd2 := Nat.div_add_mod (p / M6) 31
          have hsub : M6 * (p / M6) = M6 * (31 * ((p / M6) / 31) + j) := by dsimp [j]; rw [hd2]
          calc
            p = M6 * (p / M6) + p % M6 := hd1.symm
            _ = M6 * (31 * ((p / M6) / 31) + j) + r0 := by rw [hsub, hpM6]
            _ = (M6 * j + r0) + M7 * ((p / M6) / 31) := by dsimp [M7]; rw [Nat.mul_add]; ring
        have hpM7 : p % M7 = M6 * j + r0 := by
          conv => lhs; rw [hp_decomp]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcand_lt]
        have hcand31 : (M6 * j + r0) % 31 = p % 31 := by
          rw [← hpM7, Nat.mod_mod_of_dvd p (by decide : 31 ∣ M7)]
        have hmk_cand : (1916651182 : ℕ).testBit ((M6 * j + r0) % 31) = true := by
          rw [hcand31]; exact hm31
        rcases stepCertM7Aux_hit r0 i p hlow hn1 hn2 31 w ws acc w1 ws1 acc1 j hs hj hmk_cand hpM7 with
          hg | hmem_step
        · exact Or.inl hg
        · exact Or.inr ⟨M6 * j + r0,
            mem_extendCertM7_acc rs (i + 1) w1 ws1 acc1 out _ h hmem_step, hcand_lt, hpM7⟩

private def stepCertM8Aux (r0 i : ℕ) : ℕ → ℕ → List ℕ → List ℕ → Option (ℕ × List ℕ × List ℕ)
  | 0, w, ws, acc => some (w, ws, acc)
  | j + 1, w, ws, acc =>
    let cand := M7 * j + r0
    if !((1594 : ℕ).testBit (cand % 11)) then
      stepCertM8Aux r0 i j w ws acc
    else
      let code := 11 * i + j
      if w == 0 then
        match ws with
        | [] => stepCertM8Aux r0 i j 0 [] (cand :: acc)
        | w1 :: ws1 =>
          let pr := (w1 &&& 2097151) - 1
          if code == (pr >>> 8) then
            if checkM6Rule M8 cand (getM8Rule (pr &&& 255)) then
              stepCertM8Aux r0 i j (w1 >>> 21) ws1 acc
            else none
          else
            stepCertM8Aux r0 i j w1 ws1 (cand :: acc)
      else
        let pr := (w &&& 2097151) - 1
        if code == (pr >>> 8) then
          if checkM6Rule M8 cand (getM8Rule (pr &&& 255)) then
            stepCertM8Aux r0 i j (w >>> 21) ws acc
          else none
        else
          stepCertM8Aux r0 i j w ws (cand :: acc)

private def extendCertM8 : ℕ → List ℕ → ℕ → List ℕ → List ℕ → Option (List ℕ)
  | _, [], _, _, acc => some acc
  | i, r0 :: rs, w, ws, acc =>
    match stepCertM8Aux r0 i 11 w ws acc with
    | none => none
    | some (w1, ws1, acc1) => extendCertM8 (i + 1) rs w1 ws1 acc1

private theorem mem_stepCertM8Aux_acc (r0 i : ℕ) :
    ∀ (n w : ℕ) (ws acc : List ℕ) (wOut : ℕ) (wsOut accOut : List ℕ) (y : ℕ),
      stepCertM8Aux r0 i n w ws acc = some (wOut, wsOut, accOut) →
      y ∈ acc → y ∈ accOut
  | 0, _, _, _, _, _, _, _, h, hy => by
    simp only [stepCertM8Aux, Option.some.injEq, Prod.mk.injEq] at h
    exact h.2.2 ▸ hy
  | j + 1, w, ws, acc, wOut, wsOut, accOut, y, h, hy => by
    unfold stepCertM8Aux at h
    dsimp only at h
    split at h
    · exact mem_stepCertM8Aux_acc r0 i j w ws acc wOut wsOut accOut y h hy
    · split at h
      · cases ws with
        | nil =>
          exact mem_stepCertM8Aux_acc r0 i j 0 [] _ wOut wsOut accOut y h (List.mem_cons_of_mem _ hy)
        | cons w1 ws1 =>
          dsimp only at h
          split at h
          · split at h
            · exact mem_stepCertM8Aux_acc r0 i j (w1 >>> 21) ws1 acc wOut wsOut accOut y h hy
            · cases h
          · exact mem_stepCertM8Aux_acc r0 i j w1 ws1 _ wOut wsOut accOut y h (List.mem_cons_of_mem _ hy)
      · split at h
        · split at h
          · exact mem_stepCertM8Aux_acc r0 i j (w >>> 21) ws acc wOut wsOut accOut y h hy
          · cases h
        · exact mem_stepCertM8Aux_acc r0 i j w ws _ wOut wsOut accOut y h (List.mem_cons_of_mem _ hy)

private theorem stepCertM8Aux_hit (r0 i p : ℕ)
    (hlow : 100000000000000000 < p)
    (hn1 : NoneNested1 p) (hn2 : NoneNested2 p) :
    ∀ (n w : ℕ) (ws acc : List ℕ) (wOut : ℕ) (wsOut accOut : List ℕ) (j : ℕ),
      stepCertM8Aux r0 i n w ws acc = some (wOut, wsOut, accOut) →
      j < n →
      (1594 : ℕ).testBit ((M7 * j + r0) % 11) = true →
      p % M8 = M7 * j + r0 →
      Goal p ∨ (M7 * j + r0) ∈ accOut
  | 0, _, _, _, _, _, _, _, _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, w, ws, acc, wOut, wsOut, accOut, j, h, hj, hmk, hpM8 => by
    unfold stepCertM8Aux at h
    dsimp only at h
    by_cases hjn : j = n
    · subst hjn
      have hcond : (!((1594 : ℕ).testBit ((M7 * j + r0) % 11))) = false := by
        rw [hmk]; rfl
      rw [hcond] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases ws with
        | nil =>
          exact Or.inr (mem_stepCertM8Aux_acc r0 i j 0 [] _ wOut wsOut accOut _ h (.head _))
        | cons w1 ws1 =>
          dsimp only at h
          split at h
          · cases hchk : checkM6Rule M8 (M7 * j + r0) (getM8Rule (((w1 &&& 2097151) - 1) &&& 255)) with
            | false => rw [hchk] at h; cases h
            | true =>
              have hcand_lt : M7 * j + r0 < M8 := hpM8 ▸ Nat.mod_lt p (by decide : 0 < M8)
              have hpM_cong : p % M8 = (M7 * j + r0) % M8 := by rw [hpM8, Nat.mod_eq_of_lt hcand_lt]
              exact Or.inl (sound_checkM6Rule hlow hn1 hn2 hpM_cong hchk)
          · exact Or.inr (mem_stepCertM8Aux_acc r0 i j w1 ws1 _ wOut wsOut accOut _ h (.head _))
      · split at h
        · cases hchk : checkM6Rule M8 (M7 * j + r0) (getM8Rule (((w &&& 2097151) - 1) &&& 255)) with
          | false => rw [hchk] at h; cases h
          | true =>
            have hcand_lt : M7 * j + r0 < M8 := hpM8 ▸ Nat.mod_lt p (by decide : 0 < M8)
            have hpM_cong : p % M8 = (M7 * j + r0) % M8 := by rw [hpM8, Nat.mod_eq_of_lt hcand_lt]
            exact Or.inl (sound_checkM6Rule hlow hn1 hn2 hpM_cong hchk)
        · exact Or.inr (mem_stepCertM8Aux_acc r0 i j w ws _ wOut wsOut accOut _ h (.head _))
    · have hlt : j < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjn
      split at h
      · exact stepCertM8Aux_hit r0 i p hlow hn1 hn2 n w ws acc wOut wsOut accOut j h hlt hmk hpM8
      · split at h
        · cases ws with
          | nil =>
            exact stepCertM8Aux_hit r0 i p hlow hn1 hn2 n 0 [] _ wOut wsOut accOut j h hlt hmk hpM8
          | cons w1 ws1 =>
            dsimp only at h
            split at h
            · split at h
              · exact stepCertM8Aux_hit r0 i p hlow hn1 hn2 n (w1 >>> 21) ws1 acc wOut wsOut accOut j h hlt hmk hpM8
              · cases h
            · exact stepCertM8Aux_hit r0 i p hlow hn1 hn2 n w1 ws1 _ wOut wsOut accOut j h hlt hmk hpM8
        · split at h
          · split at h
            · exact stepCertM8Aux_hit r0 i p hlow hn1 hn2 n (w >>> 21) ws acc wOut wsOut accOut j h hlt hmk hpM8
            · cases h
          · exact stepCertM8Aux_hit r0 i p hlow hn1 hn2 n w ws _ wOut wsOut accOut j h hlt hmk hpM8

private theorem mem_extendCertM8_acc :
    ∀ (rs : List ℕ) (i w : ℕ) (ws acc out : List ℕ) (y : ℕ),
      extendCertM8 i rs w ws acc = some out → y ∈ acc → y ∈ out
  | [], _, _, _, acc, out, y, h, hy => by
    simp only [extendCertM8, Option.some.injEq] at h
    exact h ▸ hy
  | r0 :: rs, i, w, ws, acc, out, y, h, hy => by
    unfold extendCertM8 at h
    cases hs : stepCertM8Aux r0 i 11 w ws acc with
    | none => rw [hs] at h; cases h
    | some res =>
      rcases res with ⟨w1, ws1, acc1⟩
      rw [hs] at h
      exact mem_extendCertM8_acc rs (i + 1) w1 ws1 acc1 out y h
        (mem_stepCertM8Aux_acc r0 i 11 w ws acc w1 ws1 acc1 y hs hy)

private theorem sound_extendCertM8 (p : ℕ)
    (hlow : 100000000000000000 < p)
    (hn1 : NoneNested1 p) (hn2 : NoneNested2 p)
    (hm11 : (1594 : ℕ).testBit (p % 11) = true) :
    ∀ (rs : List ℕ) (i w : ℕ) (ws acc out : List ℕ),
      extendCertM8 i rs w ws acc = some out →
      (∃ r0 ∈ rs, r0 < M7 ∧ p % M7 = r0) →
      Goal p ∨ (∃ c ∈ out, c < M8 ∧ p % M8 = c)
  | [], _, _, _, _, _, _, ⟨_, hmem, _⟩ => nomatch hmem
  | r0 :: rs, i, w, ws, acc, out, h, ⟨r, hmem, hrlt, hpM7⟩ => by
    unfold extendCertM8 at h
    cases hs : stepCertM8Aux r0 i 11 w ws acc with
    | none => rw [hs] at h; cases h
    | some res =>
      rcases res with ⟨w1, ws1, acc1⟩
      rw [hs] at h
      cases hmem with
      | tail _ htl =>
        exact sound_extendCertM8 p hlow hn1 hn2 hm11 rs (i + 1) w1 ws1 acc1 out h ⟨r, htl, hrlt, hpM7⟩
      | head =>
        let j := (p / M7) % 11
        have hj : j < 11 := Nat.mod_lt _ (by decide)
        have hcand_lt : M7 * j + r0 < M8 := by
          have hj1 : j + 1 ≤ 11 := hj
          have hmul : M7 * (j + 1) ≤ M7 * 11 := Nat.mul_le_mul_left _ hj1
          rw [Nat.mul_add, Nat.mul_one] at hmul
          change M7 * j + r0 < M7 * 11
          omega
        have hp_decomp : p = (M7 * j + r0) + M8 * ((p / M7) / 11) := by
          have hd1 := Nat.div_add_mod p M7
          have hd2 := Nat.div_add_mod (p / M7) 11
          have hsub : M7 * (p / M7) = M7 * (11 * ((p / M7) / 11) + j) := by dsimp [j]; rw [hd2]
          calc
            p = M7 * (p / M7) + p % M7 := hd1.symm
            _ = M7 * (11 * ((p / M7) / 11) + j) + r0 := by rw [hsub, hpM7]
            _ = (M7 * j + r0) + M8 * ((p / M7) / 11) := by dsimp [M8]; rw [Nat.mul_add]; ring
        have hpM8 : p % M8 = M7 * j + r0 := by
          conv => lhs; rw [hp_decomp]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcand_lt]
        have hcand11 : (M7 * j + r0) % 11 = p % 11 := by
          rw [← hpM8, Nat.mod_mod_of_dvd p (by decide : 11 ∣ M8)]
        have hmk_cand : (1594 : ℕ).testBit ((M7 * j + r0) % 11) = true := by
          rw [hcand11]; exact hm11
        rcases stepCertM8Aux_hit r0 i p hlow hn1 hn2 11 w ws acc w1 ws1 acc1 j hs hj hmk_cand hpM8 with
          hg | hmem_step
        · exact Or.inl hg
        · exact Or.inr ⟨M7 * j + r0,
            mem_extendCertM8_acc rs (i + 1) w1 ws1 acc1 out _ h hmem_step, hcand_lt, hpM8⟩

private def m8Props (c : ℕ) : Bool :=
  (c % 25 == 1 || c % 25 == 6 || c % 25 == 21) &&
  (c % 49 == 1 || c % 49 == 8 || c % 49 == 36 || c % 49 == 43) &&
  (!(c % 49 == 36) || (c % 25 == 21 && c % 23 != 6)) &&
  (!(c % 49 == 8) || (c % 11 != 9)) &&
  (!(c % 49 == 43) || (c % 11 != 5)) &&
  (!(c % 25 == 6) || (c % 11 != 3 && c % 11 != 10 && c % 19 != 7 && c % 19 != 11)) &&
  (!(c % 25 == 21) || (c % 19 != 10 && c % 19 != 11)) &&
  (!(c % 23 == 4) || (c % 19 != 7 && c % 19 != 11)) &&
  (!(c % 23 == 6) || (c % 19 == 1 || c % 19 == 2))

private def checkM7M8Slice (m6rs m7ws m8ws : List ℕ) (targetLen : ℕ) : Bool :=
  match extendCertM7 0 m6rs 0 m7ws [] with
  | none => false
  | some m7rs =>
    match extendCertM8 0 m7rs 0 m8ws [] with
    | none => false
    | some m8rs => (m8rs.length == targetLen) && m8rs.all m8Props

private theorem sound_checkM7M8Slice {p : ℕ} (m6rs m7ws m8ws : List ℕ) (targetLen : ℕ)
    (hlow : 100000000000000000 < p)
    (hn1 : NoneNested1 p) (hn2 : NoneNested2 p)
    (hm31 : (1916651182 : ℕ).testBit (p % 31) = true)
    (hm11 : (1594 : ℕ).testBit (p % 11) = true)
    (hok : checkM7M8Slice m6rs m7ws m8ws targetLen = true)
    (hmem6 : p % M6 ∈ m6rs) :
    Goal p ∨ m8Props p = true := by
  unfold checkM7M8Slice at hok
  cases h7 : extendCertM7 0 m6rs 0 m7ws [] with
  | none => rw [h7] at hok; cases hok
  | some m7rs =>
    rw [h7] at hok
    dsimp only at hok
    cases h8 : extendCertM8 0 m7rs 0 m8ws [] with
    | none => rw [h8] at hok; cases hok
    | some m8rs =>
      rw [h8] at hok
      dsimp only at hok
      simp only [Bool.and_eq_true, List.all_eq_true] at hok
      have hex6 : ∃ r0 ∈ m6rs, r0 < M6 ∧ p % M6 = r0 :=
        ⟨p % M6, hmem6, Nat.mod_lt p (by decide), rfl⟩
      rcases sound_extendCertM7 p hlow hn1 hn2 hm31 m6rs 0 0 m7ws [] m7rs h7 hex6 with hg | hex7
      · exact Or.inl hg
      rcases sound_extendCertM8 p hlow hn1 hn2 hm11 m7rs 0 0 m8ws [] m8rs h8 hex7 with hg | ⟨c, hc, _, hpc⟩
      · exact Or.inl hg
      have hpc_props := hok.2 c hc
      have h25 : c % 25 = p % 25 := by rw [← hpc, Nat.mod_mod_of_dvd p (by decide : 25 ∣ M8)]
      have h49 : c % 49 = p % 49 := by rw [← hpc, Nat.mod_mod_of_dvd p (by decide : 49 ∣ M8)]
      have h11 : c % 11 = p % 11 := by rw [← hpc, Nat.mod_mod_of_dvd p (by decide : 11 ∣ M8)]
      have h19 : c % 19 = p % 19 := by rw [← hpc, Nat.mod_mod_of_dvd p (by decide : 19 ∣ M8)]
      have h23 : c % 23 = p % 23 := by rw [← hpc, Nat.mod_mod_of_dvd p (by decide : 23 ∣ M8)]
      unfold m8Props at hpc_props ⊢
      rw [h25, h49, h11, h19, h23] at hpc_props
      exact Or.inr hpc_props

private def m7Words0 : List ℕ := [0xd82c3a0c0ee282a880ac241783062101a05074181e0700e040982,0x1ea645e1318c506415136444e1117048408d11438470f13040300a,0x2684c7c1a1f46c7d9c2046c841d21a7887062247c6f961d05c7918,0x270589d2427684a0222825ca225296608f94242549520256849822,0x2b66cb09d2cc78b3862d290b5212d67cb7a22e068b91b2e6709ba3,0x32c94d18535218d5a435884d8a22ec04bca42f484bfa230408c1a5,0x3b62ceea43bc84f18c3cc28f3a53dc28dda437884e0a238820e289,0x44e49149145445162445a84f80d3f238fe8f3fc8501a240e40e926,0x4a6a12a0d4ba39308f4d641198a47e2d20a748e31250a426890ba5,0x5689d5d9758a61479352ea54c945365552274d84937114de4538a7,0x5e69d7e0259669669b59c716a9b5b675701e5c21971a75ca7d5916,0x6a025ac2a6c0ad94aa65c1598ab668199c2c62c9d8f88640257801,0x72a45cb11734b1b30b6d4b1b70c6e229bc8a6f4a9c12b690b1a788,0x1c5aa71ab5c992]
private def m7Words1 : List ℕ := [0x5660162a068ac1b96076b0009500aac052e018b00a13038a80f14,0xf4b0209d088ac231e08e18259f0a068291b0a6702d1b0b6a81097,0x1021841af10a7c451a1186c469c1286c4d1d0c40835aa0e6ac3a81,0x2282c8b2f1bc206f891e8bc5e851861862af138085781164bc401e,0x28248a19128844a32f22e3c8c3024240948d264387e8c20028840a,0x35424bbab2f458bf2c3065cc69831ca8ac312b4bcb2132dc50b815,0x3de44da0a36aa8deab3802ce22c39030e58a326a8cdab344b0d488,0x3e24cfcaa3f650fe95402ad032e410b0e8913aab0f2aa3ceb4f692,0x4a8292e0a4bac9340b464211989476c90b1842ec90c99444591597,0x51acd48a2524d14a9353ac94f945425537324ec493c114f245288c,0x5ce21561855ac95ba3570595d245768560225825d6225516814621,0x5e6c97aa65fc2d802460285830c5922568b25bc916fa15c88972b4,0x61e4588a4624858ba2630d18da5646c992b55d0d1750a5d695790a,0x6c245b11164c2993b2652d996376642d9d0c676e19e8a618498711,0x73ce9cfb26ce59b8176f461bdb26fa65a2b9698e1ab3a6aec9af92,0x1ca3872c21cb89]
private def m7Words2 : List ℕ := [0x64ec1c8a074c81e2600c9003a10188806b401e20080902ee80c32,0xa6482a910ac442c240b284103704c2c142405284170c05ed0188a,0xda8437330e2f439220e6d03b3b07e882034086ec253a096c826b5,0x1065c433b11a6047321308c4c960bce82fb20c25031950c8f03620,0x19ae46a3813c3c51be14ae057ba160345c3f172383e240fa844122,0x1ccf473c11d0e0793a1e7007a941ee545fba181006412194446591,0x24108911f24e68951c262e899401f05c811820700829921c586cbc,0x2e6e89bb8272089d43282e8a14029804a844230748dc223a788f06,0x2f2e0bd882f824c1ba30900aac02af14ad052bb08b0062c41cb4b8,0x38cdce60b39c90e7a133430cdb833a28d28a34d00d436356dcd88b,0x3c234f4bf3d438f70f3de84da8c36ce0dc0a372ece00a38300e1a6,0x3f644fe113fc90ffa14088902b8410ecea3e3aa88eb383b2ecf03a,0x42ef50c22432e10e3b446e9124044c511415452f0f83a3e300fc92,0x4d7091998469011f2347e5920a44848523a24905d25bb4248109a1,0x514ed271e49e1928a44a485299f4ae892c1a4b671313a4c701341d,0x534e14ebb548e952c04e4e939c04fa05402450285432250ee14482,0x55a255a3a56b0161245868564225161547425221949a4528854ca2,0x63c5d77125e045789160ac9648c598296a0a5aac9700b554e15608,0x6ae85ae226bad1af886c025930965cc9a208612618532619198a96,0x6d429b5b26da99bb0b6f091bca16fc31bfb470229c125692c9ab24,0x70849c31170e45c4a471485c7a2720d1c9a5736c9ceb5]
private def m7Words3 : List ℕ := [0x68941d98078c800a2004d0029301ac80794022540d20036840e33,0xf2c01f8c08428250a0ac2c2c2f04e8c14160549015a1060881897,0x14c4c5814164545cb110648429110c44442f0c640358d0e8383c0f,0x1d6bc7a02174185e2f17c7c619a18a6c631c19a6c699d1b0784e2f,0x2da40a08b29230a60a2a8288b882302496af1f8187f2f22a147401,0x36858de9738e60cd9433a54d81331a48c79132044ab0d2be38b18f,0x44a1914c93e404ff023ae6cee9d3c478f1863ce7cf61a3dc6cf79c,0x4ac852d8c4b9292f0a4be95330a4d29920084822507c7425210f85,0x54445522454a85388e4ea3d3b214f6893e4a4fe41438d4a62d2aa4,0x55a515795570815ca157c895fca5844d45a25192947a553e495091,0x5fa897f1a6006d809c59285672259e5d69255b26172235ca5973a4,0x61a89874a6200988a564605749b5de757a1e5ea197ba45f0857c9f,0x6a129a9086a625988566e199ca4674859fa268129a1a560e918421,0x70e59c4a77205dcd186c84db6296dc51b8156f29da4a469485a7a2]
private def m7Words4 : List ℕ := [0x4604132705e08001b00270041b01c74099e028180b270307c0e9a,0xfc34438e1163c4a900ba28348b0d69c388c0e82824a70a4202989,0x1d44475911762c618c18c28670a19ec84da716a485b91170443ea8,0x2a690aa2123e209009250c87c9720660823220d1887961c0c87412,0x2ca84b5222d6d0b725274309db427a289f2528a28a33229098a88b,0x2fc88bfb43044cc53231850c7152aec8acb52be48b0912c444b224,0x33260cd323488cd29634e90d42135a88d71736294bc202f284bd33,0x4025101953a848eb113ae44d922366d0da8836c24df3239690e621,0x45c7d199a46a6d1b1c47a6d219d49079248643459119745a60fb93,0x562295e8b58a31640a54c2153894d81937cb4e13142854b0053202,0x5d62977265ee2d7ca45f4857f8c6042981a559441690d5b6396f8f,0x64e4594a46548597a266695a192618358a8e6323d8d2163e899190,0x6da85b9226e65dbb256fa61a3936a251a9956b881aea16c4899311,0x70c71c69b72675cc1e73219cda473885ce9f74289b4a36d459b624,0x70669c29b]
private def m7Words5 : List ℕ := [0x44881325066141c86076901e2100c0404a40148407a20240809a5,0xc868331b0ce70371b0e8743c9e0f41825a40988428a20a8202a89,0x18628678b1a29c6b8c15e9c5c081722444811189c4a820ba9c2f9f,0x265349a271f8487f111fe4480a71b84071a81c834768e1e23c5d8a,0x2b43cadb02c840b60d26c60a1162889ca59723e4c93a9252509595,0x38e70e71b32854cdb133abcd39336250c21230c44c391312bcab0e,0x3febd004b3ac08f4813d8bcda9d37478dd8637abcdf9f38868e31b,0x4ca21330945e2d18af46e311d0a4842907af430210c893ee14fe86,0x542c954924e02938b24e6d93b374f82d420c50ae1438a49ec931b8,0x5c8d173bb562595d175886162b258f19461151a4547b9521394b38,0x5eeed7f185fec968325a4516a155aaf16ea05bc856fb35c4f571a2,0x624858ba2630d18d086362591b25d48d75965da9177215e6897a17,0x64cc99426656dd988b666919a21672319d34678299ebb6882988a4,0x6f131beb868a85a522696d1a73b6acc9ac356bc49b0116c245b1a4,0x1c6b871e21c80973101b4c06dc15b8c26e819bb42]
private def m7Words6 : List ℕ := [0x4c3c15cf05ae01c0d0082c060c01ae0078a02e280c40034d80eb7,0xdf0438380f70024400a04829110a6442ab90ad382e38042fc110e,0x15108551f15e68591c1005c4518117004b160bc5030150c2f0373d,0x1e6845fb8182086143195006a011b1104dc01407451c214a785306,0x20a90832121688863821eec6ca21b4e06e021baec72c01de047924,0x2a82c8da2238e08f0823e2493c0268909aa11f1007e85201088186,0x2e2fcb90e26e909c2127a309f3828028a0bb29028a4c029698a737,0x30c90c3a131888c6b8320ecab8f2b084ae4f2ba88af382c2ecb48d,0x33ef4d022342e0d23b35900d71436054d8bc2f300c09230644c211,0x3d700da3b37660de4038c8ce39639290e52139e88e81733480cda1,0x4054101d13a274ea423ac78eb863b290ed213b67cefa23c068f19c,0x42e910c21439410ea243cd110a5452c915b53e0c8fc123f444fd91,0x4b5412dd14bc0917114609d1ad046d452512498450912428450a91,0x53a1551545461953554e00538d24f1413cd14f80929014a7492aa7,0x5c24571115c89172a155f41585158849631158e4545d0519454d53,0x5d49175a15df4178225e6097a255fd5983015954165a259e956f92,0x67a499f916804583a5628158cd4634198e2463a8590d0644897452,0x6ae49ac916b445ae246ba85b0d06c489b1b46514194d16555d9ab2,0x7355db2536ce15b6866e155ba506eb45bb5870301a3bb69ec9a8b5,0x70d01c71272045c89173141ccd1]
private def m7Words7 : List ℕ := [0x596017bb06f001e050000800c3013000981029480dd0039440ed8,0x9290252109d4027a20a15c29bb0b700118604a9013210554015a2,0xd60436520dc9037a10e7403a220eb603b820f0ec221208c442391,0xf8e83ec010a4843911104445591176847d01214448d70c30031d6,0x1a8ec50ba14500560115b4857d9161685a5016b445b58170085cc3,0x1e9005e3a17b005fd618e0464521949065a119f4068221a3606982,0x21ee888321ba486f911c04471241c68473d01d08874d71d8ec79ba,0x252e89532258d49912268449a911f2487d911f84481d02094482d7,0x282e8a14029448a61129a44aa50230908ca123b408f2223ed0913b,0x31d60ad502b744ae582bc08afc32cce8b3c02e204b95226d449bd7,0x34f40d42235360d63b2f2e8bd402f914bf8530a18c38731940c6d1,0x38c90e3a139740e62239b5ce83b328e8cac033414d00634490d1a1,0x3bae8ef403c158f4013d348f5a43d884dc3a37300e09238644e211,0x45494fc3240049011140645055041744e8d03a488e9d83aa08eb3b,0x47d411fd1426c90ab5436490e9143c4510244428512d044c8913b4,0x5054542824b6052e524bc9d31d04c9453382468491b1146e451ca7,0x57345465451a194787529414ad15420d518454c153c814f54940d0,0x5a20569525a8916aa15b3416d225ba096f2555c495811562455c50,0x622898aa564a4974215d94176a25e2957f0560751820660c9164d6,0x64d699550657459f9268245a1116896584116124585a4618858850,0x6f445bd916fa91bf2170541a38169149a55969769a7d06a145a982,0x71141c4a27156dc60271a95cbd673e05d0526c889b2db6d095bc12,0x70691c221]
private def m7Words8 : List ℕ := [0x444414d005544014900b40035100f1c0548029700b85039500e86,0xde143a540ea183ba40f084230108f48275009f44290203e481091,0xfa8440d01048841ca10c944b12130444c910bb402f220bf283125,0x1a0084f0113f4850a414484535014e88544a1540855a516b583e24,0x22d406d121b8446e911be9c72501cb44620118b4863a71994066d1,0x231688e5023b449002266049a521f144861221c44879122364895a,0x2e6949bd0270889cca276089e2528d58a70129f48a8a42a4848bd9,0x30444c19131540c5d12c848b3112ce44b4a42d484b7502de88b84a,0x33448ce1133a44cfa434084d25034a88d33435294d8b22f0c8c012,0x3d55cd95136760da8236d0cdf4039004e4d239764e65a3a140ca35,0x40741022240b5d043b3ad00ef123c044f0913c764f24e3d140f4d1,0x4488514504528915584580916bb3e300fc923f644fe113fc90ffa1,0x46a451b11473391ed047d451fd7494c90b404315910014434911a4,0x49a4927914a04529244a6852bd04b0892cb44b8ed32324ccd51992,0x5421952cc5514154d14dc0537d24ed413bd14f1613d024f70d41c0,0x55b41575155f5d5d4058449621158a45644e517614b40531714d85,0x60aed64a459485675059e8968585a40969bb5b7016ed65ca057352,0x63e9190216494192a25dd0179855f2197da45f8858050602898158,0x64e4594d965569975065f45a19260f5d853b625018d12638458e91,0x6fc45bf9170291c12169605a65269d65a7da6a741aa516ae099311,0x71085c65071a89c75b72009c8a573759b3d06d089b4db6d895be12,0x1c20170b49c3a4]
private def m7Words9 : List ℕ := [0x64441a2406a841cd0074881db40014000d101ac80a9202e440c11,0xef443d0208e4824910944428d00a5440fa504ec814b505e481891,0x15c943e0510350410610b2c434c1134045511317037010df483b50,0x19484675019e8869021a6944f921424451111489052a1153405522,0x1b3506d061b8906ea11c34071221cc94798517d58630118f4864a4,0x2424891912484493272574096511f0088581219488727227408a51,0x3aa2cee8c37c20df8933608d7012f25cc7962ae509bdd27378a45f,0x46e891c4a47641218d4983910924464512113e638fb8f40241048d,0x513792d924ba452f114c09130a14cb8133224cf2935254623d1921,0x526814a21532894d4a53a9553944e6913a214f2893d4a4fa9543dd,0x5980966a55be0571245c685551755a955fa3580596124586856422,0x61f29892563899928b5d88976ca5de21780960a91832159289654a,0x69961abc06b8ddb10b65561960865a259ac067585842461285870c,0x71e49c89172445cace7375db28f6d961bb8d6f985bfe270039a58c,0x70f01c661]
private def m7Words10 : List ℕ := [0xb65c15c1059601bc0072501e3c0177c065802f000cdd037780e61,0x13560309e0c418331f0d668371c0eb8c3b400f67423c0099842916,0x212086f161ce5c629414b7453de16d7c3e820fd0c4340117844801,0x31e48c89132444ac0d2c238b28f2de40a18b29630960825a247e81,0x44b7d03924124505113b238ee8f3ce40f78d3762ce18c34820d289,0x51e854a2252e214c094d8053c0249a592b174c6651a14429750b5e,0x5a03d68a15ac896d105c435570b5609158a156c315d25588994724,0x626858c226389575255f4497e115fa457fa460085826060a89660e,0x6bc8daf966c291b12164e519920666859c226789583dd613798924,0x720a9cc2b73eb1b4226d609b6256fc05c0a470485a4226925da625,0x70e21c409]
private def m7Words11 : List ℕ := [0xb6ac10aa046b41492056441611060b0002c00830082a030ac0d8b,0x124b04b970c2b831ac0e6a83a940f6ac21ac08f7c29aa0ab742bde,0x19b0067dd1a3786961146a855ab15a04592c1720841aa116ac4716,0x2058484162225c70c11c560763a1db0077941e4f060df18560663a,0x2a70c8b9e230188e1f24268921c256e89640262747e3a1fb007f99,0x2ac20ab892bce8afc02c984b9d8276e89e4028384a3012a160a902,0x340e8d08d34d84d4e235438d70f2ea30bb58300e8c0c030cdcc60b,0x3c778f2613d890f6a136d84dc9237644de1138b5ce7ba3a100cb58,0x3fce8ffc040251023c4188106a13a688ea583aeecef3a3bf00f0dd,0x429850ca3434590e2443a8511224465d133b45ae8f9a23e960fbbb,0x45c7d1922466691b1c47ae91f4048675241e4921925a44988507c0,0x50e21440949ae927404a7852c014b6912e214c28931584c80932bb,0x53c2d502454285530c54f61383a4e3013b614fc913fa15088942d8,0x571855de257839600f58285632258f6145bb524e949c052a994c37,0x5a09168a15ab816b225af5d6d3b5c2e971405cf8555bb564e9598d,0x1659259a456711]

private def m8Words0 : List ℕ := [0x2e8d8180300a6180560a02106011428070140391c01e15810030066180360a0110600942804c2401c0c00f85003c300241400236001968018300121400a2a,0x6008030c801604e0b11b05a0802dc8014e200aa200508802908011e2009220042958224401184008d1c03d85020c300de140770c0330601a4280b01405c27,0x8a9384586c2321611c200842a04302c21e400fe200822484182c1e8200f7200738903b8401e2400dd1007010035c401b4400c71006510032ca819c6c0cf2d,0xc405862c802ee1617a200c04585b4ac2e216174200ba8e05902c2ce40156200ab8905782c29a161502009f90051c2c26a16138200980584cc8023e1612220,0xf41087ac803b6421de200ea90876080386421c6200dc9586f484380401c11c0d69006b84836a421a4210d390065de43372c19e210d09006308431e401907a,0x1322889682c4921624d121218589198446416235661130588802c422422142010a950860d84325a20b211071007fc84404401f1200faca87e4843c84e1e51b,0x17e158c00ec5b6242c36515bb38afc2c55c162a05f152138a946c550162960b14cac0a684c518a82900b13f058a04e04f01626a281358e09b8ac4e4162610b,0x1dc9d8ef0a073cc439f121c39c8e01a46ea72368271b48d8d48f06aab2345361a3168d25bc6988834d2a193938ca06c6328e31d1318b250c10e05f0502f91c,0x2128590a05c82c2e4171320f0590342c8202e4000b2018b8fd8ac7f4163fd171ff0e0fa42c7d82e3e20b1f28b8f505c7aa243dc0b1e5858f385c764383b52b,0x245089234508f62247e14240af11bc448e428469112360a11782c8c22e4520b22a8b910c2c88c2e4472a2251b112cb487a16440172158590b85c8424e4221b,0x26d89937c449c0804e2142688a13644498e224ca142669c130444988284af2b2580892cc5096c504b71c2550892b450936284a3112478a12492092e224855d,0x2a38614d830a721452a0c29685149030a4e145130c28b0514689ca363650c0c2878514404c9fc145060c2798613d8289ee384fa2b2730893a4509d8904f027,0x2dc0f16c478b4ec05a8122d58f166878b283c5820a2c50615e430af81457d122b58515cc30ac4185650a2ab06156428aa0185530a29f851500a8a866c5442d,0x32988193040c762063f1231a88189d68c5e206231030b8f181d6cc163c5fa1e2fa0f17d46cbcc8e5ea132f68f1761ccbb83c5ce572e89c175478b883c5cb7b,0x356019ab44cd600c6b13334f1b1a7cb4d44206a544353151a4d8cd362068b273460d9a3c40cfa20680553408999dc40cf4b866a1032e14197470cc05666410,0x37d011bf40cdd8066f00637a011b800cdc80c6e80236b811b680cdbc0c6cb03367831b412cda6046bf03361831b1104d8e046b70635c0d9aec08d7c066a902,0x39f961d0408e5c5873002399819cd0d4e6e0c722033919a9c9818e505872a0238b8e1c6818e3c0472103386831c4408e280670303382091c1c18e16046f606,0x3bc011d90d4ece0c7692c3b5811db80ceb40475d033af1a9d8418ec65874e023a8819d48d4eaa0c7572c3a1831d14b0e8e0474a033a59a9ce40ce742473d06,0x3d2161e40d4f260c7944b3ca961e5c08f3406787063c4209e24b0f160478e033c79a9dec18ef83677d2c3bf811e080cf066a770033b8899dd018eea667762c,0x3ef019f8818fcc047d5023ec019f6470fb80c7c7033e5831f3c08f7a047c0033e2031ecc18f6e047ba033dd891e9808f52067ad063cd811e780cf3e6a7a206,0x4110120940d0520c8140340a892060190343081c0240601203c0d0260c7fe414008120100d0100c7f5023fc019ff018ffa367ea063f5999fb808fe2067f213,0x42b01a15c4d0b40c85b3342e0c21780909a0c84f184288121500d08004843034238321246106c0c8381841d0120f40d07c3882c034180320c8610680482018,0x4500322886111e0c891184498122580d1060c885184438122280d0f20687d0643f8c2204090da0c86e414378c21c4090e806861064310da18c610ca0486803,0x46e81a384191a00c8d40246b81a361e51880c8c80246581a3321d174068bb7a45f0323080915e0c8b04b4598122d80d1460c8a4414538122a80d1320489c03,0x48f0124840d24a0c9261b489832450cd22e0491a0348d89a41c0d2160c90f0247f0124040d204389050647801a3d0191f0048e7064758123b80d1de248da02,0x4b9012578192be82962024b281a54c6d2ac04959034ae8325204d2960c94c334a78125480d27c0c942024a281a4c81926c049390349d0e24a00d2580c93002,0x4df21a6ada535c049b1034d921a6d419342049a4034d403265c193360499e034cf8926280931a06991064c00326100930e06974064bc0125ec0d2d40696e06,0x4f70127c40d3e4869f5064fb0da790093ce069e81c4f583275d0d3b40c9de024f081a734193a2049d4034ea89270c0d388869c7064e58126d819374049bd03,0x5210128c40946806a38065128128a00d4580ca1b0250f01a8881944696a0e0250881a8541942c36a030650219a81c0941406a0b134fc8127f00d3fa38a0006,0x53f832a004550604a86035388129d00d4f00ca79115338329a0454d604a6e0352e032980094c606a510352a8329640949004a4b0352609293c1947406a3e06,0x56209ab1c1959022ab30255b01aae81957622aa90655508aab40956006a9f035500e2a8c1954822aa702549032a4c4552c04a990354381aa2c1951822a8f02,0x59a442c90ed64e50b281c59595ac518962a24afd39575b4ab7c095c406ae60657388ab580d5b40cadb1156f012b280d59c0cacf11569012af90158004ac303,0x5d48baeb49d75c36b9f0b5d10bae8c4d7222eb990b5c405ae2c5d6f22eb810b5b805adcc5d6e838b772b5b505adb45d6b016b5b175a69cad2c9d69836b2f83,0x60888b0004580628c065d5fa0a2fdd797f822beb0b5f70bafbc497ba2ebe50b5e985af585d78e2ebc82a5e59b2f30b579e16bbe0b5e08baedc2d7742eba60b,0x63909b194458d028c571462f88b12c5189c70c531162108b1145186828c372861c0e30ecad87822c2b116170a30904584e28c134860c08b06c5181228c0c77,0x6630633242997014cbc2765e8db3003195c18cb10a65909b2a03195614c970c64d0532305192822c83116430a31e1218f84ec7d116400a31ac458d880c6e14,0x69a95b4e431a5818d2f0a68d86347829a3e24d150c68c05341c29a1e18cfb0a6818633c8319ea14ce53667316b3a4319d814ced2a66d85338c3199e14cd70c,0x6de8f36b079b5a36da2136d28f36a51db283cd9b736c49c363479b22aed837b6c38f35ec79ad23cd5f606b009358c79aa43cd4c1e69f1e351479a6214d321c,0x7290839649dc8826e4b107272ab8e841c7ab8e3410716883860adc3820e1f287100e385841c0820df7126ff0837b441bce20dea5a6ed88373c79b863cdca5b,0x76485bafcadd8616ec6287638e3ac82dd6aa2eab0b74f093a942dd2816e9761743333a382dd0416e710b7328839a111cd254e6c3673696b97841cc2c6e4f1b,0x79c1cbd0085e564ef2c1b79790bc844de5042f1b0b78f33bc282de004ef011b78205bc1d7ddeab0ef61377e85bbb02dde6a8ede5177224bb982ddb416edd38,0x7dd893e9485f392efa3217c715be4885f2a50f961c7c23c3e3085ef024f7f217b710bd95e9ed842f58217ada23d70a9ebe6cf602d7a910bd5a41e8c42f496c,0x417596080b30483c81a37c0dd120705503b3681e16c0489e0263700813807a3c00529ff6e0fef387ee15bf80edfc650fe41c]
private def m8Words1 : List ℕ := [0x178400c83c0661c0360d0108780883804a1a0260901484005c200341e01b0e00f06807c2401a1a00e090088400503c02a1c000080018780103800e1a00809,0x360781b4380b01005b0f02e07017c340c01204e0d027848141240a4100550f02b070108340861204608024878128380701e0390e01e0680f4240801002c09,0x4786824024126100960f04b8702103410a120863d04404022c3c1181c0790f03d0701f4340fc12081080380401cc3c0e81c0770d03c048194340cc1206908,0x658783303819e1a0d00905d8702f83417e120c2080628782c4201681e0b50e05c0682e42414c1a0a7090550402b43c15c1c09c0f04e87028034142120a408,0x818404183c20e1c0f40d07a8483e0201f61e0fc0e0738403a83c1d61c0ee0d077848370341ba120e008071878390381a41e0d30e06b06835c241b4100c808,0x9e0504f4382541412b0e0970684bc242641011e090908404902824a1c1280d0898704583422e1211a0808e878424202181e10d0e088068444241fe1a10009,0xb007058c342c8121653d0b38405a8282ae1015a0a0ad870578342be1214a0e0a6868538242a2101540a09f840508282861c1460d0a38484d43426c1213908,0xcc8706703433a121a0080c686863824322101940a0ca87060424308101870a0c407062c342ec141770e0bd0685ec242fc1016d080b80505c4382e81a17509,0xea078754383b01a1c30e0e306871c24394101cd0f0dc8406f03c37a1c1c00d0e08486bc34360121b3080db0786dc383441a1a3090d30406a43c3541c1980f,0x10601083c0c3f41e1fb0e0ff0687fc24404101ef080f90787cc383ec1a1f7090f2068794243d0101eb0f0f60707683c3b61c1de0d0ef8487882039c121d108,0x1208309086c48a042330211b0188dc4c4740c23b1f1140188a4704580c22d1f11801086c0c43e0c2201f1118108480842a062161210c8308687c4100c2091f,0x1428f8a20084e63e2760213c8189f4184d006269121360309b47c4e00425f02131018998184ce3e252061298f8958084b206247021250189381849e3e23d03,0x15b810ae80c57c0c2bf1f155030aac6c55c042b10314f818a804c5460c2a41f153810a500852e0629b0614e0f8a28185163e28e02148818a48705000628406,0x17a8f8bd8605c40c2e31f1720c0b98085d2062d80316c890b70185ba3e2de18170010b2c185983e2cd18167810b480c582062c5061630f8b1c60592042b518,0x18d898c781863e3e32018191010c340c6220c3121f1898c0c54086043030402183818c2c186183e2f71c17d030bec7c5f8302fe02180818bb4085e0062f406,0x1a8010d4c0c6ae0c3581f1a3030d1c7c6940434d031a7090ce40867806340061a08f8cbc186603e3313d199810cd80c64a0c3261b1938c0ca4086580631a03,0x1cc830e684470c0c3871f1c5010e340c6fa04380031c2030e146c6e40c3731f1bb010de40c6f4263651f1b4010dac0c6d83836f061ad018d78186be3e36202,0x1ed830f70447940c3cb111e7010f440c77e063c3061e2088f1c08766063b7061dc088eec087540c3ab111d7010ec40c7382239f021d1018e98187240439503,0x20505102c3881c2a4120c1ff9e900430808144050e2040a8fd8547f4183fd0a1ff070fac087dc063f2061f9888f84187c4223e5021f4018f50087ae063d81c,0x227861148288a61c456152208511083888a2a4490c21c0610ec288781c43f152158610b82885e1c432152108510883884a2a4290c20c06106c288381c41f15,0x24a0a9260409061c486152439692283091a144790c23e0511f4389002a46d0c2380511c4388e82a463152338611a8288d61c4590a22d071174548bc364610c,0x2659213303899e2a4ba2425d8712f8549807a4c2102579692c84096a484b60e25c8a92903894e2a4ab1025712126c549383649f1025112128c38920484910e,0x28407142c54a1e204fd1028012140438a082a4f31527b8813e8909f61c4e6102749213a8389da2a4db1526f881388909c61c4d124269071354549b2204c810,0x2a89e954c2ca8216544242a287152054a68485350e29c0a94f02ca561652e242978714c854a3a4851e0e2908a94886ca4a165151028c12146438a382a50724,0x2ca8a960090b021c584152c40595dc2caf44857b0e2bf0a95b054ae016573242ba07157c2cac4485630e2b30a955454ab21655c242ae87152c90a981c54f15,0x2e30b971c38b942a5cb2d2db8596e890b761c5be152d68a96c42cb68485b50e2d192169038b4e2a5a9492d585965c90b301c59b152cf8596382cb22485920e,0x30387182854c1c165f9152fe8598005cc021c5ef172f80717cc54bee165e50b2f40b97a438bd82a5d80e2ed8a977c2cbc42e5ce0b2e88b974838baa2a5c30b,0x3270b993c38c782e63d0e3200a99102cc60366330b31b0b98dc38c742a6250e3140a98b02cc5e2e61b0b30f0b987c38c442a6111530a8598605cc321c60617,0x3488a19f444d0028683203420e1a1c54ce6286762033d0a99ec44cce2866a203370a99bc44cba406611533108999450ca42a6531132b0a196480c8e2a64b0b,0x36a0a9afc44d84286c5203648a9ad080d702a6b91135e0a1aac50d5c406b215359889a7850d42406a515353089a4c54d28226971434d101a2480d1a2a68e11,0x390051c3028e1a5471015388969c5030e06187060a3850a9bdc30df4146fe153768a9bc430de8146e00c371851b9c54dd0366d60a36d0a9b7830d9a186d00a,0x3b7081d6454eba20760203a7901d4c54eaa7a757103a1861d1828e8e3874a1539c851cf454e82187300c399851cd048e6e2a7220a3930a9ca830e322a71d0c,0x3dd901ea054f52367ac103d7901e6c54f3e207a2203c8901e5454f3220787103c5101e3854ef43877d153c0881e1080ee02a774103bb901d9880ece2476a15,0x3fa8e1fe054ff8167eb153f7859fc880fbc167e1203f1091f9454fa82a7d80b3ed901f1c2cf94407ce153e81e9ef0b4f7e207c2203e1951f1854f682a7b810,0x4228aa1242d0701683b2041f8aa0a88105c2a82f1b41905a0845504a168282040a05a05c810362a81d4940590203c55026167fe1540045a0082d00a407f420,0x4468aa2386d122168941744205a21c5d1162a87a1543f05a2045d0d81686f174398aa188550cc16869174350e21642d0b82e8601542705a144810aa2a84120,0x46e08a37c5119e248d21546b05a3645d18a168c8174660aa2ec5517a7a8bf0b4610ba2bc2d1642e8b32a45b0aa2dcb514a2a8a90b4560ba2685d13c2a8a20b,0x4998a24d979276229271449788a47845242289134848b93a460452362890611483a024245121a26900114818a23cc451ec288e5144741423a4711d8568ed11,0x4d30626a42932a189980a4cc89263c31324149810a4c48625d4292fa1896c0c4b785258c452cc28957114ad0a2575212902894b774a808a4fc45284289455d,0x4fc1b27e4b53f8189ff0a5001527b8293ec189e20a4f5062764313b8149cf274e80da74c313ac149c10c4e20527144d376189be0a4d58526b07135e569b30c,0x54b2e2a287951caea91385403daa10794f03ca661e52e302974494c03ca5a1e5248f28ecf14843ca331e5138f28b96d4423ca101e5088da8184d4123ca0d47,0x5890e2c54ad61020af610578082bd0495be20ad91056e2d2b344157c20ac144561152b14d958c5aab71055d31aaa06d55620ab22754e89aa904154eaaa9310,0x5ca05ae5ca173038b86515c705adf02d6de24b760b5b285ada1856be16b62665a985ad082d67a16b406759605ac889d64636b260b594afac7c4161c20b1128,0x60d10b0248580e42bf22b5fb10afe4a17f438be8785f810af70497c642bd2215e610af3ce57a0f2bbb585de09af0c2d76416bb9545d585aeb8e173416b902b,0x63637b1bd118e054c733663a16b190858cedac688762bbd31788589442c4d44627153144d98a45ac442161c10b0edb185472c322160f0db084858504ec1313,0x6b8893564e5a8ed2d3c3969d13b4ec6da3c76d21286910e3494ad9de36cf92767209b3ad1d9ba94cd63866195b31ced99450ccb1c651093255958f0b2c803c,0x6e890370081b8224dc8466dba336e881b628cdb4206cf9e368881b2c8cd99206cd153674d9b3c5ad8f466c91035f919b0240d74276ba8db5e119af640d7062,0x71a2338dc81c4656e273b7151038ac71c3024e1f4671110383919c2240e08467059037e519bf840df3466fb10379d19bd440dd72b6ed9db77881bbe38dce46,0x74d85ba282dd1a2ee7d1773f153a04d9d045ae850b73a05b9dc5dcca2ee6d0b72e05b97c5dcc64ee641b72810396119c8836e47467251039389dc748ce3d20,0x77e15bbf445dd640ef0117798a3b7c81dc822ee71476a8bbb742dd9816ecf1775e8bbb142dd6816eb71775c0e3aecadd4e16eaa1775085ba905dd4a24e9317,0x7a3103d2c45e6e28f3a2079f88bcb845e6228f34207900a3c8c81e4e4ef281178b103c6c45e3c28f0c14787903c5045e0622f0614784903bd451df040ef91c,0x7a788bd4851eaa40f4314]
private def m8Words2 : List ℕ := [0x1e8181041805a040300301a0300d41404206025060130280a4080300c0190500e01007c0c01a0600e130088300481402a040001c0018300101400e0400a03,0x370101c40c0ea0c07605032030194140d00406b030360901680c0bc0c05f050310101341809c0a0510202a01810c0c088240470602402812c0806e0a03a02,0x5c0c02e80814c040a9030568302b8141360c09c0504f8102880c1462608f030498302501412e04086020448182287011a0c08e0503e0301f4141000408303,0x6e0c0378081c2060e506073028344481a80c0d50506b0c0360081b6060c7020650183381819e0a0d01805e8302f81417e300c1020620182c80c16c0c0b705,0x8c0c04680823a061090608502842c6021a041100307f81840c182080a105180838103c8181e60a0f41807b0103e40c1f4380e8030760303b4141dc300f002,0xa08585109028a1c148150a48284d03826e2a1380509c9e84ec2c27c481290b0961204b4382602a1310508f02847c60242041240309403044c4c22c0c11705,0xbd0705f4542fc0a16c150b68285c02c2e6481740e0b112058c382cc2a167050b5058554142ad301580b0ad920570382be2a14a240a58705385429e0a1520b,0xda870688903461c1a6150d38286a82c3321619c240ce870680543420a18c0e0c78a864014322921930b0cb12060c543080a1870b0c512062c382ec1617924,0xec8a8768143ba161e0170f087073c5c3a01c1d3150ea02875c2c3882a1c5050e405872c903981c1ba240dd8706f85437e0a1c20b0d68a86b814362161b424,0x1098588585c42e1c21a15102870820544120a20c0b1078b87ec2c3fc2e1ff0e1010a880c143e22a1f2050fa8587e05c3f21c1e6170f38707a8543d60a1ee0b,0x126870940544a20a23e1511f8289082c48a2e2460e1188588d05c46a1c2381511c8288985444e0a22a0b1168b88b8384382e21d0e1100a8884144481621005,0x1440709cc304ec142770e13d0a89ec144d22a26a051368609c0284e21c25f0a13007098c544c80a2653d1338609485c4a61c2561512b8289682c4921624c17,0x155060ab42855c1c2b115159028a80545420a2a40c153850aa03852c142970e14d0a8a6c1453c182890a145070a345451c0a2910c1400a8a0414508182870a,0x171028b94305d0142e90e16b850b60385b62a2dc0516f860b2c285981c2cf15168028b4c30584182c50a163070b24545940a2b50e15c0a8ae414578182bf0a,0x18f8a8c801461c2a30f051881e8c484062a483160e181080c149060c1c30915185028bdc545f00a2fb1017f120bfc385dc182f10a179070bd4545ec0a2e115,0x1ac080d101468e2034a241a5870d38546724833a0e19e8a8cf8146822032f10199120ccc3866c2a337051928a8c98146522032c24196870c60406364831c0e,0x1be880e00907021c384151c2828dc8546e60a376101bc920de8386ca20368241b4870db0546da0a35b151ae028d7c406c4483630e1a8120d44386a82a35505,0x1dc818ee8e874e063a8641d5830eb02475a303af021ce0c0e7808742063a2121d2830e98247280c395091cb0c0e600873606387021c5018e381871e1239018,0x1f1818f904c7ce0c3e8091e9810f580c7b40c3db091ee0c0f2418794123cb181e6810f400c77e063c0341e1830f102478a303c7021d9030ecc24768303b602,0x20c8310682483a0440b0220701903c4c8240c413091ff8310002480604406031fa818fd8d07f20c3fa091fe810fa80c7dc0c3ef091f80c0fc8087bc303e002,0x22601113c0c8a60c454092208111100c88a24448062248490dc188701243b0221f0190b40c85cf2431062190490d408844064233121303109c248540441503,0x242019214d09100c489092460111e0248f60447e0323f9d1208188dac8470062388491d0088ee064630223301919c488d40c46b0922c831168248ba0446003,0x2670112e90c97a0c4be092608113100c95e064b0342598312d02496e044a4032540312a4249580449a0224e8192784c9420c4a2092480192501892a1249802,0x2830313c40c9ea0c4f60927c8113a00c9d2244ec062768493c0089b60c4dc0926f8113880c9c6864d103269219354189ac124d90226301931cc49940c4cb09,0x29e0114a818a561252e022988194c8d0a3a04520032909d149018a4a125120628984945808a320651a6428401942448a180c50d092880113f0249fe0450203,0x2b78495c100ae404561062b104959408ad006554022ab81956c18ab812549312a603153424aa0045530329f83150024a86045460329a0194d44ca700c53909,0x2d28116a00cb2c0c597092cd0116740cb3c6858c032c69d164018b2212594022c08116100cb100c589092bb8315e024af60457e032bf9895a80cad62656e06,0x2ee8117800cbc2265cf022e901974cd0bac0c5d7092e10117140cb8cc85c9062e50496e018b72125bc022df81970048b5c065b2062d98496d808b420c5a209,0x30c849810b0c0c046090330518983418c1c125f9062fd0497ecb0bfa04600033008997b824be2045f4032fa9897e018bc8045e7032f58317b024bb20c5da09,0x3229a98c40cc646a6350631b0498dcb0c7204625093131618a008c560662c123178318680cc366a61e0630f849880b0c440460f2c3088118500cc2a6a61806,0x3338119a80ccd62466e0633784997418cbc12661023320199440ccaa0c6560932c81191c08c940664b3532703193c24ca05863d0631f0498fcb0c820464403,0x359879a7c20d441e6a60d353849a4c08d2c066971334d031a6c24d101268b02347019a4818cfa0667e34340831a0824d0a046740233b8199e0e8cf60c67c09,0x372891ba034dd2126d70d36c049b6c20dbc1e6cc0d366849b4020da61e6d42a360079b1034d8a126c80835b041ae43cd74266bd0d35f049ab034d5a126b008,0x38d079c7834e3e1270c0d386849c4020e261e71413380869c0824e0a107080f37b879be0d0df61a6fc0937f841bac24ddc106f10f3791d1bd434dc2106e40f,0x3b11d1d3c3cea61a754093ab841d0c24e8c107490f3a5091d3434e701e73c0d39e849d0020e5e107320f39b069cdc24e481a72509394041cac3ce589c71708,0x3ca849e6020f0a92787083c5079e3834f1e1277b083bf079e0834f06127710d3b9049dd420ef01e764083b3879da0d0ed61a76c093ad069d6c24ebc107610f,0x3e5069f2c24f9c107d10f3de869ef824f82107c40f3d9879ed0d0f6e1a7b8093dd841ea020f561e7ac123d7869ec024f3c1a79f093d1041e943cf201e7940d,0x40006a00425008108070f404151fcc20fec1e7f7313fd069fec24fd01a7e9093f6041fbc3cfe09c7de0f3f1069f8c24fcc107d4083eb879f604cfb61a7dc09,0x42387a120e906a1e8390d41d04a0f4210581082f0f4180920cc35068128220d41184a098210521e8150840c07a0703503a1280a0d40584a038210221e8124e,0x43e06a1f4251001086e0843887a1c84d0ea1a876094310421943d0d21a86a0942b0421643d0ba1a85e0942687a138d10a21a8520942a842100350821284408,0x45704a2c4211681e8b54e45c06a28c3d14e1a8a809455842268351361289e0845087a2383d11e688920d44984a25821106108860f44389222835116128780f,0x47b87a394351cc128e90847607a3b4a91b61e8dc3146f86a380251c6108d00d46884a350211ae1e8c60f46506a32c2519c108bb0f45e18a2fc35180128c308,0x49806a4c4252386891f0d49004a48c2124c1e9120848a87a458e92321a91a0948386a420252161090e0f47e87a3f8492021a902094828423c0351e2128f408,0x4af8425883d2c69c9660d4b384a554352ac12959084ae07a5283d2962694e0d4a784a5482127a1a93e094a08425103d2661e9370d49c04a4ec212521092c0f,0x4d307a6a83532a1e9990d4cd04a6742131a1a98e094c88426503d300109830f4c386a620252ec1a977094bd0425f43d2fc68969084b607a5b4e92e01a97109,0x4ee04277c2939c109d10f4ea86a75825386109c60f4e395272835396129b6314dc86a6e82537a109c00f4d607a6b44d3601a9b1094d92026d021340129a308,0x5070428442942a1aa160950184a8182141214a0a3450686a7e4213f814a000d50084a7bc353e0129f3084fb0527dc493c4109e50a4f486a7a8253b01a9d909,0x523852920a94961aa4c095278428e83547612a3e08520852908c545e14a304e51986a8d02546e10a26085148528b43545c12a1b0d50e04a87c2144414a2313,0x54718aa44354f89ca7f0d54004aa0c2150c1ea720d53984a9d8214f21ea7a1353407a9b0354da12a700852d84a978214c21ea650d52807a950354aa12a5808,0x56284ab20215661aab40955b842ae83d57624aa90f55686aab82556210a9d09550042a8c3d54e1aa930f54a152a5c3553012a998c54d842a1c2551410a8d0f,0x57b84abe8095fa06aec03578032bc4255e47aaf40257081ab88c55ca0cae609574812b500d5b00cad90956e012b280959a06ace13568832b48255801eac40d,0x596032cb42566004b330359081ac88d164a0cb2609594812c600963606b1c3a58f832c802561a0cb0e09588812c500d60004b0303582092c1c1961012af606,0x5ba81ad8c0d6c862b67065b404adac096b006b5c065ae84ad800969e04b52035ab032d5c2568468b45065a304ad240969806b380259d81acf0e967e0cb4009,0x5d4812eb00d75a68b9c025cf81ae8c1974812b8f125c9032e4c2572c04b99035c2812e200d7180cb8d095bd832df0256fe04b82035c198adb8196de12b7202,0x5f1012f940d7a204bd4035ea9a2f60197b212bc7065e404af2c0979c06bcf3a5dd84aef80978206bc2125e2832ec04d7660cbb4095db812ee80d74a0cba609,0x60c9a30701983a12c083a6058330302581a30c0f0260901b0001980212c040260381afd00d7f00cbf9095fe012f9c257d404bed035f709afc4197bc0cbdf09,0x62001310c0d88e0cc48096248c30d41986c12c371861c8130f00d87a26c29096150c30b00985e06c330660f01b0881984612c241861301304c6182a04c1803,0xc6d036388331c8258e630c7502630033184258c430c640263381b1a0498ac06c5a0662d84b170618bc04c4a096258c3134098a006c5406]
private def m8Words3 : List ℕ := [0x238281282c0721603c170201381041405e0a0320b01a8b80d84c042160241701482805c5c0380a01f0b0058280382c0222e0121c00a9580005c00a0a0080b,0x490b825c1410c0a0890b0460b8234480f62e080050418581bc140e416075170318281982c0d22e05a1702d950179140be0a0620b0270281442c0a82e04217,0x7d0983b4141e0280de140709c0398141aa0a0d8140638a0328a0196380ce2b0678282f814182280b70505d0a0299201560a0ae1404f02828450148ba08f0b,0x9c8284e86027804129180958104b80c25e381320609982848050246bc1280508a0a0461082380a10b050870a03f45020090104270828283cc141e8800f614,0xba82858c182c80a165180b38105a80c2ac04159030ae830578142be3014b060a60285346029e04152030a98984fc1428030142020a2818524182680613806,0xce8306781433e301a1020c60306341431c30190020c98186504830406186060c38286206031404176050bb8c05e4082f806180060b58c05b4082e00617406,0xf009078c1839c061d2060e98287580838a041c8030e603073414372041bc030e00307041435e0c1b0050d98106d80c3480c1a5050d30c06a0083560619903,0x10b03085c14434042050510401082c0c4182620f060fe0307f41440004203030f78107c80c3e6381f6060fb828794183cc0a1e9020f6018764143b8041df03,0x12d830970144900424b031278309401447c0c23f051210109140c462042340311c0308e41444c0c227051150108b40c45c2621c0210f81888c184480a21203,0x144810a300c51a38290061488289fc185000a283021430189d00c4f00c2790513e0109a0144d60426e031378909c8184ba0626106131028994084a80425703,0x161010b140c58c242c906165028ad50c5700c2b90515e010afc0c556042ae03157a18ac8185660a29f02151018a8d0c54c0c2a70514a810a600c5380c29d05,0x17b818bec185f80a2ff02176810bc00c5e2262f40617a828b880c5c6862e606173828ba8085b0062d91c16e030b74145c0042cb06166028b3c085a4062d343,0x19e028cfc086840632e02198818cc84866a0c33605192030c94146500432b0318d018c781863e0a32202187018c48186260a31602182018c20186120a30c02,0x1c0010e0c0c6e00c371051ba010ddc0c6ca06369061b5028db4086b80435f031b1830d901469e063501c1a9830d50146ae04346021a4818d341869c0a33b06,0x1da898ee0187720a3ba401de010e9c0c7560c3ac051d7810e7808742063a5061d3028e44707280c395051cc010e6c0c70e0438a031c7030e3c146f80c37d05,0x1fb828fe8087fa063ea061f5828fb8087e2063e0031f2030f94147d0043d5061eb028f64087b8063c8031e6030f34147a0043bf061e0028f0c0878c063b403,0x2158990b81885e0a4320221a819080188420a424022138190a07082e0441a0320f03107c148142440d0620702904408828064000220181901c188100a3f606,0x2349611ac088ae064583522d831170148ba5845f022268111400c8a26a4540622a829158b08860c4440522296111c088940644b1221b0290e4088780644006,0x24a819258d49065848502244019224d49180c48d0523d0311ec148f85847e022408192084c8da0c46e052379611c4088e80647535231819190d48ce0c46805,0x26002930c08962064b23525a8312d81496e584b9022520312941494c584a8022558192b0d49320649a3524e8312781493e584a10224703123c149205849202,0x2798193dc189f00a4fb022730293a4089d8064ed13278031374189bc0a4e102272019340089a6064d41c26b8313601498c0c4c7052650113340c976064bf06,0x2a214151470a90565335129c0294ec2ca52165310529002948c2ca4e245140228b81946048a360c51c0528503142c14a1c045110327e0113fc0ca060c50405,0x2c98596082cb0abe589272c50295e014af61657e582bf8995a82cae2a8572052b082958924ac816567512aa8295602cab67055c852a78295482ca7c0a5410b,0x2f682976130bb80a5df212e682974084ba8985c4612e48297302cb700a5bb0b2df3316b014b5e165b3522d126169814b5216596052cc8596719cb3a8459005,0x31b4698964cc520a62c2130d909878a0c3e386222b31182984814c2a426187830282982084c18245fb8f2ff82980884bdc0a5f1212fa1c979484bd0da5e952,0x34e099a2928d1e0a67e053423819c814cf070679853349d99b0a0cda386702b33882998014ca80a6572132d1c991884c9a4e64e0532082991084c600a63321,0x384029bdc14dfc246f105370029b9994db6a46df05365261b3814da2786d459360221b04a8d888a6c5053643e9ae908d7c0a6ad05353139a9c14d2a0a69847,0x3c0829e102cee20a777393b5139dac14ebc0a74e833a9c41d6014e8676746283a38e1d28ace960a73a05396829ccd88e68247270538e1c9c8414e22a471505,0x3e7829ef414f80167c3173d90b9ed89cf6e0a7ba0b3d4059eac5cf58267b0053cf829e882cf4a2e7910b3ca0b9e6414f0e0a78a0b3c68b9df05cefa387802b,0x40805a04c5cffe168021740189201c14fec0a7f90b3fe0b9fa02cfd62e7f0053ef8b9f8148fc80a7e70b3ea229f5414fb0167db173ee151f1c2cf942e7cb4c,0x42b14215c710b45685b0542f0a2134510aa0a843054230a20dc150742883d48415bba0b1490600a8331440f82a0885104aba8264c40a02a05c2d0342e80d05,0x4610a22bd091660a8b6144528a22b4151364e89c0544f8a22892111a288911344a82a259011080a8871443f02a204510da7086e8543902a1d4510c20a86414,0x47f82a4083120a148f30547b0623e4291f4848e50c4740523b4151b64e8dc0546f862388291a0148d11346a82a360311880a8c70c4650522e979176988bf05,0x49e8524f8492840a9450c49a0624dc292780a92b054970624c42923e0a9220c49285249949222189140a48aa62464152101890b0a48615243d152200a8fb4c,0x4cf82a6284931a3c98e054ca30261c793100a9761e4bb82a5b1312de3c970054b99e2588152ca189680a4aa15a554152b01895b0a4ae0e2520152961894e0a,0x4fa2da7d5093ce3c9e8054eb82a78479398269cf1e4e802a74d1d38ae69c91e4e502a6dc793700a9bb574df1c26fe1535af69b11e4d902a6947934c0a99e1e,0x5249429287149a56a4e0551e82a9004146c0aa391051282a8a04145824a1f055110828381542220a145a5028828254941a0a9f91e4fd02a805313da3c9ee05,0x549222a4ca952c8aa970554d082a2041516c6a8c4254802a9f0415064ea840553902a9d4414f0aaa7913533ae29b0154de20a5b0552f082950154ae20a4610,0x57605abbca15e038af32b57a02ab89d55c60aae60b574a8ab502d5b80aacb0556705ab4849580c2ac50556405aad01556e16aba6655402aaac2d5440aaa50b,0x5a410ad2de167216b3c6759ea12d04156600ab330b59105ac957d6524eb2a0558c02ac6c2d63cb0b1f13588aa2c481562a16b000558185ac18e15f40aafd0b,0x5c810ae4db172884b98055c382ae288571a72b79215c013ae04156de0ab72215bb09ada4156d842b5c055af90ad38856a250b521c5aa95ad5815688eab4505,0x5fe02afac157dc78bf1595ee02af7c857c624bd6055ec90af208579672bd0055de10aefdb57880abb3055db10ae951174c54ba9455d502aeb48573842ba405,0x63f82b1b8158ce4ec680562b02b1651d8ba26c4b4a62802b110e18920ac353b61c1430e47187856c3d05615bab0b01584a0ac140560d893038157fa0ac0365,0x6738e33a8ad9d60acee3b66cbab368159a6c4cd41266c02b31c1597872cc10565a82b2901595472c9d2764f02b2441590288c822a642a2b21815912fac7b42,0x6a082b51051a6628d365d69d82b49d79a580ad2f1468e21348015a4628d121468d02b4209da120ad0c14687a433e8519fc26d0205681a033c4159e828ce628,0x6cc82b67031b1618d8e0a6c982b60815b0a18d880a6ba8a35f415ad038d6b2b6b602b5bc51ae450d5e146b2bab59815aa80ad57146a402b52c51a9c90d3c77,0x6ec05377415bc018dcb276e602b73c31ba414dc00a6e089b71415b9018db70c6dd0536fc15b5656dac056d78636c829b6638d9f056d106369429b2814d9512,0x71aadb8d909c503ce290570c02b88879c1e0ae120c70a85381029c120ae0c0c6fc0637ec29bf854dff4570002b7bc15be418df50a6f182b79831bd214dea42,0x74aabba60e1d0ef6e8b1e74602b9fc79d000ae781e73c82b99c79cd00ae6e6073789398479cc40ae501e72882b92479c940ae4d3c71d0f38ec15c5c3ce2f05,0x773083b5441db0b4edd05764883b4415d7a88ebe2a760a2bb0815d8a20eb31075b31badd09d760aea71075713babc15d3c3ce9f0575123ba984dd223ce9205,0x7a002bcac15e5c20f315579909bc8171e4a0af281078c02bc6c41e1420f0d287870e3c44ade240af007578082bc1041df40aefd1077482bbb041de024ee305,0x7b88e3dd019eea0af63067b202bd9c09ed406f58037ae033d7415ec004f4c057a7813d480dea624f56067a081bd1419e8c0af490279b1ebce009e7606f3f06,0x7db01be9009f4e06fab067d602be680df3c0cf9f057d1013e3c09f2406f96067cb82be140df120cf8a057c6813de015ef604f7e037bf89be0819eda04f7003,0x7f3033f9c15fd404fed037ee01bf7471fc00cfe1057f2013f4015fa604fd6037ed033f2019f920afcc027e781bef019f7a0afc0027e181bebc19f600afb302,0x7f981bfdc19ff00affb02]
private def m8Words4 : List ℕ := [0x200e00b80c05e86032010199700d09806c040210301109009404052040180200d8180710c03e0200b430070080480802a0600201001b48018080120600a43,0x391981d4080f006063010338101a80c0d6380590302e808178b80be4c061020278101480c0a65e0560102100810c6c08c04049030252180e0040780403f03,0x610182c80416c040b90305d09029408150060ac0104d80827c081440608f010498102580c10a020864b0448102300c0f23607c0203f81820c040dc2607101,0x7b0883dc981f2040fc030738103a80c1d65e0ee010778883780c1c4020e311073010344441a8040d70306d8083180c194020cb110670102ec04178220bf02,0x950104b40c262021321108f80848044242801230209301849c4c226221160208c818474042100610c01086888440081fe04102030818e04180420e220f501,0xb9818584082c806168010b4a58554082b006159370ae0085750429806150010a88d85500827e66142020a28185184c292021360209c8184e8dc27a0213e11,0xe01a86bc0c360381b3010db8106880c3465e1a6010d5010664083380619d120d000863c0432604196030c10106140c31202176020bc8185f4042d80217002,0xf217879c043d2581eb020f7018768083ba061de120f080878cb03a0021d22c0ea01075c0c3b06a1c3020e301871cd4394021cc2c0dc0086e8b0378041bf03,0x11096088c08422042140310a898860044326621a2c103818820d44160220d2c1078107e8043f8581fe02100818808d43de5c1f0260f90107d40c3ec6a1f901,0x12b80896c084940424d031288088fc0448604246031198188d0d446e022384b11c9608ec0844e06228351158088b10445a5822f0210d818870d443e022201b,0x14e018a280c5162628e01147998a48084fe04282031430089d4044f20427c0313e8e09a0084d60626f011381709c4984ba0226102132018994bc4a60625412,0x176008bb4b85dc4c2f453171178b94045b6c02dc1216f808b3804590022b60115d1e0af958557022b201150808a890454a042a8031549b8a540452c3629902,0x1a9808d5c4068802348101a5a20d30a8676b633c3719f808cb80466060328011948d8c691c63c26321011869f8c400462ee6302571829c0c24045f0022ff4f,0x1d8080e78407429e3a5011c88e0e50047302039b281c3880e2d4c71c0238f2e1c8130df004700203842f1b9890dd8046f420365011b4880d6d686be0236310,0x1fa058fdd987f6023ef011f9858f78047c4163e6561e99b8f58047b4203dd631e5008f2c6c79c203bf551e0098f0c0478e203b2011db080ee5707747e3ac01,0x22380912c2c86c0243a0b21ea790b0a085a384300121a059080b88424c4230b21328909d4c854024152f20c0090702c8161640f122090090040480a1640861,0x24c1092119c90a6e488012460591e4c08f61648201236af91c4048e4364750b231859199608ce2646a0122c8091742c8c27e44c0b227a8914c048aa9244338,0x26f80938c849a4424d65626c80931404992424cc442669512fc04986424af6c2581b92cc0496e424a4302531092a4e495a0249c0124e8d9280849211a49401,0x29900947c84a449e5238e29300944870a2a025192128e14142084a16f050c53287809440b8a224c4ff12281009418849e2024f5212739c93ac049de424db6d,0x2cf9f9635c0b2202581382c28095d4a0aec38579012be9d95a898ae0a6573012ba17158404ad25e558122ad80952804a80ca5440129c0094acf0a5cb252f56,0x3070097e4e4bfa025f1012f934979ce4bd6025ed302ed00976c6cb9a025d4442ea95170cdcb8c025b7302e00096bc04b60365a1472d28996a004b2e0259e4a,0x3308b999404ca8026580b32d8b992004c981664f173211f991404c61106340131b41989c04c567662e283178e18794cc42026222e31193184188c222461401,0x352859aa05cd26166961734d009a2404d1a16690173488e19fc5cd00a668301342171a1498d0e166750b33c0b99e4bccf802667173340919ac04cde1665e0b,0x370859b905cdca546e80136b809b6c2cdbc2e6cc17368009b48c0da8166bf013600d9b0c2cd8c2e6b41735a899ae004d78166ab0b3570b9abcfcd64026a101,0x391889c9850e52ee7185d38cab1c7004e3a2272014386809c3844e22287145e380809c0844e0a287093737d809bf044dfa606ff14375889bb850de2906f501,0x3b59c1d693cebc0275f113b10a1d3844ea228754283aa8e1d6004e88a6747013a4089d2498e96287391439e979d0004e822272d14398241cd004e6a2272201,0x3d8009e7030f3e147a01c3d1809e4828f265e796013cd061e1c04f1022789403c58a1e3c4cef42877e3f3c0809e0844ee002771113ba0a1d9004eca2276814,0x3f6851fc404fbc187e10a3f11b9f9404fa8027d6303ec061f6c28f8e187ca0a3e7009f3c6cf78027c00c3e1851f104cf64147b33f3db009ee830f52187ac0a,0x41d0120f40d05a188300a4188920d00503e1482301413862058310321481d0140506203429022028000140206201c29010ac7f30a3fa151fdc04ff6187ea0c,0x43117a194050cc3e86718434812158610b00485b0342e09217c050c03e84e014278fa140610a404855034208121100d090028491f4250c20d80506e3e83818,0x45080a2887d11a048900344a00a2547d12c30883014420fa2146110e0488a0343c81a1e8710fa0287e1f43f8c2204090d80286d1f4370c21c0090e60686103,0x46b97a3140d18c248c9014650fa334091723e8bc0245f81a30c0515c068b2014598fa2d0f516c048a40345400a2a46d154308ac0244c0c22680913a0689e13,0x48801a3f0051fa369000248181a3c40d1e4268f50147b0fa3e4091ce028e81f4758123b80d1de388da0246e81a384051c43e8e32646780a3407d1a6048d603,0x49f80a50045286049460349900a4cc4526c049390349480a4a84525a049300348e01247c0d246029241148900a44c4522c049190348d0e2424052143e90d02,0x4c30fa624092e806978014bc8fa5f0092d40696e014b788a5c0992e404960024b181a590bd2ce02968114aa01255c0d2b60295c114a501a5380529e2295202,0x4df00a6fc6d358029ad1f4d80126cc0d368269a2024d281a69871352029aa1f4ca8126600d3325e99c014ce8fa62c053183e98f024c901a64c493020698501,0x4f68127c00d3e2249f4014fa8fa78c053c83e9e7024f501a75c0d3b6029dc1b4ef812734093a0069d1134ea00a7547d3823e9c4024e381a72c0536e049ba03,0x51b8728949144c1ca290151685a8647d43804a1f0351180a8380d41e38a12015098fa858094064ca050250401a8300541a3e9fa014fd8fa7f80940206a022f,0x5359229b0394de02a5d0153085a990914ca1ca510b52a122954394b002a470152498292c2d49c48a4f0e51d05a8f49147c1ca41015210da8bc0546616a3624,0x54e85aa80915421caa40154980aa50b952a4ca970b54d122a6c3951048a890e54600aa402d4fe16a8224541872a18054e248a720e53a80a9e42d4cc7aa680b,0x5730bab9c395aa2ead60e56c80ab742d59260acb0b5670bab3c395a402abe4956005ab0c915881cac70155a05aadc915701cabb0155500aab82d56248ab20e,0x58b072c640563a16b201758605ac3c5d6201cb130158a172c549960202b050b5840bac24395ee2eaf80e57d80abfc2d5d402aee0b5788babc8395be02ae30b,0x5ad072d74056c218b4f015a80dad4c2d6ac2eb570e5a20bad143969002b4c0b59b80acec2d67c2eb3f0e5968bacb83966202b350b59185ac985d64e1cb2a01,0x5d1052e8c3972418b950a5cb072e640570a18b880a5c4872e30056f602b7f0c5c1052e0c396dc18b710a5b9072dd4056c802b663d5b4062dac296d81cb590a,0x5ea062f5c297b01cbdb015e3052f1c3979402bcc305e7062ef43178014bc10e5e200af146d76402bb60c5dc852ee83974a18ba80a5d4872eb00573602b9f0c,0x60a883060918321cc1c0160407302c0581e20c12245ff083004918041cc05015f980afdc417f448bfb0e5f4852fa8397da02bf10c5ee00af80317c614be40e,0x62d0731740589802c50106299231503987e20c4224621873118058907ac360161d0830f49187c1cc2b246160730bc0586620c1f2461007308c0584836c2710,0x6500632383192214c921364b02b2141591018c8b0a63b9231e0398f602c7f106359731b0998dc20c71246390731d4058c01cc63016338831a8918ac20c5924,0x66d853380159c618ccf056690633542998a8acc6056648633302999a54cb80c65d8533001595e14cb04265a02b2dc319460aca60c654853260299384ec9d05,0x69c0f34e415a4e3cd28056908f348815a2214d121c68a95b45815a3218d090568606343c299f618cfe0a67f89340c159e40acf50c67c053390319ce14cec05,0x6c90f364c15b023cd82056b9a3b5dc4daf43cd7b056b48f35a815ae0e6d5e386b10f358c15accaed52056ac3db57079aa03cd510569f0f34fc15a68c0d3512,0x6f702b7c441be850df51c6f402b7ac41bac0add9106e609374015ba620dc2106e502b6e415b7820dbf5a6d682b6c041b483cda5056ca2db65509b303cd9905,0x71f82b9082dc5e20e32447199538d915c6e0ae25057140838ad8dc5884e182770c82b87041c1aaae0e1370902b85441c0820e075c70602b7dc41bfe0aded2b,0x74902ba542dd0c70e8b0574705b9f42dd0a0ae701c73995b9d015cee16e7a2873305b9a545cdc0ae5c0572f85b94849cac0ae590b72282b9202dc96c2e3a66,0x77602bbbcedde450ef31c77302bb5c15db416ec90b76882baf509d820aec40b763b3bacc2dd760aea92775502bab42dd60bee9e5874f89ba8c15d4c16e9154,0x7ad82bd8595e9e0af413c7a22cbd2415e70faf3b4479e153cfd15e800af2e0579aa13ca015e2c4ef170578609bc4015e268eeff05782a53be015dfc70eeb2b,0x1fb872fe1057e802bf689df9c0afba2b7dd82bef8edf8250fc21c7da82be9049f500afae627d102be4415f2e72f85057bc02bdb849ee40af6c05]
private def m8Words5 : List ℕ := [0x208080b04c05e02030090198400d83c044100250f0133400a404054120180100c848069240381001f0f00600803424020100130f0010780180400e1200a08,0x3a0401dc3c0f024063080330781a8040d6120590102d048174200c01e04e0f02900814c240ac100430f02227011c0409012049300258400dc240741003d0f,0x530482a4201581e09a0f04f00827c241441008f090490402543c132020840f0429d0220041121208a260460401e8200fa1e07e2f040808208240e00207109,0x6f07837da01c4020e3090730403443c1a51c0d50106b04836420190100cb0f06780834024178020bd0906004030c3c188240b20f05b0082dc24174100a501,0x8b01845c4c2340211b09084878428a821a0210e090888403f424200101030f08218841c041e49c0f50107b0483dcc01f2100fc0f0740403ac3c1de020f009,0xaf1785300c29a24150010a88485500827e02140090a18105180c26c041390309e8084f8242540612b310970084bc242640412101091048494082500611302,0xcb0086040c30474185010c304861c9831204178010bc8485f0082fe06180120b58105b80c2e402173090b1808590242ce0416a030ab00855c242b40415d03,0xe404872460396041b8180dd0106f40c382021c2090d78106c80c36c021b7090d200869424350041ab030d60986600c3380219d090d00106302431e0419203,0xf90187d8043ee121f8180f2808798243ce301e9020f601876c0c3b8741df010f0048784603c6041ce090e78c0744083a8061d52f0ec00870c0c388241c701,0x1160108bc0c43a062210111104888c6044a04210011088488486042804217031028188184c4120220a091058c0834083f8021fd090ff0c080008406061ef02,0x13300899c244a4042550312c8089682448e02248091258109380c49e2623d021200189100448a122330111a0488d49846e0423a0311d9d08a0044521222a18,0x14c810a700c5140628b2f147008a3c245240427e09140810a100c50a24288011398189dc044f01227b021341e89a8084da062710113904897c084c40626331,0x165810b380c5a4022d309160808b082458a042c80315b818aec04578122bf02155008aac245584c2ae02158818ac8e8544022a309153010aa40c52a0229609,0x184070c2c04618122f70e17d008bec245f84c2fe08180878bb0205de1e2f00e179808bd0245c4022e309173040ba43c5d41c2d60216c818b68c45ba022de09,0x1a0808d082465e0233009199840cd83c66e1c3250f193070ca4046541232d0818c008c64246381031f0f190070c343c61c1c31101189048c5420608103070f,0x1b3078d9c386d40236b091b7040d6c3c6b81c35f011b0048d8c2069e12352081aa878d58386b2023440e1a3808d20246926034b081a7078ce82067a1e33e0e,0x1d1008e8c2474c10391091c9180e502072e143980e1cd808e182870e1c38a011c5848e38206f81037f0a1c0070e0c04708123710a1b9070dd4046ec1237908,0x1ed848f2404794123cd081e8050f443877e143c00e1e1808f102478a7a3c7081d9048ed420770143b90e1de008ea004752123ac081d7850ec03873c1439f0e,0x2008710100480a1240626204040fd0387ee023f8091fd840ff83c7d4103ed0f1f7070fc4047e4123e0011f0848f90207ce143e80e1e9840f58287ae1c3da01,0x21d0490f4208801e42c082178790c038866024340921100908c2484c104290f21507105c3c8301c41b0120e04907c208140240b092070410443c8241c4000f,0x23b8091883c8c61c466012338491a0f48d4104580822d879170388be024600922604113c3c8a01c4530122a04910424888104470f22407112c0486c1c43901,0x24e04927c209441e4a30e2470412443c9241c4950124b04925c9890602484092438412283c9161c4790f23d0711f4048fc12481082368491c0208e61e4740e,0x26b0493642098a124c8082658793303899e024ba0f25d8712f80497e124c0492610412bc38964024b30925b0412e43c94a104a80f2548712b00495a1249b01,0x28509943404a22204fc0128008140d70a087e4f31027b2793e8049cc104e90f2750713b4049dc124ef3026e009374249c0104e30f2720713443c9a41c4d501,0x2b188159cbcaac24559012ae88153040aa60253e5a2a100951840a6c0253a102958814b910a5e545320128e9b948004a48205276328a0094546ca302050955,0x2da859688c0b48165ab012cb2f966804b363659e0b2c605963d60b2026593012c10096182cb147e577012bd8815f8a0afe3856a102b88095c8b8ae64c55f01,0x2fc9317ec2cbfca2602013019717c004be8165f82f2f185979c48bd4025d9012ee85978184b9ecc5d3012eb85971c04b96165ba0b2e08096b59cb5c6e5b101,0x33313195048cae0265b2132300992884c7872640013221098c1b4c6802638213139098b804c367061f013118598482cc2a9e6190130214181470c100260c0b,0x350809a9484d50d86942134b9c9a6c04d3a6068a013458d9a3884d0026683013439099d084cee9e67b013338e19a804cdc426712832e909981e0cc8026652e,0x38e809c3004e04ca7060137d009bb4f0de0b26f401370009b9d10dd0546d63736c809b28c0da6026c2013618d9adc84d74886bb2a35f009ab404d624269e37,0x3bdb11df048efe02779013b21c9da004eb82675f013b1a39d3804eaa947563f3a19c1d1c04e703873b0139f9d9d08a0e6a027362e39b931c8c04e565e71a12,0x3e98a1f5cbcfb4027db113e38a1f2920f9c027cf113df009efda4f68727b8013dd181e9c04f50367a23f3d2809e4804f2c76799283cd0e1e3004f1a5c78e26,0x40e80a078450160280c11406a0203c51026267fe144011fa0140500c227f44f3fc009fe444ff8287e8113f58a1fb8a0fde387f2013f0809f8844fc64c7e514,0x42d00a178310962284e14428bba15405080ba8440142288a1205106a028361141c8a20f1790542282d144189ba0d005046028241141298209c5102c2881948,0x4538e22a8051321489a2f44e80a28431120188930a44a09225c0510414886014450621e4310f814880014368621c0290e802863014338621a8290ac148572a,0x4748523b4051b4188dd0a46f1ba384051a0028d23046a06235c2918c148ca014658da33831178188bf0a46009a30c0515c148af3f45900a2d831146188a60a,0x4ad00a520052987893d814a200a4d16d26a6e9380149380a4a4c1242029221b489a3a45c4d23402906574849c2434051f8029034f47800a3c4b91e44c8e60c,0x4e000a6acbd35c029b20b4da8ba6842d3482e9a5124d400a65c053361699e174c505a6345d32202981174c280a6242d2e85e977014b6b025b8492e20296001,0x50100a7b45d3e2029f21b4fa85a78c2d3cc2e9e7134f500a764053ba169e0174f09fa730053a0169d3174e10ba70c7138c029ca0b4db1726dc99372169bc17,0x5210a28bcc146228a380151c88a89c0545022a2b145172428645143a26a200151088a8890141e02a130b50b0ba85ca940a2ea090150685a7e4c13f6169fe17,0x5431429c8514f202a7a1153d93299c054d022a6b1453797a96c054b822a5f14531242948514aabaa590152d08a9197949402a4b115270a28ecdd47c02a3f11,0x55a00aae03157614abc1c555862ab82955e5eab20154e852a784954202aa50c54900aa4c4552c28a9a3f5448a2a313d52002a911153e0e29fc0550022a8314,0x58400abdc055f618afe0a57580abbc315e414af337570852b94055ce60ae90c56a00ab546d5b018adb0a564852b284d59a02ad10c560062b0c295887eac701,0x5b6302db4496be02b4e015a180ad1e0566e02b3e5b59f9bacb43166014b340159180ac9c3165414b170158d862c782961a14b110158a862c043160814b052a,0x5e3952f280579c20bbf015e0982ee40577436ba7015d5a3aebc4d73ae6b9e3f5d080ae3c05726aeb96385c2a7ae24056fa02b7e2e5bf932dccbd6ec02b6501,0x61208309d3d82620c162860b8e30680581202c0a2e605933034417fe5ec0201603082fd4417f224bfc015f580afbc417bc20be15a5f280af48417b202bc644,0x64005b1ac058de16c726663185b1a8058b202c5d0b6250831358d89c6ec510162280b1186d89220c371061d2ab0ec4d87c02c295c6151fb0b40586220c2001,0x66685b2ec2d97c70cc201656a7b2c40596a16ca40b6539432a07195602c9a0164d9732709993c16ca15164605b240bd92602c820164305b228498f0c2c7c01,0x69000b45995a3402d0e0167e80b404f1a08b2cf10b67a33b3d4dd9f002ce7016749833ac2d9b416cdd5f67080b3886d99e02cd30b66b2c335c4d98c7ecc901,0x6c880b60005b0460d7a016bd8db5a005ad88ed70136af25357cfdac402d57386ad80b520eda9650d4c1c6a780b4f805a7e5cd402669a17b4dc05a4c02d2e12,0x6fe80b804edbd802ded2e6f713379989bce24dea016ec80b73ce5ba602dc7016e434b6d805b7060dbd396d800b6c46db407eda3016ca223654a9b3002d8e37,0x71800b8c861c6804e370371c17b88c09c4c06e271271500b8b061c3202e1b1870e8138800dc1e06e130170a8c385c09c0606e07017048c382c09bf250dfa1c,0x7328139a00dcd226e6c0173699b9b861cb606e5f017308c398c09ca030e520272a81b96405c8806e451c72400b92861c9804e391871d8138f80dc8402e432e,0x74e1bba7c05d4082ea30275301ba4c05d2836e970274d01ba1861d1004e8b0374780b9ec0dcf86ee7f0174020ba0461d0604e730173a0db9d461cee04e7a03,0x77601bbc005de25cef22676f81bb8049dc602ee70276b013b640ddba02ec80376600bb4009d8002ec40276381bacc09d6c06eba0175381baac05d5896eaf02,0x79980bcd0b9e6a4cf2101792813ca00de525ef170378c093c6c05e3e04f0b0378609bc3c05e2066f1302780013c0c0de0e02ef60177d013bf40ddfc38ee902,0x7ba80bd88ddeca02f66417b4813db00deb202f5a1b7ae813d800de9c06f4f137a900bd4ccdeac04f41037a280bd2409e6c38f390179e813d000de5804f2f03,0x3e4409f2806f98017c181be1c05f1604f7b017bf813e080dedc04f7103]
private def m8Words6 : List ℕ := [0x108c808c2004c14027120150680aca402c320190d00d14806c6403a100200a00604003c28020320130d00a148054640021a002290018c8014200101400919,0x268c8140340a2520521902a04015c28086100460a0238c8128340965204c1901c8500e86407a1a03e2901f8c8104200581402d190180680c4a40643203408,0x45148234200f25207c0803f87820c340e01a071290390c81d0200ee1407819031840198280ce3206a0d0359481b0640b03205a0802e8501784c0c21a06229,0x60068304a4188100b00f058c202d03416a520b8080530402a43c154e40ad0d0571482703413a520a00805187823c201241e0960d04b9482143c10c240890d,0x7c0103ec0c1f8320e7190748103b00c1da320f0060788f8370201be1e0e30d07214834c201ac1e0da0d06d948318c41921a0ca290668403403c1781e0bd13,0x928304987c24e321140308a8c8460182323e11a1908e0104207c2123210b0208701843c482240c0fd0307f0c8404182043e103190828103d0181ea3e0f619,0xa78c8544202a8141400a0a08705103428a52146190a40404d0a426a321370809d0504ec3827c1a1291f0950c84b00825e0613013099830478082420612219,0xbe9485f8643001016b0d0b61485b4642de101720a0b9870584282c41c1650d0b314859c642d210155290ab0c8560202b61415c0e0af8685283829a1a14e29,0xd30406a4283541c1980a0cc8706703433a5219e190d0040630a431a3218f080c905064c3832c1a182080c2850618383121a18a290c58c85e0282f21c17c0d,0xed8107780c3be241e2060f19f0744183a47c1d5020ec0187100838e061cb060e61f06e008376061bf060e01f06b81835e7c1b2020da81868834346521a419,0x11109889418420042130310a28085c184307c20703105830830f841e041fc020ff8188004c4060c204330f88187d4183ec7c1f9020f2030794f83d0041eb03,0x12a01095c0c4b02425b0612e1f0928184967c24e021288188f00847e06243061221f08c8184667c2360211c818898084520622d061171f086ccc43c0422103,0x145030a2cf85183228e02148818a48644fc0c27f3e1400c8a080850a062861913a8189e4184f47c27d021340309a4f84d80426f0312e818984184c47c26502,0x15a810ae00c572322bc0615e9f0af8645560c2ac3e1568c8abc08564062b31914f830a80f8542322a302153018a9c6452a062961914c830a68f85363229d02,0x171830b90cc5ca322e702175018bac4c5ac7c2d71916c810b700c5ba322e006166010b3c0c5a0322d30616a1f0b54645840c2c33e1620c8b1808592062ca12,0x192060c9c286503232d1918e0c8c783064214322191880c8c483062a1431619181050c0c4c6103230a0c17b8c8be4305f8142fd191760c8bc4645e6182f60a,0x1b28c8d9c306d41436b191ad090d7c646c2183640a1a8060d4c286a832359191a40c8d283069a1434e1919e0c8cf8306821434219198050cc46466c323380c,0x1fd0b0fb0587e0263e0161f2420f4c587ac503cd161e00b0f10487742c3a8161d5b68eb2507442c3a5891cc8b0e20586f82c37f6c1b90c8dd0306ee1437819,0x24f0b1284a09290c498162430b1204588e02c474122350b11645889a2c447162254490f8588582c424162140990592883c2c40d16208381046108002c40328,0x2920c949830a26185160a28b89947064a163250d0c288051444649f824503162790b13b0589c02c4d28926d0b131858994dc4bf162580992dc5894c2c4a94a,0x2b38515a064aac14557192ae0c957830a941454b192a80c954830a7e325410c2a205151464a6c325380c29d8514f064a541452b192980c94c830a3c1451f19,0x2cd0c967008b3e065a0192c58316307cb1a3258f022c901964c64b0014581192c30c962030af23257b0c2bf0515fc64ad41856d0a2b70915cc64ac4325640c,0x2e381972064b960c5cc1f2db8116e80cb76325be062df8f970064b58325af062d80f96c464b66045b6032d101968c4cb4c0c5a71f2d40c96a808b300c5991f,0x3010717c028be21c5f4152fb0c97e030bc62a5e5192f38617a828bd61c5d90a2ed07177454bbe325e10c2e681973848ba20c5d21f2e98c975408b84325c402,0x3138518a038c562a62d1931786186854c383261e0c31085188838c20146110e30a0a985864c30186040e3038a982464c161860e0a2fd0a97f064bfc186010a,0x32f8199810ccc6026640932906195428cac1c6591532d8c991c64c921864c0a32687194054c761463c0e31f8a990464c86186300e3198a98d464c6e1863a0a,0x34b849a6808d3a0668902346019a350cd20026910933f0099fc24d0404685033432199cc08cec066773133d0099ec24cd20666a433368099b824ce20465c02,0x367019b3c48da4026d309360809b0824d8a046c80335a011adc0cd76026bc09354811ab00cd5a626b001358849a8008d46066a412353809aa024d268669601,0x382809c1824e12046f70237d019bec4cdfc026ff09376019bc004de2126f402370049b8498dc6046e6033739d1ba804daa5e6d80136c849b7008dbe066cb02,0x39d819cf04ce7e02740093a0a01cb80ce64027330939b011c8824e4a0472803396009c5c0ce360271c0938f811c3098e1c04711033891d1c5404e2c1270103,0x3c1809e1024ee402773093bb011de40cec804767033b5809db024eb20275a093ae811d800cea004753033ab809d6024e8806745313a4009d2424e980473802,0x3d9049ed408f70067a6033d3899ea804f56127ae023ce009e7424f40047a3033c8049e4c08f2c067972f3cd009e140cf0c24789013c5049e3408ef80477f03,0x3ef009f7c24fc0587e2023f2819f98c4fa4267d5013eb049f5cb0fb2047dc033e4009f2424f94587cc023e7819f40d4f7c027bf093e1011f140cf8c627b101,0x40580a0302501a5880f0240901a04c48ffc04801034011aa0140500c128072c3fa009fd424fec587f8023fd819ff0d4fd2067ea353f6809fb824fde587f102,0x42200a11425090048350241c01a0f00507a1282a0141584a0b809062068321341001a084d504802825094131620a00902a048180340c97a0700503a1281e2c,0x43d8c21f409100068811343700a1bc250e404875034308121900d0d0028690942b80a160250b24c85b0242f01a17ce90961284e0242881a148490aa0284003,0x45b01a2dc4914a068a90145504a2ac6115a048980144c84a268611380489f0344681a24405124128931844a81220861108048870344580a230250f20287a09,0x46f84a380611c4048cf184688123500d1b0028d9094621d231c05190128c9184658123380d172048bc0345e97a30005182128c21845780a2c025162308b302,0x4890124540d2320291a0948300a41c252140490d034870923f00d20002901094820123c0251e6048f60347d00a394251cc308e80247581a3bc051b4068de01,0x4ad0125740d2940294b094a70125440d27e04942034a198a5180528e129320249a81a4e405274129270149404a4ac0925c0692f1348f80a480252460492603,0x4c713264009326069943a4c081a608bd30a02986094c48125d0052ea12978024bd81a5f0492d40696e014b784a5c8092bc12961024b201a5a0052ac0295709,0x4e180a7102538e109ca0f4e589a6d809372069bd014df04a6ac05358129af024d901a6cc4d344049a5034d480a6a82532c04999034ce80a678253180298d09,0x50587a830493f41e9fe014ff84a808213da029ee094f88427d03d3c41e9e6014f384a7a8213ae1e9d84e4ed80a770253ba609df084e70427443d3aa029d609,0x51f0429043d45e12a320851a87a8e40544c10a290f51680a8b82543274a1c0150e84a8789944010a230f5070428443d4245ea150150b04a8100540a12a0808,0x53907a9cda14ec02a770953d04299c214d41ea6e0153784a96c054b812a5f0853107a98c494a21ea550152b04a9642148a12a480852587a93c0547402a3b09,0x55e272aa83d55c02aaf09559042a7c0554012aa30855307aa502152e1ea983154d80aa702551202a8a09545982a34215201ea914e53e0429fc3d50602a8409,0x57a04ab88055c612ae60857487ab54215b01eadc0156e84ab24a959802acd09568042b4c3d57e10ac20f56198ab180558e12ab40155a84aad8c157010abb0f,0x59504ac5c0563012b1b0858f07ac343d62202b120958a842c000560212b0226582042c1c3d61074af50f57b17abe4055f412afd08576042bbc3d5e024af301,0x5b0842d342569c4cb50085a987ad50e96ae02b44015a284ad20216961eb390859e07acf44d68002b4109596342cbc0566012b330859b07ac882164a1eb2901,0x5ca09ae5c0573012b99405c300ae1c2571410b8d0f5c7342de4216f81eb80015c084adc03d6e802b75095bc042d8c056c812b67085b507ad643d6ba02b5e09,0x5e6052f34a97a002bbb0a5de18aefc0578012bc3085d804aecc2176c1ebba015d300ae9c2575410bad0f5d7152e703d73a62ba0015d084ae902172010b930f,0x5fe80aff82580210c040a60297afcc297e824bf7015fc04afec217ce12bea085f6852fc4057b814be0015f084af90217a410bd50a5ec80af682578c12bc908,0x62407b0d02186e1ec3b0161e04b0a42185814c2d4e61800b0c42586460c1f0161004b08c2184c14c140a60a89b0600583212c1c0860500b02c2581c10c110a,0x63680b1b8258e210c740f63a98b1883d8c69cc660163384b1a0c18d410c550f62b09b164058b412c5d0862604313c3d8a0d0c530162a04b1040588412c4508,0x65b84b2884994a02ca6096548432b03d93010c9b0f64f80b2802591c02c8f096490432543d9061ec870164404b22c218ee10c7a0f63d9531f8058fe12c808c,0x67584b3b8219b202cda0966e8433803d99c1ecd20166984b3582198a10cc80f66600b3342597074cbb0165e04b2f49997e10cc20f6578432c83d9665ecb601,0x68f8434883da4624d110f68a80b45825a3210d060f68395342805a1612d0e0867d8433f83da0402d030967800b3c4259e810cf70f67c09b3983d9ced0cea01,0x1a3602d1c09]
private def m8Words7 : List ℕ := [0x1f8d00b41805c340310201a0180d44804606027060140d00ac0802c340190200e018080180160600c6b0078300406802604002060018d0018080120600a13,0x3a8101e00c0c804067030343581ac180d8340580302ca80170180ba34060020278101480c0a6680560602b8d01141808c34049020260180dc080740603e06,0x540d02ac0815c060af3404d03026c6813c040a103048018244481280c0951a04c0102106810e0408a030470301e40c0f50407d0603f0d0204080e20c0721a,0x778d0370c81ba340e0160721283444c1a8640d51a06c0b0318c818e340ca160669403389417a4a0c0320608d031058162060b21305a8302d868172040a706,0x990d0480c8242341241609409044c5822e4a11a3208d8d0424c82143410d160889283f4c81fc34101160829283d0941ee640f81a07d8b039c581d64a0ee32,0xb50d0554c82ac341590c0ae050574942961414c250a7990540682a61813f0a0a012850cc8288341470c09a0604dc282702613b3209e0d04a85825c4a13132,0xc705063c48324641931a0cb060604c8304341850c0c4050624942ee14178250bd9905f0682fe1816b0a0b61285bcc82e0341730c0b1060594282cc4a16932,0xeb2587140c3920c1ca410e68106e80837a061be130e0830708cc35e061b0340d98306dc083444a1a5320d30d06a43035814198320cc8d06703033e141a025,0x11201084c1842e0421a031030108240c4142420d060fe03080008406061ef020f90187d8183cc061ea060f7010764183ba041e0030e70107440c3a4a01d506,0x12a830964084b806249061268109400c4a30e23c0211f818901e84860c2315011a0308d52c4700423b031140308a5044580422f0310e0188744c4400c22133,0x151810a980c52a062961214c830a74085180428f031498309fc1850604286031439a09d40c4f20c27d021340189a4484d80c2700212f8109880c4cc0c25279,0x179890b8c185ce042ea0316b010b640c5ba0c2cd06167208b44085a8062c103161098b141858c662c90215b830aec0857c062bf34155010ab40c5620c29f06,0x1a23f0d1cd86905a34b0c1a7050ce83067a1432e0c198850c98306521432a13196be0c60286401830f0c189050c083060a143063417c050c00305de182f20a,0x1e13d0ec8b476a2c3b97e1de1b0ea24075e2c3a3161d3360e504c72ef839b161c50b0decd07042c385281bb860de8286cc183690a1ad060d74286a8183570a,0x2348b11684c8baf8461162280b114d28884e044a1621b1a10f4588805042c162128b10604883e2c40e162040b0ff0587d62c3de161ea890f70587962c3be16,0x27a9693e0589cc2c4de16271099395f09a0944d8162628b1320a0992684bb8625f8b12e05894e2c4ab122508b1240589082c47e162369691c0588e8fc47736,0x2ac86157028a9a185500a29f099505f0a8a185480a29a0614dc28a581852f0a2981a147c30a44145121228c86147028a101850b0a281061414289e2dc4f436,0x2d40f96ac08b2c0c5971f2cd0116740cb3c2458c032c80316447cb2804583062c20f961c08b14065790c2be0515ac28ae61855f0c2b105158db8acc6c5672d,0x2ee0a978030b9e145d00e2e98a9750b4bae185c4022e381972140b960c5cc1f2db8316e07cb76045be032df8996b408b60065b1342da0316d47cb46065a706,0x31107184430c28146150e30c0a981030c0e146080e3058a97e854bfc186010a3010717c028be21c5f4152fc06178c54bca7a5e70c2f50517ac38bb0145d90e,0x33189199818ca2066550632c81192430c981464d0e3280a98f430c80146410e3220a98c454c6a186380a31c87189c28c501c62b1531786186854c3c186210a,0x34f811a880cd4c0c6950634c811a700cd106668b02347019a3c4cd240c67d02340019a04d0d080c6730633b8119e80ccd006669643360319c008cbe0466203,0x372819b99e4dd20c6d60636d011b740cdbc626ca13366831b38ccda2046d40335f831b0c08d8c066c73435b011ae40cd74c86bd06354891ab018d60046b303,0x391199c9408e500672913396031c6418e3a0472003390b91c3008e1e0671034389831c0818e0c047090337c811bf00cdfa2470006375819bbc18de6046e202,0x3ba069de020ec8e47670d3b5841db83ceb41075d0f3af1a1d8434ea01a754083ab879d0c34e8e1074a0f3a5891ce43ce7a1a74108397011cc40ce646273506,0x3d9069ed820f721e7ba133d4079eb034f601079b0d3cf841e883cf201e7917e3ca069e54b4f3010787083c5079e2cc4f1c1a77a0d3bf041e043cf04267700f,0x3ff18a0043500a108080a3fa041fdc3cff0687fb0d3f5069fb820fe21e7df0f3f1869f9c20fa41a7d6083ec879f6848f901e7cc0d3e8041efc20f841e7c60d,0x429042154290821a84508424052124d10701083b0a41f86a0a8290562482e0d41904208421048148280d40b86a06c2103c1480b0840705203df90241a8132d,0x4498fa258091043e8850244401a230190ee068783143d8321f07d0fe0486e0343789a1c8190e63e876024308521884d0ca1a8690842c04216c290be1a84e0d,0x46286a32421198148cd0e45d8522f03917e1a8c3084570522bc391641a8b6084528322987d152048ac034569a2260191323e89c0244f81a2380d11e2489206,0x48606a440211f61a8ff0848105240c391e2148f20e47a86a3dcf51f2108e50d47316a3a4211d8148ed0e46d852370391be1a8e308467842348291a61c8d60d,0x49f0d25040928806945134998124d80d26e6893a0649d8d24a40d25a0c92e1a4988124701923a349200249181a490492241a9160848c85246839210149090e,0x4ba0125dc0d2f02497b064be0d25a8192d63496e024b881a5780d2c40c9631a4b3012554092b006959824ae032574692940494d034a718a544192a43493d06,0x4e012a6ac2135c1e9af254d906a6cc69340049a3034d209a69c1935034995034cb1a2664193343499d024c601263c0d3260c9941a4c08326086930a0498803,0x4f187a790953ce1a9e81a4f584275c693b4109dd0f4ef12a784353984a9cf0d4e80d274c213ac1e9c2084e287a718493921a9ca1a4dc06a6e469378109bf0f,0x50e052874954401aa211a50786a8406942610a160a50b8928142940c4aa090d5050d2834213f01a9f91a4fe0427fc294004a9ee084f887a7c84d3ea1a9f61a,0x52981a95c194b052a460a52392a9283549634a4e0851d0d28f42148014a412552206a8c03546234a340851b8528e04d44c10a290a51512a8b43545c34a1908,0x54d012a201951252a8c0254781a9f80d5040ca83295430129c4a54e804a770353c3229ec194cc06a67125350329aca54dc04a5d0253001a990194ca52a5002,0x562812b200d56804ab70355c092aec1957852abd19555032aaca555832aae0255881aac86553a04aa0035508caa901954a52aa61954901aa4c4d52c0ca9729,0x5788cabd0195c206ae219572832b98a55ce32ae90256a812b600d5b226adc0656e94ab786559406acb19567032b3ca55a032ad20255f0cab041958452ac319,0x59501acacc562c06b171358d032c6ca563c04b0b0258701ac3dc96240cb1329580832c08a560a04b080357b81abec195f852aff0257514abac655da04af003,0x5ac842d703d6c01ab61295a6892d40196a252b54025ab81ad0c0968c06b4a065a594ace41967452b3d025a001acb80d6640cb332959b012c8c1964852b2702,0x5ce94ae80217461eb8f085c907ae583572e52b840d5c294ae20217161eb7a0f5bd892df8356fe52b82085b714adc4216e81eb780d5b187ad9c356d052b6b08,0x2ef03d77a26bc00d5e094af102176052bb3085db07aee83574a1eba6845d486aea8a575a10b9c0d]
private def m8Words8 : List ℕ := [0x1e0d00fc0805c040310301a8080d868046020241a0138100a80c02c040190300d3580740403c3400c0300689804004022340140200100800c6800c0400903,0x3a8181d9ac0c60406603033a801a8040d63405a0202e8181784c0c2020621a02781814c040a8340552602b8101086808a04048030260080dc0c0702403b01,0x548d02b00815e0609b0204f01827c48144020a31a0488082486812a040980304201021c0c1110408b010460d01ec0c0fe020801a0418101b8040de3407202,0x788b0370941be020e01a0718b0398a01a42c0d62506c808368681b64c0c7010640d032c5819e4a0be120608083086818a2c0b10305a8082d868172040a801,0x9980847c94244021231a0930b044c9422c021171a08d0b04245821a4a110010888d03f4682002c104250838083c8941ea020f61a07c8b03a84c1da020ee1a,0xb4928554942b0021591a0ae06057c282961814e0a0a7928548042a63413f0c0a105050c9428c021471a09a0d04dc302741413b1309f0084a4682582c13025,0xc70606442832424195010cb0d060494308021851a0c406062c282ee1817a0a0bd9285f8042fe3416b0c0b70505bc942e4021731a0b0808588682ca181680a,0xf1810738043a4041d5030e201872004398041ba020de8187040435c061af310d90086d808348141a5250d40086a468358181970a0cc12866c043383419f0c,0x10d8108780c444022110110a8108600c40c0620a011070107f00c3fa2620001100998810083e4021f6020fc818794043d2041ec030f6b2076c0c3b8241df01,0x1308109900c4ca622540112a998960084b60625c13124018925c8498022500211f8109080c48c022310311a8088d8b846e4c239021140088b00845e0623012,0x151808a90b854a4c2a70214a810a600c532c829c01145808a3c08524062931213f010a040c50a022740313c0089f0084d02626b011361989bc084e40625d01,0x17a050b8c285ce022eb0816c840b70285c0022cc01166b50b40205a6142d47f161050b0cc458c022ca0815b040ae428574262bd01156810ac00c5680229f03,0x197840cc83c666fe3360119bb50c94046521032c0f196988c682863c0232208186850c440462a1030401184040c2c285ee102fa0a17d890bf8045da022f108,0x1c0840e103c6e41e373721bb008de8206ca02369081b6078d6c3c6be023602e1b0930d8c2069e24352011ab040d643c68a103480f1a6008cec3c67e0234308,0x1de878ef84c782023c5081da040edc3c770d03bb011d5008eb8207621e39d011d0840e903c7261e397011cc170e649873610387081c5078e2da071c0237d01,0x2078190404c826024141f2008190140480c3e409021fb040fe43c7fa023e9121f6008fc0207e61e3df081f1078f98047aa023d9081ee078f283c79c023d208,0x22a0411100488a3e448022258190dc088740643b1221f0090fc7c85a0242e1f2188110d00c840024211f21201109c0c82a044180320c9890700483a3e40c02,0x24b009218209121448a0e2468091e8208fa1447e0e2408091b4208e0144710e23a00918c288c81c46701235841168208ba1445e0e2308091302889a1c45001,0x2650d133408978024bd1a26001130c0c988d64b0082598512d03896e024b93d2528092a420958144ad0e24c8712700493ad44a00825185123c20924144930e,0x27f8114080ca0626506012788113d00c9f0024f91a2738093a0689d24c4eb022770193700c9c0024e11a272011340689a6044d60326b8913680498a064c901,0x29a8114e00ca780253d1a2940914ac04a583452f0229901947808a4206525012930d145004a2a345180228d81947208a120650a6b28680943868a22044fc1a,0x2b51295b404adc34571082ba05157c20ac414563252b300959c68aaa025561a2ac8115700caba62549132a600953468aa0045530329f0094fc68a840454503,0x2d109969404b4c345a9082cb80966068b361059e0a2cf92962c68b1c105910a2c912965404b0014581122c200961468b1010577082bd0515ec94afc0257f1a,0x2ee80977868bc2105cd1a2e804174c3cba84a5d7012e112971404b8c345c9082e60796e020b76145bc252df80970068b5c025af1a2d90416d428b6c4a5a10a,0x30b89981420c101e6092530600983468bf6025fc1a2fe9317fc20c041e603252f80797c494be8025f51a2fc04178c04bc8345e7082f50797ac48bb21e5da25,0x32589993818c9e0a63c0332003190414c88046330631a0298dc08c7406626023148198a848c5a0c62e0530e03187414c40046230330780984068c26106160f,0x342061a1c28ce6186760a33b8719e854cf60a67c3d3340a99a414cd81866f0a33807197014cbe046620333303194c0cca8a06570632c02996c08c8e0464a03,0x35f051aa830d5a146ae0e3588a9ac814d40146a10e3520a9a9414d50186930a34a071a5c54d300a69b0c345061a3428d1c1c691153490299f438d002a68105,0x3710a9b8c14dcc186e90a375071b5430db0146d90e36e0a9b7414d98146cd0e3680a9b4414da8186c10c362051b1438d902a6c90535a071adc54d700a6bb0c,0x395829c6418e340a71d02390019c8448e180470f03389831c5014e040c70305383011c240ce15046f60637b829be808dfa066ec03376b59bc018de20a6f402,0x3b0031d8414e9e0c750053a9811d580ceaed6743063a2029d1c08e940674b5039d031cec14e7c04741033a1099cb414e60047330339b831c8c08e4c0672a06,0x3d2829e480cf2c0c797053cd011e1418f0c0a789023c6019de80cefc0c77f053c1011dc408ee806775123bc031de414ece0c768053b5811db80ceb20475c03,0x3e98b1f5c94fb4647db053e4991f2814f9a2c7d1253de929f00c8f820a7c4163d90b1ed894f72647ba053d3191e9c14f542c7ae133ce811e800cf42267a406,0x40b942060950366481c0540519202c1501c2c8122540012a00cc90080a807163f9829fd858ff4247fd323f4929fb0c8fda0a7f0163ef8b1f8c94fcc647e705,0x42806214c290a84a8420a42192a118c908e0a84a0c41b0620e4290744a83d3241f02a0b0c905a0a8300c4198520d095040648210541206209c290504a81416,0x444852228950f21887c0a43e92a200c91020a86c124379921c0150e6188760a431062194290cc4a8693243502a160c90b20a85c0c42f852180950986484d05,0x46485233815174188bd0a45f2123081515e0a8b20c45a8522d84d148148a90545606226431138148a10544689a240c91220a8940c44b852208c91060a8860c,0x48c48a4683120c0a9090c486052434491f614900054818623c8311ea148fa054730623a4291dc0a8dd0547006238c2919e148d06e469a2a350151ae188c60c,0x4be02a5ac152dc2c9714a4af14258c152cc2c955164ae432574152960a94c914a70b24f459282249450549a02a4dc5925c0a9311649102a494592241491705,0x4dc0326e415378049bf034e009a6ac1535c049b1034da8326800d3480c9a5054d401265c5933e0a98a454c582a63859324dc980424c202a61c592e82c97813,0x4ff0327fc15404049ed024f801a7d0193ea0a9e3064f202a79c093d4069eb124ec81a774193bc0a9e1024e602a73c093a4069d6064e081a7141938c0a9c902,0x5218128bc1546404a350351c8328900d4500ca29055160128701943a0aa200251181a83c0942406a160650b82a80c0d408a0a070650402a82c093f4069fb13,0x53a0129dc0d4f60ca66035350329ac154dc04a5b0652e02a97c094c406a635052903294c154ac04a59035228329181549204a4c0351d81a8f04947e0ca4005,0x55d81aaf04d55404aad03558832ac8155400caa105552012a9c0d5260ca940554b812a680d53624a8903546832a381552204a7c0653e82aa000950606a7105,0x58e8b2c305961e94b140558182ac1859612e0af60557c8b2bf0a15e00aaf3165708b2ba4155a824ad80556d8b2b28595a40aac1055620b2ad01956a0aab802,0x5bb02ad94156d018b6b0a5ad052d7c156c418b4d0a5a902ad54316860ab46165a5292ce53167a0ab40165960b2ccd156680ab22055928b2ca50962c26b1a05,0x5dc862e942974ca4baa055d6862e703173e14ba04c5d202ae3d157200ab930c5cb052e142970c98b8a055c6862de4296f484b7e055c0862db8316e214b7213,0x607b6b041497fe98c03056030b2fd0157ee2cbfb4c5f40b2fc0157be0abe2165e982af58317b214bc80a5e4892f34157a018bbc055df862f082976214bb605,0xc340561b8b30e8a185c0ac311661082b0905985024c131660bc7b06c158120ac0c16]
private def m8Words9 : List ℕ := [0x1c8080f4200800e041040160080c0200660e03404010820090040501002b0700b8400681c0360801e01006808044200280e0150400103800c1000c0200a08,0x411101b8200e20e0720403a8081d9a80c802068080358381b0100b20e05a0402e80817cc00c21004d1b02804014c1c0a80805701021020114040921004c07,0x539102a4201580e0ad0404d03826c1013c020a02205104023c88122100940704a8202600413236086010441102282011a0e08e0403c8401f01c0fa0808001,0x72038394101a60e0d40406b808364881b6100c6010641103282019a0e0ce0405d8382f01017e020c1220618402c81c166080b60105bb502e088174100a501,0x8c8384681023a021080708482043004220100ff0808103840c1020c020f32207a8403e01c1f2080fc010738383a0101d6020ed22077840374041be440e108,0xaf83852c2029c0e14f040a90085000428810147070a40204d01026e021386a09d8404f81c2541012d070970204c4042400e121040920084946c2501011608,0xc88206500432a36182010c30406241c31408178070bc8205f0043001016b010b61705b4982de10172070b9820588202ca0e166040b4808554102b00215c08,0xe58206e41c374081bd010df1187042035a461b0080d98386d01036e021a2040d28086988c352101ac070cb820668043364619c300cf0406841c31a1019007,0xfa0387d4103f0021f9230f202079c043d0461eb080f7038768203ba0e1de040f08087888c3a0021d1230e9130750203ae0e1d8040e18087108c38e101ca07,0x1170108700843e062200411183089014420022112310a04085c1c4300820607103820828044164620e080fd1187ed243fa1020007100820810043de9a1f108,0x129830950144ae0425a0312d8209200c4920824c06126828940084780a23f0212101890c1048c0c2330311a0208dc184700a23b0211301889c104540c22b05,0x146010a3c0c520082930613f0189fc105040c283051430109d4084f0062790413e0309f4144d40c26b051370109c40c4e40825d02130018984104c80c26505,0x15c018ae4105780c2bd0515f0c0aac185580a2ad18157810ac80c566082a103151020a941854c0a2a718154810a501452a302970214d018a6c1053c0c28905,0x171020b94185cc0a2e718174810b58605b0042db0316e020b7c185c00a2cb04167030b3c145a0302d20216a818b0408588062c504164030b2414594302b502,0x188018c44106280c3150518b0c0c0c186080a30518183810c280c616082f90317d020bf4185fc0a2ff18180810bb0185da0a2ee18178010bcc0c5e8082e103,0x1a4820d301869a0a33b0619e028cfc086840634304197010cc40c664083350619b028c940c64c0832906195028cb4086300c3190518e010c7c0c6400830d02,0x1c2028dc80c6e608376061bb828de1d86f404366031b3820da8186d60a36e021ad028d74086c006361041b2030d3c106a40c353051ab010d640c68a0434803,0x1d3820ea8187560a3ae021d8818e7408740063a1041d2030e941472206392041ca830e581473204386031c3820e28187160a38e021be010dfc0c7000838306,0x1f0818f88107ca0c3e6051e9830f50147ae043da031ed820f240c794083cd061e7028f440877a0a3c0021e1818f101078e0c3b2031d9820ed81876e0a3ba02,0x20d8310701483e0440a052068110400c8220841406200031004148080440703204020fd40c7ec083f9061fd028ff4087d60c3ec051f7810fc80c7e6083de02,0x2208191081088a0c44605223a01124088700c4390521d3b10f00887e06440042158110b80c85e0843206219829084188440a425022140190a41082e0641804,0x23e0191f4109000c481052370311bc148e4044750323b0211900c8ca08468062348291b0088b20c45a0522e8111800c8c20844c06226829140088a60645404,0x252019294109500c4a9052550e92b0089323a49b0224f01927c109440c4a305247021244189240a4931d24a8112600c90608486062438292280891a0647902,0x268029344749a6044d60326b8213681898c044c9032650213341899c0a4cf1d25d8312f01497a3a4bf0226101930c1095e0a4b01d2590112d40c96c084b906,0x27f0193fc10a040c503052820e9418089e4064f30427b0313dc149f03a4fa022730e93a0089d6064ec042778313c0149b6084de0626f829380749c4044e503,0x29a8294e008a760653c042950194ac10a5c0c52f0529901147418a3c0a5210229201949410a240a5150228c01946410a380c5070328402142c18a180a50f02,0x2b79115c408ae80655f052b10115940cacc08569062aa83155814ab20455c032ae82152c08a9c0654f042a903154c14a7c04541032a102151418a8c0a53406,0x2ce02167c18b400a58b022c701963c10b240c593052ca11160018b020a582222c201161c0cb1008575222bb8115e80caf60857e062bf8295a810ada0c56e05,0x2e401972410b980c5b7032dc0216ec18b780a5bd222df8116b088b5c045b1032d90216d418b6c0a5a3062d202969488b4e045aa032d582165888b300459b03,0x2f70617c41cbe4085f5452fb02979414bd0185eb072f602176418bb40a5db222ee8117800cbc2085ce032e782174818ba60a5d4222eb01170814b86445c502,0x3188618d01cc6a08639053140298ac30c5c0e62f0430d0618741cc3c086220530882985030c2e0e6180430282982030c160e60c042fd0397ec10bfe0a6020c,0x3398219dc14cf4186690c3360399b410ce04e6710532f82998830cca0e666043288619501ccaa086590532402992c30c9c0e64f0431d8298f830c820e64204,0x356021abc78d600a6b12234f029a7c88d480e6a5043540f1a4c1cd28086971e34c029a6488d100868b1e346029a3488d240e67d05340061a0c1cd080867207,0x373039b9c10dd43c6d52236d039b6c10dbc3c6df05365021b3478d9c0a6cf2236a039b0c1cd88086c71e364029b2488d6a3c6b60535b911af01cd7a086ab07,0x3860f1c3414e1c447130738a021c081ce06087061e383829c2088dec0a6f72237cb89bf01cdfa087001e375821bb878dde0a6f0223791e1bd41cdc00a6e122,0x3a9029d5440eb00e744103a3839d2010e980a73a0539e881d001ce820872f07398021cd014e6e2072305393081ca41ce54087190738d021c7478e3c0a71f22,0x3cc021e1d14f100a78b103c7039e3c10ef42077d073bf021e0814ee20e772043bb029de440eca0e766043b4939da814eda2075b103af039d7c10ec60a74e04,0x3ee039f1c10f960a7ce103e8839ef440f800e7c1043e2829ed014f6e207ba073dd821e9840f520e7aa043d7029e741cf3c087a2053d2881e4414f282079707,0x40813a04414ffe0a8020b40283a01810fe80e7f5043fc2a1fe414ff8167e8053f4a49fac2cfdc0e7ef043eea69f7c2cfc40e7e3043f3829f4810fac0a7d90b,0x42985a1082d08a0e8460442502a0d82d0720e83a0441f02a0b415060168330741a0220802d0460e8240441402a05c150341681d0740f0220242d0180e80d04,0x44983a250111040e8830444382a1dc2d0f40e87b0443f82a1b8150e2168740743a8221881d0c6088670543505a158150b21685c0742e82212c1d0980885005,0x467ba23481d1a6088d70546302a324f11980e8cd0445c8222f11517a0a8c07d46183a2c41d164088b60545282a2ac1d1580889a0744d8222789d13e0a88d05,0x48f83a480112480a9254d48983a450112300a91b3b48382a4341d21c088fb0747e022400151ea0e8f60447d02a394111d20a8ef0746db8a3781d1be088e305,0x4af82a5882d2ca0e966044aa03a554112b20a95c0b4a505a5341d29c089520549e8225009d2820a9440b4a383a4c82d26a0e9360449d02a4ac1d2580893005,0x4d285a6a01d35208997074cc0226701533e1698b054c705a6441d32408980074c08226141531016974074ba8225e4152f81696b0b4b703a5bc112e60a95e45,0x4f302a7a4513d80e9d8054ed85a7781d3be089cd074e7022748153aa169c30b4e303a71c113960a9b6044dd02a6f42d3800e9ac0b4d783a6c0113680a9a205,0x51403a8a41145a0aa1c0550f8a28881d44608a0e1450883a8481142c0aa04055038a28281d416089f9074fd0227f815402289ed054f80a27cc1d3e8089e204,0x52e82a980514c60ea640452883a948114ac0aa574052c8a29141549028a4b075260228e81d47608a3f055204029085145e08a330551a26a8d8514720ea2514,0x55282aa987552428a950754b022a681551228a8c07546822a41155220aa7c0454002aa0c5150c0ea740553b8a29e81d4f608a661453483a9a8114dc0aa5c27,0x574022b54155ac3aadb0756e022b281d59608acf055680eaaf81557e3aac13b56203ab14115660eab40455c02aae4755580eaad0455882aac8755400eaa104,0x58c0eac741d63c08b0b055860eac441d62408b001d58283ac18116124eb0a0557c02abe4755fc0eaff0457683abb8115e314af2055798eab84155c43aae707,0x5b0862d34296a202b550c5a2062d1c2969602b370559c0eace9d167a0eb3e0459603acb4116620ab321d59a1e2c8c1d64808b274559402aca475656fab1705,0x5ce052e744d74002ba40c5c780ae4c3172c14b973f5c380ae2c3171c14b7a015be492df83170214b700a5b8892dd0056f018b63015b3862da8296b214b5d01,0x6018b301c497e42cbf9015f400afb0597b802be0165eb00af685978c2cbca6e5e680aef83178214bc26e5e280aec02976802bb80c5d29baea00575818baf0a,0x62789b148058a666c42166231bb1240586c02c3a1661f09b0a45985894c2d3f61800b0845984850c280160b80b060b98324cc1b166048b30400582524bff01,0x64680b2440992806c830364380b22c098ee06c7b0163f8131b8098e206c750163101b18d418cc02c674b6350131580d8ae6ec5a0162da0b1780989604c4e03,0x66e81b378499c202cd00166a01335c0d98a06cc9016668132e00597804cbf0365681b2c40596a04ca22665201329c0d95602cac2e64b8132680d93624c9e01,0x69181b49049a2206d123768a80b45905a3204d060268481b4284da1a02d0e3367d81b3fc05a0604cef2e6781333c8099ea06cf90167380b3ac099dc06cda02,0x6b381b5492daaa04d58036aca8357005a9204d4c036a69bb54005aa282d3d0169f19b50409a8806d45136998134d80da7402d260269481b4b405a3802d2002,0x6d69bb6c005b682cda0166d380b658a1b3402d9e166c480b628b9b164cd8d166c8a9b5fc0db0602d87026bb0135e40dafa02d6a026b681b5c405ac002d6402,0x7070b385405c042ce09016fc00b7f059c00acded166f88937d005bc602de7166ec36b77005bc02cdcb016e78b374d59b8402dc6166e53fb6d459b7802dac6c,0x73589b9b805cb47ee5d017308b399129ca02ce537072b80b918a1c9402e4e1671c80b8e8b9c764ce3d16720a9b8c805c6c2ce25167148938b005c3602e1f16,0x75a00bae031d7614ebc12753863aa829d5c02e9d01750863a9029d2202e950c74c053a1c29d10ace8b017478639f405d022ce857f7399bb9d805cf42ce6716,0x77f80bc0c31e0c14ef70c77d053becdddfc02eeb01777863bc829de626ede0c770853b88fddca02ed40176c063b6c29d9618ece0a76900baf831d8214ec501,0x7a10fbd1409e9006f380279d81bcfc05e803ef2b1279700bcbc7de6404f3503790813c900de5002f291f78b81bc6c05e383ef1f02786053c35fde2002f140c,0x7c500bde831efa14f7e0e7c080bdb439ee002f740c7bb853d9005ed018f6b0a7b6073d6005eb23ef5c027af81bd8141e9826f4f017a80fbd4c09eac06f4101,0x7dd80befc31f8414fc30e7d9063ed429f6c1cfb9017d2053e9439f5002fac0c7cd863e7829f3e1cfa2017c7073e4405f267af950c7cc053e0c31f0c14f870e,0x7ed853f7039fbe02fe30c7e9063f5429fac1cfd9017e2873f2005f9818fcf0a]
private def m8Words10 : List ℕ := [0x1d8380f0100804602f230190580d41c06c08023070120200a08c056160182300d8580781c03e0800d070070200488c02a16000270008d80102c00e0e00804,0x4103820c100e0460730b03b0381dc100ca0e066040351181ae2c0da160592302e05817c1c0c00804f0b02903814c100ae46042040231181242c0980e0380b,0x5d01829c08154060ab040570302bd041360409e0304f8202881814636090060489982500812e06098040428582201c1120808c540469181f08c0fa9207f0b,0x7e0203a40c1d4080ed06078810370181c0040e3030720203480c1a6080d60606d01032408198060cd040680302f408180060c1040620302c0101660c0b702,0x980184c41023c04121030910204941824c961140308a820460182323611c020843b04280821a0610e040888303f80820206102040828303d0181f0040fb03,0xb90205d4182c008163060b38105a80c2ac04159030ad020574182980c150020a98185501027e04142030a18205181826c061370409d0304f8082520c12d02,0xd40106ac0c35808197020cd01866c1033c0c19f110c68306384432204194030ca8206080830a06186040c4830628cc2ee06178040bd8305fc082dc0417103,0xf120073c0c3a0081d3060ea088755d83ae041c3110e30107240c394081cd060dc0186e4103780c1bd110e00106bc08364061b3040db0306dc443480c1a511,0x10501882c1041c0c20f110fd8187f0103fe0c200111018107bc0c3e0081f3060fa0887dc083c8081e7060f40887ac083dc061d9020ee018774103c00c1e111,0x1208109100c48a082330311a0208dc184723a23b021138e88a4084580622d0411803086c7443a042200311082089018420062110410a030854444300420702,0x1340309a46c4d43a26c021378189c0104ba0625e04130830988cc4c63a2650212a030958744b00425b0312e02091c084940624b041270309407447a0c23f1d,0x153010aa40c52a0c2971d14c810a700c53a0828b03146020a3c185223a29302140030a052c5043a28402143818a20104e80c2754113b0e89e0084f60627c04,0x175830b580c5ae082da0616f010b34085a0062d10416a030b00105860c2c702165018adc18576042be0315f820aa80855a062ae04158830a7c105440c2a34b,0x190110c880861c0630f04189030c508862c0430306182208c1c086140630b0417b818be0105f60c2fc3317f810bb4185e2042f40317a820b90085ce062e804,0x1a3110d20086960634c0419c8d8ce8886780433f031a0020d0c1865c0833106199198ccc8866a0433803192030c98886500432b03196020c680c6360831e06,0x1c2820dc0086e606374041bb830de4886cc0c368221b5010db40c6dc0835b031ae020d7c186c244363021a8030d452c6a444354021ab818d60106880c34541,0x1db010ee40c774083a7041d5030eb8087620639d021d0018e84107480c393061cb810e680c73608387021c5018e2c1071c0c390221be830dfc887020438403,0x1f6818fb8107e20c3e0061f2010f9c0c7d0083d5021ec018f64107b80c3dd4b1e4810f300c79a083d0061e8a08ef408780063c1041e2030f146c7640c3b333,0x2109190886084804427032140210580c82e0841a0620d9190706083c0440b0320602103c188260440202202819018108120c3f4031fa820fe0187f8043ea02,0x226821140188a2464521822a0111048c8843044402223819120108960c4361821c0110ec0c8780843f062200d90b41885c4642f182188110d00c86a0842006,0x23d1191ec608fa04480032408211bc0c8e0084730623a1191d4608ee0446206231919190608cc044690323502115c8c8b03045a0222e819178108c20c44c03,0x25b8392e01094c9a4ab07256021264609360449e0324f821288189464648e042488312488c926304950224c01920c0890c064870424503122c8c9183047906,0x28d021429d0a1a0e50e0427e0393f410a08784f30727a0213dcd89f05a4fb6f2760393b4109b60e4dc0426a839358109b24e4da1b26703933c1097a0e4be04,0x2be0d95fc2cada16570072b882157c1cac0085670b2ab0595641cab40854b3b2a703953c10a7c085480729b0394dc10a600e5310428f83948010a2ce251907,0x2e40216dc10b7c165c1072d60596bc1cb60085a60b2d48396a810b2c08599362cd1696742cb400e58c0b2c783964010b0a16588072c48215dc1caf00857b27,0x30c03986410c0c0e6070430588983850bf4225fd1430003980410be6165f6072fb8217941cbcc085ed0b2ee05977c1cbc0085cd072e70217542cb88165c707,0x32ca6996c50c8e2264a1432683993810c780e63d0432088991050c60226331431b0398dc10c4a08629113160a18bc1cc362861e0730f82188c44c242261514,0x347039a3c10cfa0e67e04340939a0844d0a286731433b0399dc10cf62267c403350899b450ce00e6710432e0a197c1ccc00866411332c0194c1cca80865811,0x368821afc10d883a6c674364839ad4f0d700e6b90435f0e9aa8d8d56226ae14358839ac810d400e6a104352889aa050d280e6950434c889a7050d102268b14,0x38e839c7810e431470c07386821c4874e02087061d385839be81cdf6087001d3778e9bc4ecde80e6f504371839b9010dd23a6d71d36e039b7410d963a6d007,0x3af861d881cec60874e1d3a8379d4c1cea808757363ac169d0c10e903a74d0739e0e9d041ce840872e273978d9cc074e6a0e73604391839c9010e523a7181d,0x3d3821eb830f36087a20c3d2839e4430f280e795043c2969e2030f160e78c043c79b1de81cef6087820c3b7821dd830ef20e7650c3b4039da410eb64e75c1b,0x402b8a0201cfe80e7f5043fe061fac30fdc0e7ef043ee839f7810fca187d80c3ed839f7010f96187ce073e7821ef41cf7c087c50c3da061edc1cf70087a607,0x4250220e01d0720883c1e41f1120b01d05a088301e4191120808904a0e826044148f20501d02a088181e40d1120248901c0e80f044090f1ff8110023c80322,0x43c0f21e8890fe0e8800443703a1bc110e43c874224308f21886d0c644868074348221581d0ae0885a1e42e11212c890a00e8510442a0f2108790884484907,0x46202232c4119c0e8b91045e03a2f411166208b60745b8222941d14c088ad1044e08227c1d1400888f0744802224c7912a448973c4420f2218891160e88c04,0x49182244c4122c0e917044838824281d2160890e274878da400412060e9040447903a3cc111f4208e91047603a3b4111b40e8db04471082344411a80e8d504,0x4b105a5941d2cc08954074aa8225648d2b81694a0b4a683a538112a44693f104a103a50c11264089391049e03a4a01d2520892c3649696a4c04123e2092207,0x4ca8226648d3381699f074c585a6381d31e08992544c991a6088d306929850b4c403a624112ec469774d4bc85a5f01d2fa0896b074b60225c08d2e61695f23,0x4ee05a77c1d3c0089cd234e805a74c1d3a8089c2074e182271c8d394169b7234dd05a6f41d37c089ac074d68226c48d368169a01b4d185a6981d34e089aa27,0x50f00a87c6d44418a100c50983a8501142e02a030450300a8283141a0e9f90c4fe03a7f411400029f0234f985a7d81d3ee089e20b4f283a798113d4469d923,0x532862940054a818a570752c02291c0549618a4e075278228e83147a0ea3e0452080a8c41d46408a350151c8628900544c60a280c51583a8b0114340ea1b04,0x55380aa4c1d52808a970154d862a1c1151402a8e0c54883a9f4315000ea810454200a9cc054ee18a7a0753d822998314d20ea6a0453680a9741d4bc08a6101,0x56d022b74055bc5cacb01566912b481d5a608ac107561022b140558e44ab40155b112aec1d57808aaa07555822ab80556044ab27154f112a80f15460eaa404,0x58f80ac2c1161c02b0f1b588112c541d6060eb040458380ac24895ec02af82257e83abf8115d60eaec0457780abc4895c044ae507573022ba4055a844ad907,0x5a6822d40056a820b57075a200ad20416960eb4c0459b882ce81d67608b3e0159683acb81166202b332259ac0ac841d64408b2501593912c58896360eb1c04,0x5c9822e580570a02b89105c603ae34116f60eb7c045bf80ae00b97024cb83105b8882dd01d6ea08b78015b183ad90116ce02b6b105ad082d741d6bc08b6101,0x5ed822f1c0579620bce075e7822eec0577836bbf105e103af0c117600ebb1045da00aee04174e20baa075d5822eb80573408b9d015d0882e901d71e20b9207,0x60803b044117fe0ec000460180b0108d80e16bf2015f991afd82d7f20ebfa045f403afa4117d802bed235f805af74417c00ebe1045f200af4c057ae20bda07,0x61a8230e00587246c3a4d61e05b0ac2d85c0ec2f0461900b0cc8d83c08c210161111b0942d8500ec140b60b83b0601183602c1c2360e9330240581446c0d0b,0x63a11b1d4c18c402c631b63305b1a41d8d408c570762c02316c058b846c5f0b62500b12c8d89c16c51076290231001d88208c440162291b1192589016c3407,0x6551732ac9992e02c9e0764f8232301191e02c902364985b2581d90416c85076430232240591446c760463c80b1e88d8fa16c800763605b1bc1d8e008c7301,0x67280b3986d9d80eced0466d03b36c119bc02cd40766a823360059860ecc40466380b2e01197602cbd4d66103b2bc0596676cb60765b8232941d94c08ca901,0x69b8234e805a4c08d2901696b8b4c01da3a02d217469203b49411a2078d130768a02345c05a140ed0b0468700b3f005a060ed040467903b3cc119ec02cf830,0x6bb8235e805ad202d6d0b6b803b5c411abc0ed5f046b100b5982daaa16d58076ac82357005a8e0ed48046a580b530b9a9a4cd4f0b69e03b4f411a8002d3607,0x6d603b6b411b6002db40b6cf80b68c2db4c0eda7046ca03b65411b3002d9a306ce05b62c2db1c0ed8f046c900b64c6db0002d840b6c383b62011ae616d7607,0x6f605b7bc1dbe008df3016f100b7982dbd20edea046ec03b76411bb802de00b6e580b73c2dba40edd3046e185b7181db8e08dca016da83b6d811b7202dbd0b,0x7128238a005c5222e2c1470d0a38741dc3c08e210171108b83411c2002e111170a0a385c1dc060ee040470380b82045c1628df7116fd0a37f41dbfc08e0101,0x7308a39901dca028e530772a02395c05cb022e460172388b92099c9428e4d077270238ec1dc7808e3f0172008b90c51c5c02e2f117190a38d41dc6c08e2407,0x744203a2851d1a0ee8e0473e03b9f411d0002e81117420a39c045ce300e731473b03b9dc11cf402e654d7338a39a81dcd608e6e0173788b96811cba02e5e11,0x76203bb1411d6802eb61d75d83baf011d5028eab07756023abc05d6022e9e0174f88ba80c1d4428ea507753023a4451d280ee950474c00ba6445d0c02e8711,0x77c80bbec75dfa76ee92e7750ebbbc1dde008ef30176f023b8405dc63aee80776a80bb5c75db80eedd0476503bb2c11d9c02ed01d7693a3af405d7e3aec13c,0x79d8dbcf075e5e0ef300479980bcd475e4402f241d79483bca811e300ef190478e00bc7875e180ef0d0478800bc4875dfe02f011d78303bc1c11dea0eef604,0x7b683bdb811ee202f75087b2043d9c1ded008f6b017ac80bd7421ec00ef61047a703bd3c11ea402f541d7ab40bd081de8608f46017a40ebcd81de6e08f3a01,0x7db843e9821f520efaa047d680be6821f3a0ef9e047d080be8d35f1c10f91077c9023e5405f0802f852e7c3133e2021f160ef8c047bd843df81defe08f8201,0x7f8043f6c05fb85cfdd267ef843f881dfc608fd1017e9983f5421fb00efd9047e383bf2011f9602fcc1b7e7843ef421f800efc1047e200bebc1df6008fb301,0x81082409006024030143080b0440641e03409008078048240300601a37010087fe023ffc0600611006077f9043fd41dfec08ff9017fdc1bfa01dfd208fec01,0x83480c154060acd50590882e03c174120960f04c0482780c14c2207e11042078218241180606a030390881e03c0f4120501102b078160240bc0603a1102007,0x84b8242680613c1108b268468442401e122090940184a974200221060f0840484380c1d8060f41107d0783f0241b01e0da090700183a044188220ca0f06604,0x86f0243840619a090d0018688dc350221ae0f0c20886283c31812192030b80185e0442fc1e180090ae078578242c80616c110a40885383c2a0121560309607,0x882824420062122310a4d8860443ec221fc0f0ff0488100c40c461dc090f10187908c3d4221f00f0e40887383c3a0121d6030ec11876934360c21b4110dd07,0x8a18444c806266231360889c83c4e81224e0f1280489580c4b04625a8112f0888d00c46c4623c11121078910244401e222091140188a88c45a022301110407,0x8b403c5a4122d80316d118b8044570462be11162078b1824598062a411155078ab024564062b423146118a48445301e29a091500189d83c4f01227e0314011,0x8d204469c1e35009194018cb0ec660223360f19c048c503c62c1231c031901d8c90445f4062fe3b181088c203c614122e60f174048bb80c5e0ba2f23b17b08,0x8ef0ec72c0639a3b1cf088e903c74c1237e371c01d8e10447141e38c091c9018da0246dc063723b1bb088df03c6a82235a0f1ae048d880c6cc76340031a21d,0x47ac223dc0f1ef048f900c7d0763c20f1e2048f280c79c763d2111d5088ec03c764123b8031dd6a]
private def m8Words11 : List ℕ := [0x1e0180f4100800c02c040178300cc0806c0602202012818098100520c0170200d01806c1003c0c00b330070100440c024080150600001000c0c0080800706,0x390101d40c0ec08064020338181a0100d60c06d2202d030170880bc0406103031020134080a0060510402a030158880840404503023020124180964403902,0x5701027408140060a10405203023c0c120080930604a0d82548812e0408502044018224101180c08d330471101ec0c0f80807f0604091020c080dc0c07022,0x6f0d8384081c8060e50406901834c101ac0c0d73306d01031c08194060cb040670302f418182040c4030628202c008166060b40405b8302980c14e080aa06,0x8e918420082160610c040878304408c222300fe0607f9184006020404105030830203d00c1ea080f80607c9183e8601f8040e7040750303b8081e2060dd06,0xa40c04d40c26c081390609d1184ec6027a04129230950c04b00825e06130040998304780c23e08122060919184906024c041131808a8104600c2320811c06,0xbf0305b40c2dc08171060ba810580182c804167030b40205580c2ae0815a060af0105281029a0c14e1b0a78c0544082a80613f020a101850c1028c0c14723,0xda8186d8103480c1a51b0d40106ac0c35808199030cd0206741833c661a1020c6018634103200c192760ca010604103080c188020c58185dc082f40617b04,0xfc0207980c3ce081ea060f70107640c3b4081dd060f0810740083a6061d4040eb83070c1038c0c1ca020e68186e0103760c1bf020e10186b81835e361b202,0x11d818898184540422d031170208700c43a0822006112010840104260c2170210d018818084120620a041068307f01840004203031020207c0183e8041f703,0x139010974184bc2226102132018994104a8042570312c02096c184b8222480612601093c0c4a00823c1b11f8109080c48608246061188208d01846a6623802,0x14a018a54105300c2991114e010a2c0851c0628f04149030a4c444fc0828106141088a1408510062740613a8889e0084f60627c041350189ac104dc0c26f11,0x16a818b0408588062c504164030b287456e062b80415d830af06c57a3a2bf02155830ab04455a802af02159018acc1053e222a076151010a940c54c082a906,0x17b810be80c5f6082fe061800e8bb4185de3a2f10217a018bd4105c6062e404173830ba4745d6042d60616c0e8b68085ba062de04165820b38185a03a2d202,0x1a0020d0c3465e1033207199820cd8346461a32708195038cac106320e31a0418e868c8420620103130718a020c5c346043a30402183818c20106160c30c33,0x1c1840dc8206ea0e376041bc868d9c346d61036e071b7820d68206ba0e35e041b0868d886c69e1a353081ab038d5c1068a0e346041a4868d34206781033f07,0x1d5968eb08875c103b1071ce840e801c742083a40d1d3110e483472844396081cc838e68107100e389041c6068e346c71c44390081bd838df0106fe1a3802d,0x1f2868f9c887a81a3d6221ec040f6c1c7b8083c8221e5040f341c79c083d10d1de820f0034784443c4081e3838ecc2076c0e3b7041dd068ef08874e083aa0d,0x20e039074108160e40c0420786904c207fe084020d2018d9018208120e3f4221fb040fe41c7f4083fd0d1f4820fb0347dc443f0081f9838f78207c20e3e204,0x2300691301089e1a4530822b0391082088a0e446042248690e01c8720843c0d2200410ac3485e10432072198210841c844084250d2148410543482c5a41908,0x2489192502092e0e498042418412181c90e0848a0d2459191e81c8f60847e0d2410411b4348e2104740723a82118c1c8c8084670d235841164208b80e45d04,0x2661193353499e104ba0d25d9192f8209820e4c2042580392c4109681a4b52325c0412908c94e104aa072558212b8349341049d0724f02128434944464900d,0x2788393c8109ea1a4f61b27c84139c209d40e4eb042770693bc8c9ba1a4de232708413901c9ca084d008269839350109ae1a4d82326ca4931c1c990084cb0d,0x29a0214dc34a761052a082968394b810a621a51d0829003948410a481a5130d28b8414681ca36085090728502143434a22104fc2327f8414081ca06085060d,0x2bf0695a810ada1a56e1b2b88415d01cabe10562072b182159834aaa1a559082ae03957410a960e54c042a786954c20a7e0e540042a186951534a8e1053307,0x2d68216c034b68105a2082d283969810b521a5980d2cc8d967020b3e0e5a0042c586963c20b240e593042c083960810b0a1a587832c48415dc20af40e57b04,0x2f98397d010bee1a5e50d2f48417b01cbda085d8082ed83977010bbe1a5ce072e782174834bac105c5082e403972410b981a5b7072dc0216ec34b7e105ac07,0x31a8398d810c721a625043140698b020c5e0e61a0830e83987810c421a6100d30a04185c1cc30086060730382182834c1c105f9072fd0217f434c02105f008,0x33d8219a020cd60e66c043378699c0b4cbc1a6620833283999810ca60e6540432b86996c20c8c1a6471b3250419341cc9c0863b0731e0218fc34c861063208,0x352821aa034d26086960d34b889a6100d341069d07344841a301cd1a086900d3488899fc34d002268180341841a181cd0e086730d33a0899d534cee1067a07,0x36e841b3034d9a226d008369839b5010d7e106c207361821b1834d8e226b40835b839ae010d761a6bc11355069aac44d5c106b107359021a7844d42106a407,0x381039c0c10e0c1a7081d385041bdc74df2106fc0737e821c0034dd80e6ed04378069bc444de8106e011371841b981cdce086ea0d36a839b5810db21a6da11,0x39f0e9d0020e5a0e72e04398869cc8b4e663a735083910e9c9020e4e0e72804395869c5c20e340e71b0438f069c7c6ce403a70c0d3870e9c4020e260e71404,0x3bb969d9420ed00e769043b6069db874eb61a75d1d3af841d881cec60874e083a8839d4810eaa1a7571d3a2069d1874e901074b073a6021ce01ce720873c0d,0x3eb021f3c1cfa0087c3073e2021ed0ecf6e0e7b8043d5039eac10f480e7a5043c9839e5010f14e278d073c7021dec1cef8087833c3b7b79dc81cee60877636,0x41583a0b011066168220b41283a098110280e8150440e05a02c2d01c0e80f0440205a01c1d010087f9073fd021fa01cfd2087e2073f1821f989cfce367d507,0x44603a1e02d0f60e87c0443885a1d01d0ea088630743202219c9d0d03686b0b42b03a15c110bc1684d0b42803a1441108c16849074250220d42d0700e83904,0x45d8222f89d17e228c2144570222c84516a288b8074518a22981d14e088ab1144d08a274511400e8a10444783a240111282289714441022214d910c5a8890b,0x48203a414111e2228f41447b83a3e0111ce6c8e8114758a23b81d1de088da1446e83a378111c4228d107469022358451b2288c5114640a232c1d198088ba07,0x4a90224f62927e3a944074a28224cc1d268089391d49383a4a01125a3a91c1d49083a48811222089151148c0a246c1d20e2890a0748582243c451fc2290114,0x4c90226007530a0e986044ba9e25e01d2f20897e1d4b496a5a8752d8de96f074b80225ccd92bc0e95f044b20ea54c112b03a95d074a513a52c6d2983a95107,0x4ec03a764113c0189cc044e98627581d38c189c9074e50226e01d372089c00c4d78626c81d366089a20c4d283a698113323a99b3b4cf03a67c113183a99107,0x51693a8b86d4325aa1c0c50f83a880114466ca0e075078228583140608a0a0c50683a7e4313f80e9fd044f793a7c06d3e6189f6074fb822798313d20e9ea04,0x53d0229a01d4d208a701052f8829881d4c608a50075288229604148e0ea48045259b2930b549e20a3e1052083a9081146420a350751b022898414520ea2a04,0xaaa07555822ac84154220aa407552822a481d52608a9a10544882a301d51a08a7c1053f83aa00114ec20a7907]

private theorem slice_ok_0 : checkM7M8Slice remChunk0 m7Words0 m8Words0 1259 = true := by decide +kernel
private theorem slice_ok_1 : checkM7M8Slice remChunk1 m7Words1 m8Words1 914 = true := by decide +kernel
private theorem slice_ok_2 : checkM7M8Slice remChunk2 m7Words2 m8Words2 351 = true := by decide +kernel
private theorem slice_ok_3 : checkM7M8Slice remChunk3 m7Words3 m8Words3 932 = true := by decide +kernel
private theorem slice_ok_4 : checkM7M8Slice remChunk4 m7Words4 m8Words4 854 = true := by decide +kernel
private theorem slice_ok_5 : checkM7M8Slice remChunk5 m7Words5 m8Words5 799 = true := by decide +kernel
private theorem slice_ok_6 : checkM7M8Slice remChunk6 m7Words6 m8Words6 466 = true := by decide +kernel
private theorem slice_ok_7 : checkM7M8Slice remChunk7 m7Words7 m8Words7 597 = true := by decide +kernel
private theorem slice_ok_8 : checkM7M8Slice remChunk8 m7Words8 m8Words8 545 = true := by decide +kernel
private theorem slice_ok_9 : checkM7M8Slice remChunk9 m7Words9 m8Words9 600 = true := by decide +kernel
private theorem slice_ok_10 : checkM7M8Slice remChunk10 m7Words10 m8Words10 693 = true := by decide +kernel
private theorem slice_ok_11 : checkM7M8Slice remChunk11 m7Words11 m8Words11 421 = true := by decide +kernel

private theorem m8_props_of_m6 {p : ℕ} (hlow : 100000000000000000 < p)
    (hn1 : NoneNested1 p) (hn2 : NoneNested2 p)
    (hm31 : (1916651182 : ℕ).testBit (p % 31) = true)
    (hm11 : (1594 : ℕ).testBit (p % 11) = true)
    (hmem : p % M6 ∈
      remChunk0 ++ remChunk1 ++ remChunk2 ++ remChunk3 ++ remChunk4 ++ remChunk5 ++
      remChunk6 ++ remChunk7 ++ remChunk8 ++ remChunk9 ++ remChunk10 ++ remChunk11) :
    Goal p ∨ m8Props p = true := by
  simp only [List.mem_append] at hmem
  rcases hmem with ((((((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11
  · exact sound_checkM7M8Slice remChunk0 m7Words0 m8Words0 1259 hlow hn1 hn2 hm31 hm11 slice_ok_0 h0
  · exact sound_checkM7M8Slice remChunk1 m7Words1 m8Words1 914 hlow hn1 hn2 hm31 hm11 slice_ok_1 h1
  · exact sound_checkM7M8Slice remChunk2 m7Words2 m8Words2 351 hlow hn1 hn2 hm31 hm11 slice_ok_2 h2
  · exact sound_checkM7M8Slice remChunk3 m7Words3 m8Words3 932 hlow hn1 hn2 hm31 hm11 slice_ok_3 h3
  · exact sound_checkM7M8Slice remChunk4 m7Words4 m8Words4 854 hlow hn1 hn2 hm31 hm11 slice_ok_4 h4
  · exact sound_checkM7M8Slice remChunk5 m7Words5 m8Words5 799 hlow hn1 hn2 hm31 hm11 slice_ok_5 h5
  · exact sound_checkM7M8Slice remChunk6 m7Words6 m8Words6 466 hlow hn1 hn2 hm31 hm11 slice_ok_6 h6
  · exact sound_checkM7M8Slice remChunk7 m7Words7 m8Words7 597 hlow hn1 hn2 hm31 hm11 slice_ok_7 h7
  · exact sound_checkM7M8Slice remChunk8 m7Words8 m8Words8 545 hlow hn1 hn2 hm31 hm11 slice_ok_8 h8
  · exact sound_checkM7M8Slice remChunk9 m7Words9 m8Words9 600 hlow hn1 hn2 hm31 hm11 slice_ok_9 h9
  · exact sound_checkM7M8Slice remChunk10 m7Words10 m8Words10 693 hlow hn1 hn2 hm31 hm11 slice_ok_10 h10
  · exact sound_checkM7M8Slice remChunk11 m7Words11 m8Words11 421 hlow hn1 hn2 hm31 hm11 slice_ok_11 h11

-- Section 5. Six-prime composite-modulus sieve beyond 127 (5.2055x extra CRT cut)

private def checkPrimeMaskAux (q mask : ℕ) (rules : List (ℕ × M6Rule)) : ℕ → Bool
  | 0 => true
  | j + 1 =>
    let cand := 278460 * j + 1
    let rq := cand % q
    ((rq == 0) || mask.testBit rq ||
      match rules.find? (fun pr => pr.1 == rq) with
      | none => false
      | some (_, ru) => checkM6Rule (278460 * q) cand ru) &&
    checkPrimeMaskAux q mask rules j

private def checkPrimeMask (q mask : ℕ) (rules : List (ℕ × M6Rule)) : Bool :=
  checkPrimeMaskAux q mask rules q

private theorem checkPrimeMaskAux_hit (q mask : ℕ) (rules : List (ℕ × M6Rule)) :
    ∀ n j : ℕ, j < n → checkPrimeMaskAux q mask rules n = true →
      let cand := 278460 * j + 1
      let rq := cand % q
      rq = 0 ∨ mask.testBit rq = true ∨
        ∃ ru, rules.find? (fun pr => pr.1 == rq) = some (rq, ru) ∧
          checkM6Rule (278460 * q) cand ru = true
  | 0, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, j, hj, hok => by
    unfold checkPrimeMaskAux at hok
    simp only [Bool.and_eq_true] at hok
    rcases hok with ⟨hcur, hrest⟩
    by_cases hjn : j = n
    · subst hjn
      simp only [Bool.or_eq_true, beq_iff_eq] at hcur
      rcases hcur with (h0 | hbit) | hfind
      · exact Or.inl h0
      · exact Or.inr (Or.inl hbit)
      · cases hf : rules.find? (fun pr => pr.1 == (278460 * j + 1) % q) with
        | none => rw [hf] at hfind; cases hfind
        | some pr =>
          rcases pr with ⟨rk, ru⟩
          rw [hf] at hfind
          have hrk : rk = (278460 * j + 1) % q := by
            have h := List.find?_some hf
            exact beq_iff_eq.mp (by simpa using h)
          subst hrk
          exact Or.inr (Or.inr ⟨ru, hf, hfind⟩)
    · exact checkPrimeMaskAux_hit q mask rules n j
        (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjn) hrest

private theorem sound_checkPrimeMask {p q mask : ℕ} {rules : List (ℕ × M6Rule)}
    (hq1 : 1 < q) (hqlt : q ≤ 100000000000000000)
    (hp : p.Prime) (hlow : 100000000000000000 < p) (hbase : p % 278460 = 1)
    (hn1 : NoneNested1 p) (hn2 : NoneNested2 p)
    (hok : checkPrimeMask q mask rules = true) :
    Goal p ∨ mask.testBit (p % q) = true := by
  let j := (p / 278460) % q
  have hq0 : 0 < q := by omega
  have hj : j < q := Nat.mod_lt _ hq0
  have hcand_lt : 278460 * j + 1 < 278460 * q := by
    have hj1 : j + 1 ≤ q := hj
    have hmul : 278460 * (j + 1) ≤ 278460 * q := Nat.mul_le_mul_left 278460 hj1
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have hp_decomp : p = (278460 * j + 1) + (278460 * q) * ((p / 278460) / q) := by
    have hd1 := Nat.div_add_mod p 278460
    have hd2 := Nat.div_add_mod (p / 278460) q
    have hsub : 278460 * (p / 278460) = 278460 * (q * ((p / 278460) / q) + j) := by
      dsimp [j]; rw [hd2]
    calc
      p = 278460 * (p / 278460) + p % 278460 := hd1.symm
      _ = 278460 * (q * ((p / 278460) / q) + j) + 1 := by rw [hsub, hbase]
      _ = (278460 * j + 1) + (278460 * q) * ((p / 278460) / q) := by rw [Nat.mul_add]; ring
  have hpM : p % (278460 * q) = 278460 * j + 1 := by
    conv => lhs; rw [hp_decomp]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcand_lt]
  have hpq_eq : (278460 * j + 1) % q = p % q := by
    rw [← hpM, Nat.mod_mod_of_dvd p (dvd_mul_left q 278460)]
  rcases checkPrimeMaskAux_hit q mask rules q j hj hok with h0 | hbit | ⟨ru, _, hchk⟩
  · rw [hpq_eq] at h0
    rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  · rw [hpq_eq] at hbit
    exact Or.inr hbit
  · have hpM_cong : p % (278460 * q) = (278460 * j + 1) % (278460 * q) := by
      rw [hpM, Nat.mod_eq_of_lt hcand_lt]
    exact Or.inl (sound_checkM6Rule hlow hn1 hn2 hpM_cong hchk)

private def mask139 : ℕ := 0x129df734ef77cff7fdbe7f3effdbdfffffe
private def rules139 : List (ℕ × M6Rule) := [(25, .branch2Quad 139 1 14), (30, .branch2Quad 139 7 2), (33, .branch1 7 1 4), (44, .branch2Quad 139 1 2), (50, .branch2Quad 139 2 14), (51, .branch2Quad 139 2 2), (59, .branch1 4 1 7), (60, .branch2Quad 139 14 2), (66, .branch1 7 2 2), (69, .nested1 2 14), (79, .branch2Quad 139 14 2), (88, .branch2Quad 139 2 2), (89, .branch2Quad 139 2 14), (95, .branch2Quad 139 1 2), (99, .branch1 2 2 7), (104, .nested1 4 7), (108, .branch2Lin 9 31 1 278), (109, .branch2Quad 139 7 2), (111, .branch1 28 1 1), (114, .branch2Quad 139 1 14), (115, .branch2Lin 29 5 6 139), (119, .nested1 7 4), (125, .branch1 14 2 1), (129, .nested1 14 2), (130, .nestedFixd2 278 9), (132, .branch1 7 4 1), (134, .nested1 28 1), (135, .branch1 4 7 1), (137, .branch1 2 14 1), (138, .nested1 1 28)]
private theorem check_139_ok : checkPrimeMask 139 mask139 rules139 = true := by decide +kernel
private def mask149 : ℕ := 0x2653dcf15fef6fd7fd8f7b7fcffeffeffeffe
private def rules149 : List (ℕ × M6Rule) := [(12, .branch2Quad 149 1 1), (24, .branch1 5 1 6), (36, .branch2Quad 149 3 1), (48, .branch1 5 2 3), (49, .branch1 2 5 3), (59, .branch1 3 2 5), (62, .branch2Quad 149 1 6), (67, .branch1 15 1 2), (72, .branch1 5 3 2), (73, .branch1 3 5 2), (74, .nested1 2 15), (77, .branch2Quad 149 6 1), (87, .branch2Quad 149 1 6), (89, .branch1 2 3 5), (96, .branch1 10 1 3), (99, .nested1 3 10), (104, .branch1 3 1 10), (113, .branch2Quad 149 3 1), (115, .branch1Shift 34 149 7), (117, .branch2Lin 14 32 1 447), (118, .branch1 6 1 5), (119, .nested1 5 6), (124, .nested1 6 5), (125, .branch2Quad 149 2 1), (129, .branch1 2 1 15), (134, .nested1 10 3), (135, .nestedFixd2 447 14), (137, .branch2Quad 149 1 1), (139, .nested1 15 2), (140, .branch1Shift 9 149 1), (143, .branch1 6 5 1), (144, .nested1 30 1), (146, .branch1 3 10 1), (147, .branch1 2 15 1), (148, .nested1 1 30)]
private theorem check_149_ok : checkPrimeMask 149 mask149 rules149 = true := by decide +kernel
private def mask157 : ℕ := 0x28f3cedf3f8ffb7bfefaddbffaba7fe6dbffffe
private def rules157 : List (ℕ × M6Rule) := [(22, .branch1 3 3 7), (25, .branch2Quad 314 3 21), (28, .branch2Quad 314 3 7), (31, .branch1 2 22 5), (32, .branch1 5 1 44), (43, .branch2Quad 314 1 7), (44, .branch2Quad 314 1 21), (46, .branch1 11 2 10), (50, .branch1 7 3 3), (52, .nested1 3 21), (54, .branch1 44 1 5), (66, .branch1 9 1 7), (69, .branch1 7 1 9), (73, .branch2Quad 314 9 7), (76, .branch1 5 22 2), (78, .nested2 157 2), (84, .branch2Quad 314 9 7), (94, .branch1 63 1 1), (99, .branch1 10 2 11), (102, .nested1 20 11), (112, .nested1 7 9), (113, .branch2Quad 314 1 21), (114, .branch2Quad 314 1 7), (122, .nested1 9 7), (123, .branch1Shift 34 157 7), (129, .branch2Quad 314 3 7), (132, .branch2Quad 314 3 21), (136, .branch1 21 3 1), (137, .nested1 55 4), (142, .nested1 21 3), (143, .branch1Shift 14 471 1), (148, .branch1 9 7 1), (149, .branch2Lin 59 8 1 471), (150, .branch1 7 9 1), (152, .nested1 63 1), (154, .branch1 3 21 1), (155, .branch2Lin 79 2 1 157), (156, .nested1 1 63)]
private theorem check_157_ok : checkPrimeMask 157 mask157 rules157 = true := by decide +kernel
private def mask167 : ℕ := 0x10b1a777d757cdefe6fff7dff7ffb3ffebf5ffffde
private def rules167 : List (ℕ × M6Rule) := [(5, .branch2Quad 1169 117 1), (25, .branch1 117 1 2), (27, .branch1 23 1 61), (34, .branch2Quad 1169 39 2), (36, .branch2Quad 1169 26 1), (50, .branch2Quad 334 1 1), (51, .branch2Quad 1169 9 1), (54, .branch2Quad 1169 3 2), (67, .branch2Quad 1169 2 1), (77, .nested1 13 18), (83, .nested2 167 2), (96, .branch1 9 1 26), (99, .branch1 61 1 23), (100, .branch1 67 1 1), (108, .nested2 1002 17), (113, .branch2Quad 1169 3 2), (116, .branch2Quad 1169 9 1), (117, .branch2Quad 334 1 1), (123, .branch2Lin 19 9 4 167), (125, .branch2Lin 4 42 1 167), (127, .branch1 26 1 9), (131, .branch2Quad 1169 26 1), (133, .branch2Quad 1169 39 2), (139, .nested1 6 39), (143, .nested2 167 7), (147, .branch1 2 1 117), (148, .branch2Lin 44 4 9 167), (150, .branch2Lin 59 17 1 1002), (153, .nested2 167 12), (154, .branch1 13 18 1), (155, .branch2Lin 14 12 1 167), (158, .branch1Shift 9 167 1), (160, .branch2Lin 24 7 1 167), (161, .branch1 6 39 1), (162, .nested1 67 1), (163, .nested2 167 42), (165, .branch2Lin 84 2 1 167), (166, .nested1 1 67)]
private theorem check_167_ok : checkPrimeMask 167 mask167 rules167 = true := by decide +kernel
private def mask179 : ℕ := 0x190d78df66adef177fd7fcdfb3ef371be77ff9ffdffe
private def rules179 : List (ℕ × M6Rule) := [(13, .branch2Quad 179 1 2), (25, .branch2Quad 179 3 6), (26, .branch2Quad 179 2 2), (39, .branch2Quad 179 3 2), (43, .branch2Quad 179 2 6), (44, .branch1 3 3 4), (50, .branch2Quad 179 6 6), (53, .branch1 47 1 16), (54, .branch1 5 1 43), (55, .branch2Quad 179 18 2), (59, .branch1 2 6 3), (62, .branch2Quad 179 9 2), (63, .branch1 43 1 5), (68, .branch2Quad 179 1 6), (74, .branch1 19 7 7), (75, .branch1 7 7 19), (78, .branch2Quad 179 6 2), (85, .branch1 9 2 2), (88, .branch1 3 6 2), (89, .nested1 2 18), (99, .branch1 4 1 9), (101, .branch2Quad 179 6 2), (111, .branch2Quad 179 1 6), (115, .branch2Lin 14 13 3 179), (117, .branch2Quad 179 9 2), (118, .branch1 4 3 3), (119, .nested1 3 12), (124, .branch2Quad 179 18 2), (129, .branch2Quad 179 6 6), (132, .branch1 9 1 4), (134, .nested1 4 9), (136, .branch2Quad 179 2 6), (139, .branch1 2 2 9), (140, .branch2Quad 179 3 2), (143, .branch1 36 1 1), (149, .nested1 6 6), (152, .branch1 16 1 47), (153, .branch2Quad 179 2 2), (154, .branch2Quad 179 3 6), (159, .nested1 9 4), (161, .branch1 18 2 1), (164, .nested1 12 3), (165, .branch2Lin 64 3 13 179), (166, .branch2Quad 179 1 2), (167, .branch1 12 3 1), (169, .nested1 18 2), (170, .branch1 9 4 1), (173, .branch1 6 6 1), (174, .nested1 36 1), (175, .branch1 4 9 1), (176, .branch1 3 12 1), (177, .branch1 2 18 1), (178, .nested1 1 36)]
private theorem check_179_ok : checkPrimeMask 179 mask179 rules179 = true := by decide +kernel
private def mask269 : ℕ := 0x262257b7fbeef7cfefff777a9ff7ef6ff9bf9dfbffdfdbbbfffdffdffffffffdffe
private def rules269 : List (ℕ × M6Rule) := [(13, .branch2Quad 1614 17 1), (49, .branch2Quad 269 2 1), (61, .branch2Quad 269 3 1), (78, .branch1 19 1 17), (82, .branch2Quad 269 3 6), (86, .branch2Quad 269 9 1), (89, .branch1 2 9 3), (97, .branch2Quad 269 18 1), (110, .branch1 49 28 2), (117, .branch2Quad 269 1 6), (121, .branch1 27 1 2), (122, .branch2Quad 269 6 1), (130, .branch1 9 3 2), (133, .branch1 3 9 2), (134, .nested1 2 27), (144, .branch1 5 1 226), (147, .branch2Quad 269 6 1), (152, .branch2Quad 269 1 6), (159, .branch2Quad 269 1 1), (169, .branch1 17 1 19), (170, .branch1 226 1 5), (172, .branch2Quad 269 18 1), (174, .nested1 17 19), (179, .nested1 3 18), (183, .branch2Quad 269 9 1), (187, .branch2Quad 269 3 6), (200, .branch2Lin 39 7 4 269), (208, .branch2Quad 269 3 1), (209, .branch1 2 3 9), (215, .branch1 54 1 1), (220, .branch2Quad 269 2 1), (224, .nested1 6 9), (230, .branch2Lin 69 4 7 269), (239, .nested1 9 6), (242, .branch1 27 2 1), (247, .branch1 2 28 49), (249, .branch1 2 1 27), (251, .branch1 18 3 1), (252, .branch1 17 19 1), (254, .nested1 18 3), (255, .branch1Shift 14 807 1), (256, .branch2Quad 1614 17 1), (258, .branch2Lin 49 11 1 538), (259, .nested1 27 2), (260, .branch1 9 6 1), (263, .branch1 6 9 1), (264, .nested1 54 1), (266, .branch1 3 18 1), (267, .branch1 2 27 1), (268, .nested1 1 54)]
private theorem check_269_ok : checkPrimeMask 269 mask269 rules269 = true := by decide +kernel

-- Section 6. Composite-shift divisor-rigidity laws (shifts 24, 34, 69, 99)

private theorem quad_shift_linear_trap {p r bm d u1 u2 : ℕ}
    (hr : 0 < r) (hhi_r : r ≤ 2 * p) (_hbm_pos : 0 < bm)
    (hbm : 5 * bm ∣ p + r) (hd : d ∣ (p + r) / (5 * bm))
    (hu1 : u1 ∣ bm) (hu2 : u2 ∣ bm)
    (htrap : r ∣ u1 * d + u2 ∨ r ∣ u1 * d + p * u2 ∨ r ∣ u2 + p * (u1 * d)) : Goal p := by
  obtain ⟨e, he⟩ := hd
  obtain ⟨q1, hq1⟩ := hu1
  obtain ⟨q2, hq2⟩ := hu2
  have h5bm : 5 * bm * ((p + r) / (5 * bm)) = p + r := Nat.mul_div_cancel' hbm
  let x := bm * ((p + r) / (5 * bm))
  have h5x : 5 * x = p + r := by
    dsimp [x]
    calc
      5 * (bm * ((p + r) / (5 * bm))) = 5 * bm * ((p + r) / (5 * bm)) := by ring
      _ = p + r := h5bm
  have hsub : 5 * x - p = r := by omega
  have hu1d_x : u1 * d ∣ x := ⟨q1 * e, by dsimp [x]; rw [he, hq1]; ring⟩
  have hu2_x : u2 ∣ x := ⟨q2 * ((p + r) / (5 * bm)), by dsimp [x]; rw [hq2]; ring⟩
  rcases htrap with h1 | h2 | h3
  · exact ⟨x, by omega, by omega, u1 * d, u2, hu1d_x, hu2_x, Or.inl (hsub.symm ▸ h1)⟩
  · exact ⟨x, by omega, by omega, u1 * d, u2, hu1d_x, hu2_x, Or.inr (hsub.symm ▸ h2)⟩
  · exact ⟨x, by omega, by omega, u2, u1 * d, hu2_x, hu1d_x, Or.inr (hsub.symm ▸ h3)⟩

private theorem quad_shift_cofactor_trap {p r bm d w u1 : ℕ}
    (hr : 0 < r) (hhi_r : r ≤ 2 * p) (_hbm_pos : 0 < bm)
    (hbm : 5 * bm ∣ p + r) (hd : d ∣ (p + r) / (5 * bm))
    (hw : w ∣ bm) (hu1 : u1 ∣ bm) (hcop : r.Coprime (5 * w * d))
    (htrap : r ∣ p + 5 * u1 * w * d ∨ r ∣ p ^ 2 + 5 * u1 * w * d ∨
      r ∣ p * (1 + 5 * u1 * w * d) ∨ r ∣ p + 5 * u1 * w * d ^ 2 ∨
      r ∣ p ^ 2 + 5 * u1 * w * d ^ 2 ∨ r ∣ p * (1 + 5 * u1 * w * d ^ 2)) : Goal p := by
  obtain ⟨e, he⟩ := hd
  obtain ⟨qw, hqw⟩ := hw
  obtain ⟨q1, hq1⟩ := hu1
  have h5bm : 5 * bm * ((p + r) / (5 * bm)) = p + r := Nat.mul_div_cancel' hbm
  let x := bm * ((p + r) / (5 * bm))
  have h5x : 5 * x = p + r := by
    dsimp [x]
    calc
      5 * (bm * ((p + r) / (5 * bm))) = 5 * bm * ((p + r) / (5 * bm)) := by ring
      _ = p + r := h5bm
  have hsub : 5 * x - p = r := by omega
  let b := qw * e
  have h5wdb : 5 * w * d * b = p + r := by
    dsimp [b]
    calc
      5 * w * d * (qw * e) = 5 * (w * qw) * (d * e) := by ring
      _ = 5 * bm * ((p + r) / (5 * bm)) := by rw [← hqw, ← he]
      _ = p + r := h5bm
  have hbx : b ∣ x := ⟨w * d, by dsimp [x, b]; rw [he, hqw]; ring⟩
  have hu1_x : u1 ∣ x := ⟨q1 * ((p + r) / (5 * bm)), by dsimp [x]; rw [hq1]; ring⟩
  have hu1d_x : u1 * d ∣ x := ⟨q1 * e, by dsimp [x]; rw [he, hq1]; ring⟩
  rcases htrap with h1 | h2 | h3 | h4 | h5 | h6
  · have hdiv : r ∣ u1 + b := by
      apply hcop.dvd_of_dvd_mul_left
      have hrew : 5 * w * d * (u1 + b) = (p + 5 * u1 * w * d) + r := by
        calc
          5 * w * d * (u1 + b) = 5 * u1 * w * d + 5 * w * d * b := by ring
          _ = 5 * u1 * w * d + (p + r) := by rw [h5wdb]
          _ = (p + 5 * u1 * w * d) + r := by ring
      rw [hrew]
      exact dvd_add h1 (dvd_refl r)
    exact ⟨x, by omega, by omega, u1, b, hu1_x, hbx, Or.inl (hsub.symm ▸ hdiv)⟩
  · have hdiv : r ∣ u1 + p * b := by
      apply hcop.dvd_of_dvd_mul_left
      have hrew : 5 * w * d * (u1 + p * b) = (p ^ 2 + 5 * u1 * w * d) + r * p := by
        calc
          5 * w * d * (u1 + p * b) = 5 * u1 * w * d + p * (5 * w * d * b) := by ring
          _ = 5 * u1 * w * d + p * (p + r) := by rw [h5wdb]
          _ = (p ^ 2 + 5 * u1 * w * d) + r * p := by ring
      rw [hrew]
      exact dvd_add h2 (dvd_mul_right r p)
    exact ⟨x, by omega, by omega, u1, b, hu1_x, hbx, Or.inr (hsub.symm ▸ hdiv)⟩
  · have hdiv : r ∣ b + p * u1 := by
      apply hcop.dvd_of_dvd_mul_left
      have hrew : 5 * w * d * (b + p * u1) = p * (1 + 5 * u1 * w * d) + r := by
        calc
          5 * w * d * (b + p * u1) = 5 * w * d * b + p * (5 * u1 * w * d) := by ring
          _ = (p + r) + p * (5 * u1 * w * d) := by rw [h5wdb]
          _ = p * (1 + 5 * u1 * w * d) + r := by ring
      rw [hrew]
      exact dvd_add h3 (dvd_refl r)
    exact ⟨x, by omega, by omega, b, u1, hbx, hu1_x, Or.inr (hsub.symm ▸ hdiv)⟩
  · have hdiv : r ∣ u1 * d + b := by
      apply hcop.dvd_of_dvd_mul_left
      have hrew : 5 * w * d * (u1 * d + b) = (p + 5 * u1 * w * d ^ 2) + r := by
        calc
          5 * w * d * (u1 * d + b) = 5 * u1 * w * d ^ 2 + 5 * w * d * b := by ring
          _ = 5 * u1 * w * d ^ 2 + (p + r) := by rw [h5wdb]
          _ = (p + 5 * u1 * w * d ^ 2) + r := by ring
      rw [hrew]
      exact dvd_add h4 (dvd_refl r)
    exact ⟨x, by omega, by omega, u1 * d, b, hu1d_x, hbx, Or.inl (hsub.symm ▸ hdiv)⟩
  · have hdiv : r ∣ u1 * d + p * b := by
      apply hcop.dvd_of_dvd_mul_left
      have hrew : 5 * w * d * (u1 * d + p * b) = (p ^ 2 + 5 * u1 * w * d ^ 2) + r * p := by
        calc
          5 * w * d * (u1 * d + p * b) = 5 * u1 * w * d ^ 2 + p * (5 * w * d * b) := by ring
          _ = 5 * u1 * w * d ^ 2 + p * (p + r) := by rw [h5wdb]
          _ = (p ^ 2 + 5 * u1 * w * d ^ 2) + r * p := by ring
      rw [hrew]
      exact dvd_add h5 (dvd_mul_right r p)
    exact ⟨x, by omega, by omega, u1 * d, b, hu1d_x, hbx, Or.inr (hsub.symm ▸ hdiv)⟩
  · have hdiv : r ∣ b + p * (u1 * d) := by
      apply hcop.dvd_of_dvd_mul_left
      have hrew : 5 * w * d * (b + p * (u1 * d)) = p * (1 + 5 * u1 * w * d ^ 2) + r := by
        calc
          5 * w * d * (b + p * (u1 * d)) = 5 * w * d * b + p * (5 * u1 * w * d ^ 2) := by ring
          _ = (p + r) + p * (5 * u1 * w * d ^ 2) := by rw [h5wdb]
          _ = p * (1 + 5 * u1 * w * d ^ 2) + r := by ring
      rw [hrew]
      exact dvd_add h6 (dvd_refl r)
    exact ⟨x, by omega, by omega, b, u1 * d, hbx, hu1d_x, Or.inr (hsub.symm ▸ hdiv)⟩

private def evalFiveTrap (r a k : ℕ) (divsBm : List ℕ) : Bool :=
  divsBm.any (fun u1 =>
    divsBm.any (fun u2 =>
      ((u1 * k + u2) % r == 0) ||
      ((u1 * k + a * u2) % r == 0) ||
      ((u2 + a * (u1 * k)) % r == 0))) ||
  divsBm.any (fun w =>
    (Nat.gcd r (5 * w * k) == 1) &&
    divsBm.any (fun u1 =>
      ((a + 5 * u1 * w * k) % r == 0) ||
      ((a ^ 2 + 5 * u1 * w * k) % r == 0) ||
      ((a * (1 + 5 * u1 * w * k)) % r == 0) ||
      ((a + 5 * u1 * w * k ^ 2) % r == 0) ||
      ((a ^ 2 + 5 * u1 * w * k ^ 2) % r == 0) ||
      ((a * (1 + 5 * u1 * w * k ^ 2)) % r == 0)))

private def checkRigidityFive (r bm a : ℕ) (divsBm allowedD : List ℕ) : Bool :=
  divsBm.all (fun u => bm % u == 0) &&
  (List.range r).all (fun k =>
    !(Nat.gcd k r == 1) || allowedD.any (· == k) || evalFiveTrap r a k divsBm)

private theorem evalFiveTrap_sound {p r bm d : ℕ} {divsBm : List ℕ}
    (hr : 0 < r) (hhi_r : r ≤ 2 * p) (hbm_pos : 0 < bm)
    (hbm : 5 * bm ∣ p + r) (hd : d ∣ (p + r) / (5 * bm))
    (hdivs : ∀ u ∈ divsBm, u ∣ bm)
    (heval : evalFiveTrap r (p % r) (d % r) divsBm = true) : Goal p := by
  unfold evalFiveTrap at heval
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at heval
  rcases heval with ⟨u1, hu1, u2, hu2, hlin⟩ | ⟨w, hw, hcop_mod, u1, hu1, hcof⟩
  · apply quad_shift_linear_trap hr hhi_r hbm_pos hbm hd (hdivs u1 hu1) (hdivs u2 hu2)
    rcases hlin with (h1 | h2) | h3
    · left
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, Nat.mul_mod u1 d r]
      simpa [Nat.add_mod, Nat.mul_mod] using h1
    · right; left
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, Nat.mul_mod u1 d r, Nat.mul_mod p u2 r]
      simpa [Nat.add_mod, Nat.mul_mod] using h2
    · right; right
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, Nat.mul_mod p (u1 * d) r, Nat.mul_mod u1 d r]
      simpa [Nat.add_mod, Nat.mul_mod] using h3
  · have hcop : r.Coprime (5 * w * d) := by
      unfold Nat.Coprime
      rw [Nat.gcd_rec, Nat.mul_mod (5 * w) d r]
      have hrec : (5 * w * (d % r)) % r = ((5 * w) % r * (d % r)) % r := by
        rw [Nat.mul_mod (5 * w) (d % r) r, Nat.mod_mod]
      rw [← hrec, ← Nat.gcd_rec]
      exact hcop_mod
    apply quad_shift_cofactor_trap hr hhi_r hbm_pos hbm hd (hdivs w hw) (hdivs u1 hu1) hcop
    rcases hcof with ((((h1 | h2) | h3) | h4) | h5) | h6
    · left
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, Nat.mul_mod (5 * u1 * w) d r]
      simpa [Nat.add_mod, Nat.mul_mod] using h1
    · right; left
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, Nat.pow_mod p 2 r, Nat.mul_mod (5 * u1 * w) d r]
      simpa [Nat.add_mod, Nat.mul_mod, Nat.pow_mod] using h2
    · right; right; left
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.mul_mod p (1 + 5 * u1 * w * d) r, Nat.add_mod 1, Nat.mul_mod (5 * u1 * w) d r]
      simpa [Nat.add_mod, Nat.mul_mod] using h3
    · right; right; right; left
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, Nat.mul_mod (5 * u1 * w) (d ^ 2) r, Nat.pow_mod d 2 r]
      simpa [Nat.add_mod, Nat.mul_mod, Nat.pow_mod] using h4
    · right; right; right; right; left
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, Nat.pow_mod p 2 r, Nat.mul_mod (5 * u1 * w) (d ^ 2) r, Nat.pow_mod d 2 r]
      simpa [Nat.add_mod, Nat.mul_mod, Nat.pow_mod] using h5
    · right; right; right; right; right
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.mul_mod p (1 + 5 * u1 * w * d ^ 2) r, Nat.add_mod 1,
        Nat.mul_mod (5 * u1 * w) (d ^ 2) r, Nat.pow_mod d 2 r]
      simpa [Nat.add_mod, Nat.mul_mod, Nat.pow_mod] using h6

private theorem rigidity_five_from_grid {p r bm d : ℕ} {divsBm allowedD : List ℕ}
    (hgrid : checkRigidityFive r bm (p % r) divsBm allowedD = true)
    (hr : 0 < r) (hhi_r : r ≤ 2 * p) (hbm_pos : 0 < bm)
    (hcop_pr : r.Coprime p) (hbm : 5 * bm ∣ p + r)
    (hno : ¬ Goal p) (hd : d ∣ (p + r) / (5 * bm)) : (d % r) ∈ allowedD := by
  unfold checkRigidityFive at hgrid
  simp only [Bool.and_eq_true, List.all_eq_true] at hgrid
  rcases hgrid with ⟨hdivs_ok, hrange⟩
  have hdivs : ∀ u ∈ divsBm, u ∣ bm := fun u hu =>
    Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp (hdivs_ok u hu))
  have hcop_dr : (d % r).Coprime r := by
    obtain ⟨e, he⟩ := hd
    have hmul : 5 * bm * (d * e) = p + r := by
      rw [← he]
      exact Nat.mul_div_cancel' hbm
    have hcop_d : d.Coprime r := by
      let g := d.gcd r
      have h1 : g ∣ d := Nat.gcd_dvd_left _ _
      have h2 : g ∣ r := Nat.gcd_dvd_right _ _
      have hpr : g ∣ p + r := by
        rw [← hmul]
        exact dvd_trans h1 (dvd_trans (dvd_mul_right d e) (dvd_mul_left (d * e) (5 * bm)))
      have hgp : g ∣ p := (Nat.dvd_add_left h2).mp hpr
      exact Nat.dvd_one.mp (hcop_pr.gcd_eq_one ▸ Nat.dvd_gcd h2 hgp)
    unfold Nat.Coprime at hcop_d ⊢
    rw [Nat.gcd_comm d r, Nat.gcd_rec] at hcop_d
    exact hcop_d
  have hk_lt : d % r < r := Nat.mod_lt d hr
  have hcell := hrange (d % r) (List.mem_range.mpr hk_lt)
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, List.any_eq_true,
    beq_iff_eq] at hcell
  rcases hcell with (hnotcop | ⟨s, hs, hks⟩) | htrap
  · exact False.elim (hnotcop hcop_dr)
  · exact hks ▸ hs
  · exact False.elim (hno (evalFiveTrap_sound hr hhi_r hbm_pos hbm hd hdivs htrap))

private theorem rig24_ok :
    checkRigidityFive 24 1 13 [1] [1, 5, 13, 17] = true := rfl
private theorem rig34_ok :
    checkRigidityFive 34 2387 1 [1, 7, 11, 31, 77, 217, 341, 2387] [1, 11, 31] = true := rfl
private theorem rig69_ok :
    checkRigidityFive 69 406 1 [1, 2, 7, 14, 29, 58, 203, 406] [1, 22, 50, 65] = true := rfl
private theorem rig99_ok :
    checkRigidityFive 99 620 82 [1, 2, 4, 5, 10, 20, 31, 62, 124, 155, 310, 620] [1, 5, 25, 50] = true := rfl

private theorem rigidity_shift24_mod13 {p d : ℕ} (hp : 12 ≤ p) (h120 : p % 120 = 61)
    (hno : ¬ Goal p) (hd : d ∣ (p + 24) / 5) : d % 24 ∈ ([1, 5, 13, 17] : List ℕ) := by
  have hp24 : p % 24 = 13 := by omega
  have hcop : (24 : ℕ).Coprime p := by rw [Nat.Coprime, Nat.gcd_rec, hp24]; decide
  have hgrid : checkRigidityFive 24 1 (p % 24) [1] [1, 5, 13, 17] = true := by
    rw [hp24]; exact rig24_ok
  exact rigidity_five_from_grid (r := 24) (bm := 1) hgrid
    (by decide) (by omega) (by decide) hcop (Nat.dvd_of_mod_eq_zero (by omega)) hno hd

private theorem rigidity_shift34_three_class {p d : ℕ} (hp : 17 ≤ p)
    (h34 : p % 34 = 1) (h35 : p % 35 = 1) (h11 : p % 11 = 10) (h31 : p % 31 = 28)
    (hno : ¬ Goal p) (hd : d ∣ (p + 34) / 11935) : d % 34 ∈ ([1, 11, 31] : List ℕ) := by
  have hcop : (34 : ℕ).Coprime p := by rw [Nat.Coprime, Nat.gcd_rec, h34]; decide
  have h1 : 35 ∣ p + 34 := Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h35])
  have h2 : 11 ∣ p + 34 := Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h11])
  have h3 : 31 ∣ p + 34 := Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h31])
  have h385 : 385 ∣ p + 34 := by
    rw [show (385 : ℕ) = 35 * 11 by decide]
    exact (by decide : Nat.Coprime 35 11).mul_dvd_of_dvd_of_dvd h1 h2
  have h11935 : 5 * 2387 ∣ p + 34 := by
    rw [show (5 * 2387 : ℕ) = 385 * 31 by decide]
    exact (by decide : Nat.Coprime 385 31).mul_dvd_of_dvd_of_dvd h385 h3
  have hle : 34 ≤ 2 * p := Nat.le_trans (by decide : 34 ≤ 2 * 17) (Nat.mul_le_mul_left 2 hp)
  rw [show (11935 : ℕ) = 5 * 2387 by decide] at hd
  have hgrid : checkRigidityFive 34 2387 (p % 34)
      [1, 7, 11, 31, 77, 217, 341, 2387] [1, 11, 31] = true := by
    rw [h34]; exact rig34_ok
  exact rigidity_five_from_grid (r := 34) (bm := 2387) hgrid (by decide) hle (by decide) hcop h11935 hno hd

private theorem rigidity_shift69_four_class {p d : ℕ} (hp : 35 ≤ p)
    (h69 : p % 69 = 1) (h70 : p % 70 = 1) (h29 : p % 29 = 18)
    (hno : ¬ Goal p) (hd : d ∣ (p + 69) / 2030) : d % 69 ∈ ([1, 22, 50, 65] : List ℕ) := by
  have hcop : (69 : ℕ).Coprime p := by rw [Nat.Coprime, Nat.gcd_rec, h69]; decide
  have h2030 : 5 * 406 ∣ p + 69 :=
    (by decide : Nat.Coprime 70 29).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
  have hgrid : checkRigidityFive 69 406 (p % 69)
      [1, 2, 7, 14, 29, 58, 203, 406] [1, 22, 50, 65] = true := by
    rw [h69]; exact rig69_ok
  exact rigidity_five_from_grid (r := 69) (bm := 406) hgrid (by decide) (by omega) (by decide) hcop h2030 hno hd

private theorem rigidity_shift99_four_class {p d : ℕ} (hp : 50 ≤ p)
    (h99 : p % 99 = 82) (h100 : p % 100 = 1) (h31 : p % 31 = 25)
    (hno : ¬ Goal p) (hd : d ∣ (p + 99) / 3100) : d % 99 ∈ ([1, 5, 25, 50] : List ℕ) := by
  have hcop : (99 : ℕ).Coprime p := by rw [Nat.Coprime, Nat.gcd_rec, h99]; decide
  have h3100 : 5 * 620 ∣ p + 99 :=
    (by decide : Nat.Coprime 100 31).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
  have hgrid : checkRigidityFive 99 620 (p % 99)
      [1, 2, 4, 5, 10, 20, 31, 62, 124, 155, 310, 620] [1, 5, 25, 50] = true := by
    rw [h99]; exact rig99_ok
  exact rigidity_five_from_grid (r := 99) (bm := 620) hgrid (by decide) (by omega) (by decide) hcop h3100 hno hd

-- Section 7. Reduction hypotheses and main theorem

def H1 : Prop :=
  ∀ p : ℕ, 1000000000000000000 < p → p ≤ 1500000000000000000 → p % 278460 = 1 →
    p % 25 ∈ [1, 6, 21] → p % 49 ∈ [1, 8, 36, 43] → p % 128 ≠ 93 → p % 128 ≠ 117 →
    (∀ s d : ℕ, 0 < s → 0 < d → d ∣ s * p + 1 → ¬(5 * s ∣ d + 1 ∨ 5 * s ∣ p + d)) →
    ([(11,1594),(19,3206),(23,82),(29,6588774),(31,1916651182),(37,12048781294),(41,1316410451454),(43,340796454),(47,1241303925602),(53,0x44359fadef9ae),(59,0x84126c650977e),(61,0x1b8d7f2ef18fcffe),(67,0x32cb623ca5bfba9e),(71,0x673ec7797ffbb77ffe),(73,0x2b36867fa4181ebb7e),(79,0x131d27bfff75fdf7eafe),(83,0x10a4b26feb575dee337be),(89,0x26620be17ca47b58669ffe),(97,0x2ae3570e7aee55baeb2ffbfe),(101,0x1b8d1bf2f276ff73afbf3feefe),(103,0x2bcb6db6febf2c5eadfbdfffe),(107,0x125d6a9f6267d7febd77dcdffe),(109,0x673792f3e9fcd9cef7f7d63fffe),(113,0x66e09b6ffbfff6bfdffdf87f5e7e),(127,0x37a275b6e736dfd7fbff257dfe7dffe),(139,0x129df734ef77cff7fdbe7f3effdbdfffffe),(149,0x2653dcf15fef6fd7fd8f7b7fcffeffeffeffe),(157,0x28f3cedf3f8ffb7bfefaddbffaba7fe6dbffffe),(167,0x10b1a777d757cdefe6fff7dff7ffb3ffebf5ffffde),(179,0x190d78df66adef177fd7fcdfb3ef371be77ff9ffdffe),(269,0x262257b7fbeef7cfefff777a9ff7ef6ff9bf9dfbffdfdbbbfffdffdffffffffdffe)] : List (ℕ × ℕ)).all (fun v => v.2.testBit (p % v.1)) = true →
    ∃ x : ℕ, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ a b : ℕ,
      a ∣ x ∧ b ∣ x ∧ ((5 * x - p) ∣ a + b ∨ (5 * x - p) ∣ a + p * b)

def H2 : Prop :=
  ∀ p : ℕ, 1500000000000000000 < p → p ≤ 2000000000000000000 → p % 278460 = 1 →
    p % 25 ∈ [1, 6, 21] → p % 49 ∈ [1, 8, 36, 43] → p % 128 ≠ 93 → p % 128 ≠ 117 →
    (∀ s d : ℕ, 0 < s → 0 < d → d ∣ s * p + 1 → ¬(5 * s ∣ d + 1 ∨ 5 * s ∣ p + d)) →
    ([(11,1594),(19,3206),(23,82),(29,6588774),(31,1916651182),(37,12048781294),(41,1316410451454),(43,340796454),(47,1241303925602),(53,0x44359fadef9ae),(59,0x84126c650977e),(61,0x1b8d7f2ef18fcffe),(67,0x32cb623ca5bfba9e),(71,0x673ec7797ffbb77ffe),(73,0x2b36867fa4181ebb7e),(79,0x131d27bfff75fdf7eafe),(83,0x10a4b26feb575dee337be),(89,0x26620be17ca47b58669ffe),(97,0x2ae3570e7aee55baeb2ffbfe),(101,0x1b8d1bf2f276ff73afbf3feefe),(103,0x2bcb6db6febf2c5eadfbdfffe),(107,0x125d6a9f6267d7febd77dcdffe),(109,0x673792f3e9fcd9cef7f7d63fffe),(113,0x66e09b6ffbfff6bfdffdf87f5e7e),(127,0x37a275b6e736dfd7fbff257dfe7dffe),(139,0x129df734ef77cff7fdbe7f3effdbdfffffe),(149,0x2653dcf15fef6fd7fd8f7b7fcffeffeffeffe),(157,0x28f3cedf3f8ffb7bfefaddbffaba7fe6dbffffe),(167,0x10b1a777d757cdefe6fff7dff7ffb3ffebf5ffffde),(179,0x190d78df66adef177fd7fcdfb3ef371be77ff9ffdffe),(269,0x262257b7fbeef7cfefff777a9ff7ef6ff9bf9dfbffdfdbbbfffdffdffffffffdffe)] : List (ℕ × ℕ)).all (fun v => v.2.testBit (p % v.1)) = true →
    ∃ x : ℕ, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ a b : ℕ,
      a ∣ x ∧ b ∣ x ∧ ((5 * x - p) ∣ a + b ∨ (5 * x - p) ∣ a + p * b)

def H3 : Prop :=
  ∀ k:ℕ, let p:=1260*k+1
  p.Prime→p%278460=1→2*10^18<p→
  p%25∈[1,6,21]→p%49∈[1,8,36,43]→p%128≠93→p%128≠117→
  (p%49=36→p%25=21∧p%23≠6)→(p%49=8→p%11≠9)→(p%49=43→p%11≠5)→
  (p%25=6→p%11≠3∧p%11≠10∧p%19≠7∧p%19≠11)→(p%25=21→p%19≠10∧p%19≠11)→
  (p%23=4→p%19≠7∧p%19≠11)→(p%23=6→p%19=1∨p%19=2)→
  (∀ q,q∣252*k+1→q%4≠3)→(∀ q,q∣126*k+1→q%9=1)→(∀ q,q∣84*k+1→q%14=1)→
  (∀ d,d∣(p+1)/2→d%5=1)→(∀ d,d∣(p+5)/6→d%5=1)→(∀ d,d∣(p^2+5)/6→d%5=1)→
  (∀ d,d∣(2*p+1)/3→d%10=1)→(∀ d,d∣p+2→d%10=1∨d%10=3)→
  (p%120=61→∀ d,d∣(p+24)/5→d%24∈[1,5,13,17])→
  (p%34=1→p%11=10→p%31=28→∀ d,d∣(p+34)/11935→d%34∈[1,11,31])→
  (p%69=1→p%29=18→∀ d,d∣(p+69)/2030→d%69∈[1,22,50,65])→
  (p%99=82→p%100=1→p%31=25→∀ d,d∣(p+99)/3100→d%99∈[1,5,25,50])→
  (∀ r:ℕ,r%5=4→¬(r∣p+1∨r∣p+5∨r∣p^2+5))→
  (∀ s d:ℕ,0<s→0<d→d∣s*p+1→¬(5*s∣d+1∨5*s∣p+d))→
  ([(11,1594),(19,3206),(23,82),(29,6588774),(31,1916651182),(37,12048781294),(41,1316410451454),(43,340796454),(47,1241303925602),(53,0x44359fadef9ae),(59,0x84126c650977e),(61,0x1b8d7f2ef18fcffe),(67,0x32cb623ca5bfba9e),(71,0x673ec7797ffbb77ffe),(73,0x2b36867fa4181ebb7e),(79,0x131d27bfff75fdf7eafe),(83,0x10a4b26feb575dee337be),(89,0x26620be17ca47b58669ffe),(97,0x2ae3570e7aee55baeb2ffbfe),(101,0x1b8d1bf2f276ff73afbf3feefe),(103,0x2bcb6db6febf2c5eadfbdfffe),(107,0x125d6a9f6267d7febd77dcdffe),(109,0x673792f3e9fcd9cef7f7d63fffe),(113,0x66e09b6ffbfff6bfdffdf87f5e7e),(127,0x37a275b6e736dfd7fbff257dfe7dffe),(139,0x129df734ef77cff7fdbe7f3effdbdfffffe),(149,0x2653dcf15fef6fd7fd8f7b7fcffeffeffeffe),(157,0x28f3cedf3f8ffb7bfefaddbffaba7fe6dbffffe),(167,0x10b1a777d757cdefe6fff7dff7ffb3ffebf5ffffde),(179,0x190d78df66adef177fd7fcdfb3ef371be77ff9ffdffe),(269,0x262257b7fbeef7cfefff777a9ff7ef6ff9bf9dfbffdfdbbbfffdffdffffffffdffe)]:List (ℕ×ℕ)).all (fun v=>v.2.testBit (p%v.1))=true→
  ¬(∃ c a:ℕ,c*a∣(p+19)/20∧(c%19=7∨c%19=11)∧a%19≠1∧a%19≠7∧a%19≠11)→
  ∃ x:ℕ,p<5*x∧5*x≤3*p∧∃ a b:ℕ,a∣x∧b∣x∧((5*x-p)∣a+b∨(5*x-p)∣a+p*b)

theorem main : H1 → H2 → H3 → OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 htail k p hp hbase hlow hn25_11 hn25_16 hn49_22 hn49_29 h4d h9 h14 hrp1 hrp5 hrpsq5 hr2p1 hrp2 hadapt hnested hmasks hmod19
  have hlow17 : 100000000000000000 < p := by clear * - hlow; omega
  have hn1 : NoneNested1 p := fun s d hs hd hdvd hdiv => hnested s d hs hd hdvd (Or.inl hdiv)
  have hn2 : NoneNested2 p := fun s d hs hd hdvd hdiv => hnested s d hs hd hdvd (Or.inr hdiv)
  have hcopy := hmasks
  rcases (Bool.and_eq_true _ _).mp hcopy with ⟨hm11, hcopy⟩
  rcases (Bool.and_eq_true _ _).mp hcopy with ⟨hm19, hcopy⟩
  rcases (Bool.and_eq_true _ _).mp hcopy with ⟨hm23, hcopy⟩
  rcases (Bool.and_eq_true _ _).mp hcopy with ⟨hm29, hcopy⟩
  rcases (Bool.and_eq_true _ _).mp hcopy with ⟨hm31, _⟩
  rcases m6_cover_354 hlow17 hbase hn25_11 hn25_16 hn49_22 hn49_29 hm19 hm23 hm29 hn1 hn2 with hg | hm6
  · exact hg
  rcases m8_props_of_m6 hlow17 hn1 hn2 hm31 hm11 hm6 with hg | hm8p
  · exact hg
  have hp3 : p % 3 = 1 := by rw [← Nat.mod_mod_of_dvd p (by decide : 3 ∣ 278460), hbase]
  have hp35 : p % 35 = 1 := by rw [← Nat.mod_mod_of_dvd p (by decide : 35 ∣ 278460), hbase]
  have hp70 : p % 70 = 1 := by rw [← Nat.mod_mod_of_dvd p (by decide : 70 ∣ 278460), hbase]
  by_cases h128_93 : p % 128 = 93
  · exact sol_mod128_93_117 (by clear * - hlow; omega) hp3 hn1 (Or.inl h128_93)
  by_cases h128_117 : p % 128 = 117
  · exact sol_mod128_93_117 (by clear * - hlow; omega) hp3 hn1 (Or.inr h128_117)
  rcases sound_checkPrimeMask (q := 139) (mask := mask139) (rules := rules139) (by decide) (by decide) hp hlow17 hbase hn1 hn2 check_139_ok with hg | hm139
  · exact hg
  rcases sound_checkPrimeMask (q := 149) (mask := mask149) (rules := rules149) (by decide) (by decide) hp hlow17 hbase hn1 hn2 check_149_ok with hg | hm149
  · exact hg
  rcases sound_checkPrimeMask (q := 157) (mask := mask157) (rules := rules157) (by decide) (by decide) hp hlow17 hbase hn1 hn2 check_157_ok with hg | hm157
  · exact hg
  rcases sound_checkPrimeMask (q := 167) (mask := mask167) (rules := rules167) (by decide) (by decide) hp hlow17 hbase hn1 hn2 check_167_ok with hg | hm167
  · exact hg
  rcases sound_checkPrimeMask (q := 179) (mask := mask179) (rules := rules179) (by decide) (by decide) hp hlow17 hbase hn1 hn2 check_179_ok with hg | hm179
  · exact hg
  rcases sound_checkPrimeMask (q := 269) (mask := mask269) (rules := rules269) (by decide) (by decide) hp hlow17 hbase hn1 hn2 check_269_ok with hg | hm269
  · exact hg
  have hmasks31 : ([(11,1594),(19,3206),(23,82),(29,6588774),(31,1916651182),(37,12048781294),(41,1316410451454),(43,340796454),(47,1241303925602),(53,0x44359fadef9ae),(59,0x84126c650977e),(61,0x1b8d7f2ef18fcffe),(67,0x32cb623ca5bfba9e),(71,0x673ec7797ffbb77ffe),(73,0x2b36867fa4181ebb7e),(79,0x131d27bfff75fdf7eafe),(83,0x10a4b26feb575dee337be),(89,0x26620be17ca47b58669ffe),(97,0x2ae3570e7aee55baeb2ffbfe),(101,0x1b8d1bf2f276ff73afbf3feefe),(103,0x2bcb6db6febf2c5eadfbdfffe),(107,0x125d6a9f6267d7febd77dcdffe),(109,0x673792f3e9fcd9cef7f7d63fffe),(113,0x66e09b6ffbfff6bfdffdf87f5e7e),(127,0x37a275b6e736dfd7fbff257dfe7dffe),(139,0x129df734ef77cff7fdbe7f3effdbdfffffe),(149,0x2653dcf15fef6fd7fd8f7b7fcffeffeffeffe),(157,0x28f3cedf3f8ffb7bfefaddbffaba7fe6dbffffe),(167,0x10b1a777d757cdefe6fff7dff7ffb3ffebf5ffffde),(179,0x190d78df66adef177fd7fcdfb3ef371be77ff9ffdffe),(269,0x262257b7fbeef7cfefff777a9ff7ef6ff9bf9dfbffdfdbbbfffdffdffffffffdffe)] : List (ℕ × ℕ)).all (fun v => v.2.testBit (p % v.1)) = true := by
    have hsplit : ([(11,1594),(19,3206),(23,82),(29,6588774),(31,1916651182),(37,12048781294),(41,1316410451454),(43,340796454),(47,1241303925602),(53,1199953646909870),(59,2323434605418366),(61,1985382850338213886),(67,3660127134787025566),(71,1904538357533391683582),(73,797138963237194087294),(79,90262783041431104121598),(83,1257535800131589224216510),(89,46402192222904349991804926),(97,13273207686545552178548833278),(101,2182831562552451984409652883198),(103,216860567636961620407049125886),(107,1455017929978556743660452241406),(109,130843201112486896233670779338750),(113,2086600993532989567688276864622206),(127,4621942462016224766375262665568673790)] : List (ℕ × ℕ)).all (fun v => v.2.testBit (p % v.1)) = true := hmasks
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hsplit ⊢
    rcases hsplit with ⟨m11, m19, m23, m29, m31, m37, m41, m43, m47, m53, m59, m61, m67, m71, m73, m79, m83, m89, m97, m101, m103, m107, m109, m113, m127⟩
    exact ⟨m11, m19, m23, m29, m31, m37, m41, m43, m47, m53, m59, m61, m67, m71, m73, m79, m83, m89, m97, m101, m103, m107, m109, m113, m127, hm139, hm149, hm157, hm167, hm179, hm269⟩
  unfold m8Props at hm8p
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq, beq_eq_false_iff_ne] at hm8p
  rcases hm8p with ⟨⟨⟨⟨⟨⟨⟨⟨hp25_b, hp49_b⟩, h49_36⟩, h49_8⟩, h49_43⟩, h25_6⟩, h25_21⟩, h23_4⟩, h23_6⟩
  have hp25_mem : p % 25 ∈ ([1, 6, 21] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hp25_b with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hp49_mem : p % 49 ∈ ([1, 8, 36, 43] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hp49_b with ((h | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hm8_49_36 : p % 49 = 36 → p % 25 = 21 ∧ p % 23 ≠ 6 := fun h => h49_36.resolve_left (not_not.mpr h)
  have hm8_49_8 : p % 49 = 8 → p % 11 ≠ 9 := fun h => h49_8.resolve_left (not_not.mpr h)
  have hm8_49_43 : p % 49 = 43 → p % 11 ≠ 5 := fun h => h49_43.resolve_left (not_not.mpr h)
  have hm8_25_6 : p % 25 = 6 → p % 11 ≠ 3 ∧ p % 11 ≠ 10 ∧ p % 19 ≠ 7 ∧ p % 19 ≠ 11 := by
    intro h
    rcases h25_6.resolve_left (not_not.mpr h) with ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩
    exact ⟨a1, a2, a3, a4⟩
  have hm8_25_21 : p % 25 = 21 → p % 19 ≠ 10 ∧ p % 19 ≠ 11 := fun h => h25_21.resolve_left (not_not.mpr h)
  have hm8_23_4 : p % 23 = 4 → p % 19 ≠ 7 ∧ p % 19 ≠ 11 := fun h => h23_4.resolve_left (not_not.mpr h)
  have hm8_23_6 : p % 23 = 6 → p % 19 = 1 ∨ p % 19 = 2 := fun h => h23_6.resolve_left (not_not.mpr h)
  by_cases hb1 : p ≤ 1500000000000000000
  · exact h1 p hlow hb1 hbase hp25_mem hp49_mem h128_93 h128_117 hnested hmasks31
  · by_cases hb2 : p ≤ 2000000000000000000
    · exact h2 p (Nat.lt_of_not_ge hb1) hb2 hbase hp25_mem hp49_mem h128_93 h128_117 hnested hmasks31
    · by_cases hgoal : Goal p
      · exact hgoal
      · exact htail k hp hbase (by clear * - hb2; omega)
          hp25_mem hp49_mem h128_93 h128_117
          hm8_49_36 hm8_49_8 hm8_49_43 hm8_25_6 hm8_25_21 hm8_23_4 hm8_23_6
          h4d h9 h14 hrp1 hrp5 hrpsq5 hr2p1 hrp2
          (fun h120 d hd => rigidity_shift24_mod13 (by clear * - hlow; omega) h120 hgoal hd)
          (fun h34 h11 h31 d hd => rigidity_shift34_three_class (by clear * - hlow; omega) h34 hp35 h11 h31 hgoal hd)
          (fun h69 h29 d hd => rigidity_shift69_four_class (by clear * - hlow; omega) h69 hp70 h29 hgoal hd)
          (fun h99 h100 h31 d hd => rigidity_shift99_four_class (by clear * - hlow; omega) h99 h100 h31 hgoal hd)
          hadapt hnested hmasks31 hmod19

end OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1_H2_R1_H2_R1_H4_R1
