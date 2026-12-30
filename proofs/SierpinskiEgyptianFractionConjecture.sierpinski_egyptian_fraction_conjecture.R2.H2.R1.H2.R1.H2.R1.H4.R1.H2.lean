import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1_H2_R1_H2_R1_H4_R1

/-! Finite verification of Sierpinski R2.H2.R1.H2.R1.H2.R1.H4.R1.H2 on (1.5*10^18, 2*10^18] via
354 pruned M6 progressions, 28 composite-modulus prime bitstreams, and 88-bit hex-packed
certificates verified purely in the Lean kernel. -/

private def withNat {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | v + 1 => k (v + 1)

@[simp] private theorem withNat_eq {α : Type} (x : Nat) (k : Nat → α) :
    withNat x k = k x := by
  cases x <;> rfl

private def Goal (p : Nat) : Prop :=
  ∃ x : Nat, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ a b : Nat,
    a ∣ x ∧ b ∣ x ∧ ((5 * x - p) ∣ a + b ∨ (5 * x - p) ∣ a + p * b)

private def NoneNested1 (p : Nat) : Prop :=
  ∀ s d : Nat, 0 < s → 0 < d → d ∣ s * p + 1 → ¬ 5 * s ∣ d + 1

private def NoneNested2 (p : Nat) : Prop :=
  ∀ s d : Nat, 0 < s → 0 < d → d ∣ s * p + 1 → ¬ 5 * s ∣ p + d

private def acceptsRule (p r ta ua tb ub kind : Nat) : Bool :=
  (0 < r) && ((p + r ≤ 3 * p) && (((p + r) % 5 == 0) &&
  (let x := (p + r) / 5
   (x % ua == 0) && ((x % ub == 0) &&
   (let a := if ta == 0 then ua else x / ua
    let b := if tb == 0 then ub else x / ub
    if kind == 0 then (a + b) % r == 0 else (a + p * b) % r == 0)))))

private theorem sound_acceptsRule (p r ta ua tb ub kind : Nat)
    (h : acceptsRule p r ta ua tb ub kind = true) : Goal p := by
  unfold acceptsRule at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨hr, hle, h5, hxua, hxub, hdiv⟩
  let x := (p + r) / 5
  let a := if ta = 0 then ua else x / ua
  let b := if tb = 0 then ub else x / ub
  have h5x : 5 * x = p + r := by
    have := Nat.div_add_mod (p + r) 5
    omega
  have ha : a ∣ x := by
    dsimp [a]
    by_cases hta : ta = 0
    · simp only [hta, ↓reduceIte]; exact Nat.dvd_of_mod_eq_zero hxua
    · simp only [hta, ↓reduceIte]
      refine ⟨ua, ?_⟩
      have hd := Nat.div_add_mod x ua
      rw [hxua, Nat.add_zero, Nat.mul_comm] at hd
      exact hd.symm
  have hb : b ∣ x := by
    dsimp [b]
    by_cases htb : tb = 0
    · simp only [htb, ↓reduceIte]; exact Nat.dvd_of_mod_eq_zero hxub
    · simp only [htb, ↓reduceIte]
      refine ⟨ub, ?_⟩
      have hd := Nat.div_add_mod x ub
      rw [hxub, Nat.add_zero, Nat.mul_comm] at hd
      exact hd.symm
  have hsub : 5 * x - p = r := by omega
  refine ⟨x, by omega, by omega, a, b, ha, hb, ?_⟩
  rw [hsub]
  by_cases hk : kind = 0
  · simp only [hk, ↓reduceIte, beq_iff_eq] at hdiv
    exact Or.inl (Nat.dvd_of_mod_eq_zero hdiv)
  · simp only [hk, ↓reduceIte, beq_iff_eq] at hdiv
    exact Or.inr (Nat.dvd_of_mod_eq_zero hdiv)

private theorem branch1_cover_requested {p a B c : Nat} (ha : 0 < a) (hB : 0 < B) (hc : 0 < c)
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

private theorem branch2_cover_linear_requested {p s a b c : Nat} (ha : 0 < a) (_hb : 0 < b)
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

private theorem branch2_cover_quad_general_requested {p r a B : Nat} (ha : 0 < a) (hB : 0 < B)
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

private theorem branch1_cover_shift {p r a B : Nat} (ha : 0 < a) (hB : 0 < B)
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

private theorem cover_lcm00_b1 {p r a b L0 : Nat} (hr : 0 < r) (hhi_r : r ≤ 2 * p)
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

private theorem cover_lcm00_b2 {p r a b L0 : Nat} (hr : 0 < r) (hhi_r : r ≤ 2 * p)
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

private theorem nested_excludes_linear1 {p s t : Nat} (hn : NoneNested1 p)
    (hs : 0 < s) (ht : 0 < t) : ¬ (5 * s * t - 1 ∣ s * p + 1) := by
  intro hdvd
  have hst : 1 ≤ s * t := Nat.mul_pos hs ht
  have h5 : 5 ≤ 5 * s * t := by rw [Nat.mul_assoc]; omega
  exact hn s (5 * s * t - 1) hs (by omega) hdvd ⟨t, by omega⟩

private theorem nested_excludes_linear2 {p s e : Nat} (hn2 : NoneNested2 p)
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

private inductive M6Rule where
  | nested1 (s t : Nat)
  | nested2 (s e : Nat)
  | nestedFixd2 (s d : Nat)
  | branch1 (a B cp : Nat)
  | branch2Lin (s a b cp : Nat)
  | branch2Quad (r a B : Nat)
  | branch1Shift (r a B : Nat)
  | lcm00B1 (r a b L0 : Nat)
  | lcm00B2 (r a b L0 : Nat)

private def checkM6Rule (M cand : Nat) : M6Rule → Bool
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

private theorem mod_cong_linear {p M cand d u v : Nat} (hpM : p % M = cand % M) (hdM : d ∣ M)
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

private theorem mod_cong_quad {p M cand L r c0 : Nat} (hpM : p % M = cand % M) (hLM : L ∣ M)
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

private theorem sound_checkM6Rule {M cand p : Nat} {ru : M6Rule}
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

private def checkM6RuleList (M cand : Nat) : List M6Rule → Bool
  | [] => false
  | ru :: rs => checkM6Rule M cand ru || checkM6RuleList M cand rs

private theorem sound_checkM6RuleList {M cand p : Nat} {rs : List M6Rule}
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

private def stepPrunedM6Aux (M q modQ mask : Nat) (useMask : Bool)
    (rules : List M6Rule) (r0 : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | j + 1, acc =>
    let cand := M * j + r0
    if useMask && !(mask.testBit (cand % modQ)) then
      stepPrunedM6Aux M q modQ mask useMask rules r0 j acc
    else if checkM6RuleList (M * q) cand rules then
      stepPrunedM6Aux M q modQ mask useMask rules r0 j acc
    else
      stepPrunedM6Aux M q modQ mask useMask rules r0 j (cand :: acc)

private def extendPrunedM6 (M q modQ mask : Nat) (useMask : Bool)
    (rules : List M6Rule) : List Nat → List Nat
  | [] => []
  | r0 :: rs =>
    stepPrunedM6Aux M q modQ mask useMask rules r0 q (extendPrunedM6 M q modQ mask useMask rules rs)

private theorem stepPrunedM6Aux_append (M q modQ mask : Nat) (useMask : Bool)
    (rules : List M6Rule) (r0 : Nat) :
    ∀ (n : Nat) (a b : List Nat),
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

private theorem extendPrunedM6_append (M q modQ mask : Nat) (useMask : Bool)
    (rules : List M6Rule) :
    ∀ (a b : List Nat),
      extendPrunedM6 M q modQ mask useMask rules (a ++ b) =
      extendPrunedM6 M q modQ mask useMask rules a ++ extendPrunedM6 M q modQ mask useMask rules b
  | [], _ => rfl
  | r0 :: rs, b => by
    simp only [List.cons_append, extendPrunedM6,
      extendPrunedM6_append M q modQ mask useMask rules rs b]
    exact stepPrunedM6Aux_append M q modQ mask useMask rules r0 q
      (extendPrunedM6 M q modQ mask useMask rules rs)
      (extendPrunedM6 M q modQ mask useMask rules b)

private theorem mem_stepPrunedM6Aux_acc (M q modQ mask : Nat) (useMask : Bool)
    (rules : List M6Rule) (r0 : Nat) :
    ∀ (n : Nat) (acc : List Nat) (y : Nat),
      y ∈ acc → y ∈ stepPrunedM6Aux M q modQ mask useMask rules r0 n acc
  | 0, _, _, hy => hy
  | j + 1, acc, y, hy => by
    simp only [stepPrunedM6Aux]
    split
    · exact mem_stepPrunedM6Aux_acc M q modQ mask useMask rules r0 j acc y hy
    · split
      · exact mem_stepPrunedM6Aux_acc M q modQ mask useMask rules r0 j acc y hy
      · exact mem_stepPrunedM6Aux_acc M q modQ mask useMask rules r0 j _ y (List.mem_cons_of_mem _ hy)

private theorem stepPrunedM6Aux_hit (M q modQ mask : Nat) (useMask : Bool)
    (rules : List M6Rule) (r0 p : Nat)
    (hlow : 100000000000000000 < p) (hM : 0 < M) (hq : 0 < q)
    (hn1 : NoneNested1 p) (hn2 : NoneNested2 p) :
    ∀ (n : Nat) (acc : List Nat) (j : Nat),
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

private theorem sound_extendPrunedM6 (M q modQ mask : Nat) (useMask : Bool)
    (rules : List M6Rule) (rs : List Nat) (p : Nat)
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

private def baseBlockAux (q mask step : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 =>
    let prev := baseBlockAux q mask step t
    if mask.testBit ((step * t) % q) then prev ||| (1 <<< t) else prev

private def repBlock (b period : Nat) : Nat → Nat
  | 0 => b
  | k + 1 =>
    withNat (repBlock b period k) fun r =>
      r ||| (r <<< (period * (1 <<< k)))

private def mkStream (M q mask k : Nat) : Nat :=
  repBlock (baseBlockAux q mask (M % q) q) q k

private theorem one_lt_two_pow_succ : ∀ d : Nat, 1 < 2 ^ (d + 1)
  | 0 => by decide
  | d + 1 => by
    have ih := one_lt_two_pow_succ d
    rw [Nat.pow_succ]
    omega

private theorem one_testBit : ∀ d : Nat, (1 : Nat).testBit d = decide (d = 0)
  | 0 => rfl
  | d + 1 => by
    have h := Nat.testBit_lt_two_pow (one_lt_two_pow_succ d)
    simp [h]

private theorem testBit_one_shiftLeft (t i : Nat) : (1 <<< t).testBit i = decide (i = t) := by
  rw [Nat.testBit_shiftLeft, one_testBit]
  by_cases h1 : i = t
  · subst h1; simp
  · by_cases h2 : i ≥ t
    · have h3 : i - t ≠ 0 := by omega
      simp [h1, h2, h3]
    · simp [h1, h2]

private theorem testBit_baseBlockAux (q mask step : Nat) :
    ∀ (n i : Nat),
      (baseBlockAux q mask step n).testBit i =
        (decide (i < n) && mask.testBit ((step * i) % q))
  | 0, i => by simp [baseBlockAux]
  | t + 1, i => by
    simp only [baseBlockAux]
    have ih := testBit_baseBlockAux q mask step t i
    split
    · next hbit =>
      rw [Nat.testBit_or, ih, testBit_one_shiftLeft]
      by_cases hit : i = t
      · subst hit; simp [hbit]
      · by_cases hlt : i < t
        · have hlt2 : i < t + 1 := by omega
          simp [hit, hlt, hlt2]
        · have hnlt2 : ¬ (i < t + 1) := by omega
          simp [hit, hlt, hnlt2]
    · next hbit =>
      rw [ih]
      by_cases hit : i = t
      · subst hit
        have hf : mask.testBit ((step * i) % q) = false := Bool.eq_false_iff.mpr hbit
        simp [hf]
      · by_cases hlt : i < t
        · have hlt2 : i < t + 1 := by omega
          simp [hlt, hlt2]
        · have hnlt2 : ¬ (i < t + 1) := by omega
          simp [hlt, hnlt2]

private theorem testBit_repBlock (b q : Nat) (f : Nat → Bool)
    (hb : ∀ i, b.testBit i = (decide (i < q) && f (i % q))) :
    ∀ (k i : Nat),
      (repBlock b q k).testBit i = (decide (i < q * 2 ^ k) && f (i % q))
  | 0, i => by simp [repBlock, hb]
  | k + 1, i => by
    simp only [repBlock, withNat_eq]
    have hsh : q * (1 <<< k) = q * 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    rw [hsh, Nat.testBit_or, Nat.testBit_shiftLeft]
    rw [testBit_repBlock b q f hb k i, testBit_repBlock b q f hb k (i - q * 2 ^ k)]
    have hpow : q * 2 ^ (k + 1) = q * 2 ^ k + q * 2 ^ k := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    by_cases h1 : i < q * 2 ^ k
    · have h2 : ¬ (i ≥ q * 2 ^ k) := by omega
      have h3 : i < q * 2 ^ (k + 1) := by omega
      simp [h1, h2, h3]
    · have h2 : i ≥ q * 2 ^ k := by omega
      by_cases h3 : i < q * 2 ^ (k + 1)
      · have h4 : i - q * 2 ^ k < q * 2 ^ k := by omega
        have hmod : (i - q * 2 ^ k) % q = i % q := by
          have hi : i = (i - q * 2 ^ k) + q * 2 ^ k := by omega
          conv => rhs; rw [hi]
          rw [Nat.add_mul_mod_self_left]
        simp [h1, h2, h3, h4, hmod]
      · have h4 : ¬ (i - q * 2 ^ k < q * 2 ^ k) := by omega
        simp [h1, h2, h3, h4]

private theorem sound_stream_shift (M q mask k inv p0 j : Nat)
    (hq : 0 < q) (hbound : q + j ≤ q * 2 ^ k)
    (hinv : (M * inv) % q = 1)
    (hmask : mask.testBit ((p0 + M * j) % q) = true) :
    ((mkStream M q mask k) >>> (((p0 % q) * inv) % q)).testBit j = true := by
  let s := ((p0 % q) * inv) % q
  have hs : s < q := Nat.mod_lt _ hq
  have hsj : s + j < q * 2 ^ k := by omega
  rw [Nat.testBit_shiftRight]
  unfold mkStream
  have hb : ∀ i, (baseBlockAux q mask (M % q) q).testBit i =
      (decide (i < q) && mask.testBit (((M % q) * (i % q)) % q)) := by
    intro i
    rw [testBit_baseBlockAux]
    by_cases hi : i < q
    · rw [Nat.mod_eq_of_lt hi]
    · simp [hi]
  rw [testBit_repBlock _ q (fun u => mask.testBit (((M % q) * u) % q)) hb k (s + j)]
  simp only [hsj, decide_true, Bool.true_and]
  have hcong : ((M % q) * ((s + j) % q)) % q = (p0 + M * j) % q := by
    rw [← Nat.mul_mod, Nat.mul_add, Nat.add_mod]
    have hs_eq : (M * s) % q = p0 % q := by
      dsimp [s]
      rw [Nat.mul_mod M, Nat.mod_mod, ← Nat.mul_mod M]
      have hcomm : M * ((p0 % q) * inv) = (p0 % q) * (M * inv) := by
        rw [← Nat.mul_assoc, Nat.mul_comm M (p0 % q), Nat.mul_assoc]
      rw [hcomm, Nat.mul_mod, hinv, Nat.mul_one, Nat.mod_mod, Nat.mod_mod]
    rw [hs_eq, ← Nat.add_mod]
  rw [hcong, hmask]

private def andGuard (b next : Nat) : Nat :=
  if b == 0 then 0 else b &&& next

private theorem andGuard_testBit (b next j : Nat)
    (hb : b.testBit j = true) (hn : next.testBit j = true) :
    (andGuard b next).testBit j = true := by
  unfold andGuard
  have hne : b ≠ 0 := by
    intro h0; rw [h0] at hb; simp at hb
  rw [beq_eq_false_iff_ne.mpr hne]
  simp [Nat.testBit_and, hb, hn]

private theorem and_true_bit (b next j : Nat)
    (hb : b.testBit j = true) (hn : next.testBit j = true) :
    (b &&& next).testBit j = true := by
  rw [Nat.testBit_and, hb, hn]; rfl

private def checkPackedMask (p0 step : Nat) : Nat → Nat → Nat → Option Nat
  | 0, code, acc => if code == 0 then some acc else none
  | fuel + 1, code, acc =>
    if code == 0 then
      some acc
    else
      let j := code &&& 0x3FFFFF
      let r := (code >>> 22) &&& 0x7F
      let ta := (code >>> 29) &&& 1
      let ua := (code >>> 30) &&& 0xFFFFFFF
      let tb := (code >>> 58) &&& 1
      let ub := (code >>> 59) &&& 0xFFFFFFF
      let kind := (code >>> 87) &&& 1
      if acceptsRule (p0 + step * j) r ta ua tb ub kind then
        checkPackedMask p0 step fuel (code >>> 88) (acc ||| (1 <<< j))
      else
        none

private theorem sound_checkPackedMask (p0 step : Nat) :
    ∀ (fuel code acc res : Nat),
      checkPackedMask p0 step fuel code acc = some res →
      ∀ j : Nat, res.testBit j = true →
        acc.testBit j = true ∨ Goal (p0 + step * j)
  | 0, code, acc, res, h => by
    intro j hj
    unfold checkPackedMask at h
    by_cases h0 : (code == 0) = true
    · rw [h0] at h
      simp only [↓reduceIte, Option.some.injEq] at h
      rw [← h] at hj
      exact Or.inl hj
    · have hf : (code == 0) = false := Bool.eq_false_iff.mpr h0
      rw [hf] at h
      simp at h
  | fuel + 1, code, acc, res, h => by
    intro j hj
    unfold checkPackedMask at h
    by_cases h0 : (code == 0) = true
    · rw [h0] at h
      simp only [↓reduceIte, Option.some.injEq] at h
      rw [← h] at hj
      exact Or.inl hj
    · have hf : (code == 0) = false := Bool.eq_false_iff.mpr h0
      rw [hf] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      generalize code &&& 0x3FFFFF = jw at h
      generalize (code >>> 22) &&& 0x7F = r at h
      generalize (code >>> 29) &&& 1 = ta at h
      generalize (code >>> 30) &&& 0xFFFFFFF = ua at h
      generalize (code >>> 58) &&& 1 = tb at h
      generalize (code >>> 59) &&& 0xFFFFFFF = ub at h
      generalize (code >>> 87) &&& 1 = kind at h
      cases hacc : acceptsRule (p0 + step * jw) r ta ua tb ub kind with
      | false =>
        rw [hacc] at h
        simp at h
      | true =>
        rw [hacc] at h
        simp only [↓reduceIte] at h
        rcases sound_checkPackedMask p0 step fuel (code >>> 88) (acc ||| (1 <<< jw)) res h j hj with h1 | h2
        · rw [Nat.testBit_or] at h1
          rcases Bool.or_eq_true_iff.mp h1 with ha | hb
          · exact Or.inl ha
          · have hsh : (1 <<< jw) = 2 ^ jw := by rw [Nat.shiftLeft_eq, Nat.one_mul]
            rw [hsh, Nat.testBit_two_pow] at hb
            have heq : jw = j := of_decide_eq_true hb
            rw [← heq]
            exact Or.inr (sound_acceptsRule (p0 + step * jw) r ta ua tb ub kind hacc)
        · exact Or.inr h2

private def M0 : Nat := 278460
private def M1 : Nat := M0 * 5
private def M2 : Nat := M1 * 7
private def M3 : Nat := M2 * 2
private def M4 : Nat := M3 * 23
private def M5 : Nat := M4 * 19
private def M6 : Nat := M5 * 29

private def m6Rules1 : List M6Rule := []
private def m6Rules2 : List M6Rule := [.branch2Quad 49 2 1, .branch2Quad 49 5 1, .branch2Quad 294 5 1]
private def m6Rules3 : List M6Rule := [.branch1Shift 104 7 7]
private def m6Rules4 : List M6Rule := [.branch2Quad 1449 5 1, .branch2Quad 2254 5 1, .branch2Quad 69 5 1, .branch2Quad 69 35 1]
private def m6Rules5 : List M6Rule := [.nestedFixd2 46 19, .branch1Shift 19 23 2, .branch2Quad 19 92 2, .branch1Shift 19 4 2, .nested2 171 8, .branch1Shift 104 19 7, .branch2Quad 104 147 19, .branch1Shift 294 19 1, .branch2Quad 104 35 19, .branch2Lin 69 2 5 133, .branch2Quad 69 133 1, .branch2Quad 69 95 1, .branch2Quad 19 1 10, .branch2Lin 104 9 5 931]
private def m6Rules6 : List M6Rule := [.branch2Quad 174 5 1, .nested1 8 124, .branch1Shift 3059 348 1, .branch1 8 124 1, .branch2Lin 224 3 5 667, .branch2Quad 1449 58 1, .branch1 7 12 27, .lcm00B1 594 203 391 79373, .lcm00B2 2204 7 69 483, .branch2Quad 29 5 1, .branch2Quad 29 15 1, .branch1Shift 29 5 2, .branch2Quad 29 3 5, .branch2Quad 29 1 5, .branch2Quad 29 10 1, .nestedFixd2 203 69, .branch2Lin 79 3 5 232, .branch2Quad 69 1015 1]

private structure Streams where
  s43 : Nat
  s47 : Nat
  s59 : Nat
  s41 : Nat
  s89 : Nat
  s73 : Nat
  s67 : Nat
  s11 : Nat
  s37 : Nat
  s31 : Nat
  s53 : Nat
  s83 : Nat
  s97 : Nat
  s107 : Nat
  s61 : Nat
  s103 : Nat
  s109 : Nat
  s179 : Nat
  s127 : Nat
  s101 : Nat
  s79 : Nat
  s113 : Nat
  s157 : Nat
  s149 : Nat
  s71 : Nat
  s167 : Nat
  s139 : Nat
  s269 : Nat

private def sieveBits (st : Streams) (p0 nSteps : Nat) : Nat :=
  let b := (1 <<< nSteps) - 1
  let b := b &&& (st.s43 >>> (((p0 % 43) * 18) % 43))
  let b := b &&& (st.s47 >>> (((p0 % 47) * 14) % 47))
  let b := b &&& (st.s59 >>> (((p0 % 59) * 55) % 59))
  let b := b &&& (st.s41 >>> (((p0 % 41) * 21) % 41))
  let b := b &&& (st.s89 >>> (((p0 % 89) * 11) % 89))
  let b := andGuard b (st.s73 >>> (((p0 % 73) * 7) % 73))
  let b := andGuard b (st.s67 >>> (((p0 % 67) * 55) % 67))
  let b := andGuard b (st.s11 >>> (((p0 % 11) * 6) % 11))
  let b := andGuard b (st.s37 >>> (((p0 % 37) * 28) % 37))
  let b := andGuard b (st.s31 >>> (((p0 % 31) * 8) % 31))
  let b := andGuard b (st.s53 >>> (((p0 % 53) * 20) % 53))
  let b := andGuard b (st.s83 >>> (((p0 % 83) * 47) % 83))
  let b := andGuard b (st.s97 >>> (((p0 % 97) * 19) % 97))
  let b := andGuard b (st.s107 >>> (((p0 % 107) * 79) % 107))
  let b := andGuard b (st.s61 >>> (((p0 % 61) * 46) % 61))
  let b := andGuard b (st.s103 >>> (((p0 % 103) * 64) % 103))
  let b := andGuard b (st.s109 >>> (((p0 % 109) * 103) % 109))
  let b := andGuard b (st.s179 >>> (((p0 % 179) * 1) % 179))
  let b := andGuard b (st.s127 >>> (((p0 % 127) * 42) % 127))
  let b := andGuard b (st.s101 >>> (((p0 % 101) * 5) % 101))
  let b := andGuard b (st.s79 >>> (((p0 % 79) * 51) % 79))
  let b := andGuard b (st.s113 >>> (((p0 % 113) * 15) % 113))
  let b := andGuard b (st.s157 >>> (((p0 % 157) * 6) % 157))
  let b := andGuard b (st.s149 >>> (((p0 % 149) * 122) % 149))
  let b := andGuard b (st.s71 >>> (((p0 % 71) * 70) % 71))
  let b := andGuard b (st.s167 >>> (((p0 % 167) * 118) % 167))
  let b := andGuard b (st.s139 >>> (((p0 % 139) * 66) % 139))
  let b := andGuard b (st.s269 >>> (((p0 % 269) * 93) % 269))
  b

private def canonicalStreams : Streams := { s43 := mkStream M6 43 340796454 16, s47 := mkStream M6 47 1241303925602 16, s59 := mkStream M6 59 0x84126c650977e 16, s41 := mkStream M6 41 1316410451454 16, s89 := mkStream M6 89 0x26620be17ca47b58669ffe 15, s73 := mkStream M6 73 0x2b36867fa4181ebb7e 15, s67 := mkStream M6 67 0x32cb623ca5bfba9e 15, s11 := mkStream M6 11 1594 18, s37 := mkStream M6 37 12048781294 16, s31 := mkStream M6 31 1916651182 16, s53 := mkStream M6 53 0x44359fadef9ae 16, s83 := mkStream M6 83 0x10a4b26feb575dee337be 15, s97 := mkStream M6 97 0x2ae3570e7aee55baeb2ffbfe 15, s107 := mkStream M6 107 0x125d6a9f6267d7febd77dcdffe 15, s61 := mkStream M6 61 0x1b8d7f2ef18fcffe 16, s103 := mkStream M6 103 0x2bcb6db6febf2c5eadfbdfffe 15, s109 := mkStream M6 109 0x673792f3e9fcd9cef7f7d63fffe 15, s179 := mkStream M6 179 0x190d78df66adef177fd7fcdfb3ef371be77ff9ffdffe 14, s127 := mkStream M6 127 0x37a275b6e736dfd7fbff257dfe7dffe 14, s101 := mkStream M6 101 0x1b8d1bf2f276ff73afbf3feefe 15, s79 := mkStream M6 79 0x131d27bfff75fdf7eafe 15, s113 := mkStream M6 113 0x66e09b6ffbfff6bfdffdf87f5e7e 15, s157 := mkStream M6 157 0x28f3cedf3f8ffb7bfefaddbffaba7fe6dbffffe 14, s149 := mkStream M6 149 0x2653dcf15fef6fd7fd8f7b7fcffeffeffeffe 14, s71 := mkStream M6 71 0x673ec7797ffbb77ffe 15, s167 := mkStream M6 167 0x10b1a777d757cdefe6fff7dff7ffb3ffebf5ffffde 14, s139 := mkStream M6 139 0x129df734ef77cff7fdbe7f3effdbdfffffe 14, s269 := mkStream M6 269 0x262257b7fbeef7cfefff777a9ff7ef6ff9bf9dfbffdfdbbbfffdffdffffffffdffe 13 }

private theorem sound_sieveBits (p0 nSteps j : Nat)
    (hj : j < nSteps) (hn : nSteps ≤ 2024091)
    (hm43 : (340796454 : Nat).testBit ((p0 + M6 * j) % 43) = true)
    (hm47 : (1241303925602 : Nat).testBit ((p0 + M6 * j) % 47) = true)
    (hm59 : (0x84126c650977e : Nat).testBit ((p0 + M6 * j) % 59) = true)
    (hm41 : (1316410451454 : Nat).testBit ((p0 + M6 * j) % 41) = true)
    (hm89 : (0x26620be17ca47b58669ffe : Nat).testBit ((p0 + M6 * j) % 89) = true)
    (hm73 : (0x2b36867fa4181ebb7e : Nat).testBit ((p0 + M6 * j) % 73) = true)
    (hm67 : (0x32cb623ca5bfba9e : Nat).testBit ((p0 + M6 * j) % 67) = true)
    (hm11 : (1594 : Nat).testBit ((p0 + M6 * j) % 11) = true)
    (hm37 : (12048781294 : Nat).testBit ((p0 + M6 * j) % 37) = true)
    (hm31 : (1916651182 : Nat).testBit ((p0 + M6 * j) % 31) = true)
    (hm53 : (0x44359fadef9ae : Nat).testBit ((p0 + M6 * j) % 53) = true)
    (hm83 : (0x10a4b26feb575dee337be : Nat).testBit ((p0 + M6 * j) % 83) = true)
    (hm97 : (0x2ae3570e7aee55baeb2ffbfe : Nat).testBit ((p0 + M6 * j) % 97) = true)
    (hm107 : (0x125d6a9f6267d7febd77dcdffe : Nat).testBit ((p0 + M6 * j) % 107) = true)
    (hm61 : (0x1b8d7f2ef18fcffe : Nat).testBit ((p0 + M6 * j) % 61) = true)
    (hm103 : (0x2bcb6db6febf2c5eadfbdfffe : Nat).testBit ((p0 + M6 * j) % 103) = true)
    (hm109 : (0x673792f3e9fcd9cef7f7d63fffe : Nat).testBit ((p0 + M6 * j) % 109) = true)
    (hm179 : (0x190d78df66adef177fd7fcdfb3ef371be77ff9ffdffe : Nat).testBit ((p0 + M6 * j) % 179) = true)
    (hm127 : (0x37a275b6e736dfd7fbff257dfe7dffe : Nat).testBit ((p0 + M6 * j) % 127) = true)
    (hm101 : (0x1b8d1bf2f276ff73afbf3feefe : Nat).testBit ((p0 + M6 * j) % 101) = true)
    (hm79 : (0x131d27bfff75fdf7eafe : Nat).testBit ((p0 + M6 * j) % 79) = true)
    (hm113 : (0x66e09b6ffbfff6bfdffdf87f5e7e : Nat).testBit ((p0 + M6 * j) % 113) = true)
    (hm157 : (0x28f3cedf3f8ffb7bfefaddbffaba7fe6dbffffe : Nat).testBit ((p0 + M6 * j) % 157) = true)
    (hm149 : (0x2653dcf15fef6fd7fd8f7b7fcffeffeffeffe : Nat).testBit ((p0 + M6 * j) % 149) = true)
    (hm71 : (0x673ec7797ffbb77ffe : Nat).testBit ((p0 + M6 * j) % 71) = true)
    (hm167 : (0x10b1a777d757cdefe6fff7dff7ffb3ffebf5ffffde : Nat).testBit ((p0 + M6 * j) % 167) = true)
    (hm139 : (0x129df734ef77cff7fdbe7f3effdbdfffffe : Nat).testBit ((p0 + M6 * j) % 139) = true)
    (hm269 : (0x262257b7fbeef7cfefff777a9ff7ef6ff9bf9dfbffdfdbbbfffdffdffffffffdffe : Nat).testBit ((p0 + M6 * j) % 269) = true)
    : (sieveBits canonicalStreams p0 nSteps).testBit j = true := by
  unfold sieveBits
  have hinit : ((1 <<< nSteps) - 1).testBit j = true := by
    have hsh : (1 <<< nSteps) = 2 ^ nSteps := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    rw [hsh, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hj
  have hbit43 : (canonicalStreams.s43 >>> (((p0 % 43) * 18) % 43)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 43 340796454 16 18 p0 j (by decide) (by omega) rfl hm43
  have hstep0 := and_true_bit _ _ j hinit hbit43
  have hbit47 : (canonicalStreams.s47 >>> (((p0 % 47) * 14) % 47)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 47 1241303925602 16 14 p0 j (by decide) (by omega) rfl hm47
  have hstep1 := and_true_bit _ _ j hstep0 hbit47
  have hbit59 : (canonicalStreams.s59 >>> (((p0 % 59) * 55) % 59)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 59 0x84126c650977e 16 55 p0 j (by decide) (by omega) rfl hm59
  have hstep2 := and_true_bit _ _ j hstep1 hbit59
  have hbit41 : (canonicalStreams.s41 >>> (((p0 % 41) * 21) % 41)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 41 1316410451454 16 21 p0 j (by decide) (by omega) rfl hm41
  have hstep3 := and_true_bit _ _ j hstep2 hbit41
  have hbit89 : (canonicalStreams.s89 >>> (((p0 % 89) * 11) % 89)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 89 0x26620be17ca47b58669ffe 15 11 p0 j (by decide) (by omega) rfl hm89
  have hstep4 := and_true_bit _ _ j hstep3 hbit89
  have hbit73 : (canonicalStreams.s73 >>> (((p0 % 73) * 7) % 73)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 73 0x2b36867fa4181ebb7e 15 7 p0 j (by decide) (by omega) rfl hm73
  have hstep5 := andGuard_testBit _ _ j hstep4 hbit73
  have hbit67 : (canonicalStreams.s67 >>> (((p0 % 67) * 55) % 67)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 67 0x32cb623ca5bfba9e 15 55 p0 j (by decide) (by omega) rfl hm67
  have hstep6 := andGuard_testBit _ _ j hstep5 hbit67
  have hbit11 : (canonicalStreams.s11 >>> (((p0 % 11) * 6) % 11)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 11 1594 18 6 p0 j (by decide) (by omega) rfl hm11
  have hstep7 := andGuard_testBit _ _ j hstep6 hbit11
  have hbit37 : (canonicalStreams.s37 >>> (((p0 % 37) * 28) % 37)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 37 12048781294 16 28 p0 j (by decide) (by omega) rfl hm37
  have hstep8 := andGuard_testBit _ _ j hstep7 hbit37
  have hbit31 : (canonicalStreams.s31 >>> (((p0 % 31) * 8) % 31)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 31 1916651182 16 8 p0 j (by decide) (by omega) rfl hm31
  have hstep9 := andGuard_testBit _ _ j hstep8 hbit31
  have hbit53 : (canonicalStreams.s53 >>> (((p0 % 53) * 20) % 53)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 53 0x44359fadef9ae 16 20 p0 j (by decide) (by omega) rfl hm53
  have hstep10 := andGuard_testBit _ _ j hstep9 hbit53
  have hbit83 : (canonicalStreams.s83 >>> (((p0 % 83) * 47) % 83)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 83 0x10a4b26feb575dee337be 15 47 p0 j (by decide) (by omega) rfl hm83
  have hstep11 := andGuard_testBit _ _ j hstep10 hbit83
  have hbit97 : (canonicalStreams.s97 >>> (((p0 % 97) * 19) % 97)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 97 0x2ae3570e7aee55baeb2ffbfe 15 19 p0 j (by decide) (by omega) rfl hm97
  have hstep12 := andGuard_testBit _ _ j hstep11 hbit97
  have hbit107 : (canonicalStreams.s107 >>> (((p0 % 107) * 79) % 107)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 107 0x125d6a9f6267d7febd77dcdffe 15 79 p0 j (by decide) (by omega) rfl hm107
  have hstep13 := andGuard_testBit _ _ j hstep12 hbit107
  have hbit61 : (canonicalStreams.s61 >>> (((p0 % 61) * 46) % 61)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 61 0x1b8d7f2ef18fcffe 16 46 p0 j (by decide) (by omega) rfl hm61
  have hstep14 := andGuard_testBit _ _ j hstep13 hbit61
  have hbit103 : (canonicalStreams.s103 >>> (((p0 % 103) * 64) % 103)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 103 0x2bcb6db6febf2c5eadfbdfffe 15 64 p0 j (by decide) (by omega) rfl hm103
  have hstep15 := andGuard_testBit _ _ j hstep14 hbit103
  have hbit109 : (canonicalStreams.s109 >>> (((p0 % 109) * 103) % 109)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 109 0x673792f3e9fcd9cef7f7d63fffe 15 103 p0 j (by decide) (by omega) rfl hm109
  have hstep16 := andGuard_testBit _ _ j hstep15 hbit109
  have hbit179 : (canonicalStreams.s179 >>> (((p0 % 179) * 1) % 179)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 179 0x190d78df66adef177fd7fcdfb3ef371be77ff9ffdffe 14 1 p0 j (by decide) (by omega) rfl hm179
  have hstep17 := andGuard_testBit _ _ j hstep16 hbit179
  have hbit127 : (canonicalStreams.s127 >>> (((p0 % 127) * 42) % 127)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 127 0x37a275b6e736dfd7fbff257dfe7dffe 14 42 p0 j (by decide) (by omega) rfl hm127
  have hstep18 := andGuard_testBit _ _ j hstep17 hbit127
  have hbit101 : (canonicalStreams.s101 >>> (((p0 % 101) * 5) % 101)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 101 0x1b8d1bf2f276ff73afbf3feefe 15 5 p0 j (by decide) (by omega) rfl hm101
  have hstep19 := andGuard_testBit _ _ j hstep18 hbit101
  have hbit79 : (canonicalStreams.s79 >>> (((p0 % 79) * 51) % 79)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 79 0x131d27bfff75fdf7eafe 15 51 p0 j (by decide) (by omega) rfl hm79
  have hstep20 := andGuard_testBit _ _ j hstep19 hbit79
  have hbit113 : (canonicalStreams.s113 >>> (((p0 % 113) * 15) % 113)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 113 0x66e09b6ffbfff6bfdffdf87f5e7e 15 15 p0 j (by decide) (by omega) rfl hm113
  have hstep21 := andGuard_testBit _ _ j hstep20 hbit113
  have hbit157 : (canonicalStreams.s157 >>> (((p0 % 157) * 6) % 157)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 157 0x28f3cedf3f8ffb7bfefaddbffaba7fe6dbffffe 14 6 p0 j (by decide) (by omega) rfl hm157
  have hstep22 := andGuard_testBit _ _ j hstep21 hbit157
  have hbit149 : (canonicalStreams.s149 >>> (((p0 % 149) * 122) % 149)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 149 0x2653dcf15fef6fd7fd8f7b7fcffeffeffeffe 14 122 p0 j (by decide) (by omega) rfl hm149
  have hstep23 := andGuard_testBit _ _ j hstep22 hbit149
  have hbit71 : (canonicalStreams.s71 >>> (((p0 % 71) * 70) % 71)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 71 0x673ec7797ffbb77ffe 15 70 p0 j (by decide) (by omega) rfl hm71
  have hstep24 := andGuard_testBit _ _ j hstep23 hbit71
  have hbit167 : (canonicalStreams.s167 >>> (((p0 % 167) * 118) % 167)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 167 0x10b1a777d757cdefe6fff7dff7ffb3ffebf5ffffde 14 118 p0 j (by decide) (by omega) rfl hm167
  have hstep25 := andGuard_testBit _ _ j hstep24 hbit167
  have hbit139 : (canonicalStreams.s139 >>> (((p0 % 139) * 66) % 139)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 139 0x129df734ef77cff7fdbe7f3effdbdfffffe 14 66 p0 j (by decide) (by omega) rfl hm139
  have hstep26 := andGuard_testBit _ _ j hstep25 hbit139
  have hbit269 : (canonicalStreams.s269 >>> (((p0 % 269) * 93) % 269)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 269 0x262257b7fbeef7cfefff777a9ff7ef6ff9bf9dfbffdfdbbbfffdffdffffffffdffe 13 93 p0 j (by decide) (by omega) rfl hm269
  have hstep27 := andGuard_testBit _ _ j hstep26 hbit269
  exact hstep27

private def LOW : Nat := 1500000000000000000
private def HIGH : Nat := 2000000000000000000

private def verifyRemsCert (st : Streams) : List Nat → List Nat → Bool
  | [], _ => true
  | _, [] => false
  | r0 :: rs, ws :: wss =>
    let p0 := r0 + M6 * ((LOW - r0) / M6 + 1)
    if HIGH < p0 then
      verifyRemsCert st rs wss
    else
      let nSteps := (HIGH - p0) / M6 + 1
      let bits := sieveBits st p0 nSteps
      match checkPackedMask p0 M6 8 ws 0 with
      | none => false
      | some clearMask =>
        ((bits ||| clearMask) == clearMask) && verifyRemsCert st rs wss

private theorem sound_verifyRemsCert (st : Streams) :
    ∀ (rs : List Nat) (wss : List Nat),
      verifyRemsCert st rs wss = true →
      ∀ r0, r0 ∈ rs →
        r0 + M6 * ((LOW - r0) / M6 + 1) ≤ HIGH →
        ∀ j,
          (sieveBits st (r0 + M6 * ((LOW - r0) / M6 + 1))
            ((HIGH - (r0 + M6 * ((LOW - r0) / M6 + 1))) / M6 + 1)).testBit j = true →
          Goal ((r0 + M6 * ((LOW - r0) / M6 + 1)) + M6 * j) := by
  intro rs
  induction rs with
  | nil =>
    intro _ _ _ hmem _ _ _
    nomatch hmem
  | cons r tl ih =>
    intro wss hv r0 hmem hp0 j hbit
    cases wss with
    | nil =>
      unfold verifyRemsCert at hv
      nomatch hv
    | cons ws wss2 =>
      unfold verifyRemsCert at hv
      cases hmem with
      | head =>
        have hnlt : ¬ (HIGH < r + M6 * ((LOW - r) / M6 + 1)) := Nat.not_lt.mpr hp0
        simp only [hnlt, ↓reduceIte] at hv
        cases hcm : checkPackedMask (r + M6 * ((LOW - r) / M6 + 1)) M6 8 ws 0 with
        | none =>
          rw [hcm] at hv
          nomatch hv
        | some clearMask =>
          rw [hcm] at hv
          simp only [Bool.and_eq_true, beq_iff_eq] at hv
          have hcm_bit : clearMask.testBit j = true := by
            rw [← hv.1, Nat.testBit_or, hbit]
            rfl
          rcases sound_checkPackedMask _ M6 8 ws 0 clearMask hcm j hcm_bit with h0 | hg
          · simp at h0
          · exact hg
      | tail _ htl =>
        by_cases hgt : HIGH < r + M6 * ((LOW - r) / M6 + 1)
        · simp only [hgt, ↓reduceIte] at hv
          exact ih wss2 hv r0 htl hp0 j hbit
        · simp only [hgt, ↓reduceIte] at hv
          cases hcm : checkPackedMask (r + M6 * ((LOW - r) / M6 + 1)) M6 8 ws 0 with
          | none =>
            rw [hcm] at hv
            nomatch hv
          | some clearMask =>
            rw [hcm] at hv
            simp only [Bool.and_eq_true] at hv
            exact ih wss2 hv.2 r0 htl hp0 j hbit

private def r1Lit : List Nat := [1,556921,835381]
private def r2Lit : List Nat := [1,4176901,5569201,556921,1949221,6126121,7518421,2227681,3619981,7796881]
private def r3Lit : List Nat := [1,9746101,13923001,5569201,15315301,556921,10303021,1949221,11695321,6126121,7518421,17264521,2227681,3619981,13366081,7796881,17542981]
private def r4Lit : List Nat := [1,389844001,165683701,224160301,325798201,384274801,5569201,64045801,229729501,288206101,351416521,409893121,127256221,185732821,216363421,255347821,313824421,31187521,89664121,440523721,25618321,376477921,415462321,280409221,319393621,377870221,56248921,95233321,153709921,294610681,198541981,422702281,358656481,134496181]
private def r5s0 : List Nat := [1,448320601,2689923601,4034885401,4483206001,2183126401,6666332401,7114653001,2407286701,2855607301,4259045701,4707366301,3015721801,3464042401,832595401,4867480801,5315801401,7557404401,1798851601,2247172201]
private def r5s1 : List Nat := [3650610601,4098931201,6340534201,8133816601,6057897301,6506217901,7909656301,8357976901,6179584321,6627904921,2203175521,8031343321,8479663921,1920538621,2368859221,3772297621,4220618221,5147890021,5596210621,703668421]
private def r5s2 : List Nat := [1151989021,2555427421,3003748021,4962714121,5411034721,986305321,6814473121,7262793721,888844321,1337164921,3163862521,3612183121,5853786121,5756325121,6204645721,1312103521,1760424121,280409221,728729821,4354279021]
private def r5s3 : List Nat := [4802599621,6206038021,6654358621,4539454921,4987775521,95233321,543553921,1946992321,2395312921,4636915921,6571099081,7019419681,1095183181,5354228881,1703618281,2151938881,5738503681,5962663981,6410984581]
private def r6s0 : List Nat := [1,59626639801,68144731201,119253279601,136289462401,144807553801,221470376401,229988467801,238506559201,448320601,8966412001,17484503401,26002594801,85629234601,94147326001,145255874401,162292057201,170810148601,28244197801,45280380601,53798472001,130461294601,138979386001,147497477401,156015568801,224160300001,46625342401,55143433801,106251982201,131806256401,208469079001,216987170401,225505261801,234023353201,4483206001,13001297401,72627937201,81146028601,132254577001,149290759801,157808851201,234471673801,2183126401,87364040401,138472588801,164026863001,240689685601,15184423801,100365337801,151473886201,177028160401,32668927201,41187018601,126367932601,177476481001,203030755201,27961560901,53515835101,138696749101,223877663101,2855607301,53964155701,79518429901,156181252501,164699343901,12777137101,21295228501,97958051101,106476142501,114994233901,123512325301,183138965101,191657056501,242765604901,21743549101,38779731901,47297823301,123960645901,132478737301,140996828701,149514920101,209141559901,217659651301,45606178801,71160453001,156341367001,241522281001,20500225201,71608773601,97163047801,173825870401,182343961801,26386869601,43423052401,51941143801,128603966401,145640149201,154158240601,213784880401,222302971801,13385572201,30421755001,38939846401,115602669001,124120760401,132638851801,141156943201,200783583001,209301674401,39388167001,56424349801,64942441201,141605263801,150123355201,158641446601,167159538001,226786177801,235304269201,24593587201,33111678601,41629770001,50147861401,118292592601,169401141001,186437323801,194955415201,10316943001,35871217201,121052131201,206233045201,36319537801,61873812001,138536634601,147054726001,232235640001]
private def r6s1 : List Nat := [3650610601,80313433201,88831524601,97349616001,105867707401,165494347201,174012438601,225120987001,242157169801,4098931201,21135114001,29653205401,106316028001,114834119401,123352210801,131870302201,191496942001,200015033401,6340534201,14858625601,83003356801,134111905201,151148088001,159666179401,236329002001,244847093401,8133816601,16651908001,93314730601,110350913401,118869004801,178495644601,187013736001,238122284401,82720719901,133829268301,159383542501,244564456501,15024309301,23542400701,108723314701,159831863101,185386137301,41982021901,50500113301,101608661701,118644844501,127162935901,203825758501,212343849901,220861941301,229380032701,8357976901,67984616701,76502708101,127611256501,144647439301,153165530701,229828353301,238346444701,246864536101,14697675721,40700270521,138492637921,240709734721,84694165921,144320805721,229501719721,8479663921,110696760721,170323400521,138210001021,164212595821,20808480421,105989394421,208206491221,46811075221,131991989221,234209086021,124401169621,226618266421,5596210621,150403764421,102920765221]
private def r6s2 : List Nat := [128923360021,70700158621,172917255421,232543895221,11521839421,96702753421,198919850221,226433090521,5411034721,103203402121,205420498921,49404930121,109031569921,194212483921,75407524921,135034164721,220215078721,888844321,103105941121,26891439121,129108535921,3163862521,88344776521,190561873321,29166457321,114347371321,216564468121,99552791521,244360345321,142045787521,244262884321,23240828521,168048382321,120565383121,146567977921,85461323221,230268877021,9246821221,111463918021,208788472621]
private def r6s3 : List Nat := [234791067421,31760312221,91386952021,176567866021,57762907021,117389546821,202570460821,106756551721,208973648521,132759146521,234976243321,85276147321,111278742121,53055540721,155272637521,214899277321,79058135521,181275232321,240901872121,64263555721,209071109521,49161556081,66197738881,74715830281,91752013081,159896744281,211005292681,228041475481,236559566881,7019419681,15537511081,75164150881,92200333681,100718425081,117754607881,185899339081,237007887481,1095183181,52203731581,69239914381,77758005781,137384645581,154420828381,162938919781,171457011181,179975102581,13872320281,30908503081,39426594481,56462777281,124607508481,175716056881,192752239681,201270331081,18739801081,69848349481,86884532281,95402623681,155029263481,172065446281,180583537681,197619720481,44742395881,95850944281,112887127081,121405218481,181031858281,198068041081,206586132481,223622315281,5738503681,56847052081,82401326281,142027966081,159064148881,167582240281,184618423081,31516938181,48553120981,57071212381,65589303781,74107395181,142252126381,193360674781,210396857581,218914948981,57519532981,74555715781,83073807181,91591898581,100109989981,168254721181,219363269581,236399452381,244917543781]
private def remChunk0 : List Nat := [1,59626639801,68144731201,119253279601,136289462401,144807553801,221470376401,229988467801,238506559201,448320601,8966412001,17484503401,26002594801,85629234601,94147326001,145255874401,162292057201,170810148601,28244197801,45280380601]
private def remChunk1 : List Nat := [53798472001,130461294601,138979386001,147497477401,156015568801,224160300001,46625342401,55143433801,106251982201,131806256401,208469079001,216987170401,225505261801,234023353201,4483206001,13001297401,72627937201,81146028601,132254577001,149290759801]
private def remChunk2 : List Nat := [157808851201,234471673801,2183126401,87364040401,138472588801,164026863001,240689685601,15184423801,100365337801,151473886201,177028160401,32668927201,41187018601,126367932601,177476481001,203030755201,27961560901,53515835101,138696749101,223877663101]
private def remChunk3 : List Nat := [2855607301,53964155701,79518429901,156181252501,164699343901,12777137101,21295228501,97958051101,106476142501,114994233901,123512325301,183138965101,191657056501,242765604901,21743549101,38779731901,47297823301,123960645901,132478737301,140996828701]
private def remChunk4 : List Nat := [149514920101,209141559901,217659651301,45606178801,71160453001,156341367001,241522281001,20500225201,71608773601,97163047801,173825870401,182343961801,26386869601,43423052401,51941143801,128603966401,145640149201,154158240601,213784880401,222302971801]
private def remChunk5 : List Nat := [13385572201,30421755001,38939846401,115602669001,124120760401,132638851801,141156943201,200783583001,209301674401,39388167001,56424349801,64942441201,141605263801,150123355201,158641446601,167159538001,226786177801,235304269201,24593587201,33111678601]
private def remChunk6 : List Nat := [41629770001,50147861401,118292592601,169401141001,186437323801,194955415201,10316943001,35871217201,121052131201,206233045201,36319537801,61873812001,138536634601,147054726001,232235640001,3650610601,80313433201,88831524601,97349616001,105867707401]
private def remChunk7 : List Nat := [165494347201,174012438601,225120987001,242157169801,4098931201,21135114001,29653205401,106316028001,114834119401,123352210801,131870302201,191496942001,200015033401,6340534201,14858625601,83003356801,134111905201,151148088001,159666179401,236329002001]
private def remChunk8 : List Nat := [244847093401,8133816601,16651908001,93314730601,110350913401,118869004801,178495644601,187013736001,238122284401,82720719901,133829268301,159383542501,244564456501,15024309301,23542400701,108723314701,159831863101,185386137301,41982021901,50500113301]
private def remChunk9 : List Nat := [101608661701,118644844501,127162935901,203825758501,212343849901,220861941301,229380032701,8357976901,67984616701,76502708101,127611256501,144647439301,153165530701,229828353301,238346444701,246864536101,14697675721,40700270521,138492637921,240709734721]
private def remChunk10 : List Nat := [84694165921,144320805721,229501719721,8479663921,110696760721,170323400521,138210001021,164212595821,20808480421,105989394421,208206491221,46811075221,131991989221,234209086021,124401169621,226618266421,5596210621,150403764421,102920765221,128923360021]
private def remChunk11 : List Nat := [70700158621,172917255421,232543895221,11521839421,96702753421,198919850221,226433090521,5411034721,103203402121,205420498921,49404930121,109031569921,194212483921,75407524921,135034164721,220215078721,888844321,103105941121,26891439121,129108535921]
private def remChunk12 : List Nat := [3163862521,88344776521,190561873321,29166457321,114347371321,216564468121,99552791521,244360345321,142045787521,244262884321,23240828521,168048382321,120565383121,146567977921,85461323221,230268877021,9246821221,111463918021,208788472621,234791067421]
private def remChunk13 : List Nat := [31760312221,91386952021,176567866021,57762907021,117389546821,202570460821,106756551721,208973648521,132759146521,234976243321,85276147321,111278742121,53055540721,155272637521,214899277321,79058135521,181275232321,240901872121,64263555721,209071109521]
private def remChunk14 : List Nat := [49161556081,66197738881,74715830281,91752013081,159896744281,211005292681,228041475481,236559566881,7019419681,15537511081,75164150881,92200333681,100718425081,117754607881,185899339081,237007887481,1095183181,52203731581,69239914381,77758005781]
private def remChunk15 : List Nat := [137384645581,154420828381,162938919781,171457011181,179975102581,13872320281,30908503081,39426594481,56462777281,124607508481,175716056881,192752239681,201270331081,18739801081,69848349481,86884532281,95402623681,155029263481,172065446281,180583537681]
private def remChunk16 : List Nat := [197619720481,44742395881,95850944281,112887127081,121405218481,181031858281,198068041081,206586132481,223622315281,5738503681,56847052081,82401326281,142027966081,159064148881,167582240281,184618423081,31516938181,48553120981,57071212381,65589303781]
private def remChunk17 : List Nat := [74107395181,142252126381,193360674781,210396857581,218914948981,57519532981,74555715781,83073807181,91591898581,100109989981,168254721181,219363269581,236399452381,244917543781]

private theorem r1_eq : extendPrunedM6 M0 5 25 33486847 true m6Rules1 [1] = r1Lit := by decide +kernel
private theorem r2_eq : extendPrunedM6 M1 7 49 562949412356095 true m6Rules2 r1Lit = r2Lit := by decide +kernel
private theorem r3_eq : extendPrunedM6 M2 2 2 0 false m6Rules3 r2Lit = r3Lit := by decide +kernel
private theorem r4_eq : extendPrunedM6 M3 23 23 82 true m6Rules4 r3Lit = r4Lit := by decide +kernel
private theorem r5_eq : extendPrunedM6 M4 19 19 3206 true m6Rules5 r4Lit = r5s0 ++ r5s1 ++ r5s2 ++ r5s3 := by decide +kernel
private theorem r6_s0 : extendPrunedM6 M5 29 29 6588774 true m6Rules6 r5s0 = r6s0 := by decide +kernel
private theorem r6_s1 : extendPrunedM6 M5 29 29 6588774 true m6Rules6 r5s1 = r6s1 := by decide +kernel
private theorem r6_s2 : extendPrunedM6 M5 29 29 6588774 true m6Rules6 r5s2 = r6s2 := by decide +kernel
private theorem r6_s3 : extendPrunedM6 M5 29 29 6588774 true m6Rules6 r5s3 = r6s3 := by decide +kernel
private theorem r6_rechunk : r6s0 ++ r6s1 ++ r6s2 ++ r6s3 = remChunk0 ++ remChunk1 ++ remChunk2 ++ remChunk3 ++ remChunk4 ++ remChunk5 ++ remChunk6 ++ remChunk7 ++ remChunk8 ++ remChunk9 ++ remChunk10 ++ remChunk11 ++ remChunk12 ++ remChunk13 ++ remChunk14 ++ remChunk15 ++ remChunk16 ++ remChunk17 := by decide +kernel

private def certChunk0 : List Nat := [0,0x58880000008244d4e100001a380000004381f582,0x6f8000000411cae24000006f80000004102f4ac,0x11ee8000000c395f8d1000034cc0001a64390467e,0x1db8000007438631fb00002cf800000041018b41,0x1048000000424779b50001b654000db282463432,0x184d4000c2682553bb6000019900000004240016a,0x32aa800000043897627,0,0,0x1cb800000041193dee00001fd80000224107674e0000001c00050e874392b4,0x54c8000000c39e167f00000fb800001c410936bc,0x1598000001461a036500003938000000c38c0a410000ceb000000042498965000016b8000000438855f7,0xc6f800000ecd9a0c3300000bd80ce24d4114d3db,0x35c00001ac4da1fa100015114000a888257f90700009cf8000000c396d3a5,0xd55800713e4104870c,0x107d90857484113b0df,0xf480000004397108e00000bf402bab782400c09,0x5c4800000043984ce50000012c08724bc892b87c,0]
private def certChunk1 : List Nat := [0x811300000004250cff5000388780000004d8fbaae0000185000000044c7b2fd,0x800078d80000004b04a5ea8000277000000044c1371a,0x1af800000041177aaa,0x11c340008e1825e827500000b78000022411e16f500006fdc00037ec38eacf7000138b000004dc4ce23f900008d5c00046ac247433f,0x8080000c504c5f335,0x838000000c39d349480006ed80006eda4dbac91,0xb78000335c241650f,0x31e08800000ec4ddf26100005bf0000004c25c5f7f00002f38000000461651f5000016e80000008c50b1a7000005f8000000460e1d1d,0x1c58000000411bb442,0,0x2128000004c259808500000ef800000041106d9f000093980001e6c74d927400001cb800000041001f7c,0x1510000004c2525bfd00000518000001460ed007,0x6fe8000000c394da45,0x107406e6848253e065,0x5180000004116156900007b580000004387c5c8,0x196f80000004b1b13800000000c000037cd827e00,0x1678000000425e877f8000eba80000004d9e8699,0x1b88000000424ac097,0x1197800000941149bd78000087800000084d0029b0000167c0f17ec438f7f32,0xd1180000074394205000002ca800003f82502407]
private def certChunk2 : List Nat := [0x3dd800059504deb294000018540000c2825eb0df000032b000001ac4d857db0000713c010247c2514424,0x2400006104de9a1c,0,0x24980000004114520b,0x170000002c4d5d906,0x6e380005074242c04d,0,0x7d80000004115f567,0xc100000004256dbac00004d50000000424f1deb00000e9c000074c381d0be0001133c000899c2413551,0x99800000041080370,0x170000002c4cbf76b,0x12b80000004118df280000df78000000c3826003,0x254c00012a4249281c,0x5c000005875798ac00002678000000824d9e34,0x7ad80000004110c77e,0xcb8000000489eb04e00000bf80000004113aca7,0x5ab40002d58246aeeb,0x4400ac2404ca478300000e780000004101c726005019980000368240eb73,0x203800001641083f57000157d4000abe82429191,0x5c0000000044c55d8a]
private def certChunk3 : List Nat := [0xb7800000082467d55000094300000004240f870,0x10738000000425bf5e1000072b80000004258c50a00001af80000004240a726,0x169c0000b4c3983b3e,0xef80000194107bfb6,0x1750000000424617ff,0x8a8000000825c2693029a0f700000004252ae2800000b3800001b424979680000005800000204c959db,0x11d8000000411c5c5f0003754000000044c44134,0x10400056804da57690000a6a80000004382d180,0xb7e4000b7e04c7442d,0x448000000c39c4a4d,0x3c70000000425ac5cb00000ad40018aa8251760c000022180000004104e078000008380000004102fcc2,0x12ac000095439b51f40001f674000fb382579182,0x8d800000a411652f0,0x10fc40010fc04c0c32b,0x20400001004d7888300003038000000411602f7,0xad0400056804d403d5000032a800bd3ec61358c6,0,0,0,0x16e800000204d326ea0000005800000204cda84f00008c38000000488af72c0000e1580000314108255e0001003000000042461a05]
private def certChunk4 : List Nat := [0x31580001f8c39bb61b,0xc00000dc61d4e6f000004b80000004119ceb20000f29000029fc2595bc00000010400002004c9287e0003d1e000000044c5d437,0x5800000204dafad80008d38000006644d6ef4700002510000000c7514b5e0000389800000a410b44b7,0xb3800000042581c4f00002218000054411667f8000029480000008253d5130000000c00037ccb0c8d7d0000a178000000410654f300006a7800003041059ce2000060a80000004385260b,0x3680026f0c61a04430000119400008c825079f10000393800000a410ff4490001582c0e2865438cd692,0,0,0x29880000004399b1a1,0x155800000044dc09d70000128800001fc2542232,0x3680000e0c6135a67000018680000004892cdbc00000e5000000042519a4b00000c100000004242ffc4,0xd18000000411d082d000021f80000004104cae9,0x16140000b0825ed5f40000dfbc0006fdc398b6f60000531800022b410256f8,0x737400039b8251865300002078000000410b5ed3,0,0xd280000008254e19e00000ae8000000438b2949,0x20d8000000824e6478,0x27f800000041082ce3,0x2f98000001c88bdc76,0x2038000000410c4a4f,0]
private def certChunk5 : List Nat := [0,0,0,0,0xa610000140c250d921,0xba800001e44dc1e8900000338000002c4d591fb00000e9800002741029057,0,0x12ac0000954398d97900003b940003b904cb875a,0x72700000004251ce0b,0,0xf58001725411cd1140000b6f40005b7825ac9e3000050940002848253adb800001a880003b5c38741050000087800000041068723,0x32b800001fc381f3cd,0xb3780000004117caca,0x24b400012582537157000026380000004251dd83,0x12658000000411a2d1c,0x33800000d49d4348e00006a78000044824bb2f5,0,0x1af80000f58254a014,0,0]
private def certChunk6 : List Nat := [0x11428000000425bd16b00003f58000000411104fd,0x8cd80001db425862a4000035940001ac82569860000065980000004111cb3c,0,0x258383b80000004399dcce,0x6968000007439eb71b00000d28000000825daa7200003938000000411836110000000c0000f984d32998000028dc002503c3838837,0,0,0x1d6c004315425c49a6000012b8000000410ae93a,0x86c0000c9cb174704000012580000004101e24e,0x254c00012a424427c2,0x838000019411422be0000001c00108e4750df9c0002e46000000044cbf5da,0x170000002c4cd2af8,0x418000000411cfc6f,0,0,0x22f8000000439ebcc9,0xb6180002d14618b4f2000229680000004397456e0000ccb8000000c74ec28a000109f80000004389e191,0x7d8000000439a71c200001a8c0000d443941e0d00010618000000424208d1,0,0x17058000011c38f35d4]
private def certChunk7 : List Nat := [0x68180005db84cb56c9,0x2c50000000c744d173,0x134c00009a42520a000000f2940007948251a57f000053780000004107ddec,0xb7c0000b784cdf527,0x10a42000000044dbcea4000073f800000047483252,0,0xfd280000404393856e0000dc1800003c41075716,0x1c00007a47570b51002f63f0000000474ba6c80000d7d800000041010032,0x80003c180001e0e742535b,0x998000000439cfd8f,0,0,0x80002658000132e74ea77c00000fec00007f42461a92,0xfb3800069a4112708e000017c80000018ece4e0b,0x31300000004259accc,0x4198000012410c7af5,0x77c00003bc25babb400008af80000004110b2d300001f880001408748f88b000008940000448248cf64,0xb78000000825eb06b000054b800000a411aeef7000004180000004116d81a0000099c0000e64749aed8,0x4b8000025410ed9ba,0x12f800000044d8d8260000351c0001a8c38fe995000027e80000004248c299000022f800000043883eed]
private def certChunk8 : List Nat := [0x12c800000082581ad6000008a8000026c6045369,0x21f800003f8259f4f4,0xc08151084c6e2e5000116d800000041051a93,0x1d4de800000104db378f00002e4800000044d5e3a50000000c00014b04c48aba,0,0x9c80000018757e2fc,0x2400138704de804c000036d000000042563828,0x418000012410bda48,0x1828000000425746ad0000000c00000587499965,0x50e800000043966d6f000385380000004382bd8f,0xfb800000041165c1a,0x1ef8000000c38f69690000fbb000001b4246083e0000b03000006442437520,0x14380000004112419a0000283000000042473ac3000007d800001641064383,0xd8800000043897291,0,0x6418000031c38c87570000038800000dc603d4ee,0xd180000004100758c,0,0xc001165875cc81a00000628000001874b3d14,0]
private def certChunk9 : List Nat := [0x8400044804c8f9c8,0x3ab8000001874dc2ad0005d1d80000008c465b65,0x11d80000074604e018000008780000004102d261,0x2830000000425b36f10000008400002004d76c61,0,0xf38000000410dff670000a8b8000172410cc3bb00000a580000004107f689,0x3e1800000041040704000003fc0d304a4881da5f,0,0x3010000000425441b7043ec86000000044c36ec6,0x135800004f425230b7,0xc6800000084d0322a0000c3380117f341099a46,0x2948000000824dadee00002268000000474bfa64,0x5800000204d683550000135800000204d58c1500004668000000438107e3,0,0x8d800001c411b446100003e5000000044c303c0,0,0,0x718000001411bafb6000012b8000000c391c6ec,0x1f08000000439c76e1000006f8000000438395ce,0x251000002c4759a8d5]
private def certChunk10 : List Nat := [0,0x448000007c60b98ab,0x878000141410c4c82,0x3818000000c74a9a7c000032b8000000438a3a56,0x1cbc0000e5c4d84d170000007c000012c754ef70000022f8000000439459b20009737800000084c76594,0xb3800000084c40962000001b8000000c7436827,0,0,0,0x35d800000d4611a28c,0x80000008000082e61a9217000006f800000141043e3f0000007c000012c741f35d,0xe9a8000077c24c3ae40000005800000204c7fc6100002ef000000042431394,0x718000006411b379a0000000c1b3925c61a58e000000838000000c3995f24,0x8d0ba8000000875ed5c10000359400d4938252bbcb,0,0x5800000204d3b9fc000031180000014109eca2,0x71800000044d5878e00000b7800009c410a181b000102680000008242ae53,0xe9c80016edc60a3fcf0000dac80000d1824845d7,0x1258000001411d5f36000012b8000001410f6e25,0xb78000001411938b7]
private def certChunk11 : List Nat := [0x163d52800000082547dee00003c580000004381510b,0x8b780000014114582b,0x12c8000058425cb238000036980000014104df4e,0xd6480000d2c385426e,0xb03800001f4115ec2e0000735800bbe041056c4e,0,0xd18000001411af1be000012f8000000875a1cc0000274380000004381f931,0x341aadc914411a52bd,0,0x1d950000000425e59df0000239400011c8259241600000448000000c387aa63,0x74800003c84ca8bd9000009c80000008240b763,0,0,0xc3dc00061ec395ffd0,0x4b80000008259ca4e00007bf80000014105e4d2,0x41c000020c39c80e0000005f8000001411b883b00000bb8000000874bbde3000044d8000006410b64820000573800000084caf645,0xd1800000043963623,0xc8c0000644240f7c5,0x12fc002a16439cf5f100005d480000008743c1a0,0x728000000c75a0bc8000001b8000000c7505783000074a80001c4c249f45900002ad80000004389c0be]
private def certChunk12 : List Nat := [0x4b8000000c38d8e4b00001a180000018749a5b6,0x2f38000dcb4102427c,0x9b400004d87474225,0x6f8000001411e3cfa00000518000001410d865d,0xadc000056c25e918d000103b80000334108dcfa00001af800006f4108cbdc,0,0,0xdb8000000825d86db00001c78000001410e00f8,0x608000000c3957ccc,0,0x195800002e4106caf500002df80000b64b03a93e,0x12ce8000000c39b25130000545800013bc38d9fda00001b88000000438b6482000023940461548246a1f2,0x6878000000c39d97ee,0x16b8000000824a882a0000be5800000141017104,0x5800000204ddd8e8000018980000014118ce1000009e8000000044cfcbd00000041c000020c245635e,0x4b800000044dd2ec6000008d800000084d96b17,0,0x7fd800046b410d6b1b,0xe480000008245c528,0xbd8000001410f2b6d]
private def certChunk13 : List Nat := [0x1258000062439009a0,0x1400000f8752898d000009c8001c5f82503664,0x4c7800000042479950,0xc59800012d411d2f1d00007bf80000014109297e,0x44f8000001410695da,0x239400011c8249e770,0,0x77c00003bc2572552,0x7b3800000141190cf5,0,0x15e8000000424c9389000029780007274105e370,0,0xbb3800001fc39bf47500011c50000000424f1188000028b8000001410851dc0000173800002e41075361000007180000e7410196cc0000111800003f8240a457,0xa5800002b425806d70000bdd4000bdd04d377a0,0,0x1139800070784c8963d00001ad800000641072bde,0x2858000001410330ba,0,0x159c0000acc399d6a0,0x53f800000043950edb000004b800000044cebcaf00005cc8000091c6048cf9]
private def certChunk14 : List Nat := [0x2c00015b84da732600001bb8000000410acf3e,0xb400003c875e3dc7000060b800000084d4a7d8,0x2a54000152825c68a2000008940000448253f5b2000074d8000133424345ab,0xbcb0000000425aa3a3000073a800000104d78d740000a6a800007cc60f6700000018080000004382a929,0,0,0,0,0x11d380000d2439173c1000042e800000109d15dca,0x124000000049dcd607,0x7d8000000410d445b,0xb1280000004250141e,0x72b8000028c250230b,0x143800000042503c2b000008a80000008245ff5f,0x4658000000410e967a000016ec032b06488d09f5000001b800000084ca15ac,0xdd801004a410f332d000016140000b08242b605,0xe980000004113a43700008694000434824d7cf7,0x25f0000000424a2e34,0,0]
private def certChunk15 : List Nat := [0x4a48000000c396e656,0,0x308000000644ca27eb,0x281400014082589055,0x5800000204c1eb0a,0,0,0x2d3800000082512826000029340001498248d51800000a5800001241063d43,0x3e680000004d9756ba,0x1fe800000144d9d68b,0x2f380000004114e1dc,0x2c00003e84da80a60000be58000000410ceab2,0xe480000008256f7f70000d24c33c64a43960e6f0000169c0000b4c382b771,0x1b800000084c86204,0x76d8000324411a6a58,0x366c00314e438e5b1c,0x6f8000000411bc2910000cad8000009410c9d8100000b3800000084cbcd66000016780000004101f382,0,0x80c000040425218758000005c000002c7458577,0x3cac0001e5439bc6380000169c0000b4c39517f8]
private def certChunk16 : List Nat := [0,0x19d8000000424c2d65000007d80000194104be0e,0,0x1013800000a41102b0e,0x35680000004255eba1,0x6ea8000000439d2e1f000032b800003bc39a0e24,0x748000012424c5d52,0,0xe5000000042552a4000000f38000000c38a7e5e,0x6bb0000004c2475a6f,0x41800000084dad54e0001057c00082bc394e2b9000044f8000000410c4efb00000d78000004c24bab09000100f80000014b0785cf,0,0x8a8000000c39b5cf60000045800000187573949000004b80000194112726000002e30000000474311c0,0x1558000000411ed391000005a80000004393bb37000015a000001f44ce87ae,0,0x60380002494118d60a000063980000004117f29100002e4800000504c0f447,0x11c800071204d341a90000b9980000004107a7e9,0x2278000000461dc44f00012d14000968824406c8,0x10400001004d7d8650000152c008b7fc38d624e00006c2800000404cc8fc7,0xc46000000144d5e4a0000004b8000000824b5036000050e800001fc387daed]
private def certChunk17 : List Nat := [0x3e98007adc41149e9f,0xc000007c61c61ca0000005800000204d279aa,0x815800000041124220,0x7780000004106b962,0x27fc00013fc39b8e610000005800000204c3d7f8,0xd30000000424e45fd,0x1598000019461dc167000009bc00004dc24f78300000080c001fdfc244c1e1,0x2c00000644c47f85,0,0xc1000000042541270,0x14380000004111a6ef,0,0x2ab800000a41197805001dce68000007438d1daa,0x4b10000000425b5d18]

private def runChunk (rs wss : List Nat) : Bool :=
  withNat (mkStream M6 43 340796454 16) fun s43 =>
  withNat (mkStream M6 47 1241303925602 16) fun s47 =>
  withNat (mkStream M6 59 0x84126c650977e 16) fun s59 =>
  withNat (mkStream M6 41 1316410451454 16) fun s41 =>
  withNat (mkStream M6 89 0x26620be17ca47b58669ffe 15) fun s89 =>
  withNat (mkStream M6 73 0x2b36867fa4181ebb7e 15) fun s73 =>
  withNat (mkStream M6 67 0x32cb623ca5bfba9e 15) fun s67 =>
  withNat (mkStream M6 11 1594 18) fun s11 =>
  withNat (mkStream M6 37 12048781294 16) fun s37 =>
  withNat (mkStream M6 31 1916651182 16) fun s31 =>
  withNat (mkStream M6 53 0x44359fadef9ae 16) fun s53 =>
  withNat (mkStream M6 83 0x10a4b26feb575dee337be 15) fun s83 =>
  withNat (mkStream M6 97 0x2ae3570e7aee55baeb2ffbfe 15) fun s97 =>
  withNat (mkStream M6 107 0x125d6a9f6267d7febd77dcdffe 15) fun s107 =>
  withNat (mkStream M6 61 0x1b8d7f2ef18fcffe 16) fun s61 =>
  withNat (mkStream M6 103 0x2bcb6db6febf2c5eadfbdfffe 15) fun s103 =>
  withNat (mkStream M6 109 0x673792f3e9fcd9cef7f7d63fffe 15) fun s109 =>
  withNat (mkStream M6 179 0x190d78df66adef177fd7fcdfb3ef371be77ff9ffdffe 14) fun s179 =>
  withNat (mkStream M6 127 0x37a275b6e736dfd7fbff257dfe7dffe 14) fun s127 =>
  withNat (mkStream M6 101 0x1b8d1bf2f276ff73afbf3feefe 15) fun s101 =>
  withNat (mkStream M6 79 0x131d27bfff75fdf7eafe 15) fun s79 =>
  withNat (mkStream M6 113 0x66e09b6ffbfff6bfdffdf87f5e7e 15) fun s113 =>
  withNat (mkStream M6 157 0x28f3cedf3f8ffb7bfefaddbffaba7fe6dbffffe 14) fun s157 =>
  withNat (mkStream M6 149 0x2653dcf15fef6fd7fd8f7b7fcffeffeffeffe 14) fun s149 =>
  withNat (mkStream M6 71 0x673ec7797ffbb77ffe 15) fun s71 =>
  withNat (mkStream M6 167 0x10b1a777d757cdefe6fff7dff7ffb3ffebf5ffffde 14) fun s167 =>
  withNat (mkStream M6 139 0x129df734ef77cff7fdbe7f3effdbdfffffe 14) fun s139 =>
  withNat (mkStream M6 269 0x262257b7fbeef7cfefff777a9ff7ef6ff9bf9dfbffdfdbbbfffdffdffffffffdffe 13) fun s269 =>
  let st : Streams := { s43 := s43, s47 := s47, s59 := s59, s41 := s41, s89 := s89, s73 := s73, s67 := s67, s11 := s11, s37 := s37, s31 := s31, s53 := s53, s83 := s83, s97 := s97, s107 := s107, s61 := s61, s103 := s103, s109 := s109, s179 := s179, s127 := s127, s101 := s101, s79 := s79, s113 := s113, s157 := s157, s149 := s149, s71 := s71, s167 := s167, s139 := s139, s269 := s269 }
  verifyRemsCert st rs wss

private theorem sound_chunk_ok (rs wss : List Nat) (h : runChunk rs wss = true) :
    ∀ c ∈ rs,
      c + M6 * ((LOW - c) / M6 + 1) ≤ HIGH →
      ∀ j,
        (sieveBits canonicalStreams (c + M6 * ((LOW - c) / M6 + 1))
          ((HIGH - (c + M6 * ((LOW - c) / M6 + 1))) / M6 + 1)).testBit j = true →
        Goal ((c + M6 * ((LOW - c) / M6 + 1)) + M6 * j) := by
  unfold runChunk at h
  repeat rw [withNat_eq] at h
  change verifyRemsCert canonicalStreams rs wss = true at h
  exact sound_verifyRemsCert canonicalStreams rs wss h

private theorem sound_append_ok {a b : List Nat}
    (ha : ∀ c ∈ a,
      c + M6 * ((LOW - c) / M6 + 1) ≤ HIGH →
      ∀ j,
        (sieveBits canonicalStreams (c + M6 * ((LOW - c) / M6 + 1))
          ((HIGH - (c + M6 * ((LOW - c) / M6 + 1))) / M6 + 1)).testBit j = true →
        Goal ((c + M6 * ((LOW - c) / M6 + 1)) + M6 * j))
    (hb : ∀ c ∈ b,
      c + M6 * ((LOW - c) / M6 + 1) ≤ HIGH →
      ∀ j,
        (sieveBits canonicalStreams (c + M6 * ((LOW - c) / M6 + 1))
          ((HIGH - (c + M6 * ((LOW - c) / M6 + 1))) / M6 + 1)).testBit j = true →
        Goal ((c + M6 * ((LOW - c) / M6 + 1)) + M6 * j)) :
    ∀ c ∈ a ++ b,
      c + M6 * ((LOW - c) / M6 + 1) ≤ HIGH →
      ∀ j,
        (sieveBits canonicalStreams (c + M6 * ((LOW - c) / M6 + 1))
          ((HIGH - (c + M6 * ((LOW - c) / M6 + 1))) / M6 + 1)).testBit j = true →
        Goal ((c + M6 * ((LOW - c) / M6 + 1)) + M6 * j) := by
  intro c hc hp0 j hs
  rcases List.mem_append.mp hc with h1 | h2
  · exact ha c h1 hp0 j hs
  · exact hb c h2 hp0 j hs

private theorem checkChunk_0 : runChunk remChunk0 certChunk0 = true := by decide +kernel
private theorem checkChunk_1 : runChunk remChunk1 certChunk1 = true := by decide +kernel
private theorem checkChunk_2 : runChunk remChunk2 certChunk2 = true := by decide +kernel
private theorem checkChunk_3 : runChunk remChunk3 certChunk3 = true := by decide +kernel
private theorem checkChunk_4 : runChunk remChunk4 certChunk4 = true := by decide +kernel
private theorem checkChunk_5 : runChunk remChunk5 certChunk5 = true := by decide +kernel
private theorem checkChunk_6 : runChunk remChunk6 certChunk6 = true := by decide +kernel
private theorem checkChunk_7 : runChunk remChunk7 certChunk7 = true := by decide +kernel
private theorem checkChunk_8 : runChunk remChunk8 certChunk8 = true := by decide +kernel
private theorem checkChunk_9 : runChunk remChunk9 certChunk9 = true := by decide +kernel
private theorem checkChunk_10 : runChunk remChunk10 certChunk10 = true := by decide +kernel
private theorem checkChunk_11 : runChunk remChunk11 certChunk11 = true := by decide +kernel
private theorem checkChunk_12 : runChunk remChunk12 certChunk12 = true := by decide +kernel
private theorem checkChunk_13 : runChunk remChunk13 certChunk13 = true := by decide +kernel
private theorem checkChunk_14 : runChunk remChunk14 certChunk14 = true := by decide +kernel
private theorem checkChunk_15 : runChunk remChunk15 certChunk15 = true := by decide +kernel
private theorem checkChunk_16 : runChunk remChunk16 certChunk16 = true := by decide +kernel
private theorem checkChunk_17 : runChunk remChunk17 certChunk17 = true := by decide +kernel

private theorem all_chunks_ok :
    ∀ c ∈ (remChunk0 ++ remChunk1 ++ remChunk2 ++ remChunk3 ++ remChunk4 ++ remChunk5 ++ remChunk6 ++ remChunk7 ++ remChunk8 ++ remChunk9 ++ remChunk10 ++ remChunk11 ++ remChunk12 ++ remChunk13 ++ remChunk14 ++ remChunk15 ++ remChunk16 ++ remChunk17),
      c + M6 * ((LOW - c) / M6 + 1) ≤ HIGH →
      ∀ j,
        (sieveBits canonicalStreams (c + M6 * ((LOW - c) / M6 + 1))
          ((HIGH - (c + M6 * ((LOW - c) / M6 + 1))) / M6 + 1)).testBit j = true →
        Goal ((c + M6 * ((LOW - c) / M6 + 1)) + M6 * j) := by
  have ha0 := sound_chunk_ok remChunk0 certChunk0 checkChunk_0
  have ha1 := sound_append_ok ha0 (sound_chunk_ok remChunk1 certChunk1 checkChunk_1)
  have ha2 := sound_append_ok ha1 (sound_chunk_ok remChunk2 certChunk2 checkChunk_2)
  have ha3 := sound_append_ok ha2 (sound_chunk_ok remChunk3 certChunk3 checkChunk_3)
  have ha4 := sound_append_ok ha3 (sound_chunk_ok remChunk4 certChunk4 checkChunk_4)
  have ha5 := sound_append_ok ha4 (sound_chunk_ok remChunk5 certChunk5 checkChunk_5)
  have ha6 := sound_append_ok ha5 (sound_chunk_ok remChunk6 certChunk6 checkChunk_6)
  have ha7 := sound_append_ok ha6 (sound_chunk_ok remChunk7 certChunk7 checkChunk_7)
  have ha8 := sound_append_ok ha7 (sound_chunk_ok remChunk8 certChunk8 checkChunk_8)
  have ha9 := sound_append_ok ha8 (sound_chunk_ok remChunk9 certChunk9 checkChunk_9)
  have ha10 := sound_append_ok ha9 (sound_chunk_ok remChunk10 certChunk10 checkChunk_10)
  have ha11 := sound_append_ok ha10 (sound_chunk_ok remChunk11 certChunk11 checkChunk_11)
  have ha12 := sound_append_ok ha11 (sound_chunk_ok remChunk12 certChunk12 checkChunk_12)
  have ha13 := sound_append_ok ha12 (sound_chunk_ok remChunk13 certChunk13 checkChunk_13)
  have ha14 := sound_append_ok ha13 (sound_chunk_ok remChunk14 certChunk14 checkChunk_14)
  have ha15 := sound_append_ok ha14 (sound_chunk_ok remChunk15 certChunk15 checkChunk_15)
  have ha16 := sound_append_ok ha15 (sound_chunk_ok remChunk16 certChunk16 checkChunk_16)
  have ha17 := sound_append_ok ha16 (sound_chunk_ok remChunk17 certChunk17 checkChunk_17)
  intro c hc hp0 j hs
  exact ha17 c hc hp0 j hs

private theorem main_proof : OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro p hlow hhigh hbase hp25 hp49 _h128_93 _h128_117 hnested hmasks
  have hlow17 : 100000000000000000 < p := by clear * - hlow; omega
  have hn1 : NoneNested1 p := fun s d hs hd hdvd hdiv => hnested s d hs hd hdvd (Or.inl hdiv)
  have hn2 : NoneNested2 p := fun s d hs hd hdvd hdiv => hnested s d hs hd hdvd (Or.inr hdiv)
  have hm25 : (33486847 : Nat).testBit (p % 25) = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp25
    rcases hp25 with h | h | h <;> rw [h] <;> decide +kernel
  have hm49 : (562949412356095 : Nat).testBit (p % 49) = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp49
    rcases hp49 with h | h | h | h <;> rw [h] <;> decide +kernel
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm11, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm19, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm23, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm29, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm31, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm37, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm41, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm43, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm47, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm53, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm59, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm61, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm67, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm71, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm73, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm79, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm83, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm89, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm97, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm101, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm103, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm107, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm109, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm113, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm127, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm139, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm149, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm157, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm167, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm179, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm269, _⟩
  have hr0 : ∃ c ∈ ([1] : List Nat), c < M0 ∧ p % M0 = c := ⟨1, .head _, by decide, hbase⟩
  rcases sound_extendPrunedM6 M0 5 25 33486847 true m6Rules1 _ p hlow17 (by decide) (by decide) (by decide) hn1 hn2 (fun _ => hm25) hr0 with hg | hr1
  · exact hg
  rw [r1_eq] at hr1
  rcases sound_extendPrunedM6 M1 7 49 562949412356095 true m6Rules2 _ p hlow17 (by decide) (by decide) (by decide) hn1 hn2 (fun _ => hm49) hr1 with hg | hr2
  · exact hg
  rw [r2_eq] at hr2
  rcases sound_extendPrunedM6 M2 2 2 0 false m6Rules3 _ p hlow17 (by decide) (by decide) (by decide) hn1 hn2 (fun h => nomatch h) hr2 with hg | hr3
  · exact hg
  rw [r3_eq] at hr3
  rcases sound_extendPrunedM6 M3 23 23 82 true m6Rules4 _ p hlow17 (by decide) (by decide) (by decide) hn1 hn2 (fun _ => hm23) hr3 with hg | hr4
  · exact hg
  rw [r4_eq] at hr4
  rcases sound_extendPrunedM6 M4 19 19 3206 true m6Rules5 _ p hlow17 (by decide) (by decide) (by decide) hn1 hn2 (fun _ => hm19) hr4 with hg | hr5
  · exact hg
  rw [r5_eq] at hr5
  rcases sound_extendPrunedM6 M5 29 29 6588774 true m6Rules6 _ p hlow17 (by decide) (by decide) (by decide) hn1 hn2 (fun _ => hm29) hr5 with hg | hr6
  · exact hg
  rcases hr6 with ⟨c, hcmem, hclt, hpc⟩
  repeat rw [extendPrunedM6_append] at hcmem
  rw [r6_s0, r6_s1, r6_s2, r6_s3, r6_rechunk] at hcmem
  change c < M6 at hclt
  change p % M6 = c at hpc
  let kStart := (LOW - c) / M6 + 1
  let p0 := c + M6 * kStart
  have hMval : M6 = 247024650600 := rfl
  have hLOW : LOW = 1500000000000000000 := rfl
  have hHIGH : HIGH = 2000000000000000000 := rfl
  have hp_div : p = c + M6 * (p / M6) := by
    have hd := Nat.div_add_mod p M6
    omega
  have hk_ge : kStart ≤ p / M6 :=
    Nat.not_lt.mp fun hlt => by
      dsimp [kStart] at hlt
      have hle : p / M6 ≤ (LOW - c) / M6 := by omega
      have hmul : M6 * (p / M6) ≤ M6 * ((LOW - c) / M6) := Nat.mul_le_mul_left _ hle
      have hdiv_le : M6 * ((LOW - c) / M6) ≤ LOW - c := Nat.mul_div_le (LOW - c) M6
      omega
  let j := p / M6 - kStart
  have hp_eq : p0 + M6 * j = p := by
    dsimp [p0, j]
    have hsub : M6 * kStart + M6 * (p / M6 - kStart) = M6 * (p / M6) := by
      rw [← Nat.mul_add]
      have hkadd : kStart + (p / M6 - kStart) = p / M6 := by omega
      rw [hkadd]
    omega
  have hp0_le : p0 ≤ HIGH := by omega
  let nSteps := (HIGH - p0) / M6 + 1
  have hj_lt : j < nSteps := by
    dsimp [nSteps]
    have hmj : M6 * j ≤ HIGH - p0 := by omega
    have hdiv1 : (M6 * j) / M6 ≤ (HIGH - p0) / M6 := Nat.div_le_div_right hmj
    rw [Nat.mul_div_right j (by omega : 0 < M6)] at hdiv1
    omega
  have hn_bound : nSteps ≤ 2024091 := by
    dsimp [nSteps]
    have hmin : LOW < p0 := by
      dsimp [p0, kStart]
      have he := Nat.div_add_mod (LOW - c) M6
      have hs := Nat.mod_lt (LOW - c) (show 0 < M6 by omega)
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hle1 : HIGH - p0 ≤ 500000000000000000 := by omega
    have hdiv2 : (HIGH - p0) / M6 ≤ 500000000000000000 / M6 := Nat.div_le_div_right hle1
    have hWM : 500000000000000000 / M6 = 2024089 := rfl
    omega
  have hsieve := sound_sieveBits p0 nSteps j hj_lt hn_bound (by rw [hp_eq]; exact hm43) (by rw [hp_eq]; exact hm47) (by rw [hp_eq]; exact hm59) (by rw [hp_eq]; exact hm41) (by rw [hp_eq]; exact hm89) (by rw [hp_eq]; exact hm73) (by rw [hp_eq]; exact hm67) (by rw [hp_eq]; exact hm11) (by rw [hp_eq]; exact hm37) (by rw [hp_eq]; exact hm31) (by rw [hp_eq]; exact hm53) (by rw [hp_eq]; exact hm83) (by rw [hp_eq]; exact hm97) (by rw [hp_eq]; exact hm107) (by rw [hp_eq]; exact hm61) (by rw [hp_eq]; exact hm103) (by rw [hp_eq]; exact hm109) (by rw [hp_eq]; exact hm179) (by rw [hp_eq]; exact hm127) (by rw [hp_eq]; exact hm101) (by rw [hp_eq]; exact hm79) (by rw [hp_eq]; exact hm113) (by rw [hp_eq]; exact hm157) (by rw [hp_eq]; exact hm149) (by rw [hp_eq]; exact hm71) (by rw [hp_eq]; exact hm167) (by rw [hp_eq]; exact hm139) (by rw [hp_eq]; exact hm269)
  have hg := all_chunks_ok c hcmem hp0_le j hsieve
  change Goal (p0 + M6 * j) at hg
  rw [hp_eq] at hg
  exact hg

theorem OMA.solution : OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1_H2_R1_H2_R1_H4_R1.H2 :=
  main_proof
