import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1_H2_R1_H2_R1_H4_R1

/-! Finite verification of Sierpinski R2.H2.R1.H2.R1.H2.R1.H4.R1.H1 on (10^18, 1.5*10^18] via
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

private def LOW : Nat := 1000000000000000000
private def HIGH : Nat := 1500000000000000000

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

private def certChunk0 : List Nat := [0,0x12580000004391853e0000000c000009474c89da,0x6380000004115dc570000069800000041081eb3,0,0x3dfc003828c3980dfc,0,0,0,0x33f8000000411e946a00000838000030411db809,0xdbc00006dc396c0e1,0,0,0xba0cd07d8744c1615c,0,0xbf400005f825e2920000078b80000004617a20e,0x2a540001528256a5730000aa90000020c24d302e000004180000004105f8a2,0x8078000000824d0491,0,0x6850000000425a5854,0]
private def certChunk1 : List Nat := [0xb3800000041078864000006980000074601dd97,0,0x11b000000042410246,0xdbc00006dc39bcd7e00001a30000000c759aa5c,0x5bd80000004389c7520000077c001109c242c1da,0x418000000410af5890000170800000104c7cc16,0x748000004c259e6760000141c00028304c4660c,0x1508000009824c01d2,0x9b800000041182499000020cc001376c243e10b,0x1118000009824f7ece,0x800000240004e90ed38927004cd888000000c392fc9c0000b708000000474b5f130000be5800000982468539,0x3c7000015ac25c929000003fd000005a424d321b00000bfc00071b424b722900001d9800000041004edd,0x1172c00a5bfc240b167,0x2f98000000c3870b54000008380000004104772b,0x6c0006a3d01dd375000050f800000041067866,0,0x7830000002c7535890000007d80000004247399600004cc000000049c04b95,0xfec00007f4399bb8600009cf80001c14b145aca,0x878000000410b114c00007b3800027f41084e7a000028d800000041004b4e,0xefcc00077e425e5326000005f8000000461901d200000a580000008257ac8d0000b758000043410a082400000d88000398c383cbf0]
private def certChunk2 : List Nat := [0x8000021800000104c88772,0x90f80000664105ed1f,0x1868000000488aaf7400006df0000004c246946a,0x6db8000005c4d4ad3e0000005c000005874b80e70000231800000982483a27,0x58c8000000439a3cfc000008380000004109e030,0x8d8000000411322ea003f76a0000056c4cadba7,0xe458000009410ed274000004180000004109b8ab,0,0,0x51800000041117d41,0x7480000004240a0b4,0x17180000014616b5370000295000000042546a71000002e40017a104d1c859,0x41c000020c24b9c3a000024b4000125824912240001c090000000424652e7,0xf580000004115598400006ea8000292424b61fe,0x4c780000004112e9ba000008380000004110091b,0,0xe50000000424734a6,0x1b880000004257ba3c0000afb800000044d5825c0000b5d40005ae8242f13c,0x21f80000d8825cfb5400007d68000000425bf533000006f8000000411798210000716000000044d1493f00002168000000824fb800000005c400005c04c562f70000487c000243c3842370,0x116800002e04d9228a]
private def certChunk3 : List Nat := [0x3dfc04aad5c396258c0000005800000204caeeaf,0x13b80000004111af6e,0x48380000008253187200000718000000410f98f500006b9400035c82470077,0x9cc00004e4398e99d0000000c0164c5c609a903,0x6f8000000438b71540000005800000204c4ec74,0xdb8000390411475ca00001b880000004252dde40000000c00006949d038c5,0x1328000000c39d8f9b,0,0x3e98000000411b08e200005b2c0002d943904630,0x4b8c00025c424c1f5500000b38000000410bb35d003bc728000000488a511f,0,0,0,0x37b80031e641052c4e,0x134f40009a78253fe0d,0x2078000000044c746c1,0x52f4000a5e04ced6cb,0,0,0x8400004004cb068f]
private def certChunk4 : List Nat := [0xb93800010584ca9f06,0x119400008c824dbde2,0x13b80000004117b98600001a30000000c7437dd6,0x2c800000dc61cc76a00000158000085500d191a,0x32b8000000439ed5df80004708000000c74efd4d,0x4b58000e7d4b166ea400005bd80000c0c393fb23,0x608000000c39b414d,0x350c0001a8424ba62300000d1800000043887171000007d8000000424475b6,0x2a8c00015444d73be600002678000005c4ca2ed5,0x3c58000000438c792d,0xdb80000004114279f00000d18000000438b9464,0,0x52b800000f411e0dbb000071d8000000825b7fb8000059180000394116bdfc,0x1f5ac01c6a0439e34af,0x58c8000000439dfe228000222800000104d5c608,0x4180000004113b9ce,0x2ef0000000424cb652,0x9bc00004dc25ab2b6,0x6280000004255003d0000154800002b43868ca5,0]
private def certChunk5 : List Nat := [0,0,0,0,0,0x11680000004256350d0000139000000044c275b4,0x6f800001c41173c160000a6a80000004396389400001b7c0000dbc75038f70000213800000a410cf61500000838000006460420d6,0x6e98000000c3921b7f,0xe48000000825e489c00002934000149825b1c02,0x21ce000000044dc29b00003e4d00000004c4de07a000075b80009794107d9f9,0x448000276c398eb26000107f80000004118e317,0x120b8000b7f41065440,0x80c000040425a8e3e000052f0000000425479d4,0x21f80000004113549900000f980000314112443b,0x309c0025f6cc4c738c0001d028000000438163e3,0xc14014af704dc933f00001958000000410eb8c1,0xd28000000825e64da0000c3180000bd4394396d,0,0xe980003e24110faae000006380000004105942d,0]
private def certChunk6 : List Nat := [0xb34800000044c45a74,0xeba8000000425cd4f4000017880000004748e453,0,0x628000000424ac7f5,0,0x7d8000000425dab6a00003208000000425ad43900000c20000002c4d4df4000000950000020c9c93fd6000034cc0001a6438825b5,0xec1280000004898fb5d,0x10a08000000425a3ce400000170000002c4cf87d1000037bc0001bdc381a944,0,0x23f80000704111c413,0x170000002c4c927fd,0,0x20c800000043889138,0xadc000056c2402f1f,0x1118000000825ec881,0xe340000718253ade200010a50000000424c5486,0,0x30dc000186c39b2f6b000001d8000070c898cbdb000025f00000004252a5470000d7940006bc82433f97,0xd8d00000004248bd61,0x1af800000a411e23d60000080c0123e2c390c93a0001b55000000042440b6d]
private def certChunk7 : List Nat := [0x1a8c0000d4438aa76b00008350000000c741ead6,0x1058000000410e64420000071800000044ccbde2,0x35b0000000425e76a8,0x167800000584db7c6400000838000015c3873a30000006380000004106b3e500001af80008dd438687b10001181400118104c345c4,0x577000000042534445,0xc1000000042597e1700006188000213824a802c,0,0,0x928000000439ddcf100000ad40067bb825af159,0x20480000008258d13b,0x283400943104cca18e,0x9ec00013d04dac17c0000a1780000004115f9f50000f4780000094112a499,0x894000044824b3539,0x509c011285c2452d3d,0x41c000020c389f2f5,0x25980000004381fd32,0x8d800000084d164870000002400121f04c371f4,0x1400033704c949ec,0x1990000000424c3b81,0x4118000000c39cc2e3]
private def certChunk8 : List Nat := [0xb6180000af41191be3000004b8000000825708f0000072b8000000410c6a6c00003a7800001fc243f805000021380000004103c6b0,0x269000000044c7d33f,0xc007db884d2dc2f00000e340000718240f98e00005ad000000042404715,0x2c0c000160424a7fbe,0xb78000000410dd117,0x1a8c0000d443960e6b00000d18000000410538f7,0x62f80000004247f2fa,0x3898000000049c7a148,0,0x80800017004c24fa7,0xbd80000004113aeb9000016140000b0824bac40,0x445000000042404ebe,0xced8000000410e6bd8000007d80000004241b4e7,0,0xbd800000041164e4b000038f40001c782533a6a,0x19b8000000c3952e72,0,0,0x23f800000042556ed1000074380002084106c735,0x524800000204dd4479]
private def certChunk9 : List Nat := [0,0x7d8000000410403c9,0x7d08000000c39865b800001e8c0000f442513815,0x64a8000000424c23a700003aac0001d542436a6b,0,0xf05c000782c25acc86,0xbd800000044c7c9e0000030b800001241024ebe,0x23b0000000424cf97c,0x9b8000009411d9135000014980000004108f017,0xc0000c34d9119ea000002780000108747a801,0x5800000204cbbc9f0000923800000046043394,0xc000031c61d3119,0x8400004004cb2671,0x25f00000004253735a0000080c000040424fc592,0x3178000000425583f50000000c000031c60ad43b,0x8f3c000479c38919d9,0x1bbc00b6c5439e91e200000170000002c4db588b0000147c0000a3c751ad3c00000ef8000001410fa39a000013d400009e8248e3e0,0xe500000004248573100000ce400094104c7f001,0x2c0000014d884559,0]
private def certChunk10 : List Nat := [0x608000000c3947c17,0,0x3cac0001e5438e71ef,0x2e580000004386b379,0x11b0000000424194eb,0x35d4c001aea438a7c9900004958000001410a613800016f74000b7b8247dad40000ca080000008741b07b,0x2b2c0001594c5a68ec0000000c000007c61936a0,0x35180000ba4112545e00000c7000000044c63a3a,0xad40000568245a394,0x41c000df1c259257b00000628000000425108be0000e52800000044cc33df,0x2598000000439ebc020000107400008382454275,0x107400008382506bc3000013b800000141027f0d,0x1b8000000c7544aff00000748000000424e4b35000044f80000014102a041,0x20400001004daa24e00000e0800001004d6dece,0x5800000204d5d4340000849800004c411590640000025c000012c753f5a8000009c800000082457386,0x4c78000001411652b5,0x838000000c399e34200007ad8000001410541cc,0x203c000101c24d17e50000938c00049c42413e69,0x62800000042472a54,0x11b0000000425a5daf]
private def certChunk11 : List Nat := [0x11d8000000c3978de10002441000003bc2567d180000a9900000f7c2531fdc,0xb4bc0005a5c259877e000018280000004249d90a,0xe98000027461e5aae0000470c303c56c24870c70000e4080000008241a9e1,0x80000008000002c606a779,0,0x128c3780000008256c41e,0x38b3800010b4382763e,0x9c8000001875c1d9d000041380111494108df56,0xdb8000006411027c9,0xc000082c6159224000035180000008248c445,0x1b8000000c75e5627,0,0x202d4001016825ca71b00000bd800000044d20bbb,0x49780000004392dd480000761800000042526fa800000f5c00007ac24456b3,0x7880000008256d95c000030bc000185c38e3ec900002278000000c38e2e0a00000d78000001410712fb,0xf3800014141118957000017dc00083248807ceb,0,0,0x9eed6800000104c67618,0x1b348000000439a11e0]
private def certChunk12 : List Nat := [0,0xfb8000006410f701900000dd8000006410de5b9000011e80000004384c599000005a8000000438430be,0x45c00004584cc7f3f,0x3248000000825b15ea00001b980008854101d0f0,0x20d8000000824dc0e10000ecf800000141092430,0x4fb800000141181fb9,0x1e5c0000f2c38eca38,0xbf80000014118fe5d,0x1d418000000439d91b4000001b8000000c74ab8d7,0,0,0,0x1598000001410517c8,0,0x80000008000316e6196c830000005800000204d3a99200000f580000dd8248b89d,0x6980000064116812e00000e4c000156cb14aea0,0x6f8000006411c7195,0xc000019c616295b0000a614158c638254d38c,0,0]
private def certChunk13 : List Nat := [0x99b40004cd82583bef00002518000000425711370000010400001004d32db700000044003e7204cc6f5c,0xbea8000b038242f996,0x87c00592fc39e9787000120d0000000424320ba,0x46d8000001411c5f460000aaec00055743933291800000080000f4e6052f94,0x5800000204c90f69,0x9bc01d672c24a464700001af800000042414122,0x19b54000cda825b4c5e000070b8000000824716360000025c000012c7415f96,0x7d800000641198cb6000080f80000014116aa17000017380000014114c2e00374dfc8000000c390b7e9,0x800017c80000be6c4a7d2a0000134c00009a42408b58,0,0x6128000040425d6cac000001b8000000c759092b,0,0x12af0000000424091b3,0xed380000014115251c000053d80000064114e4c7,0x263800007941042740,0xd880000e504da7838000021f800000141175f73000062d800000043953917,0x9c8000000824c76e5000037e80000008245852c,0x150800000082433b8d,0x83800001f41197594000025f000000042471d1c,0x17cc00868342597e3800000ae8000000824d4986]
private def certChunk14 : List Nat := [0,0,0x1ca8000000489c9e9000000ad80000004117d430,0xa5800000082570ee8000171a80000004380b1f5,0xd178000000c39a6f9e000008a80000224256895200006ff800000041058e90,0,0x4b800000082445511000044d800007346018c18,0x1074000083825bc322000116d80000004100cec8,0x199bc115ae34897d84a000001b800000084c64ba0,0x7138000000411bf0b200007db000000042566c5600001e28000000cb058718,0x102540008128253cd78000042e80000004385c72c,0x77c00003bc250c70e,0x2ca8000000825d6f1500000f5c01a76442542dae00001d480000004390e3db00000b780fffb2424f3e42,0,0x1b800000084d7830c0000341800000144c82784,0x16b8000000824bd697,0,0xbfc00005fc3868062,0x15b800000204da7282,0x5f80000004111389400002638000000410870f0]
private def certChunk15 : List Nat := [0x35940001ac825e4cfe0000080c0000404258eb6400001118000000824bc32b,0x11158000000c3857cbb,0,0x71800000504ddf03b00001a30000000c74dba04,0xc800000804c16850,0x6f1000000042451200,0x9f7000000042507210000022f800000043802434,0,0x4b80000008255cae1,0,0x50e80000004394e6a6000035e000000144d056cf,0xcc00000c84d56016000000cc00000c84d4a94100000c10000000424c55cf0001a15800000084c20f67,0xb9980000018756040c000001b800000084c3841d,0,0x8940000448255d5d200000894000044824b48e3,0x591800000a411cfa8600000d8800000104d273fd000050b0000000425011a70000973c00890ac38daa61000012b8000000410564f8,0x20d8000000825ba9bc0000002c5c6bb284c2bef9,0,0,0]
private def certChunk16 : List Nat := [0x315800002c09d51db6,0x4a48000000c39d0ec1000008a8000000c393af2f,0x6980000004104e4f0,0,0x23b000000042444b8a,0x63800001b4118a2b7000042e800000042532b1c000085d800017b4112f950,0,0xac6b08000000825dee96,0,0xf980000004110e563,0x1fd8000012411ac8a8,0x2a0800000104dd90d6000021f8000000411093cf,0x3dd8000000411908d1,0,0,0x14980000184117fedc,0x8d8000000411313b300008028000000438c99d9,0x194800000042595f91,0x448000000c39084ec0000002800002004cdfd97,0x7d800000041051844]
private def certChunk17 : List Nat := [0xcc00000c84deba62000023680000004d95ccff0000107400008382441247,0,0x10400001004d3304f,0xe98000000410a2d20,0x45e8000000c38710700001172c0008b942444aca,0x8a8000000c39178c7000009c80000008245c9f6,0xf8780000004103f0ff,0xa7c000053c4d6fc47,0,0x2800002004c484d7,0x51800000f4110683c,0,0x566c00002ef44d0e89e0000649000000047466414,0x8428000000425ba4c4]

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

private theorem main_proof : OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have hLOW : LOW = 1000000000000000000 := rfl
  have hHIGH : HIGH = 1500000000000000000 := rfl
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

theorem OMA.solution : OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1_H2_R1_H2_R1_H4_R1.H1 :=
  main_proof
