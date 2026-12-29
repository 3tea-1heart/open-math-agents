import OMAReductions.R_mo_141744_R1_H2_R1

/-!
# Proof of `mo-141744.R1.H2.R1.H1`

No perfect cuboid `(a, b, c, x, y, z, R)` has an odd edge `a ≤ 10000` with `3 ∣ b` and `3 ∣ c`.

## Method
1. **Divisor parameterization:** From `a^2 + b^2 = x^2` with `0 < a, b`, setting `u = x - b` gives
   `0 < u < a`, `u ∣ a^2`, `a^2 / u = u + 2*b`, and `b = (a^2 / u - u) / 2` (and analogously for `c`).
2. **Geometric / congruence constraints:**
   - `4 ∣ b`, `4 ∣ c`, and `16 ∣ b ∨ 16 ∣ c` (from `a` odd modulo 8 and `b^2 + c^2 = z^2` modulo 16).
     By `(b, x) ↔ (c, y)` symmetry (which preserves `3 ∣ b ∧ 3 ∣ c`), WLOG `16 ∣ b`.
   - `9 ∣ b ∨ 9 ∣ c` (dividing `b^2 + c^2 = z^2` by `9` and applying `OMA.R_mo_141744_R1.three_dvd_leg`).
   - `b ≠ c` (since `2 * b^2 = z^2` has no positive integer solution by 2-adic valuation).
   - `p ∣ a ∨ p ∣ b ∨ p ∣ c` for `p ∈ {5, 7, 11, 19}` (scaling by `a⁻¹` modulo `p` on `Fin p`).
3. **Zero-data in-kernel factorization & 7-prime modular QR elimination:**
   Every odd `a ≤ 9999` is factored in-kernel by early-stop trial division over the 24 odd primes `≤ 97`
   (`101^2 = 10201 > 9999`), certified to generate all divisors `u < a` of `a^2`. Across all `5,000`
   odd `a ≤ 9999`, only `2,162` pairs survive the congruence filters, and all `2,162` are refuted by
   small-modulus quadratic-residue checks modulo `[13, 17, 23, 29, 31, 37, 41]` (zero `Nat.sqrt`,
   zero big-int multiplication, standard kernel reduction only), verified across 25 chunks of 200 via `decide +kernel`.

## Attribution
- Classical perfect-cuboid modular obstructions and computational lower bounds:
  M. Kraitchik (1945), *Scripta Mathematica* 11, 317–326;
  I. Korec (1992), *Mathematica Slovaca* 42(5), 565–582.
- Problem statement `mo-141744`: `@jarrettbranch` (PR #69573).
- Upstream reduction `mo-141744.R1` (including `three_dvd_leg`): `@chaselario` (PR #265961).
- Reduction `mo-141744.R1.H2.R1`: `@walterreade` (commit `849b94fa`, Receipt 155731).
- Lean 4 formalization of `mo-141744.R1.H2.R1.H1`: `@bdolan02`.
-/

namespace OMA.P_mo_141744_R1_H2_R1_H1

/-! ### Part 1: Divisor parameterization with explicit natural-number subtraction guards -/

private lemma exists_divisor_of_pyth {a b x : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a ^ 2 + b ^ 2 = x ^ 2) :
    ∃ u : ℕ, 0 < u ∧ u < a ∧ u ∣ a ^ 2 ∧ b = (a ^ 2 / u - u) / 2 := by
  have hbx : b < x := by
    by_contra hle
    push Not at hle
    have hsq := Nat.pow_le_pow_left hle 2
    nlinarith
  let u := x - b
  have hx : x = u + b := by omega
  have hu_pos : 0 < u := by omega
  have hmul : u * (u + 2 * b) = a ^ 2 := by
    rw [hx] at h
    nlinarith
  have hu_lt : u < a := by
    by_contra hge
    push Not at hge
    have hsq := Nat.pow_le_pow_left hge 2
    nlinarith
  have hdvd : u ∣ a ^ 2 := ⟨u + 2 * b, hmul.symm⟩
  have hdiv : a ^ 2 / u = u + 2 * b := by
    rw [← hmul, Nat.mul_div_cancel_left _ hu_pos]
  have hb_eq : b = (a ^ 2 / u - u) / 2 := by
    rw [hdiv]
    omega
  exact ⟨u, hu_pos, hu_lt, hdvd, hb_eq⟩

/-! ### Part 2: Geometric & modular constraints -/

private lemma sq_mod8 (n : ℕ) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
  have hlt : n % 8 < 8 := Nat.mod_lt n (by decide)
  generalize hr : n % 8 = r at hlt
  rw [Nat.pow_mod, hr]
  interval_cases r <;> decide

private lemma four_dvd_of_odd_pyth {a b x : ℕ} (ha : a % 2 = 1)
    (h : a ^ 2 + b ^ 2 = x ^ 2) : 4 ∣ b := by
  have ha8 : a ^ 2 % 8 = 1 := by
    have : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
    rcases this with h1 | h1 | h1 | h1 <;> simp [Nat.pow_mod, h1]
  have hx8 := sq_mod8 x
  have hb_sq8 := sq_mod8 b
  have hb8 : b ^ 2 % 8 = 0 := by
    have hsum := congrArg (· % 8) h
    rw [Nat.add_mod, ha8] at hsum
    omega
  by_contra h4
  have hlt : b % 8 < 8 := Nat.mod_lt b (by decide)
  have hne : b % 8 ≠ 0 ∧ b % 8 ≠ 4 := by omega
  generalize hr : b % 8 = r at hlt hne
  rw [Nat.pow_mod, hr] at hb8
  interval_cases r <;> simp_all

private lemma sixteen_dvd_or {a b c x y z : ℕ} (ha : a % 2 = 1)
    (e1 : a ^ 2 + b ^ 2 = x ^ 2) (e2 : a ^ 2 + c ^ 2 = y ^ 2)
    (e3 : b ^ 2 + c ^ 2 = z ^ 2) : 16 ∣ b ∨ 16 ∣ c := by
  obtain ⟨b1, rfl⟩ := four_dvd_of_odd_pyth ha e1
  obtain ⟨c1, rfl⟩ := four_dvd_of_odd_pyth ha e2
  have hz4 : 4 ∣ z := by
    have hz16 : 16 ∣ z ^ 2 := ⟨b1 ^ 2 + c1 ^ 2, by linarith⟩
    have hz2 : 2 ∣ z := Nat.prime_two.dvd_of_dvd_pow (dvd_trans (by decide : 2 ∣ 16) hz16)
    obtain ⟨z', rfl⟩ := hz2
    have hz'2 : 2 ∣ z' := Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨2 * (b1 ^ 2 + c1 ^ 2), by linarith⟩
    obtain ⟨z1, rfl⟩ := hz'2
    exact ⟨z1, by ring⟩
  obtain ⟨z1, rfl⟩ := hz4
  have h1 : b1 ^ 2 + c1 ^ 2 = z1 ^ 2 := by nlinarith
  have hmod16 : ∀ r s t : Fin 16,
      (r.val ^ 2 + s.val ^ 2) % 16 = t.val ^ 2 % 16 → r.val % 4 = 0 ∨ s.val % 4 = 0 := by
    decide
  have hcongr : ((b1 % 16) ^ 2 + (c1 % 16) ^ 2) % 16 = (z1 % 16) ^ 2 % 16 := by
    rw [Nat.add_mod, ← Nat.pow_mod b1 2 16, ← Nat.pow_mod c1 2 16, ← Nat.add_mod, h1, Nat.pow_mod]
  have hres := hmod16 ⟨b1 % 16, Nat.mod_lt _ (by decide)⟩
    ⟨c1 % 16, Nat.mod_lt _ (by decide)⟩ ⟨z1 % 16, Nat.mod_lt _ (by decide)⟩ hcongr
  rcases hres with hb1 | hc1
  · dsimp only at hb1
    rw [Nat.mod_mod_of_dvd b1 (by decide : 4 ∣ 16)] at hb1
    left; exact ⟨b1 / 4, by omega⟩
  · dsimp only at hc1
    rw [Nat.mod_mod_of_dvd c1 (by decide : 4 ∣ 16)] at hc1
    right; exact ⟨c1 / 4, by omega⟩

private lemma nine_dvd_or_of_three_dvd {b c z : ℕ}
    (hb : 3 ∣ b) (hc : 3 ∣ c) (e3 : b ^ 2 + c ^ 2 = z ^ 2) :
    9 ∣ b ∨ 9 ∣ c := by
  obtain ⟨b1, rfl⟩ := hb
  obtain ⟨c1, rfl⟩ := hc
  have hz9 : 9 ∣ z ^ 2 := ⟨b1 ^ 2 + c1 ^ 2, by linarith⟩
  have hz3 : 3 ∣ z := Nat.prime_three.dvd_of_dvd_pow (dvd_trans (by decide : 3 ∣ 9) hz9)
  obtain ⟨z1, rfl⟩ := hz3
  have h1 : b1 ^ 2 + c1 ^ 2 = z1 ^ 2 := by nlinarith
  rcases OMA.R_mo_141744_R1.three_dvd_leg h1 with ⟨b2, rfl⟩ | ⟨c2, rfl⟩
  · exact Or.inl ⟨b2, by ring⟩
  · exact Or.inr ⟨c2, by ring⟩

private lemma legs_ne_of_pyth {b c z : ℕ} (hb : 0 < b) (e3 : b ^ 2 + c ^ 2 = z ^ 2) :
    b ≠ c := by
  rintro rfl
  have hz : z ≠ 0 := by intro h0; rw [h0] at e3; nlinarith
  have h2 : 2 * b ^ 2 = z ^ 2 := by linarith
  have hf := congrArg (fun n => n.factorization 2) h2
  rw [Nat.factorization_mul (by decide) (pow_ne_zero 2 (Nat.ne_of_gt hb)),
      Nat.factorization_pow, Nat.factorization_pow] at hf
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Nat.prime_two.factorization_self] at hf
  omega

/-! ### Part 3: Quadratic-residue bitmask helper & prime divisibility (`5, 7, 11, 19`) -/

private def isQR (mask r : ℕ) : Bool :=
  (mask >>> r) % 2 == 1

private lemma isQR_sq_mod (p mask : ℕ) (hp : 0 < p)
    (hqr : ∀ r : Fin p, isQR mask (r.val ^ 2 % p) = true) (n : ℕ) :
    isQR mask (n ^ 2 % p) = true := by
  rw [Nat.pow_mod]
  exact hqr ⟨n % p, Nat.mod_lt n hp⟩

private lemma prime_dvd_of_no_unit_sol (p mask : ℕ) (hp : p.Prime)
    (hinv : ∀ r : Fin p, r.val ≠ 0 → ∃ k : Fin p, (r.val * k.val) % p = 1)
    (hqr : ∀ r : Fin p, isQR mask (r.val ^ 2 % p) = true)
    (hno : ∀ B C : Fin p, B.val ≠ 0 → C.val ≠ 0 →
      (isQR mask ((1 + B.val ^ 2) % p) &&
       isQR mask ((1 + C.val ^ 2) % p) &&
       isQR mask ((B.val ^ 2 + C.val ^ 2) % p) &&
       isQR mask ((1 + B.val ^ 2 + C.val ^ 2) % p)) = false)
    {a b c x y z R : ℕ}
    (e1 : a ^ 2 + b ^ 2 = x ^ 2) (e2 : a ^ 2 + c ^ 2 = y ^ 2)
    (e3 : b ^ 2 + c ^ 2 = z ^ 2) (e4 : a ^ 2 + b ^ 2 + c ^ 2 = R ^ 2) :
    p ∣ a ∨ p ∣ b ∨ p ∣ c := by
  by_contra h
  push Not at h
  rcases h with ⟨hna, hnb, hnc⟩
  have ha0 : a % p ≠ 0 := fun hz => hna (Nat.dvd_of_mod_eq_zero hz)
  obtain ⟨k, hk⟩ := hinv ⟨a % p, Nat.mod_lt a hp.pos⟩ ha0
  have hak : (a * k.val) % p = 1 := by
    rw [Nat.mul_mod, Nat.mod_eq_of_lt k.isLt]
    exact hk
  have hnk : ¬ p ∣ k.val := by
    intro hdk
    have hdak : p ∣ a * k.val := dvd_mul_of_dvd_right hdk a
    have h0 : (a * k.val) % p = 0 := Nat.mod_eq_zero_of_dvd hdak
    omega
  have hbk0 : (b * k.val) % p ≠ 0 := by
    intro hz
    have hdbk : p ∣ b * k.val := Nat.dvd_of_mod_eq_zero hz
    rcases hp.dvd_mul.mp hdbk with hdb | hdk
    · exact hnb hdb
    · exact hnk hdk
  have hck0 : (c * k.val) % p ≠ 0 := by
    intro hz
    have hdck : p ∣ c * k.val := Nat.dvd_of_mod_eq_zero hz
    rcases hp.dvd_mul.mp hdck with hdc | hdk
    · exact hnc hdc
    · exact hnk hdk
  let B : Fin p := ⟨(b * k.val) % p, Nat.mod_lt _ hp.pos⟩
  let C : Fin p := ⟨(c * k.val) % p, Nat.mod_lt _ hp.pos⟩
  have he1' : (a * k.val) ^ 2 + (b * k.val) ^ 2 = (x * k.val) ^ 2 := by
    calc (a * k.val) ^ 2 + (b * k.val) ^ 2 = (a ^ 2 + b ^ 2) * k.val ^ 2 := by ring
      _ = x ^ 2 * k.val ^ 2 := by rw [e1]
      _ = (x * k.val) ^ 2 := by ring
  have he2' : (a * k.val) ^ 2 + (c * k.val) ^ 2 = (y * k.val) ^ 2 := by
    calc (a * k.val) ^ 2 + (c * k.val) ^ 2 = (a ^ 2 + c ^ 2) * k.val ^ 2 := by ring
      _ = y ^ 2 * k.val ^ 2 := by rw [e2]
      _ = (y * k.val) ^ 2 := by ring
  have he3' : (b * k.val) ^ 2 + (c * k.val) ^ 2 = (z * k.val) ^ 2 := by
    calc (b * k.val) ^ 2 + (c * k.val) ^ 2 = (b ^ 2 + c ^ 2) * k.val ^ 2 := by ring
      _ = z ^ 2 * k.val ^ 2 := by rw [e3]
      _ = (z * k.val) ^ 2 := by ring
  have he4' : (a * k.val) ^ 2 + (b * k.val) ^ 2 + (c * k.val) ^ 2 = (R * k.val) ^ 2 := by
    calc (a * k.val) ^ 2 + (b * k.val) ^ 2 + (c * k.val) ^ 2
        = (a ^ 2 + b ^ 2 + c ^ 2) * k.val ^ 2 := by ring
      _ = R ^ 2 * k.val ^ 2 := by rw [e4]
      _ = (R * k.val) ^ 2 := by ring
  have h1 : (1 + B.val ^ 2) % p = (x * k.val) ^ 2 % p := by
    calc (1 + B.val ^ 2) % p
        = (1 ^ 2 % p + ((b * k.val) % p) ^ 2 % p) % p := by
            simp only [one_pow]; exact Nat.add_mod 1 (B.val ^ 2) p
      _ = ((a * k.val) ^ 2 % p + (b * k.val) ^ 2 % p) % p := by
            rw [Nat.pow_mod (a * k.val) 2 p, hak, Nat.pow_mod (b * k.val) 2 p]
      _ = ((a * k.val) ^ 2 + (b * k.val) ^ 2) % p := (Nat.add_mod _ _ _).symm
      _ = (x * k.val) ^ 2 % p := by rw [he1']
  have h2 : (1 + C.val ^ 2) % p = (y * k.val) ^ 2 % p := by
    calc (1 + C.val ^ 2) % p
        = (1 ^ 2 % p + ((c * k.val) % p) ^ 2 % p) % p := by
            simp only [one_pow]; exact Nat.add_mod 1 (C.val ^ 2) p
      _ = ((a * k.val) ^ 2 % p + (c * k.val) ^ 2 % p) % p := by
            rw [Nat.pow_mod (a * k.val) 2 p, hak, Nat.pow_mod (c * k.val) 2 p]
      _ = ((a * k.val) ^ 2 + (c * k.val) ^ 2) % p := (Nat.add_mod _ _ _).symm
      _ = (y * k.val) ^ 2 % p := by rw [he2']
  have h3 : (B.val ^ 2 + C.val ^ 2) % p = (z * k.val) ^ 2 % p := by
    calc (B.val ^ 2 + C.val ^ 2) % p
        = (((b * k.val) % p) ^ 2 % p + ((c * k.val) % p) ^ 2 % p) % p := Nat.add_mod _ _ _
      _ = ((b * k.val) ^ 2 % p + (c * k.val) ^ 2 % p) % p := by
            rw [← Nat.pow_mod (b * k.val) 2 p, ← Nat.pow_mod (c * k.val) 2 p]
      _ = ((b * k.val) ^ 2 + (c * k.val) ^ 2) % p := (Nat.add_mod _ _ _).symm
      _ = (z * k.val) ^ 2 % p := by rw [he3']
  have h4 : (1 + B.val ^ 2 + C.val ^ 2) % p = (R * k.val) ^ 2 % p := by
    calc (1 + B.val ^ 2 + C.val ^ 2) % p
        = ((1 + B.val ^ 2) % p + ((c * k.val) % p) ^ 2 % p) % p := Nat.add_mod _ _ _
      _ = ((x * k.val) ^ 2 % p + (c * k.val) ^ 2 % p) % p := by
            rw [h1, ← Nat.pow_mod (c * k.val) 2 p]
      _ = ((x * k.val) ^ 2 + (c * k.val) ^ 2) % p := (Nat.add_mod _ _ _).symm
      _ = (R * k.val) ^ 2 % p := by rw [← he1', he4']
  have hq1 : isQR mask ((1 + B.val ^ 2) % p) = true := h1 ▸ isQR_sq_mod p mask hp.pos hqr (x * k.val)
  have hq2 : isQR mask ((1 + C.val ^ 2) % p) = true := h2 ▸ isQR_sq_mod p mask hp.pos hqr (y * k.val)
  have hq3 : isQR mask ((B.val ^ 2 + C.val ^ 2) % p) = true := h3 ▸ isQR_sq_mod p mask hp.pos hqr (z * k.val)
  have hq4 : isQR mask ((1 + B.val ^ 2 + C.val ^ 2) % p) = true := h4 ▸ isQR_sq_mod p mask hp.pos hqr (R * k.val)
  have hcontra := hno B C hbk0 hck0
  simp [hq1, hq2, hq3, hq4] at hcontra

private lemma five_dvd_or {a b c x y z R : ℕ}
    (e1 : a ^ 2 + b ^ 2 = x ^ 2) (e2 : a ^ 2 + c ^ 2 = y ^ 2)
    (e3 : b ^ 2 + c ^ 2 = z ^ 2) (e4 : a ^ 2 + b ^ 2 + c ^ 2 = R ^ 2) :
    5 ∣ a ∨ 5 ∣ b ∨ 5 ∣ c :=
  prime_dvd_of_no_unit_sol 5 19 (by decide) (by decide) (by decide) (by decide) e1 e2 e3 e4

private lemma seven_dvd_or {a b c x y z R : ℕ}
    (e1 : a ^ 2 + b ^ 2 = x ^ 2) (e2 : a ^ 2 + c ^ 2 = y ^ 2)
    (e3 : b ^ 2 + c ^ 2 = z ^ 2) (e4 : a ^ 2 + b ^ 2 + c ^ 2 = R ^ 2) :
    7 ∣ a ∨ 7 ∣ b ∨ 7 ∣ c :=
  prime_dvd_of_no_unit_sol 7 23 (by decide) (by decide) (by decide) (by decide) e1 e2 e3 e4

private lemma eleven_dvd_or {a b c x y z R : ℕ}
    (e1 : a ^ 2 + b ^ 2 = x ^ 2) (e2 : a ^ 2 + c ^ 2 = y ^ 2)
    (e3 : b ^ 2 + c ^ 2 = z ^ 2) (e4 : a ^ 2 + b ^ 2 + c ^ 2 = R ^ 2) :
    11 ∣ a ∨ 11 ∣ b ∨ 11 ∣ c :=
  prime_dvd_of_no_unit_sol 11 571 (by decide) (by decide) (by decide) (by decide) e1 e2 e3 e4

private lemma nineteen_dvd_or {a b c x y z R : ℕ}
    (e1 : a ^ 2 + b ^ 2 = x ^ 2) (e2 : a ^ 2 + c ^ 2 = y ^ 2)
    (e3 : b ^ 2 + c ^ 2 = z ^ 2) (e4 : a ^ 2 + b ^ 2 + c ^ 2 = R ^ 2) :
    19 ∣ a ∨ 19 ∣ b ∨ 19 ∣ c :=
  prime_dvd_of_no_unit_sol 19 199411 (by decide) (by decide) (by decide) (by decide) e1 e2 e3 e4

/-! ### Part 4: Certified in-kernel factorization of odd `a ≤ 9999` & divisor completeness -/

private def oddPrimes97 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private lemma oddPrimes97_props :
    (∀ p ∈ oddPrimes97, p.Prime ∧ 3 ≤ p ∧ p ≤ 97) ∧ oddPrimes97.Pairwise (· < ·) := by
  decide

private lemma prime_le_97_mem {q : ℕ} (hq : q.Prime) (hle : q ≤ 97) :
    q = 2 ∨ q ∈ oddPrimes97 := by
  have hfin : ∀ r : Fin 98, r.val.Prime → r.val = 2 ∨ r.val ∈ oddPrimes97 := by decide
  exact hfin ⟨q, Nat.lt_succ_of_le hle⟩ hq

private lemma prime_le_100_le_97 {q : ℕ} (hq : q.Prime) (hle : q ≤ 100) : q ≤ 97 := by
  have hfin : ∀ r : Fin 101, r.val.Prime → r.val ≤ 97 := by decide
  exact hfin ⟨q, Nat.lt_succ_of_le hle⟩ hq

private def prodPow : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * prodPow rest

private def stripPow (p : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, rem, e => (rem, e)
  | fuel + 1, rem, e =>
      if rem % p == 0 then stripPow p fuel (rem / p) (e + 1) else (rem, e)

private lemma stripPow_spec (p : ℕ) :
    ∀ (fuel rem e : ℕ), 0 < rem → 3 ≤ p → rem < p ^ fuel →
      let r := stripPow p fuel rem e
      r.1 * p ^ r.2 = rem * p ^ e ∧ 0 < r.1 ∧ r.1 ∣ rem ∧ ¬ p ∣ r.1 := by
  intro fuel
  induction fuel with
  | zero =>
      intro rem _ hpos _ hlt
      simp only [pow_zero] at hlt
      omega
  | succ fuel ih =>
      intro rem e hpos hp hlt
      simp only [stripPow]
      split_ifs with hmod
      · have hd : p ∣ rem := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
        have hmul : p * (rem / p) = rem := Nat.mul_div_cancel' hd
        have hpos' : 0 < rem / p := by nlinarith
        have hlt' : rem / p < p ^ fuel := by
          have : p * (rem / p) < p * p ^ fuel := by
            rw [hmul, ← pow_succ']
            exact hlt
          exact Nat.lt_of_mul_lt_mul_left this
        obtain ⟨hprod, hpos1, hdvd1, hndvd1⟩ := ih (rem / p) (e + 1) hpos' hp hlt'
        refine ⟨?_, hpos1, dvd_trans hdvd1 ⟨p, by rw [mul_comm, hmul]⟩, hndvd1⟩
        calc (stripPow p fuel (rem / p) (e + 1)).1 * p ^ (stripPow p fuel (rem / p) (e + 1)).2
            = (rem / p) * p ^ (e + 1) := hprod
          _ = (p * (rem / p)) * p ^ e := by rw [pow_succ]; ring
          _ = rem * p ^ e := by rw [hmul]
      · refine ⟨rfl, hpos, dvd_refl rem, ?_⟩
        intro hd
        exact hmod (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd))

private def factorOddGo : List ℕ → ℕ → List (ℕ × ℕ)
  | [], rem => if 1 < rem then [(rem, 1)] else []
  | p :: ps, rem =>
      if p * p > rem then
        if 1 < rem then [(rem, 1)] else []
      else
        let r := stripPow p 10 rem 0
        if 0 < r.2 then (p, r.2) :: factorOddGo ps r.1 else factorOddGo ps r.1

private def factorOdd (a : ℕ) : List (ℕ × ℕ) :=
  factorOddGo oddPrimes97 a

private lemma factorOddGo_spec :
    ∀ (ps : List ℕ) (rem : ℕ),
      0 < rem → rem ≤ 9999 →
      (∀ p ∈ ps, p.Prime ∧ 3 ≤ p ∧ p ≤ 97) →
      ps.Pairwise (· < ·) →
      (∀ q : ℕ, q.Prime → q ≤ 97 → q ∉ ps → ¬ q ∣ rem) →
      prodPow (factorOddGo ps rem) = rem ∧
      ∀ pe ∈ factorOddGo ps rem, pe.1.Prime := by
  intro ps
  induction ps with
  | nil =>
      intro rem hpos hle _ _ hcleared
      simp only [factorOddGo]
      split_ifs with h1
      · refine ⟨by simp [prodPow], ?_⟩
        intro pe hpe
        simp only [List.mem_singleton] at hpe
        subst hpe
        by_contra hnp
        have hpp := Nat.minFac_prime (by omega : rem ≠ 1)
        have hsq := Nat.minFac_sq_le_self hpos hnp
        have hle100 : rem.minFac ≤ 100 := by
          by_contra hgt
          push Not at hgt
          have : 101 ^ 2 ≤ rem.minFac ^ 2 := Nat.pow_le_pow_left hgt 2
          omega
        have hle97 := prime_le_100_le_97 hpp hle100
        exact hcleared rem.minFac hpp hle97 (by simp) (Nat.minFac_dvd rem)
      · exact ⟨by simp [prodPow]; omega, by simp⟩
  | cons p rest ih =>
      intro rem hpos hle hps hpair hcleared
      have hp_all := hps p (by simp)
      rcases hp_all with ⟨hp_prime, hp3, hp97⟩
      have hrest_ps : ∀ q ∈ rest, q.Prime ∧ 3 ≤ q ∧ q ≤ 97 := fun q hq => hps q (by simp [hq])
      rcases List.pairwise_cons.mp hpair with ⟨hp_lt_rest, hrest_pair⟩
      simp only [factorOddGo]
      by_cases hstop : p * p > rem
      · simp only [hstop, ↓reduceIte]
        by_cases h1 : 1 < rem
        · simp only [h1, ↓reduceIte]
          refine ⟨by simp [prodPow], ?_⟩
          intro pe hpe
          simp only [List.mem_singleton] at hpe
          subst hpe
          by_contra hnp
          have hpp := Nat.minFac_prime (by omega : rem ≠ 1)
          have hsq := Nat.minFac_sq_le_self hpos hnp
          have hlt_p : rem.minFac < p := by
            by_contra hge
            push Not at hge
            have : p * p ≤ rem.minFac ^ 2 := by rw [sq]; exact Nat.mul_le_mul hge hge
            omega
          have hnotmem : rem.minFac ∉ p :: rest := by
            simp only [List.mem_cons, not_or]
            refine ⟨by omega, fun hmem => ?_⟩
            have := hp_lt_rest rem.minFac hmem
            omega
          exact hcleared rem.minFac hpp (by omega) hnotmem (Nat.minFac_dvd rem)
        · simp only [h1, ↓reduceIte]
          exact ⟨by simp [prodPow]; omega, by simp⟩
      · simp only [hstop, ↓reduceIte]
        have hlt10 : rem < p ^ 10 := by
          have : 3 ^ 10 ≤ p ^ 10 := Nat.pow_le_pow_left hp3 10
          omega
        obtain ⟨hprod, hpos', hdvd', hndvd_p⟩ := stripPow_spec p 10 rem 0 hpos hp3 hlt10
        simp only [pow_zero, mul_one] at hprod
        have hle' : (stripPow p 10 rem 0).1 ≤ 9999 :=
          le_trans (Nat.le_of_dvd hpos hdvd') hle
        have hcleared' : ∀ q : ℕ, q.Prime → q ≤ 97 → q ∉ rest →
            ¬ q ∣ (stripPow p 10 rem 0).1 := by
          intro q hq hq97 hqnot hdq
          by_cases hqp : q = p
          · exact hndvd_p (hqp ▸ hdq)
          · have hnotcons : q ∉ p :: rest := by
              simp only [List.mem_cons, not_or]
              exact ⟨hqp, hqnot⟩
            exact hcleared q hq hq97 hnotcons (dvd_trans hdq hdvd')
        obtain ⟨hrec_prod, hrec_prime⟩ := ih (stripPow p 10 rem 0).1 hpos' hle'
          hrest_ps hrest_pair hcleared'
        by_cases he0 : 0 < (stripPow p 10 rem 0).2
        · simp only [he0, ↓reduceIte]
          refine ⟨?_, ?_⟩
          · simp only [prodPow, hrec_prod]
            rw [mul_comm, hprod]
          · intro pe hpe
            simp only [List.mem_cons] at hpe
            rcases hpe with rfl | htail
            · exact hp_prime
            · exact hrec_prime pe htail
        · simp only [he0, ↓reduceIte]
          have hez : (stripPow p 10 rem 0).2 = 0 := by omega
          rw [hez, pow_zero, mul_one] at hprod
          exact ⟨by rw [hrec_prod, hprod], hrec_prime⟩

private lemma factorOdd_spec {a : ℕ} (ha_pos : 0 < a) (ha_le : a ≤ 9999) (ha_odd : a % 2 = 1) :
    prodPow (factorOdd a) = a ∧ ∀ pe ∈ factorOdd a, pe.1.Prime := by
  refine factorOddGo_spec oddPrimes97 a ha_pos ha_le
    oddPrimes97_props.1 oddPrimes97_props.2 ?_
  intro q hq hq97 hqnot hqa
  rcases prime_le_97_mem hq hq97 with rfl | hmem
  · omega
  · exact hqnot hmem

private def extendDivs (lim p : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _ => []
  | fuel + 1, cur, ds =>
      (ds.filterMap fun d => let v := d * cur; if v < lim then some v else none) ++
      extendDivs lim p fuel (cur * p) ds

private lemma mem_extendDivs (lim p : ℕ) :
    ∀ (fuel cur j : ℕ) (ds : List ℕ) (d : ℕ),
      j < fuel → d ∈ ds → d * (cur * p ^ j) < lim →
      d * (cur * p ^ j) ∈ extendDivs lim p fuel cur ds := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hj; omega
  | succ fuel ih =>
      intro cur j ds d hj hd hlt
      simp only [extendDivs]
      cases j with
      | zero =>
          simp only [pow_zero, mul_one] at hlt ⊢
          apply List.mem_append_left
          exact List.mem_filterMap.mpr ⟨d, hd, by simp [hlt]⟩
      | succ j' =>
          apply List.mem_append_right
          have hrew : d * (cur * p ^ (j' + 1)) = d * (cur * p * p ^ j') := by
            rw [pow_succ', mul_assoc]
          rw [hrew] at hlt ⊢
          exact ih (cur * p) j' ds d (by omega) hd hlt

private def divsSqLt (lim : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => if 1 < lim then [1] else []
  | (p, e) :: rest => extendDivs lim p (2 * e + 1) 1 (divsSqLt lim rest)

private lemma mem_divsSqLt_of_dvd {lim : ℕ} (fs : List (ℕ × ℕ))
    (hprime : ∀ pe ∈ fs, pe.1.Prime) {u : ℕ} (hu_pos : 0 < u) (hu_lt : u < lim)
    (hdvd : u ∣ (prodPow fs) ^ 2) : u ∈ divsSqLt lim fs := by
  induction fs generalizing u with
  | nil =>
      simp only [prodPow, one_pow, Nat.dvd_one] at hdvd
      subst hdvd
      simp [divsSqLt, hu_lt]
  | cons pe rest ih =>
      rcases pe with ⟨p, e⟩
      have hp : p.Prime := hprime (p, e) (by simp)
      have hrest : ∀ q ∈ rest, q.1.Prime := fun q hq => hprime q (by simp [hq])
      simp only [prodPow, mul_pow, ← pow_mul] at hdvd
      rw [Nat.mul_comm e 2] at hdvd
      rcases Nat.dvd_mul.mp hdvd with ⟨d1, d2, hd1, hd2, rfl⟩
      rcases (Nat.dvd_prime_pow hp).mp hd1 with ⟨j, hj, rfl⟩
      have hd2_pos : 0 < d2 := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hu_pos
      have hpj_pos : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
      have hd2_lt : d2 < lim := lt_of_le_of_lt (Nat.le_mul_of_pos_left d2 hpj_pos) hu_lt
      have hmem2 : d2 ∈ divsSqLt lim rest := ih hrest hd2_pos hd2_lt hd2
      have hrew : p ^ j * d2 = d2 * (1 * p ^ j) := by ring
      rw [hrew] at hu_lt ⊢
      exact mem_extendDivs lim p (2 * e + 1) 1 j (divsSqLt lim rest) d2 (by omega) hmem2 hu_lt

/-! ### Part 5: 7-prime modular QR checker & partitioned pair verifier -/

private def failsQR1 (p mask a b c : ℕ) : Bool :=
  let bm := b % p
  let cm := c % p
  let s2 := (bm * bm + cm * cm) % p
  if !isQR mask s2 then true
  else
    let am := a % p
    let s3 := (am * am + s2) % p
    !isQR mask s3

private lemma failsQR1_false_of_sq (p mask : ℕ) (hp : 0 < p)
    (hqr : ∀ r : Fin p, isQR mask (r.val ^ 2 % p) = true)
    {a b c z R : ℕ} (e3 : b ^ 2 + c ^ 2 = z ^ 2) (e4 : a ^ 2 + b ^ 2 + c ^ 2 = R ^ 2) :
    failsQR1 p mask a b c = false := by
  have hs2 : ((b % p) * (b % p) + (c % p) * (c % p)) % p = z ^ 2 % p := by
    rw [Nat.add_mod, ← Nat.mul_mod b b, ← Nat.mul_mod c c, ← sq b, ← sq c, ← Nat.add_mod, e3]
  have haR : a ^ 2 + z ^ 2 = R ^ 2 := by omega
  have hs3 : ((a % p) * (a % p) + z ^ 2 % p) % p = R ^ 2 % p := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.mul_mod a a, ← sq a, ← Nat.add_mod, haR]
  have hq2 : isQR mask (z ^ 2 % p) = true := isQR_sq_mod p mask hp hqr z
  have hq3 : isQR mask (R ^ 2 % p) = true := isQR_sq_mod p mask hp hqr R
  simp only [failsQR1, hs2, hs3, hq2, hq3, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private def failsQR7 (a b c : ℕ) : Bool :=
  failsQR1 13 5659 a b c ||
  failsQR1 17 107287 a b c ||
  failsQR1 23 340831 a b c ||
  failsQR1 29 332473075 a b c ||
  failsQR1 31 303908791 a b c ||
  failsQR1 37 96068509339 a b c ||
  failsQR1 41 1870503675703 a b c

private lemma failsQR7_false_of_sq {a b c z R : ℕ}
    (e3 : b ^ 2 + c ^ 2 = z ^ 2) (e4 : a ^ 2 + b ^ 2 + c ^ 2 = R ^ 2) :
    failsQR7 a b c = false := by
  have h13 := failsQR1_false_of_sq 13 5659 (by decide) (by decide) e3 e4
  have h17 := failsQR1_false_of_sq 17 107287 (by decide) (by decide) e3 e4
  have h23 := failsQR1_false_of_sq 23 340831 (by decide) (by decide) e3 e4
  have h29 := failsQR1_false_of_sq 29 332473075 (by decide) (by decide) e3 e4
  have h31 := failsQR1_false_of_sq 31 303908791 (by decide) (by decide) e3 e4
  have h37 := failsQR1_false_of_sq 37 96068509339 (by decide) (by decide) e3 e4
  have h41 := failsQR1_false_of_sq 41 1870503675703 (by decide) (by decide) e3 e4
  simp [failsQR7, h13, h17, h23, h29, h31, h37, h41]

private structure Cand where
  val : ℕ
  d9  : Bool
  d5  : Bool
  d7  : Bool
  d11 : Bool
  d19 : Bool

private def mkCand (b : ℕ) : Cand :=
  ⟨b, b % 9 == 0, b % 5 == 0, b % 7 == 0, b % 11 == 0, b % 19 == 0⟩

private def checkA (a : ℕ) : Bool :=
  let ds := divsSqLt a (factorOdd a)
  let a2 := a * a
  let a5  := a % 5 == 0
  let a7  := a % 7 == 0
  let a11 := a % 11 == 0
  let a19 := a % 19 == 0
  let items := ds.filterMap fun u =>
    let b := (a2 / u - u) / 2
    if b % 3 == 0 then some (mkCand b) else none
  let b16 := items.filter fun x => x.val % 16 == 0
  let c19 := items.filter fun x => x.d19
  let c11 := items.filter fun x => x.d11
  let c19_11 := c19.filter fun x => x.d11
  let c19_11_7 := c19_11.filter fun x => x.d7
  let c19_11_7_9 := c19_11_7.filter fun x => x.d9
  b16.all fun b =>
    let need19 := !a19 && !b.d19
    let need11 := !a11 && !b.d11
    let need7  := !a7  && !b.d7
    let need9  := !b.d9
    let clist :=
      if need19 && need11 && need7 && need9 then c19_11_7_9
      else if need19 && need11 && need7 then c19_11_7
      else if need19 && need11 then c19_11
      else if need19 then c19
      else if need11 then c11
      else items
    clist.all fun c =>
      if b.val == c.val then true
      else if !(b.d9 || c.d9) || !(a5 || b.d5 || c.d5) || !(a7 || b.d7 || c.d7) ||
              !(a11 || b.d11 || c.d11) || !(a19 || b.d19 || c.d19) then true
      else failsQR7 a b.val c.val

private lemma checkA_sound {a b c x y z R : ℕ}
    (hcheck : checkA a = true)
    (ha_pos : 0 < a) (ha_le : a ≤ 9999) (ha_odd : a % 2 = 1)
    (hb_pos : 0 < b) (hc_pos : 0 < c)
    (e1 : a ^ 2 + b ^ 2 = x ^ 2) (e2 : a ^ 2 + c ^ 2 = y ^ 2)
    (e3 : b ^ 2 + c ^ 2 = z ^ 2) (e4 : a ^ 2 + b ^ 2 + c ^ 2 = R ^ 2)
    (hb3 : 3 ∣ b) (hc3 : 3 ∣ c) (hb16 : 16 ∣ b) : False := by
  obtain ⟨u, hu_pos, hu_lt, hu_dvd, hb_eq⟩ := exists_divisor_of_pyth ha_pos hb_pos e1
  obtain ⟨w, hw_pos, hw_lt, hw_dvd, hc_eq⟩ := exists_divisor_of_pyth ha_pos hc_pos e2
  obtain ⟨hprod, hprime⟩ := factorOdd_spec ha_pos ha_le ha_odd
  have hu_mem : u ∈ divsSqLt a (factorOdd a) :=
    mem_divsSqLt_of_dvd (factorOdd a) hprime hu_pos hu_lt (hprod.symm ▸ hu_dvd)
  have hw_mem : w ∈ divsSqLt a (factorOdd a) :=
    mem_divsSqLt_of_dvd (factorOdd a) hprime hw_pos hw_lt (hprod.symm ▸ hw_dvd)
  have hne : b ≠ c := legs_ne_of_pyth hb_pos e3
  have h9 := nine_dvd_or_of_three_dvd hb3 hc3 e3
  have h5 := five_dvd_or e1 e2 e3 e4
  have h7 := seven_dvd_or e1 e2 e3 e4
  have h11 := eleven_dvd_or e1 e2 e3 e4
  have h19 := nineteen_dvd_or e1 e2 e3 e4
  have hqr_false : failsQR7 a b c = false := failsQR7_false_of_sq e3 e4
  -- Unpack `checkA`
  dsimp only [checkA] at hcheck
  set ds := divsSqLt a (factorOdd a)
  set items := ds.filterMap fun t =>
    let v := (a * a / t - t) / 2
    if v % 3 == 0 then some (mkCand v) else none
  have hb_in : mkCand b ∈ items := by
    refine List.mem_filterMap.mpr ⟨u, hu_mem, ?_⟩
    have hbu : (a * a / u - u) / 2 = b := by rw [← sq, ← hb_eq]
    have hm3 : (b % 3 == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hb3)
    simp [hbu, hm3]
  have hc_in : mkCand c ∈ items := by
    refine List.mem_filterMap.mpr ⟨w, hw_mem, ?_⟩
    have hcw : (a * a / w - w) / 2 = c := by rw [← sq, ← hc_eq]
    have hm3 : (c % 3 == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hc3)
    simp [hcw, hm3]
  have hb16_in : mkCand b ∈ items.filter (fun t => t.val % 16 == 0) :=
    List.mem_filter.mpr ⟨hb_in, beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hb16)⟩
  have hball := List.all_eq_true.mp hcheck (mkCand b) hb16_in
  -- Translate divisibility disjunctions to Boolean equalities
  have hd9 : ((mkCand b).d9 || (mkCand c).d9) = true := by
    rcases h9 with h | h <;> simp [mkCand, Nat.mod_eq_zero_of_dvd h]
  have hd5 : ((a % 5 == 0) || (mkCand b).d5 || (mkCand c).d5) = true := by
    rcases h5 with h | h | h <;> simp [mkCand, Nat.mod_eq_zero_of_dvd h]
  have hd7 : ((a % 7 == 0) || (mkCand b).d7 || (mkCand c).d7) = true := by
    rcases h7 with h | h | h <;> simp [mkCand, Nat.mod_eq_zero_of_dvd h]
  have hd11 : ((a % 11 == 0) || (mkCand b).d11 || (mkCand c).d11) = true := by
    rcases h11 with h | h | h <;> simp [mkCand, Nat.mod_eq_zero_of_dvd h]
  have hd19 : ((a % 19 == 0) || (mkCand b).d19 || (mkCand c).d19) = true := by
    rcases h19 with h | h | h <;> simp [mkCand, Nat.mod_eq_zero_of_dvd h]
  -- Show `mkCand c` belongs to the selected partitioned `clist`
  have hc_in_clist :
      mkCand c ∈
        (if (!(a % 19 == 0) && !(mkCand b).d19) && (!(a % 11 == 0) && !(mkCand b).d11) &&
            (!(a % 7 == 0) && !(mkCand b).d7) && !(mkCand b).d9 then
          (((items.filter fun t => t.d19).filter fun t => t.d11).filter fun t => t.d7).filter fun t => t.d9
        else if (!(a % 19 == 0) && !(mkCand b).d19) && (!(a % 11 == 0) && !(mkCand b).d11) &&
            (!(a % 7 == 0) && !(mkCand b).d7) then
          ((items.filter fun t => t.d19).filter fun t => t.d11).filter fun t => t.d7
        else if (!(a % 19 == 0) && !(mkCand b).d19) && (!(a % 11 == 0) && !(mkCand b).d11) then
          (items.filter fun t => t.d19).filter fun t => t.d11
        else if !(a % 19 == 0) && !(mkCand b).d19 then
          items.filter fun t => t.d19
        else if !(a % 11 == 0) && !(mkCand b).d11 then
          items.filter fun t => t.d11
        else items) := by
    split_ifs with hA hB hC hD hE
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hA
      have hc19 : (mkCand c).d19 = true := by simp [hA.1.1.1.1, hA.1.1.1.2] at hd19; exact hd19
      have hc11 : (mkCand c).d11 = true := by simp [hA.1.1.2.1, hA.1.1.2.2] at hd11; exact hd11
      have hc7  : (mkCand c).d7  = true := by simp [hA.1.2.1, hA.1.2.2] at hd7; exact hd7
      have hc9  : (mkCand c).d9  = true := by simp [hA.2] at hd9; exact hd9
      simp only [List.mem_filter]
      exact ⟨⟨⟨⟨hc_in, hc19⟩, hc11⟩, hc7⟩, hc9⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hB
      have hc19 : (mkCand c).d19 = true := by simp [hB.1.1.1, hB.1.1.2] at hd19; exact hd19
      have hc11 : (mkCand c).d11 = true := by simp [hB.1.2.1, hB.1.2.2] at hd11; exact hd11
      have hc7  : (mkCand c).d7  = true := by simp [hB.2.1, hB.2.2] at hd7; exact hd7
      simp only [List.mem_filter]
      exact ⟨⟨⟨hc_in, hc19⟩, hc11⟩, hc7⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hC
      have hc19 : (mkCand c).d19 = true := by simp [hC.1.1, hC.1.2] at hd19; exact hd19
      have hc11 : (mkCand c).d11 = true := by simp [hC.2.1, hC.2.2] at hd11; exact hd11
      simp only [List.mem_filter]
      exact ⟨⟨hc_in, hc19⟩, hc11⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hD
      have hc19 : (mkCand c).d19 = true := by simp [hD.1, hD.2] at hd19; exact hd19
      exact List.mem_filter.mpr ⟨hc_in, hc19⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hE
      have hc11 : (mkCand c).d11 = true := by simp [hE.1, hE.2] at hd11; exact hd11
      exact List.mem_filter.mpr ⟨hc_in, hc11⟩
    · exact hc_in
  have hcall := List.all_eq_true.mp hball (mkCand c) hc_in_clist
  have hneq : ((mkCand b).val == (mkCand c).val) = false := by
    simp [mkCand, hne]
  simp only [hneq, hd9, hd5, hd7, hd11, hd19, Bool.not_true, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte] at hcall
  change failsQR7 a b c = true at hcall
  rw [hqr_false] at hcall
  exact Bool.false_ne_true hcall

/-! ### Part 6: Chunked kernel verification over all 5,000 odd `a ∈ [1, 9999]` -/

private def checkChunk (base : ℕ) : Bool :=
  (List.range 200).all fun j => checkA (2 * (base + j) + 1)

private lemma chunk_0  : checkChunk 0    = true := by decide +kernel
private lemma chunk_1  : checkChunk 200  = true := by decide +kernel
private lemma chunk_2  : checkChunk 400  = true := by decide +kernel
private lemma chunk_3  : checkChunk 600  = true := by decide +kernel
private lemma chunk_4  : checkChunk 800  = true := by decide +kernel
private lemma chunk_5  : checkChunk 1000 = true := by decide +kernel
private lemma chunk_6  : checkChunk 1200 = true := by decide +kernel
private lemma chunk_7  : checkChunk 1400 = true := by decide +kernel
private lemma chunk_8  : checkChunk 1600 = true := by decide +kernel
private lemma chunk_9  : checkChunk 1800 = true := by decide +kernel
private lemma chunk_10 : checkChunk 2000 = true := by decide +kernel
private lemma chunk_11 : checkChunk 2200 = true := by decide +kernel
private lemma chunk_12 : checkChunk 2400 = true := by decide +kernel
private lemma chunk_13 : checkChunk 2600 = true := by decide +kernel
private lemma chunk_14 : checkChunk 2800 = true := by decide +kernel
private lemma chunk_15 : checkChunk 3000 = true := by decide +kernel
private lemma chunk_16 : checkChunk 3200 = true := by decide +kernel
private lemma chunk_17 : checkChunk 3400 = true := by decide +kernel
private lemma chunk_18 : checkChunk 3600 = true := by decide +kernel
private lemma chunk_19 : checkChunk 3800 = true := by decide +kernel
private lemma chunk_20 : checkChunk 4000 = true := by decide +kernel
private lemma chunk_21 : checkChunk 4200 = true := by decide +kernel
private lemma chunk_22 : checkChunk 4400 = true := by decide +kernel
private lemma chunk_23 : checkChunk 4600 = true := by decide +kernel
private lemma chunk_24 : checkChunk 4800 = true := by decide +kernel

private lemma checkA_all_odd {a : ℕ} (ha_le : a ≤ 10000) (ha_odd : a % 2 = 1) :
    checkA a = true := by
  let k := a / 2
  have hk : k < 5000 := by omega
  have hq : k / 200 < 25 := by omega
  have hr : k % 200 < 200 := Nat.mod_lt k (by decide)
  have hbase : checkChunk (200 * (k / 200)) = true := by
    generalize hm : k / 200 = m at hq
    interval_cases m
    · exact chunk_0
    · exact chunk_1
    · exact chunk_2
    · exact chunk_3
    · exact chunk_4
    · exact chunk_5
    · exact chunk_6
    · exact chunk_7
    · exact chunk_8
    · exact chunk_9
    · exact chunk_10
    · exact chunk_11
    · exact chunk_12
    · exact chunk_13
    · exact chunk_14
    · exact chunk_15
    · exact chunk_16
    · exact chunk_17
    · exact chunk_18
    · exact chunk_19
    · exact chunk_20
    · exact chunk_21
    · exact chunk_22
    · exact chunk_23
    · exact chunk_24
  have hres := List.all_eq_true.mp hbase (k % 200) (List.mem_range.mpr hr)
  rwa [show 2 * (200 * (k / 200) + k % 200) + 1 = a by omega] at hres

end OMA.P_mo_141744_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_141744_R1_H2_R1.H1 := by
  rintro ⟨a, b, c, x, y, z, R, ha_le, ha_pos, hb_pos, hc_pos, e1, e2, e3, e4, ha_odd, hb3, hc3⟩
  have ha_le9999 : a ≤ 9999 := by omega
  have hcheck : OMA.P_mo_141744_R1_H2_R1_H1.checkA a = true :=
    OMA.P_mo_141744_R1_H2_R1_H1.checkA_all_odd ha_le ha_odd
  rcases OMA.P_mo_141744_R1_H2_R1_H1.sixteen_dvd_or ha_odd e1 e2 e3 with hb16 | hc16
  · exact OMA.P_mo_141744_R1_H2_R1_H1.checkA_sound hcheck
      ha_pos ha_le9999 ha_odd hb_pos hc_pos e1 e2 e3 e4 hb3 hc3 hb16
  · exact OMA.P_mo_141744_R1_H2_R1_H1.checkA_sound (z := z) (R := R) hcheck
      ha_pos ha_le9999 ha_odd hc_pos hb_pos e2 e1
      (by linarith) (by linarith) hc3 hb3 hc16
