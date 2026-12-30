import OMAReductions.R_Erdos242_erdos_242_R2_H2_R2

/-!
Composite-shift sieve and height-frontier reduction of
Erdos242.erdos_242.R2.H2.R2.H2 (primes p > 1,000,000 surviving the Wave 4
reciprocity covering).

Ports E186 composite-shift kills r = 55, 99, 207, 115, 759, the 9-adic r = 23
kill, the uniform composite-shift family r = 3 * q for every prime q = 5 mod 8
(q > 5, 3 * q < p), and all 32 prime coverings 53 <= q <= 211 (288 rules,
r <= 839), collapsing the finite-modulus surviving 1 mod 24 density to
0.01670% (1 / 143,722.73; 1,026.59x below Mordell 840) plus the infinite
uniform family over all primes q = 5 mod 8, and splits the remaining primes at
height 3,000,000:

- H1: finite band 1,000,000 < p <= 3,000,000 under the sharpened guards.
- H2: unbounded tail 3,000,000 < p under the same sharpened guards.
-/

namespace OMA.R_Erdos242_erdos_242_R2_H2_R2_H2_R1

private theorem sol_clear {n x y z : ℕ} (hn : 0 < n) (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (he : 4 * x * y * z = n * (x * y + x * z + y * z)) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  have hy : 0 < y := hx.trans hxy
  have hz : 0 < z := hy.trans hyz
  refine ⟨x, y, z, hx, hxy, hyz, ?_⟩
  have he' : 4 * (x : ℚ) * y * z = n * (x * y + x * z + y * z) := by exact_mod_cast he
  field_simp
  linarith only [he']

private theorem sol_of_shiftTypeII {n r u d v : ℕ} (hn : 0 < n) (hu : 0 < u) (hud : u < d)
    (hv : 0 < v) (hnr : n + r = 4 * u * d * v) (hdiv : r ∣ u + d)
    (hlt : r * d < n * (u + d)) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨a, ha⟩ := hdiv
  have hd : 0 < d := hu.trans hud
  have ha_pos : 0 < a := by
    by_contra h0
    rw [Nat.le_zero.mp (not_lt.mp h0), mul_zero] at ha
    omega
  have hdna : d < n * a := by
    apply Nat.lt_of_mul_lt_mul_left (a := r)
    calc
      r * d < n * (u + d) := hlt
      _ = n * (r * a) := by rw [ha]
      _ = r * (n * a) := by ring
  let x := u * d * v
  let y := n * a * v * u
  let z := n * a * v * d
  have hx : 0 < x := by positivity
  have hxy : x < y := by
    calc
      u * d * v = (u * v) * d := by ring
      _ < (u * v) * (n * a) := Nat.mul_lt_mul_of_pos_left hdna (Nat.mul_pos hu hv)
      _ = n * a * v * u := by ring
  have hyz : y < z := Nat.mul_lt_mul_of_pos_left hud (by positivity)
  apply sol_clear hn hx hxy hyz
  calc
    4 * x * y * z = (n * n * a * u * d * v * v) * ((4 * u * d * v) * a) := by
      dsimp [x, y, z]; ring
    _ = (n * n * a * u * d * v * v) * ((n + r) * a) := by rw [← hnr]
    _ = (n * n * a * u * d * v * v) * (n * a + r * a) := by ring
    _ = (n * n * a * u * d * v * v) * (n * a + (u + d)) := by rw [← ha]
    _ = n * (x * y + x * z + y * z) := by dsimp [x, y, z]; ring

private theorem sol_of_shiftTypeI {n r d b v : ℕ} (hn : 0 < n) (hd : 0 < d) (hb : 0 < b)
    (hv : 0 < v) (hnr : n + r = 4 * d * b * v) (hdiv : r ∣ 4 * b ^ 2 * v + 1)
    (hlt : r * b < n * b + d) (hdnb : d < n * b) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨w, hw⟩ := hdiv
  have hrel : (n * b + d) + r * b = r * (d * w) := by
    calc
      (n * b + d) + r * b = (n + r) * b + d := by ring
      _ = (4 * d * b * v) * b + d := by rw [hnr]
      _ = d * (4 * b ^ 2 * v + 1) := by ring
      _ = d * (r * w) := by rw [hw]
      _ = r * (d * w) := by ring
  have hbdw : b < d * w := by
    apply Nat.lt_of_mul_lt_mul_left (a := r)
    linarith
  let q := d * w - b
  have hqb : q + b = d * w := Nat.sub_add_cancel hbdw.le
  have hnq : n * b + d = r * q := by
    have : r * (q + b) = r * (d * w) := by rw [hqb]
    linarith
  have hbq : b < q := by
    apply Nat.lt_of_mul_lt_mul_left (a := r)
    linarith
  have hq_pos : 0 < q := hb.trans hbq
  let x := d * b * v
  let y := q * d * v
  let z := q * n * b * v
  have hx : 0 < x := by positivity
  have hxy : x < y := by
    calc
      d * b * v = (d * v) * b := by ring
      _ < (d * v) * q := Nat.mul_lt_mul_of_pos_left hbq (Nat.mul_pos hd hv)
      _ = q * d * v := by ring
  have hyz : y < z := by
    calc
      q * d * v = (q * v) * d := by ring
      _ < (q * v) * (n * b) := Nat.mul_lt_mul_of_pos_left hdnb (Nat.mul_pos hq_pos hv)
      _ = q * n * b * v := by ring
  apply sol_clear hn hx hxy hyz
  calc
    4 * x * y * z = (n * q * d * b * v * v) * ((4 * d * b * v) * q) := by
      dsimp [x, y, z]; ring
    _ = (n * q * d * b * v * v) * ((n + r) * q) := by rw [← hnr]
    _ = (n * q * d * b * v * v) * (q * n + r * q) := by ring
    _ = (n * q * d * b * v * v) * (q * n + (n * b + d)) := by rw [← hnq]
    _ = n * (x * y + x * z + y * z) := by dsimp [x, y, z]; ring

private theorem forced_divisor_typeI_db {n r x : ℕ} (d b : ℕ) (hn : 2 < n)
    (hrn : r < n) (hcop : r.Coprime n) (hnr : n + r = 4 * x) (hd : 0 < d) (hb : 0 < b)
    (hdbx : d * b ∣ x) (hdiv : r ∣ b * n + d) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨v, hv_eq⟩ := hdbx
  have hv : 0 < v := by
    by_contra h0
    rw [Nat.le_zero.mp (not_lt.mp h0), mul_zero] at hv_eq
    omega
  have hcop_rx : r.Coprime x := by
    let g := r.gcd x
    have h1 : g ∣ r := Nat.gcd_dvd_left _ _
    have h2 : g ∣ x := Nat.gcd_dvd_right _ _
    have h4x : g ∣ n + r := by rw [hnr]; exact dvd_mul_of_dvd_right h2 4
    have hgn : g ∣ n := (Nat.dvd_add_left h1).mp h4x
    exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 hgn)
  have hcop_rd : r.Coprime d := hcop_rx.coprime_dvd_right ⟨b * v, by rw [hv_eq]; ring⟩
  have hr_4b2v : r ∣ 4 * b ^ 2 * v + 1 := by
    apply hcop_rd.dvd_of_dvd_mul_left
    have hid : d * (4 * b ^ 2 * v + 1) = (b * n + d) + r * b := by
      calc
        d * (4 * b ^ 2 * v + 1) = b * (4 * ((d * b) * v)) + d := by ring
        _ = b * (4 * x) + d := by rw [← hv_eq]
        _ = b * (n + r) + d := by rw [← hnr]
        _ = (b * n + d) + r * b := by ring
    rw [hid]
    exact dvd_add hdiv (dvd_mul_right r b)
  have hrb_lt : r * b < n * b + d := by
    have : r * b < n * b := Nat.mul_lt_mul_of_pos_right hrn hb
    omega
  have hd_nb : d < n * b := by
    have h1 : 4 * d ≤ 4 * (d * (b * v)) :=
      Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_right d (Nat.mul_pos hb hv))
    have h2 : 4 * (d * (b * v)) = n + r := by
      calc
        4 * (d * (b * v)) = 4 * (d * b * v) := by ring
        _ = 4 * x := by rw [← hv_eq]
        _ = n + r := hnr.symm
    have hdn : d < n := by omega
    have hnn : n ≤ n * b := Nat.le_mul_of_pos_right n hb
    omega
  exact sol_of_shiftTypeI (by omega) hd hb hv (by rw [hnr, hv_eq]; ring) hr_4b2v hrb_lt hd_nb

private theorem forced_divisor_typeI_bv {n r x : ℕ} (b v : ℕ) (hn : 0 < n) (hrn : r < n)
    (hnr : n + r = 4 * x) (hb : 0 < b) (hv : 0 < v) (hbvx : b * v ∣ x)
    (hdiv : r ∣ 4 * b ^ 2 * v + 1) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨d, hd_eq⟩ := hbvx
  have hd : 0 < d := by
    by_contra h0
    rw [Nat.le_zero.mp (not_lt.mp h0), mul_zero] at hd_eq
    omega
  have hrb_lt : r * b < n * b + d := by
    have : r * b < n * b := Nat.mul_lt_mul_of_pos_right hrn hb
    omega
  have hd_nb : d < n * b := by
    have h1 : 4 * d ≤ 4 * (d * (b * v)) :=
      Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_right d (Nat.mul_pos hb hv))
    have h2 : 4 * (d * (b * v)) = n + r := by
      calc
        4 * (d * (b * v)) = 4 * (b * v * d) := by ring
        _ = 4 * x := by rw [← hd_eq]
        _ = n + r := hnr.symm
    have hdn : d < n := by omega
    have hnn : n ≤ n * b := Nat.le_mul_of_pos_right n hb
    omega
  exact sol_of_shiftTypeI hn hd hb hv (by rw [hnr, hd_eq]; ring) hdiv hrb_lt hd_nb

private theorem forced_divisor_typeII_ud {n r x : ℕ} (u d : ℕ) (hn : 0 < n) (hrn : r < n)
    (hnr : n + r = 4 * x) (hu : 0 < u) (hud : u < d) (hudx : u * d ∣ x)
    (hdiv : r ∣ u + d) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨v, hv_eq⟩ := hudx
  have hv : 0 < v := by
    by_contra h0
    rw [Nat.le_zero.mp (not_lt.mp h0), mul_zero] at hv_eq
    omega
  have hd : 0 < d := hu.trans hud
  have hlt : r * d < n * (u + d) := by
    have hrd : r * d < n * d := Nat.mul_lt_mul_of_pos_right hrn hd
    nlinarith
  exact sol_of_shiftTypeII hn hu hud hv (by rw [hnr, hv_eq]; ring) hdiv hlt

private theorem forced_divisor_typeII_uv {n r x : ℕ} (u v : ℕ) (hn : 2 < n)
    (hrn : r < n) (hr4 : r % 4 = 3) (hcop : r.Coprime n)
    (hnr : n + r = 4 * x) (hu : 0 < u) (huvx : u * v ∣ x)
    (hsize : 4 * u ^ 2 * v < n + r) (hdiv : r ∣ n + 4 * u ^ 2 * v) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨d, hd_eq⟩ := huvx
  have hud : u < d := by
    have : 4 * ((u * v) * u) < 4 * ((u * v) * d) := by
      calc
        4 * ((u * v) * u) = 4 * u ^ 2 * v := by ring
        _ < n + r := hsize
        _ = 4 * ((u * v) * d) := by rw [hnr, hd_eq]
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left this)
  have hcop_rx : r.Coprime x := by
    let g := r.gcd x
    have h1 : g ∣ r := Nat.gcd_dvd_left _ _
    have h2 : g ∣ x := Nat.gcd_dvd_right _ _
    have h4x : g ∣ n + r := by rw [hnr]; exact dvd_mul_of_dvd_right h2 4
    have hgn : g ∣ n := (Nat.dvd_add_left h1).mp h4x
    exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 hgn)
  have hcop_ruv : r.Coprime (u * v) := hcop_rx.coprime_dvd_right ⟨d, hd_eq⟩
  have hcop_r4 : r.Coprime 4 := by
    have hcop_r2 : r.Coprime 2 := by
      let g := r.gcd 2
      have h1 : g ∣ r := Nat.gcd_dvd_left _ _
      have h2 : g ≤ 2 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right r 2)
      have h3 : 0 < g := Nat.gcd_pos_of_pos_right r (by decide)
      have hne2 : g ≠ 2 := fun hg => by have : 2 ∣ r := hg ▸ h1; omega
      unfold Nat.Coprime; omega
    exact hcop_r2.pow_right 2
  have hr_ud : r ∣ u + d := by
    apply (hcop_r4.mul_right hcop_ruv).dvd_of_dvd_mul_left
    have hid : (4 * (u * v)) * (u + d) = (n + 4 * u ^ 2 * v) + r := by
      calc
        (4 * (u * v)) * (u + d) = 4 * u ^ 2 * v + 4 * ((u * v) * d) := by ring
        _ = 4 * u ^ 2 * v + 4 * x := by rw [← hd_eq]
        _ = 4 * u ^ 2 * v + (n + r) := by rw [← hnr]
        _ = (n + 4 * u ^ 2 * v) + r := by ring
    rw [hid]
    exact dvd_add hdiv (dvd_refl r)
  exact forced_divisor_typeII_ud u d (by omega) hrn hnr hu hud ⟨v, by rw [hd_eq]; ring⟩ hr_ud

private theorem forced_div24_quotient {n r : ℕ} (hn24 : n % 24 = 1) :
    (r % 8 = 7 → 2 ∣ (n + r) / 4) ∧
    (r % 12 = 11 → 3 ∣ (n + r) / 4) ∧
    (r % 24 = 23 → 6 ∣ (n + r) / 4) :=
  ⟨fun h => ⟨((n + r) / 4) / 2, by omega⟩,
   fun h => ⟨((n + r) / 4) / 3, by omega⟩,
   fun h => ⟨((n + r) / 4) / 6, by omega⟩⟩

private theorem eq_4_div4 {n r : ℕ} (h : 4 ∣ n + r) : n + r = 4 * ((n + r) / 4) :=
  (Nat.mul_div_cancel' h).symm

private theorem dvd_div4_of_mul_dvd {n r k : ℕ} (h : 4 * k ∣ n + r) : k ∣ (n + r) / 4 := by
  obtain ⟨w, hw⟩ := h
  refine ⟨w, ?_⟩
  rw [hw, mul_assoc]
  exact Nat.mul_div_cancel_left (k * w) (by decide)

private theorem dvd_div4_coprime {m : ℕ} (a b : ℕ) (hcop : (4 * a).Coprime b)
    (ha : 4 * a ∣ m) (hb : b ∣ m) : a * b ∣ m / 4 := by
  obtain ⟨w, hw⟩ := hcop.mul_dvd_of_dvd_of_dvd ha hb
  refine ⟨w, ?_⟩
  have h1 : m = 4 * ((a * b) * w) := by rw [hw]; ring
  omega

private theorem coprime_prime_ne_zero {q m : ℕ} (hq : q.Prime) (hm : m % q ≠ 0) :
    q.Coprime m :=
  hq.coprime_iff_not_dvd.mpr (fun h => hm (Nat.mod_eq_zero_of_dvd h))

private theorem coprime_of_lt_prime {p r : ℕ} (hp : p.Prime) (hr_pos : 0 < r) (hrp : r < p) :
    r.Coprime p := by
  rw [Nat.coprime_comm]
  exact hp.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd hr_pos h; omega)

private theorem surv9240_mod24 {p : ℕ}
    (h : p % 9240 ∈ ([1, 169, 289, 361, 529, 841, 961, 1369, 1681, 1849, 2041, 2209,
      2521, 2641, 2689, 2809, 3361, 3481, 3529, 3721, 4321, 4489, 5041, 5161,
      5329, 5569, 6169, 6241, 6889, 7561, 7681, 7921, 8089, 8761] : List ℕ)) :
    p % 24 = 1 := by
  have hall : (([1, 169, 289, 361, 529, 841, 961, 1369, 1681, 1849, 2041, 2209,
      2521, 2641, 2689, 2809, 3361, 3481, 3529, 3721, 4321, 4489, 5041, 5161,
      5329, 5569, 6169, 6241, 6889, 7561, 7681, 7921, 8089, 8761] : List ℕ).all
        fun a => a % 24 == 1) = true := by rfl
  have ha := (List.all_eq_true.mp hall) (p % 9240) h
  have h24 : (p % 9240) % 24 = 1 := beq_iff_eq.mp ha
  have hm : (p % 9240) % 24 = p % 24 := Nat.mod_mod_of_dvd p (by decide)
  exact hm ▸ h24

private theorem sol_composite_shift_3q {q n : ℕ} (hq : q.Prime) (hq5 : q % 8 = 5) (hq_gt : 5 < q)
    (hn : 3 * q < n) (hn24 : n % 24 = 1)
    (hmod : n % q = (q - 1) / 2 ∨ n % q = q - 2 ∨ n % q = q - 8) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  have hq13 : 13 ≤ q := by omega
  have hq_ne3 : q ≠ 3 := by omega
  have hcop3q : (3 : ℕ).Coprime q :=
    (by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr fun h =>
      hq_ne3 ((hq.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
  have hnq_nz : n % q ≠ 0 := by rcases hmod with h | h | h <;> omega
  have hcop : (3 * q).Coprime n :=
    (coprime_prime_ne_zero (by norm_num : Nat.Prime 3) (by omega)).mul_left
      (coprime_prime_ne_zero hq hnq_nz)
  let x := (n + 3 * q) / 4
  have hnr : n + 3 * q = 4 * x := by omega
  have h2x : 2 ∣ x := (forced_div24_quotient hn24).1 (by omega)
  have hdiv_n : q * (n / q) + n % q = n := Nat.div_add_mod n q
  rcases hmod with h_half | h_m2 | h_m8
  · have hq_dvd : q ∣ 2 * n + 1 := by
      refine ⟨2 * (n / q) + 1, ?_⟩
      have h2half : 2 * ((q - 1) / 2) + 1 = q := by omega
      have h1 : 2 * n + 1 = 2 * (q * (n / q)) + (2 * ((q - 1) / 2) + 1) := by omega
      rw [h2half] at h1
      linarith
    have h3q_dvd : 3 * q ∣ 2 * n + 1 :=
      hcop3q.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mod_eq_zero (by omega)) hq_dvd
    exact forced_divisor_typeI_db (r := 3 * q) (x := x) 1 2 (by omega) hn hcop hnr
      Nat.one_pos (by decide) (by simpa using h2x) h3q_dvd
  · have hq_dvd : q ∣ 1 * n + 2 := by
      refine ⟨n / q + 1, ?_⟩
      rw [mul_add, mul_one]
      omega
    have h3q_dvd : 3 * q ∣ 1 * n + 2 :=
      hcop3q.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mod_eq_zero (by omega)) hq_dvd
    exact forced_divisor_typeI_db (r := 3 * q) (x := x) 2 1 (by omega) hn hcop hnr
      (by decide) Nat.one_pos (by simpa using h2x) h3q_dvd
  · have hq_dvd : q ∣ n + 4 * 1 ^ 2 * 2 := by
      refine ⟨n / q + 1, ?_⟩
      rw [mul_add, mul_one]
      omega
    have h3q_dvd : 3 * q ∣ n + 4 * 1 ^ 2 * 2 :=
      hcop3q.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mod_eq_zero (by omega)) hq_dvd
    exact forced_divisor_typeII_uv (r := 3 * q) (x := x) 1 2 (by omega) hn (by omega) hcop hnr
      Nat.one_pos (by simpa using h2x) (by omega) h3q_dvd

private theorem sol_composite_shift55_mod11 {n : ℕ} (hn : 55 < n) (hn24 : n % 24 = 1)
    (h16 : n % 16 = 9) (h5 : n % 5 = 1) (h11 : n % 11 = 2) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  have hn4 : n % 4 = 1 := by rw [← Nat.mod_mod_of_dvd n (by decide : 4 ∣ 24), hn24]
  have hnr : n + 55 = 4 * ((n + 55) / 4) :=
    eq_4_div4 (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hn4]))
  have hcop : (55 : ℕ).Coprime n := by
    simpa using (coprime_prime_ne_zero (by norm_num : Nat.Prime 5) (by rw [h5]; decide)).mul_left
      (coprime_prime_ne_zero (by norm_num : Nat.Prime 11) (by rw [h11]; decide))
  have h16d : 4 * (4 * 1) ∣ n + 55 := Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h16])
  have h4x : 4 * 1 ∣ (n + 55) / 4 := dvd_div4_of_mul_dvd h16d
  have h55 : 55 ∣ n + 4 * 4 ^ 2 * 1 := by
    simpa using (by decide : Nat.Coprime 5 11).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h5]))
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h11]))
  have hgt2 : 2 < n := Nat.lt_trans (by decide) hn
  have hsize : 4 * 4 ^ 2 * 1 < n + 55 :=
    Nat.lt_trans (by decide : 4 * 4 ^ 2 * 1 < 55 + 55) (Nat.add_lt_add_right hn 55)
  exact forced_divisor_typeII_uv (r := 55) (x := (n + 55) / 4) 4 1 hgt2 hn (by decide) hcop hnr
    (by decide) h4x hsize h55

private theorem sol_composite_shift99_mod11 {n : ℕ} (hn : 99 < n) (hn24 : n % 24 = 1)
    (h9 : n % 9 = 4) (h5 : n % 5 = 1) (h11 : n % 11 = 6) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  have hn4 : n % 4 = 1 := by rw [← Nat.mod_mod_of_dvd n (by decide : 4 ∣ 24), hn24]
  have hn3 : n % 3 = 1 := by rw [← Nat.mod_mod_of_dvd n (by decide : 3 ∣ 24), hn24]
  have hnr : n + 99 = 4 * ((n + 99) / 4) :=
    eq_4_div4 (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hn4]))
  have hcop9 : (9 : ℕ).Coprime n := by
    simpa using (coprime_prime_ne_zero (by norm_num : Nat.Prime 3) (by rw [hn3]; decide)).pow_left 2
  have hcop : (99 : ℕ).Coprime n := by
    simpa using hcop9.mul_left (coprime_prime_ne_zero (by norm_num : Nat.Prime 11) (by rw [h11]; decide))
  have h20 : 4 * (5 * 1) ∣ n + 99 :=
    (by decide : Nat.Coprime 4 5).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hn4]))
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h5]))
  have h5x : 5 * 1 ∣ (n + 99) / 4 := dvd_div4_of_mul_dvd h20
  have h99 : 99 ∣ 1 * n + 5 := by
    simpa using (by decide : Nat.Coprime 9 11).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h9]))
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h11]))
  exact forced_divisor_typeI_db (r := 99) (x := (n + 99) / 4) 5 1 (Nat.lt_trans (by decide) hn) hn
    hcop hnr (by decide) Nat.one_pos h5x h99

private theorem sol_composite_shift207_mod23 {n : ℕ} (hn : 207 < n) (hn24 : n % 24 = 1)
    (h16 : n % 16 = 1) (h9 : n % 9 = 4) (h23 : n % 23 = 14) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  have hn4 : n % 4 = 1 := by rw [← Nat.mod_mod_of_dvd n (by decide : 4 ∣ 24), hn24]
  have hn3 : n % 3 = 1 := by rw [← Nat.mod_mod_of_dvd n (by decide : 3 ∣ 24), hn24]
  have hnr : n + 207 = 4 * ((n + 207) / 4) :=
    eq_4_div4 (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hn4]))
  have hcop9 : (9 : ℕ).Coprime n := by
    simpa using (coprime_prime_ne_zero (by norm_num : Nat.Prime 3) (by rw [hn3]; decide)).pow_left 2
  have hcop : (207 : ℕ).Coprime n := by
    simpa using hcop9.mul_left (coprime_prime_ne_zero (by norm_num : Nat.Prime 23) (by rw [h23]; decide))
  have h16d : 4 * (2 * 2) ∣ n + 207 := Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h16])
  have h4x : 2 * 2 ∣ (n + 207) / 4 := dvd_div4_of_mul_dvd h16d
  have h207 : 207 ∣ n + 4 * 2 ^ 2 * 2 := by
    simpa using (by decide : Nat.Coprime 9 23).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h9]))
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h23]))
  have hsize : 4 * 2 ^ 2 * 2 < n + 207 :=
    Nat.lt_trans (by decide : 4 * 2 ^ 2 * 2 < 207 + 207) (Nat.add_lt_add_right hn 207)
  exact forced_divisor_typeII_uv (r := 207) (x := (n + 207) / 4) 2 2
    (Nat.lt_trans (by decide) hn) hn (by decide) hcop hnr (by decide) h4x hsize h207

private theorem sol_mod23_mod9_four {n : ℕ} (hn : 23 < n) (hn24 : n % 24 = 1) (h9 : n % 9 = 4)
    (h23 : n % 23 = 5 ∨ n % 23 = 14) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  have hn4 : n % 4 = 1 := by rw [← Nat.mod_mod_of_dvd n (by decide : 4 ∣ 24), hn24]
  have hnr : n + 23 = 4 * ((n + 23) / 4) :=
    eq_4_div4 (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hn4]))
  have hcop : (23 : ℕ).Coprime n :=
    coprime_prime_ne_zero (by norm_num : Nat.Prime 23)
      (by rcases h23 with h | h <;> rw [h] <;> decide)
  have h36 : 4 * 9 ∣ n + 23 :=
    (by decide : Nat.Coprime 4 9).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hn4]))
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h9]))
  have h9x : 9 ∣ (n + 23) / 4 := dvd_div4_of_mul_dvd h36
  rcases h23 with h5 | h14
  · exact forced_divisor_typeI_db (r := 23) (x := (n + 23) / 4) 1 9
      (Nat.lt_trans (by decide) hn) hn hcop hnr Nat.one_pos (by decide) (by simpa using h9x)
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, Nat.mul_mod, h5]))
  · exact forced_divisor_typeI_db (r := 23) (x := (n + 23) / 4) 9 1
      (Nat.lt_trans (by decide) hn) hn hcop hnr (by decide) Nat.one_pos (by simpa using h9x)
      (Nat.dvd_of_mod_eq_zero (by rw [one_mul, Nat.add_mod, h14]))

private theorem sol_composite_shift115_qr23 {n : ℕ} (hn : 115 < n) (hn24 : n % 24 = 1)
    (h5 : n % 5 = 1) (h11 : n % 11 = 6) (h23 : n % 23 = 2) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  have hn4 : n % 4 = 1 := by rw [← Nat.mod_mod_of_dvd n (by decide : 4 ∣ 24), hn24]
  have hnr : n + 115 = 4 * ((n + 115) / 4) :=
    eq_4_div4 (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hn4]))
  have hcop : (115 : ℕ).Coprime n := by
    simpa using (coprime_prime_ne_zero (by norm_num : Nat.Prime 5) (by rw [h5]; decide)).mul_left
      (coprime_prime_ne_zero (by norm_num : Nat.Prime 23) (by rw [h23]; decide))
  have h44 : 4 * (1 * 11) ∣ n + 115 :=
    (by decide : Nat.Coprime 4 11).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hn4]))
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h11]))
  have h11x : 1 * 11 ∣ (n + 115) / 4 := dvd_div4_of_mul_dvd h44
  have h115 : 115 ∣ n + 4 * 1 ^ 2 * 11 := by
    simpa using (by decide : Nat.Coprime 5 23).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h5]))
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h23]))
  have hsize : 4 * 1 ^ 2 * 11 < n + 115 :=
    Nat.lt_trans (by decide : 4 * 1 ^ 2 * 11 < 115 + 115) (Nat.add_lt_add_right hn 115)
  exact forced_divisor_typeII_uv (r := 115) (x := (n + 115) / 4) 1 11
    (Nat.lt_trans (by decide) hn) hn (by decide) hcop hnr Nat.one_pos h11x hsize h115

private theorem sol_composite_shift759_qr23 {n : ℕ} (hn : 759 < n) (hn24 : n % 24 = 1)
    (h5 : n % 5 = 1) (h11 : n % 11 = 6) (h23 : n % 23 = 18) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  have hn4 : n % 4 = 1 := by rw [← Nat.mod_mod_of_dvd n (by decide : 4 ∣ 24), hn24]
  have hn3 : n % 3 = 1 := by rw [← Nat.mod_mod_of_dvd n (by decide : 3 ∣ 24), hn24]
  have hnr : n + 759 = 4 * ((n + 759) / 4) :=
    eq_4_div4 (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hn4]))
  have hcop33 : (33 : ℕ).Coprime n := by
    simpa using (coprime_prime_ne_zero (by norm_num : Nat.Prime 3) (by rw [hn3]; decide)).mul_left
      (coprime_prime_ne_zero (by norm_num : Nat.Prime 11) (by rw [h11]; decide))
  have hcop : (759 : ℕ).Coprime n := by
    simpa using hcop33.mul_left (coprime_prime_ne_zero (by norm_num : Nat.Prime 23) (by rw [h23]; decide))
  have h20 : 4 * (5 * 1) ∣ n + 759 :=
    (by decide : Nat.Coprime 4 5).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hn4]))
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h5]))
  have h5x : 5 * 1 ∣ (n + 759) / 4 := dvd_div4_of_mul_dvd h20
  have h33 : 33 ∣ 1 * n + 5 := by
    simpa using (by decide : Nat.Coprime 3 11).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hn3]))
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h11]))
  have h759 : 759 ∣ 1 * n + 5 := by
    simpa using (by decide : Nat.Coprime 33 23).mul_dvd_of_dvd_of_dvd h33
      (Nat.dvd_of_mod_eq_zero (by rw [one_mul, Nat.add_mod, h23]))
  exact forced_divisor_typeI_db (r := 759) (x := (n + 759) / 4) 5 1 (Nat.lt_trans (by decide) hn) hn
    hcop hnr (by decide) Nat.one_pos h5x h759

private theorem dvd_of_mod24_rule {p r k : ℕ} (hp24 : p % 24 = 1)
    (h1 : (1 + r) % k = 0) (h24 : 24 % k = 0) : k ∣ p + r := by
  have hk24 : k ∣ 24 := Nat.dvd_of_mod_eq_zero h24
  have h1r : k ∣ 1 + r := Nat.dvd_of_mod_eq_zero h1
  have hdiv : 24 * (p / 24) + 1 = p := by have := Nat.div_add_mod p 24; omega
  have heq : p + r = 24 * (p / 24) + (1 + r) := by omega
  rw [heq]
  exact dvd_add (dvd_mul_of_dvd_left hk24 (p / 24)) h1r

private def checkPrimeRule (q : ℕ) (e : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  match e with
  | (a, 1, m, d, b) =>
      let r := m * q
      Nat.ble 1 a && Nat.ble (a + 1) q &&
      Nat.ble 1 m && Nat.ble r 839 && (r % 4 == 3) &&
      Nat.ble 1 d && Nat.ble 1 b &&
      ((1 + r) % (4 * d * b) == 0) && (24 % (4 * d * b) == 0) &&
      (m == 1 || (m == 3 && (b + d) % 3 == 0)) &&
      ((b * a + d) % q == 0) && (Nat.gcd m q == 1)
  | (a, 2, m, u, v) =>
      let r := m * q
      Nat.ble 1 a && Nat.ble (a + 1) q &&
      Nat.ble 1 m && Nat.ble r 839 && (r % 4 == 3) &&
      Nat.ble 1 u && Nat.ble 1 v &&
      ((1 + r) % (4 * u * v) == 0) && (24 % (4 * u * v) == 0) &&
      Nat.ble (4 * u * u * v + 1) (841 + r) &&
      (m == 1 || (m == 3 && (1 + 4 * u * u * v) % 3 == 0)) &&
      ((a + 4 * u * u * v) % q == 0) && (Nat.gcd m q == 1)
  | (a, 3, r, a0, b) =>
      let v := (a0 * q) / b
      Nat.ble 1 a && Nat.ble (a + 1) q &&
      Nat.ble 1 r && Nat.ble r 839 && (r % 4 == 3) &&
      Nat.ble 1 a0 && Nat.ble 1 b && Nat.ble 1 v && (b * v == a0 * q) &&
      ((a + r) % q == 0) &&
      ((1 + r) % (4 * a0) == 0) && (24 % (4 * a0) == 0) &&
      (Nat.gcd (4 * a0) q == 1) && ((4 * b * b * v + 1) % r == 0)
  | (a, 4, r, a0, u) =>
      let d := (a0 * q) / u
      Nat.ble 1 a && Nat.ble (a + 1) q &&
      Nat.ble 1 r && Nat.ble r 839 && (r % 4 == 3) &&
      Nat.ble 1 a0 && Nat.ble 1 u && Nat.ble (u + 1) d && (u * d == a0 * q) &&
      ((a + r) % q == 0) &&
      ((1 + r) % (4 * a0) == 0) && (24 % (4 * a0) == 0) &&
      (Nat.gcd (4 * a0) q == 1) && ((u + d) % r == 0)
  | _ => false

private theorem evalPrimeRule_sound {p q : ℕ} {e : ℕ × ℕ × ℕ × ℕ × ℕ}
    (hp : p.Prime) (hp840 : 840 < p) (hp24 : p % 24 = 1) (ha : p % q = e.1)
    (he : checkPrimeRule q e = true) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  rcases e with ⟨a, tag, p1, p2, p3⟩
  dsimp only at ha
  match tag with
  | 0 => dsimp [checkPrimeRule] at he; contradiction
  | 1 =>
    dsimp [checkPrimeRule] at he
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, beq_iff_eq] at he
    rcases he with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha1, haq⟩, hm1⟩, hr839⟩, hr4⟩, hd1⟩, hb1⟩, h1r⟩, h24⟩, hm_ok⟩, hqa⟩, hgcd⟩
    let r := p1 * q
    have hq_pos : 0 < q := by omega
    have hr_pos : 0 < r := Nat.mul_pos hm1 hq_pos
    have hrp : r < p := by omega
    have hcop : r.Coprime p := coprime_of_lt_prime hp hr_pos hrp
    have hnr : p + r = 4 * ((p + r) / 4) := by omega
    have h4db : 4 * (p2 * p3) ∣ p + r := by
      have : 4 * p2 * p3 ∣ p + r := dvd_of_mod24_rule hp24 h1r h24
      simpa [mul_assoc] using this
    have hdbx : p2 * p3 ∣ (p + r) / 4 := dvd_div4_of_mul_dvd h4db
    have hq_dvd : q ∣ p3 * p + p2 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, Nat.mul_mod p3 p, ha]
      simpa [Nat.add_mod, Nat.mul_mod] using hqa
    have hm_dvd : p1 ∣ p3 * p + p2 := by
      rcases hm_ok with rfl | ⟨rfl, h3⟩
      · exact one_dvd _
      · apply Nat.dvd_of_mod_eq_zero
        have hp3 : p % 3 = 1 := by omega
        rw [Nat.add_mod, Nat.mul_mod p3 p, hp3]
        simpa [Nat.add_mod, Nat.mul_mod] using h3
    have hr_dvd : r ∣ p3 * p + p2 :=
      (show p1.Coprime q from hgcd).mul_dvd_of_dvd_of_dvd hm_dvd hq_dvd
    exact forced_divisor_typeI_db (r := r) (x := (p + r) / 4) p2 p3 (by omega) hrp hcop hnr
      hd1 hb1 hdbx hr_dvd
  | 2 =>
    dsimp [checkPrimeRule] at he
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, beq_iff_eq] at he
    rcases he with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha1, haq⟩, hm1⟩, hr839⟩, hr4⟩, hu1⟩, hv1⟩, h1r⟩, h24⟩, hsize⟩, hm_ok⟩, hqa⟩, hgcd⟩
    let r := p1 * q
    have hq_pos : 0 < q := by omega
    have hr_pos : 0 < r := Nat.mul_pos hm1 hq_pos
    have hrp : r < p := by omega
    have hcop : r.Coprime p := coprime_of_lt_prime hp hr_pos hrp
    have hnr : p + r = 4 * ((p + r) / 4) := by omega
    have h4uv : 4 * (p2 * p3) ∣ p + r := by
      have : 4 * p2 * p3 ∣ p + r := dvd_of_mod24_rule hp24 h1r h24
      simpa [mul_assoc] using this
    have huvx : p2 * p3 ∣ (p + r) / 4 := dvd_div4_of_mul_dvd h4uv
    have hq_dvd : q ∣ p + 4 * p2 ^ 2 * p3 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, ha]
      have hsq : 4 * p2 ^ 2 * p3 = 4 * p2 * p2 * p3 := by ring
      rw [hsq]
      simpa [Nat.add_mod] using hqa
    have hm_dvd : p1 ∣ p + 4 * p2 ^ 2 * p3 := by
      rcases hm_ok with rfl | ⟨rfl, h3⟩
      · exact one_dvd _
      · apply Nat.dvd_of_mod_eq_zero
        have hp3 : p % 3 = 1 := by omega
        rw [Nat.add_mod, hp3]
        have hsq : 4 * p2 ^ 2 * p3 = 4 * p2 * p2 * p3 := by ring
        rw [hsq]
        simpa [Nat.add_mod] using h3
    have hr_dvd : r ∣ p + 4 * p2 ^ 2 * p3 :=
      (show p1.Coprime q from hgcd).mul_dvd_of_dvd_of_dvd hm_dvd hq_dvd
    have hsize' : 4 * p2 ^ 2 * p3 < p + r := by
      have hsq : 4 * p2 ^ 2 * p3 = 4 * p2 * p2 * p3 := by ring
      omega
    exact forced_divisor_typeII_uv (r := r) (x := (p + r) / 4) p2 p3 (by omega) hrp hr4 hcop hnr
      hu1 huvx hsize' hr_dvd
  | 3 =>
    dsimp [checkPrimeRule] at he
    simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at he
    rcases he with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha1, haq⟩, hr1⟩, hr839⟩, hr4⟩, ha0⟩, hb1⟩, hv1⟩, hbv⟩, hqar⟩, h1r⟩, h24⟩, hgcd⟩, hdiv⟩
    let v := (p2 * q) / p3
    have hnr : p + p1 = 4 * ((p + p1) / 4) := by omega
    have h4a0 : 4 * p2 ∣ p + p1 := dvd_of_mod24_rule hp24 h1r h24
    have hq_dvd : q ∣ p + p1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, ha]
      simpa [Nat.add_mod] using hqar
    have ha0q : p2 * q ∣ (p + p1) / 4 := dvd_div4_coprime p2 q hgcd h4a0 hq_dvd
    have hbvx : p3 * v ∣ (p + p1) / 4 := hbv ▸ ha0q
    have hdiv' : p1 ∣ 4 * p3 ^ 2 * v + 1 := by
      have hsq : 4 * p3 ^ 2 * v + 1 = 4 * p3 * p3 * v + 1 := by ring
      rw [hsq]
      exact Nat.dvd_of_mod_eq_zero hdiv
    exact forced_divisor_typeI_bv (r := p1) (x := (p + p1) / 4) p3 v (by omega) (by omega) hnr
      hb1 hv1 hbvx hdiv'
  | 4 =>
    dsimp [checkPrimeRule] at he
    simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at he
    rcases he with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha1, haq⟩, hr1⟩, hr839⟩, hr4⟩, ha0⟩, hu1⟩, hud⟩, hud_eq⟩, hqar⟩, h1r⟩, h24⟩, hgcd⟩, hdiv⟩
    let d := (p2 * q) / p3
    have hnr : p + p1 = 4 * ((p + p1) / 4) := by omega
    have h4a0 : 4 * p2 ∣ p + p1 := dvd_of_mod24_rule hp24 h1r h24
    have hq_dvd : q ∣ p + p1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, ha]
      simpa [Nat.add_mod] using hqar
    have ha0q : p2 * q ∣ (p + p1) / 4 := dvd_div4_coprime p2 q hgcd h4a0 hq_dvd
    have hudx : p3 * d ∣ (p + p1) / 4 := hud_eq ▸ ha0q
    exact forced_divisor_typeII_ud (r := p1) (x := (p + p1) / 4) p3 d (by omega) (by omega) hnr
      hu1 (by omega) hudx (Nat.dvd_of_mod_eq_zero hdiv)
  | _ + 5 => dsimp [checkPrimeRule] at he; contradiction

private theorem sol_of_rules_hit {p : ℕ} {rules : List (ℕ × List (ℕ × ℕ × ℕ × ℕ × ℕ))}
    (hvalid : (rules.all fun qr => qr.2.all (checkPrimeRule qr.1)) = true)
    (hp : p.Prime) (hp840 : 840 < p) (hp24 : p % 24 = 1)
    (hhit : (rules.any fun qr => qr.2.any fun e => e.1 == p % qr.1) = true) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  rcases List.any_eq_true.mp hhit with ⟨⟨q, rs⟩, hmem, hqr⟩
  rcases List.any_eq_true.mp hqr with ⟨e, he_mem, he_eq⟩
  have hqr_ok := (List.all_eq_true.mp hvalid) (q, rs) hmem
  have he_ok := (List.all_eq_true.mp hqr_ok) e he_mem
  exact evalPrimeRule_sound hp hp840 hp24 (beq_iff_eq.mp he_eq).symm he_ok

private theorem not_mem_of_rules_false {p q : ℕ} {rules : List (ℕ × List (ℕ × ℕ × ℕ × ℕ × ℕ))}
    {xs : List ℕ}
    (hno : ¬ ((rules.any fun qr => qr.2.any fun e => e.1 == p % qr.1) = true))
    (hsub : (xs.all fun a => rules.any fun qr => (qr.1 == q) && qr.2.any fun e => e.1 == a) = true) :
    p % q ∉ xs := by
  intro hmem
  have h1 := (List.all_eq_true.mp hsub) (p % q) hmem
  rcases List.any_eq_true.mp h1 with ⟨qr, hqr_mem, hqr_hit⟩
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hqr_hit
  rcases hqr_hit with ⟨hq_eq, ⟨e, he_mem, he_eq⟩⟩
  apply hno
  refine List.any_eq_true.mpr ⟨qr, hqr_mem, List.any_eq_true.mpr ⟨e, he_mem, ?_⟩⟩
  rw [hq_eq, he_eq]
  exact beq_self_eq_true _

private theorem not_mem_of_sub {a : ℕ} {xs ys : List ℕ}
    (hno : a ∉ ys) (hsub : (xs.all fun x => ys.any (· == x)) = true) : a ∉ xs := by
  intro hx
  have h1 := (List.all_eq_true.mp hsub) a hx
  rcases List.any_eq_true.mp h1 with ⟨y, hy, heq⟩
  exact hno (beq_iff_eq.mp heq ▸ hy)

private theorem subOld_29 :
    (([18, 19, 26] : List ℕ).all fun x => ([14, 18, 19, 21, 26, 27] : List ℕ).any (· == x)) = true := by rfl

private def rulesChunk0 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ × ℕ)) := [
  (53, [(23, 3, 83, 3, 3), (26, 1, 3, 1, 2), (30, 3, 23, 3, 3), (35, 3, 71, 1, 1), (45, 2, 3, 1, 2), (50, 3, 3, 1, 1), (51, 1, 3, 2, 1)]),
  (59, [(23, 2, 1, 3, 1), (39, 1, 1, 1, 3), (42, 3, 135, 2, 2), (44, 4, 15, 1, 1), (47, 2, 1, 1, 3), (52, 3, 7, 2, 2), (55, 2, 1, 1, 1), (56, 1, 1, 3, 1), (58, 1, 1, 1, 1)]),
  (61, [(26, 3, 35, 1, 1), (30, 1, 3, 1, 2), (38, 4, 23, 3, 1), (53, 2, 3, 1, 2), (54, 3, 7, 1, 1), (59, 1, 3, 2, 1)]),
  (67, [(32, 3, 35, 3, 1), (44, 4, 23, 2, 2), (52, 4, 15, 2, 1), (63, 2, 1, 1, 1), (66, 1, 1, 1, 1)])
]

private theorem rulesChunk0_ok :
    (rulesChunk0.all fun qr => qr.2.all (checkPrimeRule qr.1)) = true := by rfl

private theorem subRule_53 :
    (([23, 30, 35, 50] : List ℕ).all fun a =>
      rulesChunk0.any fun qr => (qr.1 == 53) && qr.2.any fun e => e.1 == a) = true := by rfl

private theorem subRule_59 :
    (([23, 39, 42, 44, 47, 52, 55, 56, 58] : List ℕ).all fun a =>
      rulesChunk0.any fun qr => (qr.1 == 59) && qr.2.any fun e => e.1 == a) = true := by rfl

private theorem subRule_61 :
    (([26, 38, 54] : List ℕ).all fun a =>
      rulesChunk0.any fun qr => (qr.1 == 61) && qr.2.any fun e => e.1 == a) = true := by rfl

private theorem subRule_67 :
    (([32, 44, 52, 63, 66] : List ℕ).all fun a =>
      rulesChunk0.any fun qr => (qr.1 == 67) && qr.2.any fun e => e.1 == a) = true := by rfl

private def rulesChunk1 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ × ℕ)) := [
  (71, [(23, 1, 1, 2, 3), (34, 1, 1, 3, 2), (35, 1, 1, 1, 2), (47, 1, 1, 1, 3), (52, 3, 19, 1, 1), (55, 2, 1, 2, 1), (56, 3, 15, 1, 1), (59, 1, 1, 1, 6), (63, 2, 1, 1, 2), (65, 1, 1, 6, 1), (67, 2, 1, 1, 1), (68, 1, 1, 3, 1), (69, 1, 1, 2, 1), (70, 1, 1, 1, 1)]),
  (73, [(34, 3, 39, 2, 1), (52, 3, 167, 2, 2), (53, 3, 239, 3, 3), (58, 3, 15, 2, 1), (62, 3, 11, 3, 3), (66, 3, 7, 2, 2)]),
  (79, [(24, 3, 55, 2, 2), (39, 1, 1, 1, 2), (56, 3, 23, 2, 2), (63, 2, 1, 2, 1), (71, 2, 1, 1, 2), (75, 2, 1, 1, 1), (77, 1, 1, 2, 1), (78, 1, 1, 1, 1)]),
  (83, [(47, 2, 1, 3, 1), (55, 1, 1, 1, 3), (71, 2, 1, 1, 3), (76, 4, 7, 1, 1), (79, 2, 1, 1, 1), (80, 1, 1, 3, 1), (82, 1, 1, 1, 1)])
]

private theorem rulesChunk1_ok :
    (rulesChunk1.all fun qr => qr.2.all (checkPrimeRule qr.1)) = true := by rfl

private theorem subRule_71 :
    (([23, 34, 35, 47, 52, 55, 56, 59, 63, 65, 67, 68, 69, 70] : List ℕ).all fun a =>
      rulesChunk1.any fun qr => (qr.1 == 71) && qr.2.any fun e => e.1 == a) = true := by rfl

private theorem subRule_73 :
    (([34, 52, 53, 58, 62, 66] : List ℕ).all fun a =>
      rulesChunk1.any fun qr => (qr.1 == 73) && qr.2.any fun e => e.1 == a) = true := by rfl

private theorem subRule_79 :
    (([24, 39, 56, 63, 71, 75, 77, 78] : List ℕ).all fun a =>
      rulesChunk1.any fun qr => (qr.1 == 79) && qr.2.any fun e => e.1 == a) = true := by rfl

private theorem subRule_83 :
    (([47, 55, 71, 76, 79, 80, 82] : List ℕ).all fun a =>
      rulesChunk1.any fun qr => (qr.1 == 83) && qr.2.any fun e => e.1 == a) = true := by rfl

private def rulesChunk2 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ × ℕ)) := [
  (89, [(38, 3, 51, 1, 1), (58, 3, 31, 2, 1), (59, 3, 119, 1, 1), (66, 3, 23, 2, 1), (74, 4, 15, 1, 1), (82, 3, 7, 1, 1), (83, 3, 95, 2, 2), (86, 3, 3, 1, 1)]),
  (97, [(58, 4, 39, 2, 1), (82, 4, 15, 2, 1), (83, 3, 111, 2, 1), (90, 4, 7, 1, 1)]),
  (101, [(50, 1, 3, 1, 2), (67, 3, 135, 1, 1), (72, 3, 231, 2, 2), (74, 3, 27, 1, 1), (86, 3, 15, 1, 1), (93, 2, 3, 1, 2), (94, 3, 7, 2, 2), (98, 3, 3, 1, 1), (99, 1, 3, 2, 1)]),
  (103, [(44, 3, 59, 1, 1), (48, 3, 55, 2, 1), (51, 1, 1, 1, 2), (80, 4, 23, 2, 1), (87, 2, 1, 2, 1), (88, 3, 15, 2, 1), (94, 3, 215, 6, 2), (95, 2, 1, 1, 2), (96, 3, 7, 1, 1), (99, 2, 1, 1, 1), (101, 1, 1, 2, 1), (102, 1, 1, 1, 1)])
]

private theorem rulesChunk2_ok :
    (rulesChunk2.all fun qr => qr.2.all (checkPrimeRule qr.1)) = true := by rfl

private theorem subRule_89 :
    (([38, 58, 59, 66, 74, 82, 83, 86] : List ℕ).all fun a =>
      rulesChunk2.any fun qr => (qr.1 == 89) && qr.2.any fun e => e.1 == a) = true := by rfl

private theorem subRule_97 :
    (([58, 82, 83, 90] : List ℕ).all fun a =>
      rulesChunk2.any fun qr => (qr.1 == 97) && qr.2.any fun e => e.1 == a) = true := by rfl

private theorem subRule_101 :
    (([67, 72, 74, 86, 94, 98] : List ℕ).all fun a =>
      rulesChunk2.any fun qr => (qr.1 == 101) && qr.2.any fun e => e.1 == a) = true := by rfl

private theorem subRule_103 :
    (([44, 48, 51, 80, 87, 88, 94, 95, 96, 99, 101, 102] : List ℕ).all fun a =>
      rulesChunk2.any fun qr => (qr.1 == 103) && qr.2.any fun e => e.1 == a) = true := by rfl

private def rulesChunk3 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ × ℕ)) := [
  (107, [(68, 3, 39, 1, 1), (71, 1, 1, 1, 3), (80, 4, 27, 1, 1), (84, 4, 23, 3, 1), (93, 3, 335, 6, 3), (95, 2, 1, 1, 3), (96, 3, 11, 1, 1), (103, 2, 1, 1, 1), (104, 1, 1, 3, 1), (106, 1, 1, 1, 1)]),
  (109, [(51, 3, 167, 6, 3), (54, 1, 3, 1, 2), (62, 3, 47, 6, 3), (86, 3, 23, 1, 1), (90, 3, 19, 1, 1), (98, 4, 11, 1, 1), (99, 3, 119, 3, 1), (101, 2, 3, 1, 2), (107, 1, 3, 2, 1)]),
  (113, [(54, 3, 59, 3, 1), (75, 3, 151, 1, 1), (90, 4, 23, 2, 2), (94, 4, 19, 1, 1), (107, 4, 119, 6, 6), (110, 3, 3, 1, 1)]),
  (127, [(63, 1, 1, 1, 2), (111, 2, 1, 2, 1), (112, 4, 15, 2, 1), (119, 2, 1, 1, 2), (123, 2, 1, 1, 1), (125, 1, 1, 2, 1), (126, 1, 1, 1, 1)])
]

private theorem rulesChunk3_ok :
    (rulesChunk3.all fun qr => qr.2.all (checkPrimeRule qr.1)) = true := by rfl

private theorem subRule_107 :
    (([68, 71, 80, 84, 93, 95, 96, 103, 104, 106] : List ℕ).all fun a =>
      rulesChunk3.any fun qr => (qr.1 == 107) && qr.2.any fun e => e.1 == a) = true := by rfl

private theorem subRule_109 :
    (([51, 62, 86, 90, 98, 99] : List ℕ).all fun a =>
      rulesChunk3.any fun qr => (qr.1 == 109) && qr.2.any fun e => e.1 == a) = true := by rfl

private theorem subRule_113 :
    (([54, 75, 90, 94, 107, 110] : List ℕ).all fun a =>
      rulesChunk3.any fun qr => (qr.1 == 113) && qr.2.any fun e => e.1 == a) = true := by rfl

private theorem subRule_127 :
    (([63, 111, 112, 119, 123, 125, 126] : List ℕ).all fun a =>
      rulesChunk3.any fun qr => (qr.1 == 127) && qr.2.any fun e => e.1 == a) = true := by rfl

private def rulesChunk4 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ × ℕ)) := [
  (131, [(56, 3, 75, 1, 1), (87, 1, 1, 1, 3), (95, 2, 1, 3, 1), (96, 3, 35, 1, 1), (116, 3, 15, 1, 1), (119, 2, 1, 1, 3), (120, 4, 11, 1, 1), (124, 3, 7, 1, 1), (127, 2, 1, 1, 1), (128, 1, 1, 3, 1), (130, 1, 1, 1, 1)]),
  (137, [(82, 4, 55, 2, 1), (90, 3, 47, 3, 1), (91, 3, 183, 1, 1), (102, 3, 35, 3, 1), (114, 4, 23, 1, 1), (131, 3, 143, 6, 1), (134, 3, 3, 1, 1)]),
  (139, [(68, 4, 71, 3, 3), (92, 4, 47, 2, 2), (101, 3, 455, 3, 3), (104, 4, 35, 1, 1), (108, 4, 31, 2, 1), (111, 4, 167, 6, 1), (119, 3, 159, 2, 1), (128, 3, 11, 3, 3), (132, 4, 7, 1, 1), (135, 2, 1, 1, 1), (138, 1, 1, 1, 1)]),
  (149, [(74, 1, 3, 1, 2), (99, 3, 199, 1, 1), (126, 4, 23, 2, 1), (134, 4, 15, 1, 1), (136, 3, 311, 6, 2), (139, 3, 159, 2, 2), (141, 2, 3, 1, 2), (146, 3, 3, 1, 1), (147, 1, 3, 2, 1)])
]

private theorem rulesChunk4_ok :
    (rulesChunk4.all fun qr => qr.2.all (checkPrimeRule qr.1)) = true := by rfl

private theorem subRule_131 :
    (([56, 87, 95, 96, 116, 119, 120, 124, 127, 128, 130] : List ℕ).all fun a =>
      rulesChunk4.any fun qr => (qr.1 == 131) && qr.2.any fun e => e.1 == a) = true := by rfl

private theorem subRule_137 :
    (([82, 90, 91, 102, 114, 131, 134] : List ℕ).all fun a =>
      rulesChunk4.any fun qr => (qr.1 == 137) && qr.2.any fun e => e.1 == a) = true := by rfl

private theorem subRule_139 :
    (([68, 92, 101, 104, 108, 111, 119, 128, 132, 135, 138] : List ℕ).all fun a =>
      rulesChunk4.any fun qr => (qr.1 == 139) && qr.2.any fun e => e.1 == a) = true := by rfl

private theorem subRule_149 :
    (([99, 126, 134, 136, 139, 146] : List ℕ).all fun a =>
      rulesChunk4.any fun qr => (qr.1 == 149) && qr.2.any fun e => e.1 == a) = true := by rfl

private def rulesChunk5 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ × ℕ)) := [
  (151, [(75, 1, 1, 1, 2), (96, 3, 55, 1, 1), (112, 3, 39, 2, 1), (120, 3, 31, 2, 1), (132, 4, 19, 1, 1), (135, 2, 1, 2, 1), (140, 3, 11, 1, 1), (143, 2, 1, 1, 2), (147, 2, 1, 1, 1), (149, 1, 1, 2, 1), (150, 1, 1, 1, 1)]),
  (157, [(38, 3, 119, 6, 3), (62, 3, 95, 6, 3), (78, 1, 3, 1, 2), (94, 4, 63, 2, 1), (98, 4, 59, 3, 1), (112, 3, 359, 2, 2), (134, 3, 23, 6, 6), (142, 4, 15, 2, 1), (149, 2, 3, 1, 2), (150, 3, 7, 2, 2), (155, 1, 3, 2, 1)]),
  (163, [(76, 3, 87, 2, 1), (80, 4, 83, 3, 3), (108, 4, 55, 2, 2), (116, 4, 47, 6, 3), (128, 4, 35, 3, 1), (148, 3, 15, 2, 1), (159, 2, 1, 1, 1), (162, 1, 1, 1, 1)]),
  (167, [(23, 2, 1, 6, 1), (55, 1, 1, 2, 3), (82, 1, 1, 3, 2), (83, 1, 1, 1, 2), (95, 2, 1, 3, 2), (111, 1, 1, 1, 3), (119, 2, 1, 2, 3), (131, 2, 1, 3, 1), (139, 1, 1, 1, 6), (143, 2, 1, 1, 6), (151, 2, 1, 2, 1), (155, 2, 1, 1, 3), (159, 2, 1, 1, 2), (160, 4, 7, 1, 1), (161, 1, 1, 6, 1), (163, 2, 1, 1, 1), (164, 1, 1, 3, 1), (165, 1, 1, 2, 1), (166, 1, 1, 1, 1)])
]

private theorem rulesChunk5_ok :
    (rulesChunk5.all fun qr => qr.2.all (checkPrimeRule qr.1)) = true := by rfl

private theorem subRule_151 :
    (([75, 96, 112, 120, 132, 135, 140, 143, 147, 149, 150] : List ℕ).all fun a =>
      rulesChunk5.any fun qr => (qr.1 == 151) && qr.2.any fun e => e.1 == a) = true := by rfl

private theorem subRule_157 :
    (([38, 62, 94, 98, 112, 134, 142, 150] : List ℕ).all fun a =>
      rulesChunk5.any fun qr => (qr.1 == 157) && qr.2.any fun e => e.1 == a) = true := by rfl

private theorem subRule_163 :
    (([76, 80, 108, 116, 128, 148, 159, 162] : List ℕ).all fun a =>
      rulesChunk5.any fun qr => (qr.1 == 163) && qr.2.any fun e => e.1 == a) = true := by rfl

private theorem subRule_167 :
    (([23, 55, 82, 83, 95, 111, 119, 131, 139, 143, 151, 155, 159, 160, 161, 163, 164, 165, 166] : List ℕ).all fun a =>
      rulesChunk5.any fun qr => (qr.1 == 167) && qr.2.any fun e => e.1 == a) = true := by rfl

private def rulesChunk6 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ × ℕ)) := [
  (173, [(74, 3, 99, 1, 1), (86, 1, 3, 1, 2), (102, 3, 71, 2, 2), (110, 3, 63, 1, 1), (115, 3, 231, 1, 1), (134, 3, 39, 2, 2), (162, 3, 11, 1, 1), (165, 2, 3, 1, 2), (166, 3, 7, 1, 1), (170, 3, 3, 1, 1), (171, 1, 3, 2, 1)]),
  (179, [(119, 1, 1, 1, 3), (143, 2, 1, 3, 1), (164, 4, 15, 1, 1), (167, 2, 1, 1, 3), (175, 2, 1, 1, 1), (176, 1, 1, 3, 1), (178, 1, 1, 1, 1)]),
  (181, [(90, 1, 3, 1, 2), (118, 3, 63, 2, 1), (155, 3, 207, 2, 1), (158, 3, 23, 2, 1), (173, 2, 3, 1, 2), (174, 4, 7, 1, 1), (179, 1, 3, 2, 1)]),
  (191, [(47, 2, 1, 6, 1), (63, 1, 1, 2, 3), (83, 3, 299, 3, 3), (94, 1, 1, 3, 2), (95, 1, 1, 1, 2), (119, 2, 1, 3, 2), (127, 1, 1, 1, 3), (140, 3, 51, 1, 1), (143, 2, 1, 2, 3), (155, 2, 1, 3, 1), (159, 1, 1, 1, 6), (167, 2, 1, 1, 6), (168, 3, 23, 3, 3), (175, 2, 1, 2, 1), (176, 3, 15, 1, 1), (179, 2, 1, 1, 3), (183, 2, 1, 1, 2), (185, 1, 1, 6, 1), (187, 2, 1, 1, 1), (188, 1, 1, 3, 1), (189, 1, 1, 2, 1), (190, 1, 1, 1, 1)])
]

private theorem rulesChunk6_ok :
    (rulesChunk6.all fun qr => qr.2.all (checkPrimeRule qr.1)) = true := by rfl

private theorem subRule_173 :
    (([74, 102, 110, 115, 134, 162, 166, 170] : List ℕ).all fun a =>
      rulesChunk6.any fun qr => (qr.1 == 173) && qr.2.any fun e => e.1 == a) = true := by rfl

private theorem subRule_179 :
    (([119, 143, 164, 167, 175, 176, 178] : List ℕ).all fun a =>
      rulesChunk6.any fun qr => (qr.1 == 179) && qr.2.any fun e => e.1 == a) = true := by rfl

private theorem subRule_181 :
    (([118, 155, 158, 174] : List ℕ).all fun a =>
      rulesChunk6.any fun qr => (qr.1 == 181) && qr.2.any fun e => e.1 == a) = true := by rfl

private theorem subRule_191 :
    (([47, 63, 83, 94, 95, 119, 127, 140, 143, 155, 159, 167, 168, 175, 176, 179, 183, 185, 187, 188, 189, 190] : List ℕ).all fun a =>
      rulesChunk6.any fun qr => (qr.1 == 191) && qr.2.any fun e => e.1 == a) = true := by rfl

private def rulesChunk7 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ × ℕ)) := [
  (193, [(90, 3, 103, 2, 1), (154, 4, 39, 2, 2), (178, 3, 15, 2, 1)]),
  (197, [(98, 1, 3, 1, 2), (118, 4, 79, 2, 1), (131, 3, 263, 1, 1), (179, 3, 215, 3, 1), (186, 4, 11, 1, 1), (189, 2, 3, 1, 2), (194, 3, 3, 1, 1), (195, 1, 3, 2, 1)]),
  (199, [(99, 1, 1, 1, 2), (142, 3, 455, 2, 2), (159, 4, 239, 6, 1), (173, 3, 623, 6, 3), (176, 4, 23, 3, 1), (183, 2, 1, 2, 1), (191, 2, 1, 1, 2), (192, 3, 7, 2, 2), (195, 2, 1, 1, 1), (197, 1, 1, 2, 1), (198, 1, 1, 1, 1)]),
  (211, [(104, 3, 107, 3, 3), (140, 4, 71, 2, 2), (164, 4, 47, 2, 1), (207, 2, 1, 1, 1), (210, 1, 1, 1, 1)])
]

private theorem rulesChunk7_ok :
    (rulesChunk7.all fun qr => qr.2.all (checkPrimeRule qr.1)) = true := by rfl

private theorem subRule_193 :
    (([90, 154, 178] : List ℕ).all fun a =>
      rulesChunk7.any fun qr => (qr.1 == 193) && qr.2.any fun e => e.1 == a) = true := by rfl

private theorem subRule_197 :
    (([118, 131, 179, 186, 194] : List ℕ).all fun a =>
      rulesChunk7.any fun qr => (qr.1 == 197) && qr.2.any fun e => e.1 == a) = true := by rfl

private theorem subRule_199 :
    (([99, 142, 159, 173, 176, 183, 191, 192, 195, 197, 198] : List ℕ).all fun a =>
      rulesChunk7.any fun qr => (qr.1 == 199) && qr.2.any fun e => e.1 == a) = true := by rfl

private theorem subRule_211 :
    (([104, 140, 164, 207, 210] : List ℕ).all fun a =>
      rulesChunk7.any fun qr => (qr.1 == 211) && qr.2.any fun e => e.1 == a) = true := by rfl

def H1 : Prop :=
  ∀p:ℕ,p.Prime → 1000000<p → p≤3000000 → p%9240∈[1,169,289,361,529,841,961,1369,1681,1849,2041,2209,2521,2641,2689,2809,3361,3481,3529,3721,4321,4489,5041,5161,5329,5569,6169,6241,6889,7561,7681,7921,8089,8761] → ¬(p%9=7∧(p%11=2∨p%11=6)) → ¬((p%16=9∨p%9=4)∧(p%23=5∨p%23=14)) → ¬(p%16=9∧p%5=1∧p%11=2) → ¬(p%9=4∧p%5=1∧p%11=6) → ¬(p%5=1∧p%11=6∧(p%23=2∨p%23=18)) → (∀q:ℕ,q.Prime→q%8=5→5<q→3*q<p→p%q≠(q-1)/2∧p%q≠q-2∧p%q≠q-8) → p%17∉[10,11,12,14] → p%19∉[8,12,14,15,18] → p%23∉[7,10,11,15,17,19,20,21,22] → p%29∉[18,19,26] → p%31∉[15,22,23,24,27,29,30] → p%37≠22 → p%41∉[26,27,30,34,35,38] → p%43∉[20,28,32,39,42] → p%47∉[11,15,20,22,23,31,35,39,40,41,43,44,45,46] → p%53∉[23,30,35,50] → p%59∉[23,39,42,44,47,52,55,56,58] → p%61∉[26,38,54] → p%67∉[32,44,52,63,66] → p%71∉[23,34,35,47,52,55,56,59,63,65,67,68,69,70] → p%73∉[34,52,53,58,62,66] → p%79∉[24,39,56,63,71,75,77,78] → p%83∉[47,55,71,76,79,80,82] → p%89∉[38,58,59,66,74,82,83,86] → p%97∉[58,82,83,90] → p%101∉[67,72,74,86,94,98] → p%103∉[44,48,51,80,87,88,94,95,96,99,101,102] → p%107∉[68,71,80,84,93,95,96,103,104,106] → p%109∉[51,62,86,90,98,99] → p%113∉[54,75,90,94,107,110] → p%127∉[63,111,112,119,123,125,126] → p%131∉[56,87,95,96,116,119,120,124,127,128,130] → p%137∉[82,90,91,102,114,131,134] → p%139∉[68,92,101,104,108,111,119,128,132,135,138] → p%149∉[99,126,134,136,139,146] → p%151∉[75,96,112,120,132,135,140,143,147,149,150] → p%157∉[38,62,94,98,112,134,142,150] → p%163∉[76,80,108,116,128,148,159,162] → p%167∉[23,55,82,83,95,111,119,131,139,143,151,155,159,160,161,163,164,165,166] → p%173∉[74,102,110,115,134,162,166,170] → p%179∉[119,143,164,167,175,176,178] → p%181∉[118,155,158,174] → p%191∉[47,63,83,94,95,119,127,140,143,155,159,167,168,175,176,179,183,185,187,188,189,190] → p%193∉[90,154,178] → p%197∉[118,131,179,186,194] → p%199∉[99,142,159,173,176,183,191,192,195,197,198] → p%211∉[104,140,164,207,210] → ∃x y z:ℕ,1≤x∧x<y∧y<z∧(4/p:ℚ)=1/x+1/y+1/z

def H2 : Prop :=
  ∀p:ℕ,p.Prime → 3000000<p → p%9240∈[1,169,289,361,529,841,961,1369,1681,1849,2041,2209,2521,2641,2689,2809,3361,3481,3529,3721,4321,4489,5041,5161,5329,5569,6169,6241,6889,7561,7681,7921,8089,8761] → ¬(p%9=7∧(p%11=2∨p%11=6)) → ¬((p%16=9∨p%9=4)∧(p%23=5∨p%23=14)) → ¬(p%16=9∧p%5=1∧p%11=2) → ¬(p%9=4∧p%5=1∧p%11=6) → ¬(p%5=1∧p%11=6∧(p%23=2∨p%23=18)) → (∀q:ℕ,q.Prime→q%8=5→5<q→3*q<p→p%q≠(q-1)/2∧p%q≠q-2∧p%q≠q-8) → p%17∉[10,11,12,14] → p%19∉[8,12,14,15,18] → p%23∉[7,10,11,15,17,19,20,21,22] → p%29∉[18,19,26] → p%31∉[15,22,23,24,27,29,30] → p%37≠22 → p%41∉[26,27,30,34,35,38] → p%43∉[20,28,32,39,42] → p%47∉[11,15,20,22,23,31,35,39,40,41,43,44,45,46] → p%53∉[23,30,35,50] → p%59∉[23,39,42,44,47,52,55,56,58] → p%61∉[26,38,54] → p%67∉[32,44,52,63,66] → p%71∉[23,34,35,47,52,55,56,59,63,65,67,68,69,70] → p%73∉[34,52,53,58,62,66] → p%79∉[24,39,56,63,71,75,77,78] → p%83∉[47,55,71,76,79,80,82] → p%89∉[38,58,59,66,74,82,83,86] → p%97∉[58,82,83,90] → p%101∉[67,72,74,86,94,98] → p%103∉[44,48,51,80,87,88,94,95,96,99,101,102] → p%107∉[68,71,80,84,93,95,96,103,104,106] → p%109∉[51,62,86,90,98,99] → p%113∉[54,75,90,94,107,110] → p%127∉[63,111,112,119,123,125,126] → p%131∉[56,87,95,96,116,119,120,124,127,128,130] → p%137∉[82,90,91,102,114,131,134] → p%139∉[68,92,101,104,108,111,119,128,132,135,138] → p%149∉[99,126,134,136,139,146] → p%151∉[75,96,112,120,132,135,140,143,147,149,150] → p%157∉[38,62,94,98,112,134,142,150] → p%163∉[76,80,108,116,128,148,159,162] → p%167∉[23,55,82,83,95,111,119,131,139,143,151,155,159,160,161,163,164,165,166] → p%173∉[74,102,110,115,134,162,166,170] → p%179∉[119,143,164,167,175,176,178] → p%181∉[118,155,158,174] → p%191∉[47,63,83,94,95,119,127,140,143,155,159,167,168,175,176,179,183,185,187,188,189,190] → p%193∉[90,154,178] → p%197∉[118,131,179,186,194] → p%199∉[99,142,159,173,176,183,191,192,195,197,198] → p%211∉[104,140,164,207,210] → ∃x y z:ℕ,1≤x∧x<y∧y<z∧(4/p:ℚ)=1/x+1/y+1/z

theorem main : H1 → H2 → OMA.R_Erdos242_erdos_242_R2_H2_R2.H2 := by
  intro h1 h2 p hp hp1M hsurv h911 h1623 _h13 h17 h19 h23 h29 h31 h37 h41 h43 h47
  have hp24 : p % 24 = 1 := surv9240_mod24 hsurv
  have hp840 : 840 < p := Nat.lt_trans (by decide) hp1M
  by_contra hno
  have h9_16_23 : ¬ ((p % 16 = 9 ∨ p % 9 = 4) ∧ (p % 23 = 5 ∨ p % 23 = 14)) := by
    rintro ⟨h16 | h9, h23m⟩
    · exact h1623 ⟨h16, h23m⟩
    · by_cases hsub : p % 16 = 1 ∧ p % 23 = 14
      · exact hno (sol_composite_shift207_mod23 (Nat.lt_trans (by decide) hp1M) hp24 hsub.1 h9 hsub.2)
      · exact hno (sol_mod23_mod9_four (Nat.lt_trans (by decide) hp1M) hp24 h9 h23m)
  have k55 : ¬ (p % 16 = 9 ∧ p % 5 = 1 ∧ p % 11 = 2) :=
    fun ⟨h16, h5, h11⟩ => hno (sol_composite_shift55_mod11 (Nat.lt_trans (by decide) hp1M) hp24 h16 h5 h11)
  have k99 : ¬ (p % 9 = 4 ∧ p % 5 = 1 ∧ p % 11 = 6) :=
    fun ⟨h9, h5, h11⟩ => hno (sol_composite_shift99_mod11 (Nat.lt_trans (by decide) hp1M) hp24 h9 h5 h11)
  have k115_759 : ¬ (p % 5 = 1 ∧ p % 11 = 6 ∧ (p % 23 = 2 ∨ p % 23 = 18)) := by
    rintro ⟨h5, h11, h2 | h18⟩
    · exact hno (sol_composite_shift115_qr23 (Nat.lt_trans (by decide) hp1M) hp24 h5 h11 h2)
    · exact hno (sol_composite_shift759_qr23 (Nat.lt_trans (by decide) hp1M) hp24 h5 h11 h18)
  have h3q : ∀ q : ℕ, q.Prime → q % 8 = 5 → 5 < q → 3 * q < p →
      p % q ≠ (q - 1) / 2 ∧ p % q ≠ q - 2 ∧ p % q ≠ q - 8 := by
    intro q hq hq5 hqgt h3qp
    refine ⟨fun h => hno (sol_composite_shift_3q hq hq5 hqgt h3qp hp24 (Or.inl h)),
            fun h => hno (sol_composite_shift_3q hq hq5 hqgt h3qp hp24 (Or.inr (Or.inl h))),
            fun h => hno (sol_composite_shift_3q hq hq5 hqgt h3qp hp24 (Or.inr (Or.inr h)))⟩
  have hhit0 : ¬ ((rulesChunk0.any fun qr => qr.2.any fun e => e.1 == p % qr.1) = true) :=
    fun h => hno (sol_of_rules_hit rulesChunk0_ok hp hp840 hp24 h)
  have hhit1 : ¬ ((rulesChunk1.any fun qr => qr.2.any fun e => e.1 == p % qr.1) = true) :=
    fun h => hno (sol_of_rules_hit rulesChunk1_ok hp hp840 hp24 h)
  have hhit2 : ¬ ((rulesChunk2.any fun qr => qr.2.any fun e => e.1 == p % qr.1) = true) :=
    fun h => hno (sol_of_rules_hit rulesChunk2_ok hp hp840 hp24 h)
  have hhit3 : ¬ ((rulesChunk3.any fun qr => qr.2.any fun e => e.1 == p % qr.1) = true) :=
    fun h => hno (sol_of_rules_hit rulesChunk3_ok hp hp840 hp24 h)
  have hhit4 : ¬ ((rulesChunk4.any fun qr => qr.2.any fun e => e.1 == p % qr.1) = true) :=
    fun h => hno (sol_of_rules_hit rulesChunk4_ok hp hp840 hp24 h)
  have hhit5 : ¬ ((rulesChunk5.any fun qr => qr.2.any fun e => e.1 == p % qr.1) = true) :=
    fun h => hno (sol_of_rules_hit rulesChunk5_ok hp hp840 hp24 h)
  have hhit6 : ¬ ((rulesChunk6.any fun qr => qr.2.any fun e => e.1 == p % qr.1) = true) :=
    fun h => hno (sol_of_rules_hit rulesChunk6_ok hp hp840 hp24 h)
  have hhit7 : ¬ ((rulesChunk7.any fun qr => qr.2.any fun e => e.1 == p % qr.1) = true) :=
    fun h => hno (sol_of_rules_hit rulesChunk7_ok hp hp840 hp24 h)
  rcases le_or_gt p 3000000 with hle | hgt
  · exact hno (h1 p hp hp1M hle hsurv h911 h9_16_23 k55 k99 k115_759 h3q h17 h19 h23 (not_mem_of_sub h29 subOld_29) h31 (fun h => h37 (by simp [h])) h41 h43 h47 (not_mem_of_rules_false hhit0 subRule_53) (not_mem_of_rules_false hhit0 subRule_59) (not_mem_of_rules_false hhit0 subRule_61) (not_mem_of_rules_false hhit0 subRule_67) (not_mem_of_rules_false hhit1 subRule_71) (not_mem_of_rules_false hhit1 subRule_73) (not_mem_of_rules_false hhit1 subRule_79) (not_mem_of_rules_false hhit1 subRule_83) (not_mem_of_rules_false hhit2 subRule_89) (not_mem_of_rules_false hhit2 subRule_97) (not_mem_of_rules_false hhit2 subRule_101) (not_mem_of_rules_false hhit2 subRule_103) (not_mem_of_rules_false hhit3 subRule_107) (not_mem_of_rules_false hhit3 subRule_109) (not_mem_of_rules_false hhit3 subRule_113) (not_mem_of_rules_false hhit3 subRule_127) (not_mem_of_rules_false hhit4 subRule_131) (not_mem_of_rules_false hhit4 subRule_137) (not_mem_of_rules_false hhit4 subRule_139) (not_mem_of_rules_false hhit4 subRule_149) (not_mem_of_rules_false hhit5 subRule_151) (not_mem_of_rules_false hhit5 subRule_157) (not_mem_of_rules_false hhit5 subRule_163) (not_mem_of_rules_false hhit5 subRule_167) (not_mem_of_rules_false hhit6 subRule_173) (not_mem_of_rules_false hhit6 subRule_179) (not_mem_of_rules_false hhit6 subRule_181) (not_mem_of_rules_false hhit6 subRule_191) (not_mem_of_rules_false hhit7 subRule_193) (not_mem_of_rules_false hhit7 subRule_197) (not_mem_of_rules_false hhit7 subRule_199) (not_mem_of_rules_false hhit7 subRule_211))
  · exact hno (h2 p hp hgt hsurv h911 h9_16_23 k55 k99 k115_759 h3q h17 h19 h23 (not_mem_of_sub h29 subOld_29) h31 (fun h => h37 (by simp [h])) h41 h43 h47 (not_mem_of_rules_false hhit0 subRule_53) (not_mem_of_rules_false hhit0 subRule_59) (not_mem_of_rules_false hhit0 subRule_61) (not_mem_of_rules_false hhit0 subRule_67) (not_mem_of_rules_false hhit1 subRule_71) (not_mem_of_rules_false hhit1 subRule_73) (not_mem_of_rules_false hhit1 subRule_79) (not_mem_of_rules_false hhit1 subRule_83) (not_mem_of_rules_false hhit2 subRule_89) (not_mem_of_rules_false hhit2 subRule_97) (not_mem_of_rules_false hhit2 subRule_101) (not_mem_of_rules_false hhit2 subRule_103) (not_mem_of_rules_false hhit3 subRule_107) (not_mem_of_rules_false hhit3 subRule_109) (not_mem_of_rules_false hhit3 subRule_113) (not_mem_of_rules_false hhit3 subRule_127) (not_mem_of_rules_false hhit4 subRule_131) (not_mem_of_rules_false hhit4 subRule_137) (not_mem_of_rules_false hhit4 subRule_139) (not_mem_of_rules_false hhit4 subRule_149) (not_mem_of_rules_false hhit5 subRule_151) (not_mem_of_rules_false hhit5 subRule_157) (not_mem_of_rules_false hhit5 subRule_163) (not_mem_of_rules_false hhit5 subRule_167) (not_mem_of_rules_false hhit6 subRule_173) (not_mem_of_rules_false hhit6 subRule_179) (not_mem_of_rules_false hhit6 subRule_181) (not_mem_of_rules_false hhit6 subRule_191) (not_mem_of_rules_false hhit7 subRule_193) (not_mem_of_rules_false hhit7 subRule_197) (not_mem_of_rules_false hhit7 subRule_199) (not_mem_of_rules_false hhit7 subRule_211))

end OMA.R_Erdos242_erdos_242_R2_H2_R2_H2_R1
