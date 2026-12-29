import OMAReductions.R_Erdos242_erdos_242_R2_H2_R2

-- Step Erdos242.erdos_242.R2.H2.R2.H1: hypothesis H1 of reduction Erdos242.erdos_242.R2.H2.R2
-- Credit: @ebastos
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos242.erdos_242.R2.H2.R2.lean
-- Modular covering helpers adapted from the parent reduction by @MichaelWhittington-6.
-- H1 := ∀ n : ℕ, 2 < n → n ≤ 1000000 → n % 24 = 1 →
--   ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z

namespace OMA.Erdos242H1Proof

private theorem sol_clear {n x y z : ℕ} (hn : 0 < n) (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (he : 4 * x * y * z = n * (x * y + x * z + y * z)) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  have hy : 0 < y := hx.trans hxy
  have hz : 0 < z := hy.trans hyz
  refine ⟨x, y, z, hx, hxy, hyz, ?_⟩
  have he' : 4 * (x : ℚ) * y * z = n * (x * y + x * z + y * z) := by exact_mod_cast he
  field_simp
  linarith only [he']

private theorem sol_factor {n r : ℕ} (hn : 0 < n) (hr : r ∣ n) (he : r % 4 = 3) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨t, rfl⟩ := hr
  obtain ⟨b, hb⟩ : ∃ b, r + 1 = 4 * b := ⟨r / 4 + 1, by omega⟩
  have ht : 0 < t := Nat.pos_of_mul_pos_left hn
  have hb' : 0 < b := by omega
  have hr' : 3 ≤ r := by omega
  have hx : 0 < t * b := Nat.mul_pos ht hb'
  have hY : t * b < r * t * b := by nlinarith only [Nat.mul_le_mul_right (t * b) hr', hx]
  have hZ : 1 < r * t * b := by omega
  apply sol_clear hn hx (show t * b < r * t * b + 1 by omega)
    (show r * t * b + 1 < r * t * b * (r * t * b + 1) by
      simpa using Nat.mul_lt_mul_of_pos_right hZ (by omega : 0 < r * t * b + 1))
  nlinarith only [congrArg (fun j => j * r * t ^ 2 * b * (r * t * b + 1) ^ 2) hb]

private theorem sol_mul {p t : ℕ} (ht : 0 < t) (h : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / ((p * t : ℕ) : ℚ)) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨x, y, z, hx, hxy, hyz, hrat⟩ := h
  refine ⟨t * x, t * y, t * z, Nat.mul_pos ht hx,
    Nat.mul_lt_mul_of_pos_left hxy ht, Nat.mul_lt_mul_of_pos_left hyz ht, ?_⟩
  have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  calc
    (4 / ((p * t : ℕ) : ℚ)) = (1 / (t : ℚ)) * (4 / (p : ℚ)) := by push_cast; field_simp
    _ = (1 / (t : ℚ)) * (1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) := by rw [hrat]
    _ = 1 / ((t * x : ℕ) : ℚ) + 1 / ((t * y : ℕ) : ℚ) + 1 / ((t * z : ℕ) : ℚ) := by
      push_cast; field_simp

private theorem sol_mod3_two {n : ℕ} (hn : 2 < n) (h3 : n % 3 = 2) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  let k := n / 3
  have hk : n = 3 * k + 2 := by omega
  have hk_pos : 0 < k := by omega
  apply sol_clear (n := n) (x := k + 1) (y := n) (z := n * (k + 1))
    (by omega) (by omega) (by omega) (by nlinarith)
  rw [hk]; ring

private theorem sol_mod8_five {n : ℕ} (hn : 2 < n) (h8 : n % 8 = 5) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  let k := n / 8
  have hk : n = 8 * k + 5 := by omega
  apply sol_clear (n := n) (x := 2 * (k + 1)) (y := n * (k + 1)) (z := 2 * n * (k + 1))
    (by omega) (by omega) (by nlinarith) (by nlinarith)
  rw [hk]; ring

private theorem sol_of_shiftTypeII {n r u d v : ℕ} (hn : 0 < n) (hu : 0 < u) (hud : u < d)
    (hv : 0 < v) (hnr : n + r = 4 * u * d * v) (hdiv : r ∣ u + d)
    (hlt : r * d < n * (u + d)) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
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
    (hlt : r * b < n * b + d) (hdnb : d < n * b) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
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
    (hdbx : d * b ∣ x) (hdiv : r ∣ b * n + d) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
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
    (hdiv : r ∣ 4 * b ^ 2 * v + 1) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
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
    (hdiv : r ∣ u + d) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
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
    (hsize : 4 * u ^ 2 * v < n + r) (hdiv : r ∣ n + 4 * u ^ 2 * v) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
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

private theorem dvd_div4_coprime {m : ℕ} (a b : ℕ) (hcop : (4 * a).Coprime b)
    (ha : 4 * a ∣ m) (hb : b ∣ m) : a * b ∣ m / 4 := by
  obtain ⟨w, hw⟩ := hcop.mul_dvd_of_dvd_of_dvd ha hb
  refine ⟨w, ?_⟩
  have h1 : m = 4 * ((a * b) * w) := by rw [hw]; ring
  omega

private theorem coprime_prime_ne_zero {q m : ℕ} (hq : q.Prime) (hm : m % q ≠ 0) :
    q.Coprime m :=
  hq.coprime_iff_not_dvd.mpr (fun h => hm (Nat.mod_eq_zero_of_dvd h))

private theorem coprime_3q_of_mods {q m : ℕ} (hq : q.Prime) (h3 : m % 3 ≠ 0) (hmq : m % q ≠ 0) :
    (3 * q).Coprime m :=
  (coprime_prime_ne_zero (by decide : Nat.Prime 3) h3).mul_left (coprime_prime_ne_zero hq hmq)

private theorem prime_not_mod_zero {p : ℕ} (q : ℕ) (hp : p.Prime) (hq : 1 < q) (hgt : q < p)
    (h0 : p % q = 0) : False := by
  rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega

private theorem sol_mod5_two {n : ℕ} (hn : 3 < n) (hn24 : n % 24 = 1) (h5 : n % 5 = 2) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  have hcop : (3 : ℕ).Coprime n := coprime_prime_ne_zero (by decide) (by omega)
  have h5x : 5 * 1 ∣ (n + 3) / 4 := by
    simpa [mul_comm] using dvd_div4_coprime 1 5 (by decide)
      (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
  exact forced_divisor_typeI_db (r := 3) (x := (n + 3) / 4) 5 1 (by omega) hn hcop (by omega)
    (by decide) Nat.one_pos h5x (Nat.dvd_of_mod_eq_zero (by omega))

private theorem sol_mod5_three {n : ℕ} (hn : 7 < n) (hn4 : n % 4 = 1) (h5 : n % 5 = 3) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  have h5x : 1 * 5 ∣ (n + 7) / 4 :=
    dvd_div4_coprime 1 5 (by decide)
      (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
  exact forced_divisor_typeI_bv (r := 7) (x := (n + 7) / 4) 1 5 (by omega) hn (by omega)
    Nat.one_pos (by decide) h5x ⟨3, by norm_num⟩

private theorem rigidity_mod7_mordell {n : ℕ} (hn : 7 < n) (hn24 : n % 24 = 1) (hno : ¬ (∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z)) :
    n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4 := by
  by_cases h0 : n % 7 = 0
  · exact False.elim (hno (sol_factor (r := 7) (by omega) (Nat.dvd_of_mod_eq_zero h0) (by decide)))
  have hcop : (7 : ℕ).Coprime n := coprime_prime_ne_zero (by decide) h0
  let x := (n + 7) / 4
  have hnr : n + 7 = 4 * x := by omega
  have h2x : 2 ∣ x := (forced_div24_quotient hn24).1 (by decide)
  have hnot3 : n % 7 ≠ 3 := fun h3 => hno <|
    forced_divisor_typeII_uv (r := 7) (x := x) 1 1 (by omega) hn (by decide) hcop hnr
      Nat.one_pos (by simp) (by omega) (Nat.dvd_of_mod_eq_zero (by omega))
  have hnot5 : n % 7 ≠ 5 := fun h5 => hno <|
    forced_divisor_typeI_db (r := 7) (x := x) 2 1 (by omega) hn hcop hnr
      (by decide) Nat.one_pos (by simpa using h2x) (Nat.dvd_of_mod_eq_zero (by omega))
  have hnot6 : n % 7 ≠ 6 := fun h6 => hno <|
    forced_divisor_typeI_db (r := 7) (x := x) 1 1 (by omega) hn hcop hnr
      Nat.one_pos Nat.one_pos (by simp) (Nat.dvd_of_mod_eq_zero (by omega))
  omega

private theorem sol_mod11_24adic {n : ℕ} (hn : 11 < n) (hn24 : n % 24 = 1)
    (h11 : n % 11 = 7 ∨ n % 11 = 8 ∨ n % 11 = 10) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  let x := (n + 11) / 4
  have hnr : n + 11 = 4 * x := by omega
  have hcop : (11 : ℕ).Coprime n := coprime_prime_ne_zero (by decide) (by omega)
  have h3x : 3 ∣ x := (forced_div24_quotient hn24).2.1 (by decide)
  rcases h11 with h7 | h8 | h10
  · exact forced_divisor_typeI_db 1 3 (by omega) hn hcop hnr
      Nat.one_pos (by decide) (by simpa using h3x) (Nat.dvd_of_mod_eq_zero (by omega))
  · exact forced_divisor_typeI_db 3 1 (by omega) hn hcop hnr
      (by decide) Nat.one_pos (by simpa using h3x) (Nat.dvd_of_mod_eq_zero (by omega))
  · exact forced_divisor_typeI_db 1 1 (by omega) hn hcop hnr
      Nat.one_pos Nat.one_pos (by simp) (Nat.dvd_of_mod_eq_zero (by omega))

private theorem sol_mod11_mod5_four {n : ℕ} (hn : 11 < n) (hn24 : n % 24 = 1) (h5 : n % 5 = 4)
    (h11 : n % 11 = 2 ∨ n % 11 = 6) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  let x := (n + 11) / 4
  have hnr : n + 11 = 4 * x := by omega
  have hcop : (11 : ℕ).Coprime n := coprime_prime_ne_zero (by decide) (by omega)
  rcases h11 with h2 | h6
  · have h5x : 1 * 5 ∣ x :=
      dvd_div4_coprime 1 5 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
    exact forced_divisor_typeI_db 1 5 (by omega) hn hcop hnr
      Nat.one_pos (by decide) h5x (Nat.dvd_of_mod_eq_zero (by omega))
  · have h15x : 3 * 5 ∣ x :=
      dvd_div4_coprime 3 5 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
    exact forced_divisor_typeI_db 3 5 (by omega) hn hcop hnr
      (by decide) (by decide) h15x (Nat.dvd_of_mod_eq_zero (by omega))

private theorem sol_9240_extra {n : ℕ}
    (h : (31 < n ∧ n % 840 = 361 ∧ n % 11 = 2) ∨
         (159 < n ∧ n % 840 = 121 ∧ n % 11 = 6)) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  rcases h with ⟨hn, h840, h11⟩ | ⟨hn, h840, h11⟩
  · let x := (n + 31) / 4
    have hnr : n + 31 = 4 * x := by omega
    have h154 : 14 * 11 ∣ x :=
      dvd_div4_coprime 14 11 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
    exact forced_divisor_typeII_ud 1 154 (by omega) hn hnr Nat.one_pos (by decide)
      (by simpa using h154) ⟨5, by norm_num⟩
  · let x := (n + 159) / 4
    have hnr : n + 159 = 4 * x := by omega
    have h385 : 35 * 11 ∣ x :=
      dvd_div4_coprime 35 11 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
    exact forced_divisor_typeI_bv 35 11 (by omega) hn hnr (by decide) (by decide)
      h385 ⟨339, by norm_num⟩

private theorem sol_mod11_mod9_seven {n : ℕ} (hn : 11 < n) (hn24 : n % 24 = 1) (h9 : n % 9 = 7)
    (h11 : n % 11 = 2 ∨ n % 11 = 6) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  let x := (n + 11) / 4
  have hnr : n + 11 = 4 * x := by omega
  have hcop : (11 : ℕ).Coprime n := coprime_prime_ne_zero (by decide) (by omega)
  have h36 : 36 ∣ n + 11 :=
    (by decide : Nat.Coprime 4 9).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
  have h9x : 9 ∣ x := by
    obtain ⟨w, hw⟩ := h36
    exact ⟨w, by omega⟩
  rcases h11 with h2 | h6
  · exact forced_divisor_typeI_db 9 1 (by omega) hn hcop hnr
      (by decide) Nat.one_pos (by simpa using h9x) (Nat.dvd_of_mod_eq_zero (by omega))
  · exact forced_divisor_typeI_db 1 9 (by omega) hn hcop hnr
      Nat.one_pos (by decide) (by simpa using h9x) (Nat.dvd_of_mod_eq_zero (by omega))

private theorem sol_mod23_mod16_nine {n : ℕ} (hn : 23 < n) (hn24 : n % 24 = 1) (h16 : n % 16 = 9)
    (h23 : n % 23 = 5 ∨ n % 23 = 14) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  let x := (n + 23) / 4
  have hnr : n + 23 = 4 * x := by omega
  have hcop : (23 : ℕ).Coprime n := coprime_prime_ne_zero (by decide) (by omega)
  have h48 : 48 ∣ n + 23 :=
    (by decide : Nat.Coprime 16 3).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
  have h12x : 12 ∣ x := by
    obtain ⟨w, hw⟩ := h48
    exact ⟨w, by omega⟩
  rcases h23 with h5 | h14
  · exact forced_divisor_typeI_db 3 4 (by omega) hn hcop hnr
      (by decide) (by decide) (by simpa using h12x) (Nat.dvd_of_mod_eq_zero (by omega))
  · exact forced_divisor_typeI_db 4 3 (by omega) hn hcop hnr
      (by decide) (by decide) (by simpa using h12x) (Nat.dvd_of_mod_eq_zero (by omega))

private theorem sol_mod23_24adic {n : ℕ} (hn : 23 < n) (hn24 : n % 24 = 1)
    (h23 : n % 23 = 7 ∨ n % 23 = 10 ∨ n % 23 = 11 ∨ n % 23 = 15 ∨ n % 23 = 17 ∨
           n % 23 = 19 ∨ n % 23 = 20 ∨ n % 23 = 21 ∨ n % 23 = 22) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  let x := (n + 23) / 4
  have hnr : n + 23 = 4 * x := by omega
  have hcop : (23 : ℕ).Coprime n := coprime_prime_ne_zero (by decide) (by omega)
  have h6x : 6 ∣ x := (forced_div24_quotient hn24).2.2 (by decide)
  have h3x : 3 ∣ x := dvd_trans (by decide : 3 ∣ 6) h6x
  have h2x : 2 ∣ x := dvd_trans (by decide : 2 ∣ 6) h6x
  rcases h23 with h7 | h10 | h11 | h15 | h17 | h19 | h20 | h21 | h22
  · exact forced_divisor_typeI_db 2 3 (by omega) hn hcop hnr
      (by decide) (by decide) (by simpa using h6x) (Nat.dvd_of_mod_eq_zero (by omega))
  · exact forced_divisor_typeI_db 3 2 (by omega) hn hcop hnr
      (by decide) (by decide) (by simpa using h6x) (Nat.dvd_of_mod_eq_zero (by omega))
  · exact forced_divisor_typeI_db 1 2 (by omega) hn hcop hnr
      Nat.one_pos (by decide) (by simpa using h2x) (Nat.dvd_of_mod_eq_zero (by omega))
  · exact forced_divisor_typeI_db 1 3 (by omega) hn hcop hnr
      Nat.one_pos (by decide) (by simpa using h3x) (Nat.dvd_of_mod_eq_zero (by omega))
  · exact forced_divisor_typeI_db 6 1 (by omega) hn hcop hnr
      (by decide) Nat.one_pos (by simpa using h6x) (Nat.dvd_of_mod_eq_zero (by omega))
  · exact forced_divisor_typeI_db 1 6 (by omega) hn hcop hnr
      Nat.one_pos (by decide) (by simpa using h6x) (Nat.dvd_of_mod_eq_zero (by omega))
  · exact forced_divisor_typeI_db 3 1 (by omega) hn hcop hnr
      (by decide) Nat.one_pos (by simpa using h3x) (Nat.dvd_of_mod_eq_zero (by omega))
  · exact forced_divisor_typeI_db 2 1 (by omega) hn hcop hnr
      (by decide) Nat.one_pos (by simpa using h2x) (Nat.dvd_of_mod_eq_zero (by omega))
  · exact forced_divisor_typeI_db 1 1 (by omega) hn hcop hnr
      Nat.one_pos Nat.one_pos (by simp) (Nat.dvd_of_mod_eq_zero (by omega))

private theorem sol_mod13_24adic {n : ℕ} (hn : 39 < n) (hn24 : n % 24 = 1)
    (h13 : n % 13 = 5 ∨ n % 13 = 6 ∨ n % 13 = 11) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  rcases h13 with h5 | h6 | h11
  · let x := (n + 39) / 4
    have hnr : n + 39 = 4 * x := by omega
    have hcop : (39 : ℕ).Coprime n :=
      by simpa using coprime_3q_of_mods (q := 13) (by decide) (by omega) (by omega)
    have h2x : 1 * 2 ∣ x := by simpa using (forced_div24_quotient (r := 39) hn24).1 (by decide)
    have h39 : 39 ∣ n + 4 * 1 ^ 2 * 2 := by
      simpa using (by decide : Nat.Coprime 3 13).mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
    exact forced_divisor_typeII_uv 1 2 (by omega) hn (by decide) hcop hnr
      Nat.one_pos h2x (by omega) h39
  · let x := (n + 7) / 4
    have hnr : n + 7 = 4 * x := by omega
    have h26x : 2 * 13 ∣ x :=
      dvd_div4_coprime 2 13 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
    exact forced_divisor_typeI_bv 1 26 (by omega) (by omega) hnr
      Nat.one_pos (by decide) (by simpa using h26x) ⟨15, by norm_num⟩
  · let x := (n + 15) / 4
    have hnr : n + 15 = 4 * x := by omega
    have h26x : 2 * 13 ∣ x :=
      dvd_div4_coprime 2 13 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
    exact forced_divisor_typeI_bv 1 26 (by omega) (by omega) hnr
      Nat.one_pos (by decide) (by simpa using h26x) ⟨7, by norm_num⟩

private theorem sol_mod17_24adic {n : ℕ} (hn : 39 < n) (hn24 : n % 24 = 1)
    (h17 : n % 17 = 10 ∨ n % 17 = 11 ∨ n % 17 = 12 ∨ n % 17 = 14) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  rcases h17 with h10 | h11 | h12 | h14
  · exact forced_divisor_typeI_bv (r := 7) (x := (n + 7) / 4) 2 17 (by omega) (by omega)
      (by omega) (by decide) (by decide)
      (dvd_div4_coprime 2 17 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨39, by norm_num⟩
  · exact forced_divisor_typeI_bv (r := 23) (x := (n + 23) / 4) 1 17 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide)
      (dvd_div4_coprime 1 17 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨3, by norm_num⟩
  · exact forced_divisor_typeI_bv (r := 39) (x := (n + 39) / 4) 2 17 (by omega) hn
      (by omega) (by decide) (by decide)
      (dvd_div4_coprime 2 17 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨7, by norm_num⟩
  · exact forced_divisor_typeI_bv (r := 3) (x := (n + 3) / 4) 1 17 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide)
      (dvd_div4_coprime 1 17 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨23, by norm_num⟩

private theorem sol_mod19_24adic {n : ℕ} (hn : 119 < n) (hn24 : n % 24 = 1)
    (h19 : n % 19 = 8 ∨ n % 19 = 12 ∨ n % 19 = 14 ∨ n % 19 = 15 ∨ n % 19 = 18) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  rcases h19 with h8 | h12 | h14 | h15 | h18
  · exact forced_divisor_typeI_bv (r := 11) (x := (n + 11) / 4) 1 19 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide)
      (dvd_div4_coprime 1 19 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨7, by norm_num⟩
  · exact forced_divisor_typeI_bv (r := 7) (x := (n + 7) / 4) 1 19 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide)
      (dvd_div4_coprime 1 19 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨11, by norm_num⟩
  · exact forced_divisor_typeI_bv (r := 119) (x := (n + 119) / 4) 6 19 (by omega) hn
      (by omega) (by decide) (by decide)
      (dvd_div4_coprime 6 19 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨23, by norm_num⟩
  · have hcop : (19 : ℕ).Coprime n := coprime_prime_ne_zero (by decide) (by omega)
    exact forced_divisor_typeII_uv (r := 19) (x := (n + 19) / 4) 1 1 (by omega)
      (by omega) (by decide) hcop (by omega) Nat.one_pos (by simp)
      (by omega) (Nat.dvd_of_mod_eq_zero (by omega))
  · have hcop : (19 : ℕ).Coprime n := coprime_prime_ne_zero (by decide) (by omega)
    exact forced_divisor_typeI_db (r := 19) (x := (n + 19) / 4) 1 1 (by omega)
      (by omega) hcop (by omega) Nat.one_pos Nat.one_pos (by simp)
      (Nat.dvd_of_mod_eq_zero (by omega))

private theorem sol_mod29_24adic {n : ℕ} (hn : 87 < n) (hn24 : n % 24 = 1)
    (h29 : n % 29 = 14 ∨ n % 29 = 18 ∨ n % 29 = 19 ∨ n % 29 = 21 ∨
           n % 29 = 26 ∨ n % 29 = 27) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  rcases h29 with h14 | h18 | h19 | h21 | h26 | h27
  · exact forced_divisor_typeI_bv (r := 15) (x := (n + 15) / 4) 2 29 (by omega) (by omega)
      (by omega) (by decide) (by decide)
      (dvd_div4_coprime 2 29 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨31, by norm_num⟩
  · exact forced_divisor_typeI_bv (r := 11) (x := (n + 11) / 4) 3 29 (by omega) (by omega)
      (by omega) (by decide) (by decide)
      (dvd_div4_coprime 3 29 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨95, by norm_num⟩
  · exact forced_divisor_typeI_bv (r := 39) (x := (n + 39) / 4) 1 29 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide)
      (dvd_div4_coprime 1 29 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨3, by norm_num⟩
  · have hcop : (87 : ℕ).Coprime n :=
      by simpa using coprime_3q_of_mods (q := 29) (by decide) (by omega) (by omega)
    have h2x : 1 * 2 ∣ (n + 87) / 4 := by
      simpa using (forced_div24_quotient (r := 87) hn24).1 (by decide)
    have h87 : 87 ∣ n + 4 * 1 ^ 2 * 2 := by
      simpa using (by decide : Nat.Coprime 3 29).mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
    exact forced_divisor_typeII_uv (r := 87) (x := (n + 87) / 4) 1 2 (by omega)
      hn (by decide) hcop (by omega) Nat.one_pos h2x (by omega) h87
  · exact forced_divisor_typeI_bv (r := 3) (x := (n + 3) / 4) 1 29 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide)
      (dvd_div4_coprime 1 29 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨39, by norm_num⟩
  · exact forced_divisor_typeI_bv (r := 31) (x := (n + 31) / 4) 2 29 (by omega) (by omega)
      (by omega) (by decide) (by decide)
      (dvd_div4_coprime 2 29 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨15, by norm_num⟩

private theorem sol_mod31_24adic {n : ℕ} (hn : 71 < n) (hn24 : n % 24 = 1)
    (h31 : n % 31 = 15 ∨ n % 31 = 22 ∨ n % 31 = 23 ∨ n % 31 = 24 ∨
           n % 31 = 27 ∨ n % 31 = 29 ∨ n % 31 = 30) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  have hcop31 : (n % 31 ≠ 0) → (31 : ℕ).Coprime n := coprime_prime_ne_zero (by decide)
  have h2x31 : 2 ∣ (n + 31) / 4 := (forced_div24_quotient hn24).1 (by decide)
  rcases h31 with h15 | h22 | h23 | h24 | h27 | h29 | h30
  · exact forced_divisor_typeI_db (r := 31) (x := (n + 31) / 4) 1 2 (by omega)
      (by omega) (hcop31 (by omega)) (by omega) Nat.one_pos (by decide)
      (by simpa using h2x31) (Nat.dvd_of_mod_eq_zero (by omega))
  · exact forced_divisor_typeI_bv (r := 71) (x := (n + 71) / 4) 2 31 (by omega) hn
      (by omega) (by decide) (by decide)
      (dvd_div4_coprime 2 31 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨7, by norm_num⟩
  · exact forced_divisor_typeII_uv (r := 31) (x := (n + 31) / 4) 1 2 (by omega)
      (by omega) (by decide) (hcop31 (by omega)) (by omega) Nat.one_pos
      (by simpa using h2x31) (by omega) (Nat.dvd_of_mod_eq_zero (by omega))
  · exact forced_divisor_typeI_bv (r := 7) (x := (n + 7) / 4) 2 31 (by omega) (by omega)
      (by omega) (by decide) (by decide)
      (dvd_div4_coprime 2 31 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨71, by norm_num⟩
  · exact forced_divisor_typeII_uv (r := 31) (x := (n + 31) / 4) 1 1 (by omega)
      (by omega) (by decide) (hcop31 (by omega)) (by omega) Nat.one_pos
      (by simp) (by omega) (Nat.dvd_of_mod_eq_zero (by omega))
  · exact forced_divisor_typeI_db (r := 31) (x := (n + 31) / 4) 2 1 (by omega)
      (by omega) (hcop31 (by omega)) (by omega) (by decide) Nat.one_pos
      (by simpa using h2x31) (Nat.dvd_of_mod_eq_zero (by omega))
  · exact forced_divisor_typeI_db (r := 31) (x := (n + 31) / 4) 1 1 (by omega)
      (by omega) (hcop31 (by omega)) (by omega) Nat.one_pos Nat.one_pos
      (by simp) (Nat.dvd_of_mod_eq_zero (by omega))

private theorem sol_mod37_24adic {n : ℕ} (hn : 111 < n) (hn24 : n % 24 = 1)
    (h37 : n % 37 = 18 ∨ n % 37 = 22 ∨ n % 37 = 29 ∨ n % 37 = 35) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  rcases h37 with h18 | h22 | h29 | h35
  · exact forced_divisor_typeII_ud (r := 19) (x := (n + 19) / 4) 1 37 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide)
      (dvd_div4_coprime 1 37 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨2, by norm_num⟩
  · have h74 : 2 * 37 ∣ (n + 15) / 4 :=
      dvd_div4_coprime 2 37 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
    exact forced_divisor_typeII_ud (r := 15) (x := (n + 15) / 4) 1 74 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide) (by simpa using h74) ⟨5, by norm_num⟩
  · have hcop : (111 : ℕ).Coprime n :=
      by simpa using coprime_3q_of_mods (q := 37) (by decide) (by omega) (by omega)
    have h2x : 1 * 2 ∣ (n + 111) / 4 := by
      simpa using (forced_div24_quotient (r := 111) hn24).1 (by decide)
    have h111 : 111 ∣ n + 4 * 1 ^ 2 * 2 := by
      simpa using (by decide : Nat.Coprime 3 37).mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
    exact forced_divisor_typeII_uv (r := 111) (x := (n + 111) / 4) 1 2 (by omega)
      hn (by decide) hcop (by omega) Nat.one_pos h2x (by omega) h111
  · exact forced_divisor_typeII_ud (r := 39) (x := (n + 39) / 4) 2 37 (by omega) (by omega)
      (by omega) (by decide) (by decide)
      (dvd_div4_coprime 2 37 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨1, by norm_num⟩

private theorem sol_mod41_24adic {n : ℕ} (hn : 55 < n) (hn24 : n % 24 = 1)
    (h41 : n % 41 = 26 ∨ n % 41 = 27 ∨ n % 41 = 30 ∨ n % 41 = 34 ∨
           n % 41 = 35 ∨ n % 41 = 38) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  rcases h41 with h26 | h27 | h30 | h34 | h35 | h38
  · exact forced_divisor_typeI_bv (r := 15) (x := (n + 15) / 4) 1 41 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide)
      (dvd_div4_coprime 1 41 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨11, by norm_num⟩
  · exact forced_divisor_typeI_bv (r := 55) (x := (n + 55) / 4) 1 41 (by omega) hn
      (by omega) Nat.one_pos (by decide)
      (dvd_div4_coprime 1 41 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨3, by norm_num⟩
  · exact forced_divisor_typeI_bv (r := 11) (x := (n + 11) / 4) 1 41 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide)
      (dvd_div4_coprime 1 41 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨15, by norm_num⟩
  · have h82 : 2 * 41 ∣ (n + 7) / 4 :=
      dvd_div4_coprime 2 41 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
    exact forced_divisor_typeI_bv (r := 7) (x := (n + 7) / 4) 1 82 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide) (by simpa using h82) ⟨47, by norm_num⟩
  · have h82 : 2 * 41 ∣ (n + 47) / 4 :=
      dvd_div4_coprime 2 41 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
    exact forced_divisor_typeI_bv (r := 47) (x := (n + 47) / 4) 1 82 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide) (by simpa using h82) ⟨7, by norm_num⟩
  · exact forced_divisor_typeI_bv (r := 3) (x := (n + 3) / 4) 1 41 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide)
      (dvd_div4_coprime 1 41 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨55, by norm_num⟩

private theorem sol_mod43_24adic {n : ℕ} (hn : 43 < n) (hn24 : n % 24 = 1)
    (h43 : n % 43 = 20 ∨ n % 43 = 28 ∨ n % 43 = 32 ∨ n % 43 = 39 ∨ n % 43 = 42) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  rcases h43 with h20 | h28 | h32 | h39 | h42
  · have h86 : 2 * 43 ∣ (n + 23) / 4 :=
      dvd_div4_coprime 2 43 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
    exact forced_divisor_typeI_bv (r := 23) (x := (n + 23) / 4) 1 86 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide) (by simpa using h86) ⟨15, by norm_num⟩
  · have h86 : 2 * 43 ∣ (n + 15) / 4 :=
      dvd_div4_coprime 2 43 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
    exact forced_divisor_typeI_bv (r := 15) (x := (n + 15) / 4) 1 86 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide) (by simpa using h86) ⟨23, by norm_num⟩
  · have h129 : 3 * 43 ∣ (n + 11) / 4 :=
      dvd_div4_coprime 3 43 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
    exact forced_divisor_typeI_bv (r := 11) (x := (n + 11) / 4) 1 129 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide) (by simpa using h129) ⟨47, by norm_num⟩
  · have hcop : (43 : ℕ).Coprime n := coprime_prime_ne_zero (by decide) (by omega)
    exact forced_divisor_typeII_uv (r := 43) (x := (n + 43) / 4) 1 1 (by omega)
      hn (by decide) hcop (by omega) Nat.one_pos (by simp)
      (by omega) (Nat.dvd_of_mod_eq_zero (by omega))
  · have hcop : (43 : ℕ).Coprime n := coprime_prime_ne_zero (by decide) (by omega)
    exact forced_divisor_typeI_db (r := 43) (x := (n + 43) / 4) 1 1 (by omega)
      hn hcop (by omega) Nat.one_pos Nat.one_pos (by simp)
      (Nat.dvd_of_mod_eq_zero (by omega))

private theorem sol_mod47_24adic {n : ℕ} (hn : 47 < n) (hn24 : n % 24 = 1)
    (h47 : n % 47 = 11 ∨ n % 47 = 15 ∨ n % 47 = 20 ∨ n % 47 = 22 ∨ n % 47 = 23 ∨
           n % 47 = 31 ∨ n % 47 = 35 ∨ n % 47 = 39 ∨ n % 47 = 40 ∨ n % 47 = 41 ∨
           n % 47 = 43 ∨ n % 47 = 44 ∨ n % 47 = 45 ∨ n % 47 = 46) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  let x := (n + 47) / 4
  have hnr : n + 47 = 4 * x := by omega
  have hcop47 : (n % 47 ≠ 0) → (47 : ℕ).Coprime n := coprime_prime_ne_zero (by decide)
  have h6x : 6 ∣ x := (forced_div24_quotient hn24).2.2 (by decide)
  have h3x : 3 ∣ x := dvd_trans (by decide : 3 ∣ 6) h6x
  have h2x : 2 ∣ x := dvd_trans (by decide : 2 ∣ 6) h6x
  rcases h47 with h11 | h15 | h20 | h22 | h23 | h31 | h35 | h39 | h40 | h41 | h43 | h44 | h45 | h46
  · exact forced_divisor_typeII_uv 3 1 (by omega) hn (by decide)
      (hcop47 (by omega)) hnr (by decide) (by simpa using h3x)
      (by omega) (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h11]; rfl))
  · exact forced_divisor_typeI_db 2 3 (by omega) hn
      (hcop47 (by omega)) hnr (by decide) (by decide) (by simpa using h6x)
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, Nat.mul_mod, h15]))
  · exact forced_divisor_typeI_bv (r := 27) (x := (n + 27) / 4) 1 47 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide)
      (dvd_div4_coprime 1 47 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega))
        (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h20])))
      ⟨7, by norm_num⟩
  · exact forced_divisor_typeI_db 3 2 (by omega) hn
      (hcop47 (by omega)) hnr (by decide) (by decide) (by simpa using h6x)
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, Nat.mul_mod, h22]))
  · exact forced_divisor_typeI_db 1 2 (by omega) hn
      (hcop47 (by omega)) hnr Nat.one_pos (by decide) (by simpa using h2x)
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, Nat.mul_mod, h23]))
  · exact forced_divisor_typeI_db 1 3 (by omega) hn
      (hcop47 (by omega)) hnr Nat.one_pos (by decide) (by simpa using h3x)
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, Nat.mul_mod, h31]))
  · exact forced_divisor_typeII_uv 1 3 (by omega) hn (by decide)
      (hcop47 (by omega)) hnr Nat.one_pos (by simpa using h3x)
      (by omega) (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h35]; rfl))
  · exact forced_divisor_typeI_db 1 6 (by omega) hn
      (hcop47 (by omega)) hnr Nat.one_pos (by decide) (by simpa using h6x)
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, Nat.mul_mod, h39]))
  · exact forced_divisor_typeI_bv (r := 7) (x := (n + 7) / 4) 1 47 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide)
      (dvd_div4_coprime 1 47 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega))
        (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h40])))
      ⟨27, by norm_num⟩
  · exact forced_divisor_typeI_db 6 1 (by omega) hn
      (hcop47 (by omega)) hnr (by decide) Nat.one_pos (by simpa using h6x)
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, Nat.mul_mod, h41]))
  · exact forced_divisor_typeII_uv 1 1 (by omega) hn (by decide)
      (hcop47 (by omega)) hnr Nat.one_pos (by simp)
      (by omega) (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h43]; rfl))
  · exact forced_divisor_typeI_db 3 1 (by omega) hn
      (hcop47 (by omega)) hnr (by decide) Nat.one_pos (by simpa using h3x)
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, Nat.mul_mod, h44]))
  · exact forced_divisor_typeI_db 2 1 (by omega) hn
      (hcop47 (by omega)) hnr (by decide) Nat.one_pos (by simpa using h2x)
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, Nat.mul_mod, h45]))
  · exact forced_divisor_typeI_db 1 1 (by omega) hn
      (hcop47 (by omega)) hnr Nat.one_pos Nat.one_pos (by simp)
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, Nat.mul_mod, h46]))

private theorem check385Grid_ok :
    ((List.range 385).all fun k =>
      let a := 24 * k + 1
      (a % 5 == 0) || (a % 5 == 2) || (a % 5 == 3) ||
      ((a % 7 != 1) && (a % 7 != 2) && (a % 7 != 4)) ||
      (a % 11 == 0) || (a % 11 == 7) || (a % 11 == 8) || (a % 11 == 10) ||
      ((a % 5 == 4) && ((a % 11 == 2) || (a % 11 == 6))) ||
      (a == 1201) || (a == 6001) ||
      ([1, 169, 289, 361, 529, 841, 961, 1369, 1681, 1849, 2041, 2209,
        2521, 2641, 2689, 2809, 3361, 3481, 3529, 3721, 4321, 4489, 5041,
        5161, 5329, 5569, 6169, 6241, 6889, 7561, 7681, 7921, 8089, 8761] : List ℕ).any
        (· == a)) = true := by decide +kernel


private def surv9240 : List ℕ :=
  [1, 169, 289, 361, 529, 841, 961, 1369, 1681, 1849, 2041, 2209,
   2521, 2641, 2689, 2809, 3361, 3481, 3529, 3721, 4321, 4489, 5041,
   5161, 5329, 5569, 6169, 6241, 6889, 7561, 7681, 7921, 8089, 8761]

private theorem prime_gt_159_to_surv9240 {p : ℕ} (hp : p.Prime) (hp159 : 159 < p)
    (hp24 : p % 24 = 1)
    (hno : ¬ (∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z)) :
    (p % 9240) ∈ surv9240 := by
  have hp_gt7 : 7 < p := by omega
  have hp_not5 : p % 5 ≠ 0 := fun h5 => prime_not_mod_zero 5 hp (by decide) (by omega) h5
  have hp_not5_2 : p % 5 ≠ 2 := fun h => hno (sol_mod5_two (by omega) hp24 h)
  have hp_not5_3 : p % 5 ≠ 3 := fun h => hno (sol_mod5_three hp_gt7 (by omega) h)
  have hp7 := rigidity_mod7_mordell hp_gt7 hp24 hno
  let a9 := p % 9240
  let k9 := a9 / 24
  have ha9_lt : a9 < 9240 := Nat.mod_lt p (by decide)
  have hp_div9 : 9240 * (p / 9240) + a9 = p := Nat.div_add_mod p 9240
  have ha9_24 : a9 % 24 = 1 := by
    rw [← hp24, ← hp_div9, Nat.add_mod, Nat.mul_mod]; simp
  have ha9_eq : 24 * k9 + 1 = a9 := by have := Nat.div_add_mod a9 24; omega
  have hk9_lt : k9 < 385 := by omega
  have ha9_5 : a9 % 5 = p % 5 := by
    rw [← hp_div9, Nat.add_mod, Nat.mul_mod]; simp
  have ha9_7 : a9 % 7 = p % 7 := by
    rw [← hp_div9, Nat.add_mod, Nat.mul_mod]; simp
  have ha9_11 : a9 % 11 = p % 11 := by
    rw [← hp_div9, Nat.add_mod, Nat.mul_mod]; simp
  have ha9_840 : a9 % 840 = p % 840 := by
    rw [← hp_div9, Nat.add_mod, Nat.mul_mod]; simp
  have hcell := (List.all_eq_true.mp check385Grid_ok) k9 (List.mem_range.mpr hk9_lt)
  dsimp only at hcell
  rw [ha9_eq] at hcell
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    List.any_eq_true] at hcell
  rcases hcell with ((((((((((h50 | h52) | h53) | ⟨⟨hn71, hn72⟩, hn74⟩) | h110) | h117) |
      h118) | h1110) | ⟨h54, h112 | h116⟩) | h1201) | h6001) | ⟨s, hs, rfl⟩
  · exact False.elim (hp_not5 (ha9_5 ▸ h50))
  · exact False.elim (hp_not5_2 (ha9_5 ▸ h52))
  · exact False.elim (hp_not5_3 (ha9_5 ▸ h53))
  · rcases hp7 with h | h | h
    · exact False.elim (hn71 (ha9_7.trans h))
    · exact False.elim (hn72 (ha9_7.trans h))
    · exact False.elim (hn74 (ha9_7.trans h))
  · exact False.elim (prime_not_mod_zero 11 hp (by decide) (by omega) (ha9_11 ▸ h110))
  · exact False.elim (hno (sol_mod11_24adic (by omega) hp24 (Or.inl (ha9_11 ▸ h117))))
  · exact False.elim (hno (sol_mod11_24adic (by omega) hp24 (Or.inr (Or.inl (ha9_11 ▸ h118)))))
  · exact False.elim (hno (sol_mod11_24adic (by omega) hp24 (Or.inr (Or.inr (ha9_11 ▸ h1110)))))
  · exact False.elim (hno (sol_mod11_mod5_four (by omega) hp24 (ha9_5 ▸ h54)
      (Or.inl (ha9_11 ▸ h112))))
  · exact False.elim (hno (sol_mod11_mod5_four (by omega) hp24 (ha9_5 ▸ h54)
      (Or.inr (ha9_11 ▸ h116))))
  · exact False.elim (hno (sol_9240_extra
      (Or.inl ⟨by omega, by rw [← ha9_840, h1201], by rw [← ha9_11, h1201]⟩)))
  · exact False.elim (hno (sol_9240_extra
      (Or.inr ⟨by omega, by rw [← ha9_840, h6001], by rw [← ha9_11, h6001]⟩)))
  · exact hs

private def isEliminated (n : ℕ) : Bool :=
  (let r23 := n % 23
   r23 == 7 || r23 == 10 || r23 == 11 || r23 == 15 || r23 == 17 ||
   r23 == 19 || r23 == 20 || r23 == 21 || r23 == 22 ||
   (n % 16 == 9 && (r23 == 5 || r23 == 14))) ||
  (let r47 := n % 47
   r47 == 11 || r47 == 15 || r47 == 20 || r47 == 22 || r47 == 23 ||
   r47 == 31 || r47 == 35 || r47 == 39 || r47 == 40 || r47 == 41 ||
   r47 == 43 || r47 == 44 || r47 == 45 || r47 == 46) ||
  (let r19 := n % 19
   r19 == 8 || r19 == 12 || r19 == 14 || r19 == 15 || r19 == 18) ||
  (let r17 := n % 17
   r17 == 10 || r17 == 11 || r17 == 12 || r17 == 14) ||
  (let r13 := n % 13
   r13 == 5 || r13 == 6 || r13 == 11) ||
  (let r31 := n % 31
   r31 == 15 || r31 == 22 || r31 == 23 || r31 == 24 || r31 == 27 || r31 == 29 || r31 == 30) ||
  (let r29 := n % 29
   r29 == 14 || r29 == 18 || r29 == 19 || r29 == 21 || r29 == 26 || r29 == 27) ||
  (let r41 := n % 41
   r41 == 26 || r41 == 27 || r41 == 30 || r41 == 34 || r41 == 35 || r41 == 38) ||
  (let r43 := n % 43
   r43 == 20 || r43 == 28 || r43 == 32 || r43 == 39 || r43 == 42) ||
  (let r37 := n % 37
   r37 == 18 || r37 == 22 || r37 == 29 || r37 == 35) ||
  (n % 9 == 7 && (let r11 := n % 11; r11 == 2 || r11 == 6))

private theorem sol_of_isEliminated {n : ℕ} (hn : 159 < n) (hn24 : n % 24 = 1)
    (he : isEliminated n = true) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  unfold isEliminated at he
  dsimp only at he
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
  rcases he with ((((((((((h23all | h47) | h19) | h17) | h13) | h31) |
      h29) | h41) | h43) | h37) | ⟨h9, h11⟩)
  · rcases h23all with h23b | ⟨h16, h23a⟩
    · exact sol_mod23_24adic (by omega) hn24 (by tauto)
    · exact sol_mod23_mod16_nine (by omega) hn24 h16 h23a
  · exact sol_mod47_24adic (by omega) hn24 (by tauto)
  · exact sol_mod19_24adic (by omega) hn24 (by tauto)
  · exact sol_mod17_24adic (by omega) hn24 (by tauto)
  · exact sol_mod13_24adic (by omega) hn24 (by tauto)
  · exact sol_mod31_24adic (by omega) hn24 (by tauto)
  · exact sol_mod29_24adic (by omega) hn24 (by tauto)
  · exact sol_mod41_24adic (by omega) hn24 (by tauto)
  · exact sol_mod43_24adic (by omega) hn24 (by tauto)
  · exact sol_mod37_24adic (by omega) hn24 (by tauto)
  · exact sol_mod11_mod9_seven (by omega) hn24 h9 h11

private def validEntry (n : ℕ) (e : ℕ × ℕ × ℕ × ℕ) : Bool :=
  (e.1 == n) &&
  if e.2.2.1 == 0 then
    decide (1 < e.2.1) && decide (e.2.1 < n) && (n % e.2.1 == 0)
  else
    decide (1 ≤ e.2.1) && decide (e.2.1 < e.2.2.1) && decide (e.2.2.1 < e.2.2.2) &&
    (4 * e.2.1 * e.2.2.1 * e.2.2.2 ==
      n * (e.2.1 * e.2.2.1 + e.2.1 * e.2.2.2 + e.2.2.1 * e.2.2.2))

private theorem of_validEntry {p : ℕ} {e : ℕ × ℕ × ℕ × ℕ} (hp : p.Prime)
    (h : validEntry p e = true) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  rcases e with ⟨m, a, b, c⟩
  unfold validEntry at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  rcases h with ⟨_, hrest⟩
  by_cases hb0 : b = 0
  · simp only [hb0, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hrest
    exact False.elim (prime_not_mod_zero a hp hrest.1.1 hrest.1.2 hrest.2)
  · have hb0' : (b == 0) = false := beq_false_of_ne hb0
    simp only [hb0', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hrest
    exact sol_clear hp.pos (by omega) hrest.1.1.2 hrest.1.2 hrest.2

private def checkBlock (lo len : ℕ) (entries : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  (List.range len).all fun i =>
    let k := lo + i
    surv9240.all fun r =>
      let n := 9240 * k + r
      decide (n ≤ 159) || decide (1000000 < n) || isEliminated n || entries.any (validEntry n)

private theorem of_checkBlock {lo len : ℕ} {entries : List (ℕ × ℕ × ℕ × ℕ)}
    (hok : checkBlock lo len entries = true)
    {p k r : ℕ} (hp : p.Prime) (hp159 : 159 < p) (hp1M : p ≤ 1000000)
    (hnelim : isEliminated p = false)
    (hlo : lo ≤ k) (hhi : k < lo + len) (hr : r ∈ surv9240) (hpkr : 9240 * k + r = p) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  have hi : k - lo ∈ List.range len := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp hok (k - lo) hi
  have h2 := List.all_eq_true.mp h1 r hr
  have hk_eq : lo + (k - lo) = k := by omega
  dsimp only at h2
  rw [hk_eq, hpkr, hnelim] at h2
  have hle159 : decide (p ≤ 159) = false := decide_eq_false (by omega)
  have hgt1M : decide (1000000 < p) = false := decide_eq_false (by omega)
  rw [hle159, hgt1M] at h2
  simp only [Bool.false_or, List.any_eq_true] at h2
  obtain ⟨e, _, he⟩ := h2
  exact of_validEntry hp he

private def entriesBlock0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(169, 13, 0, 0),
  (289, 17, 0, 0),
  (361, 19, 0, 0),
  (529, 23, 0, 0),
  (841, 29, 0, 0),
  (961, 31, 0, 0),
  (1369, 37, 0, 0),
  (1681, 41, 0, 0),
  (1849, 43, 0, 0),
  (2209, 47, 0, 0),
  (2809, 53, 0, 0),
  (3481, 59, 0, 0),
  (3721, 61, 0, 0),
  (4489, 67, 0, 0),
  (5041, 71, 0, 0),
  (5329, 73, 0, 0),
  (6241, 79, 0, 0),
  (6889, 83, 0, 0),
  (7921, 89, 0, 0),
  (9409, 97, 0, 0),
  (10201, 101, 0, 0),
  (10609, 103, 0, 0),
  (11449, 107, 0, 0),
  (11881, 109, 0, 0),
  (12769, 113, 0, 0),
  (16129, 127, 0, 0),
  (17161, 131, 0, 0),
  (18769, 137, 0, 0),
  (19321, 139, 0, 0),
  (22201, 149, 0, 0),
  (22801, 151, 0, 0),
  (24649, 157, 0, 0),
  (26569, 163, 0, 0),
  (27889, 167, 0, 0),
  (28561, 13, 0, 0),
  (29929, 173, 0, 0),
  (32041, 179, 0, 0),
  (32761, 181, 0, 0),
  (32881, 131, 0, 0),
  (36481, 191, 0, 0),
  (37249, 193, 0, 0),
  (38809, 197, 0, 0),
  (39001, 43, 0, 0),
  (39601, 199, 0, 0),
  (44521, 211, 0, 0),
  (48841, 13, 0, 0),
  (49729, 223, 0, 0),
  (51529, 227, 0, 0),
  (52441, 229, 0, 0),
  (54289, 233, 0, 0),
  (57121, 239, 0, 0),
  (58081, 241, 0, 0),
  (61009, 13, 0, 0),
  (63001, 251, 0, 0),
  (66049, 257, 0, 0),
  (69169, 263, 0, 0),
  (72361, 269, 0, 0),
  (73441, 271, 0, 0),
  (74881, 103, 0, 0),
  (76729, 277, 0, 0),
  (78961, 281, 0, 0),
  (80089, 283, 0, 0),
  (80161, 19, 0, 0),
  (83521, 17, 0, 0),
  (85009, 21253, 602232110, 20529254925034990),
  (85849, 293, 0, 0),
  (89401, 13, 0, 0)]

private theorem checkBlock0_ok : checkBlock 0 10 entriesBlock0 = true := by
  decide +kernel

private def entriesBlock1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(94249, 307, 0, 0),
  (95209, 19, 0, 0),
  (96121, 19, 0, 0),
  (96721, 311, 0, 0),
  (97969, 313, 0, 0),
  (100489, 317, 0, 0),
  (104329, 17, 0, 0),
  (105169, 251, 0, 0),
  (109561, 331, 0, 0),
  (113569, 337, 0, 0),
  (115921, 13, 0, 0),
  (118801, 29715, 59875704, 84724121160),
  (120409, 347, 0, 0),
  (121081, 30275, 193245276, 119397974100),
  (121801, 349, 0, 0),
  (122161, 13, 0, 0),
  (124609, 353, 0, 0),
  (128881, 359, 0, 0),
  (130321, 19, 0, 0),
  (134689, 367, 0, 0),
  (139129, 373, 0, 0),
  (141409, 41, 0, 0),
  (142129, 13, 0, 0),
  (143641, 379, 0, 0),
  (146689, 383, 0, 0),
  (151321, 389, 0, 0),
  (152881, 17, 0, 0),
  (157609, 397, 0, 0),
  (160801, 401, 0, 0),
  (162409, 13, 0, 0),
  (163249, 40820, 215488680, 87962479176),
  (167281, 409, 0, 0),
  (174241, 43566, 332451828, 45545900436),
  (175561, 419, 0, 0),
  (177241, 421, 0, 0),
  (181801, 29, 0, 0),
  (182449, 43, 0, 0)]

private theorem checkBlock1_ok : checkBlock 10 10 entriesBlock1 = true := by
  decide +kernel

private def entriesBlock2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(185761, 431, 0, 0),
  (187321, 19, 0, 0),
  (187489, 433, 0, 0),
  (190969, 19, 0, 0),
  (192721, 439, 0, 0),
  (194041, 61, 0, 0),
  (196249, 443, 0, 0),
  (196561, 49147, 357793492, 84680949964892),
  (200929, 50233, 3364422216, 177790627748368632),
  (201601, 449, 0, 0),
  (208849, 457, 0, 0),
  (210961, 52746, 483797785, 36130112440570290),
  (212521, 461, 0, 0),
  (214369, 463, 0, 0),
  (217009, 13, 0, 0),
  (218089, 467, 0, 0),
  (220609, 17, 0, 0),
  (229441, 479, 0, 0),
  (231361, 13, 0, 0),
  (237169, 487, 0, 0),
  (241081, 491, 0, 0),
  (243049, 17, 0, 0),
  (249001, 499, 0, 0),
  (253009, 503, 0, 0),
  (259081, 509, 0, 0),
  (262249, 13, 0, 0),
  (271441, 521, 0, 0),
  (271681, 19, 0, 0),
  (273529, 523, 0, 0)]

private theorem checkBlock2_ok : checkBlock 20 10 entriesBlock2 = true := by
  decide +kernel

private def entriesBlock3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(277729, 17, 0, 0),
  (279721, 13, 0, 0),
  (279841, 23, 0, 0),
  (279889, 19, 0, 0),
  (284089, 13, 0, 0),
  (289921, 19, 0, 0),
  (291481, 72875, 1117983060, 89614475585761500),
  (292681, 541, 0, 0),
  (297049, 74266, 1470709407, 456968905537380378),
  (299209, 547, 0, 0),
  (300001, 13, 0, 0),
  (303601, 19, 0, 0),
  (307441, 23, 0, 0),
  (308281, 149, 0, 0),
  (310249, 557, 0, 0),
  (312481, 13, 0, 0),
  (312601, 78153, 2241349170, 244307059530),
  (313009, 78256, 1635785034, 955298459856),
  (316369, 19, 0, 0),
  (316969, 563, 0, 0),
  (323761, 569, 0, 0),
  (326041, 571, 0, 0),
  (330961, 19, 0, 0),
  (332929, 577, 0, 0),
  (344569, 587, 0, 0),
  (345601, 86403, 2714633026, 976645263843789666),
  (346921, 19, 0, 0),
  (348049, 13, 0, 0),
  (351649, 593, 0, 0),
  (352801, 17, 0, 0),
  (358801, 599, 0, 0),
  (359881, 23, 0, 0),
  (361201, 601, 0, 0),
  (363841, 90965, 1742070708, 22638208850460),
  (364081, 43, 0, 0),
  (368449, 607, 0, 0)]

private theorem checkBlock3_ok : checkBlock 30 10 entriesBlock3 = true := by
  decide +kernel

private def entriesBlock4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(373321, 13, 0, 0),
  (375769, 613, 0, 0),
  (380689, 617, 0, 0),
  (383161, 619, 0, 0),
  (386401, 96603, 3393408720, 1082627775672338480),
  (386929, 23, 0, 0),
  (388369, 97097, 1984708674, 5757100143581901114),
  (391561, 17, 0, 0),
  (395641, 17, 0, 0),
  (398161, 631, 0, 0),
  (400849, 100214, 5738668825, 2590182456971310550),
  (406849, 419, 0, 0),
  (410881, 641, 0, 0),
  (411049, 102765, 3840131870, 1908385179323240670),
  (413449, 643, 0, 0),
  (415969, 104000, 1403895375, 233608190400),
  (418441, 29, 0, 0),
  (418609, 647, 0, 0),
  (421369, 13, 0, 0),
  (424561, 127, 0, 0),
  (426409, 653, 0, 0),
  (428761, 31, 0, 0),
  (434281, 659, 0, 0),
  (436801, 109208, 1603933272, 37881129924),
  (436921, 661, 0, 0),
  (440521, 17, 0, 0),
  (443521, 13, 0, 0),
  (444889, 23, 0, 0),
  (452929, 673, 0, 0),
  (455449, 19, 0, 0),
  (457081, 83, 0, 0),
  (457921, 47, 0, 0),
  (458329, 677, 0, 0)]

private theorem checkBlock4_ok : checkBlock 40 10 entriesBlock4 = true := by
  decide +kernel

private def entriesBlock5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(462001, 23, 0, 0),
  (463681, 29, 0, 0),
  (466489, 683, 0, 0),
  (467041, 17, 0, 0),
  (474721, 13, 0, 0),
  (477481, 691, 0, 0),
  (480001, 37, 0, 0),
  (480649, 13, 0, 0),
  (485809, 17, 0, 0),
  (488569, 127, 0, 0),
  (491401, 701, 0, 0),
  (494209, 19, 0, 0),
  (496609, 124165, 1209048192, 57040300290188160),
  (502681, 709, 0, 0),
  (508369, 23, 0, 0),
  (516121, 61, 0, 0),
  (516961, 719, 0, 0),
  (517969, 29, 0, 0),
  (519289, 19, 0, 0),
  (521161, 130295, 3577249104, 3852046876080),
  (526969, 31, 0, 0),
  (528529, 727, 0, 0),
  (529489, 132379, 2596045634, 23367819313917442),
  (532249, 133076, 1863935998, 4166445172),
  (534361, 17, 0, 0),
  (537289, 733, 0, 0),
  (546121, 739, 0, 0),
  (547681, 136921, 24996343490, 6968221401063865210),
  (547849, 136964, 10719370090, 4146052906212105460),
  (552049, 743, 0, 0),
  (553081, 23, 0, 0)]

private theorem checkBlock5_ok : checkBlock 50 10 entriesBlock5 = true := by
  decide +kernel

private def entriesBlock6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(558721, 139683, 7110283446, 3277840668606),
  (564001, 751, 0, 0),
  (564169, 31, 0, 0),
  (573049, 757, 0, 0),
  (574921, 19, 0, 0),
  (576409, 107, 0, 0),
  (577369, 13, 0, 0),
  (579121, 761, 0, 0),
  (579769, 43, 0, 0),
  (588289, 13, 0, 0),
  (591361, 769, 0, 0),
  (597529, 773, 0, 0),
  (606841, 19, 0, 0),
  (619369, 787, 0, 0),
  (621121, 269, 0, 0),
  (627169, 156798, 4277292580, 10817272934820),
  (628849, 13, 0, 0),
  (629689, 157430, 3197804493, 24384966215185318470),
  (635209, 797, 0, 0),
  (638401, 17, 0, 0),
  (638521, 13, 0, 0),
  (643729, 160938, 4504368508, 26096333717576988),
  (644449, 13, 0, 0),
  (645649, 161415, 9474312126, 19360558674242884710)]

private theorem checkBlock6_ok : checkBlock 60 10 entriesBlock6 = true := by
  decide +kernel

private def entriesBlock7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(651121, 41, 0, 0),
  (654481, 809, 0, 0),
  (657721, 811, 0, 0),
  (662209, 509, 0, 0),
  (667489, 19, 0, 0),
  (669001, 17, 0, 0),
  (674041, 821, 0, 0),
  (677161, 17, 0, 0),
  (677329, 823, 0, 0),
  (679681, 169925, 6080426226, 21086049519450),
  (682081, 19, 0, 0),
  (683929, 827, 0, 0),
  (684121, 171031, 39001966268, 86103021061198591156),
  (684289, 171080, 3793698216, 827839146420),
  (687241, 829, 0, 0),
  (691681, 172927, 4432291848, 8611943060664),
  (695689, 173927, 6368797500, 95707674952500),
  (695809, 173956, 8083908962, 4478485564948),
  (696361, 174097, 4490161522, 7069634584192080362),
  (703609, 43, 0, 0),
  (703921, 839, 0, 0),
  (705721, 17, 0, 0),
  (707281, 29, 0, 0),
  (708481, 177122, 17935196515, 38273709363010),
  (709921, 177489, 3600090526, 11063971041249262734),
  (710161, 41, 0, 0),
  (724201, 23, 0, 0),
  (725881, 13, 0, 0),
  (727609, 853, 0, 0),
  (730921, 233, 0, 0),
  (734449, 857, 0, 0),
  (737881, 859, 0, 0)]

private theorem checkBlock7_ok : checkBlock 70 10 entriesBlock7 = true := by
  decide +kernel

private def entriesBlock8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(739201, 184807, 5059611880, 445068349195637720),
  (741049, 47, 0, 0),
  (744769, 863, 0, 0),
  (753481, 211, 0, 0),
  (753769, 179, 0, 0),
  (757969, 47, 0, 0),
  (758641, 13, 0, 0),
  (759721, 37, 0, 0),
  (765361, 167, 0, 0),
  (766441, 13, 0, 0),
  (769129, 877, 0, 0),
  (776161, 881, 0, 0),
  (779689, 883, 0, 0),
  (786241, 196564, 10303111770, 2543628874963162980),
  (786769, 887, 0, 0),
  (789889, 23, 0, 0),
  (790441, 23, 0, 0),
  (790729, 101, 0, 0),
  (797449, 19, 0, 0),
  (800209, 200057, 8426200770, 129670803649530),
  (806521, 201645, 2758301820, 4119983485140),
  (807601, 47, 0, 0),
  (808201, 29, 0, 0),
  (811801, 17, 0, 0),
  (814489, 13, 0, 0),
  (814801, 13, 0, 0),
  (822649, 907, 0, 0),
  (825841, 379, 0, 0),
  (828601, 207151, 57215175284, 97234939035225749884),
  (829921, 911, 0, 0),
  (830281, 19, 0, 0)]

private theorem checkBlock8_ok : checkBlock 80 10 entriesBlock8 = true := by
  decide +kernel

private def entriesBlock9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(834121, 521, 0, 0),
  (844561, 919, 0, 0),
  (851929, 13, 0, 0),
  (855649, 79, 0, 0),
  (859489, 47, 0, 0),
  (863041, 929, 0, 0),
  (868849, 217213, 62908432706, 42250578999639579562),
  (871249, 217815, 17251918268, 251839655612230644660),
  (877969, 937, 0, 0),
  (881521, 23, 0, 0),
  (884041, 37, 0, 0),
  (885481, 941, 0, 0),
  (889249, 23, 0, 0),
  (891529, 31, 0, 0),
  (896809, 947, 0, 0),
  (900601, 13, 0, 0),
  (902521, 225634, 13575961561, 27372286962525457754),
  (905809, 23, 0, 0),
  (906361, 23, 0, 0),
  (908209, 953, 0, 0),
  (914929, 433, 0, 0),
  (918289, 17, 0, 0),
  (922441, 13, 0, 0),
  (923521, 31, 0, 0)]

private theorem checkBlock9_ok : checkBlock 90 10 entriesBlock9 = true := by
  decide +kernel

private def entriesBlock10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(928321, 19, 0, 0),
  (928489, 17, 0, 0),
  (935089, 967, 0, 0),
  (940801, 235204, 14752010622, 3525191411677808388),
  (942841, 971, 0, 0),
  (943009, 235755, 20210826090, 23042319998468515290),
  (944329, 236094, 4772638766, 780326438241),
  (946969, 236744, 32040696115, 75103391693560),
  (947521, 173, 0, 0),
  (950401, 237604, 15054605293, 17799042434790181292),
  (954529, 977, 0, 0),
  (963769, 23, 0, 0),
  (966289, 983, 0, 0),
  (972721, 243183, 22442618912, 514437118944),
  (973729, 37, 0, 0),
  (975241, 29, 0, 0),
  (978121, 23, 0, 0),
  (981481, 245375, 12675310554, 20215936776507020250),
  (982081, 991, 0, 0),
  (982921, 439, 0, 0),
  (983761, 67, 0, 0),
  (985609, 17, 0, 0),
  (993721, 47, 0, 0),
  (994009, 997, 0, 0),
  (996361, 249093, 22563591206, 432340971098166)]

private theorem checkBlock10_ok : checkBlock 100 9 entriesBlock10 = true := by
  decide +kernel


private theorem sol_prime_le_159 {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hp159 : p ≤ 159)
    (hp24 : p % 24 = 1) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  have hcases : p = 25 ∨ p = 49 ∨ p = 73 ∨ p = 97 ∨ p = 121 ∨ p = 145 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (prime_not_mod_zero 5 hp (by decide) (by decide) (by decide))
  · exact False.elim (prime_not_mod_zero 7 hp (by decide) (by decide) (by decide))
  · exact sol_clear (n := 73) (x := 20) (y := 219) (z := 4380)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact sol_clear (n := 97) (x := 25) (y := 810) (z := 392850)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact False.elim (prime_not_mod_zero 11 hp (by decide) (by decide) (by decide))
  · exact False.elim (prime_not_mod_zero 5 hp (by decide) (by decide) (by decide))

private theorem sol_prime_band {p : ℕ} (hp : p.Prime) (hp159 : 159 < p) (hp1M : p ≤ 1000000)
    (hp24 : p % 24 = 1) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  by_cases helim : isEliminated p = true
  · exact sol_of_isEliminated hp159 hp24 helim
  · have hnelim : isEliminated p = false := Bool.eq_false_iff.mpr helim
    by_contra hno
    have hsurv : p % 9240 ∈ surv9240 := prime_gt_159_to_surv9240 hp hp159 hp24 hno
    let k := p / 9240
    let r := p % 9240
    have hpkr : 9240 * k + r = p := Nat.div_add_mod p 9240
    have hk_lt : k < 109 := by omega
    apply hno
    if hk0 : k < 10 then
      exact of_checkBlock checkBlock0_ok hp hp159 hp1M hnelim (by omega) hk0 hsurv hpkr
    else
    if hk1 : k < 20 then
      exact of_checkBlock checkBlock1_ok hp hp159 hp1M hnelim (by omega) hk1 hsurv hpkr
    else
    if hk2 : k < 30 then
      exact of_checkBlock checkBlock2_ok hp hp159 hp1M hnelim (by omega) hk2 hsurv hpkr
    else
    if hk3 : k < 40 then
      exact of_checkBlock checkBlock3_ok hp hp159 hp1M hnelim (by omega) hk3 hsurv hpkr
    else
    if hk4 : k < 50 then
      exact of_checkBlock checkBlock4_ok hp hp159 hp1M hnelim (by omega) hk4 hsurv hpkr
    else
    if hk5 : k < 60 then
      exact of_checkBlock checkBlock5_ok hp hp159 hp1M hnelim (by omega) hk5 hsurv hpkr
    else
    if hk6 : k < 70 then
      exact of_checkBlock checkBlock6_ok hp hp159 hp1M hnelim (by omega) hk6 hsurv hpkr
    else
    if hk7 : k < 80 then
      exact of_checkBlock checkBlock7_ok hp hp159 hp1M hnelim (by omega) hk7 hsurv hpkr
    else
    if hk8 : k < 90 then
      exact of_checkBlock checkBlock8_ok hp hp159 hp1M hnelim (by omega) hk8 hsurv hpkr
    else
    if hk9 : k < 100 then
      exact of_checkBlock checkBlock9_ok hp hp159 hp1M hnelim (by omega) hk9 hsurv hpkr
    else
      exact of_checkBlock checkBlock10_ok hp hp159 hp1M hnelim (by omega) hk_lt hsurv hpkr

theorem h1_main :
    ∀ n : ℕ, 2 < n → n ≤ 1000000 → n % 24 = 1 →
      ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  intro n hn hn1M hn24
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨t, hnt⟩ := Nat.minFac_dvd n
  have ht : 0 < t := by
    by_contra h0
    rw [Nat.le_zero.mp (not_lt.mp h0), mul_zero] at hnt
    omega
  have hp_le : p ≤ n := Nat.minFac_le (by omega)
  have hp_not2 : p % 2 ≠ 0 := by
    intro h2d
    have : 2 ∣ n := dvd_trans (Nat.dvd_of_mod_eq_zero h2d) ⟨t, hnt⟩
    omega
  have hp_not3 : p % 3 ≠ 0 := by
    intro h3d
    have : 3 ∣ n := dvd_trans (Nat.dvd_of_mod_eq_zero h3d) ⟨t, hnt⟩
    omega
  have hp_gt2 : 2 < p := by have := hp.two_le; omega
  suffices hsol_p : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z from
    hnt ▸ sol_mul ht hsol_p
  rcases (by omega : p % 4 = 3 ∨ p % 3 = 2 ∨ p % 8 = 5 ∨ p % 24 = 1) with
    h4 | h3 | h8 | hp24
  · exact sol_factor (by omega) (dvd_refl p) h4
  · exact sol_mod3_two hp_gt2 h3
  · exact sol_mod8_five hp_gt2 h8
  · rcases le_or_gt p 159 with hle | hgt
    · exact sol_prime_le_159 hp hp_gt2 hle hp24
    · exact sol_prime_band hp hgt (hp_le.trans hn1M) hp24

end OMA.Erdos242H1Proof

theorem OMA.solution : OMA.R_Erdos242_erdos_242_R2_H2_R2.H1 :=
  OMA.Erdos242H1Proof.h1_main
