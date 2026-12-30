import OMAReductions.R_wp_existence_of_perfect_cuboids_and_associated_cuboid_conjectures_R1

/-!
Two nested right triangles prescribe the bottom face and the space diagonal.
The remaining two face norms are tested by their product and their gcd.
The reverse construction below recovers integral parameters from any solution,
without a primitive-edge or parity assumption.
-/

namespace OMA.R_wp_existence_of_perfect_cuboids_and_associated_cuboid_conjectures_R1_H2_R1

open OMA.S_wp_existence_of_perfect_cuboids_and_associated_cuboid_conjectures

private theorem triple {u v : ℕ} (h : v < u) :
    (u ^ 2 - v ^ 2) ^ 2 + (2 * u * v) ^ 2 = (u ^ 2 + v ^ 2) ^ 2 := by
  have he : (u ^ 2 - v ^ 2) + v ^ 2 = u ^ 2 :=
    Nat.sub_add_cancel (Nat.pow_le_pow_left h.le 2)
  nlinarith only [congrArg (fun t : ℕ => t * t) he,
    congrArg (fun t : ℕ => t * v ^ 2) he]

private theorem leg_pos {u v : ℕ} (h : v < u) : 0 < (u ^ 2 - v ^ 2) :=
  Nat.sub_pos_of_lt (Nat.pow_lt_pow_left h (by decide))

private theorem gcd_square {m n : ℕ} (hm : 0 < m) (h₁ : IsSquare m) (h₂ : IsSquare n) :
    IsSquare (Nat.gcd m n) := by
  obtain ⟨x, rfl⟩ := h₁
  obtain ⟨y, rfl⟩ := h₂
  have hx : 0 < x := Nat.pos_of_mul_pos_left hm
  have hd := Nat.gcd_pos_of_pos_left y hx
  let d := x.gcd y
  let i := x / d
  let j := y / d
  have hxi : d * i = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
  have hyj : d * j = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
  have hc : Nat.gcd (i ^ 2) (j ^ 2) = 1 :=
    (Nat.coprime_div_gcd_div_gcd hd).pow 2 2
  refine ⟨d, ?_⟩
  calc
    Nat.gcd (x * x) (y * y) = Nat.gcd (d ^ 2 * i ^ 2) (d ^ 2 * j ^ 2) := by
      rw [← mul_pow, ← mul_pow, hxi, hyj, sq, sq]
    _ = d * d := by rw [Nat.gcd_mul_left, hc, mul_one, sq]

/-- For a triangle with legs x,y and hypotenuse z, parameters z+x,y
recover all three lengths with the same scale factor. -/
private theorem recover {x y z : ℕ} (hx : 0 < x) (h : x ^ 2 + y ^ 2 = z ^ 2) :
    y < z + x ∧ ((z + x) ^ 2 - y ^ 2) = 2 * (z + x) * x ∧
    ((z + x) ^ 2 + y ^ 2) = 2 * (z + x) * z := by
  have hyz : y ≤ z := by nlinarith
  refine ⟨by omega, ?_, ?_⟩
  · apply Nat.sub_eq_of_eq_add
    nlinarith
  · nlinarith

/-- At each prime the smaller valuation and the sum of the valuations
determine the parity of both valuations. -/
def H1 : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → IsSquare (m * n) → IsSquare (Nat.gcd m n) →
    IsSquare m ∧ IsSquare n

/-- The outer triangle has legs proportional to the bottom diagonal and height.
The inner triangle divides the bottom diagonal into its two edge components. -/
def H2 : Prop :=
  ∃ u v r s : ℕ, 0 < v ∧ v < u ∧ 0 < s ∧ s < r ∧
    let a := (2 * u * v) * (r ^ 2 - s ^ 2)
    let b := (2 * u * v) * (2 * r * s)
    let c := (u ^ 2 - v ^ 2) * (r ^ 2 + s ^ 2)
    let m := a ^ 2 + c ^ 2
    let n := b ^ 2 + c ^ 2
    IsSquare (m * n) ∧ IsSquare (Nat.gcd m n)

/-- Every integral solution lies in the parameter search after a common scaling. -/
theorem parameters_of_cuboid {a b c : ℕ} (h : IsPerfectCuboid a b c) : H2 := by
  obtain ⟨ha, hb, hc, ⟨d, hd⟩, hac, hbc, ⟨e, he⟩⟩ := h
  rw [← sq] at hd he
  have hdpos : 0 < d := by nlinarith
  have he' : c ^ 2 + d ^ 2 = e ^ 2 := by rw [← hd, add_comm, he]
  obtain ⟨hu, hlu, _⟩ := recover hc he'
  obtain ⟨hr, hlr, hhr⟩ := recover ha hd
  let k := 2 * (e + c) * d * (2 * (d + a))
  have hk : 0 < k := by unfold k; positivity
  have left : (2 * (e + c) * d) * ((d + a) ^ 2 - b ^ 2) = k * a := by
    rw [hlr]
    unfold k
    ring
  have right : (2 * (e + c) * d) * (2 * (d + a) * b) = k * b := by
    unfold k
    ring
  have height : ((e + c) ^ 2 - d ^ 2) * ((d + a) ^ 2 + b ^ 2) = k * c := by
    rw [hlu, hhr]
    unfold k
    ring
  have scale (t : ℕ) (ht : IsSquare (t ^ 2 + c ^ 2)) :
      IsSquare ((k * t) ^ 2 + (k * c) ^ 2) := by
    obtain ⟨w, hw⟩ := ht
    rw [mul_pow k t, mul_pow k c, ← mul_add, hw]
    exact ⟨k * w, by ring⟩
  refine ⟨e + c, d, d + a, b, hdpos, hu, hb, hr, ?_⟩
  dsimp only
  rw [left, right, height]
  exact ⟨(scale a hac).mul (scale b hbc), gcd_square (by positivity) (scale a hac) (scale b hbc)⟩

theorem main : H1 → H2 → OMA.R_wp_existence_of_perfect_cuboids_and_associated_cuboid_conjectures_R1.H2 := by
  rintro test ⟨u, v, r, s, hv, hu, hs, hr, hp, hg⟩
  have hu0 := hv.trans hu
  have hr0 := hs.trans hr
  have hx : 0 < (2 * u * v) := by positivity
  have hy : 0 < (2 * r * s) := by positivity
  have hz : 0 < (r ^ 2 + s ^ 2) := by positivity
  let a := (2 * u * v) * (r ^ 2 - s ^ 2)
  let b := (2 * u * v) * (2 * r * s)
  let c := (u ^ 2 - v ^ 2) * (r ^ 2 + s ^ 2)
  have ha : 0 < a := Nat.mul_pos hx (leg_pos hr)
  have hb : 0 < b := Nat.mul_pos hx hy
  have hc : 0 < c := Nat.mul_pos (leg_pos hu) hz
  obtain ⟨hac, hbc⟩ := test (a ^ 2 + c ^ 2) (b ^ 2 + c ^ 2)
    (by positivity) (by positivity) hp hg
  have base : a ^ 2 + b ^ 2 = ((2 * u * v) * (r ^ 2 + s ^ 2)) ^ 2 := by
    unfold a b
    rw [mul_pow (2 * u * v) (r ^ 2 - s ^ 2), mul_pow (2 * u * v) (2 * r * s),
      ← mul_add, triple hr, mul_pow (2 * u * v) (r ^ 2 + s ^ 2)]
  apply OMA.R_wp_existence_of_perfect_cuboids_and_associated_cuboid_conjectures_R1.height_from_cuboid (a := a) (b := b) (c := c)
  refine ⟨ha, hb, hc, ⟨(2 * u * v) * (r ^ 2 + s ^ 2), by rw [base, sq]⟩, hac, hbc,
    ⟨(u ^ 2 + v ^ 2) * (r ^ 2 + s ^ 2), ?_⟩⟩
  rw [base]
  unfold c
  rw [mul_pow (2 * u * v) (r ^ 2 + s ^ 2), mul_pow (u ^ 2 - v ^ 2) (r ^ 2 + s ^ 2),
    ← add_mul, add_comm ((2 * u * v) ^ 2), triple hu,
    ← sq, mul_pow]

end OMA.R_wp_existence_of_perfect_cuboids_and_associated_cuboid_conjectures_R1_H2_R1
