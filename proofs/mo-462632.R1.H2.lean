import OMAReductions.R_mo_462632_R1

open OMA.S_mo_462632

namespace TwistDescent

noncomputable section

private lemma integral_square {a : ℤ} {x : ℚ} (h : x ^ 2 = a) :
    ∃ z : ℤ, z ^ 2 = a := by
  have hs : IsSquare (a : ℚ) := ⟨x, by rw [← h, sq]⟩
  obtain ⟨z, hz⟩ := Rat.isSquare_intCast_iff.mp hs
  exact ⟨z, by rw [sq, ← hz]⟩

private lemma reduced_positive {x : ℚ} (h : 0 < x) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m.Coprime n ∧ x = (m : ℚ) / n := by
  have hm : (x.num.natAbs : ℤ) = x.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr h.le)
  have he : x = (x.num.natAbs : ℚ) / x.den := by
    rw [← Int.cast_natCast, hm, Rat.num_div_den]
  refine ⟨x.num.natAbs, x.den, Nat.pos_of_ne_zero ?_, x.den_pos, x.reduced, he⟩
  intro hn
  rw [hn, Nat.cast_zero, zero_div] at he
  exact h.ne' he

-- For x = m/n, the squarefree part of mn divides the constant coefficient.
private lemma support_aux {m n c e d z : ℤ} (hc : IsCoprime m n)
    (hd : Squarefree d) (hmn : d ∣ m * n)
    (hz : z ^ 2 = d * (m ^ 2 + c * m * n + e * n ^ 2)) : d ∣ e := by
  have hz' : d ∣ z := hd.isRadical 2 z (by rw [hz]; exact dvd_mul_right _ _)
  obtain ⟨w, hw⟩ := hz'
  have hf : d ∣ m ^ 2 + c * m * n + e * n ^ 2 := by
    refine ⟨w ^ 2, mul_left_cancel₀ hd.ne_zero ?_⟩
    rw [← hz, hw]
    ring
  have hdn : IsCoprime d n := by
    refine IsCoprime.of_isCoprime_of_dvd_left ?_ hf
    obtain ⟨a, b, h⟩ := (show IsCoprime (m ^ 2) n from hc.pow_left)
    exact ⟨a, b - a * (c * m + e * n), by linear_combination h⟩
  have hm := hdn.dvd_of_dvd_mul_right hmn
  apply (show IsCoprime d (n ^ 2) from hdn.pow_right).dvd_of_dvd_mul_right
  have h1 : d ∣ m ^ 2 + c * m * n :=
    dvd_add (dvd_pow hm (by decide : 2 ≠ 0)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hm _) _)
  exact (dvd_add_right h1).mp hf

private def Class (x d : ℚ) : Prop := ∃ t : ℚ, 0 < t ∧ x = d * t ^ 2

set_option maxHeartbeats 800000 in
private lemma support {p : ℕ} (hp : p.Prime) {x y : ℚ} {c e : ℤ}
    (hx : 0 < x) (hy : y ^ 2 = x * (x ^ 2 + c * x + e))
    (he : e ∣ (3 * (p : ℤ)) ^ 3) :
    Class x 1 ∨ Class x 3 ∨ Class x p ∨ Class x (3 * (p : ℚ)) := by
  obtain ⟨m, n, hm, hn, hmn, hfrac⟩ := reduced_positive hx
  obtain ⟨d, b, _, hb, heq, hs⟩ := Nat.sq_mul_squarefree_of_pos (Nat.mul_pos hm hn)
  have hn' : (n : ℚ) ≠ 0 := by positivity
  have hb' : (b : ℚ) ≠ 0 := by positivity
  have hq : (b : ℚ) ^ 2 * d = (m : ℚ) * n := by exact_mod_cast heq
  have yz : (y * (n : ℚ) ^ 2 / b) ^ 2 =
      ((↑d * ((m : ℤ) ^ 2 + c * m * n + e * (n : ℤ) ^ 2) : ℤ) : ℚ) := by
    push_cast
    rw [div_pow, mul_pow, hy, hfrac, div_eq_iff (pow_ne_zero 2 hb')]
    calc
      _ = (m : ℚ) * n * ((m : ℚ) ^ 2 + c * (m : ℚ) * n + e * (n : ℚ) ^ 2) := by
        field_simp
        <;> ring
      _ = _ := by rw [← hq]; ring
  obtain ⟨z, hz⟩ := integral_square yz
  have hs' := Int.squarefree_natCast.mpr hs
  have hmnd : (d : ℤ) ∣ (m : ℤ) * n := by
    exact_mod_cast (show d ∣ m * n by rw [← heq]; exact dvd_mul_left _ _)
  have hd3 : (d : ℤ) ∣ 3 * (p : ℤ) :=
    hs'.isRadical 3 _ ((support_aux hmn.isCoprime hs' hmnd hz).trans he)
  have hdiv : d ∣ 3 * p := by exact_mod_cast hd3
  have hcl : Class x d := by
    refine ⟨b / (n : ℚ), by positivity, ?_⟩
    rw [hfrac, div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 2 hn')]
    calc
      _ = (m : ℚ) * n := by field_simp <;> ring
      _ = _ := by rw [← hq, mul_comm]
  obtain ⟨i, j, hi, hj, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv
  rcases (Nat.dvd_prime Nat.prime_three).mp hi with rfl | rfl <;>
    rcases (Nat.dvd_prime hp).mp hj with rfl | rfl
  · exact Or.inl (by simpa using hcl)
  · exact Or.inr (Or.inr (Or.inl (by simpa using hcl)))
  · exact Or.inr (Or.inl (by simpa using hcl))
  · exact Or.inr (Or.inr (Or.inr (by simpa using hcl)))

set_option maxHeartbeats 800000 in
private lemma cover {x y : ℚ} {d c f : ℤ} (hx : 0 < x) (hc : Class x d)
    (hy : y ^ 2 = x * (x ^ 2 + c * x + (d : ℚ) * f)) :
    ∃ u v z : ℤ, IsCoprime u v ∧ 0 < u ∧ 0 < v ∧
      z ^ 2 = d * u ^ 4 + c * u ^ 2 * v ^ 2 + f * v ^ 4 := by
  obtain ⟨t, ht, hxt⟩ := hc
  obtain ⟨m, n, hm, hn, hmn, he⟩ := reduced_positive ht
  have hd : (d : ℚ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hxt
    exact hx.ne' hxt
  have hm' : (m : ℚ) ≠ 0 := by positivity
  have hn' : (n : ℚ) ≠ 0 := by positivity
  have h : (y * (n : ℚ) ^ 3 / (d * (m : ℚ))) ^ 2 =
      ((d * (m : ℤ) ^ 4 + c * (m : ℤ) ^ 2 * (n : ℤ) ^ 2 + f * (n : ℤ) ^ 4 : ℤ) : ℚ) := by
    push_cast
    rw [div_pow, mul_pow, hy, hxt, he]
    field_simp
    <;> ring
  obtain ⟨z, hz⟩ := integral_square h
  exact ⟨m, n, z, hmn.isCoprime, by positivity, by positivity, hz⟩

private lemma cast_one {p m : ℕ} (hp : p % m = 1) : (p : ZMod m) = 1 := by
  rw [← ZMod.natCast_mod p m, hp, Nat.cast_one]

private lemma coprime_mod {u v : ℤ} (h : IsCoprime u v) {q : ℕ} [NeZero q]
    [Nontrivial (ZMod q)] (hu : (u : ZMod q) = 0) : (v : ZMod q) ≠ 0 := by
  intro hv
  obtain ⟨a, b, hab⟩ := h
  have he := congrArg (fun z : ℤ => (z : ZMod q)) hab
  push_cast at he
  simp [hu, hv] at he

private lemma cubic_residue {q : ℕ} [Fact q.Prime] (a b : ZMod q)
    (h : a ^ 2 + a * b + b ^ 2 = 0) (hb : b ≠ 0) (h3 : (3 : ZMod q) ≠ 0) :
    (q : ZMod 3) = 1 := by
  let z := a / b
  have he : z ^ 2 + z + 1 = 0 := by
    dsimp [z]
    field_simp
    <;> linear_combination h
  have hz1 : z ≠ 1 := by
    intro hz
    rw [hz] at he
    apply h3
    linear_combination he
  have hz3 : z ^ 3 = 1 := by linear_combination (z - 1) * he
  have hzq : z ^ (q % 3) = z := by
    calc
      _ = z ^ (q % 3 + 3 * (q / 3)) := by rw [pow_add, pow_mul, hz3, one_pow, mul_one]
      _ = z := by rw [Nat.mod_add_div]; exact ZMod.pow_card z
  apply cast_one
  rcases (show q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 by omega) with h0 | h1 | h2
  · rw [h0, pow_zero] at hzq
    exact (hz1 hzq.symm).elim
  · exact h1
  · rw [h2] at hzq
    have hz : z = 1 := by
      calc
        z = z ^ 2 := hzq.symm
        _ = z ^ 3 := by linear_combination -z * hzq
        _ = 1 := hz3
    exact (hz1 hz).elim

private lemma product_one (s : List ℕ) (h : ∀ q ∈ s, (q : ZMod 3) = 1) :
    (s.prod : ZMod 3) = 1 := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.prod_cons, Nat.cast_mul, h a (by simp), one_mul]
    exact ih fun q hq => h q (by simp [hq])

-- Each prime factor of the positive square root is 1 modulo 3.
private lemma quartic_sign {p : ℕ} {U V n : ℤ}
    (hc : IsCoprime U V) (h3 : IsCoprime U 3) (hn : 0 < n)
    (he : U ^ 4 + 3 * U ^ 2 * V ^ 2 + 9 * V ^ 4 = p * n ^ 2) :
    (n : ZMod 3) = 1 := by
  have hpos : 0 < n.natAbs := Int.natAbs_pos.mpr hn.ne'
  have hh : (n.natAbs : ZMod 3) = 1 := by
    rw [← Nat.prod_primeFactorsList hpos.ne']
    apply product_one
    intro q hq
    have hprime := Nat.prime_of_mem_primeFactorsList hq
    letI : Fact q.Prime := ⟨hprime⟩
    have hqn : (n : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd n q).mpr
      (Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactorsList hq))
    have h := congrArg (fun t : ℤ => (t : ZMod q)) he
    push_cast at h
    rw [hqn] at h
    have hv : (V : ZMod q) ≠ 0 := by
      intro heV
      have hu := coprime_mod hc.symm heV
      apply pow_ne_zero 4 hu
      simpa [heV] using h
    have hq3 : (3 : ZMod q) ≠ 0 := by
      intro he3
      have hu := coprime_mod (q := q) h3.symm (by push_cast; exact he3)
      apply pow_ne_zero 4 hu
      rw [show (9 : ZMod q) = 3 ^ 2 by ring, he3] at h
      simpa using h
    refine cubic_residue ((U : ZMod q) ^ 2) (3 * (V : ZMod q) ^ 2) ?_
      (mul_ne_zero hq3 (pow_ne_zero 2 hv)) hq3
    linear_combination h
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg hn.le] at hh
  exact hh

set_option maxHeartbeats 1000000 in
private lemma quartic_odd {p : ℕ} (hp : p % 24 = 1) {U V n : ℤ}
    (hc : IsCoprime U V) (he : U ^ 4 + 3 * U ^ 2 * V ^ 2 + 9 * V ^ 4 = p * n ^ 2) :
    ¬(2 : ℤ) ∣ U ^ 2 - 3 * V ^ 2 := by
  intro hh
  have h := congrArg (fun t : ℤ => (t : ZMod 8)) he
  push_cast at h
  rw [cast_one (show p % 8 = 1 by omega), one_mul] at h
  have h0 : (4 : ZMod 8) * ((U : ZMod 8) ^ 2 - 3 * (V : ZMod 8) ^ 2) = 0 := by
    have h8 : (8 : ℤ) ∣ 4 * (U ^ 2 - 3 * V ^ 2) := by omega
    have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr h8
    push_cast at hcast
    exact hcast
  have table : ∀ a b c : ZMod 8,
      a ^ 4 + 3 * a ^ 2 * b ^ 2 + 9 * b ^ 4 = c ^ 2 →
      4 * (a ^ 2 - 3 * b ^ 2) = 0 → 4 * a = 0 ∧ 4 * b = 0 := by decide
  obtain ⟨ha, hb⟩ := table _ _ _ h h0
  have even_of (x : ℤ) (hx : (4 : ZMod 8) * (x : ZMod 8) = 0) : (2 : ℤ) ∣ x := by
    have h8 : (8 : ℤ) ∣ 4 * x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
      (by push_cast; exact hx)
    omega
  exact Int.prime_two.not_isUnit (hc.isUnit_of_dvd' (even_of _ ha) (even_of _ hb))

private lemma primitive_norm {U V : ℤ} (hc : IsCoprime U V) (h3 : IsCoprime U 3) :
    IsCoprime (U ^ 2 - 3 * V ^ 2) (3 * U * V) := by
  refine IsCoprime.mul_right (IsCoprime.mul_right ?_ ?_) ?_
  · obtain ⟨a, b, h⟩ := (show IsCoprime (U ^ 2) 3 from h3.pow_left)
    exact ⟨a, b + a * V ^ 2, by linear_combination h⟩
  · obtain ⟨a, b, h⟩ := (show IsCoprime (3 * V ^ 2) U from h3.symm.mul_left hc.symm.pow_left)
    exact ⟨-a, b + a * U, by linear_combination h⟩
  · obtain ⟨a, b, h⟩ := (show IsCoprime (U ^ 2) V from hc.pow_left)
    exact ⟨a, b + 3 * a * V, by linear_combination h⟩

private lemma triple_mod_three {r s n : ℤ} (hc : IsCoprime r s)
    (he : r ^ 2 + s ^ 2 = n ^ 2) (hr : ¬(2 : ℤ) ∣ r)
    (hn : 0 < n) (hn3 : (n : ZMod 3) = 1) : (3 : ℤ) ∣ s := by
  have ht : PythagoreanTriple r s n := by simpa [PythagoreanTriple, sq] using he
  obtain ⟨a, b, _, hs, hz, _⟩ :=
    ht.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.mp hc) (by omega) hn
  rw [hz] at hn3
  push_cast at hn3
  have table : ∀ i j : ZMod 3, i ^ 2 + j ^ 2 = 1 → 2 * i * j = 0 := by decide
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd s 3).mp
  rw [hs]
  push_cast
  exact table _ _ hn3

set_option maxHeartbeats 600000 in
private lemma remove_factor {p u w A B n : ℤ} (hp : Prime p) (hu : ¬p ∣ u)
    (he : p = u ^ 2 + w ^ 2) (hw : Even w) (hd : p ∣ B * u - A * w)
    (hnorm : A ^ 2 + B ^ 2 = p * n ^ 2) (hc : IsCoprime A B)
    (ha : ¬(2 : ℤ) ∣ A) (hb : (3 : ℤ) ∣ B)
    (hn : 0 < n) (hn3 : (n : ZMod 3) = 1) : (3 : ℤ) ∣ w := by
  obtain ⟨s, hs⟩ := hd
  have hd' : p ∣ A * u + B * w := by
    apply (hp.coprime_iff_not_dvd.mpr hu).dvd_of_dvd_mul_left
    exact ⟨A + w * s, by linear_combination w * hs - A * he⟩
  obtain ⟨r, hr⟩ := hd'
  have hA : A = u * r - w * s := by
    apply mul_left_cancel₀ hp.ne_zero
    linear_combination A * he + u * hr - w * hs
  have hB : B = w * r + u * s := by
    apply mul_left_cancel₀ hp.ne_zero
    linear_combination B * he + w * hr + u * hs
  have ht : r ^ 2 + s ^ 2 = n ^ 2 := by
    apply mul_left_cancel₀ hp.ne_zero
    rw [hA, hB] at hnorm
    linear_combination hnorm + (r ^ 2 + s ^ 2) * he
  have hrs : IsCoprime r s := by
    obtain ⟨a, b, h⟩ := hc
    rw [hA, hB] at h
    exact ⟨a * u + b * w, b * u - a * w, by linear_combination h⟩
  have hodd : ¬(2 : ℤ) ∣ r := by
    intro h
    apply ha
    rw [hA]
    exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left (even_iff_two_dvd.mp hw) _)
  have h3 := triple_mod_three hrs ht hodd hn hn3
  rw [hB] at hb
  have hwr := (dvd_add_left (dvd_mul_of_dvd_right h3 u)).mp hb
  exact (Int.prime_three.dvd_mul.mp hwr).resolve_right fun h =>
    Int.prime_three.not_isUnit (hrs.isUnit_of_dvd' h h3)

private lemma factor_norm {p : ℕ} (hp : p.Prime) {A B n : ℤ}
    (hnorm : A ^ 2 + B ^ 2 = p * n ^ 2) (hc : IsCoprime A B)
    (ha : ¬(2 : ℤ) ∣ A) (hb : (3 : ℤ) ∣ B) (hn : 0 < n) (hn3 : (n : ZMod 3) = 1)
    {u v : ℤ} (he : (p : ℤ) = u ^ 2 + v ^ 2) (hv : Even v) : (3 : ℤ) ∣ v := by
  have pp := Nat.prime_iff_prime_int.mp hp
  have hu : ¬(p : ℤ) ∣ u := by
    intro h
    have hv' : (p : ℤ) ∣ v := by
      apply pp.dvd_of_dvd_pow (n := 2)
      exact (dvd_add_right (dvd_pow h (by decide : 2 ≠ 0))).mp ⟨1, by rw [← he, mul_one]⟩
    have hh : (p : ℤ) ^ 2 ∣ p := by
      calc
        (p : ℤ) ^ 2 ∣ u ^ 2 + v ^ 2 := dvd_add (pow_dvd_pow_of_dvd h _) (pow_dvd_pow_of_dvd hv' _)
        _ = p := he.symm
    exact pp.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_left pp.ne_zero).mp
      (show (p : ℤ) * p ∣ (p : ℤ) * 1 by simpa [sq] using hh)))
  have hd : (p : ℤ) ∣ (B * u - A * v) * (B * u + A * v) :=
    ⟨u ^ 2 * n ^ 2 - A ^ 2, by linear_combination u ^ 2 * hnorm + A ^ 2 * he⟩
  rcases pp.dvd_mul.mp hd with h | h
  · exact remove_factor pp hu he hv h hnorm hc ha hb hn hn3
  · have h' : (3 : ℤ) ∣ -v := remove_factor pp hu
      (show (p : ℤ) = u ^ 2 + (-v) ^ 2 by simpa using he) hv.neg
      (by simpa using h) hnorm hc ha hb hn hn3
    simpa using h'

private lemma normalized {p : ℕ} (hp : p.Prime) (hp24 : p % 24 = 1)
    {U V n u v : ℤ} (hc : IsCoprime U V) (hu : ¬(3 : ℤ) ∣ U) (hn : 0 < n)
    (he : U ^ 4 + 3 * U ^ 2 * V ^ 2 + 9 * V ^ 4 = p * n ^ 2)
    (hrep : (p : ℤ) = u ^ 2 + v ^ 2) (hv : Even v) : (3 : ℤ) ∣ v := by
  have h3 := (Int.prime_three.coprime_iff_not_dvd.mpr hu).symm
  exact factor_norm (A := U ^ 2 - 3 * V ^ 2) (B := 3 * U * V) (n := n) hp
    (by linear_combination he) (primitive_norm hc h3)
    (quartic_odd hp24 hc he) (by exact ⟨U * V, by ring⟩) hn
    (quartic_sign hc h3 hn he) hrep hv

private lemma quartic {p : ℕ} (hp : p.Prime) (hp24 : p % 24 = 1)
    {U V n u v : ℤ} (hc : IsCoprime U V) (hn : 0 < n)
    (he : U ^ 4 + 3 * U ^ 2 * V ^ 2 + 9 * V ^ 4 = p * n ^ 2)
    (hrep : (p : ℤ) = u ^ 2 + v ^ 2) (hv : Even v) : (3 : ℤ) ∣ v := by
  by_cases h3 : (3 : ℤ) ∣ U
  · have hV : ¬(3 : ℤ) ∣ V := fun h => Int.prime_three.not_isUnit (hc.isUnit_of_dvd' h3 h)
    obtain ⟨w, hw⟩ := h3
    rw [hw] at he hc
    have hpn : (3 : ℤ) ∣ (p : ℤ) * n ^ 2 := by
      rw [← he]
      exact ⟨27 * w ^ 4 + 9 * w ^ 2 * V ^ 2 + 3 * V ^ 4, by ring⟩
    have hnp : ¬(3 : ℤ) ∣ (p : ℤ) := by omega
    obtain ⟨m, hm⟩ := Int.prime_three.dvd_of_dvd_pow
      ((Int.prime_three.dvd_mul.mp hpn).resolve_left hnp)
    rw [hm] at he
    refine normalized hp hp24 hc.of_mul_left_right.symm hV (show 0 < m by omega) ?_ hrep hv
    apply mul_left_cancel₀ (by decide : (9 : ℤ) ≠ 0)
    linear_combination he
  · exact normalized hp hp24 hc h3 hn he hrep hv

private lemma class_p {p : ℕ} (hp : p.Prime) (hp24 : p % 24 = 1)
    {x y : ℚ} (hx : 0 < x) (hcl : Class x p)
    (hy : y ^ 2 = x * (x ^ 2 + 3 * (p : ℚ) * x + (3 * (p : ℚ)) ^ 2))
    {u v : ℤ} (hrep : (p : ℤ) = u ^ 2 + v ^ 2) (hv : Even v) : (3 : ℤ) ∣ v := by
  obtain ⟨U, V, Z, hc, hU, hV, hz⟩ := cover (y := y) (d := p)
    (c := 3 * (p : ℤ)) (f := 9 * (p : ℤ)) hx
    (by simpa using hcl) (by push_cast; linear_combination hy)
  have pp := Nat.prime_iff_prime_int.mp hp
  have hz' : Z ^ 2 = p * (U ^ 4 + 3 * U ^ 2 * V ^ 2 + 9 * V ^ 4) := by
    linear_combination hz
  obtain ⟨k, hk⟩ := pp.dvd_of_dvd_pow (show (p : ℤ) ∣ Z ^ 2 by rw [hz']; exact dvd_mul_right _ _)
  have he : U ^ 4 + 3 * U ^ 2 * V ^ 2 + 9 * V ^ 4 = p * k ^ 2 := by
    rw [hk] at hz'
    apply mul_left_cancel₀ pp.ne_zero
    linear_combination -hz'
  have hk0 : k ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0), mul_zero] at he
    exact (show 0 < U ^ 4 + 3 * U ^ 2 * V ^ 2 + 9 * V ^ 4 by positivity).ne' he
  exact quartic hp hp24 hc (abs_pos.mpr hk0) (by rwa [sq_abs]) hrep hv

set_option maxHeartbeats 600000 in
private lemma partner_exclusion {p : ℕ} (hp3 : p % 3 = 1) {d e : ℤ}
    (hd : (d : ZMod 3) = 1) (he : (e : ZMod 3) = 1)
    {U V Z : ℤ} (hc : IsCoprime U V)
    (hz : Z ^ 2 = 3 * d * U ^ 4 + -6 * (p : ℤ) * U ^ 2 * V ^ 2 + -9 * e * V ^ 4) :
    False := by
  have h3 : (3 : ℤ) ∣ Z ^ 2 := by
    rw [hz]
    exact ⟨d * U ^ 4 - 2 * (p : ℤ) * U ^ 2 * V ^ 2 - 3 * e * V ^ 4, by ring⟩
  obtain ⟨k, hk⟩ := Int.prime_three.dvd_of_dvd_pow h3
  rw [hk] at hz
  have h1 : 3 * k ^ 2 = d * U ^ 4 - 2 * (p : ℤ) * U ^ 2 * V ^ 2 - 3 * e * V ^ 4 := by
    apply mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0)
    linear_combination hz
  have hm := congrArg (fun t : ℤ => (t : ZMod 3)) h1
  push_cast at hm
  rw [hd, he, cast_one hp3] at hm
  have table : ∀ a b c : ZMod 3,
      3 * c ^ 2 = 1 * a ^ 4 - 2 * 1 * a ^ 2 * b ^ 2 - 3 * 1 * b ^ 4 → a = 0 := by decide
  have hu := table _ _ _ hm
  have hv := coprime_mod hc hu
  obtain ⟨w, hw⟩ : (3 : ℤ) ∣ U := (ZMod.intCast_zmod_eq_zero_iff_dvd U 3).mp hu
  rw [hw] at hz
  have h2 : k ^ 2 = 27 * d * w ^ 4 - 6 * (p : ℤ) * w ^ 2 * V ^ 2 - e * V ^ 4 := by
    apply mul_left_cancel₀ (by decide : (9 : ℤ) ≠ 0)
    linear_combination hz
  have hm' := congrArg (fun t : ℤ => (t : ZMod 3)) h2
  push_cast at hm'
  rw [hd, he, cast_one hp3] at hm'
  have table' : ∀ a b c : ZMod 3,
      c ^ 2 = 27 * 1 * a ^ 4 - 6 * 1 * a ^ 2 * b ^ 2 - 1 * b ^ 4 → b = 0 := by decide
  exact hv (table' _ _ _ hm')

private lemma partner_class {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    {x y : ℚ} (hx : 0 < x)
    (hy : y ^ 2 = x * (x ^ 2 - 6 * (p : ℚ) * x - 27 * (p : ℚ) ^ 2)) :
    Class x 1 ∨ Class x p := by
  have exc (d e : ℤ) (hd : (d : ZMod 3) = 1) (he : (e : ZMod 3) = 1)
      (hde : d * e = (p : ℤ) ^ 2) (h : Class x (3 * (d : ℚ))) : False := by
    obtain ⟨U, V, Z, hc, _, _, hz⟩ :=
      cover (y := y) (d := 3 * d) (c := -6 * (p : ℤ)) (f := -9 * e) hx (by push_cast; exact h) (by
        push_cast
        have hh : (d : ℚ) * e = (p : ℚ) ^ 2 := by exact_mod_cast hde
        linear_combination hy + 27 * x * hh)
    exact partner_exclusion hp3 hd he hc hz
  have h := support hp (y := y) (c := -6 * (p : ℤ)) (e := -27 * (p : ℤ) ^ 2) hx
    (by push_cast; linear_combination hy) ⟨-(p : ℤ), by ring⟩
  rcases h with h | h | h | h
  · exact .inl h
  · exact (exc 1 ((p : ℤ) ^ 2) (by simp) (by push_cast; rw [cast_one hp3, one_pow])
      (one_mul _) (by simpa using h)).elim
  · exact .inr h
  · exact (exc p p (by push_cast; exact cast_one hp3) (by push_cast; exact cast_one hp3)
      (sq _).symm (by simpa using h)).elim

open WeierstrassCurve WeierstrassCurve.Affine

private abbrev E (p : ℕ) := (twist p).Point

variable {p : ℕ}

private lemma posQ (hp : p.Prime) : 0 < (p : ℚ) := by exact_mod_cast hp.pos

private lemma elliptic (hp : p.Prime) : (twist p).IsElliptic := by
  have hd : (twist p).Δ = -34992 * (p : ℚ) ^ 6 := by
    simp only [Δ, b₂, b₄, b₆, b₈, twist]
    ring
  have hp' := posQ hp
  exact ⟨isUnit_iff_ne_zero.mpr (by rw [hd]; exact mul_ne_zero (by norm_num) (by positivity))⟩

private lemma equation {x y : ℚ} (h : (twist p).Nonsingular x y) :
    y ^ 2 = x ^ 3 + 6 * (p : ℚ) ^ 2 * x + -7 * (p : ℚ) ^ 3 := by
  simpa [twist, equation_iff] using h.1

private lemma shifted {x y : ℚ} (h : (twist p).Nonsingular x y) :
    y ^ 2 = (x - p) * ((x - p) ^ 2 + 3 * (p : ℚ) * (x - p) + (3 * (p : ℚ)) ^ 2) := by
  linear_combination equation h

private lemma point_of_shift (hp : p.Prime) {z y : ℚ}
    (h : y ^ 2 = z * (z ^ 2 + 3 * (p : ℚ) * z + (3 * (p : ℚ)) ^ 2)) :
    (twist p).Nonsingular (z + p) y := by
  letI := elliptic hp
  apply equation_iff_nonsingular.mp
  rw [equation_iff]
  simp only [twist]
  linear_combination h

private lemma rootNS (hp : p.Prime) : (twist p).Nonsingular p 0 := by
  simpa only [zero_add] using point_of_shift hp (z := 0) (y := 0) (by ring)

private def T (hp : p.Prime) : E p := .some _ _ (rootNS hp)

private lemma T_two (hp : p.Prime) : T hp + T hp = 0 := by
  unfold T
  apply Point.add_self_of_Y_eq
  simp [twist]

private def Xcoord : E p → ℚ
  | .zero => 0
  | .some x _ _ => x

private lemma coord_zero : Xcoord (0 : E p) = 0 := rfl

private lemma coord_some {x y : ℚ} (h : (twist p).Nonsingular x y) :
    Xcoord (Point.some x y h) = x := rfl

private lemma same_coord {P Q : E p} (hp : P ≠ 0) (hq : Q ≠ 0)
    (h : Xcoord P = Xcoord Q) : P = Q ∨ P = -Q := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y hx =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some z w hz => exact (Point.X_eq_iff (h₁ := hx) (h₂ := hz)).mp h

private lemma secant {x y z w : ℚ} (h : (twist p).Nonsingular x y)
    (g : (twist p).Nonsingular z w) (hne : x ≠ z) :
    Xcoord (Point.some x y h + Point.some z w g) = ((y - w) / (x - z)) ^ 2 - x - z := by
  rw [Point.add_of_X_ne hne, coord_some, addX, slope_of_X_ne hne]
  simp [twist]

private lemma neg_ne {x y : ℚ} (hy : y ≠ 0) : y ≠ (twist p).negY x y := by
  simp only [negY, twist]
  intro he
  apply hy
  linarith

private lemma tangent {x y : ℚ} (h : (twist p).Nonsingular x y) (hy : y ≠ 0) :
    Xcoord (Point.some x y h + Point.some x y h) =
      ((3 * x ^ 2 + 6 * (p : ℚ) ^ 2) / (2 * y)) ^ 2 - x - x := by
  have hne := neg_ne (p := p) (x := x) hy
  rw [Point.add_self_of_Y_ne hne, coord_some, addX, slope_of_Y_ne rfl hne]
  simp only [twist, negY, mul_zero, zero_mul, add_zero, sub_zero]
  rw [show y - -y = 2 * y by ring]

private lemma double_nonzero {x y : ℚ} (h : (twist p).Nonsingular x y) (hy : y ≠ 0) :
    Point.some x y h + Point.some x y h ≠ 0 := by
  rw [Point.add_self_of_Y_ne (neg_ne (p := p) (x := x) hy)]
  exact Point.some_ne_zero _

private lemma tangent_sq {x y : ℚ} (h : (twist p).Nonsingular x y) (hy : y ≠ 0) :
    4 * y ^ 2 * (Xcoord (Point.some x y h + Point.some x y h) - p) =
      ((x - p) ^ 2 - (3 * (p : ℚ)) ^ 2) ^ 2 := by
  rw [tangent h hy]
  calc
    _ = (3 * x ^ 2 + 6 * (p : ℚ) ^ 2) ^ 2 - 4 * y ^ 2 * (2 * x + p) := by
      field_simp
      <;> ring
    _ = _ := by rw [equation h]; ring

private lemma translate_root (hp : p.Prime) {x y : ℚ} (h : (twist p).Nonsingular x y)
    (hne : x ≠ p) :
    Xcoord (Point.some x y h + T hp) - p = (3 * (p : ℚ)) ^ 2 / (x - p) := by
  unfold T
  rw [secant h (rootNS hp) hne, sub_zero, div_pow, shifted h]
  have hd := sub_ne_zero.mpr hne
  field_simp
  <;> ring

-- Membership in twice the group plus the subgroup generated by the point of order two.
private def Small {G : Type*} [AddCommGroup G] (t x : G) : Prop :=
  ∃ q, x = q + q ∨ x = q + q + t

private lemma small_sub {G : Type*} [AddCommGroup G] {t x y : G}
    (hx : Small t x) (hy : Small t y) : Small t (x - y) := by
  obtain ⟨a, ha | ha⟩ := hx <;> obtain ⟨b, hb | hb⟩ := hy
  · exact ⟨a - b, .inl (by rw [ha, hb]; abel)⟩
  · exact ⟨a - b - t, .inr (by rw [ha, hb]; abel)⟩
  · exact ⟨a - b, .inr (by rw [ha, hb]; abel)⟩
  · exact ⟨a - b, .inl (by rw [ha, hb]; abel)⟩

private lemma small_zero {G : Type*} [AddCommGroup G] (t : G) : Small t 0 :=
  ⟨0, .inl (by simp)⟩

private lemma small_root (hp : p.Prime) {P : E p} (hx : Xcoord P = p) : Small (T hp) P := by
  by_cases hP : P = 0
  · rw [hP]; exact small_zero _
  have hT : T hp ≠ 0 := Point.some_ne_zero (rootNS hp)
  rcases same_coord hP hT hx with e | e
  · exact ⟨0, .inr (by simpa using e)⟩
  · exact ⟨-T hp, .inr (by rw [e]; abel)⟩

-- The larger root gives a point with the desired double, up to sign.
set_option maxHeartbeats 900000 in
private lemma half (hp : p.Prime) (P : E p) {t h k : ℚ}
    (ht : 0 < t) (hh : 0 ≤ h) (hk : 0 < k) (hx : Xcoord P - p = t ^ 2)
    (he : h ^ 2 = (t ^ 2) ^ 2 + 3 * (p : ℚ) * t ^ 2 + (3 * (p : ℚ)) ^ 2)
    (hw : 2 * t ^ 2 + 3 * (p : ℚ) + 2 * h = k ^ 2) : Small (T hp) P := by
  let z := t ^ 2 + h + t * k
  have hz : 0 < z := by dsimp [z]; positivity
  have h1 : z ^ 2 + 3 * (p : ℚ) * z + (3 * (p : ℚ)) ^ 2 = k ^ 2 * z := by
    dsimp [z]
    linear_combination -he + (h + t * k) * hw
  have h2 : z ^ 2 - (3 * (p : ℚ)) ^ 2 = 2 * t * k * z := by
    dsimp [z] at h1 ⊢
    linear_combination -h1 + (t ^ 2 + h + t * k) * hw
  have hQ := point_of_shift hp (z := z) (y := k * z) (by rw [h1]; ring)
  let Q : E p := .some _ _ hQ
  have hy : k * z ≠ 0 := by positivity
  have hd : Xcoord (Q + Q) - p = t ^ 2 := by
    apply mul_left_cancel₀ (show 4 * (k * z) ^ 2 ≠ 0 by positivity)
    change 4 * (k * z) ^ 2 * (Xcoord (Point.some _ _ hQ + Point.some _ _ hQ) - p) = _
    rw [tangent_sq hQ hy, add_sub_cancel_right, h2]
    ring
  have hn : P ≠ 0 := by
    intro hP
    rw [hP, coord_zero] at hx
    linarith [posQ hp, sq_nonneg t]
  have hne : Q + Q ≠ 0 := double_nonzero hQ hy
  rcases same_coord hn hne (by linarith [hx, hd]) with hP | hP
  · exact ⟨Q, .inl hP⟩
  · exact ⟨-Q, .inl (by rw [hP]; abel)⟩

private lemma shifted_partner {a t h : ℚ} (ht : t ≠ 0)
    (he : h ^ 2 = (t ^ 2) ^ 2 + a * t ^ 2 + a ^ 2) :
    (a * h / t ^ 2) ^ 2 = ((a / t) ^ 2) ^ 2 + a * (a / t) ^ 2 + a ^ 2 ∧
    (2 * t ^ 2 + a + 2 * h) * (2 * (a / t) ^ 2 + a + 2 * (a * h / t ^ 2)) =
      3 * a * (t ^ 2 + a + h) ^ 2 / t ^ 2 := by
  constructor
  · rw [div_pow, mul_pow, he]
    field_simp
    <;> ring
  · rw [eq_div_iff (pow_ne_zero 2 ht), mul_assoc]
    have hmul : (2 * (a / t) ^ 2 + a + 2 * (a * h / t ^ 2)) * t ^ 2 =
        2 * a ^ 2 + a * t ^ 2 + 2 * a * h := by field_simp <;> ring
    rw [hmul]
    linear_combination a * he

set_option maxHeartbeats 900000 in
private lemma square_small (hp : p.Prime) (hp3 : p % 3 = 1)
    {x y : ℚ} (hP : (twist p).Nonsingular x y)
    {t : ℚ} (ht : 0 < t) (hx : x - p = t ^ 2) : Small (T hp) (Point.some x y hP) := by
  let a := 3 * (p : ℚ)
  let h := |y / t|
  let W := 2 * t ^ 2 + a + 2 * h
  have ha : 0 < a := mul_pos (by norm_num) (posQ hp)
  have hh : 0 ≤ h := abs_nonneg _
  have hW : 0 < W := by dsimp [W]; positivity
  have he : h ^ 2 = (t ^ 2) ^ 2 + a * t ^ 2 + a ^ 2 := by
    dsimp [h, a]
    rw [sq_abs, div_pow, shifted hP, hx, mul_div_cancel_left₀ _ (pow_ne_zero 2 ht.ne')]
  have hy : (2 * t * W) ^ 2 = W * (W ^ 2 - 6 * (p : ℚ) * W - 27 * (p : ℚ) ^ 2) := by
    dsimp [W, a] at he ⊢
    linear_combination -4 * (2 * t ^ 2 + 3 * (p : ℚ) + 2 * h) * he
  rcases partner_class hp hp3 hW hy with ⟨k, hk, heq⟩ | ⟨b, hb, heq⟩
  · rw [one_mul] at heq
    exact half hp (Point.some x y hP) ht hh hk hx he heq
  · obtain ⟨he', hm⟩ := shifted_partner ht.ne' he
    have hk : 0 < 3 * (t ^ 2 + a + h) / (t * b) := by positivity
    have hw : 2 * (a / t) ^ 2 + a + 2 * (a * h / t ^ 2) =
        (3 * (t ^ 2 + a + h) / (t * b)) ^ 2 := by
      apply mul_left_cancel₀ hW.ne'
      rw [show W * (2 * (a / t) ^ 2 + a + 2 * (a * h / t ^ 2)) = _ from hm, heq]
      dsimp [a]
      field_simp
      <;> ring
    have hne : x ≠ p := sub_ne_zero.mp (by rw [hx]; positivity)
    have hx' : Xcoord (Point.some x y hP + T hp) - p = (a / t) ^ 2 := by
      rw [translate_root hp hP hne, hx, div_pow]
    have hs := half hp (Point.some x y hP + T hp) (div_pos ha ht)
      (show 0 ≤ a * h / t ^ 2 by positivity) hk hx' he' hw
    have hT : Small (T hp) (T hp) := ⟨0, .inr (by simp)⟩
    simpa only [add_sub_cancel_right] using small_sub hs hT

private lemma small_square (hp : p.Prime) (hp3 : p % 3 = 1)
    (P : E p) {t : ℚ} (hx : Xcoord P - p = t ^ 2) : Small (T hp) P := by
  by_cases ht : t = 0
  · apply small_root
    apply sub_eq_zero.mp
    simpa [ht] using hx
  cases P with
  | zero => exact small_zero _
  | some x y hP => exact square_small hp hp3 hP (abs_pos.mpr ht) (by rwa [sq_abs])

set_option maxHeartbeats 800000 in
private lemma product_secant {x y z w : ℚ} (h : (twist p).Nonsingular x y)
    (g : (twist p).Nonsingular z w) (hne : x ≠ z) :
    (x - p) * (z - p) * (Xcoord (Point.some x y h + Point.some z w g) - p) =
      (((x - p) * w - (z - p) * y) / (x - z)) ^ 2 := by
  rw [secant h g hne, div_pow, div_pow, eq_div_iff (pow_ne_zero 2 (sub_ne_zero.mpr hne)),
    mul_assoc]
  have h1 : ((y - w) ^ 2 / (x - z) ^ 2 - x - z - p) * (x - z) ^ 2 =
      (y - w) ^ 2 - (x + z + p) * (x - z) ^ 2 := by
    have hd := sub_ne_zero.mpr hne
    field_simp
    <;> ring
  rw [h1]
  linear_combination (z - p) * (x - z) * equation h - (x - p) * (x - z) * equation g

private lemma equal_class (hp : p.Prime) (hp3 : p % 3 = 1)
    {d : ℚ} (hd : 0 < d) {P Q : E p} (hc : Class (Xcoord P - p) d)
    (hc' : Class (Xcoord Q - p) d) : Small (T hp) (P - Q) := by
  obtain ⟨a, ha, hx⟩ := hc
  obtain ⟨b, hb, hz⟩ := hc'
  cases P with
  | zero =>
    change (0 : ℚ) - p = _ at hx
    linarith [posQ hp, show 0 < d * a ^ 2 by positivity]
  | some x y h =>
    cases Q with
    | zero =>
      change (0 : ℚ) - p = _ at hz
      linarith [posQ hp, show 0 < d * b ^ 2 by positivity]
    | some z w g =>
      rw [coord_some] at hx hz
      by_cases hne : x = z
      · rcases (Point.X_eq_iff (h₁ := h) (h₂ := g)).mp hne with he | he
        · rw [he, sub_self]; exact small_zero _
        · exact ⟨-Point.some _ _ g, .inl (by rw [he]; abel)⟩
      have hprod := product_secant h g hne
      have hsq : (x - p) * (z - p) = (d * a * b) ^ 2 := by rw [hx, hz]; ring
      rw [hsq] at hprod
      have hsum : Small (T hp) (Point.some x y h + Point.some z w g) := by
        apply small_square hp hp3 (t := (((x - p) * w - (z - p) * y) / (x - z)) / (d * a * b))
        rw [div_pow, eq_div_iff (show (d * a * b) ^ 2 ≠ 0 by positivity), mul_comm]
        exact hprod
      have hs := small_sub hsum
        (show Small (T hp) (Point.some z w g + Point.some z w g) from ⟨_, .inl rfl⟩)
      rw [show Point.some x y h + Point.some z w g - (Point.some z w g + Point.some z w g) =
        Point.some x y h - Point.some z w g by abel] at hs
      exact hs

private lemma representative {G : Type*} [AddCommGroup G] (t : G) (C : G → Prop)
    (h : ∀ P Q, C P → C Q → Small t (P - Q)) :
    ∃ R, ∀ P, C P → Small t (P - R) := by
  by_cases he : ∃ P, C P
  · obtain ⟨R, hR⟩ := he
    exact ⟨R, fun P hP => h P R hP hR⟩
  · exact ⟨0, fun P hP => (he ⟨P, hP⟩).elim⟩

set_option maxHeartbeats 600000 in
private lemma three_reps (hp : p.Prime) (hp24 : p % 24 = 1)
    {u v : ℤ} (hrep : (p : ℤ) = u ^ 2 + v ^ 2) (hv : Even v) (hbad : ¬(3 : ℤ) ∣ v) :
    ∃ R : Fin 3 → E p, ∀ P : E p, ∃ i, Small (T hp) (P - R i) := by
  have hp3 : p % 3 = 1 := by omega
  have hpos := posQ hp
  have rep (d : ℚ) (hd : 0 < d) := representative (T hp)
    (fun P => Class (Xcoord P - p) d) (fun P Q => equal_class hp hp3 hd (P := P) (Q := Q))
  obtain ⟨A, hA⟩ := rep 3 (by norm_num)
  obtain ⟨B, hB⟩ := rep (3 * (p : ℚ)) (by positivity)
  refine ⟨![0, A, B], fun P => ?_⟩
  suffices Small (T hp) P ∨ Class (Xcoord P - p) 3 ∨ Class (Xcoord P - p) (3 * (p : ℚ)) by
    rcases this with h | h | h
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, hA P h⟩
    · exact ⟨2, hB P h⟩
  cases P with
  | zero => exact .inl (small_zero _)
  | some x y hP =>
    have he := shifted hP
    by_cases hz : x = (p : ℚ)
    · exact .inl (small_root hp (P := Point.some x y hP) hz)
    have hpos' : 0 < (x - p) ^ 2 + 3 * (p : ℚ) * (x - p) + (3 * (p : ℚ)) ^ 2 := by
      nlinarith [sq_nonneg (2 * (x - p) + 3 * (p : ℚ)), sq_pos_of_pos hpos]
    have hx : 0 < x - p := by
      by_contra! hh
      have hn := lt_of_le_of_ne hh (sub_ne_zero.mpr hz)
      exact (mul_neg_of_neg_of_pos hn hpos').not_ge (by rw [← he]; exact sq_nonneg y)
    have hs := support hp (y := y) (c := 3 * (p : ℤ)) (e := (3 * (p : ℤ)) ^ 2) hx
      (by push_cast; exact he) ⟨3 * (p : ℤ), by ring⟩
    rcases hs with ⟨t, ht, h⟩ | h | h | h
    · exact .inl (small_square hp hp3 (Point.some x y hP) (t := t)
        (by simpa only [one_mul, coord_some] using h))
    · exact .inr (.inl h)
    · exact (hbad (class_p hp hp24 hx h he hrep hv)).elim
    · exact .inr (.inr h)

open Height

private def H (P : E p) := logHeight₁ (Xcoord P)

private lemma height_nonneg (P : E p) : 0 ≤ H P := zero_le_logHeight₁ (Xcoord P)

private lemma height_zero : H (0 : E p) = 0 := logHeight₁_zero (K := ℚ)

private lemma coord_finite (p : ℕ) (x : ℚ) : {P : E p | Xcoord P = x}.Finite := by
  by_cases h : ∃ P : E p, P ≠ 0 ∧ Xcoord P = x
  · obtain ⟨P, hp, hx⟩ := h
    refine (show ({0, P, -P} : Set (E p)).Finite by simp).subset ?_
    intro Q hQ
    change Xcoord Q = x at hQ
    by_cases hq : Q = 0
    · simp [hq]
    rcases same_coord hq hp (hQ.trans hx.symm) with he | he <;> simp [he]
  · refine (Set.finite_singleton (0 : E p)).subset ?_
    intro P hP
    exact Set.mem_singleton_iff.mpr (by by_contra hn; exact h ⟨P, hn, hP⟩)

private lemma north (p : ℕ) : Northcott (H (p := p)) := by
  constructor
  intro B
  have hf := (NumberField.finite_setOfPred_logHeight₁_le ℚ B).biUnion
    (t := fun x => {P : E p | Xcoord P = x}) (fun x _ => coord_finite p x)
  exact hf.subset fun P hP => Set.mem_iUnion₂.mpr ⟨Xcoord P, hP, rfl⟩

private lemma input_height (x : ℚ) :
    2 * logHeight₁ x ≤ logHeight ![x ^ 2, 2 * x, 1] := by
  have h := logHeight_comp_le ![(0 : Fin 3), 2] ![x ^ 2, 2 * x, 1]
  have he : ![x ^ 2, 2 * x, 1] ∘ ![(0 : Fin 3), 2] = ![x ^ 2, 1] := by
    funext i
    fin_cases i <;> rfl
  rw [he, ← logHeight₁_eq_logHeight, logHeight₁_pow] at h
  norm_num at h
  exact h

-- Specialize the projective addition/subtraction polynomials to a repeated point.
set_option maxHeartbeats 1000000 in
private lemma diagonal {x y : ℚ} (h : (twist p).Nonsingular x y) :
    (fun i => (addSubMap (twist p) i).eval ![x ^ 2, 2 * x, 1]) =
      ![(3 * x ^ 2 + 6 * (p : ℚ) ^ 2) ^ 2 - 8 * x * y ^ 2, 4 * y ^ 2, 0] := by
  rw [equation h]
  funext i
  fin_cases i <;> simp [addSubMap, b₂, b₄, b₆, b₈, twist, MvPolynomial.eval_X] <;> ring

private lemma double_div {x y : ℚ} (h : (twist p).Nonsingular x y) :
    Xcoord (Point.some x y h + Point.some x y h) =
      ((3 * x ^ 2 + 6 * (p : ℚ) ^ 2) ^ 2 - 8 * x * y ^ 2) / (4 * y ^ 2) := by
  by_cases hy : y = 0
  · have h0 : y = (twist p).negY x y := by simp [twist, hy]
    rw [Point.add_self_of_Y_eq h0, coord_zero, hy] <;> simp
  · rw [tangent h hy]
    field_simp
    <;> ring

set_option maxHeartbeats 600000 in
private lemma double_height (hp : p.Prime) :
    ∃ C : ℝ, ∀ P : E p, 4 * H P - C ≤ H (P + P) := by
  letI := elliptic hp
  obtain ⟨C, hc⟩ := abs_logHeight_addSubMap_sub_two_mul_logHeight_le (twist p)
  refine ⟨max C 0, fun P => ?_⟩
  cases P with
  | zero =>
    change 4 * H (0 : E p) - max C 0 ≤ H ((0 : E p) + 0)
    rw [zero_add, height_zero]
    linarith [le_max_right C 0]
  | some x y h =>
    have h1 := (abs_le.mp (hc ![x ^ 2, 2 * x, 1])).1
    rw [diagonal h, logHeight_cons_cons_cons_zero, ← logHeight₁_div_eq_logHeight,
      ← double_div h] at h1
    unfold H
    rw [coord_some]
    linarith only [h1, input_height x, le_max_left C 0]

private lemma quadruple_height (hp : p.Prime) :
    ∃ C : ℝ, ∀ P : E p, 16 * H P - C ≤ H ((4 : ℕ) • P) := by
  obtain ⟨C, h⟩ := double_height hp
  refine ⟨5 * C, fun P => ?_⟩
  rw [show (4 : ℕ) • P = (P + P) + (P + P) by abel]
  linarith only [h P, h (P + P)]

private def cost : ℝ := totalWeight ℚ * Real.log 2

private def yCost (p : ℕ) : ℝ :=
  (logHeight₁ (6 * (p : ℚ) ^ 2) + logHeight₁ (-7 * (p : ℚ) ^ 3) + 2 * cost) / 2

private lemma ordinate_height {x y : ℚ} (h : (twist p).Nonsingular x y) :
    logHeight₁ y ≤ 2 * logHeight₁ x + yCost p := by
  let a := 6 * (p : ℚ) ^ 2
  let b := -7 * (p : ℚ) ^ 3
  have h1 := logHeight₁_add_le (x ^ 3 + a * x) b
  have h2 := logHeight₁_add_le (x ^ 3) (a * x)
  have h3 := logHeight₁_mul_le a x
  have h4 : logHeight₁ (x ^ 3) = 3 * logHeight₁ x := by simpa using logHeight₁_pow x 3
  have h5 : logHeight₁ (x ^ 3 + a * x + b) = 2 * logHeight₁ y := by
    have he : y ^ 2 = x ^ 3 + a * x + b := equation h
    rw [← he, logHeight₁_pow]
    norm_num
  unfold yCost cost
  dsimp [a, b] at h1 h2 h3 h5
  linarith only [h1, h2, h3, h4, h5]

private def secantCost (p : ℕ) (z w : ℚ) : ℝ :=
  2 * (yCost p + logHeight₁ w + logHeight₁ z + 2 * cost) + logHeight₁ z + 2 * cost

private lemma secant_height {x y z w : ℚ} (h : (twist p).Nonsingular x y)
    (g : (twist p).Nonsingular z w) (hne : x ≠ z) :
    H (Point.some x y h + Point.some z w g) ≤
      7 * H (Point.some x y h) + secantCost p z w := by
  let m := (y - w) / (x - z)
  have hm : logHeight₁ m ≤ logHeight₁ (y - w) + logHeight₁ (x - z) := by
    dsimp [m]
    rw [div_eq_mul_inv, ← logHeight₁_inv (x - z)]
    exact logHeight₁_mul_le _ _
  have hm2 : logHeight₁ (m ^ 2) = 2 * logHeight₁ m := by simpa using logHeight₁_pow m 2
  unfold H
  rw [secant h g hne, coord_some]
  change logHeight₁ (m ^ 2 - x - z) ≤ _
  unfold secantCost cost
  linarith only [hm, hm2, ordinate_height h, logHeight₁_sub_le y w,
    logHeight₁_sub_le x z, logHeight₁_sub_le (m ^ 2) x, logHeight₁_sub_le (m ^ 2 - x) z]

private lemma translate_height (Q : E p) :
    ∃ c : ℝ, ∀ P, H (P + Q) ≤ 7 * H P + c := by
  cases Q with
  | zero =>
    refine ⟨0, fun P => ?_⟩
    change H (P + 0) ≤ _
    rw [add_zero]
    linarith [height_nonneg P]
  | some z w g =>
    let Q : E p := .some _ _ g
    let c := max (secantCost p z w) (max (H Q) (H (Q + Q)))
    have h1 : H Q ≤ c := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : H (Q + Q) ≤ c := (le_max_right _ _).trans (le_max_right _ _)
    have h3 : secantCost p z w ≤ c := le_max_left _ _
    refine ⟨c, fun P => ?_⟩
    change H (P + Q) ≤ 7 * H P + c
    cases P with
    | zero =>
      change H (0 + Q) ≤ 7 * H (0 : E p) + c
      rw [zero_add, height_zero]
      linarith
    | some x y h =>
      by_cases hne : x = z
      · have hcases : Point.some x y h = Q ∨ Point.some x y h = -Q :=
          (Point.X_eq_iff (h₁ := h) (h₂ := g)).mp hne
        rcases hcases with he | he
        · rw [he]
          linarith [height_nonneg Q]
        · rw [he, neg_add_cancel, height_zero]
          linarith [height_nonneg Q, height_nonneg (-Q)]
      · exact (secant_height h g hne).trans (add_le_add le_rfl h3)

private lemma finite_generation (hp : p.Prime)
    (hi : (nsmulAddMonoidHom (α := E p) 4).range.FiniteIndex) : AddGroup.FG (E p) := by
  letI := north p
  obtain ⟨C, hC⟩ := quadruple_height hp
  choose c hc using (fun R : E p => translate_height (-R))
  refine AddCommGroup.fg_of_descent (h := H) (n := 4) (c := c) (c₀ := C)
    (a := 7) (b := 16) (by norm_num) (by norm_num) hi ?_ hC
  intro R P
  simpa only [show R + P + -R = P by abel] using hc R (R + P)

section Counting

variable {G : Type*} [AddCommGroup G] {t : G} {R : Fin 3 → G}

private lemma finite_four (h : ∀ x, ∃ i, Small t (x - R i)) :
    (nsmulAddMonoidHom (α := G) 4).range.FiniteIndex := by
  let S : Fin 3 × Bool → G := fun i => R i.1 + if i.2 then t else 0
  have hs (x : G) : ∃ i q, x = S i + (q + q) := by
    obtain ⟨i, q, e | e⟩ := h x
    · refine ⟨(i, false), q, ?_⟩
      rw [sub_eq_iff_eq_add.mp e]
      simp [S, add_comm]
    · refine ⟨(i, true), q, ?_⟩
      rw [sub_eq_iff_eq_add.mp e]
      simp [S, add_assoc, add_comm, add_left_comm]
  let U := (nsmulAddMonoidHom (α := G) 4).range
  let F : (Fin 3 × Bool) × (Fin 3 × Bool) → G ⧸ U := fun ij =>
    QuotientAddGroup.mk (S ij.1 + (S ij.2 + S ij.2))
  rw [AddSubgroup.finiteIndex_iff_finite_quotient]
  apply Finite.of_surjective F
  intro z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  obtain ⟨i, q, hq⟩ := hs x
  obtain ⟨j, r, hr⟩ := hs q
  refine ⟨(i, j), Eq.symm (QuotientAddGroup.eq_iff_sub_mem.mpr ?_)⟩
  change x - (S i + (S j + S j)) ∈ (nsmulAddMonoidHom (α := G) 4).range
  refine AddMonoidHom.mem_range.mpr ⟨r, ?_⟩
  change (4 : ℕ) • r = _
  rw [hq, hr]
  abel

private lemma rank_bound {V : Type*} [AddCommGroup V] [Module.Finite ℤ V] [Module.Free ℤ V]
    (h : ∀ x, ∃ i, Small t (x - R i)) (f : G →+ V) (hf : Function.Surjective f)
    (ht : t + t = 0) : 2 ^ Module.finrank ℤ V ≤ 3 := by
  have ht' : f t = 0 := by
    apply AddSubgroup.nsmulAddMonoidHom_injective_of_isTorsionFree
      (by decide : (2 : ℕ) ≠ 0)
    change (2 : ℕ) • f t = (2 : ℕ) • (0 : V)
    rw [two_nsmul, ← map_add, ht, map_zero, smul_zero]
  let U := (nsmulAddMonoidHom (α := V) 2).range
  let F : Fin 3 → V ⧸ U := fun i => QuotientAddGroup.mk (f (R i))
  have hs : Function.Surjective F := by
    intro z
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective z
    obtain ⟨x, rfl⟩ := hf v
    obtain ⟨i, q, hq⟩ := h x
    refine ⟨i, Eq.symm (QuotientAddGroup.eq_iff_sub_mem.mpr ?_)⟩
    change f x - f (R i) ∈ (nsmulAddMonoidHom (α := V) 2).range
    refine AddMonoidHom.mem_range.mpr ⟨f q, ?_⟩
    change (2 : ℕ) • f q = _
    rw [two_nsmul, ← map_sub]
    rcases hq with he | he <;> simp only [he, map_add, ht', add_zero]
  rw [← AddSubgroup.index_range_nsmul V 2, AddSubgroup.index_eq_card]
  simpa only [Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin] using
    Nat.card_le_card_of_surjective F hs

-- Passing to the torsion-free quotient kills T before reduction modulo two.
set_option maxHeartbeats 600000 in
private lemma impossible (h : ∀ x, ∃ i, Small t (x - R i)) (ht : t + t = 0)
    (hfg : AddGroup.FG G) (hr : Module.finrank ℤ G = 2) : False := by
  letI : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr hfg
  let U := Submodule.torsion ℤ G
  have hh : 2 ^ Module.finrank ℤ (G ⧸ U) ≤ 3 :=
    rank_bound h U.mkQ.toAddMonoidHom U.mkQ_surjective ht
  have he : Module.finrank ℤ (G ⧸ U) = Module.finrank ℤ G :=
    finrank_quotient_eq_of_le_torsion (show U ≤ Submodule.torsion ℤ G from le_rfl)
  rw [he, hr] at hh
  norm_num at hh

end Counting

private theorem obstruction (hp : p.Prime) (hp24 : p % 24 = 1) (hr : mordellWeilRank p = 2)
    {u v : ℤ} (hrep : (p : ℤ) = u ^ 2 + v ^ 2) (hv : Even v) : (3 : ℤ) ∣ v := by
  by_contra hbad
  obtain ⟨R, h⟩ := three_reps hp hp24 hrep hv hbad
  exact impossible h (T_two hp) (finite_generation hp (finite_four h)) hr

end

end TwistDescent

theorem OMA.solution : OMA.R_mo_462632_R1.H2 := by
  intro p hp hp24 _ hr u v hrep hv
  exact TwistDescent.obstruction hp hp24 hr hrep hv
