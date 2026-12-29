import OMAReductions.R_oeis_a065026_R3_H1_R1

-- Reduction oeis-a065026.R3.H1.R1.H1.R1 of step oeis-a065026.R3.H1.R1.H1
-- Credit: @flash631

/-!
Write h for the difference of indices. The positive three-coordinate state
at index m advances by P when m increases by two. At the first index of
each parity, a common interval between consecutive integers for all three
ratios excludes divisibility at every later index of that parity. This
settles every h up to 4096, including the small starting indices.

For larger gaps a signed error orbit determines the only possible integer
quotient. The second characteristic coefficient and the adjugate of the
gap map bound the length of the orbit. The bound improves with each factor
of two in the quotient. H1 concerns this shorter interval. In the other
case a source term must contain many extra factors of two. A lift of the
normalized transition over 24 indices separates such terms far enough
that H2 tests only the first hit in each of four residue classes.
-/

namespace OMA.R_oeis_a065026_R3_H1_R1_H1_R1

variable {P R C : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ}
  {W : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → ℤ × ℤ × ℤ}
  {D : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → ℤ}

/-- The nearest integer has the large power of two required at ordinary
indices. Only the short initial interval of one signed orbit is tested. -/
def H1 : Prop :=
  ∀ h p : ℕ, 4096 < h → p ≤ 1 →
    let P := fun u : ℤ × ℤ × ℤ => (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)
    let a := if p = 0 then ((628,1248,1976) : ℤ × ℤ × ℤ) else (1340,3132,5008)
    let b := if h%2 = 0 then a else if p = 0 then (1340,3132,5008) else (1876,3852,6248)
    let x := P^[h-6] a
    let y := P^[h-6] (P^[h/2] b)
    let q := (2*y.1+x.1)/(2*x.1)
    let e := (y.1-q*x.1,y.2.1-q*x.2.1,y.2.2-q*x.2.2)
    e.1%3 = 0 →
    (e.1 ≤ 0 ∨ e.2.1 ≤ 0 ∨ e.2.2 ≤ 0) → (0 ≤ e.1 ∨ 0 ≤ e.2.1 ∨ 0 ≤ e.2.2) →
    (2:ℤ)^(h/6-h/240) ∣ q →
    ∀ k : ℕ, 5*(h-6+k+2*(h/6-h/240)) < 16*(h/2)+50 → (P^[k] e).1 ≠ 0

/-- When the quotient has too few twos, only the first high-divisibility
position in each of four classes needs to be tested. Here s is the
residue of the source index minus 12, modulo 24. -/
def H2 : Prop :=
  ∀ h p : ℕ, 4096 < h → p ≤ 1 →
    let P := fun u : ℤ × ℤ × ℤ => (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)
    let a := if p = 0 then ((628,1248,1976) : ℤ × ℤ × ℤ) else (1340,3132,5008)
    let b := if h%2 = 0 then a else if p = 0 then (1340,3132,5008) else (1876,3852,6248)
    let x := P^[h-6] a
    let y := P^[h-6] (P^[h/2] b)
    let q := (2*y.1+x.1)/(2*x.1)
    let e := (y.1-q*x.1,y.2.1-q*x.2.1,y.2.2-q*x.2.2)
    e.1%3 = 0 →
    (e.1 ≤ 0 ∨ e.2.1 ≤ 0 ∨ e.2.2 ≤ 0) → (0 ≤ e.1 ∨ 0 ≤ e.2.1 ∨ 0 ≤ e.2.2) →
    ¬ (2:ℤ)^(h/6-h/240) ∣ q →
    ∀ s : ℕ, (s = 4 ∨ s = 5 ∨ s = 16 ∨ s = 23) →
      let hit := fun k : ℕ =>
        5*(h-6+k) < 16*(h/2)+50 ∧ (2*h+p+2*k-12)%24 = s ∧
        (2:ℤ)^((2*h+p+2*k)/6+h/240) ∣ (P^[k] x).1
      ∀ witness : ∃ k, hit k, (P^[Nat.find witness] e).1 ≠ 0

/-- The nonnegative transition preserves strict bounds in all three entries. -/
lemma ordered (hp : ∀ u, P u = (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)) (u v : ℤ × ℤ × ℤ) (n : ℕ)
    (h : u.1 < v.1 ∧ u.2.1 < v.2.1 ∧ u.2.2 < v.2.2) :
    (P^[n] u).1 < (P^[n] v).1 ∧ (P^[n] u).2.1 < (P^[n] v).2.1 ∧
      (P^[n] u).2.2 < (P^[n] v).2.2 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [Function.iterate_succ_apply', hp]
    omega

lemma scaled (hp : ∀ u, P u = (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)) (u : ℤ × ℤ × ℤ) (q : ℤ) (n : ℕ) :
    P^[n] (q*u.1, q*u.2.1, q*u.2.2) =
      (q*(P^[n] u).1, q*(P^[n] u).2.1, q*(P^[n] u).2.2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' P n u, ih]
    simp only [hp, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩

lemma difference (hp : ∀ u, P u = (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)) (x y : ℤ × ℤ × ℤ) (q : ℤ) (n : ℕ) :
    P^[n] (y.1-q*x.1, y.2.1-q*x.2.1, y.2.2-q*x.2.2) =
      ((P^[n] y).1-q*(P^[n] x).1, (P^[n] y).2.1-q*(P^[n] x).2.1,
       (P^[n] y).2.2-q*(P^[n] x).2.2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, hp, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩

/-- With a zero first entry at some later time, neither strict sign is possible now. -/
lemma mixed (hp : ∀ u, P u = (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)) (u : ℤ × ℤ × ℤ) (n : ℕ) (hz : (P^[n] u).1 = 0) :
    (u.1 ≤ 0 ∨ u.2.1 ≤ 0 ∨ u.2.2 ≤ 0) ∧ (0 ≤ u.1 ∨ 0 ≤ u.2.1 ∨ 0 ≤ u.2.2) := by
  induction n generalizing u with
  | zero => rw [Function.iterate_zero_apply] at hz; omega
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hz
    have h := ih (P u) hz
    rw [hp] at h
    dsimp only at h
    omega

/-- The two linear forms measure deviations from the growing direction.
On the region of mixed signs their weighted maximum grows by at most 303/200. -/
lemma mix_step (x y z B : ℤ)
    (h : (x ≤ 0 ∨ y ≤ 0 ∨ z ≤ 0) ∧ (0 ≤ x ∨ 0 ≤ y ∨ 0 ≤ z))
    (h₁ : |1000*y-2086*x| ≤ 7*B) (h₂ : |1000*z-3352*x| ≤ 3*B) :
    |1000*(200*(x+y+z))-2086*(200*(x+y))| ≤ 7*(303*B) ∧
    |1000*(200*(2*x+4*y))-3352*(200*(x+y))| ≤ 3*(303*B) := by
  rw [abs_le] at h₁ h₂
  rw [abs_le, abs_le]
  have hx : -7*B ≤ 2086*x ∧ 2086*x ≤ 7*B := by omega
  constructor <;> constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,hx.1,hx.2]

lemma scaled_sign (hp : ∀ u, P u = (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)) (v : ℤ × ℤ × ℤ) (n : ℕ) (s : ℤ)
    (hs : 0 < s) (hz : (P^[n] v).1 = 0) :
    (s*v.1 ≤ 0 ∨ s*v.2.1 ≤ 0 ∨ s*v.2.2 ≤ 0) ∧
    (0 ≤ s*v.1 ∨ 0 ≤ s*v.2.1 ∨ 0 ≤ s*v.2.2) := by
  have hs0 (a : ℤ) : s*a ≤ 0 ↔ a ≤ 0 := by
    simpa only [mul_zero] using (mul_le_mul_iff_right₀ (b := a) (c := 0) hs)
  simp only [hs0, mul_nonneg_iff_of_pos_left hs]
  exact mixed hp v n hz

lemma narrow (hp : ∀ u, P u = (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)) (v : ℤ × ℤ × ℤ) (n : ℕ)
    (s B : ℤ) (hs : 0 < s) (hz : (P^[n] v).1 = 0)
    (hy : |1000*(s*v.2.1) - 2086*(s*v.1)| ≤ 7*B)
    (hz' : |1000*(s*v.2.2) - 3352*(s*v.1)| ≤ 3*B) :
    ∀ i ≤ n,
    |2086*(200^i*s*(P^[i] v).1)| ≤ 7*(303^i*B) ∧
    |1000*(200^i*s*(P^[i] v).2.1) - 2086*(200^i*s*(P^[i] v).1)| ≤ 7*(303^i*B) ∧
    |1000*(200^i*s*(P^[i] v).2.2) - 3352*(200^i*s*(P^[i] v).1)| ≤ 3*(303^i*B) := by
  intro i
  induction i generalizing v n s B with
  | zero =>
    intro _
    have hi := scaled_sign hp v n s hs hz
    simp only [Function.iterate_zero_apply, pow_zero, one_mul]
    refine ⟨?_,hy,hz'⟩
    rw [abs_le] at hy hz' ⊢
    omega
  | succ i ih =>
    intro hi'
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hi := scaled_sign hp v (n+1) s hs hz
    have ht := mix_step _ _ _ _ hi hy hz'
    have hn : |1000*(200*s*(P v).2.1)-2086*(200*s*(P v).1)| ≤ 7*(303*B) ∧
        |1000*(200*s*(P v).2.2)-3352*(200*s*(P v).1)| ≤ 3*(303*B) := by
      rw [hp]
      dsimp only
      ring_nf at ht ⊢
      exact ht
    rw [Function.iterate_succ_apply] at hz ⊢
    rw [pow_succ, pow_succ, mul_assoc ((200:ℤ)^i), mul_assoc ((303:ℤ)^i)]
    exact ih (P v) n (200*s) (303*B) (by positivity) hz hn.1 hn.2 (by omega)

/-- Positive upper and lower comparison using the vectors (1000,2086,3352) and (12,25,40). -/
lemma pos_bounds (hp : ∀ u, P u = (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)) (v : ℤ × ℤ × ℤ) (n : ℕ)
    (hx : 0 ≤ v.1 ∧ v.1 ≤ 2000 ∧ 0 ≤ v.2.1 ∧ v.2.1 ≤ 4172 ∧
       0 ≤ v.2.2 ∧ v.2.2 ≤ 6704) :
    0 ≤ 100^n*(P^[n] v).1 ∧ 100^n*(P^[n] v).1 ≤ 2000*309^n ∧
    0 ≤ 100^n*(P^[n] v).2.1 ∧ 100^n*(P^[n] v).2.1 ≤ 4172*309^n ∧
    0 ≤ 100^n*(P^[n] v).2.2 ∧ 100^n*(P^[n] v).2.2 ≤ 6704*309^n := by
  induction n with
  | zero => simpa only [Function.iterate_zero_apply, pow_zero, one_mul, mul_one] using hx
  | succ n ih =>
    obtain ⟨a,b,c,d,e,f⟩ := ih
    simp only [Function.iterate_succ_apply', hp, pow_succ]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [a,b,c,d,e,f]

lemma lower_growth (hp : ∀ u, P u = (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)) (v : ℤ × ℤ × ℤ) (n : ℕ)
    (hx : 480 ≤ v.1 ∧ 1000 ≤ v.2.1 ∧ 1600 ≤ v.2.2) :
    480*77^n ≤ 25^n*(P^[n] v).1 ∧ 1000*77^n ≤ 25^n*(P^[n] v).2.1 ∧
    1600*77^n ≤ 25^n*(P^[n] v).2.2 := by
  induction n with
  | zero => simpa only [Function.iterate_zero_apply, pow_zero, one_mul, mul_one] using hx
  | succ n ih =>
    obtain ⟨a,b,c⟩ := ih
    have h : (0:ℤ) < 77^n := by positivity
    simp only [Function.iterate_succ_apply', hp, pow_succ]
    refine ⟨?_,?_,?_⟩ <;> linarith only [a,b,c,h]

lemma row_growth (hr : ∀ w, R w = (w.1 + w.2.1 + 2*w.2.2, w.1 + w.2.1 + 4*w.2.2, w.2.1)) (v : ℤ × ℤ × ℤ) (n : ℕ)
    (h : 1000*|v.1|+2086*|v.2.1|+3352*|v.2.2| ≤ 8438) :
    100^n*(1000*|(R^[n] v).1|+2086*|(R^[n] v).2.1|+3352*|(R^[n] v).2.2|) ≤ 8438*309^n := by
  induction n with
  | zero => simpa only [Function.iterate_zero_apply, pow_zero, one_mul, mul_one] using h
  | succ n ih =>
    have hstep (a b c : ℤ) :
        100*(1000*|a+b+2*c|+2086*|a+b+4*c|+3352*|b|) ≤ 309*(1000*|a|+2086*|b|+3352*|c|) := by
      have h₁ := abs_add_le (a+b) (2*c)
      have h₂ := abs_add_le (a+b) (4*c)
      rw [abs_mul, abs_of_nonneg (by decide : (0:ℤ) ≤ 2)] at h₁
      rw [abs_mul, abs_of_nonneg (by decide : (0:ℤ) ≤ 4)] at h₂
      linarith only [h₁,h₂,abs_add_le a b,abs_nonneg a,abs_nonneg b,abs_nonneg c]
    have hb := mul_le_mul_of_nonneg_left
      (hstep (R^[n] v).1 (R^[n] v).2.1 (R^[n] v).2.2) (by positivity : (0:ℤ) ≤ 100^n)
    simp only [Function.iterate_succ_apply', hr, pow_succ]
    linarith only [hb,ih]

/-- A zero in the first coordinate limits the possible quotient. -/
lemma quotient_bound (hp : ∀ u, P u = (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1))
    (x y : ℤ × ℤ × ℤ) (n t : ℕ) (q : ℤ) (hq : 0 ≤ q)
    (hx : 480 ≤ x.1 ∧ 1000 ≤ x.2.1 ∧ 1600 ≤ x.2.2)
    (hy : 100^t*y.1 ≤ 2000*309^t ∧ 100^t*y.2.1 ≤ 4172*309^t ∧ 100^t*y.2.2 ≤ 6704*309^t)
    (he : (P^[n] y).1 = q*(P^[n] x).1) :
    100^t*q ≤ 5*309^t := by
  by_contra! h
  have hmul : (0:ℤ) ≤ 100^t*q := by positivity
  have hl : y.1 < q*x.1 ∧ y.2.1 < q*x.2.1 ∧ y.2.2 < q*x.2.2 := by
    obtain ⟨a,b,c⟩ := hy
    have ha := mul_le_mul_of_nonneg_left hx.1 hmul
    have hb := mul_le_mul_of_nonneg_left hx.2.1 hmul
    have hc := mul_le_mul_of_nonneg_left hx.2.2 hmul
    refine ⟨?_,?_,?_⟩ <;> apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℤ) ≤ 100^t) <;>
      linarith only [h,a,b,c,ha,hb,hc,show (0:ℤ) < 309^t by positivity]
  have hlt := (ordered hp y (q*x.1,q*x.2.1,q*x.2.2) n hl).1
  rw [scaled hp x q n] at hlt
  exact (ne_of_lt hlt) he

lemma error_bounds (hp : ∀ u, P u = (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1))
    (x z : ℤ × ℤ × ℤ) (n t : ℕ) (q : ℤ) (hq : 0 ≤ q)
    (hx : 480 ≤ x.1 ∧ 1000 ≤ x.2.1 ∧ 1600 ≤ x.2.2)
    (hx' : |1000*x.2.1-2086*x.1| ≤ 340000 ∧ |1000*x.2.2-3352*x.1| ≤ 520000)
    (hz : 0 ≤ z.1 ∧ z.1 ≤ 2000 ∧ 0 ≤ z.2.1 ∧ z.2.1 ≤ 4172 ∧
       0 ≤ z.2.2 ∧ z.2.2 ≤ 6704)
    (he : (P^[n] (P^[t] z)).1 = q*(P^[n] x).1) :
    |200^n*100^t*((P^[n] (P^[t] z)).2.1 - q*(P^[n] x).2.1)| ≤ 24500*(303^n*309^t) ∧
    |200^n*100^t*((P^[n] (P^[t] z)).2.2 - q*(P^[n] x).2.2)| ≤ 10500*(303^n*309^t) ∧
    ∀ i ≤ n, |2086*(200^i*100^t*((P^[i] (P^[t] z)).1 - q*(P^[i] x).1))| ≤
      7*(303^i*(3500000*309^t)) := by
  let y := P^[t] z
  let v := (y.1-q*x.1,y.2.1-q*x.2.1,y.2.2-q*x.2.2)
  obtain ⟨a,b,c,d,e,f⟩ := pos_bounds hp z t hz
  have hu := quotient_bound hp x y n t q hq hx ⟨b,d,f⟩ he
  have hu' : (0:ℤ) ≤ 100^t*q := by positivity
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx'.1
  obtain ⟨hx₃,hx₄⟩ := abs_le.mp hx'.2
  have h₁ : |1000*(100^t*v.2.1) - 2086*(100^t*v.1)| ≤ 7*(3500000*309^t) := by
    dsimp only [v,y]
    rw [abs_le]
    constructor <;> linarith only [a,b,c,d,hu,mul_le_mul_of_nonneg_left hx₁ hu',
      mul_le_mul_of_nonneg_left hx₂ hu']
  have h₂ : |1000*(100^t*v.2.2) - 3352*(100^t*v.1)| ≤ 3*(3500000*309^t) := by
    dsimp only [v,y]
    rw [abs_le]
    constructor <;> linarith only [a,b,e,f,hu,mul_le_mul_of_nonneg_left hx₃ hu',
      mul_le_mul_of_nonneg_left hx₄ hu']
  have hzero : (P^[n] v).1 = 0 := by
    dsimp only [v]
    rw [difference hp x y q n]
    exact sub_eq_zero.mpr he
  have hn := narrow hp v n (100^t) (3500000*309^t) (by positivity) hzero h₁ h₂
  have ht := (hn n (le_refl n)).2
  simp only [hzero, mul_zero, sub_zero] at ht
  dsimp only [v] at ht
  rw [difference hp x y q n] at ht
  obtain ⟨u₁,u₂⟩ := abs_le.mp ht.1
  obtain ⟨u₃,u₄⟩ := abs_le.mp ht.2
  dsimp only [y] at u₁ u₂ u₃ u₄
  refine ⟨?_,?_,?_⟩
  · rw [abs_le]
    constructor <;> linarith only [u₁,u₂]
  · rw [abs_le]
    constructor <;> linarith only [u₃,u₄]
  · intro i hi
    have hu₀ := (hn i hi).1
    dsimp only [v] at hu₀
    rw [difference hp x y q i] at hu₀
    exact hu₀

/-- A row determines a matrix commuting with P. Updating the row right-multiplies
the matrix by P. The row C is the first row of its adjugate. -/
lemma row_action (hp : ∀ u, P u = (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1))
    (hr : ∀ w, R w = (w.1 + w.2.1 + 2*w.2.2, w.1 + w.2.1 + 4*w.2.2, w.2.1))
    (hw : ∀ a b c x y z, W (a,b,c) (x,y,z) =
      (a*x+b*y+c*z, (b+2*c)*x+(a+4*c)*y+(b-c)*z, (2*b+2*c)*x+(4*b-2*c)*y+(a-b+4*c)*z))
    (w x : ℤ × ℤ × ℤ) :
    W (R w) x = P (W w x) ∧ W w (P x) = P (W w x) := by
  obtain ⟨a,b,c⟩ := w
  obtain ⟨d,e,f⟩ := x
  simp only [hr,hp,hw,Prod.mk.injEq]
  constructor <;> exact ⟨by ring, by ring, by ring⟩

lemma row_iter (hp : ∀ u, P u = (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1))
    (hr : ∀ w, R w = (w.1 + w.2.1 + 2*w.2.2, w.1 + w.2.1 + 4*w.2.2, w.2.1))
    (hw : ∀ a b c x y z, W (a,b,c) (x,y,z) =
      (a*x+b*y+c*z, (b+2*c)*x+(a+4*c)*y+(b-c)*z, (2*b+2*c)*x+(4*b-2*c)*y+(a-b+4*c)*z))
    (w x : ℤ × ℤ × ℤ) (t n : ℕ) :
    W (R^[t] w) (P^[n] x) = P^[n] (P^[t] (W w x)) := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply]
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        (row_action hp hr hw _ _).1, ih]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' P n (P^[t] (W w x)),
      (row_action hp hr hw _ _).2, ih]

lemma adj_step (hp : ∀ u, P u = (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1))
    (hr : ∀ w, R w = (w.1 + w.2.1 + 2*w.2.2, w.1 + w.2.1 + 4*w.2.2, w.2.1))
    (hd : ∀ w x, D w x = w.1*x.1 + w.2.1*x.2.1 + w.2.2*x.2.2)
    (hc : ∀ a b c, C (a,b,c) =
      (a^2-a*b+8*a*c-4*b^2+2*b*c+14*c^2, -a*b+b^2-2*c^2, -a*c+b^2-b*c-4*c^2))
    (w x : ℤ × ℤ × ℤ) :
    D (C (R w)) (P x) = -2 * D (C w) x := by
  obtain ⟨a,b,c⟩ := w
  obtain ⟨d,e,f⟩ := x
  simp only [hd,hr,hc,hp]
  ring

lemma adj_iter (hp : ∀ u, P u = (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1))
    (hr : ∀ w, R w = (w.1 + w.2.1 + 2*w.2.2, w.1 + w.2.1 + 4*w.2.2, w.2.1))
    (hd : ∀ w x, D w x = w.1*x.1 + w.2.1*x.2.1 + w.2.2*x.2.2)
    (hc : ∀ a b c, C (a,b,c) =
      (a^2-a*b+8*a*c-4*b^2+2*b*c+14*c^2, -a*b+b^2-2*c^2, -a*c+b^2-b*c-4*c^2))
    (w x : ℤ × ℤ × ℤ) (t : ℕ) :
    D (C (R^[t] w)) (P^[t] x) = (-2)^t * D (C w) x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      adj_step hp hr hd hc, ih, pow_succ]
    ring


lemma shape (hp : ∀ u, P u = (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)) (x : ℤ × ℤ × ℤ) (n : ℕ)
    (h : 0 < x.1 ∧ 3*x.1 ≤ 2*x.2.1 ∧ x.2.1 ≤ 3*x.1 ∧
      3*x.1 ≤ x.2.2 ∧ x.2.2 ≤ 4*x.1) :
    0 < (P^[n] x).1 ∧ 3*(P^[n] x).1 ≤ 2*(P^[n] x).2.1 ∧
      (P^[n] x).2.1 ≤ 3*(P^[n] x).1 ∧ 3*(P^[n] x).1 ≤ (P^[n] x).2.2 ∧
      (P^[n] x).2.2 ≤ 4*(P^[n] x).1 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [Function.iterate_succ_apply', hp]
    omega

lemma residue (hp : ∀ u, P u = (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)) (x : ℤ × ℤ × ℤ) (n : ℕ)
    (h : x.1%3 ≠ 0 ∧ x.2.1%3 = 0 ∧ (x.1+x.2.2)%3 = 0) :
    (P^[n] x).1%3 ≠ 0 ∧ (P^[n] x).2.1%3 = 0 ∧
    ((P^[n] x).1+(P^[n] x).2.2)%3 = 0 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [Function.iterate_succ_apply', hp]
    omega

lemma grow_from (hp : ∀ u, P u = (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)) (x : ℤ × ℤ × ℤ) (t : ℕ)
    (h : 0 < x.1 ∧ 3*x.1 ≤ 2*x.2.1 ∧ x.2.1 ≤ 3*x.1 ∧
      3*x.1 ≤ x.2.2 ∧ x.2.2 ≤ 4*x.1) :
    5^t*x.1 ≤ 2^t*(P^[t] x).1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h' := mul_le_mul_of_nonneg_left (shape hp x t h).2.1 (by positivity : (0:ℤ) ≤ 2^t)
    simp only [Function.iterate_succ_apply', hp, pow_succ]
    linarith only [ih,h']

lemma correct_small (a b e : ℤ) (t : ℕ) (ht : 9 ≤ t)
    (ha : 0 < a) (he : |e| ≤ 3*a) (hb : 5^t*a ≤ 2^t*b) :
    2*|(-2)^t*e| ≤ b := by
  have hpow : (6:ℤ)*4^t ≤ 5^t := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [pow_add, pow_add]
    linarith only [pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 4) (by decide : (4:ℤ) ≤ 5) k,
      show (0:ℤ) < 4^k by positivity]
  have h₁ := mul_le_mul_of_nonneg_right hpow ha.le
  have h₂ := mul_le_mul_of_nonneg_left he (by positivity : (0:ℤ) ≤ 4^t)
  have h₂t : (4:ℤ)^t = 2^t*2^t := by rw [← mul_pow]; rfl
  rw [h₂t] at h₁ h₂
  rw [abs_mul, abs_pow, show |(-2:ℤ)| = 2 by decide]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℤ) < 2^t)
  linarith only [h₁,h₂,hb]

/-- All three initial rows have a small correction and the same nonzero
residue as the first coordinate. This remains nonzero at every shift. -/
lemma correction (hp : ∀ u, P u = (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1))
    (hr : ∀ w, R w = (w.1 + w.2.1 + 2*w.2.2, w.1 + w.2.1 + 4*w.2.2, w.2.1))
    (hd : ∀ w x, D w x = w.1*x.1 + w.2.1*x.2.1 + w.2.2*x.2.2)
    (hc : ∀ a b c, C (a,b,c) =
      (a^2-a*b+8*a*c-4*b^2+2*b*c+14*c^2, -a*b+b^2-2*c^2, -a*c+b^2-b*c-4*c^2))
    (x w : ℤ × ℤ × ℤ) (n t : ℕ) (ht : 9 ≤ t) (hn : t ≤ n)
    (hx : 0 < x.1 ∧ 3*x.1 ≤ 2*x.2.1 ∧ x.2.1 ≤ 3*x.1 ∧
      3*x.1 ≤ x.2.2 ∧ x.2.2 ≤ 4*x.1)
    (hx' : x.1%3 ≠ 0 ∧ x.2.1%3 = 0 ∧ (x.1+x.2.2)%3 = 0)
    (hw : w = (1,0,0) ∨ w = (-3,1,1) ∨ w = (0,-1,1)) :
    2*|D (C (R^[t] w)) (P^[n] x)| ≤ (P^[n] x).1 ∧
       D (C (R^[t] w)) (P^[n] x) % 3 ≠ 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Function.iterate_add_apply, adj_iter hp hr hd hc]
  have hs := shape hp x k hx
  have hu := residue hp x k hx'
  have he : |D (C w) (P^[k] x)| ≤ 3*(P^[k] x).1 ∧ D (C w) (P^[k] x) % 3 ≠ 0 := by
    rcases hw with rfl | rfl | rfl <;> norm_num [hd,hc,abs_le] <;> omega
  refine ⟨correct_small _ _ _ t ht hs.1 he.1 (grow_from hp _ t hs), ?_⟩
  have hm (e : ℤ) (hj : e % 3 ≠ 0) (s : ℕ) : (-2)^s*e % 3 ≠ 0 := by
    induction s with
    | zero => simpa using hj
    | succ s ih =>
      rw [pow_succ', mul_assoc]
      omega
  exact hm _ he.2 t

/-- Compare the two growth rates using integer powers. Each copy of
three shifts can also pay for one common factor of two. -/
lemma gap_powers (n t d : ℕ) (hd : 3*d ≤ t) (h : 16*t+50 ≤ 5*(n+2*d)) :
    (1024:ℤ)*303^n*(309^t*309^t) ≤ 616^n*(100^t*100^t)*(2^d*2^d) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (by omega : 50+16*k+38*d ≤ 5*n)
  have ha : (1024:ℤ)^5*303^50 ≤ 616^50 := by decide
  have hb := pow_le_pow_left₀ (by positivity)
    (by decide : (303:ℤ)^16*309^10 ≤ 616^16*100^10) k
  have hc := pow_le_pow_left₀ (by positivity)
    (by decide : (303:ℤ)^38*309^30 ≤ 616^38*100^30*2^10) d
  have he := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 303) (by decide : (303:ℤ) ≤ 616) r
  have hu := mul_le_mul (mul_le_mul ha hb (by positivity) (by positivity))
    (mul_le_mul hc he (by positivity) (by positivity)) (by positivity) (by positivity)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (5:ℕ) ≠ 0)).mp
  simp only [mul_pow, ← pow_mul] at hu ⊢
  rw [Nat.mul_comm n 5, hr]
  convert hu using 1 <;> ring

lemma row_small (hr : ∀ w, R w = (w.1 + w.2.1 + 2*w.2.2, w.1 + w.2.1 + 4*w.2.2, w.2.1)) (w : ℤ × ℤ × ℤ) (t : ℕ)
    (h : 1000*|w.1|+2086*|w.2.1|+3352*|w.2.2| ≤ 8438) :
    |100^t*(R^[t] w).2.1| ≤ 5*309^t ∧ |100^t*(R^[t] w).2.2| ≤ 5*309^t := by
  have h₀ := row_growth hr w t h
  have hn : (0:ℤ) ≤ 100^t := by positivity
  have ha := mul_nonneg hn (abs_nonneg (R^[t] w).1)
  have hb := mul_nonneg hn (abs_nonneg (R^[t] w).2.1)
  have hc := mul_nonneg hn (abs_nonneg (R^[t] w).2.2)
  rw [abs_mul, abs_mul, abs_of_nonneg hn]
  constructor <;> linarith only [h₀,ha,hb,hc]

lemma error_small (a b c y z : ℤ) (n t d : ℕ) (hd : 3*d ≤ t)
    (h : 16*t+50 ≤ 5*(n+2*d))
    (ha : 480*77^n ≤ 25^n*a)
    (hb : |100^t*b| ≤ 5*309^t) (hc : |100^t*c| ≤ 5*309^t)
    (hy : |200^n*100^t*y| ≤ 24500*(303^n*309^t))
    (hz : |200^n*100^t*z| ≤ 10500*(303^n*309^t)) :
    2*|b*y+c*z| < a*(2^d*2^d) := by
  have hy' := mul_le_mul hb hy (abs_nonneg _) (by positivity)
  have hz' := mul_le_mul hc hz (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hy' hz'
  have he : |200^n*(100^t*100^t)*(b*y+c*z)| ≤ 175000*(303^n*(309^t*309^t)) := by
    rw [show 200^n*(100^t*100^t)*(b*y+c*z) =
      100^t*b*(200^n*100^t*y) + 100^t*c*(200^n*100^t*z) by ring]
    apply (abs_add_le _ _).trans
    linarith only [hy',hz']
  have hs : (0:ℤ) < 200^n*(100^t*100^t) := by positivity
  rw [abs_mul,abs_of_nonneg hs.le] at he
  apply lt_of_mul_lt_mul_left _ hs.le
  have hu := mul_le_mul_of_nonneg_left (gap_powers n t d hd h)
    (by decide : (0:ℤ) ≤ 480)
  have hv := mul_le_mul_of_nonneg_left ha
    (by positivity : (0:ℤ) ≤ 8^n*(100^t*100^t)*(2^d*2^d))
  rw [show (616:ℤ)^n = 8^n*77^n by rw [← mul_pow]; rfl] at hu
  rw [show (200:ℤ)^n = 8^n*25^n by rw [← mul_pow]; rfl] at he ⊢
  have ht : (0:ℤ) < 303^n*(309^t*309^t) := by positivity
  linarith only [he,hu,hv,ht]

lemma scale_powers (t i : ℕ) (ht : 40 ≤ t) (hi : 2*t ≤ i+6) :
    (50:ℤ)*309^t ≤ 2^i*100^t := by
  have h : (3200:ℤ)*309^t ≤ 400^t := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [pow_add, pow_add]
    have hp : (3200:ℤ)*309^40 ≤ 400^40 := by decide
    rw [← mul_assoc]
    exact mul_le_mul hp (pow_le_pow_left₀ (by decide) (by decide) k)
      (by positivity) (by positivity)
  have h₂ : (400:ℤ)^t = 2^(2*t)*100^t := by
    rw [pow_mul, ← mul_pow]
    rfl
  have hw := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hi)
    (by positivity : (0:ℤ) ≤ 100^t)
  rw [pow_add] at hw
  rw [h₂] at h
  linarith only [hw,h]

/-- A later exact quotient must equal the nearest integer at any earlier
admissible starting position of the same parity. -/
lemma rounding (x y q : ℤ) (i t : ℕ) (ht : 40 ≤ t) (hi : 2*t ≤ i+6)
    (hx : 480*77^i ≤ 25^i*x)
    (he : |2086*(200^i*100^t*(y-q*x))| ≤ 7*(303^i*(3500000*309^t))) :
    (2*y+x)/(2*x) = q := by
  have hs : (0:ℤ) < 200^i*100^t := by positivity
  have hw := mul_le_mul_of_nonneg_left (scale_powers t i ht hi)
    (by positivity : (0:ℤ) ≤ 480*303^i)
  have hv := mul_le_mul_of_nonneg_left hx (by positivity : (0:ℤ) ≤ 8^i*100^t)
  have hw' := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 606) (by decide : (606:ℤ) ≤ 616) i)
    (by positivity : (0:ℤ) ≤ 480*100^t)
  rw [show (606:ℤ)^i = 2^i*303^i by rw [← mul_pow]; rfl,
      show (616:ℤ)^i = 8^i*77^i by rw [← mul_pow]; rfl] at hw'
  have hh : (200:ℤ)^i = 8^i*25^i := by rw [← mul_pow]; rfl
  have hv' : (0:ℤ) < 303^i*309^t := by positivity
  have hn : 2*|y-q*x| < x := by
    rw [abs_mul, abs_mul, abs_of_nonneg hs.le, abs_of_nonneg (by decide : (0:ℤ) ≤ 2086)] at he
    apply lt_of_mul_lt_mul_left _ hs.le
    rw [hh] at he ⊢
    linarith only [he,hw,hv,hw',hv']
  have hm := abs_nonneg (y-q*x)
  rw [Int.ediv_eq_iff_of_pos (by omega : 0 < 2*x)]
  constructor <;> linarith only [hn,le_abs_self (y-q*x),neg_le_abs (y-q*x)]

/-- Every three transitions supply another factor of two to the entire row. -/
lemma row_factor (hr : ∀ w, R w = (w.1 + w.2.1 + 2*w.2.2, w.1 + w.2.1 + 4*w.2.2, w.2.1)) (w : ℤ × ℤ × ℤ) (t d : ℕ) (hd : 3*d ≤ t) :
    (2:ℤ)^d ∣ (R^[t] w).1 ∧ (2:ℤ)^d ∣ (R^[t] w).2.1 ∧ (2:ℤ)^d ∣ (R^[t] w).2.2 := by
  induction d generalizing t with
  | zero => simp
  | succ d ih =>
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := ih (t-3) (by omega)
    have h : t = (t-3)+1+1+1 := by omega
    rw [h]
    simp only [Function.iterate_succ_apply', hr, ha, hb, hc, pow_succ]
    exact ⟨⟨3*a+6*b+10*c,by ring⟩,⟨4*a+7*b+14*c,by ring⟩,⟨a+3*b+3*c,by ring⟩⟩

lemma quadratic_factor (a b c q g : ℤ) (ha : g ∣ a) (hb : g ∣ b) (hc : g ∣ c) (hq : g ∣ q) :
    g*g ∣ (3*a-b+8*c-q)*q-(3*a^2-2*a*b+16*a*c-5*b^2-2*b*c+12*c^2) := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  obtain ⟨z,rfl⟩ := hc
  obtain ⟨l,rfl⟩ := hq
  exact ⟨(3*u-v+8*z-l)*l-(3*u^2-2*u*v+16*u*z-5*v^2-2*v*z+12*z^2),by ring⟩

/-- At an exact multiple, the first coordinate times the square
of the common factor divides the error after one
more application of the shift, minus the adjugate correction. -/
lemma gap_obstruction (hw : ∀ a b c x y z, W (a,b,c) (x,y,z) =
      (a*x+b*y+c*z, (b+2*c)*x+(a+4*c)*y+(b-c)*z, (2*b+2*c)*x+(4*b-2*c)*y+(a-b+4*c)*z))
    (hd : ∀ w x, D w x = w.1*x.1 + w.2.1*x.2.1 + w.2.2*x.2.2)
    (hc : ∀ a b c, C (a,b,c) =
      (a^2-a*b+8*a*c-4*b^2+2*b*c+14*c^2, -a*b+b^2-2*c^2, -a*c+b^2-b*c-4*c^2))
    (w x y : ℤ × ℤ × ℤ) (q g : ℤ)
    (hg : g ∣ w.1 ∧ g ∣ w.2.1 ∧ g ∣ w.2.2) (hq : g ∣ q)
    (hy : y = W w x) (h : y.1 = q*x.1) :
    x.1*(g*g) ∣ (w.2.1*(y.2.1-q*x.2.1) + w.2.2*(y.2.2-q*x.2.2)) - D (C w) x := by
  subst y
  obtain ⟨a,b,c⟩ := w
  obtain ⟨u,v,z⟩ := x
  simp only [hw,hc,hd] at h ⊢
  obtain ⟨k,hk⟩ := quadratic_factor a b c q g hg.1 hg.2.1 hg.2.2 hq
  refine ⟨k, ?_⟩
  rw [mul_assoc u (g*g) k, ← hk]
  have he := congrArg (fun k : ℤ => (2*a-b+8*c-q)*k) h
  linarith only [he]

lemma between_zero (a b c : ℤ) (h : a ∣ b-c) (h₁ : 2*|b| < a) (h₂ : 2*|c| ≤ a)
    (hb : 3 ∣ b) (hc : c%3 ≠ 0) : False := by
  have hn : b-c ≠ 0 := by
    intro he
    have ht := Int.emod_eq_zero_of_dvd hb
    omega
  have hd : a ≤ |b-c| := Int.le_of_dvd (abs_pos.mpr hn) (by
    by_cases ht : 0 ≤ b-c
    · rwa [abs_of_nonneg ht]
    · rw [abs_of_neg (lt_of_not_ge ht)]
      obtain ⟨k,hk⟩ := h
      exact ⟨-k, by rw [hk, mul_neg]⟩)
  have ha := abs_sub_le b 0 c
  rw [sub_zero, zero_sub, abs_neg] at ha
  omega

lemma divisible_error (x y : ℤ × ℤ × ℤ) (q b c : ℤ)
    (hx : x.1%3 ≠ 0 ∧ x.2.1%3 = 0 ∧ (x.1+x.2.2)%3 = 0)
    (hy : y.1%3 ≠ 0 ∧ y.2.1%3 = 0 ∧ (y.1+y.2.2)%3 = 0)
    (he : y.1 = q*x.1) :
    3 ∣ b*(y.2.1-q*x.2.1)+c*(y.2.2-q*x.2.2) := by
  have h₁ : 3 ∣ y.2.1-q*x.2.1 := dvd_sub (Int.dvd_of_emod_eq_zero hy.2.1)
      (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hx.2.1) q)
  have h₂ : 3 ∣ y.2.2-q*x.2.2 := by
    rw [show y.2.2-q*x.2.2 = (y.1+y.2.2)-q*(x.1+x.2.2) by rw [he]; ring]
    exact dvd_sub (Int.dvd_of_emod_eq_zero hy.2.2)
      (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hx.2.2) q)
  exact dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _)

/-- For a two-step shift count t, divisibility is impossible as soon as
5(n+2d) ≥ 16t+50, where 3d ≤ t and 2^d divides the quotient. The four seed choices cover both parities of each index. -/
lemma tail_case (hp : ∀ u, P u = (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1))
    (hr : ∀ w, R w = (w.1 + w.2.1 + 2*w.2.2, w.1 + w.2.1 + 4*w.2.2, w.2.1))
    (hw : ∀ a b c x y z, W (a,b,c) (x,y,z) =
      (a*x+b*y+c*z, (b+2*c)*x+(a+4*c)*y+(b-c)*z, (2*b+2*c)*x+(4*b-2*c)*y+(a-b+4*c)*z))
    (hd : ∀ w x, D w x = w.1*x.1 + w.2.1*x.2.1 + w.2.2*x.2.2)
    (hc : ∀ a b c, C (a,b,c) =
      (a^2-a*b+8*a*c-4*b^2+2*b*c+14*c^2, -a*b+b^2-2*c^2, -a*c+b^2-b*c-4*c^2))
    (x z w : ℤ × ℤ × ℤ) (n t d : ℕ) (q : ℤ) (hq : 0 ≤ q)
    (ht : 9 ≤ t) (hd' : 3*d ≤ t) (hg : (2:ℤ)^d ∣ q) (hn : 16*t+50 ≤ 5*(n+2*d))
    (h₀ : (x = (628,1248,1976) ∨ x = (1340,3132,5008)))
    (h₁ : z = (628,1248,1976) ∨ z = (1340,3132,5008) ∨ z = (1876,3852,6248))
    (h₂ : w = (1,0,0) ∨ w = (-3,1,1) ∨ w = (0,-1,1))
    (hwz : W w x = z) :
    (P^[n] (P^[t] z)).1 ≠ q*(P^[n] x).1 := by
  intro he
  have hs : 0 < x.1 ∧ 3*x.1 ≤ 2*x.2.1 ∧ x.2.1 ≤ 3*x.1 ∧
      3*x.1 ≤ x.2.2 ∧ x.2.2 ≤ 4*x.1 := by rcases h₀ with rfl | rfl <;> decide
  have hu : x.1%3 ≠ 0 ∧ x.2.1%3 = 0 ∧ (x.1+x.2.2)%3 = 0 := by
    rcases h₀ with rfl | rfl <;> decide
  have hv : z.1%3 ≠ 0 ∧ z.2.1%3 = 0 ∧ (z.1+z.2.2)%3 = 0 := by
    rcases h₁ with rfl | rfl | rfl <;> decide
  have hx : 480 ≤ x.1 ∧ 1000 ≤ x.2.1 ∧ 1600 ≤ x.2.2 := by
    rcases h₀ with rfl | rfl <;> decide
  have hx' : |1000*x.2.1-2086*x.1| ≤ 340000 ∧ |1000*x.2.2-3352*x.1| ≤ 520000 := by
    rcases h₀ with rfl | rfl <;> decide
  have hz : 0 ≤ z.1 ∧ z.1 ≤ 2000 ∧ 0 ≤ z.2.1 ∧ z.2.1 ≤ 4172 ∧
      0 ≤ z.2.2 ∧ z.2.2 ≤ 6704 := by rcases h₁ with rfl | rfl | rfl <;> decide
  have hrow : 1000*|w.1|+2086*|w.2.1|+3352*|w.2.2| ≤ 8438 := by
    rcases h₂ with rfl | rfl | rfl <;> decide
  have hw' : P^[n] (P^[t] z) = W (R^[t] w) (P^[n] x) := by
    rw [row_iter hp hr hw, hwz]
  have hdiv := gap_obstruction hw hd hc _ _ _ q _ (row_factor hr w t d hd') hg hw' he
  have err := error_bounds hp x z n t q hq hx hx' hz he
  have co := correction hp hr hd hc x w n t ht (by omega) hs hu h₂
  have rr := row_small hr w t hrow
  refine between_zero _ _ _ hdiv ?_ ?_ ?_ co.2
  · exact error_small _ _ _ _ _ n t d hd' hn (lower_growth hp x n hx).1 rr.1 rr.2 err.1 err.2.1
  · have hone : (1:ℤ) ≤ 2^d*2^d := by
      have hpw : (0:ℤ) < 2^d*2^d := by positivity
      omega
    have hu' := mul_le_mul_of_nonneg_left hone (shape hp x n hs).1.le
    rw [mul_one] at hu'
    exact co.1.trans hu'
  · exact divisible_error _ _ q _ _ (residue hp x n hu)
      (residue hp _ n (residue hp z t hv)) he

lemma tested {α : Type} (U : α → α) (ok : α → Bool) (a : α) (n : ℕ)
    (ht : ((fun s : Bool × α => (s.1 && ok s.2, U s.2))^[n] (true,a)).1 = true) :
    ∀ i < n, ok (U^[i] a) = true := by
  let F := fun s : Bool × α => (s.1 && ok s.2, U s.2)
  have run (k : ℕ) : (F^[k] (true,a)).2 = U^[k] a := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' U]
      exact congrArg U ih
  change (F^[n] (true,a)).1 = true at ht
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at ht
    change ((F^[n] (true,a)).1 && ok (F^[n] (true,a)).2) = true at ht
    rw [Bool.and_eq_true, run] at ht
    intro i hi
    rcases Nat.lt_or_eq_of_le (by omega : i ≤ n) with h | rfl
    · exact ih ht.1 i h
    · exact ht.2

lemma sweep (V : ℕ → ℤ × ℤ × ℤ) (hv : ∀ m, 12 ≤ m → V (m+2) = P (V m)) (m k : ℕ) (hm : 12 ≤ m) :
    V (m+2*k) = P^[k] (V m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show m+2*(k+1) = (m+2*k)+2 by omega, hv _ (by omega), ih,
      Function.iterate_succ_apply']

lemma avoid_multiple (a b q l : ℤ) (h : q*a < b ∧ b < (q+1)*a)
    (he : b = l*a) : False := by
  have ha : 0 < a := by linarith only [h.1,h.2]
  rw [he] at h
  rw [mul_lt_mul_iff_left₀ ha, mul_lt_mul_iff_left₀ ha] at h
  omega

lemma from_box (hp : ∀ u, P u = (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)) {good : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → Bool}
    (hgood : ∀ a b, good a b =
      (let q := b.1 / a.1
       decide (q*a.1 < b.1 ∧ q*a.2.1 < b.2.1 ∧ q*a.2.2 < b.2.2 ∧
         b.1 < (q+1)*a.1 ∧ b.2.1 < (q+1)*a.2.1 ∧ b.2.2 < (q+1)*a.2.2)))
    (x y : ℤ × ℤ × ℤ) (h : good x y = true) (k : ℕ) (l : ℤ) :
    (P^[k] y).1 ≠ l*(P^[k] x).1 := by
  rw [hgood] at h
  simp only [decide_eq_true_eq] at h
  let q := y.1 / x.1
  have h₁ := (ordered hp (q*x.1,q*x.2.1,q*x.2.2) y k
    ⟨h.1,h.2.1,h.2.2.1⟩).1
  have h₂ := (ordered hp y ((q+1)*x.1,(q+1)*x.2.1,(q+1)*x.2.2) k h.2.2.2).1
  rw [scaled hp x q k] at h₁
  rw [scaled hp x (q+1) k] at h₂
  exact fun he => avoid_multiple _ _ q l ⟨h₁,h₂⟩ he

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
lemma interval_check4084 :
    let P := fun u : ℕ × ℕ × ℕ => (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)
    let good := fun a b : ℕ × ℕ × ℕ =>
      let q := b.1 / a.1
      decide (q*a.1 < b.1 ∧ q*a.2.1 < b.2.1 ∧ q*a.2.2 < b.2.2 ∧
        b.1 < (q+1)*a.1 ∧ b.2.1 < (q+1)*a.2.1 ∧ b.2.2 < (q+1)*a.2.2)
    let update := fun u : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
      (P u.1, P u.2.1, P u.2.2.2, P (P u.2.2.1))
    let test := fun u : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
      good u.1 u.2.2.1 && good u.2.1 u.2.2.2
    let start : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) := ((1604560,3346992,5378528), (3911840,8160672,13112224),
      (3379621760,7050331776,11328286336), (4277954560,8924376192,14339441024))
    ((fun u : Bool × ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) =>
      (u.1 && test u.2, update u.2))^[4084] (true,start)).1 = true := by
  decide +kernel

lemma certify_boxes (hp : ∀ u, P u = (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)) (V : ℕ → ℤ × ℤ × ℤ) (hv : ∀ m, 12 ≤ m → V (m+2) = P (V m)) (hstart : V 26 = (1604560,3346992,5378528) ∧ V 27 = (3911840,8160672,13112224) ∧
       V 39 = (3379621760,7050331776,11328286336) ∧ V 40 = (4277954560,8924376192,14339441024))
    {good : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → Bool} (hgood : ∀ a b, good a b =
      (let q := b.1 / a.1
       decide (q*a.1 < b.1 ∧ q*a.2.1 < b.2.1 ∧ q*a.2.2 < b.2.2 ∧
         b.1 < (q+1)*a.1 ∧ b.2.1 < (q+1)*a.2.1 ∧ b.2.2 < (q+1)*a.2.2)))
    (h : ℕ) (hl : 13 ≤ h) (hh : h ≤ 4096) :
    good (V (2*h)) (V (3*h)) = true ∧ good (V (2*h+1)) (V (3*h+1)) = true := by
  let N := fun u : ℕ × ℕ × ℕ => (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)
  let ok := fun a b : ℕ × ℕ × ℕ =>
      let q := b.1 / a.1
      decide (q*a.1 < b.1 ∧ q*a.2.1 < b.2.1 ∧ q*a.2.2 < b.2.2 ∧
        b.1 < (q+1)*a.1 ∧ b.2.1 < (q+1)*a.2.1 ∧ b.2.2 < (q+1)*a.2.2)
  let update := fun u : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
      (N u.1, N u.2.1, N u.2.2.2, N (N u.2.2.1))
  let test := fun u : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
      ok u.1 u.2.2.1 && ok u.2.1 u.2.2.2
  let start : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) := ((1604560,3346992,5378528), (3911840,8160672,13112224),
      (3379621760,7050331776,11328286336), (4277954560,8924376192,14339441024))
  let E := fun a : ℕ × ℕ × ℕ => ((a.1:ℤ),(a.2.1:ℤ),(a.2.2:ℤ))
  have next (a : ℕ × ℕ × ℕ) : E (N a) = P (E a) := by
    rw [hp]
    dsimp only [E,N]
    push_cast
    rfl
  have compat (a b : ℕ × ℕ × ℕ) (hab : ok a b = true) : good (E a) (E b) = true := by
    rw [hgood]
    simp only [ok,E,decide_eq_true_eq] at hab ⊢
    exact_mod_cast hab
  have row (i : ℕ) :
      E (update^[i] start).1 = V (26+2*i) ∧
      E (update^[i] start).2.1 = V (27+2*i) ∧
      E (update^[i] start).2.2.1 = V (39+3*i) ∧
      E (update^[i] start).2.2.2 = V (40+3*i) := by
    induction i with
    | zero =>
      obtain ⟨a,b,c,d⟩ := hstart
      exact ⟨a.symm,b.symm,c.symm,d.symm⟩
    | succ i ih =>
      obtain ⟨a,b,c,d⟩ := ih
      rw [Function.iterate_succ_apply']
      dsimp only [update]
      rw [next,next,next,next,next,a,b,c,d]
      rw [show 26+2*(i+1) = (26+2*i)+2 by omega,
          show 27+2*(i+1) = (27+2*i)+2 by omega,
          show 39+3*(i+1) = (40+3*i)+2 by omega,
          show 40+3*(i+1) = ((39+3*i)+2)+2 by omega]
      exact ⟨(hv _ (by omega)).symm,(hv _ (by omega)).symm,(hv _ (by omega)).symm,
        by rw [hv (39+3*i+2) (by omega),hv (39+3*i) (by omega)]⟩
  have result := tested update test start 4084 interval_check4084 (h-13) (by omega)
  dsimp only [test] at result
  rw [Bool.and_eq_true] at result
  have h₁ := compat _ _ result.1
  have h₂ := compat _ _ result.2
  obtain ⟨a,b,c,d⟩ := row (h-13)
  rw [a,c,show 26+2*(h-13) = 2*h by omega,show 39+3*(h-13) = 3*h by omega] at h₁
  rw [b,d,show 27+2*(h-13) = 2*h+1 by omega,show 40+3*(h-13) = 3*h+1 by omega] at h₂
  exact ⟨h₁,h₂⟩

/- The first twelve gaps have a few early crossings, so use the common
starting indices 26 and 27, checking all earlier pairs separately. -/
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma early_check :
    let P := fun u : ℤ × ℤ × ℤ => (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)
    let U := fun m : ℕ => P^[m/2-6] (if m%2 = 0 then ((628,1248,1976) : ℤ × ℤ × ℤ) else (1340,3132,5008))
    let good := fun a b : ℤ × ℤ × ℤ =>
      let q := b.1 / a.1
      decide (q*a.1 < b.1 ∧ q*a.2.1 < b.2.1 ∧ q*a.2.2 < b.2.2 ∧
        b.1 < (q+1)*a.1 ∧ b.2.1 < (q+1)*a.2.1 ∧ b.2.2 < (q+1)*a.2.2)
    (U 26 = (1604560,3346992,5378528) ∧ U 27 = (3911840,8160672,13112224) ∧
     U 39 = (3379621760,7050331776,11328286336) ∧ U 40 = (4277954560,8924376192,14339441024)) ∧
    (∀ i : Fin 8, ∀ k : Fin 12, ¬ (U (18+i.val)).1 ∣ (U (18+i.val+(k.val+1))).1) ∧
    (∀ k : Fin 12, good (U 26) (U (26+(k.val+1))) = true ∧
      good (U 27) (U (27+(k.val+1))) = true) := by
  decide +kernel

lemma seeded (V : ℕ → ℤ × ℤ × ℤ) (hv : ∀ m, 12 ≤ m → V (m+2) = P (V m)) (hseed : V 12 = (628,1248,1976) ∧ V 13 = (1340,3132,5008)) (m : ℕ) (hm : 12 ≤ m) :
    V m = P^[m/2-6] (if m%2 = 0 then (628,1248,1976) else (1340,3132,5008)) := by
  split
  · rw [← hseed.1, ← sweep V hv 12 _ (by decide)]
    congr 1
    omega
  · rw [← hseed.2, ← sweep V hv 13 _ (by decide)]
    congr 1
    omega

lemma propagate (hp : ∀ u, P u = (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)) (V : ℕ → ℤ × ℤ × ℤ) (hv : ∀ m, 12 ≤ m → V (m+2) = P (V m))
    {good : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → Bool} (hgood : ∀ a b, good a b =
      (let q := b.1 / a.1
       decide (q*a.1 < b.1 ∧ q*a.2.1 < b.2.1 ∧ q*a.2.2 < b.2.2 ∧
         b.1 < (q+1)*a.1 ∧ b.2.1 < (q+1)*a.2.1 ∧ b.2.2 < (q+1)*a.2.2)))
    (m b h : ℕ) (hm : b ≤ m) (hb : 12 ≤ b) (q : ℤ)
    (h₁ : good (V b) (V (b+h)) = true) (h₂ : good (V (b+1)) (V (b+1+h)) = true) :
    (V (m+h)).1 ≠ q*(V m).1 := by
  let k := (m-b)/2
  have aux (a : ℕ) (ha : 12 ≤ a) (hu : m = a+2*k) (hg : good (V a) (V (a+h)) = true) :
      (V (m+h)).1 ≠ q*(V m).1 := by
    rw [show m+h = (a+h)+2*k by omega, hu, sweep V hv _ _ (by omega),sweep V hv _ _ ha]
    exact from_box hp hgood _ _ hg k q
  rcases (show m = b+2*k ∨ m = (b+1)+2*k by dsimp [k]; omega) with h₃ | h₃
  · exact aux b hb h₃ h₁
  · exact aux (b+1) (by omega) h₃ h₂

/-- This entire interval of gaps is unconditional. The starting index
is arbitrary in the near window. -/
lemma finite_gaps (hp : ∀ u, P u = (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)) (V : ℕ → ℤ × ℤ × ℤ) (hv : ∀ m, 12 ≤ m → V (m+2) = P (V m)) (hseed : V 12 = (628,1248,1976) ∧ V 13 = (1340,3132,5008))
    (m h : ℕ) (hm : 18 ≤ m) (hh : 1 ≤ h) (hw : 2*h ≤ m) (hl : h ≤ 4096)
    (q : ℤ) : (V (m+h)).1 ≠ q*(V m).1 := by
  have ep : P = fun u : ℤ × ℤ × ℤ => (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1) := funext hp
  subst P
  let P := fun u : ℤ × ℤ × ℤ => (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)
  let U := fun m : ℕ => P^[m/2-6] (if m%2 = 0 then ((628,1248,1976) : ℤ × ℤ × ℤ) else (1340,3132,5008))
  let good := fun a b : ℤ × ℤ × ℤ =>
      let q := b.1 / a.1
      decide (q*a.1 < b.1 ∧ q*a.2.1 < b.2.1 ∧ q*a.2.2 < b.2.2 ∧
        b.1 < (q+1)*a.1 ∧ b.2.1 < (q+1)*a.2.1 ∧ b.2.2 < (q+1)*a.2.2)
  have hg : ∀ a b, good a b =
      (let q := b.1 / a.1
       decide (q*a.1 < b.1 ∧ q*a.2.1 < b.2.1 ∧ q*a.2.2 < b.2.2 ∧
         b.1 < (q+1)*a.1 ∧ b.2.1 < (q+1)*a.2.1 ∧ b.2.2 < (q+1)*a.2.2)) := by
    intros
    rfl
  have eu (j : ℕ) (hj : 12 ≤ j) : V j = U j := seeded V hv hseed j hj
  have check := early_check
  change (U 26 = _ ∧ U 27 = _ ∧ U 39 = _ ∧ U 40 = _) ∧
    (∀ i : Fin 8, ∀ k : Fin 12, ¬ (U (18+i.val)).1 ∣ (U (18+i.val+(k.val+1))).1) ∧
    (∀ k : Fin 12, good (U 26) (U (26+(k.val+1))) = true ∧
      good (U 27) (U (27+(k.val+1))) = true) at check
  by_cases hs : h ≤ 12
  · let k : Fin 12 := ⟨h-1,by omega⟩
    have ek : k.val+1 = h := by dsimp [k]; omega
    by_cases ha : m < 26
    · let i : Fin 8 := ⟨m-18,by omega⟩
      have he := check.2.1 i k
      rw [ek,show 18+i.val = m by dsimp [i]; omega] at he
      rw [eu (m+h) (by omega),eu m (by omega)]
      intro hj
      exact he ⟨q, hj.trans (mul_comm _ _)⟩
    have he := check.2.2 k
    rw [ek] at he
    apply propagate (P := P) (fun _ => rfl) V hv hg m 26 h (by omega) (by decide) q
    · rw [eu 26 (by decide),eu (26+h) (by omega)]
      exact he.1
    · rw [eu (26+1) (by decide),eu (26+1+h) (by omega)]
      exact he.2
  have hb : V 26 = (1604560,3346992,5378528) ∧ V 27 = (3911840,8160672,13112224) ∧
       V 39 = (3379621760,7050331776,11328286336) ∧ V 40 = (4277954560,8924376192,14339441024) := by
    rw [eu 26 (by decide),eu 27 (by decide),eu 39 (by decide),eu 40 (by decide)]
    exact check.1
  have hpair := certify_boxes (P := P) (fun _ => rfl) V hv hb hg h (by omega) hl
  apply propagate (P := P) (fun _ => rfl) V hv hg m (2*h) h hw (by omega) q
  · rw [show 2*h+h = 3*h by omega]
    exact hpair.1
  · rw [show 2*h+1+h = 3*h+1 by omega]
    exact hpair.2

/-- Remove the predictable factor 16 when advancing by 24 indices.
The resulting matrix is the identity modulo four. -/
lemma shift24 (hp : ∀ u, P u = (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)) {M : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ}
    (hm : ∀ a, M a = (9301*a.1+11772*a.2.1+3816*a.2.2,19404*a.1+24565*a.2.1+7956*a.2.2,
                       31176*a.1+39456*a.2.1+12793*a.2.2)) (x : ℤ × ℤ × ℤ) :
    P^[12] x = (16*(M x).1,16*(M x).2.1,16*(M x).2.2) := by
  have three (v : ℤ × ℤ × ℤ) :
      P^[3] v = (6*v.1+8*v.2.1+2*v.2.2,12*v.1+14*v.2.1+6*v.2.2,20*v.1+28*v.2.1+6*v.2.2) := by
    change P (P (P v)) = _
    simp only [hp, Prod.mk.injEq]
    exact ⟨by ring,by ring,by ring⟩
  change P^[3] (P^[3] (P^[3] (P^[3] x))) = _
  simp only [three,hm,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

lemma linear_shift {M : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ}
    (hm : ∀ a, M a = (9301*a.1+11772*a.2.1+3816*a.2.2,19404*a.1+24565*a.2.1+7956*a.2.2,
                       31176*a.1+39456*a.2.1+12793*a.2.2)) (x y : ℤ × ℤ × ℤ) (s : ℤ) (n : ℕ) :
    M^[n] (x.1+s*y.1,x.2.1+s*y.2.1,x.2.2+s*y.2.2) =
      ((M^[n] x).1+s*(M^[n] y).1,(M^[n] x).2.1+s*(M^[n] y).2.1,
       (M^[n] x).2.2+s*(M^[n] y).2.2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply',ih,hm,Prod.mk.injEq]
    exact ⟨by ring,by ring,by ring⟩

lemma stable_four {M : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ}
    (hm : ∀ a, M a = (9301*a.1+11772*a.2.1+3816*a.2.2,19404*a.1+24565*a.2.1+7956*a.2.2,
                       31176*a.1+39456*a.2.1+12793*a.2.2)) (x : ℤ × ℤ × ℤ) (n : ℕ) :
    ((M^[n] x).1-x.1)%4 = 0 ∧ ((M^[n] x).2.1-x.2.1)%4 = 0 ∧
    ((M^[n] x).2.2-x.2.2)%4 = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply',hm]
    omega

lemma stable_class {M : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ}
    (hm : ∀ a, M a = (9301*a.1+11772*a.2.1+3816*a.2.2,19404*a.1+24565*a.2.1+7956*a.2.2,
                       31176*a.1+39456*a.2.1+12793*a.2.2)) (x : ℤ × ℤ × ℤ) (hx : x.1%8 = 0 ∧ x.2.1%4 = 2 ∧ x.2.2%2 = 0) (n : ℕ) :
    (M^[n] x).1%8 = 0 ∧ (M^[n] x).2.1%4 = 2 ∧ (M^[n] x).2.2%2 = 0 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    simp only [Function.iterate_succ_apply',hm]
    omega

/-- On each of the four exceptional classes, a jump of 2^d blocks
changes the normalized first entry by an odd multiple of 2^(d+3). -/
lemma jump {M : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ}
    (hm : ∀ a, M a = (9301*a.1+11772*a.2.1+3816*a.2.2,19404*a.1+24565*a.2.1+7956*a.2.2,
                       31176*a.1+39456*a.2.1+12793*a.2.2)) (x : ℤ × ℤ × ℤ) (hx : x.1%8 = 0 ∧ x.2.1%4 = 2 ∧ x.2.2%2 = 0) (d : ℕ) :
    ∃ y : ℤ × ℤ × ℤ, y.1%2 = 1 ∧ M^[2^d] x =
      (x.1+2^(d+3)*y.1,x.2.1+2^(d+3)*y.2.1,x.2.2+2^(d+3)*y.2.2) := by
  induction d with
  | zero =>
    refine ⟨(((M x).1-x.1)/8,((M x).2.1-x.2.1)/8,((M x).2.2-x.2.2)/8),?_⟩
    simp only [pow_zero,Function.iterate_one,hm,Prod.mk.injEq]
    norm_num
    omega
  | succ d ih =>
    obtain ⟨y,hy,hu⟩ := ih
    let z := M^[2^d] y
    have hf := stable_four hm y (2^d)
    let u := ((y.1+z.1)/2,(y.2.1+z.2.1)/2,(y.2.2+z.2.2)/2)
    have he : u.1%2 = 1 ∧ 2*u.1 = y.1+z.1 ∧ 2*u.2.1 = y.2.1+z.2.1 ∧
        2*u.2.2 = y.2.2+z.2.2 := by
      dsimp only [u,z]
      omega
    refine ⟨u,he.1,?_⟩
    rw [pow_succ (2:ℕ) d, Nat.mul_two, Function.iterate_add_apply, hu,
      linear_shift hm x y,hu,show d+1+3=d+3+1 by omega,pow_succ (2:ℤ) (d+3)]
    change (x.1+2^(d+3)*y.1+2^(d+3)*z.1,
      x.2.1+2^(d+3)*y.2.1+2^(d+3)*z.2.1,
      x.2.2+2^(d+3)*y.2.2+2^(d+3)*z.2.2) = _
    simp only [Prod.mk.injEq, mul_assoc,he.2.1,he.2.2.1,he.2.2.2]
    exact ⟨by ring,by ring,by ring⟩

lemma many_jumps {M : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ}
    (hm : ∀ a, M a = (9301*a.1+11772*a.2.1+3816*a.2.2,19404*a.1+24565*a.2.1+7956*a.2.2,
                       31176*a.1+39456*a.2.1+12793*a.2.2)) (x : ℤ × ℤ × ℤ) (hx : x.1%8 = 0 ∧ x.2.1%4 = 2 ∧ x.2.2%2 = 0) (d k : ℕ) :
    ∃ b : ℤ, (M^[2^d*k] x).1 = x.1 + 2^(d+3)*((k:ℤ)+2*b) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨y,hy,hu⟩ := jump hm (M^[2^d*k] x) (stable_class hm x hx _) d
    have h : y.1 = 1 + 2*(y.1/2) := by omega
    refine ⟨b+y.1/2,?_⟩
    rw [Nat.mul_succ, Nat.add_comm (2^d*k), Function.iterate_add_apply, hu]
    dsimp only
    rw [hb, Nat.cast_succ]
    have he := congrArg (fun a : ℤ => 2^(d+3)*a) h
    linarith only [he]

lemma spacing {M : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ}
    (hm : ∀ a, M a = (9301*a.1+11772*a.2.1+3816*a.2.2,19404*a.1+24565*a.2.1+7956*a.2.2,
                       31176*a.1+39456*a.2.1+12793*a.2.2)) (x : ℤ × ℤ × ℤ) (hx : x.1%8 = 0 ∧ x.2.1%4 = 2 ∧ x.2.2%2 = 0) (l k : ℕ)
    (hd : (2:ℤ)^(l+3) ∣ (M^[k] x).1-x.1) : 2^l ∣ k := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h₀ : (2:ℤ)^(l+3) ∣ (M^[k] x).1-x.1 :=
      dvd_trans (pow_dvd_pow _ (by omega : l+3 ≤ l+1+3)) hd
    obtain ⟨j,hj⟩ := ih h₀
    obtain ⟨t,ht⟩ := many_jumps hm x hx l j
    obtain ⟨a,ha⟩ := hd
    rw [hj,ht,show l+1+3=l+3+1 by omega,pow_succ (2:ℤ) (l+3)] at ha
    have he : (j:ℤ)+2*t = 2*a := by
      apply mul_left_cancel₀ (by positivity : (2:ℤ)^(l+3) ≠ 0)
      linarith only [ha]
    have hev : 2 ∣ j := by omega
    rw [pow_succ,hj]
    exact mul_dvd_mul_left _ hev

lemma unique_offset {M : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ}
    (hm : ∀ a, M a = (9301*a.1+11772*a.2.1+3816*a.2.2,19404*a.1+24565*a.2.1+7956*a.2.2,
                       31176*a.1+39456*a.2.1+12793*a.2.2)) (x : ℤ × ℤ × ℤ) (hx : x.1%8 = 0 ∧ x.2.1%4 = 2 ∧ x.2.2%2 = 0) (l i j : ℕ)
    (hi : (2:ℤ)^(l+3) ∣ (M^[i] x).1)
    (hj : (2:ℤ)^(l+3) ∣ (M^[j] x).1)
    (hl : i ≤ j) (hu : j < i + 2^l) : i = j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [Nat.add_comm i k, Function.iterate_add_apply] at hj
  have hd := spacing hm _ (stable_class hm x hx i) l k (dvd_sub hj hi)
  by_cases hk : k = 0
  · omega
  · have := Nat.le_of_dvd (by omega : 0 < k) hd
    omega

/- The only other class starting at a multiple of eight has period
128 modulo 1024 and avoids zero throughout that period. -/
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
lemma check_cycle :
    let M := fun a : ℤ × ℤ × ℤ =>
      (9301*a.1+11772*a.2.1+3816*a.2.2,19404*a.1+24565*a.2.1+7956*a.2.2,
       31176*a.1+39456*a.2.1+12793*a.2.2)
    let x := ((3593152,7495776,12044030) : ℤ × ℤ × ℤ)
    (((M^[128] x).1-x.1)%1024 = 0 ∧ ((M^[128] x).2.1-x.2.1)%1024 = 0 ∧
      ((M^[128] x).2.2-x.2.2)%1024 = 0) ∧
    ((fun s : Bool × (ℤ × ℤ × ℤ) =>
       (s.1 && decide (s.2.1%1024 ≠ 0), M s.2))^[128] (true,x)).1 = true := by
  decide +kernel

lemma cycle {M : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ}
    (hm : ∀ a, M a = (9301*a.1+11772*a.2.1+3816*a.2.2,19404*a.1+24565*a.2.1+7956*a.2.2,
                       31176*a.1+39456*a.2.1+12793*a.2.2)) (n : ℕ) :
    (M^[n] ((3593152,7495776,12044030) : ℤ × ℤ × ℤ)).1%1024 ≠ 0 := by
  let x := ((3593152,7495776,12044030) : ℤ × ℤ × ℤ)
  have he : M = fun a : ℤ × ℤ × ℤ =>
      (9301*a.1+11772*a.2.1+3816*a.2.2,19404*a.1+24565*a.2.1+7956*a.2.2,
       31176*a.1+39456*a.2.1+12793*a.2.2) := funext hm
  have check : (((M^[128] x).1-x.1)%1024 = 0 ∧ ((M^[128] x).2.1-x.2.1)%1024 = 0 ∧
      ((M^[128] x).2.2-x.2.2)%1024 = 0) ∧
      ((fun s : Bool × (ℤ × ℤ × ℤ) =>
       (s.1 && decide (s.2.1%1024 ≠ 0), M s.2))^[128] (true,x)).1 = true := by
    rw [he]
    unfold x
    exact check_cycle
  obtain ⟨a,ha⟩ := Int.dvd_of_emod_eq_zero check.1.1
  obtain ⟨b,hb⟩ := Int.dvd_of_emod_eq_zero check.1.2.1
  obtain ⟨c,hc⟩ := Int.dvd_of_emod_eq_zero check.1.2.2
  let v := (a,b,c)
  have hv : M^[128] x = (x.1+1024*v.1,x.2.1+1024*v.2.1,x.2.2+1024*v.2.2) := by
    dsimp only [v]
    apply Prod.ext
    · exact (sub_eq_iff_eq_add'.mp ha)
    · exact Prod.ext (sub_eq_iff_eq_add'.mp hb) (sub_eq_iff_eq_add'.mp hc)
  change (M^[n] x).1%1024 ≠ 0
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 128
    · have ht := tested M (fun a => decide (a.1%1024 ≠ 0)) x 128 check.2 n hn
      exact of_decide_eq_true ht
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 128 ≤ n)
    have h₁ := ih k (by omega)
    rw [Nat.add_comm,Function.iterate_add_apply,hv,linear_shift hm x v]
    dsimp only
    rw [Int.add_mul_emod_self_left]
    exact h₁

lemma clean_residue {M : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ}
    (hm : ∀ a, M a = (9301*a.1+11772*a.2.1+3816*a.2.2,19404*a.1+24565*a.2.1+7956*a.2.2,
                       31176*a.1+39456*a.2.1+12793*a.2.2)) (s n : ℕ) (x : ℤ × ℤ × ℤ)
    (h : (x.1%2 = 1 ∨ (x.1%8 ≠ 0 ∧ x.1%2 = 0 ∧ x.2.1%2 = 0) ∨
      x = (3593152,7495776,12044030) ∨
      ((s = 4 ∨ s = 5 ∨ s = 16 ∨ s = 23) ∧ x.1%8 = 0 ∧ x.2.1%4 = 2 ∧ x.2.2%2 = 0))) (hz : (M^[n] x).1%1024 = 0) :
    (s = 4 ∨ s = 5 ∨ s = 16 ∨ s = 23) ∧ x.1%8 = 0 ∧ x.2.1%4 = 2 ∧ x.2.2%2 = 0 := by
  rcases h with ha | hb | rfl | hd
  · have := (stable_four hm x n).1
    omega
  · have hu (k : ℕ) : ((M^[k] x).1-x.1)%8 = 0 ∧ (M^[k] x).2.1%2 = 0 := by
      induction k with
      | zero => exact ⟨by simp,hb.2.2⟩
      | succ k ih =>
        simp only [Function.iterate_succ_apply',hm]
        omega
    have := hu n
    omega
  · exact (cycle hm n hz).elim
  · exact hd

set_option maxRecDepth 4000 in
lemma start_table :
    let P := fun u : ℤ × ℤ × ℤ => (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)
    let U := fun m : ℕ => P^[m/2-6] (if m%2 = 0 then ((628,1248,1976) : ℤ × ℤ × ℤ) else (1340,3132,5008))
    ∀ r : Fin 24,
      let s := r.val
      let a := U (12+s)
      let g := (2:ℤ)^((12+s)/6)
      let x := (a.1/g,a.2.1/g,a.2.2/g)
      a = (g*x.1,g*x.2.1,g*x.2.2) ∧ (x.1%2 = 1 ∨ (x.1%8 ≠ 0 ∧ x.1%2 = 0 ∧ x.2.1%2 = 0) ∨
      x = (3593152,7495776,12044030) ∨
      ((s = 4 ∨ s = 5 ∨ s = 16 ∨ s = 23) ∧ x.1%8 = 0 ∧ x.2.1%4 = 2 ∧ x.2.2%2 = 0)) := by
  decide +kernel

lemma first_block (hp : ∀ u, P u = (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)) (V : ℕ → ℤ × ℤ × ℤ) (hv : ∀ m, 12 ≤ m → V (m+2) = P (V m)) (hseed : V 12 = (628,1248,1976) ∧ V 13 = (1340,3132,5008)) (s : ℕ) (hs : s < 24) :
    ∃ x : ℤ × ℤ × ℤ,
    V (12+s) = (2^((12+s)/6)*x.1,2^((12+s)/6)*x.2.1,2^((12+s)/6)*x.2.2) ∧
    (x.1%2 = 1 ∨ (x.1%8 ≠ 0 ∧ x.1%2 = 0 ∧ x.2.1%2 = 0) ∨
      x = (3593152,7495776,12044030) ∨
      ((s = 4 ∨ s = 5 ∨ s = 16 ∨ s = 23) ∧ x.1%8 = 0 ∧ x.2.1%4 = 2 ∧ x.2.2%2 = 0)) := by
  rw [seeded V hv hseed _ (by omega)]
  have he : P = fun u : ℤ × ℤ × ℤ => (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1) := funext hp
  rw [he]
  let P := fun u : ℤ × ℤ × ℤ => (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)
  let U := fun m : ℕ => P^[m/2-6] (if m%2 = 0 then ((628,1248,1976) : ℤ × ℤ × ℤ) else (1340,3132,5008))
  let a := U (12+s)
  let g := (2:ℤ)^((12+s)/6)
  exact ⟨(a.1/g,a.2.1/g,a.2.2/g),start_table ⟨s,hs⟩⟩

lemma block_value (hp : ∀ u, P u = (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)) {M : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ}
    (hm : ∀ a, M a = (9301*a.1+11772*a.2.1+3816*a.2.2,19404*a.1+24565*a.2.1+7956*a.2.2,
                       31176*a.1+39456*a.2.1+12793*a.2.2)) (V : ℕ → ℤ × ℤ × ℤ) (hv : ∀ m, 12 ≤ m → V (m+2) = P (V m))
    (s : ℕ) (x : ℤ × ℤ × ℤ)
    (hx : V (12+s) = (2^((12+s)/6)*x.1,2^((12+s)/6)*x.2.1,2^((12+s)/6)*x.2.2))
    (k : ℕ) :
    V (12+s+24*k) =
      (2^((12+s+24*k)/6)*(M^[k] x).1,2^((12+s+24*k)/6)*(M^[k] x).2.1,
       2^((12+s+24*k)/6)*(M^[k] x).2.2) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have hu : (12+s+24*(k+1))/6 = (12+s+24*k)/6+4 := by omega
    rw [hu,pow_add,show 12+s+24*(k+1)=12+s+24*k+2*12 by omega,
      sweep V hv (12+s+24*k) 12 (by omega), ih, scaled hp (M^[k] x), shift24 hp hm,
      Function.iterate_succ_apply' M]
    simp only [Prod.mk.injEq]
    exact ⟨by ring,by ring,by ring⟩

lemma basic_power (hp : ∀ u, P u = (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)) {M : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ}
    (hm : ∀ a, M a = (9301*a.1+11772*a.2.1+3816*a.2.2,19404*a.1+24565*a.2.1+7956*a.2.2,
                       31176*a.1+39456*a.2.1+12793*a.2.2)) (V : ℕ → ℤ × ℤ × ℤ) (hv : ∀ m, 12 ≤ m → V (m+2) = P (V m)) (hseed : V 12 = (628,1248,1976) ∧ V 13 = (1340,3132,5008))
    (m : ℕ) (h : 12 ≤ m) : (2:ℤ)^(m/6) ∣ (V m).1 := by
  let s := (m-12)%24
  let k := (m-12)/24
  have he : m = 12+s+24*k := by dsimp [s,k]; omega
  obtain ⟨x,hx,_⟩ := first_block hp V hv hseed s (Nat.mod_lt _ (by decide))
  rw [he,block_value hp hm V hv s x hx k]
  exact ⟨_,rfl⟩

lemma split_power (a b : ℤ) (j k : ℕ) (h : (2:ℤ)^(j+k) ∣ a*b) :
    (2:ℤ)^j ∣ a ∨ (2:ℤ)^k ∣ b := by
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
    by_cases ha : (2:ℤ) ∣ a
    · obtain ⟨r,rfl⟩ := ha
      rw [Nat.succ_add, pow_succ', mul_assoc] at h
      rcases ih r ((mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)).mp h) with hl | hr
      · exact Or.inl (by rw [pow_succ']; exact mul_dvd_mul_left _ hl)
      · exact Or.inr hr
    exact Or.inr (Int.prime_two.pow_dvd_of_dvd_mul_left k ha
      (dvd_trans (pow_dvd_pow _ (by omega : k ≤ j+1+k)) h))

lemma period_length (h : ℕ) (hh : 4096 < h) :
    16*h+165 ≤ 120*2^(h/240-3) := by
  have he (j : ℕ) (hj : 9 ≤ j) : 32*(j+5) ≤ 2^j := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
    induction k with
    | zero => decide
    | succ k ih =>
      rw [← Nat.add_assoc,pow_succ]
      omega
  have := he (h/240-3) (by omega)
  omega

lemma special_pos (hp : ∀ u, P u = (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)) {M : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ}
    (hm : ∀ a, M a = (9301*a.1+11772*a.2.1+3816*a.2.2,19404*a.1+24565*a.2.1+7956*a.2.2,
                       31176*a.1+39456*a.2.1+12793*a.2.2)) (V : ℕ → ℤ × ℤ × ℤ) (hv : ∀ m, 12 ≤ m → V (m+2) = P (V m)) (hseed : V 12 = (628,1248,1976) ∧ V 13 = (1340,3132,5008))
    (s L k : ℕ) (hs : s < 24) (hL : 10 ≤ L)
    (ha : (2:ℤ)^((12+s+24*k)/6+L) ∣ (V (12+s+24*k)).1) :
    (s = 4 ∨ s = 5 ∨ s = 16 ∨ s = 23) := by
  obtain ⟨x,hx,hc⟩ := first_block hp V hv hseed s hs
  rw [block_value hp hm V hv s x hx k,pow_add] at ha
  have hb := (mul_dvd_mul_iff_left (by positivity : (2:ℤ)^((12+s+24*k)/6) ≠ 0)).mp ha
  have hd : (2:ℤ)^10 ∣ (M^[k] x).1 := dvd_trans (pow_dvd_pow _ hL) hb
  exact (clean_residue hm s k x hc (Int.emod_eq_zero_of_dvd hd)).1

lemma sparse_high (hp : ∀ u, P u = (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)) {M : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ}
    (hm : ∀ a, M a = (9301*a.1+11772*a.2.1+3816*a.2.2,19404*a.1+24565*a.2.1+7956*a.2.2,
                       31176*a.1+39456*a.2.1+12793*a.2.2)) (V : ℕ → ℤ × ℤ × ℤ) (hv : ∀ m, 12 ≤ m → V (m+2) = P (V m)) (hseed : V 12 = (628,1248,1976) ∧ V 13 = (1340,3132,5008))
    (h m n : ℕ) (hh : 4096 < h) (hl : 12 ≤ m) (hn : m ≤ n)
    (hu : 5*n < 16*h+165) (he : (m-12)%24 = (n-12)%24)
    (ha : (2:ℤ)^(m/6+h/240) ∣ (V m).1)
    (hb : (2:ℤ)^(n/6+h/240) ∣ (V n).1) : m = n := by
  let s := (m-12)%24
  let i := (m-12)/24
  let j := (n-12)/24
  have hs : s < 24 := Nat.mod_lt _ (by decide)
  have hi : m = 12+s+24*i := by dsimp only [i,s]; omega
  have hj : n = 12+s+24*j := by dsimp only [j,s]; omega
  obtain ⟨x,hx,hc⟩ := first_block hp V hv hseed s hs
  rw [hi,block_value hp hm V hv s x hx i,pow_add] at ha
  rw [hj,block_value hp hm V hv s x hx j,pow_add] at hb
  have ua := (mul_dvd_mul_iff_left (by positivity : (2:ℤ)^((12+s+24*i)/6) ≠ 0)).mp ha
  have ub := (mul_dvd_mul_iff_left (by positivity : (2:ℤ)^((12+s+24*j)/6) ≠ 0)).mp hb
  have hd : (2:ℤ)^10 ∣ (M^[i] x).1 :=
    dvd_trans (pow_dvd_pow _ (by omega : 10 ≤ h/240)) ua
  have hc' := (clean_residue hm s i x hc (Int.emod_eq_zero_of_dvd hd)).2
  let l := h/240-3
  have h₁ : i ≤ j := by omega
  have h₂ : j < i + 2^l := by
    have := period_length h hh
    dsimp only [l]
    omega
  have ht : l+3 = h/240 := by dsimp [l]; omega
  have hij := unique_offset hm x hc' l i j (by rwa [ht]) (by rwa [ht]) h₁ h₂
  omega

lemma position (hp : ∀ u, P u = (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)) (V : ℕ → ℤ × ℤ × ℤ) (hv : ∀ m, 12 ≤ m → V (m+2) = P (V m)) (hseed : V 12 = (628,1248,1976) ∧ V 13 = (1340,3132,5008))
    (h p n : ℕ) (hp' : p ≤ 1) :
    let a := if p = 0 then ((628,1248,1976) : ℤ × ℤ × ℤ) else (1340,3132,5008)
    let b := if h%2 = 0 then a else if p = 0 then (1340,3132,5008) else (1876,3852,6248)
    V (12+p+2*n) = P^[n] a ∧ V (12+p+2*n+h) = P^[n] (P^[h/2] b) := by
  intro a b
  have h₀ : V (12+p) = a := by
    rcases (show p=0 ∨ p=1 by omega) with rfl | rfl
    · exact hseed.1
    · exact hseed.2
  have h₁ : V (12+p+h%2) = b := by
    by_cases e : h%2 = 0
    · simpa only [b,e,if_true,Nat.add_zero] using h₀
    have ho : h%2 = 1 := by omega
    rcases (show p=0 ∨ p=1 by omega) with rfl | rfl
    · rw [ho]
      simpa only [b,if_neg e,if_true] using hseed.2
    · rw [ho]
      have he : V 14 = (1876,3852,6248) := by
        rw [show (14:ℕ)=12+2 by decide,hv _ (by decide),hseed.1,hp]
        decide
      simpa only [b,if_neg e,if_neg (by decide : (1:ℕ) ≠ 0)] using he
  constructor
  · rw [sweep V hv (12+p) n (by omega),h₀]
  · rw [show 12+p+2*n+h = (12+p+h%2+2*(h/2))+2*n by omega,
      sweep V hv _ n (by omega),sweep V hv (12+p+h%2) (h/2) (by omega),h₁]

lemma forced (hp : ∀ u, P u = (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)) (h p n : ℕ) (hh : 4096 < h) (hi : h-6 ≤ n) (q : ℤ) (hq : 0 ≤ q) :
    let a := if p = 0 then ((628,1248,1976) : ℤ × ℤ × ℤ) else (1340,3132,5008)
    let b := if h%2 = 0 then a else if p = 0 then (1340,3132,5008) else (1876,3852,6248)
    let x := P^[h-6] a
    let y := P^[h-6] (P^[h/2] b)
    (P^[n] (P^[h/2] b)).1 = q*(P^[n] a).1 →
    (2*y.1+x.1)/(2*x.1) = q ∧
    ∀ d : ℕ, 3*d ≤ h/2 → (2:ℤ)^d ∣ q → 5*(n+2*d) < 16*(h/2)+50 := by
  intro a b x y he
  have h₀ : a = (628,1248,1976) ∨ a = (1340,3132,5008) := by
    unfold a
    split <;> simp
  have h₁ : b = (628,1248,1976) ∨ b = (1340,3132,5008) ∨ b = (1876,3852,6248) := by
    unfold b
    split
    · exact h₀.imp_right Or.inl
    · split <;> simp
  constructor
  · have hx : 480 ≤ a.1 ∧ 1000 ≤ a.2.1 ∧ 1600 ≤ a.2.2 := by
      rcases h₀ with ha | ha <;> rw [ha] <;> decide
    have hx' : |1000*a.2.1-2086*a.1| ≤ 340000 ∧ |1000*a.2.2-3352*a.1| ≤ 520000 := by
      rcases h₀ with ha | ha <;> rw [ha] <;> decide
    have hz : 0 ≤ b.1 ∧ b.1 ≤ 2000 ∧ 0 ≤ b.2.1 ∧ b.2.1 ≤ 4172 ∧
        0 ≤ b.2.2 ∧ b.2.2 ≤ 6704 := by
      rcases h₁ with hb | hb | hb <;> rw [hb] <;> decide
    have hu := (error_bounds hp a b n (h/2) q hq hx hx' hz he).2.2 (h-6) hi
    exact rounding x.1 y.1 q (h-6) (h/2) (by omega) (by omega)
      (lower_growth hp a (h-6) hx).1 hu
  intro d hd' hdvd
  let R := fun w : ℤ × ℤ × ℤ => (w.1 + w.2.1 + 2*w.2.2, w.1 + w.2.1 + 4*w.2.2,w.2.1)
  let W : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun (a,b,c) (x,y,z) =>
    (a*x+b*y+c*z, (b+2*c)*x+(a+4*c)*y+(b-c)*z, (2*b+2*c)*x+(4*b-2*c)*y+(a-b+4*c)*z)
  let D := fun w x : ℤ × ℤ × ℤ => w.1*x.1 + w.2.1*x.2.1 + w.2.2*x.2.2
  let C : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun (a,b,c) =>
    (a^2-a*b+8*a*c-4*b^2+2*b*c+14*c^2, -a*b+b^2-2*c^2, -a*c+b^2-b*c-4*c^2)
  let w : ℤ × ℤ × ℤ := if h%2=0 then (1,0,0) else if p=0 then (-3,1,1) else (0,-1,1)
  have hw : w = (1,0,0) ∨ w = (-3,1,1) ∨ w = (0,-1,1) := by
    unfold w
    split
    · simp
    · split <;> simp
  have hwz : W w a = b := by
    by_cases h₃ : h%2 = 0 <;> by_cases h₄ : p = 0 <;>
      simp only [W,w,b,a,h₃,h₄,if_true,if_false] <;> decide
  by_contra! hnot
  exact tail_case (R := R) (W := W) (D := D) (C := C) hp (fun _ => rfl)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) a b w n (h/2)
    d q hq (by omega) hd' hdvd hnot h₀ h₁ hw hwz he

lemma first_hit (hp : ∀ u, P u = (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)) {M : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ}
    (hm : ∀ a, M a = (9301*a.1+11772*a.2.1+3816*a.2.2,19404*a.1+24565*a.2.1+7956*a.2.2,
                       31176*a.1+39456*a.2.1+12793*a.2.2)) (V : ℕ → ℤ × ℤ × ℤ) (hv : ∀ m, 12 ≤ m → V (m+2) = P (V m)) (hseed : V 12 = (628,1248,1976) ∧ V 13 = (1340,3132,5008))
    (h p k : ℕ) (hh : 4096 < h) (hp' : p ≤ 1)
    (x e : ℤ × ℤ × ℤ) (hx : ∀ i : ℕ, V (2*h+p+2*i) = P^[i] x)
    (hn : 5*(h-6+k) < 16*(h/2)+50)
    (hb : (2:ℤ)^((2*h+p+2*k)/6+h/240) ∣ (V (2*h+p+2*k)).1)
    (test : ∀ s : ℕ, (s = 4 ∨ s = 5 ∨ s = 16 ∨ s = 23) →
      let hit := fun k : ℕ =>
        5*(h-6+k) < 16*(h/2)+50 ∧ (2*h+p+2*k-12)%24 = s ∧
        (2:ℤ)^((2*h+p+2*k)/6+h/240) ∣ (P^[k] x).1
      ∀ witness : ∃ r, hit r, (P^[Nat.find witness] e).1 ≠ 0) :
    (P^[k] e).1 ≠ 0 := by
  let s := (2*h+p+2*k-12)%24
  let l := (2*h+p+2*k-12)/24
  have hs : (s = 4 ∨ s = 5 ∨ s = 16 ∨ s = 23) := by
    apply special_pos hp hm V hv hseed s (h/240) l (Nat.mod_lt _ (by decide)) (by omega)
    rw [show 12+s+24*l = 2*h+p+2*k by dsimp [s,l]; omega]
    exact hb
  let hit := fun k : ℕ =>
        5*(h-6+k) < 16*(h/2)+50 ∧ (2*h+p+2*k-12)%24 = s ∧
        (2:ℤ)^((2*h+p+2*k)/6+h/240) ∣ (P^[k] x).1
  have hk : hit k := ⟨hn,rfl,by rw [← hx k]; exact hb⟩
  have ex : ∃ r, hit r := ⟨k,hk⟩
  let r := Nat.find ex
  have hr : hit r := Nat.find_spec ex
  have hrk : r ≤ k := Nat.find_min' ex hk
  have ha := hr.2.2
  rw [← hx r] at ha
  have he := sparse_high hp hm V hv hseed h (2*h+p+2*r) (2*h+p+2*k) hh (by omega)
    (by omega) (by omega) hr.2.1 ha hb
  have hkr : k = r := by omega
  have hu : (P^[r] e).1 ≠ 0 := test s hs ex
  rw [hkr]
  exact hu

lemma rem_start (hp : ∀ u, P u = (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)) (x y : ℤ × ℤ × ℤ) (k : ℕ) (q : ℤ)
    (hx : x.2.1%3 = 0 ∧ (x.1+x.2.2)%3 = 0)
    (hy : y.2.1%3 = 0 ∧ (y.1+y.2.2)%3 = 0) :
    let e := (y.1-q*x.1,y.2.1-q*x.2.1,y.2.2-q*x.2.2)
    (P^[k] e).1 = 0 → e.1%3 = 0 := by
  intro e he
  have ha : 3 ∣ y.2.1-q*x.2.1 := dvd_sub (Int.dvd_of_emod_eq_zero hy.1)
    (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hx.1) _)
  have hb : 3 ∣ e.1+e.2.2 := by
    rw [show e.1+e.2.2 = (y.1+y.2.2)-q*(x.1+x.2.2) by dsimp only [e]; ring]
    exact dvd_sub (Int.dvd_of_emod_eq_zero hy.2)
      (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hx.2) _)
  by_contra h₁
  have hd := (residue hp e k
    ⟨h₁,Int.emod_eq_zero_of_dvd ha,Int.emod_eq_zero_of_dvd hb⟩).1
  rw [he] at hd
  exact hd rfl

lemma residue_of_index (hp : ∀ u, P u = (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)) (V : ℕ → ℤ × ℤ × ℤ) (hv : ∀ m, 12 ≤ m → V (m+2) = P (V m)) (hseed : V 12 = (628,1248,1976) ∧ V 13 = (1340,3132,5008)) (j : ℕ) (hj : 12 ≤ j) :
    (V j).2.1%3 = 0 ∧ ((V j).1+(V j).2.2)%3 = 0 := by
  rw [seeded V hv hseed _ hj]
  split <;> exact (residue hp _ (j/2-6) (by decide)).2

set_option maxHeartbeats 900000 in
lemma large_gaps (g₁ : H1) (g₂ : H2) (hp : ∀ u, P u = (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)) (V : ℕ → ℤ × ℤ × ℤ) (hv : ∀ m, 12 ≤ m → V (m+2) = P (V m)) (hseed : V 12 = (628,1248,1976) ∧ V 13 = (1340,3132,5008))
    (h p k : ℕ) (q : ℤ) (hh : 4096 < h) (hp' : p ≤ 1) (hq : 0 ≤ q)
    (he : (V (2*h+p+2*k+h)).1 = q*(V (2*h+p+2*k)).1) : False := by
  let a := if p = 0 then ((628,1248,1976) : ℤ × ℤ × ℤ) else (1340,3132,5008)
  let b := if h%2 = 0 then a else if p = 0 then (1340,3132,5008) else (1876,3852,6248)
  let x := P^[h-6] a
  let y := P^[h-6] (P^[h/2] b)
  let e := (y.1-q*x.1,y.2.1-q*x.2.1,y.2.2-q*x.2.2)
  have src : V (2*h+p) = x := by
    rw [show 2*h+p = 12+p+2*(h-6) by omega]
    exact (position hp V hv hseed h p (h-6) hp').1
  have dst : V (2*h+p+h) = y := by
    rw [show 2*h+p = 12+p+2*(h-6) by omega]
    exact (position hp V hv hseed h p (h-6) hp').2
  have hx (i : ℕ) : V (2*h+p+2*i) = P^[i] x := by
    rw [sweep V hv _ _ (by omega),src]
  have hy : V (2*h+p+2*k+h) = P^[k] y := by
    rw [show 2*h+p+2*k+h=2*h+p+h+2*k by omega, sweep V hv _ _ (by omega),dst]
  have hzero : (P^[k] e).1 = 0 := by
    dsimp only [e]
    rw [difference hp x y q k]
    rw [hx k,hy] at he
    exact sub_eq_zero.mpr he
  have hq₀ : (P^[h-6+k] (P^[h/2] b)).1 = q*(P^[h-6+k] a).1 := by
    rw [Nat.add_comm (h-6) k,Function.iterate_add_apply P,Function.iterate_add_apply P]
    rw [hx k,hy] at he
    exact he
  obtain ⟨hr,hl⟩ := forced hp h p (h-6+k) hh (by omega) q hq hq₀
  have hu := residue_of_index hp V hv hseed (2*h+p) (by omega)
  have hv' := residue_of_index hp V hv hseed (2*h+p+h) (by omega)
  rw [src] at hu
  rw [dst] at hv'
  have hmod : e.1%3 = 0 := rem_start hp x y k q hu hv' hzero
  have hmix := mixed hp e k hzero
  have ep : P = fun u : ℤ × ℤ × ℤ => (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1) := funext hp
  by_cases hd : (2:ℤ)^(h/6-h/240) ∣ q
  · have hi := hl (h/6-h/240) (by omega) hd
    subst P
    subst q
    exact g₁ h p hh hp' hmod hmix.1 hmix.2 hd k hi hzero
  let M := fun a : ℤ × ℤ × ℤ =>
      (9301*a.1+11772*a.2.1+3816*a.2.2,19404*a.1+24565*a.2.1+7956*a.2.2,
       31176*a.1+39456*a.2.1+12793*a.2.2)
  have ht := basic_power hp (M := M) (fun _ => rfl) V hv hseed (2*h+p+2*k+h) (by omega)
  rw [he] at ht
  have ht' := dvd_trans (pow_dvd_pow (2:ℤ)
    (by omega : h/6-h/240+((2*h+p+2*k)/6+h/240) ≤ (2*h+p+2*k+h)/6)) ht
  have hbig := (split_power _ _ _ _ ht').resolve_left hd
  have hlim := hl 0 (by omega) (by simp)
  have hn : 5*(h-6+k) < 16*(h/2)+50 := by omega
  refine first_hit hp (M := M) (fun _ => rfl) V hv hseed h p k hh hp' x e hx hn hbig ?_ hzero
  subst P
  subst q
  exact g₂ h p hh hp' hmod hmix.1 hmix.2 hd

theorem main : H1 → H2 → OMA.R_oeis_a065026_R3_H1_R1.H1 := by
  intro g₁ g₂ f hf m j hm hmj hj hdiv
  obtain ⟨recurrence,seeds⟩ := hf
  let P := fun u : ℤ × ℤ × ℤ => (u.1 + u.2.1, u.1 + u.2.1 + u.2.2, 2*u.1 + 4*u.2.1)
  let V := fun n : ℕ => ((f n : ℤ),(f (n+2) : ℤ)-f n,(f (n+4) : ℤ)-2*f (n+2))
  have hv (n : ℕ) (hn : 12 ≤ n) : V (n+2) = P (V n) := by
    have hr := recurrence (n+6) (by omega)
    rw [show n+6-2=n+4 by omega, show n+6-4=n+2 by omega, Nat.add_sub_cancel] at hr
    simp only [V,P,Prod.mk.injEq,show n+2+2=n+4 by rfl,show n+2+4=n+6 by rfl]
    omega
  have hs : V 12 = (628,1248,1976) ∧ V 13 = (1340,3132,5008) := by
    have a := seeds 12 (by decide) (by decide)
    have b := seeds 13 (by decide) (by decide)
    have c := seeds 14 (by decide) (by decide)
    have d := seeds 15 (by decide) (by decide)
    have e := seeds 16 (by decide) (by decide)
    have g := seeds 17 (by decide) (by decide)
    norm_num [List.getD] at a b c d e g
    norm_num [V,a,b,c,d,e,g]
  let h := j-m
  have hh : 1 ≤ h := by omega
  have hw : 2*h ≤ m := by omega
  obtain ⟨q,hq⟩ := hdiv
  have he : (V (m+h)).1 = (q:ℤ)*(V m).1 := by
    change (f (m+h) : ℤ) = q*(f m : ℤ)
    rw [show m+h=j by omega,hq,Nat.cast_mul,mul_comm]
  by_cases h₀ : h ≤ 4096
  · exact finite_gaps (P := P) (fun _ => rfl) V hv hs m h hm hh hw h₀ q he
  let p := m%2
  let k := m/2-h
  have hr : m = 2*h+p+2*k := by dsimp [p,k]; omega
  exact large_gaps g₁ g₂ (P := P) (fun _ => rfl) V hv hs h p k q (by omega)
    (by dsimp [p]; omega) (by positivity) (by rw [← hr]; exact he)

end OMA.R_oeis_a065026_R3_H1_R1_H1_R1
