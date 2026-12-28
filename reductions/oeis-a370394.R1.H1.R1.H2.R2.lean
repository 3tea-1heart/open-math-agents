import OMAReductions.R_oeis_a370394_R1_H1_R1
import Mathlib

-- Reduction oeis-a370394.R1.H1.R1.H2.R2 of step oeis-a370394.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a370394_R1_H1_R1_H2_R2

open OMA.S_oeis_a370394

-- Work in shifted coordinates z, where z+1 is an even state. The
-- use of even returns is related to the square-root descent note of
-- lania980 (https://gist.github.com/lania980/a75fa25516a6db3a59d97880ea407fb7).
-- Here we collapse a maximal run into a single block. Its length in
-- expanding pairs is a = v₃(z). After the pairs the even state is
-- 5^a * (z / 3^a) + 1. One division ends the block. The special
-- terminal case is handled in block and tracks.
--
-- After the first six steps the two inputs give shifted states
-- 20250*q + 13041 and 20250*q + 15291. The lemma descent_run discharges
-- a class at every sufficiently large depth by exact division. In fact
-- delayed_descent constructs examples with arbitrarily late first drops,
-- all covered by this test. Thus a uniform search horizon cannot work.
--
-- For the remaining inputs both tests are finite, with the same horizon
-- of 40 blocks per ternary digit. The first only counts visits to positive
-- multiples of 27. The second charges only their depth above three.
-- At any horizon 20*t with t ≥ 4, meeting both budgets gives at most
-- 42*t expanding pairs. The telescoping product then absorbs the full
-- initial overshoot. Neither a probabilistic assumption about digits
-- nor an independence assertion enters that argument. The two stated
-- bounds for individual starting values are open here.

/-- Over 40 blocks per ternary digit, bound the number starting at a
positive multiple of 27, ignoring the depths of these visits. -/
def H1 : Prop :=
  let a := padicValNat 3
  let R := fun x : ℕ => (5^(a x) * (x / 3^(a x)) + 1) / 3 - 1
  ∀ z : ℕ, (z % 20250 = 13041 ∨ z % 20250 = 15291) →
    ¬ 3^(a z+2) ∣ 5^(a z) * (z / 3^(a z)) + 1 →
    let t := 2*(Nat.log 3 z + 1)
    (∑ i ∈ Finset.range (20*t), if 0 < R^[i] z ∧ 27 ∣ R^[i] z then 1 else 0 : ℕ) ≤ t

/-- Over the same finite interval, bound only depth in excess of three.
This statistic sees only positive multiples of 81. -/
def H2 : Prop :=
  let a := padicValNat 3
  let R := fun x : ℕ => (5^(a x) * (x / 3^(a x)) + 1) / 3 - 1
  ∀ z : ℕ, (z % 20250 = 13041 ∨ z % 20250 = 15291) →
    ¬ 3^(a z+2) ∣ 5^(a z) * (z / 3^(a z)) + 1 →
    let t := 2*(Nat.log 3 z + 1)
    (∑ i ∈ Finset.range (20*t), (a (R^[i] z) - 3)) ≤ t

/-- These two progressions have the same six-step itinerary. -/
lemma launch (q r : ℕ) (hr : r = 2817 ∨ r = 3303) :
    let n := 4374*q+r
    let z := 20250*q + (if r = 2817 then 13041 else 15291)
    f^[6] n = z+1 ∧ z%2 = 1 ∧ 3*n ≤ z ∧ z ≤ 5*n ∧ 6 < n ∧
      ∀ j ≤ 6, n ≤ f^[j] n := by
  intro n z
  have hf : f n = 5*n+1 := by rw [f, if_pos (by unfold n; omega)]
  have hg : f (5*n+1) = 5*n/3 := by unfold f n; split <;> omega
  have hh : f (5*n/3) = 25*n/3+1 := by unfold f n; split <;> omega
  have hi : f (25*n/3+1) = 25*n/9 := by unfold f n; split <;> omega
  have hj : f (25*n/9) = 125*n/9+1 := by unfold f n; split <;> omega
  have hk : f (125*n/9+1) = z+1 := by unfold f n z; split_ifs <;> omega
  have h6 : f^[6] n = z+1 := by
    change f (f (f (f (f (f n))))) = _
    rw [hf, hg, hh, hi, hj, hk]
  have h : z%2 = 1 ∧ 3*n ≤ z ∧ z ≤ 5*n ∧ 6 < n := by
    unfold n z
    split <;> omega
  refine ⟨h6,h.1,h.2.1,h.2.2.1,h.2.2.2,?_⟩
  intro j hj'
  interval_cases j <;>
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hf, hg, hh, hi, hj, hk] <;>
    omega

/-- Each factor of 3 in the shifted even state buys exactly two steps of expansion. -/
lemma climb (k q : ℕ) (hq : q % 2 = 1) :
    f^[2*k] (3^k * q + 1) = 5^k * q + 1 := by
  induction k generalizing q with
  | zero => simp
  | succ k ih =>
    have hp : (3^k * q) % 2 = 1 := by
      rw [Nat.mul_mod, Nat.pow_mod, hq]
      simp
    have hpair (x : ℕ) (hx : x % 2 = 1) : f^[2] (3*x+1) = 5*x+1 := by
      change f (f (3*x+1)) = _
      have he : f (3*x+1) = x := by
        unfold f
        split <;> omega
      rw [he, f, if_pos hx]
    rw [Nat.mul_succ, Function.iterate_add_apply, pow_succ' 3,
      mul_assoc, hpair _ hp, show 5 * (3^k * q) = 3^k * (5*q) by ring,
      ih (5*q) (by omega), pow_succ, mul_assoc]

/-- Every power of three dividing an even state pays for an exact division. -/
lemma divide_run (s m : ℕ) (he : m%2 = 0) : f^[s] (3^s * m) = m := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h : (3^(s+1)*m)%2 = 0 := by rw [Nat.mul_mod, he]; simp
    rw [Function.iterate_succ_apply, f, if_neg (by omega : ¬(3^(s+1)*m)%2 = 1),
        pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 3), ih]

/-- A whole class at *each* expansion depth can be discharged exactly.
No statistical assumptions are needed when the expanded value ends in k+2 ternary zeros. -/
lemma descent_run (n z k u : ℕ) (he : f^[6] n = z+1) (ho : z%2 = 1)
    (hb : z ≤ 5*n) (hn : 6 < n) (hz : z = 3^k * u)
    (hd : 3^(k+2) ∣ 5^k*u + 1) : f^[(k+2)+(2*k+6)] n < n := by
  have hu : u%2 = 1 := by
    rw [hz, Nat.mul_mod, Nat.pow_mod] at ho
    simp at ho
    omega
  have hp : (5^k*u+1)%2 = 0 := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hu]
    simp
  obtain ⟨m, hm⟩ := hd
  have hem : m%2 = 0 := by
    rw [hm, Nat.mul_mod, Nat.pow_mod] at hp
    simp at hp
    omega
  rw [Function.iterate_add_apply, Function.iterate_add_apply f (2*k) 6, he, hz, climb k u hu,
      hm, divide_run _ _ hem]
  apply lt_of_not_ge
  intro h
  have h1 : 5^k*u ≤ 3^k * (5*n) := by
    calc
      _ ≤ (3*3)^k*u := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) k)
      _ = 3^k*z := by rw [mul_pow,hz,mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ hb
  have h2 : 3^k*(5*n)+1 < 3^(k+2)*n := by
    rw [pow_add, mul_assoc]
    have h3 : 3^k*2 ≤ 3^k* (9*n-5*n) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_sub] at h3
    have hpos : 0 < 3^k := by positivity
    norm_num
    omega
  have h3 := Nat.mul_le_mul_left (3^(k+2)) h
  omega

lemma stay_up (n k z : ℕ) (hz : z%2 = 1) (hle : 3*n ≤ z) (hd : 3^k ∣ z) :
    ∀ j ≤ 2*k, n ≤ f^[j] (z+1) := by
  induction k generalizing z with
  | zero =>
    intro j hj
    have : j = 0 := by omega
    rw [this, Function.iterate_zero_apply]
    omega
  | succ k ih =>
    obtain ⟨r,hr⟩ := hd
    rw [pow_succ', mul_assoc] at hr
    let y := 3^k * r
    have hy : z = 3*y := hr
    have h1 : f (z+1) = y := by unfold f; split <;> omega
    have h2 : f y = 5*y+1 := by rw [f, if_pos (by omega)]
    have hd' : 3^k ∣ 5*y := dvd_mul_of_dvd_right (dvd_mul_right _ r) _
    rintro (_ | _ | j) hj
    · rw [Function.iterate_zero_apply]
      omega
    · change n ≤ f (z+1)
      omega
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h1, h2]
      exact ih (5*y) (by omega) (by omega) hd' j (by omega)


/-- A progression with stride prime to three can be made to end with
any prescribed number of ternary zeros. -/
lemma adjust (a b k : ℕ) (ha : ¬3 ∣ a) : ∃ t : ℕ, 3^k ∣ b + a*t := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨t,r,hr⟩ := ih
    obtain ⟨s,hs⟩ : ∃ s : ℕ, 3 ∣ 1 + a*s := by
      by_cases h : a%3 = 1
      · exact ⟨2,by omega⟩
      · exact ⟨1,by omega⟩
    refine ⟨t+3^k*r*s, ?_⟩
    rw [show b+a*(t+3^k*r*s) = (b+a*t) + 3^k*r*(a*s) by ring,
      hr, show 3^k*r+3^k*r*(a*s) = 3^k*(r*(1+a*s)) by ring, pow_succ]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_right hs _)

/-- Arbitrarily late descents. For each k ≥ 4 we construct an assigned start
whose first drop is strictly after 6+2k and at most 8+3k. This family escapes
every fixed depth certificate but is covered by the exact division test. -/
lemma delayed_descent (j : ℕ) :
    let k := j+4
    ∃ n : ℕ, n%4374 = 2817 ∧ (∀ i ≤ 6+2*k, n ≤ f^[i] n) ∧ f^[8+3*k] n < n := by
  intro k
  obtain ⟨q,u,hu⟩ := adjust 250 161 j (by decide)
  have ha : ¬3 ∣ 5^k*250 := by
    have p : Nat.Prime 3 := by decide
    intro h
    rcases p.dvd_mul.mp h with h | h
    · exact (by decide : ¬3 ∣ 5) (p.dvd_of_dvd_pow h)
    · exact (by decide : ¬3 ∣ 250) h
  obtain ⟨t,ht⟩ := adjust _ (5^k*u+1) (k+2) ha
  let v := q+3^j*t
  have hz : 20250*v+13041 = 3^k * (u+250*t) := by
    calc
      _ = 81*((161+250*q)+3^j*(250*t)) := by unfold v; ring
      _ = _ := by rw [hu]; unfold k; rw [pow_add]; ring
  have hd : 3^(k+2) ∣ 5^k * (u+250*t) + 1 := by
    convert ht using 1
    ring
  obtain ⟨he,ho,hl,hb,hn,hs⟩ := launch v 2817 (Or.inl rfl)
  refine ⟨4374*v+2817,by omega,?_,?_⟩
  · intro i hi
    by_cases h : i ≤ 6
    · exact hs i h
    rw [show i = (i-6)+6 by omega, Function.iterate_add_apply, he]
    exact stay_up _ k _ ho hl ⟨_,hz⟩ _ (by omega)
  · rw [show 8+3*k = (k+2)+(2*k+6) by omega]
    exact descent_run _ _ k _ he ho hb hn hz hd

/-- At the end of a maximal run there is either a genuine zero or a new shifted
even state. Subtraction in ℕ must not turn the zero case into a fictitious visit to 1. -/
lemma block (z : ℕ) (hz : z % 2 = 1) (a : ℕ) (ha : a = padicValNat 3 z) :
    let x := f^[2*a+1] (z+1)
    x = 0 ∨ (x = ( (5^a * (z/3^a) + 1) / 3 - 1 ) + 1 ∧ (x-1)%2 = 1) := by
  have hdiv : 3^a ∣ z := by rw [ha]; exact pow_padicValNat_dvd
  obtain ⟨q, hq⟩ := hdiv
  have ho : q%2 = 1 := by
    rw [hq, Nat.mul_mod, Nat.pow_mod] at hz
    simp at hz
    omega
  have hnd : ¬3 ∣ q := by
    intro h
    have hh : ¬3^(a+1) ∣ z := by
      rw [ha]
      exact pow_succ_padicValNat_not_dvd (by omega)
    apply hh
    rw [hq, pow_succ]
    exact Nat.mul_dvd_mul_left _ h
  have h5 : ¬3 ∣ 5^a*q := by
    intro h
    have p : Nat.Prime 3 := by decide
    rcases p.dvd_mul.mp h with e | e
    · exact (by decide : ¬3 ∣ 5) (p.dvd_of_dvd_pow e)
    · exact hnd e
  have hodd : (5^a*q)%2 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod, ho]
    simp
  dsimp only
  rw [hq, Nat.mul_div_cancel_left _ (by positivity), Function.iterate_succ_apply',
      climb _ _ ho, f, if_neg (by omega)]
  omega

/-- An iterate of the accelerated map either represents a visit of the original
orbit or the original orbit has already terminated. -/
lemma tracks (R : ℕ → ℕ)
    (hR : ∀ z, R z = (5^(padicValNat 3 z) * (z/3^(padicValNat 3 z)) + 1)/3 - 1)
    (z k : ℕ) (hz : z % 2 = 1) :
    ∃ j, f^[j] (z+1) = 0 ∨
      (f^[j] (z+1) = R^[k] z + 1 ∧ R^[k] z % 2 = 1) := by
  induction k with
  | zero => exact ⟨0, Or.inr ⟨rfl, hz⟩⟩
  | succ k ih =>
    obtain ⟨j, hj⟩ := ih
    rcases hj with h | ⟨h,ho⟩
    · exact ⟨j, Or.inl h⟩
    let a := padicValNat 3 (R^[k] z)
    refine ⟨(2*a+1)+j, ?_⟩
    rw [Function.iterate_add_apply, h, Function.iterate_succ_apply' R, hR]
    rcases block _ ho a rfl with hb | ⟨hb,ho'⟩
    · exact Or.inl hb
    · rw [hb, Nat.add_sub_cancel] at ho'
      exact Or.inr ⟨hb, ho'⟩

/-- The subtraction term at the end of each block can only help. -/
lemma contract (z a : ℕ) :
    3^(a+1) * ((5^a * (z/3^a) + 1)/3 - 1) ≤ 5^a*z := by
  rw [pow_succ, mul_assoc]
  calc
    _ ≤ 3^a * (5^a * (z/3^a)) := Nat.mul_le_mul_left _ (by omega)
    _ = 5^a * (3^a * (z/3^a)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

/-- One 3 in the denominator for each expansion, plus one for each block. -/
lemma budget (R a : ℕ → ℕ)
    (hR : ∀ z, R z = (5^(a z) * (z/3^(a z)) + 1)/3 - 1)
    (z k : ℕ) :
    let A := ∑ i ∈ Finset.range k, a (R^[i] z)
    3^(A+k) * R^[k] z ≤ 5^A * z := by
  induction k with
  | zero => simp
  | succ k ih =>
    dsimp only at ih ⊢
    rw [Finset.sum_range_succ, Function.iterate_succ_apply' R k, hR]
    let x := R^[k] z
    let A := ∑ i ∈ Finset.range k, a (R^[i] z)
    change 3^(A+a x+(k+1)) * ((5^(a x) * (x/3^(a x)) + 1)/3 - 1) ≤ 5^(A+a x)*z
    rw [show A+a x+(k+1) = A+k+(a x+1) by omega, pow_add, mul_assoc]
    calc
      _ ≤ 3^(A+k) * (5^(a x) * x) := Nat.mul_le_mul_left _ (contract _ _)
      _ = 5^(a x) * (3^(A+k) * x) := by ring
      _ ≤ 5^(a x) * (5^A * z) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_add]; ring

/-- A convenient exact numerical cutoff: at most 42 expansions per 20 blocks.
Four such units absorb a factor larger than the initial overshoot. -/
lemma power_bound (A t : ℕ) (ht : 4 ≤ t) (hA : A ≤ 42*t) :
    6 * 5^A ≤ 3^(A+20*t) := by
  have hbase : 6 * (5^42)^t ≤ (3^62)^t := by
    clear hA
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ t ht ih =>
      rw [pow_succ, ← mul_assoc, pow_succ (3^62)]
      exact Nat.mul_le_mul ih (by decide)
  rw [← pow_mul, ← pow_mul] at hbase
  let d := 42*t-A
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3^d by positivity)
  calc
    _ ≤ 5^d * (6 * 5^A) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ = 6 * 5^(42*t) := by
      rw [mul_left_comm, ← pow_add, show d+A = 42*t by unfold d; omega]
    _ ≤ 3^(62*t) := hbase
    _ = _ := by rw [← pow_add, show d + (A + 20*t) = 62*t by unfold d; omega]

/-- Depths 0, 1 and 2 are free. Outside these we charge one for each visit
to a positive multiple of 27 and the excess over three for depths at least four. -/
lemma allowance (b : ℕ → ℕ) (t : ℕ)
    (hh : (∑ i ∈ Finset.range (20*t), if 3 ≤ b i then 1 else 0 : ℕ) ≤ t)
    (he : (∑ i ∈ Finset.range (20*t), (b i - 3)) ≤ t) :
    (∑ i ∈ Finset.range (20*t), b i) ≤ 42*t := by
  calc
    _ ≤ ∑ i ∈ Finset.range (20*t),
        (2 + (if 3 ≤ b i then 1 else 0) + (b i - 3)) :=
      Finset.sum_le_sum fun i _ => by split <;> omega
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, smul_eq_mul]
      omega

/-- A membership test modulo 27 suffices for the binary charge. -/
lemma hit_test (x : ℕ) :
    (if 3 ≤ padicValNat 3 x then 1 else 0 : ℕ) ≤
    (if 0 < x ∧ 27 ∣ x then 1 else 0 : ℕ) := by
  split
  next h =>
    have hx : 0 < x := by
      by_contra! hx
      rw [show x = 0 by omega] at h
      simp at h
    have hd : 3^3 ∣ x := dvd_trans (Nat.pow_dvd_pow 3 h) pow_padicValNat_dvd
    rw [if_pos ⟨hx,hd⟩]
  next => exact Nat.zero_le _

/-- Finite certificate, valid at any horizon. -/
lemma savings (R : ℕ → ℕ)
    (hR : ∀ z, R z = (5^(padicValNat 3 z) * (z/3^(padicValNat 3 z)) + 1)/3 - 1)
    (z t : ℕ) (ht : 4 ≤ t)
    (hh : (∑ i ∈ Finset.range (20*t),
      if 0 < R^[i] z ∧ 27 ∣ R^[i] z then 1 else 0 : ℕ) ≤ t)
    (he : (∑ i ∈ Finset.range (20*t), (padicValNat 3 (R^[i] z) - 3)) ≤ t) :
    6 * R^[20*t] z ≤ z := by
  let b := fun i : ℕ => padicValNat 3 (R^[i] z)
  let A := ∑ i ∈ Finset.range (20*t), b i
  have hA : A ≤ 42*t :=
    allowance b t (le_trans (Finset.sum_le_sum fun i _ => hit_test (R^[i] z)) hh) he
  have hB : 3^(A+20*t) * R^[20*t] z ≤ 5^A*z := budget R (padicValNat 3) hR z (20*t)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 5^A by positivity)
  calc
    _ = 6 * 5^A * R^[20*t] z := by ring
    _ ≤ 3^(A+20*t) * R^[20*t] z :=
      Nat.mul_le_mul_right _ (power_bound A t ht hA)
    _ ≤ _ := hB

theorem main : H1 → H2 → OMA.R_oeis_a370394_R1_H1_R1.H2 := by
  intro h₁ h₂ n hn
  let q := n/4374
  let r := n%4374
  let z := 20250*q + (if r = 2817 then 13041 else 15291)
  have eq : 4374*q+r = n := by unfold q r; omega
  have h := launch q r hn
  dsimp only at h
  rw [eq] at h
  obtain ⟨he,ho,hl,hb,hn',_⟩ := h
  have hr : z%20250 = 13041 ∨ z%20250 = 15291 := by
    unfold z
    split <;> omega
  let a := padicValNat 3
  by_cases hd : 3^(a z+2) ∣ 5^(a z) * (z/3^(a z)) + 1
  · have hz : z = 3^(a z) * (z/3^(a z)) :=
      (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
    exact ⟨_, descent_run n z (a z) _ he ho hb hn' hz hd⟩
  let R := fun x : ℕ => (5^(a x) * (x / 3^(a x)) + 1) / 3 - 1
  let t := 2*(Nat.log 3 z + 1)
  have ht : 4 ≤ t := by
    have hl' : 3*n ≤ z := hl
    have : 0 < Nat.log 3 z := Nat.log_pos (by decide) (by omega)
    unfold t
    omega
  have hs := savings R (fun _ => rfl) z t ht (h₁ z hr hd) (h₂ z hr hd)
  obtain ⟨j,hj⟩ := tracks R (fun _ => rfl) z (20*t) ho
  refine ⟨j+6, ?_⟩
  rw [Function.iterate_add_apply, he]
  change f^[j] (z+1) < n
  have hb' : z ≤ 5*n := hb
  rcases hj with h0 | ⟨hpos,_⟩
  · omega
  · omega

end OMA.R_oeis_a370394_R1_H1_R1_H2_R2
