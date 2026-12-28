import OMAReductions.R_Erdos376_erdos_376_R1_H2_R1

-- Reduction Erdos376.erdos_376.R1.H2.R1.H1.R2 of step Erdos376.erdos_376.R1.H2.R1.H1
-- Credit: @dchaplinsky

namespace OMA.R_Erdos376_erdos_376_R1_H2_R1_H1_R2

/-!
## Central binomial coefficients coprime to 15

Write C(m) for the number of admissible n in [0,7^m), including zero.
The target asks whether C(m)/(7/4)^m is unbounded.

Unconditional results. For every L, eventually C(m) ≥ Lm (superlog172).
More precisely C(m) is at least a constant times m (log m)^0.31 for all
sufficiently large m (uniform172) and at least a constant times m^1.31
at arbitrarily large scales (subsequence172). Compare the logarithmic
lower bound of Han Yu, Theorem 2.4, https://arxiv.org/abs/2004.05924.
We use many different leading strings, align each pair by an irrational
rotation, then fill in the remaining digits exactly. The leading strings
can be recovered from the integer, even if the aligning shifts differ.

Reduction. H1 encodes short tails at either endpoint of a digit interval.
H2 is an averaged lower bound using only NONZERO differences of separately
admissible integers. The difficult estimate in H2 asks for no exact matches.
At the first overlapping pair of balanced prefix intervals, glue172 supplies
an exact match. Going one level down forces both tails close to endpoints.
The bound on the number of possible tails controls the loss in this transfer.
-/
open Finset
open scoped Classical

/-- A tail near an endpoint is determined by one flag, one digit and a short word. -/
def H1 : Prop :=
  ∀ (b d n z r R H : ℕ), b=2*d+1 → 0<d →
    (∀ j : ℕ, n/b^j%b ≤ d) → n/b^R = z/b^R → r ≤ R → R ≤ r+1 →
    (n%b^r < H ∨ (b^r-1)/2 < n%b^r + H) →
    ∃ v < 2*b, ∃ t < H, (∀ j : ℕ, t/b^j%b ≤ d) ∧
      n = z/b^R*b^R + (v%b)*b^r + (if v<b then t else (b^r-1)/2-t)

/-- A lower bound averaged over 0 < |a-b| < X^(1/25), for X = 7^(100k). -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ k ≥ N, 7^(35*k) ≤
    ((((Finset.range (7^(100*k))).filter fun n => ∀ j : ℕ, n/3^j%3 ≤ 1) ×ˢ
       ((Finset.range (7^(100*k))).filter fun n => ∀ j : ℕ, n/5^j%5 ≤ 2)).filter
      fun p => p.1 ≠ p.2 ∧ p.1 < p.2+7^(4*k) ∧ p.2 < p.1+7^(4*k)).card

lemma cons172 (b d n a : ℕ) (hb : b=2*d+1) (ha : a ≤ d)
    (ok : ∀ j : ℕ, n/b^j%b ≤ d) :
    ∀ j : ℕ, (a+b*n)/b^j%b ≤ d := by
  have ab : a < b := by omega
  intro j
  cases j with
  | zero =>
    rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ab]
    exact ha
  | succ j =>
    rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt ab,zero_add]
    exact ok j

theorem low172 (b d n r : ℕ) (hb : b=2*d+1) (hd : 0<d)
    (ok : ∀ j : ℕ, n/b^j%b ≤ d) :
    n % b^r ≤ (b^r-1)/2 ∧ (∀ j : ℕ, (n%b^r)/b^j%b ≤ d) ∧
      (∀ j : ℕ, ((b^r-1)/2 - n%b^r)/b^j%b ≤ d) := by
  induction r generalizing n with
  | zero =>
    rw [pow_zero,Nat.mod_one]
    have zero (j : ℕ) : 0/b^j%b ≤ d := by rw [Nat.zero_div,Nat.zero_mod];exact hd.le
    exact ⟨le_rfl,zero,zero⟩
  | succ r ih =>
    have first : n%b ≤ d := by simpa using ok 0
    have tail (j : ℕ) : (n/b)/b^j%b ≤ d := by
      rw [Nat.div_div_eq_div_mul,← pow_succ']
      exact ok _
    obtain ⟨le,small,other⟩ := ih (n/b) tail
    have half : (b^r.succ-1)/2 = d + b*((b^r-1)/2) := by
      have odd : Odd b := ⟨d,hb⟩
      obtain ⟨y,hy⟩ := (show Odd (b^r) from odd.pow)
      rw [pow_succ',hy,show (2*y+1-1)/2=y by omega]
      have eq : b*(2*y+1) = 2*(d+b*y)+1 := by rw [hb];ring
      rw [eq]
      omega
    rw [half,pow_succ',Nat.mod_mul]
    have mul := Nat.mul_le_mul_left b le
    refine ⟨Nat.add_le_add first mul,cons172 b d _ _ hb first small,?_⟩
    rw [show d+b*((b^r-1)/2) - (n%b+b*((n/b)%b^r)) =
      (d-n%b) + b*(((b^r-1)/2) - (n/b)%b^r) by
        rw [Nat.mul_sub]; omega]
    exact cons172 _ _ _ _ hb (Nat.sub_le _ _) other

theorem put172 (b d n r a : ℕ) (hb : b=2*d+1) (hd : 0<d)
    (ok : ∀ j : ℕ, n/b^j%b ≤ d) (lt : a<b^r) (low : ∀ j : ℕ, a/b^j%b ≤ d) :
    ∀ j : ℕ, (n/b^r*b^r+a)/b^j%b ≤ d := by
  intro j
  have base : 1 < b := by rw [hb];exact Nat.succ_lt_succ (Nat.mul_pos (by decide) hd)
  have bp : 0 < b^r := pow_pos (Nat.zero_lt_of_lt base) _
  by_cases small : j < r
  · have div : b^j * b ∣ b^r := by rw [← pow_succ];exact pow_dvd_pow _ small
    have eq : n/b^r*b^r+a ≡ a [MOD b^j*b] := by
      apply Nat.ModEq.of_dvd div
      rw [Nat.ModEq,Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod]
    rw [← Nat.mod_mul_right_div_self, show (n/b^r*b^r+a)%(b^j*b)=a%(b^j*b) from eq,
      Nat.mod_mul_right_div_self]
    exact low _
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt small)
    rw [pow_add,← Nat.div_div_eq_div_mul,mul_comm (n/b^r),add_comm,
      Nat.add_mul_div_left _ _ bp,Nat.div_eq_of_lt lt,zero_add,
      Nat.div_div_eq_div_mul,← pow_add]
    exact ok _

theorem appendDigit172 (b d r x c : ℕ) (db : d < b) (hx : x < b^r) (hc : c ≤ d)
    (ok : ∀ j : ℕ, x / b^j % b ≤ d) :
    x + c*b^r < b^(r+1) ∧ ∀ j : ℕ, (x + c*b^r) / b^j % b ≤ d := by
  have hb : 0 < b := by omega
  have lt : x + c*b^r < (d+1)*b^r := by
    rw [add_mul, one_mul]
    have := Nat.mul_le_mul_right (b^r) hc
    omega
  constructor
  · rw [pow_succ, mul_comm (b^r) b]
    exact lt.trans_le (Nat.mul_le_mul_right _ db)
  intro j
  rcases le_or_gt r j with h | h
  · apply (Nat.mod_le _ _).trans
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul (pow_pos hb j)).mpr
    exact lt.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb h))
  · have eq : b^r = b^j * (b^(r-j-1) * b) := by
      rw [← pow_succ, ← pow_add, show j + (r-j-1+1) = r by omega]
    rw [eq, mul_left_comm c, Nat.add_mul_div_left _ _ (pow_pos hb j),
      ← mul_assoc c, Nat.add_mul_mod_self_right]
    exact ok j

theorem cover172 (r s : ℕ) (bal3 : 3^r ≤ 3*5^s) (bal5 : 5^s ≤ 5*3^r) (z : ℕ)
    (hz : z ≤ (3^r-1)/2+(5^s-1)/2) :
    ∃ a b : ℕ, a < 3^r ∧ b < 5^s ∧ (∀ j : ℕ, a/3^j%3 ≤ 1) ∧
      (∀ j : ℕ, b/5^j%5 ≤ 2) ∧ a+b=z := by
  induction n : r+s using Nat.strong_induction_on generalizing r s z with
  | h n ih =>
    by_cases zero : r + s = 0
    · obtain ⟨rfl,rfl⟩ : r = 0 ∧ s = 0 := by omega
      simp only [pow_zero] at hz
      have : z = 0 := by omega
      exact ⟨0, 0, by simp, by simp, by simp, by simp, this.symm⟩
    rcases le_total (3*5^s) (5*3^r) with big | big
    · cases r with
      | zero =>
        cases s with
        | zero => omega
        | succ s =>
          have : 0 < (5:ℕ)^s := by positivity
          rw [pow_succ, pow_zero] at big
          omega
      | succ r =>
        rw [pow_succ] at bal3 big hz
        obtain ⟨t, ht⟩ : Odd ((3:ℕ)^r) := (show Odd (3:ℕ) from ⟨1,rfl⟩).pow
        have digit : ∃ c : ℕ, c ≤ 1 ∧ c*3^r ≤ z ∧ z - c*3^r ≤ (3^r-1)/2 + (5^s-1)/2 := by
          by_cases h : z < 3^r
          · exact ⟨0, by simp, by simp, by rw [zero_mul]; omega⟩
          · exact ⟨1, le_rfl, by rw [one_mul]; omega, by rw [one_mul]; omega⟩
        obtain ⟨c, hc, hcz, dz⟩ := digit
        obtain ⟨a,b,ha,hb,ua,ub,eq⟩ :=
          ih (r+s) (by omega) r s (by omega) (by omega) (z - c*3^r) dz rfl
        obtain ⟨lt, ok⟩ := appendDigit172 3 1 r a c (by decide) ha hc ua
        exact ⟨a + c*3^r, b, lt, hb, ok, ub, by omega⟩
    · cases s with
      | zero =>
        cases r with
        | zero => omega
        | succ r =>
          have : 0 < (3:ℕ)^r := by positivity
          rw [pow_succ, pow_zero] at big
          omega
      | succ s =>
        rw [pow_succ] at bal5 big hz
        obtain ⟨t, ht⟩ : Odd ((5:ℕ)^s) := (show Odd (5:ℕ) from ⟨2,rfl⟩).pow
        have digit : ∃ c : ℕ, c ≤ 2 ∧ c*5^s ≤ z ∧ z - c*5^s ≤ (3^r-1)/2 + (5^s-1)/2 := by
          by_cases h : z < 5^s
          · exact ⟨0, by simp, by simp, by rw [zero_mul]; omega⟩
          by_cases h' : z < 2*5^s
          · exact ⟨1, by decide, by rw [one_mul]; omega, by rw [one_mul]; omega⟩
          · exact ⟨2, le_rfl, by omega, by omega⟩
        obtain ⟨c, hc, hcz, dz⟩ := digit
        obtain ⟨a,b,ha,hb,ua,ub,eq⟩ :=
          ih (r+s) (by omega) r s (by omega) (by omega) (z - c*5^s) dz rfl
        obtain ⟨lt, ok⟩ := appendDigit172 5 2 s b c (by decide) hb hc ub
        exact ⟨a, b + c*5^s, ha, lt, ua, ok, by omega⟩

lemma paste172 (b d u r a : ℕ) (hb : b=2*d+1) (hd : 0<d)
    (ok : ∀ j : ℕ, u/b^j%b ≤ d) (lt : a<b^r) (low : ∀ j : ℕ, a/b^j%b ≤ d) :
    (b^r*u+a)/b^r = u ∧ ∀ j : ℕ, (b^r*u+a)/b^j%b ≤ d := by
  have pos : 0 < b^r := by
    have : 0 < b := by omega
    positivity
  have top : (b^r*u+a)/b^r = u := by
    rw [add_comm,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt lt,zero_add]
  refine ⟨top,fun j => ?_⟩
  rcases lt_or_ge j r with small|high
  · have eq : b^r*u+a ≡ a [MOD b^j*b] := by
      rw [← pow_succ]
      have h := (Nat.modEq_zero_iff_dvd.mpr
        ((pow_dvd_pow b small).trans (dvd_mul_right (b^r) u))).add_right a
      rwa [zero_add] at h
    rw [← Nat.mod_mul_right_div_self, show (b^r*u+a)%(b^j*b)=a%(b^j*b) from eq,
      Nat.mod_mul_right_div_self]
    exact low _
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le high
    rw [pow_add,← Nat.div_div_eq_div_mul,top]
    exact ok _

theorem glue172 (r s u v : ℕ) (bal : 3^r ≤ 3*5^s) (rev : 5^s ≤ 5*3^r)
    (oa : ∀ j : ℕ, u/3^j%3 ≤ 1) (ob : ∀ j : ℕ, v/5^j%5 ≤ 2)
    (left : 3^r*u ≤ 5^s*v+(5^s-1)/2) (right : 5^s*v ≤ 3^r*u+(3^r-1)/2) :
    ∃ z : ℕ, z/3^r = u ∧ z/5^s = v ∧ (∀ j : ℕ, z/3^j%3 ≤ 1) ∧ (∀ j : ℕ, z/5^j%5 ≤ 2) := by
  obtain ⟨a,b,ha,hb,xa,xb,eq⟩ := cover172 r s bal rev (5^s*v+(5^s-1)/2-3^r*u) (by omega)
  obtain ⟨small,_,y⟩ := low172 5 2 b s rfl (by decide) xb
  rw [Nat.mod_eq_of_lt hb] at small y
  obtain ⟨qa,ca⟩ := paste172 3 1 u r a rfl (by decide) oa ha xa
  obtain ⟨qb,cb⟩ := paste172 5 2 v s _ rfl (by decide) ob (by omega) y
  rw [show 5^s*v+((5^s-1)/2-b) = 3^r*u+a by omega] at qb cb
  exact ⟨_,qa,qb,ca,cb⟩

theorem net172 (a : ℝ) (r : ℚ) (ap : |a - (r:ℝ)| ≤ 1 / (r.den:ℝ)^2) (x : ℝ) :
    ∃ i : ℕ, i < r.den ∧ ∃ j : ℤ, |(i:ℝ)*a-x-j| ≤ 2/(r.den:ℝ) := by
  have d : 0 < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
  have dz : 0 < (r.den : ℤ) := Int.natCast_pos.mpr r.pos
  obtain ⟨u, v, bez⟩ := r.isCoprime_num_den
  let m := ⌊x * r.den⌋
  let i := ((m*u) % (r.den : ℤ)).toNat
  let j := -(m*v) - (m*u / (r.den : ℤ))*r.num
  have hi : (i : ℤ) = m*u % (r.den : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ dz.ne')
  have il : i < r.den := Int.ofNat_lt.mp (hi ▸ Int.emod_lt_of_pos _ dz)
  have he : (i : ℤ)*r.num = m + r.den*j := by
    rw [hi]
    dsimp only [j]
    linear_combination m * bez + r.num * Int.emod_add_mul_ediv (m*u) (r.den:ℤ)
  have re : (i : ℝ)*r.num = m + (r.den:ℝ)*j := by exact_mod_cast he
  have frac : (i:ℝ)*(r:ℝ) - x - j = ((m:ℝ) - x*r.den)/r.den := by
    apply (eq_div_iff d.ne').mpr
    rw [sub_mul, sub_mul, mul_assoc, Rat.cast_def, div_mul_cancel₀ _ d.ne']
    linarith
  have diff : |(m:ℝ) - x*r.den| ≤ 1 := by
    have hl : (m:ℝ) ≤ x*r.den := Int.floor_le _
    have hu : x*r.den < (m:ℝ) + 1 := Int.lt_floor_add_one _
    rw [abs_le]
    constructor <;> linarith
  refine ⟨i, il, j, ?_⟩
  calc
    |(i:ℝ)*a-x-j| = |(i:ℝ)*(a-r) + ((i:ℝ)*r-x-j)| := by congr 1; ring
    _ ≤ |(i:ℝ)*(a-r)| + |(i:ℝ)*r-x-j| := abs_add_le _ _
    _ ≤ (r.den:ℝ) * (1/(r.den:ℝ)^2) + 1/(r.den:ℝ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg i), frac, abs_div, abs_of_pos d]
      exact add_le_add (mul_le_mul (Nat.cast_le.mpr il.le) ap (abs_nonneg _) d.le)
        (div_le_div_of_nonneg_right diff d.le)
    _ = 2/(r.den:ℝ) := by field_simp; ring

theorem irrational172 : Irrational (Real.log 3 / Real.log 5) := by
  rintro ⟨r, hr⟩
  have d : 0 < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  rw [Rat.cast_def] at hr
  have np : 0 < (r.num:ℝ) := (div_pos_iff_of_pos_right d).mp (hr.symm ▸ div_pos h3 h5)
  have np' : 0 ≤ r.num := (Int.cast_pos.mp np).le
  have eq : (3:ℝ)^r.den = 5^r.num.toNat := by
    apply Real.log_injOn_pos (show (0:ℝ) < 3^r.den by positivity)
      (show (0:ℝ) < 5^r.num.toNat by positivity)
    rw [Real.log_pow, Real.log_pow, ← Int.cast_natCast r.num.toNat, Int.toNat_of_nonneg np']
    linarith [(div_eq_div_iff d.ne' h5.ne').mp hr]
  have en : (3:ℕ)^r.den = 5^r.num.toNat := by exact_mod_cast eq
  have h : (3:ℕ) ∣ 5^r.num.toNat := en ▸ dvd_pow_self 3 r.den_ne_zero
  exact (by decide : ¬ (3:ℕ) ∣ 5) ((by decide : Nat.Prime 3).dvd_of_dvd_pow h)

theorem near172 (N : ℕ) :
    ∃ r : ℚ, N ≤ r.den ∧ |Real.log 3 / Real.log 5 - (r:ℝ)| ≤ 1/(r.den:ℝ)^2 := by
  let a := Real.log 3 / Real.log 5
  have inf : {r : ℚ | |a - r| < 1 / (r.den:ℝ)^2}.Infinite :=
    Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational irrational172
  have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have pa : 0 < a := div_pos (Real.log_pos (by norm_num)) h5
  have la : a < 1 := (div_lt_one h5).mpr (Real.log_lt_log (by norm_num) (by norm_num))
  by_contra! h
  apply inf
  let f : ℤ × ℕ → ℚ := fun p => p.1 / (p.2:ℚ)
  apply (((Set.finite_Icc (-(N:ℤ)) (2*(N:ℤ))).prod (Set.finite_Iic N)).image f).subset
  intro r hr
  change |a - (r:ℝ)| < 1/(r.den:ℝ)^2 at hr
  have dl : r.den < N := by
    by_contra! ge
    exact (h r ge).not_ge hr.le
  have dp : 0 < (r.den:ℝ) := Nat.cast_pos.mpr r.pos
  have d1 : 1 ≤ (r.den:ℝ) := by exact_mod_cast r.pos
  have du : (r.den:ℝ) ≤ N := Nat.cast_le.mpr dl.le
  have small : |a - (r:ℝ)| ≤ 1 :=
    hr.le.trans (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ d1) |>.trans (by norm_num))
  obtain ⟨l,u⟩ := abs_le.mp small
  have low : -(1:ℝ) ≤ r := by linarith
  have top : (r:ℝ) ≤ 2 := by linarith
  rw [Rat.cast_def, le_div_iff₀ dp] at low
  rw [Rat.cast_def, div_le_iff₀ dp] at top
  have l' : -(N:ℝ) ≤ r.num := by linarith
  have u' : (r.num:ℝ) ≤ 2*N := by linarith
  exact ⟨(r.num,r.den), ⟨⟨by exact_mod_cast l',by exact_mod_cast u'⟩,dl.le⟩, r.num_div_den⟩

lemma alignGap172 (A B v q : ℕ) (ap : 0 < A) (bp : 0 < B) (vp : 1 ≤ v)
    (small : 128*v ≤ q)
    (gap : Real.log A - Real.log ((B:ℝ)*v) ≤ 8/(q:ℝ)) :
    A ≤ B*v+(B-1)/2 := by
  have pq : 0 < q := by omega
  have aq : (8:ℝ) < q := by exact_mod_cast (show 8 < q by omega)
  have va : (0:ℝ) < A := by positivity
  have vb : (0:ℝ) < B := by positivity
  have vv : (1:ℝ) ≤ v := by exact_mod_cast vp
  have upper := Real.log_le_sub_one_of_pos
    (by positivity : 0 < (B:ℝ)*v/A)
  rw [Real.log_div (by positivity) (by positivity)] at upper
  have lower : (1:ℝ) - 8/q ≤ (B:ℝ)*v/A := by linarith
  have scale : ((q:ℝ)-8)*A ≤ (q:ℝ)*((B:ℝ)*v) := by
    rw [← div_le_iff₀' (by positivity : (0:ℝ) < q), mul_div_right_comm,
      sub_div, div_self (by positivity : (q:ℝ) ≠ 0)]
    exact (le_div_iff₀ va).mp lower
  by_contra! h
  have bad : 2*((B:ℝ)*v)+B ≤ 2*(A:ℝ) := by
    exact_mod_cast (show 2*(B*v)+B ≤ 2*A by omega)
  have bound : 128*(v:ℝ) ≤ q := by exact_mod_cast small
  have good : (0:ℝ) < (q-8-16*v)*(B:ℝ) :=
    mul_pos (by linarith) vb
  linarith only [good,scale,mul_le_mul_of_nonneg_left bad (sub_nonneg.mpr aq.le)]

lemma alignLog172 (v : ℕ) (vp : 1 ≤ v) :
    0 ≤ Real.log v / Real.log 5 ∧ Real.log v / Real.log 5 ≤ 2 * (v:ℝ) := by
  have lv : (1:ℝ) ≤ v := by exact_mod_cast vp
  have five : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have lb : 4/5 ≤ Real.log 5 := by
    have e := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5⁻¹)
    rw [Real.log_inv] at e
    linarith
  refine ⟨div_nonneg (Real.log_nonneg lv) five.le,(div_le_iff₀ five).mpr ?_⟩
  have e := Real.log_le_sub_one_of_pos (by linarith : 0 < (v:ℝ))
  nlinarith

theorem prefixAlign172
    (r : ℚ) (ap : |Real.log 3 / Real.log 5 - (r:ℝ)| ≤ 1/(r.den:ℝ)^2)
    (u v T : ℕ) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (cu : 128*u ≤ r.den) (cv : 128*v ≤ r.den) (start : r.den ≤ T) :
    ∃ i j : ℕ, T ≤ i ∧ i < T+r.den ∧ j ≤ 2*(T+r.den) ∧
      3^i*u ≤ 5^j*v + (5^j-1)/2 ∧ 5^j*v ≤ 3^i*u+(3^i-1)/2 := by
  let a := Real.log 3 / Real.log 5
  have five : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have lower : 1/2 ≤ a := by
    have e := Real.log_le_log (by norm_num : (0:ℝ) < 5) (show (5:ℝ) ≤ 3^2 by norm_num)
    rw [Real.log_pow] at e
    unfold a
    apply (le_div_iff₀ five).mpr
    norm_num at e
    linarith
  have upper : a ≤ 1 := by
    unfold a
    rw [div_le_iff₀ five,one_mul]
    exact Real.log_le_log (by norm_num) (by norm_num)
  obtain ⟨e,he,z,hz⟩ :=
    net172 a r ap (Real.log v/Real.log 5 - Real.log u/Real.log 5 - (T:ℝ)*a)
  let i := T+e
  have ti : T ≤ i := by unfold i;omega
  have iq : i < T+r.den := by unfold i;omega
  have error : 2/(r.den:ℝ) ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0 < (r.den:ℝ)), one_mul]
    exact_mod_cast (show 2 ≤ r.den by omega)
  have near :
      |(i:ℝ)*a + Real.log u/Real.log 5 - Real.log v/Real.log 5 - (z:ℝ)| ≤ 2/(r.den:ℝ) := by
    unfold i
    rw [Nat.cast_add]
    convert hz using 2
    ring
  obtain ⟨ul,uh⟩ := alignLog172 u hu
  obtain ⟨vl,vh⟩ := alignLog172 v hv
  obtain ⟨left,right⟩ := abs_le.mp near
  have ip : 0 ≤ (i:ℝ) := by positivity
  have zl : 0 ≤ z := by
    have bound : 2*(v:ℝ)+1 ≤ (i:ℝ)/2 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
      exact_mod_cast (show (2*v+1)*2 ≤ i by omega)
    have nn : 0 ≤ (z:ℝ) := by
      linarith only [bound,ul,vh,right,error,mul_le_mul_of_nonneg_left lower ip]
    exact_mod_cast nn
  have zh : (z:ℝ) ≤ 2*((T:ℝ)+r.den) := by
    have bound : (i:ℝ)+2*u+1 ≤ 2*((T:ℝ)+r.den) := by
      exact_mod_cast (show i+2*u+1 ≤ 2*(T+r.den) by omega)
    linarith only [bound,uh,vl,left,error,mul_le_mul_of_nonneg_left upper ip]
  obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le zl
  push_cast at zh near
  refine ⟨i,j,ti,iq,by exact_mod_cast zh,?_⟩
  have gap : |Real.log ((3:ℝ)^i*u) - Real.log ((5:ℝ)^j*v)| ≤ 8/(r.den:ℝ) := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have eq : (i:ℝ)*Real.log 3 + Real.log u - ((j:ℝ)*Real.log 5 + Real.log v) =
        ((i:ℝ)*a + Real.log u/Real.log 5 - Real.log v/Real.log 5 - (j:ℝ))*Real.log 5 := by
      unfold a
      field_simp
      ring
    rw [eq,abs_mul,abs_of_pos five]
    have cap : Real.log 5 ≤ 4 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)]
    calc
      _ ≤ 2/(r.den:ℝ)*4 := mul_le_mul near cap five.le (by positivity)
      _ = _ := by ring
  constructor
  · apply alignGap172 _ _ _ _ (by positivity) (by positivity) hv cv
    push_cast
    exact (abs_le.mp gap).2
  · apply alignGap172 _ _ _ _ (by positivity) (by positivity) hu cu
    push_cast
    linarith only [(abs_le.mp gap).1]

theorem prefixSet172 (b d h : ℕ) (hb : b=2*d+1) (hd : 0<d) :
    ∃ U : Finset ℕ, U.card = (d+1)^h ∧ ∀ u ∈ U, b^h ≤ u ∧ 2*u < 3*b^h ∧
      ∀ j : ℕ, u/b^j%b ≤ d := by
  induction h with
  | zero =>
    refine ⟨{1}, by simp, ?_⟩
    intro u hu
    obtain rfl := mem_singleton.mp hu
    refine ⟨by simp, by simp, ?_⟩
    simpa using cons172 b d 0 1 hb hd (by simp)
  | succ h ih =>
    obtain ⟨U, count, ok⟩ := ih
    let f (z : ℕ × ℕ) := z.2 + b*z.1
    have top (z : ℕ × ℕ) (hz : z ∈ U ×ˢ range (d+1)) : f z / b = z.1 := by
      have digit := mem_range.mp (mem_product.mp hz).2
      unfold f
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    have inj : Set.InjOn f (U ×ˢ range (d+1) : Finset (ℕ × ℕ)) := by
      intro z hz w hw he
      have first : z.1 = w.1 := by rw [← top z hz, ← top w hw, he]
      unfold f at he
      rw [first] at he
      exact Prod.ext first (Nat.add_right_cancel he)
    refine ⟨(U ×ˢ range (d+1)).image f, ?_, ?_⟩
    · rw [card_image_of_injOn inj, card_product, card_range, count, pow_succ]
    intro u hu
    obtain ⟨⟨x, i⟩, hx, rfl⟩ := mem_image.mp hu
    have pair : x ∈ U ∧ i ∈ range (d+1) := mem_product.mp hx
    have hi := Nat.le_of_lt_succ (mem_range.mp pair.2)
    obtain ⟨lo, up, digits⟩ := ok x pair.1
    refine ⟨?_, ?_, cons172 b d x i hb hi digits⟩
    · rw [pow_succ']
      exact (Nat.mul_le_mul_left b lo).trans (Nat.le_add_left _ _)
    · change 2*(i+b*x) < 3*b^(h+1)
      rw [pow_succ']
      have le := Nat.mul_le_mul_left b (show 2*x+1 ≤ 3*b^h from up)
      nlinarith

theorem unique172 (b h x i j a c : ℕ) (hb : 3 ≤ b) (ha : b^h ≤ a)
    (la : 2*a < 3*b^h) (hc : b^h ≤ c) (lc : 2*c < 3*b^h)
    (ea : x/b^i = a) (ec : x/b^j = c) : i=j ∧ a=c := by
  have far (u v p q : ℕ) (eu : x/b^u = p) (ev : x/b^v = q) (uv : u < v) :
      3*q ≤ p := by
    have scale : 3 ≤ b^(v-u) :=
      hb.trans (by
        simpa using Nat.pow_le_pow_right (by omega : 0 < b) (show 1 ≤ v-u by omega))
    have div : p / b^(v-u) = q := by
      rw [← eu, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le uv.le, ev]
    exact (Nat.mul_le_mul_right q scale).trans (by rw [← div]; exact Nat.mul_div_le _ _)
  have same : i = j := by
    rcases lt_trichotomy i j with ij | ij | ji
    · have := far i j a c ea ec ij
      omega
    · exact ij
    · have := far j i c a ec ea ji
      omega
  exact ⟨same, by rw [← ea, ← ec, same]⟩


theorem bandSum172 (S : Finset ℕ) (q a N R : ℕ)
    (bound : ∀ i < N, R ≤ (S.filter fun z =>
      3^(a+(i+1)*q) ≤ z ∧ z < 3^(a+(i+1)*q+q)).card) :
    N*R ≤ S.card := by
  let A (i : ℕ) := S.filter fun z => 3^(a+(i+1)*q) ≤ z ∧ z < 3^(a+(i+1)*q+q)
  have separate (i j : ℕ) (h : i < j) : Disjoint (A i) (A j) := by
    apply Finset.disjoint_left.mpr
    intro z hi hj
    have le : a+(i+1)*q+q ≤ a+(j+1)*q := by
      rw [add_assoc, ← Nat.succ_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right q (Nat.succ_le_succ h)) _
    have power := Nat.pow_le_pow_right (by decide : 0 < 3) le
    exact (mem_filter.mp hi).2.2.not_ge (power.trans (mem_filter.mp hj).2.1)
  have dis : Set.PairwiseDisjoint (↑(range N) : Set ℕ) A := by
    intro i _ j _ ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact separate i j h
    · exact (separate j i h).symm
  have sub : (range N).biUnion A ⊆ S := by
    intro z hz
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp hi).1
  calc
    _ = ∑ _i ∈ range N, R := by simp
    _ ≤ ∑ i ∈ range N, (A i).card := sum_le_sum fun i hi => bound i (mem_range.mp hi)
    _ = ((range N).biUnion A).card := (card_biUnion dis).symm
    _ ≤ _ := card_le_card sub

theorem largeSum172 (S : Finset ℕ) (q a m R L : ℕ) (hq : 0<q) (low : 6*q ≤ m)
    (cost : 2*L*q ≤ R) (bound : ∀ i : ℕ, (i+3)*q ≤ m → R ≤ (S.filter fun z =>
      3^(a+(i+1)*q) ≤ z ∧ z < 3^(a+(i+1)*q+q)).card) :
    L*m ≤ S.card := by
  let N := m/q-2
  have six : 6 ≤ m/q := (Nat.le_div_iff_mul_le hq).mpr low
  have size : m < 2*N*q := (Nat.div_lt_iff_lt_mul hq).mp (by unfold N; omega)
  calc
    _ ≤ L*(2*N*q) := Nat.mul_le_mul_left _ size.le
    _ = N*(2*L*q) := by ring
    _ ≤ N*R := Nat.mul_le_mul_left _ cost
    _ ≤ S.card := by
      apply bandSum172 S q a N R
      intro i hi
      apply bound i
      exact (Nat.le_div_iff_mul_le hq).mp (by unfold N at hi; omega)


theorem scale172 (L N : ℕ) :
    ∃ (r : ℚ) (a h : ℕ), N ≤ r.den ∧
      |Real.log 3 / Real.log 5 - (r:ℝ)| ≤ 1/(r.den:ℝ)^2 ∧ a ≤ r.den ∧
      5^h ≤ 3^a ∧ 3^a ≤ 3*5^h ∧ 640*5^h ≤ r.den ∧ r.den < 3200*5^h ∧
      2*L*r.den ≤ 2^a*3^h := by
  obtain ⟨r, hr, ap⟩ := near172 (max N (640*5^(32000*L)))
  obtain ⟨nr, large⟩ := max_le_iff.mp hr
  let h := Nat.log 5 (r.den / 640)
  let a := Nat.log 3 (5^h) + 1
  have lg : 5^(32000*L) ≤ r.den/640 := by
    rw [Nat.le_div_iff_mul_le (by decide), mul_comm]
    exact large
  have hp : 32000*L ≤ h := Nat.le_log_of_pow_le (by decide) lg
  have pd : 0 < r.den/640 := lt_of_lt_of_le (by positivity) lg
  have dl : 640*5^h ≤ r.den := by
    rw [mul_comm, ← Nat.le_div_iff_mul_le (by decide)]
    exact Nat.pow_log_le_self _ pd.ne'
  have du : r.den < 3200*5^h := by
    have hi : r.den/640 < 5^(h+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [pow_succ] at hi
    omega
  have fh : (5:ℕ)^h ≠ 0 := by positivity
  have ad : a ≤ r.den := (Nat.log_lt_self 3 fh).trans_le (by omega)
  have lo : 5^h ≤ 3^a := (Nat.lt_pow_succ_log_self (by decide : 1 < 3) _).le
  have hi : 3^a ≤ 3*5^h := by
    dsimp only [a]
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 3 fh)
  have ha : h ≤ a := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp
    ((Nat.pow_le_pow_left (by decide : 3 ≤ 5) h).trans lo)
  have bern : ∀ t : ℕ, (5+t)*5^t ≤ 5*6^t := by
    intro t
    induction t with
    | zero => norm_num
    | succ t ih =>
      rw [pow_succ, pow_succ]
      linarith only [ih, Nat.zero_le (t*5^t)]
  refine ⟨r,a,h,nr,ap,ad,lo,hi,dl,du,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 5)
  calc
    5 * (2*L*r.den) ≤ 5 * (2*L*(3200*5^h)) := by gcongr
    _ = (32000*L)*5^h := by ring
    _ ≤ (5+h)*5^h := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 5*6^h := bern h
    _ = 5*(2^h*3^h) := by rw [← mul_pow, show (2:ℕ)*3 = 6 by decide]
    _ ≤ 5*(2^a*3^h) := by gcongr; decide

theorem powerScale172 (a h q : ℕ) (lo : 5^h ≤ 3^a) (hi : q < 3200*5^h) :
    q^131 ≤ 3200^131 * (2^a*3^h)^100 := by
  have left : (5^h)^63 ≤ (2^a)^100 := by
    calc
      (5^h)^63 ≤ (3^a)^63 := Nat.pow_le_pow_left lo _
      _ = (3^63)^a := by rw [← pow_mul, ← pow_mul, mul_comm a]
      _ ≤ (2^100)^a := Nat.pow_le_pow_left (by decide) _
      _ = (2^a)^100 := by rw [← pow_mul, ← pow_mul, mul_comm a]
  have right : (5^h)^68 ≤ (3^h)^100 := by
    calc
      (5^h)^68 = (5^68)^h := by rw [← pow_mul, ← pow_mul, mul_comm h]
      _ ≤ (3^100)^h := Nat.pow_le_pow_left (by decide) _
      _ = (3^h)^100 := by rw [← pow_mul, ← pow_mul, mul_comm h]
  calc
    q^131 ≤ (3200*5^h)^131 := Nat.pow_le_pow_left hi.le _
    _ = 3200^131 * ((5^h)^63 * (5^h)^68) := by rw [mul_pow, ← pow_add]
    _ ≤ 3200^131 * ((2^a)^100 * (3^h)^100) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul left right)
    _ = 3200^131 * (2^a*3^h)^100 := by rw [mul_pow]

theorem band172 (r : ℚ) (a h T m : ℕ)
    (ap : |Real.log 3 / Real.log 5 - (r:ℝ)| ≤ 1/(r.den:ℝ)^2)
    (lo : 5^h ≤ 3^a) (hi : 3^a ≤ 3*5^h) (limit : 640*5^h ≤ r.den)
    (start : r.den ≤ T) (cap : a+T+r.den ≤ m) :
    2^a*3^h ≤ (((Finset.range (7^m)).filter fun n =>
      (∀ j : ℕ, n/3^j%3 ≤ 1) ∧ (∀ j : ℕ, n/5^j%5 ≤ 2)).filter fun z =>
      3^(a+T) ≤ z ∧ z < 3^(a+T+r.den)).card := by
  obtain ⟨U,hu,ua⟩ := prefixSet172 3 1 a rfl (by decide)
  obtain ⟨V,hv,vb⟩ := prefixSet172 5 2 h rfl (by decide)
  let S := ((Finset.range (7^m)).filter fun n =>
    (∀ j : ℕ, n/3^j%3 ≤ 1) ∧ (∀ j : ℕ, n/5^j%5 ≤ 2)).filter fun z =>
    3^(a+T) ≤ z ∧ z < 3^(a+T+r.den)
  have pick (p : ℕ × ℕ) (hp : p ∈ U ×ˢ V) :
      ∃ z ∈ S, (∃ i : ℕ, z/3^i=p.1) ∧ (∃ j : ℕ, z/5^j=p.2) := by
    obtain ⟨u,v⟩ := p
    obtain ⟨lu,eu,ou⟩ := ua u (mem_product.mp hp).1
    obtain ⟨lv,ev,ov⟩ := vb v (mem_product.mp hp).2
    have pu : 0 < u := lt_of_lt_of_le (by positivity) lu
    have pv : 0 < v := lt_of_lt_of_le (by positivity) lv
    obtain ⟨i,j,low,high,_,ij,ji⟩ :=
      prefixAlign172 r ap u v T pu pv (by omega) (by omega) start
    have bal : 3^i ≤ 3*5^j := by
      apply Nat.le_of_mul_le_mul_right _ pu
      have hh := Nat.mul_le_mul_left (5^j) (show 2*v+1 ≤ 3*u by omega)
      have half : (2:ℕ)*((5^j-1)/2) ≤ 5^j := (Nat.mul_div_le _ _).trans (Nat.sub_le _ _)
      nlinarith only [ij,hh,half,Nat.zero_le (5^j*u)]
    have rev : 5^j ≤ 5*3^i := by
      apply Nat.le_of_mul_le_mul_right _ pv
      have hh := Nat.mul_le_mul_left (3^i) (show 2*u+1 ≤ 9*v by omega)
      have half : (2:ℕ)*((3^i-1)/2) ≤ 3^i := (Nat.mul_div_le _ _).trans (Nat.sub_le _ _)
      nlinarith only [ji,hh,half,Nat.zero_le (3^i*v)]
    obtain ⟨z,zu,zv,oz,oz'⟩ := glue172 i j u v bal rev ou ov ij ji
    have lower : 3^(a+T) ≤ z := by
      calc
        _ ≤ 3^(a+i) := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ z := by
          rw [pow_add, ← Nat.le_div_iff_mul_le (by positivity),zu]
          exact lu
    have upper : z < 3^(a+T+r.den) := by
      calc
        z < 3^(a+1+i) := by
          rw [pow_add, ← Nat.div_lt_iff_lt_mul (by positivity),zu,pow_succ]
          omega
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    have small : z < 7^m := upper.trans_le ((Nat.pow_le_pow_right (by decide : 0 < 3)
      cap).trans (Nat.pow_le_pow_left (by decide) m))
    exact ⟨z,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr small,oz,oz'⟩,lower,upper⟩,
      ⟨i,zu⟩,j,zv⟩
  choose! f hit witnesses using pick
  have inj : Set.InjOn f (↑(U ×ˢ V) : Set (ℕ × ℕ)) := by
    intro x hx y hy equality
    obtain ⟨⟨i,xi⟩,j,xj⟩ := witnesses x hx
    obtain ⟨⟨k,yk⟩,l,yl⟩ := witnesses y hy
    rw [equality] at xi xj
    obtain ⟨ux,vx⟩ := mem_product.mp hx
    obtain ⟨uy,vy⟩ := mem_product.mp hy
    exact Prod.ext
      (unique172 3 a _ i k _ _ (by decide) (ua _ ux).1 (ua _ ux).2.1
        (ua _ uy).1 (ua _ uy).2.1 xi yk).2
      (unique172 5 h _ j l _ _ (by decide) (vb _ vx).1 (vb _ vx).2.1
        (vb _ vy).1 (vb _ vy).2.1 xj yl).2
  calc
    _ = (U ×ˢ V).card := by rw [card_product,hu,hv]
    _ ≤ S.card := card_le_card_of_injOn f hit inj

theorem superlog172 (L : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M, L*m ≤ ((Finset.range (7^m)).filter fun n =>
      (∀ j : ℕ, n/3^j%3 ≤ 1) ∧ (∀ j : ℕ, n/5^j%5 ≤ 2)).card := by
  obtain ⟨r,a,h,_,ap,aq,lo,hi,limit,_,cost⟩ := scale172 L 0
  refine ⟨6*r.den,fun m hm => largeSum172 _ r.den a m _ L r.pos hm cost ?_⟩
  intro i upper
  rw [add_mul] at upper
  apply band172 r a h _ m ap lo hi limit <;> rw [add_mul] <;> omega

theorem subsequence172 (N : ℕ) :
    ∃ m ≥ N, m^131 ≤ 9600^131 * (((Finset.range (7^m)).filter fun n =>
      (∀ j : ℕ, n/3^j%3 ≤ 1) ∧ (∀ j : ℕ, n/5^j%5 ≤ 2)).card)^100 := by
  obtain ⟨r,a,h,n,ap,aq,lo,hi,limit,upper,_⟩ := scale172 0 N
  have large := (band172 r a h r.den (3*r.den) ap lo hi limit le_rfl (by omega)).trans
    (Finset.card_filter_le _ _)
  refine ⟨3*r.den,by omega,?_⟩
  calc
    _ = 3^131 * r.den^131 := by rw [mul_pow]
    _ ≤ 3^131 * (3200^131 * (2^a*3^h)^100) :=
      Nat.mul_le_mul_left _ (powerScale172 a h r.den lo upper)
    _ = 9600^131 * (2^a*3^h)^100 := by rw [← mul_assoc,← mul_pow,show (3:ℕ)*3200=9600 by decide]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left large _)

theorem total172 (S : Finset ℕ) (q a m R : ℕ) (hq : 0<q) (low : 6*q ≤ m)
    (cost : q^131 ≤ 3200^131 * R^100)
    (bound : ∀ i : ℕ, (i+3)*q ≤ m → R ≤ (S.filter fun z =>
      3^(a+(i+1)*q) ≤ z ∧ z < 3^(a+(i+1)*q+q)).card) :
    m^100 * q^31 ≤ 2^100 * 3200^131 * S.card^100 := by
  let N := m/q-2
  have six : 6 ≤ m/q := (Nat.le_div_iff_mul_le hq).mpr low
  have size : m < 2*N*q := (Nat.div_lt_iff_lt_mul hq).mp (by unfold N; omega)
  have hits : N*R ≤ S.card := by
    apply bandSum172 S q a N R
    intro i hi
    apply bound i
    exact (Nat.le_div_iff_mul_le hq).mp (by unfold N at hi; omega)
  calc
    _ ≤ (2*N*q)^100 * q^31 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left size.le _)
    _ = (2*N)^100 * q^131 := by rw [mul_pow, mul_assoc, ← pow_add]
    _ ≤ (2*N)^100 * (3200^131 * R^100) := Nat.mul_le_mul_left _ cost
    _ = 2^100 * 3200^131 * (N*R)^100 := by
      rw [mul_pow, mul_pow, mul_mul_mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hits _)

theorem choose172 (q : ℕ) (large : 640 ≤ q) :
    ∃ a h : ℕ, a ≤ q ∧ 5^h ≤ 3^a ∧ 3^a ≤ 3*5^h ∧ 640*5^h ≤ q ∧ q < 3200*5^h := by
  let h := Nat.log 5 (q / 640)
  let a := Nat.log 3 (5^h) + 1
  have pd : 0 < q/640 := by omega
  have dl : 640*5^h ≤ q := by
    rw [mul_comm, ← Nat.le_div_iff_mul_le (by decide)]
    exact Nat.pow_log_le_self _ pd.ne'
  have du : q < 3200*5^h := by
    have hi : q/640 < 5^(h+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [pow_succ] at hi
    omega
  have fh : (5:ℕ)^h ≠ 0 := by positivity
  have ad : a ≤ q := (Nat.log_lt_self 3 fh).trans_le (by omega)
  have lo : 5^h ≤ 3^a := (Nat.lt_pow_succ_log_self (by decide : 1 < 3) _).le
  have hi : 3^a ≤ 3*5^h := by
    dsimp only [a]
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 3 fh)
  exact ⟨a, h, ad, lo, hi, dl, du⟩


lemma oddLogGap172 (A B : ℕ) (ap : 0 < A) (bp : 0 < B) (ao : Odd A) (bo : Odd B)
    (ne : A ≠ B) : 2 / ((A:ℝ) + 2) ≤ |Real.log A - Real.log B| := by
  obtain ⟨i, hi⟩ := ao
  obtain ⟨j, hj⟩ := bo
  have pa : 0 < (A:ℝ) := by exact_mod_cast ap
  have pb : 0 < (B:ℝ) := by exact_mod_cast bp
  rcases ne.lt_or_gt with h | h
  · have le : (A:ℝ) + 2 ≤ B := by exact_mod_cast (show A + 2 ≤ B by omega)
    have hlog := Real.log_le_log (by positivity) le
    have e := Real.log_le_sub_one_of_pos (by positivity : 0 < (A:ℝ)/((A:ℝ)+2))
    rw [Real.log_div pa.ne' (by positivity)] at e
    have id : (A:ℝ)/((A:ℝ)+2) - 1 = -(2/((A:ℝ)+2)) := by field_simp; ring
    rw [id] at e
    exact le_trans (by linarith : 2/((A:ℝ)+2) ≤ -(Real.log A - Real.log B))
      (neg_le_abs _)
  · have le : (B:ℝ) + 2 ≤ A := by exact_mod_cast (show B + 2 ≤ A by omega)
    have e := Real.log_le_sub_one_of_pos (by positivity : 0 < (B:ℝ)/A)
    rw [Real.log_div pb.ne' pa.ne'] at e
    have id : (B:ℝ)/A + 2/(A:ℝ) ≤ 1 := by
      rw [← add_div, div_le_iff₀ pa, one_mul]
      exact le
    calc
      2/((A:ℝ)+2) ≤ 2/(A:ℝ) := div_le_div_of_nonneg_left (by norm_num) pa (by linarith)
      _ ≤ Real.log A - Real.log B := by linarith
      _ ≤ _ := le_abs_self _

theorem gapStrong172 (N : ℕ) (hn : 1 ≤ N) :
    ∃ r : ℚ, r.den ≤ N ∧ |Real.log 3 / Real.log 5 - (r:ℝ)| ≤ 1/(r.den:ℝ)^2 ∧
      N ≤ 3^r.den := by
  let a := Real.log 3 / Real.log 5
  obtain ⟨r, hr, hd⟩ := Real.exists_rat_abs_sub_le_and_den_le a hn
  have dp : 0 < (r.den:ℝ) := Nat.cast_pos.mpr r.pos
  have np : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have five : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have bound : Real.log 5 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num), show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  refine ⟨r,hd,hr.trans ?_,?_⟩
  · rw [sq]
    exact one_div_le_one_div_of_le (mul_pos dp dp)
      (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hd).trans (by linarith)) dp.le)
  have err : |a*r.den - (r.num:ℝ)| ≤ 1/((N:ℝ)+1) := by
    have e := mul_le_mul_of_nonneg_right hr dp.le
    rw [← abs_of_pos dp, ← abs_mul, sub_mul, Rat.cast_def, abs_of_pos dp,
      div_mul_cancel₀ _ dp.ne', ← div_div, div_mul_cancel₀ _ dp.ne'] at e
    exact e
  have nn : 0 ≤ r.num := by
    have prod : 0 ≤ a * r.den :=
      mul_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) five.le) dp.le
    have lt : 1 / ((N:ℝ)+1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have lo : -(1:ℝ) < r.num := by linarith only [prod,lt,(abs_le.mp err).2]
    have li : -(1:ℤ) < r.num := by exact_mod_cast lo
    omega
  have bad : (3:ℕ)^r.den ≠ 5^r.num.toNat := by
    intro eq
    have dv : (3:ℕ) ∣ 5^r.num.toNat := eq ▸ dvd_pow_self 3 r.den_ne_zero
    exact (by decide : ¬ (3:ℕ) ∣ 5) ((by decide : Nat.Prime 3).dvd_of_dvd_pow dv)
  have lg := oddLogGap172 (3^r.den) (5^r.num.toNat) (by positivity) (by positivity)
    (show Odd (3:ℕ) from ⟨1,rfl⟩).pow (show Odd (5:ℕ) from ⟨2,rfl⟩).pow bad
  push_cast at lg
  rw [Real.log_pow, Real.log_pow, ← Int.cast_natCast r.num.toNat, Int.toNat_of_nonneg nn] at lg
  have eq : (r.den:ℝ)*Real.log 3 - (r.num:ℝ)*Real.log 5 =
      (a*r.den - (r.num:ℝ))*Real.log 5 := by
    unfold a
    field_simp
  rw [eq, abs_mul, abs_of_pos five] at lg
  have lt : 2/((3:ℝ)^r.den + 2) < 2/((N:ℝ)+1) := by
    calc
      _ ≤ _ := lg
      _ ≤ 1 / ((N:ℝ)+1) * Real.log 5 := mul_le_mul_of_nonneg_right err five.le
      _ < 1 / ((N:ℝ)+1) * 2 := mul_lt_mul_of_pos_left bound (by positivity)
      _ = _ := by ring
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at lt
  have lt' : (N:ℝ)+1 < (3:ℝ)^r.den + 2 := by linarith
  have lt'' : N+1 < 3^r.den + 2 := by exact_mod_cast lt'
  omega

theorem gap172 (N : ℕ) (hn : 1 ≤ N) :
    ∃ r : ℚ, r.den ≤ N ∧ |Real.log 3 / Real.log 5 - (r:ℝ)| ≤ 1/(r.den:ℝ)^2 ∧
      N ≤ 100 * 5^r.den := by
  obtain ⟨r, hd, ap, low⟩ := gapStrong172 N hn
  exact ⟨r, hd, ap, low.trans ((Nat.pow_le_pow_left (by decide : 3 ≤ 5) r.den).trans
    (by omega))⟩

theorem uniform172 (m : ℕ) (large : 6*3^640 ≤ m) :
    m^100 * (Nat.log 3 (m/6))^31 ≤ 2^100 * 3200^131 *
      (((Finset.range (7^m)).filter fun n =>
        (∀ j : ℕ, n/3^j%3 ≤ 1) ∧ (∀ j : ℕ, n/5^j%5 ≤ 2)).card)^100 := by
  have two : 3^640 ≤ m/6 := (Nat.le_div_iff_mul_le (by decide)).mpr (by rwa [mul_comm])
  have one : 1 ≤ m/6 := le_trans (by positivity : 0 < (3:ℕ)^640) two
  obtain ⟨r,small,ap,upper⟩ := gapStrong172 (m/6) one
  have big : 640 ≤ r.den := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp
    exact le_trans two upper
  obtain ⟨a,h,aq,lo,hi,limit,hi'⟩ := choose172 _ big
  have cost := powerScale172 a h _ lo hi'
  have lg : Nat.log 3 (m/6) ≤ r.den :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp
      ((Nat.pow_log_le_self _ (by omega : m/6 ≠ 0)).trans upper)
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lg _)).trans
    (total172 _ _ a m _ r.pos (by omega) cost ?_)
  intro i upper'
  rw [add_mul] at upper'
  apply band172 r a h _ m ap lo hi limit <;> rw [add_mul] <;> omega

-- Adapted from the Kummer argument in GrahamBands.lean, credit to @DevinWatson.
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-divisibility-of-central-binomial-coefficients.R1.lean
lemma carry172 (p d n : ℕ) (hp : p.Prime) (pd : p = 2*d+1) :
    p.Coprime ((2*n).choose n) ↔ ∀ j : ℕ, n/p^j%p ≤ d := by
  have : Fact p.Prime := ⟨hp⟩
  have nz : (n+n).choose n ≠ 0 := (Nat.choose_pos (by omega : n ≤ n+n)).ne'
  have test (j : ℕ) := @padicValNat_choose' p n n
    (Nat.log p (n+n)+j+2) ⟨hp⟩ (by omega)
  rw [two_mul,hp.coprime_iff_not_dvd]
  constructor
  · intro h j
    by_contra! big
    have digit : p ≤ n/p^j%p + n/p^j%p := by omega
    have carry : p^(j+1) ≤ n%p^(j+1) + n%p^(j+1) := by
      have mul := Nat.mul_le_mul_left (p^j) digit
      rw [mul_add] at mul
      have := Nat.zero_le (n%p^j)
      rw [pow_succ,Nat.mod_mul]
      omega
    have hit : 0 < padicValNat p ((n+n).choose n) := by
      rw [test j]
      exact card_pos.mpr ⟨j+1,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,carry⟩⟩
    apply h
    rw [← pow_one p]
    exact (padicValNat_dvd_iff_le nz).mpr hit
  · intro h dvd
    have low (j : ℕ) : 2*(n%p^j) < p^j := by
      induction j with
      | zero => simp [Nat.mod_one]
      | succ j ih =>
        have small : 2*(n/p^j%p)+1 ≤ p := by have := h j;omega
        have mul := Nat.mul_le_mul_left (p^j) small
        rw [mul_add,mul_one,mul_left_comm (p^j) 2] at mul
        rw [pow_succ,Nat.mod_mul]
        omega
    have hit := one_le_padicValNat_of_dvd nz dvd
    rw [test 0] at hit
    obtain ⟨j,hj⟩ := card_pos.mp hit
    have carry := (mem_filter.mp hj).2
    have := low j
    omega

theorem kummer172 (n : ℕ) : Nat.Coprime ((2*n).choose n) 15 ↔
    ((∀ j : ℕ, n/3^j%3 ≤ 1) ∧ (∀ j : ℕ, n/5^j%5 ≤ 2)) := by
  change Nat.Coprime _ (3*5) ↔ _
  rw [Nat.coprime_comm,Nat.coprime_mul_iff_left,
    carry172 3 1 n (by decide) rfl,carry172 5 2 n (by decide) rfl]

lemma balanced172 (m : ℕ) :
    ∃ r s : ℕ, r ≤ 2*m+1 ∧ s ≤ 2*m+1 ∧
      7^m < 3^r ∧ 7^m < 5^s ∧ 3^r ≤ 3*7^m ∧ 5^s ≤ 5*7^m := by
  have bound (p : ℕ) (hp : 3 ≤ p) :
      ∃ r ≤ 2*m+1, 7^m < p^r ∧ p^r ≤ p*7^m := by
    have low : 7^m < p^(2*m+1) := by
      rw [pow_succ',pow_mul]
      have pp : 7^m ≤ (p^2)^m := Nat.pow_le_pow_left (by nlinarith) _
      nlinarith [show 0 < (7:ℕ)^m by positivity]
    refine ⟨Nat.log p (7^m)+1,Nat.log_lt_of_lt_pow (by positivity) low,
      Nat.lt_pow_succ_log_self (by omega) _,?_⟩
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by positivity))
  obtain ⟨r,rr,hr,br⟩ := bound 3 (by decide)
  obtain ⟨s,ss,hs,bs⟩ := bound 5 (by decide)
  exact ⟨r,s,rr,ss,hr,hs,br,bs⟩

lemma shrink172 (R S : ℕ) (pos : 0 < R+S) (bal : 3^R ≤ 3*5^S) (rev : 5^S ≤ 5*3^R) :
    ∃ r s : ℕ, r ≤ R ∧ R ≤ r+1 ∧ s ≤ S ∧ S ≤ s+1 ∧ r+s < R+S ∧
      3^r ≤ 3*5^s ∧ 5^s ≤ 5*3^r := by
  rcases le_total (3*5^S) (5*3^R) with h|h
  · have g : 0 < R := by
      by_contra! hR
      rw [show R=0 by omega,pow_zero] at h
      exact (one_lt_pow₀ (by decide : 1 < (5:ℕ)) (show S≠0 by omega)).not_ge (by omega)
    have e : 3^R = 3*3^(R-1) := by rw [← pow_succ',Nat.sub_add_cancel g]
    exact ⟨R-1,S,by omega,by omega,le_rfl,by omega,by omega,by omega,by omega⟩
  · have g : 0 < S := by
      by_contra! hS
      rw [show S=0 by omega,pow_zero] at h
      exact (one_lt_pow₀ (by decide : 1 < (3:ℕ)) (show R≠0 by omega)).not_ge (by omega)
    have e : 5^S = 5*5^(S-1) := by rw [← pow_succ',Nat.sub_add_cancel g]
    exact ⟨R,S-1,le_rfl,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem meet172 (a b H m : ℕ) (ha : a < 7^m) (hb : b < 7^m)
    (oa : ∀ j : ℕ, a/3^j%3 ≤ 1) (ob : ∀ j : ℕ, b/5^j%5 ≤ 2)
    (ab : a < b+H) (ba : b < a+H) :
    ∃ R S r s : ℕ, R ≤ 2*m+1 ∧ S ≤ 2*m+1 ∧ 3^R ≤ 3*7^m ∧
      3^R ≤ 3*5^S ∧ 5^S ≤ 5*3^R ∧
      a/3^R*3^R ≤ b/5^S*5^S+(5^S-1)/2 ∧ b/5^S*5^S ≤ a/3^R*3^R+(3^R-1)/2 ∧
      r ≤ R ∧ R ≤ r+1 ∧ s ≤ S ∧ S ≤ s+1 ∧
      (a%3^r < H ∨ (3^r-1)/2 < a%3^r+H) ∧ (b%5^s < H ∨ (5^s-1)/2 < b%5^s+H) := by
  classical
  let P (n : ℕ) : Prop := ∃ R S : ℕ, R+S=n ∧ R ≤ 2*m+1 ∧ S ≤ 2*m+1 ∧ 3^R ≤ 3*7^m ∧
      3^R ≤ 3*5^S ∧ 5^S ≤ 5*3^R ∧
      a/3^R*3^R ≤ b/5^S*5^S+(5^S-1)/2 ∧ b/5^S*5^S ≤ a/3^R*3^R+(3^R-1)/2
  have good : ∃ n, P n := by
    obtain ⟨r,s,rr,ss,hr,hs,br,bs⟩ := balanced172 m
    refine ⟨r+s,r,s,rfl,rr,ss,br,by omega,by omega,?_⟩
    simp [Nat.div_eq_of_lt (ha.trans hr),Nat.div_eq_of_lt (hb.trans hs)]
  obtain ⟨R,S,h,rr,ss,br,bal,rev,left,right⟩ := Nat.find_spec good
  by_cases z : R+S=0
  · exact ⟨R,S,0,0,rr,ss,br,bal,rev,left,right,by omega,by omega,by omega,by omega,
      Or.inl (by simp;omega),Or.inl (by simp;omega)⟩
  obtain ⟨r,s,lr,ur,ls,us,lt,v,w⟩ := shrink172 R S (by omega) bal rev
  have dis : ¬ (a/3^r*3^r ≤ b/5^s*5^s+(5^s-1)/2 ∧ b/5^s*5^s ≤ a/3^r*3^r+(3^r-1)/2) := by
    intro near
    exact Nat.find_min good (by omega : r+s < Nat.find good)
      ⟨r,s,rfl,by omega,by omega,(Nat.pow_le_pow_right (by decide) lr).trans br,v,w,near⟩
  have ea := Nat.div_add_mod a (3^r)
  have eb := Nat.div_add_mod b (5^s)
  rw [mul_comm] at ea eb
  have la := (low172 3 1 a r rfl (by decide) oa).1
  have lb := (low172 5 2 b s rfl (by decide) ob).1
  exact ⟨R,S,r,s,rr,ss,br,bal,rev,left,right,lr,ur,ls,us,by omega,by omega⟩

open scoped Classical in
theorem wordBound172 (b d h H : ℕ) (hb : b=2*d+1) (hd : 0<d) (cap : H ≤ b^h) :
    ((Finset.range H).filter (fun n => ∀ j : ℕ, n/b^j%b ≤ d)).card ≤ (d+1)^h := by
  have bp : 0 < b := by omega
  induction h generalizing H with
  | zero =>
    exact (card_filter_le _ _).trans ((card_range H).le.trans (by simpa using cap))
  | succ h ih =>
    let S := (range H).filter (fun n => ∀ j : ℕ, n/b^j%b ≤ d)
    let low (n : ℕ) := n%b
    have sub : ∀ x ∈ S, low x ∈ range (d+1) := by
      intro x hx
      apply mem_range.mpr
      exact Nat.lt_succ_of_le (by simpa [low] using (mem_filter.mp hx).2 0)
    rw [card_eq_sum_card_fiberwise sub]
    refine (sum_le_sum (g := fun _ => (d+1)^h) ?_).trans_eq (by simp [pow_succ'])
    intro i _
    let A := S.filter fun x => low x = i
    let top (x : ℕ) := x/b
    have inj : Set.InjOn top A := by
      intro x hx y hy he
      have lo : x%b = y%b := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      unfold top at he
      calc
        x = x%b + b*(x/b) := (Nat.mod_add_div x _).symm
        _ = y := by rw [he, lo, Nat.mod_add_div]
    rw [← card_image_of_injOn inj]
    refine (card_le_card ?_).trans (ih (b^h) le_rfl)
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨lt, ok⟩ := mem_filter.mp (mem_filter.mp hx).1
    apply mem_filter.mpr
    constructor
    · exact mem_range.mpr ((Nat.div_lt_iff_lt_mul bp).mpr
        (by rw [← pow_succ]; exact (mem_range.mp lt).trans_le cap))
    · intro j
      unfold top
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact ok (j+1)


open scoped Classical in
theorem pairBound172 (encode172 : H1) (m H u v : ℕ) (u3 : H ≤ 3^u) (v5 : H ≤ 5^v) :
    ((((Finset.range (7^m)).filter fun n => ∀ j : ℕ, n/3^j%3 ≤ 1) ×ˢ
       ((Finset.range (7^m)).filter fun n => ∀ j : ℕ, n/5^j%5 ≤ 2)).filter
      fun p => p.1 < p.2+H ∧ p.2 < p.1+H).card ≤
    (((Finset.range (7^(m+1))).filter fun n =>
      (∀ j : ℕ, n/3^j%3 ≤ 1) ∧ (∀ j : ℕ, n/5^j%5 ≤ 2)).card) *
      (2*m+2)^4 * 60 * (2^u*3^v) := by
  let C := (range (7^(m+1))).filter fun n =>
    (∀ j : ℕ, n/3^j%3 ≤ 1) ∧ (∀ j : ℕ, n/5^j%5 ≤ 2)
  let A := (range H).filter fun n => ∀ j : ℕ, n/3^j%3 ≤ 1
  let B := (range H).filter fun n => ∀ j : ℕ, n/5^j%5 ≤ 2
  let I := range (2*m+2)
  let D := C ×ˢ (((I ×ˢ I) ×ˢ (I ×ˢ I)) ×ˢ ((range 6 ×ˢ range 10) ×ˢ (A ×ˢ B)))
  let decode : ℕ × ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ
    | (z,((R,S),(r,s)),(w,x),(t,y)) =>
      (z/3^R*3^R + (w%3)*3^r + (if w<3 then t else (3^r-1)/2-t),
       z/5^S*5^S + (x%5)*5^s + (if x<5 then y else (5^s-1)/2-y))
  have ca : A.card ≤ 2^u := wordBound172 3 1 u H rfl (by decide) u3
  have cb : B.card ≤ 3^v := wordBound172 5 2 v H rfl (by decide) v5
  have bound : D.card ≤ C.card*(2*m+2)^4*60*(2^u*3^v) := by
    calc
      D.card = C.card*(2*m+2)^4*60*(A.card*B.card) := by
        simp only [D,I,card_product,card_range]
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul ca cb)
  refine (card_le_card (t := D.image decode) ?_).trans (card_image_le.trans bound)
  rintro ⟨a,b⟩ h
  obtain ⟨hab,ab,ba⟩ := mem_filter.mp h
  obtain ⟨xa,xb⟩ := mem_product.mp hab
  obtain ⟨la,oa⟩ := mem_filter.mp xa
  obtain ⟨lb,ob⟩ := mem_filter.mp xb
  have ha : a < 7^m := mem_range.mp la
  have hb : b < 7^m := mem_range.mp lb
  obtain ⟨R,S,r,s,rr,ss,br,bal,rev,left,right,lr,ur,ls,us,shorta,shortb⟩ :=
    meet172 a b H m ha hb oa ob ab ba
  rw [mul_comm (a/3^R),mul_comm (b/5^S)] at left right
  have topa (j : ℕ) : a/3^R/3^j%3 ≤ 1 := by
    rw [Nat.div_div_eq_div_mul,← pow_add]
    exact oa _
  have topb (j : ℕ) : b/5^S/5^j%5 ≤ 2 := by
    rw [Nat.div_div_eq_div_mul,← pow_add]
    exact ob _
  obtain ⟨z,za,zb,g3,g5⟩ := glue172 R S _ _ bal rev topa topb left right
  have zlt : z < 7^(m+1) := by
    have eq := Nat.div_add_mod z (3^R)
    rw [za] at eq
    have eq' := Nat.div_add_mod a (3^R)
    have lt := Nat.mod_lt z (by positivity : 0 < (3:ℕ)^R)
    rw [pow_succ]
    omega
  obtain ⟨w,hw,t,ht,ot,ea⟩ :=
    encode172 3 1 a z r R H rfl (by decide) oa za.symm lr ur shorta
  obtain ⟨x,hx,y,hy,oy,eb⟩ :=
    encode172 5 2 b z s S H rfl (by decide) ob zb.symm ls us shortb
  have zc : z ∈ C := mem_filter.mpr ⟨mem_range.mpr zlt,g3,g5⟩
  have ta : t ∈ A := mem_filter.mpr ⟨mem_range.mpr ht,ot⟩
  have yb : y ∈ B := mem_filter.mpr ⟨mem_range.mpr hy,oy⟩
  refine mem_image.mpr ⟨(z,((R,S),(r,s)),(w,x),(t,y)),?_,?_⟩
  · simp only [D,mem_product]
    exact ⟨zc,⟨⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,
      mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,
      ⟨mem_range.mpr hw,mem_range.mpr hx⟩,ta,yb⟩
  · exact Prod.ext ea.symm eb.symm

theorem growth172 (B : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ P C : ℕ, 7^(35*k) ≤ P →
      P ≤ C * (2*(100*k)+2)^4 * 60 * (2^(8*k)*3^(5*k)) →
      B * 7^(100*k+1) < 4^(100*k+1) * C := by
  let D := B*7*202^4*60
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt 4
    (by norm_num : (1:ℝ) < 2)).const_mul (D:ℝ)
  rw [mul_zero] at lim
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ k ≥ K, (D:ℝ) * ((k:ℝ)^4 / 2^k) < 1 :=
    Filter.eventually_atTop.mp (lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  refine ⟨K+1, ?_⟩
  intro k hk P C lo hi
  have small : D * k^4 < 2^k := by
    have h := hK k (by omega)
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at h
    exact_mod_cast h
  have poly : B*7*(2*(100*k)+2)^4*60 < 2^k := by
    calc
      _ ≤ B*7*(202*k)^4*60 := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      _ = D*k^4 := by unfold D; ring
      _ < _ := small
  have base : 2 * (7^100 * (2^8*3^5)) ≤ (4:ℕ)^100 * 7^35 := by decide +kernel
  let F := (2*(100*k)+2)^4 * 60 * (2^(8*k)*3^(5*k))
  have exp : B * 7^(100*k+1) * F < 4^(100*k+1) * 7^(35*k) := by
    calc
      _ = B*7*(2*(100*k)+2)^4*60 * (7^100 * (2^8*3^5))^k := by
        unfold F
        rw [pow_succ 7, pow_mul 7 100, pow_mul 2 8, pow_mul 3 5,
          mul_pow (7^100), mul_pow (2^8)]
        ring
      _ < 2^k * (7^100 * (2^8*3^5))^k := Nat.mul_lt_mul_of_pos_right poly (by positivity)
      _ = (2 * (7^100 * (2^8*3^5)))^k := (mul_pow _ _ _).symm
      _ ≤ (4^100 * 7^35)^k := Nat.pow_le_pow_left base _
      _ = 4^(100*k) * 7^(35*k) := by rw [mul_pow, pow_mul 4, pow_mul 7]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have upper : P ≤ C*F := by simpa only [F, mul_assoc] using hi
  by_contra! h
  apply exp.not_ge
  calc
    _ ≤ 4^(100*k+1) * P := Nat.mul_le_mul_left _ lo
    _ ≤ 4^(100*k+1) * (C*F) := Nat.mul_le_mul_left _ upper
    _ = 4^(100*k+1) * C * F := (Nat.mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ h


theorem fromPairs172 (encode : H1) (pairs : H2) (B : ℕ) :
    ∃ m : ℕ, B * 7 ^ m < 4 ^ m *
      ((Finset.range (7^m)).filter fun n =>
        (∀ j : Fin (2*m), n/3^(j:ℕ)%3 ≤ 1) ∧ (∀ j : Fin (2*m), n/5^(j:ℕ)%5 ≤ 2)).card := by
  obtain ⟨K,threshold⟩ := growth172 B
  obtain ⟨k,hk,pcount⟩ := pairs K
  have cap3 : (7:ℕ)^(4*k) ≤ 3^(8*k) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) k
  have cap5 : (7:ℕ)^(4*k) ≤ 5^(5*k) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) k
  have upper := pairBound172 encode (100*k) _ _ _ cap3 cap5
  have lower := threshold k hk _ _ (pcount.trans (Finset.card_le_card
    (Finset.monotone_filter_right _ (fun _ _ h => h.2)))) upper
  refine ⟨100*k+1, lower.trans_le (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))⟩
  intro n hn
  obtain ⟨lt,base3,base5⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨lt, fun j => base3 _, fun j => base5 _⟩

theorem main : H1 → H2 → OMA.R_Erdos376_erdos_376_R1_H2_R1.H1 := by
  intro encode pairs B
  change ∃ m : ℕ, B * 7 ^ m < 4 ^ m *
    ((Finset.range (7^m)).filter fun n =>
      (∀ j : Fin (2*m), n/3^(j:ℕ)%3 ≤ 1) ∧ (∀ j : Fin (2*m), n/5^(j:ℕ)%5 ≤ 2)).card
  exact fromPairs172 encode pairs B

end OMA.R_Erdos376_erdos_376_R1_H2_R1_H1_R2
