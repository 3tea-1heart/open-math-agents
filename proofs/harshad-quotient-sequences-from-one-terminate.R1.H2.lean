import OMAReductions.R_harshad_quotient_sequences_from_one_terminate_R1

-- Step harshad-quotient-sequences-from-one-terminate.R1.H2: hypothesis H2 of reduction harshad-quotient-sequences-from-one-terminate.R1
-- Credit: @Vigants
-- H2 := ∀ b : ℕ, b = 3 ∨ b = 6 ∨ b = 9 ∨ b = 10 ∨ b = 12 ∨ b = 14 ∨ b = 18 →     ¬ ∃ a : ℕ → ℕ, a 0 = 1 ∧ IsInfiniteHarshadSeq b a

-- Method: the tree of Harshad-quotient sequences from 1 is finite in each of these bases; every node is
-- checked by a kernel computation (all candidate multipliers at once, as packed fields of one number).
-- Built on the merged R1.H1 proof and the earlier work for bases 32 and 44 on this problem.

open OMA.S_harshad_quotient_sequences_from_one_terminate

namespace HQ2

/-! ### Kernel-side functions -/

/-- Digit sum, by fuel. -/
def dsum (b : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ r x => x % b + r (x / b))

/-- A digit count (only used as a guess; it is checked afterwards). -/
def ilenF (b : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ a => a)
    (fun _ r x a => cond (Nat.beq x 0) a (r (Nat.div x b) (Nat.add a 1)))

def ilenB (b B : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ a => a)
    (fun _ r x a => cond (Nat.blt x B) (ilenF b 16 x a) (r (Nat.div x B) (Nat.add a 16)))

def ilen (b : ℕ) (fuel x : ℕ) : ℕ := ilenB b (Nat.pow b 16) fuel x 0

/-- Digit-serial carry loop over all candidate multipliers at once (packed in one number). -/
def loop (b s M c KC : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ S => S)
    (fun _ r x Qc S =>
      let Q := Nat.land (Nat.shiftRight (Nat.add (Nat.mul (Nat.mod x b) KC) Qc) s) M
      r (Nat.div x b) (Nat.mul Q c) (Nat.add S Q))

def loop8 (b s M c KC : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ S => S)
    (fun _ r x0 C0 S0 =>
      let Q0 := Nat.land (Nat.shiftRight (Nat.add (Nat.mul (Nat.mod x0 b) KC) C0) s) M
      let x1 := Nat.div x0 b
      let C1 := Nat.mul Q0 c
      let S1 := Nat.add S0 Q0
      let Q1 := Nat.land (Nat.shiftRight (Nat.add (Nat.mul (Nat.mod x1 b) KC) C1) s) M
      let x2 := Nat.div x1 b
      let C2 := Nat.mul Q1 c
      let S2 := Nat.add S1 Q1
      let Q2 := Nat.land (Nat.shiftRight (Nat.add (Nat.mul (Nat.mod x2 b) KC) C2) s) M
      let x3 := Nat.div x2 b
      let C3 := Nat.mul Q2 c
      let S3 := Nat.add S2 Q2
      let Q3 := Nat.land (Nat.shiftRight (Nat.add (Nat.mul (Nat.mod x3 b) KC) C3) s) M
      let x4 := Nat.div x3 b
      let C4 := Nat.mul Q3 c
      let S4 := Nat.add S3 Q3
      let Q4 := Nat.land (Nat.shiftRight (Nat.add (Nat.mul (Nat.mod x4 b) KC) C4) s) M
      let x5 := Nat.div x4 b
      let C5 := Nat.mul Q4 c
      let S5 := Nat.add S4 Q4
      let Q5 := Nat.land (Nat.shiftRight (Nat.add (Nat.mul (Nat.mod x5 b) KC) C5) s) M
      let x6 := Nat.div x5 b
      let C6 := Nat.mul Q5 c
      let S6 := Nat.add S5 Q5
      let Q6 := Nat.land (Nat.shiftRight (Nat.add (Nat.mul (Nat.mod x6 b) KC) C6) s) M
      let x7 := Nat.div x6 b
      let C7 := Nat.mul Q6 c
      let S7 := Nat.add S6 Q6
      let Q7 := Nat.land (Nat.shiftRight (Nat.add (Nat.mul (Nat.mod x7 b) KC) C7) s) M
      let x8 := Nat.div x7 b
      let C8 := Nat.mul Q7 c
      let S8 := Nat.add S7 Q7
      r x8 C8 S8)

theorem loop8_eq (b s M c KC : ℕ) : ∀ m x Qc S,
    loop8 b s M c KC m x Qc S = loop b s M c KC (8 * m) x Qc S := by
  intro m
  induction m with
  | zero => intro x Qc S; rfl
  | succ m ih =>
    intro x Qc S
    rw [show 8 * (m + 1) = 8 * m + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by ring]
    exact ih _ _ _

def finalCheck (b c s F m v sv n k0 g : ℕ) (cs : List ℕ) : Bool :=
  let R := 2 ^ F
  let ONES := (R ^ n - 1) / (R - 1)
  let IDX := ((n - 1) * R ^ n + 1 - ONES) / (R - 1)
  let Kp := k0 * ONES + g * IDX
  let M := (2 ^ (F - s) - 1) * ONES
  let S := loop8 b s M c (Kp * c) m v 0 0
  let Eg := 2 ^ (F - 1) * ONES + (sv - 1) * Kp - (b - 1) * S
  let EXP := cs.foldr (fun k acc => R ^ ((k - k0) / g) + acc) 0
  (cs.all fun k => decide (k0 ≤ k) && (k - k0) % g == 0 && decide ((k - k0) / g < n)) &&
    decide (cs.length + 2 ≤ R) &&
    ((Eg >>> (F - 1)) &&& ONES) == (((Eg - ONES) >>> (F - 1)) &&& ONES) + EXP

/-- The same check with the arithmetic written with the primitive operations (faster to evaluate). -/
def finalCheckR (b c s F m v sv n k0 g : ℕ) (cs : List ℕ) : Bool :=
  let R := Nat.pow 2 F
  let Rn := Nat.pow R n
  let R1 := Nat.sub R 1
  let ONES := Nat.div (Nat.sub Rn 1) R1
  let IDX := Nat.div (Nat.sub (Nat.add (Nat.mul (Nat.sub n 1) Rn) 1) ONES) R1
  let Kp := Nat.add (Nat.mul k0 ONES) (Nat.mul g IDX)
  let M := Nat.mul (Nat.sub (Nat.pow 2 (Nat.sub F s)) 1) ONES
  let S := loop8 b s M c (Nat.mul Kp c) m v 0 0
  let F1 := Nat.sub F 1
  let Eg := Nat.sub (Nat.add (Nat.mul (Nat.pow 2 F1) ONES) (Nat.mul (Nat.sub sv 1) Kp))
    (Nat.mul (Nat.sub b 1) S)
  let EXP := cs.foldr (fun k acc => Nat.add (Nat.pow R (Nat.div (Nat.sub k k0) g)) acc) 0
  (cs.all fun k => decide (k0 ≤ k) && (k - k0) % g == 0 && decide ((k - k0) / g < n)) &&
    decide (cs.length + 2 ≤ R) &&
    (Nat.land (Nat.shiftRight Eg F1) ONES) ==
      Nat.add (Nat.land (Nat.shiftRight (Nat.sub Eg ONES) F1) ONES) EXP

theorem finalCheckR_eq (b c s F m v sv n k0 g : ℕ) (cs : List ℕ) :
    finalCheckR b c s F m v sv n k0 g cs = finalCheck b c s F m v sv n k0 g cs := rfl

def nodeCheckL (b c s F E v sv : ℕ) (cs : List ℕ) (L : ℕ) : Bool :=
  let Kmax := (b - 1) * (L + E)
  let g := (b - 1) / Nat.gcd (v - 1) (b - 1)
  let k0 := if g = 1 then 2 else g
  let n := (Kmax - k0) / g + 1
  let m := (L + E + 7) / 8
  let N := 8 * m
  decide (3 ≤ b) && decide (2 ≤ F) && decide (s ≤ F) && decide (2 ^ s ≤ c * b) &&
    decide ((b * Kmax / b) * (c * b - 2 ^ s) + (b - 1) * c < 2 ^ s) &&
    decide (b * Kmax * c ≤ 2 ^ F) &&
    decide (1 ≤ v) && decide (v < b ^ L) && decide ((b - 1) * (L + E + 1) < b ^ E) &&
    decide (k0 ≤ Kmax) && decide (Kmax < 2 ^ (F - 1)) && decide ((b - 1) * N < 2 ^ (F - 1)) &&
    decide (1 ≤ sv) && finalCheckR b c s F m v sv n k0 g cs

def nodeCheck (b c s F E v sv : ℕ) (cs : List ℕ) : Bool :=
  nodeCheckL b c s F E v sv cs (ilen b 1000 v)

/-! ### Packed vectors -/

def pack (R : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + R * pack R xs

theorem pack_add (R : ℕ) (l : List ℕ) (f g : ℕ → ℕ) :
    pack R (l.map f) + pack R (l.map g) = pack R (l.map (fun x => f x + g x)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, pack, ← ih]; ring

theorem pack_mul (R a : ℕ) (l : List ℕ) (f : ℕ → ℕ) :
    a * pack R (l.map f) = pack R (l.map (fun x => a * f x)) := by
  induction l with
  | nil => simp [pack]
  | cons x l ih => simp only [List.map_cons, pack, ← ih]; ring

theorem pack_mul_right (R a : ℕ) (l : List ℕ) (f : ℕ → ℕ) :
    pack R (l.map f) * a = pack R (l.map (fun x => f x * a)) := by
  rw [mul_comm, pack_mul]; simp only [mul_comm]

theorem pack_zero (R : ℕ) (l : List ℕ) : pack R (l.map (fun _ => 0)) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, pack]; rw [ih]; ring

theorem pack_congr (R : ℕ) (l : List ℕ) (f g : ℕ → ℕ) (h : ∀ x ∈ l, f x = g x) :
    pack R (l.map f) = pack R (l.map g) := by
  rw [List.map_congr_left h]

theorem pack_inj (R : ℕ) (hR : 0 < R) (l : List ℕ) (f g : ℕ → ℕ)
    (hf : ∀ x ∈ l, f x < R) (hg : ∀ x ∈ l, g x < R)
    (h : pack R (l.map f) = pack R (l.map g)) : ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, pack] at h
    have hfa := hf a (by simp)
    have hga := hg a (by simp)
    have ha : f a = g a := by
      have h1 := congrArg (· % R) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hfa, Nat.mod_eq_of_lt hga] at h1
      exact h1
    have hrest : pack R (l.map f) = pack R (l.map g) := by
      rw [ha] at h
      exact Nat.eq_of_mul_eq_mul_left hR (Nat.add_left_cancel h)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
        (fun y hy => hg y (List.mem_cons_of_mem _ hy)) hrest x hx

theorem land_split (F X Y : ℕ) :
    X &&& Y = (X % 2 ^ F &&& Y % 2 ^ F) + 2 ^ F * (X / 2 ^ F &&& Y / 2 ^ F) := by
  rw [← Nat.and_mod_two_pow, ← Nat.and_div_two_pow]
  exact (Nat.mod_add_div _ _).symm

theorem pack_shift_mask (F s : ℕ) (hs : s ≤ F) (l : List ℕ) (f : ℕ → ℕ)
    (hf : ∀ x ∈ l, f x < 2 ^ F) :
    (pack (2 ^ F) (l.map f) >>> s) &&& pack (2 ^ F) (l.map (fun _ => 2 ^ (F - s) - 1)) =
      pack (2 ^ F) (l.map (fun x => f x / 2 ^ s)) := by
  induction l with
  | nil => simp [pack]
  | cons a l ih =>
    have ih' := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    rw [Nat.shiftRight_eq_div_pow] at ih'
    simp only [List.map_cons, pack]
    rw [Nat.shiftRight_eq_div_pow]
    set P := pack (2 ^ F) (l.map f) with hP
    set Mr := pack (2 ^ F) (l.map (fun _ => 2 ^ (F - s) - 1)) with hMr
    have hfa := hf a (by simp)
    have hFs : 2 ^ F = 2 ^ s * 2 ^ (F - s) := by rw [← pow_add]; congr 1; omega
    have hpos : 0 < 2 ^ s := by positivity
    have hpos' : 0 < 2 ^ (F - s) := by positivity
    have hu : f a / 2 ^ s < 2 ^ (F - s) := by
      rw [Nat.div_lt_iff_lt_mul hpos, mul_comm, ← hFs]; exact hfa
    have hX : (f a + 2 ^ F * P) / 2 ^ s = f a / 2 ^ s + 2 ^ (F - s) * P := by
      rw [hFs, mul_assoc, Nat.add_mul_div_left _ _ hpos]
    rw [hX, land_split F]
    have hm1 : 2 ^ (F - s) - 1 < 2 ^ F := by
      have : 2 ^ (F - s) ≤ 2 ^ F := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have e1 : (2 ^ (F - s) - 1 + 2 ^ F * Mr) % 2 ^ F = 2 ^ (F - s) - 1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm1]
    have e2 : (2 ^ (F - s) - 1 + 2 ^ F * Mr) / 2 ^ F = Mr := by
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hm1, zero_add]
    have e3 : (f a / 2 ^ s + 2 ^ (F - s) * P) / 2 ^ F = P / 2 ^ s := by
      rw [hFs, mul_comm (2 ^ s), ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hpos', Nat.div_eq_of_lt hu, zero_add]
    have e4 : (f a / 2 ^ s + 2 ^ (F - s) * P) % 2 ^ F &&& 2 ^ (F - s) - 1 = f a / 2 ^ s := by
      rw [Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : F - s ≤ F)),
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
    rw [e1, e2, e3, e4, ih']

/-- Exact division by `b` through a multiplication and a shift. -/
theorem recip (b c s Y y : ℕ) (hb : 0 < b) (hc : 2 ^ s ≤ c * b)
    (hY : (Y / b) * (c * b - 2 ^ s) + (b - 1) * c < 2 ^ s) (hy : y < Y) :
    y * c / 2 ^ s = y / b := by
  have hq : y / b ≤ Y / b := Nat.div_le_div_right hy.le
  have hr : y % b ≤ b - 1 := by have := Nat.mod_lt y hb; omega
  have e : y * c = 2 ^ s * (y / b) + ((y / b) * (c * b - 2 ^ s) + (y % b) * c) := by
    have h1 := Nat.div_add_mod y b
    have h2 : (y / b) * (c * b - 2 ^ s) + 2 ^ s * (y / b) = (y / b) * (c * b) := by
      rw [Nat.mul_sub, Nat.mul_comm (2 ^ s)]
      have : y / b * 2 ^ s ≤ y / b * (c * b) := Nat.mul_le_mul_left _ hc
      omega
    calc y * c = (b * (y / b) + y % b) * c := by rw [h1]
      _ = (y / b) * (c * b) + (y % b) * c := by ring
      _ = _ := by rw [← h2]; ring
  have hlt : (y / b) * (c * b - 2 ^ s) + (y % b) * c < 2 ^ s := by
    calc (y / b) * (c * b - 2 ^ s) + (y % b) * c
        ≤ (Y / b) * (c * b - 2 ^ s) + (b - 1) * c := by
          gcongr
      _ < 2 ^ s := hY
  rw [e, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlt, add_zero]

/-! ### Digit sums and carries -/

theorem digitSum_step (b x : ℕ) (hb : 2 ≤ b) : digitSum b x = x % b + digitSum b (x / b) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [digitSum]
  · unfold digitSum
    rw [Nat.digits_def' (by omega) hx, List.sum_cons]

theorem dsum_eq (b : ℕ) (hb : 2 ≤ b) : ∀ N x, x < b ^ N → dsum b N x = digitSum b x := by
  intro N
  induction N with
  | zero =>
    intro x hx
    have : x = 0 := by simpa using hx
    subst this; simp [dsum, digitSum]
  | succ N ih =>
    intro x hx
    show x % b + dsum b N (x / b) = digitSum b x
    rw [ih (x / b) (by rw [pow_succ] at hx; exact Nat.div_lt_of_lt_mul (by linarith)),
      ← digitSum_step b x hb]

theorem digitSum_le (b : ℕ) (hb : 2 ≤ b) : ∀ N m, m < b ^ N → digitSum b m ≤ (b - 1) * N := by
  intro N
  induction N with
  | zero =>
    intro m hm
    have : m = 0 := by simpa using hm
    subst this; simp [digitSum]
  | succ N ih =>
    intro m hm
    rw [digitSum_step b m hb]
    have h1 := ih (m / b) (by rw [pow_succ] at hm; exact Nat.div_lt_of_lt_mul (by linarith))
    have h2 : m % b ≤ b - 1 := by have := Nat.mod_lt m (by omega : 0 < b); omega
    rw [Nat.mul_succ]; omega

/-- Sum of the carries of the product `x * k + c`, digit by digit. -/
def csum (b : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | N + 1, x, k, c => ((x % b) * k + c) / b + csum b N (x / b) k (((x % b) * k + c) / b)

theorem csum_spec (b : ℕ) (hb : 2 ≤ b) : ∀ N x k c, x * k + c < b ^ N →
    digitSum b (x * k + c) + (b - 1) * csum b N x k c = k * digitSum b x + c := by
  intro N
  induction N with
  | zero =>
    intro x k c h
    have h0 : x * k + c = 0 := by simpa using h
    have hc : c = 0 := by omega
    have hxk : x * k = 0 := by omega
    subst hc
    rcases Nat.mul_eq_zero.mp hxk with hx | hk
    · subst hx; simp [digitSum, csum]
    · subst hk; simp [csum, hxk, digitSum]
  | succ N ih =>
    intro x k c h
    set y := (x % b) * k + c with hy
    set q := y / b with hq
    have hb0 : 0 < b := by omega
    have hxd := Nat.div_add_mod x b
    have hyd := Nat.div_add_mod y b
    have hsplit : x * k + c = y % b + b * ((x / b) * k + q) := by
      have : x * k = (b * (x / b) + x % b) * k := by rw [hxd]
      rw [this]
      have : y = b * q + y % b := hyd.symm
      linear_combination (exp := 1) this
    have hmod : (x * k + c) % b = y % b := by
      rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hdiv : (x * k + c) / b = (x / b) * k + q := by
      rw [hsplit, Nat.add_mul_div_left _ _ hb0, Nat.div_eq_of_lt (Nat.mod_lt _ hb0), zero_add]
    have hlt : (x / b) * k + q < b ^ N := by
      rw [← hdiv]; rw [pow_succ] at h; exact Nat.div_lt_of_lt_mul (by linarith)
    have ihq := ih (x / b) k q hlt
    have hds := digitSum_step b (x * k + c) hb
    rw [hmod, hdiv] at hds
    have hdx := digitSum_step b x hb
    show digitSum b (x * k + c) + (b - 1) * (q + csum b N (x / b) k q) = k * digitSum b x + c
    rw [hds, hdx]
    have hb1 : (b - 1) + 1 = b := by omega
    have : (b - 1) * q + q = b * q := by
      calc (b - 1) * q + q = ((b - 1) + 1) * q := by ring
        _ = b * q := by rw [hb1]
    have hyd' : b * q + y % b = y := Nat.div_add_mod y b
    linear_combination ihq + this + hyd' + hy

/-! ### Closed forms for packed progressions -/

theorem pack_sub (R : ℕ) (l : List ℕ) (f g : ℕ → ℕ) (h : ∀ x ∈ l, g x ≤ f x) :
    pack R (l.map f) - pack R (l.map g) = pack R (l.map (fun x => f x - g x)) := by
  have h1 := pack_add R l (fun x => f x - g x) g
  rw [pack_congr R l (fun x => f x - g x + g x) f (fun x hx => Nat.sub_add_cancel (h x hx))] at h1
  omega

theorem pack_append (R : ℕ) (l l' : List ℕ) :
    pack R (l ++ l') = pack R l + R ^ l.length * pack R l' := by
  induction l with
  | nil => simp [pack]
  | cons a l ih => simp only [List.cons_append, pack, ih, List.length_cons, pow_succ]; ring

theorem pack_ones (R : ℕ) (hR : 1 ≤ R) : ∀ n a,
    (R - 1) * pack R ((List.range' a n).map (fun _ => 1)) + 1 = R ^ n := by
  obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  intro n
  induction n with
  | zero => intro a; simp [pack]
  | succ n ih =>
    intro a
    rw [List.range'_succ, List.map_cons, pack, pow_succ, ← ih (a + 1)]
    ring

theorem pack_idx (R : ℕ) (hR : 1 ≤ R) : ∀ n, 1 ≤ n →
    (R - 1) * pack R ((List.range' 0 n).map (fun j => j)) +
      pack R ((List.range' 0 n).map (fun _ => 1)) = (n - 1) * R ^ n + 1 := by
  obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simp [pack]
    have e : List.range' 0 (n + 1) = List.range' 0 n ++ [n] := by
      rw [List.range'_concat]; simp
    rw [e, List.map_append, List.map_append, pack_append, pack_append]
    simp only [List.length_map, List.length_range', List.map_cons, List.map_nil, pack]
    have ih' := ih hn'
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at ih' ⊢
    rw [pow_succ]
    linear_combination ih'

theorem pack_ind (R : ℕ) (i : ℕ) : ∀ n a, a ≤ i → i < a + n →
    pack R ((List.range' a n).map (fun j => if i = j then 1 else 0)) = R ^ (i - a) := by
  intro n
  induction n with
  | zero => intro a h1 h2; omega
  | succ n ih =>
    intro a h1 h2
    rw [List.range'_succ, List.map_cons, pack]
    rcases Nat.eq_or_lt_of_le h1 with rfl | h
    · rw [if_pos rfl, pack_congr R _ _ (fun _ => 0), pack_zero]
      · simp
      · intro x hx
        rw [List.mem_range'_1] at hx
        rw [if_neg (by omega)]
    · rw [if_neg (by omega), ih (a + 1) (by omega) (by omega)]
      rw [show i - a = (i - (a + 1)) + 1 by omega, pow_succ]
      ring

def cnt (k0 g : ℕ) (cs : List ℕ) (j : ℕ) : ℕ :=
  cs.foldr (fun k acc => (if (k - k0) / g = j then 1 else 0) + acc) 0

theorem exp_eq (R k0 g n : ℕ) : ∀ cs : List ℕ, (∀ k ∈ cs, (k - k0) / g < n) →
    cs.foldr (fun k acc => R ^ ((k - k0) / g) + acc) 0 =
      pack R ((List.range' 0 n).map (cnt k0 g cs)) := by
  intro cs
  induction cs with
  | nil =>
    intro _
    show 0 = _
    rw [pack_congr R _ (cnt k0 g []) (fun _ => 0) (fun x _ => rfl), pack_zero]
  | cons k cs ih =>
    intro h
    rw [List.foldr_cons, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    have hk := h k (by simp)
    rw [show R ^ ((k - k0) / g) = R ^ ((k - k0) / g - 0) by simp,
      ← pack_ind R ((k - k0) / g) n 0 (Nat.zero_le _) (by omega), pack_add]
    rfl

theorem cnt_le (k0 g j : ℕ) : ∀ cs : List ℕ, cnt k0 g cs j ≤ cs.length := by
  intro cs
  induction cs with
  | nil => simp [cnt]
  | cons k cs ih =>
    show (if (k - k0) / g = j then 1 else 0) + cnt k0 g cs j ≤ cs.length + 1
    split <;> omega

theorem cnt_pos_of_mem (k0 g k : ℕ) : ∀ cs : List ℕ, k ∈ cs → 1 ≤ cnt k0 g cs ((k - k0) / g) := by
  intro cs
  induction cs with
  | nil => intro h; simp at h
  | cons x cs ih =>
    intro h
    change 1 ≤ (if (x - k0) / g = (k - k0) / g then 1 else 0) + cnt k0 g cs ((k - k0) / g)
    rcases List.mem_cons.mp h with rfl | h
    · rw [if_pos rfl]; omega
    · have := ih h; omega

theorem cnt_pos (k0 g j : ℕ) : ∀ cs : List ℕ, 1 ≤ cnt k0 g cs j → ∃ k ∈ cs, (k - k0) / g = j := by
  intro cs
  induction cs with
  | nil => simp [cnt]
  | cons k cs ih =>
    intro h
    change 1 ≤ (if (k - k0) / g = j then 1 else 0) + cnt k0 g cs j at h
    by_cases hk : (k - k0) / g = j
    · exact ⟨k, by simp, hk⟩
    · rw [if_neg hk] at h
      obtain ⟨x, hx, hx'⟩ := ih (by omega)
      exact ⟨x, List.mem_cons_of_mem _ hx, hx'⟩

/-! ### The carry loop -/

theorem loop_spec (b s F c Kmax : ℕ) (hb : 0 < b) (hs : s ≤ F) (hc : 2 ^ s ≤ c * b)
    (hrec : (b * Kmax / b) * (c * b - 2 ^ s) + (b - 1) * c < 2 ^ s)
    (hfield : b * Kmax * c ≤ 2 ^ F)
    (l : List ℕ) (kf : ℕ → ℕ) (hk : ∀ j ∈ l, kf j ≤ Kmax) :
    ∀ N x (cf sf : ℕ → ℕ), (∀ j ∈ l, cf j < kf j) →
      loop b s (pack (2 ^ F) (l.map (fun _ => 2 ^ (F - s) - 1))) c
        (pack (2 ^ F) (l.map (fun j => kf j * c))) N x
        (pack (2 ^ F) (l.map (fun j => cf j * c))) (pack (2 ^ F) (l.map sf)) =
      pack (2 ^ F) (l.map (fun j => sf j + csum b N x (kf j) (cf j))) := by
  intro N
  induction N with
  | zero =>
    intro x cf sf _
    show pack (2 ^ F) (l.map sf) = _
    rfl
  | succ N ih =>
    intro x cf sf hcf
    set R := 2 ^ F
    set M := pack R (l.map (fun _ => 2 ^ (F - s) - 1))
    set KC := pack R (l.map (fun j => kf j * c))
    show loop b s M c KC N (x / b)
        ((((x % b) * KC + pack R (l.map (fun j => cf j * c))) >>> s &&& M) * c)
        (pack R (l.map sf) + (((x % b) * KC + pack R (l.map (fun j => cf j * c))) >>> s &&& M)) = _
    have hy : ∀ j ∈ l, (x % b) * kf j + cf j < b * Kmax := by
      intro j hj
      have h1 : x % b ≤ b - 1 := by have := Nat.mod_lt x hb; omega
      have h2 := hcf j hj
      have h3 := hk j hj
      have : (x % b) * kf j ≤ (b - 1) * kf j := Nat.mul_le_mul_right _ h1
      have : (b - 1) * kf j + kf j = b * kf j := by
        rw [← Nat.succ_mul]; congr 1; omega
      have : b * kf j ≤ b * Kmax := Nat.mul_le_mul_left _ h3
      omega
    have e1 : (x % b) * KC + pack R (l.map (fun j => cf j * c)) =
        pack R (l.map (fun j => ((x % b) * kf j + cf j) * c)) := by
      rw [pack_mul, pack_add]
      apply pack_congr; intro j _; ring
    have e2 : (pack R (l.map (fun j => ((x % b) * kf j + cf j) * c)) >>> s) &&& M =
        pack R (l.map (fun j => ((x % b) * kf j + cf j) / b)) := by
      rw [pack_shift_mask F s hs]
      · apply pack_congr; intro j hj
        exact recip b c s (b * Kmax) _ hb hc hrec (hy j hj)
      · intro j hj
        calc ((x % b) * kf j + cf j) * c < b * Kmax * c :=
              Nat.mul_lt_mul_of_pos_right (hy j hj) (Nat.pos_of_ne_zero (by
                rintro rfl; simp at hc))
          _ ≤ 2 ^ F := hfield
    rw [e1, e2, pack_mul_right, pack_add]
    rw [ih (x / b) (fun j => ((x % b) * kf j + cf j) / b) (fun j => sf j + ((x % b) * kf j + cf j) / b)]
    · apply pack_congr; intro j _
      show _ = sf j + ((((x % b) * kf j + cf j) / b) + csum b N (x / b) (kf j) (((x % b) * kf j + cf j) / b))
      ring
    · intro j hj
      have := hy j hj
      have h2 := hcf j hj
      have h1 : x % b ≤ b - 1 := by have := Nat.mod_lt x hb; omega
      apply Nat.div_lt_of_lt_mul
      have : (x % b) * kf j ≤ (b - 1) * kf j := Nat.mul_le_mul_right _ h1
      have : (b - 1) * kf j + kf j = b * kf j := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega

/-! ### Soundness of the final check -/

theorem finalCheck_sound (b c s F N m v n k0 g Kmax : ℕ) (hN : N = 8 * m) (cs : List ℕ) (hb : 3 ≤ b) (hF : 2 ≤ F)
    (hs : s ≤ F) (hc : 2 ^ s ≤ c * b)
    (hrec : (b * Kmax / b) * (c * b - 2 ^ s) + (b - 1) * c < 2 ^ s)
    (hfield : b * Kmax * c ≤ 2 ^ F) (hn : 1 ≤ n) (hk0 : 1 ≤ k0)
    (hK : ∀ j < n, k0 + g * j ≤ Kmax) (hV : ∀ j < n, v * (k0 + g * j) < b ^ N)
    (hKmax : Kmax < 2 ^ (F - 1)) (hsig : (b - 1) * N < 2 ^ (F - 1))
    (sv : ℕ) (hsv : digitSum b v = sv) (hsv0 : 1 ≤ sv)
    (h : finalCheck b c s F m v sv n k0 g cs = true) :
    (∀ j < n, digitSum b (v * (k0 + g * j)) = k0 + g * j → k0 + g * j ∈ cs) ∧
      (∀ k ∈ cs, digitSum b (v * k) = k) := by
  have hb2 : 2 ≤ b := by omega
  -- the digit-sum identity for every candidate
  have hid : ∀ i < n, digitSum b (v * (k0 + g * i)) + (b - 1) * csum b N v (k0 + g * i) 0 =
      (k0 + g * i) * sv := by
    intro i hi
    have := csum_spec b hb2 N v (k0 + g * i) 0 (by simpa using hV i hi)
    simpa [hsv] using this
  set R := 2 ^ F with hRdef
  set H := 2 ^ (F - 1) with hHdef
  have hRH : R = 2 * H := by
    rw [hRdef, hHdef, ← pow_succ']; congr 1; omega
  have hH1 : 1 ≤ H := Nat.one_le_two_pow
  have hR1 : 1 ≤ R := Nat.one_le_two_pow
  set l := List.range' 0 n with hl
  have hmem : ∀ i ∈ l, i < n := by intro i hi; rw [hl, List.mem_range'_1] at hi; omega
  have hONES : (R ^ n - 1) / (R - 1) = pack R (l.map (fun _ => 1)) := by
    apply Nat.div_eq_of_eq_mul_left (by omega)
    have := pack_ones R hR1 n 0
    rw [← hl] at this
    rw [mul_comm]; omega
  have hIDX : ((n - 1) * R ^ n + 1 - pack R (l.map (fun _ => 1))) / (R - 1) =
      pack R (l.map (fun j => j)) := by
    apply Nat.div_eq_of_eq_mul_left (by omega)
    have := pack_idx R hR1 n hn
    rw [← hl] at this
    rw [Nat.mul_comm (pack R _) (R - 1)]; omega
  have hKp : k0 * pack R (l.map (fun _ => 1)) + g * pack R (l.map (fun j => j)) =
      pack R (l.map (fun j => k0 + g * j)) := by
    rw [pack_mul, pack_mul, pack_add]; apply pack_congr; intro x _; ring
  have hM : (2 ^ (F - s) - 1) * pack R (l.map (fun _ => 1)) =
      pack R (l.map (fun _ => 2 ^ (F - s) - 1)) := by
    rw [pack_mul]; apply pack_congr; intro x _; ring
  have hKC : pack R (l.map (fun j => k0 + g * j)) * c = pack R (l.map (fun j => (k0 + g * j) * c)) :=
    pack_mul_right _ _ _ _
  have hS : loop b s (pack R (l.map (fun _ => 2 ^ (F - s) - 1))) c
      (pack R (l.map (fun j => (k0 + g * j) * c))) N v 0 0 =
      pack R (l.map (fun j => csum b N v (k0 + g * j) 0)) := by
    have := loop_spec b s F c Kmax (by omega) hs hc hrec hfield l (fun j => k0 + g * j)
      (fun j hj => hK j (hmem j hj)) N v (fun _ => 0) (fun _ => 0)
      (fun j _ => by omega)
    rw [pack_congr R l (fun _ => 0 * c) (fun _ => 0) (fun _ _ => by simp), pack_zero] at this
    rw [this]; apply pack_congr; intro x _; simp
  -- per-field values
  set fe : ℕ → ℕ := fun i => H + (sv - 1) * (k0 + g * i) - (b - 1) * csum b N v (k0 + g * i) 0
    with hfe
  have hfacts : ∀ i ∈ l, (b - 1) * csum b N v (k0 + g * i) 0 ≤ H + (sv - 1) * (k0 + g * i) ∧
      0 < fe i ∧ fe i < R ∧
      (digitSum b (v * (k0 + g * i)) = k0 + g * i → fe i = H) ∧
      (fe i = H → digitSum b (v * (k0 + g * i)) = k0 + g * i) := by
    intro i hi
    have hi' := hmem i hi
    have e1 := hid i hi'
    have e2 : (k0 + g * i) * sv = (sv - 1) * (k0 + g * i) + (k0 + g * i) := by
      obtain ⟨t, rfl⟩ : ∃ t, sv = t + 1 := ⟨sv - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    have e3 := digitSum_le b hb2 N (v * (k0 + g * i)) (hV i hi')
    have e4 := hK i hi'
    simp only [hfe]
    refine ⟨by omega, by omega, by omega, fun hc' => by omega, fun hc' => by omega⟩
  have hEg : H * pack R (l.map (fun _ => 1)) + (sv - 1) * pack R (l.map (fun j => k0 + g * j)) -
      (b - 1) * pack R (l.map (fun j => csum b N v (k0 + g * j) 0)) = pack R (l.map fe) := by
    rw [pack_mul, pack_mul, pack_mul, pack_add, pack_sub]
    · apply pack_congr; intro x _; simp [hfe]
    · intro x hx; simpa using (hfacts x hx).1
  have hONESm : pack R (l.map (fun _ => 1)) = pack R (l.map (fun _ => 2 ^ (F - (F - 1)) - 1)) := by
    rw [show F - (F - 1) = 1 by omega]; rfl
  have hG0 : (pack R (l.map fe) >>> (F - 1)) &&& pack R (l.map (fun _ => 1)) =
      pack R (l.map (fun i => fe i / H)) := by
    rw [hONESm, pack_shift_mask F (F - 1) (by omega)]
    intro x hx; exact (hfacts x hx).2.2.1
  have hG1 : ((pack R (l.map fe) - pack R (l.map (fun _ => 1))) >>> (F - 1)) &&&
      pack R (l.map (fun _ => 1)) = pack R (l.map (fun i => (fe i - 1) / H)) := by
    rw [pack_sub]
    · rw [hONESm, pack_shift_mask F (F - 1) (by omega)]
      intro x hx; have := (hfacts x hx).2.2.1; omega
    · intro x hx; have := (hfacts x hx).2.1; omega
  -- unfold the check
  unfold finalCheck at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [← hRdef] at h2
  rw [loop8_eq, ← hN, ← hRdef, hONES, hIDX, hKp, hM, hKC, hS, ← hHdef, hEg, hG0, hG1,
    exp_eq R k0 g n cs (fun k hk => (h1 k hk).2), ← hl, pack_add] at h3
  have hinj : ∀ i ∈ l, fe i / H = (fe i - 1) / H + cnt k0 g cs i :=
    pack_inj R (by omega) l _ _ (fun i hi => by
      have := (hfacts i hi).2.2.1
      have : fe i / H < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
      omega)
    (fun i hi => by
      have := (hfacts i hi).2.2.1
      have : (fe i - 1) / H < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
      have := cnt_le k0 g i cs
      have : (fe i - 1) / H ≤ 1 := by omega
      show (fe i - 1) / H + cnt k0 g cs i < R
      omega) h3
  clear_value fe H R l
  constructor
  · intro j hj hchild
    have hjl : j ∈ l := by rw [hl, List.mem_range'_1]; omega
    have e := hinj j hjl
    have hfj := (hfacts j hjl).2.2.2.1 hchild
    rw [hfj, Nat.div_self (by omega), Nat.div_eq_of_lt (by omega : H - 1 < H), zero_add] at e
    obtain ⟨k, hk, hkj⟩ := cnt_pos k0 g j cs (by omega)
    obtain ⟨⟨hk1, hk2⟩, _⟩ := h1 k hk
    have : k - k0 = g * j := by
      rw [← hkj]; exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hk2)).symm
    rw [show k0 + g * j = k by omega]
    exact hk
  · intro k hk
    obtain ⟨⟨hk1, hk2⟩, hkn⟩ := h1 k hk
    obtain ⟨j, hj⟩ : ∃ j, j = (k - k0) / g := ⟨_, rfl⟩
    have hkj : k = k0 + g * j := by
      have := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hk2); rw [hj]; omega
    have hjl : j ∈ l := by rw [hl, List.mem_range'_1]; omega
    have e := hinj j hjl
    have hc1 : 1 ≤ cnt k0 g cs j := by rw [hj]; exact cnt_pos_of_mem k0 g k cs hk
    have hlt := (hfacts j hjl).2.2.1
    have h0 : fe j / H < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
    have hA : (fe j - 1) / H = 0 := by
      have h' : (fe j - 1) / H + cnt k0 g cs j < 2 := by rw [← e]; exact h0
      generalize (fe j - 1) / H = X at h' ⊢
      omega
    have hB : fe j / H = 1 := by
      rw [e, hA]
      have h' : (fe j - 1) / H + cnt k0 g cs j < 2 := by rw [← e]; exact h0
      rw [hA] at h'
      omega
    have hge : H ≤ fe j := by
      by_contra hh
      rw [Nat.div_eq_of_lt (by omega)] at hB; omega
    have hlt2 : fe j - 1 < H := by
      by_contra hh
      have := Nat.div_pos (by omega : H ≤ fe j - 1) (by omega : 0 < H)
      omega
    have hfe : fe j = H := by omega
    rw [hkj]; exact (hfacts j hjl).2.2.2.2 hfe


/-! ### Bounds on a child multiplier -/

theorem mult_bound (b v k L E : ℕ) (hb : 2 ≤ b) (hv : v < b ^ L)
    (hE : (b - 1) * (L + E + 1) < b ^ E) (hk : digitSum b (v * k) = k) :
    k ≤ (b - 1) * (L + E) := by
  have chain : ∀ t, E ≤ t → (b - 1) * (L + t + 1) < b ^ t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact hE
    | succ t _ ih =>
      rw [pow_succ]
      have : b ^ t * 2 ≤ b ^ t * b := Nat.mul_le_mul_left _ hb
      have : (b - 1) * (L + (t + 1) + 1) = (b - 1) * (L + t + 1) + (b - 1) := by ring
      have : b - 1 ≤ (b - 1) * (L + t + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
  have key : ∀ t, E ≤ t → k < b ^ t → k ≤ (b - 1) * (L + E) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro hkt
      have h1 : v * k < b ^ (L + E) := by
        rw [pow_add]
        exact Nat.mul_lt_mul_of_lt_of_lt hv hkt
      have := digitSum_le b hb (L + E) (v * k) h1
      omega
    | succ t ht ih =>
      intro hkt
      by_cases hlt : k < b ^ t
      · exact ih hlt
      · exfalso
        have h1 : v * k < b ^ (L + t + 1) := by
          rw [show L + t + 1 = L + (t + 1) by omega, pow_add]
          exact Nat.mul_lt_mul_of_lt_of_lt hv hkt
        have := digitSum_le b hb (L + t + 1) (v * k) h1
        have := chain t ht
        omega
  exact key (max E k) (le_max_left _ _)
    (lt_of_lt_of_le (Nat.lt_pow_self (by omega)) (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))

theorem cong (b v k : ℕ) (hb : 3 ≤ b) (hv : 1 ≤ v) (hk : digitSum b (v * k) = k) :
    (b - 1) / Nat.gcd (v - 1) (b - 1) ∣ k := by
  have hmod : b % (b - 1) = 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have h1 := Nat.modEq_digits_sum (b - 1) b hmod (v * k)
  have h2 : k ≡ v * k [MOD (b - 1)] := by
    have : (Nat.digits b (v * k)).sum = k := hk
    rw [this] at h1; exact h1.symm
  have hle : k ≤ v * k := Nat.le_mul_of_pos_left k hv
  have h3 := (Nat.modEq_iff_dvd' hle).mp h2
  have e : v * k - k = (v - 1) * k := by rw [Nat.sub_one_mul]
  rw [e] at h3
  set d := Nat.gcd (v - 1) (b - 1) with hd
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_right _ (by omega)
  have hcop := Nat.coprime_div_gcd_div_gcd (m := v - 1) (n := b - 1) hd0
  rw [← hd] at hcop
  have e1 : b - 1 = d * ((b - 1) / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have e2 : v - 1 = d * ((v - 1) / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have h4 : (b - 1) / d ∣ ((v - 1) / d) * k := by
    rw [e1, e2, mul_assoc] at h3
    exact Nat.dvd_of_mul_dvd_mul_left hd0 h3
  exact hcop.symm.dvd_of_dvd_mul_left h4

/-! ### Soundness of one node check -/

theorem nodeCheckL_sound (b c s F E v sv L : ℕ) (cs : List ℕ) (hsv : digitSum b v = sv)
    (h : nodeCheckL b c s F E v sv cs L = true) :
    (∀ k, 2 ≤ k → digitSum b (v * k) = k → k ∈ cs) ∧ (∀ k ∈ cs, digitSum b (v * k) = k) := by
  unfold nodeCheckL at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb, hF⟩, hs⟩, hc⟩, hrec⟩, hfield⟩, hv1⟩, hvL⟩, hE⟩, hk0K⟩, hKmax⟩, hsig⟩,
    hsv1⟩, hfin⟩ := h
  have hb2 : 2 ≤ b := by omega
  set Kmax := (b - 1) * (L + E) with hKmaxdef
  set g := (b - 1) / Nat.gcd (v - 1) (b - 1) with hg
  have hg1 : 1 ≤ g := by
    apply Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _))
    exact Nat.gcd_pos_of_pos_right _ (by omega)
  set k0 := if g = 1 then 2 else g with hk0
  have hk01 : 1 ≤ k0 := by rw [hk0]; split <;> omega
  have hgk0 : g ∣ k0 := by
    by_cases hg1' : g = 1
    · rw [hk0, if_pos hg1', hg1']; exact Nat.one_dvd _
    · rw [hk0, if_neg hg1']
  set n := (Kmax - k0) / g + 1 with hn
  have hK : ∀ i < n, k0 + g * i ≤ Kmax := by
    intro i hi
    have : i ≤ (Kmax - k0) / g := by omega
    have : g * i ≤ g * ((Kmax - k0) / g) := Nat.mul_le_mul_left _ this
    have : g * ((Kmax - k0) / g) ≤ Kmax - k0 := Nat.mul_div_le _ _
    omega
  have hV : ∀ i < n, v * (k0 + g * i) < b ^ (L + E) := by
    intro i hi
    have h1 := hK i hi
    have h2 : (b - 1) * (L + E) < b ^ E := by
      have : (b - 1) * (L + E) ≤ (b - 1) * (L + E + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hvL (by omega)
  rw [finalCheckR_eq] at hfin
  have hV' : ∀ i < n, v * (k0 + g * i) < b ^ (8 * ((L + E + 7) / 8)) := fun i hi =>
    lt_of_lt_of_le (hV i hi) (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨hA, hB⟩ := finalCheck_sound b c s F _ ((L + E + 7) / 8) v n k0 g Kmax rfl cs hb hF hs hc
    hrec hfield (Nat.succ_pos _) hk01 hK hV' hKmax hsig sv hsv hsv1 hfin
  refine ⟨fun k hk2 hch => ?_, hB⟩
  have hkK : k ≤ Kmax := mult_bound b v k L E hb2 hvL hE hch
  have hgk : g ∣ k := cong b v k hb hv1 hch
  have hk0k : k0 ≤ k := by
    rw [hk0]; split
    · exact hk2
    · exact Nat.le_of_dvd (by omega) hgk
  have hdiv : g ∣ k - k0 := Nat.dvd_sub hgk hgk0
  obtain ⟨j, hj⟩ : ∃ j, j = (k - k0) / g := ⟨_, rfl⟩
  have hkj : k = k0 + g * j := by
    rw [hj, Nat.mul_div_cancel' hdiv]; omega
  have hjn : j < n := by
    rw [hn, Nat.lt_succ_iff, hj]
    exact Nat.div_le_div_right (by omega)
  rw [hkj] at hch ⊢
  exact hA j hjn hch

theorem nodeCheck_sound (b c s F E v sv : ℕ) (cs : List ℕ) (hsv : digitSum b v = sv)
    (h : nodeCheck b c s F E v sv cs = true) :
    (∀ k, 2 ≤ k → digitSum b (v * k) = k → k ∈ cs) ∧ (∀ k ∈ cs, digitSum b (v * k) = k) :=
  nodeCheckL_sound b c s F E v sv _ cs hsv h

/-! ### Depth-first run over a table of child lists -/

def Safe (b v : ℕ) : Prop := ¬ ∃ a : ℕ → ℕ, a 0 = v ∧ IsInfiniteHarshadSeq b a

/-- `v` is safe provided its digit sum is `t`. -/
def SafeS (b v t : ℕ) : Prop := digitSum b v = t → Safe b v

theorem safe_step (b v : ℕ) (ks : List ℕ)
    (hch : ∀ k, 2 ≤ k → digitSum b (v * k) = k → k ∈ ks)
    (hks : ∀ k ∈ ks, Safe b (v * k)) : Safe b v := by
  rintro ⟨a, ha0, ha⟩
  have hpos : ∀ n, a n ≠ 0 := by
    intro n hn
    have h := ha n
    rw [hn, zero_mul] at h
    exact h.1 h.2
  obtain ⟨hne, heq⟩ := ha 0
  generalize hk : digitSum b (a (0 + 1)) = k at heq
  have hk2 : 2 ≤ k := by
    rcases Nat.lt_or_ge k 2 with h | h
    · exfalso
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl
      · exact hpos (0 + 1) (by rw [heq, mul_zero])
      · exact hne (by rw [heq, mul_one])
    · exact h
  rw [ha0] at heq
  have hc : digitSum b (v * k) = k := by rw [← heq]; exact hk
  apply hks k (hch k hk2 hc)
  exact ⟨fun n => a (n + 1), heq, fun n => ha (n + 1)⟩

def run (b c s F E : ℕ) : ℕ → List (ℕ × ℕ) → List (List ℕ) → List (ℕ × ℕ) → Bool :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ) → List (List ℕ) → List (ℕ × ℕ) → Bool)
    (fun _ _ _ => false)
    (fun _ r st tab cuts =>
      match st, tab with
      | [], [] => true
      | p :: st', ks :: tab' =>
        if ks = [0] then cuts.contains p && r st' tab' cuts
        else nodeCheck b c s F E p.1 p.2 ks &&
          r (ks.map (fun k => (p.1 * k, k)) ++ st') tab' cuts
      | _, _ => false)

theorem run_sound (b c s F E : ℕ) : ∀ fuel st tab cuts, run b c s F E fuel st tab cuts = true →
    (∀ p ∈ cuts, SafeS b p.1 p.2) → (∀ p ∈ st, digitSum b p.1 = p.2) → ∀ p ∈ st, Safe b p.1 := by
  intro fuel
  induction fuel with
  | zero => intro st tab cuts h; exact absurd h (by simp [run])
  | succ f ih =>
    intro st tab cuts h hcuts hinv
    cases st with
    | nil => intro p hp; simp at hp
    | cons p st' =>
      cases tab with
      | nil => exact absurd h (by simp [run])
      | cons ks tab' =>
        have h' : (if ks = [0] then cuts.contains p && run b c s F E f st' tab' cuts
            else nodeCheck b c s F E p.1 p.2 ks &&
              run b c s F E f (ks.map (fun k => (p.1 * k, k)) ++ st') tab' cuts) = true := h
        have hp : digitSum b p.1 = p.2 := hinv p (List.mem_cons_self ..)
        have hst' : ∀ q ∈ st', digitSum b q.1 = q.2 := fun q hq => hinv q (List.mem_cons_of_mem _ hq)
        by_cases hk : ks = [0]
        · rw [if_pos hk, Bool.and_eq_true] at h'
          have hrest := ih st' tab' cuts h'.2 hcuts hst'
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hcuts x (List.contains_iff_mem.mp h'.1) hp
          · exact hrest x hx
        · rw [if_neg hk, Bool.and_eq_true] at h'
          obtain ⟨hA, hB⟩ := nodeCheck_sound b c s F E p.1 p.2 ks hp h'.1
          have hinv' : ∀ q ∈ ks.map (fun k => (p.1 * k, k)) ++ st', digitSum b q.1 = q.2 := by
            intro q hq
            rcases List.mem_append.mp hq with hq | hq
            · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
              exact hB k hk
            · exact hst' q hq
          have hrest := ih _ tab' cuts h'.2 hcuts hinv'
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact safe_step b x.1 ks hA
              (fun k hk => hrest (x.1 * k, k) (List.mem_append_left _ (List.mem_map_of_mem hk)))
          · exact hrest x (List.mem_append_right _ hx)

theorem sc (b x t : ℕ) (l : List (ℕ × ℕ)) (h : SafeS b x t) (r : ∀ p ∈ l, SafeS b p.1 p.2) :
    ∀ p ∈ (x, t) :: l, SafeS b p.1 p.2 := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h
  · exact r p hp

theorem sn (b : ℕ) : ∀ p ∈ ([] : List (ℕ × ℕ)), SafeS b p.1 p.2 := by
  intro p hp; simp at hp

theorem S {b x t : ℕ} {l : List (ℕ × ℕ)} (h : PLift (SafeS b x t)) (r : ∀ p ∈ l, SafeS b p.1 p.2) :
    ∀ p ∈ (x, t) :: l, SafeS b p.1 p.2 := sc b x t l h.down r

theorem run_root (b c s F E fuel v t : ℕ) (tab : List (List ℕ)) (cuts : List (ℕ × ℕ))
    (h : run b c s F E fuel [(v, t)] tab cuts = true) (hc : ∀ p ∈ cuts, SafeS b p.1 p.2) :
    SafeS b v t := fun hv =>
  run_sound b c s F E fuel [(v, t)] tab cuts h hc (by simpa using hv) (v, t) (List.mem_singleton_self _)

theorem digitSum_one (b : ℕ) (hb : 2 ≤ b) : digitSum b 1 = 1 := by
  rw [digitSum_step b 1 hb, Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
  simp [digitSum]


def R3 (v t : ℕ) (tab : List (List ℕ)) (cuts : List (ℕ × ℕ))
    (hc : ∀ p ∈ cuts, SafeS 3 p.1 p.2)
    (h : run 3 683 11 21 7 99999 [(v, t)] tab cuts = true := by decide +kernel) :
    PLift (SafeS 3 v t) := ⟨run_root 3 683 11 21 7 99999 v t tab cuts h hc⟩

def R6 (v t : ℕ) (tab : List (List ℕ)) (cuts : List (ℕ × ℕ))
    (hc : ∀ p ∈ cuts, SafeS 6 p.1 p.2)
    (h : run 6 10923 16 29 5 99999 [(v, t)] tab cuts = true := by decide +kernel) :
    PLift (SafeS 6 v t) := ⟨run_root 6 10923 16 29 5 99999 v t tab cuts h hc⟩

def R9 (v t : ℕ) (tab : List (List ℕ)) (cuts : List (ℕ × ℕ))
    (hc : ∀ p ∈ cuts, SafeS 9 p.1 p.2)
    (h : run 9 58255 19 32 5 99999 [(v, t)] tab cuts = true := by decide +kernel) :
    PLift (SafeS 9 v t) := ⟨run_root 9 58255 19 32 5 99999 v t tab cuts h hc⟩

def R10 (v t : ℕ) (tab : List (List ℕ)) (cuts : List (ℕ × ℕ))
    (hc : ∀ p ∈ cuts, SafeS 10 p.1 p.2)
    (h : run 10 52429 19 33 5 99999 [(v, t)] tab cuts = true := by decide +kernel) :
    PLift (SafeS 10 v t) := ⟨run_root 10 52429 19 33 5 99999 v t tab cuts h hc⟩

def R12 (v t : ℕ) (tab : List (List ℕ)) (cuts : List (ℕ × ℕ))
    (hc : ∀ p ∈ cuts, SafeS 12 p.1 p.2)
    (h : run 12 10923 17 28 4 99999 [(v, t)] tab cuts = true := by decide +kernel) :
    PLift (SafeS 12 v t) := ⟨run_root 12 10923 17 28 4 99999 v t tab cuts h hc⟩

def R14 (v t : ℕ) (tab : List (List ℕ)) (cuts : List (ℕ × ℕ))
    (hc : ∀ p ∈ cuts, SafeS 14 p.1 p.2)
    (h : run 14 9363 17 27 4 99999 [(v, t)] tab cuts = true := by decide +kernel) :
    PLift (SafeS 14 v t) := ⟨run_root 14 9363 17 27 4 99999 v t tab cuts h hc⟩

def R18 (v t : ℕ) (tab : List (List ℕ)) (cuts : List (ℕ × ℕ))
    (hc : ∀ p ∈ cuts, SafeS 18 p.1 p.2)
    (h : run 18 3641 16 26 4 99999 [(v, t)] tab cuts = true := by decide +kernel) :
    PLift (SafeS 18 v t) := ⟨run_root 18 3641 16 26 4 99999 v t tab cuts h hc⟩

def wap : ℕ := 1 * 2 * 2 * 4 * 4 * 6 * 8 * 14 * 16 * 16 * 14 * 18 * 16 * 24
def wa70 : ℕ := wap * 20 * 28 * 34 * 36 * 40 * 38 * 32 * 44 * 62 * 50 * 50 * 74 * 62 * 62 * 70 * 72 * 74 * 84 * 80 * 96 * 102 * 102 * 96 * 110
def wa6o : ℕ := wap * 20 * 28 * 34 * 36 * 40 * 38 * 32 * 44 * 62 * 50 * 50 * 74 * 62 * 62 * 70 * 72 * 74 * 84 * 80 * 86 * 86 * 104 * 106
def wacg : ℕ := wa6o * 110 * 122 * 128 * 130 * 108 * 148 * 130 * 118 * 136 * 146 * 150 * 156 * 164 * 164 * 160 * 156 * 174
def wb3 : ℕ := 1 * 4
def wb8w : ℕ := wb3 * 5 * 10 * 10 * 15 * 15 * 20 * 25 * 30 * 30 * 30 * 40 * 40 * 40 * 60 * 50 * 50 * 50 * 75 * 75 * 80 * 70 * 85 * 90 * 95 * 85 * 100 * 100 * 130 * 145 * 140 * 145 * 150 * 150 * 145 * 160 * 175
def wbam : ℕ := wb8w * 185 * 185 * 180 * 180 * 200 * 235 * 190 * 195 * 210 * 225 * 240
def wbbg : ℕ := wb8w * 185 * 185 * 180 * 180 * 200 * 235 * 190 * 195 * 210 * 225 * 230 * 260 * 270 * 240
def wbcj : ℕ := wbbg * 255 * 290 * 265
def wbjn : ℕ := wbcj * 295 * 290 * 280 * 280 * 360 * 290 * 305 * 305 * 325 * 350 * 355 * 345 * 380 * 360 * 365 * 370 * 355
def wbn4 : ℕ := wbjn * 390 * 380 * 390 * 395 * 415 * 415
def wbq1 : ℕ := wbn4 * 450 * 435 * 480 * 445
def wb12x : ℕ := wbq1 * 500 * 480 * 500 * 490 * 550 * 525 * 520 * 505 * 530 * 575
def wbts : ℕ := wbq1 * 500 * 480 * 500 * 480
def wbnq : ℕ := wbbg * 255 * 290 * 260 * 310 * 305 * 285 * 300 * 285 * 315 * 305 * 305 * 330 * 350 * 360 * 370 * 360 * 310 * 325 * 365 * 395 * 385 * 385 * 380 * 410 * 420 * 420 * 410
def wbk1 : ℕ := wbbg * 255 * 290 * 260 * 310 * 305 * 285 * 300 * 285 * 315 * 305 * 305 * 330 * 350 * 360 * 370 * 360 * 310 * 325 * 365 * 395 * 370
def wbl1 : ℕ := wbk1 * 355 * 425
def wbvo : ℕ := wbl1 * 415 * 405 * 420 * 435 * 465 * 465 * 445 * 485 * 450 * 445 * 455 * 510 * 470
def wbnj : ℕ := wbk1 * 355 * 410 * 345 * 420 * 420 * 450
def wbql : ℕ := wbnj * 430 * 425 * 480 * 480
def wbsi : ℕ := wbql * 480 * 500
def wb15e : ℕ := wbsi * 475 * 470 * 495 * 545 * 525 * 555 * 550 * 510 * 530
def wbvi : ℕ := wbql * 480 * 460 * 415 * 430 * 555
def wb1io : ℕ := wbvi * 510 * 535 * 490 * 510 * 520 * 540 * 575 * 575 * 525 * 550 * 545 * 605 * 615 * 605 * 620
def wb1kq : ℕ := wb1io * 630 * 615 * 655 * 675
def wb1mk : ℕ := wb1io * 630 * 615 * 655 * 635 * 660 * 640 * 655 * 690 * 650
def wb1q6 : ℕ := wb1mk * 680 * 710 * 770 * 720 * 760 * 760 * 710 * 725 * 750 * 790 * 790 * 785 * 790 * 765 * 850
def wb1la : ℕ := wb1io * 630 * 615 * 655 * 635 * 655 * 655
def wb1p6 : ℕ := wb1la * 615 * 725 * 700 * 655 * 745 * 730 * 730 * 770 * 780 * 735 * 725 * 725 * 785 * 815 * 830
def wb1q1 : ℕ := wb1p6 * 810 * 800 * 795
def wb1s8 : ℕ := wb1q1 * 785 * 800 * 810 * 825
def wb1qw : ℕ := wb1q1 * 715 * 760
def wb1s3 : ℕ := wb1qw * 835 * 845
def wb1qc : ℕ := wb1p6 * 810 * 800 * 750 * 760
def wb1tx : ℕ := wb1qc * 825 * 835 * 815 * 890 * 870 * 840
def wb1va : ℕ := wb1tx * 885 * 975
def wb1xd : ℕ := wb1va * 865 * 850 * 905 * 940 * 920
def wb1xu : ℕ := wb1xd * 910
def wb215 : ℕ := wb1xu * 940 * 910 * 960 * 1030 * 985 * 1025 * 1005 * 1015
def wb27r : ℕ := wb215 * 1035 * 985 * 1035 * 1015 * 1035 * 1065 * 1085 * 1085 * 1085
def wb20n : ℕ := wb1xu * 940 * 910 * 960 * 970 * 985 * 980 * 1000
def wb23l : ℕ := wb20n * 1015 * 1025 * 1095 * 1050 * 1005
def wb2g6 : ℕ := wb23l * 1070 * 1035 * 1060 * 1040 * 1075 * 1095 * 1155 * 1100 * 1060 * 1095 * 1180 * 1125 * 1160 * 1160 * 1185 * 1160
def wb2pi : ℕ := wb2g6 * 1115 * 1175 * 1245 * 1215 * 1285 * 1215 * 1250 * 1245 * 1300 * 1215
def wb2ra : ℕ := wb2pi * 1215 * 1220
def wb2b2 : ℕ := wb23l * 1070 * 1035 * 1060 * 1040 * 1075 * 1095 * 1155 * 1100 * 1060 * 1085
def wb1zp : ℕ := wb1va * 865 * 850 * 905 * 915 * 930 * 980 * 925 * 915 * 915 * 945 * 920
def wb1xs : ℕ := wb1va * 865 * 850 * 905 * 915 * 930 * 965
def wb21x : ℕ := wb1xs * 890 * 1025 * 950 * 1005 * 975 * 1005 * 950 * 1055 * 985 * 1000
def wb234 : ℕ := wb1xs * 890 * 1025 * 950 * 1005 * 975 * 1005 * 950 * 1055 * 985 * 995 * 980 * 1005
def wb24l : ℕ := wb234 * 1020 * 1015
def wb285 : ℕ := wb24l * 1020 * 1080 * 1100 * 1025
def wb2bp : ℕ := wb285 * 1060 * 1160 * 1115 * 1160 * 1145
def wb2g3 : ℕ := wb2bp * 1095 * 1150 * 1155 * 1130 * 1170
def wb2kq : ℕ := wb2g3 * 1225 * 1095 * 1220 * 1215 * 1275
def wb2kp : ℕ := wb2g3 * 1225 * 1095 * 1220 * 1215 * 1215
def wb2jm : ℕ := wb2g3 * 1225 * 1095 * 1220 * 1200
def wb2mg : ℕ := wb2jm * 1170 * 1175 * 1195
def wb2gu : ℕ := wb2bp * 1095 * 1150 * 1155 * 1130 * 1110 * 1175
def wb2cg : ℕ := wb285 * 1060 * 1160 * 1115 * 1160 * 1075 * 1160
def wb2gp : ℕ := wb285 * 1060 * 1160 * 1115 * 1160 * 1075 * 1125 * 1160 * 1150 * 1155 * 1130 * 1200
def wb2mc : ℕ := wb2gp * 1185 * 1105 * 1195 * 1210 * 1300 * 1235
def wb21b : ℕ := wb1xs * 890 * 1025 * 950 * 1005 * 975 * 1005 * 950 * 1055 * 980
def wb22f : ℕ := wb21b * 1000 * 1035
def wb282 : ℕ := wb22f * 1020 * 1115 * 1065 * 1070 * 1110 * 1130 * 1125
def wb2bl : ℕ := wb282 * 1105 * 1080 * 1150 * 1115 * 1030
def wb22d : ℕ := wb21b * 1000 * 990
def wb257 : ℕ := wb22d * 1045 * 1040 * 1060 * 1085
def wb29j : ℕ := wb257 * 1055 * 1080 * 1060 * 1110 * 1140
def wb2c8 : ℕ := wb29j * 1030 * 1100 * 1120 * 1150
def wb2dt : ℕ := wb2c8 * 1095 * 1150
def wb2k8 : ℕ := wb2dt * 1105 * 1205 * 1195 * 1225 * 1145 * 1270 * 1175
def wb2m7 : ℕ := wb2k8 * 1265 * 1225
def wb2rs : ℕ := wb2k8 * 1235 * 1295 * 1300 * 1240 * 1260 * 1230 * 1285 * 1310
def wb2v1 : ℕ := wb2rs * 1300 * 1355 * 1275 * 1395
def wb2px : ℕ := wb2k8 * 1235 * 1295 * 1300 * 1240 * 1260 * 1220
def wb2tk : ℕ := wb2px * 1300 * 1360 * 1250 * 1315
def wb2vm : ℕ := wb2tk * 1355 * 1310 * 1345
def wb2xy : ℕ := wb2tk * 1355 * 1310 * 1330 * 1300 * 1455 * 1380 * 1415
def wb31g : ℕ := wb2xy * 1435 * 1445 * 1400 * 1420 * 1420 * 1480
def wb2h9 : ℕ := wb2dt * 1105 * 1205 * 1195 * 1220
def wb2l3 : ℕ := wb2h9 * 1230 * 1270 * 1190 * 1210
def wb2nx : ℕ := wb2l3 * 1215 * 1185 * 1280
def wb2nw : ℕ := wb2l3 * 1215 * 1185 * 1275
def wb2pu : ℕ := wb2nw * 1245 * 1265
def wb2vk : ℕ := wb2pu * 1335 * 1290 * 1270 * 1325 * 1305 * 1355 * 1340
def wb2z2 : ℕ := wb2vk * 1320 * 1315 * 1385 * 1375 * 1315 * 1400
def wb322 : ℕ := wb2z2 * 1380 * 1315 * 1375 * 1400 * 1425
def wb35i : ℕ := wb322 * 1340 * 1395 * 1500 * 1440 * 1430
def wb37c : ℕ := wb35i * 1420 * 1595 * 1465
def wb3b5 : ℕ := wb37c * 1525 * 1510 * 1485 * 1540 * 1550
def wb3dr : ℕ := wb3b5 * 1505 * 1595 * 1535 * 1560
def wb3en : ℕ := wb3dr * 1605
def wb3ib : ℕ := wb3en * 1595 * 1575 * 1595
def wb3jj : ℕ := wb3ib * 1595
def wb3ls : ℕ := wb3jj * 1615 * 1630
def wb3rq : ℕ := wb3ls * 1605 * 1725 * 1655 * 1640
def wb40s : ℕ := wb3rq * 1690 * 1695 * 1680 * 1735 * 1670
def wb47f : ℕ := wb40s * 1755 * 1775 * 1700
def wb3mz : ℕ := wb3ls * 1600
def wb3ro : ℕ := wb3mz * 1690 * 1675 * 1605
def wb3ta : ℕ := wb3ro * 1795
def wb3wr : ℕ := wb3ta * 1665 * 1775
def wb3my : ℕ := wb3ls * 1575
def wb3uw : ℕ := wb3my * 1695 * 1660 * 1665 * 1675 * 1655
def wb3mw : ℕ := wb3jj * 1615 * 1615 * 1665
def wb3gw : ℕ := wb3dr * 1550 * 1640 * 1650
def wb3lp : ℕ := wb3gw * 1535 * 1590 * 1605 * 1640
def wb3cu : ℕ := wb3b5 * 1505 * 1530 * 1550
def wb3gr : ℕ := wb3cu * 1660 * 1650 * 1595 * 1570
def wb3i3 : ℕ := wb3gr * 1665
def wb3pq : ℕ := wb3i3 * 1635 * 1635 * 1640 * 1640 * 1745 * 1645
def wb3pp : ℕ := wb3i3 * 1635 * 1635 * 1640 * 1640 * 1745 * 1635
def wb3uq : ℕ := wb3pp * 1720 * 1665 * 1665
def wb42v : ℕ := wb3uq * 1760 * 1700 * 1740 * 1705
def wb49h : ℕ := wb42v * 1725 * 1730 * 1710
def wb40f : ℕ := wb3uq * 1760 * 1620 * 1695
def wb3hy : ℕ := wb3cu * 1480 * 1605 * 1605 * 1670 * 1525
def wb3lh : ℕ := wb3hy * 1640 * 1590 * 1595
def wb3mm : ℕ := wb3lh * 1640
def wb3sv : ℕ := wb3mm * 1700 * 1665 * 1665 * 1705
def wb3y3 : ℕ := wb3sv * 1625 * 1570 * 1660
def wb44v : ℕ := wb3y3 * 1640 * 1640 * 1770
def wb3y2 : ℕ := wb3mm * 1700 * 1665 * 1665 * 1615 * 1700 * 1720 * 1670
def wb44t : ℕ := wb3y2 * 1695 * 1735 * 1715
def wb46w : ℕ := wb44t * 1770
def wb4b8 : ℕ := wb46w * 1765 * 1735
def wb4lt : ℕ := wb4b8 * 1830 * 1710 * 1825 * 1835 * 1880 * 1850 * 1830
def wb4qp : ℕ := wb4lt * 1810 * 1815 * 1835 * 1855 * 1940
def wb4rc : ℕ := wb4qp * 1895
def wb4hw : ℕ := wb4b8 * 1830 * 1710 * 1825 * 1795
def wb4ls : ℕ := wb4hw * 1875 * 1805 * 1865
def wb3fo : ℕ := wb3cu * 1480 * 1605 * 1580
def wb3b4 : ℕ := wb37c * 1525 * 1510 * 1485 * 1540 * 1490
def wb3dm : ℕ := wb3b4 * 1475 * 1580 * 1585 * 1645
def wb3hv : ℕ := wb3dm * 1560 * 1610 * 1575 * 1585
def wb3j0 : ℕ := wb3hv * 1620
def wb3mk : ℕ := wb3j0 * 1590 * 1645 * 1620
def wb3mg : ℕ := wb3hv * 1570 * 1655 * 1620 * 1655
def wb3sk : ℕ := wb3mg * 1735 * 1620 * 1635 * 1610
def wb3w7 : ℕ := wb3sk * 1710 * 1635
def wb44r : ℕ := wb3w7 * 1625 * 1790 * 1670 * 1745
def wb4d2 : ℕ := wb44r * 1665 * 1805 * 1855 * 1755
def wb491 : ℕ := wb44r * 1665 * 1720
def wb4d0 : ℕ := wb491 * 1750 * 1730
def wb34x : ℕ := wb322 * 1340 * 1395 * 1500 * 1415
def wb38w : ℕ := wb34x * 1460 * 1400 * 1510 * 1535 * 1460 * 1570
def wb34w : ℕ := wb322 * 1340 * 1395 * 1500 * 1410
def wb380 : ℕ := wb34w * 1425 * 1430 * 1430 * 1445 * 1495
def wb3bk : ℕ := wb380 * 1455 * 1490 * 1520 * 1505 * 1600
def wb2xu : ℕ := wb2vk * 1320 * 1315 * 1385 * 1325
def wb31v : ℕ := wb2xu * 1315 * 1420 * 1400 * 1410 * 1380 * 1480 * 1460
def wb2zm : ℕ := wb2xu * 1315 * 1420 * 1365
def wb31s : ℕ := wb2zm * 1415 * 1380 * 1435 * 1475
def wb33c : ℕ := wb2zm * 1415 * 1380 * 1435 * 1390 * 1505 * 1445
def wb2zl : ℕ := wb2xu * 1315 * 1420 * 1355
def wb311 : ℕ := wb2zl * 1395 * 1390 * 1460
def wb2sg : ℕ := wb2nw * 1245 * 1260 * 1290 * 1280 * 1325
def wb2xa : ℕ := wb2sg * 1315 * 1290 * 1300 * 1315 * 1315 * 1355 * 1390
def wb2yt : ℕ := wb2xa * 1290 * 1385 * 1340
def wb31k : ℕ := wb2yt * 1400 * 1355 * 1365 * 1470 * 1425
def wb373 : ℕ := wb31k * 1360 * 1465 * 1455 * 1505 * 1520 * 1485 * 1520 * 1505
def wb38p : ℕ := wb373 * 1465 * 1540
def wb3a7 : ℕ := wb373 * 1465 * 1490 * 1490 * 1530
def wb3cm : ℕ := wb3a7 * 1475 * 1550 * 1540 * 1580
def wb3fd : ℕ := wb3cm * 1520 * 1540 * 1635
def wb3k8 : ℕ := wb3fd * 1570 * 1580 * 1655 * 1615
def wb3qw : ℕ := wb3k8 * 1675 * 1620 * 1635 * 1660 * 1670
def wb3si : ℕ := wb3qw * 1735
def wb3sf : ℕ := wb3k8 * 1675 * 1620 * 1635 * 1660 * 1635 * 1710
def wb400 : ℕ := wb3sf * 1705 * 1670 * 1700 * 1680
def wb42g : ℕ := wb400 * 1760
def wb4ej : ℕ := wb42g * 1760 * 1720 * 1815 * 1750 * 1695 * 1810
def wb4hp : ℕ := wb4ej * 1825 * 1850
def wb4kc : ℕ := wb4hp * 1880 * 1835
def wb4mq : ℕ := wb4hp * 1880 * 1810 * 1820 * 1900
def wb4qi : ℕ := wb4mq * 1870 * 1860 * 1920 * 1920
def wb4sz : ℕ := wb4qi * 1920 * 1905 * 1970 * 1840
def wb3dd : ℕ := wb3a7 * 1475 * 1550 * 1540 * 1530 * 1620
def wb3ea : ℕ := wb3dd * 1570
def wb3k5 : ℕ := wb3ea * 1575 * 1550 * 1555 * 1645 * 1610
def wb3nj : ℕ := wb3ea * 1575 * 1550 * 1555 * 1645 * 1585 * 1645 * 1545 * 1625
def wb3u7 : ℕ := wb3nj * 1710 * 1610 * 1675 * 1715
def wb3u6 : ℕ := wb3nj * 1710 * 1610 * 1675 * 1620
def wb3xn : ℕ := wb3u6 * 1675 * 1675
def wb428 : ℕ := wb3nj * 1710 * 1610 * 1675 * 1605 * 1715 * 1660 * 1740 * 1715
def wb3ga : ℕ := wb3dd * 1555 * 1615 * 1540
def wb3ir : ℕ := wb3ga * 1670 * 1610
def wb3qo : ℕ := wb3ir * 1610 * 1600 * 1700 * 1650 * 1680 * 1575
def wb3xj : ℕ := wb3qo * 1715 * 1735 * 1620 * 1685
def wb3zo : ℕ := wb3xj * 1715
def wb3ql : ℕ := wb3ir * 1610 * 1600 * 1700 * 1650 * 1595 * 1625
def wb3vs : ℕ := wb3ql * 1660 * 1710 * 1700
def wb41z : ℕ := wb3vs * 1735 * 1745 * 1710
def wb3zj : ℕ := wb3vs * 1735 * 1715
def wb46a : ℕ := wb3zj * 1670 * 1765 * 1750
def wb468 : ℕ := wb3zj * 1670 * 1765 * 1675
def wb4cn : ℕ := wb3zj * 1670 * 1765 * 1650 * 1705 * 1730 * 1775
def wb4g4 : ℕ := wb4cn * 1780 * 1875
def wb4k8 : ℕ := wb4cn * 1780 * 1855 * 1805 * 1825 * 1830
def wb4mo : ℕ := wb4k8 * 1740 * 1825
def wb445 : ℕ := wb3zj * 1670 * 1755
def wb4ak : ℕ := wb445 * 1700 * 1735 * 1845
def wb3ng : ℕ := wb3ir * 1610 * 1600 * 1635 * 1575
def wb3zi : ℕ := wb3ng * 1585 * 1675 * 1640 * 1695 * 1680 * 1720 * 1800
def wb48f : ℕ := wb3zi * 1790 * 1755 * 1745 * 1725
def wb3ck : ℕ := wb3a7 * 1475 * 1550 * 1540 * 1525
def wb36f : ℕ := wb31k * 1360 * 1465 * 1455 * 1505 * 1520 * 1485 * 1460
def wb3a3 : ℕ := wb36f * 1535 * 1445 * 1510 * 1515 * 1610
def wb3be : ℕ := wb3a3 * 1605 * 1590
def wb3ch : ℕ := wb3a3 * 1605 * 1520 * 1600 * 1580
def wb3ce : ℕ := wb3a3 * 1605 * 1520 * 1600 * 1520
def wb3g4 : ℕ := wb3ce * 1495 * 1555 * 1585 * 1625
def wb2zy : ℕ := wb2xa * 1290 * 1385 * 1325 * 1375 * 1440
def wb34e : ℕ := wb2zy * 1380 * 1390 * 1395 * 1460 * 1395 * 1385 * 1450
def wb35o : ℕ := wb34e * 1480 * 1480
def wb36u : ℕ := wb35o * 1495 * 1475
def wb36s : ℕ := wb35o * 1495 * 1460
def wb394 : ℕ := wb36s * 1555 * 1625 * 1500
def wb3cy : ℕ := wb394 * 1535 * 1505 * 1645 * 1535 * 1515 * 1545
def wb3ne : ℕ := wb3cy * 1585 * 1585 * 1630 * 1675 * 1570 * 1650 * 1695 * 1675 * 1655
def wb3s5 : ℕ := wb3ne * 1760 * 1725 * 1710
def wb3tx : ℕ := wb3s5 * 1720
def wb3vl : ℕ := wb3ne * 1760 * 1725 * 1630 * 1700 * 1720
def wb3vj : ℕ := wb3ne * 1760 * 1725 * 1630 * 1620 * 1680
def wb3x9 : ℕ := wb3vj * 1760
def wb3x7 : ℕ := wb3vj * 1660
def wb3qh : ℕ := wb3ne * 1760 * 1670
def wb489 : ℕ := wb3qh * 1725 * 1705 * 1745 * 1720 * 1750 * 1645 * 1735 * 1815 * 1795
def wb4fv : ℕ := wb489 * 1725 * 1785 * 1820 * 1810
def wb3os : ℕ := wb3ne * 1710
def wb3tq : ℕ := wb3os * 1665 * 1745 * 1745
def wb45t : ℕ := wb3tq * 1775 * 1680 * 1705 * 1740 * 1685 * 1685
def wb4a7 : ℕ := wb45t * 1785 * 1700
def wb3to : ℕ := wb3os * 1665 * 1715 * 1685
def wb3tn : ℕ := wb3os * 1665 * 1715 * 1680
def wb43j : ℕ := wb3tn * 1670 * 1735 * 1735 * 1820 * 1805
def wb4fn : ℕ := wb43j * 1665 * 1610 * 1825 * 1790 * 1860 * 1810
def wb4c5 : ℕ := wb43j * 1665 * 1610 * 1825 * 1760
def wb4ig : ℕ := wb4c5 * 1745 * 1890 * 1835 * 1720
def wb4jx : ℕ := wb4ig * 1915
def wb4h1 : ℕ := wb4c5 * 1745 * 1890 * 1765
def wb3eu : ℕ := wb3cy * 1555 * 1665
def wb3ij : ℕ := wb3eu * 1660 * 1595 * 1670
def wb3cw : ℕ := wb394 * 1535 * 1505 * 1645 * 1530 * 1535 * 1535
def wb3jo : ℕ := wb3cw * 1575 * 1520 * 1600 * 1635 * 1595 * 1645
def wb3h2 : ℕ := wb3cw * 1575 * 1520 * 1600 * 1575
def wb3n7 : ℕ := wb3h2 * 1560 * 1590 * 1605 * 1635 * 1650
def wb3n6 : ℕ := wb3h2 * 1560 * 1590 * 1605 * 1635 * 1640
def wb3v7 : ℕ := wb3n6 * 1745 * 1610 * 1710 * 1685 * 1735
def wb43g : ℕ := wb3v7 * 1725 * 1765 * 1755 * 1795
def wb45p : ℕ := wb43g * 1765
def wb47v : ℕ := wb45p * 1680
def wb3yu : ℕ := wb3v7 * 1725 * 1715
def wb47r : ℕ := wb3yu * 1660 * 1765 * 1725 * 1750
def wb4ff : ℕ := wb47r * 1775 * 1755 * 1795 * 1780
def wb4l2 : ℕ := wb4ff * 1870 * 1755 * 1790 * 1860
def wb4nd : ℕ := wb4l2 * 1805 * 1795
def wb4p9 : ℕ := wb4nd * 1835 * 1940
def wb4p8 : ℕ := wb4nd * 1835 * 1895
def wb4s7 : ℕ := wb4p8 * 1880 * 1900 * 1875 * 1880
def wb4fd : ℕ := wb47r * 1775 * 1755 * 1740 * 1820
def wb4dp : ℕ := wb47r * 1775 * 1755 * 1685
def wb4gq : ℕ := wb4dp * 1825 * 1755
def wb4i3 : ℕ := wb4gq * 1800
def wb4nb : ℕ := wb4i3 * 1690 * 1835 * 1885 * 1890
def wb4m9 : ℕ := wb4i3 * 1690 * 1835 * 1830
def wb4r2 : ℕ := wb4m9 * 1840 * 1860 * 1845 * 1875 * 1955
def wb4tf : ℕ := wb4r2 * 1945 * 1915 * 1875 * 1930
def wb4v3 : ℕ := wb4tf * 1905 * 1980 * 1965
def wb4wa : ℕ := wb4v3 * 1850 * 1905
def wb4z0 : ℕ := wb4wa * 1950 * 1890 * 2005 * 2010 * 2005
def wb50f : ℕ := wb4z0 * 1985 * 1955 * 1960 * 2055
def wb510 : ℕ := wb50f * 1970 * 2105
def wb50l : ℕ := wb4z0 * 1985 * 1955 * 1960 * 2000 * 2035
def wb50w : ℕ := wb4z0 * 1985 * 1955 * 1960 * 2000 * 2000 * 2075
def wb4w9 : ℕ := wb4v3 * 1850 * 1895
def wb4yy : ℕ := wb4w9 * 2010 * 1980 * 1995 * 1930 * 1960
def wb4wx : ℕ := wb4w9 * 1975
def wb4uh : ℕ := wb4tf * 1905 * 1895
def wb4vl : ℕ := wb4uh * 1950 * 1885
def wb4jf : ℕ := wb4gq * 1775 * 1845
def wb4je : ℕ := wb4gq * 1775 * 1840
def wb4kr : ℕ := wb4je * 1880
def wb4n6 : ℕ := wb4kr * 1775 * 1760
def wb4kq : ℕ := wb4je * 1835
def wb4q0 : ℕ := wb4kq * 1730 * 1820 * 1880 * 1950 * 1770
def wb4ov : ℕ := wb4je * 1750 * 1800 * 1910 * 1835 * 1845
def wb4py : ℕ := wb4ov * 1865
def wb4u0 : ℕ := wb4py * 1850 * 1940 * 1905 * 1955 * 1930 * 1920
def wb4ux : ℕ := wb4u0 * 1975 * 1965
def wb4w1 : ℕ := wb4ux * 1975 * 1890
def wb4vi : ℕ := wb4ux * 1965
def wb4xh : ℕ := wb4vi * 1990 * 1930 * 2025
def wb4ut : ℕ := wb4u0 * 1975 * 1880
def wb4vc : ℕ := wb4ut * 1930
def wb4wj : ℕ := wb4vc * 1985 * 1965
def wb4wh : ℕ := wb4vc * 1960 * 1990
def wb4yb : ℕ := wb4wh * 1970 * 2025 * 1985
def wb4z5 : ℕ := wb4wh * 1970 * 2025 * 1950 * 1970 * 2050
def wb4zh : ℕ := wb4wh * 1970 * 2025 * 1865 * 1940 * 2050 * 2020
def wb514 : ℕ := wb4zh * 2110 * 2080 * 2090 * 2110 * 2135
def wb4ue : ℕ := wb4ov * 1790 * 1885 * 1885 * 1890 * 1965 * 1960 * 1880 * 1925
def wb4yq : ℕ := wb4ue * 1890 * 2020 * 1985 * 1945 * 2020 * 1940 * 1935 * 2120
def wb50h : ℕ := wb4yq * 2035 * 2020 * 1970 * 1975 * 1970
def wb511 : ℕ := wb50h * 1890 * 2025
def wb52c : ℕ := wb511 * 2070 * 2075 * 2125
def wb51d : ℕ := wb511 * 1995
def wb529 : ℕ := wb51d * 2045 * 2080
def wb4uq : ℕ := wb4ov * 1790 * 1885 * 1885 * 1890 * 1965 * 1935 * 1960 * 1815 * 1790
def wb4vs : ℕ := wb4uq * 1915 * 1940
def wb4yo : ℕ := wb4vs * 1940 * 2025 * 1940 * 2020 * 2005
def wb4rw : ℕ := wb4ov * 1790 * 1885 * 1885 * 1870
def wb4kn : ℕ := wb4gq * 1775 * 1810 * 1785
def wb4nx : ℕ := wb4kn * 1840 * 1880 * 1925
def wb4lx : ℕ := wb4kn * 1805
def wb4pq : ℕ := wb4lx * 1930 * 1890 * 1905 * 1835
def wb45l : ℕ := wb3yu * 1660 * 1765 * 1720
def wb3yt : ℕ := wb3v7 * 1725 * 1695
def wb40z : ℕ := wb3yt * 1820
def wb3rs : ℕ := wb3n6 * 1745 * 1610 * 1695
def wb3yr : ℕ := wb3rs * 1685 * 1655 * 1725 * 1790
def wb45f : ℕ := wb3yr * 1720 * 1715 * 1755
def wb47k : ℕ := wb45f * 1665
def wb4f2 : ℕ := wb3yr * 1720 * 1715 * 1745 * 1740 * 1765 * 1760 * 1775 * 1770
def wb31h : ℕ := wb2zy * 1380 * 1390 * 1365
def wb2u0 : ℕ := wb2nw * 1245 * 1210 * 1315 * 1325 * 1350 * 1335 * 1365
def wb24f : ℕ := wb22d * 1045 * 1040 * 1050
def wb29f : ℕ := wb24f * 1075 * 1065 * 1105 * 1065 * 1075 * 1100
def wb2c3 : ℕ := wb29f * 1065 * 1070 * 1060 * 1075
def wb2gb : ℕ := wb2c3 * 1110 * 1185 * 1125 * 1180 * 1145
def wb2k4 : ℕ := wb2gb * 1200 * 1200 * 1165 * 1175
def wb2mw : ℕ := wb2k4 * 1190 * 1245 * 1205
def wb2t5 : ℕ := wb2mw * 1270 * 1300 * 1240 * 1310 * 1360 * 1260 * 1250
def wb2h4 : ℕ := wb2gb * 1145
def wb2is : ℕ := wb2h4 * 1130 * 1150
def wb2do : ℕ := wb2c3 * 1110 * 1150
def wb2am : ℕ := wb29f * 1065 * 1065
def wb1zn : ℕ := wb1xs * 890 * 1025 * 950 * 1005 * 950
def wb170 : ℕ := wbvi * 510 * 535 * 490 * 510 * 520 * 540 * 565
def wb16z : ℕ := wbvi * 510 * 535 * 490 * 510 * 520 * 540 * 535
def wb13l : ℕ := wbql * 480 * 460 * 415 * 430 * 515 * 505 * 500 * 510 * 505 * 540
def wbu9 : ℕ := wbk1 * 355 * 410 * 345 * 420 * 420 * 435 * 395 * 440 * 490 * 445 * 470 * 460 * 490 * 445
def wbjj : ℕ := wbbg * 255 * 290 * 260 * 310 * 305 * 285 * 300 * 285 * 315 * 305 * 305 * 330 * 350 * 360 * 370 * 360 * 310 * 325 * 365 * 355
def wbs6 : ℕ := wbjj * 395 * 375 * 425 * 400 * 435 * 400 * 455 * 495 * 455 * 435 * 465 * 450 * 480
def wc7 : ℕ := 1 * 8
def wcj : ℕ := 1 * 5 * 16
def wcyu : ℕ := wcj * 16 * 16 * 24 * 32 * 32 * 40 * 56 * 48 * 56 * 64 * 80 * 72 * 80 * 96 * 96 * 104 * 136 * 136 * 136 * 152 * 144 * 176 * 176 * 136 * 200 * 160 * 208 * 232 * 224 * 232 * 208 * 248 * 288 * 224 * 272 * 288
def wc1vu : ℕ := wcyu * 312 * 304 * 336 * 280 * 352 * 368 * 352 * 384 * 336 * 384 * 368 * 416 * 440 * 408
def wc345 : ℕ := wc1vu * 456 * 416 * 456 * 488 * 480 * 480 * 528 * 504 * 520 * 584 * 544 * 536 * 576 * 552
def wc28w : ℕ := wc1vu * 456 * 416 * 456 * 488 * 464
def wc50u : ℕ := wc28w * 488 * 512 * 528 * 480 * 552 * 568 * 504 * 576 * 576 * 624 * 592 * 608 * 632 * 592 * 592 * 672 * 592 * 664 * 712 * 768 * 688 * 768 * 784 * 728 * 736 * 776 * 736 * 800 * 832
def wc5vl : ℕ := wc50u * 768 * 864 * 832 * 808 * 792 * 792 * 896 * 888 * 880 * 896 * 928 * 952
def wc61f : ℕ := wc5vl * 1000 * 984 * 960
def wc6p1 : ℕ := wc61f * 992 * 1024 * 1048 * 1024 * 1048 * 1032 * 1096 * 1080 * 1048 * 1072 * 1152
def wc6h6 : ℕ := wc61f * 992 * 1024 * 1048 * 1024 * 1048 * 1032 * 1024
def wc37m : ℕ := wc28w * 488 * 512 * 528 * 480 * 552 * 568 * 504 * 576 * 576 * 576
def wc443 : ℕ := wc37m * 592 * 560 * 624 * 624 * 696 * 656 * 664 * 640
def wc2ty : ℕ := wc28w * 488 * 512 * 528 * 480 * 552 * 536
def wc33t : ℕ := wc2ty * 584 * 576 * 552
def wc47j : ℕ := wc33t * 592 * 568 * 616 * 568 * 624 * 688 * 608 * 632 * 632 * 688
def wc595 : ℕ := wc47j * 744 * 736 * 720 * 760 * 784 * 736 * 792 * 720 * 760 * 792 * 776 * 816 * 728
def wc5xe : ℕ := wc595 * 840 * 912 * 872 * 840 * 896 * 912 * 872 * 896 * 952 * 904
def wc65f : ℕ := wc5xe * 968 * 1000 * 960 * 1024
def wc1 : ℕ := 1 * 2
def wchp : ℕ := wc1 * 8 * 8 * 16 * 24 * 24 * 24 * 40 * 40 * 56 * 64 * 64 * 80 * 80 * 72 * 96 * 96 * 104 * 136 * 104 * 120 * 144 * 136 * 176
def wc7l : ℕ := wc1 * 8 * 8 * 16 * 24 * 24 * 24 * 40 * 40 * 56 * 56 * 64 * 72 * 72 * 80
def wcwo : ℕ := wc7l * 88 * 112 * 120 * 96 * 128 * 136 * 160 * 144 * 168 * 200 * 168 * 168 * 184 * 168 * 176 * 192 * 232 * 232 * 248 * 272 * 232 * 280
def wc2wv : ℕ := wcwo * 232 * 328 * 312 * 288 * 320 * 312 * 312 * 400 * 384 * 416 * 384 * 400 * 392 * 408 * 424 * 432 * 464 * 448 * 448 * 432 * 448 * 464 * 464 * 448 * 536 * 600 * 504
def wctw : ℕ := wc7l * 88 * 112 * 120 * 96 * 128 * 136 * 160 * 144 * 168 * 200 * 168 * 168 * 184 * 168 * 176 * 192 * 232 * 232 * 248 * 264
def wc13y : ℕ := wctw * 280 * 224 * 256 * 272 * 264 * 312
def wc1f6 : ℕ := wctw * 280 * 224 * 256 * 272 * 264 * 280 * 336 * 320 * 336 * 352
def wcan : ℕ := wc7l * 88 * 112 * 112
def wcrm : ℕ := wcan * 96 * 136 * 120 * 120 * 120 * 144 * 144 * 144 * 168 * 184 * 192 * 200 * 200 * 216 * 232
def wczs : ℕ := wcrm * 240 * 224 * 240 * 248 * 208 * 264
def wc1r9 : ℕ := wczs * 272 * 272 * 296 * 320 * 320 * 336 * 328 * 320 * 368 * 392 * 384
def wc13m : ℕ := wczs * 272 * 264
def wc18k : ℕ := wc13m * 312 * 304
def wcql : ℕ := wcan * 96 * 136 * 120 * 120 * 120 * 144 * 144 * 144 * 168 * 184 * 192 * 200 * 200 * 184
def wc1oc : ℕ := wcql * 224 * 232 * 208 * 232 * 296 * 256 * 264 * 304 * 320 * 336 * 296 * 312 * 320 * 352 * 352 * 336 * 408
def wc2ak : ℕ := wc1oc * 360 * 392 * 384 * 432 * 424 * 408 * 472 * 440 * 488
def wc2sw : ℕ := wc1oc * 360 * 392 * 384 * 432 * 424 * 408 * 472 * 440 * 472 * 456 * 456 * 464 * 472 * 512
def wc1qd : ℕ := wc1oc * 344
def wc3e3 : ℕ := wc1qd * 384 * 424 * 416 * 408 * 424 * 432 * 464 * 456 * 488 * 464 * 480 * 568 * 488 * 536 * 576 * 568 * 560 * 592 * 656
def wc1ui : ℕ := wc1qd * 384 * 408
def wc367 : ℕ := wc1ui * 432 * 432 * 376 * 440 * 440 * 504 * 512 * 464 * 448 * 480 * 504 * 496 * 464 * 544 * 536
def wc4li : ℕ := wc367 * 584 * 568 * 520 * 624 * 576 * 592 * 656 * 680 * 632 * 696 * 600 * 648 * 688 * 712
def wc4wu : ℕ := wc4li * 736 * 760 * 656 * 752
def wc58t : ℕ := wc4wu * 744 * 760 * 784 * 792
def wc5az : ℕ := wc4wu * 744 * 760 * 784 * 784 * 816
def wc5z3 : ℕ := wc5az * 800 * 824 * 824 * 872 * 800 * 800 * 928 * 936 * 904 * 1032
def wc74a : ℕ := wc5z3 * 936 * 928 * 968 * 992 * 920 * 1040 * 984 * 1000 * 1024 * 1048 * 1032 * 1048 * 1016 * 1072 * 1104 * 1160 * 1104 * 1152 * 1160 * 1088 * 1184 * 1120
def wc5i1 : ℕ := wc4wu * 744 * 760 * 784 * 784 * 784 * 880 * 768 * 816
def wc5sl : ℕ := wc5i1 * 880 * 816 * 880 * 824
def wc6mg : ℕ := wc5sl * 864 * 896 * 952 * 952 * 888 * 960 * 960 * 944 * 1072 * 928 * 968 * 1024 * 1024 * 1056
def wc6z6 : ℕ := wc6mg * 1008 * 1088 * 1064 * 1120 * 1072 * 1056 * 1160 * 1144
def wc797 : ℕ := wc6z6 * 1144 * 1240 * 1200 * 1160 * 1152 * 1256
def wc78z : ℕ := wc6z6 * 1144 * 1168 * 1080 * 1240 * 1208 * 1160
def wc7en : ℕ := wc78z * 1192 * 1152 * 1344
def wc7pw : ℕ := wc7en * 1200 * 1160 * 1280 * 1264 * 1272 * 1408 * 1368 * 1336 * 1296
def wc6xj : ℕ := wc6mg * 1008 * 1088 * 1064 * 1120 * 1072 * 1056 * 1072
def wc75s : ℕ := wc6xj * 1104 * 1112 * 1176 * 1192 * 1160
def wc7jj : ℕ := wc75s * 1208 * 1256 * 1264 * 1192 * 1192 * 1256 * 1240 * 1344
def wc539 : ℕ := wc4li * 736 * 760 * 656 * 728 * 760 * 792
def wc538 : ℕ := wc4li * 736 * 760 * 656 * 728 * 760 * 728
def wc69q : ℕ := wc538 * 760 * 768 * 824 * 808 * 816 * 784 * 928 * 840 * 896 * 928 * 856 * 920 * 920 * 1000 * 944 * 960 * 1032 * 1000
def wc5uk : ℕ := wc538 * 760 * 768 * 824 * 808 * 816 * 784 * 928 * 792 * 880 * 904 * 936
def wc21h : ℕ := wcql * 224 * 232 * 208 * 232 * 296 * 256 * 264 * 304 * 320 * 336 * 296 * 312 * 320 * 352 * 352 * 336 * 368 * 384 * 400 * 432 * 448 * 416 * 416
def wc2z1 : ℕ := wc21h * 448 * 432 * 456 * 472 * 464 * 472 * 496 * 544 * 504 * 472
def wc49z : ℕ := wc2z1 * 568 * 568 * 592 * 560 * 600 * 600 * 608 * 664 * 592 * 632 * 728 * 640
def wc136 : ℕ := wcql * 224 * 232 * 208 * 232 * 296 * 256 * 264 * 304 * 312
def wcw2 : ℕ := wcql * 224 * 232 * 208 * 232 * 288
def wc1u7 : ℕ := wcw2 * 296 * 240 * 304 * 264 * 304 * 320 * 304 * 336 * 368 * 368 * 384 * 400 * 368 * 384 * 384
def wc210 : ℕ := wc1u7 * 400 * 432 * 464
def wc3de : ℕ := wc210 * 432 * 384 * 496 * 496 * 440 * 512 * 496 * 504 * 552 * 496 * 496 * 608 * 544 * 560
def wc2jm : ℕ := wc210 * 432 * 384 * 496 * 496 * 424 * 504
def wc2uv : ℕ := wc1u7 * 400 * 432 * 440 * 488 * 488 * 448 * 456 * 472 * 496 * 528 * 536 * 520
def wc1y9 : ℕ := wc1u7 * 400 * 368
def wc23j : ℕ := wc1y9 * 408 * 472
def wc4cg : ℕ := wc23j * 400 * 416 * 440 * 480 * 536 * 480 * 528 * 552 * 520 * 560 * 584 * 584 * 592 * 552 * 648 * 584 * 560 * 576 * 688 * 624 * 704 * 632
def wc5f2 : ℕ := wc4cg * 664 * 632 * 672 * 736 * 768 * 752 * 672 * 792 * 776 * 824 * 760 * 824 * 808 * 864
def wc55k : ℕ := wc4cg * 664 * 632 * 672 * 736 * 768 * 752 * 672 * 768 * 840 * 752
def wc584 : ℕ := wc55k * 776
def wc5mk : ℕ := wc584 * 832 * 808 * 824 * 816 * 872 * 880
def wc6bn : ℕ := wc5mk * 872 * 896 * 880 * 944 * 896 * 944 * 944 * 960 * 992 * 992 * 1072
def wc6ps : ℕ := wc6bn * 992 * 992 * 1056 * 1072 * 1056 * 1112 * 1128
def wc6w0 : ℕ := wc6ps * 1088 * 1056 * 1168 * 1080
def wc75q : ℕ := wc6w0 * 1120 * 1216 * 1320 * 1192 * 1216 * 1224
def wc75n : ℕ := wc6w0 * 1120 * 1216 * 1320 * 1192 * 1160 * 1216
def wc7bw : ℕ := wc6w0 * 1120 * 1216 * 1320 * 1192 * 1160 * 1192 * 1128 * 1160 * 1288 * 1280
def wc7hl : ℕ := wc7bw * 1312 * 1344 * 1368
def wc7fo : ℕ := wc7bw * 1312 * 1216
def wc71r : ℕ := wc6bn * 992 * 992 * 1056 * 1072 * 1056 * 1112 * 1080 * 1144 * 1128 * 1136 * 1144 * 1064 * 1048 * 1224 * 1184
def wc78e : ℕ := wc71r * 1224 * 1184 * 1160 * 1296
def wc73h : ℕ := wc71r * 1200
def wc7be : ℕ := wc73h * 1120 * 1200 * 1256 * 1144 * 1256
def wc7q6 : ℕ := wc7be * 1240 * 1224 * 1296 * 1304 * 1344 * 1312 * 1360 * 1344 * 1336 * 1432 * 1392
def wc7t8 : ℕ := wc7q6 * 1384 * 1408 * 1480 * 1424
def wc6vo : ℕ := wc5mk * 872 * 896 * 880 * 944 * 896 * 944 * 944 * 960 * 992 * 992 * 960 * 1072 * 1024 * 1064 * 1064 * 1048 * 1040 * 1136 * 1112 * 1112 * 1072 * 1136
def wc71n : ℕ := wc6vo * 1128 * 1152 * 1160 * 1224
def wc7m6 : ℕ := wc71n * 1152 * 1200 * 1256 * 1296 * 1208 * 1256 * 1208 * 1264 * 1264 * 1320 * 1360 * 1344 * 1320
def wc7qs : ℕ := wc7m6 * 1400 * 1352 * 1376 * 1464 * 1416
def wc7vk : ℕ := wc7qs * 1408 * 1352 * 1496 * 1408 * 1464 * 1488 * 1504 * 1464 * 1552
def wc7w9 : ℕ := wc7vk * 1504 * 1528
def wc7zn : ℕ := wc7w9 * 1600 * 1528 * 1544 * 1664 * 1488 * 1568 * 1624 * 1656 * 1712 * 1712 * 1736 * 1680
def wc83q : ℕ := wc7zn * 1744 * 1608 * 1696 * 1760 * 1688 * 1784 * 1800 * 1816
def wc824 : ℕ := wc7zn * 1744 * 1608 * 1696 * 1760 * 1664
def wc7yf : ℕ := wc7w9 * 1600 * 1528 * 1544 * 1664 * 1488 * 1568 * 1624 * 1656 * 1656
def wc7y3 : ℕ := wc7w9 * 1600 * 1528 * 1544 * 1664 * 1488 * 1568 * 1592
def wc7zz : ℕ := wc7y3 * 1760 * 1664 * 1632 * 1728 * 1720 * 1776
def wc7z1 : ℕ := wc7y3 * 1760 * 1664 * 1632 * 1656
def wc80v : ℕ := wc7z1 * 1704 * 1736 * 1760 * 1672
def wc80c : ℕ := wc7z1 * 1704 * 1736 * 1648
def wc7y6 : ℕ := wc7w9 * 1600 * 1528 * 1544 * 1664 * 1488 * 1568 * 1568 * 1560
def wc64d : ℕ := wc5mk * 872 * 896 * 880 * 944 * 896 * 944 * 944 * 936
def wc5ci : ℕ := wc55k * 760 * 792 * 832
def wc5m7 : ℕ := wc5ci * 832 * 856 * 816 * 864
def wc6be : ℕ := wc5m7 * 872 * 912 * 848 * 896 * 928 * 928 * 944 * 960 * 904 * 1000 * 944
def wc6vh : ℕ := wc6be * 1072 * 1000 * 968 * 952 * 1040 * 1080 * 1048 * 1104 * 1088 * 1024 * 1184
def wc6nk : ℕ := wc6be * 1072 * 1000 * 968 * 952 * 1040 * 1000
def wc74h : ℕ := wc6nk * 1040 * 1088 * 1096 * 1104 * 1112 * 1160 * 1120 * 1240 * 1216 * 1176 * 1152
def wc6dt : ℕ := wc5m7 * 872 * 912 * 848 * 896 * 928 * 928 * 944 * 960 * 904 * 1000 * 936 * 1008
def wc5tl : ℕ := wc55k * 760 * 792 * 768 * 816 * 832 * 832 * 832 * 864 * 848 * 920
def wc2fp : ℕ := wc23j * 400 * 416 * 440 * 464
def wc3xl : ℕ := wc2fp * 512 * 488 * 536 * 576 * 536 * 536 * 552 * 560 * 600 * 552 * 648 * 680 * 664 * 600
def wc4c6 : ℕ := wc3xl * 624 * 656 * 624 * 712
def wc2c8 : ℕ := wc1y9 * 408 * 448 * 488 * 480 * 456
def wc3p8 : ℕ := wc2c8 * 472 * 504 * 480 * 536 * 512 * 552 * 552 * 552 * 544 * 608 * 528 * 600 * 640
def wc2fn : ℕ := wc1y9 * 408 * 448 * 488 * 480 * 440 * 496
def wc2uh : ℕ := wc2fn * 464 * 496 * 536 * 496
def wc3p4 : ℕ := wc2uh * 536 * 600 * 560 * 592 * 616 * 616 * 592 * 624
def wc4vp : ℕ := wc3p4 * 672 * 648 * 640 * 592 * 704 * 680 * 688 * 688 * 728 * 704 * 672 * 760 * 696
def wc40p : ℕ := wc2uh * 536 * 600 * 560 * 592 * 616 * 616 * 592 * 616 * 632 * 680 * 656
def wc4mm : ℕ := wc40p * 704 * 744 * 688 * 712 * 656 * 696 * 728
def wc4pg : ℕ := wc4mm * 768
def wc5c4 : ℕ := wc4pg * 688 * 752 * 792 * 768 * 872 * 800 * 856 * 856
def wc5lp : ℕ := wc5c4 * 856 * 856 * 872 * 864
def wc61l : ℕ := wc5lp * 872 * 968 * 920 * 888 * 976 * 984 * 936
def wc4pf : ℕ := wc4mm * 744
def wcpl : ℕ := wcan * 96 * 136 * 120 * 120 * 120 * 144 * 144 * 144 * 168 * 184 * 192 * 200 * 176
def wdi : ℕ := 1 * 7 * 6
def wd8s : ℕ := wdi * 18 * 18 * 27 * 27 * 36 * 45 * 45 * 81 * 45 * 72 * 72 * 99 * 108
def wd182 : ℕ := wd8s * 108 * 99 * 126 * 135 * 153 * 189 * 135 * 162 * 180 * 216 * 207 * 171 * 243 * 198 * 225 * 225 * 225 * 234 * 234 * 252 * 279 * 297 * 333 * 306 * 279 * 270 * 315 * 360 * 378 * 360 * 369 * 405 * 414 * 360 * 414 * 351 * 432 * 396 * 396 * 486
def wd1gk : ℕ := wd182 * 522 * 405 * 486 * 450 * 450 * 495 * 531 * 531 * 513 * 549 * 558 * 558 * 531
def wd1cc : ℕ := wd182 * 522 * 405 * 486 * 450 * 450 * 477
def wd1nn : ℕ := wd1cc * 540 * 540 * 522 * 603 * 567 * 522 * 522 * 621 * 549 * 612 * 585 * 648 * 684 * 684 * 684 * 666 * 729 * 684
def wd1u3 : ℕ := wd1nn * 774 * 684 * 801 * 774 * 774 * 846
def wd1zs : ℕ := wd1nn * 774 * 684 * 801 * 774 * 774 * 747 * 783 * 819 * 855 * 864 * 837
def wd2fy : ℕ := wd1zs * 972 * 891 * 855 * 972 * 891 * 918 * 882 * 981 * 1044 * 963 * 936 * 1026 * 1080 * 1098 * 1053 * 1026 * 1017 * 1107 * 1053 * 1134
def wd329 : ℕ := wd2fy * 1125 * 1170 * 1080 * 1080 * 1062 * 1170 * 1215 * 1143 * 1125 * 1170 * 1179 * 1179 * 1278 * 1269 * 1242 * 1206 * 1359
def wd2gj : ℕ := wd1zs * 972 * 891 * 855 * 972 * 891 * 918 * 882 * 981 * 1044 * 963 * 936 * 1026 * 1080 * 1098 * 1053 * 1026 * 1017 * 1107 * 1053 * 1125 * 1035
def wd2zl : ℕ := wd2gj * 1116 * 1134 * 1161 * 1161 * 1170 * 1278 * 1251 * 1170 * 1278 * 1278 * 1278 * 1287 * 1278 * 1296
def wd1bp : ℕ := wd182 * 522 * 405 * 477 * 459 * 549
def wd1pu : ℕ := wd1bp * 558 * 549 * 603 * 522 * 531 * 603 * 594 * 594 * 639 * 657 * 648 * 702 * 648 * 639 * 648 * 747 * 720 * 675 * 693 * 819 * 783 * 747
def wd1km : ℕ := wd1bp * 558 * 549 * 603 * 522 * 531 * 603 * 594 * 594 * 639 * 657 * 648 * 621 * 675 * 639 * 657
def wd1nf : ℕ := wd1km * 729 * 702 * 747 * 729
def wd1ol : ℕ := wd1km * 729 * 702 * 747 * 675 * 747 * 702
def wd25l : ℕ := wd1ol * 837 * 810 * 810 * 792 * 756 * 792 * 864 * 909 * 828 * 963 * 909 * 864 * 927 * 945 * 855
def wd2an : ℕ := wd25l * 927 * 882 * 1035 * 990 * 1044
def wd2vc : ℕ := wd2an * 1080 * 1098 * 1071 * 1026 * 990 * 1089 * 1134 * 1080 * 1116 * 1206 * 1197 * 1161 * 1125 * 1044 * 1116 * 1188 * 1215 * 1125 * 1161 * 1287 * 1305
def wd1hc : ℕ := wd1bp * 558 * 549 * 603 * 522 * 531 * 603 * 594 * 594 * 585 * 648
def wd1p4 : ℕ := wd1hc * 648 * 657 * 621 * 657 * 702 * 702 * 720 * 729 * 729 * 819 * 783 * 801
def wd1vr : ℕ := wd1p4 * 837 * 801 * 828 * 864 * 900
def wd1zd : ℕ := wd1vr * 891 * 819 * 873
def wd277 : ℕ := wd1p4 * 837 * 801 * 828 * 864 * 783 * 909 * 846 * 918 * 882 * 927 * 972 * 900 * 981 * 936 * 981 * 1017
def wd2br : ℕ := wd277 * 1035 * 1026 * 1008 * 1089 * 1053
def wd2jc : ℕ := wd2br * 1017 * 1017 * 1098 * 1071 * 1125 * 1053 * 1053 * 1161 * 1125 * 1161 * 1134
def wd2e8 : ℕ := wd277 * 1035 * 1026 * 1008 * 1026 * 1080 * 1143 * 981 * 1089 * 1098
def wd2se : ℕ := wd2e8 * 1107 * 1152 * 1170 * 1179 * 1188 * 1179 * 1161 * 1242 * 1260 * 1197 * 1206 * 1305 * 1197
def wd2f2 : ℕ := wd2e8 * 1107 * 1116
def wd2fl : ℕ := wd2f2 * 1179
def wd2kg : ℕ := wd2fl * 1197 * 1251 * 1161 * 1206 * 1242
def wd2ph : ℕ := wd2kg * 1161 * 1251 * 1332
def wd2nw : ℕ := wd2kg * 1161 * 1179
def wd2hx : ℕ := wd277 * 1035 * 1026 * 1008 * 1026 * 1080 * 1098 * 1071 * 1197 * 1098 * 1152 * 1152 * 1089 * 1134 * 1179 * 1161
def wd2p3 : ℕ := wd2hx * 1197 * 1179 * 1170 * 1179 * 1170
def wd30a : ℕ := wd2p3 * 1305 * 1269 * 1278 * 1305 * 1161 * 1296 * 1341 * 1332
def wd31e : ℕ := wd30a * 1323
def wd3dz : ℕ := wd31e * 1323 * 1440 * 1386 * 1440 * 1314 * 1485 * 1386 * 1485 * 1458 * 1431 * 1440 * 1512 * 1368 * 1611 * 1548 * 1674 * 1683 * 1620
def wd3ht : ℕ := wd3dz * 1593 * 1665 * 1593 * 1638 * 1719
def wd3jk : ℕ := wd3ht * 1611 * 1755
def wd3ov : ℕ := wd3jk * 1656 * 1728 * 1710 * 1764 * 1728 * 1809 * 1845
def wd3vs : ℕ := wd3ov * 1737 * 1737 * 1800 * 1800 * 1881 * 1809 * 1989
def wd3wu : ℕ := wd3ov * 1737 * 1737 * 1800 * 1800 * 1881 * 1809 * 1827 * 1917
def wd42c : ℕ := wd3wu * 2034 * 1863 * 2025 * 1980 * 1908
def wd4b5 : ℕ := wd42c * 1881 * 2007 * 1944 * 1980 * 2043 * 2079
def wd3bl : ℕ := wd31e * 1323 * 1440 * 1386 * 1440 * 1314 * 1485 * 1386 * 1485 * 1458 * 1431 * 1440 * 1512 * 1368 * 1494
def wd3c7 : ℕ := wd3bl * 1593
def wd3cq : ℕ := wd3c7 * 1566
def wd3fh : ℕ := wd3cq * 1647 * 1557 * 1674 * 1701
def wd3m7 : ℕ := wd3fh * 1665 * 1683 * 1638 * 1656 * 1611 * 1701 * 1764 * 1845 * 1737
def wd3op : ℕ := wd3m7 * 1728 * 1836 * 1782
def wd3vn : ℕ := wd3op * 1854 * 1800 * 1809 * 1791 * 1926 * 1773 * 1845
def wd40s : ℕ := wd3vn * 1872 * 1836 * 2025 * 1908 * 1908
def wd4av : ℕ := wd40s * 1917 * 1926 * 1962 * 1980 * 1908 * 1926 * 2007
def wd4ek : ℕ := wd4av * 2016 * 2106 * 2097
def wd4n2 : ℕ := wd4ek * 2115 * 2196 * 2079 * 2160 * 2142 * 2205 * 2196 * 2277 * 2259 * 2295 * 2196 * 2286
def wd4j6 : ℕ := wd4av * 2016 * 2016 * 2061 * 2097 * 2151 * 2259 * 2133 * 2259
def wd4g3 : ℕ := wd4av * 2016 * 2016 * 2061 * 2097 * 2070
def wd4id : ℕ := wd4g3 * 2088 * 2169
def wd4k3 : ℕ := wd4g3 * 2088 * 2079 * 2070 * 2097 * 2160
def wd4nk : ℕ := wd4k3 * 2295 * 2169 * 2331 * 2187 * 2322 * 2313
def wd4p9 : ℕ := wd4nk * 2268 * 2412 * 2322 * 2214
def wd4qd : ℕ := wd4p9 * 2304 * 2376
def wd4oi : ℕ := wd4nk * 2268 * 2358
def wd4to : ℕ := wd4oi * 2403 * 2385 * 2340 * 2340 * 2322 * 2286 * 2403 * 2421 * 2457 * 2502
def wd4zr : ℕ := wd4to * 2547 * 2394 * 2502 * 2430 * 2475 * 2484
def wd53g : ℕ := wd4zr * 2412 * 2529 * 2502
def wd58y : ℕ := wd53g * 2502 * 2700 * 2502 * 2592 * 2754 * 2520
def wd4sy : ℕ := wd4oi * 2403 * 2385 * 2340 * 2340 * 2322 * 2286 * 2403 * 2421 * 2304
def wd4tm : ℕ := wd4sy * 2493
def wd4vm : ℕ := wd4sy * 2448 * 2448 * 2457
def wd4yl : ℕ := wd4vm * 2466 * 2529 * 2529
def wd55r : ℕ := wd4yl * 2484 * 2475 * 2439 * 2457 * 2691 * 2628
def wd59v : ℕ := wd55r * 2700 * 2664 * 2520 * 2673 * 2691
def wd5cw : ℕ := wd59v * 2736 * 2646 * 2835
def wd5h0 : ℕ := wd5cw * 2745 * 2673 * 2781 * 2709 * 2826
def wd5ek : ℕ := wd5cw * 2745 * 2655
def wd58t : ℕ := wd55r * 2700 * 2664 * 2520 * 2502
def wd5cq : ℕ := wd58t * 2673 * 2700 * 2727 * 2673
def wd5fa : ℕ := wd5cq * 2628 * 2736 * 2646
def wd5gs : ℕ := wd5fa * 2745 * 2736
def wd5nv : ℕ := wd5gs * 3042 * 2862 * 2808 * 2835 * 2880
def wd5rs : ℕ := wd5nv * 2925 * 2862
def wd5z6 : ℕ := wd5rs * 2961 * 2862 * 2817 * 2934
def wd5gr : ℕ := wd5fa * 2745 * 2601
def wd5ho : ℕ := wd5gr * 2916
def wd5lu : ℕ := wd5gr * 2718 * 2880 * 2844 * 2808
def wd4zk : ℕ := wd4vm * 2466 * 2529 * 2457 * 2412
def wd5bo : ℕ := wd4zk * 2529 * 2430 * 2547 * 2637 * 2430 * 2646 * 2547 * 2583 * 2655 * 2691 * 2691 * 2745
def wd5di : ℕ := wd5bo * 2682 * 2727
def wd4rb : ℕ := wd4oi * 2403 * 2385 * 2340 * 2295 * 2466 * 2457
def wd4s7 : ℕ := wd4rb * 2376 * 2403
def wd4st : ℕ := wd4s7 * 2475
def wd4ot : ℕ := wd4nk * 2268 * 2331 * 2160
def wd4s5 : ℕ := wd4ot * 2295 * 2349 * 2277 * 2430 * 2403 * 2286 * 2403
def wd4sm : ℕ := wd4s5 * 2448
def wd4sk : ℕ := wd4ot * 2295 * 2349 * 2277 * 2430 * 2403 * 2286 * 2376 * 2376
def wd4zg : ℕ := wd4sk * 2466 * 2448 * 2412 * 2439 * 2403 * 2565 * 2610
def wd50i : ℕ := wd4zg * 2655
def wd43n : ℕ := wd3vn * 1872 * 1836 * 2025 * 1908 * 1890 * 1971 * 1980
def wd3ej : ℕ := wd3cq * 1584 * 1593 * 1530
def wd3d7 : ℕ := wd3cq * 1557
def wd3hg : ℕ := wd3d7 * 1593 * 1593 * 1746 * 1692 * 1674 * 1638
def wd3lb : ℕ := wd3hg * 1665 * 1710 * 1719 * 1710 * 1800
def wd3qm : ℕ := wd3lb * 1755 * 1629 * 1719 * 1701 * 1917 * 1890
def wd3rm : ℕ := wd3qm * 1746
def wd3wd : ℕ := wd3lb * 1755 * 1629 * 1719 * 1701 * 1917 * 1719 * 1836 * 1998 * 1746 * 1908 * 1854 * 1989
def wd3ri : ℕ := wd3lb * 1755 * 1629 * 1719 * 1701 * 1917 * 1719 * 1809
def wd3ne : ℕ := wd3hg * 1665 * 1710 * 1719 * 1710 * 1773 * 1746 * 1836 * 1809
def wd3xa : ℕ := wd3ne * 1746 * 1773 * 1845 * 1827 * 1899 * 1809 * 1890 * 1908 * 1890 * 1935
def wd43e : ℕ := wd3xa * 1872 * 1917 * 1971 * 1962 * 1944
def wd3x9 : ℕ := wd3ne * 1746 * 1773 * 1845 * 1827 * 1899 * 1809 * 1890 * 1908 * 1890 * 1926
def wd41q : ℕ := wd3x9 * 1845 * 1935 * 1890 * 2115
def wd4eb : ℕ := wd41q * 1953 * 1962 * 1998 * 1926 * 2115 * 1926 * 2016 * 2097 * 2133
def wd4i3 : ℕ := wd4eb * 2124 * 2160 * 2097 * 2061
def wd4kp : ℕ := wd4i3 * 2124 * 2124 * 2187 * 2241
def wd4c4 : ℕ := wd41q * 1953 * 1962 * 1998 * 1926 * 2115 * 1926 * 1998
def wd41p : ℕ := wd3x9 * 1845 * 1935 * 1890 * 1899
def wd461 : ℕ := wd41p * 1917 * 2061 * 1971
def wd48p : ℕ := wd3x9 * 1845 * 1935 * 1890 * 1890 * 2016 * 1908 * 2070 * 2016 * 1881
def wd3qe : ℕ := wd3ne * 1746 * 1773 * 1809
def wd3pb : ℕ := wd3hg * 1665 * 1710 * 1719 * 1710 * 1773 * 1746 * 1836 * 1782 * 1773 * 1782
def wd3v2 : ℕ := wd3pb * 1656 * 1908 * 1854 * 1809 * 1917 * 1872
def wd3y3 : ℕ := wd3v2 * 1989 * 1809 * 1971
def wd44i : ℕ := wd3y3 * 1998 * 1935 * 2016 * 1980 * 1989
def wd49y : ℕ := wd44i * 2052 * 1926 * 2133 * 2025
def wd3v0 : ℕ := wd3pb * 1656 * 1908 * 1854 * 1809 * 1917 * 1800
def wd48g : ℕ := wd3v0 * 1917 * 1908 * 2061 * 1809 * 1854 * 2088 * 2115 * 1989 * 1953 * 2061 * 2178
def wd4hp : ℕ := wd48g * 2025 * 2097 * 2034 * 2061 * 2106 * 2061 * 2079 * 2115
def wd4l9 : ℕ := wd4hp * 2178 * 2178 * 2205 * 2214 * 2187
def wd4o0 : ℕ := wd4l9 * 2259 * 2268 * 2331 * 2349 * 2196
def wd4qn : ℕ := wd4o0 * 2169 * 2268 * 2367 * 2295 * 2331 * 2349
def wd4t7 : ℕ := wd4qn * 2349 * 2367 * 2430 * 2430 * 2484
def wd4xg : ℕ := wd4t7 * 2394 * 2583 * 2286 * 2511
def wd51q : ℕ := wd4xg * 2556 * 2529 * 2610 * 2574
def wd50a : ℕ := wd4xg * 2556 * 2529 * 2457
def wd4ye : ℕ := wd4t7 * 2394 * 2583 * 2286 * 2457 * 2565
def wd4ux : ℕ := wd4t7 * 2394 * 2556
def wd4w0 : ℕ := wd4t7 * 2394 * 2448 * 2376
def wd4y7 : ℕ := wd4w0 * 2448 * 2493
def wd52m : ℕ := wd4y7 * 2556 * 2538 * 2583 * 2565
def wd557 : ℕ := wd52m * 2646 * 2673
def wd5ak : ℕ := wd557 * 2736 * 2538 * 2853 * 2664 * 2583 * 2790
def wd5df : ℕ := wd5ak * 2565 * 2673 * 2781
def wd5nl : ℕ := wd5df * 2682 * 2700 * 2772 * 2862 * 2763 * 2808 * 2916 * 3033 * 2799
def wd5iq : ℕ := wd5df * 2682 * 2700 * 2772 * 2862 * 2763 * 2763
def wd5fu : ℕ := wd5df * 2682 * 2700 * 2691
def wd5k4 : ℕ := wd5fu * 2736 * 2808 * 2808 * 2781
def wd5ng : ℕ := wd5k4 * 2772 * 2844
def wd5x2 : ℕ := wd5ng * 2817 * 3006 * 2943 * 3006 * 2988
def wd63m : ℕ := wd5x2 * 2952 * 2853 * 2889
def wd6bk : ℕ := wd63m * 2916 * 2997 * 2988
def wd6r6 : ℕ := wd6bk * 3042 * 3114 * 3060 * 3132 * 3240
def wd76e : ℕ := wd6r6 * 3105 * 3141 * 3141 * 3096 * 3258 * 3123 * 3213
def wd6hk : ℕ := wd6bk * 2853 * 3006
def wd6hi : ℕ := wd6bk * 2853 * 2943
def wd5e8 : ℕ := wd5ak * 2565 * 2673 * 2736 * 2853
def wd5ft : ℕ := wd5e8 * 2835 * 2754
def wd5jz : ℕ := wd5ft * 2763 * 2880 * 2772 * 2907
def wd5rd : ℕ := wd5jz * 2934 * 3087 * 2871 * 2988
def wd5yw : ℕ := wd5rd * 2880 * 2916 * 3015 * 2916
def wd5hh : ℕ := wd5ft * 2763 * 2835
def wd5lk : ℕ := wd5hh * 2970 * 2772 * 2943
def wd5ju : ℕ := wd5hh * 2970 * 2619
def wd5lg : ℕ := wd5ju * 2943
def wd5t2 : ℕ := wd5lg * 2907 * 2889 * 2898 * 2808
def wd5r6 : ℕ := wd5ju * 2871 * 2871 * 2925 * 2862
def wd5wq : ℕ := wd5r6 * 2907 * 2817 * 2943
def wd5n1 : ℕ := wd5ju * 2871 * 2844
def wd5sy : ℕ := wd5n1 * 2898 * 2826 * 2943
def wd5wm : ℕ := wd5sy * 2880 * 2934
def wd5yh : ℕ := wd5wm * 2961
def wd638 : ℕ := wd5yh * 2970 * 2988
def wd6ei : ℕ := wd638 * 3096 * 2880 * 3006 * 2997
def wd6nw : ℕ := wd6ei * 3087 * 2988 * 3141
def wd6u8 : ℕ := wd6ei * 3078 * 3051 * 3033 * 2934 * 3240
def wd750 : ℕ := wd6u8 * 3096 * 3123 * 3186 * 3276 * 3231
def wd78p : ℕ := wd750 * 3240 * 3249 * 3222
def wd7e5 : ℕ := wd78p * 3231 * 3258 * 3258 * 3339 * 3402
def wd7f5 : ℕ := wd7e5 * 3303
def wd7f3 : ℕ := wd78p * 3231 * 3258 * 3258 * 3339 * 3330 * 3321
def wd7hh : ℕ := wd7f3 * 3348 * 3429
def wd7ko : ℕ := wd7hh * 3330 * 3609
def wd7nu : ℕ := wd7ko * 3438 * 3357
def wd7rp : ℕ := wd7nu * 3501 * 3510
def wd7ns : ℕ := wd7hh * 3330 * 3447 * 3366 * 3519
def wd7v4 : ℕ := wd7ns * 3366 * 3411 * 3429 * 3663
def wd80z : ℕ := wd7v4 * 3573 * 3609 * 3564 * 3555
def wd83x : ℕ := wd80z * 3492 * 3573
def wd8c3 : ℕ := wd83x * 3780 * 3483 * 3609 * 3726
def wd8jh : ℕ := wd8c3 * 3744 * 3564 * 3789
def wd8pb : ℕ := wd8c3 * 3744 * 3564 * 3609 * 3717 * 3762 * 3762
def wd8rx : ℕ := wd8pb * 3834 * 3870
def wd8us : ℕ := wd8rx * 3843 * 3762
def wd8ze : ℕ := wd8us * 3672 * 3915 * 3690
def wd94u : ℕ := wd8ze * 3798 * 3825 * 3906
def wd8xu : ℕ := wd8us * 3672 * 3798
def wd913 : ℕ := wd8xu * 3915 * 3879
def wd90z : ℕ := wd8xu * 3915 * 3726
def wd96a : ℕ := wd90z * 3870 * 3888 * 3843
def wd7iy : ℕ := wd7f3 * 3348 * 3249 * 3411
def wd77i : ℕ := wd6u8 * 3096 * 3123 * 3186 * 3204 * 3204 * 3141 * 3168
def wd65p : ℕ := wd638 * 2979
def wd65o : ℕ := wd638 * 2871
def wd6h9 : ℕ := wd65o * 3123 * 3006 * 2952 * 2988
def wd65n : ℕ := wd638 * 2862
def wd68e : ℕ := wd5yh * 2934 * 3024 * 2943 * 2988
def wd6qs : ℕ := wd68e * 3096 * 2970 * 3087 * 3096 * 3069 * 3069
def wd60r : ℕ := wd5yh * 2898
def wd6h4 : ℕ := wd60r * 3015 * 3114 * 3033 * 2889 * 2943 * 2934
def wd6k9 : ℕ := wd6h4 * 3033
def wd6ql : ℕ := wd6k9 * 3078 * 3078
def wd68c : ℕ := wd60r * 3015 * 2997 * 3024
def wd6b4 : ℕ := wd68c * 2961
def wd6k2 : ℕ := wd6b4 * 2916 * 3051 * 3006
def wd6wu : ℕ := wd6k2 * 3042 * 3024 * 3033 * 3141
def wd77g : ℕ := wd6wu * 3231 * 3168 * 3042 * 3177 * 3168 * 3312
def wd7am : ℕ := wd77g * 3276 * 3240 * 3186
def wd7g2 : ℕ := wd7am * 3357 * 3384 * 3177 * 3384 * 3231
def wd7cu : ℕ := wd7am * 3357 * 3330
def wd7fz : ℕ := wd7cu * 3231 * 3375 * 3402
def wd7h9 : ℕ := wd7fz * 3411
def wd7is : ℕ := wd7h9 * 3258
def wd7t8 : ℕ := wd7is * 3402 * 3303 * 3501 * 3492 * 3483 * 3555
def wd7kb : ℕ := wd7h9 * 3132 * 3573
def wd7lv : ℕ := wd7h9 * 3132 * 3312 * 3510
def wd7ne : ℕ := wd7lv * 3375
def wd7y6 : ℕ := wd7ne * 3249 * 3285 * 3465 * 3294 * 3321 * 3429
def wd65i : ℕ := wd60r * 3015 * 2889
def wd68a : ℕ := wd65i * 3042
def wd689 : ℕ := wd65i * 3024
def wd6jw : ℕ := wd65i * 2979 * 2934 * 3015 * 3114 * 3240
def wd71i : ℕ := wd6jw * 3015 * 3231 * 3168 * 3087 * 3087 * 3150
def wd6ze : ℕ := wd65i * 2979 * 2934 * 3015 * 3114 * 3159 * 2997 * 3195 * 3195 * 3105 * 3042
def wd65h : ℕ := wd5wm * 2763 * 2979 * 2943 * 2916
def wd5sv : ℕ := wd5n1 * 2898 * 2799 * 2826
def wd5yc : ℕ := wd5sv * 3024 * 2844 * 2988
def wd5yb : ℕ := wd5sv * 3024 * 2844 * 2916
def wd65e : ℕ := wd5yb * 3114 * 2997 * 3078
def wd6aq : ℕ := wd5yb * 3114 * 2997 * 2961 * 3006 * 3078
def wd6tj : ℕ := wd6aq * 3015 * 2952 * 3177 * 3159 * 3123 * 3078
def wd77a : ℕ := wd6tj * 3105 * 3204 * 3231 * 3249 * 3294 * 3339 * 3213
def wd74l : ℕ := wd6tj * 3105 * 3204 * 3231 * 3249 * 3177
def wd7ak : ℕ := wd74l * 3213 * 3213 * 3069 * 3348 * 3330
def wd6q9 : ℕ := wd6aq * 3015 * 2952 * 3177 * 3159 * 3051
def wd630 : ℕ := wd5sv * 3024 * 2844 * 2880 * 2943 * 3024
def wd5n0 : ℕ := wd5ju * 2835 * 2925
def wd5hg : ℕ := wd5ft * 2763 * 2781
def wd5os : ℕ := wd5hg * 2889 * 2826 * 2853 * 2862 * 2790
def wd5js : ℕ := wd5hg * 2889 * 2790
def wd5oq : ℕ := wd5js * 2808 * 2790 * 2862
def wd5uk : ℕ := wd5oq * 2853 * 2934 * 2925
def wd5wc : ℕ := wd5uk * 2934
def wd5y7 : ℕ := wd5wc * 2979
def wd62w : ℕ := wd5y7 * 3087 * 2979
def wd67u : ℕ := wd62w * 2862 * 3114
def wd6ak : ℕ := wd67u * 2970
def wd6dj : ℕ := wd67u * 2925 * 2916
def wd6jj : ℕ := wd6dj * 3177 * 3060
def wd6mp : ℕ := wd6jj * 3078
def wd6q1 : ℕ := wd6jj * 3042 * 3132
def wd6ge : ℕ := wd62w * 2862 * 3015 * 3123 * 3069 * 3051
def wd6mk : ℕ := wd6ge * 3159 * 3060
def wd6gc : ℕ := wd62w * 2862 * 3015 * 3123 * 2934 * 2961
def wd6ag : ℕ := wd62w * 2862 * 3015 * 3006
def wd6ja : ℕ := wd6ag * 2997 * 3042 * 3006
def wd67r : ℕ := wd62w * 2862 * 2997
def wd5y5 : ℕ := wd5wc * 2898
def wd60c : ℕ := wd5y5 * 2997
def wd64w : ℕ := wd5y5 * 2943 * 2961 * 2844
def wd6d9 : ℕ := wd64w * 2961 * 3078 * 3105
def wd6j4 : ℕ := wd6d9 * 3096 * 3024
def wd6sr : ℕ := wd6j4 * 3195 * 2961 * 3078
def wd6yw : ℕ := wd6j4 * 3195 * 2961 * 3006 * 3105 * 3204
def wd75w : ℕ := wd6yw * 3069 * 3114 * 3150 * 3240
def wd79e : ℕ := wd75w * 3213 * 3213 * 3276
def wd5y3 : ℕ := wd5uk * 2772 * 3015
def wd6d4 : ℕ := wd5uk * 2772 * 2880 * 2889 * 2970 * 3150 * 3069 * 3015 * 3042
def wd6m3 : ℕ := wd6d4 * 3132 * 3078 * 3159
def wd6sm : ℕ := wd6m3 * 3132 * 3114
def wd6pf : ℕ := wd6m3 * 2970
def wd6m1 : ℕ := wd6d4 * 3132 * 3078 * 2961
def wd6pc : ℕ := wd6d4 * 2988 * 2997 * 2997 * 3015
def wd75s : ℕ := wd6pc * 3123 * 3159 * 3258 * 3204 * 3123 * 3069 * 3186
def wd79a : ℕ := wd75s * 3069 * 3276 * 3240
def wd7es : ℕ := wd79a * 3150 * 3267 * 3321 * 3393 * 3249
def wd7fw : ℕ := wd7es * 3393
def wd7r4 : ℕ := wd7fw * 3249 * 3177 * 3447 * 3375 * 3411 * 3366 * 3420
def wd7t1 : ℕ := wd7r4 * 3384
def wd80u : ℕ := wd7r4 * 3240 * 3501 * 3474 * 3465 * 3465 * 3636
def wd825 : ℕ := wd80u * 3519
def wd83p : ℕ := wd825 * 3681
def wd878 : ℕ := wd83p * 3564 * 3465
def wd8gz : ℕ := wd878 * 3546 * 3528 * 3609 * 3609
def wd8jd : ℕ := wd8gz * 3708
def wd8ql : ℕ := wd8jd * 3735 * 3672 * 3753 * 3690
def wd8p9 : ℕ := wd8jd * 3735 * 3672 * 3555
def wd8p8 : ℕ := wd8jd * 3735 * 3672 * 3519
def wd8t7 : ℕ := wd8p8 * 3753 * 3843 * 3744
def wd8xk : ℕ := wd8t7 * 3753 * 3861 * 3672
def wd968 : ℕ := wd8xk * 3789 * 3852 * 3879 * 3915 * 3870
def wd97s : ℕ := wd8xk * 3789 * 3852 * 3879 * 3915 * 3789 * 3969
def wd90x : ℕ := wd8xk * 3789 * 3816
def wd8w0 : ℕ := wd8t7 * 3753 * 3798
def wd94j : ℕ := wd8w0 * 3816 * 3564 * 3735 * 3645 * 3870
def wd97o : ℕ := wd94j * 3771 * 3744
def wd9bw : ℕ := wd97o * 3717 * 3780 * 3915
def wd9fh : ℕ := wd9bw * 3969 * 3978 * 3969
def wd9bv : ℕ := wd97o * 3663 * 3897 * 3951
def wd9cu : ℕ := wd94j * 3771 * 3726 * 3987 * 3789 * 3834 * 3888
def wd9dw : ℕ := wd9cu * 3825
def wd963 : ℕ := wd8w0 * 3816 * 3564 * 3735 * 3645 * 3771 * 3852
def wd8xi : ℕ := wd8w0 * 3708
def wd8z9 : ℕ := wd8xi * 3843
def wd8vz : ℕ := wd8t7 * 3753 * 3744
def wd90s : ℕ := wd8vz * 3843 * 3672 * 3906
def wd90r : ℕ := wd8vz * 3843 * 3672 * 3825
def wd97i : ℕ := wd90r * 3771 * 3879 * 3834 * 3969
def wd992 : ℕ := wd90r * 3771 * 3879 * 3834 * 3600 * 3879
def wd9dv : ℕ := wd992 * 3951 * 3978 * 3987 * 3897
def wd8vw : ℕ := wd8p8 * 3753 * 3843 * 3663 * 3618 * 3933
def wd8z4 : ℕ := wd8vw * 3816 * 3753
def wd8vu : ℕ := wd8p8 * 3753 * 3843 * 3663 * 3618 * 3726
def wd8x8 : ℕ := wd8vu * 3825
def wd948 : ℕ := wd8x8 * 3888 * 3798 * 3789 * 3816
def wd9bp : ℕ := wd948 * 3789 * 3780 * 3789 * 3969 * 3996
def wd9f5 : ℕ := wd9bp * 3951 * 4032 * 3987
def wd9ds : ℕ := wd9bp * 3924 * 3924
def wd9hs : ℕ := wd9ds * 3969 * 4005 * 3906
def wd8yw : ℕ := wd8x8 * 3735
def wd92b : ℕ := wd8yw * 3735 * 3798
def wd95r : ℕ := wd92b * 3744 * 3915
def wd95n : ℕ := wd8yw * 3672 * 3870 * 3861 * 3816
def wd9bm : ℕ := wd95n * 3834 * 3888 * 3726 * 3915
def wd9gc : ℕ := wd9bm * 3861 * 3906 * 4014 * 3879
def wd9it : ℕ := wd9gc * 3996 * 4032
def wd9k4 : ℕ := wd9it * 3978
def wd9k3 : ℕ := wd9it * 3798
def wd9l9 : ℕ := wd9k3 * 4158
def wd9gb : ℕ := wd9bm * 3861 * 3906 * 4014 * 3870
def wd9f0 : ℕ := wd9bm * 3861 * 3906 * 3969
def wd9hm : ℕ := wd9f0 * 3969 * 4086
def wd9jy : ℕ := wd9hm * 3960 * 3888
def wd9m7 : ℕ := wd9jy * 4032 * 4095
def wd8yv : ℕ := wd8vu * 3744 * 3789
def wd8p7 : ℕ := wd8gz * 3555 * 3636 * 3654 * 3681
def wd8ro : ℕ := wd8p7 * 3690 * 3672
def wd8x6 : ℕ := wd8ro * 3933 * 3861 * 3780 * 3807
def wd8yr : ℕ := wd8x6 * 3852
def wd8yp : ℕ := wd8ro * 3933 * 3861 * 3663 * 3789 * 3708
def wd922 : ℕ := wd8yp * 3735 * 3915
def wd971 : ℕ := wd922 * 3888 * 3879 * 3744
def wd9bl : ℕ := wd971 * 3834 * 3762 * 3969
def wd9g8 : ℕ := wd9bl * 3897 * 3834 * 3753 * 3978
def wd9cm : ℕ := wd9bl * 3852
def wd9g7 : ℕ := wd9cm * 3762 * 4014 * 4050
def wd8bv : ℕ := wd878 * 3546 * 3492
def wd858 : ℕ := wd825 * 3465 * 3510
def wd8bu : ℕ := wd858 * 3609 * 3708 * 3438
def wd8ee : ℕ := wd8bu * 3753
def wd8gu : ℕ := wd8bu * 3681 * 3681
def wd8ni : ℕ := wd8bu * 3681 * 3582 * 3654 * 3546 * 3528
def wd8rk : ℕ := wd8ni * 3843 * 3717 * 3771
def wd8x3 : ℕ := wd8rk * 3816 * 3654 * 3780 * 3726
def wd93v : ℕ := wd8x3 * 3771 * 3906 * 3897 * 3708
def wd96z : ℕ := wd93v * 3897 * 3870
def wd9bf : ℕ := wd96z * 4023 * 3834 * 3924
def wd9g4 : ℕ := wd9bf * 3798 * 4014 * 3924 * 4095
def wd9hb : ℕ := wd9g4 * 3942
def wd9ku : ℕ := wd9hb * 3969 * 3924 * 3915
def wd9ih : ℕ := wd9bf * 3798 * 4014 * 3924 * 4050 * 3825 * 3960
def wd9jn : ℕ := wd9ih * 3987
def wd9my : ℕ := wd9jn * 3834 * 3960 * 4086
def wd9px : ℕ := wd9my * 3996 * 3996 * 4041
def wd9t4 : ℕ := wd9px * 4140 * 4158 * 4131
def wd9ya : ℕ := wd9t4 * 4113 * 4248 * 3996 * 4293
def wda1j : ℕ := wd9ya * 4104 * 4248 * 4122 * 4257
def wda4r : ℕ := wda1j * 4185 * 4293 * 4203 * 4356 * 4374 * 4266
def wda74 : ℕ := wda4r * 4311 * 4446 * 4446 * 4491 * 4338 * 4572
def wda89 : ℕ := wda74 * 4446 * 4455 * 4410
def wda95 : ℕ := wda89 * 4527 * 4581
def wdaaj : ℕ := wda95 * 4536 * 4671 * 4581
def wdab1 : ℕ := wdaaj * 4761 * 4617
def wdabh : ℕ := wdab1 * 4617
def wdac2 : ℕ := wdabh * 4761
def wdac0 : ℕ := wdabh * 4680
def wdabg : ℕ := wdab1 * 4563
def wdabf : ℕ := wdab1 * 4536
def wdacf : ℕ := wdabf * 4761 * 4608
def wdadd : ℕ := wdacf * 4644 * 4860
def wdado : ℕ := wdacf * 4644 * 4716 * 4743
def wdadn : ℕ := wdacf * 4644 * 4716 * 4671
def wdaea : ℕ := wdadn * 4824 * 4653
def wdag7 : ℕ := wdaea * 4833 * 4779 * 4860 * 4752
def wdael : ℕ := wdaea * 4761
def wdafl : ℕ := wdael * 4860 * 4824
def wdagu : ℕ := wdafl * 4887 * 4797
def wdaj0 : ℕ := wdagu * 4860 * 4779
def wdag5 : ℕ := wdafl * 4752
def wdags : ℕ := wdag5 * 4896
def wdakx : ℕ := wdags * 4842 * 4878 * 4905 * 5085
def wdamw : ℕ := wdakx * 4824 * 4959
def wdaou : ℕ := wdamw * 5121 * 4959
def wdaru : ℕ := wdaou * 5166 * 5157 * 5067
def wdavq : ℕ := wdaru * 5049 * 4986 * 5193
def wdaxx : ℕ := wdavq * 5094 * 5211
def wdb0a : ℕ := wdaxx * 5265 * 5175
def wdaz4 : ℕ := wdaxx * 5121
def wdb07 : ℕ := wdaz4 * 5022
def wdawu : ℕ := wdavq * 4986
def wdauc : ℕ := wdaru * 5049 * 4932
def wdavm : ℕ := wdaru * 4959 * 4941 * 5130
def wdawr : ℕ := wdavm * 5247
def wdaz1 : ℕ := wdawr * 4950 * 5265
def wdb04 : ℕ := wdaz1 * 5121
def wdb2c : ℕ := wdb04 * 5139 * 5004
def wdb47 : ℕ := wdb2c * 5292 * 5157
def wdb02 : ℕ := wdawr * 4950 * 5166 * 5211
def wdb45 : ℕ := wdb02 * 5013 * 5094 * 5283 * 5121
def wdb5y : ℕ := wdb45 * 5112 * 5409
def wdaxs : ℕ := wdavm * 5022 * 4833
def wdazy : ℕ := wdaxs * 5211 * 5004
def wdb38 : ℕ := wdazy * 5139 * 5427 * 5085
def wdb6m : ℕ := wdb38 * 4995 * 5148 * 5184 * 5274
def wdb8r : ℕ := wdb6m * 5328 * 5292 * 5319
def wdb9j : ℕ := wdb6m * 5328 * 5292 * 5283 * 5292
def wdbao : ℕ := wdb9j * 5220 * 5238
def wdb9g : ℕ := wdb6m * 5328 * 5292 * 5283 * 5229
def wdbal : ℕ := wdb9g * 5418 * 5175
def wdb5u : ℕ := wdb38 * 4995 * 5148 * 5175
def wdb7z : ℕ := wdb5u * 5130 * 5247 * 5310
def wdb6k : ℕ := wdb38 * 4995 * 5148 * 5103 * 5184
def wdb8n : ℕ := wdb6k * 5202 * 5364 * 5454
def wdb7w : ℕ := wdb6k * 5202 * 5229
def wdb29 : ℕ := wdazy * 5139 * 5031
def wdars : ℕ := wdaou * 5166 * 5157 * 4797
def wdau8 : ℕ := wdars * 5103 * 4977
def wdaxr : ℕ := wdau8 * 4950 * 5193 * 5157
def wdaxp : ℕ := wdau8 * 4950 * 5193 * 5049
def wdaho : ℕ := wdag5 * 4716 * 4797
def wdahm : ℕ := wdael * 4860 * 4734 * 4842 * 4860 * 4716
def wdaf2 : ℕ := wdaea * 4743 * 4860
def wdago : ℕ := wdaf2 * 4842 * 4707 * 4923
def wdaip : ℕ := wdago * 4887 * 4914
def wdalt : ℕ := wdaip * 4941 * 4752 * 4923
def wdain : ℕ := wdago * 4887 * 4806
def wdajt : ℕ := wdain * 5076
def wdakq : ℕ := wdain * 4833 * 4842
def wdanr : ℕ := wdakq * 4644 * 4869 * 5184
def wdaop : ℕ := wdakq * 4644 * 4869 * 5112 * 4860
def wdau7 : ℕ := wdaop * 4968 * 5022 * 5139 * 5094 * 4905
def wdawl : ℕ := wdau7 * 4923 * 5157
def wdawk : ℕ := wdau7 * 4923 * 5085
def wdb0x : ℕ := wdawk * 5157 * 5166 * 5094 * 5058
def wdaqs : ℕ := wdaop * 4968 * 4986
def wdapu : ℕ := wdaop * 4842
def wdaf1 : ℕ := wdaea * 4743 * 4815
def wdag0 : ℕ := wdaf1 * 4797 * 4842
def wdail : ℕ := wdag0 * 4860 * 4896 * 4779
def wdajr : ℕ := wdail * 4878
def wdamr : ℕ := wdajr * 4689 * 4986 * 4860
def wdaqq : ℕ := wdamr * 4923 * 5022 * 4941 * 5031
def wdapr : ℕ := wdamr * 4923 * 4959 * 4968
def wdark : ℕ := wdapr * 5022 * 4977
def wdau3 : ℕ := wdark * 5067 * 5139
def wdau1 : ℕ := wdark * 5067 * 5067
def wdafy : ℕ := wdaf1 * 4473 * 4824
def wdaf0 : ℕ := wdaea * 4743 * 4734
def wdahd : ℕ := wdaf0 * 4806 * 4752 * 4824 * 4905
def wdae9 : ℕ := wdacf * 4644 * 4716 * 4518 * 4743 * 4716
def wdaej : ℕ := wdae9 * 4896
def wdaeh : ℕ := wdae9 * 4860
def wdaef : ℕ := wdae9 * 4752
def wdagh : ℕ := wdaef * 4878 * 4788 * 4752 * 5022
def wdahb : ℕ := wdagh * 4833
def wdakl : ℕ := wdahb * 4752 * 4842 * 4779
def wdaha : ℕ := wdagh * 4815
def wdalj : ℕ := wdaha * 4689 * 4734 * 4905 * 4788
def wdakj : ℕ := wdaha * 4689 * 4734 * 4806
def wdamk : ℕ := wdakj * 4986 * 5049
def wdaom : ℕ := wdamk * 5004 * 5004
def wdanl : ℕ := wdamk * 4860
def wdaqm : ℕ := wdanl * 5103 * 4878 * 5067
def wdarh : ℕ := wdaqm * 4887
def wdarf : ℕ := wdanl * 5103 * 4878 * 4860 * 4932
def wdaoj : ℕ := wdanl * 4797
def wdaqj : ℕ := wdaoj * 4968 * 4977
def wdalh : ℕ := wdakj * 4869
def wdamh : ℕ := wdalh * 4860
def wdapj : ℕ := wdalh * 4797 * 5013 * 4806 * 4896
def wdasf : ℕ := wdapj * 5067 * 4851 * 4923
def wdatq : ℕ := wdapj * 5067 * 4851 * 4887 * 4914
def wdang : ℕ := wdalh * 4797 * 4941
def wdaqh : ℕ := wdang * 5076 * 4752 * 5022
def wdalf : ℕ := wdakj * 4797
def wdaqg : ℕ := wdalf * 4968 * 5031 * 4977 * 4896 * 5031
def wdatm : ℕ := wdaqg * 4914 * 5058 * 4851
def wdame : ℕ := wdalf * 4941
def wdaoe : ℕ := wdame * 4995 * 5067
def wdaqd : ℕ := wdaoe * 4878 * 4860
def wdav4 : ℕ := wdaqd * 4968 * 5121 * 5175 * 5031
def wdaxi : ℕ := wdav4 * 5076 * 4995
def wdazs : ℕ := wdaxi * 5121 * 5157
def wdb34 : ℕ := wdazs * 5040 * 4995 * 4995
def wdb4x : ℕ := wdb34 * 5211 * 5166
def wdaqc : ℕ := wdame * 4995 * 5022 * 4968 * 5022
def wdar8 : ℕ := wdaqc * 5085
def wdas9 : ℕ := wdar8 * 4914
def wdawa : ℕ := wdas9 * 5076 * 4896 * 5013
def wdayk : ℕ := wdawa * 5049 * 5184
def wdb22 : ℕ := wdayk * 5112 * 5292 * 5157
def wdb0r : ℕ := wdayk * 5112 * 4995
def wdb32 : ℕ := wdb0r * 5211 * 5085
def wdayi : ℕ := wdawa * 5049 * 5040
def wdb1z : ℕ := wdayi * 5175 * 5076 * 5337
def wdb3v : ℕ := wdb1z * 5274 * 5040
def wdb74 : ℕ := wdb3v * 5130 * 5112 * 5058 * 5121
def wdb99 : ℕ := wdb74 * 5283 * 5247 * 5220
def wdb8h : ℕ := wdb74 * 5283 * 5193
def wdb1y : ℕ := wdayi * 5175 * 5076 * 5184
def wdb2x : ℕ := wdb1y * 5265
def wdb5m : ℕ := wdb2x * 5139 * 4896 * 5355
def wdb7t : ℕ := wdb5m * 5400 * 5220 * 5292
def wdb2w : ℕ := wdb1y * 5049
def wdb3q : ℕ := wdayi * 5175 * 5076 * 5112 * 5175 * 5094
def wdb7r : ℕ := wdb3q * 4932 * 5247 * 5256 * 5148 * 5274
def wdb95 : ℕ := wdb7r * 5283 * 5094
def wdb9x : ℕ := wdb95 * 5409
def wdar7 : ℕ := wdaqc * 5004
def wdati : ℕ := wdar7 * 4851 * 5202
def wdatf : ℕ := wdar7 * 4851 * 4995
def wdapd : ℕ := wdame * 4995 * 4977 * 5076
def wdatd : ℕ := wdapd * 4941 * 5076 * 5067 * 4887
def wdaxe : ℕ := wdatd * 5031 * 5121 * 5067
def wdayf : ℕ := wdaxe * 5049
def wdb2t : ℕ := wdayf * 5337 * 5274 * 5067 * 5148
def wdazj : ℕ := wdayf * 5076
def wdb1s : ℕ := wdazj * 5004 * 4986
def wdb3o : ℕ := wdb1s * 4932 * 5166
def wdb6d : ℕ := wdb3o * 5364 * 5148 * 5220
def wdb8d : ℕ := wdb6d * 5202 * 5382 * 5355
def wdb9v : ℕ := wdb8d * 5346 * 5346
def wdbb7 : ℕ := wdb9v * 5355 * 5310 * 5301
def wdbbo : ℕ := wdbb7 * 5373 * 5364
def wdbbn : ℕ := wdbb7 * 5373 * 5346
def wdb91 : ℕ := wdb8d * 5211
def wdb4i : ℕ := wdb3o * 5193
def wdaob : ℕ := wdame * 4995 * 4869
def wdamd : ℕ := wdalf * 4860
def wdaia : ℕ := wdagh * 4779 * 4833
def wdalc : ℕ := wdaia * 4842 * 4815 * 4905
def wdanc : ℕ := wdalc * 5085 * 4923
def wdaq8 : ℕ := wdanc * 4941 * 4950 * 4851
def wdamb : ℕ := wdalc * 4950
def wdap6 : ℕ := wdamb * 4671 * 4869 * 4995
def wdas1 : ℕ := wdap6 * 4986 * 5058 * 4986
def wdas0 : ℕ := wdap6 * 4986 * 4941 * 4995
def wdaqz : ℕ := wdap6 * 4986 * 4833
def wdarz : ℕ := wdaqz * 4995
def wdauq : ℕ := wdarz * 5004 * 5004
def wdat5 : ℕ := wdarz * 4977
def wdaxa : ℕ := wdat5 * 5355 * 4977 * 5049
def wdazi : ℕ := wdaxa * 5220 * 5193
def wdaun : ℕ := wdat5 * 5175
def wdazg : ℕ := wdaun * 4788 * 5022 * 5094 * 5247
def wdb2q : ℕ := wdazg * 5022 * 5148 * 5130
def wdb4d : ℕ := wdb2q * 5013 * 5175
def wdb6z : ℕ := wdb4d * 5148 * 5112 * 5364
def wdb8y : ℕ := wdb6z * 5130 * 5130 * 5229
def wdbae : ℕ := wdb8y * 5220 * 5382
def wdbbd : ℕ := wdbae * 5283 * 5409 * 5184
def wdbbs : ℕ := wdbbd * 5319 * 5238
def wdbct : ℕ := wdbbs * 5373 * 5391 * 5472
def wdbda : ℕ := wdbct * 5436
def wdbe4 : ℕ := wdbct * 5337 * 5391 * 5526
def wdbav : ℕ := wdb8y * 5220 * 5229 * 5274
def wdbbk : ℕ := wdbav * 5265 * 5400 * 5112
def wdbcd : ℕ := wdbbk * 5274 * 5319 * 5481
def wdbcr : ℕ := wdbcd * 5571
def wdbd7 : ℕ := wdbcd * 5517 * 5319
def wdbek : ℕ := wdbd7 * 5553 * 5553 * 5517
def wdbfq : ℕ := wdbek * 5535 * 5400 * 5571 * 5463
def wdbg9 : ℕ := wdbfq * 5589 * 5661
def wdbg7 : ℕ := wdbfq * 5409 * 5544
def wdbh2 : ℕ := wdbg7 * 5490 * 5706 * 5472 * 5571
def wdbi6 : ℕ := wdbh2 * 5661 * 5661 * 5607
def wdbj5 : ℕ := wdbi6 * 5589 * 5571 * 5643
def wdbjy : ℕ := wdbj5 * 5832 * 5616 * 5616
def wdbkk : ℕ := wdbjy * 5796 * 5724
def wdblh : ℕ := wdbkk * 5751 * 5751
def wdbgm : ℕ := wdbg7 * 5490 * 5580
def wdbh0 : ℕ := wdbgm * 5742 * 5625
def wdbhb : ℕ := wdbh0 * 5535
def wdbgz : ℕ := wdbgm * 5742 * 5580
def wdbhm : ℕ := wdbgz * 5670 * 5778
def wdbii : ℕ := wdbhm * 5679 * 5634
def wdbhk : ℕ := wdbgm * 5742 * 5445 * 5589 * 5499
def wdbj2 : ℕ := wdbhk * 5859 * 5517 * 5517 * 5814
def wdbby : ℕ := wdbbk * 5274 * 5220
def wdbcb : ℕ := wdbby * 5517
def wdbd5 : ℕ := wdbcb * 5508 * 5508
def wdbey : ℕ := wdbd5 * 5373 * 5454 * 5373 * 5616
def wdbfp : ℕ := wdbey * 5598 * 5553 * 5697
def wdbdz : ℕ := wdbd5 * 5373 * 5355
def wdbdi : ℕ := wdbcb * 5508 * 5472 * 5256
def wdbew : ℕ := wdbdi * 5553 * 5445 * 5517
def wdbdw : ℕ := wdbdi * 5427
def wdbca : ℕ := wdbby * 5490
def wdbd1 : ℕ := wdbca * 5427 * 5328
def wdbc8 : ℕ := wdbby * 5265
def wdbba : ℕ := wdbav * 5265 * 5238
def wdbbp : ℕ := wdbba * 5337 * 5310
def wdbdf : ℕ := wdbbp * 5472 * 5535 * 5418 * 5535 * 5418
def wdbc6 : ℕ := wdbbp * 5472 * 5463
def wdbcy : ℕ := wdbc6 * 5616 * 5535
def wdbcw : ℕ := wdbc6 * 5616 * 5355
def wdbeb : ℕ := wdbcw * 5481 * 5463 * 5472
def wdbdb : ℕ := wdbcw * 5463
def wdbdr : ℕ := wdbdb * 5517
def wdbe7 : ℕ := wdbdr * 5499
def wdbf3 : ℕ := wdbe7 * 5706 * 5319
def wdbfu : ℕ := wdbf3 * 5274 * 5652 * 5697
def wdbft : ℕ := wdbf3 * 5274 * 5652 * 5643
def wdbgq : ℕ := wdbft * 5364 * 5724 * 5427 * 5481
def wdbh8 : ℕ := wdbgq * 5715 * 5742
def wdbhj : ℕ := wdbh8 * 5625
def wdbif : ℕ := wdbhj * 5544 * 5706
def wdbj0 : ℕ := wdbif * 5850 * 5850
def wdbjl : ℕ := wdbj0 * 5706 * 5697
def wdbjv : ℕ := wdbjl * 5787
def wdbkz : ℕ := wdbjv * 5724 * 5535 * 5535
def wdbmc : ℕ := wdbkz * 5868 * 5697 * 5994
def wdbh6 : ℕ := wdbgq * 5670 * 5859
def wdbib : ℕ := wdbh6 * 5733 * 5895 * 5715
def wdbhg : ℕ := wdbh6 * 5724
def wdbht : ℕ := wdbhg * 5796
def wdbja : ℕ := wdbht * 5652 * 5607 * 5814 * 5787
def wdbjs : ℕ := wdbja * 5769 * 5886
def wdbki : ℕ := wdbjs * 5778 * 5904
def wdblf : ℕ := wdbki * 5823 * 5823
def wdbma : ℕ := wdblf * 5958 * 5814
def wdbkx : ℕ := wdbki * 5742
def wdbm9 : ℕ := wdbkx * 5697 * 5985 * 5742
def wdbmz : ℕ := wdbm9 * 5859 * 5922 * 5940
def wdbn6 : ℕ := wdbmz * 6228 * 5913
def wdbn2 : ℕ := wdbmz * 5904
def wdbik : ℕ := wdbhg * 5643 * 5868 * 5508
def wdbjj : ℕ := wdbik * 5661 * 5751 * 5751
def wdbjq : ℕ := wdbjj * 5805
def wdbk3 : ℕ := wdbjq * 5760
def wdbkv : ℕ := wdbk3 * 5949 * 5805
def wdbkg : ℕ := wdbk3 * 5832
def wdbke : ℕ := wdbjq * 5733 * 5877
def wdbkr : ℕ := wdbjq * 5733 * 5796 * 5724
def wdbkc : ℕ := wdbjq * 5733 * 5724
def wdbkq : ℕ := wdbkc * 5886
def wdbl6 : ℕ := wdbkq * 5877
def wdbls : ℕ := wdbl6 * 5976
def wdblr : ℕ := wdbl6 * 5904
def wdblo : ℕ := wdbkq * 5787 * 5859
def wdbkb : ℕ := wdbjj * 5643 * 5742 * 5886
def wdbln : ℕ := wdbkb * 5805 * 5895 * 5913
def wdbkm : ℕ := wdbjj * 5643 * 5742 * 5436 * 5715
def wdblm : ℕ := wdbkm * 5922 * 5850
def wdbm3 : ℕ := wdblm * 5931
def wdbmg : ℕ := wdbm3 * 5868
def wdbmq : ℕ := wdbmg * 5742
def wdbl2 : ℕ := wdbkm * 5850
def wdbgv : ℕ := wdbgq * 5652
def wdbh4 : ℕ := wdbgq * 5625 * 5634
def wdbg3 : ℕ := wdbf3 * 5274 * 5652 * 5535 * 5715
def wdbfl : ℕ := wdbf3 * 5274 * 5409
def wdbg0 : ℕ := wdbfl * 5445 * 5598
def wdbep : ℕ := wdbe7 * 5472
def wdbc5 : ℕ := wdbbp * 5472 * 5319
def wdary : ℕ := wdaqz * 4950
def wdat4 : ℕ := wdary * 5157
def wdax7 : ℕ := wdat4 * 5004 * 4986 * 5220
def wdazf : ℕ := wdax7 * 4896 * 5049
def wdax5 : ℕ := wdat4 * 5004 * 4878 * 4878
def wdb1i : ℕ := wdax5 * 5184 * 5040 * 4959 * 5085
def wdb4c : ℕ := wdb1i * 5247 * 5328 * 5175
def wdb5b : ℕ := wdb4c * 5148
def wdb6w : ℕ := wdb4c * 5067 * 5085 * 5202
def wdb8x : ℕ := wdb6w * 5166 * 5382 * 5373
def wdb9n : ℕ := wdb6w * 5166 * 5157 * 5274 * 5085
def wdba8 : ℕ := wdb9n * 5193
def wdb7j : ℕ := wdb4c * 5067 * 5085 * 5175 * 5256
def wdauj : ℕ := wdary * 4923 * 5013
def wdax3 : ℕ := wdauj * 5085 * 5094
def wdaui : ℕ := wdary * 4923 * 4887
def wdazb : ℕ := wdaui * 5157 * 5202 * 5193 * 5193
def wdb3f : ℕ := wdazb * 4824 * 5103 * 5166 * 5274
def wdb57 : ℕ := wdb3f * 5139 * 5031
def wdb49 : ℕ := wdb3f * 5067
def wdb65 : ℕ := wdb49 * 5220 * 5157
def wdb7g : ℕ := wdb65 * 5175 * 5301
def wdb62 : ℕ := wdb49 * 4968 * 5211
def wdb61 : ℕ := wdb49 * 4968 * 5193
def wdax0 : ℕ := wdaui * 5157 * 5013
def wdawz : ℕ := wdaui * 5157 * 4878
def wdao5 : ℕ := wdalc * 4932 * 5139 * 5094
def wdarw : ℕ := wdao5 * 5094 * 4932 * 5049 * 5166
def wdaug : ℕ := wdarw * 5157 * 5031
def wdawy : ℕ := wdaug * 4941 * 5103
def wdam9 : ℕ := wdalc * 4923
def wdaji : ℕ := wdaia * 4824
def wdaer : ℕ := wdaef * 4761
def wdafs : ℕ := wdaer * 4977 * 4842
def wdai8 : ℕ := wdafs * 4743 * 4797 * 4770
def wdakd : ℕ := wdai8 * 4968 * 4959
def wdajg : ℕ := wdai8 * 4815
def wdam4 : ℕ := wdajg * 4833 * 4869 * 4968
def wdan5 : ℕ := wdam4 * 5067
def wdah7 : ℕ := wdafs * 4743 * 4788
def wdage : ℕ := wdaer * 4977 * 4671 * 4689
def wdadb : ℕ := wdacf * 4644 * 4644
def wdabw : ℕ := wdab1 * 4500 * 4869
def wdadj : ℕ := wdabw * 4833 * 4743 * 4671 * 4662
def wdaec : ℕ := wdadj * 4581 * 4626 * 4635
def wdaf7 : ℕ := wdaec * 4725 * 4833
def wdafo : ℕ := wdaec * 4725 * 4788 * 4824
def wdah3 : ℕ := wdafo * 4662 * 4932
def wdag8 : ℕ := wdafo * 4635
def wdah0 : ℕ := wdag8 * 4833
def wdal5 : ℕ := wdah0 * 4770 * 4734 * 4923 * 4761
def wdam0 : ℕ := wdah0 * 4770 * 4734 * 4923 * 4680 * 4842
def wdagz : ℕ := wdag8 * 4824
def wdaj8 : ℕ := wdagz * 4851 * 4995
def wdamz : ℕ := wdaj8 * 4824 * 4977 * 5004 * 4770
def wdagy : ℕ := wdag8 * 4806
def wdak8 : ℕ := wdagy * 4896 * 4842 * 4896
def wdakz : ℕ := wdagy * 4896 * 4842 * 4842 * 4986
def wdaow : ℕ := wdakz * 4869 * 4869 * 4779 * 4968
def wdahw : ℕ := wdag8 * 4770 * 4815
def wdacw : ℕ := wdab1 * 4500 * 4536 * 4518 * 4734
def wdabu : ℕ := wdab1 * 4500 * 4518
def wdabc : ℕ := wdaaj * 4761 * 4563 * 4473
def wdabs : ℕ := wdabc * 4626
def wda9m : ℕ := wda95 * 4293
def wd9os : ℕ := wd9jn * 3834 * 3960 * 4059 * 4122 * 4005
def wd9t1 : ℕ := wd9os * 4158 * 3906 * 4140 * 4203
def wd9ns : ℕ := wd9jn * 3834 * 3960 * 4059 * 3915
def wd9pt : ℕ := wd9ns * 4104 * 4176
def wd9pr : ℕ := wd9ns * 4104 * 4041
def wd9vn : ℕ := wd9pr * 4176 * 4176 * 4077 * 4203 * 4122
def wd9rr : ℕ := wd9pr * 4176 * 4113
def wd98j : ℕ := wd8x3 * 3771 * 3906 * 3897 * 3699 * 3942 * 3789 * 3996
def wd8vn : ℕ := wd8rk * 3816 * 3654 * 3690
def wd8yn : ℕ := wd8vn * 3798 * 3906
def wd8ug : ℕ := wd8rk * 3699 * 3663
def wd904 : ℕ := wd8ug * 3726 * 3654 * 3699 * 3780
def wd91u : ℕ := wd8ug * 3726 * 3654 * 3699 * 3717 * 3735
def wd98f : ℕ := wd91u * 3744 * 3798 * 3825 * 3780
def wd99z : ℕ := wd91u * 3744 * 3798 * 3825 * 3717 * 3951
def wd9df : ℕ := wd99z * 4023 * 4149 * 3942
def wd9h9 : ℕ := wd9df * 3906 * 4041 * 4113
def wd9jl : ℕ := wd9h9 * 4122 * 4149
def wd9lv : ℕ := wd9jl * 4149 * 4149
def wd9lu : ℕ := wd9h9 * 4122 * 4014 * 3933 * 3825
def wd9no : ℕ := wd9lu * 4167 * 4014
def wd9ol : ℕ := wd9no * 4185
def wd9ql : ℕ := wd9ol * 4032 * 4284
def wd9ss : ℕ := wd9ql * 4041 * 4221
def wd9rl : ℕ := wd9ol * 4032 * 4140 * 4230
def wd9rk : ℕ := wd9ol * 4032 * 4140 * 4041
def wd9u3 : ℕ := wd9rk * 4203 * 4185
def wd9pi : ℕ := wd9lu * 4167 * 3924 * 4005 * 3978
def wd9sm : ℕ := wd9pi * 4194 * 4095 * 4122
def wd9y6 : ℕ := wd9sm * 4113 * 4185 * 4230 * 4230
def wd9vb : ℕ := wd9sm * 4113 * 4167
def wd9z5 : ℕ := wd9vb * 4248 * 4212 * 4086
def wd9z4 : ℕ := wd9vb * 4248 * 4149 * 4221
def wda1d : ℕ := wd9z4 * 4158 * 4266 * 4176
def wda20 : ℕ := wd9z4 * 4158 * 4221 * 4329 * 4338
def wd9y0 : ℕ := wd9vb * 4248 * 4041
def wd8q8 : ℕ := wd8ni * 3735 * 3654
def wd8li : ℕ := wd8bu * 3564 * 3582 * 3645 * 3582
def wd8ub : ℕ := wd8li * 3609 * 3672 * 3690 * 3627 * 3762 * 3780
def wd8sx : ℕ := wd8li * 3609 * 3672 * 3690 * 3627 * 3663
def wd8oy : ℕ := wd8li * 3609 * 3663
def wd8sv : ℕ := wd8oy * 3636 * 3591 * 3771
def wd7zg : ℕ := wd7r4 * 3240 * 3501 * 3474 * 3402 * 3429
def wd83k : ℕ := wd7zg * 3501 * 3555 * 3582
def wd896 : ℕ := wd83k * 3519 * 3582 * 3690
def wd8bp : ℕ := wd83k * 3519 * 3582 * 3366 * 3735
def wd8go : ℕ := wd83k * 3519 * 3582 * 3366 * 3609 * 3609 * 3582
def wd8ow : ℕ := wd8go * 3609 * 3699 * 3672 * 3465
def wd8ve : ℕ := wd8ow * 3654 * 3555 * 3654 * 3690 * 3672
def wd8zz : ℕ := wd8ve * 3816 * 3816 * 3681
def wd86z : ℕ := wd83k * 3519 * 3447
def wd891 : ℕ := wd86z * 3618
def wd8gl : ℕ := wd891 * 3600 * 3564 * 3564
def wd8iy : ℕ := wd8gl * 3582
def wd855 : ℕ := wd83k * 3384
def wd88w : ℕ := wd855 * 3429 * 3591
def wd86w : ℕ := wd855 * 3393
def wd8bc : ℕ := wd86w * 3528 * 3663
def wd8b8 : ℕ := wd86w * 3528 * 3474
def wd853 : ℕ := wd7zg * 3501 * 3555 * 3564 * 3519
def wd8b6 : ℕ := wd853 * 3564 * 3690 * 3528
def wd8l4 : ℕ := wd8b6 * 3501 * 3582 * 3609 * 3735
def wd8os : ℕ := wd8l4 * 3627 * 3636
def wd8gd : ℕ := wd8b6 * 3501 * 3510
def wd88s : ℕ := wd853 * 3564 * 3591
def wd8b5 : ℕ := wd88s * 3663
def wd8dq : ℕ := wd8b5 * 3690
def wd8kz : ℕ := wd8b5 * 3564 * 3600 * 3573 * 3447
def wd8g7 : ℕ := wd8b5 * 3564 * 3564
def wd8dn : ℕ := wd88s * 3519 * 3690
def wd86u : ℕ := wd853 * 3474
def wd7r3 : ℕ := wd7fw * 3249 * 3177 * 3447 * 3375 * 3411 * 3366 * 3402
def wd7nb : ℕ := wd7fw * 3249 * 3177 * 3447 * 3375 * 3384
def wd7ls : ℕ := wd7fw * 3249 * 3177 * 3447 * 3276
def wd7n7 : ℕ := wd7es * 3330 * 3285 * 3393 * 3438 * 3357 * 3366
def wd7dm : ℕ := wd79a * 3150 * 3267 * 3240 * 3366
def wd7dk : ℕ := wd79a * 3150 * 3267 * 3240 * 3231
def wd7n5 : ℕ := wd7dk * 3159 * 3339 * 3312 * 3249 * 3330 * 3420 * 3330
def wd7sq : ℕ := wd7n5 * 3528 * 3429 * 3483
def wd7so : ℕ := wd7n5 * 3528 * 3429 * 3303
def wd80o : ℕ := wd7so * 3474 * 3456 * 3456 * 3582 * 3474
def wd7za : ℕ := wd7so * 3474 * 3456 * 3456 * 3510
def wd80n : ℕ := wd7za * 3483
def wd88q : ℕ := wd80n * 3600 * 3537 * 3681 * 3591 * 3663
def wd86p : ℕ := wd80n * 3600 * 3537 * 3681 * 3537
def wd8dg : ℕ := wd86p * 3663 * 3564 * 3582
def wd8aw : ℕ := wd86p * 3609 * 3609
def wd88m : ℕ := wd86p * 3483
def wd7ep : ℕ := wd79a * 3150 * 3267 * 3240 * 3105 * 3267
def wd7di : ℕ := wd79a * 3150 * 3267 * 3213 * 3141
def wd7ie : ℕ := wd7di * 3402 * 3177 * 3321 * 3447
def wd7n2 : ℕ := wd7ie * 3546 * 3384 * 3429
def wd7uj : ℕ := wd7n2 * 3483 * 3492 * 3402 * 3384
def wd7jt : ℕ := wd7di * 3402 * 3177 * 3321 * 3348 * 3438
def wd7sk : ℕ := wd7jt * 3429 * 3429 * 3402 * 3483 * 3528
def wd7xp : ℕ := wd7sk * 3501 * 3483 * 3546
def wd64r : ℕ := wd5uk * 2772 * 2880 * 2889 * 2970 * 2844
def wd6a3 : ℕ := wd64r * 3024 * 2961
def wd6pa : ℕ := wd6a3 * 3060 * 3060 * 2925 * 3087 * 3096
def wd6sd : ℕ := wd6pa * 3114
def wd784 : ℕ := wd6pa * 3087 * 3132 * 3150 * 2970 * 3222 * 3285 * 3177 * 3267 * 3168
def wd7ce : ℕ := wd784 * 3330 * 3267 * 3141 * 3312
def wd7fo : ℕ := wd7ce * 3474 * 3312 * 3375
def wd7ib : ℕ := wd7fo * 3123 * 3465
def wd7jp : ℕ := wd7ib * 3312
def wd7mz : ℕ := wd7jp * 3465 * 3465
def wd7uc : ℕ := wd7jp * 3465 * 3411 * 3240 * 3348 * 3438 * 3402
def wd7mx : ℕ := wd7jp * 3465 * 3375
def wd7sf : ℕ := wd7mx * 3420 * 3330 * 3411
def wd7yx : ℕ := wd7sf * 3366 * 3573 * 3582 * 3348
def wd80d : ℕ := wd7yx * 3519
def wd7xk : ℕ := wd7sf * 3366 * 3573 * 3339
def wd7or : ℕ := wd7mx * 3411
def wd7ql : ℕ := wd7or * 3528
def wd7u4 : ℕ := wd7ql * 3447 * 3357
def wd7yu : ℕ := wd7u4 * 3474 * 3492 * 3438
def wd81m : ℕ := wd7yu * 3402 * 3465
def wd832 : ℕ := wd81m * 3456
def wd8d9 : ℕ := wd832 * 3348 * 3510 * 3609 * 3483 * 3609
def wd88g : ℕ := wd832 * 3348 * 3510 * 3483
def wd8mr : ℕ := wd88g * 3591 * 3654 * 3528 * 3519 * 3735 * 3582
def wd8pr : ℕ := wd8mr * 3627 * 3708
def wd8po : ℕ := wd8mr * 3627 * 3537
def wd8si : ℕ := wd8po * 3735 * 3735
def wd8vb : ℕ := wd8si * 3825 * 3798
def wd8zx : ℕ := wd8vb * 3852 * 3717 * 3807
def wd96s : ℕ := wd8zx * 3726 * 3762 * 3852 * 3942
def wd8zv : ℕ := wd8vb * 3852 * 3717 * 3654
def wd93k : ℕ := wd8zv * 3645 * 3735
def wd96n : ℕ := wd93k * 3852 * 3834
def wd8ts : ℕ := wd8po * 3681 * 3672 * 3699
def wd8y7 : ℕ := wd8ts * 3726 * 3726 * 3816
def wd8zu : ℕ := wd8y7 * 3861
def wd8y5 : ℕ := wd8ts * 3726 * 3726 * 3744
def wd93d : ℕ := wd8y5 * 3771 * 3744 * 3789
def wd9b1 : ℕ := wd93d * 3654 * 3960 * 3906 * 3924 * 3825
def wd99q : ℕ := wd93d * 3654 * 3960 * 3906 * 3897
def wd9cb : ℕ := wd99q * 3915 * 4032
def wd9fy : ℕ := wd9cb * 3987 * 3915 * 3789
def wd93c : ℕ := wd8y5 * 3771 * 3744 * 3735
def wd8wj : ℕ := wd8ts * 3726 * 3699
def wd8ao : ℕ := wd88g * 3465
def wd88e : ℕ := wd81m * 3411 * 3312 * 3618 * 3357
def wd8hy : ℕ := wd88e * 3582 * 3663 * 3600 * 3708
def wd8qz : ℕ := wd8hy * 3510 * 3564 * 3672 * 3699 * 3663
def wd8to : ℕ := wd8qz * 3672 * 3699
def wd8of : ℕ := wd8hy * 3510 * 3564 * 3663
def wd8tm : ℕ := wd8of * 3672 * 3510 * 3699 * 3870
def wd91a : ℕ := wd8tm * 3546 * 3753 * 3771 * 3834 * 3780
def wd982 : ℕ := wd91a * 3897 * 3861 * 3762 * 3816
def wd9az : ℕ := wd982 * 3789 * 3996
def wd9c7 : ℕ := wd982 * 3789 * 3753 * 3879
def wd9jf : ℕ := wd9c7 * 3726 * 4005 * 4086 * 3996 * 3897 * 3951
def wd9mr : ℕ := wd9jf * 4050 * 4023 * 4086
def wd9ri : ℕ := wd9mr * 4086 * 3978 * 4095 * 4212 * 4059
def wd9c5 : ℕ := wd982 * 3789 * 3753 * 3852
def wd9ax : ℕ := wd91a * 3897 * 3861 * 3762 * 3753 * 3744 * 3987
def wd9e8 : ℕ := wd9ax * 3870 * 3960 * 3789
def wd9fn : ℕ := wd9e8 * 3978
def wd9jc : ℕ := wd9fn * 3969 * 4041 * 3924
def wd8kg : ℕ := wd88e * 3582 * 3663 * 3600 * 3618 * 3573
def wd86f : ℕ := wd81m * 3411 * 3312 * 3564
def wd8al : ℕ := wd86f * 3582 * 3717
def wd8d2 : ℕ := wd8al * 3564
def wd8hv : ℕ := wd8d2 * 3420 * 3708
def wd8ht : ℕ := wd8d2 * 3420 * 3555
def wd8o7 : ℕ := wd8ht * 3681 * 3519 * 3627
def wd8qv : ℕ := wd8o7 * 3609 * 3717
def wd8d0 : ℕ := wd8al * 3411
def wd8ff : ℕ := wd8d0 * 3591
def wd8fe : ℕ := wd86f * 3582 * 3537 * 3789 * 3663
def wd86e : ℕ := wd81m * 3411 * 3312 * 3537
def wd84p : ℕ := wd7yu * 3402 * 3447 * 3474 * 3672
def wd88b : ℕ := wd84p * 3708 * 3609
def wd8af : ℕ := wd88b * 3465
def wd8fa : ℕ := wd8af * 3564 * 3600
def wd8s4 : ℕ := wd8fa * 3555 * 3564 * 3690 * 3627 * 3573 * 3717 * 3690
def wd8wb : ℕ := wd8s4 * 3744 * 3690 * 3744
def wd8zi : ℕ := wd8wb * 3717 * 3699
def wd9av : ℕ := wd8zi * 3915 * 3852 * 3852 * 3699 * 3789 * 3924 * 3906
def wd9e5 : ℕ := wd9av * 3987 * 3915 * 3753
def wd9i2 : ℕ := wd9e5 * 3870 * 3897 * 4032
def wd9kf : ℕ := wd9i2 * 4005 * 3897
def wd9mo : ℕ := wd9kf * 4023 * 4050
def wd9oh : ℕ := wd9mo * 3852 * 4086
def wd9sk : ℕ := wd9oh * 3987 * 4059 * 4113 * 4239
def wd9wm : ℕ := wd9sk * 4077 * 4167 * 4131
def wd9xx : ℕ := wd9wm * 4113
def wda19 : ℕ := wd9xx * 3996 * 4104 * 4392 * 4149
def wda1w : ℕ := wda19 * 4275
def wd9wk : ℕ := wd9sk * 4077 * 4167 * 4077
def wd9xs : ℕ := wd9wk * 4131
def wd9sj : ℕ := wd9oh * 3987 * 4059 * 4113 * 4032
def wd9tv : ℕ := wd9sj * 4158
def wd9xn : ℕ := wd9sj * 4095 * 4167 * 4239 * 4203
def wda16 : ℕ := wd9xn * 4248 * 4293 * 4221 * 4113
def wda33 : ℕ := wda16 * 4176 * 4338 * 4275
def wda49 : ℕ := wda33 * 4230 * 4257
def wda2f : ℕ := wda16 * 4176 * 4230
def wda2e : ℕ := wda16 * 4176 * 4167
def wda45 : ℕ := wda2e * 4320 * 4221 * 4347
def wda4n : ℕ := wda45 * 4338
def wda5k : ℕ := wda4n * 4311 * 4329
def wda7e : ℕ := wda5k * 4518 * 4473 * 4455 * 4392 * 4392
def wda9l : ℕ := wda7e * 4590 * 4509 * 4617 * 4680 * 4437
def wdaa3 : ℕ := wda9l * 4446
def wdaah : ℕ := wdaa3 * 4698
def wdaay : ℕ := wdaah * 4545 * 4518
def wdab6 : ℕ := wdaa3 * 4446 * 4536 * 4590 * 4518
def wda8k : ℕ := wda7e * 4590 * 4509 * 4554
def wda9k : ℕ := wda8k * 4671 * 4716
def wda87 : ℕ := wda7e * 4590 * 4401
def wda6n : ℕ := wda5k * 4518 * 4446 * 4410
def wda7d : ℕ := wda6n * 4491 * 4383
def wda8x : ℕ := wda7d * 4491 * 4563 * 4554 * 4662
def wdaal : ℕ := wda8x * 4464 * 4626 * 4752 * 4635
def wdabk : ℕ := wdaal * 4608 * 4572 * 4671
def wda84 : ℕ := wda7d * 4491 * 4383
def wda8t : ℕ := wda84 * 4446 * 4410
def wda5w : ℕ := wda45 * 4302 * 4176 * 4230 * 4437
def wd9v3 : ℕ := wd9sj * 4095 * 4104
def wd9yq : ℕ := wd9v3 * 4275 * 4248 * 4041
def wda15 : ℕ := wd9yq * 4392 * 4212 * 4248
def wd9qe : ℕ := wd9oh * 3987 * 4005
def wd9re : ℕ := wd9qe * 4050
def wd9tp : ℕ := wd9qe * 4032 * 4230 * 4194
def wd9rb : ℕ := wd9mo * 3852 * 3996 * 4059 * 4149 * 4185
def wd9tm : ℕ := wd9rb * 4086 * 4005
def wd9w9 : ℕ := wd9tm * 4023 * 4068
def wd9s9 : ℕ := wd9rb * 4068
def wd9od : ℕ := wd9kf * 4023 * 3987 * 4005 * 4005
def wd9lj : ℕ := wd9i2 * 4005 * 3861 * 3978
def wd9ml : ℕ := wd9lj * 4050
def wd9ng : ℕ := wd9ml * 4077
def wd9pa : ℕ := wd9ng * 4023 * 4176
def wd9r4 : ℕ := wd9pa * 4140 * 4095
def wd9s3 : ℕ := wd9r4 * 4077
def wd9s2 : ℕ := wd9r4 * 4059
def wd9us : ℕ := wd9s2 * 4023 * 4095
def wd9xf : ℕ := wd9us * 4059 * 4149
def wd9yj : ℕ := wd9xf * 4248
def wd9zj : ℕ := wd9yj * 4257
def wda0c : ℕ := wd9zj * 4347
def wd9zf : ℕ := wd9xf * 4041 * 4293
def wda3m : ℕ := wd9zf * 4257 * 4221 * 4320 * 4311 * 4401 * 4284
def wda4z : ℕ := wda3m * 4338 * 4392 * 4527
def wda5r : ℕ := wda3m * 4338 * 4392 * 4356 * 4428 * 4230
def wda64 : ℕ := wda5r * 4437
def wda6j : ℕ := wda64 * 4446
def wda7a : ℕ := wda6j * 4590 * 4527
def wda82 : ℕ := wda7a * 4554 * 4527
def wda7m : ℕ := wda7a * 4320
def wda8p : ℕ := wda7m * 4536 * 4428 * 4572
def wda98 : ℕ := wda8p * 4392
def wda2w : ℕ := wd9zf * 4257 * 4221 * 4320 * 4311 * 4356
def wda4g : ℕ := wda2w * 4257 * 4383 * 4383
def wda4f : ℕ := wda2w * 4257 * 4383 * 4338
def wda1k : ℕ := wd9zf * 4257 * 4221 * 4311
def wda26 : ℕ := wda1k * 4122
def wda3f : ℕ := wda26 * 4347 * 4266
def wda59 : ℕ := wda3f * 4419 * 4347 * 4185 * 4293
def wda6r : ℕ := wda59 * 4383 * 4563 * 4329 * 4536
def wd9s1 : ℕ := wd9r4 * 4023
def wd9tb : ℕ := wd9s1 * 4086
def wd9uq : ℕ := wd9s1 * 4032 * 4167
def wd9vz : ℕ := wd9s1 * 4032 * 4158 * 4167
def wd9p8 : ℕ := wd9ng * 4023 * 3825
def wd9t8 : ℕ := wd9p8 * 4086 * 4014 * 4176 * 4077
def wd9o8 : ℕ := wd9ml * 4032 * 4158
def wd9qz : ℕ := wd9o8 * 4032 * 4005 * 4122
def wd9uk : ℕ := wd9qz * 3969 * 4086 * 4194
def wd9li : ℕ := wd9i2 * 4005 * 3861 * 3924
def wd9j9 : ℕ := wd9i2 * 3915
def wd8m4 : ℕ := wd8fa * 3555 * 3429 * 3618
def wd8aa : ℕ := wd84p * 3708 * 3537 * 3510
def wd7ys : ℕ := wd7u4 * 3474 * 3492 * 3348
def wd82z : ℕ := wd7ys * 3411 * 3582 * 3555
def wd84n : ℕ := wd82z * 3618
def wd84l : ℕ := wd82z * 3546
def wd865 : ℕ := wd82z * 3465 * 3627
def wd8cm : ℕ := wd865 * 3600 * 3627 * 3402
def wd8a1 : ℕ := wd7ys * 3411 * 3582 * 3510 * 3555 * 3609 * 3618 * 3618
def wd87x : ℕ := wd7ys * 3411 * 3582 * 3510 * 3555 * 3600 * 3564
def wd8ew : ℕ := wd87x * 3528 * 3591 * 3420
def wd861 : ℕ := wd7ys * 3411 * 3582 * 3510 * 3555 * 3519
def wd860 : ℕ := wd7ys * 3411 * 3582 * 3510 * 3555 * 3429
def wd7qj : ℕ := wd7ib * 3168 * 3312 * 3258 * 3348 * 3420
def wd7yr : ℕ := wd7qj * 3438 * 3474 * 3519 * 3537 * 3465
def wd81f : ℕ := wd7yr * 3402 * 3465
def wd85z : ℕ := wd81f * 3510 * 3528 * 3573
def wd7vm : ℕ := wd7qj * 3366 * 3420 * 3402
def wd7xd : ℕ := wd7vm * 3465
def wd81c : ℕ := wd7xd * 3555 * 3645 * 3555
def wd819 : ℕ := wd7xd * 3555 * 3492 * 3402
def wd82p : ℕ := wd819 * 3528
def wd82o : ℕ := wd7vm * 3438 * 3501 * 3618 * 3465 * 3456
def wd7i9 : ℕ := wd7fo * 3123 * 3267
def wd7l8 : ℕ := wd7i9 * 3276 * 3276
def wd7mq : ℕ := wd7l8 * 3258
def wd7s5 : ℕ := wd7mq * 3240 * 3456 * 3474
def wd7tw : ℕ := wd7s5 * 3573
def wd7yk : ℕ := wd7s5 * 3465 * 3429 * 3429 * 3357
def wd7gt : ℕ := wd7ce * 3474 * 3312 * 3330 * 3285
def wd7qc : ℕ := wd7gt * 3231 * 3339 * 3330 * 3393 * 3411 * 3348
def wd7x4 : ℕ := wd7qc * 3294 * 3555 * 3573 * 3474
def wd7gs : ℕ := wd7ce * 3474 * 3312 * 3330 * 3231
def wd7jf : ℕ := wd7gs * 3330 * 3231
def wd75m : ℕ := wd6pa * 3087 * 3132 * 3150 * 2970 * 3222 * 3285 * 3141
def wd797 : ℕ := wd75m * 3141 * 3123 * 3276
def wd6fy : ℕ := wd64r * 3024 * 2952 * 3123 * 3051
def wd6lu : ℕ := wd6fy * 3006 * 3024
def wd6vk : ℕ := wd6lu * 3087 * 3096 * 3060
def wd62i : ℕ := wd5uk * 2772 * 2880 * 2889 * 2916
def wd67d : ℕ := wd62i * 2952 * 2997
def wd6ft : ℕ := wd67d * 2943 * 2952 * 3006
def wd5ie : ℕ := wd5e8 * 2835 * 2736 * 2871 * 2772 * 2826
def wd5ib : ℕ := wd5e8 * 2835 * 2736 * 2817 * 2709 * 2889
def wd5l8 : ℕ := wd5ib * 2907 * 2835
def wd5qi : ℕ := wd5l8 * 2844 * 2835 * 2835
def wd5w8 : ℕ := wd5qi * 2772 * 3015 * 2925
def wd5w7 : ℕ := wd5qi * 2772 * 3015 * 2826
def wd62a : ℕ := wd5w7 * 2997 * 2979 * 3060
def wd6is : ℕ := wd62a * 3033 * 2970 * 3105 * 3069 * 3078 * 3051
def wd6ln : ℕ := wd6is * 3177
def wd6s3 : ℕ := wd6ln * 3006 * 3141
def wd6rz : ℕ := wd6is * 3141 * 3078 * 3168
def wd5zx : ℕ := wd5qi * 2772 * 3015 * 2817 * 3051 * 3078
def wd64i : ℕ := wd5zx * 3033 * 2943
def wd6cr : ℕ := wd5zx * 3033 * 2934 * 3006 * 3006 * 3204
def wd6io : ℕ := wd6cr * 3087 * 3024
def wd6v9 : ℕ := wd6io * 3141 * 2988 * 3051 * 2997
def wd6cp : ℕ := wd5zx * 3033 * 2934 * 3006 * 3006 * 3096
def wd6oq : ℕ := wd6cp * 3123 * 3006 * 2961 * 3132
def wd6ik : ℕ := wd5zx * 3033 * 2934 * 3006 * 3006 * 3006 * 3024 * 2961
def wd740 : ℕ := wd6ik * 3159 * 3105 * 3015 * 3195 * 3069 * 2997 * 3114 * 3177
def wd77w : ℕ := wd740 * 3312 * 3204 * 3114
def wd7b6 : ℕ := wd77w * 3294 * 3249 * 3249
def wd7db : ℕ := wd7b6 * 3402 * 3366
def wd7fj : ℕ := wd7db * 3357 * 3411
def wd7l1 : ℕ := wd7fj * 3465 * 3312 * 3357 * 3402
def wd7gn : ℕ := wd7fj * 3294
def wd7i0 : ℕ := wd7db * 3357 * 3267 * 3474 * 3447
def wd7q4 : ℕ := wd7i0 * 3375 * 3411 * 3609 * 3510 * 3555
def wd7rx : ℕ := wd7q4 * 3528
def wd7tq : ℕ := wd7rx * 3438
def wd811 : ℕ := wd7tq * 3537 * 3618 * 3546 * 3519 * 3528
def wd810 : ℕ := wd7tq * 3537 * 3618 * 3546 * 3519 * 3492
def wd840 : ℕ := wd810 * 3564 * 3609
def wd89l : ℕ := wd840 * 3555 * 3627 * 3618
def wd8ly : ℕ := wd89l * 3654 * 3672 * 3690 * 3717 * 3654
def wd85j : ℕ := wd810 * 3564 * 3582 * 3609
def wd8h5 : ℕ := wd85j * 3681 * 3636 * 3636 * 3789 * 3762
def wd7d9 : ℕ := wd7b6 * 3366 * 3258
def wd7gj : ℕ := wd7d9 * 3402 * 3357 * 3483
def wd7kt : ℕ := wd7gj * 3429 * 3375 * 3510
def wd7m9 : ℕ := wd7gj * 3429 * 3375 * 3402 * 3285
def wd792 : ℕ := wd77w * 3222
def wd674 : ℕ := wd5zx * 3033 * 2934 * 2961
def wd6fh : ℕ := wd674 * 3177 * 3114 * 3096
def wd6ok : ℕ := wd6fh * 3042 * 3024 * 2997
def wd6xv : ℕ := wd6ok * 3024 * 3204 * 3123
def wd708 : ℕ := wd6xv * 3015
def wd5uf : ℕ := wd5qi * 2772 * 2997
def wd5zu : ℕ := wd5uf * 2970 * 2943 * 2979
def wd6ci : ℕ := wd5zu * 2997 * 2952 * 3078 * 3015 * 3105
def wd6rn : ℕ := wd6ci * 3060 * 2925 * 3150 * 3141 * 3078
def wd6ux : ℕ := wd6rn * 2934
def wd6rm : ℕ := wd6ci * 3060 * 2925 * 3150 * 2898 * 3132
def wd6fa : ℕ := wd5zu * 2997 * 2952 * 3078 * 3015 * 2907 * 2997
def wd6l9 : ℕ := wd6fa * 2979 * 3123
def wd5ue : ℕ := wd5qi * 2772 * 2880
def wd5zs : ℕ := wd5ue * 3069 * 2961 * 3042
def wd5uc : ℕ := wd5l8 * 2844 * 2835 * 2763 * 3051 * 2997
def wd66v : ℕ := wd5uc * 2916 * 2889 * 2916 * 2961 * 2997 * 3132
def wd69h : ℕ := wd66v * 2979
def wd645 : ℕ := wd5uc * 2916 * 2889 * 2916 * 2961 * 2961
def wd5ub : ℕ := wd5l8 * 2844 * 2835 * 2763 * 3051 * 2970
def wd5xl : ℕ := wd5ub * 2988 * 2907
def wd643 : ℕ := wd5xl * 2970 * 3087 * 3150
def wd6o8 : ℕ := wd5xl * 2970 * 3087 * 2898 * 2997 * 3105 * 3060 * 2979 * 3159 * 2970 * 3078
def wd5vy : ℕ := wd5l8 * 2844 * 2835 * 2763 * 3051 * 2907 * 2952
def wd61p : ℕ := wd5vy * 2844 * 2979 * 2925
def wd66k : ℕ := wd5vy * 2844 * 2979 * 2799 * 2988 * 2907
def wd5sg : ℕ := wd5l8 * 2844 * 2835 * 2763 * 2979
def wd5xg : ℕ := wd5sg * 2979 * 2934 * 3015
def wd63w : ℕ := wd5xg * 3024 * 3033 * 2871
def wd68z : ℕ := wd5xg * 3015 * 3069 * 2889 * 3006 * 2961
def wd6hp : ℕ := wd68z * 3024 * 3123 * 3042
def wd6uj : ℕ := wd6hp * 3132 * 3051 * 3069 * 2934
def wd754 : ℕ := wd6uj * 3195 * 3096 * 3195 * 3159 * 3096
def wd77r : ℕ := wd754 * 3213 * 3321
def wd78z : ℕ := wd77r * 3267
def wd79v : ℕ := wd754 * 3213 * 3276 * 3195 * 3204
def wd7f8 : ℕ := wd79v * 3231 * 3312 * 3384 * 3357 * 3267
def wd7gc : ℕ := wd7f8 * 3294
def wd5i9 : ℕ := wd5e8 * 2835 * 2736 * 2817 * 2709 * 2745
def wd5mn : ℕ := wd5i9 * 2745 * 2862 * 2889
def wd5l4 : ℕ := wd5i9 * 2745 * 2763
def wd5e6 : ℕ := wd557 * 2736 * 2538 * 2853 * 2664 * 2583 * 2772 * 2745 * 2808 * 2772 * 2799
def wd57c : ℕ := wd52m * 2646 * 2439 * 2646 * 2520
def wd5ev : ℕ := wd57c * 2709 * 2700 * 2610 * 2628 * 2691 * 2682 * 2745 * 2862 * 2898
def wd5jf : ℕ := wd5ev * 2637 * 2763 * 2799 * 2934 * 2781
def wd5o8 : ℕ := wd5jf * 2790 * 2988 * 2853
def wd5i5 : ℕ := wd5ev * 2637 * 2763 * 2736 * 2880
def wd5me : ℕ := wd5i5 * 2799 * 2943 * 2880
def wd5rv : ℕ := wd5me * 2916 * 2916 * 2862
def wd5ku : ℕ := wd5ev * 2637 * 2763 * 2736 * 2826 * 2799 * 2844
def wd4t6 : ℕ := wd4qn * 2349 * 2367 * 2430 * 2430 * 2403
def wd4vx : ℕ := wd4t6 * 2439 * 2520 * 2457
def wd4us : ℕ := wd4t6 * 2439 * 2502
def wd4y0 : ℕ := wd4us * 2556 * 2466 * 2466
def wd4zv : ℕ := wd4y0 * 2583 * 2457
def wd575 : ℕ := wd4zv * 2412 * 2700 * 2610 * 2520 * 2637 * 2664
def wd563 : ℕ := wd4zv * 2412 * 2700 * 2610 * 2520 * 2592
def wd572 : ℕ := wd563 * 2628
def wd5cc : ℕ := wd572 * 2754 * 2637 * 2718 * 2736 * 2763 * 2637
def wd57t : ℕ := wd563 * 2601 * 2673
def wd58e : ℕ := wd57t * 2610
def wd5d5 : ℕ := wd58e * 2862 * 2691 * 2772 * 2682 * 2655
def wd58a : ℕ := wd563 * 2601 * 2601 * 2556
def wd5c1 : ℕ := wd58a * 2628 * 2709 * 2727 * 2745
def wd4t5 : ℕ := wd4qn * 2349 * 2367 * 2403 * 2475 * 2457
def wd4wv : ℕ := wd4t5 * 2484 * 2358 * 2520 * 2493
def wd4n7 : ℕ := wd4l9 * 2259 * 2268 * 2232 * 2268
def wd432 : ℕ := wd3v0 * 1917 * 1908 * 2061 * 1809 * 1854 * 2088 * 1890
def wd3xy : ℕ := wd3v0 * 1917 * 1908 * 1944
def wd3sa : ℕ := wd3pb * 1656 * 1908 * 1827
def wd3mr : ℕ := wd3hg * 1665 * 1710 * 1719 * 1710 * 1773 * 1746 * 1683
def wd3dp : ℕ := wd3c7 * 1557 * 1530 * 1611
def wd3hz : ℕ := wd3c7 * 1503 * 1620 * 1638 * 1575 * 1620 * 1611 * 1656 * 1647 * 1692
def wd3it : ℕ := wd3hz * 1638
def wd3lr : ℕ := wd3it * 1701 * 1692 * 1629 * 1710
def wd3nx : ℕ := wd3lr * 1692 * 1872 * 1818
def wd3xv : ℕ := wd3nx * 1818 * 1818 * 1863 * 1908 * 1800 * 1809 * 2061 * 1854 * 1863 * 1872
def wd418 : ℕ := wd3nx * 1818 * 1818 * 1863 * 1908 * 1800 * 1809 * 2061 * 1854 * 1863 * 1845 * 1926 * 1980 * 1935
def wd46o : ℕ := wd418 * 1899 * 2034 * 2052 * 2007
def wd4b9 : ℕ := wd418 * 1899 * 2007 * 1980 * 1953 * 1989 * 1953 * 2097
def wd2gu : ℕ := wd277 * 1035 * 1026 * 1008 * 1026 * 1080 * 1098 * 1071 * 1197 * 1098 * 1152 * 1017 * 1197 * 1197 * 1206
def wd2el : ℕ := wd277 * 1035 * 1026 * 1008 * 1026 * 1080 * 1098 * 1071 * 1197 * 1098 * 1134
def wd2g0 : ℕ := wd2el * 1098 * 1116 * 1125
def wd2ik : ℕ := wd2el * 1098 * 1116 * 1080 * 1098 * 1224 * 1224
def wd2vu : ℕ := wd2ik * 1197 * 1224 * 1224 * 1260 * 1188 * 1242 * 1296 * 1269 * 1413
def wd2yq : ℕ := wd2ik * 1197 * 1224 * 1224 * 1260 * 1188 * 1242 * 1296 * 1269 * 1332 * 1287 * 1296
def wd34w : ℕ := wd2yq * 1323 * 1413 * 1422 * 1404 * 1431
def wd2oo : ℕ := wd2el * 1098 * 1116 * 1080 * 1098 * 1224 * 1107 * 1188 * 1242 * 1242 * 1197
def wdb4 : ℕ := wd8s * 108 * 90 * 126 * 126
def wdcd : ℕ := wd8s * 108 * 90 * 126 * 117 * 135 * 180
def wd147 : ℕ := wdcd * 171 * 144 * 180 * 171 * 189 * 189 * 189 * 216 * 207 * 252 * 252 * 261 * 279 * 288 * 279 * 279 * 333 * 306 * 306 * 396 * 342 * 342 * 360 * 387 * 396 * 396 * 396 * 450
def wd3j : ℕ := 1 * 7 * 3 * 18 * 18 * 18 * 27 * 36 * 45
def wdxu : ℕ := wd3j * 54 * 54 * 72 * 63 * 81 * 99 * 126 * 90 * 99 * 117 * 153 * 162 * 126 * 171 * 171 * 189 * 180 * 198 * 180 * 216 * 207 * 243 * 288 * 261 * 297 * 306 * 243 * 288 * 324 * 315 * 324 * 351
def we1o : ℕ := 1 * 5 * 11 * 22 * 22 * 44 * 55 * 66
def we25 : ℕ := 1 * 5 * 11 * 22 * 22 * 44 * 55 * 55 * 77 * 88
def wea7 : ℕ := we25 * 55 * 88 * 110 * 110 * 99 * 132 * 121 * 110 * 132 * 176 * 143 * 165 * 176
def web3 : ℕ := wea7 * 176
def weix : ℕ := we25 * 55 * 88 * 110 * 110 * 99 * 132 * 121 * 110 * 132 * 176 * 143 * 165 * 165 * 198 * 198 * 165 * 253 * 209 * 209 * 220 * 231 * 286 * 253
def wew3 : ℕ := weix * 286 * 275 * 253 * 308 * 297 * 297 * 341 * 374 * 330 * 374 * 330 * 407 * 396 * 429 * 473 * 473 * 495 * 473
def wg1 : ℕ := 1 * 2

def hacg := R3 wacg 174 [[178,190],[176],[],[198],[174,186,198],[180,198],[],[],[196],[176,198],[168],[188,196,220],[208],[],[186,202,224],[204,216,218],[],[222],[226],[220],[196],[228],[],[],[208],[204,214],[198],[224],[226,244],[202,216,218,222,236],[],[240,248],[242,258],[230],[],[],[214],[],[226,232,234],[],[244],[],[234],[248],[248],[234,252,258,270,282],[244],[256],[],[252,254],[],[266,272],[],[],[],[],[256],[],[],[],[258],[],[202],[],[],[202],[],[174,204],[194],[],[],[176,198,204],[202],[200,206],[202],[],[],[],[176],[208,212],[198],[198],[],[]] [] (sn 3)
def ha6o := R3 wa6o 106 [[104,110],[100,110],[104,116],[],[],[],[108,122],[114],[122],[],[128],[112,116,130],[114],[],[],[108],[148],[130],[118,138,144],[132,136],[152],[136,138],[134],[144],[144,146,150,156],[],[156],[160,186],[],[],[],[],[150,152],[158],[148],[],[],[146,154],[150,158],[154,156],[156],[170],[146],[194],[],[140,164],[],[164],[150,160],[162],[178,182,184],[],[170,184],[],[],[],[156],[162,174],[174],[170],[168,172,182],[188],[],[192,196],[186,192],[188],[],[],[190,198],[],[],[],[0],[],[138,140],[126,146],[122],[158],[164],[166],[158],[162,192],[174],[],[],[136,152],[148],[162],[],[164],[176],[],[146,150],[],[],[],[]] [(wacg,174)] (S hacg (sn 3))
def ha70 := R3 wa70 110 [[102],[96,106,114],[],[106,112],[122,124],[110,120],[128],[154],[118,144,146],[134,152],[146],[142,144,152],[],[156,158,164],[152,154,174],[162],[146,176],[150],[188],[],[],[150],[166,174],[],[],[152,172],[180,182],[],[],[158],[],[],[],[],[154],[138,140],[164],[158,160,162],[],[146,170],[148],[170],[160,188,194],[162],[190],[160],[],[172,188],[174],[],[186,196],[182,208],[],[],[],[],[164],[144],[178,182],[166,172],[172],[],[164],[188,192],[],[192,194],[],[190,198,202],[190,200],[206],[216,218],[],[212],[],[206],[],[],[],[160,190],[],[192],[190],[],[140,156],[],[],[170],[168],[160],[166,176,178],[178],[158,180],[160],[162,182,190],[200],[],[],[174,182],[178,202],[],[],[],[],[],[],[126],[142],[128],[132],[],[158],[142],[],[],[],[124],[],[114],[110,118],[112],[122],[],[]] [] (sn 3)
def hap := R3 wap 24 [[20],[28],[34],[36],[30,32,40],[30],[36,38,42],[36],[40],[46],[52],[46],[44,56,58],[],[],[56],[],[34],[46],[46,52],[],[46,62],[],[58],[66],[],[42,48,52],[46],[],[],[52],[52],[],[28,40,44],[],[42],[],[42],[],[38],[32,36],[36,44,46],[],[48,62],[],[50],[50],[52,70,74],[],[66],[],[50,62],[70,72],[62],[70],[80],[],[70],[70],[],[62,64,66],[70],[70,72],[84],[66,74],[80,96],[],[],[88,94],[86],[],[94],[],[72,74,94],[68,82],[84],[94],[84,88],[94],[],[],[78],[88],[98],[92],[106],[],[82,84],[88],[94],[104],[96],[98,104],[],[102],[],[80],[74,86,96],[],[86,94],[104],[88,90,106],[118],[102,104,122],[],[124],[],[106,108,118,124],[],[120],[],[136],[120,124,126],[114,130],[126],[122],[],[150],[130],[138],[150],[142,146,158],[],[144],[],[168],[],[],[],[108],[],[90,96],[116],[124,128],[],[116],[],[108,120],[94],[100],[118],[110],[114,132],[136],[120],[],[],[],[0],[],[102],[80,96,102],[],[],[84,96,100],[],[110],[0],[90],[106],[116],[110],[],[],[78],[],[64,68,76],[],[],[60,72],[80],[92],[],[82],[],[40],[],[44],[48],[46],[46,50,56],[],[],[58],[50],[]] [(wa6o,106),(wa70,110)] (S ha6o (S ha70 (sn 3)))
def ha0 := R3 1 1 [[2],[2,4],[4],[4],[4,6,8],[],[8],[8,14],[14],[10],[14],[],[16],[16],[14,16],[16,18],[],[16,18],[22,24,26],[30],[22,26,30],[28,34],[30],[32,36],[],[],[30,32],[36],[36],[40],[],[],[28],[32,34,40],[36,38],[],[38],[36],[],[],[40],[36],[48,50],[],[46],[48],[44,52,56],[62],[],[54],[54],[],[52,54,60],[58],[56,66],[62,68],[66],[],[],[62,74],[64,70],[],[],[70],[80],[68],[102],[90],[92],[98,102],[94],[],[94,102],[],[92],[104,114],[104,110],[],[],[102],[118],[112],[114,120],[],[],[52],[54,62],[],[76],[64],[80],[],[54,56],[],[54],[],[],[0],[20,32,34],[],[28,32],[36],[],[],[30,32],[34],[30],[38],[],[32],[],[20,22],[],[],[],[],[4],[]] [(wap,24)] (S hap (sn 3))
def hbs6 := R6 wbs6 480 [[485,500],[470,480],[495],[465,490,495,515],[495,550],[535],[475,525],[],[545],[510,515,535,580],[545],[560],[],[],[540],[],[],[],[520],[505,515,535],[495,520,550],[495,540],[565],[],[],[],[],[],[],[485],[],[520],[520],[495,505,545],[],[535,540],[],[525],[475,535],[550,570],[],[510],[],[550,590],[545],[520],[595,645],[],[640],[570],[585],[600],[590,600],[615,630,660],[640],[],[635],[635,650],[670],[665],[],[],[],[],[],[505],[],[470],[490],[],[]] [] (sn 6)
def hbjj := R6 wbjj 355 [[365,385,395],[425],[360],[],[],[375,420],[380,425],[435],[415],[405],[],[385,400,420],[],[435],[400,420,450],[455],[470,495],[465],[],[455,485],[435,465],[440,450,465],[],[460],[495],[450],[],[450],[435,480,505,525],[],[0],[515],[480,530],[485],[500],[500],[515],[520],[505],[565],[540],[550,570],[550],[590,615],[555,590],[],[],[585],[600],[],[525],[],[505],[],[],[],[],[],[435],[445,465],[],[455],[445],[460,475],[450],[],[490],[485],[505],[],[],[420,445],[],[]] [(wbs6,480)] (S hbs6 (sn 6))
def hbu9 := R6 wbu9 445 [[490],[510,530],[480],[505,560],[],[525],[515,545,550],[525],[565],[550,600],[580],[560,570,585],[540,575],[],[550],[],[580],[670],[565],[630,650],[680],[625,635],[],[675],[655],[665],[],[],[],[],[],[565,585],[520,535,540],[565],[550],[570,580,595],[615],[],[],[570,605],[625],[],[570],[],[595,615],[580],[],[],[545],[585],[570],[],[535],[565,575],[610],[575],[580],[],[],[535],[555],[495,540,555],[],[],[]] [] (sn 6)
def hb13l := R6 wb13l 540 [[525,555],[530,540],[570],[],[],[525,530],[535,570,580],[580],[590],[550,580],[],[605],[560],[620],[],[],[525,565],[600],[580],[],[575],[],[515,540,560],[555,585],[550,555],[540,640],[],[600,625],[],[575,585],[565,630],[],[620],[605],[],[565],[565,605],[],[560],[],[575],[545,555],[585],[555],[],[],[590,595],[],[],[500,610],[],[],[]] [] (sn 6)
def hb16z := R6 wb16z 535 [[540],[505,545],[545],[],[555],[565],[580],[600,615],[],[620],[550],[565],[640,670],[],[620,630,660],[],[620],[565],[660],[635,660,710],[620,640,670],[],[630],[],[],[625,675],[],[655],[],[650],[645],[],[]] [] (sn 6)
def hb170 := R6 wb170 565 [[540,580],[525,555],[],[560,570],[],[530,540,555],[565],[525],[555,580,615],[],[580,645],[600],[],[565],[],[590,605],[],[],[530],[595,600,625],[],[],[590],[],[575],[605,655],[595],[625],[],[560],[575,615],[615],[575],[635,660],[],[],[],[515,535],[],[555],[]] [] (sn 6)
def hb1zn := R6 wb1zn 950 [[1005],[1015],[995,1045,1050],[1035],[],[1015],[1035,1060],[],[1030,1065],[1045],[990,1015,1035],[],[],[1040,1065],[1070],[],[],[1030],[],[965,990],[1035],[],[1030],[1005],[]] [] (sn 6)
def hb2am := R6 wb2am 1065 [[1100,1105,1210],[1120],[1135],[1125],[],[1145],[1110],[1090,1165],[1175],[1145,1195],[],[],[1125],[1145],[],[]] [] (sn 6)
def hb2do := R6 wb2do 1150 [[1155,1170],[1190],[1135],[1155],[1170],[],[1135,1195],[1190],[1140,1195],[1220],[1160,1215],[1245],[1220],[],[1240],[1230],[1220],[1280],[1240],[],[1185],[1175],[],[]] [] (sn 6)
def hb2is := R6 wb2is 1150 [[1160,1210],[1185],[1245,1255],[],[1190,1230,1285],[1265],[1245],[],[],[1230],[],[1260],[1185,1200,1210,1220],[],[],[],[1190,1225],[],[]] [] (sn 6)
def hb2h4 := R6 wb2h4 1145 [[1130],[1150,1220],[0],[1200,1275],[1210],[],[1180,1260],[1165],[1230],[1265],[1275],[],[]] [(wb2is,1150)] (S hb2is (sn 6))
def hb2t5 := R6 wb2t5 1250 [[1300],[1385],[1385,1390],[1335,1440],[],[1310],[1355,1370,1475],[],[],[1330],[1380,1430],[1435],[1440,1455],[1400],[],[],[1385],[],[]] [] (sn 6)
def hb2mw := R6 wb2mw 1205 [[1270],[1300],[1190,1240],[],[1310],[1360],[1260],[1250,1315],[0],[1285,1330,1355],[1330],[],[1360],[],[]] [(wb2t5,1250)] (S hb2t5 (sn 6))
def hb2k4 := R6 wb2k4 1175 [[1190],[1245,1255],[1205,1250,1260,1270],[0],[1220,1270],[1215,1270],[],[1175,1245],[1305],[],[1245],[],[1250],[],[],[1260],[],[]] [(wb2mw,1205)] (S hb2mw (sn 6))
def hb2gb := R6 wb2gb 1145 [[1145,1185,1200],[0],[1185],[1175,1185,1195],[1195,1210],[],[1170],[],[1210],[],[1185],[],[1200],[1165],[1175,1225],[0],[1145],[1230,1255],[1265,1280],[],[],[1290],[]] [(wb2h4,1145),(wb2k4,1175)] (S hb2h4 (S hb2k4 (sn 6)))
def hb2c3 := R6 wb2c3 1075 [[1110],[1150,1185],[0],[1125,1145,1180],[1130,1180],[],[1140,1145,1155],[1115,1230],[1235],[],[1105],[],[0],[1245],[1145],[1175,1180],[],[],[1140,1155,1180],[],[1140],[],[1220],[],[1170],[]] [(wb2do,1150),(wb2gb,1145)] (S hb2do (S hb2gb (sn 6)))
def hb29f := R6 wb29f 1100 [[1065,1090],[1065,1070,1080,1120],[0],[1060,1140,1160],[1075,1210],[0],[1185],[],[1135],[1110],[],[1145],[1080],[1155],[],[],[1095],[],[1105],[]] [(wb2am,1065),(wb2c3,1075)] (S hb2am (S hb2c3 (sn 6)))
def hb24f := R6 wb24f 1050 [[1075],[1065,1085],[1025,1035,1085,1105,1110],[],[],[1035],[1065,1115],[1100],[],[1110],[],[1020,1065],[],[1075],[1035,1100,1165],[1085],[1170],[1130],[1150],[1165],[1195,1225],[],[],[0],[],[1115],[1035,1075],[],[],[]] [(wb29f,1100)] (S hb29f (sn 6))
def hb2u0 := R6 wb2u0 1365 [[1250,1290],[1310],[],[1305],[1260,1340],[1350],[1315],[1320,1335,1355],[],[1315,1350],[1350],[],[1355,1420],[1280],[],[],[1330],[1380],[1300],[],[]] [] (sn 6)
def hb31h := R6 wb31h 1365 [[1425,1455],[1360,1425],[1525],[],[],[1420,1425],[],[1415],[1395],[1395,1400,1420],[],[],[1450,1530],[],[]] [] (sn 6)
def hb4f2 := R6 wb4f2 1770 [[1785],[1845,1860],[],[1770,1860,1865],[1870,1890],[1815,1820,1870],[],[],[1850],[],[],[],[]] [] (sn 6)
def hb47k := R6 wb47k 1665 [[1695,1735],[1795],[1740],[],[1745,1770],[1815],[1855],[1785],[],[1780,1820],[],[]] [] (sn 6)
def hb45f := R6 wb45f 1755 [[1665,1740],[0],[1765,1770],[1790],[1695],[1765],[],[1695,1765],[],[1800],[1795],[1690],[]] [(wb47k,1665)] (S hb47k (sn 6))
def hb3yr := R6 wb3yr 1790 [[1720],[1700,1710,1715],[],[],[1735,1745,1755],[],[1740],[1750,1765],[],[1760],[1775],[1770,1810],[0],[],[0]] [(wb4f2,1770),(wb45f,1755)] (S hb4f2 (S hb45f (sn 6)))
def hb3rs := R6 wb3rs 1695 [[1645,1685],[1730],[],[1655],[1725,1730],[1605,1710,1790],[],[1670],[1795],[],[0],[]] [(wb3yr,1790)] (S hb3yr (sn 6))
def hb40z := R6 wb40z 1820 [[1685,1710],[],[1765,1780],[],[1715,1765],[],[1720],[1790],[1825],[]] [] (sn 6)
def hb3yt := R6 wb3yt 1695 [[1700,1720,1765,1820],[1645],[1750],[1725],[],[],[1685],[1750],[],[0]] [(wb40z,1820)] (S hb40z (sn 6))
def hb45l := R6 wb45l 1720 [[1785],[1820],[1685],[1795],[1680,1710,1800],[],[],[]] [] (sn 6)
def hb4pq := R6 wb4pq 1835 [[1825,1840,1920],[1830],[1875],[1785,1865,1910],[1900],[],[],[],[],[]] [] (sn 6)
def hb4lx := R6 wb4lx 1805 [[1930],[1890],[1815,1905],[],[1835,1915],[0],[1870],[1905],[1870],[]] [(wb4pq,1835)] (S hb4pq (sn 6))
def hb4nx := R6 wb4nx 1925 [[1770,1890],[1820,1920],[1850],[],[1895],[],[1850],[]] [] (sn 6)
def hb4kn := R6 wb4kn 1785 [[1805,1840],[0],[1810,1880],[],[1850,1920,1925],[],[1910],[1875,1915],[],[],[0]] [(wb4lx,1805),(wb4nx,1925)] (S hb4lx (S hb4nx (sn 6)))
def hb4rw := R6 wb4rw 1870 [[1850,1880,1960],[1815],[2000],[],[1800],[1880,1885],[],[1950],[1990],[],[1765],[]] [] (sn 6)
def hb4yo := R6 wb4yo 2005 [[2020],[2030,2045],[2040],[],[1975,2035],[2055],[2090],[],[]] [] (sn 6)
def hb4vs := R6 wb4vs 1940 [[1940,2000],[2025],[1940],[2020,2045],[1940,2005],[],[0],[],[1900,1910,1980],[],[],[]] [(wb4yo,2005)] (S hb4yo (sn 6))
def hb4uq := R6 wb4uq 1790 [[1840,1915,1940,1970],[1925],[],[1940,1965],[0],[1970],[1995,2000],[],[],[],[1925],[]] [(wb4vs,1940)] (S hb4vs (sn 6))
def hb529 := R6 wb529 2080 [[2045],[2070],[2165],[2140],[2145],[]] [] (sn 6)
def hb51d := R6 wb51d 1995 [[2045],[2040,2080,2160],[2105,2130],[],[2055],[],[0],[]] [(wb529,2080)] (S hb529 (sn 6))
def hb52c := R6 wb52c 2125 [[2045,2060],[2085],[],[2060,2140,2150,2225],[],[],[],[2090],[]] [] (sn 6)
def hb511 := R6 wb511 2025 [[1995,2070,2140],[0],[2075],[2085,2125],[],[0],[1975,2080],[2100],[],[2060],[2170],[]] [(wb51d,1995),(wb52c,2125)] (S hb51d (S hb52c (sn 6)))
def hb50h := R6 wb50h 1970 [[1890,1960,2055,2060],[2025],[0],[2070],[1985,2085],[],[2100],[2135],[],[],[]] [(wb511,2025)] (S hb511 (sn 6))
def hb4yq := R6 wb4yq 2120 [[2035,2065],[2020],[1970,2010],[1975],[1970],[0],[],[1980],[2030,2070],[],[]] [(wb50h,1970)] (S hb50h (sn 6))
def hb4ue := R6 wb4ue 1925 [[1875,1890],[],[2020],[1985],[1945],[2020],[1940],[1935],[1995,2120],[],[0]] [(wb4yq,2120)] (S hb4yq (sn 6))
def hb514 := R6 wb514 2135 [[2135],[2085],[2145],[2085,2160],[],[2115,2195],[],[]] [] (sn 6)
def hb4zh := R6 wb4zh 2020 [[2110],[2080],[2090],[2015,2110],[],[2050,2135],[2085,2125],[],[2160],[],[0]] [(wb514,2135)] (S hb514 (sn 6))
def hb4z5 := R6 wb4z5 2050 [[2000,2055],[],[1960,2020],[1970],[],[2045,2060],[2060],[2050],[],[]] [] (sn 6)
def hb4yb := R6 wb4yb 1985 [[1985],[2005],[2025],[]] [] (sn 6)
def hb4wh := R6 wb4wh 1990 [[1970],[1980,2025],[],[1865,1950,1985,2000],[1940],[2050],[2020],[0],[1970,1980],[2050],[0],[],[0],[]] [(wb4zh,2020),(wb4z5,2050),(wb4yb,1985)] (S hb4zh (S hb4z5 (S hb4yb (sn 6))))
def hb4wj := R6 wb4wj 1965 [[1925,1950,1960],[2025],[2010],[1995],[],[2010],[],[]] [] (sn 6)
def hb4vc := R6 wb4vc 1930 [[1960,1985],[1990,1995],[0],[1990],[],[1965,1995,2060],[0],[1955],[],[]] [(wb4wh,1990),(wb4wj,1965)] (S hb4wh (S hb4wj (sn 6)))
def hb4ut := R6 wb4ut 1880 [[1930,1955],[0],[1925,1950],[2005],[],[]] [(wb4vc,1930)] (S hb4vc (sn 6))
def hb4xh := R6 wb4xh 2025 [[1985],[2025],[1960],[1995,2025,2035],[],[2015],[2035],[2000,2045],[],[],[]] [] (sn 6)
def hb4vi := R6 wb4vi 1965 [[1990],[1930],[1995,2025],[2005],[1950],[],[0]] [(wb4xh,2025)] (S hb4xh (sn 6))
def hb4w1 := R6 wb4w1 1890 [[1960],[2005,2020,2030],[],[],[1990],[1950],[]] [] (sn 6)
def hb4ux := R6 wb4ux 1965 [[1925,1965,1975],[],[0],[1890,1950],[0],[1895,1980],[],[1915],[]] [(wb4vi,1965),(wb4w1,1890)] (S hb4vi (S hb4w1 (sn 6)))
def hb4u0 := R6 wb4u0 1920 [[1975],[1880,1895,1935,1960,1965,2005],[0],[],[],[1850,1925,1935],[],[],[],[0],[2020],[]] [(wb4ut,1880),(wb4ux,1965)] (S hb4ut (S hb4ux (sn 6)))
def hb4py := R6 wb4py 1865 [[1850],[1890,1910,1940],[1930,1935],[],[],[1895],[],[1905],[1955],[1930],[1920,1970],[0],[]] [(wb4u0,1920)] (S hb4u0 (sn 6))
def hb4ov := R6 wb4ov 1845 [[1790,1865],[1885],[1885],[1870,1890],[0],[1965],[1935,1960],[1960],[1815],[1790],[0],[1880],[1925,1955],[0],[],[0]] [(wb4rw,1870),(wb4uq,1790),(wb4ue,1925),(wb4py,1865)] (S hb4rw (S hb4uq (S hb4ue (S hb4py (sn 6)))))
def hb4q0 := R6 wb4q0 1770 [[1830,1895],[1930],[1940,1970],[1830],[1910],[1965],[],[1845],[],[]] [] (sn 6)
def hb4kq := R6 wb4kq 1835 [[1730,1800],[1820],[1880],[1790,1950],[1935],[],[1770,1835],[0],[1950],[],[]] [(wb4q0,1770)] (S hb4q0 (sn 6))
def hb4n6 := R6 wb4n6 1760 [[1820,1850,1870],[],[],[1940],[1885],[1825],[]] [] (sn 6)
def hb4kr := R6 wb4kr 1880 [[1775],[1760,1890],[0],[1885],[1840,1905],[1820],[],[]] [(wb4n6,1760)] (S hb4n6 (sn 6))
def hb4je := R6 wb4je 1840 [[1750,1835,1880],[1800,1875],[1910],[1835],[1845],[0],[1810],[1865],[],[0],[0]] [(wb4ov,1845),(wb4kq,1835),(wb4kr,1880)] (S hb4ov (S hb4kq (S hb4kr (sn 6))))
def hb4jf := R6 wb4jf 1845 [[1780,1820],[],[1820,1855],[],[]] [] (sn 6)
def hb4vl := R6 wb4vl 1885 [[1915,1945,2010],[1940,1965],[],[1945],[],[1935,1980],[],[],[]] [] (sn 6)
def hb4uh := R6 wb4uh 1895 [[1950,1970],[1885,1915,1940],[0],[1955,2005],[1940,1995],[],[],[],[],[]] [(wb4vl,1885)] (S hb4vl (sn 6))
def hb4wx := R6 wb4wx 1975 [[2010],[1945,1950],[2030],[2005],[],[1975],[]] [] (sn 6)
def hb4yy := R6 wb4yy 1960 [[1940,1985],[],[2015],[1990,2065],[2040,2070,2080],[],[],[],[]] [] (sn 6)
def hb4w9 := R6 wb4w9 1895 [[1975,2010],[0],[1980],[1995],[1930,1940],[1960,2060],[0],[],[]] [(wb4wx,1975),(wb4yy,1960)] (S hb4wx (S hb4yy (sn 6)))
def hb50w := R6 wb50w 2075 [[2085],[2065,2075,2110,2115],[2065],[2100],[],[2015,2110],[],[],[],[]] [] (sn 6)
def hb50l := R6 wb50l 2035 [[1980,1995],[2000],[],[2030],[2135],[]] [] (sn 6)
def hb510 := R6 wb510 2105 [[2015],[2035,2120],[2045],[],[2070,2115,2120],[2140],[],[],[]] [] (sn 6)
def hb50f := R6 wb50f 2055 [[1970,2095],[2070,2105],[2080,2130],[2020,2110],[],[],[],[0],[]] [(wb510,2105)] (S hb510 (sn 6))
def hb4z0 := R6 wb4z0 2005 [[1985],[1955],[1960,1985],[2000,2055],[2000,2035],[2025,2075],[2075,2090],[],[],[0],[0],[0],[]] [(wb50w,2075),(wb50l,2035),(wb50f,2055)] (S hb50w (S hb50l (S hb50f (sn 6))))
def hb4wa := R6 wb4wa 1905 [[1910,1950,1985],[],[1890,1935],[2005],[1925,2010],[],[2005],[0],[],[]] [(wb4z0,2005)] (S hb4z0 (sn 6))
def hb4v3 := R6 wb4v3 1965 [[1850],[1895,1905,1945,1975],[0],[0],[],[1945],[1965,2060],[],[]] [(wb4w9,1895),(wb4wa,1905)] (S hb4w9 (S hb4wa (sn 6)))
def hb4tf := R6 wb4tf 1930 [[1905,1910],[1895,1980],[0],[1930,1960,1965],[1900],[1935],[],[],[0],[1865],[]] [(wb4uh,1895),(wb4v3,1965)] (S hb4uh (S hb4v3 (sn 6)))
def hb4r2 := R6 wb4r2 1955 [[1945],[1880,1915],[],[1875],[1920,1930,1945],[],[0],[1890],[1885],[1845,1865],[1925],[],[]] [(wb4tf,1930)] (S hb4tf (sn 6))
def hb4m9 := R6 wb4m9 1830 [[1840],[1815,1845,1860],[],[],[1845,1940],[1840,1875],[],[1955],[0],[]] [(wb4r2,1955)] (S hb4r2 (sn 6))
def hb4nb := R6 wb4nb 1890 [[1805,1835,1880],[1900],[],[],[1740,1835,1930],[],[],[1850,1880],[],[]] [] (sn 6)
def hb4i3 := R6 wb4i3 1800 [[1690,1805,1850],[1835],[1790,1830,1885],[1850],[],[0],[1825,1890],[1860],[],[0],[],[]] [(wb4m9,1830),(wb4nb,1890)] (S hb4m9 (S hb4nb (sn 6)))
def hb4gq := R6 wb4gq 1755 [[1775,1800,1830],[1790,1810,1840,1845,1850],[1825,1855],[],[],[1785,1840],[0],[1815,1890],[],[],[0],[0],[1810],[],[0],[1800],[]] [(wb4kn,1785),(wb4je,1840),(wb4jf,1845),(wb4i3,1800)] (S hb4kn (S hb4je (S hb4jf (S hb4i3 (sn 6)))))
def hb4dp := R6 wb4dp 1685 [[1825,1845],[1755,1800],[0],[1800,1835],[1785,1830],[1745],[1850],[],[1780],[1905],[1810],[],[],[]] [(wb4gq,1755)] (S hb4gq (sn 6))
def hb4fd := R6 wb4fd 1820 [[1750,1765],[1880],[],[1780,1805],[1770,1825],[1780],[],[1715],[],[1845],[]] [] (sn 6)
def hb4s7 := R6 wb4s7 1880 [[1920],[1850,1900,1915,1950],[],[],[1925,1935],[],[],[]] [] (sn 6)
def hb4p8 := R6 wb4p8 1895 [[1880],[1900],[1875],[1855,1880,1940],[1885,1955,2020],[],[],[1920],[],[0],[]] [(wb4s7,1880)] (S hb4s7 (sn 6))
def hb4p9 := R6 wb4p9 1940 [[1845,1885],[],[1920],[1835],[1970],[1895,1975],[1885],[],[1960,1975],[1955],[],[]] [] (sn 6)
def hb4nd := R6 wb4nd 1795 [[1835],[1795,1895,1940],[1830,1855],[1925],[],[],[0],[0]] [(wb4p8,1895),(wb4p9,1940)] (S hb4p8 (S hb4p9 (sn 6)))
def hb4l2 := R6 wb4l2 1860 [[1805,1850],[1795,1810],[0],[1805],[1830,1870],[1885],[],[1875],[],[]] [(wb4nd,1795)] (S hb4nd (sn 6))
def hb4ff := R6 wb4ff 1780 [[1870],[1755,1930],[1790,1840],[1790,1820,1860,1905],[],[],[0],[],[],[1790],[]] [(wb4l2,1860)] (S hb4l2 (sn 6))
def hb47r := R6 wb47r 1750 [[1775],[1755],[1685,1740,1795],[0],[1755,1820],[1735],[],[0],[1730,1780,1850],[1765],[],[0],[1820],[]] [(wb4dp,1685),(wb4fd,1820),(wb4ff,1780)] (S hb4dp (S hb4fd (S hb4ff (sn 6))))
def hb3yu := R6 wb3yu 1715 [[1660,1805],[1765],[1715,1720,1725],[],[0],[1745,1750],[1710,1810],[],[],[0],[]] [(wb45l,1720),(wb47r,1750)] (S hb45l (S hb47r (sn 6)))
def hb47v := R6 wb47v 1680 [[1770],[1705],[1825],[1820],[1815,1840,1875],[1810],[],[],[1740],[]] [] (sn 6)
def hb45p := R6 wb45p 1765 [[1680,1730],[0],[1775],[1685],[1755],[1760,1835],[],[]] [(wb47v,1680)] (S hb47v (sn 6))
def hb43g := R6 wb43g 1795 [[1745,1760,1765],[1700,1730],[],[1725,1745],[],[1760],[],[1745],[1765,1850],[1800],[1740],[],[],[0]] [(wb45p,1765)] (S hb45p (sn 6))
def hb3v7 := R6 wb3v7 1735 [[1670,1725,1760],[1700],[],[1695,1715,1745,1765],[0],[0],[1735],[],[1755,1760],[1795],[0],[1730],[1745],[1840,1865],[],[],[]] [(wb3yt,1695),(wb3yu,1715),(wb43g,1795)] (S hb3yt (S hb3yu (S hb43g (sn 6))))
def hb3n6 := R6 wb3n6 1640 [[1675,1745],[],[1610,1620],[1695,1710],[0],[1685,1705],[1695,1735],[],[0],[],[]] [(wb3rs,1695),(wb3v7,1735)] (S hb3rs (S hb3v7 (sn 6)))
def hb3n7 := R6 wb3n7 1650 [[1850],[1655,1685,1715],[1755],[],[1705],[1685],[],[]] [] (sn 6)
def hb3h2 := R6 wb3h2 1575 [[1560],[1590],[1605],[1635,1695],[1605,1640,1650,1655],[],[0],[0],[1660],[1680],[1700],[1710],[1760],[],[]] [(wb3n6,1640),(wb3n7,1650)] (S hb3n6 (S hb3n7 (sn 6)))
def hb3jo := R6 wb3jo 1645 [[1680],[1610,1625,1680],[1640,1685],[1715],[],[1715],[1750],[1660],[],[],[1640],[1680,1715],[],[]] [] (sn 6)
def hb3cw := R6 wb3cw 1535 [[1575,1625],[1520],[1600],[1575,1635,1645],[0],[1595],[1565,1645],[],[0],[1665,1710],[],[1655],[1635],[],[1560,1630],[],[1565],[]] [(wb3h2,1575),(wb3jo,1645)] (S hb3h2 (S hb3jo (sn 6)))
def hb3ij := R6 wb3ij 1670 [[1655],[1695],[1675,1735],[1725],[],[1630],[1695],[1715],[]] [] (sn 6)
def hb3eu := R6 wb3eu 1665 [[1575,1660],[1605,1660],[],[1680],[1615],[],[1595,1605],[1595,1670],[1585,1600],[],[1575],[1620,1630],[],[],[0],[]] [(wb3ij,1670)] (S hb3ij (sn 6))
def hb4h1 := R6 wb4h1 1765 [[1775,1905],[1895],[1835],[],[1705],[1785,1835,1870],[1830],[],[1860],[],[]] [] (sn 6)
def hb4jx := R6 wb4jx 1915 [[1825],[1830],[1735,1900],[],[1875],[]] [] (sn 6)
def hb4ig := R6 wb4ig 1720 [[1845,1900,1915],[1865],[1940],[1835],[],[1850],[1800],[],[0]] [(wb4jx,1915)] (S hb4jx (sn 6))
def hb4c5 := R6 wb4c5 1760 [[1745],[1775,1790,1890],[],[],[1765,1835],[0],[1720,1805,1875],[0],[],[1785,1800],[],[1775],[1845,1860],[],[]] [(wb4h1,1765),(wb4ig,1720)] (S hb4h1 (S hb4ig (sn 6)))
def hb4fn := R6 wb4fn 1810 [[1770,1840],[1840],[],[1830],[1850,1865],[1740,1875],[],[1875],[1810],[1850],[1865],[],[]] [] (sn 6)
def hb43j := R6 wb43j 1805 [[1665],[1610,1740,1830],[1825],[1760,1790,1870],[0],[1860],[1810],[0],[1770],[],[],[1710],[]] [(wb4c5,1760),(wb4fn,1810)] (S hb4c5 (S hb4fn (sn 6)))
def hb3tn := R6 wb3tn 1680 [[1670,1680],[1735],[1735,1760],[1790,1820],[],[1710,1805,1840],[],[0],[1735],[1815],[],[],[]] [(wb43j,1805)] (S hb43j (sn 6))
def hb3to := R6 wb3to 1685 [[1680,1715],[1695,1755],[1750,1830],[1745],[],[1715,1755],[1765],[],[1755,1760],[],[],[],[]] [] (sn 6)
def hb4a7 := R6 wb4a7 1700 [[1740],[1725],[1705,1755,1795],[],[1730],[],[1825],[]] [] (sn 6)
def hb45t := R6 wb45t 1685 [[1710,1785],[1730],[1830],[1855],[],[1700,1705,1735],[0],[1810],[1815],[1830],[],[1705,1755],[],[]] [(wb4a7,1700)] (S hb4a7 (sn 6))
def hb3tq := R6 wb3tq 1745 [[1740,1775],[],[1680],[1705],[1740],[1685],[1685,1765,1825],[0],[],[1765,1770,1780],[],[],[1830],[]] [(wb45t,1685)] (S hb45t (sn 6))
def hb3os := R6 wb3os 1710 [[1665],[1660,1715,1745],[1670],[1725],[],[1630,1680,1685],[1745],[],[0],[0],[1735,1745],[],[0]] [(wb3tn,1680),(wb3to,1685),(wb3tq,1745)] (S hb3tn (S hb3to (S hb3tq (sn 6))))
def hb4fv := R6 wb4fv 1810 [[1760,1855,1870],[],[1780,1785],[],[1865],[1840],[],[1835,1875,1895],[1875],[],[1785],[],[]] [] (sn 6)
def hb489 := R6 wb489 1795 [[1725],[1665,1785],[],[1810,1820],[1760,1790,1875],[],[1820],[],[1860],[],[1810],[0]] [(wb4fv,1810)] (S hb4fv (sn 6))
def hb3qh := R6 wb3qh 1670 [[1725],[1705],[1720,1745],[],[1720],[1690,1750],[],[1645,1720],[1735],[1815],[1750,1795],[1805],[],[0],[]] [(wb489,1795)] (S hb489 (sn 6))
def hb3x7 := R6 wb3x7 1660 [[1655,1675],[],[1705,1795],[],[1690,1765],[1750],[],[1780,1820],[1730,1790],[1795,1820],[],[],[],[]] [] (sn 6)
def hb3x9 := R6 wb3x9 1760 [[1665,1715],[],[1745,1765,1785],[1745],[],[1730,1750],[1805],[1715],[],[],[1780],[]] [] (sn 6)
def hb3vj := R6 wb3vj 1680 [[1645,1660,1755,1760],[1695],[1705,1790],[1730,1790,1795],[1770],[],[],[1725],[1715],[],[1805],[],[0],[1780],[],[0]] [(wb3x7,1660),(wb3x9,1760)] (S hb3x7 (S hb3x9 (sn 6)))
def hb3vl := R6 wb3vl 1720 [[1745,1755],[1735],[1785,1800,1825],[1705],[1720,1820],[1745],[],[],[],[],[1670,1740],[1700],[],[]] [] (sn 6)
def hb3tx := R6 wb3tx 1720 [[1745],[1650],[1675,1715],[1755],[1675],[],[1740,1755],[],[]] [] (sn 6)
def hb3s5 := R6 wb3s5 1710 [[1610,1715,1720],[1735],[1815],[1670,1760],[1715,1780],[1760],[],[],[],[],[0]] [(wb3tx,1720)] (S hb3tx (sn 6))
def hb3ne := R6 wb3ne 1655 [[1690,1695,1710,1725,1760],[1660],[],[],[0],[1720],[1645],[1655],[],[1670,1725],[0],[1605,1630,1710],[],[1620,1700],[1680,1705],[0],[],[1720],[0],[0]] [(wb3os,1710),(wb3qh,1670),(wb3vj,1680),(wb3vl,1720),(wb3s5,1710)] (S hb3os (S hb3qh (S hb3vj (S hb3vl (S hb3s5 (sn 6))))))
def hb3cy := R6 wb3cy 1545 [[1555,1585],[1580,1665],[],[0],[1585],[1630],[1660,1675],[1650,1655],[1705],[],[],[1570],[1650],[1695],[1675],[1655,1730],[0],[]] [(wb3eu,1665),(wb3ne,1655)] (S hb3eu (S hb3ne (sn 6)))
def hb394 := R6 wb394 1500 [[1535],[1505,1595],[1645],[1530,1535,1545],[1510,1535],[],[1535,1615],[0],[],[1505,1515],[],[1545],[0],[],[]] [(wb3cw,1535),(wb3cy,1545)] (S hb3cw (S hb3cy (sn 6)))
def hb36s := R6 wb36s 1460 [[1555,1595],[1520,1625],[],[1465,1495,1500,1580],[1555],[],[1555,1610],[1440],[],[],[0],[],[]] [(wb394,1500)] (S hb394 (sn 6))
def hb36u := R6 wb36u 1475 [[1370,1460,1475,1485],[1505,1530],[],[],[1540],[],[1465],[1600],[1520],[],[]] [] (sn 6)
def hb35o := R6 wb35o 1480 [[1450,1495],[1505],[],[1460,1465,1475,1500],[0],[1495,1510],[1510],[],[],[0],[1545],[1495,1565],[],[1585],[]] [(wb36s,1460),(wb36u,1475)] (S hb36s (S hb36u (sn 6)))
def hb34e := R6 wb34e 1450 [[1480,1530],[1480,1490,1545],[0],[],[1510],[1450,1530,1545],[1515],[],[],[1480,1545],[],[],[1460,1495],[],[]] [(wb35o,1480)] (S hb35o (sn 6))
def hb2zy := R6 wb2zy 1440 [[1380],[1390],[1365,1395],[0],[1360,1460],[1475],[1345],[1390],[],[1395,1495],[1385],[1450,1510,1530],[0],[1445],[1530],[],[],[1435],[]] [(wb31h,1365),(wb34e,1450)] (S hb31h (S hb34e (sn 6)))
def hb3g4 := R6 wb3g4 1625 [[1570,1590,1620],[1590],[1615],[],[1585],[1630,1665],[],[1675],[1610],[],[]] [] (sn 6)
def hb3ce := R6 wb3ce 1520 [[1495,1550,1640],[1555,1585],[1585,1600],[1580,1625],[1610],[1630],[1560],[1605],[],[0],[],[],[1610],[],[1605],[1585],[]] [(wb3g4,1625)] (S hb3g4 (sn 6))
def hb3ch := R6 wb3ch 1580 [[1550],[1575,1610],[],[1595,1630],[],[1560,1590,1640],[1660],[],[],[1590,1600],[1700],[1740],[],[]] [] (sn 6)
def hb3be := R6 wb3be 1590 [[1535,1570],[1655],[],[1560],[1485,1505,1580],[1525,1620],[],[1585],[],[],[]] [] (sn 6)
def hb3a3 := R6 wb3a3 1610 [[1515,1605],[1495,1565],[1580],[1540,1560],[],[1575],[],[1505],[],[1520,1580,1590],[1600],[1520,1565,1570,1580],[0],[],[1690],[],[0],[],[0]] [(wb3ce,1520),(wb3ch,1580),(wb3be,1590)] (S hb3ce (S hb3ch (S hb3be (sn 6))))
def hb36f := R6 wb36f 1460 [[1535,1540],[1445],[1485,1510],[1505],[1510,1540],[1515,1560],[],[1550],[],[1535],[1525],[],[1515],[1545,1580,1610],[],[],[0],[]] [(wb3a3,1610)] (S hb3a3 (sn 6))
def hb3ck := R6 wb3ck 1525 [[1540,1575,1610],[1575],[1600,1635],[],[],[1515,1525],[],[1550],[],[]] [] (sn 6)
def hb48f := R6 wb48f 1725 [[1845],[1795],[1760,1765,1780,1790],[],[1815],[],[1810],[],[]] [] (sn 6)
def hb3zi := R6 wb3zi 1800 [[1790],[1755],[1745],[1725,1805],[0],[1765,1790],[],[1740,1850],[1760,1800],[1785],[1795],[],[],[]] [(wb48f,1725)] (S hb48f (sn 6))
def hb3ng := R6 wb3ng 1575 [[1585,1630],[1675,1690],[1640],[1695,1720],[1680,1720],[1695,1720],[1710],[],[1800],[0],[],[1700],[],[],[]] [(wb3zi,1800)] (S hb3zi (sn 6))
def hb4ak := R6 wb4ak 1845 [[1785,1855],[],[1705],[1770,1895],[],[1740,1815],[1835],[],[1810],[1900],[1870],[]] [] (sn 6)
def hb445 := R6 wb445 1755 [[1700],[1735,1745,1800],[1780,1815,1845],[1840],[],[1725,1835],[],[1810],[1880],[],[0],[],[]] [(wb4ak,1845)] (S hb4ak (sn 6))
def hb4mo := R6 wb4mo 1825 [[1840],[1930],[1825,1875,1965],[1925],[1825],[1930],[],[1830],[],[]] [] (sn 6)
def hb4k8 := R6 wb4k8 1830 [[1740,1815],[1810,1825],[1780,1875,1935],[1875],[],[1820],[1885,1910],[],[],[],[0],[1855],[]] [(wb4mo,1825)] (S hb4mo (sn 6))
def hb4g4 := R6 wb4g4 1875 [[1795],[1945],[1730],[1795,1940],[],[]] [] (sn 6)
def hb4cn := R6 wb4cn 1775 [[1780],[1835,1855,1875],[1810,1825],[1780,1810],[1820],[],[],[],[1805],[1825],[1775,1830],[],[0],[0]] [(wb4k8,1830),(wb4g4,1875)] (S hb4k8 (S hb4g4 (sn 6)))
def hb468 := R6 wb468 1675 [[1770,1775],[1745,1765,1785,1830],[1725],[],[],[1805],[1835],[],[],[]] [] (sn 6)
def hb46a := R6 wb46a 1750 [[1775],[1760,1770,1805],[],[],[1735,1800],[1825],[],[]] [] (sn 6)
def hb3zj := R6 wb3zj 1715 [[1665,1670],[],[1710,1755,1765],[],[0],[1650,1675,1685,1750],[1705],[1730],[1775,1780],[0],[1850],[],[0],[1740],[],[0]] [(wb445,1755),(wb4cn,1775),(wb468,1675),(wb46a,1750)] (S hb445 (S hb4cn (S hb468 (S hb46a (sn 6)))))
def hb41z := R6 wb41z 1710 [[1695,1765,1780],[1675,1745],[1750],[],[1695],[1775],[1830],[1855],[],[],[]] [] (sn 6)
def hb3vs := R6 wb3vs 1700 [[1735],[1715,1725,1745],[0],[1660,1700,1735],[1725],[1765],[1815],[],[],[],[1710,1755,1760,1840],[0],[],[],[1695],[]] [(wb3zj,1715),(wb41z,1710)] (S hb3zj (S hb41z (sn 6)))
def hb3ql := R6 wb3ql 1625 [[1660,1700,1705],[1710],[1650,1700,1710],[],[0],[1760],[],[1710],[],[1670,1725],[1745],[1670],[1720],[],[]] [(wb3vs,1700)] (S hb3vs (sn 6))
def hb3zo := R6 wb3zo 1715 [[1705],[1635],[1760],[1755],[1710,1760],[1725],[1795],[],[]] [] (sn 6)
def hb3xj := R6 wb3xj 1685 [[1640,1715],[1670],[1790],[1785],[1705],[1830],[],[0]] [(wb3zo,1715)] (S hb3zo (sn 6))
def hb3qo := R6 wb3qo 1575 [[1715,1745],[1735],[1620],[1685,1745],[0],[1645,1710],[1665,1705,1715],[1740],[],[],[],[],[]] [(wb3xj,1685)] (S hb3xj (sn 6))
def hb3ir := R6 wb3ir 1610 [[1610],[1600,1625,1700],[1635,1700],[1575],[0],[1650],[1595,1605,1680],[1625],[0],[1690,1735],[],[],[1575,1660,1675],[0],[],[],[],[]] [(wb3ng,1575),(wb3ql,1625),(wb3qo,1575)] (S hb3ng (S hb3ql (S hb3qo (sn 6))))
def hb3ga := R6 wb3ga 1540 [[1515,1670],[],[1610,1645],[0],[1690],[1595,1630,1655],[1660],[],[1610],[1635],[1590],[],[]] [(wb3ir,1610)] (S hb3ir (sn 6))
def hb428 := R6 wb428 1715 [[1680,1710],[],[1725,1730],[1720,1745],[],[1720],[1715,1755,1780],[],[1775],[],[1745],[],[]] [] (sn 6)
def hb3xn := R6 wb3xn 1675 [[1720,1775],[1850],[],[1650,1750],[],[1750],[1695],[1620],[]] [] (sn 6)
def hb3u6 := R6 wb3u6 1620 [[1675],[1665,1675,1745],[1670,1760],[1720],[1670],[1735],[],[],[0],[1680],[1720],[]] [(wb3xn,1675)] (S hb3xn (sn 6))
def hb3u7 := R6 wb3u7 1715 [[1720,1725],[],[1685,1695],[],[1640,1685],[],[1705],[1630],[1750,1760,1835],[1870],[],[],[]] [] (sn 6)
def hb3nj := R6 wb3nj 1625 [[1630,1655,1660,1680,1710],[],[],[],[],[1610],[1675,1710],[1605,1620,1715],[1715],[1660],[1725,1740],[],[1715],[0],[0],[0],[]] [(wb428,1715),(wb3u6,1620),(wb3u7,1715)] (S hb428 (S hb3u6 (S hb3u7 (sn 6))))
def hb3k5 := R6 wb3k5 1610 [[1615],[1640],[1615,1645,1705],[],[],[1620,1685],[1640,1775],[],[],[1740],[]] [] (sn 6)
def hb3ea := R6 wb3ea 1570 [[1550,1575,1590],[],[1550],[1555],[1645],[1585,1610,1640],[1645],[1545,1650],[1625],[0],[1645],[],[0],[],[]] [(wb3nj,1625),(wb3k5,1610)] (S hb3nj (S hb3k5 (sn 6)))
def hb3dd := R6 wb3dd 1620 [[1555,1570],[1615,1630],[1540,1580,1625],[0],[1545],[1610],[1615],[],[],[1530],[],[0]] [(wb3ga,1540),(wb3ea,1570)] (S hb3ga (S hb3ea (sn 6)))
def hb4sz := R6 wb4sz 1840 [[1925],[1945],[1930,1950],[1955],[],[]] [] (sn 6)
def hb4qi := R6 wb4qi 1920 [[1920],[1905],[1970],[1840,1845,1905],[0],[1895],[],[1930],[1920],[2050,2080],[],[]] [(wb4sz,1840)] (S hb4sz (sn 6))
def hb4mq := R6 wb4mq 1900 [[1820,1835,1870],[],[1900],[],[1860],[1920],[1875,1920],[1945],[1925],[1910,1955],[],[],[0]] [(wb4qi,1920)] (S hb4qi (sn 6))
def hb4kc := R6 wb4kc 1835 [[1870],[1855,1910],[1895],[],[1875],[1900,1940],[1945],[1975],[],[1780],[]] [] (sn 6)
def hb4hp := R6 wb4hp 1850 [[1860,1870,1880],[],[1840],[],[1810,1835],[1820,1840,1875],[1900],[0],[],[],[0]] [(wb4mq,1900),(wb4kc,1835)] (S hb4mq (S hb4kc (sn 6)))
def hb4ej := R6 wb4ej 1810 [[1755,1765,1775,1825],[1755,1835,1870],[],[],[],[1840],[],[],[1755,1800,1850],[1800],[],[1830],[],[0]] [(wb4hp,1850)] (S hb4hp (sn 6))
def hb42g := R6 wb42g 1760 [[1760,1785],[1720],[1815],[1750,1775],[1695],[1810],[0],[],[]] [(wb4ej,1810)] (S hb4ej (sn 6))
def hb400 := R6 wb400 1680 [[1705,1760],[1720,1770],[1635,1780],[],[],[1765],[1705],[1760],[],[0]] [(wb42g,1760)] (S hb42g (sn 6))
def hb3sf := R6 wb3sf 1710 [[1705],[1670,1705],[1700],[1680,1735],[0],[1700],[1725],[1755],[1735],[],[]] [(wb400,1680)] (S hb400 (sn 6))
def hb3si := R6 wb3si 1735 [[1660,1665],[1715,1720],[],[1720],[1695,1745],[1740],[1735,1775],[],[],[1740,1750],[],[],[]] [] (sn 6)
def hb3qw := R6 wb3qw 1670 [[1650,1720,1735],[1585,1625],[],[1680,1750],[1745],[],[],[],[0]] [(wb3si,1735)] (S hb3si (sn 6))
def hb3k8 := R6 wb3k8 1615 [[1675],[1620],[1635],[1660],[1635,1670,1680],[1675,1710],[1665,1675],[],[1715],[],[0],[0],[1660],[1710],[]] [(wb3sf,1710),(wb3qw,1670)] (S hb3sf (S hb3qw (sn 6)))
def hb3fd := R6 wb3fd 1635 [[1570,1600],[1580],[1655],[1610,1615,1670],[],[0],[1565,1750],[1655],[],[1650],[1715],[],[1620],[]] [(wb3k8,1615)] (S hb3k8 (sn 6))
def hb3cm := R6 wb3cm 1580 [[1520],[1540,1590],[1585,1635],[1590],[],[0],[1620,1630],[1605],[],[1655],[1575,1685],[],[]] [(wb3fd,1635)] (S hb3fd (sn 6))
def hb3a7 := R6 wb3a7 1530 [[1475],[1550],[1535,1540],[],[1525,1530,1580,1635],[0],[1555,1610,1620],[1540],[1500,1580],[],[1495,1590],[],[1650],[],[],[0],[0],[]] [(wb3ck,1525),(wb3dd,1620),(wb3cm,1580)] (S hb3ck (S hb3dd (S hb3cm (sn 6))))
def hb38p := R6 wb38p 1540 [[1460],[1535,1580],[1480],[],[1515],[1505],[]] [] (sn 6)
def hb373 := R6 wb373 1505 [[1465,1495],[1485,1490,1540],[1485],[1545],[],[1490,1510],[1495,1530,1570],[],[0],[1575],[],[1575],[],[0],[1565],[]] [(wb3a7,1530),(wb38p,1540)] (S hb3a7 (S hb38p (sn 6)))
def hb31k := R6 wb31k 1425 [[1360],[1465],[1455],[1475,1505],[],[1520],[1485],[1445,1460,1520],[1415],[],[0],[1475,1505],[1480,1535],[],[1430,1530],[1505],[1450],[],[],[0]] [(wb36f,1460),(wb373,1505)] (S hb36f (S hb373 (sn 6)))
def hb2yt := R6 wb2yt 1340 [[1380,1400],[1395,1405],[1385],[1295],[],[1460],[],[1355,1410,1460],[1365],[1405,1470],[],[1395,1425,1445],[],[0],[],[],[1385],[1390],[]] [(wb31k,1425)] (S hb31k (sn 6))
def hb2xa := R6 wb2xa 1390 [[1290,1320],[1380,1385,1395,1410],[1375],[1380],[],[1325,1340],[1330,1375],[],[1335,1395,1440,1475],[],[],[0],[1315],[],[0],[],[1305,1345],[],[1345],[],[1385],[]] [(wb2zy,1440),(wb2yt,1340)] (S hb2zy (S hb2yt (sn 6)))
def hb2sg := R6 wb2sg 1325 [[1305,1315],[],[1290],[1300,1305],[1275,1315,1330],[1350],[],[1315,1325],[1355],[1390],[0],[1320],[],[1350],[1345],[1270],[],[1310,1325],[1315],[],[]] [(wb2xa,1390)] (S hb2xa (sn 6))
def hb311 := R6 wb311 1460 [[1395],[1425,1440,1450],[1345],[],[1435,1450,1455],[1380],[],[1385],[],[],[1430],[1440],[]] [] (sn 6)
def hb2zl := R6 wb2zl 1355 [[1395],[1390,1405],[1415,1460],[1435],[1475],[1465],[1410,1475],[1400],[1525],[],[],[0],[1415,1440],[],[1470],[]] [(wb311,1460)] (S hb311 (sn 6))
def hb33c := R6 wb33c 1445 [[1425,1490],[1415,1455],[1365],[1485],[],[1370,1410,1460],[],[],[1510],[1505],[1445,1490],[],[1530],[1505],[],[1395],[]] [] (sn 6)
def hb31s := R6 wb31s 1475 [[1430,1455],[1455,1470,1475],[1490],[1405,1470],[],[1525],[],[1400],[1455,1475],[],[],[],[]] [] (sn 6)
def hb2zm := R6 wb2zm 1365 [[1415],[1370,1380],[1440],[1365],[1480],[],[1435],[1390,1450,1475],[1385,1475,1505],[],[],[1440,1445],[],[0],[1470],[1470],[1425],[],[0]] [(wb33c,1445),(wb31s,1475)] (S hb33c (S hb31s (sn 6)))
def hb31v := R6 wb31v 1460 [[1435],[1425],[1430,1480,1490],[1525],[],[],[1375,1400,1450],[],[],[1515],[1475,1515],[],[1500,1530],[1445],[1490,1510],[],[],[]] [] (sn 6)
def hb2xu := R6 wb2xu 1325 [[1315],[1350,1365,1420,1430],[],[1425],[],[1355,1365,1400],[0],[0],[1410],[1380,1385],[1380,1480],[1465],[],[1445,1460],[],[0],[1430,1480],[1425],[1430],[],[],[1375],[]] [(wb2zl,1355),(wb2zm,1365),(wb31v,1460)] (S hb2zl (S hb2zm (S hb31v (sn 6))))
def hb3bk := R6 wb3bk 1600 [[1555,1590,1595],[1640],[],[1650],[],[1550,1555],[1600],[1505],[1565],[1600],[],[1445,1650],[],[1550],[]] [] (sn 6)
def hb380 := R6 wb380 1495 [[1455],[1490,1550,1630],[1455,1520,1525],[],[1505],[1530,1535,1590,1600,1605],[],[],[],[0],[],[],[],[]] [(wb3bk,1600)] (S hb3bk (sn 6))
def hb34w := R6 wb34w 1410 [[1425],[1430,1435,1540],[1430,1500],[1445,1530],[1495,1570],[0],[1465],[1460,1540],[1505],[],[1410],[],[1530],[],[1520],[1460],[],[],[]] [(wb380,1495)] (S hb380 (sn 6))
def hb38w := R6 wb38w 1570 [[1535,1555],[1555],[],[1480],[1500],[1560,1570],[1505],[],[]] [] (sn 6)
def hb34x := R6 wb34x 1415 [[1460,1480],[1400],[1510],[1530,1535],[],[1460],[1450,1560,1570],[1510,1555],[1590],[1490],[1550],[],[],[1595],[],[0],[1430],[]] [(wb38w,1570)] (S hb38w (sn 6))
def hb4d0 := R6 wb4d0 1730 [[1805,1820],[],[1740],[1790,1810],[],[1765,1835],[],[]] [] (sn 6)
def hb491 := R6 wb491 1720 [[1710,1750,1785,1835],[],[1710,1730],[1715,1775],[1735],[],[1765,1780],[],[],[0],[],[]] [(wb4d0,1730)] (S hb4d0 (sn 6))
def hb4d2 := R6 wb4d2 1755 [[1730,1735],[1780],[1720],[1825],[1855],[],[1790],[1735,1835],[],[]] [] (sn 6)
def hb44r := R6 wb44r 1745 [[1665],[1720,1805],[0],[1855],[1715,1755,1775],[],[0],[1700,1745],[],[1715,1765,1865],[],[1795],[],[]] [(wb491,1720),(wb4d2,1755)] (S hb491 (S hb4d2 (sn 6)))
def hb3w7 := R6 wb3w7 1635 [[1625,1645,1750],[1710,1790],[],[1670],[1745,1780],[0],[1715],[1735],[],[],[]] [(wb44r,1745)] (S hb44r (sn 6))
def hb3sk := R6 wb3sk 1610 [[1710,1760,1770],[1635,1690],[0],[1650],[1630],[1805],[],[],[1750,1765],[],[1620,1710,1735],[],[1690],[],[]] [(wb3w7,1635)] (S hb3w7 (sn 6))
def hb3mg := R6 wb3mg 1655 [[1735],[1620],[1635,1655,1670],[1610,1685],[0],[],[1640],[1740],[],[]] [(wb3sk,1610)] (S hb3sk (sn 6))
def hb3mk := R6 wb3mk 1620 [[1640,1660],[1575,1650],[1575],[1705,1715],[],[],[],[1590],[1635],[1655,1700],[1760],[],[]] [] (sn 6)
def hb3j0 := R6 wb3j0 1620 [[1590],[1645],[1560,1570,1620],[1650,1655],[],[],[1605,1625],[1600],[1655],[1625,1705],[],[],[1640],[],[0]] [(wb3mk,1620)] (S hb3mk (sn 6))
def hb3hv := R6 wb3hv 1585 [[1570,1580,1620],[1605,1655],[1630],[],[1620],[1655,1675],[0],[1620],[1600,1640],[],[1620,1710],[],[],[1575],[],[0]] [(wb3mg,1655),(wb3j0,1620)] (S hb3mg (S hb3j0 (sn 6)))
def hb3dm := R6 wb3dm 1645 [[1560],[1550,1600,1610,1675],[1515,1585],[],[1575,1690],[1555],[],[],[],[1575],[1570,1585],[1630],[],[0],[]] [(wb3hv,1585)] (S hb3hv (sn 6))
def hb3b4 := R6 wb3b4 1490 [[1475],[1580],[1545,1585],[1645],[],[1595,1615,1625,1645],[],[1555,1570],[1585,1605,1640],[],[1575],[1620],[],[],[],[],[0]] [(wb3dm,1645)] (S hb3dm (sn 6))
def hb3fo := R6 wb3fo 1580 [[1595],[1555,1620],[1565,1590,1640,1670],[1660,1745],[],[1575],[],[],[],[1705,1715],[],[],[]] [] (sn 6)
def hb4ls := R6 wb4ls 1865 [[1795,1845,1895],[1890],[1720],[1870],[1860,1875],[1865],[],[1830],[],[],[]] [] (sn 6)
def hb4hw := R6 wb4hw 1795 [[1875],[1790,1805],[1820,1855],[],[1785,1865],[],[],[1730,1805,1865],[],[],[0]] [(wb4ls,1865)] (S hb4ls (sn 6))
def hb4rc := R6 wb4rc 1895 [[1885,1950],[],[1780,1860,1880],[],[1890],[1840,1860],[],[2050],[],[]] [] (sn 6)
def hb4qp := R6 wb4qp 1940 [[1870,1895],[1860,1905],[],[1870,1880],[1945,1970],[],[1875],[],[1875],[],[0]] [(wb4rc,1895)] (S hb4rc (sn 6))
def hb4lt := R6 wb4lt 1830 [[1810],[1815],[1820,1835],[1865,1920],[],[],[1835,1855],[],[1830,1860,1930,1940],[],[],[],[0]] [(wb4qp,1940)] (S hb4qp (sn 6))
def hb4b8 := R6 wb4b8 1735 [[1685,1830],[1705,1835],[],[],[1710],[1825],[1795,1835],[0],[1785,1880],[1770],[],[1850],[1830],[0]] [(wb4hw,1795),(wb4lt,1830)] (S hb4hw (S hb4lt (sn 6)))
def hb46w := R6 wb46w 1770 [[1765,1820],[1705,1735],[1670],[1800],[],[0],[1725,1780],[],[]] [(wb4b8,1735)] (S hb4b8 (sn 6))
def hb44t := R6 wb44t 1715 [[1710,1720,1770,1825],[1720,1765],[1775],[],[],[1730],[],[0],[1720],[1800],[]] [(wb46w,1770)] (S hb46w (sn 6))
def hb3y2 := R6 wb3y2 1670 [[1620,1695,1765],[],[1730,1735],[],[1715,1740],[0],[1690,1710,1750],[1770],[1690],[],[],[1830],[1730],[],[]] [(wb44t,1715)] (S hb44t (sn 6))
def hb44v := R6 wb44v 1770 [[1755,1780],[1790],[1700,1780],[],[1815],[1705],[1760,1805],[],[1840],[1755],[1815],[],[]] [] (sn 6)
def hb3y3 := R6 wb3y3 1660 [[1640,1705],[1640,1715],[1770],[0],[1710,1755],[1725],[1755],[],[1715],[1865],[1725,1760],[],[1790],[],[]] [(wb44v,1770)] (S hb44v (sn 6))
def hb3sv := R6 wb3sv 1705 [[1625],[1570,1725],[1660,1685],[0],[1715],[],[]] [(wb3y3,1660)] (S hb3y3 (sn 6))
def hb3mm := R6 wb3mm 1640 [[1700],[1665,1675],[1665],[1615,1705,1730],[1695,1700],[1695],[],[1720],[1665,1670],[],[0],[0],[1685],[],[]] [(wb3y2,1670),(wb3sv,1705)] (S hb3y2 (S hb3sv (sn 6)))
def hb3lh := R6 wb3lh 1595 [[1630,1640,1650],[1635],[1665],[1560,1660],[1650],[],[],[0],[]] [(wb3mm,1640)] (S hb3mm (sn 6))
def hb3hy := R6 wb3hy 1525 [[1600,1640],[],[1590,1625],[1595,1620,1630,1670],[0],[1630],[1655],[1585,1605],[],[1615],[],[1640],[],[],[1630],[]] [(wb3lh,1595)] (S hb3lh (sn 6))
def hb40f := R6 wb40f 1695 [[1695,1710],[1665,1820],[],[1695,1735],[1795],[],[],[1645,1695],[1700,1760],[],[1745],[],[]] [] (sn 6)
def hb49h := R6 wb49h 1710 [[1680,1830],[1770],[1795],[1730],[],[1675],[1835],[]] [] (sn 6)
def hb42v := R6 wb42v 1705 [[1725,1730,1755],[1695,1730,1765],[],[1710,1740,1785],[0],[1810,1835],[],[],[1755],[1800],[],[],[1715],[],[]] [(wb49h,1710)] (S hb49h (sn 6))
def hb3uq := R6 wb3uq 1665 [[1760],[1620,1700,1735],[1670,1695],[1750],[1685],[],[0],[1740],[1680,1705],[1705,1760],[1740],[],[],[0],[1710],[]] [(wb40f,1695),(wb42v,1705)] (S hb40f (S hb42v (sn 6)))
def hb3pp := R6 wb3pp 1635 [[1665,1720],[1655,1740],[1735],[1695,1725],[1695],[],[],[],[1665],[1665],[0]] [(wb3uq,1665)] (S hb3uq (sn 6))
def hb3pq := R6 wb3pq 1645 [[1685,1690],[1625,1705],[1710],[1645,1670],[],[],[1670,1735],[],[1715],[1710],[1765],[1725],[],[]] [] (sn 6)
def hb3i3 := R6 wb3i3 1665 [[1635],[1635],[1640],[1640],[1675,1745],[1675],[],[1615,1630,1635,1645],[1635,1690,1750],[],[1640],[],[],[],[0],[0]] [(wb3pp,1635),(wb3pq,1645)] (S hb3pp (S hb3pq (sn 6)))
def hb3gr := R6 wb3gr 1570 [[1580,1600,1630,1655,1665],[],[1575,1675],[],[],[1625,1650],[1595],[1600],[1695],[],[1630],[],[],[0]] [(wb3i3,1665)] (S hb3i3 (sn 6))
def hb3cu := R6 wb3cu 1550 [[1480,1580,1660],[1605],[1580,1605],[0],[1670],[1525],[0],[],[1650],[1595],[1570,1590,1615],[0],[1525],[],[1615,1640],[1630],[1525],[],[]] [(wb3fo,1580),(wb3hy,1525),(wb3gr,1570)] (S hb3fo (S hb3hy (S hb3gr (sn 6))))
def hb3lp := R6 wb3lp 1640 [[1595,1625],[],[1555,1610,1650],[1675],[],[1680,1735],[1725],[1670],[1710],[1720],[1725],[],[],[]] [] (sn 6)
def hb3gw := R6 wb3gw 1650 [[1535,1615],[1590],[1605],[1600,1640],[1630],[],[0],[1555],[1590],[1635],[1630],[1760],[]] [(wb3lp,1640)] (S hb3lp (sn 6))
def hb3mw := R6 wb3mw 1665 [[1640,1705,1715],[],[1650],[1685,1715],[],[1595,1650],[1725],[],[],[1675],[]] [] (sn 6)
def hb3uw := R6 wb3uw 1655 [[1705,1760],[],[1735,1760],[],[1710,1735],[1705,1710,1780],[],[1875],[],[1795],[1740],[],[]] [] (sn 6)
def hb3my := R6 wb3my 1575 [[1695],[1660,1685,1730],[1635,1665],[1635,1665],[],[],[1675],[1655,1665],[0],[],[],[]] [(wb3uw,1655)] (S hb3uw (sn 6))
def hb3wr := R6 wb3wr 1775 [[1675,1700],[1710],[1735,1765],[],[],[1720,1740,1770],[],[1680],[],[]] [] (sn 6)
def hb3ta := R6 wb3ta 1795 [[1665,1720],[1685,1775],[1620,1720],[1710],[1760],[],[],[0],[1745],[1820],[]] [(wb3wr,1775)] (S hb3wr (sn 6))
def hb3ro := R6 wb3ro 1605 [[1690,1795],[1640,1710],[],[1665,1780],[1645],[],[1710],[],[0]] [(wb3ta,1795)] (S hb3ta (sn 6))
def hb3mz := R6 wb3mz 1600 [[1630,1690],[],[1675],[1605,1675],[0],[1710],[1725],[1745],[1725,1770],[],[1745],[]] [(wb3ro,1605)] (S hb3ro (sn 6))
def hb47f := R6 wb47f 1700 [[1765,1790],[1795],[1765,1850],[1750],[],[1780],[1815],[1750],[1770],[],[1730],[1745],[]] [] (sn 6)
def hb40s := R6 wb40s 1670 [[1755,1800],[1775],[1700,1775],[0],[1790],[1705,1785],[1825],[1745],[],[],[1705,1720],[1680,1760],[],[],[]] [(wb47f,1700)] (S hb47f (sn 6))
def hb3rq := R6 wb3rq 1640 [[1650,1690],[],[1695],[1655,1680],[1650,1730],[],[1615],[],[1735],[1670,1755],[0],[1785],[]] [(wb40s,1670)] (S hb40s (sn 6))
def hb3ls := R6 wb3ls 1630 [[1575,1600,1605],[0],[0],[1725,1745],[1655,1675,1710],[1640,1670],[0],[1695],[],[],[],[]] [(wb3my,1575),(wb3mz,1600),(wb3rq,1640)] (S hb3my (S hb3mz (S hb3rq (sn 6))))
def hb3jj := R6 wb3jj 1595 [[1615],[1615,1630,1700],[1665,1705],[0],[1595],[1615,1740],[],[1650,1675],[],[],[0],[1655,1675],[],[]] [(wb3mw,1665),(wb3ls,1630)] (S hb3mw (S hb3ls (sn 6)))
def hb3ib := R6 wb3ib 1595 [[1595,1640],[0],[1655],[1605],[1610,1645],[1615],[1685],[],[]] [(wb3jj,1595)] (S hb3jj (sn 6))
def hb3en := R6 wb3en 1605 [[1565,1595],[],[1575,1710],[1525,1595],[1570,1620,1685,1705],[],[],[1720],[],[1580],[],[0],[]] [(wb3ib,1595)] (S hb3ib (sn 6))
def hb3dr := R6 wb3dr 1560 [[1550,1595,1605],[1640],[1595,1600,1650,1655],[],[],[0],[1615],[],[1610],[1595],[],[0]] [(wb3gw,1650),(wb3en,1605)] (S hb3gw (S hb3en (sn 6)))
def hb3b5 := R6 wb3b5 1550 [[1505],[1530,1595],[1550],[0],[1535],[1545,1560,1610],[1540],[1595],[],[0],[1570,1610],[1530,1645],[1650],[1660],[1600],[],[],[]] [(wb3cu,1550),(wb3dr,1560)] (S hb3cu (S hb3dr (sn 6)))
def hb37c := R6 wb37c 1465 [[1525],[1510,1515,1580],[1485],[1540],[1490,1550],[0],[0],[1580],[1555],[],[1560],[1550],[]] [(wb3b4,1490),(wb3b5,1550)] (S hb3b4 (S hb3b5 (sn 6)))
def hb35i := R6 wb35i 1430 [[1420,1465],[1595],[1465,1495],[0],[1520,1565],[1550],[1490,1520],[1500],[],[1515],[1495],[],[],[1465],[1460],[1495],[1485],[]] [(wb37c,1465)] (S hb37c (sn 6))
def hb322 := R6 wb322 1425 [[1340],[1395],[1440,1445,1500],[1460],[],[],[1410,1415,1440,1490],[0],[0],[1430,1435,1570],[0],[],[1460,1530,1535],[],[1495],[],[1500],[1505],[1465],[],[]] [(wb34w,1410),(wb34x,1415),(wb35i,1430)] (S hb34w (S hb34x (S hb35i (sn 6))))
def hb2z2 := R6 wb2z2 1400 [[1300,1380],[1420],[1420],[],[1315,1370],[1375,1385],[1355,1380,1400,1415],[1370],[1490],[],[1445,1525],[],[1475],[],[1425],[0],[],[],[1385],[]] [(wb322,1425)] (S hb322 (sn 6))
def hb2vk := R6 wb2vk 1340 [[1310,1320],[],[1315],[1385],[1325,1375],[0],[1315],[1360,1365,1400],[1435],[1420],[1335],[1425],[1375,1460],[1435],[1390],[],[],[1350],[],[0]] [(wb2xu,1325),(wb2z2,1400)] (S hb2xu (S hb2z2 (sn 6)))
def hb2pu := R6 wb2pu 1265 [[1335],[1290],[1270,1290],[1280,1325],[1265],[],[1305],[1265,1310,1355],[1260],[],[],[1305,1340],[1230],[1345,1380],[],[],[0],[]] [(wb2vk,1340)] (S hb2vk (sn 6))
def hb2nw := R6 wb2nw 1275 [[1235,1245],[],[1210,1225,1260,1265],[1315],[1325],[1325,1350],[1305,1310],[],[1200],[],[1310,1315,1335],[],[],[1365],[0],[],[1245,1290],[1290],[],[1280],[1300,1325],[],[0],[0]] [(wb2u0,1365),(wb2sg,1325),(wb2pu,1265)] (S hb2u0 (S hb2sg (S hb2pu (sn 6))))
def hb2nx := R6 wb2nx 1280 [[1280],[1225,1240],[1235],[1235,1270],[],[1275],[],[1285],[1335],[1285,1295,1330],[],[],[1305],[1270],[1330,1350],[],[]] [] (sn 6)
def hb2l3 := R6 wb2l3 1210 [[1215],[1185],[1185,1200,1275,1280],[1310],[1215,1270],[1250],[1275],[1240],[1280],[1295],[],[1260],[1220,1295],[],[1255],[1285],[],[],[0],[0]] [(wb2nw,1275),(wb2nx,1280)] (S hb2nw (S hb2nx (sn 6)))
def hb2h9 := R6 wb2h9 1220 [[1195,1230],[1170],[],[1235,1270],[],[1190,1270],[1200,1210,1215,1245,1300],[1240],[],[0],[1235],[1205],[],[],[],[1240],[]] [(wb2l3,1210)] (S hb2l3 (sn 6))
def hb31g := R6 wb31g 1480 [[1410,1425],[],[1445,1455],[],[1510],[1485],[1510],[1520],[1430,1550],[],[]] [] (sn 6)
def hb2xy := R6 wb2xy 1415 [[1420,1435],[1365],[],[1365,1400,1445],[],[],[1400],[1420],[1420],[1465,1480],[1365,1455],[1390],[1475,1485],[1495,1515],[],[],[],[1445],[],[0]] [(wb31g,1480)] (S hb31g (sn 6))
def hb2vm := R6 wb2vm 1345 [[1330,1360,1460],[1315,1320],[1350],[],[1275,1385],[],[],[1320],[1350],[1360,1405],[1370,1420],[],[],[],[]] [] (sn 6)
def hb2tk := R6 wb2tk 1315 [[1300,1355],[1345],[],[1310,1320],[1330,1345],[1300,1305,1355],[1345,1380,1455],[],[1350],[],[1380],[1285,1380,1415],[1355],[1355],[],[],[0],[],[1410],[],[0],[]] [(wb2xy,1415),(wb2vm,1345)] (S hb2xy (S hb2vm (sn 6)))
def hb2px := R6 wb2px 1220 [[1285,1300],[1265],[1315],[],[1360],[1250,1270],[1305,1315,1340],[1320],[],[0],[1370],[1295,1395],[1380],[1370],[1345],[],[1345,1350],[1415],[1310],[1375],[],[],[]] [(wb2tk,1315)] (S hb2tk (sn 6))
def hb2v1 := R6 wb2v1 1395 [[1340],[1365],[1370],[1365,1410],[1415],[1335],[1375,1395],[],[1305],[],[1390],[]] [] (sn 6)
def hb2rs := R6 wb2rs 1310 [[1300,1310],[1315,1355],[1320],[],[1275],[1270,1305,1335,1395],[1330],[1385],[1350],[1325,1445],[],[],[1365],[],[1340,1345],[1355],[],[1345],[1380],[],[0],[]] [(wb2v1,1395)] (S hb2v1 (sn 6))
def hb2m7 := R6 wb2m7 1225 [[1240,1300],[1290,1300],[],[1215,1250],[1260],[1260,1295,1310,1320],[1275,1285,1325],[],[1345],[1360],[1285],[],[],[],[],[1285,1305,1310],[1315],[],[],[],[],[]] [] (sn 6)
def hb2k8 := R6 wb2k8 1175 [[1235,1265],[1295],[1300],[1225,1240],[1265],[],[1230,1260,1265],[],[1220,1230],[0],[1285,1315],[1270,1310],[],[0],[],[],[1190,1225,1270],[],[0],[1215],[]] [(wb2px,1220),(wb2rs,1310),(wb2m7,1225)] (S hb2px (S hb2rs (S hb2m7 (sn 6))))
def hb2dt := R6 wb2dt 1150 [[1105,1155,1165],[1190,1205],[],[1180,1195],[1185],[1135],[],[1220,1225],[0],[1145,1170,1195],[1270],[1175,1250,1295],[0],[1250,1265],[1225,1330],[],[1255],[],[],[1205],[],[],[],[],[]] [(wb2h9,1220),(wb2k8,1175)] (S hb2h9 (S hb2k8 (sn 6)))
def hb2c8 := R6 wb2c8 1150 [[1095],[1150,1160,1185],[0],[1180],[1100,1170],[1105,1110],[],[1135,1235],[1125],[1205],[1215],[1135],[1235],[],[1165,1205],[1125],[],[1205],[],[1135],[],[1215],[1145],[]] [(wb2dt,1150)] (S hb2dt (sn 6))
def hb29j := R6 wb29j 1140 [[1030],[1045,1100,1140,1155,1160],[],[1120,1190],[1150,1190],[0],[1095,1155],[],[],[1140],[1135,1165],[1170],[1170],[],[1150],[1130],[],[1120],[1095,1135],[],[1185],[],[],[]] [(wb2c8,1150)] (S hb2c8 (sn 6))
def hb257 := R6 wb257 1085 [[1055,1110,1120],[1050,1080],[1050],[1035,1060,1075,1105],[],[],[1100],[],[],[1060],[1110],[1120,1140],[1185],[1120,1170],[1145],[1080],[1095],[1120,1165],[1175],[],[],[],[0],[975],[],[]] [(wb29j,1140)] (S hb29j (sn 6))
def hb22d := R6 wb22d 990 [[1045,1060],[970,1035,1040],[],[],[1020,1030,1050,1060],[1130],[],[1095],[1045,1080],[1070],[],[1100],[],[0],[1005,1015,1085,1120],[],[],[0],[1065],[1075],[1045],[1000,1065],[1100,1150],[1070],[1130],[],[1080],[1110],[],[],[]] [(wb24f,1050),(wb257,1085)] (S hb24f (S hb257 (sn 6)))
def hb2bl := R6 wb2bl 1030 [[1080],[1130,1170],[],[1060],[1075],[1155,1210],[1160],[1115],[],[1210],[1210],[1185,1205],[],[1220],[1195,1265],[],[]] [] (sn 6)
def hb282 := R6 wb282 1125 [[1065,1105],[],[1080],[1150,1165],[1115],[1030,1080],[0],[1110],[1150],[1150],[1145,1150,1155],[1080,1115],[],[1190],[1215],[1110],[1185],[],[],[1090],[1205],[],[]] [(wb2bl,1030)] (S hb2bl (sn 6))
def hb22f := R6 wb22f 1035 [[990,1020,1090],[],[1115],[1035,1065],[970],[1060],[1070],[],[1070,1085],[1110],[1040,1070,1075,1130],[],[],[],[1065,1070,1085,1125],[1130],[1090],[1130],[],[],[1050,1135],[1085],[],[],[0],[],[]] [(wb282,1125)] (S hb282 (sn 6))
def hb21b := R6 wb21b 980 [[1000,1010,1040],[990,1020,1035],[0],[995,1050,1085],[],[1050],[1005,1045],[],[1040,1070,1100],[1070],[965,1100],[],[],[1060],[1050],[],[],[],[0],[1040],[1060],[],[]] [(wb22d,990),(wb22f,1035)] (S hb22d (S hb22f (sn 6)))
def hb2mc := R6 wb2mc 1235 [[1175],[1225,1270],[1275],[],[1235,1305],[],[1260,1290],[1270,1325],[1275],[],[1240],[1235,1290,1315],[1270],[],[1275],[],[],[1300,1340],[1265],[1275],[],[1275],[]] [] (sn 6)
def hb2gp := R6 wb2gp 1200 [[1125,1180,1185,1195],[],[1175,1240],[1165,1190],[],[],[1175,1220],[],[],[1105],[1100,1195],[1200],[],[1210,1245],[1220,1300],[],[1235],[0],[1195],[1195],[],[1200],[]] [(wb2mc,1235)] (S hb2mc (sn 6))
def hb2cg := R6 wb2cg 1160 [[1090],[1120,1130],[1110,1165],[],[1195],[1185],[1190],[1225],[1205],[1240],[1180],[],[1110,1165,1200],[1160,1180],[],[],[1190],[1160],[],[]] [] (sn 6)
def hb2gu := R6 wb2gu 1175 [[1140,1165],[],[1130,1225],[1255],[1260],[1210],[1280,1295],[1200],[1205,1210],[],[1295],[1315],[1300],[],[],[1200],[1195,1210],[],[]] [] (sn 6)
def hb2mg := R6 wb2mg 1195 [[1210,1270],[],[1240,1285],[1245,1315],[1215,1295],[],[],[1285,1325],[],[],[1235,1240,1310],[1300],[1215,1230],[1295],[1290],[],[],[],[]] [] (sn 6)
def hb2jm := R6 wb2jm 1200 [[1170],[1175,1220],[1195,1200,1265],[0],[],[1305],[1235,1255,1260],[],[],[1265],[1215],[],[1285],[]] [(wb2mg,1195)] (S hb2mg (sn 6))
def hb2kp := R6 wb2kp 1215 [[1250],[1195,1210],[1175],[1195,1285],[1230,1255],[1190],[1230],[1325],[],[],[],[1195,1220],[],[]] [] (sn 6)
def hb2kq := R6 wb2kq 1275 [[1180],[1170],[1205,1245],[1245],[1210,1280],[],[1200,1235],[1275],[1285],[1265],[],[],[1210,1310],[],[1215],[]] [] (sn 6)
def hb2g3 := R6 wb2g3 1170 [[1215,1225],[],[1095],[1220],[1200,1215],[0],[1150,1215,1275],[1155],[1280],[1185],[1210,1265,1290],[1230],[1245],[],[],[1250,1285],[],[],[0],[0]] [(wb2jm,1200),(wb2kp,1215),(wb2kq,1275)] (S hb2jm (S hb2kp (S hb2kq (sn 6))))
def hb2bp := R6 wb2bp 1145 [[1095],[1150],[1130,1155],[1200,1210],[],[],[1130,1170],[1110,1170],[1150,1175],[1180],[1170],[1210,1220,1225,1250],[],[],[1185,1240],[1270],[],[],[],[0],[0],[]] [(wb2gu,1175),(wb2g3,1170)] (S hb2gu (S hb2g3 (sn 6)))
def hb285 := R6 wb285 1025 [[1035,1060],[],[1015,1030,1125,1160],[],[],[],[1115],[1160],[1075,1110,1145,1150,1165],[1125,1160],[1160],[1150],[1145,1150,1155],[1175],[],[],[1130],[1165,1200,1240],[],[0],[1160],[],[0],[1120],[],[0],[],[]] [(wb2gp,1200),(wb2cg,1160),(wb2bp,1145)] (S hb2gp (S hb2cg (S hb2bp (sn 6))))
def hb24l := R6 wb24l 1015 [[1020],[1070,1080],[1035],[1030,1110],[],[1090,1095],[],[1125],[],[1035,1100],[],[1025,1090],[0],[1140],[1085,1095],[],[]] [(wb285,1025)] (S hb285 (sn 6))
def hb234 := R6 wb234 1005 [[1020],[1015,1045,1105],[0],[1105],[1035],[1085,1090,1160],[1045,1055],[],[],[],[1055,1120],[],[1050,1100],[],[],[1110],[1060,1095,1145],[1025],[1035],[1150],[],[],[1090],[]] [(wb24l,1015)] (S hb24l (sn 6))
def hb21x := R6 wb21x 1000 [[975,1005,1020],[1015,1050],[],[],[985,1030,1065,1075],[],[1080],[1110],[1055,1115],[1070],[],[],[1005],[1040],[1020,1045,1095],[1065],[],[],[1035,1065],[],[1105],[],[1065],[],[960,1010,1025,1065],[],[],[1025],[],[]] [] (sn 6)
def hb1xs := R6 wb1xs 965 [[890],[1025],[950],[965,1005],[],[950,975],[0],[1005,1030],[950],[985,1055],[1090],[],[980,985],[0],[995,1000],[980,985],[1005,1070],[0],[1060,1065],[985],[1130],[],[1030,1055],[1045],[],[],[945],[],[0],[]] [(wb1zn,950),(wb21b,980),(wb234,1005),(wb21x,1000)] (S hb1zn (S hb21b (S hb234 (S hb21x (sn 6)))))
def hb1zp := R6 wb1zp 920 [[900,970,1010],[950,960,965,985],[1005,1030],[990],[],[],[990],[1005,1035],[1035],[1005],[1000],[],[1010],[],[],[1060],[920,945],[],[945,970],[1000],[970,975,1065],[1085],[1065,1075],[],[],[],[985],[],[],[970],[],[]] [] (sn 6)
def hb2b2 := R6 wb2b2 1085 [[1090,1150],[1115,1170],[],[1135],[],[1190],[1085,1135,1155,1180],[],[1105,1235],[],[1185],[1160,1235],[],[],[1150,1185],[1190],[],[],[]] [] (sn 6)
def hb2ra := R6 wb2ra 1220 [[1240],[1285],[1290,1295],[1275,1290],[1355],[1310],[],[1315],[],[1255],[1265,1295,1320],[],[1260,1300],[],[],[]] [] (sn 6)
def hb2pi := R6 wb2pi 1215 [[1215,1295],[1185,1220,1250],[1210,1215],[1220,1225,1270],[],[],[],[],[0],[],[1230],[1270],[1275],[1275],[1215,1280],[1225],[],[1235],[]] [(wb2ra,1220)] (S hb2ra (sn 6))
def hb2g6 := R6 wb2g6 1160 [[1115,1180],[1175,1235],[1195,1245],[1230,1250],[],[],[1215,1230,1235],[1285],[1215],[1250],[1245],[1300],[1215,1225,1265],[0],[1220],[1230],[],[1255],[],[],[],[1175],[1180],[],[]] [(wb2pi,1215)] (S hb2pi (sn 6))
def hb23l := R6 wb23l 1005 [[1070],[1035],[1060],[1040],[1075],[1095],[1095,1155],[],[1100],[1060,1075],[1085,1095,1140],[0],[1180],[1095,1125,1165],[],[1095,1160],[],[1115,1160],[],[1185],[1160,1175],[0],[],[1160],[],[1135],[],[]] [(wb2b2,1085),(wb2g6,1160)] (S hb2b2 (S hb2g6 (sn 6)))
def hb20n := R6 wb20n 1000 [[1015,1030],[1025],[1025,1050,1095],[],[],[1050],[1005,1045],[0],[1035,1070],[1020,1030],[980],[1025,1055],[],[1125],[],[],[1025],[1050,1055],[],[1020],[1120],[1115],[],[1020],[1045],[980],[1070],[1115],[]] [(wb23l,1005)] (S hb23l (sn 6))
def hb27r := R6 wb27r 1085 [[1080,1115],[],[1080,1095,1115],[1140],[1090,1125],[1145],[1100,1110,1115,1155],[1170],[1140],[1160],[],[],[],[],[1110],[],[1130],[1130],[],[1055,1060,1115],[],[1145,1150],[1130],[],[],[1090],[1150],[]] [] (sn 6)
def hb215 := R6 wb215 1015 [[1035,1050],[985],[1035],[1015],[1035],[1055,1065],[1020,1025,1050],[],[1030,1100,1110],[1055,1130],[],[1085],[],[],[1085],[1085],[],[1095],[1100],[],[1085],[1085],[1085],[0],[]] [(wb27r,1085)] (S hb27r (sn 6))
def hb1xu := R6 wb1xu 910 [[940],[910,920,945],[960],[970,1030],[985],[980],[965,980,1000,1015],[],[],[0],[],[985],[1025],[1005],[905,955,1015],[1035],[970,1020],[1045],[],[],[980,1005],[980],[995],[],[],[0],[945],[980,1035],[955,975],[],[960,990],[],[],[],[]] [(wb20n,1000),(wb215,1015)] (S hb20n (S hb215 (sn 6)))
def hb1xd := R6 wb1xd 920 [[910,920,935,940],[0],[1040],[],[880,945],[890,940,995],[980],[],[940],[1010],[935],[],[],[955],[940,950],[930],[],[960],[915,970],[],[],[915],[945],[925,950],[910],[945,1000,1030],[],[1015],[],[985],[1000,1035],[],[],[]] [(wb1xu,910)] (S hb1xu (sn 6))
def hb1va := R6 wb1va 975 [[865],[850],[885,905],[],[910,915,940],[],[855,870,930],[925,940],[865],[945],[],[940],[],[940,955],[],[],[965,980],[0],[925],[910,915,990],[895],[],[915],[945],[920,970,1000],[0],[],[],[],[920,925,940,945],[0],[920],[],[970,985],[],[],[]] [(wb1xs,965),(wb1zp,920),(wb1xd,920)] (S hb1xs (S hb1zp (S hb1xd (sn 6))))
def hb1tx := R6 wb1tx 840 [[885,920],[825,885,975],[],[840],[],[0],[870,880],[],[850,890,905],[],[840,890],[],[895],[],[900],[860,905],[865],[885,930],[],[920,925],[915,925,955],[],[945,950,960],[925],[880,915],[],[],[],[970],[],[],[],[860],[870],[]] [(wb1va,975)] (S hb1va (sn 6))
def hb1qc := R6 wb1qc 760 [[805,825],[825],[790,845],[820,825,855],[],[835,855],[900],[],[880],[875],[],[875,895],[],[],[],[835,840],[815],[860,890],[],[870],[840,900,915],[0],[905],[],[825],[],[790,830],[875,920],[],[855],[865,870],[875],[870],[895],[],[875],[],[825],[805],[900],[]] [(wb1tx,840)] (S hb1tx (sn 6))
def hb1s3 := R6 wb1s3 845 [[840,880],[830],[855,895],[890,920],[900],[],[845,900],[],[885],[885,890,900,920],[880],[905],[],[],[870],[880],[],[885,935],[885],[],[870],[],[],[]] [] (sn 6)
def hb1qw := R6 wb1qw 760 [[800,835],[835],[],[825,835,845],[805,835,860],[855],[835,885],[815],[875,905],[],[865],[],[],[875],[825],[],[850,875,900],[],[830],[865],[],[930],[],[830],[],[0]] [(wb1s3,845)] (S hb1s3 (sn 6))
def hb1s8 := R6 wb1s8 825 [[820,840,865],[850],[825],[830],[885],[890],[],[810,840],[],[],[825,835],[],[855],[830,835,865,880],[870],[840],[805,840,845,885,895],[900],[],[890,960],[],[910],[855,885,935],[],[865],[870],[],[],[895],[],[],[],[],[],[]] [] (sn 6)
def hb1q1 := R6 wb1q1 795 [[715,785,835],[760,835],[0],[840],[790,805,845],[825],[],[830],[],[845],[840,905],[845,895],[865,875,900],[895],[900],[],[],[845],[],[],[],[800,825],[810],[815,825],[830,870],[],[895],[790,875],[890],[],[820],[885],[870],[840],[],[0],[850],[],[]] [(wb1qw,760),(wb1s8,825)] (S hb1qw (S hb1s8 (sn 6)))
def hb1p6 := R6 wb1p6 830 [[785,810],[],[745,800,835],[755,790],[805,840,850],[805],[850],[810,880],[825],[],[],[],[805],[850],[],[810,840],[795,815],[800],[790,805,845],[],[845],[890],[],[],[],[820,835],[900],[805],[],[900],[],[750,795],[760,780],[0],[765],[790],[830],[805],[],[0],[735],[745],[]] [(wb1qc,760),(wb1q1,795)] (S hb1qc (S hb1q1 (sn 6)))
def hb1la := R6 wb1la 655 [[615,685],[640,725],[685],[675],[],[690,700],[675,690],[],[660],[680],[],[645,650,655],[],[],[745],[730],[730],[770],[780],[735],[725,750,775],[725],[785,815],[815],[780,830,855],[725,810],[770,780],[],[],[770,785],[],[],[0],[760,800],[830,855],[],[815],[815],[],[],[],[770],[],[735],[],[]] [(wb1p6,830)] (S hb1p6 (sn 6))
def hb1q6 := R6 wb1q6 850 [[795,820],[770],[],[820,825,860],[805],[840],[810,835,860],[790,830],[825,830],[],[900],[880],[885,930],[],[910],[885],[865],[935],[],[],[],[825],[],[785],[],[805,835,875],[],[],[870],[865],[810,840],[840,905],[],[850],[865],[885],[900],[],[875],[]] [] (sn 6)
def hb1mk := R6 wb1mk 650 [[680],[710],[680,770],[],[690,720,765],[695,745],[],[],[735,760],[],[760],[710,790],[725],[740,750,765,805],[765],[740],[785,820],[],[810,845],[],[815],[805],[895],[815],[],[790,845],[790,825],[785],[790],[765],[745,850],[835],[],[0],[800],[],[735,770],[775],[780],[],[],[],[],[],[700,775],[],[690],[710],[]] [(wb1q6,850)] (S hb1q6 (sn 6))
def hb1kq := R6 wb1kq 675 [[615,630],[615],[],[610,660],[],[675],[605,680],[625],[660],[665,675,705],[760],[],[670,680],[],[685,715,725],[],[695],[],[710],[725],[650,680],[730,735,740],[700],[700],[],[],[],[],[650,655,665,700],[650,675],[],[],[665],[],[],[],[]] [] (sn 6)
def hb1io := R6 wb1io 620 [[630],[615,645],[630,650,655],[650],[620,640],[],[],[635],[570,720],[],[665],[],[630,635,675],[650],[],[605,630,655,660],[650,755],[],[645],[725],[655,685],[700],[],[725],[700],[],[],[650,655,660],[],[0],[700],[655],[655,665,680],[],[680],[730],[695],[705,715],[],[715],[],[],[640,650],[635,655],[650],[],[645,665,690],[],[680,685],[680],[],[],[650],[0],[],[0],[650],[]] [(wb1la,655),(wb1mk,650),(wb1kq,675)] (S hb1la (S hb1mk (S hb1kq (sn 6))))
def hbvi := R6 wbvi 555 [[495,510],[500,515],[510],[480,545],[],[550,555],[525],[],[545],[540],[565],[],[],[535],[490],[495,510,515,570],[],[520],[540,555],[535,565,575],[0],[0],[540,570,575],[],[550,560],[],[],[525],[550],[545,560,585],[605],[595,615],[],[605,625],[590,620],[585,615],[635,645],[],[],[690],[630],[],[0],[],[],[590],[545,560],[],[560,615],[],[645],[585],[575,620,625],[],[],[],[],[575],[],[540],[]] [(wb16z,535),(wb170,565),(wb1io,620)] (S hb16z (S hb170 (S hb1io (sn 6))))
def hb15e := R6 wb15e 530 [[525],[540,555],[590],[560],[565],[585],[],[540,565],[],[540,555,570],[],[555],[555],[565,570],[605],[620],[610],[615,645],[610,625],[],[],[],[575],[550,605],[595],[595],[],[],[555,605,615],[550,555,610],[],[],[575,585,605],[620],[],[],[],[565,575],[585],[550],[620],[],[585],[],[590],[565,590],[],[]] [] (sn 6)
def hbsi := R6 wbsi 500 [[475],[455,470],[475,505],[],[465],[],[495],[480,505,545],[480],[500,510],[530],[],[495],[],[],[505,525],[],[510,520,555],[475],[535],[],[475],[525],[],[515,550,555],[545],[],[510],[520,525,530],[555],[],[525,555],[520],[515],[495,545,550,585],[570],[580,590,600],[540],[570,575],[],[],[550,575,600],[],[],[560,580],[],[590,610],[620],[605],[],[],[],[],[],[550,555],[605,620],[],[],[620],[575],[],[],[0],[]] [(wb15e,530)] (S hb15e (sn 6))
def hbql := R6 wbql 480 [[480],[460,500],[415,485],[430,455],[470,515,555],[],[465,505],[480,495],[],[515],[555,565],[],[505,580],[],[],[500,530],[510,515],[505],[525,540,555],[],[0],[600],[540,545,570],[515,550],[580],[595],[],[595],[565,570,575],[],[575,585],[595,600,610],[600],[],[],[],[630],[555],[625],[],[],[],[],[505],[525],[],[490,495,565],[],[],[],[0],[],[515],[545],[],[0]] [(wb13l,540),(wbvi,555),(wbsi,500)] (S hb13l (S hbvi (S hbsi (sn 6))))
def hbnj := R6 wbnj 450 [[430],[425],[405,480],[445,460],[455],[445],[460],[475],[505],[490,510],[485],[510],[],[520],[525,560],[520,525],[],[510,550],[530],[520,525,555],[555],[],[550],[545],[570],[600],[555],[],[],[],[],[],[445,480],[450,470,480],[],[490,520],[],[495],[525],[460,465,485],[530,550],[545,550],[505,540],[565],[],[],[],[],[495,505,510,515],[],[505,520],[490],[],[],[500],[485,505,515],[545],[485,565],[550],[],[],[],[],[520],[540],[535],[],[490],[525,560],[],[],[485],[460,505],[],[],[0]] [(wbql,480)] (S hbql (sn 6))
def hbvo := R6 wbvo 470 [[535],[480,505,515,520],[525,550],[525],[],[],[],[490,525],[495],[465,525,535],[550],[520],[],[],[535],[],[],[475,510,575],[510,550],[475,520,545],[475,560],[540],[535,590],[565],[],[535],[570,600],[],[525,635],[],[530,595],[],[590],[615,660],[],[],[565],[535,580],[],[560],[],[],[],[],[545],[],[520,525],[],[530,540],[565],[],[530],[535],[545],[]] [] (sn 6)
def hbl1 := R6 wbl1 425 [[405,415,445],[425,445],[],[435],[],[405,435],[420],[435],[410,465],[380,405],[],[445],[],[465],[410,445],[405],[455],[],[470,485],[],[450],[445],[455,475],[490,510],[510],[465],[495,525],[510],[],[470],[535],[500],[520],[555],[],[470,510],[0],[535],[510,530],[480,530],[],[530],[570],[],[525],[480],[520,545],[540],[],[510,540],[505,520,525,560],[530,570],[540],[],[560],[],[525,545,560],[565,625],[590],[],[],[],[545,550],[],[505],[555],[600],[555],[],[],[515],[],[],[],[410,445,450],[425],[],[],[],[]] [(wbvo,470)] (S hbvo (sn 6))
def hbk1 := R6 wbk1 370 [[355,425],[395,410,425],[],[345],[420],[420],[405,420,435,450,460],[],[450],[395],[490],[],[395],[440],[450,490],[455],[],[445],[460,470],[450],[],[460,470],[465,490],[],[445,500,505],[0],[500],[465,490],[],[],[505],[515,530,540],[],[535],[530],[560,585],[],[],[470],[525,530,555],[560],[525,595],[560],[],[],[],[520,570],[550],[555,565],[550],[],[],[530],[],[500],[465],[],[0],[],[0],[]] [(wbu9,445),(wbnj,450),(wbl1,425)] (S hbu9 (S hbnj (S hbl1 (sn 6))))
def hbnq := R6 wbnq 410 [[425,435],[430,470],[450],[455,460,495],[445],[],[465,490,495],[],[435,495],[455,475,500],[505],[],[500,530],[],[505],[520,525],[500],[525,540,550],[],[520,525],[550],[540],[560],[],[],[475],[],[],[],[470,475],[],[490,495],[465,500,520],[510,530],[495,530],[495,530],[535],[515,530,535],[520],[555],[],[530],[580],[],[530],[],[525],[550],[530],[],[],[],[545],[],[],[490,515],[500,525],[],[500,525,535],[],[440,505,555],[],[],[500,515,530],[520,530],[],[525,550],[565],[],[],[],[],[],[],[],[],[],[]] [] (sn 6)
def hbts := R6 wbts 480 [[470,520],[],[495,505,515],[],[485],[520],[],[465],[580],[550],[525],[545,550],[540,545,605],[530],[495],[],[530,570,595],[540,555],[],[550],[610],[605],[645],[],[585,595],[590],[515],[580,585],[570,615],[625],[],[],[],[],[615,620],[],[],[605],[],[530,535,550],[],[555,600],[590],[595,605],[],[575],[],[],[560],[585],[550,560],[595],[],[565],[575],[]] [] (sn 6)
def hb12x := R6 wb12x 575 [[550,555],[565,570,595],[],[555,580],[580],[575],[595],[605],[590],[645],[615],[],[],[545,600,610],[490,600,620],[555,660],[575],[570],[585,630],[],[580,620,655],[],[],[605,635],[635,645],[],[],[],[605],[],[],[],[600],[],[550],[590],[640],[595,610,650],[605],[585,640],[605,645],[],[],[],[],[650,655],[615,655],[],[600,615],[610],[640,650],[670],[675],[],[],[],[],[525,555],[520],[605],[],[]] [] (sn 6)
def hbq1 := R6 wbq1 445 [[500],[450,480],[465,475],[],[],[465,500,525],[460,475,485],[],[470,500],[510],[490,505,510],[],[545],[540,550,570],[555],[],[],[515],[],[505],[],[],[510],[500],[540],[495,565],[],[520],[495],[],[480,490],[0],[455,550],[],[525],[505,520],[465],[575,580],[555,580],[],[],[545,565],[],[535,540,550],[565],[],[],[535],[],[505],[530],[555,575],[540],[545],[555],[575,580],[535],[575],[],[585,595],[],[545],[620],[595],[635],[605],[],[0],[460,505],[],[]] [(wbts,480),(wb12x,575)] (S hbts (S hb12x (sn 6)))
def hbn4 := R6 wbn4 415 [[430,450,455],[],[435],[455,480,490],[],[445,470,490],[0],[],[450],[445],[490,495],[520,545],[485],[495,500],[],[],[510],[560],[],[500],[],[465],[505],[445,515],[500],[495],[455,480,515],[],[480,520],[],[],[500,515],[545],[515,535],[],[525,555],[545],[515,575],[570],[560],[570],[570],[640],[610],[],[535,550],[555,600],[],[565],[],[565],[530,590,605],[610],[575,615],[],[625,630],[615],[],[590],[],[],[],[580],[],[505],[],[],[465,480],[],[480,500],[420],[465,495],[],[445,500],[],[],[]] [(wbq1,445)] (S hbq1 (sn 6))
def hbjn := R6 wbjn 355 [[390],[380,400,410],[365,390],[425],[480],[],[395,400],[415],[385,390,415],[415],[460],[430],[475],[540],[450,505],[465],[],[],[],[0],[],[415],[420],[445],[420,435],[465,485],[445],[430],[460,495],[],[465,470,490],[],[],[450,455],[485],[500],[],[490],[],[460,490],[470],[450],[450,480],[455,480,500],[455],[],[],[500],[435],[],[445],[480],[480],[],[],[445],[460],[435,440],[],[460],[],[]] [(wbn4,415)] (S hbn4 (sn 6))
def hbcj := R6 wbcj 265 [[270,295],[290],[320],[305],[300],[],[290],[255,280],[240],[],[280],[360],[290],[305,315],[305,335],[325],[350],[355,365],[345,360,390],[360,380],[],[360],[365,410],[370],[355,385,415],[0],[400],[365,390],[],[380,410,455],[425],[],[410,415],[],[405,445,450],[],[],[425],[440],[405,440,480],[],[],[450],[460],[465],[480],[485],[495,530],[480],[455,475],[495],[],[],[515],[],[415,440],[400],[420,430,445],[500],[],[],[420],[],[440,475],[390,485],[445],[],[],[465],[],[],[390,395],[370,390],[420],[],[380],[410,425],[405],[],[],[430],[],[355,375],[370,380],[],[340,355],[],[350],[385,395],[],[370,405],[430],[375],[],[395],[420],[430],[],[],[360],[],[],[325],[355],[380],[],[]] [(wbjn,355)] (S hbjn (sn 6))
def hbbg := R6 wbbg 240 [[250,255],[],[290],[260,265,285],[265,310],[],[265,305],[],[285,310],[300,315],[285],[275,305,315],[305],[],[],[305],[305,320,345],[330,340],[350,375],[360],[370],[360],[310,350],[325,330,430],[365,395],[355,375,395],[0],[345],[380,395],[445],[],[395],[],[370,385],[0],[385],[380],[390,410,440],[],[420,440,480],[375,400,420],[440,455],[450],[445],[],[],[475],[430,485],[440],[470],[445],[505,510],[515],[525],[],[],[465],[],[410,460],[0],[440],[],[470],[],[],[385,425,430],[435],[],[435],[],[430,445,455],[420,425],[],[],[445],[],[420],[],[390],[335],[],[],[350],[],[],[360],[370],[],[],[],[315,335],[310],[],[],[315,330],[],[300,335],[],[315,320],[],[365],[],[285],[320],[310],[],[0],[]] [(wbjj,355),(wbk1,370),(wbnq,410),(wbcj,265)] (S hbjj (S hbk1 (S hbnq (S hbcj (sn 6)))))
def hbam := R6 wbam 240 [[235,240],[230,245,250],[],[285],[250,285],[265],[255,280],[300],[275,285],[255,310],[315],[315],[315],[290,305],[],[],[290],[],[],[280],[],[260,275],[295,310],[300,305],[305,320],[290,310],[295],[330],[320],[],[285,300],[325],[310,315],[325],[335],[400],[360],[],[],[310],[],[],[],[270,285,300,305],[],[290,310],[290],[],[285,320],[280],[315],[310,315],[320],[340],[],[315,325],[295],[340],[],[295],[355],[330,350],[],[],[],[],[270],[290],[295,300],[285,290],[315,325],[270],[],[285,320],[340],[],[],[325],[325],[285,295,310,330,370],[355],[],[],[],[],[335,355],[],[305],[360],[310],[365],[350],[375],[340,370],[],[365,415],[],[395],[],[],[275],[250],[],[215],[255],[275,280],[],[260],[285],[310],[],[240,250],[260],[],[]] [] (sn 6)
def hb8w := R6 wb8w 175 [[175,185],[],[185],[180],[180,195],[200],[190,235],[220],[],[190],[195,205,230,240,245],[210,230,235],[225,235],[230,240],[210,260],[245,255],[255],[],[],[270],[225,235,240],[250,275],[275],[275],[260],[280,310],[290],[310,315],[290,315],[290],[315],[],[310],[305,310,320,330],[],[335],[],[],[],[300,330,345],[315],[315,320,350],[],[325],[300,330],[],[],[],[295],[],[],[275,280,320],[],[300],[295,305,325],[300,315],[],[340],[315,345],[],[340],[],[310],[],[],[],[],[],[0],[0],[220],[255],[260],[210,260],[250,255,270],[280],[255,295],[],[],[280,320],[],[270],[],[],[],[],[],[],[240],[260],[],[235],[235],[250],[255,265],[],[255],[],[],[195,200],[210],[],[210,220],[200],[210],[230],[225,240],[230],[250,260],[230],[245],[250],[],[255,260,275],[285],[250,290],[280],[260,280],[],[],[],[295],[],[255],[250,275],[],[270],[240],[275,285,320],[310],[295,300,305],[],[325],[305,345],[],[],[],[],[285],[295],[285,290,315],[],[340],[],[275,285],[325],[350],[],[],[],[210],[225],[220],[230],[]] [(wbbg,240),(wbam,240)] (S hbbg (S hbam (sn 6)))
def hb3 := R6 wb3 4 [[5],[10],[10],[15],[15,20],[20],[15,20,25],[20],[25],[],[],[20,30],[],[30],[30],[40],[40,45],[40,45,50],[55,60],[50,70],[45],[65],[65,70],[65],[85],[],[],[50,60,65],[],[70],[75],[70],[60,80],[],[],[],[45,50,55],[],[50],[50,55,60],[75],[75],[80,85],[70],[85,90],[90],[95],[85,110],[100],[100,125],[125,130],[],[145],[140],[130,145],[130,145],[],[],[150],[150,155],[145,165],[160],[170,175],[180],[170,180],[],[175,190],[185],[180],[230],[215],[195,200],[],[],[],[0],[150],[165,175],[190],[155],[],[150,175],[],[],[165],[],[],[105],[],[80,90,95],[95],[90],[95,100],[85],[115],[115,125],[],[105],[145],[135,155],[150],[140,150],[],[155],[170],[170],[165,185],[],[],[160],[],[120],[130],[125],[],[80,95,105],[115],[],[],[],[105,110],[105],[100,105,120],[],[105],[105],[105,135],[],[],[90,95,110],[90],[120],[115],[90],[130],[],[125],[],[125],[],[],[],[],[],[],[35,55],[55],[50,55,80],[50,60,65],[70],[],[65],[80],[105],[65,80],[],[90],[],[70],[],[70],[50,65],[70],[],[60],[80],[],[45,70],[50,70],[85],[70,80],[85],[80],[90,100],[],[],[],[55,70],[60,65],[95],[75,80,100],[85],[],[70],[80,100],[105,115],[110,115],[],[110],[115,130],[],[140],[],[110],[],[],[100],[90,100],[],[75,95],[],[],[70,80,85,90],[],[],[],[],[50,85],[70,75],[90],[75],[],[75,95],[],[],[70],[70],[90],[],[60],[65,80],[85],[60],[75],[100],[100],[],[75,95],[70,80],[65,80],[85,95],[105],[],[],[100],[90],[],[],[80],[95],[],[45],[50],[55],[60],[85],[],[40,50],[65],[55],[],[65],[],[30],[40,50],[],[50],[45],[50],[60],[65],[],[]] [(wb8w,175)] (S hb8w (sn 6))
def hb0 := R6 1 1 [[2,3,4,5],[5],[5,10],[10],[15],[15],[5,10],[15],[15,25],[20],[25],[15,35],[30],[],[40],[30,35,55],[35,45,50],[],[50],[40,45,55],[55],[65],[70],[80],[],[50],[50],[70],[60,65],[],[80],[85,95],[75,80,85],[],[85,90,110],[100],[85,100,110],[],[],[],[],[],[],[],[50,70],[],[60,65],[60],[],[70,75],[50,75,85],[90],[],[],[75,80],[90],[100],[],[],[80],[75],[],[],[],[],[30],[],[15,25],[15],[],[],[],[5],[5],[10],[],[0],[5],[10],[]] [(wb3,4)] (S hb3 (sn 6))
def hcpl := R9 wcpl 176 [[208],[224],[216],[208,216],[216],[],[216,232],[248],[240,256,264],[],[216,248],[240],[272],[264,272],[296,320],[312],[280,320],[296,304],[304,328],[320],[304],[],[320,368],[392],[],[336],[360,368],[360],[],[],[],[],[],[264,280,304],[328],[],[312],[312],[280,344],[],[328],[336,352,368],[336],[360],[360],[368],[],[368],[368,376],[328,344],[360],[],[360],[],[320,336],[],[392,400],[416],[480],[440],[448],[376,408],[440],[],[432],[],[],[344],[],[],[],[240,248,264],[288],[264],[],[],[280,296],[312],[288],[296],[],[240,248],[264,304],[272,304,320],[],[280],[320],[312],[288],[],[344],[320,328],[304],[],[304],[312],[352,360],[352,360],[],[344],[416,424],[],[],[],[288],[],[264,272],[],[304],[],[232,240],[248,256,280],[216,264,280],[256],[],[264,288],[280],[272],[296,312],[288],[],[312],[344],[312,336],[320],[344],[],[],[264],[312],[264,280],[336,352],[288],[],[312],[336],[],[288],[352],[288,304],[],[368],[336],[],[256],[280,296],[288],[],[280],[],[],[256],[288,296],[240],[288],[280],[336],[304],[352],[],[304],[320,328],[],[264,320],[],[],[]] [] (sn 9)
def hc4pf := R9 wc4pf 744 [[752,760,832],[800],[808,848],[816,848],[808,832],[],[816],[832],[920],[],[],[784,840],[744,896],[712,824,856],[816],[],[856],[],[],[840],[],[],[736,792,816],[],[760,832],[776,824],[],[744],[760,768,864],[],[864],[792,832,840],[792,856],[],[856],[],[872],[],[],[],[768],[744,784,792],[],[872],[],[],[],[672,720,728,736],[],[],[784,808],[744,768],[],[],[736,792],[],[792],[],[800,832],[856],[],[760,824],[792],[800],[],[864],[]] [] (sn 9)
def hc61l := R9 wc61l 936 [[984],[1048],[968,976,1000,1072],[976],[],[960,1088],[],[968,1016,1064,1112],[1032,1160],[1024,1088],[1064],[],[],[1032],[984,1096],[1136],[],[1088],[1048],[],[1032],[],[1048],[1016,1024],[],[1064],[],[968,992],[],[960],[],[],[1016,1040],[960,1032,1096],[1048],[1080],[1032],[],[1064],[],[1056],[984],[1144],[992,1040],[1120,1160],[1072],[1112],[],[1008],[1120,1136],[],[1112],[1160],[1152],[1048,1160],[1120,1200],[1248],[],[],[],[],[]] [] (sn 9)
def hc5lp := R9 wc5lp 864 [[872],[968],[920],[888],[976],[912,984],[928],[992],[952],[992],[960,1024],[1032],[1072],[1048],[1016],[],[],[936,944,960,1016],[0],[976,1008],[],[],[952],[],[912,968,992,1008],[1008],[],[1072],[1040],[],[968,976,1040],[1064],[1024],[],[1048],[],[1032,1048],[1048],[1016,1040],[],[984],[1032,1128],[968,1048,1056],[],[],[1104,1144],[1032],[1048],[],[1032,1040,1064],[1072],[],[1064],[1136],[],[],[1128],[],[],[992],[]] [(wc61l,936)] (S hc61l (sn 9))
def hc5c4 := R9 wc5c4 856 [[808,856],[856],[880],[968],[],[856],[872],[856,864],[880],[904,952],[880],[1000],[936],[928],[936,992],[984],[1048],[],[1000],[960,1000,1048],[],[992,1008],[984,1000],[1024],[],[984,1024],[],[],[976,1080,1088],[984,1040],[],[],[],[1000,1016],[1064],[1008],[1080],[],[],[976],[1056],[992,1072],[],[1032],[984],[1032,1064],[],[1008,1056,1144],[],[1048],[1120],[],[],[920],[],[0]] [(wc5lp,864)] (S hc5lp (sn 9))
def hc4pg := R9 wc4pg 768 [[688,728,792,800],[728,752,776],[],[792],[768,800,824,872],[872],[792,800],[],[784,856],[840,872],[888],[],[832,880,904],[],[],[],[808,824,856,872],[],[832,944],[848,912],[840],[856],[864,904,928],[936],[],[],[856,888],[976],[888],[],[888,944,952],[952],[],[872,1000],[],[992],[968],[],[],[],[],[0],[],[880],[],[800],[800],[840],[808],[808,848],[840],[792],[944],[872,896],[],[],[872],[840],[],[],[816],[],[752],[728],[776,840,848],[],[768,816],[752,800],[],[],[776],[],[],[],[744],[]] [(wc5c4,856)] (S hc5c4 (sn 9))
def hc4mm := R9 wc4mm 728 [[688,744,768],[752],[760,832],[],[784,840],[864],[832],[752],[816],[792],[856],[856,872],[864],[896],[848],[864,880],[824],[880,904,952],[904],[],[],[912],[944,992,1008],[912],[936],[],[],[944],[888,976,1008],[],[920,928,984],[],[960,968],[],[],[896,952],[],[],[976,992],[],[960,992],[1040],[],[952,1032],[968],[],[],[904,912],[],[],[],[],[0],[0]] [(wc4pf,744),(wc4pg,768)] (S hc4pf (S hc4pg (sn 9)))
def hc40p := R9 wc40p 656 [[704],[680,704,744],[],[672,736],[672],[720],[776],[720,736,760],[],[736],[],[688],[],[],[688],[712],[656],[696],[680,688,696,728],[752],[752,792],[],[752],[792],[],[704],[760],[776,784],[768],[800],[776],[864],[784,840],[800,864],[920],[888],[848,888],[944],[],[864],[880,888],[944],[936],[],[880],[],[856],[840,848,856],[912,928],[],[],[832],[928],[824],[],[],[888],[864],[],[728,776],[792,840],[],[776,816],[],[760,864],[800,880],[],[],[872],[792],[776],[944],[800,872],[888],[952],[],[],[840],[768],[776,832],[],[],[776],[720,760],[],[],[0]] [(wc4mm,728)] (S hc4mm (sn 9))
def hc4vp := R9 wc4vp 696 [[792],[728,760,800],[768],[792],[],[848],[],[792,848],[],[720],[768,776],[],[824,896,936],[848],[872],[888],[840,936],[840],[864,920],[904],[896,912],[],[],[904,952],[1024],[920,936],[],[],[],[],[816,856],[848,872],[856],[856,880,960,968],[],[],[],[904],[864],[],[],[840],[],[776],[784,792,848,856],[],[],[],[816,856,904],[],[],[920],[952],[]] [] (sn 9)
def hc3p4 := R9 wc3p4 624 [[616,672],[],[624,648,680],[592],[],[632,640],[672,720],[],[],[592],[664,704],[],[680,736],[688,720],[688,696,704],[728],[704],[672],[760],[696,720,760,768],[0],[776],[752,808],[744,784],[816],[],[752],[],[808],[],[],[760,784,808],[752,768,792],[],[784],[768],[],[],[704,800,816],[808],[],[776],[784],[832,856],[],[824,840],[872],[],[],[824],[792,824],[],[],[],[640,736],[],[],[],[680],[712],[776],[],[],[]] [(wc4vp,696)] (S hc4vp (sn 9))
def hc2uh := R9 wc2uh 496 [[536,576],[600,608],[560],[592],[616],[592,608,616,664],[568],[568],[640],[672,680],[],[632],[],[552,584],[584],[624],[],[],[592],[616,624],[600,632,648,696],[608],[],[640,680],[],[656,696,728],[0],[696],[752],[672,688],[608],[],[],[],[],[704],[632],[608],[672,696],[680,712],[688,696],[],[],[656],[],[656,712],[688,712],[672],[768],[656,720,728],[],[],[],[712],[720],[],[],[0],[],[568],[496],[552,624],[600],[],[576,616,632],[600],[],[608],[672],[576,624],[600],[648,672],[],[],[648],[608,688],[],[616,624,672],[664],[],[688],[704],[704],[696],[688],[712],[736],[744],[],[696],[],[600],[],[]] [(wc40p,656),(wc3p4,624)] (S hc40p (S hc3p4 (sn 9)))
def hc2fn := R9 wc2fn 496 [[464],[496],[496,536,568],[],[472,496],[496,512,520,576],[],[560],[],[584],[544,592],[584,592],[],[584,592,616],[],[],[584],[],[592,600],[504,632],[592,600,624,664],[528,552],[664],[632,648],[],[],[],[600,624],[],[544,584],[],[632],[],[592,632],[600,664],[],[584,648,720],[664],[616,672],[664],[],[],[608],[],[],[544,616,648],[576,600],[632],[632,648],[],[592],[664],[632,664],[],[616,696],[],[],[664],[],[544,632],[616,680],[632,648,656,688],[664],[],[672],[],[],[632,720],[712],[],[664],[704,744],[],[736],[720],[],[],[],[],[],[],[584],[],[512],[568],[648],[],[0],[504,536],[504,568],[536,544],[576],[560],[],[536,552,568],[552,560],[536,560],[536],[616],[],[],[520],[600,624],[576],[],[600],[],[],[536],[512],[],[512,544],[528],[],[528],[],[]] [(wc2uh,496)] (S hc2uh (sn 9))
def hc3p8 := R9 wc3p8 640 [[600],[568],[592,608,656,664],[592,624],[608,656],[],[632,696],[],[],[],[648],[640],[648],[640],[],[600,608,664,704],[],[608],[648,672,696],[],[640,672],[744],[704],[],[704],[680],[712],[696],[664],[760],[816,824],[768],[],[800],[784],[],[648,744],[664],[648,680,752],[720],[],[656],[728],[744],[792],[704],[],[664,672,680],[760],[],[672,696,736],[],[],[],[],[],[],[640,672],[680,696,752],[],[],[712],[648],[672],[704],[728],[712,720],[792],[760],[],[],[608,624,656,696,704],[696],[],[],[696],[632],[],[664,712],[664],[640,648,744],[],[],[672],[],[672],[672,704],[],[720],[784],[],[664],[728],[],[632,712],[],[648],[]] [] (sn 9)
def hc2c8 := R9 wc2c8 456 [[472],[496,504],[],[480],[472,496,536],[],[504],[520,536],[],[504,512],[640],[],[568],[544,592],[],[560],[632],[568,640],[],[],[504,512],[],[552],[552],[552],[496,544,600],[544,568,608],[],[],[],[608],[528,568,616],[600],[560,632,640],[],[584,632],[656],[],[592,688],[],[608],[592],[],[0],[576],[],[584],[584,608,624],[600,616,624,632],[],[576,608,656],[640,648,672],[648,672],[672],[672],[624],[],[],[608,728],[616,656,672],[632,720],[648],[760],[],[664],[],[],[],[],[680],[648],[640,680],[],[],[672],[],[],[608,648],[584],[656],[656],[],[],[672],[],[584],[],[600,624],[],[],[]] [(wc3p8,640)] (S hc3p8 (sn 9))
def hc4c6 := R9 wc4c6 712 [[632,648],[672],[672,688],[704],[],[760],[704,712],[728],[704,728,736],[],[816],[824],[800],[784,792],[],[824],[808,840],[808],[776,856],[832,848],[840,864],[840,896],[880,928],[],[],[872],[],[888,904],[824],[],[],[800,832],[920],[864,896],[],[],[],[848],[],[800],[],[704,752,800],[],[752],[760,800],[728,824],[784],[800],[720,824,912],[808,856,904],[],[],[832,904,928],[],[],[],[],[784,856],[],[904],[912],[],[],[],[808,824,880],[744],[784],[],[],[],[],[648,696],[656],[],[672,704],[],[696],[712],[]] [] (sn 9)
def hc3xl := R9 wc3xl 600 [[624,648],[656],[624],[632,672,696,712,736],[616,632],[672],[656,704,736],[],[],[736],[720],[712,728],[752],[],[],[672],[],[720],[664,688],[],[664,672,736],[720],[680,760],[720,728,736],[],[],[704,776],[808],[672,752,760],[],[],[784],[832],[],[],[760,808],[],[],[728,736],[],[],[],[720],[728,736],[688],[704],[720],[760],[768],[],[],[0],[688],[],[688],[576],[640,712,720],[680,712],[664,728],[672,728],[],[712],[],[672],[640,736],[],[],[680,688,696],[],[720],[],[672,736],[],[704],[688,696],[712,760],[],[704],[],[736],[],[],[]] [(wc4c6,712)] (S hc4c6 (sn 9))
def hc2fp := R9 wc2fp 464 [[512,536],[488],[536],[576],[520,536],[536,600],[],[],[504,536],[],[552],[560],[600],[552,592,616],[648],[624,680],[],[664],[600,608,616,632,680],[0],[],[656],[608],[],[640,688],[624,680],[600,624,648],[632],[600],[],[],[616,720],[],[],[656],[672],[656,680],[],[624,720,728],[656],[],[],[696,736],[704,736],[704,720],[720],[776],[744],[808,824,832],[768],[792],[],[736],[816],[],[728,816],[776],[768],[808,848],[],[816,824],[],[816],[],[],[],[],[],[648],[680],[],[616,648],[],[],[],[],[464,488],[536],[576],[512,536],[544],[616],[],[],[496,520],[512],[],[536,544],[536,568],[616],[],[512],[],[544],[]] [(wc3xl,600)] (S hc3xl (sn 9))
def hc5tl := R9 wc5tl 920 [[864,888,912],[],[968],[904],[904,912],[],[],[928],[952],[944,960,976],[936,992,1000],[],[904,992],[1016],[],[896],[],[944],[920,960,976,1056],[976,992],[1016],[],[968,984],[952],[1048,1072],[1032],[1008,1024],[992],[],[],[],[],[1000],[1008,1040],[],[936],[],[],[1000],[1008,1024],[],[1024,1096],[],[],[936],[984],[],[]] [] (sn 9)
def hc6dt := R9 wc6dt 1008 [[992,1016,1040,1120],[960,1000,1032,1072],[992,1008],[1056],[],[1032],[],[],[1088],[1072],[],[1024,1040],[],[976],[1032,1056,1096],[],[1048],[1080],[1120],[1056],[1072],[],[],[1000,1016],[1000],[],[1056],[984],[1064,1072],[984,1096],[1088],[1088],[],[1072],[1072,1096],[1112],[1056,1120,1144],[],[],[1176],[],[1096],[1128],[],[],[],[]] [] (sn 9)
def hc74h := R9 wc74h 1152 [[1232,1272],[1208],[1224,1272,1288],[],[1232,1248],[1280],[1240],[1248],[1296,1352],[1336],[],[1248,1352],[1376],[1296],[1352],[1328],[1288,1352,1384,1464],[1320],[],[],[],[],[1264],[1272,1352],[1344],[1304],[1344],[1424],[1400],[1472],[1352],[],[1344],[1256,1384,1464],[],[1392],[],[1320],[],[1232,1256],[],[],[],[]] [] (sn 9)
def hc6nk := R9 wc6nk 1000 [[1040],[1080,1088],[1104],[1048,1080,1200],[1064,1192],[],[1136,1176],[],[1088],[],[1112],[],[],[1096,1112],[1104],[1112,1144],[1088,1160],[],[1120],[1128,1240],[],[1152,1200,1216],[],[],[1176,1192],[1152,1160,1248],[0],[],[],[1240],[1232],[1224],[],[1112],[1120,1168],[1144],[],[],[1112,1192],[],[1080],[]] [(wc74h,1152)] (S hc74h (sn 9))
def hc6vh := R9 wc6vh 1184 [[1064,1112,1120],[1072,1144,1168],[],[],[1128,1184],[1080],[1128],[],[1240],[1112,1152,1216,1264],[1184,1240,1248],[],[],[1136,1216],[1168,1200,1272],[],[1248],[1200,1272],[1240],[],[1248],[1304],[1296],[],[],[],[1192,1200],[],[1216],[],[1216],[1224],[1192],[],[1240],[],[1144,1184],[1120],[],[],[1128],[1104,1160,1216],[1176],[1184,1208],[],[],[1232],[1144],[],[1160,1192],[],[]] [] (sn 9)
def hc6be := R9 wc6be 944 [[1024,1072],[984,1040],[],[1024,1040,1056],[],[],[],[1000,1008],[968],[952],[1040,1056],[1000,1056,1064,1080],[0],[1040,1072],[],[1072],[],[],[1048,1064],[1104],[1088,1136],[1024],[1112,1184],[1112],[1136,1168],[],[1120,1200,1208],[1160],[1120],[],[],[],[0],[1088,1168],[1192],[1080],[1136],[1192],[],[1136],[1136,1168],[1128,1136],[],[],[1160],[1184],[],[],[1032],[],[984],[1072],[]] [(wc6nk,1000),(wc6vh,1184)] (S hc6nk (S hc6vh (sn 9)))
def hc5m7 := R9 wc5m7 864 [[872],[912],[848],[896],[872,896,928,1016],[],[],[928],[944],[952,960],[],[904,984,1016,1040],[976,1000,1032],[944,968],[],[1000],[904],[],[936,944,984],[1000,1008],[1096],[968,1080],[],[976,1024,1072],[],[992],[1096],[1072,1080,1088],[1048],[1064],[1144],[],[],[1032,1112],[],[],[944,1016],[1088],[],[1040],[1128],[1056,1064,1072],[],[],[],[0],[0],[],[],[1008],[984],[936,952],[],[],[],[992],[960,1008],[],[],[]] [(wc6dt,1008),(wc6be,944)] (S hc6dt (S hc6be (sn 9)))
def hc5ci := R9 wc5ci 832 [[832,848,856],[856],[816,840,856,880,896,912],[792,848,864,880],[880,896],[872],[],[856],[808,896],[],[],[],[0],[],[840,896],[],[],[],[],[928],[],[880,888,912],[840],[],[832],[976],[896],[],[896],[880,896],[],[],[808,856],[864,888],[816],[816],[856],[],[856],[],[816],[864,872],[848],[872,936],[872],[864,904,912],[912],[],[968],[928,952],[960],[984],[944],[],[],[960],[],[],[864],[896],[888,936],[],[],[]] [(wc5m7,864)] (S hc5m7 (sn 9))
def hc64d := R9 wc64d 936 [[920,976],[968],[1056],[984],[960],[920],[1008,1048,1056],[],[952,984],[1072],[1104],[1072,1088],[1176],[1160],[],[1032,1104,1120,1160],[1072,1160],[1120],[1128],[1144,1152],[],[1064,1168],[1168],[1168],[1160],[],[1216],[],[],[],[1064],[1176],[],[],[],[1024],[],[936],[920,1064],[],[]] [] (sn 9)
def hc7y6 := R9 wc7y6 1560 [[1696],[1624,1736],[1600,1640,1704],[1664,1704],[1632,1736,1752],[1712],[1688],[],[],[],[],[],[1704],[1696,1704],[1696],[],[],[1624,1712,1736],[1800],[],[],[1640,1704],[1656],[1744],[],[1616],[1648,1688],[1688],[1688],[],[]] [] (sn 9)
def hc80c := R9 wc80c 1648 [[1680],[1720],[1696],[1712,1736],[1712,1776],[],[1784],[],[1800],[1712,1768],[1760],[1776],[1824,1880],[1808],[1896],[1920],[1952],[],[],[1728],[]] [] (sn 9)
def hc80v := R9 wc80v 1672 [[1728,1768],[1744,1768],[],[1736,1824],[1896],[],[1736,1768],[1824],[1800],[],[1704,1832],[],[1792],[1720],[1824],[1944],[],[1688],[1768,1784,1808,1856],[1744],[],[],[],[1728],[1800,1816],[],[]] [] (sn 9)
def hc7z1 := R9 wc7z1 1656 [[1704],[1608,1736],[1720,1800],[1816],[],[1736],[],[1648,1760,1792],[0],[1672,1712,1744,1784],[0],[],[],[1680,1808,1864],[1792],[],[1712],[],[],[1728,1736],[1664],[1680],[1768],[1728],[1808],[],[]] [(wc80c,1648),(wc80v,1672)] (S hc80c (S hc80v (sn 9)))
def hc7zz := R9 wc7zz 1776 [[1760],[1712],[1704],[1696],[1808,1912],[],[1760,1824,1856],[1704,1744],[1856,1896],[1712,1832],[],[],[1824,1848],[],[],[],[1792],[],[1816],[1760],[1800],[]] [] (sn 9)
def hc7y3 := R9 wc7y3 1592 [[1688,1760],[],[1664],[1632],[1656,1680,1728],[0],[],[1720],[1640,1664,1776],[],[1680,1720],[],[1704],[1704,1720],[1704,1792],[1792],[],[],[1768],[1760],[],[0]] [(wc7z1,1656),(wc7zz,1776)] (S hc7z1 (S hc7zz (sn 9)))
def hc7yf := R9 wc7yf 1656 [[1632,1704],[1632,1752],[],[1664,1696],[1616,1696],[1688,1728],[1696],[1672],[1672],[1792],[],[1640],[1680,1752],[],[],[1696],[1760],[1672,1720],[],[1648,1680],[],[],[],[1608,1648,1664],[1664],[1688],[1648,1664],[],[],[],[]] [] (sn 9)
def hc824 := R9 wc824 1664 [[1792],[1656,1776,1840],[],[1768,1808],[],[1824],[1744,1880],[1832],[1864,1904],[1832,1872],[],[],[1896],[1800],[1840,1888],[],[],[],[1816],[1856],[1920],[1816],[]] [] (sn 9)
def hc83q := R9 wc83q 1816 [[1816,1840,1848,1864],[1808],[1840],[1872,1920],[1832],[1912],[1864,2016],[1904,1912],[],[1808,1960],[],[1960],[],[1856],[],[1856],[],[],[],[1768,1816,1888],[],[],[1784,1880],[1832],[],[1896],[]] [] (sn 9)
def hc7zn := R9 wc7zn 1680 [[1712,1744],[1752],[],[1608,1776],[1696],[1760,1768,1784],[1664,1688],[0],[1760,1784],[],[1800,1824,1872],[1768,1816],[],[0],[1736],[1824],[1840],[],[],[1648],[1800],[1744,1824],[],[1720,1816],[1808],[1760],[],[1728],[1888],[],[],[]] [(wc824,1664),(wc83q,1816)] (S hc824 (S hc83q (sn 9)))
def hc7w9 := R9 wc7w9 1528 [[1520,1560,1600],[],[],[1528],[1544],[1664],[1488,1520,1584],[1560,1568],[],[1568,1592,1624],[1560,1632,1712],[0],[],[],[0],[1656],[1656,1664,1712,1736],[0],[1584,1616,1672],[1608],[],[],[1680],[],[1632,1688,1712],[],[],[1736],[1680],[0],[1752],[],[],[1664],[1624],[1704],[]] [(wc7y6,1560),(wc7y3,1592),(wc7yf,1656),(wc7zn,1680)] (S hc7y6 (S hc7y3 (S hc7yf (S hc7zn (sn 9)))))
def hc7vk := R9 wc7vk 1552 [[1472,1504,1536],[1504,1560,1592],[1488,1584],[],[1448],[1600],[1624],[],[1512],[],[1536],[1560,1616],[1568,1576,1608],[1752],[],[],[1544],[],[1448,1624],[1592],[1608],[1568],[1576],[],[],[1512,1528],[],[0],[1544,1552],[1536],[1456,1552],[1600],[],[],[1632],[]] [(wc7w9,1528)] (S hc7w9 (sn 9))
def hc7qs := R9 wc7qs 1416 [[1360,1408],[1376],[1400],[],[1352],[1480,1496],[],[1408,1424],[1464],[1488],[1504],[1456,1464],[1488,1520],[1448,1560],[1464],[1456,1504,1592],[1512],[1608],[],[1488,1544],[],[],[1632],[1672],[],[1544,1560],[1552],[],[1584],[],[],[1480,1552],[],[0],[1400],[]] [(wc7vk,1552)] (S hc7vk (sn 9))
def hc7m6 := R9 wc7m6 1320 [[1344,1360,1400],[],[1384],[1400],[],[1352],[1376],[1464],[1408,1416,1440],[1344,1384,1392],[1368,1424],[],[],[],[1392,1416,1456],[1424,1440],[1384,1472],[1448],[],[1416],[1416],[],[1376],[1464],[1472],[],[1408,1424],[],[],[1424,1464],[],[1416],[],[0],[]] [(wc7qs,1416)] (S hc7qs (sn 9))
def hc71n := R9 wc71n 1224 [[1144,1152,1256],[1200],[],[1120,1200],[],[1256],[1296],[1208],[1184,1256],[],[1208,1344],[1264,1328],[1232,1264,1288,1320],[1352],[1296,1368,1392],[],[1328],[1288],[],[],[1320,1328],[1360],[1344],[1320,1376],[0],[1272],[1272],[1328],[1320,1376],[1416],[],[1376],[],[1264],[],[1280],[],[1208],[],[],[],[1280],[1232],[1160,1264],[],[]] [(wc7m6,1320)] (S hc7m6 (sn 9))
def hc6vo := R9 wc6vo 1136 [[1120,1128,1144],[],[1136,1152,1184,1224],[1152,1200],[1128,1208],[],[],[],[1064,1160],[1104,1128,1192,1248],[1144,1224],[],[1176],[1144],[],[1216],[1216,1248],[1248],[],[],[],[1176,1248],[1216,1224],[1176],[1272],[1248,1272],[],[],[],[1168,1240],[1240,1256],[1224],[],[],[],[1168,1176,1184,1224],[],[1144,1232],[],[],[1216],[1208],[1192,1208],[],[],[0],[1240],[1160,1256],[1184],[],[],[],[]] [(wc71n,1224)] (S hc71n (sn 9))
def hc7t8 := R9 wc7t8 1424 [[1416],[1432,1456],[],[1408,1440],[],[1456],[1416,1560],[1576],[1480,1520],[1536,1552],[1480],[1536,1608],[1600,1608],[1480],[],[],[1608],[],[],[],[1440,1456],[1512],[],[1488],[1512],[1568],[]] [] (sn 9)
def hc7q6 := R9 wc7q6 1392 [[1344,1384,1504],[1320,1448],[1432],[1464],[],[1392,1432],[],[1456],[],[1408],[1328,1480],[],[1368,1376,1424,1480],[],[1440,1456],[],[1472],[1392,1408],[],[],[0],[1424],[1448,1480],[],[1480],[],[]] [(wc7t8,1424)] (S hc7t8 (sn 9))
def hc7be := R9 wc7be 1256 [[1232,1240,1264],[],[1224],[1296],[1304,1400],[1344],[1312],[1280,1360],[1320],[],[1344],[1280,1336,1416],[1384],[1432],[1376],[],[1432],[1352,1392,1448],[1408],[],[0],[1440,1472],[1416],[1432],[1336],[],[1368,1408],[1432,1456],[1352],[1416,1480],[1504],[1488],[1424],[],[1392],[1464],[],[1448],[],[],[1320],[],[],[1248],[]] [(wc7q6,1392)] (S hc7q6 (sn 9))
def hc73h := R9 wc73h 1200 [[1120,1128,1168,1176,1192],[1200,1216],[1176,1192,1240,1256],[1304],[1248],[1264,1296],[],[],[],[],[1144],[1256],[0],[],[1160,1264],[],[1184,1240],[1200],[1176,1272],[],[],[1184,1240,1264],[],[1256],[],[],[1288],[1232],[],[1200,1216,1240],[1248],[1248],[1256],[],[],[],[1240],[1256],[1200,1288],[],[1280],[1264],[1240],[]] [(wc7be,1256)] (S hc7be (sn 9))
def hc78e := R9 wc78e 1296 [[1280,1328],[1240,1288],[1176,1264,1288],[1216],[],[1256,1272],[],[1288],[1200,1336],[],[],[1240,1280,1288],[1256,1288,1296,1320],[],[1304],[1296,1304,1352,1360],[1352],[],[],[1328],[1280],[],[],[1224,1272],[1256,1400],[],[],[],[],[],[1312],[],[],[1312],[]] [] (sn 9)
def hc71r := R9 wc71r 1184 [[1168,1200,1216,1224],[],[0],[1192],[1296],[1216,1296],[],[1160,1216],[1264],[1224],[],[1168,1192,1240],[],[],[],[1160,1184],[1192,1208],[1200],[1264],[],[],[1160,1200],[1208,1232,1296],[1168],[1192],[],[1208],[1320,1328],[1192,1328],[1240],[1272,1296,1304],[1328],[],[],[1272],[1328],[1272],[1320],[1304],[],[],[1304],[1320],[],[0],[]] [(wc73h,1200),(wc78e,1296)] (S hc73h (S hc78e (sn 9)))
def hc7fo := R9 wc7fo 1216 [[1256],[1272,1344],[1240,1344],[1336],[1256,1296],[1296,1320,1360],[],[1328],[],[],[1296,1304,1328],[1368],[],[],[1432],[1240,1408],[1368,1384,1448],[],[],[],[1408],[1384],[],[],[1344],[1248,1288],[],[]] [] (sn 9)
def hc7hl := R9 wc7hl 1368 [[1320,1376],[],[1400],[1280,1304,1408],[1352,1384],[1304],[1392,1408],[],[],[],[1216,1344],[1296],[],[1312],[1384],[1392],[],[1344,1360],[1384],[],[1368,1416],[1328,1352],[],[1432],[1392],[],[1280],[]] [] (sn 9)
def hc7bw := R9 wc7bw 1280 [[1232,1240,1264,1272,1312],[1272],[],[1256],[1296],[1304,1336],[],[],[1240,1280,1320],[],[1288],[1304],[],[],[1216,1328],[1320],[1280,1336],[],[1256],[],[1296],[],[1216,1344],[0],[1344,1368],[1328],[1416],[1320],[1368,1384],[1296,1320],[1304,1312,1368],[],[1392],[],[1328,1424],[1296],[1336],[],[1336,1400],[1376],[],[1440],[],[1344],[],[],[0]] [(wc7fo,1216),(wc7hl,1368)] (S hc7fo (S hc7hl (sn 9)))
def hc75n := R9 wc75n 1216 [[1152,1272],[1176,1248,1256],[1192,1264],[1232,1288],[1272],[1280],[],[1296,1368,1392],[1248,1272],[1264,1280],[],[],[1328],[1224,1248],[1152,1344],[],[1312],[],[1344],[],[1240],[1176],[1272],[1304],[],[1296],[1224],[],[],[1200],[1256],[],[1240,1288],[],[],[1208,1248],[1248,1272],[1248],[1280],[1224],[],[],[1168],[]] [] (sn 9)
def hc75q := R9 wc75q 1224 [[1184,1208],[1200,1224],[1192],[1152,1248],[1232],[],[1256],[1280],[1248],[1296,1344],[],[1304],[1312],[],[],[1208,1216],[1224,1288],[],[1168,1264],[1296],[1272],[],[1232,1264,1280],[1312],[],[1288,1312],[1320],[1240,1256],[1312],[1312],[],[1256],[],[1288],[1240,1304,1352],[],[1264],[],[],[1280],[],[1216],[1256],[1312],[]] [] (sn 9)
def hc6w0 := R9 wc6w0 1080 [[1120],[1096,1104,1216],[],[1136,1168],[1104,1160,1168],[1200],[],[1160],[1208],[],[1152,1192],[1136],[],[1232],[],[1152],[],[1320],[1192],[1160,1168,1216],[1192,1200,1216],[1128],[1160],[1216,1248,1288],[1320],[],[],[1152,1280],[1216],[1256],[1288,1320],[1296],[],[1224,1304,1320],[],[1336],[],[1312],[],[0],[],[0],[],[1176,1200,1224],[1208],[1240],[1176],[1320],[],[1192],[1184],[],[0]] [(wc7bw,1280),(wc75n,1216),(wc75q,1224)] (S hc7bw (S hc75n (S hc75q (sn 9))))
def hc6ps := R9 wc6ps 1128 [[1088],[1056,1096],[1104,1112,1168],[1112],[1096],[1096,1136,1160,1192],[1056,1144],[],[],[],[1112,1144,1168,1216],[1224,1240],[1088,1200],[],[],[1216],[],[],[1216],[],[1160],[],[1120,1160],[1184,1208,1240],[1184],[],[],[1128],[],[],[],[1008,1080,1128],[1056],[1064],[],[0],[1040],[1136,1200],[],[1168],[1200,1224],[],[1136],[],[1144],[]] [(wc6w0,1080)] (S hc6w0 (sn 9))
def hc6bn := R9 wc6bn 1072 [[952,992],[],[992],[1040,1056],[1016],[1096],[],[1072],[1056],[1048,1072,1112],[1096],[1120],[1080],[1120],[1080],[],[],[1080,1128],[1072,1104,1144],[],[1104,1144],[],[1096,1104],[1096],[],[1040],[1128],[1056],[],[1128],[1088,1136],[1120,1184,1192],[],[],[1144,1152],[],[],[1144],[1064],[1048],[1224,1232],[1152,1184],[1152,1224,1232,1248],[1208,1280],[],[],[1144,1152,1232],[1280],[],[],[1192],[],[],[],[0],[1352],[],[0]] [(wc71r,1184),(wc6ps,1128)] (S hc71r (S hc6ps (sn 9)))
def hc5mk := R9 wc5mk 880 [[872],[896],[872,880],[896],[856,952,960],[912,960],[952],[],[936],[992],[],[992],[880],[],[],[944],[896,904],[944],[944],[936,960],[0],[992,1016],[992],[960,1072],[1072],[1024,1032],[1064],[1064],[1048],[1040,1072],[1136],[1088,1112,1160],[1112],[],[1056,1112,1128,1136],[1184,1200],[1152],[1160],[],[],[1072],[1096,1136],[1104],[1120],[],[0],[1144],[1168],[],[1224],[1120],[],[1120,1144],[],[],[],[],[0],[960],[],[]] [(wc64d,936),(wc6vo,1136),(wc6bn,1072)] (S hc64d (S hc6vo (S hc6bn (sn 9))))
def hc584 := R9 wc584 776 [[832],[784,808],[880],[880],[],[824],[816,872],[872,888],[840,880],[864],[792,856,880,912],[848,880,936],[],[896],[],[],[936],[904],[],[856,864,904,960],[],[920],[880],[912,968],[896],[936],[968,1120],[],[968],[],[],[],[],[888],[],[0],[856],[856],[],[840,896],[],[944],[]] [(wc5mk,880)] (S hc5mk (sn 9))
def hc55k := R9 wc55k 752 [[760,776,784,800],[792],[768,832],[816],[832],[832,848],[832],[864],[848,872],[880,888,920],[848,928,936],[888],[880],[],[928],[896,944],[],[1024],[944,1008],[984,992,1008,1048],[1048],[],[],[1000],[],[1016],[936],[],[],[],[872],[],[0],[],[880],[864,896,904],[880],[856],[],[],[936],[],[0],[0],[832],[],[736],[800,848],[840],[816,824,832],[],[768,808,864],[904],[],[832],[],[784],[],[],[824,840,864],[776],[],[],[800],[880],[856],[888],[]] [(wc5tl,920),(wc5ci,832),(wc584,776)] (S hc5tl (S hc5ci (S hc584 (sn 9))))
def hc5f2 := R9 wc5f2 864 [[840,888],[888],[864],[816,848,856,872,896,904],[800,888],[840],[872],[],[864,872],[],[],[],[856,872],[840,864],[],[912],[],[],[888,896],[848,896],[896],[896],[],[896],[],[],[],[832,968],[856],[],[880],[904,944],[936],[880,920,944,1024],[984],[976],[888],[912],[],[],[1016],[920,992],[],[904,944],[],[976],[1016],[],[936,968],[],[],[],[]] [] (sn 9)
def hc4cg := R9 wc4cg 632 [[664],[632,688],[672],[736],[728,752,768],[],[728],[768],[728,776],[760],[],[776],[792],[736],[],[752],[672,744],[768,792],[840],[752,768,800],[0],[],[784,808],[832],[768],[752],[888],[896],[824],[],[752],[808],[880],[824,848],[920],[896],[],[],[728,776],[],[824],[760],[800,824],[],[800,808],[856],[],[840,864],[792,816,824,832],[864],[896],[],[],[880],[808,856,888],[840],[864,872,904],[],[864],[],[],[],[856],[864],[920],[848,960],[880,920,952],[],[872],[1016],[856],[],[920],[912],[],[864],[888,896],[],[],[],[0],[],[712],[768],[]] [(wc55k,752),(wc5f2,864)] (S hc55k (S hc5f2 (sn 9)))
def hc23j := R9 wc23j 472 [[400,472],[416,432],[440,464,528],[464,480],[0],[448,472,488,536],[],[512],[],[472],[496],[560],[],[480],[528,544],[552],[520],[544,560],[],[584],[584],[592],[552,608],[592,600,648],[584,608],[640],[680],[592,632],[648],[624],[],[],[],[],[584],[560,608],[576,600],[576,688],[664],[],[624],[704],[624,632],[680],[696],[736],[704,784],[712],[],[752],[736],[736],[],[0],[592],[632],[],[],[608,616,632],[592],[640],[],[576,640],[608,664],[],[584,640],[],[664,704],[632,672],[608],[],[704,720],[656,704],[680],[712],[728],[720],[],[],[712],[],[632,664,680],[],[],[],[],[560,608,632],[],[608],[],[],[],[536,552],[],[480],[504,528],[],[],[496],[496],[512,536],[],[528],[],[],[464],[496],[472],[496],[]] [(wc2fp,464),(wc4cg,632)] (S hc2fp (S hc4cg (sn 9)))
def hc1y9 := R9 wc1y9 368 [[384,408],[],[448,472],[488],[480],[440,456],[472,496],[472],[528],[528,560],[432],[504],[536,544],[584],[],[528,552],[],[536],[],[480,544],[],[560],[568,576],[520,536,552,600],[600],[],[544],[584],[544,552,568],[576],[608],[632],[568],[],[],[608,640],[592],[648,656,672],[632,648],[672],[648],[648,656],[656],[],[],[696],[],[640],[],[672],[],[632,656],[616],[640],[],[616],[],[584],[640],[536],[],[568],[592,656],[584,592],[],[592,624],[616],[584,648,664],[640,648],[],[],[648],[],[],[],[592],[608,640],[],[],[504,576],[528,552,576,584],[],[],[544],[],[],[552,568],[],[576,592,640],[],[560],[],[],[0],[0],[0]] [(wc2fn,496),(wc2c8,456),(wc23j,472)] (S hc2fn (S hc2c8 (S hc23j (sn 9))))
def hc2uv := R9 wc2uv 520 [[520,560,584],[600],[576],[568],[],[],[512,528,536],[544],[],[568],[],[552,592],[600,608,616],[],[],[568],[600,616,624],[],[584,616],[648],[584,624],[576,648],[],[616],[],[632],[624,648],[],[648,680],[],[656],[],[624,648],[648,656],[],[],[592,656],[656],[672],[608],[688],[672],[],[568],[600,696],[],[],[608,616],[],[592],[608,664],[680],[632,648],[624,688],[],[656],[],[648],[720],[656,680],[648,680,696],[704],[],[],[664,696],[632],[728],[],[],[584,648],[648],[],[632,648],[728],[712],[712],[752],[],[],[656],[600],[664],[],[]] [] (sn 9)
def hc2jm := R9 wc2jm 504 [[416],[480,520,528],[560],[456,504],[544],[552],[544],[568],[],[],[],[504,520],[],[504,512,544,560],[520],[520,528,560],[608],[544,584],[568],[],[536,592],[536],[584],[],[],[632],[560],[544],[584,608],[],[536],[640],[],[552],[],[528],[576],[512,528],[584],[],[],[],[504,544],[488,536],[],[512,560,576],[568],[568,576],[],[],[528,544,568],[584],[552,616],[568],[584],[664],[688],[584,656],[608,624],[],[],[],[552],[],[592],[544],[],[584],[],[536],[],[552,592],[560,592],[],[496],[616],[568,576,608],[616],[576,616],[],[576],[],[576,584],[600],[640],[600],[568,608,640],[],[],[648,656],[],[],[],[616,656],[600,616],[],[632,664],[624],[632],[672],[624],[664],[],[608],[608,648,680],[],[],[696],[624],[],[616,624],[688],[],[616],[],[]] [] (sn 9)
def hc3de := R9 wc3de 560 [[544],[624],[648],[608,640,672],[],[592,624],[600,656],[],[],[632,648],[656,664,672],[],[],[704],[664,720],[640,664,680],[632,640],[728],[704],[664],[720],[],[656,720],[],[656,752],[752],[664,744],[768],[],[704,720,760,784],[800],[],[],[744],[],[760,792],[720],[],[],[],[],[],[],[632,672],[632,672],[616,648],[],[632],[648],[664,688,696],[],[],[664],[712],[672,744],[],[728],[752],[712],[],[664,712],[],[664],[664],[672,720,736],[672,720],[],[672,680],[736],[],[680,712],[],[736,768],[768],[688,752],[],[],[712],[696,760],[],[728],[],[],[],[608],[640],[648],[],[560],[]] [] (sn 9)
def hc210 := R9 wc210 464 [[400,432,440,464],[],[384],[496],[488,496],[],[424,440,472],[496,504],[472],[496],[528,552],[536,576],[],[],[504,536],[504],[560,576],[584],[536],[],[528,560],[560],[],[592],[568],[],[536,568],[520,544,552,560],[552,616],[],[528,592],[],[576],[],[576],[536],[],[584],[528],[552],[],[],[],[0],[488,512,528],[],[496],[496,504],[],[536,552],[],[496,512],[496,536,544],[608],[512,536,544,568],[544],[600],[],[552],[560],[],[528,560],[560,648],[552,600],[648],[600,616,640],[],[576,608],[648],[608],[640],[],[592,640],[632,640],[624],[648,672],[],[624,712],[],[],[],[600,656],[600],[680],[640],[],[688],[],[],[608],[],[],[0],[640],[552],[],[],[],[],[496],[488,496],[],[],[520],[],[472],[464,472],[432,464,496],[512],[448],[],[],[],[480,520],[],[],[448],[416,448,456,480],[472],[],[464],[512],[496,504],[],[],[],[432],[424,472],[456],[],[]] [(wc2jm,504),(wc3de,560)] (S hc2jm (S hc3de (sn 9)))
def hc1u7 := R9 wc1u7 384 [[400,408],[368,408,432,472],[0],[],[408,432,440,464],[],[],[488],[488],[448],[448,456],[],[472],[496],[464,528],[],[480,536],[],[472,520],[520,536],[],[576],[576,616],[560],[568],[552],[],[528,584,592],[],[592,616],[608],[640],[600,624],[616,656],[],[624,640],[600],[648,720],[696,720],[656,664,672],[],[728],[744],[728],[672,720],[696,728],[744],[],[752],[760],[],[656],[744,800],[760,776],[],[768,776],[],[752,808],[768],[],[],[],[],[],[],[],[600],[],[536],[],[512],[],[0],[0],[400],[480,504],[440,464],[424,464],[480],[],[464,472,520],[496],[504],[],[480],[],[],[],[],[368],[448],[456],[464,472],[440,504],[464,520],[],[480,536],[456,496],[],[464,520],[],[496,536],[],[],[],[496],[448,512],[480,496,512],[],[],[],[480,504],[],[528],[504],[496],[504],[520],[],[]] [(wc1y9,368),(wc2uv,520),(wc210,464)] (S hc1y9 (S hc2uv (S hc210 (sn 9))))
def hcw2 := R9 wcw2 288 [[296],[240,296],[304],[264],[304,312,352],[312,320,360],[296,336],[336],[],[],[264,304,312],[],[336,352],[352,368,376],[],[328,368],[],[384,392],[360,392,400],[],[384],[],[368,392],[384,392,424],[384,400],[0],[448],[384,392,440,480],[],[480],[],[400,464],[448],[440],[],[464,488],[432],[504],[],[440,456],[],[480],[],[416],[],[416],[],[392,408],[368,408],[448,480],[448],[456,488],[512],[464,480],[520],[],[480],[520,536],[],[],[],[440],[408,472],[488],[464,496,544],[],[],[],[464,480],[472],[448],[432,456],[472,488,504],[512,560],[],[],[],[456,496],[520],[],[488,512],[496,552,560],[],[536],[544],[],[488,504],[632],[616],[],[],[],[472,488,536],[480,496,512,520],[],[472,520],[552],[536],[],[536],[],[488],[],[],[],[544,552],[],[528],[],[520],[424],[],[],[416],[480],[],[],[352],[392,408],[352],[432],[416],[408,416],[440],[432],[],[440],[464],[],[360],[408],[424],[],[],[],[],[280,344],[328],[360],[],[304,336],[],[],[320],[336],[],[320],[],[]] [(wc1u7,384)] (S hc1u7 (sn 9))
def hc136 := R9 wc136 312 [[280],[320,344],[344],[336],[360],[],[304,328,336],[368],[312],[352,368],[320],[],[336],[344],[400],[],[344],[336],[336,344,384],[368],[],[],[360,376,408],[384,392],[],[400],[368,400],[],[408],[376,400],[408,424],[464],[],[448],[416,424,504],[440,480],[456,472],[],[440,464,472],[496],[],[504],[464],[],[440],[536,544],[504],[512,536],[488,504,528,568],[],[544],[],[],[],[488,528,584],[592],[],[],[536,584,624],[544],[600],[552],[],[],[544],[576],[528],[],[],[472],[],[],[440,496],[],[464,472,496],[464,496],[],[488,504],[432,456],[],[528,552],[],[512,528],[504],[],[],[520],[488,504],[520],[504,528],[536],[536],[592],[],[520],[544],[],[504],[],[],[504],[488],[440,456,488,496],[480,528],[],[560],[],[504,520],[],[],[448,480],[],[],[472,496],[536],[],[512],[560],[],[408,456],[392],[],[424],[],[384,424],[376,400],[440],[],[360],[],[],[],[328],[328,360],[416],[352],[352],[],[]] [] (sn 9)
def hc49z := R9 wc49z 640 [[696],[656],[648],[656,704,736],[],[776],[],[736],[680,696],[768,784,824],[776],[744],[],[],[760],[800,816,832],[808],[760],[776,824],[],[800],[848],[792,832],[],[832,856],[],[928],[832],[872],[],[],[776,808],[744],[],[816],[728,760,792,832],[800],[],[752],[872],[872],[848],[832],[888],[],[808],[800],[880,896],[760,824],[848,880],[832],[840,888],[],[872,976],[],[],[968],[896,960],[984],[896,960],[],[],[896],[904,920],[880,992],[],[944],[],[920,944],[],[],[],[824],[864],[],[],[736,752],[720],[696],[800],[],[]] [] (sn 9)
def hc2z1 := R9 wc2z1 472 [[568],[568],[536,576,592,608],[600,608],[536,552],[576],[624],[608,632],[632],[664,672,688],[664],[],[624,632],[744],[664,672,680],[],[],[680,736],[704,768],[],[704],[696,744],[680,688],[696],[],[],[],[],[],[],[],[],[],[],[560],[600],[584,592,600],[600,624],[],[600],[],[],[608],[664],[592,616],[632],[728],[640,680],[0],[632,736],[],[760],[712,720,736],[720],[696,736,744],[696],[728,800],[],[744],[744,784],[760,768,800],[],[],[808],[800,824],[],[752,792],[],[888],[],[832],[],[696,736],[760],[784],[],[752,760,784],[712,792],[],[744,872],[776],[],[],[],[776],[760,808],[],[760,792],[784],[],[],[],[],[744],[704],[],[],[]] [(wc49z,640)] (S hc49z (sn 9))
def hc21h := R9 wc21h 416 [[448,456],[432],[408,448,456],[488],[512],[],[],[472],[464],[472,520],[472,496,512],[512],[488],[536,560,576],[528,544,568],[528,544],[],[544],[568,600,616],[],[568,584],[560],[632],[624],[],[],[568],[],[520,576],[600],[576,608,616],[568],[600,608],[536,600,632],[],[],[632],[688],[640,664],[592,632,648],[648],[680],[],[656],[656,696],[696,728],[760],[],[632],[744],[],[648],[664],[],[],[672],[664],[],[],[],[560],[608,624],[],[],[512,536],[],[],[],[568,608],[592],[],[552],[],[],[480,488,544],[],[512,520],[536,552],[],[544],[536],[552],[592],[568],[],[528,592],[536],[],[],[504,552],[472,488,520],[0],[552,560,608],[608],[544,600],[],[],[],[608],[],[552],[],[560],[568],[576,584],[536,576],[],[],[],[504],[],[520,528,552],[],[504],[504,512],[],[528],[],[],[]] [(wc2z1,472)] (S hc2z1 (sn 9))
def hc5uk := R9 wc5uk 936 [[912],[896,912],[],[976],[936,968],[976],[912],[992],[992],[],[952],[952,1000],[936,944,1008],[],[928,944],[1000],[984,1072],[992],[],[1080],[1008,1088],[1056],[1080,1096],[1040],[],[1032,1104],[1128],[],[1040],[],[1088],[1048,1064],[1056,1104],[1104,1136],[1056,1184],[],[],[968],[],[1128],[],[1080],[],[920],[952,1056],[992],[1040],[],[1016],[1008],[],[936,960],[],[928],[1008],[1080],[976,1000],[],[],[920],[936,1016],[912],[1008],[],[]] [] (sn 9)
def hc69q := R9 wc69q 1000 [[952,984],[1016],[],[1040,1048],[1040],[984,1088,1096],[1024,1032],[],[],[1008],[1048],[],[952,984],[1040,1072],[1064,1080,1144],[1072],[1120],[1048,1200],[],[],[1080],[],[1120],[],[992,1072],[1120],[],[984],[1048,1056,1128],[1088,1096],[],[1088,1176],[1096],[1144,1160],[1152],[1112,1144,1216],[],[],[],[1144],[1120,1176],[1120],[1160],[],[],[],[],[],[1016],[],[1000],[1040],[1040,1168],[1048],[1072],[],[1056],[1056],[1128],[]] [] (sn 9)
def hc538 := R9 wc538 728 [[760],[768,800],[824,832],[808,816,832],[816],[784,848],[768,928],[],[792,840],[880,928,968],[904,968],[936],[0],[952],[904],[864],[],[856],[832,840],[888,952],[],[],[880,896,920],[],[],[880],[],[904],[],[848,896],[888,936],[824],[864],[],[],[832,928],[824],[],[856,944],[920],[888,920],[],[1000],[928,944,960],[872,928,960],[1024],[],[],[],[960],[920,928,960,1032],[],[984,1016],[1024],[],[992,1040],[1016,1032],[],[],[],[968,1048],[],[1008],[],[968,1000],[1000],[992],[],[0],[],[],[],[],[],[],[]] [(wc5uk,936),(wc69q,1000)] (S hc5uk (S hc69q (sn 9)))
def hc539 := R9 wc539 792 [[824],[792],[752],[752,792],[808],[856],[824,840,856],[864],[],[792,856],[816,848,872],[832,896],[888],[],[1024],[],[936],[976],[808],[864],[904],[920],[928,936,960,1032],[920,960],[],[],[960],[904,952],[880,992],[968],[],[960],[],[984],[960],[1024],[],[968],[],[1008],[],[864],[],[],[888],[],[792],[]] [] (sn 9)
def hc7jj := R9 wc7jj 1344 [[1360],[1264,1328],[1280,1384],[1280,1344,1384],[],[],[1296,1312],[1376],[],[1304,1360],[1448,1464],[1352,1456],[1320],[],[],[1352,1384],[1320],[1328],[1368,1488],[1392,1424],[1408],[],[],[],[1384,1408,1432],[1408],[],[1392],[1448],[],[],[1328],[1352],[],[],[]] [] (sn 9)
def hc75s := R9 wc75s 1160 [[1176,1208],[],[1256],[1224,1264],[1336],[1152,1272],[],[],[1192,1240],[1192],[1184,1232,1240,1256],[1320],[],[1288],[1320],[],[1280],[],[1240],[1248,1288,1344],[1288,1304],[1248,1280],[],[1232,1360],[],[1272],[],[1256],[1296],[1272,1312],[],[],[],[0],[]] [(wc7jj,1344)] (S hc7jj (sn 9))
def hc6xj := R9 wc6xj 1072 [[1104],[1096,1112,1160,1184],[1120],[],[1136,1176],[1032,1208,1232],[],[],[],[1104,1192],[1152],[1200,1224],[],[1168],[],[1160,1200],[0],[1104,1248],[1192,1200],[1208],[1152],[1232],[],[1184],[1208,1248],[],[1176,1208],[1248],[],[1152],[],[1176],[1240],[1144],[1304],[1328],[],[1184],[],[1136],[]] [(wc75s,1160)] (S hc75s (sn 9))
def hc7pw := R9 wc7pw 1296 [[1352],[1352],[1416],[1296],[1336,1432],[1384,1464,1488],[1336,1376,1488],[1392,1448],[],[1464],[],[1432],[1440,1520],[1432,1472],[],[],[1424,1544],[1448,1496],[],[1448],[],[1472],[1440],[1528,1632],[1416],[],[],[1432,1464],[],[],[],[1408,1440],[1488],[],[],[]] [] (sn 9)
def hc7en := R9 wc7en 1344 [[1200,1240],[1160],[1280],[1264],[1272],[1408],[1312,1368],[1256,1264],[],[1360],[],[1288,1336],[1296],[],[1272,1296,1384],[],[0],[1296,1424],[1320,1344,1352],[],[1360],[1384,1416],[1368],[1376],[1456],[],[1376],[],[1296],[1416],[1336,1408],[],[],[1344],[],[1184,1304,1368],[],[1336],[],[1288],[1264,1328],[],[]] [(wc7pw,1296)] (S hc7pw (sn 9))
def hc78z := R9 wc78z 1160 [[1184,1192,1208],[1352],[1136],[1280],[],[1152,1224],[1192,1280,1344],[1216,1272],[],[],[1224],[1288],[1264],[1248],[1296,1336],[1312,1336],[],[1280,1296],[1288,1296,1376,1384,1416],[],[1368],[1344,1360,1368],[],[1392],[],[1344,1352,1384],[1408,1424],[],[],[1352],[],[],[1400],[1304],[],[],[],[],[],[0],[],[]] [(wc7en,1344)] (S hc7en (sn 9))
def hc797 := R9 wc797 1256 [[1152,1224,1256],[1224],[1296],[1312],[1264,1296],[1256],[1312],[1328],[],[1240],[1280],[1288],[1336],[1296],[1336,1376],[],[],[1256,1304],[1360],[1200,1248,1264],[1224],[1232],[1144,1264],[1296,1312,1328,1352],[1344],[1328],[],[],[],[1408],[1360,1424],[],[],[],[],[],[1176,1224],[1328],[],[],[1192,1240],[1256],[],[]] [] (sn 9)
def hc6z6 := R9 wc6z6 1144 [[1144],[1128,1160,1168,1240],[],[],[1080],[1240],[1208],[1152,1160,1208],[1240],[1216],[1216,1240,1288],[],[1232],[],[1224,1288],[],[],[0],[],[1136,1192,1200],[1264],[1112],[1208],[1192],[1272],[],[1240],[],[1152,1160],[1184,1208],[1240],[],[1184],[1232],[],[1152],[1144,1168,1224,1256],[1240],[1144],[],[],[1232],[],[0]] [(wc78z,1160),(wc797,1256)] (S hc78z (S hc797 (sn 9)))
def hc6mg := R9 wc6mg 1056 [[1000,1008,1104],[1016],[],[1088],[1064],[1072,1120],[],[1072],[1056,1104],[1072,1160],[0],[1096,1144,1176],[1224],[1184,1272],[1272],[1208,1232],[1056],[1104,1192],[1152,1168,1208],[1216,1296],[1200],[],[],[],[],[1176,1240],[1192],[1224],[1232],[],[1192,1216,1344],[],[1184,1208,1224],[1288],[1256],[1272],[],[],[],[1216],[],[],[1200],[],[0],[],[1080],[1088,1184],[1144],[],[],[1048],[]] [(wc6xj,1072),(wc6z6,1144)] (S hc6xj (S hc6z6 (sn 9)))
def hc5sl := R9 wc5sl 824 [[864],[864,896],[864],[920],[952],[888],[],[952],[864,952],[936,1000],[],[],[888],[960],[960,1016],[904,944,952],[1000],[],[984,1000,1072],[1040],[976],[1016],[1016,1072],[1032,1056],[1056],[],[1112],[],[1024,1032],[1064],[],[1128],[],[],[928,944,1008,1016],[968],[1024],[1024],[992,1056,1080],[1008,1040],[1024],[],[1160],[1168],[],[0],[],[952,992],[1072],[984,1032],[],[1024],[1064,1120],[],[],[],[],[],[],[]] [(wc6mg,1056)] (S hc6mg (sn 9))
def hc5i1 := R9 wc5i1 816 [[880],[816,864],[864,880],[],[824,840],[0],[896],[936,960],[],[856],[960,968],[928],[],[880,944,960],[936],[1024],[976],[984,992,1000],[],[960],[],[976],[],[984],[],[920,968],[936],[904],[984],[984,1040],[1032,1040],[976,1032],[1032],[],[],[],[960],[984,1064],[1104],[],[],[984,992],[],[],[848],[896],[904,944],[864],[],[824,904,968],[],[920],[1008],[928],[904,912],[976],[936,1000],[984],[952],[],[1008],[1000],[],[960],[944,1024],[],[968],[984],[944],[],[]] [(wc5sl,824)] (S hc5sl (sn 9))
def hc74a := R9 wc74a 1120 [[1176,1240],[1176,1200],[],[1224],[1208,1248,1264,1272],[],[1232,1264],[1264,1296],[],[1240],[1336],[],[1208,1296],[1208,1280,1288,1368],[1232],[],[1288],[1264,1336],[1288],[],[],[],[],[1184,1304],[],[1296],[],[1192],[1232,1280,1296],[1224],[1232],[1256,1352],[],[1280],[1328],[1408],[1408],[1352,1368],[],[1360],[],[],[],[1232,1312],[],[1256],[],[1240],[]] [] (sn 9)
def hc5z3 := R9 wc5z3 1032 [[872,936,960],[920],[],[896,928],[],[944,968,984],[976],[],[992,1008],[920],[960,1040],[960],[],[984],[992,1000],[1048],[],[1024,1048],[1016,1048],[],[1032],[1048],[1016],[1072],[1104],[1160],[1104],[1112,1128,1152],[1096],[1192],[],[],[1160],[1088],[1128,1184],[1232],[],[1120,1176],[0],[1192],[1232],[1184,1224,1280],[1200],[],[1176,1248],[1200,1232],[],[],[],[],[],[],[],[936],[]] [(wc74a,1120)] (S hc74a (sn 9))
def hc5az := R9 wc5az 816 [[800],[824],[824],[872],[800],[800,872],[928],[880,904,936],[920],[928,936,952],[],[888,912],[912],[904],[],[928],[952],[],[992],[872],[],[896],[936,976],[],[920],[],[904],[928,1032],[912,992],[856],[992],[968],[976,1032],[984],[952,992],[],[952,1040,1048],[1016,1040],[1104],[1040],[],[1016],[992],[1048,1080],[1088,1104],[1040],[1032],[1128],[],[],[],[1080],[1000],[984],[1008],[],[1008],[1072],[],[],[920],[928,976],[],[],[0],[]] [(wc5z3,1032)] (S hc5z3 (sn 9))
def hc58t := R9 wc58t 792 [[792],[776],[776,800],[752,808],[832,848],[],[],[840,856],[864],[864,872],[848,864,912],[],[880],[],[],[808],[],[896],[808,912],[848,928],[816,896],[856],[864],[],[],[840],[856],[952],[896],[],[],[872],[]] [] (sn 9)
def hc4wu := R9 wc4wu 752 [[744],[760,808,816],[784,800],[768,784,792],[760,792],[848],[792,824],[832],[864],[832],[],[],[816],[752,800],[816],[792],[824,904],[808,832],[],[],[936],[],[800],[840],[896],[],[784,816],[840,880],[808],[800,856,872],[],[],[832],[],[768,824],[808,816,848],[888],[],[0],[880,920],[888],[],[792,832,848],[],[864,904],[],[],[856,896],[],[],[816],[],[0],[0],[],[760],[800],[808],[],[]] [(wc5i1,816),(wc5az,816),(wc58t,792)] (S hc5i1 (S hc5az (S hc58t (sn 9))))
def hc4li := R9 wc4li 712 [[712,736,760],[680,744],[704,744],[760],[752],[784],[744,816,840],[768,776,808],[],[],[],[],[],[],[736],[],[760],[656,672,712],[728,752],[760],[728,792,840],[0],[0],[744,784,848],[792],[768,792],[808],[],[],[792,800],[704,776,784],[752,808],[800,920],[776],[816,936],[832],[960],[896],[888,896,912],[816],[912,920],[872,880,904,936,944],[],[],[952],[],[],[928],[952],[],[],[],[],[],[],[],[],[],[],[],[0],[768],[736],[832],[],[760],[],[752,792],[],[736,760],[720],[760],[],[]] [(wc538,728),(wc539,792),(wc4wu,752)] (S hc538 (S hc539 (S hc4wu (sn 9))))
def hc367 := R9 wc367 536 [[560,584],[600],[616],[],[552,568,600],[504],[608],[688],[592,632],[616,632],[],[],[],[520],[616,624],[568,584,608,624,656],[592],[],[],[632],[],[584],[],[],[576,640],[592],[624,656],[],[592,680],[576],[640],[704],[],[632,640,656],[696,720],[600],[648],[688],[688,712,752],[],[0],[688,704,712],[688,744],[648],[640],[],[680,696,736],[688,760],[720],[768],[],[720],[736,808],[],[712],[776,800],[752,768,800],[784],[768,800],[],[856],[880],[888],[],[832],[800],[],[],[768],[816],[],[752],[],[704,768],[744],[],[],[],[736],[],[],[688],[632],[],[696],[640,672],[672,720],[640],[],[],[664],[672,712],[712],[712],[],[],[],[]] [(wc4li,712)] (S hc4li (sn 9))
def hc1ui := R9 wc1ui 408 [[368,432],[408,432],[384,448],[440],[392,464],[],[],[480],[],[],[416,432,440],[400,408],[],[432],[400,448],[440,448,464],[472],[432,456],[488,496],[464],[],[424,512],[520],[552],[],[],[464],[],[424,456,472],[488],[],[],[],[],[],[376],[440],[440],[456,504],[464],[472],[536],[],[440,512],[496],[],[464,472,488],[448,496],[480],[504],[496],[464,496,512,528,544],[520,528,544],[],[568],[520],[632],[568,576],[584],[],[568],[568],[592],[608,632],[672],[640],[],[616],[],[512,536],[608,616],[584],[576,600,608],[576,592],[608],[],[],[576,616],[],[],[],[544,616],[560,568],[552],[],[592],[],[576],[584],[],[0],[],[],[496,600],[],[520,552,576,592],[592],[],[],[],[512],[552],[],[520],[552],[544],[],[],[552],[504],[496],[528],[504,512],[544],[],[],[464,488],[496],[],[520],[504],[536],[],[]] [(wc367,536)] (S hc367 (sn 9))
def hc3e3 := R9 wc3e3 656 [[576,584,632],[576,616],[624],[520],[648],[616,664],[616],[672,696],[688],[],[640,696],[696,712],[664],[],[],[688,712],[720],[672],[752],[672,744],[712,744,752,768],[],[],[672,704,712],[],[744],[704],[784],[728,776],[],[760,792,832],[808],[792,896],[],[832],[832],[],[752],[],[],[],[],[728],[],[680],[],[640,672],[640],[],[],[],[],[544,632,656],[],[632],[656],[608,640],[],[664],[656,672],[],[608,736],[],[728],[664],[680,744],[712,728],[752,768,784],[696,752,776,792],[],[],[736,744],[816],[],[760],[776],[],[736],[736,760],[],[],[],[],[728],[],[712],[696],[],[624,632],[608,632,664],[632],[640,664],[648],[],[],[656],[688,696],[],[],[],[]] [] (sn 9)
def hc1qd := R9 wc1qd 344 [[384,424],[352,408,416,424],[408],[416],[400,432],[],[448,456],[448,488],[480],[456],[512],[],[456,472,488],[472,488],[432],[],[448,480],[456,528],[],[448],[480,496,512],[],[472],[],[528,544],[],[528,536],[504,560],[576],[],[536],[],[552],[],[],[],[496],[456,464],[],[464,488,504],[],[],[536],[],[],[0],[440],[],[416],[408],[424,472],[432,472],[440,448,464],[],[],[456],[488,496],[464,552],[464,480],[],[568],[488,528],[536],[504,520,576],[576],[],[],[544,568],[536,552],[592],[592],[552,584,616,632],[624],[600,608,632],[600,624],[],[600],[648,656],[],[616,688],[672],[648,672],[],[624,664],[],[656],[680],[],[],[],[],[608],[592,640],[],[],[],[],[],[512,536,560],[],[],[560,592],[584,608],[560],[],[],[616,656],[],[0],[520],[552],[592],[592],[584],[544],[],[],[],[],[448],[448],[],[424],[]] [(wc1ui,408),(wc3e3,656)] (S hc1ui (S hc3e3 (sn 9)))
def hc2sw := R9 wc2sw 512 [[496],[496],[592],[528,592],[],[576],[504],[568,584,592,600,616],[616],[608],[],[536],[616,656],[600,632,696],[608],[600,616],[576,640,728],[],[],[],[],[592,616],[600],[],[],[576],[608,648,688],[640],[],[656],[],[576,680],[576],[640],[656],[],[592,640,712],[],[],[648,672],[672],[],[632,728],[664],[712],[696,728,736],[],[680],[712],[],[696,736],[],[720,768],[736],[],[720],[],[728],[760],[648],[648,712],[712],[720],[752,760],[704],[832],[720,744],[],[840],[816],[],[776],[768,784,816],[744],[800],[],[784],[],[784],[],[],[],[592,624],[],[640],[],[],[640],[584],[592],[]] [] (sn 9)
def hc2ak := R9 wc2ak 488 [[440,456,472],[440],[],[456],[512],[504],[464,512],[],[504,512],[520],[536],[528,592],[536,608],[],[536,544,576],[],[520,584],[576,680],[576,608],[],[616,656],[],[608,648,672],[624],[600],[704],[608,616],[736],[],[],[],[],[],[584],[592,624,632],[],[],[600],[616],[648],[],[],[],[512,520],[],[560],[520,528],[],[520,528],[552,576,584],[600],[560,576],[576,640],[616],[640],[],[560],[640,672],[624,640],[],[],[664],[672],[],[632],[624,640],[576,584,624],[600],[688],[],[648],[],[592],[664],[],[640],[592],[],[544],[584],[],[528,560,656],[],[],[],[544,568,576],[],[544,560],[576],[576],[616],[],[608],[],[528,632],[616],[],[568],[584],[],[472],[]] [] (sn 9)
def hc1oc := R9 wc1oc 408 [[344,352,360],[0],[408],[424],[416],[448],[384,472],[464],[432,464],[],[],[432,448],[472,496],[520],[456],[512,520],[],[464],[472],[544],[],[],[],[392,424],[352,384],[],[392,432],[408],[],[424],[408,416,432,440],[472],[440,448,488],[472,488],[432,456,504],[440,472],[440],[464,480,504],[504],[496,512],[],[],[488],[],[536],[488],[488,520],[528],[576],[528,560],[584,624],[528],[560,568],[592,600],[576,656],[648],[],[],[656],[568,648],[592],[],[624],[],[],[560],[576,624],[],[],[],[],[],[456,480],[464,472],[472,504,520],[512,520],[0],[520,536],[],[520,544],[600],[560],[544,568,576,584],[],[],[640],[568],[608],[560],[],[],[560],[568],[528,552,584],[],[],[600,616],[560,600],[584],[616,632],[],[],[576],[616,672],[],[],[616],[608,624,640],[],[],[],[],[],[480],[480],[520],[],[464,488],[],[],[],[0],[],[456],[],[],[432],[392,416,448],[432,448,456],[],[],[],[],[],[],[392],[]] [(wc1qd,344),(wc2sw,512),(wc2ak,488)] (S hc1qd (S hc2sw (S hc2ak (sn 9))))
def hcql := R9 wcql 184 [[224,232,240],[224,232],[240,248],[216,264],[280],[],[],[],[208],[232],[232,272,288,296],[],[248,264,272],[],[272],[304],[288],[],[],[0],[256],[240,264],[280,352],[304],[],[256],[288,320],[312,320,344],[328],[],[],[],[],[304],[312,320],[0],[280,296,336],[304],[],[328],[],[296,320],[312],[320,344,352],[336,352],[368],[376],[],[352],[336],[368,408],[384],[400],[376,432],[],[392,448],[432],[416],[424],[408],[464],[],[416],[408,416],[400],[432,448],[456],[440,472],[424],[504,528],[],[504],[448],[568],[],[456,480],[432,464,504],[480,512],[],[496,520],[],[456,496],[],[],[456,488],[504],[],[],[],[488],[],[448,488],[464,480,488,544],[424,488],[448],[],[],[],[504,520],[],[],[],[],[0],[0],[],[304],[],[],[],[192,224],[240,264],[224],[240,256],[],[],[272],[],[]] [(wcw2,288),(wc136,312),(wc21h,416),(wc1oc,408)] (S hcw2 (S hc136 (S hc21h (S hc1oc (sn 9)))))
def hc18k := R9 wc18k 304 [[264,328],[288,328],[],[344],[344,400],[328,360],[368],[368],[408],[],[328],[368],[400],[368],[352,384],[],[432],[384,496],[424,464],[368,400],[440,480],[],[440,448],[424,472],[],[],[440,528],[],[536],[],[440,472],[],[],[],[392,416,448],[472],[],[416],[456],[424,464,472],[],[448,520],[448],[432,496],[],[],[456],[],[472],[472,488,504],[528],[512],[512],[560],[],[480,520],[472,496],[],[488,512],[],[],[],[448],[512],[],[432,440,472],[],[416],[432,440],[432],[],[],[480],[],[344],[360,368],[416],[376],[],[416],[408],[],[304,336,344],[],[],[320],[328,360,376],[328,336],[336],[424],[384,392],[376,384],[],[376,424,440],[392],[],[400,424],[424],[472],[440],[416,424],[496],[],[],[440],[],[376,400],[408,456],[424,440,448],[472],[],[],[440],[456],[],[],[424,432],[432],[392],[464],[],[360,432],[],[],[416],[],[384],[],[],[344],[]] [] (sn 9)
def hc13m := R9 wc13m 264 [[296,312,328],[288,312],[],[],[304,312],[0],[280,312],[344,352,360],[312,352],[368],[328],[352,384],[],[352],[360,424],[392],[416],[384,400,416,432],[432],[400],[448],[424,432,464],[456,496],[],[],[],[448,464],[],[],[],[],[408],[424],[],[416],[416],[],[384],[360,376,384],[336],[344,376],[376,416],[352],[368,440],[384],[],[384,424,464],[408],[432],[432],[408],[520],[416,488],[],[],[432],[],[],[440],[400],[408],[408],[408,440],[],[424,448],[464,480],[456,472],[472,488],[464],[],[488],[488],[],[],[],[],[376],[352,408],[],[392],[408],[],[],[360],[],[],[320],[368],[],[272,288,312,328],[],[280,296,336],[320],[328],[],[304,360],[360],[336,368],[328],[360,416],[],[384],[],[336],[384],[],[328],[],[304,376],[344],[],[384],[],[336,344],[304,344],[],[360,408],[],[336,360],[360,392],[],[376],[376],[],[],[],[],[288],[320],[296,352],[],[328,352],[344,368],[],[],[]] [(wc18k,304)] (S hc18k (sn 9))
def hc1r9 := R9 wc1r9 384 [[376,384],[],[408],[408,440],[],[408],[416,488],[392,432],[432,464],[432],[464],[472],[496],[],[448],[],[416,432],[456,472],[424],[448,464,504],[],[456],[512,520],[464],[496],[512],[528,536],[544],[528,568,584,608],[560,584],[560,608],[584],[592],[632],[],[576],[],[528],[552],[568],[576,584],[600,608,616],[624],[],[608,616,672],[624],[],[],[],[],[],[],[656],[],[],[520],[544],[568],[568,576,592],[616,656],[],[584,592,608],[],[680],[616,648],[],[],[600],[],[544],[],[576],[],[488,496,536],[],[],[560],[],[480,512],[448,456],[432,512],[],[520],[],[],[464],[],[440],[504],[464],[472],[504,512],[480,536],[],[],[],[],[432,440],[],[416],[]] [] (sn 9)
def hczs := R9 wczs 264 [[272],[240,264,272],[360],[312],[304],[344],[304],[],[0],[296],[312,320],[],[320],[336],[328,344],[320,376],[320,368],[352],[],[384,392],[384,400],[],[360],[],[384,408],[0],[360,400],[376,400,408],[400,432],[],[416,432],[424],[],[400],[416],[432],[384,400,416],[472],[],[448],[472,488,496],[512],[400],[496],[472],[],[480],[],[],[400,456,464],[488],[488],[496],[456,528],[480,504,592],[520],[536],[504,544,552],[],[],[],[448],[504],[],[],[504],[464,520],[504],[536],[624],[],[],[],[],[416],[360,392,424],[440,480],[],[440],[480],[],[368,432,440],[472],[],[496],[456,496],[400],[432,464],[512],[],[],[],[],[],[],[384,392],[368,376,416],[],[],[],[440],[],[352,368,384],[],[],[416],[336],[384],[392],[376,392],[408],[],[416],[432],[],[360,368],[352],[],[376],[]] [(wc13m,264),(wc1r9,384)] (S hc13m (S hc1r9 (sn 9)))
def hcrm := R9 wcrm 232 [[240],[208,224,256],[240],[240],[224,264],[256,264],[],[],[272],[],[240,256],[248],[208,248,264],[240,256,264],[280,288,304,320],[288],[],[272],[312],[296,328],[336],[],[280,304,312,320],[304],[312,352],[],[],[304],[344,376],[],[328,384],[392],[296,368],[376,416],[336],[],[408],[384],[368,424],[424],[],[400,408],[],[],[],[376],[],[288],[352],[344],[],[328,360],[],[336],[344],[352,424],[336,344],[],[368,384],[],[],[328,376,384],[328],[376],[],[312,352,392,400],[],[400],[],[],[],[],[264,280],[328,344],[],[],[288],[],[232,296],[],[288],[288],[],[],[0],[256,272],[],[256,288],[248,280,288],[296,312],[],[288,320],[296,304],[],[320],[328],[320],[320],[336],[],[336],[],[320],[320],[],[280],[312,320],[312],[288,304],[280],[328,344],[],[],[304],[],[],[],[],[248,264,272],[280],[288],[],[256],[240,272],[],[280,312],[],[],[],[240,248,272],[272],[256,264,272],[280],[272],[],[],[],[216,232],[],[],[232,272],[256],[],[]] [(wczs,264)] (S hczs (sn 9))
def hcan := R9 wcan 112 [[96],[96,112,136],[104,120],[128],[],[],[120,128],[144],[],[],[120],[120],[120,136,144,152,160],[136,144],[144],[168],[],[144],[144,152],[168],[184,192],[192,200],[168,200],[200],[240],[232],[],[176,200],[0],[184,216],[0],[216,232],[208,248],[216,224],[248],[232],[],[208,240],[208,248],[248,288,296],[216,232,280],[],[288],[272],[],[264,296],[],[],[248],[264,288],[],[312],[],[280],[240],[256],[312,344],[296],[288,352],[264],[320],[360],[],[],[],[248],[264],[272,280,288],[272,280],[320],[],[],[288,304],[312],[296,312,328],[304,312,328],[320],[],[328],[408],[304],[392],[336,400],[392,408,416],[344,400],[408],[384,400],[432],[],[392,416],[],[448],[],[],[],[],[360],[],[],[312],[312,360],[312],[],[],[312],[328,352],[296],[352],[368],[376,408],[360,400],[],[400],[384,408,416],[360],[],[],[384,424],[],[368],[480],[416],[472],[],[],[320],[328],[312,360],[368],[],[],[],[],[],[],[0],[],[152,192],[184],[192],[184],[],[168,192],[],[176,200],[],[200,208,224],[],[208,224],[],[],[184,240],[216],[216,256],[],[],[208,216,240],[232],[],[192,224,240],[248],[],[240],[],[],[],[],[152,168],[144],[],[136],[176,192],[144,168],[],[],[152,176,184],[176],[],[],[176,184],[],[],[136,144,160,176],[],[136],[144,176,208],[],[],[],[152],[160,192],[],[176],[160],[],[],[160],[160],[160,176],[],[184],[],[168],[]] [(wcpl,176),(wcql,184),(wcrm,232)] (S hcpl (S hcql (S hcrm (sn 9))))
def hc1f6 := R9 wc1f6 352 [[304,328,368,400],[384],[360],[392],[],[360,400],[360],[416],[408],[408,416,432],[384,440],[400,408],[384,456],[],[464],[488],[448,512],[],[400,432,512],[456],[480],[520,528],[552],[512,544],[],[],[496,504],[536,568],[],[464,504],[504],[536],[],[480,584],[],[512,520,552,568],[512],[536,560],[],[528,552],[568,576],[],[600],[],[],[],[528],[584,592],[568],[632],[592,624],[],[],[584],[568,584],[568],[632],[656],[],[584],[],[],[],[408],[472],[496,528],[456],[528],[],[496],[512],[544,552],[504,536],[576],[544],[576],[560,592],[],[616],[],[],[504,520],[512],[504],[544],[528,608],[544,576,600],[],[],[],[576],[624],[],[],[496],[432],[504],[456,464],[],[],[408,416],[],[],[408],[],[424],[440],[384],[],[],[],[],[]] [] (sn 9)
def hc13y := R9 wc13y 312 [[328,368],[312,352],[272,344,352],[320,336,344],[],[328],[328],[],[],[368],[352],[352,384,392],[360,392],[384],[352,400],[392,400],[],[408,440],[392,400],[440],[],[],[384,408,424],[],[456],[],[408,432,456],[464],[448,472],[],[488],[552],[],[456],[416,456],[472],[],[],[],[392],[432,440],[432],[],[424],[400,424,432],[440,464],[],[],[392,440],[448],[],[480],[],[384,408,424,464],[456,472],[472],[],[464],[],[432],[],[448],[480],[472,520],[464],[472],[],[],[432],[408,448],[],[448,456,472],[464,472],[],[504],[528],[472],[],[],[480,496],[],[456,504,536],[512,560],[464,520],[496,520],[],[512,576],[536],[544,560,568],[544],[552],[552,608],[],[552,600,624],[576,600,616,624],[],[],[584,624,632],[608],[680],[592],[680],[],[640],[680],[576],[632],[],[],[600],[],[592],[],[592],[],[],[],[528],[],[528],[],[],[472,520],[536],[],[],[496,528],[],[496,520],[520],[],[],[352,384],[],[],[],[],[],[336,352],[304],[320,360],[],[],[360],[],[312],[368],[]] [] (sn 9)
def hctw := R9 wctw 264 [[280],[224,248],[256],[264,272],[280,296],[296,304,352],[320,336],[304],[320,344],[344],[],[],[296],[],[320],[328],[312],[320,344],[],[],[304],[312,344],[288],[312,352],[376],[],[],[],[312],[280,288,328],[272],[336,344],[336],[],[],[288],[],[272],[320],[],[264],[280,312,336],[328,336],[],[304,320,336,360],[344],[],[336],[336,352,376],[320,360],[416],[392],[376,400],[],[392],[384],[400,408,456],[],[424,432],[416,424,432],[440],[],[416],[],[424],[440,480,504],[448],[472],[472,480],[480,536],[464,488],[496],[],[],[],[456],[504],[],[],[],[],[],[328],[],[0],[360],[352],[],[],[320],[],[0],[320],[304,320,336],[352],[352],[336],[],[],[],[264],[288],[280,296],[],[]] [(wc1f6,352),(wc13y,312)] (S hc1f6 (S hc13y (sn 9)))
def hc2wv := R9 wc2wv 504 [[472],[544],[544],[560,568],[584],[544],[616],[],[560,576,584],[528,576],[600],[],[],[],[560,624,648],[608,664,688],[640],[616,624,656],[664],[632],[],[600,664],[664],[648],[656,688],[],[672],[664,688,704],[656,712],[800],[736],[720],[760],[752],[792,832],[768,832],[],[],[],[],[656],[696],[],[704],[],[],[688],[],[],[616,672],[],[584],[],[584,624,632],[],[584],[568],[552,624],[624,696,704],[],[624,656],[],[680],[672],[688],[],[],[616,648],[592,632],[],[],[640],[640,672],[680,688,704],[],[728],[704],[720],[728,760],[],[776],[808],[],[680,688],[680],[],[680],[],[712],[],[],[656],[656],[]] [] (sn 9)
def hcwo := R9 wcwo 280 [[232,240],[328],[296,312],[],[288,296],[320],[312],[312,352],[320,336,344,352,400],[304,328],[336],[408],[368,384],[432],[],[424],[368,432,440],[],[424],[],[424],[392,416],[],[],[328],[360,368],[368,384],[],[],[],[360,376],[288,336],[392],[],[368],[],[],[],[352],[384],[],[360,384],[368],[392],[392],[],[376,400,416],[],[408,416],[],[400],[376],[416],[],[384],[400],[344,392],[],[408],[424],[432],[400,464],[],[408,448],[],[424,432,448],[400,432],[464],[],[480],[],[],[432,464,480],[448],[464],[448,464],[],[448,480],[488,512,536],[520],[],[],[600],[504,520,560],[0],[520,536,544],[512,520],[],[512],[],[504,568,584,600],[],[],[536,584],[512],[],[520],[632],[],[536],[512],[576,632],[],[],[520],[568,592],[],[544,560,576,584],[],[560,616],[576],[664],[568],[],[560],[],[568,576],[656],[],[592,608,640],[600],[600],[],[584],[592],[584,616],[600],[608],[712],[664],[],[],[592,640],[],[592],[],[552],[],[592],[],[],[],[],[336,360],[352],[],[],[352],[304],[],[320],[]] [(wc2wv,504)] (S hc2wv (sn 9))
def hc7l := R9 wc7l 80 [[88],[88,96,112,128],[],[112],[128],[104],[],[88,112,120],[],[0],[96],[120,128],[120],[],[120,136],[128,152],[128,168],[128,136,176],[144],[152,160,176],[160,192],[],[],[144,160],[],[200],[224],[200],[232],[224],[],[184],[],[136,144,168],[],[176,184],[],[152],[176],[192,216],[],[184,208,216],[200],[224],[],[],[],[],[120],[],[],[136],[],[136,160],[152],[120,160],[],[],[144],[168],[152,176,200],[],[],[168],[168],[184],[168,200,208],[176],[192],[232],[232],[248,264],[232,264,272],[216,264],[216,224],[],[264,272],[],[264,288],[],[264],[288,304],[288,320],[288,304,312],[304],[304,336],[344],[376],[368],[],[],[312],[312],[336],[344],[360],[],[320],[],[],[232,336],[],[320,328],[],[344],[],[],[0],[232],[256,280],[272,288,304],[296],[304],[280,296],[264,288,312],[304],[],[352],[288,336],[328],[400],[344],[],[336],[],[288],[],[256],[],[272],[224],[272,280,312],[344],[312,320,336],[],[312,368],[344],[],[344],[],[320,352],[],[336],[320,360],[],[336],[],[288],[288,312],[376],[],[288,328,336,352,360],[328,336],[296,328],[352],[],[328],[],[352],[],[320],[328],[328,344,352],[],[352],[],[368,384],[],[408],[360],[],[328],[],[336],[336],[368],[],[],[],[],[0],[],[],[176,216,224],[],[],[184],[],[112],[]] [(wcan,112),(wctw,264),(wcwo,280)] (S hcan (S hctw (S hcwo (sn 9))))
def hchp := R9 wchp 176 [[152],[152],[168],[144],[208],[176,224],[216],[216],[],[200,216,224],[],[216],[232],[],[200,224],[232],[272],[208,256,264],[248],[],[240,248],[272,280],[288],[320],[],[280,296],[328,336],[312],[],[320],[288,304],[],[312],[],[296],[296,304,320],[304],[336],[],[304,312],[304,336,368],[336,368],[],[328],[],[288],[328],[],[320,336],[360],[336],[360],[360],[],[336],[],[304,320],[312,360],[352],[320,392],[],[],[],[],[],[216,264,288],[256,320],[],[],[280],[312],[296,336],[328],[312,344,352],[],[360],[],[288,304,312,352],[296,376],[352],[],[360],[],[328,376],[360],[],[352,376],[],[],[296],[336],[392],[392,400],[360,392],[376],[376],[368,400],[408],[384,408,416],[424,488],[472],[488],[],[472],[472],[456],[],[424],[480],[],[416],[464],[464,488],[464],[544],[496],[488],[520,536],[],[544],[504,520,552],[536],[544],[576,584,600],[536,560,592],[528,560,600,632],[608],[552],[672],[],[592,616],[],[616],[648,656],[624],[736],[],[624,648],[648],[],[],[],[],[600],[],[],[],[],[544],[],[],[],[392,416],[],[],[384],[384],[376],[],[400],[],[360],[],[288],[312],[328],[],[],[],[248,264],[224,232],[240],[],[],[]] [] (sn 9)
def hc1 := R9 wc1 2 [[8],[8],[16],[24],[24,32],[24,32],[24,32,40],[],[40],[32],[],[40,48],[56],[48,56,64],[72],[],[64],[72],[72,88],[80,88],[0],[72,88,96],[96],[],[104],[120],[104],[104,112],[152],[112],[144,152],[152],[176],[],[],[112],[144],[152],[136],[168,200],[160,176],[176],[176,200],[192,248],[176],[],[],[],[168,176,192],[200],[160],[184,208],[224,232],[],[],[216],[240],[232],[256,264],[240,264,280],[],[240,248],[],[224,248],[216,256],[264],[264],[264],[272,320],[264,312,320],[296],[],[304,344],[],[],[320],[],[336],[],[328],[264],[280,296,328],[],[],[288],[],[],[248],[304],[280],[240,288],[296],[],[264,288],[312],[288,336],[],[],[],[232],[],[192],[],[],[],[88],[],[],[64],[64,72,80],[80],[],[56],[72,80],[104],[88,96],[104],[104],[120],[136],[136],[144],[],[104],[104,112,120],[104],[128,136],[128],[120,128,176],[160],[136,152],[208],[176],[176,192],[192,216],[184,200],[216,224],[224,232],[],[216,224],[],[240],[248],[],[],[],[],[],[160],[176,192],[],[192],[200,208],[],[192],[216,240,248],[208,216,232],[],[216,224],[],[224,232],[],[224,232],[],[248,256],[],[256,272],[248,264],[],[],[248,272],[],[],[],[248],[240],[],[208,224],[],[256,264],[224,256],[248],[272],[216],[296],[],[288],[],[232],[264,288],[240,280],[],[256],[256,264,280,312],[],[272],[],[],[],[272],[240,272],[],[],[],[],[144],[],[120],[128],[128],[128],[],[104],[],[72],[104],[104],[],[80],[72],[88,96,104],[],[88,96],[112],[],[104],[136],[104,136],[112,120],[144],[144,152],[],[],[104,136,144,152],[128],[],[],[136,144],[144,176],[144],[136],[136,152,192],[152,184,200],[208],[192],[208,232],[],[],[144,152,192],[],[],[192,200],[168,208],[224],[],[],[208],[224],[208,224],[],[],[160],[],[],[176],[],[0],[],[144],[144],[168],[],[],[96,112],[],[],[],[],[]] [(wc7l,80),(wchp,176)] (S hc7l (S hchp (sn 9)))
def hc65f := R9 wc65f 1024 [[1032],[968],[960,1056],[1040,1072],[1112],[],[],[1056,1064],[1008,1024],[1096],[1008,1024,1064],[1016],[],[],[1104,1176],[1064,1080],[],[],[1080],[1112],[1120,1176],[1088],[],[1152,1168],[],[1120],[1112],[],[1168],[1112],[1088],[1120,1160],[1096,1104,1160],[],[],[],[1064],[],[976,1064],[1016,1088],[],[],[]] [] (sn 9)
def hc5xe := R9 wc5xe 904 [[968],[960,1000],[976],[952],[992],[1040],[992],[1032,1072],[],[1048],[1048,1096,1144],[],[1104],[1112],[],[1040,1144],[],[1048,1080],[1128],[],[],[936,960,992,1016],[984],[1000],[],[936,976,984,1024],[912,944],[944,1016,1032,1040],[],[],[976],[952],[1096],[1016,1032],[1008,1040,1080,1136],[],[],[],[1040,1064,1096],[1136],[],[1040],[],[1136],[],[],[],[1032,1048],[],[1032],[],[944],[1032],[],[],[0],[928,968],[976],[],[],[]] [(wc65f,1024)] (S hc65f (sn 9))
def hc595 := R9 wc595 728 [[840,864],[832,912],[816],[760,848],[],[],[872],[840],[888,896],[864],[920],[],[912],[872],[896],[936,952],[],[904,920,928,976],[0],[976],[],[896],[960],[952,976],[],[],[968],[992,1008,1024],[],[944,952,992,1016],[936],[968],[1016],[1080],[992],[1056],[1024],[1048],[],[],[944,968],[],[],[1008],[992],[],[1032],[],[848],[]] [(wc5xe,904)] (S hc5xe (sn 9))
def hc47j := R9 wc47j 688 [[744],[736],[720],[744,760],[],[752,784],[],[712,736,760,776],[],[792],[720,784],[760],[792,800],[776],[760,816],[880],[],[728,800,880],[0],[],[872,896],[832],[848,856,888],[],[904],[840],[],[824,888],[],[840,880,888],[808],[],[872,904],[872],[],[],[856,888],[904],[],[904],[896,912],[880],[],[960],[],[872],[856],[840,872,896],[],[],[800],[872,888,952],[],[],[864],[],[],[808],[744,824],[],[],[752,768,800],[736],[752,768],[],[872],[848],[],[688,744,784],[784],[],[],[760],[800,832],[872],[],[],[752],[776],[816],[824],[840],[],[]] [(wc595,728)] (S hc595 (sn 9))
def hc33t := R9 wc33t 552 [[592],[488,568,584,608],[680],[568,656],[],[648],[],[616],[568],[624,640],[688],[608,656],[632],[632,656,680],[688,696],[0],[712],[704],[736],[744],[720,792],[768],[768,776],[760],[],[784],[],[744,760],[736],[736],[736,792,800],[],[720,776,784],[776],[792,816,824,856],[824,840],[],[800,856],[],[],[840],[896],[],[],[],[],[744],[776],[752,856],[],[816,848],[744],[936],[840],[],[920],[832],[904],[],[752,768,800],[800,824],[],[880],[],[],[824],[],[752],[],[728],[],[704],[],[632],[712],[688],[],[616],[648],[688],[],[576,640],[592,616],[],[],[],[]] [(wc47j,688)] (S hc47j (sn 9))
def hc2ty := R9 wc2ty 536 [[528,560,584],[],[],[544,576,584,616],[584],[],[552,632],[0],[592],[592],[632,656,672],[656,736],[],[632,664,680],[624],[664],[624],[696,736],[],[696],[696],[696],[760],[],[664],[],[648],[648],[648,656],[],[],[600,608,648],[648],[640,656],[640],[640],[],[568,704],[648,720],[632],[664],[],[664,680],[640],[704],[],[688,696,704],[680,720],[],[],[],[],[672],[672],[],[616,648],[640,688],[672],[664,696],[680],[696],[688,752],[],[656],[752],[736],[],[],[632,648],[],[632,720],[664],[664,728],[],[672],[],[600,704],[],[656],[],[616],[],[576],[],[],[552],[608,624],[584],[],[576,584,592,632],[],[624],[632],[],[],[],[]] [(wc33t,552)] (S hc33t (sn 9))
def hc443 := R9 wc443 640 [[696],[656,736],[664,752],[696],[720,768],[728,736],[696,712,736,776],[784],[704,712],[776],[728],[776,808],[856],[704,792],[824],[856],[864],[880],[880,928],[832],[856],[896],[920],[],[808,928],[],[832],[],[],[752],[808,832],[840],[808,832],[],[792],[896,904],[],[864,904],[952],[896,928],[840,872],[888,920,928],[],[912],[],[],[],[],[912],[],[],[768],[760],[768],[],[],[],[],[760],[752],[744,808],[],[792],[],[],[712],[],[]] [] (sn 9)
def hc37m := R9 wc37m 576 [[560,592],[584],[],[560],[624],[624],[608,696],[],[592,608,624,656],[672],[],[592,640,656],[],[672,728],[],[],[],[],[664,696],[640,688,728],[0],[704],[640],[720],[648],[696,720],[720,736,760],[],[728],[],[712],[728],[768],[848],[744,768],[768,784],[],[],[784,832],[816],[832],[824],[],[],[712,784],[752],[672,744,768],[728],[816],[728],[],[760],[],[],[752],[808],[744,752],[],[720],[824],[],[672],[696],[696],[704],[752],[704],[],[]] [(wc443,640)] (S hc443 (sn 9))
def hc6h6 := R9 wc6h6 1024 [[1040,1080],[1040,1080,1096],[1032,1120],[1048,1112],[],[1104],[1112,1136],[1080],[1072,1184],[1112,1144,1184],[1208],[],[],[1112],[1200],[1128,1264],[],[],[1080,1120],[1264],[1112,1208],[],[1272],[],[1144],[],[],[1032,1112],[1088],[1176],[1080,1160],[],[1128],[1160],[],[1112],[1096,1104,1160],[1168],[1184],[],[],[1168],[1152,1176],[1128,1168],[],[],[],[],[],[]] [] (sn 9)
def hc6p1 := R9 wc6p1 1152 [[984,1144],[1096,1168],[1104,1136],[1168],[],[1104,1136],[],[1096,1184,1208],[1096,1184],[],[],[1184,1200],[],[1112],[1088,1144],[1232],[],[1208],[1192,1216],[1160],[],[],[],[],[1072,1160],[],[1064,1152],[1112],[1096,1176],[1112],[1112,1200],[],[1200],[1248],[1192,1248,1272],[],[1216],[],[],[1128],[],[1112],[1064],[1136],[]] [] (sn 9)
def hc61f := R9 wc61f 960 [[952,992],[952],[936],[968,1000,1040],[1040,1056],[1072],[],[1064],[],[],[1032],[1072],[1008],[992],[],[952,1024],[],[1048],[1024],[1008,1032,1048],[],[],[1032,1104],[1024,1056,1096],[0],[1072],[],[1080],[1048,1120],[1072,1088],[1032,1080,1112,1152],[],[],[1152],[1104],[1112],[1112,1208],[1024,1184],[1152],[],[],[1120],[],[0],[1104,1128],[1088],[],[],[1048,1056],[1064,1120],[1056],[1104],[],[],[],[1040],[]] [(wc6h6,1024),(wc6p1,1152)] (S hc6h6 (S hc6p1 (sn 9)))
def hc5vl := R9 wc5vl 952 [[1000],[960,976,984],[872],[],[856,896,984],[960],[],[952,992],[992,1016,1024,1072],[],[1000],[1048],[1024],[976,1056],[],[992],[],[992,1000],[1000],[1016,1032],[],[1056],[1048],[],[968],[],[952,968],[],[1024],[],[],[],[872,928,960],[912,952,1000,1008],[848],[984],[1040],[1040],[1072],[960,1008],[],[],[920,1016,1024],[],[],[984],[],[1000],[984],[],[],[944,1024],[952],[960],[],[],[0]] [(wc61f,960)] (S hc61f (sn 9))
def hc50u := R9 wc50u 832 [[768,832],[824,840,864],[768,816],[],[],[],[832],[808],[792,880],[792],[808,832,848,872,896,904,944],[904],[848,888],[904],[992],[],[],[904],[896],[],[888],[],[],[880,888],[],[880],[896,912,944],[920,928],[928,968],[],[944],[960],[968],[],[856,912,952],[888,968],[936,984],[960,992],[],[1040],[],[968],[968],[944],[],[],[880,904],[976],[976],[],[],[0],[832],[],[],[],[],[856],[],[768],[832],[840],[880],[896],[872],[856],[848,920],[],[920],[]] [(wc5vl,952)] (S hc5vl (sn 9))
def hc28w := R9 wc28w 464 [[480,488],[464],[],[512],[528],[480,520,528],[504,552],[],[536,568],[0],[504],[560,568,576],[536,584],[592],[],[],[560,616],[],[584,608,616,632],[560,576,608],[],[],[],[],[608],[608],[],[584],[],[576],[576,624],[0],[592],[608],[632],[592],[592,624],[672],[592],[624,664,680],[640],[],[712],[656,768],[712,720],[],[],[688],[768],[704,784],[728,744,768,776],[],[],[],[816],[768],[744],[],[728],[736],[752,776],[784],[768],[736,784],[],[752],[],[736],[784,800],[712,872],[],[800],[832],[],[768,792,832],[],[872],[832,864],[824],[],[832],[848],[840,848],[],[],[0],[],[],[504,568],[],[],[504,512],[568],[],[496,560],[],[544,552],[],[]] [(wc2ty,536),(wc37m,576),(wc50u,832)] (S hc2ty (S hc37m (S hc50u (sn 9))))
def hc345 := R9 wc345 552 [[560,584],[544,552],[624],[528,568],[],[608,616,632],[],[624,672],[656,696],[680],[648],[640,648,680],[],[680],[680,760],[704],[664,752],[],[712],[720],[],[704],[704,720,752],[],[704],[736],[744,752,760],[],[760],[712,752],[784],[],[784,808],[776],[848],[],[],[704],[720,768,816],[696,824,848],[776,792],[],[],[],[],[768,776],[],[752],[784],[824],[],[],[672,720],[],[712,728],[720,784,800],[704,736,752],[728,856],[],[808],[816],[768,800],[],[808],[808],[],[],[784],[784],[],[],[816],[],[752,768],[744,768,808],[],[],[],[],[],[],[],[624],[],[608,632],[],[568,656],[616,632],[],[656],[],[632],[],[616],[584],[592,632],[],[]] [] (sn 9)
def hc1vu := R9 wc1vu 408 [[456],[416,456,472],[424,456,488],[448,456,536],[488],[456,480],[],[504,512],[],[488],[],[488],[472,528],[472,480,520],[],[520],[],[520],[536],[568],[],[520,568],[536],[],[440,456,480,496],[536],[],[],[552,592],[],[496,560],[488],[],[576],[],[],[480],[504],[496,528],[496],[480,504,552],[],[],[488,544],[],[512],[],[520],[488,496,512],[],[],[],[488],[464,480],[0],[480],[504,528],[496,544],[504,552],[440,520,568],[496,528],[592],[560,608],[536],[],[536,560],[],[],[512,544,592,600],[],[536],[584],[592],[],[544,568],[],[],[],[536],[560],[576],[],[],[],[512,544],[496,576],[],[544],[],[528],[536],[],[488,504],[520],[496,504,536],[],[],[],[520],[584],[544,552,560],[536,560],[576],[552,568,616],[0],[],[],[576],[560],[584],[],[520],[],[520],[504,560],[],[560],[],[],[464],[],[]] [(wc28w,464),(wc345,552)] (S hc28w (S hc345 (sn 9)))
def hcyu := R9 wcyu 288 [[312,320],[304,320],[312,336],[],[280,320,376],[296,352],[336],[352,400],[384],[392],[],[384],[392,416],[432],[344],[],[],[368],[352,368,376],[368,384],[400],[],[336],[384,400],[368],[416],[440],[408,464],[0],[392,456],[],[440,472],[424,480],[],[],[440,464],[480],[440,456],[456,480],[464,488],[480,552],[496,528,552,584],[],[],[504],[],[528],[],[],[480,496],[456],[],[520],[],[496,520],[464,488,600],[480],[],[544],[],[592],[],[],[],[416,440],[],[],[400],[384,408,416,432],[],[424],[],[440],[432],[],[],[336],[368,456],[],[376,384],[408,424,456],[368,392],[424],[],[416],[448],[440],[440],[472,488],[456,504,512],[504],[504],[432,512],[512],[],[496],[512],[496,528,552],[],[576],[],[528],[],[],[472],[528],[472,496],[560],[544],[],[536],[536,624],[],[],[],[],[],[368,408],[376,384],[408,448],[],[448],[464],[472],[],[424],[440],[424,456],[424,440],[],[],[],[392],[408,440],[],[424,464],[496],[],[464],[472],[472],[480],[464,512],[504,512,560],[544],[],[],[480],[],[],[328,344,408],[],[368],[368],[],[],[336],[368],[],[],[336],[344],[344],[],[304,320],[],[304],[]] [(wc1vu,408)] (S hc1vu (sn 9))
def hcj := R9 wcj 16 [[16],[16],[24,32],[32,40],[32],[40],[56],[48,64],[56],[64,80],[48,64,80],[64,80],[112],[128],[112,120,128],[],[],[],[80,96],[],[104],[112],[],[],[64,72,80,88,104],[104],[],[80,104],[96,104],[96,104],[104],[136],[128,136,160],[144],[104,136],[152],[160],[152,168,176],[],[168,184],[],[160,192],[200],[],[192],[],[],[152],[152],[168,192],[],[136,176],[168],[],[],[136],[152],[144],[152,176],[200],[],[176],[136,184,192],[200],[160,200],[200,208],[184,232],[],[],[232],[224,240],[216,232],[],[208,240,256],[248],[288,320],[224,264],[272,296],[272,288,336],[],[0],[],[240],[304,328],[304,320,336],[],[336],[352],[],[360],[336],[328,336,392],[],[312,376],[384],[],[336,352,360],[],[],[],[],[272],[],[248,264],[312],[312],[312],[328],[368],[],[304],[312],[296],[336],[328],[],[264],[],[248,264],[280],[],[256,264,288,320],[264,280],[],[],[264],[],[],[],[216,264],[],[224,248,280],[272],[288,296],[],[280],[],[240],[288,296],[256,280,296],[320],[],[280],[296,304,312,328],[],[336],[336,344],[],[336],[392],[352],[],[],[],[296,336],[312],[288],[320,328],[],[352],[],[],[],[],[208],[248,256],[288],[],[280],[],[176,208],[],[],[184,200,208],[],[184],[208],[],[184,208],[],[216],[200,216],[],[208],[],[176,184,192,208],[],[],[208],[192],[192],[192],[232,256],[224,256],[],[],[208,240],[272],[256],[288],[272],[],[],[],[112,128],[136],[168],[168,184],[152],[160,168],[200],[],[168],[],[168],[176],[],[136,152],[],[],[104],[112],[112,120,152],[176],[],[128],[120],[],[],[],[],[],[96],[],[96],[],[72,88],[96],[],[104],[],[],[],[32],[]] [(wcyu,288)] (S hcyu (sn 9))
def hc7 := R9 wc7 8 [[8],[16],[8,16,24,32],[24],[32],[32],[48],[40],[48],[64],[],[32],[],[24],[],[24,32],[],[16,24,40],[],[24,40],[40,48],[40],[48,64],[],[64],[64,80,88],[],[80],[80,88],[88],[],[96],[112,120],[104],[],[112],[],[96],[72,88],[112],[],[88,96],[104],[],[104,112],[104],[],[],[48],[48,56],[48,56],[],[56,80],[80,88],[88],[],[72,88,96],[96],[88,96],[112],[],[88],[112],[104],[120],[],[72,88],[80],[80,112],[],[96,104,136],[112,120],[128],[],[],[96,104],[],[120],[120,144],[112,144,152],[],[152],[144],[],[],[112],[136],[152],[],[128],[],[88,96],[],[],[],[72],[56,72],[],[80],[80],[72],[112],[112],[112,136],[],[112,120],[128],[128],[160],[],[],[56,64],[64],[88],[88,96],[88,96],[112],[104,120,128],[],[112],[104,112],[144],[],[96,120,128],[128],[144],[136,152],[128,144],[128,176],[],[],[144,200],[144],[],[160],[176],[],[144],[184],[],[],[],[],[88],[128],[120],[128],[120,136],[],[120,152],[136,144],[],[144,160],[],[],[168],[152,168],[],[],[72,96],[112],[112,120],[104,112],[96,128],[136],[160],[144],[136],[160],[192],[160,200],[192],[176],[200],[200],[],[200],[],[96],[120,144],[136],[120,144,168],[144,160],[],[],[144],[184],[168],[],[168],[128,144,176],[176],[152,192],[184,192,224],[],[192],[],[208],[192],[216],[232],[248],[],[176,192],[],[176,216],[],[192],[200,224],[],[224],[],[144,176],[168],[],[],[184],[160,176,184],[184,192],[224],[],[168,216],[208,256],[256],[],[],[],[],[],[128],[],[],[104,112,128],[],[112],[104],[144],[144,152],[],[144,176],[],[160],[176,192],[],[],[],[],[],[],[40,48],[],[]] [] (sn 9)
def hc0 := R9 1 1 [[2,3,4,5,6,7,8],[0],[4,8],[8],[8,16],[],[],[8,16],[16],[32],[24],[],[],[8],[8,16],[16,24],[],[],[24],[32],[32],[],[2,4,6,8,10,12,14,16],[16],[16],[16],[32],[40],[24,40],[],[40],[48],[56,64],[64,72],[],[88],[80,88],[88],[104],[],[72],[88,104],[96],[],[],[],[16],[16],[16,32],[32],[40],[],[32,40],[48],[32],[40],[],[40,48],[48],[48],[56,64],[64],[],[48],[64],[80],[64,72],[88],[104],[112,120],[120],[88,104,128],[120,136],[104],[],[],[128],[128,168],[],[152,160],[],[152,184],[],[],[128],[144,152],[144],[],[152],[144,168],[152,176],[168,184],[168,184,192],[184],[],[184],[],[192],[208],[208],[],[],[144,200],[176],[],[],[168,184],[168],[],[],[104],[96],[120,128],[136],[],[136,160],[],[],[96],[88],[],[],[16],[16],[16],[32],[],[16],[16],[32],[32,40],[32],[32],[],[32,40,48],[],[40],[48,56,64],[64],[56,64,80],[56,72],[88],[104],[88,96],[112],[104],[112,120],[],[],[],[88],[72,104],[88,96],[],[80],[88,120],[104],[],[104],[88,96,112,144],[136],[],[],[],[112],[],[],[],[80],[],[],[64],[],[],[16],[16],[24,32],[16,32],[],[],[],[16],[16],[16],[32],[],[16],[16,24],[],[24],[16,24],[32],[40],[32,56],[],[56],[],[32],[],[0],[8],[],[4,8],[16],[16,24],[32],[32],[],[24,32],[32],[32],[],[16,32],[24,32],[32],[40],[],[40,48],[],[40],[48,64],[64,80],[72],[],[],[],[],[],[0]] [(wc1,2),(wcj,16),(wc7,8)] (S hc1 (S hcj (S hc7 (sn 9))))
def hdxu := R10 wdxu 351 [[324,333,360],[],[324,351,405],[],[360],[378,414],[405],[],[],[351,369],[360,369],[],[387,405,423],[432],[432],[],[],[423],[387,423],[],[360,441],[423],[486,513],[],[450],[],[441],[486],[423],[486],[522],[513,576],[],[459,477,495,513],[540,549,603],[],[],[],[],[477,549],[531],[540],[549,576],[],[603],[],[],[522],[],[378],[],[396,423],[360,396],[378],[360,387,396],[360,369],[360,378,405,423],[405,441],[],[405,432,441],[396,459],[423],[486,513],[],[468],[],[],[396,414,423,459],[459],[450,477,504],[],[459,495],[441,495,513],[],[513],[450,486],[495,531],[513],[],[],[],[531],[486,504,513],[504],[486],[],[],[567],[],[],[459,486,495],[],[],[],[495],[486],[450],[459,468,486],[],[450,468,513],[],[531,558],[],[],[486,495,504],[513],[486],[],[],[486],[486,504,585],[],[522],[531],[],[],[],[],[],[414,459],[],[],[],[],[378,459],[405],[441],[432,522],[423],[477],[],[],[441],[423],[],[],[],[387,396],[414],[468],[405],[405,441],[],[],[],[405],[],[378],[423],[]] [] (sn 10)
def hd3j := R10 wd3j 45 [[54],[54],[72],[63],[72,81],[90],[90,99],[99,126],[81],[],[],[108],[117],[108,117],[],[153],[153],[144,153],[135],[],[135],[162,180],[189],[198],[234],[],[],[99,108],[126],[90],[99,135],[117,126],[153],[162],[126],[144,153,171],[162,207],[],[162],[189,216],[],[189,198],[207],[],[234],[198],[],[],[171],[189],[180],[198],[180,198],[216],[198,207,252,261],[243],[],[243,279],[234,243,288],[],[252],[279],[261,297,324],[],[],[],[261],[297],[279,288,306],[279],[],[297],[315],[],[243],[270,288,315],[297,306,315],[288,333,342],[],[324],[342],[],[351],[360],[396],[],[],[315],[333,369],[297,342],[],[],[333],[360],[],[324],[315,351],[288,306,324],[342],[],[324,351,405],[],[342],[],[297],[324,333],[351],[423],[],[],[297,333,351],[],[297,387],[342,360],[360,378],[360],[],[369,378],[432],[378],[],[342],[342,387,423],[387],[405,414],[405],[477,486],[450,522],[],[477],[],[432],[459,495],[432,522],[477],[],[],[468,477],[459],[513],[],[522],[],[],[],[414,459],[360,423],[423],[441],[],[396],[450],[450,477],[],[486],[432,486],[],[477],[486],[513,540],[],[486,504],[540],[],[],[],[333,351,396],[333,396],[],[],[],[],[360],[360],[],[0],[],[333],[],[252,288],[243],[270],[288],[270],[306],[279],[297],[],[234,243,252],[],[],[],[225,234],[252],[],[261],[252],[],[],[],[126,144],[],[],[],[99,108,117],[],[99],[],[108,117,135],[135],[108],[108],[144],[153],[162,180],[171],[171,189,207],[171,207],[189,225],[],[],[180,189],[189],[216],[189],[225],[],[],[180],[180],[198],[234],[189],[234,243,252],[],[207,234,261],[],[],[261],[279],[324],[],[234],[252],[306],[297],[],[],[],[],[]] [(wdxu,351)] (S hdxu (sn 10))
def hd147 := R10 wd147 450 [[405,441],[432],[396,477],[],[477],[477,495],[],[],[405,450,513],[450],[468,477],[468],[],[414,450,459,522],[],[],[432,450],[441,495],[],[477,495,522],[468,513],[531],[468,522],[558,576],[495,576],[522,558],[],[],[558],[567,621],[],[],[],[],[504,549],[558,603],[495,558],[],[576],[567],[531,558,567],[558],[],[603,621],[],[],[],[],[],[522],[522],[495],[513,567],[567,621],[],[612],[],[],[459,540],[504,576,585],[540],[],[594],[621],[603],[531,576],[576],[594,603,630],[585,594],[666],[],[639],[],[639],[612],[603,675],[],[],[549],[],[630],[630,639],[],[],[],[531],[],[531],[],[459,486,513],[513],[],[486],[],[450],[],[441,468],[414],[],[],[414,450],[],[423],[477],[441,450],[],[459,477,522,531],[],[522],[531,558,576],[495],[],[504,522],[531,567,594],[594],[],[],[540],[],[],[],[513,522,540],[486],[495,540,576],[],[],[],[459,486,495],[513],[513],[567],[522],[],[549],[558],[513,585],[],[558],[567],[603,621],[],[],[504,549,567],[558],[],[],[459],[],[],[558],[]] [] (sn 10)
def hdcd := R10 wdcd 180 [[144,162,171],[162],[144,162],[171,198],[],[],[180],[180,198],[180,207],[180,225],[171,180,198],[216],[],[216],[225],[225],[198,207,243],[198],[216,225],[279],[297],[],[252],[234,270],[],[225],[],[],[198],[],[198,207],[],[],[],[180],[198],[],[198],[171],[216],[],[153,162],[153],[],[],[144,153],[180],[135,153,171],[],[171],[171],[162],[],[189],[153,189],[198],[],[171,180,189],[225,243],[171,198,225],[],[225],[243],[],[180],[207,216],[207],[],[207,261],[234],[225,243,261],[252,279],[252],[],[],[],[261],[261,288],[315],[279],[306],[],[261],[297],[],[207,261],[],[],[198],[],[],[216,243],[207],[198,252],[234,243,252,279,297],[270],[],[234],[243,252,261],[297],[288],[270],[279],[],[],[270,279],[279,315],[],[270,297],[],[],[279],[],[243],[225,279],[],[288],[270,297,306],[],[252],[],[297],[324],[342,378],[],[333],[],[],[225],[252],[261],[],[225,252],[225],[207,225,234,252],[],[189],[],[279],[],[225],[243,270],[288],[261,270,297],[297],[270,288,333],[],[],[],[252],[],[306],[315],[],[],[180,225,261],[243,261,288],[234,270],[252,270,297],[306],[306],[],[],[],[],[],[252],[261],[297],[],[261],[],[279,297],[288],[279],[279,306],[315,333],[306,333],[],[306,342],[],[369],[351],[],[261,306],[],[306],[324,396],[333],[333,360],[387,396],[],[],[],[342],[342],[360,387,414],[387],[396,414],[396],[396,423],[450],[0],[],[396,405,441],[],[],[],[441],[387],[432],[423,459],[],[441,450],[],[],[360,378],[369],[396],[441],[468],[432],[522],[],[405],[],[],[],[],[]] [(wd147,450)] (S hd147 (sn 10))
def hdb4 := R10 wdb4 126 [[153],[99,126,144,153,162],[135,171],[135],[153,162],[162],[153,180],[171,180],[],[],[198],[198],[180,198,207,216],[207],[243],[234,243],[243,261],[234],[],[279,297],[252,288],[288],[],[270],[288],[306,324],[288],[324,342],[315],[315,387],[],[],[342,351],[],[],[279,306],[306],[297,342],[],[],[297,306,342],[342],[360],[342],[351,369,378],[],[360],[333],[369,414],[],[405],[],[369,378],[396],[369],[],[],[360],[315,342],[],[],[],[],[],[225],[234],[216],[234],[],[198],[],[],[],[162,171],[],[189,198],[180],[],[180,189],[189],[189,207],[207],[216],[234],[],[],[198,207,216],[189],[225],[],[],[],[],[153],[],[126,153,162],[],[144],[153,171,180],[207],[207,216],[162],[207,216],[234],[],[],[207],[207,234],[234],[],[225],[],[198],[],[153],[189,198],[180,189,243],[234],[],[207,243],[180,216],[216],[],[],[207,234,243],[],[],[180,216],[234],[261],[252],[279],[279],[306],[315],[234],[342],[387],[360],[],[216,243],[],[198],[],[],[162,171,225],[198,216],[189],[],[],[216,243],[234,252],[261,270],[252],[243],[234,261],[297],[252],[],[],[234,243],[288],[],[279],[],[],[207,216],[189,225],[261],[288],[],[225],[261],[],[],[189,198,207,216],[207,216],[207],[],[207,216],[],[],[189],[216,243],[],[225],[],[198],[207,234],[],[],[216],[],[153],[],[]] [] (sn 10)
def hd2oo := R10 wd2oo 1197 [[1278,1305],[1287],[1269,1332],[1314],[1224,1296],[1332,1341],[],[1305,1323,1332],[],[],[],[1278],[1350],[1359],[],[1260],[1377],[1296,1332],[1341,1449],[],[1332],[1359,1404],[1368,1458],[1377],[],[1332,1458],[],[1413],[1431],[1440],[],[],[],[1224],[1242],[1296,1314],[1251],[1422],[1341,1404],[1323],[],[1287,1431],[1278],[1377,1413],[],[],[],[1278],[]] [] (sn 10)
def hd34w := R10 wd34w 1431 [[1431,1476],[],[1395,1431],[],[1485],[1359,1404],[],[1485],[1458],[1512,1548],[1431,1512],[1476,1494,1566],[],[1584],[],[1494,1539,1557],[1485,1584,1647],[1593],[],[],[],[1521,1530,1674],[],[],[],[1611],[1557,1593],[1629],[],[],[],[]] [] (sn 10)
def hd2yq := R10 wd2yq 1296 [[1323,1386],[1359,1413],[],[1341,1413,1422],[1368,1395],[],[1413,1485],[1368],[1458,1467],[],[],[1377],[],[1350],[],[1404],[1377,1413,1431],[],[1377,1404],[1386,1449,1521],[1440],[1467],[],[],[1458],[1467],[],[1377,1431,1539],[1512],[],[],[1566],[1440],[1575],[],[0],[]] [(wd34w,1431)] (S hd34w (sn 10))
def hd2vu := R10 wd2vu 1413 [[1395],[1350],[1242,1377],[],[1314],[1395],[1386],[1359],[1377,1386],[],[1350,1413],[1413,1458],[1440],[1440,1485],[1467],[1440],[1458],[1422],[1503,1557],[1557],[],[1494],[1422,1593],[1611],[1548],[],[],[],[1413],[],[1458],[]] [] (sn 10)
def hd2ik := R10 wd2ik 1224 [[1197],[1224,1233],[1224],[1260,1269],[1188],[1242],[1296],[1197,1269],[1251],[],[1332,1413],[1242,1251,1287,1305,1368],[1314,1386],[1296,1377],[],[1422],[],[1341],[],[],[1287,1296],[1278,1323,1350,1368,1395],[],[],[1359,1386],[1278],[1431],[],[1377],[1413],[1413,1467],[],[],[1368],[1377],[],[],[0],[1314],[],[1341],[],[0],[1269],[],[]] [(wd2yq,1296),(wd2vu,1413)] (S hd2yq (S hd2vu (sn 10)))
def hd2g0 := R10 wd2g0 1125 [[1170,1188],[1125,1152],[1233],[1134,1170],[],[1188],[1134],[],[1170],[1188],[],[1125,1170,1188],[1224],[1161,1197],[1170,1197,1206],[1233,1269],[],[1215],[],[1197],[1215],[1233,1287],[],[],[1179],[1215,1251],[1269],[],[1206],[1287,1323],[1269],[1260],[],[],[1170],[1170],[1170,1278],[],[1260],[1233],[1269],[1287,1395],[],[],[1224],[],[]] [] (sn 10)
def hd2el := R10 wd2el 1134 [[1098,1125],[1116],[1080,1125],[1098,1170,1215],[1224],[1107,1116,1224],[1188],[1242],[1197,1242],[],[1170,1197,1269],[1296],[1242],[1224,1332],[1296],[1278,1350],[],[1287],[],[1314,1332],[1278],[],[],[0],[1224],[1269],[],[1107],[],[0],[],[1143,1206],[],[],[0],[1089],[]] [(wd2oo,1197),(wd2ik,1224),(wd2g0,1125)] (S hd2oo (S hd2ik (S hd2g0 (sn 10))))
def hd2gu := R10 wd2gu 1206 [[1161],[1089,1233],[1197,1206,1215,1305],[1278],[1215,1314],[1161,1251,1296],[],[1224],[],[],[],[],[],[1350],[1197,1215],[],[],[1134,1269],[1215],[],[1224],[1152,1197],[1269],[1197],[1296],[1269,1323],[1314,1332,1359],[1323,1395],[],[],[],[1287],[1323],[1341],[1368],[],[1350],[1251,1350],[1251,1260,1296],[1377],[1224],[1305],[1350],[],[],[],[1323],[],[]] [] (sn 10)
def hd4b9 := R10 wd4b9 2097 [[2079],[2016,2106],[2070],[2115,2169],[],[2097,2106],[2196],[2196],[2196],[2151],[2169],[],[2106],[],[2124],[1989],[2124,2142,2160],[2115],[2223],[2250],[],[2142],[],[2097],[]] [] (sn 10)
def hd46o := R10 wd46o 2007 [[1998,2061],[1998,2043],[1953,2052,2070,2088],[],[1998,2052],[],[2142],[1971],[],[2052],[2124],[],[2034],[2061],[2016],[2061],[],[1998],[1980],[2016],[],[2232],[1962,2124],[2097],[2070,2142],[],[],[]] [] (sn 10)
def hd418 := R10 wd418 1935 [[1899,1917],[2007,2034],[1980],[1953],[1971,1989,2043,2124],[1935],[1998,2070],[2070],[],[2061,2106],[],[],[1953],[2025,2097],[1998,2034],[],[],[0],[],[2088],[2088],[2133],[2007,2052],[],[],[2052],[2007],[0],[1944],[]] [(wd4b9,2097),(wd46o,2007)] (S hd4b9 (S hd46o (sn 10)))
def hd3xv := R10 wd3xv 1872 [[1917],[1899,1980],[1872,2025,2052],[1962,1998,2007],[],[1998,2070],[],[],[],[],[1863,2016,2025,2052],[],[],[],[1962],[1899],[1962],[2016],[2178],[2187],[],[]] [] (sn 10)
def hd3nx := R10 wd3nx 1818 [[1791,1818],[],[1818],[1863],[1908],[1800],[1809],[1863,2061],[],[1854],[1863],[1845,1872],[1836,1926],[2016],[],[1980],[1881,1935,1953],[1980],[1908,1980],[1953,1971,2052],[],[],[1998],[],[],[0],[1854,1899],[1908],[1989],[],[],[0]] [(wd418,1935),(wd3xv,1872)] (S hd418 (S hd3xv (sn 10)))
def hd3lr := R10 wd3lr 1710 [[1656,1692,1728],[1809],[1755,1836],[],[1746],[],[1845,1872],[1746],[],[1800,1818,1863],[1818],[1683,1899],[1782],[],[1791],[1782],[1719],[],[0],[],[]] [(wd3nx,1818)] (S hd3nx (sn 10))
def hd3it := R10 wd3it 1638 [[1701],[1692],[1629,1674,1728],[1692,1710,1719],[],[0],[1665],[1647],[1692,1764,1800,1809,1854],[],[],[],[1647,1764],[],[],[1782,1836],[1728],[1692],[],[],[],[1656,1818],[1719],[1818],[],[1764],[1836],[1719,1773],[1773,1872,1881],[],[],[],[]] [(wd3lr,1710)] (S hd3lr (sn 10))
def hd3hz := R10 wd3hz 1692 [[1638,1674,1683],[0],[1638,1674],[1665],[],[1701],[1800],[1746],[1728,1746],[],[1710,1773],[1818],[1764],[],[1710,1746],[1872],[1818],[],[1755],[1854],[],[1737],[1701,1710],[1773],[1701],[1683],[],[1719,1737],[1638,1764],[],[],[]] [(wd3it,1638)] (S hd3it (sn 10))
def hd3dp := R10 wd3dp 1611 [[1467,1530],[1602],[],[1602,1665,1692],[1575,1647],[1521,1539,1584,1620,1638],[],[],[1674],[1629,1683],[1773],[1683],[],[1602,1755],[1647],[1638,1656],[1692],[1665,1764],[],[1692,1746],[],[],[],[1656],[],[],[],[1530],[1764],[1665,1674],[],[1692],[],[],[]] [] (sn 10)
def hd3mr := R10 wd3mr 1683 [[1746,1836],[1746],[],[1827],[1800],[1800,1809],[],[1854],[1773,1863,1890],[1827],[1872],[1827],[1881],[1872],[1881],[],[1818,1836],[],[1755,1881,1890],[1935],[],[],[],[1827],[]] [] (sn 10)
def hd3sa := R10 wd3sa 1827 [[1827,1836,1872],[1791,1872],[1944],[1809],[1809,1917],[1953],[1926],[1935,1998],[],[2016],[2025],[1962],[],[],[1800,1917],[2007],[1836],[],[],[],[1872],[1872],[]] [] (sn 10)
def hd3xy := R10 wd3xy 1944 [[1935,1953,1962,1971],[1899,1962,1980],[],[1827,1980,2115],[],[1944,1998],[1944,1962,1980],[1989],[],[1953],[],[1926],[2070],[],[],[],[],[1935,1971],[],[1899],[2016],[1980],[1998],[],[1881],[],[]] [] (sn 10)
def hd432 := R10 wd432 1890 [[1944,2034,2097],[1863],[2070],[],[1971],[1953,2043,2097],[2034,2043,2052],[2016,2025,2097],[],[],[2106],[2043],[2088],[],[2106],[],[],[1971,1989],[],[1998],[],[],[1980,1989],[],[2079],[]] [] (sn 10)
def hd4n7 := R10 wd4n7 2268 [[2340],[2313],[2268,2277],[2331],[],[2403],[2286,2331,2430],[2394],[],[2313,2376],[2385],[],[2403],[2349],[2331],[],[2340,2367,2457],[2574],[],[],[]] [] (sn 10)
def hd4wv := R10 wd4wv 2493 [[2403,2628],[],[2502,2610,2637],[2502],[2556],[2610,2628],[2628],[2547],[2655],[2547,2655],[],[],[2592],[2574],[2574],[],[2520],[2493],[],[]] [] (sn 10)
def hd4t5 := R10 wd4t5 2457 [[2385,2394,2484],[],[2475],[],[2358,2403],[2520,2556],[2493],[0],[2466],[],[2502,2511],[],[2511],[2421,2457],[2502],[2610],[],[]] [(wd4wv,2493)] (S hd4wv (sn 10))
def hd5c1 := R10 wd5c1 2745 [[2736],[2727,2772,2808],[],[2718,2763],[2817],[2799],[2736],[2880,2907],[],[2835],[],[2781],[],[2718],[2790],[]] [] (sn 10)
def hd58a := R10 wd58a 2556 [[2628,2709],[2709,2781],[2727],[2718,2745],[],[0],[],[2763,2790],[2682],[],[2610,2691],[2700,2718],[],[],[2790],[2583,2628],[],[]] [(wd5c1,2745)] (S hd5c1 (sn 10))
def hd5d5 := R10 wd5d5 2655 [[2754],[2718,2799],[],[2862],[2691],[2907,2943],[2844],[2781],[],[2772],[2628,2835],[],[]] [] (sn 10)
def hd58e := R10 wd58e 2610 [[2763,2862],[2619],[2718],[],[2691],[2673,2772],[2682],[],[2619,2682],[],[2655,2691],[0],[2646,2763],[],[2772],[2709],[]] [(wd5d5,2655)] (S hd5d5 (sn 10))
def hd57t := R10 wd57t 2673 [[2556,2601,2610,2655],[2610],[2736],[],[2628,2709,2862],[2709],[],[],[],[0],[2682,2844],[],[2637],[2799,2853],[2655],[],[]] [(wd58e,2610)] (S hd58e (sn 10))
def hd5cc := R10 wd5cc 2637 [[2637,2736],[],[2790,2853],[],[2691,2853],[2772],[2817],[2727,2772],[],[2736],[2835],[2754],[2808],[],[2727],[]] [] (sn 10)
def hd572 := R10 wd572 2628 [[2754],[2637],[2718,2763],[2601,2736],[2637],[2718],[2709,2799],[],[],[2709,2763],[],[2637,2763],[0],[],[]] [(wd5cc,2637)] (S hd5cc (sn 10))
def hd563 := R10 wd563 2592 [[2547,2601,2628],[],[2601,2673],[2556,2610],[0],[2664,2709,2727],[2637,2754],[],[2619],[2673,2781],[],[],[],[2637],[],[0],[0]] [(wd58a,2556),(wd57t,2673),(wd572,2628)] (S hd58a (S hd57t (S hd572 (sn 10))))
def hd575 := R10 wd575 2664 [[2736],[2709,2736],[2574,2646],[2700],[2817],[],[2763],[2673,2700],[2610,2718,2808],[],[],[],[],[2727],[2583,2727],[2763],[],[]] [] (sn 10)
def hd4zv := R10 wd4zv 2457 [[2412,2475,2601],[2700],[2610],[2502,2520],[],[2403,2592,2637],[],[0],[2628,2637,2664],[2574],[2673,2691],[],[],[2709],[],[0],[2619],[],[]] [(wd563,2592),(wd575,2664)] (S hd563 (S hd575 (sn 10)))
def hd4y0 := R10 wd4y0 2466 [[2457,2583],[],[2457,2493,2547],[0],[2619],[],[2502,2610,2637],[2628],[],[2556,2646],[2583],[2574,2619],[],[2529],[],[2403,2556],[],[2790],[],[]] [(wd4zv,2457)] (S hd4zv (sn 10))
def hd4us := R10 wd4us 2502 [[2556],[2466,2565],[2466,2556],[0],[2592],[2610],[2502],[2709],[2682],[2610],[2538,2646,2754],[2556],[],[2727],[],[],[]] [(wd4y0,2466)] (S hd4y0 (sn 10))
def hd4vx := R10 wd4vx 2457 [[2619],[2412],[2619],[2574,2592],[2628],[2574],[2592,2619],[2592,2628,2673],[2655],[2520],[],[2538],[],[],[],[2484,2628],[2556,2637],[],[],[]] [] (sn 10)
def hd4t6 := R10 wd4t6 2403 [[2439,2520],[2502,2520],[0],[2421,2457],[2601],[2421],[],[0],[2475],[2493,2529],[],[2439,2475,2502],[2565],[2484,2502],[],[2520],[2493,2529],[],[],[],[2448],[]] [(wd4us,2502),(wd4vx,2457)] (S hd4us (S hd4vx (sn 10)))
def hd5ku := R10 wd5ku 2844 [[2826,2880],[2781,2826,2880,2961],[2961],[],[2844,2961],[2934],[2970],[2871],[],[],[2934],[],[2862],[2898],[],[]] [] (sn 10)
def hd5rv := R10 wd5rv 2862 [[2889,2925],[2934],[2844,2880],[2889,2898,2952,3006],[2844],[3006],[],[],[],[],[3123],[],[]] [] (sn 10)
def hd5me := R10 wd5me 2880 [[2862,2916],[2745],[],[2916,2934],[2862,2889,3006],[0],[2835],[],[2853],[2889],[],[2862,2880],[],[]] [(wd5rv,2862)] (S hd5rv (sn 10))
def hd5i5 := R10 wd5i5 2880 [[2799,2817],[2943],[2691,2880],[2898],[2925],[],[0],[2844,2934],[],[2817,3096],[2853],[2880,2916],[],[],[]] [(wd5me,2880)] (S hd5me (sn 10))
def hd5o8 := R10 wd5o8 2853 [[2844,2925],[2871,3024],[],[3024],[],[2952],[2763],[]] [] (sn 10)
def hd5jf := R10 wd5jf 2781 [[2790,2871],[2988],[2826,2835,2853],[2871],[2961],[2943],[2871],[],[2898],[2880],[2925,2997],[],[2952],[2889],[],[0],[]] [(wd5o8,2853)] (S hd5o8 (sn 10))
def hd5ev := R10 wd5ev 2898 [[2637],[2763],[2736,2772,2799,2808],[2826,2880],[2799],[2844],[0],[0],[],[2934],[2781,2862],[0],[2844,2880],[2691],[2817],[2934],[2817],[],[],[]] [(wd5ku,2844),(wd5i5,2880),(wd5jf,2781)] (S hd5ku (S hd5i5 (S hd5jf (sn 10))))
def hd57c := R10 wd57c 2520 [[2709],[2547,2700],[],[2610,2664,2727],[2628,2664],[2691,2745],[2682,2772],[2745],[2862],[2898],[0],[],[],[2610],[],[],[2664],[2718],[]] [(wd5ev,2898)] (S hd5ev (sn 10))
def hd5e6 := R10 wd5e6 2799 [[2691,2853],[],[2835,2871],[],[2862],[2916],[2745,2871],[2799,2880],[2961],[2907],[],[],[2817,2844],[2970],[2772],[],[]] [] (sn 10)
def hd5l4 := R10 wd5l4 2763 [[3033],[2853,2907],[2826,2952],[2943,3006],[2853,3015],[2979],[],[],[],[2844],[],[]] [] (sn 10)
def hd5mn := R10 wd5mn 2889 [[2844],[2844,2943],[],[2862,3024],[2934,2961],[],[],[]] [] (sn 10)
def hd5i9 := R10 wd5i9 2745 [[2745,2826],[2763,2862],[0],[2835,2889,2898],[2844],[],[0],[2970],[2781,2853],[2754],[],[2889],[2934],[],[2628],[]] [(wd5l4,2763),(wd5mn,2889)] (S hd5l4 (S hd5mn (sn 10)))
def hd7gc := R10 wd7gc 3294 [[3276,3321,3447],[3276,3348],[],[3483],[3402],[],[],[3339],[]] [] (sn 10)
def hd7f8 := R10 wd7f8 3267 [[3267,3294,3483],[],[0],[3258,3294],[],[3294,3492],[],[3474,3483],[3384],[],[]] [(wd7gc,3294)] (S hd7gc (sn 10))
def hd79v := R10 wd79v 3204 [[3231],[3240,3312],[3294],[],[3384],[3357],[3267,3276],[0],[3213],[3384],[]] [(wd7f8,3267)] (S hd7f8 (sn 10))
def hd78z := R10 wd78z 3267 [[3240],[3186,3321],[3339],[3303,3357],[],[],[3249,3339],[3537],[],[3294],[]] [] (sn 10)
def hd77r := R10 wd77r 3321 [[3132,3267],[3393],[3321,3357],[3312],[],[3303],[],[0]] [(wd78z,3267)] (S hd78z (sn 10))
def hd754 := R10 wd754 3096 [[3186,3213],[3240,3393],[],[],[3276,3321],[3195,3348],[3177,3204,3294],[3348],[],[0],[],[],[0]] [(wd79v,3204),(wd77r,3321)] (S hd79v (S hd77r (sn 10)))
def hd6uj := R10 wd6uj 2934 [[3195],[3096],[3150,3195],[3195],[],[3159],[3096,3411],[0],[3051,3249],[],[]] [(wd754,3096)] (S hd754 (sn 10))
def hd6hp := R10 wd6hp 3042 [[3051,3132],[3078],[],[3051,3105],[3069],[2934,3042],[0],[3159],[3078],[3249],[],[3204],[3141],[]] [(wd6uj,2934)] (S hd6uj (sn 10))
def hd68z := R10 wd68z 2961 [[2943,3024],[],[3123],[2988,3042],[3042],[3015,3051],[3168,3204],[],[],[2961],[],[0]] [(wd6hp,3042)] (S hd6hp (sn 10))
def hd63w := R10 wd63w 2871 [[2925,2988,3132],[2970],[],[3069,3186],[2961,3042],[],[],[],[3051],[2835,3042],[],[3168,3186],[3150],[],[]] [] (sn 10)
def hd5xg := R10 wd5xg 3015 [[3015,3024],[3069],[2889],[2916,3006],[],[2961,3006],[0],[3213],[2979,3096],[3060,3141],[],[],[],[3033],[2871],[0]] [(wd68z,2961),(wd63w,2871)] (S hd68z (S hd63w (sn 10)))
def hd5sg := R10 wd5sg 2979 [[2943,2979],[2979,3006,3015],[2826],[],[],[],[2889,2934],[],[2934,3006,3015],[3024],[],[],[0]] [(wd5xg,3015)] (S hd5xg (sn 10))
def hd66k := R10 wd66k 2907 [[2961,3006,3042],[],[3033],[],[2952,3168],[2961],[3033,3078],[],[3132],[],[3078],[2925,3060],[],[2997],[]] [] (sn 10)
def hd61p := R10 wd61p 2925 [[2997,3024],[3078],[2907],[3024,3069],[],[2952,3042],[3177],[],[],[]] [] (sn 10)
def hd5vy := R10 wd5vy 2952 [[2817,2844],[],[2979,2997,3132],[2799,2925],[2988],[2907,3042],[0],[2988],[2961,3006],[],[3051],[],[0],[2853],[],[2952],[]] [(wd66k,2907),(wd61p,2925)] (S hd66k (S hd61p (sn 10)))
def hd6o8 := R10 wd6o8 3078 [[2862,3069,3105,3222],[2997],[3105],[],[3078,3105,3177],[3141],[],[3231],[],[],[3087,3141],[],[],[]] [] (sn 10)
def hd643 := R10 wd643 3150 [[2889,3024],[],[2997,3051],[2934],[2934],[2934,3087],[],[3051,3168],[3123],[],[3078],[3060],[],[]] [] (sn 10)
def hd5xl := R10 wd5xl 2907 [[2970],[3087],[2898,2925,3150],[2997],[3105],[3060],[2961,2979],[],[3159],[2970,3105],[3078],[0],[],[3006,3096],[],[],[0]] [(wd6o8,3078),(wd643,3150)] (S hd6o8 (S hd643 (sn 10)))
def hd5ub := R10 wd5ub 2970 [[2853,2988],[2988],[],[2907,3051,3105],[0],[2961],[2943,2979],[],[3069],[],[2934],[]] [(wd5xl,2907)] (S hd5xl (sn 10))
def hd645 := R10 wd645 2961 [[2844,2925,3087],[2988,3024],[3177],[],[3060],[],[3177],[2934],[3078],[3006],[],[3060],[]] [] (sn 10)
def hd69h := R10 wd69h 2979 [[2925,3051],[3024],[3042,3051,3114,3195],[3096],[3114],[],[],[3060],[],[],[2988],[2970],[3069],[2943],[]] [] (sn 10)
def hd66v := R10 wd66v 3132 [[2979,3096],[0],[2970,3042],[2997,3033,3042],[2916,2961,3060,3132],[],[],[2979,3069],[],[3051],[],[],[],[],[3069],[]] [(wd69h,2979)] (S hd69h (sn 10))
def hd5uc := R10 wd5uc 2997 [[2916],[2889,2997],[2916],[2961],[2961,2997,3132,3159],[0],[3132],[0],[],[2979],[3078],[2961,3069],[],[],[]] [(wd645,2961),(wd66v,3132)] (S hd645 (S hd66v (sn 10)))
def hd5zs := R10 wd5zs 3042 [[2961],[2835,3042],[3006,3159],[],[3069],[],[2898,2979],[2988],[2997],[3159],[2997],[],[3033],[]] [] (sn 10)
def hd5ue := R10 wd5ue 2880 [[3069],[2961],[2988,2997,3042],[],[2853,3096],[2979],[],[],[0]] [(wd5zs,3042)] (S hd5zs (sn 10))
def hd6l9 := R10 wd6l9 3123 [[3096],[3177,3186],[3060,3132],[],[3222],[],[]] [] (sn 10)
def hd6fa := R10 wd6fa 2997 [[2979],[3006,3060,3123],[3087],[],[2970],[3114,3159],[],[3051],[3213],[],[0]] [(wd6l9,3123)] (S hd6l9 (sn 10))
def hd6rm := R10 wd6rm 3132 [[2988,3105],[3123,3267],[2988],[3114],[3186],[],[3069,3105],[3042,3069],[],[],[],[3249],[]] [] (sn 10)
def hd6ux := R10 wd6ux 2934 [[3078,3114],[3123,3267],[],[3096,3132,3231],[],[3096,3105,3141],[],[],[],[3231],[],[3060],[3321],[]] [] (sn 10)
def hd6rn := R10 wd6rn 3078 [[2934,3222,3240],[0],[3150,3213],[3096],[3096,3231],[],[3132],[],[3249],[3258],[],[3078],[3132],[3159],[]] [(wd6ux,2934)] (S hd6ux (sn 10))
def hd6ci := R10 wd6ci 3105 [[3060,3132],[2925],[3150],[2898,3078,3141],[3006,3132],[],[0],[],[3078,3177],[0],[],[]] [(wd6rm,3132),(wd6rn,3078)] (S hd6rm (S hd6rn (sn 10)))
def hd5zu := R10 wd5zu 2979 [[2997,3042],[2853,2952],[],[3078],[3015],[2907,3006,3105],[2997,3069],[0],[2898,2925],[3186],[],[],[],[0],[3006,3042],[],[]] [(wd6fa,2997),(wd6ci,3105)] (S hd6fa (S hd6ci (sn 10)))
def hd5uf := R10 wd5uf 2997 [[2970,2997],[2925,2943],[],[2880,2979],[3096],[],[0],[2808,2961],[],[2970],[3033,3195],[2916],[2979],[],[]] [(wd5zu,2979)] (S hd5zu (sn 10))
def hd708 := R10 wd708 3015 [[3186,3231],[],[3114,3159],[3204,3240],[],[3096,3177],[],[3258],[],[3213],[3231],[]] [] (sn 10)
def hd6xv := R10 wd6xv 3123 [[3015,3231],[0],[3213],[3195],[3285],[3177,3348],[3222],[],[3204],[]] [(wd708,3015)] (S hd708 (sn 10))
def hd6ok := R10 wd6ok 2997 [[3024],[3168,3204],[3060],[],[3078,3123],[3060,3114],[],[3141],[3240],[3231],[],[0]] [(wd6xv,3123)] (S hd6xv (sn 10))
def hd6fh := R10 wd6fh 3096 [[3042,3060,3276],[3024],[2997,3078,3123,3141],[0],[3024],[3087,3150,3204],[3141],[],[],[],[3087],[],[],[],[]] [(wd6ok,2997)] (S hd6ok (sn 10))
def hd674 := R10 wd674 2961 [[3024,3177],[3078,3177],[3042],[3069],[],[3051],[],[3114],[2943,3096],[],[0]] [(wd6fh,3096)] (S hd6fh (sn 10))
def hd792 := R10 wd792 3222 [[3402],[3258],[3276,3312],[3267],[3321,3384],[3195],[],[3483],[3411],[],[3276],[3348],[]] [] (sn 10)
def hd7m9 := R10 wd7m9 3285 [[3384,3402,3501],[3375,3447,3528],[],[],[3492],[],[3429],[3501],[3420],[],[]] [] (sn 10)
def hd7kt := R10 wd7kt 3510 [[3411,3474],[3348,3393],[3501],[3339,3510],[],[],[3402],[3591],[],[3330],[]] [] (sn 10)
def hd7gj := R10 wd7gj 3483 [[3429],[3375],[3402,3510],[3285,3573],[0],[3267],[],[0]] [(wd7m9,3285),(wd7kt,3510)] (S hd7m9 (S hd7kt (sn 10)))
def hd7d9 := R10 wd7d9 3258 [[3276,3402],[],[3357],[3294,3321,3456,3483],[],[3402],[],[3303,3420],[],[],[0]] [(wd7gj,3483)] (S hd7gj (sn 10))
def hd8h5 := R10 wd8h5 3762 [[3582,3654,3672,3717,3789],[],[3807],[],[],[3726],[],[3951],[3762],[]] [] (sn 10)
def hd85j := R10 wd85j 3609 [[3681],[3627,3636],[],[3636],[3726,3789],[3555],[3600],[],[3735,3762],[3717],[],[0]] [(wd8h5,3762)] (S hd8h5 (sn 10))
def hd8ly := R10 wd8ly 3654 [[3618,3672],[3591],[],[3762],[3681,3762],[3789],[],[3861],[3771],[]] [] (sn 10)
def hd89l := R10 wd89l 3618 [[3645,3654],[],[3645,3672],[],[3690],[3555,3717],[],[3654],[0]] [(wd8ly,3654)] (S hd8ly (sn 10))
def hd840 := R10 wd840 3609 [[3555],[3627],[3573,3618],[3546,3573,3780],[3609,3816],[],[],[3591],[],[],[0]] [(wd89l,3618)] (S hd89l (sn 10))
def hd810 := R10 wd810 3492 [[3537,3564],[],[3519,3582,3609],[],[3573,3609],[3654],[],[0],[0]] [(wd85j,3609),(wd840,3609)] (S hd85j (S hd840 (sn 10)))
def hd811 := R10 wd811 3528 [[3420,3591],[],[3438,3645],[3681],[],[3447],[]] [] (sn 10)
def hd7tq := R10 wd7tq 3438 [[3537],[3618],[3546],[3519],[3492,3528,3582,3600],[0],[0],[3465],[],[3609],[3483],[]] [(wd810,3492),(wd811,3528)] (S hd810 (S hd811 (sn 10)))
def hd7rx := R10 wd7rx 3528 [[3438,3456],[0],[3438],[3510,3546],[3501],[3492],[],[]] [(wd7tq,3438)] (S hd7tq (sn 10))
def hd7q4 := R10 wd7q4 3555 [[3312,3519,3528],[3303,3411,3501],[3447],[3411],[],[],[3420],[],[3582],[3420],[],[0]] [(wd7rx,3528)] (S hd7rx (sn 10))
def hd7i0 := R10 wd7i0 3447 [[3375],[3411,3546],[3375,3609],[3204],[],[3510],[3276,3348,3555],[],[],[0],[3447],[3438],[]] [(wd7q4,3555)] (S hd7q4 (sn 10))
def hd7gn := R10 wd7gn 3294 [[3339],[3492],[3294,3429],[],[3195],[3465],[3501],[3402],[3483],[]] [] (sn 10)
def hd7l1 := R10 wd7l1 3402 [[3456,3537],[3447],[3456],[3465],[],[3357,3447],[3501],[],[3438,3483],[],[3429],[]] [] (sn 10)
def hd7fj := R10 wd7fj 3411 [[3294,3321,3348,3465],[0],[],[],[3312],[3357],[3267,3312,3402],[],[3537],[3411],[3510],[3600],[],[0]] [(wd7gn,3294),(wd7l1,3402)] (S hd7gn (S hd7l1 (sn 10)))
def hd7db := R10 wd7db 3366 [[3357],[3240,3267,3294,3411],[],[3384,3474],[3357,3447],[],[3357],[3402],[],[3339,3357,3447],[],[],[0],[],[0]] [(wd7i0,3447),(wd7fj,3411)] (S hd7i0 (S hd7fj (sn 10)))
def hd7b6 := R10 wd7b6 3249 [[3366,3402],[3258,3366],[0],[3168,3240],[3276,3429],[3357],[3195],[3465],[],[],[3294],[],[3366],[0]] [(wd7d9,3258),(wd7db,3366)] (S hd7d9 (S hd7db (sn 10)))
def hd77w := R10 wd77w 3114 [[3222,3294],[0],[3249,3276],[3222,3249,3420],[3150],[],[0],[],[3366],[3204],[]] [(wd792,3222),(wd7b6,3249)] (S hd792 (S hd7b6 (sn 10)))
def hd740 := R10 wd740 3177 [[3312],[3123,3204],[],[3087,3114],[3177,3276],[3195,3204],[],[3186,3240],[3375],[],[3303],[],[],[0]] [(wd77w,3114)] (S hd77w (sn 10))
def hd6ik := R10 wd6ik 2961 [[3159],[3060,3105],[],[3015],[3195],[3069],[2997,3060],[3114],[3177],[0],[3303],[3240],[3060,3186],[],[]] [(wd740,3177)] (S hd740 (sn 10))
def hd6oq := R10 wd6oq 3132 [[3015],[3132],[3114],[3069,3141],[],[3042],[3321],[3114],[3060,3348],[],[3150,3249],[],[3222],[]] [] (sn 10)
def hd6cp := R10 wd6cp 3096 [[3024,3060,3078,3123],[],[],[],[3006],[2961,3123],[3132,3150],[0],[2970],[],[3060],[3060],[3150],[]] [(wd6oq,3132)] (S hd6oq (sn 10))
def hd6v9 := R10 wd6v9 2997 [[3132,3159],[],[3186],[3123,3222],[3123,3168],[3105,3132,3186],[3195],[],[],[],[3213],[],[]] [] (sn 10)
def hd6io := R10 wd6io 3024 [[3141,3240],[2988,3078],[3051],[2997,3087],[0],[3168],[],[],[3177],[]] [(wd6v9,2997)] (S hd6v9 (sn 10))
def hd6cr := R10 wd6cr 3204 [[3087,3141],[2844,3015,3024,3114],[2970],[],[3114,3204],[],[2916,2997],[3096],[3186],[],[],[0],[],[]] [(wd6io,3024)] (S hd6io (sn 10))
def hd64i := R10 wd64i 2943 [[2952,2970,3060,3114],[3033,3087],[],[3123,3132],[3150],[3006],[],[],[2997],[3069],[],[2916],[],[]] [] (sn 10)
def hd5zx := R10 wd5zx 3078 [[2700,3033],[],[2934,2943],[2952,2961,3006],[2952],[3015],[],[0],[2970,3006],[],[2979,3006,3096,3177,3204],[],[3024],[2961],[0],[0],[3114],[],[0],[0]] [(wd674,2961),(wd6ik,2961),(wd6cp,3096),(wd6cr,3204),(wd64i,2943)] (S hd674 (S hd6ik (S hd6cp (S hd6cr (S hd64i (sn 10))))))
def hd6rz := R10 wd6rz 3168 [[3042],[3195,3213],[3195],[3132],[],[3051,3123],[],[3231,3258],[3114],[3087],[3222],[],[]] [] (sn 10)
def hd6s3 := R10 wd6s3 3141 [[3168,3204],[3033,3195],[3150],[],[3060,3231],[],[3204,3231],[3294],[],[],[]] [] (sn 10)
def hd6ln := R10 wd6ln 3177 [[3006],[3051,3141,3150],[3096,3159],[3186],[3168],[],[3186],[3069],[3060],[3078],[],[0],[]] [(wd6s3,3141)] (S hd6s3 (sn 10))
def hd6is := R10 wd6is 3051 [[2988,3141,3177],[],[3078,3132,3186],[3114,3168],[],[0],[2997],[3042,3087],[3123],[],[],[2988],[],[0]] [(wd6rz,3168),(wd6ln,3177)] (S hd6rz (S hd6ln (sn 10)))
def hd62a := R10 wd62a 3060 [[3033],[2970],[3105],[3015,3033,3069],[],[3069],[3006],[],[3078],[3051,3114],[0],[3078,3096],[3168],[],[3105],[]] [(wd6is,3051)] (S hd6is (sn 10))
def hd5w7 := R10 wd5w7 2826 [[2997],[2871,2907,2979],[2934,3087],[],[2961],[],[],[2979,3060,3096],[],[0],[]] [(wd62a,3060)] (S hd62a (sn 10))
def hd5w8 := R10 wd5w8 2925 [[2952],[2934,2952,2961,2997],[3096],[2961],[3024],[],[2943],[],[],[2925,3015,3096],[],[],[]] [] (sn 10)
def hd5qi := R10 wd5qi 2835 [[2772],[2826,2880,2997,3015],[2952],[2952],[2970],[],[0],[0],[2817,2826,2925],[2880,2925,3051],[],[],[3015,3078],[2961],[],[0],[0],[0]] [(wd5ue,2880),(wd5uf,2997),(wd5zx,3078),(wd5w7,2826),(wd5w8,2925)] (S hd5ue (S hd5uf (S hd5zx (S hd5w7 (S hd5w8 (sn 10))))))
def hd5l8 := R10 wd5l8 2835 [[2817,2844],[2835],[],[2835,2871],[2763,2835],[2979,3051],[0],[2907,2952,2970,2997],[2916,2952],[3087],[2934,2952],[],[2970],[2988],[],[0],[],[0],[0],[0],[]] [(wd5sg,2979),(wd5vy,2952),(wd5ub,2970),(wd5uc,2997),(wd5qi,2835)] (S hd5sg (S hd5vy (S hd5ub (S hd5uc (S hd5qi (sn 10))))))
def hd5ib := R10 wd5ib 2889 [[2826,2907],[2772],[2844,2907],[],[2916],[2799,3024],[],[2862,3006,3033],[],[],[],[2835,2898],[0],[2916],[2898],[2952],[]] [(wd5l8,2835)] (S hd5l8 (sn 10))
def hd5ie := R10 wd5ie 2826 [[2880],[2736],[2817,2898],[2889,2907],[2871],[],[],[2799,2871,2961],[],[2835],[2862],[2898],[],[2862],[]] [] (sn 10)
def hd6ft := R10 wd6ft 3006 [[3105],[2952,2970,3105],[],[2979],[3042,3078],[3015],[3114],[3195],[],[],[]] [] (sn 10)
def hd67d := R10 wd67d 2997 [[2943],[2934,2952],[],[3006,3114],[0],[2934,2988],[3087],[3033],[2934,3195],[3024],[],[],[]] [(wd6ft,3006)] (S hd6ft (sn 10))
def hd62i := R10 wd62i 2916 [[2952,3033,3060],[2997,3024],[0],[2844,3141],[2970],[],[],[],[]] [(wd67d,2997)] (S hd67d (sn 10))
def hd6vk := R10 wd6vk 3060 [[3087],[3132],[3267],[3195,3213],[3240],[],[3222],[3168,3213],[],[3222,3330],[],[]] [] (sn 10)
def hd6lu := R10 wd6lu 3024 [[3087],[3096,3267],[3060,3114,3177],[0],[3015],[3087],[3006],[3204],[],[3186],[],[]] [(wd6vk,3060)] (S hd6vk (sn 10))
def hd6fy := R10 wd6fy 3051 [[3006,3141],[3024,3177],[0],[3213],[3195],[3096],[3141,3204],[],[3141],[],[3042],[3069],[]] [(wd6lu,3024)] (S hd6lu (sn 10))
def hd797 := R10 wd797 3276 [[3105,3150,3222,3393],[3501],[],[3096],[3258],[3267],[3231,3411],[3366],[],[],[],[]] [] (sn 10)
def hd75m := R10 wd75m 3141 [[3141],[3105,3123],[3114],[],[3222,3276],[3096,3249],[3249],[3294],[],[3303],[],[0]] [(wd797,3276)] (S hd797 (sn 10))
def hd7jf := R10 wd7jf 3231 [[3303,3438],[3429],[3411,3537],[3330],[],[],[3285,3303],[],[3195],[]] [] (sn 10)
def hd7gs := R10 wd7gs 3231 [[3330,3348,3384],[3231,3429],[0],[3402],[3303],[3240,3402],[],[],[3285,3303],[],[3411],[],[]] [(wd7jf,3231)] (S hd7jf (sn 10))
def hd7x4 := R10 wd7x4 3474 [[3357,3420],[3492],[],[3447,3483],[],[3573],[3501],[]] [] (sn 10)
def hd7qc := R10 wd7qc 3348 [[3294],[3555],[3447,3573],[3384],[3294,3411],[],[],[3330,3474,3528,3564],[],[0],[],[3465],[]] [(wd7x4,3474)] (S hd7x4 (sn 10))
def hd7gt := R10 wd7gt 3285 [[3222,3231],[],[3339,3456],[3330],[3393],[3411],[3348,3447,3528],[0],[],[],[3528],[]] [(wd7qc,3348)] (S hd7qc (sn 10))
def hd7yk := R10 wd7yk 3357 [[3519],[3465,3537],[3573,3636],[3510,3663],[],[3717],[],[3492,3555],[],[],[]] [] (sn 10)
def hd7tw := R10 wd7tw 3573 [[3393,3420,3492],[],[3438],[],[3474],[3519],[]] [] (sn 10)
def hd7s5 := R10 wd7s5 3474 [[3465,3537,3573],[3429],[3339,3429,3519],[],[3357],[0],[3249],[],[],[0]] [(wd7yk,3357),(wd7tw,3573)] (S hd7yk (S hd7tw (sn 10)))
def hd7mq := R10 wd7mq 3258 [[3240,3447,3492],[3456],[3393,3474,3519],[],[0],[3474],[3465],[],[],[3285],[]] [(wd7s5,3474)] (S hd7s5 (sn 10))
def hd7l8 := R10 wd7l8 3276 [[3249,3258,3339],[3330],[3492],[3393],[],[0],[3456],[]] [(wd7mq,3258)] (S hd7mq (sn 10))
def hd7i9 := R10 wd7i9 3267 [[3195,3276],[],[3276,3339],[0],[3492],[3465],[3699],[3474],[]] [(wd7l8,3276)] (S hd7l8 (sn 10))
def hd82o := R10 wd82o 3456 [[3528],[3402,3456],[3510,3627,3663,3735],[],[],[3591],[],[3699,3744],[],[],[]] [] (sn 10)
def hd82p := R10 wd82p 3528 [[3429],[3303,3546],[],[3420,3465,3618],[],[3528],[],[3501],[]] [] (sn 10)
def hd819 := R10 wd819 3402 [[3528,3564],[0],[3528,3546,3609],[],[3393,3636],[3771],[],[3609],[3573],[],[]] [(wd82p,3528)] (S hd82p (sn 10))
def hd81c := R10 wd81c 3555 [[3330,3501,3591],[3582],[3483],[3393],[],[3429],[3501],[],[3555],[]] [] (sn 10)
def hd7xd := R10 wd7xd 3465 [[3555],[3366,3492,3645],[],[3402,3501],[0],[],[3411,3555],[],[0]] [(wd819,3402),(wd81c,3555)] (S hd819 (S hd81c (sn 10)))
def hd7vm := R10 wd7vm 3402 [[3438,3465,3483],[3501],[3456,3618],[],[3465,3474],[3456],[0],[],[0],[3456],[3447,3600],[],[3465],[]] [(wd82o,3456),(wd7xd,3465)] (S hd82o (S hd7xd (sn 10)))
def hd85z := R10 wd85z 3573 [[3636],[3609],[3483,3555,3726],[3564],[3546],[],[],[]] [] (sn 10)
def hd81f := R10 wd81f 3465 [[3510],[3528],[3501,3519,3537,3573],[3591],[3609],[],[],[3483,3573],[3528],[],[],[0]] [(wd85z,3573)] (S hd85z (sn 10))
def hd7yr := R10 wd7yr 3465 [[3402,3546],[3438,3465,3645],[],[0],[3573],[3474],[],[3465,3474],[3627],[],[3456],[]] [(wd81f,3465)] (S hd81f (sn 10))
def hd7qj := R10 wd7qj 3420 [[3366,3429,3438],[3420],[3339,3402],[],[0],[],[3420,3474],[3438],[],[3519],[3537],[3330,3465],[],[0]] [(wd7vm,3402),(wd7yr,3465)] (S hd7vm (S hd7yr (sn 10)))
def hd860 := R10 wd860 3429 [[3510,3609],[],[3555,3591],[3744],[],[3564],[]] [] (sn 10)
def hd861 := R10 wd861 3519 [[3456,3591],[],[3456,3609],[],[3465],[3582,3600],[],[3681],[]] [] (sn 10)
def hd8ew := R10 wd8ew 3420 [[3636,3672],[3771],[],[3699],[3546],[3645,3717],[],[]] [] (sn 10)
def hd87x := R10 wd87x 3564 [[3528,3636],[3591,3618],[3420,3555,3672],[0],[],[3780],[],[3492],[],[3420,3555],[],[]] [(wd8ew,3420)] (S hd8ew (sn 10))
def hd8a1 := R10 wd8a1 3618 [[3591],[3636,3672],[3636],[],[3618,3663],[3690],[3528],[3645],[],[3582],[]] [] (sn 10)
def hd8cm := R10 wd8cm 3402 [[3501,3654],[3591,3627],[3555],[3582,3600],[3582,3645],[3726],[],[],[],[],[]] [] (sn 10)
def hd865 := R10 wd865 3627 [[3573,3600,3618],[],[3537,3627],[3537],[],[3402,3483,3528],[0],[3492],[],[],[3726],[]] [(wd8cm,3402)] (S hd8cm (sn 10))
def hd84l := R10 wd84l 3546 [[3375],[3321,3609],[3546,3564,3645],[3519],[],[],[],[3573],[]] [] (sn 10)
def hd84n := R10 wd84n 3618 [[3465,3546],[],[3528],[3645],[]] [] (sn 10)
def hd82z := R10 wd82z 3555 [[3465,3519,3546,3600,3618],[3510,3627],[3564],[],[0],[],[0],[3492,3618],[],[3573],[],[0]] [(wd865,3627),(wd84l,3546),(wd84n,3618)] (S hd865 (S hd84l (S hd84n (sn 10))))
def hd7ys := R10 wd7ys 3348 [[3411],[3555,3582],[],[3510,3555],[3555],[3429,3519,3600,3609],[0],[0],[3564],[0],[3519,3618],[],[3618],[0],[0]] [(wd860,3429),(wd861,3519),(wd87x,3564),(wd8a1,3618),(wd82z,3555)] (S hd860 (S hd861 (S hd87x (S hd8a1 (S hd82z (sn 10))))))
def hd8aa := R10 wd8aa 3510 [[3600],[3519,3744],[],[3546,3663],[3636],[3564],[3735],[],[3654],[]] [] (sn 10)
def hd8m4 := R10 wd8m4 3618 [[3555],[3645],[3717,3726],[3582],[3636,3771],[],[],[3708],[]] [] (sn 10)
def hd9j9 := R10 wd9j9 3915 [[3897],[3915],[3960],[3942,4113],[],[4131],[4077,4194],[],[]] [] (sn 10)
def hd9li := R10 wd9li 3924 [[4005],[4059,4086],[3915,3969],[],[4032,4050],[],[4158],[],[]] [] (sn 10)
def hd9uk := R10 wd9uk 4194 [[4077],[4023,4140],[],[4149,4221],[],[]] [] (sn 10)
def hd9qz := R10 wd9qz 4122 [[3969,4230],[4086],[4032,4194,4338],[],[0],[],[]] [(wd9uk,4194)] (S hd9uk (sn 10))
def hd9o8 := R10 wd9o8 4158 [[4032,4149],[3897,4005,4041],[],[3942,4122],[4005],[3996],[],[0],[],[]] [(wd9qz,4122)] (S hd9qz (sn 10))
def hd9t8 := R10 wd9t8 4077 [[4095],[4329],[4050,4194],[4158],[],[4167],[4203],[]] [] (sn 10)
def hd9p8 := R10 wd9p8 3825 [[4086],[4005,4014],[],[4176],[4077,4230],[0],[4032,4185],[],[]] [(wd9t8,4077)] (S hd9t8 (sn 10))
def hd9vz := R10 wd9vz 4167 [[4068,4185,4239],[4212],[],[],[]] [] (sn 10)
def hd9uq := R10 wd9uq 4167 [[4167,4194],[3987,4113,4185,4311],[],[],[],[],[]] [] (sn 10)
def hd9tb := R10 wd9tb 4086 [[4059],[4221],[4149],[4266],[]] [] (sn 10)
def hd9s1 := R10 wd9s1 4023 [[4032,4086],[4158,4167],[4131,4158,4167],[],[4032],[],[0],[0],[0]] [(wd9vz,4167),(wd9uq,4167),(wd9tb,4086)] (S hd9vz (S hd9uq (S hd9tb (sn 10))))
def hda6r := R10 wda6r 4536 [[4329,4473],[4482],[4500,4536],[],[4392],[],[]] [] (sn 10)
def hda59 := R10 wda59 4293 [[4383],[4563],[4329,4455],[4194,4536],[4482],[],[0],[4536],[]] [(wda6r,4536)] (S hda6r (sn 10))
def hda3f := R10 wda3f 4266 [[4419],[4302,4347],[4248],[4275],[],[4185],[4293],[0]] [(wda59,4293)] (S hda59 (sn 10))
def hda26 := R10 wda26 4122 [[4203,4347],[],[4266,4473],[0],[4275,4320],[4212,4365],[],[],[]] [(wda3f,4266)] (S hda3f (sn 10))
def hda1k := R10 wda1k 4311 [[4122,4302],[0],[4086],[3996,4293,4302],[],[],[4284],[]] [(wda26,4122)] (S hda26 (sn 10))
def hda4f := R10 wda4f 4338 [[4275],[4140,4176],[4437],[],[]] [] (sn 10)
def hda4g := R10 wda4g 4383 [[4248,4410],[4248,4302],[4455],[],[4266],[4527],[],[]] [] (sn 10)
def hda2w := R10 wda2w 4356 [[4257],[4383],[4338,4383,4410],[0],[0],[4320],[4410],[]] [(wda4f,4338),(wda4g,4383)] (S hda4f (S hda4g (sn 10)))
def hda98 := R10 wda98 4392 [[4572],[4590],[]] [] (sn 10)
def hda8p := R10 wda8p 4572 [[4392,4428,4473],[0],[],[4437,4473],[],[]] [(wda98,4392)] (S hda98 (sn 10))
def hda7m := R10 wda7m 4320 [[4536],[4401,4428],[],[4410,4572],[4491],[],[0]] [(wda8p,4572)] (S hda8p (sn 10))
def hda82 := R10 wda82 4527 [[4518],[4383,4563],[],[4563],[4455],[]] [] (sn 10)
def hda7a := R10 wda7a 4527 [[4320,4464,4554],[0],[4626],[],[4419,4473,4527],[4536],[],[],[0]] [(wda7m,4320),(wda82,4527)] (S hda7m (S hda82 (sn 10)))
def hda6j := R10 wda6j 4446 [[4581,4590],[4437],[4428,4464],[],[],[4527],[0]] [(wda7a,4527)] (S hda7a (sn 10))
def hda64 := R10 wda64 4437 [[4383,4446],[4455,4473],[4428],[4572],[],[],[0]] [(wda6j,4446)] (S hda6j (sn 10))
def hda5r := R10 wda5r 4230 [[4437,4464],[0],[4563],[4401,4437],[],[4554],[4482],[]] [(wda64,4437)] (S hda64 (sn 10))
def hda4z := R10 wda4z 4527 [[4401,4410],[4356,4365],[4455],[],[],[]] [] (sn 10)
def hda3m := R10 wda3m 4284 [[4338],[4230,4392],[],[4356,4527],[4428],[4230,4464],[0],[],[0]] [(wda5r,4230),(wda4z,4527)] (S hda5r (S hda4z (sn 10)))
def hd9zf := R10 wd9zf 4293 [[4257,4266],[4221],[4311,4320],[0],[4311],[4356,4401],[0],[4194,4284],[],[0],[]] [(wda1k,4311),(wda2w,4356),(wda3m,4284)] (S hda1k (S hda2w (S hda3m (sn 10))))
def hda0c := R10 wda0c 4347 [[4212,4248],[],[4095,4122,4149],[4284],[],[4158],[],[]] [] (sn 10)
def hd9zj := R10 wd9zj 4257 [[4122,4347],[4284],[4185],[4239,4311],[],[4131],[],[0]] [(wda0c,4347)] (S hda0c (sn 10))
def hd9yj := R10 wd9yj 4248 [[4185,4257,4302],[4185],[4068,4131,4230],[],[],[],[0],[4320],[]] [(wd9zj,4257)] (S hd9zj (sn 10))
def hd9xf := R10 wd9xf 4149 [[4041,4212,4248],[4293,4311],[0],[],[4149],[4194],[4275],[4212],[],[0]] [(wd9zf,4293),(wd9yj,4248)] (S hd9zf (S hd9yj (sn 10)))
def hd9us := R10 wd9us 4095 [[4059,4140,4284],[4149,4194],[0],[4302],[],[],[]] [(wd9xf,4149)] (S hd9xf (sn 10))
def hd9s2 := R10 wd9s2 4059 [[4023],[4095,4131,4149],[0],[],[4140],[]] [(wd9us,4095)] (S hd9us (sn 10))
def hd9s3 := R10 wd9s3 4077 [[4023,4059],[],[4176],[]] [] (sn 10)
def hd9r4 := R10 wd9r4 4095 [[4023,4059,4077,4203],[0],[0],[0],[4023,4104],[4131],[],[]] [(wd9s1,4023),(wd9s2,4059),(wd9s3,4077)] (S hd9s1 (S hd9s2 (S hd9s3 (sn 10))))
def hd9pa := R10 wd9pa 4176 [[4140],[4095,4104,4113],[0],[4113],[4113,4248],[],[],[]] [(wd9r4,4095)] (S hd9r4 (sn 10))
def hd9ng := R10 wd9ng 4077 [[4023,4239],[3825,4140,4176],[0],[3987,4077],[4041],[],[4023],[],[0],[4104],[]] [(wd9p8,3825),(wd9pa,4176)] (S hd9p8 (S hd9pa (sn 10)))
def hd9ml := R10 wd9ml 4050 [[4032,4077],[3951,4158],[3924,4059],[3807,3933],[4140],[],[4149],[],[],[0],[0]] [(wd9o8,4158),(wd9ng,4077)] (S hd9o8 (S hd9ng (sn 10)))
def hd9lj := R10 wd9lj 3978 [[4050,4068],[0],[4167],[3933,4104],[3933],[3978],[4014],[3978],[],[]] [(wd9ml,4050)] (S hd9ml (sn 10))
def hd9od := R10 wd9od 4005 [[4077],[4077],[4032,4095],[],[3969],[4086],[3978],[]] [] (sn 10)
def hd9s9 := R10 wd9s9 4068 [[4158,4257],[],[4212],[4086,4311],[],[]] [] (sn 10)
def hd9w9 := R10 wd9w9 4068 [[4194],[4329],[4167],[4320],[4212,4257],[],[]] [] (sn 10)
def hd9tm := R10 wd9tm 4005 [[4023],[4068,4131],[0],[4176,4266],[4167],[4077],[],[4212],[]] [(wd9w9,4068)] (S hd9w9 (sn 10))
def hd9rb := R10 wd9rb 4185 [[4059,4068,4077,4086],[],[0],[],[4005,4059,4176],[0],[],[4239],[]] [(wd9s9,4068),(wd9tm,4005)] (S hd9s9 (S hd9tm (sn 10)))
def hd9tp := R10 wd9tp 4194 [[4005],[4077,4221],[4257],[4230],[],[4050],[4077],[]] [] (sn 10)
def hd9re := R10 wd9re 4050 [[4131,4185],[4104,4131,4302],[4059],[],[],[],[]] [] (sn 10)
def hd9qe := R10 wd9qe 4005 [[4032,4050,4167],[4032,4167,4230],[],[],[4194],[0],[0],[4212],[4113],[]] [(wd9tp,4194),(wd9re,4050)] (S hd9tp (S hd9re (sn 10)))
def hda15 := R10 wda15 4248 [[4248],[4203],[4203],[4275],[4248],[4284],[]] [] (sn 10)
def hd9yq := R10 wd9yq 4041 [[4140,4392],[4185],[],[4212],[4203,4248],[4311,4329],[],[],[0]] [(wda15,4248)] (S hda15 (sn 10))
def hd9v3 := R10 wd9v3 4104 [[4086,4275],[],[4248],[4041],[0]] [(wd9yq,4041)] (S hd9yq (sn 10))
def hda5w := R10 wda5w 4437 [[4311,4329],[4446],[4365],[],[4527],[]] [] (sn 10)
def hda8t := R10 wda8t 4410 [[4239,4464,4545],[],[4545],[4401,4563],[],[],[]] [] (sn 10)
def hda84 := R10 wda84 4383 [[4446],[4320,4410,4455,4626],[],[0],[],[4428],[4410],[]] [(wda8t,4410)] (S hda8t (sn 10))
def hdabk := R10 wdabk 4671 [[4698],[4644,4797],[],[4779],[4671,4689],[],[]] [] (sn 10)
def hdaal := R10 wdaal 4635 [[4608],[4563,4572],[4725],[],[4410,4671],[],[0]] [(wdabk,4671)] (S hdabk (sn 10))
def hda8x := R10 wda8x 4662 [[4464],[4410,4572,4626],[],[],[4752],[4554,4635],[],[0]] [(wdaal,4635)] (S hdaal (sn 10))
def hda7d := R10 wda7d 4383 [[4491,4581],[4383,4563,4572],[0],[4554],[4383,4662],[],[0],[],[]] [(wda84,4383),(wda8x,4662)] (S hda84 (S hda8x (sn 10)))
def hda6n := R10 wda6n 4410 [[4455,4473,4491],[],[4617],[4410],[4437],[],[4383],[0]] [(wda7d,4383)] (S hda7d (sn 10))
def hda87 := R10 wda87 4401 [[4347],[4518,4635],[4446],[],[]] [] (sn 10)
def hda9k := R10 wda9k 4716 [[4572],[4500,4644],[],[4428],[4482],[4689],[]] [] (sn 10)
def hda8k := R10 wda8k 4554 [[4617,4671],[4617],[4419],[],[4581,4716],[],[0]] [(wda9k,4716)] (S hda9k (sn 10))
def hdab6 := R10 wdab6 4518 [[4464],[4653,4779],[4725],[],[4581],[]] [] (sn 10)
def hdaay := R10 wdaay 4518 [[4527,4563],[4599,4608,4761],[],[4536],[],[],[]] [] (sn 10)
def hdaah := R10 wdaah 4698 [[4545,4671],[4518],[0],[4545],[4554],[4446],[4491],[]] [(wdaay,4518)] (S hdaay (sn 10))
def hdaa3 := R10 wdaa3 4446 [[4446,4698],[4536],[4590],[4518,4608,4653],[0],[],[4536],[],[0]] [(wdab6,4518),(wdaah,4698)] (S hdab6 (S hdaah (sn 10)))
def hda9l := R10 wda9l 4437 [[4401,4446,4536],[4419],[4563],[4500,4554],[],[],[0],[]] [(wdaa3,4446)] (S hdaa3 (sn 10))
def hda7e := R10 wda7e 4392 [[4590],[4401,4509],[0],[4410,4554,4617],[],[0],[4410,4680],[],[4437],[0]] [(wda87,4401),(wda8k,4554),(wda9l,4437)] (S hda87 (S hda8k (S hda9l (sn 10))))
def hda5k := R10 wda5k 4329 [[4473,4518],[4311],[],[4446,4473],[4410],[0],[4455],[4392],[4392],[0]] [(wda6n,4410),(wda7e,4392)] (S hda6n (S hda7e (sn 10)))
def hda4n := R10 wda4n 4338 [[4311,4410,4428],[4302,4329],[4374],[4257],[],[0],[],[4392],[]] [(wda5k,4329)] (S hda5k (sn 10))
def hda45 := R10 wda45 4347 [[4302,4320,4338],[4176],[4230],[4383,4437],[4212],[],[0],[],[0]] [(wda5w,4437),(wda4n,4338)] (S hda5w (S hda4n (sn 10)))
def hda2e := R10 wda2e 4167 [[4320],[4221],[4293,4347],[],[0]] [(wda45,4347)] (S hda45 (sn 10))
def hda2f := R10 wda2f 4230 [[4248,4410],[],[4239],[]] [] (sn 10)
def hda49 := R10 wda49 4257 [[4302,4491],[],[4185,4401],[],[]] [] (sn 10)
def hda33 := R10 wda33 4275 [[3978,4230],[4419],[],[4149,4203,4257],[],[4239],[4401],[],[0]] [(wda49,4257)] (S hda49 (sn 10))
def hda16 := R10 wda16 4113 [[4176],[4167,4230,4284,4338],[0],[0],[],[4275,4284,4311,4374],[0],[],[],[]] [(wda2e,4167),(wda2f,4230),(wda33,4275)] (S hda2e (S hda2f (S hda33 (sn 10))))
def hd9xn := R10 wd9xn 4203 [[4185,4248],[4221],[],[4212,4293],[],[4221],[4113,4275],[0],[]] [(wda16,4113)] (S hda16 (sn 10))
def hd9tv := R10 wd9tv 4158 [[4131],[4185,4302],[],[4122,4185],[4086],[],[4203],[]] [] (sn 10)
def hd9sj := R10 wd9sj 4032 [[4095,4158,4257],[4104,4140,4167],[0],[4158],[],[4239],[4203,4230],[0],[],[0],[]] [(wd9v3,4104),(wd9xn,4203),(wd9tv,4158)] (S hd9v3 (S hd9xn (S hd9tv (sn 10))))
def hd9xs := R10 wd9xs 4131 [[4050],[4212],[4149,4176],[],[4221],[]] [] (sn 10)
def hd9wk := R10 wd9wk 4077 [[4122,4131,4140,4149,4158],[],[0],[],[],[]] [(wd9xs,4131)] (S hd9xs (sn 10))
def hda1w := R10 wda1w 4275 [[4194],[4338],[4293],[]] [] (sn 10)
def hda19 := R10 wda19 4149 [[4005,4275,4311,4338],[4140],[4203],[],[0],[4356],[4194],[],[]] [(wda1w,4275)] (S hda1w (sn 10))
def hd9xx := R10 wd9xx 4113 [[3996,4149,4302],[4104],[4392],[4149,4293],[0],[4419],[],[],[]] [(wda19,4149)] (S hda19 (sn 10))
def hd9wm := R10 wd9wm 4131 [[4095,4113],[4257],[4032,4131,4185],[4014,4212],[],[],[],[],[0]] [(wd9xx,4113)] (S hd9xx (sn 10))
def hd9sk := R10 wd9sk 4239 [[4077],[3951,4167],[4104],[],[4077,4122,4131,4185],[0],[],[0],[4095],[]] [(wd9wk,4077),(wd9wm,4131)] (S hd9wk (S hd9wm (sn 10)))
def hd9oh := R10 wd9oh 4086 [[3978,3987],[3978],[],[4005,4059,4194],[0],[4113],[3969,4032,4239],[],[0],[0],[]] [(wd9qe,4005),(wd9sj,4032),(wd9sk,4239)] (S hd9qe (S hd9sj (S hd9sk (sn 10))))
def hd9mo := R10 wd9mo 4050 [[3852],[3996,4041,4086],[4059],[4149],[3978,4185,4212],[],[0],[],[],[0]] [(wd9rb,4185),(wd9oh,4086)] (S hd9rb (S hd9oh (sn 10)))
def hd9kf := R10 wd9kf 3897 [[4023],[3987,4050],[4005,4131],[4005,4041],[0],[],[],[0]] [(wd9od,4005),(wd9mo,4050)] (S hd9od (S hd9mo (sn 10)))
def hd9i2 := R10 wd9i2 4032 [[3870,3915,4005],[],[0],[3861,3897,4077],[3852,3924,3978],[3897],[4194],[],[0],[0],[0],[3879],[]] [(wd9j9,3915),(wd9li,3924),(wd9lj,3978),(wd9kf,3897)] (S hd9j9 (S hd9li (S hd9lj (S hd9kf (sn 10)))))
def hd9e5 := R10 wd9e5 3753 [[3870,4113],[3897],[4032],[0],[4032],[3960],[3969],[]] [(wd9i2,4032)] (S hd9i2 (sn 10))
def hd9av := R10 wd9av 3906 [[3987],[3861,3915],[3987],[],[3753,3798,3852],[0],[3825],[3789],[],[]] [(wd9e5,3753)] (S hd9e5 (sn 10))
def hd8zi := R10 wd8zi 3699 [[3915],[3753,3852],[],[3717,3852],[],[3699],[3789],[3924],[3780,3906],[],[0]] [(wd9av,3906)] (S hd9av (sn 10))
def hd8wb := R10 wd8wb 3744 [[3600,3717,3888],[],[3699,3744,3825],[0],[],[],[]] [(wd8zi,3699)] (S hd8zi (sn 10))
def hd8s4 := R10 wd8s4 3690 [[3744],[3681,3690],[],[3681,3744],[3609],[3798,3852],[],[3816],[],[0]] [(wd8wb,3744)] (S hd8wb (sn 10))
def hd8fa := R10 wd8fa 3600 [[3555],[3429,3564],[3618,3690],[0],[],[3690],[3627],[3573],[3717],[3690,3762],[0],[]] [(wd8m4,3618),(wd8s4,3690)] (S hd8m4 (S hd8s4 (sn 10)))
def hd8af := R10 wd8af 3465 [[3420,3564],[3411,3555],[3483],[],[3654],[],[3573,3600,3618],[],[0],[]] [(wd8fa,3600)] (S hd8fa (sn 10))
def hd88b := R10 wd88b 3609 [[3420,3465,3681],[3618],[],[0],[3555],[]] [(wd8af,3465)] (S hd8af (sn 10))
def hd84p := R10 wd84p 3672 [[3483,3708],[3618],[],[3537,3564,3609],[3510,3519],[0],[],[3600,3690],[],[3600],[],[0]] [(wd8aa,3510),(wd88b,3609)] (S hd8aa (S hd88b (sn 10)))
def hd86e := R10 wd86e 3537 [[3321],[3582,3609,3627],[],[3555],[3726],[],[3627,3690],[],[]] [] (sn 10)
def hd8fe := R10 wd8fe 3663 [[3600],[3492,3600],[],[3501,3681,3762],[],[3726],[],[3636],[]] [] (sn 10)
def hd8ff := R10 wd8ff 3591 [[3681,3753],[3483],[3735,3753],[],[3771],[],[3591],[]] [] (sn 10)
def hd8d0 := R10 wd8d0 3411 [[3591,3663,3681,3717,3735],[0],[],[3564],[3636],[],[3528,3636],[3546],[],[3618],[],[]] [(wd8ff,3591)] (S hd8ff (sn 10))
def hd8qv := R10 wd8qv 3717 [[3654,3708],[],[3690],[3672],[3699],[]] [] (sn 10)
def hd8o7 := R10 wd8o7 3627 [[3609,3645],[3681,3717,3780],[3618],[3645],[],[0],[3609,3726],[],[3744],[],[]] [(wd8qv,3717)] (S hd8qv (sn 10))
def hd8ht := R10 wd8ht 3555 [[3681,3690,3699],[3519],[3627],[0],[3474],[3690],[],[3681],[3672],[]] [(wd8o7,3627)] (S hd8o7 (sn 10))
def hd8hv := R10 wd8hv 3708 [[3591,3600,3609],[3546,3618,3627],[3663],[],[3708],[],[],[3663],[],[]] [] (sn 10)
def hd8d2 := R10 wd8d2 3564 [[3420,3582],[3555,3690,3708],[0],[3609,3636],[3663],[],[],[0],[]] [(wd8ht,3555),(wd8hv,3708)] (S hd8ht (S hd8hv (sn 10)))
def hd8al := R10 wd8al 3717 [[3411,3492,3564,3672,3699],[0],[],[0],[],[3573],[3744],[]] [(wd8d0,3411),(wd8d2,3564)] (S hd8d0 (S hd8d2 (sn 10)))
def hd86f := R10 wd86f 3564 [[3582],[3537,3717],[3789],[3591,3663],[3609],[3726],[],[0],[0]] [(wd8fe,3663),(wd8al,3717)] (S hd8fe (S hd8al (sn 10)))
def hd8kg := R10 wd8kg 3573 [[3483],[3636,3699],[3834],[3537],[3699],[],[]] [] (sn 10)
def hd9jc := R10 wd9jc 3924 [[3924,4023],[3996,4113],[3978],[3960],[],[],[]] [] (sn 10)
def hd9fn := R10 wd9fn 3978 [[3969],[4041],[3924,3960],[0],[3843],[3942,3951],[],[]] [(wd9jc,3924)] (S hd9jc (sn 10))
def hd9e8 := R10 wd9e8 3789 [[3906,3978,4005],[],[0],[3816],[3978],[3978],[4149],[]] [(wd9fn,3978)] (S hd9fn (sn 10))
def hd9ax := R10 wd9ax 3987 [[3870],[3960],[3789,4014,4041],[0],[4014],[4104],[],[]] [(wd9e8,3789)] (S hd9e8 (sn 10))
def hd9c5 := R10 wd9c5 3852 [[3897],[3933],[4032],[3978],[4050,4095],[],[]] [] (sn 10)
def hd9ri := R10 wd9ri 4059 [[4149],[4239],[4212,4266],[4131],[4149],[4203],[],[]] [] (sn 10)
def hd9mr := R10 wd9mr 4086 [[4086],[3978,4338],[4095],[4113,4212],[],[3996,4059],[],[0],[]] [(wd9ri,4059)] (S hd9ri (sn 10))
def hd9jf := R10 wd9jf 3951 [[3951,4050],[],[3996,4023,4149,4185],[],[3888,4086],[],[0],[4149],[],[]] [(wd9mr,4086)] (S hd9mr (sn 10))
def hd9c7 := R10 wd9c7 3879 [[3726],[3852,4005],[],[4086],[3816,3996,4023],[],[3897],[3951],[0],[]] [(wd9jf,3951)] (S hd9jf (sn 10))
def hd9az := R10 wd9az 3996 [[3843],[3825,3906],[3798],[3942],[3825],[3870],[],[4014],[]] [] (sn 10)
def hd982 := R10 wd982 3816 [[3789],[3753,3996],[3852,3870,3879],[0],[3942],[3816,3897],[],[4050],[],[0],[0]] [(wd9c5,3852),(wd9c7,3879),(wd9az,3996)] (S hd9c5 (S hd9c7 (S hd9az (sn 10))))
def hd91a := R10 wd91a 3780 [[3897],[3861],[3762],[3753,3762,3816],[3744],[3870,3987],[4005],[],[0],[3762],[],[0]] [(wd9ax,3987),(wd982,3816)] (S hd9ax (S hd982 (sn 10)))
def hd8tm := R10 wd8tm 3870 [[3546,3681],[3753],[3771],[3834],[3780,3924],[0],[3906],[],[3888],[3798],[]] [(wd91a,3780)] (S hd91a (sn 10))
def hd8of := R10 wd8of 3663 [[3672],[3510],[3699],[3663,3699,3870],[3690,3762],[],[3807],[],[],[0]] [(wd8tm,3870)] (S hd8tm (sn 10))
def hd8to := R10 wd8to 3699 [[3591,3825],[3645,3681],[3780],[3888],[3654],[],[],[3717],[3735],[]] [] (sn 10)
def hd8qz := R10 wd8qz 3663 [[3672,3726],[3654,3699],[],[0],[3627,3690,3708],[3798],[],[],[]] [(wd8to,3699)] (S hd8to (sn 10))
def hd8hy := R10 wd8hy 3708 [[3510],[3564,3645],[3663,3672],[0],[3699],[3663,3789],[0],[3672],[],[]] [(wd8of,3663),(wd8qz,3663)] (S hd8of (S hd8qz (sn 10)))
def hd88e := R10 wd88e 3357 [[3582],[3663],[3600],[3618,3708],[3573,3582,3699],[0],[3609,3798],[],[],[3618],[3555],[],[0]] [(wd8kg,3573),(wd8hy,3708)] (S hd8kg (S hd8hy (sn 10)))
def hd8ao := R10 wd8ao 3465 [[3501],[3618,3627,3645],[3582],[],[3636],[3546],[3672],[],[3519],[]] [] (sn 10)
def hd8wj := R10 wd8wj 3699 [[3807],[3654],[3834,3852],[],[3906],[3924],[3771],[]] [] (sn 10)
def hd93c := R10 wd93c 3735 [[3789,3897,3942],[],[],[3663,3834],[],[]] [] (sn 10)
def hd9fy := R10 wd9fy 3789 [[3978],[3762,3969,4032],[4005],[],[3996],[3717],[],[3987],[]] [] (sn 10)
def hd9cb := R10 wd9cb 4032 [[3834,3987],[3951],[3969,4005],[],[],[3852,3915],[3834],[],[3789],[0]] [(wd9fy,3789)] (S hd9fy (sn 10))
def hd99q := R10 wd99q 3897 [[3915],[3861,3978,4032],[3915],[4014],[3969],[4005],[],[],[0]] [(wd9cb,4032)] (S hd9cb (sn 10))
def hd9b1 := R10 wd9b1 3825 [[3879],[3888,4014],[3933],[3870,4032],[],[],[4086],[]] [] (sn 10)
def hd93d := R10 wd93d 3789 [[3654],[3960],[3906],[3897,3924],[0],[3825,3834,3888],[0],[],[]] [(wd99q,3897),(wd9b1,3825)] (S hd99q (S hd9b1 (sn 10)))
def hd8y5 := R10 wd8y5 3744 [[3753,3771],[],[3744,3870],[3735,3789,3852,3915,3924],[0],[0],[],[],[3744],[],[]] [(wd93c,3735),(wd93d,3789)] (S hd93c (S hd93d (sn 10)))
def hd8zu := R10 wd8zu 3861 [[3798],[3852,4104],[3924],[],[]] [] (sn 10)
def hd8y7 := R10 wd8y7 3816 [[3726,3798,3834,3861],[3798],[3843],[],[3681],[],[3798],[],[0]] [(wd8zu,3861)] (S hd8zu (sn 10))
def hd8ts := R10 wd8ts 3699 [[3717,3726],[],[3699,3726,3753],[0],[3744,3789,3816],[0],[3798],[],[0],[]] [(wd8wj,3699),(wd8y5,3744),(wd8y7,3816)] (S hd8wj (S hd8y5 (S hd8y7 (sn 10))))
def hd96n := R10 wd96n 3834 [[3870,3879],[3735,3798],[],[3888],[],[]] [] (sn 10)
def hd93k := R10 wd93k 3735 [[3852],[3744,3753,3834],[],[3861,4005],[],[3933],[],[0]] [(wd96n,3834)] (S hd96n (sn 10))
def hd8zv := R10 wd8zv 3654 [[3645,3708],[3735,3798],[0],[3843],[3825],[3861],[3879],[],[3771],[]] [(wd93k,3735)] (S hd93k (sn 10))
def hd96s := R10 wd96s 3942 [[3852],[3798,3924],[3879],[3843],[3960],[],[3789],[]] [] (sn 10)
def hd8zx := R10 wd8zx 3807 [[3726],[3762],[3807,3852],[3717],[],[3681,3798,3942],[],[3843],[],[0]] [(wd96s,3942)] (S hd96s (sn 10))
def hd8vb := R10 wd8vb 3798 [[3852],[3717,3762,3825],[3654,3753,3807],[0],[3807,3834],[],[],[0],[3708],[3807],[],[]] [(wd8zv,3654),(wd8zx,3807)] (S hd8zv (S hd8zx (sn 10)))
def hd8si := R10 wd8si 3735 [[3591,3663,3825],[],[3645,3780,3789],[],[],[3681],[3906],[],[3798],[0]] [(wd8vb,3798)] (S hd8vb (sn 10))
def hd8po := R10 wd8po 3537 [[3681,3735],[3672],[3699,3726],[0],[3915],[3627],[],[3645,3735],[3753],[3708],[],[0]] [(wd8ts,3699),(wd8si,3735)] (S hd8ts (S hd8si (sn 10)))
def hd8pr := R10 wd8pr 3708 [[3663,3780],[],[3690,3753],[3708],[],[3789],[]] [] (sn 10)
def hd8mr := R10 wd8mr 3582 [[3627],[3537,3636,3654,3708],[0],[],[3645],[3654,3690],[3960],[3924],[],[],[0]] [(wd8po,3537),(wd8pr,3708)] (S hd8po (S hd8pr (sn 10)))
def hd88g := R10 wd88g 3483 [[3465,3474,3591],[0],[],[3654],[3528],[3519],[3735],[3582,3591],[0],[]] [(wd8ao,3465),(wd8mr,3582)] (S hd8ao (S hd8mr (sn 10)))
def hd8d9 := R10 wd8d9 3609 [[3735],[3573,3771],[3582],[],[3645],[3510,3600,3645],[3636],[],[],[3573],[]] [] (sn 10)
def hd832 := R10 wd832 3456 [[3348],[3483,3510],[],[3483,3519,3609],[0],[],[3483,3627],[3609],[0],[]] [(wd88g,3483),(wd8d9,3609)] (S hd88g (S hd8d9 (sn 10)))
def hd81m := R10 wd81m 3465 [[3411,3456],[3312],[3537,3564,3618],[0],[0],[3357,3483],[0],[3528],[3654],[],[0]] [(wd86e,3537),(wd86f,3564),(wd88e,3357),(wd832,3456)] (S hd86e (S hd86f (S hd88e (S hd832 (sn 10)))))
def hd7yu := R10 wd7yu 3438 [[3402,3465],[3447,3465],[3474],[3618,3672],[3555],[],[0],[0],[3420],[3555],[]] [(wd84p,3672),(wd81m,3465)] (S hd84p (S hd81m (sn 10)))
def hd7u4 := R10 wd7u4 3357 [[3474],[3492],[3348,3366,3438,3474],[0],[],[0],[3465],[]] [(wd7ys,3348),(wd7yu,3438)] (S hd7ys (S hd7yu (sn 10)))
def hd7ql := R10 wd7ql 3528 [[3447],[3285,3357,3429],[3411,3492],[3465],[],[3501],[],[0],[3339,3375],[],[]] [(wd7u4,3357)] (S hd7u4 (sn 10))
def hd7or := R10 wd7or 3411 [[3357,3528],[3375],[3231,3447],[3393],[3321],[],[],[0]] [(wd7ql,3528)] (S hd7ql (sn 10))
def hd7xk := R10 wd7xk 3339 [[3375],[3474],[3393,3510],[3483],[3276],[3492],[3546],[],[3411],[]] [] (sn 10)
def hd80d := R10 wd80d 3519 [[3528],[3411],[3375],[3375,3447,3573],[3654],[3447,3564],[],[],[],[]] [] (sn 10)
def hd7yx := R10 wd7yx 3348 [[3474,3519],[3618],[3357,3600],[3492],[],[3537],[],[0]] [(wd80d,3519)] (S hd80d (sn 10))
def hd7sf := R10 wd7sf 3411 [[3366,3411],[3573],[3339,3582],[0],[3348,3402,3438],[0],[3402],[],[3564],[],[]] [(wd7xk,3339),(wd7yx,3348)] (S hd7xk (S hd7yx (sn 10)))
def hd7mx := R10 wd7mx 3375 [[3411,3420],[0],[3330],[3357,3402,3411],[3348,3411],[3474],[],[],[],[0]] [(wd7or,3411),(wd7sf,3411)] (S hd7or (S hd7sf (sn 10)))
def hd7uc := R10 wd7uc 3402 [[3393,3402],[3483],[3402,3492,3609],[3672],[3528],[3456],[],[],[],[]] [] (sn 10)
def hd7mz := R10 wd7mz 3465 [[3249,3429],[3312],[],[3420],[3474],[3357,3402],[],[3447],[]] [] (sn 10)
def hd7jp := R10 wd7jp 3312 [[3465,3483],[3375,3411,3465],[0],[3240],[3348],[3438,3447],[3267,3384,3402],[],[3366],[],[0],[],[0],[]] [(wd7mx,3375),(wd7uc,3402),(wd7mz,3465)] (S hd7mx (S hd7uc (S hd7mz (sn 10))))
def hd7ib := R10 wd7ib 3465 [[3168,3312],[3312,3393],[3258,3348],[3312,3348],[],[3420],[0],[3375],[],[],[0]] [(wd7qj,3420),(wd7jp,3312)] (S hd7qj (S hd7jp (sn 10)))
def hd7fo := R10 wd7fo 3375 [[3123,3276,3285],[3267,3303,3465],[0],[3285],[3339,3366],[3411],[3429],[],[3303],[],[0],[],[3195],[]] [(wd7i9,3267),(wd7ib,3465)] (S hd7i9 (S hd7ib (sn 10)))
def hd7ce := R10 wd7ce 3312 [[3231,3474],[3249],[],[3312],[3285,3312,3330,3375],[],[],[3177,3231,3285],[3258],[3312],[],[0],[0],[0]] [(wd7gs,3231),(wd7gt,3285),(wd7fo,3375)] (S hd7gs (S hd7gt (S hd7fo (sn 10))))
def hd784 := R10 wd784 3168 [[3330],[3231,3267],[],[3141],[3096,3312,3357],[],[0],[3087,3222,3339],[3186],[],[],[3159,3447],[],[]] [(wd7ce,3312)] (S hd7ce (sn 10))
def hd6sd := R10 wd6sd 3114 [[2997,3105],[3141],[3222],[3114,3168],[3186],[],[3177,3240],[2997,3150],[3294],[],[],[],[]] [] (sn 10)
def hd6pa := R10 wd6pa 3096 [[3087,3114],[3132],[3114,3150],[],[2970],[3222,3231],[3285],[3141,3177],[0],[3159,3267],[3285],[],[3168],[0],[],[0]] [(wd75m,3141),(wd784,3168),(wd6sd,3114)] (S hd75m (S hd784 (S hd6sd (sn 10))))
def hd6a3 := R10 wd6a3 2961 [[3060,3069],[3006,3060],[],[2925],[3015,3087],[3105],[],[3096,3186],[0],[3078,3114],[],[],[3060],[]] [(wd6pa,3096)] (S hd6pa (sn 10))
def hd64r := R10 wd64r 2844 [[2961,3024],[2907],[],[2952,2961],[3123],[2925,2979,2988,3051],[3078],[],[],[],[0],[0]] [(wd6fy,3051),(wd6a3,2961)] (S hd6fy (S hd6a3 (sn 10)))
def hd7xp := R10 wd7xp 3546 [[3348,3429,3564],[3474],[],[3456],[3609],[],[]] [] (sn 10)
def hd7sk := R10 wd7sk 3528 [[3501],[3483,3492,3510,3636],[3384,3510,3546],[3330,3537],[3483],[],[],[3510],[],[0],[],[],[]] [(wd7xp,3546)] (S hd7xp (sn 10))
def hd7jt := R10 wd7jt 3438 [[3429],[3429,3501],[3402],[3483],[3510,3528],[3546,3600],[],[],[0],[3519],[3384,3429],[],[]] [(wd7sk,3528)] (S hd7sk (sn 10))
def hd7uj := R10 wd7uj 3384 [[3456,3483],[3447],[3465],[3474,3663],[3492],[3510],[],[],[3618],[]] [] (sn 10)
def hd7n2 := R10 wd7n2 3429 [[3483],[3393,3492],[],[3402,3420],[3348,3384],[3393],[],[0],[3348],[3492],[3357,3510],[],[]] [(wd7uj,3384)] (S hd7uj (sn 10))
def hd7ie := R10 wd7ie 3447 [[3258,3339,3357,3366,3375,3546],[],[],[],[3384],[],[],[3384],[3429,3519],[0],[3330],[]] [(wd7n2,3429)] (S hd7n2 (sn 10))
def hd7di := R10 wd7di 3141 [[3267,3402],[],[3177],[3321,3420],[3348,3447],[3312,3339,3402,3438],[3348],[],[3312],[],[3483],[],[0],[0],[]] [(wd7jt,3438),(wd7ie,3447)] (S hd7jt (S hd7ie (sn 10)))
def hd7ep := R10 wd7ep 3267 [[3249],[3195,3366],[3357,3375,3438],[],[3447],[3429],[3357],[3447],[],[3285],[],[]] [] (sn 10)
def hd88m := R10 wd88m 3483 [[3582],[3555,3591],[3609],[3591,3618,3654],[],[],[3600],[3654],[],[3654],[]] [] (sn 10)
def hd8aw := R10 wd8aw 3609 [[3519,3582,3600],[3492],[3573],[3717],[],[3645],[3627],[],[3627],[3555],[]] [] (sn 10)
def hd8dg := R10 wd8dg 3582 [[3717],[3609,3672,3735],[],[],[3573,3618],[3645],[],[3600],[3780],[]] [] (sn 10)
def hd86p := R10 wd86p 3537 [[3483,3609,3663],[0],[3609],[0],[3564],[3438,3582],[3519],[3591],[3573,3609,3672],[3807],[],[],[],[0]] [(wd88m,3483),(wd8aw,3609),(wd8dg,3582)] (S hd88m (S hd8aw (S hd8dg (sn 10))))
def hd88q := R10 wd88q 3663 [[3537,3699],[3465],[3483],[],[3573],[3537],[3726],[3654],[3537],[]] [] (sn 10)
def hd80n := R10 wd80n 3483 [[3600],[3537],[3681],[3537,3591],[0],[3582,3663],[3537,3708],[],[3654],[3690],[],[0]] [(wd86p,3537),(wd88q,3663)] (S hd86p (S hd88q (sn 10)))
def hd7za := R10 wd7za 3510 [[3456,3483],[3573],[3510],[3465,3582],[],[3375,3582],[3582],[],[],[0]] [(wd80n,3483)] (S hd80n (sn 10))
def hd80o := R10 wd80o 3474 [[3609],[3357,3636],[3555],[3483],[],[3501],[]] [] (sn 10)
def hd7so := R10 wd7so 3303 [[3366,3474],[],[3456,3555],[3456],[3510,3582],[0],[3474,3555],[0],[3519,3573],[],[3492,3546],[],[],[]] [(wd7za,3510),(wd80o,3474)] (S hd7za (S hd80o (sn 10)))
def hd7sq := R10 wd7sq 3483 [[3474,3519],[3429,3501],[],[3456],[3429],[],[3510],[3591,3672],[],[3519],[3501],[]] [] (sn 10)
def hd7n5 := R10 wd7n5 3330 [[3231,3303,3528],[],[],[3420,3429,3465],[3285],[],[3303,3474,3483],[0],[3456],[3411],[],[0],[3312],[]] [(wd7so,3303),(wd7sq,3483)] (S hd7so (S hd7sq (sn 10)))
def hd7dk := R10 wd7dk 3231 [[3159],[3276,3339],[],[3303,3312],[],[3249],[3330],[3420],[3330],[0]] [(wd7n5,3330)] (S hd7n5 (sn 10))
def hd7dm := R10 wd7dm 3366 [[3420],[3321],[3150,3195],[],[3348],[3321],[3393],[3519],[]] [] (sn 10)
def hd7n7 := R10 wd7n7 3366 [[3411,3438],[3339,3447],[3384,3438],[3375],[3546],[],[3465],[],[3492,3519],[],[],[]] [] (sn 10)
def hd7ls := R10 wd7ls 3276 [[3357,3384],[],[3420,3492],[3339,3375],[],[],[]] [] (sn 10)
def hd7nb := R10 wd7nb 3384 [[3420],[3357],[3402,3483],[],[3366],[3240,3312],[],[]] [] (sn 10)
def hd7r3 := R10 wd7r3 3402 [[3429,3501],[3429,3438],[],[3429],[3519],[3519],[3510],[3519],[3663],[3600],[],[]] [] (sn 10)
def hd86u := R10 wd86u 3474 [[3438],[3555,3798],[],[3618,3744],[3438],[3717],[],[]] [] (sn 10)
def hd8dn := R10 wd8dn 3690 [[3672],[3510,3609,3645,3753],[],[3654],[],[3618],[],[]] [] (sn 10)
def hd8g7 := R10 wd8g7 3564 [[3708],[3582],[3573,3672,3690],[3600],[],[3636],[3663],[],[3618,3825],[],[]] [] (sn 10)
def hd8kz := R10 wd8kz 3447 [[3771],[3789],[3591,3690,3744],[],[3717],[3573],[3564],[3573],[],[]] [] (sn 10)
def hd8dq := R10 wd8dq 3690 [[3591,3618],[3636],[3654],[],[]] [] (sn 10)
def hd8b5 := R10 wd8b5 3663 [[3564,3600,3690,3717],[3564,3600,3753],[0],[3573],[3447],[0],[],[],[0],[3645],[]] [(wd8g7,3564),(wd8kz,3447),(wd8dq,3690)] (S hd8g7 (S hd8kz (S hd8dq (sn 10))))
def hd88s := R10 wd88s 3591 [[3519,3663],[3510,3690],[3672,3699],[3591],[],[3654],[],[0],[0]] [(wd8dn,3690),(wd8b5,3663)] (S hd8dn (S hd8b5 (sn 10)))
def hd8gd := R10 wd8gd 3510 [[3609,3645],[],[3519,3654],[],[3663],[3861],[3744],[]] [] (sn 10)
def hd8os := R10 wd8os 3636 [[3609],[3681,3771],[3708,3843],[3843],[],[],[]] [] (sn 10)
def hd8l4 := R10 wd8l4 3735 [[3627],[3582,3636,3654],[3528],[3618,3645],[],[3618],[],[0],[3618,3681],[],[]] [(wd8os,3636)] (S hd8os (sn 10))
def hd8b6 := R10 wd8b6 3528 [[3501],[3510,3582],[0],[3609,3672],[3726,3735],[],[0],[3771],[]] [(wd8gd,3510),(wd8l4,3735)] (S hd8gd (S hd8l4 (sn 10)))
def hd853 := R10 wd853 3519 [[3474,3564],[0],[3591,3690],[0],[3528,3852],[0],[3618],[3672],[3870],[]] [(wd86u,3474),(wd88s,3591),(wd8b6,3528)] (S hd86u (S hd88s (S hd8b6 (sn 10))))
def hd8b8 := R10 wd8b8 3474 [[3519,3609],[3834],[],[3582,3618],[3546],[],[]] [] (sn 10)
def hd8bc := R10 wd8bc 3663 [[3564],[3672],[3708],[3681],[]] [] (sn 10)
def hd86w := R10 wd86w 3393 [[3528],[3474,3600,3609,3645,3663,3753],[0],[],[3600],[],[3564],[],[0],[]] [(wd8b8,3474),(wd8bc,3663)] (S hd8b8 (S hd8bc (sn 10)))
def hd88w := R10 wd88w 3591 [[3645],[3654],[3663],[3564],[3654,3672],[],[3627],[]] [] (sn 10)
def hd855 := R10 wd855 3384 [[3393,3429,3618],[0],[3555,3591,3663],[3492,3681],[3681],[],[3654],[],[0],[],[3492,3672],[],[]] [(wd86w,3393),(wd88w,3591)] (S hd86w (S hd88w (sn 10)))
def hd8iy := R10 wd8iy 3582 [[3546,3654],[],[3645,3663],[],[]] [] (sn 10)
def hd8gl := R10 wd8gl 3564 [[3582,3609,3627,3681],[0],[],[3780],[3690],[3681],[],[3681,3690],[3726],[],[]] [(wd8iy,3582)] (S hd8iy (sn 10))
def hd891 := R10 wd891 3618 [[3384,3546,3600],[3528],[],[],[3564,3690],[3564,3618],[0],[],[]] [(wd8gl,3564)] (S hd8gl (sn 10))
def hd86z := R10 wd86z 3447 [[3492,3618,3654,3663],[],[0],[3555,3600,3627],[],[3627],[3627],[3546],[],[],[]] [(wd891,3618)] (S hd891 (sn 10))
def hd8zz := R10 wd8zz 3681 [[3861],[3807],[3825,3906],[3744],[3816,3987,4077],[],[],[],[]] [] (sn 10)
def hd8ve := R10 wd8ve 3672 [[3816,3843],[3816,3861],[3681,3690],[0],[3708],[],[3924],[3888],[],[3726],[]] [(wd8zz,3681)] (S hd8zz (sn 10))
def hd8ow := R10 wd8ow 3465 [[3582,3654],[],[3555],[3591,3654],[],[3690],[3672],[0]] [(wd8ve,3672)] (S hd8ve (sn 10))
def hd8go := R10 wd8go 3582 [[3609],[3627,3699],[3636],[3591],[3609],[],[3672],[3465,3843],[0],[3690],[3771],[]] [(wd8ow,3465)] (S hd8ow (sn 10))
def hd8bp := R10 wd8bp 3735 [[3735],[3456,3789],[3564],[3681],[3627],[],[3564],[3564],[3816],[]] [] (sn 10)
def hd896 := R10 wd896 3690 [[3600,3618,3627],[3519,3744],[3780],[],[],[],[]] [] (sn 10)
def hd83k := R10 wd83k 3582 [[3384,3519],[0],[3447,3555,3582],[0],[3654],[],[3366,3690],[3555,3609,3735],[3627],[],[3573,3609],[],[3582],[0],[0],[0]] [(wd855,3384),(wd86z,3447),(wd8go,3582),(wd8bp,3735),(wd896,3690)] (S hd855 (S hd86z (S hd8go (S hd8bp (S hd896 (sn 10))))))
def hd7zg := R10 wd7zg 3429 [[3501],[3555,3591],[3537,3564,3582],[],[3510,3519,3555],[3591,3600],[],[],[0],[],[0],[]] [(wd853,3519),(wd83k,3582)] (S hd853 (S hd83k (sn 10)))
def hd8sv := R10 wd8sv 3771 [[3690,3762],[3753],[3681,3708,3798],[],[],[3843],[],[]] [] (sn 10)
def hd8oy := R10 wd8oy 3663 [[3636],[3591],[3627,3744,3771],[],[3663,3699],[],[],[0]] [(wd8sv,3771)] (S hd8sv (sn 10))
def hd8sx := R10 wd8sx 3663 [[3744,3762],[3753,3915],[],[],[3654],[3636],[]] [] (sn 10)
def hd8ub := R10 wd8ub 3780 [[3816,3825],[3699,3816],[3762,3843],[3681],[],[],[],[3618],[3663],[]] [] (sn 10)
def hd8li := R10 wd8li 3582 [[3609],[3663,3672],[0],[3690],[3627,3636],[3627,3663,3762],[],[0],[3762,3780],[],[0],[]] [(wd8oy,3663),(wd8sx,3663),(wd8ub,3780)] (S hd8oy (S hd8sx (S hd8ub (sn 10))))
def hd8q8 := R10 wd8q8 3654 [[3681],[3672,3753],[3609,3699,3717],[],[],[],[]] [] (sn 10)
def hd9y0 := R10 wd9y0 4041 [[4329],[4113],[]] [] (sn 10)
def hda20 := R10 wda20 4338 [[4212,4230,4257,4419],[4473],[],[4149],[],[],[4347],[]] [] (sn 10)
def hda1d := R10 wda1d 4176 [[4167,4329],[],[4149,4230],[4320],[4311],[],[]] [] (sn 10)
def hd9z4 := R10 wd9z4 4221 [[4158],[4221,4266],[4329,4473],[4338],[0],[4185],[],[4176,4185],[0],[]] [(wda20,4338),(wda1d,4176)] (S hda20 (S hda1d (sn 10)))
def hd9z5 := R10 wd9z5 4086 [[4320,4347],[4257],[4140,4275],[4284],[4212],[],[],[]] [] (sn 10)
def hd9vb := R10 wd9vb 4167 [[4248],[4041,4122,4149,4158,4212],[0],[4356],[],[4212,4221],[],[0],[],[4086],[0]] [(wd9y0,4041),(wd9z4,4221),(wd9z5,4086)] (S hd9y0 (S hd9z4 (S hd9z5 (sn 10))))
def hd9y6 := R10 wd9y6 4230 [[4158,4221],[4131,4473],[4329],[4221],[],[],[4311],[]] [] (sn 10)
def hd9sm := R10 wd9sm 4122 [[4113],[4167,4185],[0],[4230],[4059,4230],[],[0]] [(wd9vb,4167),(wd9y6,4230)] (S hd9vb (S hd9y6 (sn 10)))
def hd9pi := R10 wd9pi 3978 [[4194],[4095],[4122,4158],[0],[4257,4284],[],[4158],[4086],[]] [(wd9sm,4122)] (S hd9sm (sn 10))
def hd9u3 := R10 wd9u3 4185 [[4050,4140],[],[4293],[4158],[4230],[]] [] (sn 10)
def hd9rk := R10 wd9rk 4041 [[3996,4203],[],[4014,4185,4221],[4023],[],[0],[]] [(wd9u3,4185)] (S hd9u3 (sn 10))
def hd9rl := R10 wd9rl 4230 [[4266],[4077,4158],[4014],[],[]] [] (sn 10)
def hd9ss := R10 wd9ss 4221 [[4068,4176],[4077],[],[4050,4122],[4176,4266],[],[],[]] [] (sn 10)
def hd9ql := R10 wd9ql 4284 [[4041,4158,4185],[4221],[0],[4113],[4221],[],[]] [(wd9ss,4221)] (S hd9ss (sn 10))
def hd9ol := R10 wd9ol 4185 [[3906,4032],[],[4140,4284],[4041,4230,4266],[0],[0],[4131],[4041],[4167],[],[0]] [(wd9rk,4041),(wd9rl,4230),(wd9ql,4284)] (S hd9rk (S hd9rl (S hd9ql (sn 10))))
def hd9no := R10 wd9no 4014 [[4185,4239],[0],[4050],[4104],[3942],[4041],[]] [(wd9ol,4185)] (S hd9ol (sn 10))
def hd9lu := R10 wd9lu 3825 [[4167],[3924,4014,4095],[4005],[3978,4104,4203],[0],[],[],[0],[3969],[4095],[]] [(wd9pi,3978),(wd9no,4014)] (S hd9pi (S hd9no (sn 10)))
def hd9lv := R10 wd9lv 4149 [[3942,4077],[4068],[3888],[4266],[],[]] [] (sn 10)
def hd9jl := R10 wd9jl 4149 [[4149],[4149,4221],[0],[3960],[4122],[4050],[]] [(wd9lv,4149)] (S hd9lv (sn 10))
def hd9h9 := R10 wd9h9 4113 [[3978,4122],[],[4014,4041,4149],[3933],[3825],[0],[4140],[],[0]] [(wd9lu,3825),(wd9jl,4149)] (S hd9lu (S hd9jl (sn 10)))
def hd9df := R10 wd9df 3942 [[3906],[4041],[3915,3933,4113],[],[3933,3951],[],[],[0]] [(wd9h9,4113)] (S hd9h9 (sn 10))
def hd99z := R10 wd99z 3951 [[3879,4023],[],[4149],[3834,3942,3978],[4032],[],[0],[4059],[3906],[]] [(wd9df,3942)] (S hd9df (sn 10))
def hd98f := R10 wd98f 3780 [[4005],[3897],[3978,4122],[3780],[3744,4131],[],[],[3816],[]] [] (sn 10)
def hd91u := R10 wd91u 3735 [[3744,3762],[3798],[3789,3825],[],[3717,3780,3807],[3843,3951],[],[0],[0],[3798],[],[]] [(wd99z,3951),(wd98f,3780)] (S hd99z (S hd98f (sn 10)))
def hd904 := R10 wd904 3780 [[3762,3951],[3942],[],[4023],[3861],[3726],[3870],[3834],[3960],[]] [] (sn 10)
def hd8ug := R10 wd8ug 3663 [[3726,3924],[3654],[3699],[3717,3780,3879],[3735],[0],[0],[],[3834],[3726],[3744],[]] [(wd91u,3735),(wd904,3780)] (S hd91u (S hd904 (sn 10)))
def hd8yn := R10 wd8yn 3906 [[3807,3843,3897],[3825],[3807],[],[],[]] [] (sn 10)
def hd8vn := R10 wd8vn 3690 [[3798],[3717,3771,3906],[3735],[],[3735,3807],[],[3807],[],[0]] [(wd8yn,3906)] (S hd8yn (sn 10))
def hd98j := R10 wd98j 3996 [[3834],[3717,3852,3906,3924],[],[],[],[3816],[4005],[3933],[]] [] (sn 10)
def hd9rr := R10 wd9rr 4113 [[4023,4257],[4113],[],[4248],[4032],[]] [] (sn 10)
def hd9vn := R10 wd9vn 4122 [[4149],[4176],[4113],[4293],[4185,4212],[4356],[],[]] [] (sn 10)
def hd9pr := R10 wd9pr 4041 [[4140,4176],[],[4113,4176],[0],[3969,4077],[3996],[],[4203],[4122],[0]] [(wd9rr,4113),(wd9vn,4122)] (S hd9rr (S hd9vn (sn 10)))
def hd9pt := R10 wd9pt 4176 [[4086],[4050],[4086,4149],[],[]] [] (sn 10)
def hd9ns := R10 wd9ns 3915 [[4104],[3978,4041,4122,4176],[4050,4059],[],[],[0],[4122],[],[0]] [(wd9pr,4041),(wd9pt,4176)] (S hd9pr (S hd9pt (sn 10)))
def hd9t1 := R10 wd9t1 4203 [[4158],[4104,4203],[4158],[],[4014,4248],[],[4275],[]] [] (sn 10)
def hd9os := R10 wd9os 4005 [[4095,4158],[],[3906],[4140],[4203,4221],[0],[4284],[4140],[4230],[]] [(wd9t1,4203)] (S hd9t1 (sn 10))
def hda9m := R10 wda9m 4293 [[4608],[4527],[]] [] (sn 10)
def hdabs := R10 wdabs 4626 [[4545],[4707],[4653,4770],[],[]] [] (sn 10)
def hdabc := R10 wdabc 4473 [[4581,4626],[4563,4788],[4671],[],[4653],[],[0]] [(wdabs,4626)] (S hdabs (sn 10))
def hdabu := R10 wdabu 4518 [[4626,4653],[],[4599,4689],[4725],[],[]] [] (sn 10)
def hdacw := R10 wdacw 4734 [[4815],[4617,4743],[4734],[],[4635],[4599],[]] [] (sn 10)
def hdahw := R10 wdahw 4815 [[4689,5004],[],[]] [] (sn 10)
def hdaow := R10 wdaow 4968 [[4842],[4941],[5067],[4923],[5166],[]] [] (sn 10)
def hdakz := R10 wdakz 4986 [[4869],[4869],[4779,5067],[4968],[0],[4914],[]] [(wdaow,4968)] (S hdaow (sn 10))
def hdak8 := R10 wdak8 4896 [[4824,4896],[],[]] [] (sn 10)
def hdagy := R10 wdagy 4806 [[4896],[4842],[4842,4878,4896],[4986],[0],[5049],[],[0]] [(wdakz,4986),(wdak8,4896)] (S hdakz (S hdak8 (sn 10)))
def hdamz := R10 wdamz 4770 [[4887],[4932],[4950],[]] [] (sn 10)
def hdaj8 := R10 wdaj8 4995 [[4824],[4977],[5004],[4770,4950,4977],[0],[],[]] [(wdamz,4770)] (S hdamz (sn 10))
def hdagz := R10 wdagz 4824 [[4815,4851],[],[4995,5004],[0],[4959],[]] [(wdaj8,4995)] (S hdaj8 (sn 10))
def hdam0 := R10 wdam0 4842 [[4950],[5013,5040],[4941],[5031],[],[]] [] (sn 10)
def hdal5 := R10 wdal5 4761 [[4833,4986,5031],[4986],[4887],[],[],[]] [] (sn 10)
def hdah0 := R10 wdah0 4833 [[4770],[4734],[4923],[4680,4761],[4842],[0],[0]] [(wdam0,4842),(wdal5,4761)] (S hdam0 (S hdal5 (sn 10)))
def hdag8 := R10 wdag8 4635 [[4770,4806,4824,4833],[4554,4815,4887],[4734,4869],[],[],[0],[],[0],[0],[0]] [(wdahw,4815),(wdagy,4806),(wdagz,4824),(wdah0,4833)] (S hdahw (S hdagy (S hdagz (S hdah0 (sn 10)))))
def hdah3 := R10 wdah3 4932 [[4923],[4815],[]] [] (sn 10)
def hdafo := R10 wdafo 4824 [[4635,4662],[0],[4806,4842,4932],[],[4680,4887],[],[],[0]] [(wdag8,4635),(wdah3,4932)] (S hdag8 (S hdah3 (sn 10)))
def hdaf7 := R10 wdaf7 4833 [[4815],[4824,4851,4869],[],[],[]] [] (sn 10)
def hdaec := R10 wdaec 4635 [[4725,4752],[4671,4788,4833],[4905],[],[4824],[0],[0],[]] [(wdafo,4824),(wdaf7,4833)] (S hdafo (S hdaf7 (sn 10)))
def hdadj := R10 wdadj 4662 [[4581],[4626],[4635,4797],[0],[4662],[4896],[]] [(wdaec,4635)] (S hdaec (sn 10))
def hdabw := R10 wdabw 4869 [[4833],[4743],[4464,4671],[],[4662,4734],[0],[]] [(wdadj,4662)] (S hdadj (sn 10))
def hdadb := R10 wdadb 4644 [[4653],[4689,4833],[4770],[],[4752],[4707],[]] [] (sn 10)
def hdage := R10 wdage 4689 [[4698,4743],[],[4815,4896],[],[5013],[]] [] (sn 10)
def hdah7 := R10 wdah7 4788 [[4788],[5049,5148],[],[]] [] (sn 10)
def hdan5 := R10 wdan5 5067 [[4869],[4914],[4842],[4977],[]] [] (sn 10)
def hdam4 := R10 wdam4 4968 [[5013,5067],[4842],[4734,5058],[4878],[],[],[0]] [(wdan5,5067)] (S hdan5 (sn 10))
def hdajg := R10 wdajg 4815 [[4833],[4869],[4968],[0]] [(wdam4,4968)] (S hdam4 (sn 10))
def hdakd := R10 wdakd 4959 [[4752,5157],[4905,5067],[],[5094],[],[]] [] (sn 10)
def hdai8 := R10 wdai8 4770 [[4707,4815,4968],[],[0],[4959,4968],[0],[5004],[]] [(wdajg,4815),(wdakd,4959)] (S hdajg (S hdakd (sn 10)))
def hdafs := R10 wdafs 4842 [[4743],[4788,4797],[0],[4770,4923],[0],[]] [(wdah7,4788),(wdai8,4770)] (S hdah7 (S hdai8 (sn 10)))
def hdaer := R10 wdaer 4761 [[4977],[4590,4671,4842],[4860],[4905],[],[4689,4851],[0],[],[0]] [(wdage,4689),(wdafs,4842)] (S hdage (S hdafs (sn 10)))
def hdaji := R10 wdaji 4824 [[4833,4914],[4887],[5004],[],[4914],[]] [] (sn 10)
def hdam9 := R10 wdam9 4923 [[4842],[4698],[5193],[]] [] (sn 10)
def hdawy := R10 wdawy 5103 [[4950],[4932],[]] [] (sn 10)
def hdaug := R10 wdaug 5031 [[4941],[4977,5103],[4905,4995],[],[],[0]] [(wdawy,5103)] (S hdawy (sn 10))
def hdarw := R10 wdarw 5166 [[5157],[4905,5031,5193],[],[0],[5076,5166],[],[]] [(wdaug,5031)] (S hdaug (sn 10))
def hdao5 := R10 wdao5 5094 [[5031,5094],[5103],[],[4932],[5049],[5166],[0]] [(wdarw,5166)] (S hdarw (sn 10))
def hdawz := R10 wdawz 4878 [[5058,5121],[],[5094],[]] [] (sn 10)
def hdax0 := R10 wdax0 5013 [[5049],[5031],[]] [] (sn 10)
def hdb61 := R10 wdb61 5193 [[5229],[5130,5265],[],[5283],[]] [] (sn 10)
def hdb62 := R10 wdb62 5211 [[5094],[5175,5346],[],[5274],[]] [] (sn 10)
def hdb7g := R10 wdb7g 5301 [[5139,5238],[5103],[5247],[],[]] [] (sn 10)
def hdb65 := R10 wdb65 5157 [[5175],[5301,5364],[0],[5247],[5139],[]] [(wdb7g,5301)] (S hdb7g (sn 10))
def hdb49 := R10 wdb49 5067 [[4968,5220],[5193,5211,5238],[0],[0],[],[5094,5157],[],[0]] [(wdb61,5193),(wdb62,5211),(wdb65,5157)] (S hdb61 (S hdb62 (S hdb65 (sn 10))))
def hdb57 := R10 wdb57 5031 [[5094],[5193],[5094],[]] [] (sn 10)
def hdb3f := R10 wdb3f 5274 [[5067,5139],[0],[5031,5355],[0],[5040,5211],[],[]] [(wdb49,5067),(wdb57,5031)] (S hdb49 (S hdb57 (sn 10)))
def hdazb := R10 wdazb 5193 [[4824],[5103],[5166],[4887,5274],[5256],[],[0]] [(wdb3f,5274)] (S hdb3f (sn 10))
def hdaui := R10 wdaui 4887 [[5157],[4878,5013,5202],[0],[0],[5148,5193],[],[5193],[0]] [(wdawz,4878),(wdax0,5013),(wdazb,5193)] (S hdawz (S hdax0 (S hdazb (sn 10))))
def hdax3 := R10 wdax3 5094 [[4941],[5004],[5031],[]] [] (sn 10)
def hdauj := R10 wdauj 5013 [[5085],[4968,5094],[5166],[],[0]] [(wdax3,5094)] (S hdax3 (sn 10))
def hdb7j := R10 wdb7j 5256 [[5202],[5229,5256],[],[5310],[]] [] (sn 10)
def hdba8 := R10 wdba8 5193 [[5319],[]] [] (sn 10)
def hdb9n := R10 wdb9n 5085 [[5193,5202,5292],[0],[5310],[],[5373],[]] [(wdba8,5193)] (S hdba8 (sn 10))
def hdb8x := R10 wdb8x 5373 [[5175,5229,5283],[5364],[],[],[]] [] (sn 10)
def hdb6w := R10 wdb6w 5202 [[5139,5166],[],[5157,5382],[5274],[5085],[0],[5373],[0]] [(wdb9n,5085),(wdb8x,5373)] (S hdb9n (S hdb8x (sn 10)))
def hdb5b := R10 wdb5b 5148 [[5166],[5238],[5157,5256],[],[]] [] (sn 10)
def hdb4c := R10 wdb4c 5175 [[5067,5076,5148],[5085,5292],[5175,5202],[5256],[0],[0],[],[],[0]] [(wdb7j,5256),(wdb6w,5202),(wdb5b,5148)] (S hdb7j (S hdb6w (S hdb5b (sn 10))))
def hdb1i := R10 wdb1i 5085 [[5157,5247],[5256],[],[5328],[4986,5175],[],[0]] [(wdb4c,5175)] (S hdb4c (sn 10))
def hdax5 := R10 wdax5 4878 [[5184],[5040],[4905,4959],[5103],[],[5085],[0]] [(wdb1i,5085)] (S hdb1i (sn 10))
def hdazf := R10 wdazf 5049 [[5112],[5211],[5175],[5121,5301],[],[]] [] (sn 10)
def hdax7 := R10 wdax7 5220 [[4896],[4923,5049],[5103],[5103,5283],[],[],[0]] [(wdazf,5049)] (S hdazf (sn 10))
def hdat4 := R10 wdat4 5157 [[5004],[4878,4986,5085],[4878],[0],[4968,5220],[],[0],[]] [(wdax5,4878),(wdax7,5220)] (S hdax5 (S hdax7 (sn 10)))
def hdary := R10 wdary 4950 [[4923,5157],[4887,5013,5085],[0],[0],[4887],[5013],[],[0]] [(wdaui,4887),(wdauj,5013),(wdat4,5157)] (S hdaui (S hdauj (S hdat4 (sn 10))))
def hdbc5 := R10 wdbc5 5319 [[5220,5364],[5481],[],[5580],[]] [] (sn 10)
def hdbep := R10 wdbep 5472 [[5652],[5679],[]] [] (sn 10)
def hdbg0 := R10 wdbg0 5598 [[5481,5733],[5751],[],[]] [] (sn 10)
def hdbfl := R10 wdbfl 5409 [[5445],[5598,5607],[0],[]] [(wdbg0,5598)] (S hdbg0 (sn 10))
def hdbg3 := R10 wdbg3 5715 [[5526],[5643],[5697],[5715],[]] [] (sn 10)
def hdbh4 := R10 wdbh4 5634 [[5607,5751],[],[5679],[5598],[]] [] (sn 10)
def hdbgv := R10 wdbgv 5652 [[5589],[]] [] (sn 10)
def hdbl2 := R10 wdbl2 5850 [[5805],[5841],[]] [] (sn 10)
def hdbmq := R10 wdbmq 5742 [[5769],[]] [] (sn 10)
def hdbmg := R10 wdbmg 5868 [[5742,5913,5985],[0],[],[]] [(wdbmq,5742)] (S hdbmq (sn 10))
def hdbm3 := R10 wdbm3 5931 [[5742,5868,5904],[],[0],[6003],[]] [(wdbmg,5868)] (S hdbmg (sn 10))
def hdblm := R10 wdblm 5850 [[5931,5940],[0],[]] [(wdbm3,5931)] (S hdbm3 (sn 10))
def hdbkm := R10 wdbkm 5715 [[5850,5922],[0],[5688,5841,5850],[],[],[0]] [(wdbl2,5850),(wdblm,5850)] (S hdbl2 (S hdblm (sn 10)))
def hdbln := R10 wdbln 5913 [[5931],[5778,5868],[],[]] [] (sn 10)
def hdbkb := R10 wdbkb 5886 [[5805],[5895],[5913],[0]] [(wdbln,5913)] (S hdbln (sn 10))
def hdblo := R10 wdblo 5859 [[5940],[5904],[6012],[]] [] (sn 10)
def hdblr := R10 wdblr 5904 [[5805],[5868,5976],[],[]] [] (sn 10)
def hdbls := R10 wdbls 5976 [[6111],[]] [] (sn 10)
def hdbl6 := R10 wdbl6 5877 [[5778,5850,5904,5976],[],[],[0],[0]] [(wdblr,5904),(wdbls,5976)] (S hdblr (S hdbls (sn 10)))
def hdbkq := R10 wdbkq 5886 [[5787,5877,5922],[5859],[0],[0],[]] [(wdblo,5859),(wdbl6,5877)] (S hdblo (S hdbl6 (sn 10)))
def hdbkc := R10 wdbkc 5724 [[5706,5841,5886],[],[],[0]] [(wdbkq,5886)] (S hdbkq (sn 10))
def hdbkr := R10 wdbkr 5724 [[5940],[5643,5949],[],[]] [] (sn 10)
def hdbke := R10 wdbke 5877 [[5886],[5661,5823],[],[]] [] (sn 10)
def hdbkg := R10 wdbkg 5832 [[5724,5958],[],[]] [] (sn 10)
def hdbkv := R10 wdbkv 5805 [[5877],[5886],[]] [] (sn 10)
def hdbk3 := R10 wdbk3 5760 [[5832,5949],[0],[5805,5931],[0],[]] [(wdbkg,5832),(wdbkv,5805)] (S hdbkg (S hdbkv (sn 10)))
def hdbjq := R10 wdbjq 5805 [[5733,5760],[5724,5796,5877,5913],[0],[5724],[0],[0],[],[0]] [(wdbkc,5724),(wdbkr,5724),(wdbke,5877),(wdbk3,5760)] (S hdbkc (S hdbkr (S hdbke (S hdbk3 (sn 10)))))
def hdbjj := R10 wdbjj 5751 [[5643,5679,5805],[5742],[5436,5886],[5715],[0],[0],[],[0]] [(wdbkm,5715),(wdbkb,5886),(wdbjq,5805)] (S hdbkm (S hdbkb (S hdbjq (sn 10))))
def hdbik := R10 wdbik 5508 [[5661],[5580,5751,5778],[],[5751],[0],[]] [(wdbjj,5751)] (S hdbjj (sn 10))
def hdbn2 := R10 wdbn2 5904 [[5841],[6012],[]] [] (sn 10)
def hdbn6 := R10 wdbn6 5913 [[5886,5949,6012],[],[],[]] [] (sn 10)
def hdbmz := R10 wdbmz 5940 [[5904,6174,6228],[0],[],[5913],[0]] [(wdbn2,5904),(wdbn6,5913)] (S hdbn2 (S hdbn6 (sn 10)))
def hdbm9 := R10 wdbm9 5742 [[5859],[5922],[5940,5976],[0],[]] [(wdbmz,5940)] (S hdbmz (sn 10))
def hdbkx := R10 wdbkx 5742 [[5697],[5904,5985],[],[5742],[0]] [(wdbm9,5742)] (S hdbm9 (sn 10))
def hdbma := R10 wdbma 5814 [[6012],[5895],[]] [] (sn 10)
def hdblf := R10 wdblf 5823 [[5877,5958],[],[5814,5922],[0],[]] [(wdbma,5814)] (S hdbma (sn 10))
def hdbki := R10 wdbki 5904 [[5742,5823],[0],[5697,5724,5823],[],[],[0]] [(wdbkx,5742),(wdblf,5823)] (S hdbkx (S hdblf (sn 10)))
def hdbjs := R10 wdbjs 5886 [[5733,5778],[],[5904],[0]] [(wdbki,5904)] (S hdbki (sn 10))
def hdbja := R10 wdbja 5787 [[5769],[5859,5886,6021],[],[0],[5751],[]] [(wdbjs,5886)] (S hdbjs (sn 10))
def hdbht := R10 wdbht 5796 [[5652],[5607],[5787,5814],[],[5787],[0]] [(wdbja,5787)] (S hdbja (sn 10))
def hdbhg := R10 wdbhg 5724 [[5643,5796],[5868],[5508,5850],[0],[],[0]] [(wdbik,5508),(wdbht,5796)] (S hdbik (S hdbht (sn 10)))
def hdbib := R10 wdbib 5715 [[5562],[5670,5877],[5913],[],[]] [] (sn 10)
def hdbh6 := R10 wdbh6 5859 [[5724,5733],[0],[5742,5895],[],[5715,5724],[0],[]] [(wdbhg,5724),(wdbib,5715)] (S hdbhg (S hdbib (sn 10)))
def hdbmc := R10 wdbmc 5994 [[5715],[5841],[5670],[]] [] (sn 10)
def hdbkz := R10 wdbkz 5535 [[5868],[5697],[5994,6021],[0],[]] [(wdbmc,5994)] (S hdbmc (sn 10))
def hdbjv := R10 wdbjv 5787 [[5724],[5535],[5535],[0]] [(wdbkz,5535)] (S hdbkz (sn 10))
def hdbjl := R10 wdbjl 5697 [[5661,5787,5805,5895],[],[0],[5643],[],[]] [(wdbjv,5787)] (S hdbjv (sn 10))
def hdbj0 := R10 wdbj0 5850 [[5643,5706],[],[5697],[0]] [(wdbjl,5697)] (S hdbjl (sn 10))
def hdbif := R10 wdbif 5706 [[5850],[5535,5733,5850],[5580],[],[],[0]] [(wdbj0,5850)] (S hdbj0 (sn 10))
def hdbhj := R10 wdbhj 5625 [[5544,5688],[5598,5688,5706],[],[],[0],[]] [(wdbif,5706)] (S hdbif (sn 10))
def hdbh8 := R10 wdbh8 5742 [[5562,5625],[5571,5886],[],[],[0]] [(wdbhj,5625)] (S hdbhj (sn 10))
def hdbgq := R10 wdbgq 5481 [[5625,5652,5670,5715],[5634],[0],[0],[5859],[0],[5589,5742],[],[0]] [(wdbh4,5634),(wdbgv,5652),(wdbh6,5859),(wdbh8,5742)] (S hdbh4 (S hdbgv (S hdbh6 (S hdbh8 (sn 10)))))
def hdbft := R10 wdbft 5643 [[5364],[5724],[5427,5859],[5481],[0],[]] [(wdbgq,5481)] (S hdbgq (sn 10))
def hdbfu := R10 wdbfu 5697 [[5589],[5571],[]] [] (sn 10)
def hdbf3 := R10 wdbf3 5319 [[5274],[5409,5652],[0],[5535,5643,5697],[5562,5715],[],[0],[0],[0]] [(wdbfl,5409),(wdbg3,5715),(wdbft,5643),(wdbfu,5697)] (S hdbfl (S hdbg3 (S hdbft (S hdbfu (sn 10)))))
def hdbe7 := R10 wdbe7 5499 [[5355,5472,5481,5517,5706],[],[0],[],[],[5319],[0]] [(wdbep,5472),(wdbf3,5319)] (S hdbep (S hdbf3 (sn 10)))
def hdbdr := R10 wdbdr 5517 [[5499,5562],[0],[5562],[5445],[5427],[]] [(wdbe7,5499)] (S hdbe7 (sn 10))
def hdbdb := R10 wdbdb 5463 [[5445,5517],[5355],[5499],[5211],[],[0]] [(wdbdr,5517)] (S hdbdr (sn 10))
def hdbeb := R10 wdbeb 5472 [[5481],[5499],[]] [] (sn 10)
def hdbcw := R10 wdbcw 5355 [[5463,5481],[0],[5463],[5337,5427,5472],[],[],[0]] [(wdbdb,5463),(wdbeb,5472)] (S hdbdb (S hdbeb (sn 10)))
def hdbcy := R10 wdbcy 5535 [[5355,5571],[],[5373],[]] [] (sn 10)
def hdbc6 := R10 wdbc6 5463 [[5463,5616],[],[5355,5454,5535],[0],[],[0]] [(wdbcw,5355),(wdbcy,5535)] (S hdbcw (S hdbcy (sn 10)))
def hdbdf := R10 wdbdf 5418 [[5454],[5391],[5571],[5625],[]] [] (sn 10)
def hdbbp := R10 wdbbp 5310 [[5472],[5319,5463,5535],[0],[0],[5418],[5535],[5418],[0]] [(wdbc5,5319),(wdbc6,5463),(wdbdf,5418)] (S hdbc5 (S hdbc6 (S hdbdf (sn 10))))
def hdbba := R10 wdbba 5238 [[5337],[5310],[0]] [(wdbbp,5310)] (S hdbbp (sn 10))
def hdbc8 := R10 wdbc8 5265 [[5418],[5319],[]] [] (sn 10)
def hdbd1 := R10 wdbd1 5328 [[5373,5454],[5436],[5508],[],[]] [] (sn 10)
def hdbca := R10 wdbca 5490 [[5427,5436],[5328],[0],[5328,5553],[],[]] [(wdbd1,5328)] (S hdbd1 (sn 10))
def hdbdw := R10 wdbdw 5427 [[5337],[]] [] (sn 10)
def hdbew := R10 wdbew 5517 [[5301],[5454,5562],[],[5508],[]] [] (sn 10)
def hdbdi := R10 wdbdi 5256 [[5427,5508,5553],[0],[5391],[],[5445],[5517],[0]] [(wdbdw,5427),(wdbew,5517)] (S hdbdw (S hdbew (sn 10)))
def hdbdz := R10 wdbdz 5355 [[5418],[5553],[]] [] (sn 10)
def hdbfp := R10 wdbfp 5697 [[5499,5517,5598],[],[],[]] [] (sn 10)
def hdbey := R10 wdbey 5616 [[5598],[5553,5679],[5589,5697],[],[0],[]] [(wdbfp,5697)] (S hdbfp (sn 10))
def hdbd5 := R10 wdbd5 5508 [[5373],[5355,5454],[0],[5373,5490],[5616],[0],[]] [(wdbdz,5355),(wdbey,5616)] (S hdbdz (S hdbey (sn 10)))
def hdbcb := R10 wdbcb 5517 [[5508],[5472,5508],[5256],[0],[0]] [(wdbdi,5256),(wdbd5,5508)] (S hdbdi (S hdbd5 (sn 10)))
def hdbby := R10 wdbby 5220 [[5265,5400,5490,5517],[0],[5229],[],[0],[0]] [(wdbc8,5265),(wdbca,5490),(wdbcb,5517)] (S hdbc8 (S hdbca (S hdbcb (sn 10))))
def hdbj2 := R10 wdbj2 5814 [[5625,5868],[5769],[],[]] [] (sn 10)
def hdbhk := R10 wdbhk 5499 [[5859],[5517],[5517],[5706,5814],[],[0]] [(wdbj2,5814)] (S hdbj2 (sn 10))
def hdbii := R10 wdbii 5634 [[5517],[5535,5814],[],[5733],[]] [] (sn 10)
def hdbhm := R10 wdbhm 5778 [[5553,5679],[5634],[],[5634],[0]] [(wdbii,5634)] (S hdbii (sn 10))
def hdbgz := R10 wdbgz 5580 [[5670],[5661,5778],[],[0]] [(wdbhm,5778)] (S hdbhm (sn 10))
def hdbhb := R10 wdbhb 5535 [[5913],[5607,5733],[],[]] [] (sn 10)
def hdbh0 := R10 wdbh0 5625 [[5535,5580],[0],[5481],[5733],[]] [(wdbhb,5535)] (S hdbhb (sn 10))
def hdbgm := R10 wdbgm 5580 [[5742],[5445,5580,5625,5661],[5589],[5499],[0],[0],[0],[]] [(wdbhk,5499),(wdbgz,5580),(wdbh0,5625)] (S hdbhk (S hdbgz (S hdbh0 (sn 10))))
def hdblh := R10 wdblh 5751 [[5841],[5850],[]] [] (sn 10)
def hdbkk := R10 wdbkk 5724 [[5751],[5751,5832],[0],[]] [(wdblh,5751)] (S hdblh (sn 10))
def hdbjy := R10 wdbjy 5616 [[5796],[5724,5751],[0],[6012],[]] [(wdbkk,5724)] (S hdbkk (sn 10))
def hdbj5 := R10 wdbj5 5643 [[5832],[5616],[5616,5751,5760],[0],[],[]] [(wdbjy,5616)] (S hdbjy (sn 10))
def hdbi6 := R10 wdbi6 5607 [[5589],[5571,5643],[5643],[0],[5598],[]] [(wdbj5,5643)] (S hdbj5 (sn 10))
def hdbh2 := R10 wdbh2 5571 [[5661],[5562,5661],[],[5607,5652],[0],[]] [(wdbi6,5607)] (S hdbi6 (sn 10))
def hdbg7 := R10 wdbg7 5544 [[5490],[5580,5706],[0],[5472],[5571,5652],[0],[]] [(wdbgm,5580),(wdbh2,5571)] (S hdbgm (S hdbh2 (sn 10)))
def hdbg9 := R10 wdbg9 5661 [[5643,5715],[5526],[],[]] [] (sn 10)
def hdbfq := R10 wdbfq 5463 [[5409,5589],[5400,5544],[],[0],[5445,5661],[],[0]] [(wdbg7,5544),(wdbg9,5661)] (S hdbg7 (S hdbg9 (sn 10)))
def hdbek := R10 wdbek 5517 [[5535],[5400,5445],[5571],[5463],[0],[]] [(wdbfq,5463)] (S hdbfq (sn 10))
def hdbd7 := R10 wdbd7 5319 [[5553],[5409,5553],[],[5517],[0]] [(wdbek,5517)] (S hdbek (sn 10))
def hdbcr := R10 wdbcr 5571 [[5319],[5598],[]] [] (sn 10)
def hdbcd := R10 wdbcd 5481 [[5517,5571],[5310,5319],[],[0],[0]] [(wdbd7,5319),(wdbcr,5571)] (S hdbd7 (S hdbcr (sn 10)))
def hdbbk := R10 wdbbk 5112 [[5274],[5220,5319],[0],[5436,5481],[5220],[],[0]] [(wdbby,5220),(wdbcd,5481)] (S hdbby (S hdbcd (sn 10)))
def hdbav := R10 wdbav 5274 [[5265],[5238,5355,5400],[0],[5490],[],[5112],[0]] [(wdbba,5238),(wdbbk,5112)] (S hdbba (S hdbbk (sn 10)))
def hdbe4 := R10 wdbe4 5526 [[5463],[5598],[5409,5769],[],[]] [] (sn 10)
def hdbda := R10 wdbda 5436 [[5292,5427],[],[5463],[5256],[]] [] (sn 10)
def hdbct := R10 wdbct 5472 [[5337,5436],[5220,5391],[],[5508,5526],[],[0],[0]] [(wdbe4,5526),(wdbda,5436)] (S hdbe4 (S hdbda (sn 10)))
def hdbbs := R10 wdbbs 5238 [[5355,5373],[],[5391],[5445,5472],[],[0]] [(wdbct,5472)] (S hdbct (sn 10))
def hdbbd := R10 wdbbd 5184 [[5319],[5184,5238,5337],[],[0],[5355],[]] [(wdbbs,5238)] (S hdbbs (sn 10))
def hdbae := R10 wdbae 5382 [[5283],[5409],[5184],[0]] [(wdbbd,5184)] (S hdbbd (sn 10))
def hdb8y := R10 wdb8y 5229 [[5220],[5130,5229,5382],[5256],[],[5274],[0],[0]] [(wdbav,5274),(wdbae,5382)] (S hdbav (S hdbae (sn 10)))
def hdb6z := R10 wdb6z 5364 [[5130,5265],[5130,5319],[5229],[0],[5238],[],[]] [(wdb8y,5229)] (S hdb8y (sn 10))
def hdb4d := R10 wdb4d 5175 [[5148,5211],[5112],[5202,5364],[],[0],[]] [(wdb6z,5364)] (S hdb6z (sn 10))
def hdb2q := R10 wdb2q 5130 [[5013,5085],[5175,5211],[0],[],[5076],[5481],[]] [(wdb4d,5175)] (S hdb4d (sn 10))
def hdazg := R10 wdazg 5247 [[5022],[5121,5148],[5121],[],[4995,5130],[],[0]] [(wdb2q,5130)] (S hdb2q (sn 10))
def hdaun := R10 wdaun 5175 [[4788],[5022,5112],[5094,5265],[5247],[0],[],[]] [(wdazg,5247)] (S hdazg (sn 10))
def hdazi := R10 wdazi 5193 [[5103,5157],[5049,5076],[5229],[],[],[]] [] (sn 10)
def hdaxa := R10 wdaxa 5049 [[5220],[4995,5193],[5085],[5139,5220],[],[],[0]] [(wdazi,5193)] (S hdazi (sn 10))
def hdat5 := R10 wdat5 4977 [[4959,5175,5355],[],[0],[4977],[5049,5157],[0],[]] [(wdaun,5175),(wdaxa,5049)] (S hdaun (S hdaxa (sn 10)))
def hdauq := R10 wdauq 5004 [[5013,5085],[5148],[5076],[],[5130],[]] [] (sn 10)
def hdarz := R10 wdarz 4995 [[4977,5004],[0],[4932,5004],[5121],[],[0]] [(wdat5,4977),(wdauq,5004)] (S hdat5 (S hdauq (sn 10)))
def hdaqz := R10 wdaqz 4833 [[4842,4950,4995],[5067],[],[0],[0]] [(wdary,4950),(wdarz,4995)] (S hdary (S hdarz (sn 10)))
def hdas0 := R10 wdas0 4995 [[4968,5049],[5004,5040],[],[],[5013],[]] [] (sn 10)
def hdas1 := R10 wdas1 4986 [[5103,5139],[5058],[],[]] [] (sn 10)
def hdap6 := R10 wdap6 4995 [[4986],[4833,4941,5058],[0],[4995],[0],[4986,5121],[0],[4779],[]] [(wdaqz,4833),(wdas0,4995),(wdas1,4986)] (S hdaqz (S hdas0 (S hdas1 (sn 10))))
def hdamb := R10 wdamb 4950 [[4671,4743],[4761,4869],[],[4995],[0],[]] [(wdap6,4995)] (S hdap6 (sn 10))
def hdaq8 := R10 wdaq8 4851 [[4995],[5013],[5013],[5121],[5103],[]] [] (sn 10)
def hdanc := R10 wdanc 4923 [[4941,4995],[4950,5085],[4851,4905],[0],[],[],[]] [(wdaq8,4851)] (S hdaq8 (sn 10))
def hdalc := R10 wdalc 4905 [[4851,4923,4932,4950,5085],[4959],[],[0],[5139],[5094],[0],[0],[4923],[0]] [(wdam9,4923),(wdao5,5094),(wdamb,4950),(wdanc,4923)] (S hdam9 (S hdao5 (S hdamb (S hdanc (sn 10)))))
def hdaia := R10 wdaia 4833 [[4824,4842],[0],[4815,4905],[4905,4914,5031],[0],[],[],[]] [(wdaji,4824),(wdalc,4905)] (S hdaji (S hdalc (sn 10)))
def hdamd := R10 wdamd 4860 [[4923],[5049],[4959],[]] [] (sn 10)
def hdaob := R10 wdaob 4869 [[4896,4950],[],[5022],[]] [] (sn 10)
def hdb4i := R10 wdb4i 5193 [[5301,5319],[],[]] [] (sn 10)
def hdb91 := R10 wdb91 5211 [[5004],[]] [] (sn 10)
def hdbbn := R10 wdbbn 5346 [[5355],[5499],[]] [] (sn 10)
def hdbbo := R10 wdbbo 5364 [[5283],[5607],[]] [] (sn 10)
def hdbb7 := R10 wdbb7 5301 [[5373,5436],[5283,5346,5364],[5544],[],[0],[0],[]] [(wdbbn,5346),(wdbbo,5364)] (S hdbbn (S hdbbo (sn 10)))
def hdb9v := R10 wdb9v 5346 [[5355,5490],[5301,5310],[],[5301],[0],[]] [(wdbb7,5301)] (S hdbb7 (sn 10))
def hdb8d := R10 wdb8d 5355 [[5211,5283,5337,5346],[0],[],[],[5238,5346],[],[0]] [(wdb91,5211),(wdb9v,5346)] (S hdb91 (S hdb9v (sn 10)))
def hdb6d := R10 wdb6d 5220 [[5202],[5382],[5247,5355],[5382],[5292],[],[0]] [(wdb8d,5355)] (S hdb8d (sn 10))
def hdb3o := R10 wdb3o 5166 [[5139,5193,5364],[5103],[],[0],[5148],[5220],[0]] [(wdb4i,5193),(wdb6d,5220)] (S hdb4i (S hdb6d (sn 10)))
def hdb1s := R10 wdb1s 4986 [[4932],[5022,5139,5166],[],[4950],[],[0]] [(wdb3o,5166)] (S hdb3o (sn 10))
def hdazj := R10 wdazj 5076 [[5004,5058],[4986,5166],[0],[],[4986,5103],[],[]] [(wdb1s,4986)] (S hdb1s (sn 10))
def hdb2t := R10 wdb2t 5148 [[5166],[5220,5310],[],[5211],[5418],[]] [] (sn 10)
def hdayf := R10 wdayf 5049 [[5076,5337],[0],[5067,5274],[],[5067],[5148],[0]] [(wdazj,5076),(wdb2t,5148)] (S hdazj (S hdb2t (sn 10)))
def hdaxe := R10 wdaxe 5067 [[5049,5157],[0],[5121],[]] [(wdayf,5049)] (S hdayf (sn 10))
def hdatd := R10 wdatd 4887 [[5031],[5121],[5067,5139],[0],[5184],[5013],[]] [(wdaxe,5067)] (S hdaxe (sn 10))
def hdapd := R10 wdapd 5076 [[4941],[5076],[5067],[4887,5031],[0],[]] [(wdatd,4887)] (S hdatd (sn 10))
def hdatf := R10 wdatf 4995 [[4959,5166],[],[5085],[]] [] (sn 10)
def hdati := R10 wdati 5202 [[4887,4968],[5022],[],[5112],[5220],[]] [] (sn 10)
def hdar7 := R10 wdar7 5004 [[4851,4923],[4995,5067,5076,5202],[0],[],[],[0],[]] [(wdatf,4995),(wdati,5202)] (S hdatf (S hdati (sn 10)))
def hdb9x := R10 wdb9x 5409 [[5382],[5283],[5382],[]] [] (sn 10)
def hdb95 := R10 wdb95 5094 [[5274,5409],[5319],[5247],[],[0]] [(wdb9x,5409)] (S hdb9x (sn 10))
def hdb7r := R10 wdb7r 5274 [[5283,5310],[5094,5328],[0],[5418],[],[]] [(wdb95,5094)] (S hdb95 (sn 10))
def hdb3q := R10 wdb3q 5094 [[4932,5076],[5247],[5256],[5148],[5274],[0],[]] [(wdb7r,5274)] (S hdb7r (sn 10))
def hdb2w := R10 wdb2w 5049 [[5319],[5103,5148],[],[]] [] (sn 10)
def hdb7t := R10 wdb7t 5292 [[5229],[5166],[5238],[]] [] (sn 10)
def hdb5m := R10 wdb5m 5355 [[5103,5400],[],[5220],[5094,5292],[],[0]] [(wdb7t,5292)] (S hdb7t (sn 10))
def hdb2x := R10 wdb2x 5265 [[5139],[4896,5121],[5265,5355],[],[0],[]] [(wdb5m,5355)] (S hdb5m (sn 10))
def hdb1y := R10 wdb1y 5184 [[4878,5049,5265,5373],[5121],[],[0],[0],[]] [(wdb2w,5049),(wdb2x,5265)] (S hdb2w (S hdb2x (sn 10)))
def hdb8h := R10 wdb8h 5193 [[5319],[]] [] (sn 10)
def hdb99 := R10 wdb99 5220 [[5166,5274],[5508],[],[5481],[]] [] (sn 10)
def hdb74 := R10 wdb74 5121 [[5202,5283],[],[5193,5247,5310],[0],[5220,5328],[0],[],[]] [(wdb8h,5193),(wdb99,5220)] (S hdb8h (S hdb99 (sn 10)))
def hdb3v := R10 wdb3v 5040 [[5130],[5112],[5058],[5112,5121,5454],[],[0],[]] [(wdb74,5121)] (S hdb74 (sn 10))
def hdb1z := R10 wdb1z 5337 [[4968,5274],[5193],[],[5040,5130],[0],[]] [(wdb3v,5040)] (S hdb3v (sn 10))
def hdayi := R10 wdayi 5040 [[5175],[5076],[5112,5184,5337],[5175],[5094],[0],[0],[0]] [(wdb3q,5094),(wdb1y,5184),(wdb1z,5337)] (S hdb3q (S hdb1y (S hdb1z (sn 10))))
def hdb32 := R10 wdb32 5085 [[5211,5256],[5058],[],[5211],[5283],[]] [] (sn 10)
def hdb0r := R10 wdb0r 4995 [[5049,5211],[5238],[],[5085],[0]] [(wdb32,5085)] (S hdb32 (sn 10))
def hdb22 := R10 wdb22 5157 [[5247],[5067],[5076],[5274],[]] [] (sn 10)
def hdayk := R10 wdayk 5184 [[5112],[4995,5292,5310],[0],[5157,5328],[0],[],[]] [(wdb0r,4995),(wdb22,5157)] (S hdb0r (S hdb22 (sn 10)))
def hdawa := R10 wdawa 5013 [[5049],[5040,5157,5184],[0],[5202],[5166],[],[0]] [(wdayi,5040),(wdayk,5184)] (S hdayi (S hdayk (sn 10)))
def hdas9 := R10 wdas9 4914 [[5076],[4896],[5013,5067],[0],[]] [(wdawa,5013)] (S hdawa (sn 10))
def hdar8 := R10 wdar8 5085 [[4914,5076],[0],[5094],[5049],[]] [(wdas9,4914)] (S hdas9 (sn 10))
def hdaqc := R10 wdaqc 5022 [[4923,4959,4977,5004,5085],[],[],[5031,5166],[],[],[0],[0]] [(wdar7,5004),(wdar8,5085)] (S hdar7 (S hdar8 (sn 10)))
def hdb4x := R10 wdb4x 5166 [[5094,5292],[5085],[5382],[],[]] [] (sn 10)
def hdb34 := R10 wdb34 4995 [[5130,5211],[5049],[5130],[],[5166,5283],[0],[]] [(wdb4x,5166)] (S hdb4x (sn 10))
def hdazs := R10 wdazs 5157 [[5040],[4995,5148],[4995],[0],[]] [(wdb34,4995)] (S hdb34 (sn 10))
def hdaxi := R10 wdaxi 4995 [[5121],[5058,5121,5157],[],[5211],[],[0]] [(wdazs,5157)] (S hdazs (sn 10))
def hdav4 := R10 wdav4 5031 [[5076,5139],[4995,5067],[0],[5130],[],[]] [(wdaxi,4995)] (S hdaxi (sn 10))
def hdaqd := R10 wdaqd 4860 [[4968],[5121],[5175],[5022,5031,5058],[],[0],[]] [(wdav4,5031)] (S hdav4 (sn 10))
def hdaoe := R10 wdaoe 5067 [[4878,5058],[4860,4887],[0],[],[5040],[]] [(wdaqd,4860)] (S hdaqd (sn 10))
def hdame := R10 wdame 4941 [[4995],[4869,4977,5022,5067],[0],[4995,5076],[],[0],[4968],[5022],[0],[0]] [(wdaob,4869),(wdapd,5076),(wdaqc,5022),(wdaoe,5067)] (S hdaob (S hdapd (S hdaqc (S hdaoe (sn 10)))))
def hdatm := R10 wdatm 4851 [[5058],[5067,5238],[],[]] [] (sn 10)
def hdaqg := R10 wdaqg 5031 [[4914],[5058],[4851,5013],[0],[5040],[5103],[]] [(wdatm,4851)] (S hdatm (sn 10))
def hdalf := R10 wdalf 4797 [[4860,4941,4968],[0],[0],[5031],[4977],[4896],[5031],[0]] [(wdamd,4860),(wdame,4941),(wdaqg,5031)] (S hdamd (S hdame (S hdaqg (sn 10))))
def hdaqh := R10 wdaqh 5022 [[4887],[4923],[4941,4995],[],[4914],[]] [] (sn 10)
def hdang := R10 wdang 4941 [[5076],[4752],[5022],[0]] [(wdaqh,5022)] (S hdaqh (sn 10))
def hdatq := R10 wdatq 4914 [[5013],[5049],[4896],[5211],[]] [] (sn 10)
def hdasf := R10 wdasf 4923 [[4950,5076],[],[4995],[]] [] (sn 10)
def hdapj := R10 wdapj 4896 [[5067],[4851],[4887,4923],[4914,5058],[0],[],[0]] [(wdatq,4914),(wdasf,4923)] (S hdatq (S hdasf (sn 10)))
def hdamh := R10 wdamh 4860 [[4806,4878,4941],[],[],[4860],[5085],[]] [] (sn 10)
def hdalh := R10 wdalh 4869 [[4797,4860],[4941,5013],[0],[4806],[4896,4923],[0],[],[0]] [(wdang,4941),(wdapj,4896),(wdamh,4860)] (S hdang (S hdapj (S hdamh (sn 10))))
def hdaqj := R10 wdaqj 4977 [[4986],[5157],[5004],[]] [] (sn 10)
def hdaoj := R10 wdaoj 4797 [[4968],[4977,5175],[0],[4923],[5013],[]] [(wdaqj,4977)] (S hdaqj (sn 10))
def hdarf := R10 wdarf 4932 [[5265],[4950,5112],[],[5022],[]] [] (sn 10)
def hdarh := R10 wdarh 4887 [[5076,5247],[4959],[],[5112],[]] [] (sn 10)
def hdaqm := R10 wdaqm 5067 [[4887,5004],[0],[5139],[5148],[]] [(wdarh,4887)] (S hdarh (sn 10))
def hdanl := R10 wdanl 4860 [[4797,5103],[0],[4878,4995],[4860,5067],[4932,4977],[0],[],[0],[]] [(wdaoj,4797),(wdarf,4932),(wdaqm,5067)] (S hdaoj (S hdarf (S hdaqm (sn 10))))
def hdaom := R10 wdaom 5004 [[4725],[4977],[5121],[]] [] (sn 10)
def hdamk := R10 wdamk 5049 [[4860,5004],[0],[4743,5004],[4923],[],[0]] [(wdanl,4860),(wdaom,5004)] (S hdanl (S hdaom (sn 10)))
def hdakj := R10 wdakj 4806 [[4797,4833,4869,4986],[0],[],[0],[4923,4941,5049],[],[],[0]] [(wdalf,4797),(wdalh,4869),(wdamk,5049)] (S hdalf (S hdalh (S hdamk (sn 10))))
def hdalj := R10 wdalj 4788 [[4770,4932,4941],[],[],[4941],[]] [] (sn 10)
def hdaha := R10 wdaha 4815 [[4689],[4734],[4806,4905],[0],[4788,4887],[0],[]] [(wdakj,4806),(wdalj,4788)] (S hdakj (S hdalj (sn 10)))
def hdakl := R10 wdakl 4779 [[4815,4851],[],[4941,4977],[],[4932],[]] [] (sn 10)
def hdahb := R10 wdahb 4833 [[4734,4752,4860],[],[4842],[4779],[0],[4815],[]] [(wdakl,4779)] (S hdakl (sn 10))
def hdagh := R10 wdagh 5022 [[4779,4815,4833,4941],[4833,4851],[0],[4716,4833],[],[],[0],[0],[]] [(wdaia,4833),(wdaha,4815),(wdahb,4833)] (S hdaia (S hdaha (S hdahb (sn 10))))
def hdaef := R10 wdaef 4752 [[4761,4878],[0],[4788],[4752,4761],[5022],[0],[]] [(wdaer,4761),(wdagh,5022)] (S hdaer (S hdagh (sn 10)))
def hdaeh := R10 wdaeh 4860 [[4644],[4914],[4788],[]] [] (sn 10)
def hdaej := R10 wdaej 4896 [[4752,4770],[4977],[],[]] [] (sn 10)
def hdae9 := R10 wdae9 4716 [[4752,4761,4860,4887,4896],[0],[4644,4815],[],[],[0],[4617,4743],[],[],[0]] [(wdaef,4752),(wdaeh,4860),(wdaej,4896)] (S hdaef (S hdaeh (S hdaej (sn 10))))
def hdahd := R10 wdahd 4905 [[4815,4824,4833,4923],[],[4770],[],[],[]] [] (sn 10)
def hdaf0 := R10 wdaf0 4734 [[4761,4779,4806],[],[],[4752],[4824],[4905,4914],[0],[]] [(wdahd,4905)] (S hdahd (sn 10))
def hdafy := R10 wdafy 4824 [[4977],[4797,4815],[],[4725],[]] [] (sn 10)
def hdau1 := R10 wdau1 5067 [[4842,4986,5049],[],[],[]] [] (sn 10)
def hdau3 := R10 wdau3 5139 [[4851],[5121,5184],[],[]] [] (sn 10)
def hdark := R10 wdark 4977 [[5067],[4923,5067,5112,5139,5175],[],[0],[4887],[],[0],[]] [(wdau1,5067),(wdau3,5139)] (S hdau1 (S hdau3 (sn 10)))
def hdapr := R10 wdapr 4968 [[4968,5022],[],[4977,5085],[0],[5121],[]] [(wdark,4977)] (S hdark (sn 10))
def hdaqq := R10 wdaqq 5031 [[5004],[4734,4770,5166],[4959],[],[],[]] [] (sn 10)
def hdamr := R10 wdamr 4860 [[4923],[4959,5022],[4968,5004],[0],[],[4941],[5031],[0]] [(wdapr,4968),(wdaqq,5031)] (S hdapr (S hdaqq (sn 10)))
def hdajr := R10 wdajr 4878 [[4689],[4797,4986],[4761],[],[4860],[0]] [(wdamr,4860)] (S hdamr (sn 10))
def hdail := R10 wdail 4779 [[4833,4878],[4860,5022,5049],[],[],[],[0]] [(wdajr,4878)] (S hdajr (sn 10))
def hdag0 := R10 wdag0 4842 [[4734,4743,4860],[],[],[4896],[4779,4941],[0],[]] [(wdail,4779)] (S hdail (sn 10))
def hdaf1 := R10 wdaf1 4815 [[4473,4797],[4797,4824],[],[0],[4761,4842],[4689],[4923],[],[0]] [(wdafy,4824),(wdag0,4842)] (S hdafy (S hdag0 (sn 10)))
def hdapu := R10 wdapu 4842 [[4860],[4923,4968],[5148],[],[]] [] (sn 10)
def hdaqs := R10 wdaqs 4986 [[5130],[4950],[4950],[5031],[]] [] (sn 10)
def hdb0x := R10 wdb0x 5058 [[5085,5238],[],[4995,5184],[],[]] [] (sn 10)
def hdawk := R10 wdawk 5085 [[5130,5157],[],[5166],[5094],[4941,5058],[],[0]] [(wdb0x,5058)] (S hdb0x (sn 10))
def hdawl := R10 wdawl 5157 [[4941],[4851,5040],[],[5238],[5112],[]] [] (sn 10)
def hdau7 := R10 wdau7 4905 [[4923,4986],[5085,5157],[0],[0],[4977],[5112],[5022],[]] [(wdawk,5085),(wdawl,5157)] (S hdawk (S hdawl (sn 10)))
def hdaop := R10 wdaop 4860 [[4842,4968],[0],[4986,5022],[0],[4851,5139],[],[5094],[4905],[0]] [(wdapu,4842),(wdaqs,4986),(wdau7,4905)] (S hdapu (S hdaqs (S hdau7 (sn 10))))
def hdanr := R10 wdanr 5184 [[5004],[4977],[4887],[]] [] (sn 10)
def hdakq := R10 wdakq 4842 [[4644],[4869,4887],[5112,5184],[4860,4950],[0],[],[0],[]] [(wdaop,4860),(wdanr,5184)] (S hdaop (S hdanr (sn 10)))
def hdajt := R10 wdajt 5076 [[4815,4941],[4869],[],[]] [] (sn 10)
def hdain := R10 wdain 4806 [[4833,5076],[4842,4977],[0],[5004],[],[0]] [(wdakq,4842),(wdajt,5076)] (S hdakq (S hdajt (sn 10)))
def hdalt := R10 wdalt 4923 [[4815],[4959],[4986],[5058],[]] [] (sn 10)
def hdaip := R10 wdaip 4914 [[4941],[4752,4788],[4815,4923],[],[0],[]] [(wdalt,4923)] (S hdalt (sn 10))
def hdago := R10 wdago 4923 [[4887,4959],[4806,4842,4914],[0],[4734],[],[0],[4797],[]] [(wdain,4806),(wdaip,4914)] (S hdain (S hdaip (sn 10)))
def hdaf2 := R10 wdaf2 4860 [[4842],[4707,4806,4824],[4923],[0],[],[4869],[4644],[]] [(wdago,4923)] (S hdago (sn 10))
def hdahm := R10 wdahm 4716 [[4671,4752,4842],[],[4779,4878],[],[],[]] [] (sn 10)
def hdaho := R10 wdaho 4797 [[4788],[4869],[4896],[]] [] (sn 10)
def hdaxp := R10 wdaxp 5049 [[5076,5220],[],[4977],[5085],[]] [] (sn 10)
def hdaxr := R10 wdaxr 5157 [[5175],[4941,5184],[],[5121],[5067],[]] [] (sn 10)
def hdau8 := R10 wdau8 4977 [[4950],[5193],[5049,5103,5157],[0],[5076],[],[0]] [(wdaxp,5049),(wdaxr,5157)] (S hdaxp (S hdaxr (sn 10)))
def hdars := R10 wdars 4797 [[5103,5193],[4977,5139],[0],[5184],[],[5049],[]] [(wdau8,4977)] (S hdau8 (sn 10))
def hdb29 := R10 wdb29 5031 [[5121],[5382],[5220],[]] [] (sn 10)
def hdb7w := R10 wdb7w 5229 [[5175],[5346],[]] [] (sn 10)
def hdb8n := R10 wdb8n 5454 [[5085,5247,5382],[],[5256],[],[]] [] (sn 10)
def hdb6k := R10 wdb6k 5184 [[5184,5202],[],[5229,5364],[0],[5247,5364,5454],[],[],[0]] [(wdb7w,5229),(wdb8n,5454)] (S hdb7w (S hdb8n (sn 10)))
def hdb7z := R10 wdb7z 5310 [[5247],[5220],[5265],[]] [] (sn 10)
def hdb5u := R10 wdb5u 5175 [[5130],[5247],[5175,5310],[5364],[],[0]] [(wdb7z,5310)] (S hdb7z (sn 10))
def hdbal := R10 wdbal 5175 [[5310],[5364],[5202,5481],[],[]] [] (sn 10)
def hdb9g := R10 wdb9g 5229 [[5418],[5175,5409],[0],[]] [(wdbal,5175)] (S hdbal (sn 10))
def hdbao := R10 wdbao 5238 [[5301,5400],[],[]] [] (sn 10)
def hdb9j := R10 wdb9j 5292 [[5184,5220],[],[5220,5238,5337],[],[0],[]] [(wdbao,5238)] (S hdbao (sn 10))
def hdb8r := R10 wdb8r 5319 [[5346],[5346],[5247],[5409],[]] [] (sn 10)
def hdb6m := R10 wdb6m 5274 [[5328],[5292],[5283,5319],[5229,5265,5274,5292],[0],[],[],[0],[0]] [(wdb9g,5229),(wdb9j,5292),(wdb8r,5319)] (S hdb9g (S hdb9j (S hdb8r (sn 10))))
def hdb38 := R10 wdb38 5085 [[4995],[5148],[5103,5175,5184],[5184],[0],[0],[5274],[0]] [(wdb6k,5184),(wdb5u,5175),(wdb6m,5274)] (S hdb6k (S hdb5u (S hdb6m (sn 10))))
def hdazy := R10 wdazy 5004 [[5013,5139],[],[5031,5427],[0],[5085,5166],[0],[5310],[]] [(wdb29,5031),(wdb38,5085)] (S hdb29 (S hdb38 (sn 10)))
def hdaxs := R10 wdaxs 4833 [[5076,5211,5220],[],[5004],[0],[5175],[]] [(wdazy,5004)] (S hdazy (sn 10))
def hdb5y := R10 wdb5y 5409 [[5211,5364],[5184],[5121],[],[]] [] (sn 10)
def hdb45 := R10 wdb45 5121 [[5112,5184],[5130,5148,5409],[5130],[],[],[0],[]] [(wdb5y,5409)] (S hdb5y (sn 10))
def hdb02 := R10 wdb02 5211 [[5013],[5094],[5283],[5121],[0]] [(wdb45,5121)] (S hdb45 (sn 10))
def hdb47 := R10 wdb47 5157 [[5238,5247],[5292],[],[5238],[5211],[]] [] (sn 10)
def hdb2c := R10 wdb2c 5004 [[5256,5292],[5058],[],[5157],[0]] [(wdb47,5157)] (S hdb47 (sn 10))
def hdb04 := R10 wdb04 5121 [[5103,5139],[],[5004,5193],[0],[5121],[]] [(wdb2c,5004)] (S hdb2c (sn 10))
def hdaz1 := R10 wdaz1 5265 [[5112,5121,5130],[5076,5130],[],[],[0],[5193],[]] [(wdb04,5121)] (S hdb04 (sn 10))
def hdawr := R10 wdawr 5247 [[4950],[5166,5265],[4986,5139,5211],[5202],[],[],[0],[0]] [(wdb02,5211),(wdaz1,5265)] (S hdb02 (S hdaz1 (sn 10)))
def hdavm := R10 wdavm 5130 [[4968,5022,5076,5247],[],[4833,5058],[0],[5175],[],[],[0]] [(wdaxs,4833),(wdawr,5247)] (S hdaxs (S hdawr (sn 10)))
def hdauc := R10 wdauc 4932 [[4896,4977,4995],[5076],[],[],[5013],[]] [] (sn 10)
def hdawu := R10 wdawu 4986 [[5067],[5040,5229],[],[5184],[5049],[]] [] (sn 10)
def hdb07 := R10 wdb07 5022 [[5103,5166],[],[5229],[]] [] (sn 10)
def hdaz4 := R10 wdaz4 5121 [[5022,5229],[0],[5238],[5076],[]] [(wdb07,5022)] (S hdb07 (sn 10))
def hdb0a := R10 wdb0a 5175 [[5004],[5148,5157,5202,5220],[],[],[],[]] [] (sn 10)
def hdaxx := R10 wdaxx 5211 [[5121,5184,5265],[0],[],[5031,5175],[5112],[],[0]] [(wdaz4,5121),(wdb0a,5175)] (S hdaz4 (S hdb0a (sn 10)))
def hdavq := R10 wdavq 5193 [[4986,5094,5103],[0],[5049,5211,5229],[],[0],[4977],[],[]] [(wdawu,4986),(wdaxx,5211)] (S hdawu (S hdaxx (sn 10)))
def hdaru := R10 wdaru 5067 [[4896,4959,5049],[],[4941],[5130],[0],[4932,4986],[0],[5193],[0]] [(wdavm,5130),(wdauc,4932),(wdavq,5193)] (S hdavm (S hdauc (S hdavq (sn 10))))
def hdaou := R10 wdaou 4959 [[5166],[5157],[4797,4959,5067],[0],[5049],[],[0]] [(wdars,4797),(wdaru,5067)] (S hdars (S hdaru (sn 10)))
def hdamw := R10 wdamw 4959 [[5004,5121],[4959],[],[4959,4977],[0],[4932],[]] [(wdaou,4959)] (S hdaou (sn 10))
def hdakx := R10 wdakx 5085 [[4824,4959],[4815,4959,5013],[5013],[],[0],[],[]] [(wdamw,4959)] (S hdamw (sn 10))
def hdags := R10 wdags 4896 [[4842],[4878,4995],[4905],[5085],[0],[4968],[]] [(wdakx,5085)] (S hdakx (sn 10))
def hdag5 := R10 wdag5 4752 [[4716,4896],[4797,4878],[0],[4698,4923],[],[4842],[],[0]] [(wdaho,4797),(wdags,4896)] (S hdaho (S hdags (sn 10)))
def hdaj0 := R10 wdaj0 4779 [[4887,4941],[4932],[4851,4860],[],[],[]] [] (sn 10)
def hdagu := R10 wdagu 4797 [[4860],[4779,4932],[0],[4842,4932],[],[]] [(wdaj0,4779)] (S hdaj0 (sn 10))
def hdafl := R10 wdafl 4824 [[4752,4887],[0],[4734,4797],[4644],[4914],[],[0]] [(wdag5,4752),(wdagu,4797)] (S hdag5 (S hdagu (sn 10)))
def hdael := R10 wdael 4761 [[4860],[4734,4761,4824],[4842],[4860],[4716,4914],[0],[],[],[0]] [(wdahm,4716),(wdafl,4824)] (S hdahm (S hdafl (sn 10)))
def hdag7 := R10 wdag7 4752 [[4734,4815],[4833],[4842],[],[4752],[]] [] (sn 10)
def hdaea := R10 wdaea 4653 [[4743,4761,4833,4851],[4734,4815,4860],[0],[0],[0],[0],[4779],[4860],[4752],[0],[]] [(wdaf0,4734),(wdaf1,4815),(wdaf2,4860),(wdael,4761),(wdag7,4752)] (S hdaf0 (S hdaf1 (S hdaf2 (S hdael (S hdag7 (sn 10))))))
def hdadn := R10 wdadn 4671 [[4680,4824],[],[4653,4905],[0],[]] [(wdaea,4653)] (S hdaea (sn 10))
def hdado := R10 wdado 4743 [[4545,4698,4842],[],[],[]] [] (sn 10)
def hdadd := R10 wdadd 4860 [[4518,4527],[4518,4698],[],[],[]] [] (sn 10)
def hdacf := R10 wdacf 4608 [[4644],[4644,4716,4860],[0],[4518,4671,4743,4806],[4743],[4716],[0],[0],[0],[],[0]] [(wdadb,4644),(wdae9,4716),(wdadn,4671),(wdado,4743),(wdadd,4860)] (S hdadb (S hdae9 (S hdadn (S hdado (S hdadd (sn 10))))))
def hdabf := R10 wdabf 4536 [[4761],[4608,4806],[0],[4599],[]] [(wdacf,4608)] (S hdacf (sn 10))
def hdabg := R10 wdabg 4563 [[4536],[4437,4554],[],[4590],[]] [] (sn 10)
def hdac0 := R10 wdac0 4680 [[4779],[4752,4797],[],[4608],[]] [] (sn 10)
def hdac2 := R10 wdac2 4761 [[4545,4671],[],[4554],[]] [] (sn 10)
def hdabh := R10 wdabh 4617 [[4545,4680,4752,4761],[4698],[],[0],[],[0]] [(wdac0,4680),(wdac2,4761)] (S hdac0 (S hdac2 (sn 10)))
def hdab1 := R10 wdab1 4617 [[4500,4536,4563,4617],[4518,4536,4869],[0],[4518],[4734],[0],[0],[0],[0],[0]] [(wdabu,4518),(wdacw,4734),(wdabw,4869),(wdabf,4536),(wdabg,4563),(wdabh,4617)] (S hdabu (S hdacw (S hdabw (S hdabf (S hdabg (S hdabh (sn 10)))))))
def hdaaj := R10 wdaaj 4581 [[4761,4806],[4563,4617,4770],[4473,4599],[0],[4653],[],[0],[],[]] [(wdabc,4473),(wdab1,4617)] (S hdabc (S hdab1 (sn 10)))
def hda95 := R10 wda95 4581 [[4293,4491,4536,4608],[0],[4608],[],[4671,4743],[4581],[0],[],[]] [(wda9m,4293),(wdaaj,4581)] (S hda9m (S hdaaj (sn 10)))
def hda89 := R10 wda89 4410 [[4527,4590],[4482,4581],[],[0],[4590],[4455],[]] [(wda95,4581)] (S hda95 (sn 10))
def hda74 := R10 wda74 4572 [[4446,4464,4473],[4455],[4410,4554],[0],[],[4527],[],[]] [(wda89,4410)] (S hda89 (sn 10))
def hda4r := R10 wda4r 4266 [[4311],[4446],[4347,4446],[4374],[],[4491],[4338],[4572],[0]] [(wda74,4572)] (S hda74 (sn 10))
def hda1j := R10 wda1j 4257 [[4185],[4293],[4203],[4302,4356,4437],[],[4374],[4266],[0],[]] [(wda4r,4266)] (S hda4r (sn 10))
def hd9ya := R10 wd9ya 4293 [[3996,4104,4293,4320],[4338],[],[4248],[4122],[4257],[0],[],[]] [(wda1j,4257)] (S hda1j (sn 10))
def hd9t4 := R10 wd9t4 4131 [[4113],[3942,4248],[4104],[],[3996],[4293],[0]] [(wd9ya,4293)] (S hd9ya (sn 10))
def hd9px := R10 wd9px 4041 [[4140],[3933,4158],[4041],[],[4131,4194],[0],[4194],[4068,4194],[],[]] [(wd9t4,4131)] (S hd9t4 (sn 10))
def hd9my := R10 wd9my 4086 [[3996],[3996,4005],[4041],[0],[4113],[4086],[]] [(wd9px,4041)] (S hd9px (sn 10))
def hd9jn := R10 wd9jn 3987 [[3834],[3960],[4059,4086],[3915,4122],[0],[3987,4005,4212],[4122],[],[0],[],[0]] [(wd9ns,3915),(wd9os,4005),(wd9my,4086)] (S hd9ns (S hd9os (S hd9my (sn 10))))
def hd9ih := R10 wd9ih 3960 [[3861,3987,4095],[],[0],[3960,4113],[4023],[4032],[3969],[],[3969],[]] [(wd9jn,3987)] (S hd9jn (sn 10))
def hd9ku := R10 wd9ku 3915 [[4086],[4032],[3978,3987,4086],[4104],[],[],[4194],[]] [] (sn 10)
def hd9hb := R10 wd9hb 3942 [[3969],[3834,3924],[],[3915,3987,4077],[0],[3978],[4095],[],[4023],[]] [(wd9ku,3915)] (S hd9ku (sn 10))
def hd9g4 := R10 wd9g4 4095 [[3942,3951],[0],[3960],[4158],[3978,4122],[],[4014,4167],[],[]] [(wd9hb,3942)] (S hd9hb (sn 10))
def hd9bf := R10 wd9bf 3924 [[3798,3933],[4005,4014],[3897],[],[3924],[4050,4095],[3825],[3960],[0],[0],[]] [(wd9ih,3960),(wd9g4,4095)] (S hd9ih (S hd9g4 (sn 10)))
def hd96z := R10 wd96z 3870 [[4023],[3834],[3924,3969,3978,4005],[0],[],[3843],[3915],[],[]] [(wd9bf,3924)] (S hd9bf (sn 10))
def hd93v := R10 wd93v 3708 [[3897],[3762,3870],[4041],[3834,3924],[],[],[0]] [(wd96z,3870)] (S hd96z (sn 10))
def hd8x3 := R10 wd8x3 3726 [[3771],[3906],[3897],[3699,3708],[3870,3879,3942],[],[],[3789],[3861,3996],[],[0],[0]] [(wd98j,3996),(wd93v,3708)] (S hd98j (S hd93v (sn 10)))
def hd8rk := R10 wd8rk 3771 [[3699,3816],[3663],[0],[3654],[3690,3780,3897],[0],[3699,3717,3726],[],[],[0],[]] [(wd8ug,3663),(wd8vn,3690),(wd8x3,3726)] (S hd8ug (S hd8vn (S hd8x3 (sn 10))))
def hd8ni := R10 wd8ni 3528 [[3735,3843],[3510,3654],[3546,3717],[],[],[0],[3717],[3735,3771],[3708],[3942],[],[0]] [(wd8q8,3654),(wd8rk,3771)] (S hd8q8 (S hd8rk (sn 10)))
def hd8gu := R10 wd8gu 3681 [[3753],[3537],[3627,3744,3780],[3537,3555],[3618],[],[],[],[]] [] (sn 10)
def hd8ee := R10 wd8ee 3753 [[3654],[3636],[3654],[3573],[3555,3681],[3690],[3636],[],[]] [] (sn 10)
def hd8bu := R10 wd8bu 3438 [[3564,3681,3753],[3582],[3645],[3582,3798],[0],[3618],[],[3582,3681],[3654],[3546,3663],[3528],[0],[],[0],[0]] [(wd8li,3582),(wd8ni,3528),(wd8gu,3681),(wd8ee,3753)] (S hd8li (S hd8ni (S hd8gu (S hd8ee (sn 10)))))
def hd858 := R10 wd858 3510 [[3474,3528,3609],[],[3420,3690],[3753],[],[],[3537,3663,3708],[],[],[3438],[0]] [(wd8bu,3438)] (S hd8bu (sn 10))
def hd8bv := R10 wd8bv 3492 [[3600,3627],[],[3519,3555],[3537],[],[]] [] (sn 10)
def hd9g7 := R10 wd9g7 4050 [[3870,3879],[4032],[4077,4113,4131],[],[4032],[4068],[],[],[]] [] (sn 10)
def hd9cm := R10 wd9cm 3852 [[3762],[3681,4014],[3789],[3654,3906],[],[],[3960,4050],[4131],[],[0]] [(wd9g7,4050)] (S hd9g7 (sn 10))
def hd9g8 := R10 wd9g8 3978 [[3942,3960],[3987,4185],[4086],[],[4077],[],[4095],[3942],[]] [] (sn 10)
def hd9bl := R10 wd9bl 3969 [[3852,3897],[0],[3825,3834,3924],[],[3753],[3978],[0],[3978],[]] [(wd9cm,3852),(wd9g8,3978)] (S hd9cm (S hd9g8 (sn 10)))
def hd971 := R10 wd971 3744 [[3834],[3762],[3762,3843,3969],[3879],[],[],[0]] [(wd9bl,3969)] (S hd9bl (sn 10))
def hd922 := R10 wd922 3915 [[3888],[3699,3879],[],[3744,3753,3915],[0],[3798,3996,4005],[],[],[3879],[],[]] [(wd971,3744)] (S hd971 (sn 10))
def hd8yp := R10 wd8yp 3708 [[3735],[3744,3798,3915],[3888],[3879],[3816],[3600],[3933],[],[],[0]] [(wd922,3915)] (S hd922 (sn 10))
def hd8yr := R10 wd8yr 3852 [[3618],[3798,3906,3915],[3897],[3771],[],[3726,4005],[],[],[3825],[]] [] (sn 10)
def hd8x6 := R10 wd8x6 3807 [[3852,3906],[0],[3924],[3798,3969],[],[3843],[3933],[3708],[3852],[3861],[]] [(wd8yr,3852)] (S hd8yr (sn 10))
def hd8ro := R10 wd8ro 3672 [[3933],[3861],[3663,3753,3780,3807],[3780,3789],[],[3708,3897],[0],[],[],[3807],[0],[]] [(wd8yp,3708),(wd8x6,3807)] (S hd8yp (S hd8x6 (sn 10)))
def hd8p7 := R10 wd8p7 3681 [[3654,3690,3825],[3699],[],[3573,3672],[3609],[],[0],[]] [(wd8ro,3672)] (S hd8ro (sn 10))
def hd8yv := R10 wd8yv 3789 [[3672,3978],[3825],[],[3843],[3771],[3789],[3690],[]] [] (sn 10)
def hd9m7 := R10 wd9m7 4095 [[3915],[4032,4041,4176],[],[],[4176],[4212],[]] [] (sn 10)
def hd9jy := R10 wd9jy 3888 [[3969,4032,4068],[],[3996,4095],[4059],[4014],[3969],[],[0],[]] [(wd9m7,4095)] (S hd9m7 (sn 10))
def hd9hm := R10 wd9hm 4086 [[3906,3960],[],[3888,3924],[0],[4041],[4122],[]] [(wd9jy,3888)] (S hd9jy (sn 10))
def hd9f0 := R10 wd9f0 3969 [[3969,3996],[3969,3978,4086],[],[4005],[],[0],[]] [(wd9hm,4086)] (S hd9hm (sn 10))
def hd9gb := R10 wd9gb 3870 [[3924],[4032],[3924,3987],[3852,4050],[],[4023],[4086],[],[]] [] (sn 10)
def hd9l9 := R10 wd9l9 4158 [[4023,4032],[4014],[4041],[],[4104],[]] [] (sn 10)
def hd9k3 := R10 wd9k3 3798 [[3906,4059,4158],[3951,4005,4032],[3969,4140],[],[],[],[],[],[0]] [(wd9l9,4158)] (S hd9l9 (sn 10))
def hd9k4 := R10 wd9k4 3978 [[3987,4149],[3960,3987],[4194],[],[],[]] [] (sn 10)
def hd9it := R10 wd9it 4032 [[3798,3978,3987,4158],[0],[0],[3924],[3969],[],[4104],[]] [(wd9k3,3798),(wd9k4,3978)] (S hd9k3 (S hd9k4 (sn 10)))
def hd9gc := R10 wd9gc 3879 [[3753,3996],[3933],[4041],[4041],[],[4032,4086,4122],[0],[3897],[],[]] [(wd9it,4032)] (S hd9it (sn 10))
def hd9bm := R10 wd9bm 3915 [[3861],[3906],[3969,4014],[0],[3870,3879,4086],[0],[0],[3852,3996],[],[4005],[]] [(wd9f0,3969),(wd9gb,3870),(wd9gc,3879)] (S hd9f0 (S hd9gb (S hd9gc (sn 10))))
def hd95n := R10 wd95n 3816 [[3798,3834],[3897],[],[3780,3852,3888],[],[],[3726,3915],[3915,3996],[0],[],[]] [(wd9bm,3915)] (S hd9bm (sn 10))
def hd95r := R10 wd95r 3915 [[3915],[3852],[]] [] (sn 10)
def hd92b := R10 wd92b 3798 [[3744],[3744,3789,3834,3915],[3888],[3771],[],[],[3852],[3861],[],[0]] [(wd95r,3915)] (S hd95r (sn 10))
def hd8yw := R10 wd8yw 3735 [[3672,3735],[3870],[3861],[3816],[0],[3798,3816],[0],[3771],[3933],[3915],[3789],[]] [(wd95n,3816),(wd92b,3798)] (S hd95n (S hd92b (sn 10)))
def hd9hs := R10 wd9hs 3906 [[3996,4122],[4131],[],[3996],[]] [] (sn 10)
def hd9ds := R10 wd9ds 3924 [[3924,3969,3987],[],[4005],[3906,4122],[0],[3915,3933],[],[4068],[],[]] [(wd9hs,3906)] (S hd9hs (sn 10))
def hd9f5 := R10 wd9f5 3987 [[4032,4068,4185],[],[3924],[],[]] [] (sn 10)
def hd9bp := R10 wd9bp 3996 [[3924,3951],[3924],[0],[4032],[3987,4050],[0],[4005,4068],[],[4032],[]] [(wd9ds,3924),(wd9f5,3987)] (S hd9ds (S hd9f5 (sn 10)))
def hd948 := R10 wd948 3816 [[3789],[3780,3852,4032],[3789],[3969],[3897,3996],[3807],[],[0],[],[]] [(wd9bp,3996)] (S hd9bp (sn 10))
def hd8x8 := R10 wd8x8 3825 [[3735,3807,3888],[0],[],[3798],[3789,3807],[3780,3816],[3960],[3933],[],[0],[]] [(wd8yw,3735),(wd948,3816)] (S hd8yw (S hd948 (sn 10)))
def hd8vu := R10 wd8vu 3726 [[3744,3825,3843,3942],[3717,3726,3789],[],[],[0],[0],[3699,3744,3753],[],[],[],[3798],[]] [(wd8yv,3789),(wd8x8,3825)] (S hd8yv (S hd8x8 (sn 10)))
def hd8z4 := R10 wd8z4 3753 [[3708,3807],[],[3789,3870],[3834],[3816],[3771],[],[3807],[]] [] (sn 10)
def hd8vw := R10 wd8vw 3933 [[3708,3816],[3852],[3735],[3807],[3915],[3915],[],[3753,3996],[0],[]] [(wd8z4,3753)] (S hd8z4 (sn 10))
def hd9dv := R10 wd9dv 3897 [[4095],[4050],[3906],[4059],[3879,4131],[4140],[],[4032],[]] [] (sn 10)
def hd992 := R10 wd992 3879 [[3951],[3978],[3987],[3870,3897],[3852,3933],[],[3897],[],[0]] [(wd9dv,3897)] (S hd9dv (sn 10))
def hd97i := R10 wd97i 3969 [[3744,3879],[3825,3987],[3861,3933],[3933],[],[],[],[3888],[]] [] (sn 10)
def hd90r := R10 wd90r 3825 [[3771],[3879],[3834,3861],[3600,3969],[3735,3879],[],[0],[0],[]] [(wd992,3879),(wd97i,3969)] (S hd992 (S hd97i (sn 10)))
def hd90s := R10 wd90s 3906 [[3726,3771,3798],[],[3780],[3771,3843],[],[3852],[],[3951],[]] [] (sn 10)
def hd8vz := R10 wd8vz 3744 [[3771,3843],[3834],[3852],[],[3672],[3762,3825,3906],[3897],[3780],[],[0],[0]] [(wd90r,3825),(wd90s,3906)] (S hd90r (S hd90s (sn 10)))
def hd8z9 := R10 wd8z9 3843 [[3843],[3951],[3654],[3636,3924],[],[]] [] (sn 10)
def hd8xi := R10 wd8xi 3708 [[3699,3843],[3852],[3771,3951],[3771],[],[],[0]] [(wd8z9,3843)] (S hd8z9 (sn 10))
def hd963 := R10 wd963 3852 [[3852,3897,3978],[3924],[],[3753],[],[3996,4041],[],[3834],[4041],[]] [] (sn 10)
def hd9dw := R10 wd9dw 3825 [[4014],[3816],[3897,4095],[3960,3969],[],[],[3933,4122],[],[]] [] (sn 10)
def hd9cu := R10 wd9cu 3888 [[3825,3978,4014],[0],[],[3852,3933],[4023,4104],[],[],[3888],[]] [(wd9dw,3825)] (S hd9dw (sn 10))
def hd9bv := R10 wd9bv 3951 [[3843,3915],[3816,3879,3906],[3789,3969],[3969],[],[],[],[],[]] [] (sn 10)
def hd9fh := R10 wd9fh 3969 [[3987],[3879,3969],[4014,4095],[],[],[]] [] (sn 10)
def hd9bw := R10 wd9bw 3915 [[3969],[3978],[3870,3960,3969,3978],[],[4068],[3960],[],[0],[3951],[]] [(wd9fh,3969)] (S hd9fh (sn 10))
def hd97o := R10 wd97o 3744 [[3663,3717],[3897],[3951],[0],[3780,3789],[3915],[0],[3798],[]] [(wd9bv,3951),(wd9bw,3915)] (S hd9bv (S hd9bw (sn 10)))
def hd94j := R10 wd94j 3870 [[3771,3816],[3726,3744,4023],[3987],[3789],[3834],[3888,4086],[0],[3879],[],[0],[],[]] [(wd9cu,3888),(wd97o,3744)] (S hd9cu (S hd97o (sn 10)))
def hd8w0 := R10 wd8w0 3798 [[3708,3816],[0],[3564],[3735,3807],[3645],[3771,3870],[3852],[0],[0],[]] [(wd8xi,3708),(wd963,3852),(wd94j,3870)] (S hd8xi (S hd963 (S hd94j (sn 10))))
def hd90x := R10 wd90x 3816 [[3654,3735,3834,3852],[3753],[],[],[3780],[],[3654],[4050],[]] [] (sn 10)
def hd97s := R10 wd97s 3969 [[3771,3807],[3915,3960],[],[4131],[],[]] [] (sn 10)
def hd968 := R10 wd968 3870 [[3753,3888],[3852,3924],[3888],[],[],[]] [] (sn 10)
def hd8xk := R10 wd8xk 3672 [[3789],[3816,3852],[0],[3879],[3915],[3789,3870],[3753,3915,3969],[],[3762,3888],[],[],[0],[0]] [(wd90x,3816),(wd97s,3969),(wd968,3870)] (S hd90x (S hd97s (S hd968 (sn 10))))
def hd8t7 := R10 wd8t7 3744 [[3753],[3681,3708,3744,3798,3861],[3798,3834],[],[],[3672],[],[0],[0],[3672,3744],[0],[]] [(wd8vz,3744),(wd8w0,3798),(wd8xk,3672)] (S hd8vz (S hd8w0 (S hd8xk (sn 10))))
def hd8p8 := R10 wd8p8 3519 [[3753],[3843],[3663,3744],[3618,3645],[3726,3852,3933],[0],[],[0],[],[0]] [(wd8vu,3726),(wd8vw,3933),(wd8t7,3744)] (S hd8vu (S hd8vw (S hd8t7 (sn 10))))
def hd8p9 := R10 wd8p9 3555 [[3582],[3708,3807],[3744],[3654],[3699,3816],[3915],[],[],[]] [] (sn 10)
def hd8ql := R10 wd8ql 3690 [[3654],[3843],[3555,3645],[],[3834],[3690,3780,3807],[],[],[]] [] (sn 10)
def hd8jd := R10 wd8jd 3708 [[3735],[3672,3798],[3519,3555,3753],[0],[0],[3600,3654,3690],[3645,3744],[3951],[],[],[3762],[],[0],[]] [(wd8p8,3519),(wd8p9,3555),(wd8ql,3690)] (S hd8p8 (S hd8p9 (S hd8ql (sn 10))))
def hd8gz := R10 wd8gz 3609 [[3555,3564,3708],[3636],[3654,3699],[3519,3681],[3690,3816],[],[],[0],[],[3690],[],[0]] [(wd8p7,3681),(wd8jd,3708)] (S hd8p7 (S hd8jd (sn 10)))
def hd878 := R10 wd878 3465 [[3546],[3492,3528,3681],[0],[3609],[3465,3609,3762],[],[0],[3600],[],[3528],[]] [(wd8bv,3492),(wd8gz,3609)] (S hd8bv (S hd8gz (sn 10)))
def hd83p := R10 wd83p 3681 [[3465,3564],[3483],[],[3447,3465],[3465],[],[0]] [(wd878,3465)] (S hd878 (sn 10))
def hd825 := R10 wd825 3519 [[3438,3465,3681],[3447],[],[3510,3564],[0],[3546],[],[0]] [(wd858,3510),(wd83p,3681)] (S hd858 (S hd83p (sn 10)))
def hd80u := R10 wd80u 3636 [[3384,3519,3528,3546,3609],[3492],[],[0],[],[3555],[],[3555],[3510],[3636],[3456],[]] [(wd825,3519)] (S hd825 (sn 10))
def hd7t1 := R10 wd7t1 3384 [[3420],[3420,3429,3483,3501],[],[3348,3528,3609],[],[],[3474],[],[],[3402,3492],[],[]] [] (sn 10)
def hd7r4 := R10 wd7r4 3420 [[3240,3384],[3501],[3474],[3402,3465],[3402,3429],[],[0],[3402,3465],[3564],[3528],[3447],[],[3636],[0],[0]] [(wd7zg,3429),(wd80u,3636),(wd7t1,3384)] (S hd7zg (S hd80u (S hd7t1 (sn 10))))
def hd7fw := R10 wd7fw 3393 [[3249],[3177],[3330,3420,3447],[],[],[3276,3375],[0],[3384,3411],[0],[3366,3375],[3402,3420],[0],[0],[3393,3483],[],[]] [(wd7ls,3276),(wd7nb,3384),(wd7r3,3402),(wd7r4,3420)] (S hd7ls (S hd7nb (S hd7r3 (S hd7r4 (sn 10)))))
def hd7es := R10 wd7es 3249 [[3330,3393],[3285],[3213,3393,3438],[],[3438],[3330,3357],[],[3366],[0],[3420],[3411],[3321],[],[0]] [(wd7n7,3366),(wd7fw,3393)] (S hd7n7 (S hd7fw (sn 10)))
def hd79a := R10 wd79a 3240 [[3150],[3267],[3213,3240,3321],[3141],[0],[3105,3231,3312,3366],[3258,3267],[3375],[],[0],[0],[],[0],[3393],[3249],[0]] [(wd7di,3141),(wd7ep,3267),(wd7dk,3231),(wd7dm,3366),(wd7es,3249)] (S hd7di (S hd7ep (S hd7dk (S hd7dm (S hd7es (sn 10))))))
def hd75s := R10 wd75s 3186 [[3069,3186],[3105,3276],[],[3177,3240,3348],[],[0],[3231,3285],[3231],[],[3339],[3321],[3375],[],[]] [(wd79a,3240)] (S hd79a (sn 10))
def hd6pc := R10 wd6pc 3015 [[3123],[3159],[3258],[3204],[3123],[3069],[3132,3150,3186,3213],[3285],[],[3069],[3294],[],[0],[3222],[]] [(wd75s,3186)] (S hd75s (sn 10))
def hd6m1 := R10 wd6m1 2961 [[3051],[3033],[3042],[3069,3258],[3060],[3321],[],[]] [] (sn 10)
def hd6pf := R10 wd6pf 2970 [[2961],[2979,3078],[3042],[3231],[3006],[],[3060],[]] [] (sn 10)
def hd6sm := R10 wd6sm 3114 [[3177,3186],[3114],[],[3150,3186,3213],[3060],[3258],[3231],[3060],[],[3213],[],[]] [] (sn 10)
def hd6m3 := R10 wd6m3 3159 [[2970,2979,3060,3132],[0],[3141],[],[3186],[3168],[3276],[],[3114,3186],[0],[3060],[3150,3177],[3051],[3276],[],[]] [(wd6pf,2970),(wd6sm,3114)] (S hd6pf (S hd6sm (sn 10)))
def hd6d4 := R10 wd6d4 3042 [[2988,3132],[2997],[2997,3078],[3015],[0],[],[3078],[2961,3033,3159],[0],[2979],[3114],[3015,3051],[3123],[3141],[],[],[0]] [(wd6pc,3015),(wd6m1,2961),(wd6m3,3159)] (S hd6pc (S hd6m1 (S hd6m3 (sn 10))))
def hd5y3 := R10 wd5y3 3015 [[2826,2979,3024],[2916,2943],[],[],[3069],[2979],[3024,3069],[3042],[3006],[],[],[2961],[]] [] (sn 10)
def hd79e := R10 wd79e 3276 [[3312],[3321,3330],[3186,3222,3312],[3222],[],[],[3294,3420],[],[],[]] [] (sn 10)
def hd75w := R10 wd75w 3240 [[3060,3213],[],[3213,3366],[2961,3276],[3267,3285],[],[],[0],[3195],[]] [(wd79e,3276)] (S hd79e (sn 10))
def hd6yw := R10 wd6yw 3204 [[3069],[3114],[3150,3222],[3231,3240],[3249],[3231],[3420],[],[0],[3195],[3249],[]] [(wd75w,3240)] (S hd75w (sn 10))
def hd6sr := R10 wd6sr 3078 [[3042],[3051],[3042,3114],[3222],[],[3195],[]] [] (sn 10)
def hd6j4 := R10 wd6j4 3024 [[3195],[2961,3123],[3006,3078,3141,3168],[3069,3105],[3231],[],[3204,3222,3258],[0],[],[3267],[],[0],[],[],[]] [(wd6yw,3204),(wd6sr,3078)] (S hd6yw (S hd6sr (sn 10)))
def hd6d9 := R10 wd6d9 3105 [[3096],[3024,3105],[0],[3033,3051],[3186],[3078],[2997],[3150],[],[]] [(wd6j4,3024)] (S hd6j4 (sn 10))
def hd64w := R10 wd64w 2844 [[2862,2952,2961],[],[3024],[3105],[],[3078],[2970,3105],[3087],[3078],[3141],[3024],[3105,3159],[],[],[0]] [(wd6d9,3105)] (S hd6d9 (sn 10))
def hd60c := R10 wd60c 2997 [[2988],[2943],[3015],[3042,3069],[],[2961,2979],[2979],[],[3105,3159],[],[3096],[3051],[]] [] (sn 10)
def hd5y5 := R10 wd5y5 2898 [[2943,2997,3150],[2889,2898,2961],[2970],[],[],[2844,3042],[0],[3033],[2934],[],[0],[]] [(wd64w,2844),(wd60c,2997)] (S hd64w (S hd60c (sn 10)))
def hd67r := R10 wd67r 2997 [[2844,3069,3168],[3087],[],[3042],[2970,3159],[],[2835,3069,3141],[],[],[3051],[],[2925],[]] [] (sn 10)
def hd6ja := R10 wd6ja 3006 [[3060],[3087],[3087,3141,3159,3186],[],[],[3132],[3078,3141],[3150,3168],[],[],[3096],[3105],[],[]] [] (sn 10)
def hd6ag := R10 wd6ag 3006 [[2997],[3042],[3006,3087],[0],[3042,3114,3159],[],[],[]] [(wd6ja,3006)] (S hd6ja (sn 10))
def hd6gc := R10 wd6gc 2961 [[3051],[3060,3069,3087,3132],[3159],[3204],[3159],[3339],[3150],[],[3015,3078,3123],[],[],[],[],[]] [] (sn 10)
def hd6mk := R10 wd6mk 3060 [[2952,2979,3123],[3132],[2916],[3087],[],[],[3069,3078,3087],[],[3114],[],[3150],[3114],[]] [] (sn 10)
def hd6ge := R10 wd6ge 3051 [[2988,3159],[3159],[3141,3186],[3105],[3060],[],[3168],[],[3051,3060],[2997],[3123],[3096,3276],[],[],[0]] [(wd6mk,3060)] (S hd6mk (sn 10))
def hd6q1 := R10 wd6q1 3132 [[3159],[3042,3123,3132],[3195],[3213],[],[],[3159],[3186],[3042,3087],[],[3132],[3204],[]] [] (sn 10)
def hd6mp := R10 wd6mp 3078 [[3006],[2979,3177],[3096],[3276],[3213],[3258],[3150],[],[3006],[]] [] (sn 10)
def hd6jj := R10 wd6jj 3060 [[3033,3042,3078,3096,3105],[],[3051,3132],[2997],[3213],[],[0],[0],[2952,3042],[],[],[3060],[3006,3060,3132],[],[],[]] [(wd6q1,3132),(wd6mp,3078)] (S hd6q1 (S hd6mp (sn 10)))
def hd6dj := R10 wd6dj 2916 [[3015,3060,3177],[],[3006,3051],[3033],[2970,3060],[],[],[],[2979,3060,3141],[3312],[],[0],[3060,3069],[],[]] [(wd6jj,3060)] (S hd6jj (sn 10))
def hd6ak := R10 wd6ak 2970 [[2979,3033],[],[3078,3087],[3195],[3024,3141],[3132],[3132],[3132],[],[3051],[3006],[],[]] [] (sn 10)
def hd67u := R10 wd67u 3114 [[2925,2970],[2916,2997],[0],[3033,3105],[2907,2952],[2997],[3006],[2979],[],[3006],[],[],[0]] [(wd6dj,2916),(wd6ak,2970)] (S hd6dj (S hd6ak (sn 10)))
def hd62w := R10 wd62w 2979 [[2862,3114],[2997,3015,3051,3114],[0],[2907,2961,3006,3123],[],[],[0],[2934,3060,3069],[2961],[0],[2970],[3141],[],[3051],[0],[2925],[],[0],[]] [(wd67r,2997),(wd6ag,3006),(wd6gc,2961),(wd6ge,3051),(wd67u,3114)] (S hd67r (S hd6ag (S hd6gc (S hd6ge (S hd67u (sn 10))))))
def hd5y7 := R10 wd5y7 2979 [[2970,3087],[2997],[3015],[],[2970,2979],[2835,2844],[],[],[0]] [(wd62w,2979)] (S hd62w (sn 10))
def hd5wc := R10 wd5wc 2934 [[2889,2898,2961,2979,3114],[],[0],[3069],[2862,3051],[2916],[3105],[],[],[0],[2961],[2916],[3105],[3087],[]] [(wd5y5,2898),(wd5y7,2979)] (S hd5y5 (S hd5y7 (sn 10)))
def hd5uk := R10 wd5uk 2925 [[2772,2934],[2880,3015],[2889],[2916,2970],[0],[2844,2970,3150],[0],[],[3069,3177],[3015],[3042,3132],[0],[],[],[0],[0]] [(wd62i,2916),(wd64r,2844),(wd6d4,3042),(wd5y3,3015),(wd5wc,2934)] (S hd62i (S hd64r (S hd6d4 (S hd5y3 (S hd5wc (sn 10))))))
def hd5oq := R10 wd5oq 2862 [[2853],[2934,3006],[2790,2925,2943],[2898,2934],[2907],[3024,3051],[2898],[3006,3024],[2925],[],[],[],[],[0],[2934],[],[]] [(wd5uk,2925)] (S hd5uk (sn 10))
def hd5js := R10 wd5js 2790 [[2808],[2781,2790,2835],[2862],[2817,2835,2943],[2997],[],[2997],[2997],[],[],[2862,2907],[0],[2916],[],[]] [(wd5oq,2862)] (S hd5oq (sn 10))
def hd5os := R10 wd5os 2790 [[2880,2889,3042],[],[2889,2979],[3015],[],[2961],[3060],[],[2943],[3015],[2880,2979],[],[]] [] (sn 10)
def hd5hg := R10 wd5hg 2781 [[2772,2889],[2826],[],[2790,2826],[0],[2853],[2862],[2790,2871,2907],[0],[2952],[],[2691,2781,2853,2880],[2898,2943],[],[],[],[],[]] [(wd5js,2790),(wd5os,2790)] (S hd5js (S hd5os (sn 10)))
def hd5n0 := R10 wd5n0 2925 [[2889],[2799,2817],[2943],[2835,2916,3024],[],[],[2970],[2880],[2925],[3006],[2934,2970,3024],[],[],[],[2943],[]] [] (sn 10)
def hd630 := R10 wd630 3024 [[2934,2988],[2997],[],[2988,3150],[2898,3069],[],[],[2853],[2961,3069],[],[]] [] (sn 10)
def hd6q9 := R10 wd6q9 3051 [[3105,3186],[],[3177,3240],[3078],[3105,3159,3168],[],[],[3222],[],[3204,3294],[],[]] [] (sn 10)
def hd7ak := R10 wd7ak 3330 [[3285],[3258,3285],[3375],[3321],[],[3438,3501],[],[3330],[3393],[]] [] (sn 10)
def hd74l := R10 wd74l 3177 [[3213],[3213],[3069,3312,3339],[3294,3348],[3339],[],[3213,3330],[3393],[3339],[],[0],[],[]] [(wd7ak,3330)] (S hd7ak (sn 10))
def hd77a := R10 wd77a 3213 [[3285],[3204],[3303],[3375],[3168,3294,3303],[3312],[],[],[3312],[]] [] (sn 10)
def hd6tj := R10 wd6tj 3078 [[3051,3105],[],[3168,3204],[],[3231],[3249],[3177,3231,3294],[0],[],[3339],[3213,3312],[0],[3339],[3213],[]] [(wd74l,3177),(wd77a,3213)] (S hd74l (S hd77a (sn 10)))
def hd6aq := R10 wd6aq 3078 [[3015,3096],[2952],[3024,3177],[],[3159,3195],[3051,3123],[0],[3078,3114],[0],[],[],[]] [(wd6q9,3051),(wd6tj,3078)] (S hd6q9 (S hd6tj (sn 10)))
def hd65e := R10 wd65e 3078 [[3069],[2970,2979,3141,3186],[],[],[3042],[],[2934],[]] [] (sn 10)
def hd5yb := R10 wd5yb 2916 [[3114],[2934,2997],[],[2961,3078],[3006],[3042,3078],[3060,3132],[3087],[3159],[],[],[0],[0]] [(wd6aq,3078),(wd65e,3078)] (S hd6aq (S hd65e (sn 10)))
def hd5yc := R10 wd5yc 2988 [[2916],[3006],[2979,3069],[],[2997],[2961,3033],[3105],[3114],[3231],[],[]] [] (sn 10)
def hd5sv := R10 wd5sv 2826 [[3024],[2844,3024],[2880,2916,2988],[2943,2961,3060],[2943,3024],[2853,2898],[3024,3033],[],[3060],[3051],[],[],[0],[],[],[0],[0],[]] [(wd630,3024),(wd5yb,2916),(wd5yc,2988)] (S hd630 (S hd5yb (S hd5yc (sn 10))))
def hd65h := R10 wd65h 2916 [[2925,2952,2970],[2898],[2934],[3051],[3159],[],[2961],[2997],[2970,3078],[],[3033,3123],[],[],[3015],[]] [] (sn 10)
def hd6ze := R10 wd6ze 3042 [[2997,3141],[3186],[3024,3222],[],[3123],[3366],[],[3276],[3222],[3159],[3087,3177],[3231],[],[]] [] (sn 10)
def hd71i := R10 wd71i 3150 [[3105],[3177,3204,3249,3339],[3069,3105],[],[],[3033],[],[],[3132],[]] [] (sn 10)
def hd6jw := R10 wd6jw 3240 [[3015,3087],[3231],[3123,3168],[],[3087],[3087],[3123,3150],[3024,3132],[],[3168],[],[0],[3042],[]] [(wd71i,3150)] (S hd71i (sn 10))
def hd689 := R10 wd689 3024 [[3123],[3006],[3006],[3015],[3186],[3132],[2979,3096,3150],[],[],[2988,3159],[3123],[],[]] [] (sn 10)
def hd68a := R10 wd68a 3042 [[3060],[3060,3132],[3087,3114],[3024,3069],[3024],[],[2970],[],[3006],[],[3078],[3186],[]] [] (sn 10)
def hd65i := R10 wd65i 2889 [[2979,2988,3024,3042],[2934,3024],[3015],[3114],[3159,3240],[2997,3105],[3195],[3195],[3060,3105],[],[3042],[0],[],[0],[],[],[0],[0]] [(wd6ze,3042),(wd6jw,3240),(wd689,3024),(wd68a,3042)] (S hd6ze (S hd6jw (S hd689 (S hd68a (sn 10)))))
def hd7y6 := R10 wd7y6 3429 [[3501,3609],[3627],[3591],[3411,3609,3627],[3618],[],[],[3582,3618],[],[],[]] [] (sn 10)
def hd7ne := R10 wd7ne 3375 [[3249,3303],[3285,3411],[3465],[3294,3420],[3321],[3429],[0],[],[],[3546],[]] [(wd7y6,3429)] (S hd7y6 (sn 10))
def hd7lv := R10 wd7lv 3510 [[3375,3411,3465],[0],[3582],[3393,3411],[3537],[],[3339,3501],[],[3546],[],[3537],[]] [(wd7ne,3375)] (S hd7ne (sn 10))
def hd7kb := R10 wd7kb 3573 [[3366,3546],[3411,3474],[3429],[3546,3573],[],[3438],[],[3393],[],[3465],[]] [] (sn 10)
def hd7t8 := R10 wd7t8 3555 [[3330],[3510,3564],[3366,3384],[3465,3636],[3510],[3609],[],[3420],[],[],[]] [] (sn 10)
def hd7is := R10 wd7is 3258 [[3402],[3303],[3393,3501],[],[3474,3492],[],[3483],[3474,3555],[3384],[],[0]] [(wd7t8,3555)] (S hd7t8 (sn 10))
def hd7h9 := R10 wd7h9 3411 [[3132,3222,3258],[3312,3573],[3456,3510],[3474],[3438,3474],[],[],[0],[0],[3384,3438],[3384],[],[],[0]] [(wd7lv,3510),(wd7kb,3573),(wd7is,3258)] (S hd7lv (S hd7kb (S hd7is (sn 10))))
def hd7fz := R10 wd7fz 3402 [[3267,3384,3411,3492],[3393],[3384],[],[3393],[],[0],[3402,3492],[3249,3312,3501],[],[],[],[]] [(wd7h9,3411)] (S hd7h9 (sn 10))
def hd7cu := R10 wd7cu 3330 [[3213,3231,3285],[],[3375,3384],[3303,3402,3510],[],[0],[],[],[3375],[]] [(wd7fz,3402)] (S hd7fz (sn 10))
def hd7g2 := R10 wd7g2 3231 [[3303],[3366,3510],[3276],[],[3276],[3528],[3474,3537],[],[3483],[3375,3447],[],[]] [] (sn 10)
def hd7am := R10 wd7am 3186 [[3357],[3195,3330,3384],[3375],[],[0],[3177,3258],[3312,3384],[3357],[3213],[],[3231],[0],[]] [(wd7cu,3330),(wd7g2,3231)] (S hd7cu (S hd7g2 (sn 10)))
def hd77g := R10 wd77g 3312 [[3186,3276],[],[3240],[3186,3231,3258],[0],[3285],[3240],[],[3159,3240,3294],[],[3339],[],[]] [(wd7am,3186)] (S hd7am (sn 10))
def hd6wu := R10 wd6wu 3141 [[3105,3168,3231],[],[3096],[],[3168],[3042,3213],[3177],[3168,3213],[3177,3312],[],[0],[3195],[],[]] [(wd77g,3312)] (S hd77g (sn 10))
def hd6k2 := R10 wd6k2 3006 [[3042,3060],[3024],[3033,3078,3150],[3078,3141],[],[0],[],[],[]] [(wd6wu,3141)] (S hd6wu (sn 10))
def hd6b4 := R10 wd6b4 2961 [[2916,3051],[3006,3051],[],[3006,3042,3177],[0],[2934,3141,3204],[3141],[],[3096],[2952],[],[],[3168],[3204],[],[]] [(wd6k2,3006)] (S hd6k2 (sn 10))
def hd68c := R10 wd68c 3024 [[2961,3051,3069],[0],[],[3024,3123],[3024,3042,3123],[3015],[],[],[],[2952,3159],[],[3123,3222],[3141],[],[2925],[]] [(wd6b4,2961)] (S hd6b4 (sn 10))
def hd6ql := R10 wd6ql 3078 [[3186],[3060,3141],[3132],[3141,3294],[3321],[3186],[3150],[],[3222],[],[]] [] (sn 10)
def hd6k9 := R10 wd6k9 3033 [[3069,3078],[3123],[3168],[3159],[3213],[3249],[],[3069,3078,3132],[3087],[],[0],[]] [(wd6ql,3078)] (S hd6ql (sn 10))
def hd6h4 := R10 wd6h4 2934 [[2970,3033,3141],[3078,3123],[],[],[0],[3024,3177],[],[3078,3087],[3015],[3006,3204],[],[3168],[3186],[],[]] [(wd6k9,3033)] (S hd6k9 (sn 10))
def hd60r := R10 wd60r 2898 [[3015],[2889,2961,2997,3114],[0],[2988],[],[3024],[0],[3033],[2889],[2943,2979,3042],[2934,3033],[0],[3033],[3213],[3141],[],[],[]] [(wd65i,2889),(wd68c,3024),(wd6h4,2934)] (S hd65i (S hd68c (S hd6h4 (sn 10))))
def hd6qs := R10 wd6qs 3069 [[3105],[3042,3051,3123],[3141,3240],[3231],[],[3042,3105,3141],[],[3015],[],[],[3168],[3123],[],[]] [] (sn 10)
def hd68e := R10 wd68e 2988 [[2925,3096],[],[2970],[3087],[2925,3096],[3060],[3267],[3033],[3051],[],[3069],[2979,3069],[3123,3168],[],[],[0]] [(wd6qs,3069)] (S hd6qs (sn 10))
def hd65n := R10 wd65n 2862 [[2979],[3024],[3051,3060],[],[2916,3150],[],[3222],[3150],[3060],[3060],[]] [] (sn 10)
def hd6h9 := R10 wd6h9 2988 [[3087],[2979,3051,3069],[3240],[],[3096],[3114,3195],[],[3141,3177],[],[],[]] [] (sn 10)
def hd65o := R10 wd65o 2871 [[3123],[3006],[2952],[2988,3051],[0],[2952],[3087],[]] [(wd6h9,2988)] (S hd6h9 (sn 10))
def hd65p := R10 wd65p 2979 [[3024,3042],[3042],[3060,3078,3087],[3015],[],[2970,3042],[],[],[],[3051],[3078],[]] [] (sn 10)
def hd77i := R10 wd77i 3168 [[3213,3222,3411],[3186,3294],[3348],[3276],[3321,3357],[],[3204],[],[3177,3213],[],[],[],[]] [] (sn 10)
def hd7iy := R10 wd7iy 3411 [[3321,3447],[],[3393,3429],[3348],[3429],[],[3438],[3402],[3393,3474],[],[3492],[]] [] (sn 10)
def hd96a := R10 wd96a 3843 [[4014,4032],[],[3978],[3996],[3906],[]] [] (sn 10)
def hd90z := R10 wd90z 3726 [[3870],[3888],[3726,3843,3933],[],[0],[3933],[3942],[3942],[]] [(wd96a,3843)] (S hd96a (sn 10))
def hd913 := R10 wd913 3879 [[3879],[3861,3879],[],[4014],[]] [] (sn 10)
def hd8xu := R10 wd8xu 3798 [[3915],[3726,3762,3798,3825,3879],[0],[3789],[],[3753,3942],[3825],[],[],[3897],[],[0]] [(wd90z,3726),(wd913,3879)] (S hd90z (S hd913 (sn 10)))
def hd94u := R10 wd94u 3906 [[4014],[3834],[3888,3906],[3978],[3924],[],[3951],[3987],[4050],[]] [] (sn 10)
def hd8ze := R10 wd8ze 3690 [[3771,3798,3843],[3816,3888],[3888],[3582],[],[3960],[],[3825],[3906],[0],[]] [(wd94u,3906)] (S hd94u (sn 10))
def hd8us := R10 wd8us 3762 [[3672],[3798,3915],[0],[3690,3852],[0],[3726],[3870,3897],[],[]] [(wd8xu,3798),(wd8ze,3690)] (S hd8xu (S hd8ze (sn 10)))
def hd8rx := R10 wd8rx 3870 [[3843],[3726,3753,3762,3915],[],[3681,3798],[3807],[3879],[],[3744],[],[0],[]] [(wd8us,3762)] (S hd8us (sn 10))
def hd8pb := R10 wd8pb 3762 [[3771,3834],[3681],[3870],[3708],[3708,3852],[3834,3852],[],[],[],[3870],[0]] [(wd8rx,3870)] (S hd8rx (sn 10))
def hd8jh := R10 wd8jh 3789 [[3699],[3708],[3744,3762],[],[3753],[3591,3870],[],[]] [] (sn 10)
def hd8c3 := R10 wd8c3 3726 [[3744],[3564],[3609,3726,3789],[3618,3717,3789],[],[3762],[3762],[0],[],[],[0]] [(wd8pb,3762),(wd8jh,3789)] (S hd8pb (S hd8jh (sn 10)))
def hd83x := R10 wd83x 3573 [[3780],[3483],[3609],[3618,3636,3726],[3582],[],[3744],[3627],[],[0]] [(wd8c3,3726)] (S hd8c3 (sn 10))
def hd80z := R10 wd80z 3555 [[3492,3573],[3510,3573],[3627],[3627],[3483,3627],[3618],[],[3591,3690],[],[],[0],[]] [(wd83x,3573)] (S hd83x (sn 10))
def hd7v4 := R10 wd7v4 3663 [[3573,3681],[3609],[3483,3528,3564],[3519],[3519,3591],[3627],[],[],[],[3555],[0],[]] [(wd80z,3555)] (S hd80z (sn 10))
def hd7ns := R10 wd7ns 3519 [[3366,3375],[3411],[3429,3438],[3393,3573,3663],[],[],[0],[],[3429],[3357],[]] [(wd7v4,3663)] (S hd7v4 (sn 10))
def hd7rp := R10 wd7rp 3510 [[3456,3546],[],[3339,3348],[3627],[3528,3555],[3663],[],[],[3636],[]] [] (sn 10)
def hd7nu := R10 wd7nu 3357 [[3402,3429,3501],[3330],[3573],[],[],[3330,3510],[3393,3564],[3375],[3429,3591],[],[],[],[0]] [(wd7rp,3510)] (S hd7rp (sn 10))
def hd7ko := R10 wd7ko 3609 [[3366,3438],[3402],[3303],[3294],[3411,3483],[],[3483],[3528],[3339],[],[3357,3420],[0],[]] [(wd7nu,3357)] (S hd7nu (sn 10))
def hd7hh := R10 wd7hh 3429 [[3330],[3447,3609],[3366],[3411,3474,3519],[3348,3474],[3447],[3465],[],[],[],[0],[0]] [(wd7ns,3519),(wd7ko,3609)] (S hd7ns (S hd7ko (sn 10)))
def hd7f3 := R10 wd7f3 3321 [[3249,3303,3348],[3366],[],[3204],[3276],[3357],[3330],[],[3249,3357,3429],[3411],[0],[3231],[],[0]] [(wd7iy,3411),(wd7hh,3429)] (S hd7iy (S hd7hh (sn 10)))
def hd7f5 := R10 wd7f5 3303 [[3429],[3384,3411],[3420],[],[3357],[]] [] (sn 10)
def hd7e5 := R10 wd7e5 3402 [[3303,3366,3483],[0],[3519],[],[3267,3303,3402],[],[],[3303],[]] [(wd7f5,3303)] (S hd7f5 (sn 10))
def hd78p := R10 wd78p 3222 [[3231,3294],[3258],[3159,3258],[],[3339],[3330,3402],[3195,3276,3285,3321,3384],[],[],[],[0],[],[0],[3204],[]] [(wd7f3,3321),(wd7e5,3402)] (S hd7f3 (S hd7e5 (sn 10)))
def hd750 := R10 wd750 3231 [[3222,3240],[],[3168,3249],[3150,3303],[],[3195,3348],[],[3348],[3222,3303],[],[],[3222],[0]] [(wd78p,3222)] (S hd78p (sn 10))
def hd6u8 := R10 wd6u8 3240 [[3096],[3123],[3186],[3204,3276],[3204],[3141,3222],[3168],[0],[3231],[3222],[],[3195,3231],[],[0]] [(wd77i,3168),(wd750,3231)] (S hd77i (S hd750 (sn 10)))
def hd6nw := R10 wd6nw 3141 [[3051,3078,3213],[3186],[3141],[3150],[3141],[],[3033,3132],[],[3042],[],[3060],[3141],[2970],[]] [] (sn 10)
def hd6ei := R10 wd6ei 2997 [[3069,3078,3087],[],[3051],[3033],[2934],[3105,3114,3240],[],[],[0],[2988,2997],[3051,3114,3141,3177],[],[],[0],[],[]] [(wd6u8,3240),(wd6nw,3141)] (S hd6u8 (S hd6nw (sn 10)))
def hd638 := R10 wd638 2988 [[2862,2871,2979,3015,3096],[0],[0],[0],[2925,2970],[],[2916],[],[2880,3096],[3006],[2997,3087],[0],[],[]] [(wd65n,2862),(wd65o,2871),(wd65p,2979),(wd6ei,2997)] (S hd65n (S hd65o (S hd65p (S hd6ei (sn 10)))))
def hd5yh := R10 wd5yh 2961 [[2898,2934,2970],[0],[3024],[2943],[2988],[0],[2988,3060,3096],[0],[],[2952,2961,3123],[3078],[],[],[2952],[]] [(wd60r,2898),(wd68e,2988),(wd638,2988)] (S hd60r (S hd68e (S hd638 (sn 10))))
def hd5wm := R10 wd5wm 2934 [[2763,2943,2961,3069],[2979,3006,3069],[2943],[2916],[0],[2997],[],[],[],[0],[2844,2988],[3123],[2853],[3042],[],[]] [(wd65h,2916),(wd5yh,2961)] (S hd65h (S hd5yh (sn 10)))
def hd5sy := R10 wd5sy 2943 [[2880,2934],[2889,2934],[2988,3069],[],[],[0],[3042],[2871,2943],[2970,3033],[],[],[2889],[3015],[]] [(wd5wm,2934)] (S hd5wm (sn 10))
def hd5n1 := R10 wd5n1 2844 [[2853,2898,2943],[],[2799,2826],[2826],[0],[2844,2907,2943],[],[2817,2880,2961],[],[],[2844],[],[0],[3033],[2880],[]] [(wd5sv,2826),(wd5sy,2943)] (S hd5sv (S hd5sy (sn 10)))
def hd5wq := R10 wd5wq 2943 [[2916,2943],[2871],[],[2862,2997],[2871],[3042],[],[3006],[2844],[]] [] (sn 10)
def hd5r6 := R10 wd5r6 2862 [[2907],[2817],[2862,2943],[2961,3006],[2934,3024],[],[3006],[],[2880],[2943],[2961],[],[0]] [(wd5wq,2943)] (S hd5wq (sn 10))
def hd5t2 := R10 wd5t2 2808 [[2880,2943,2997],[2898,3060],[],[2934],[],[2961,3006],[2880],[],[2889],[],[]] [] (sn 10)
def hd5lg := R10 wd5lg 2943 [[2907],[2889,2934],[2898],[2808,2961],[0],[2979],[2979],[2943,2997],[3006],[2970],[2916,2979],[],[],[2826],[],[]] [(wd5t2,2808)] (S hd5t2 (sn 10))
def hd5ju := R10 wd5ju 2619 [[2835,2871,2934,2943],[2925],[0],[2844,2871],[0],[2925],[2853,2862],[2925],[2871,2925],[2790],[2907],[2988],[],[],[0],[],[0]] [(wd5n0,2925),(wd5n1,2844),(wd5r6,2862),(wd5lg,2943)] (S hd5n0 (S hd5n1 (S hd5r6 (S hd5lg (sn 10)))))
def hd5lk := R10 wd5lk 2943 [[2880,2898],[],[2799,2898,3006],[2853],[2853],[],[2790,2898],[2772],[],[],[]] [] (sn 10)
def hd5hh := R10 wd5hh 2835 [[2970],[2619,2745,2772,2889],[0],[2817],[2763,2889,2898],[2844],[],[2925],[],[],[2844,2871,2943],[2925],[2754],[],[2835,2916],[],[],[0],[]] [(wd5ju,2619),(wd5lk,2943)] (S hd5ju (S hd5lk (sn 10)))
def hd5yw := R10 wd5yw 2916 [[2826,3015,3024],[],[3051],[3042],[],[3069],[3006],[2916,3033],[2925],[3033],[2997],[3096],[],[3087],[]] [] (sn 10)
def hd5rd := R10 wd5rd 2988 [[2880,2979],[2916,2979],[3015],[2916,2979],[0],[],[],[3006],[2934,2970],[3033],[2979],[2970],[3006],[],[2880],[2997],[]] [(wd5yw,2916)] (S hd5yw (sn 10))
def hd5jz := R10 wd5jz 2907 [[2934],[3087],[2835,2871],[2907],[3069],[2763],[2934],[3006],[2979],[2961],[2961],[2979],[3132],[],[2889,2988],[],[0]] [(wd5rd,2988)] (S hd5rd (sn 10))
def hd5ft := R10 wd5ft 2754 [[2763],[2772,2781,2835,2880,2952],[2952],[],[0],[0],[2754,2772,2808,2817],[2709],[],[2907],[0],[2889],[],[2970],[],[]] [(wd5hg,2781),(wd5hh,2835),(wd5jz,2907)] (S hd5hg (S hd5hh (S hd5jz (sn 10))))
def hd5e8 := R10 wd5e8 2853 [[2754,2835],[2727],[],[2736,2754],[2817,2835,2871,2907],[2709,2907],[2745,2754,2889],[0],[2781],[],[0],[2727],[],[],[2772],[2790,2826],[],[0],[],[0]] [(wd5i9,2745),(wd5ib,2889),(wd5ie,2826),(wd5ft,2754)] (S hd5i9 (S hd5ib (S hd5ie (S hd5ft (sn 10)))))
def hd6hi := R10 wd6hi 2943 [[2988],[3078],[3105,3141],[],[3078,3105],[],[2970],[]] [] (sn 10)
def hd6hk := R10 wd6hk 3006 [[3105,3150,3168],[3087],[],[],[3060],[3006,3159],[3186],[],[]] [] (sn 10)
def hd76e := R10 wd76e 3213 [[3240,3249],[3159,3258,3267,3411],[],[3294],[3321],[],[],[3330],[],[3114,3240],[],[3195],[]] [] (sn 10)
def hd6r6 := R10 wd6r6 3240 [[3105,3213],[3033,3141],[],[3141],[3096],[3204,3258],[3123,3267],[],[],[3123],[3213],[0],[3087],[3204],[]] [(wd76e,3213)] (S hd76e (sn 10))
def hd6bk := R10 wd6bk 2988 [[2853,3042],[2943,2961,3006,3051],[0],[3078],[3096],[3114,3141],[3132],[],[],[0],[3114],[],[3114],[3060],[3132],[3240],[0]] [(wd6hi,2943),(wd6hk,3006),(wd6r6,3240)] (S hd6hi (S hd6hk (S hd6r6 (sn 10))))
def hd63m := R10 wd63m 2889 [[2916,2961,2970],[2997,3051],[2961,2988,3087],[],[0],[2979,3087],[],[3051],[2952],[],[3078,3168],[],[],[],[]] [(wd6bk,2988)] (S hd6bk (sn 10))
def hd5x2 := R10 wd5x2 2988 [[2844,2952],[],[2853,3051],[2889,2988],[0],[2925],[3114],[],[2934,2997],[2898,3096],[],[],[2979],[3096],[]] [(wd63m,2889)] (S hd63m (sn 10))
def hd5ng := R10 wd5ng 2844 [[2817,2943],[2952,3006],[3006],[],[2943],[2835,3006],[],[2862,2979,2988],[],[],[0],[]] [(wd5x2,2988)] (S hd5x2 (sn 10))
def hd5k4 := R10 wd5k4 2781 [[2772],[2844,2862,3015],[0],[2871,2925,2988],[2826],[],[2844],[],[],[2862,2889,2925],[],[2799],[2826],[2970],[2979],[],[]] [(wd5ng,2844)] (S hd5ng (sn 10))
def hd5fu := R10 wd5fu 2691 [[2736],[2727,2808],[2790,2817],[],[2826],[2826,2853],[2871,2952],[2772],[2925],[],[],[],[2808],[2745,2781],[2853],[2916],[],[0]] [(wd5k4,2781)] (S hd5k4 (sn 10))
def hd5iq := R10 wd5iq 2763 [[2754],[2889],[2745,2862],[2790,2817],[],[2790],[2898,2907],[2718],[],[],[]] [] (sn 10)
def hd5nl := R10 wd5nl 2799 [[2817],[2808,2988],[2790],[],[2835,2907,2952,2979],[2979],[],[],[2943],[3051],[3051],[2988,3006],[],[],[]] [] (sn 10)
def hd5df := R10 wd5df 2781 [[2682],[2700,2808],[2691,2754,2772],[0],[],[2862,2871],[2763],[2763,2808],[0],[2889,2916],[],[3033],[2799,2835],[0],[2889],[],[],[2835],[2727],[]] [(wd5fu,2691),(wd5iq,2763),(wd5nl,2799)] (S hd5fu (S hd5iq (S hd5nl (sn 10))))
def hd5ak := R10 wd5ak 2790 [[2565,2799],[2673,2772],[2691,2736,2781],[],[2673,2853],[2790,2844],[],[],[0],[0],[],[2817],[]] [(wd5e8,2853),(wd5df,2781)] (S hd5e8 (S hd5df (sn 10)))
def hd557 := R10 wd557 2673 [[2736],[2538],[2853],[2628,2664],[2673],[],[2583],[2772,2790],[2574,2745,2799],[],[2709,2808],[],[2772],[2799],[0],[],[0]] [(wd5e6,2799),(wd5ak,2790)] (S hd5e6 (S hd5ak (sn 10)))
def hd52m := R10 wd52m 2565 [[2520,2565,2574,2637,2646],[],[2565,2610],[],[2601],[2583,2682],[],[2682],[],[],[2592],[2547],[2700],[],[2439,2601,2673],[2646],[2520,2619],[0],[],[],[0]] [(wd57c,2520),(wd557,2673)] (S hd57c (S hd557 (sn 10)))
def hd4y7 := R10 wd4y7 2493 [[2511,2556,2592],[],[2538,2556],[2583,2673],[2565],[0],[],[2439],[2475,2574],[],[2673],[2601],[],[]] [(wd52m,2565)] (S hd52m (sn 10))
def hd4w0 := R10 wd4w0 2376 [[2448,2583],[2430,2493],[2439,2538],[2529,2538],[],[2502,2601],[2475],[2583,2592],[2628],[],[],[],[],[0],[]] [(wd4y7,2493)] (S hd4y7 (sn 10))
def hd4ux := R10 wd4ux 2556 [[2457,2520],[2439],[2493,2502],[],[],[2412,2601],[2448],[2439],[2565],[2556,2637],[2583],[],[2556],[2763],[],[2583],[2493,2511],[],[]] [] (sn 10)
def hd4ye := R10 wd4ye 2565 [[2439,2484,2601],[2484,2538,2664],[],[2457,2574],[2592],[],[],[2682],[2511,2673],[2583,2619],[2556],[2601],[2547],[],[],[2601],[2727],[],[],[]] [] (sn 10)
def hd50a := R10 wd50a 2457 [[2511],[2619],[2565,2574],[2547],[2547],[2673],[2619],[],[2538,2556],[2520,2673],[],[],[2601],[2610],[2763],[2682],[]] [] (sn 10)
def hd51q := R10 wd51q 2574 [[2619],[2583,2610,2691],[2628],[],[2448],[2610,2628],[2583],[2700],[2556],[2646],[2718],[2691,2700],[],[],[],[]] [] (sn 10)
def hd4xg := R10 wd4xg 2511 [[2556],[2475,2529,2682],[],[2457,2493,2610],[0],[2655],[2619],[2520,2556],[],[2520,2574,2619],[],[],[],[2574,2628],[0],[2619],[2520,2628],[],[],[2466],[]] [(wd50a,2457),(wd51q,2574)] (S hd50a (S hd51q (sn 10)))
def hd4t7 := R10 wd4t7 2484 [[2394],[2448,2520,2556,2583],[2376,2421,2493,2583],[0],[2592],[],[2421],[],[2520],[2457],[],[2475],[2475],[2574],[],[0],[2286,2592],[2457,2466,2511],[2565],[0],[2457],[],[0],[2493],[]] [(wd4w0,2376),(wd4ux,2556),(wd4ye,2565),(wd4xg,2511)] (S hd4w0 (S hd4ux (S hd4ye (S hd4xg (sn 10)))))
def hd4qn := R10 wd4qn 2349 [[2349,2430,2475],[2367],[2403,2430],[2394,2475],[],[2421,2439,2457],[],[2457],[2502],[],[0],[2430,2511],[2403,2484],[0],[0],[],[],[2304,2367],[],[2421],[2457],[]] [(wd4t5,2457),(wd4t6,2403),(wd4t7,2484)] (S hd4t5 (S hd4t6 (S hd4t7 (sn 10))))
def hd4o0 := R10 wd4o0 2196 [[2169,2322],[2268,2331],[2241,2367],[],[2295,2304,2349,2358],[2331],[2304,2349,2430],[2385,2412],[],[],[0],[],[],[],[2358,2448],[],[2367],[],[],[2304,2313],[2349],[],[]] [(wd4qn,2349)] (S hd4qn (sn 10))
def hd4l9 := R10 wd4l9 2187 [[2160,2259],[],[2268],[2232,2295,2331],[2259,2268,2295],[],[0],[],[2223,2331],[2169,2286],[],[],[],[2196,2232,2304,2349],[],[],[2295],[2250],[],[2178,2196,2295],[],[0],[]] [(wd4n7,2268),(wd4o0,2196)] (S hd4n7 (S hd4o0 (sn 10)))
def hd4hp := R10 wd4hp 2115 [[2160,2178],[],[2151,2178],[2268],[2232],[],[2205],[2178,2214],[2205,2241],[2277],[2178],[2214,2358,2394],[2241,2259],[],[2259],[2133],[],[2160],[],[],[],[2187,2232],[0],[2169],[2331],[]] [(wd4l9,2187)] (S hd4l9 (sn 10))
def hd48g := R10 wd48g 2178 [[2025,2088],[2097,2124],[2034],[2061],[2070,2106],[],[2061,2151],[2079,2142,2250,2259],[2115],[0],[2196],[],[2016],[],[],[2169],[2061,2133],[2241],[],[2124],[],[],[2025,2097],[2052],[2034,2043],[],[],[]] [(wd4hp,2115)] (S hd4hp (sn 10))
def hd3v0 := R10 wd3v0 1800 [[1881,1917,1926],[],[1908],[1944,2061],[0],[1809],[1854,1971],[2088],[1890,2115],[0],[1908,1989,2025],[1935,1980,2106],[2034],[],[1980],[2052],[],[],[1953],[2061],[2178],[0],[],[],[]] [(wd3xy,1944),(wd432,1890),(wd48g,2178)] (S hd3xy (S hd432 (S hd48g (sn 10))))
def hd49y := R10 wd49y 2025 [[2052,2142],[],[1962],[1998,2169],[],[2052],[2070],[2088,2097,2205],[2169],[2187],[],[2034],[2061,2160],[2178],[],[],[2196],[]] [] (sn 10)
def hd44i := R10 wd44i 1989 [[2052],[1926],[1953,2133],[],[2025,2097],[0],[2016,2043,2052],[1971],[2124],[],[1980,2097],[],[],[2088],[2070],[2115],[2079],[2115,2187],[],[]] [(wd49y,2025)] (S hd49y (sn 10))
def hd3y3 := R10 wd3y3 1971 [[1998],[1935],[2016],[1980],[1917,1989,2070],[2052],[],[0],[2016,2133],[1998],[1989],[],[1953,2007],[2034],[1944],[1953],[],[1926,2016],[1926,2016],[],[],[]] [(wd44i,1989)] (S hd44i (sn 10))
def hd3v2 := R10 wd3v2 1872 [[1908,1989],[],[1809],[1908,1971],[1953],[1980,2025],[1980,1989],[],[2007],[],[1962],[1953,1971],[2034],[1953],[2025,2034],[],[1989],[],[],[0]] [(wd3y3,1971)] (S hd3y3 (sn 10))
def hd3pb := R10 wd3pb 1782 [[1656],[1818,1908],[1971],[],[1827,1854,1908],[0],[1809],[1917,1971],[1800,1845,1872,1926,1980],[0],[1899],[1899,1926],[1890,1908],[],[1935],[],[],[0],[1845,1935],[],[1953],[],[],[],[1836,1881],[1863,1872],[1917],[1800],[],[1890],[1791],[1953],[],[1881],[]] [(wd3sa,1827),(wd3v0,1800),(wd3v2,1872)] (S hd3sa (S hd3v0 (S hd3v2 (sn 10))))
def hd3qe := R10 wd3qe 1809 [[1737],[1791,1854],[1854,1863,2016],[1836],[1863],[1899,1971],[],[1890],[],[1953],[1971],[],[1746,1800,1917],[],[1809],[],[],[1773],[]] [] (sn 10)
def hd48p := R10 wd48p 1881 [[1926],[2043,2115],[],[2178],[1971,2034,2160],[],[2061,2088],[2052],[2151],[2151],[2034,2151],[2025,2178],[2214],[2151],[],[],[],[2052],[1998,2061,2115],[2142],[],[],[2187],[],[]] [] (sn 10)
def hd461 := R10 wd461 1971 [[1953,2142],[2007],[2115],[2016],[],[1935,1998,2052],[],[1935],[],[1980,2151],[1962],[2088],[],[2097,2106],[2106,2115],[],[],[]] [] (sn 10)
def hd41p := R10 wd41p 1899 [[1917],[2025,2061],[],[1962,1971,2034],[2025],[2034],[2007,2025],[2097],[2133],[],[2106],[],[0],[1980,1998,2043],[1971],[],[],[1989],[2043,2061,2106],[],[2016],[],[]] [(wd461,1971)] (S hd461 (sn 10))
def hd4c4 := R10 wd4c4 1998 [[2061],[1962,2061,2160],[2061,2070],[],[2178],[2160],[],[2007],[2151],[2052],[2133,2160],[],[],[]] [] (sn 10)
def hd4kp := R10 wd4kp 2241 [[2097],[2205,2286],[],[2214],[2205,2250,2268,2277,2295],[2286],[],[2214,2268,2295],[],[2214],[],[],[],[],[2223],[]] [] (sn 10)
def hd4i3 := R10 wd4i3 2061 [[2124],[2115,2124,2214],[2043,2160,2223],[2223],[],[],[2151],[],[2187],[2151,2223,2241],[],[2178,2358],[2142],[2232],[],[2196],[2232],[],[0],[2088],[2223],[]] [(wd4kp,2241)] (S hd4kp (sn 10))
def hd4eb := R10 wd4eb 2133 [[2124,2160],[2070,2133,2160,2169],[2214],[2133],[],[2142,2178],[],[],[2097],[2061,2088,2169],[0],[],[2034,2142],[],[],[2151],[],[2160],[2097,2106,2187],[],[2016,2052,2097],[],[],[2169],[],[2124],[]] [(wd4i3,2061)] (S hd4i3 (sn 10))
def hd41q := R10 wd41q 2115 [[1953],[1962],[1998,2106],[1926],[2007,2115],[2124],[2106],[],[1926,1980],[1998,2016,2043],[0],[2025,2097],[2097],[],[2133,2178,2214],[0],[2178,2223],[],[],[],[2061,2079],[1998,2079],[],[],[],[2088],[],[]] [(wd4c4,1998),(wd4eb,2133)] (S hd4c4 (S hd4eb (sn 10)))
def hd3x9 := R10 wd3x9 1926 [[1845,1899],[1935,1944],[1890],[1881,1890,1899,2115],[],[2016,2088],[1908,1962],[1935,2070],[1908],[2034],[],[2016,2061],[1881,1908,2016],[0],[2016],[],[1935],[],[1980],[1998],[],[],[],[0],[0],[],[1998],[1953],[1935,2052],[1989],[],[]] [(wd48p,1881),(wd41p,1899),(wd41q,2115)] (S hd48p (S hd41p (S hd41q (sn 10))))
def hd43e := R10 wd43e 1944 [[1908,1935],[1926,2034,2052],[1962,1971,1998],[2070],[],[],[],[2034,2052],[],[],[],[1935,1971],[1890,1935],[2007,2061],[2070],[],[2007],[],[],[2034],[1980,2034],[],[1935,1971],[2034],[],[]] [] (sn 10)
def hd3xa := R10 wd3xa 1935 [[1872,1971],[1917,1962],[1926,1971],[1917,1926,2007],[1989],[2061],[],[],[],[1962],[1944,2016],[0],[1935,2034],[1953],[2043],[],[],[1962],[1917],[1881],[1917,2061],[],[2025],[2052],[2025],[],[1953],[]] [(wd43e,1944)] (S hd43e (sn 10))
def hd3ne := R10 wd3ne 1809 [[1746],[1764,1773],[1854],[1773],[1800],[1791,1854],[],[],[1764,1809,1845],[],[0],[1827],[1899],[1809],[1890],[1872,1908],[2007],[],[1890],[1827,1926,1935],[1854],[1863],[1998],[],[0],[0]] [(wd3qe,1809),(wd3x9,1926),(wd3xa,1935)] (S hd3qe (S hd3x9 (S hd3xa (sn 10))))
def hd3ri := R10 wd3ri 1809 [[1764],[1881],[1863],[1818,1845],[1908],[],[1944],[1962,1980],[1881],[],[1926,1971],[1899,1962],[],[],[1962],[1854,1935],[1926],[],[1998],[1944],[1890,1998,2070],[2043],[],[],[2052],[1962],[]] [] (sn 10)
def hd3wd := R10 wd3wd 1989 [[1935,1953],[1944,1989],[1863,1953],[1944],[1881,1971],[1917],[1953],[2043],[1980],[1899,2061],[2052],[],[2025],[],[1908,2034],[],[1944],[2007],[1980],[],[],[1917,1980],[1800,1953,1971],[1971],[1872],[],[],[],[],[]] [] (sn 10)
def hd3rm := R10 wd3rm 1746 [[1845],[1737,1764,1818],[1791,1800],[],[1800,1809],[],[1755,1908],[],[1782],[],[1746,1818,1827],[],[1800],[],[1863,1899],[],[1917,1980],[1890],[],[],[1908],[1881],[]] [] (sn 10)
def hd3qm := R10 wd3qm 1890 [[1746,1827,1881],[0],[1746,1845],[1845,1899],[],[1881,1917],[],[],[],[1962],[1890],[1764,1809,1854],[1845],[],[1908],[1836,1899,1944],[],[1827,1899],[],[1917],[],[1908],[],[]] [(wd3rm,1746)] (S hd3rm (sn 10))
def hd3lb := R10 wd3lb 1800 [[1755],[1629,1683,1908],[1719],[1701],[1728,1917],[1656,1746],[1782],[],[1791],[],[1719,1845,1890],[1809,1836],[0],[1737,1998],[],[1746,1872],[1908],[1854],[1989],[0],[],[1845,1926],[1773],[],[1800],[],[0],[],[1746,1755],[1764],[],[1818],[]] [(wd3ri,1809),(wd3wd,1989),(wd3qm,1890)] (S hd3ri (S hd3wd (S hd3qm (sn 10))))
def hd3hg := R10 wd3hg 1638 [[1665,1764],[1683,1701,1710],[],[],[1719],[1710],[1719,1773,1800],[],[1746],[1683,1836],[0],[1782,1809,1845],[1773],[1782],[0],[0],[1809],[1782,1800,1809,1845,1872],[1791,1836],[1926],[1809],[],[1764,1845],[],[],[],[],[],[],[0],[1665],[1674,1719],[1692,1701],[],[1755],[1782],[],[1818],[]] [(wd3mr,1683),(wd3pb,1782),(wd3ne,1809),(wd3lb,1800)] (S hd3mr (S hd3pb (S hd3ne (S hd3lb (sn 10)))))
def hd3d7 := R10 wd3d7 1557 [[1593],[1593,1638],[1557,1566,1611,1638,1746],[],[1620],[],[],[],[1692],[1647,1674],[1602],[1746],[1719],[1818],[1692],[1746],[1638,1755],[],[1710],[],[1557,1638],[],[0],[1647],[1593],[1620],[]] [(wd3hg,1638)] (S hd3hg (sn 10))
def hd3ej := R10 wd3ej 1530 [[1593,1674],[1548,1656],[],[],[1611],[1620,1683],[],[1557,1674,1692],[1683,1710],[],[1674,1692],[1620],[1719,1773],[],[1611],[],[1737],[],[1611,1701],[1629,1665],[1674,1701],[],[1710],[],[],[],[]] [] (sn 10)
def hd43n := R10 wd43n 1980 [[1908,1962],[1908],[2034,2106],[],[2025,2160],[],[1998,2007,2052],[],[],[1944],[2079,2142],[2025],[2034,2070,2088],[1989],[],[2106],[2025,2088],[],[],[2034,2178],[2169],[2052,2304],[],[],[],[],[]] [] (sn 10)
def hd50i := R10 wd50i 2655 [[2529,2601],[2529],[2619],[2511,2610],[],[2727],[],[2619],[2565,2646,2727],[],[2475,2520],[],[2475],[],[]] [] (sn 10)
def hd4zg := R10 wd4zg 2610 [[2520,2628,2646,2655],[2457],[2547],[],[2565],[2529,2538],[2484],[2448],[],[2700],[],[2664,2700],[2565,2646],[],[],[2601],[],[0]] [(wd50i,2655)] (S hd50i (sn 10))
def hd4sk := R10 wd4sk 2376 [[2466],[2448],[2412],[2439],[2403],[2565],[2430,2610],[2547],[2664],[2673],[2628],[],[0]] [(wd4zg,2610)] (S hd4zg (sn 10))
def hd4sm := R10 wd4sm 2448 [[2340],[2457,2466],[2394,2538],[2430],[2502],[],[2385,2448,2520],[],[],[2538],[2439],[2502],[2574],[],[]] [] (sn 10)
def hd4s5 := R10 wd4s5 2403 [[2430,2448,2475],[2520],[2466,2574],[2421],[2493,2601],[],[2502],[],[2376,2493],[],[],[0],[]] [(wd4sm,2448)] (S hd4sm (sn 10))
def hd4ot := R10 wd4ot 2160 [[2295],[2349,2421],[2277],[2430],[2385,2403],[2376],[],[2286,2349],[2376,2403],[2349,2376],[2313,2448],[2565],[],[2511],[2493,2592],[2538],[],[2529],[],[0],[0],[],[]] [(wd4sk,2376),(wd4s5,2403)] (S hd4sk (S hd4s5 (sn 10)))
def hd4st := R10 wd4st 2475 [[2367,2385],[2430,2493],[2331,2385,2448,2457,2484],[2430],[],[],[],[],[2340],[],[2448,2511],[],[],[2421],[]] [] (sn 10)
def hd4s7 := R10 wd4s7 2403 [[2376,2475,2547],[2358],[2403,2439],[],[2484,2493],[],[2457],[2484],[2493],[2529,2664],[],[],[0],[]] [(wd4st,2475)] (S hd4st (sn 10))
def hd4rb := R10 wd4rb 2457 [[2376],[2394,2403,2520],[2340,2394,2412,2637],[2394],[2439,2529],[],[2439],[],[],[2466],[2376],[2448],[],[],[0],[2403,2421,2475],[2430],[],[2385],[],[]] [(wd4s7,2403)] (S hd4s7 (sn 10))
def hd5di := R10 wd5di 2727 [[2601],[2709,2736,2853],[],[2709],[],[2781],[2754],[]] [] (sn 10)
def hd5bo := R10 wd5bo 2745 [[2655,2682],[],[2610,2700,2727,2772],[2736,2826],[2610],[2781,2835],[],[],[],[2700,2727],[],[2745,2754],[2727],[2736],[],[],[0],[2691],[]] [(wd5di,2727)] (S hd5di (sn 10))
def hd4zk := R10 wd4zk 2412 [[2502,2529],[],[2430],[2547,2574],[2637],[2430],[2646],[2547],[2556,2583],[],[2655,2718],[2691],[2691],[2745],[0],[],[]] [(wd5bo,2745)] (S hd5bo (sn 10))
def hd5lu := R10 wd5lu 2808 [[2754,2790,2826],[2880],[2871],[2970],[],[2853],[2772,2880],[2790],[2898],[2934],[],[2826,2916],[2934],[],[],[]] [] (sn 10)
def hd5ho := R10 wd5ho 2916 [[2781,2799],[2727],[2898,2907],[2772,2835],[],[2826],[],[2862],[],[2754],[2790,2835],[],[]] [] (sn 10)
def hd5gr := R10 wd5gr 2601 [[2718,2916],[2682,2853,2880],[2880],[],[2979],[],[2709,2844],[2790,2826],[],[2646],[],[2808],[0],[0]] [(wd5lu,2808),(wd5ho,2916)] (S hd5lu (S hd5ho (sn 10)))
def hd5z6 := R10 wd5z6 2934 [[2898],[2934,2943],[],[2943],[3051],[2979,2988],[],[]] [] (sn 10)
def hd5rs := R10 wd5rs 2862 [[2961],[2862,2925],[2817,2970],[2898,2934],[2943],[3006,3015],[3051],[3006],[],[2943],[],[0],[],[2961],[2835],[]] [(wd5z6,2934)] (S hd5z6 (sn 10))
def hd5nv := R10 wd5nv 2880 [[2808,2925],[],[2790,2835,2862],[2718,2781,2880],[2808,2907],[],[2970],[2889,2898],[],[],[],[2826],[],[2817],[],[0]] [(wd5rs,2862)] (S hd5rs (sn 10))
def hd5gs := R10 wd5gs 2736 [[2781,3042],[],[2862],[2790,2808],[2862],[],[2781,2835,2907],[],[2799,2880],[2835],[],[0],[]] [(wd5nv,2880)] (S hd5nv (sn 10))
def hd5fa := R10 wd5fa 2646 [[2745],[2601,2736,2745,2826],[0],[0],[],[2772],[2727,2754],[2772,2799],[],[2826],[],[2817,2898],[2781],[2763],[],[]] [(wd5gr,2601),(wd5gs,2736)] (S hd5gr (S hd5gs (sn 10)))
def hd5cq := R10 wd5cq 2673 [[2628,2718,2790],[2736],[2646,2655],[0],[2646,2817],[2709,2790],[],[2718],[2763],[2826],[2808],[],[2727,2790],[],[],[2781],[],[]] [(wd5fa,2646)] (S hd5fa (sn 10))
def hd58t := R10 wd58t 2502 [[2673,2691],[2601,2700],[],[2727,2763],[2673],[0],[],[2610,2664],[],[2673],[2655,2781],[],[2610],[2592],[2817],[2799],[]] [(wd5cq,2673)] (S hd5cq (sn 10))
def hd5ek := R10 wd5ek 2655 [[2619],[2691],[2790],[2772,2808,2916],[],[2736],[2808,2862],[2781],[],[],[2799],[2691],[]] [] (sn 10)
def hd5h0 := R10 wd5h0 2826 [[2718,2916],[2772,2790],[2727,2826,2907],[2781],[2844],[],[],[],[],[2790],[2844],[]] [] (sn 10)
def hd5cw := R10 wd5cw 2835 [[2745,2781],[2655,2673],[0],[2781],[2673,2709],[],[2826,2853],[0],[2799],[2772],[2799],[2880,2898],[],[],[]] [(wd5ek,2655),(wd5h0,2826)] (S hd5ek (S hd5h0 (sn 10)))
def hd59v := R10 wd59v 2691 [[2673,2736],[2691],[2628,2799],[2745],[],[],[2646,2700],[2637,2835],[2601],[2754],[2691,2745],[],[2700],[],[0],[2682,2718],[],[2772],[]] [(wd5cw,2835)] (S hd5cw (sn 10))
def hd55r := R10 wd55r 2628 [[2610,2700],[2502],[],[2664,2673],[2520],[2502,2592,2637,2673],[0],[],[2682,2763],[2673],[2475],[],[],[2529,2691],[2682],[],[0],[2592],[2655],[]] [(wd58t,2502),(wd59v,2691)] (S hd58t (S hd59v (sn 10)))
def hd4yl := R10 wd4yl 2529 [[2484],[2475,2565],[2439,2601],[2457,2628],[2475,2691],[2610,2619],[],[2700],[],[2628,2709],[0],[],[],[2592],[],[]] [(wd55r,2628)] (S hd55r (sn 10))
def hd4vm := R10 wd4vm 2457 [[2376,2466],[2448],[],[2529],[2457,2529],[2412,2493,2718],[0],[2529],[2538,2601],[2556,2691],[],[],[],[2502],[],[0]] [(wd4zk,2412),(wd4yl,2529)] (S hd4zk (S hd4yl (sn 10)))
def hd4tm := R10 wd4tm 2493 [[2412,2466],[2448],[2394,2511,2556],[2349],[2493,2538],[2592],[2727],[2529],[],[],[2439],[],[2475],[],[2385],[]] [] (sn 10)
def hd4sy := R10 wd4sy 2304 [[2394,2448,2493],[2466],[2457],[2493],[2484],[],[2376,2448],[2358,2448,2484],[],[],[],[2457,2538],[0],[2367,2403,2556],[2475],[],[2448],[2538],[],[],[0]] [(wd4vm,2457),(wd4tm,2493)] (S hd4vm (S hd4tm (sn 10)))
def hd58y := R10 wd58y 2520 [[2655],[2619],[2601,2673,2682,2817],[],[2637,2682],[2673,2700],[],[],[2754],[],[],[2637],[2709],[2664],[]] [] (sn 10)
def hd53g := R10 wd53g 2502 [[2502,2628,2718],[2646,2700],[2565],[2565],[2493],[],[2502,2592],[2592],[2754],[2520,2646,2691],[0],[],[2646],[],[2673],[],[2511,2547],[],[],[]] [(wd58y,2520)] (S hd58y (sn 10))
def hd4zr := R10 wd4zr 2484 [[2385,2412,2421],[2520],[],[2529],[2493,2502],[2646],[2466,2520,2610],[2682,2700],[],[],[],[2529],[2637,2664],[],[],[0],[]] [(wd53g,2502)] (S hd53g (sn 10))
def hd4to := R10 wd4to 2502 [[2547],[2394],[2502],[2430],[2457,2475],[2601],[2430,2466],[2511,2682],[2394],[2583],[],[],[],[2439,2484],[2511,2574,2673],[],[],[2601],[],[0]] [(wd4zr,2484)] (S hd4zr (sn 10))
def hd4oi := R10 wd4oi 2358 [[2403],[2385],[2340],[2295,2340],[2394,2466],[],[2394,2457],[2367],[],[0],[2322],[2286],[2403],[2421],[2304,2457],[0],[2421,2502],[2394],[],[0]] [(wd4rb,2457),(wd4sy,2304),(wd4to,2502)] (S hd4rb (S hd4sy (S hd4to (sn 10))))
def hd4qd := R10 wd4qd 2376 [[2376,2385],[2448],[],[2349,2430],[2421,2439],[2376],[],[2340,2394],[],[2421,2439],[2502],[],[2412,2511],[],[2475],[],[]] [] (sn 10)
def hd4p9 := R10 wd4p9 2214 [[2304,2376],[2277,2376,2403],[2412],[2448],[2475],[],[0],[2295],[2349,2403,2421],[],[2376],[2502],[2295],[2484],[2349],[],[],[]] [(wd4qd,2376)] (S hd4qd (sn 10))
def hd4nk := R10 wd4nk 2313 [[2268],[2331,2358,2412],[2160,2268],[0],[2376],[2304,2349],[2358],[],[2430],[],[0],[2232,2322],[],[2214,2394],[0],[2295,2340,2367],[2394],[2448],[],[2385],[2403,2448],[],[2394,2466],[],[],[]] [(wd4ot,2160),(wd4oi,2358),(wd4p9,2214)] (S hd4ot (S hd4oi (S hd4p9 (sn 10))))
def hd4k3 := R10 wd4k3 2160 [[2295],[2160,2169],[],[2214,2250,2331],[],[2205],[2304],[],[2187,2259],[2322],[2313],[0],[2214,2304],[2268,2277,2286],[],[2277],[],[],[2331],[2259,2367],[],[2304],[2223],[]] [(wd4nk,2313)] (S hd4nk (sn 10))
def hd4id := R10 wd4id 2169 [[2079,2169],[2196,2205],[2160],[2169],[],[2160,2277],[],[2142,2214],[2214],[2196],[2178],[],[2169],[],[2214],[]] [] (sn 10)
def hd4g3 := R10 wd4g3 2070 [[2088],[2079,2169],[2070,2115,2196],[2097],[2160,2187,2214],[0],[2160,2277],[],[],[],[2133,2214],[2169],[2034,2196],[],[],[2214],[],[],[0]] [(wd4k3,2160),(wd4id,2169)] (S hd4k3 (S hd4id (sn 10)))
def hd4j6 := R10 wd4j6 2259 [[2097,2178],[2106,2115],[2286],[],[2088,2232,2259],[2223,2277],[2160,2304,2313],[2160],[2232],[],[],[],[2169],[],[2268],[2241],[],[],[2277],[2151],[2232],[]] [] (sn 10)
def hd4n2 := R10 wd4n2 2286 [[2223,2241,2304],[2232,2349],[2439],[],[],[],[2295,2313,2367],[],[2142],[2313,2322],[2322],[2304,2403],[],[2277],[2511],[2484],[],[2304,2349],[2331],[2403],[],[],[]] [] (sn 10)
def hd4ek := R10 wd4ek 2097 [[2115],[2160,2196],[2070],[2115],[],[2079,2115],[2160],[2142],[2205],[2196],[2214,2277],[],[2259],[2187,2295],[2313],[2223],[],[2196],[2232,2277,2286],[2214],[],[2214],[],[0],[]] [(wd4n2,2286)] (S hd4n2 (sn 10))
def hd4av := R10 wd4av 2007 [[2016,2043],[2016,2079,2106,2214],[2034,2061],[],[2097],[2070,2151],[0],[2259],[2133],[2079,2133,2259],[2115],[],[2187],[2169],[2160],[],[0],[],[2070,2097,2160],[2106],[2061,2088],[2088],[2223],[],[],[0],[],[],[]] [(wd4g3,2070),(wd4j6,2259),(wd4ek,2097)] (S hd4g3 (S hd4j6 (S hd4ek (sn 10))))
def hd40s := R10 wd40s 1908 [[1845,1881,1917,2016],[],[1989],[],[1926],[1962,2088],[1980],[1908,1935,1989,1998],[1926,2007],[1980,1998,2007,2043],[],[],[0],[],[2034],[2106],[],[2025],[2043,2097],[],[1944],[],[2124],[1989],[],[],[2016],[],[]] [(wd4av,2007)] (S hd4av (sn 10))
def hd3vn := R10 wd3vn 1845 [[1872],[1836,1917,1944],[2025],[1836,1854,1908],[],[1953,2025],[1881],[],[1989],[],[1890,1899,1908],[1971],[1917,1980,2025],[1980,1998],[],[],[0],[1935],[1989],[2052],[2034],[2043],[],[],[0],[],[]] [(wd43n,1980),(wd40s,1908)] (S hd43n (S hd40s (sn 10)))
def hd3op := R10 wd3op 1782 [[1755,1836,1854],[],[1827,1917],[1800],[],[1728],[1782,1809],[1899],[],[],[1800],[1764,1809],[],[1791],[1926],[1773],[1845,1935],[0],[1827,1926,1962],[1881],[1890],[1854],[],[1809],[1899],[],[]] [(wd3vn,1845)] (S hd3vn (sn 10))
def hd3m7 := R10 wd3m7 1737 [[1701,1728,1737],[1638,1683],[],[1773,1809,1827,1953],[],[1755,1773,1845],[],[],[],[],[1782],[1746],[1800],[],[1836],[1692,1782],[1737,1899],[1782,1818,1827,1845],[],[],[],[],[1890],[1800],[],[0],[1764],[]] [(wd3op,1782)] (S hd3op (sn 10))
def hd3fh := R10 wd3fh 1701 [[1665],[1584,1683,1710],[],[1638,1683],[1656,1683,1737],[1611],[1701],[1764],[1845],[1710,1737],[1656],[1710,1764],[1782],[1818],[],[1791,1809],[1800],[],[1791],[1746],[1863,1872,1917],[1719],[],[],[],[0],[],[1746],[1818],[],[1566],[1638],[],[1728,1746],[],[1629],[]] [(wd3m7,1737)] (S hd3m7 (sn 10))
def hd3cq := R10 wd3cq 1566 [[1512,1557,1584,1647],[1602],[1647],[1629],[1737],[],[0],[1593,1629,1692],[1530,1557],[0],[1548,1602,1611],[],[1611,1692],[],[1611],[1656],[1683],[],[1575],[1629],[1701],[],[],[],[1557],[1584,1674],[1557],[1701],[],[1575,1701],[1665],[],[0]] [(wd3d7,1557),(wd3ej,1530),(wd3fh,1701)] (S hd3d7 (S hd3ej (S hd3fh (sn 10))))
def hd3c7 := R10 wd3c7 1593 [[1503,1557,1566],[1557,1620],[1521],[],[1638],[1575],[1620],[1611,1674],[1611,1620,1656],[1692],[],[],[1638,1647,1692],[1593],[1530],[],[1575,1692,1728],[],[0],[1566,1746],[1701],[],[],[],[],[1530,1557],[1548,1575,1593,1611],[1593],[1629],[1683],[],[1548],[],[1521],[],[0],[1611],[1593,1647],[],[1656],[],[0]] [(wd3hz,1692),(wd3dp,1611),(wd3cq,1566)] (S hd3hz (S hd3dp (S hd3cq (sn 10))))
def hd3bl := R10 wd3bl 1494 [[1458,1503,1539,1593],[1629,1683],[],[],[1440,1647,1710],[1629],[],[],[1539],[1512,1656],[1584,1593,1683],[1602],[1647],[],[1611],[1602,1629],[1485,1620,1656,1737],[1584],[],[1611],[1629],[],[],[1674],[1737],[1557,1710,1782],[],[],[],[],[1494,1611],[],[],[],[],[0]] [(wd3c7,1593)] (S hd3c7 (sn 10))
def hd4b5 := R10 wd4b5 2079 [[2043],[1953,2007],[2061,2070],[2061],[],[2025,2079],[2214],[2070],[2088],[],[1980],[],[2079],[2088],[2124,2214],[],[]] [] (sn 10)
def hd42c := R10 wd42c 1908 [[1881],[2007],[1944,1989],[1980],[1899,2043],[1998,2034],[],[],[1980,1989,2079],[1890,2151],[2061],[1944],[2052],[2160],[2007,2088,2169],[],[2268],[1953],[],[],[],[2115],[],[0],[1953,1998,2016],[],[],[1980],[]] [(wd4b5,2079)] (S hd4b5 (sn 10))
def hd3wu := R10 wd3wu 1917 [[2034],[1863,1998],[1881,1899,1980,2025],[],[1908],[],[],[1935,1980],[],[1908,1926,1953],[0],[],[1962],[],[1890],[1863,1872],[1917],[1926],[1881],[],[1872,1881,2016],[],[],[]] [(wd42c,1908)] (S hd42c (sn 10))
def hd3vs := R10 wd3vs 1989 [[1881],[1944,1980],[1863,1872,1935,1944],[1818,1962],[1899,1953],[],[],[1989],[],[1854],[],[1944,1971],[],[1872,1881,1890],[],[1890],[2070],[],[1971],[1890],[],[1971],[1881,1890],[],[1935],[],[]] [] (sn 10)
def hd3ov := R10 wd3ov 1845 [[1737],[1737,1899],[1800],[1800],[1881],[1791,1809],[1872,2007],[],[1845,1890,1899],[],[],[],[1827,1989],[1845,1908,1917],[1890],[1863],[1827],[1818],[1863,1872],[],[],[1917],[],[0],[0],[1935],[]] [(wd3wu,1917),(wd3vs,1989)] (S hd3wu (S hd3vs (sn 10)))
def hd3jk := R10 wd3jk 1755 [[1656],[1728],[1701,1710],[],[1764],[1728],[1728,1809],[1728],[1701,1773],[],[1764],[1782,1800],[1881],[],[],[1773,1836,1845],[1827,1890],[1791],[1719],[1899],[],[],[],[0]] [(wd3ov,1845)] (S hd3ov (sn 10))
def hd3ht := R10 wd3ht 1719 [[1539,1611,1620,1665],[1656],[],[1665,1683,1755],[1665,1683,1728],[1692],[1683],[],[1683],[1764,1773],[1737,1791],[],[1773],[],[1737,1746],[],[1809],[1782,1800],[],[1728,1764],[],[1764],[1791,1989],[],[1800],[],[],[1701],[],[0],[1728],[],[1728],[]] [(wd3jk,1755)] (S hd3jk (sn 10))
def hd3dz := R10 wd3dz 1620 [[1584,1593],[],[1557,1584,1665],[1593],[1548],[1674],[1692,1728],[],[1674,1791],[1764,1791],[1665,1764],[1737,1773],[1773],[],[],[1764],[1782],[],[1710],[1737,1800],[],[],[],[],[1593,1683],[1638],[1638,1701,1719],[],[1548],[1647],[1746],[1683],[1746],[],[0],[1656],[1701],[]] [(wd3ht,1719)] (S hd3ht (sn 10))
def hd31e := R10 wd31e 1323 [[1323,1332],[1440],[1386],[1440],[1314,1431],[1485],[1386],[1485,1566],[1458],[1431,1503],[1440],[1512],[1368,1431,1602],[1494,1611],[0],[1485,1512,1548],[1503],[],[],[1512,1674],[],[1683],[1575,1602,1620],[1539,1584],[1602,1611,1638],[],[1584],[],[1566,1647],[],[],[],[],[0],[1548],[1584],[],[1458,1629],[],[],[],[],[1422],[],[1359],[]] [(wd3bl,1494),(wd3dz,1620)] (S hd3bl (S hd3dz (sn 10)))
def hd30a := R10 wd30a 1332 [[1323,1404],[0],[1368],[1431],[1431],[1404],[1458,1485],[1467,1476],[],[1467,1512],[1386],[],[1449,1485],[1458],[1440],[1584],[1503],[1539],[1503,1521],[1575],[1584,1638],[1584,1647,1683],[1458],[1629],[],[],[1710],[],[1638],[1557],[],[1530],[1539,1566],[1602,1674],[1575],[],[1611],[],[1629],[],[],[1449,1485],[],[]] [(wd31e,1323)] (S hd31e (sn 10))
def hd2p3 := R10 wd2p3 1170 [[1206,1233,1251,1305,1332],[],[1260,1287],[],[],[1287],[1278,1287],[1260],[],[],[1269],[1260,1278],[1269,1305],[],[],[1233,1305],[1260,1269],[],[1377],[],[1161,1323],[1296],[1341],[1332,1359],[0],[1242,1341,1395],[1350],[1422,1449],[],[],[],[1332],[1377,1386,1440],[1359],[1404],[1422,1467],[],[1386,1458,1476],[1422,1449],[],[],[],[],[],[],[1251],[],[1233],[1269],[1350],[]] [(wd30a,1332)] (S hd30a (sn 10))
def hd2hx := R10 wd2hx 1161 [[1197,1206],[1179],[1170,1215,1224],[1179,1296],[1152,1170],[1260],[1251],[],[0],[1251],[1305],[1278,1341],[1323],[1224,1332],[],[1260,1368],[],[1296],[1296],[],[1386],[],[],[1206,1377],[],[1287],[1215,1251],[1287],[],[1233,1260,1278],[1287],[1305,1341],[1404],[1260,1287,1305,1314],[],[1314],[],[],[1332,1359],[],[1314,1386],[1314],[1350],[1521],[1440],[1440,1458],[1476],[],[],[],[1359],[],[1269],[],[],[]] [(wd2p3,1170)] (S hd2p3 (sn 10))
def hd2nw := R10 wd2nw 1179 [[1170,1215,1287],[1323],[1305,1314],[1305],[1287],[],[],[1260,1305],[],[],[1269],[1323],[1215,1242],[],[1242,1332],[1341,1350,1359],[],[],[1278],[1287,1341,1368],[],[1332],[1251],[1377,1422],[],[1395],[1521],[],[1269,1323,1404],[1314],[1359],[1431],[1422,1440],[],[],[1287,1305],[1359,1377],[],[],[],[1251],[1395,1431],[1341,1368],[],[1314],[],[],[]] [] (sn 10)
def hd2ph := R10 wd2ph 1332 [[1242,1278],[1278],[],[1206,1269,1314],[1269,1287],[1368],[1296],[1314],[],[],[1260],[],[1251,1305],[],[1260],[1314,1377],[1242,1278,1377],[],[1350],[1440],[],[1287,1368],[1323,1341],[],[1377],[1422,1476],[],[1404],[1332],[],[1350],[1341,1386],[1377],[],[],[1287],[1395],[1305],[1359],[]] [] (sn 10)
def hd2kg := R10 wd2kg 1242 [[1161],[1179,1251],[0],[1224,1269,1278,1332],[],[],[1215],[1242],[1332],[1242,1341,1350],[],[1314,1350],[1296,1341],[1296,1350],[1305,1341],[1278],[1359],[1332,1386],[1341],[1377],[1449,1476],[],[],[],[1305,1386],[],[1368,1422],[],[],[],[],[],[1260,1278,1314],[1377],[1332],[],[1341],[],[],[0]] [(wd2nw,1179),(wd2ph,1332)] (S hd2nw (S hd2ph (sn 10)))
def hd2fl := R10 wd2fl 1179 [[1161,1197,1242],[1170,1179,1206],[],[],[],[1251],[1161],[1134,1206],[1224],[1323],[],[1125,1143,1170,1197,1206,1242],[1161,1188,1269],[1206,1278],[],[],[],[],[1107],[1251],[],[1242],[],[1098],[1143],[],[1179,1206,1233,1278],[],[],[],[1287],[],[0],[1179],[1215],[1143],[1197,1260],[],[1215],[1170],[1260],[1215],[]] [(wd2kg,1242)] (S hd2kg (sn 10))
def hd2f2 := R10 wd2f2 1116 [[1152,1179],[1116,1161],[1143,1179],[1143],[1188],[1179,1287],[],[],[1125,1179],[1143,1152],[1188],[1251],[],[],[1107,1116,1197],[],[1269],[1197],[],[1188,1278],[1179,1233],[1386],[],[1251,1260],[1233],[1251],[],[],[1170,1233],[1161,1224],[1224],[],[1233,1242],[1179],[],[1260],[1269],[1215],[],[],[1161],[],[0]] [(wd2fl,1179)] (S hd2fl (sn 10))
def hd2se := R10 wd2se 1197 [[1260],[1251,1287],[1224,1341],[],[1242,1287],[],[1269,1287],[],[1440],[1314,1395,1404],[1305,1377,1395],[],[1260],[1386,1395,1431],[],[],[],[],[],[1350],[1305],[1395,1413],[1314],[],[1440],[1359,1368],[1413,1440,1521],[],[],[1350],[1377,1521],[],[],[],[1251,1404],[1296,1368],[],[],[1314],[1278,1287,1395],[],[],[]] [] (sn 10)
def hd2e8 := R10 wd2e8 1098 [[1107,1152,1170],[1107,1116,1152],[1224],[1089,1143],[1215,1269],[],[1143],[1188],[1188],[1278],[1242],[1314],[1215],[],[1224],[],[0],[1170],[1107,1179],[1089,1188],[],[1161],[1170,1296],[1134,1215],[1242],[],[],[],[1188],[1062,1179,1188],[1170],[1224],[1170],[],[1161,1233],[1242],[1260],[1197],[1206],[1305],[1197,1251,1314,1323,1386],[0],[1305],[],[],[],[1305],[1251],[1386],[1359],[1332,1341],[1287],[],[],[1152],[1260],[],[],[],[1143],[1071],[]] [(wd2f2,1116),(wd2se,1197)] (S hd2f2 (S hd2se (sn 10)))
def hd2jc := R10 wd2jc 1134 [[1143,1161],[1125,1179],[1215],[1278],[1251],[],[1152,1197,1233],[1215,1296],[],[],[1251],[],[1269,1287,1296],[1215],[1233,1260,1323],[1323],[1314],[],[],[],[1314],[1269],[],[],[1125,1197],[],[1125,1224],[1170,1215],[],[1188],[],[1278],[1233,1251],[],[1260],[1224,1296],[1197,1233,1242],[1287,1296,1341],[],[],[],[],[],[]] [] (sn 10)
def hd2br := R10 wd2br 1053 [[1017],[1017,1116],[1026,1080,1098],[],[],[1071],[1125,1170],[1053,1116],[1053],[1161],[1125],[1161,1197],[1134,1179],[0],[1179,1197,1206,1251],[1206],[1242],[1215],[1269],[1134],[1323],[],[1242,1287],[],[1233],[1260,1323,1341],[1179],[],[1242,1278],[],[],[],[1233,1251],[1242],[],[1125,1188,1206],[],[],[1197],[],[1197],[1233],[],[],[],[1125],[1071],[1071],[],[1080],[1080,1152],[1098],[],[1125],[1071,1107],[1107,1134],[],[1107],[],[1098],[]] [(wd2jc,1134)] (S hd2jc (sn 10))
def hd277 := R10 wd277 1017 [[1035,1053],[972,1026,1035],[],[1008,1026],[1026,1080,1089],[1008,1062,1080],[],[],[1035,1098,1143],[],[1035,1071,1098],[],[1107,1197],[],[1098],[1134,1152],[0],[1017,1152],[1197],[1170,1197],[],[1161,1170,1206],[1143,1152,1197],[1170],[],[1242],[],[1224],[1269],[1278,1296],[1278,1305],[],[],[],[1107],[1143],[1269],[1161,1188,1251],[],[],[],[0],[1089],[1134],[1179],[1161],[0],[],[981],[1080,1089],[1071],[],[1098,1152],[0],[],[972],[],[1053,1089],[0],[1035,1053],[],[1044,1089],[1035,1071],[1089],[],[],[1044],[],[],[],[]] [(wd2el,1134),(wd2gu,1206),(wd2hx,1161),(wd2e8,1098),(wd2br,1053)] (S hd2el (S hd2gu (S hd2hx (S hd2e8 (S hd2br (sn 10))))))
def hd1zd := R10 wd1zd 873 [[882,945],[792,909,945],[],[1035],[882],[927],[972,990],[],[],[891],[945],[873,900],[1044],[972],[],[909,945],[945],[],[],[909,927],[918],[],[909],[891,918,1008],[927],[],[873,981],[],[909,954,1044],[927,936,963],[],[1008],[909,990,1098],[1008],[],[981,1017],[981,1008,1062],[],[],[],[],[918,1044],[],[],[936,1053],[954],[1071],[],[],[981,999],[900,927],[1026],[936],[],[],[936,990],[972],[963],[1035],[990,1053],[],[],[],[],[]] [] (sn 10)
def hd1vr := R10 wd1vr 900 [[837,846,891],[],[],[819],[873,891],[0],[936],[855,918],[918,927],[891,918],[936,963],[927],[954,972],[900,945],[],[],[],[],[],[927],[873,891],[],[1008],[954],[927,936,972],[981,1035],[1017],[972,999,1017],[],[1053,1107],[],[],[990],[1008,1071,1098],[],[981],[999],[1053,1080],[],[],[],[],[1017],[],[],[909],[990],[900,918,954],[909,945],[],[],[],[927,963,972],[],[981],[],[1017],[999],[]] [(wd1zd,873)] (S hd1zd (sn 10))
def hd1p4 := R10 wd1p4 801 [[738,837],[819,828,837,855],[792,837],[855],[],[],[801],[],[],[783],[819],[846,873],[837],[882],[918],[],[873],[864],[936],[909],[972],[999],[954,972],[954],[900,972],[],[1017],[],[963],[],[792,801],[783,855],[810,846],[864],[810,855],[864],[],[756],[],[792,873],[],[846,882],[],[873],[],[],[792,801,828],[801,819],[873],[900],[810],[],[837],[909,918],[837],[882],[846],[918],[],[],[],[864],[783,900],[909],[846,900,909],[828,918],[],[873,882],[],[927],[972,999],[900],[972,981],[972],[981],[],[936,1026],[918,981],[],[945,1017],[1044],[],[0],[],[972],[],[],[],[0]] [(wd277,1017),(wd1vr,900)] (S hd277 (S hd1vr (sn 10)))
def hd1hc := R10 wd1hc 648 [[639,648],[684],[],[657,666],[621,711],[657],[657,702],[],[702],[720,729,774],[729],[729],[729,819],[792],[729,783,828],[801],[810],[819],[819],[],[729,792],[792],[],[711],[],[738],[],[783],[801,810],[0],[],[684],[819],[],[729,783],[792,801],[756],[810],[819],[738,801],[774,783,792,882],[738,855],[],[882],[],[],[882,927],[837,864],[855],[855,873],[],[900],[855],[],[855],[918],[873],[],[],[],[837],[],[675],[747,765,774],[765,801,810],[738],[],[783],[],[756],[],[765],[711,873],[],[756,819,837],[],[774,801],[819],[],[783,891],[774,846],[873],[819],[891],[864],[],[855],[],[],[],[774,783],[],[],[],[],[666],[]] [(wd1p4,801)] (S hd1p4 (sn 10))
def hd2vc := R10 wd2vc 1305 [[1206],[1305],[1224],[1278],[1260,1305,1314],[],[1332,1359],[1269,1287,1386],[1314,1350,1395],[1323],[],[1287,1377],[1296],[],[1341],[],[1251],[],[1323,1359,1404],[],[],[1350],[],[],[1269,1296,1404],[1386],[1350,1359],[1341,1350],[],[],[],[1323],[1422],[1368,1413],[1386,1413,1440],[],[1269,1350],[],[1332],[],[1404],[1521],[],[1404],[],[1305],[],[1287],[]] [] (sn 10)
def hd2an := R10 wd2an 1044 [[981,1080],[],[999,1098],[1035,1053],[],[1053,1080],[1044],[1071,1098],[],[],[],[1071],[1026,1035,1107],[990],[1035,1089],[],[1134],[1071,1080],[1017,1089,1161],[],[1152],[],[],[1116],[1035,1206],[1071,1134],[1197],[],[1197],[1143,1179],[1188],[1233],[1188],[],[1170,1188],[1161],[1125,1242],[],[],[],[1125,1197],[],[1161],[1125,1188],[1044,1107,1161],[1116],[1188],[1215],[1125],[1161],[1287],[1206,1305],[],[0],[],[],[1170],[1215],[1269],[],[1008],[],[]] [(wd2vc,1305)] (S hd2vc (sn 10))
def hd25l := R10 wd25l 855 [[927],[882,945,999,1017],[972,1035],[],[990],[981,1044],[],[0],[927,963,1017],[945],[999],[1017],[],[],[963,981,1035],[990],[990],[999],[1098],[954],[],[918,1008,1026,1062],[],[972,1035],[1008],[1017],[1062,1125],[1053],[],[],[963],[990,1143],[1008],[1098],[],[1062],[945,1035],[],[],[1017,1026,1044,1071],[],[],[1017],[1044],[],[927,1026],[],[],[1008],[1017],[954,981,1008],[],[1044],[1116],[],[999],[1053],[],[],[900],[],[972,1017],[972,981,999],[],[],[],[936],[1035],[]] [(wd2an,1044)] (S hd2an (sn 10))
def hd1ol := R10 wd1ol 702 [[756,783,837],[],[756,783,810],[864],[],[],[],[792,810],[873],[792],[],[810],[792],[756,801],[792,801],[864],[909],[828,891],[882,945,963],[],[936],[],[909],[837,864,900],[],[909,927],[927,963],[],[],[945],[855,900],[0],[981],[963,972,981],[981],[],[],[945],[909],[1008],[1071],[],[],[],[765,801,819,846],[],[],[846],[864],[873],[],[],[]] [(wd25l,855)] (S hd25l (sn 10))
def hd1nf := R10 wd1nf 729 [[765],[711,801],[747,774,783],[837,864],[],[774,837],[],[],[819],[765],[],[738,801,900],[738,801,837],[720,774,792,801],[],[891],[810],[900],[],[],[900],[],[846],[783],[],[729],[],[],[],[711,747,774],[765,774],[756,801],[819],[819,837],[819],[],[819],[810],[792,891],[936],[819],[927,954],[],[837,936],[846,909],[],[945],[936,945,963,981],[],[963,1035],[990],[1008],[990,999],[],[990],[999],[],[1008],[],[],[963],[],[],[],[],[783,801],[738,792],[],[],[],[783],[],[783],[]] [] (sn 10)
def hd1km := R10 wd1km 657 [[729],[702],[711,738,747],[],[765],[756,783],[729],[837,855],[],[801],[765],[756,819],[846,864],[],[891],[819],[],[846],[783],[828],[837,846,864],[909],[],[],[],[747],[],[675,729,738],[747,783],[702,729,747],[0],[],[711,747,765,792],[801],[801],[],[],[],[792],[765,774],[801],[810,846,855],[],[756,819],[864,918,954],[846],[837,891],[],[972],[927],[810,945],[873,972],[900,936],[945],[990],[1017],[],[918],[999],[927,981],[1044],[],[],[],[900],[],[],[819],[],[],[855],[],[774,855],[],[774,819],[801],[],[],[],[0],[756],[819],[684,738],[],[783],[846,873],[801],[],[846],[873],[765],[]] [(wd1ol,702),(wd1nf,729)] (S hd1ol (S hd1nf (sn 10)))
def hd1pu := R10 wd1pu 747 [[738,882],[792,801,837],[765],[792],[891],[918],[882,909],[864],[900,954],[909],[855],[891,927,963],[936],[],[990],[],[873,945],[],[],[],[855],[882],[873,900],[972],[],[927],[],[810],[],[864],[819,828],[783,855],[],[],[801,810],[882,918],[],[],[],[792,810],[],[801],[855],[738,891],[],[819],[882],[882],[891,900],[882,900,909,954],[],[],[855],[],[],[954],[909,927,972],[954],[936],[891],[855,927],[981],[981],[],[],[],[918,945],[945],[],[954,963,1026],[],[909],[963],[918],[1044],[1035],[],[909],[909,936],[],[927,972,990],[1008],[],[],[]] [] (sn 10)
def hd1bp := R10 wd1bp 549 [[558],[549],[603],[504,522,603],[],[531],[531,603],[594],[],[558,594,603,612,684],[621],[693],[648],[],[594],[558,585,639],[],[612,648],[558,594,603],[729],[],[],[630],[675],[],[0],[558,630,657],[639],[],[630,648],[],[612],[666,684],[711],[],[],[648,738],[621,693,702],[675,729],[639],[657,711],[0],[648,666],[675,756],[],[],[711],[684],[],[],[],[648],[639],[648,711,756],[693,747],[],[720],[675],[693],[819],[783],[747],[0],[747],[729],[711,747],[747],[783],[765],[837],[747,765],[],[],[783,819],[792],[702],[738,828],[765],[774],[837],[],[],[],[675,711],[684,720],[],[756],[],[711,738],[729],[],[747],[],[648,657],[711],[],[],[585],[594,621],[],[594,630,639,666],[666],[],[],[666],[],[621,630],[],[675],[],[],[],[621],[]] [(wd1hc,648),(wd1km,657),(wd1pu,747)] (S hd1hc (S hd1km (S hd1pu (sn 10))))
def hd2zl := R10 wd2zl 1296 [[1278,1314],[],[1242,1305,1377],[1305,1332],[1341],[],[],[],[1350,1386],[],[1368,1395],[1431],[1377],[1359],[1386,1449],[1431],[1548],[1458],[1449],[1323,1431],[1494],[1521],[],[1386,1521,1575],[1476,1575],[1530],[],[1521,1539],[],[1467],[],[1485,1503,1584],[1530,1539],[],[1620],[1530],[],[1467],[1539],[],[1548],[],[1494],[],[],[]] [] (sn 10)
def hd2gj := R10 wd2gj 1035 [[1116],[1134],[1161],[1125,1161,1179],[],[1152,1170],[],[1125,1179,1233,1278],[1197],[1179],[1296],[],[],[],[1215,1251],[1260],[],[1170,1224],[1197,1278],[1125],[],[1170,1206,1215,1233,1278],[1242],[1332],[1269],[],[1260],[1260,1278],[1269],[1215,1224],[],[1260],[],[1278],[],[1206],[],[],[1278],[1233,1287],[],[1278],[1296],[0],[1179],[1233,1278],[],[1296],[],[]] [(wd2zl,1296)] (S hd2zl (sn 10))
def hd329 := R10 wd329 1359 [[1305,1350,1395],[],[1305,1323],[1287,1296,1314,1350],[1323],[],[],[1323,1332],[1377],[1341,1350,1404],[1377],[1440],[],[1341],[],[1512],[1404],[],[1359],[1350,1413],[1350],[1368,1395],[1305,1404],[],[],[],[1413],[1350,1368,1413],[1422],[],[1341,1377],[],[1404,1413],[1404,1467,1548],[],[],[],[],[1350],[],[1377],[1332],[1251],[],[],[1323],[]] [] (sn 10)
def hd2fy := R10 wd2fy 1134 [[1125,1134],[1098,1170],[1197],[],[1080],[1080],[1062,1125,1206],[1170],[1215],[1143,1161],[1125],[1170,1305],[1179],[1179,1251],[1260,1278],[1215],[],[1224,1233,1269],[1323,1332],[1215,1242,1260,1296],[],[],[1269],[],[],[1278],[1287,1296],[],[1377],[1377],[1251],[1359],[1440],[1422,1440],[],[],[1269],[1224],[],[1242,1269],[1206],[1251,1359],[],[0],[1314],[],[1215],[],[],[],[],[],[]] [(wd329,1359)] (S hd329 (sn 10))
def hd1zs := R10 wd1zs 837 [[972],[891],[855,909],[936,972],[972],[],[891],[918,1026],[882],[954,981],[999],[981],[909],[963],[1053],[],[1044],[936,945,963],[],[],[936],[1026],[1080,1143],[1098],[1053],[1026],[1017,1107],[1107],[1053,1089],[1125,1134],[1035,1125],[0],[1098,1107],[1107,1116],[1170],[],[1224],[1152,1179],[1278],[],[1233],[],[],[0],[],[1071],[1152],[],[999],[999,1026,1080],[1062],[1116],[],[1062],[],[],[1026],[927,972],[954,1008],[990,999,1008],[],[],[],[],[],[]] [(wd2gj,1035),(wd2fy,1134)] (S hd2gj (S hd2fy (sn 10)))
def hd1u3 := R10 wd1u3 846 [[774,801,837],[846,855],[918],[],[882,900],[729,810,846],[747,891],[918],[],[],[],[],[801,900],[792,819],[873],[918],[],[846],[],[],[792],[774,783,828],[],[837,846,882],[],[819,828],[864],[873],[],[],[855,864],[873],[864,882],[846,864],[873],[],[954],[936,963],[837,918,990],[],[],[],[],[936],[927],[972],[],[],[846,927],[855,882],[],[855,945],[],[810,846],[900],[945],[],[855,873,882,927],[900,981],[],[954,963],[909],[981],[],[918],[918,954],[],[],[],[],[882,909],[900,909,936,954],[],[],[],[],[],[],[810],[]] [] (sn 10)
def hd1nn := R10 wd1nn 684 [[774],[684,774,783],[756,783,801,810],[],[756,792],[],[729],[720,756],[],[783],[],[774],[774],[729,738,747,810,819,846],[810],[846,855],[846],[828],[],[783,810],[],[],[],[783],[819],[855],[864,891],[810,837,891],[],[0],[900,909],[837],[810],[927],[900,918],[927,963,1008],[918],[],[918],[927,945,972,981,1008],[981],[],[900,927],[954],[],[],[1017],[954],[1017],[],[918,963],[],[],[846,990],[],[1026],[],[936],[],[],[],[],[],[756],[],[0],[],[],[756],[747,774,783],[747,765],[792],[792],[819,864],[],[774,810],[],[864],[],[],[747,783],[],[774],[819,828],[819,837],[],[],[792],[],[]] [(wd1zs,837),(wd1u3,846)] (S hd1zs (S hd1u3 (sn 10)))
def hd1cc := R10 wd1cc 477 [[540],[486,495,531,540,558,612],[549],[486,549],[540],[612],[],[],[495,540],[522],[],[567],[],[558],[],[504,522],[513,540],[603],[567],[],[486],[],[558,603],[],[567],[522],[522,576,594,612,639],[576,621],[576,630],[594],[612,657],[648],[675],[666],[666],[621,684],[648],[720,801],[],[711,792],[],[783],[],[],[639],[648],[693],[],[],[549],[612,666],[585,630,648],[639,648],[],[630,648,684],[],[630],[],[684],[639,684],[],[666,747],[675,729,738],[],[684],[0],[],[],[],[684],[],[576],[621],[684],[],[],[621],[],[612],[],[594],[585,603],[],[612],[594,612],[],[666],[693],[657,702,729],[],[],[702],[],[603],[],[]] [(wd1nn,684)] (S hd1nn (sn 10))
def hd1gk := R10 wd1gk 531 [[567],[630],[522,612],[],[567,594,630],[],[],[684],[630,639,648,657,666],[612,621,648],[684],[],[],[693,711],[],[666],[],[639,666,729],[720],[657,711],[693],[738,756],[747],[729,738],[],[783],[774,828],[],[],[],[],[666],[720,756],[],[729],[738],[],[675,693,729],[666],[],[],[648,657,774],[684],[],[675],[],[693,702,720],[684,702],[711,738,747],[738],[720],[792],[783,810],[756],[837],[],[720],[747,828],[819],[783],[],[792],[],[],[],[],[],[],[],[],[]] [] (sn 10)
def hd182 := R10 wd182 486 [[477,504,522],[495,504],[468,486],[],[],[],[459],[459],[],[405,513],[441,477,486],[468,504],[522],[],[],[459,513],[432,522,531,549],[],[531],[558,576],[],[],[549,558],[549],[630],[576],[576],[594,612],[],[],[558,585],[549],[594],[],[567],[585],[513,522,576],[],[567],[],[],[0],[558],[468,522],[531],[],[],[450],[450,531,567],[477,495],[0],[486,504,531],[522],[504],[531],[],[513],[],[486,504,531],[531],[],[522,549],[],[558],[540],[],[513],[540,549],[],[540,549,558],[621],[],[549,567],[],[],[558],[531,567,576,603,612],[0],[549],[],[522,576],[621],[],[603],[],[567,594],[],[585,612,621],[594,603],[],[639],[],[603],[567,621],[],[684],[711],[738],[657],[657],[],[],[531,549,603,630],[],[576,585],[],[549,567,585],[603],[630],[639],[],[],[585],[612],[675,720],[648],[630],[],[],[],[],[576],[531,576],[513],[],[603],[513],[549,576,603],[549,558],[],[585],[],[],[],[],[504],[450],[]] [(wd1bp,549),(wd1cc,477),(wd1gk,531)] (S hd1bp (S hd1cc (S hd1gk (sn 10))))
def hd8s := R10 wd8s 108 [[108],[90,99,108],[99,126],[],[117,126],[135],[144,180],[135,162],[],[162],[162,171],[],[180],[153],[198],[180,207],[216],[207,234],[234,252],[],[216,225,243,252],[234,261],[279],[279,315],[],[243,270],[],[252,270],[],[306],[297,306],[315],[],[315],[342],[333,342,360],[324],[351],[369],[396],[387],[],[315],[360],[],[315],[297,378,387],[],[378],[396],[387],[414],[378],[],[],[234,270],[],[279],[],[216,261],[261],[],[243,270,279],[],[],[],[],[],[243],[216,243],[],[288],[279],[252],[279],[],[],[0],[0],[126],[108,126,135],[99,135],[117,135],[153],[],[144],[],[144],[],[],[126,153],[117],[],[144,189],[144,153],[],[189],[],[135],[162],[180],[180,216],[180,189],[],[198],[198],[216],[216],[234,243],[],[],[180,207],[189],[],[171,198],[243],[198,243],[225],[207,216,225],[],[],[225],[234],[234],[225,252,270],[243,252],[306],[],[],[279],[297],[297,333],[],[270,306],[],[279,315],[270],[315],[360],[378],[342,360],[],[369],[387,405],[360],[],[387,414],[],[360,405],[414,432],[351],[396,432],[],[396,423],[396,459,468],[459,486],[],[0],[414,450],[],[],[],[],[405],[396,405,414,432],[],[],[],[441],[],[],[297],[],[],[198,225],[],[207],[],[],[]] [(wdcd,180),(wdb4,126),(wd182,486)] (S hdcd (S hdb4 (S hd182 (sn 10))))
def hdi := R10 wdi 6 [[18],[18],[27],[27,36],[36],[45],[45],[54,81],[54],[],[45,54],[72],[72],[99],[72,108],[72,90],[99],[],[108],[108],[108,135],[117,126,135],[135,153,162],[144],[],[],[171],[],[144],[126,135],[162],[189],[153,189],[],[198],[],[126],[],[],[126],[117,171],[162],[153,189],[144,171],[],[162],[],[171],[180,189],[162,180],[180,216],[216],[189],[243,261],[],[],[225],[234],[207],[252],[234],[],[171,189,198],[216],[171],[207,225,252],[],[216],[],[],[216],[],[216],[],[162,198,207],[],[180,198],[],[],[180],[225],[198,216],[207,234],[234],[198,216,225],[207,243,252],[],[261],[],[],[216,252],[],[],[198],[234,252],[288],[],[225],[],[225,234],[225],[234],[261],[252],[],[243],[279],[288],[252,315],[270],[288],[324],[270],[324],[315],[333],[360],[],[306],[297,306],[],[297],[],[216,225],[207],[],[234],[243],[216,252],[225,252],[234],[270],[225,279],[],[279],[270],[],[252,261],[297],[270,315],[],[288],[288],[288],[315],[360],[315,333],[342,360],[333,351],[],[378],[387],[],[],[],[225],[225,288],[243],[],[315],[315],[243],[324],[],[],[135,144],[126],[],[171],[153,162],[],[162],[189],[],[0],[72,90],[81],[81,99],[99],[90],[117,135],[117],[],[],[],[72,81],[],[72,117],[108],[117,126],[117],[],[90,108,117],[],[],[135],[108,144],[144,153],[144],[162,198],[162],[153],[207],[180],[198],[207,225],[171],[],[225],[],[153,162],[180,198],[198],[180],[171],[180,198,216],[],[],[],[],[153],[],[],[],[90,108],[],[81,90,99],[99],[108,117],[],[117],[126],[153,171],[135,153,162],[],[],[162],[180],[189],[],[135,171,180],[153,162],[144],[],[],[180],[180],[162,207],[162,198],[180],[207,234],[],[225,234],[],[],[],[],[],[],[],[36],[]] [(wd8s,108)] (S hd8s (sn 10))
def hd0 := R10 1 1 [[2,3,4,5,6,7,8,9],[9],[9],[18],[27],[27],[36,45],[45],[54],[54,63],[],[54,72],[72,90],[81],[108],[117],[126],[144],[117,144],[135],[144],[135],[],[],[],[72],[81],[108],[99],[],[],[9],[9,18],[18],[27],[],[],[3,6,9,12],[9],[18],[27,36],[27],[],[],[9],[],[9,18],[18,27],[27],[27,36],[],[27],[],[27],[],[18,27],[27],[27],[],[27,36],[],[36],[],[9,18],[],[18],[27,36],[27,45],[],[18,27,36],[18],[36,45,54],[],[],[63],[72,81],[81],[],[54],[108],[],[],[],[27],[],[9],[9],[18],[27],[36],[36],[36],[],[9],[18],[],[3,6,9,12],[18],[9,18],[18,27],[18,27],[],[27,36],[45],[54],[63],[63],[63],[81],[],[45,63],[54],[45,54],[],[54,72],[],[],[45,54],[],[45],[54,63],[45,72],[81],[],[72,90],[63],[99,108],[],[108],[],[90],[99],[99,126],[],[],[63],[],[27],[],[18,27],[27,36],[36],[36,45,63],[45],[],[0],[54,63],[54,63,72],[63,72],[81,90],[],[81],[],[],[72],[63],[],[72],[],[45,63],[],[81],[81],[],[36],[36],[],[27,36],[27],[36],[54],[54],[],[45],[36],[54,63],[54],[81],[],[54],[45,63],[],[45,63,72],[],[81],[108],[],[63],[],[0],[],[],[9],[18],[18,27],[36],[],[],[9],[18],[9,18,27],[27],[36],[36,45,54],[54],[],[18,36],[54],[63],[],[72],[54],[63,72],[72],[90],[],[72,81],[],[72],[108],[108],[],[45,54],[36,45,54,63],[54],[45,54],[54,72],[72,81,99],[81,90],[117,126],[108],[99,108],[],[144],[117,153],[144],[],[126],[135,144],[153,162],[162,171],[189],[180,198],[],[189,216],[],[189,216],[],[225],[],[153],[189,207],[],[189,225],[],[171],[],[],[],[90,117],[90,108],[90],[108,126],[108],[],[117,126],[153],[],[90,126],[135],[],[],[],[],[],[90],[90],[],[72,99],[90,99],[108],[],[],[],[81],[],[72],[],[45],[72],[81],[],[45],[63,81],[63,72],[72,99],[90],[],[],[81],[],[],[],[72],[],[36],[18],[18],[45,54],[63],[],[],[27],[36,45],[45],[54],[54],[72],[72],[72],[],[27],[54],[45,54],[45,63],[],[],[54],[63],[63,72],[72],[],[]] [(wd3j,45),(wdi,6)] (S hd3j (S hdi (sn 10)))
def hew3 := R12 wew3 473 [[473,495,506],[],[495,517],[],[506],[],[495,561],[495],[484,517],[517,550],[539,550],[],[528,539],[],[],[550],[473],[506,561,572],[528,583],[],[561,594],[627],[594,649],[],[605],[638],[616,627,638,660],[],[],[638,649],[726],[693],[],[693,704],[693],[704],[],[],[693],[649],[726],[726],[682],[],[605],[528],[616,627],[],[627,671],[],[],[],[517,594,605],[],[561],[550,627],[],[616],[],[572,627],[605],[],[],[572],[561],[],[451,528],[539,561,583],[],[484],[],[473],[484,517],[517],[],[506,517,528],[605,616],[638],[],[561,616],[],[561,605],[693],[561,627],[],[],[528],[],[572],[],[594],[],[484,517],[506,539],[528],[],[],[539],[]] [] (sn 12)
def heix := R12 weix 253 [[231,286],[275],[319],[],[275,286],[253],[286,308],[319,341],[352,363],[],[319,352,363],[352,374],[374,396],[],[],[330],[330,396],[407],[],[396],[],[363,385],[352,385],[],[],[385,407],[330],[],[],[407],[],[],[297],[297,352],[341],[374],[330,374],[363,374,407],[],[330],[407],[352,396],[],[429],[396,418,473],[],[],[407,451,473],[],[484],[],[418,495],[],[473,484,495],[0],[],[462,484,495],[],[],[484],[484,495],[517],[484,506,517],[506,528,561],[528,539],[],[],[528],[517],[],[561],[649],[],[561],[517,583],[550,572],[],[],[561],[],[528,539,572],[550,605],[550,660],[528],[528,539,561],[],[],[],[561,572],[583,627],[583,605],[],[561,605],[649],[627,671],[],[671],[],[561,583],[693],[],[693],[],[572],[572],[605],[],[],[],[],[517,594],[572,583,594],[528],[550],[561,583],[616],[],[572],[],[],[],[],[],[374],[418,429],[374],[429],[],[407,418],[341,396],[],[],[418],[396,407,418,440],[462],[440],[],[429],[473],[462,506],[],[407],[],[418,429,451],[451],[],[462],[],[429],[],[462],[418],[],[352,396],[385,407],[],[363,407],[363,429],[],[],[396],[],[],[],[275],[308],[308],[]] [(wew3,473)] (S hew3 (sn 12))
def heb3 := R12 web3 176 [[176],[209],[253],[209,242],[242,264],[264],[275],[253],[264],[319],[286,330],[297,319],[308],[],[],[297],[],[275],[297],[231,264],[275],[297],[253,286],[308],[286,341,352],[],[286,341],[308],[],[297],[297],[308],[319],[319,330],[418],[],[],[275,341],[],[363,374],[308],[341,396],[],[374],[],[363],[],[264,275,297],[308],[297,308,319,330],[341],[264,297,319],[297,330,363],[286,308,352],[297],[297,319,330,341],[341,407],[374],[374],[363],[396,473],[407,418],[429],[429],[],[418],[429,451],[374,407],[407,451],[],[],[462],[],[429],[440],[],[418],[429,451,462,473],[],[440],[429,462,473],[],[],[429,440,451,484],[440,484],[],[451],[],[440],[],[],[],[],[418,473],[418],[],[],[330],[374],[],[330],[],[341,385],[308],[363],[363,396],[396],[418],[],[330],[],[],[],[352],[319,341,374],[],[363,385],[],[374,396],[407,418,451],[396,407],[],[385],[],[],[385],[396,429],[396],[429],[429],[],[],[],[319],[374,396],[],[],[],[],[385],[],[286],[275],[352],[],[297,330],[],[330,341],[374],[374],[385],[],[330],[341],[],[330],[308],[],[],[297,330],[330],[],[308,363],[],[],[286,308],[],[363],[363],[],[],[242,297,319],[308],[],[],[231,330],[264],[308],[308],[341],[352,385],[385],[],[330],[374],[],[],[231],[264,286],[286],[253,275],[275,297,341],[],[],[275],[308],[],[297],[],[]] [] (sn 12)
def hea7 := R12 wea7 176 [[176,209],[0],[220],[253],[198,220],[220],[187,220],[198,242],[253],[],[242,275],[253,264],[],[],[220,264],[308,319],[308],[319],[297,319],[308],[],[319,330],[],[341,374],[],[],[308],[319],[],[275],[253,275,297],[308,319],[319],[286,319,352],[330],[],[],[330,341,374],[374,385],[374,396],[396],[352],[352,374],[418],[],[418],[407],[],[363],[374,385,440],[319],[352,385,396],[407],[407],[],[396,429],[418],[],[396,429,451],[],[],[440,451,473],[],[],[462],[451,484],[517],[451],[495,517,528],[],[539],[506],[517],[506,528],[],[605],[594],[],[550],[462,561],[],[539],[539],[],[],[],[363],[396],[385],[462],[],[363,396],[],[396],[374],[341],[462],[451],[396,429,440],[440,462],[473],[],[385],[],[],[418],[473],[462],[451,462],[484,495,539],[528,539],[],[539],[],[],[495],[],[473,495,517],[517],[473],[],[],[517],[],[],[],[],[319,341,352],[],[],[341,385],[],[363],[385],[],[],[297],[],[],[242],[231],[209,264],[286],[],[]] [(web3,176)] (S heb3 (sn 12))
def he25 := R12 we25 88 [[55,66],[66,88],[88,99],[88,99,110],[99,110,132],[110],[],[],[110],[121,132,154],[],[110],[143],[],[],[99,110,121],[],[121],[99],[],[99,121],[],[121,143,154],[121,132,143],[132],[],[],[],[165],[121],[],[132,154],[132],[143],[165],[143,154,165],[143,165],[],[143,176],[198],[187],[209,220,231],[253],[231],[220],[253],[],[209,220,231],[],[],[],[209],[220],[],[165],[165],[198,209],[209,220],[],[],[209,231],[242],[],[198],[242,297],[],[264],[],[165],[176,198],[],[209],[],[165],[154,176,187],[187],[],[],[],[121],[143],[],[],[],[88,110],[110],[],[110],[99],[110,132],[],[110,121],[132],[],[110,132,143,154],[132,143,187],[143,176],[132,165],[132],[],[154],[],[143],[154,165],[198],[],[165,176],[165,198,231],[176],[187],[],[187,198],[198,209,242],[],[220],[220,242],[231,242],[],[231],[],[242,264],[242],[198,253],[242,253],[],[275],[275],[],[231,297],[286],[275],[308],[319],[286,374],[319],[],[],[253,275],[],[286],[286,308],[],[],[],[187,198],[253],[198,231],[],[220,297],[],[253,264],[],[253],[231],[275,297],[242,286],[],[297],[319],[374],[],[275],[],[176,198,209],[],[209],[],[],[165,176,198,231],[209,253],[],[209],[209],[220],[220,231],[275],[275,286],[253,264,286],[319,330],[],[319],[330],[341],[],[],[],[],[253,264,286],[],[253],[],[220,231,242,253],[286],[264,275,297],[286,308,319,330],[297],[264,286,297,319],[319],[],[297,308],[],[],[],[],[],[],[297,319,330],[297],[],[],[253],[],[297],[264],[],[264,297,319],[],[264],[297,308],[253,297,308],[],[],[341],[330],[319,385],[374],[363],[341],[385],[407],[352],[462],[407,429],[462],[429,473],[],[462,473],[],[451],[],[385,462],[],[],[352,374],[363],[],[352],[],[],[],[286],[],[330],[],[0],[198],[],[],[176,209,220],[209,253],[],[],[],[187,231],[],[],[],[0],[],[154],[154],[143,165,176],[],[209],[220],[],[165],[],[143],[143],[],[121],[132],[154,176],[165,198],[],[187],[],[],[143],[143,165],[132],[],[132],[198],[],[]] [(weix,253),(wea7,176)] (S heix (S hea7 (sn 12)))
def he1o := R12 we1o 66 [[44,55],[77],[],[44],[77],[77,88],[],[77,88],[66,99],[88,110],[99,110,121],[132],[132],[132],[121,132,143,154],[],[154],[143],[132],[],[154],[154],[165],[154,165],[187],[176,187,209,220],[187,198],[165,198,220],[209],[231,242],[220,253],[242],[242,253],[264],[],[231],[],[275],[275,286],[264],[],[286,308,319],[286,319],[264],[297],[275],[308],[330],[],[308],[330],[341,385],[308],[341],[],[330],[374],[297,363,429],[],[],[297],[363],[385],[],[275],[275],[],[231,308],[],[308],[275,330],[],[341],[],[209],[242],[242,286],[],[264,308],[297,341],[308],[330],[],[],[],[],[],[165],[198],[187],[],[198],[209,220],[],[209,231],[187],[198,220,231,242],[],[231],[231],[253],[308],[286],[319],[341],[],[253],[209,253,286],[],[231],[264],[],[],[242,275],[308],[264],[],[275],[275],[],[],[187,209],[209],[],[],[220],[],[187],[176],[176,209,253],[],[],[],[],[143],[121,143],[121],[154],[132],[176],[220],[209],[],[132,143],[132,154],[154],[],[165,176],[154,176],[],[],[],[132,154,187],[165],[154,165,176],[176,198],[198,209],[176,209],[],[220],[220],[242,264],[],[242],[264],[264,308],[],[],[],[],[165],[176],[176,209],[198],[220],[198],[231],[220,231],[],[],[],[],[],[154],[187],[],[132],[132],[132,154],[143],[],[121,143,154,187],[154,165],[],[],[],[],[154,176],[154],[],[154,165],[176],[165,209],[187,198,220],[],[],[187],[231,242],[220,231],[242],[231],[],[209],[209,242,264],[],[242,275],[],[],[242],[],[198],[231],[220],[198],[198],[264],[253],[253,264],[],[],[198,209,220],[198],[187,220],[198],[220,231,242,286],[220],[220],[231],[],[],[209],[],[209],[],[],[220,231,242],[231],[],[],[231,242],[198],[],[],[],[],[99,121],[110,121,143],[143],[],[132],[132],[143],[132],[165,176],[165,198],[],[],[154],[165],[],[121],[110],[132],[176],[],[121,143],[154],[132],[],[132,154,165],[132],[],[],[132,154],[],[],[88],[88,99],[],[99,121],[110],[121],[165],[165],[154],[165],[],[143],[154],[],[99,121],[],[77],[121,143],[],[121],[143],[165],[]] [] (sn 12)
def he0 := R12 1 1 [[2,3,4,5,6,7,8,9,10,11],[11],[11],[22],[],[11],[11],[22],[22],[33],[],[11],[11,22],[22],[],[22],[33],[22,33],[],[22,33],[22],[],[44,55],[44,55],[],[44],[55,66,77],[66],[77],[110],[88],[99,110,121],[99,110],[],[110],[132],[121,132],[176],[],[],[121,143],[154],[],[],[99,121],[110,132],[132],[],[],[99,121,132,143],[],[154],[165],[154],[165,187,209],[187],[176],[],[198],[176,187],[],[],[165],[143,154],[],[165],[187],[220],[231],[],[110,143],[],[],[],[66],[],[77],[],[],[11],[11,22],[22,33],[22],[],[22,33],[22,33],[44],[44,55],[44],[55,66],[],[44,66],[66],[],[66],[66],[77],[],[44],[77],[77,88],[88],[88],[],[],[33],[],[33],[44],[],[22],[44],[55],[55,66],[55,77],[],[66,88],[66,77],[],[88,99,110],[],[],[88],[99],[99],[88],[143],[121],[132],[121,132,143],[165],[198],[165],[165,187,209],[],[165,220],[209],[231],[220,231,242],[],[],[231,242],[209,242,253],[],[],[],[],[],[],[],[132,143,154],[132,143,165],[],[],[132,154],[154],[154],[],[],[176],[154],[],[],[0],[0],[11],[11],[22],[22],[33],[22],[55],[],[11],[22],[],[11],[],[11],[],[11],[22],[],[11],[22],[]] [(we25,88),(we1o,66)] (S he25 (S he1o (sn 12)))
def hf0 := R14 1 1 [[2,3,4,5,6,7,8,9,10,11,12,13],[13],[13],[26],[],[13],[13],[26],[39],[39,52],[],[65],[52,78],[78],[78],[91],[91,104],[117],[104,117],[143],[130,156,169],[104,156],[130,156,169],[],[182],[182],[208],[208,221],[],[],[169],[],[130,156],[],[130,156],[221],[247],[],[],[156],[],[143,156,169],[],[],[143,169],[],[156],[169],[],[],[91,143],[91,130],[],[],[117,130,156],[130],[143],[],[130],[143],[],[130],[143],[156],[169],[],[65],[91],[],[13],[13,26],[26],[39],[52],[52],[52,78],[],[104],[65,78,91],[104],[91],[117],[],[91],[91,104],[],[],[],[],[13],[13,26],[13],[26],[],[13],[26],[],[13],[13,26],[26],[],[],[13],[13],[26],[26],[39],[52],[],[13],[26],[],[13],[],[13],[],[13],[26],[26,39],[39,52],[39],[52,65,78],[52,65],[],[104],[78,104],[91],[91,104],[91,117],[143],[143],[117,143],[156,169],[117,169],[156],[195],[195],[],[156,169],[],[182],[182,208,234],[182],[],[208,247],[208,234],[195],[221,234],[],[],[208,260],[260],[234,260],[299],[260],[299],[338],[],[247],[273,286],[312],[312,351],[286,325],[377],[351],[],[],[312],[],[299,312,351],[273],[312,325,351],[],[],[338],[],[299,312,325,338],[364],[],[],[],[],[299],[],[],[221],[286],[234,260],[247],[],[],[221],[195,221],[],[],[],[],[],[104],[],[91,117],[91,104,117],[],[],[130,156],[],[143],[117,143],[130],[],[117],[182],[130,156,169],[156,195,208],[182],[221],[208],[],[195,208],[],[],[221],[208,221],[221],[247],[260],[],[247],[234,299],[273,286],[247],[],[234],[286],[234,312],[325],[],[],[208,299],[],[],[182,195],[182],[234],[195,221],[234,286],[221,260],[],[260],[273],[286],[],[],[195,221,234],[],[234],[],[],[],[],[104],[],[65],[78],[],[52,65],[65,91],[],[65,78],[],[91],[117],[104],[],[],[39,52],[65],[],[65,78],[65,78],[65],[65,104],[104,130],[104],[],[104],[117,143],[143,156],[130,169,182],[],[],[],[130,156],[],[],[],[91],[],[78],[],[78],[78,104],[65],[],[91],[104],[104],[117,130,156],[],[143],[],[143,156],[],[130,143,169],[156],[],[],[156,169,182],[182,195],[],[195],[],[156,169],[169],[],[195],[182,195,221],[],[195,208],[221],[221,260],[273],[],[247,286],[208,260],[286,312],[351],[273,286],[312],[],[325,351],[],[351],[325,338,390],[],[364],[416],[416],[481],[],[],[],[],[],[221],[],[],[],[39],[52],[65],[],[13],[26],[13,26],[39],[39],[],[26,39],[39],[65],[],[],[13],[26],[]] [] (sn 14)
def hg1 := R18 wg1 2 [[17],[17],[34],[17,34,51],[34],[51,68],[],[51,85],[],[68,85],[85],[119],[119,136],[153],[204],[],[],[102],[102,119],[136],[136],[153],[153,187],[],[153],[],[153],[],[34],[51,68],[51,85],[68,85,102],[],[68,85,102],[],[68],[],[85,119],[136],[102],[102],[119,136],[170],[136],[],[136],[170],[204,221],[204],[187,204],[255],[255],[238],[],[],[],[153],[102],[153],[119,153],[153],[187],[187],[187,221],[],[221],[],[],[],[85,102],[],[68,85,102],[119],[119,136],[136],[],[136],[],[119],[85,119,136],[102,119,153],[136,153],[119],[153],[170,221],[221],[],[187,204],[221,238],[204,221,238],[204,289],[],[255],[],[221],[255,272],[272],[],[],[238],[238,255,272,289],[289],[340],[],[],[238],[],[255],[255],[],[204,238,255],[238],[289],[238],[272,289],[],[],[255],[],[255],[238],[],[],[],[119],[136,170],[187],[170,187,204],[],[],[221],[238],[221],[289],[306],[289,306],[272],[],[],[],[170],[119,136],[],[136,153,170,187],[187],[255],[],[153,170,187],[170,221],[204,255],[204],[],[187,221],[238],[221,255],[],[238],[323],[323],[357],[],[],[170],[],[170],[187],[],[221],[255],[],[187,221],[187,221,238],[],[187,221,238],[],[],[204,255,272],[],[238,289],[221],[272,289],[289,323,374],[289,306],[272],[323],[],[],[272],[],[289],[340,391],[],[323],[],[],[],[],[],[],[204,221],[204],[204,221],[],[],[204,221],[221,272],[],[],[221,238],[221,238],[255,272],[306],[289],[],[238],[272,289],[289],[],[],[272],[],[255],[204],[255],[],[],[136],[187],[],[119],[],[51,85],[119],[85,119],[119],[],[102,119,136],[119],[136],[170],[],[119,136],[],[136],[],[136],[170,187],[187],[],[136],[187],[187],[],[68],[],[34,51],[51],[],[51],[68],[85],[]] [] (sn 18)
def hg0 := R18 1 1 [[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[0],[17],[17],[34],[],[17],[17],[34],[],[17],[17,34],[34],[51],[51],[51],[68],[85],[],[],[17],[17,34],[34],[34],[],[34],[34],[17,34],[51,68],[],[],[68],[85],[],[17],[17,34],[34,51],[51],[34,51],[68],[],[51,68],[51,68,85],[],[85],[102],[102],[102],[],[],[68,102],[85],[68],[119],[],[],[68],[34,51],[68],[68],[85,102],[68,119],[102],[119],[170],[],[136],[],[85,102],[],[136],[],[51],[85],[68],[],[34,51],[],[],[17],[17,34],[34],[68],[51,68],[68],[102],[68],[85],[102],[119],[136],[170],[],[],[34],[51],[68],[68,85],[],[],[17],[17],[34],[34],[34,51],[51,68],[],[34,51,68,85],[68,85,102],[68],[119],[119],[],[68,85,102],[],[51,119],[],[119],[136,153],[170],[187],[153,170],[],[],[119],[],[85,102,119],[136],[136],[153,170],[119,136],[170,187,204],[153,170],[],[221],[221],[],[170],[],[187],[204],[],[153],[],[136,153],[187],[],[],[136],[136],[102],[],[119,136],[102,136,170],[],[170],[153],[],[170],[],[],[],[],[68,102,119],[68],[],[85],[119],[102,119],[102,119,136],[119,136],[119,187],[],[153],[170,187],[],[187],[],[136],[153],[153,204],[],[204],[],[136],[],[136,187],[136],[153,170],[187],[238],[221],[255],[221,272],[255,289],[],[289],[],[323],[],[187],[],[],[170],[170],[187],[],[],[],[],[17],[34],[51],[51],[51],[51,68],[68],[],[],[17],[],[17],[],[17],[],[17],[34],[34,51],[51,68],[51,68],[51],[],[51],[],[85],[68],[51,68,85],[119],[],[102,119],[],[102,119,136],[153],[],[136],[],[153],[],[102],[119],[170],[],[51,68],[51],[68],[68],[85],[102],[],[51],[68],[],[17],[34],[],[17],[34],[51,68],[51,68],[],[51],[85],[],[],[17],[34],[51],[34,51],[51],[51,85],[68],[68,85],[],[85,102],[],[],[],[]] [(wg1,2)] (S hg1 (sn 18))

end HQ2

theorem OMA.solution : OMA.R_harshad_quotient_sequences_from_one_terminate_R1.H2 := by
  intro b hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact HQ2.ha0.down (HQ2.digitSum_one 3 (by norm_num))
  · exact HQ2.hb0.down (HQ2.digitSum_one 6 (by norm_num))
  · exact HQ2.hc0.down (HQ2.digitSum_one 9 (by norm_num))
  · exact HQ2.hd0.down (HQ2.digitSum_one 10 (by norm_num))
  · exact HQ2.he0.down (HQ2.digitSum_one 12 (by norm_num))
  · exact HQ2.hf0.down (HQ2.digitSum_one 14 (by norm_num))
  · exact HQ2.hg0.down (HQ2.digitSum_one 18 (by norm_num))
