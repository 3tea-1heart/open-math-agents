import OMAReductions.R_oeis_a007063_R1_H1_R1_H1_R1_H1_R1_H2_R1

-- Problem: oeis-a007063.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1
-- Credit: @parton69
-- Uses: @walterreade, reduction in receipt 156308.
-- Uses: @yi908478-oss for the verified packed iteration, transfer and cover lemmas.
-- Source: https://oeis.org/A007063
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/df73b7cde6c2fee80b690c672b847dfd7dc5db4b/proofs/oeis-a007063.R1.H1.R1.H1.R1.H1.R1.H1.lean (via LTS Wiki)

/- This interval admits just M = 512 and n from 342 to 510.
   The new data are checkpoints at multiples of 16384, packed in base 2^32.
   The longest new path starts at n = 448 with 35592723 updates.
   The kernel recomputes between the supplied values and checks the final hit. -/

namespace Kim

def f0 (n x : Nat) : Nat :=
  Nat.add (Nat.mul 2 (Nat.sub n x)) (Nat.sub (Nat.mul 2 (Nat.sub x n)) 1)

def go : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | t+1, n, x => go t (n+1) (f0 n x)

/-- One triangular update on all lanes at once. Bit 31 records which side
of the moving diagonal each value is on. -/
def tick (o m x : Nat) : Nat :=
  let k := Nat.shiftLeft o 31
  let l := Nat.sub k o
  let d := Nat.sub (Nat.add x k) (Nat.add m o)
  let p := Nat.land d k
  let f := Nat.shiftRight p 31
  let v := Nat.land (Nat.xor d (Nat.sub l (Nat.sub p f))) l
  Nat.lor (Nat.shiftLeft v 1) f

theorem scalar_tag (d : Nat) (hd : d < 2 ^ 32) :
    (d &&& 2 ^ 31) = if d < 2 ^ 31 then 0 else 2 ^ 31 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases hi : 31 = i
  · subst i
    by_cases e : d < 2 ^ 31
    · simp only [e, if_true, Nat.testBit_lt_two_pow e, Bool.false_and, Nat.zero_testBit]
    · have ht := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_gt e) hd
      simp only [e, if_false, ht, Nat.testBit_two_pow, Bool.true_and]
  · split <;> simp only [Nat.testBit_two_pow,hi,decide_false,Bool.and_false,Nat.zero_testBit]

theorem scalar_compl (w : Nat) (hw : w < 2 ^ 31) :
    ((2 ^ 31 - (w + 1)) ^^^ (2 ^ 31 - 1)) = w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_succ hw, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 31
  · cases w.testBit i <;> simp [hi]
  · have hz := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw
      (Nat.pow_le_pow_right (by decide : 2 > 0) (Nat.le_of_not_gt hi)))
    simp [hi,hz]

theorem scalar_fields (m x : Nat) (hm : m < 2^29) (hx : x ≤ 2*m) :
    let d := x + 2^31 - (m+1)
    let p := d &&& 2^31
    let f := p >>> 31
    let v := (d ^^^ ((2^31-1) - (p-f))) &&& (2^31-1)
    (p = 0 ∨ p = 2^31) ∧ f < 2 ∧ v < 2^31 ∧ 2*v + f = f0 m x := by
  intro d p f v
  have hd : d < 2^32 := by dsimp [d]; omega
  have pd : p = if d < 2^31 then 0 else 2^31 := scalar_tag d hd
  have defv : v = (d ^^^ ((2^31-1) - (p-f))) % 2^31 := Nat.and_two_pow_sub_one_eq_mod _ _
  have ds : d = x + 2^31 - (m+1) := rfl
  have vf : v < 2^31 := defv.symm ▸ Nat.mod_lt _ (by decide)
  refine ⟨?_,?_,vf,?_⟩
  · rw [pd]; split <;> simp
  · unfold f
    rw [pd]
    split <;> decide
  · simp only [f0,Nat.add_eq,Nat.sub_eq,Nat.mul_eq]
    by_cases lt : d < 2^31
    · have hp : p = 0 := pd.trans (if_pos lt)
      have hf : f = 0 := by unfold f; rw [hp]; decide
      have eq : d = 2^31 - ((m-x)+1) := by omega
      have hsmall : m-x < 2^31 := by omega
      rw [hp,hf,Nat.sub_zero,eq,scalar_compl _ hsmall,
          Nat.mod_eq_of_lt hsmall] at defv
      omega
    · have hp : p = 2^31 := pd.trans (if_neg lt)
      have hf : f = 1 := by unfold f; rw [hp]; decide
      have eq : d = 2^31 + (x-m-1) := by omega
      have hsmall : x-m-1 < 2^31 := by omega
      rw [hp,hf,Nat.sub_self,Nat.xor_zero,eq,Nat.add_mod_left,Nat.mod_eq_of_lt hsmall] at defv
      omega

theorem tick_one (m x : Nat) (hm : m < 2^29) (hx : x ≤ 2*m) :
    tick 1 m x = f0 m x := by
  obtain ⟨_,hf,_,he⟩ := scalar_fields m x hm hx
  simp only [tick,Nat.shiftLeft_eq',Nat.shiftRight_eq',Nat.sub_eq,Nat.add_eq,
    Nat.land_eq,Nat.lor_eq,Nat.xor_eq,show (1 : Nat) <<< 31 = 2^31 by decide]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (i := 1) hf,Nat.shiftLeft_eq,Nat.mul_comm]
  exact he

/-- Append a low 32-bit lane. -/
def join (a b : Nat) := a + 4294967296 * b

theorem split (x : Nat) : x = join (x % 2^32) (x / 2^32) :=
  (Nat.mod_add_div x (2^32)).symm

theorem lo {a : Nat} (b : Nat) (ha : a < 2^32) : join a b % 2^32 = a := by
  unfold join
  omega

theorem hi {a : Nat} (b : Nat) (ha : a < 2^32) : join a b / 2^32 = b := by
  unfold join
  omega

theorem join_and {a c : Nat} (b d : Nat) (ha : a < 2^32) (hc : c < 2^32) :
    (join a b &&& join c d) = join (a &&& c) (b &&& d) := by
  conv => lhs; rw [split (join a b &&& join c d), Nat.and_mod_two_pow, Nat.and_div_two_pow, lo b ha, lo d hc, hi b ha, hi d hc]

theorem join_xor {a c : Nat} (b d : Nat) (ha : a < 2^32) (hc : c < 2^32) :
    (join a b ^^^ join c d) = join (a ^^^ c) (b ^^^ d) := by
  conv => lhs; rw [split (join a b ^^^ join c d), Nat.xor_mod_two_pow, Nat.xor_div_two_pow, lo b ha, lo d hc, hi b ha, hi d hc]

theorem join_or {a c : Nat} (b d : Nat) (ha : a < 2^32) (hc : c < 2^32) :
    (join a b ||| join c d) = join (a ||| c) (b ||| d) := by
  conv => lhs; rw [split (join a b ||| join c d), Nat.or_mod_two_pow, Nat.or_div_two_pow, lo b ha, lo d hc, hi b ha, hi d hc]

theorem join_shift {a b : Nat} (hb : b % 2^31 = 0) :
    (join a b >>> 31) = join (a >>> 31) (b >>> 31) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  unfold join
  omega

theorem join_sub {a b c d : Nat} (h : c ≤ a) (h' : d ≤ b) :
    join a b - join c d = join (a-c) (b-d) := by
  unfold join
  omega

theorem join_add (a b c d : Nat) :
    join a b + join c d = join (a+c) (b+d) := by
  unfold join
  omega

theorem join_shl (a b n : Nat) : (join a b <<< n) = join (a <<< n) (b <<< n) := by
  simp only [join, Nat.shiftLeft_eq, Nat.add_mul, Nat.mul_assoc]

theorem tick_expand (o m x : Nat) :
    tick o m x =
    (let k := o <<< 31
     let l := k - o
     let d := x+k-(m+o)
     let p := d &&& k
     let f := p >>> 31
     let v := (d ^^^ (l-(p-f))) &&& l
     (v <<< 1) ||| f) := rfl

theorem mask_ok (o d : Nat) :
    let k := o <<< 31
    let p := d &&& k
    p - (p >>> 31) ≤ k - o ∧ p % 2^31 = 0 := by
  dsimp only
  have h := @Nat.and_le_right d (o <<< 31)
  rw [Nat.shiftRight_eq_div_pow, Nat.and_mod_two_pow]
  rw [Nat.shiftLeft_eq] at *
  have ho : o * 2^31 % 2^31 = 0 := by omega
  rw [ho, Nat.and_zero]
  omega

/-- Separation of the low lane. The upper packed difference is nonnegative,
and its selected flag bits have zero low 31 bits. Thus subtraction and
right shift preserve the lane boundary. -/
theorem tick_join (m x O M X : Nat) (hm : m < 2^29) (hx : x ≤ 2*m)
    (hM : M + O ≤ O <<< 31) :
    tick (join 1 O) (join m M) (join x X) = join (tick 1 m x) (tick O M X) := by
  simp only [tick_expand]
  let k : Nat := 1 <<< 31
  let K : Nat := O <<< 31
  let a := x + k - (m+1)
  let A := X + K - (M+O)
  let p := a &&& k
  let f := p >>> 31
  have hk : k = 2147483648 := rfl
  have ha : a < 2^32 := by unfold a; omega
  have h1 := mask_ok 1 a
  have h2 := mask_ok O A
  have hp : p ≤ k := Nat.and_le_right
  have hf : f ≤ p := by unfold f; rw [Nat.shiftRight_eq_div_pow]; omega
  have hF : ((A &&& K) >>> 31) ≤ (A &&& K) := by
    rw [Nat.shiftRight_eq_div_pow]; omega
  have hq : (a ^^^ (k - 1 - (p - f))) < 2^32 := Nat.xor_lt_two_pow ha (by omega)
  have hv := @Nat.and_le_right (a ^^^ (k - 1 - (p - f))) (k-1)
  have hu : ((a ^^^ (k - 1 - (p - f))) &&& (k-1)) <<< 1 < 2^32 := by
    rw [Nat.shiftLeft_eq]; omega
  rw [join_shl, join_sub (show 1 ≤ k by omega) (show O ≤ K by omega),
      join_add, join_add, join_sub (show m+1 ≤ x+k by omega) (show M+O ≤ X+K by omega),
      join_and _ _ ha (show k < 2^32 by omega), join_shift h2.2, join_sub hf hF,
      join_sub h1.1 h2.1, join_xor _ _ ha (show k-1-(p-f) < 2^32 by omega),
      join_and _ _ hq (show k-1 < 2^32 by omega), join_shl,
      join_or _ _ hu (show f < 2^32 by omega)]

theorem f0_bound (n x : Nat) (hx : x ≤ 2*n) : f0 n x ≤ 2*(n+1) := by
  change 2 * (n-x) + (2 * (x-n)-1) ≤ 2 * (n+1)
  omega

theorem go_add (s t m x : Nat) :
    go (s + t) m x = go t (m+s) (go s m x) := by
  induction s generalizing m x with
  | zero => simp [go]
  | succ s ih =>
    rw [Nat.succ_add, go, go, ih, show m+1+s=m+s.succ by omega]

def ones : Nat → Nat
  | 0 => 0
  | k+1 => join 1 (ones k)

def grid : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k+1, b, m => join m (grid k b (m+b))

theorem grid_add (k b m t : Nat) :
    grid k b m + ones k * t = grid k b (m+t) := by
  induction k generalizing m with
  | zero => simp [grid, ones]
  | succ k ih =>
    rw [grid, ones, grid, show m+t+b=m+b+t by omega, ← ih]
    simp only [join, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_assoc]
    omega

theorem grid_bound (k b m : Nat) (h : m+b*k < 2^29) :
    grid k b m + ones k ≤ ones k <<< 31 := by
  induction k generalizing m with
  | zero => simp [grid, ones]
  | succ k ih =>
    rw [Nat.mul_succ] at h
    have := ih (m+b) (by omega)
    rw [grid, ones, join_add, join_shl]
    change join _ _ ≤ join 2147483648 _
    unfold join
    omega

def sweep : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, X => X
  | t+1, O, M, X => sweep t O (Nat.add M O) (tick O M X)

theorem sweep_join (t k b m x X : Nat) (h : m+b*(k+1)+t < 2^29) (hx : x ≤ 2*m) :
    sweep t (ones (k+1)) (grid (k+1) b m) (join x X) =
      join (go t m x) (sweep t (ones k) (grid k b (m+b)) X) := by
  induction t generalizing m x X with
  | zero => rfl
  | succ t ih =>
    have hg := grid_bound k b (m+b) (by rw [Nat.mul_succ] at h; omega)
    have hm : m < 2^29 := by omega
    rw [sweep, sweep, go]
    have plus (r u : Nat) : Nat.add (grid r b u) (ones r) = grid r b (u+1) := by
      simpa using grid_add r b u 1
    rw [plus, plus, show m+b+1=m+1+b by omega]
    have hh : tick (ones (k+1)) (grid (k+1) b m) (join x X) =
        join (f0 m x) (tick (ones k) (grid k b (m+b)) X) := by
      rw [ones, grid, tick_join _ _ _ _ _ hm hx hg, tick_one m x hm hx]
    rw [hh, ih _ _ _ (by omega) (f0_bound m x hx)]

/-- The packed initial vector includes one extra checkpoint at the top.
For each lane, compare its computed endpoint with the start of the next
lane. The last checkpoint is compared directly with y. -/
def valid : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, X, _, y => X % 2^32 == y
  | k+1, b, m, X, Y, y =>
    decide (X % 2^32 ≤ 2*m) && (Y % 2^32 == X / 2^32 % 2^32) &&
      valid k b (m+b) (X / 2^32) (Y / 2^32) y

theorem go_bound (b m x : Nat) (hx : x ≤ 2*m) : go b m x ≤ 2*(m+b) := by
  induction b generalizing m x with
  | zero => exact hx
  | succ b ih =>
    rw [go, show m+b.succ = m+1+b by omega]
    exact ih _ _ (f0_bound m x hx)

theorem chain (k b m X y : Nat) (hm : m+b*k+b < 2^29)
    (h : valid k b m X (sweep b (ones k) (grid k b m) X) y = true) :
    go (b*k) m (X % 2^32) = y := by
  induction k generalizing m X with
  | zero => simpa [go, valid] using h
  | succ k ih =>
    rw [valid, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hx,he⟩,ht⟩ := h
    have hh : sweep b (ones (k+1)) (grid (k+1) b m) X =
      join (go b m (X % 2^32)) (sweep b (ones k) (grid k b (m+b)) (X / 2^32)) := by
      conv => lhs; arg 4; rw [split X]
      exact sweep_join b k b m _ _ hm hx
    have hu : go b m (X % 2^32) < 2^32 := by
      have := go_bound b m _ hx
      omega
    rw [hh, lo _ hu] at he
    rw [hh, hi _ hu] at ht
    rw [Nat.mul_succ] at hm
    rw [Nat.mul_succ, Nat.add_comm, go_add, he]
    exact ih _ _ (by omega) ht

theorem sweep_add (s t o m x : Nat) :
    sweep (s+t) o m x = sweep t o (m+o*s) (sweep s o m x) := by
  induction s generalizing m x with
  | zero => simp [sweep]
  | succ s ih =>
    rw [Nat.succ_add, sweep, sweep, ih, Nat.mul_succ, Nat.add_eq,
      show m+o+o*s=m+(o*s+o) by omega]

def fast : Nat → Nat → Nat → Nat → Nat
  | 0, o, m, x => tick o m x
  | i+1, o, m, x => fast i o (Nat.add m (Nat.shiftLeft o i)) (fast i o m x)

theorem fast_spec (i o m x : Nat) :
    fast i o m x = sweep (2^i) o m x := by
  induction i generalizing m x with
  | zero => rfl
  | succ i ih =>
    rw [fast, Nat.pow_succ, Nat.mul_two, sweep_add, ih, ih]
    simp only [Nat.add_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq]

def verify (k i m x X y : Nat) : Bool :=
  let b := 2^i
  decide (m+b*k+b < 2^29) && (X % 2^32 == x) &&
    valid k b m X (fast i (ones k) (grid k b m) X) y

theorem verified (k i m x X y : Nat) (h : verify k i m x X y = true) :
    go (2^i*k) m x = y := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, fast_spec] at h
  rw [← h.1.2]
  exact chain k _ _ X _ h.1.1 h.2

def short : Nat → Nat → Nat → Nat
  | 0, m, x => f0 m x
  | i+1, m, x => short i (Nat.add m (Nat.shiftLeft 1 i)) (short i m x)

theorem short_spec (i m x : Nat) : short i m x = go (2^i) m x := by
  induction i generalizing m x with
  | zero => rfl
  | succ i ih =>
    rw [short, Nat.pow_succ, Nat.mul_two, go_add, ih, ih]
    simp only [Nat.add_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.one_mul]

def rest : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, x => x
  | i+1, t, m, x =>
    if t < 2^i then rest i t m x else rest i (t-2^i) (m+2^i) (short i m x)

theorem rest_spec (i t m x : Nat) (h : t < 2^i) : rest i t m x = go t m x := by
  induction i generalizing t m x with
  | zero =>
    rw [Nat.pow_zero] at h
    have : t = 0 := by omega
    rw [this]; rfl
  | succ i ih =>
    rw [Nat.pow_succ] at h
    rw [rest]
    split
    · exact ih _ _ _ (by omega)
    · rw [ih _ _ _ (by omega), short_spec, ← go_add, show 2^i + (t-2^i)=t by omega]

theorem finish_hit (m x t : Nat) (h : t < 2^14 ∧ rest 14 t m x = m+t) :
    ∃ s, go s m x = m+s :=
  ⟨t, (rest_spec 14 t m x h.1).symm.trans h.2⟩

theorem prepend_hit {t m x y : Nat} (h : go t m x = y)
    (h' : ∃ s, go s (m+t) y = (m+t)+s) : ∃ s, go s m x = m+s := by
  obtain ⟨s,hs⟩ := h'
  exact ⟨t+s, by rw [go_add,h,hs,Nat.add_assoc]⟩


theorem hit342 : ∃ t : Nat, go t 342 6 = 342 + t :=
  finish_hit 342 6 586 (by decide +kernel)

theorem seg343_0 : go 32768 343 12 = 40847 :=
  verified 2 14 343 12 0x9f8f00001d620000000c 40847 (by decide +kernel)
theorem hit343 : ∃ t : Nat, go t 343 12 = 343 + t :=
  prepend_hit seg343_0 <|
  finish_hit 33111 40847 6384 (by decide +kernel)

theorem seg344_0 : go 81920 344 18 = 161617 :=
  verified 5 14 344 18 0x2775100002f59000002820000301300002c0800000012 161617 (by decide +kernel)
theorem hit344 : ∃ t : Nat, go t 344 18 = 344 + t :=
  prepend_hit seg344_0 <|
  finish_hit 82264 161617 2447 (by decide +kernel)

theorem hit345 : ∃ t : Nat, go t 345 24 = 345 + t :=
  finish_hit 345 24 133 (by decide +kernel)

theorem hit346 : ∃ t : Nat, go t 346 30 = 346 + t :=
  finish_hit 346 30 246 (by decide +kernel)

theorem hit347 : ∃ t : Nat, go t 347 36 = 347 + t :=
  finish_hit 347 36 2104 (by decide +kernel)

theorem hit348 : ∃ t : Nat, go t 348 42 = 348 + t :=
  finish_hit 348 42 7034 (by decide +kernel)

theorem hit349 : ∃ t : Nat, go t 349 48 = 349 + t :=
  finish_hit 349 48 2146 (by decide +kernel)

theorem hit350 : ∃ t : Nat, go t 350 54 = 350 + t :=
  finish_hit 350 54 25 (by decide +kernel)

theorem hit351 : ∃ t : Nat, go t 351 60 = 351 + t :=
  finish_hit 351 60 475 (by decide +kernel)

theorem seg352_0 : go 16384 352 66 = 2831 :=
  verified 1 14 352 66 0xb0f00000042 2831 (by decide +kernel)
theorem hit352 : ∃ t : Nat, go t 352 66 = 352 + t :=
  prepend_hit seg352_0 <|
  finish_hit 16736 2831 1893 (by decide +kernel)

theorem hit353 : ∃ t : Nat, go t 353 72 = 353 + t :=
  finish_hit 353 72 416 (by decide +kernel)

theorem hit354 : ∃ t : Nat, go t 354 78 = 354 + t :=
  finish_hit 354 78 8869 (by decide +kernel)

theorem hit355 : ∃ t : Nat, go t 355 84 = 355 + t :=
  finish_hit 355 84 8601 (by decide +kernel)

theorem hit356 : ∃ t : Nat, go t 356 90 = 356 + t :=
  finish_hit 356 90 318 (by decide +kernel)

theorem seg357_0 : go 16384 357 96 = 20952 :=
  verified 1 14 357 96 0x51d800000060 20952 (by decide +kernel)
theorem hit357 : ∃ t : Nat, go t 357 96 = 357 + t :=
  prepend_hit seg357_0 <|
  finish_hit 16741 20952 7065 (by decide +kernel)

theorem hit358 : ∃ t : Nat, go t 358 102 = 358 + t :=
  finish_hit 358 102 4071 (by decide +kernel)

theorem hit359 : ∃ t : Nat, go t 359 108 = 359 + t :=
  finish_hit 359 108 56 (by decide +kernel)

theorem hit360 : ∃ t : Nat, go t 360 114 = 360 + t :=
  finish_hit 360 114 8413 (by decide +kernel)

theorem hit361 : ∃ t : Nat, go t 361 120 = 361 + t :=
  finish_hit 361 120 10870 (by decide +kernel)

theorem hit362 : ∃ t : Nat, go t 362 126 = 362 + t :=
  finish_hit 362 126 655 (by decide +kernel)

theorem hit363 : ∃ t : Nat, go t 363 132 = 363 + t :=
  finish_hit 363 132 6742 (by decide +kernel)

theorem hit364 : ∃ t : Nat, go t 364 138 = 364 + t :=
  finish_hit 364 138 1604 (by decide +kernel)

theorem seg365_0 : go 49152 365 144 = 90914 :=
  verified 3 14 365 144 0x163220000ee0e000022ac00000090 90914 (by decide +kernel)
theorem hit365 : ∃ t : Nat, go t 365 144 = 365 + t :=
  prepend_hit seg365_0 <|
  finish_hit 49517 90914 21 (by decide +kernel)

theorem hit366 : ∃ t : Nat, go t 366 150 = 366 + t :=
  finish_hit 366 150 162 (by decide +kernel)

theorem hit367 : ∃ t : Nat, go t 367 156 = 367 + t :=
  finish_hit 367 156 396 (by decide +kernel)

theorem hit368 : ∃ t : Nat, go t 368 162 = 368 + t :=
  finish_hit 368 162 229 (by decide +kernel)

theorem hit369 : ∃ t : Nat, go t 369 168 = 369 + t :=
  finish_hit 369 168 499 (by decide +kernel)

theorem hit370 : ∃ t : Nat, go t 370 174 = 370 + t :=
  finish_hit 370 174 2156 (by decide +kernel)

theorem hit371 : ∃ t : Nat, go t 371 180 = 371 + t :=
  finish_hit 371 180 593 (by decide +kernel)

theorem hit372 : ∃ t : Nat, go t 372 186 = 372 + t :=
  finish_hit 372 186 1008 (by decide +kernel)

theorem hit373 : ∃ t : Nat, go t 373 192 = 373 + t :=
  finish_hit 373 192 1817 (by decide +kernel)

theorem seg374_0 : go 1228800 374 198 = 1467559 :=
  verified 75 14 374 198 0x1664a7002138cc001673a9001cf0ed001e39090018ff420006b1f400002f190016a853001ee3e00015ad1c000c9716000045c70013d5db00165b2d000eb1a4001bc177001bdacc0014ac640019cdbb0005b3b4000b6c200017f59e00167dea000ed0a50006696200039c490009d0a5000abdd7000025940008f3180003e4e1000fd2e30008be410008574e00136844000edee60001d66b0000e3ad000a7a960009c4f200093f050008803900053c54000a1d6b000a49de0009199800053ff60009849d00089a6d000a1dd200007673000666080007ee6400009c5a000553290000ecfd00033b750001654800047d930002f1e40001e3ea000306bc0001ee2b0003183e00014ca80003902100005cdc000285c500019097000160880000242b0000845e00008edf00002bc0000000c6 1467559 (by decide +kernel)
theorem hit374 : ∃ t : Nat, go t 374 198 = 374 + t :=
  prepend_hit seg374_0 <|
  finish_hit 1229174 1467559 14582 (by decide +kernel)

theorem seg375_0 : go 16384 375 204 = 31733 :=
  verified 1 14 375 204 0x7bf5000000cc 31733 (by decide +kernel)
theorem hit375 : ∃ t : Nat, go t 375 204 = 375 + t :=
  prepend_hit seg375_0 <|
  finish_hit 16759 31733 3759 (by decide +kernel)

theorem hit376 : ∃ t : Nat, go t 376 210 = 376 + t :=
  finish_hit 376 210 628 (by decide +kernel)

theorem hit377 : ∃ t : Nat, go t 377 216 = 377 + t :=
  finish_hit 377 216 4423 (by decide +kernel)

theorem hit378 : ∃ t : Nat, go t 378 222 = 378 + t :=
  finish_hit 378 222 304 (by decide +kernel)

theorem hit379 : ∃ t : Nat, go t 379 228 = 379 + t :=
  finish_hit 379 228 612 (by decide +kernel)

theorem hit380 : ∃ t : Nat, go t 380 234 = 380 + t :=
  finish_hit 380 234 330 (by decide +kernel)

theorem hit381 : ∃ t : Nat, go t 381 240 = 381 + t :=
  finish_hit 381 240 103 (by decide +kernel)

theorem seg382_0 : go 163840 382 246 = 34015 :=
  verified 10 14 382 246 0x84df00007f120003a8170000d5fa00020fcd0001754e0000f16100009ae0000017c400003510000000f6 34015 (by decide +kernel)
theorem hit382 : ∃ t : Nat, go t 382 246 = 382 + t :=
  prepend_hit seg382_0 <|
  finish_hit 164222 34015 429 (by decide +kernel)

theorem hit383 : ∃ t : Nat, go t 383 252 = 383 + t :=
  finish_hit 383 252 7750 (by decide +kernel)

theorem hit384 : ∃ t : Nat, go t 384 258 = 384 + t :=
  finish_hit 384 258 674 (by decide +kernel)

theorem hit385 : ∃ t : Nat, go t 385 264 = 385 + t :=
  finish_hit 385 264 2436 (by decide +kernel)

theorem seg386_0 : go 1163264 386 270 = 919966 :=
  verified 71 14 386 270 0xe099e000a84c8000ff969000367ef0009dfc00011fa9f0001c9e6001f8d5d0012383b00136b3300085ce90019154b000ffabe001c0f62001006b500098c510014bf39000fd2f30013e741000f97ba001135830014d7e2000f144b00011829000d8cfc0003b9ca0000f3ed001271bc00105e92000d926b00090be400017375000c1798000c27fa00056e29000f833d000126bd00028d46000f1da70003a93a000add3e00057aee0003558a000ac4e30003ae49000b587e0004ba770003f495000b27fc00069b60000a41f900052b19000240d00003565f000132ce0000a9370005cf6f0005b4b50003abcb000169c20003a70800015ac80000c23a00029b840001b29800026af700020c9b00013ce50000a75d0000ae08000028760000010e 919966 (by decide +kernel)
theorem hit386 : ∃ t : Nat, go t 386 270 = 386 + t :=
  prepend_hit seg386_0 <|
  finish_hit 1163650 919966 11629 (by decide +kernel)

theorem hit387 : ∃ t : Nat, go t 387 276 = 387 + t :=
  finish_hit 387 276 207 (by decide +kernel)

theorem hit388 : ∃ t : Nat, go t 388 282 = 388 + t :=
  finish_hit 388 282 25 (by decide +kernel)

theorem hit389 : ∃ t : Nat, go t 389 288 = 389 + t :=
  finish_hit 389 288 5930 (by decide +kernel)

theorem hit390 : ∃ t : Nat, go t 390 294 = 390 + t :=
  finish_hit 390 294 2062 (by decide +kernel)

theorem seg391_0 : go 16384 391 300 = 27400 :=
  verified 1 14 391 300 0x6b080000012c 27400 (by decide +kernel)
theorem hit391 : ∃ t : Nat, go t 391 300 = 391 + t :=
  prepend_hit seg391_0 <|
  finish_hit 16775 27400 11912 (by decide +kernel)

theorem hit392 : ∃ t : Nat, go t 392 306 = 392 + t :=
  finish_hit 392 306 12444 (by decide +kernel)

theorem hit393 : ∃ t : Nat, go t 393 312 = 393 + t :=
  finish_hit 393 312 210 (by decide +kernel)

theorem hit394 : ∃ t : Nat, go t 394 318 = 394 + t :=
  finish_hit 394 318 1663 (by decide +kernel)

theorem hit395 : ∃ t : Nat, go t 395 324 = 395 + t :=
  finish_hit 395 324 1568 (by decide +kernel)

theorem hit396 : ∃ t : Nat, go t 396 330 = 396 + t :=
  finish_hit 396 330 3138 (by decide +kernel)

theorem hit397 : ∃ t : Nat, go t 397 336 = 397 + t :=
  finish_hit 397 336 158 (by decide +kernel)

theorem seg398_0 : go 49152 398 342 = 89372 :=
  verified 3 14 398 342 0x15d1c000056e10000486600000156 89372 (by decide +kernel)
theorem hit398 : ∃ t : Nat, go t 398 342 = 398 + t :=
  prepend_hit seg398_0 <|
  finish_hit 49550 89372 7336 (by decide +kernel)

theorem hit399 : ∃ t : Nat, go t 399 348 = 399 + t :=
  finish_hit 399 348 9985 (by decide +kernel)

theorem seg400_0 : go 16384 400 354 = 4364 :=
  verified 1 14 400 354 0x110c00000162 4364 (by decide +kernel)
theorem hit400 : ∃ t : Nat, go t 400 354 = 400 + t :=
  prepend_hit seg400_0 <|
  finish_hit 16784 4364 15325 (by decide +kernel)

theorem seg401_0 : go 851968 401 360 = 1396017 :=
  verified 52 14 401 360 0x154d3100057b9200153997000b069200057e8600008b030011980e000328bb000fcad1000aee210006de620001929b0002896600065364000d94110007157b0011b01d0005ea1a000a3f48000a8ccc0006ba98000d17b700053c34000d28eb00076c040002b47900002f500008886f000a187c00049fef000037c50005c0d800092c9e00056b970005b53e000271570004ffd20004bd8b000143dd000610d6000426c40001456100009b700002addf000333b00002b5050001ce0d0000a24000012f450001768400008d1d0000165100000168 1396017 (by decide +kernel)
theorem hit401 : ∃ t : Nat, go t 401 360 = 401 + t :=
  prepend_hit seg401_0 <|
  finish_hit 852369 1396017 9870 (by decide +kernel)

theorem hit402 : ∃ t : Nat, go t 402 366 = 402 + t :=
  finish_hit 402 366 404 (by decide +kernel)

theorem hit403 : ∃ t : Nat, go t 403 372 = 403 + t :=
  finish_hit 403 372 5289 (by decide +kernel)

theorem hit404 : ∃ t : Nat, go t 404 378 = 404 + t :=
  finish_hit 404 378 9202 (by decide +kernel)

theorem hit405 : ∃ t : Nat, go t 405 384 = 405 + t :=
  finish_hit 405 384 191 (by decide +kernel)

theorem hit406 : ∃ t : Nat, go t 406 390 = 406 + t :=
  finish_hit 406 390 14024 (by decide +kernel)

theorem hit407 : ∃ t : Nat, go t 407 396 = 407 + t :=
  finish_hit 407 396 35 (by decide +kernel)

theorem hit408 : ∃ t : Nat, go t 408 402 = 408 + t :=
  finish_hit 408 402 717 (by decide +kernel)

theorem hit409 : ∃ t : Nat, go t 409 408 = 409 + t :=
  finish_hit 409 408 6057 (by decide +kernel)

theorem hit410 : ∃ t : Nat, go t 410 414 = 410 + t :=
  finish_hit 410 414 903 (by decide +kernel)

theorem hit411 : ∃ t : Nat, go t 411 420 = 411 + t :=
  finish_hit 411 420 46 (by decide +kernel)

theorem hit412 : ∃ t : Nat, go t 412 426 = 412 + t :=
  finish_hit 412 426 4561 (by decide +kernel)

theorem hit413 : ∃ t : Nat, go t 413 432 = 413 + t :=
  finish_hit 413 432 2530 (by decide +kernel)

theorem hit414 : ∃ t : Nat, go t 414 438 = 414 + t :=
  finish_hit 414 438 6202 (by decide +kernel)

theorem hit415 : ∃ t : Nat, go t 415 444 = 415 + t :=
  finish_hit 415 444 1373 (by decide +kernel)

theorem hit416 : ∃ t : Nat, go t 416 450 = 416 + t :=
  finish_hit 416 450 692 (by decide +kernel)

theorem hit417 : ∃ t : Nat, go t 417 456 = 417 + t :=
  finish_hit 417 456 12405 (by decide +kernel)

theorem hit418 : ∃ t : Nat, go t 418 462 = 418 + t :=
  finish_hit 418 462 619 (by decide +kernel)

theorem hit419 : ∃ t : Nat, go t 419 468 = 419 + t :=
  finish_hit 419 468 2246 (by decide +kernel)

theorem hit420 : ∃ t : Nat, go t 420 474 = 420 + t :=
  finish_hit 420 474 549 (by decide +kernel)

theorem hit421 : ∃ t : Nat, go t 421 480 = 421 + t :=
  finish_hit 421 480 8834 (by decide +kernel)

theorem hit422 : ∃ t : Nat, go t 422 486 = 422 + t :=
  finish_hit 422 486 110 (by decide +kernel)

theorem hit423 : ∃ t : Nat, go t 423 492 = 423 + t :=
  finish_hit 423 492 199 (by decide +kernel)

theorem seg424_0 : go 16384 424 498 = 3812 :=
  verified 1 14 424 498 0xee4000001f2 3812 (by decide +kernel)
theorem hit424 : ∃ t : Nat, go t 424 498 = 424 + t :=
  prepend_hit seg424_0 <|
  finish_hit 16808 3812 520 (by decide +kernel)

theorem hit425 : ∃ t : Nat, go t 425 504 = 425 + t :=
  finish_hit 425 504 211 (by decide +kernel)

theorem hit426 : ∃ t : Nat, go t 426 510 = 426 + t :=
  finish_hit 426 510 9000 (by decide +kernel)

theorem hit427 : ∃ t : Nat, go t 427 516 = 427 + t :=
  finish_hit 427 516 3962 (by decide +kernel)

theorem hit428 : ∃ t : Nat, go t 428 522 = 428 + t :=
  finish_hit 428 522 11479 (by decide +kernel)

theorem hit429 : ∃ t : Nat, go t 429 528 = 429 + t :=
  finish_hit 429 528 464 (by decide +kernel)

theorem hit430 : ∃ t : Nat, go t 430 534 = 430 + t :=
  finish_hit 430 534 662 (by decide +kernel)

theorem hit431 : ∃ t : Nat, go t 431 540 = 431 + t :=
  finish_hit 431 540 114 (by decide +kernel)

theorem hit432 : ∃ t : Nat, go t 432 546 = 432 + t :=
  finish_hit 432 546 802 (by decide +kernel)

theorem hit433 : ∃ t : Nat, go t 433 552 = 433 + t :=
  finish_hit 433 552 1132 (by decide +kernel)

theorem hit434 : ∃ t : Nat, go t 434 558 = 434 + t :=
  finish_hit 434 558 11653 (by decide +kernel)

theorem hit435 : ∃ t : Nat, go t 435 564 = 435 + t :=
  finish_hit 435 564 227 (by decide +kernel)

theorem hit436 : ∃ t : Nat, go t 436 570 = 436 + t :=
  finish_hit 436 570 12262 (by decide +kernel)

theorem hit437 : ∃ t : Nat, go t 437 576 = 437 + t :=
  finish_hit 437 576 805 (by decide +kernel)

theorem hit438 : ∃ t : Nat, go t 438 582 = 438 + t :=
  finish_hit 438 582 152 (by decide +kernel)

theorem hit439 : ∃ t : Nat, go t 439 588 = 439 + t :=
  finish_hit 439 588 49 (by decide +kernel)

theorem hit440 : ∃ t : Nat, go t 440 594 = 440 + t :=
  finish_hit 440 594 5507 (by decide +kernel)

theorem hit441 : ∃ t : Nat, go t 441 600 = 441 + t :=
  finish_hit 441 600 2040 (by decide +kernel)

theorem hit442 : ∃ t : Nat, go t 442 606 = 442 + t :=
  finish_hit 442 606 1324 (by decide +kernel)

theorem hit443 : ∃ t : Nat, go t 443 612 = 443 + t :=
  finish_hit 443 612 2854 (by decide +kernel)

theorem hit444 : ∃ t : Nat, go t 444 618 = 444 + t :=
  finish_hit 444 618 650 (by decide +kernel)

theorem hit445 : ∃ t : Nat, go t 445 624 = 445 + t :=
  finish_hit 445 624 645 (by decide +kernel)

theorem seg446_0 : go 32768 446 630 = 839 :=
  verified 2 14 446 630 0x34700001f9e00000276 839 (by decide +kernel)
theorem hit446 : ∃ t : Nat, go t 446 630 = 446 + t :=
  prepend_hit seg446_0 <|
  finish_hit 33214 839 7815 (by decide +kernel)

theorem hit447 : ∃ t : Nat, go t 447 636 = 447 + t :=
  finish_hit 447 636 594 (by decide +kernel)

theorem seg448_0 : go 1572864 448 642 = 432897 :=
  verified 96 14 448 642 0x69b0100019ac20023b9ac00113fa5000aed98001e8b4c0019763600006a0d001fe81f00031a28000615ed000ad343001e522a00112f26001b55a30001e1f0001b43a50001eecc001d735100060bb7000fde7c001251a100025b5e00160a2200062c470021704a00225fa4001ae3f40018a596000bf43f001cb1100020423a001edaf300112d3d000edfef00050776000cf99c00029259000455950007319600088ce30019c5e00012f48d0017c7350009d928000cfbbc0011ff4a001560320015f03e0008a9170009242900044171000d1416000a99c2000324480004c0e300063b12000fd6ac000dc216000b3786000ea4420005a29200037e210009eb910006b9f6000b60e800095a570004fd0b00094dd1000a12d2000aef8b000ab3db000b113300074b000009b7ac000897ea0003b8c90001494d0003f761000709c40000ed27000779ca0003ac5200060c72000505b6000132960004134f0002c3bf00024c540000c3a90000b9720001f894000191be0000299b00003f340000317200000282 432897 (by decide +kernel)
theorem seg448_1 : go 1572864 1573312 432897 = 5262083 :=
  verified 96 14 1573312 432897 0x504b030024fc76001b980f005d21b20043c4af0041dd4d002211890029c6e400397655003acd6d00134ab100139d6b001751b10002b0dd00263ed300218809002ea70c00543d2000442365004a9aa0002d3ee6004be7820000cd00001a6d9b0049ae9e004cd5ab003b754b000ca49200413e1b00204773000d4acd0033699d0032e58a0048b9660003cd040039bbe100169762002c2da20002830d000b0d60004aa98e004986570049e05c0049bab6000e9fc700171449002ed434003f7275004396a100100e04004685510007efa1002266bf0019089b00186da0003462a7003a8162003145ee000f49ba0012fb11003ffd9b0021b6ab0026db0a0032e0ad0020248a000a0db00028ed5e001b94530029c44a0003331a002da8c000205ad0002a4be70003d01f002be6f3000f3913000bf9f000325e2500297d8d0010a6a000297ec2003089ec0021c29a0033c1b100098b35001de2d200033222001c8d81001ed14c000dbcaa0016af670013e15e0003e4bb002391a10012404a0002dca400069b01 5262083 (by decide +kernel)
theorem seg448_2 : go 1572864 3146176 5262083 = 2913395 :=
  verified 96 14 3146176 5262083 0x2c747300472b52006778bc005ff89700777fe00080fdb9002b0e97002a15b7005826dd00413f2b0087f02400780869006a5421007102ff00754182002b236100333d10006cd09600236a4e007f73560001f43300819de100628dc10004ba2d005892d70039b0d40008a8d400499bd600309a9a00401cb7008102b7001284ca007f2953000e5c94003c6b070017ef600028e6ae0053543e00435e090006db8f00586a99000ccc1900664e0a00413b47000dcd72005cede80042971300204a73001ae498001e70bd003032620026870500388c25005efc380024178a004fa55600182c8c005985a0003d32680019cc05001e9d76005ad39600494691006dc5b30028b1f8005a60500024932400284e64001714450054f81500697f390062b042006aa9fb002e99b700239a6800225671002a9520003e9e41004e6553004f579a002d0c630018bacb0045e6e1004e37e4001f5e7b003f9a1f0015013d00260dbb004a65250005bde80031dfd8000c311a001a5f5c0017a83b0023de750019847b00504b03 2913395 (by decide +kernel)
theorem seg448_3 : go 1572864 4719040 2913395 = 6327373 :=
  verified 96 14 4719040 2913395 0x608c4d006ad5ca003c53be002452b30045f7850015615e0013573d0048bb81006a7cd90080e7bb005b44de0037cdbd0063497500895e850027e03600683efd00a2d72e002f2731004f26e6004336020043f9b40007fd20009b47ef005ca5ac00344b1f008e5ae50029ed11006a3f8f00008b2f0026272b009e44db0020dc4c00394032007dcedf00863f9d006906f6008bde98002207f3000e057b0083ac280065a0080096b6ab003b394400a0181a008923290073775a0038d10f00a6756e0085edc3001556c90062b685008facde0078d4c6009ea34100779023005eca6e0029f74c003f8ef70045641c0075aa760065d3e20099a1cb000bbcc00025f861008724d4006c632b003c485f002a5fd100805c090098b5930010ce8100109ac300600ab5006dd141005424e4000a6acc0007d2390022e7630097e86600127e31002dc13d006d1ea8001c1ecb0063df6e001dcdab006068d9006da210002e9a8a002e059800753471006d6d130035d104004761e0006b2f1c002d397b005cd545002c7473 6327373 (by decide +kernel)
theorem seg448_4 : go 1572864 6291904 6327373 = 11752995 :=
  verified 96 14 6291904 6327373 0xb356230027b1cb00517a64007ed64800ea999b005ba9ba00b32cab0027d40f0050fca000222f1b008996f10056a156004282730088d50900a05d9300358162004f981e0021d37a00be20d4000270500007893f001be8e000e33ff4003d73f900ac53080028323c00cfd2c700be832300dc09fd00d9461d003b2be900b2a88400d27501000e7784005d5a6c00b6efcf00d3eabc0096e3690057f62900949e5100503087007b3ab10051d0620051e4ba000d5f0f0095426b003e17b100348ea0007935bf00a4bdd5005cbd8300c6d2ea008ec32700b104e2002e878f00636e7600882f0f00809bff0074d5cd00bafc02009b557c00640198000f965200930125007a591c00061fe400bb969e009ff81600aa5be8008c05d2005d9b7800aef127008b030700af8f130049d0a900aae7220005766a0040c3990040718700a3a56200381b400051ff310053a75300b3f67f005b04650087812a0037012e003b462900bf4b2200a4441800a92fd900bba3dd000b4c4e003671d900bc50380015e99800608c4d 11752995 (by decide +kernel)
theorem seg448_5 : go 1572864 7864768 11752995 = 5821067 :=
  verified 96 14 7864768 11752995 0x58d28b00de361900b0ae3500572315000b404700180b71010a049e005029280102131f0080288300e151930052653c00c9844200c4a8830053a7e70083ea2a00a8b78600d9b6870023a2e00091996a0088054c000e6bd000cb257000e5806c002a83af00e947a700968f6f003bc0bb00160d5300ff2f4b00070f1f008c0bb5010966630032c7af0082da7500dbb82100b1b8d900a3402b00ba5ac900b309ec00489062003d85450106ea9e00e044bc007761af0037bf6d00cc79d30105814000e167e80075962c0066308a0015c9e1002b0dda00f364f7006152ef00c3894800ad427000246eef00244c12008b06a70019a740008da0ee00b698a8009d3f640058e3c600f097d900a28936000298dd00dcafa5009dc47a0047422b0081f206008791a90031ea6500f0ec9600b124b80086ea2b008fc828008706f100835b27005430b300015d02009549bc0016ab3e00467d220054fd7c001c5f2100b1b64b0054012c0029b1e70096d4b20089dc20008b5bf700d8394f0055880700b0b7f200b35623 5821067 (by decide +kernel)
theorem seg448_6 : go 1572864 9437632 5821067 = 6817211 :=
  verified 96 14 9437632 5821067 0x6805bb014db80e0067123c00d9076701190d17004ab94100ca6da20028b9cf00e02f330091c430009981fd008b41840148b85c001ecf5800196a1300b46fc0014740d20016b160011f6bc8006c77c900485902013eeb4100c6cd3700115ebd006492860063cb9100c2a413011aa3130041b3c50023cbc000a6074d00607c95010eccc200a18b740036fa2100355d7a00b97468009abf4900980aef010067b40111c786001c5738005d66dc00401fde00839e4c00d8aac600b8af1f00ac34870090f25800af854f0033232a00fe2ca200b2871c007e3eea00f71474000013aa00000432001c9c1000af24800021f80e004effb2002b00cc00653fec00ddb25600d91d67002a97d3000e4d110037a19a007ee9760078ec6d003e83f4006a363900be5fc30026d7fe0045cffc00c2e0a5009e88c3005157570064fa0d007b215c001a92fa0085a2a70062a41e0054a17b00f1abed0098006f0078261600dc734100e170c100538b2c00b5e2780052789000c8b00b00409a61005acb2d0101287d0058d28b 6817211 (by decide +kernel)
theorem seg448_7 : go 1572864 11010496 6817211 = 19902081 :=
  verified 96 14 11010496 6817211 0x12fae810111f1b200b38d6b001ce525008a9ea80163762e016da586007772fb00b825430153df9b00304d98014167bd00257d9c005ee3350113f25c010a127a015827d400a1d93b007a9c7f00a655f200ae203c0054110100fe8f5900f8d4280137a49b014b4c97007cc4dd009af03b01084f2c010bd2a00030f1d90134d8b8015101b700e32faf00aaf73501677fb2003049960113735e004313f700d91295004734950125088b00f4d4a700c499860080d3c801514f7b0114637a00e23c6e00e0257c0059f50d00cb23f4002fbd0700b759bb00fbc5100123939301405f5e01463f5901606c25007605f30133d020007f36f800bf5eb40064b3e70118878d00fa0d5500e33fa00039500d011d7e0e00c4a72a004e82ef0060b67f0009b075004d95790004993b0023cd5c003b0cbc01072ba10078410b014d880d006e6689001f074800d5522a014a170c00a67a0900ae9fa900ee3bda007ce5ba0044e01700687cb8002b6e76003d0cc30025663300160d7e01312da100db01ef00fad181006805bb 19902081 (by decide +kernel)
theorem seg448_8 : go 1572864 12583360 19902081 = 9935645 :=
  verified 96 14 12583360 19902081 0x979b1d00c4e1c6001c2bf5013679310121ff7f0053ae0f0160c5f1014184a0006cc6a201a0518300139f3e007c3cd600353ad8016cd8d600db654c00cdbcec01324f3601281158003f4439011a488001299dc600c9d18a01429b19004df920010da12900ba1689000ad42b00f8dc5600ca9e38019e02aa019cff6e000e21010043225e00f4960300b89abf0047f42c015218cc0109ffa10024712f00d402b501094d5500bfcd3100df962e00f340c8011650c5006b95c900274312008a7a8400975b480016ec16002c0a2901633b02007dc35300695e4c012d0cdc0007767e00c86930012a66560116db800106b5a400d5a4c00012915300a7d5ba01048f24009fd30500cf890f011c70c1014fc23001014bee013685bd00c04f2700e20b0b00acacd700d542320099651f017c683301188d7e007de582003cebdb00a341a100555963011949110103cae1007933d1005ec814005e630d00b83da2007f1bc9014f3f4900d78fd100738f290060773900e2c8b801348057006cbc2800c33175012fae81 9935645 (by decide +kernel)
theorem seg448_9 : go 1572864 14156224 9935645 = 23110189 :=
  verified 96 14 14156224 9935645 0x160a22d0033d4ea00463551015fec6501c680ea012b2a48015be6c30198e4e001ccbe570042f22b001b66010005557f00a60bef00bdd6ab0118d38e011d7dac00ddd6a800cb9e0d00a29e21010dc95a01055f5c01cb2f9001717d6c00685fdf00c24b52002023f4000628aa013d59e701ce62b80109b153012ea8e30097e0520120210f00888f71011f9f41002a818001c7b26b001d044501952f150175a1120150103b0197d21401a8001800cdb83f008e136d00761edd000a25190131ca24005bd930011faaba00056842001b58c80027ba59002f855200c6ea3301781b27017effcc00bfcdc300086a1600574f87001afd2001047adb019639270043480400f174a8018bce43005ff6e900d6216000a22a9a0006f18200e4dbee00ecf9d00087574401576a4d006108f10024e38f0026606200bf7f820119ce8600b49061018783bf0011c159007f0d48005c15110135d79401914a8e018e042701b13e980050f06e00a344bf0011987100472bc1005f17c9018ee5c600bbeb4d00630c7b00979b1d 23110189 (by decide +kernel)
theorem seg448_10 : go 1572864 15729088 23110189 = 26696437 :=
  verified 96 14 15729088 23110189 0x1975af5005cd50e014da23d00bfa386010bdd2b01c5cca80176c1a201e7ba350126c5db01830ead0202867e013a4c33005e7aef00326554000ee0b700d42051006fdf1901269ae700e04d5301b4817c012dac1400890c7600a7997c002f933b01e2844b006b5fa3000f63ff013aced10112f93d00f6c28000e7ce28009fc0890096ca4c00755b73001556e200e2d5da0082afd60166442a005ac32301cf0a9b000066fb00b6443501dd19a501ac3ce9016fa1c6006de41601a1d33b00fd073f00f9182300423f4000d6882600c2587201984614014900f901c22d21017e44af01f04a880087907a01928f6701e57fd7006dab8f01ad36e800253a00008b65e4005cd67e01c874f30018610a00b27a4901ec7ee300a3aea5007409f500be1eca0150afbd0178edaf0192ebb800c5b7ad00c222c801229a31009fe765010ea722016155e600ac3aea00d81aab01b288a500a4271f00d8b8c8004f600501a8aa8d00c943610085218300106bac007fca9701c3d8720143ce7100317fa50055d2dd0160a22d 26696437 (by decide +kernel)
theorem seg448_11 : go 1572864 17301952 26696437 = 6141595 :=
  verified 96 14 17301952 26696437 0x5db69b019624a100625f490039b0c6017b63a1011a97e3005a7ecc022fef9300bcadf6010932d301b00a3c01fe58b501463f2500c0df14011e486301bf307600ac49b300ceceea0183d13f021a2e1f014487e3009a67e70053e432020a2da500402e7901852ed7015912f60201901e006cae6f019315e900568a9000b9c6aa011fe30c01e2e264003f2c360204e04c00e5b2a0011b61740065701a011e7869007f6b6400a8827a011bc23700b7227200771a93010df4550021d28300e9b25501f5291600e70151000d0cf301abe66701e14302020499b101cb7eb700e8e60200076857015add8700fcfee501caf9b40032c290002f2f22017b7247007c1c960037aeec00c9f85b0162b1bb010cf97902186b7b00698fe801b34e3901e9b5760141dc0200d3de9300d3064b0149fa630179fef701720d6c01364edd01a568d2017621ec00bbbf4300996e230018564200fd1262001470c80088d2d8011205ea0167597c00d3dd8501cf7edd0026c40800425bf8020ccf9b011a5af201968ecc01975af5 6141595 (by decide +kernel)
theorem seg448_12 : go 1572864 18874816 6141595 = 39190201 :=
  verified 96 14 18874816 6141595 0x255feb900c796fd0083b51f002aa9f90263e91501dccba9017b8fef011fa1d10225ceba007268110186f06e0267758a01191f8800832e4f00ed7b9602060f2b00b5b256015223800038090401fa093701190b58008537d101ab1ecc0143e9cd0190be96013ae6d101a372b5018af4ac002cdfc00069c6fa01cfba4c017ea83d01e04d8500d8391b01da79eb006587e700f75681015f945e01c6e73e0004014e012971b8024550710237bc4f00e80e7701382cbd022f4278005cffa701d8764401f81243008ea8a101c91ef701ea990401c40efe00ccb43a00414d0a01d7a0790047355000940b1e01ca1ae500dc65b50126874502201c7500748bb1018800f3017f0f07019c99cf021116da007ef22201328f37011f6cbf00ad38de0094f01400a6a10900a0c844000aceaa003e5593008c149801adf35e00b6b2670080cb3a0238273700632de601d011e201d583ed0029f9f40059051800819990004a110a005176240101de540221f3a2005b9a610222dd0400a45960017e7a220218fa8f005db69b 39190201 (by decide +kernel)
theorem seg448_13 : go 1572864 20447680 39190201 = 39660468 :=
  verified 96 14 20447680 39190201 0x25d2bb401a4e94501a8718e0150e8ca0187807f01a0d1620047b0d500075f4b02326ea5023b3033000964d30118123601b124c60255430601eb8a8701c30f7600a03c3d01c41c31029391fe02876a6302863d3600af6c030070f8fd014c7fef0146f35b00cd3daa01238ca0018995a9022385640169233e00add9200239a3ad00dc4bb30225be4801ba795b022b9fa4008f0cc900668f3f000cda13016fd402016cdb91010995420086003c0268b6b7023cfe4d01ae132e0186a1e80263f0360019659b00d62ed501cd1830002cbd30005b23b0000eca1a011eed020001744f0166aa67008dae060099acd3015a79ce0078a52300429d7a025a704000fba68e0035d1dd018963a5025218cd01beed6601d81cf30171c9270114aba00163a7ec012a013301634c820081a9fd00cac07c01136c140055fa840209ccfb021f5ed40095131901911e3b00366ed90224592d012486270247c940012ab097020932cc015b44d6008df61f005617560107cb7400d151c4023a65d70132e2de0146b1750255feb9 39660468 (by decide +kernel)
theorem seg448_14 : go 1572864 22020544 39660468 = 24935117 :=
  verified 96 14 22020544 39660468 0x17c7acd0040af7201dffc220116089801c4beba0078507201147eab0199809f0182bad00146a25e01feba62029d603200801bc7005d53810151592402293d4b004f5fb400f50557028882650180e5ab0267125101514f64013371d600251235020f9047016d26920289914b01f4ca400102d42a00c6e02f000f768e013a922f00e7f34a02330c9f0289121901ec29ef0088569b00cd9036011bda5800a2ea2e00be32c40162bf48029224920280209d01438bfa0028e405027121ea00b714320181020001833808006f232101806c1f00cde0de006e64ef00f369b401e1427e00546f2800e10bbe00e1c5e0024ba660010167ce021d510c00a6c9240094ce0600ce110b0225582701e9ad760101215b01ae0b46006524330089aa1d00380c82027db3c400774ab601370df601b2cc80024073c40088bce301a93e5501e102a601ccbc3f02241b5b001d992601d3892501b5f76c00ee544e023c81f30165791c01e26414009e844101b6c5f9012317bb008cc38301ebe942022ca2dd00e60ced025d2bb4 24935117 (by decide +kernel)
theorem seg448_15 : go 1572864 23593408 24935117 = 6837182 :=
  verified 96 14 23593408 24935117 0x6853be00c1566900e3b68402b9510100eacfdb00f1aa4002229575006a230300cdeedb02b4baf200c01991026bc3ab00f15c2301c38695029a2c1f01ef99870036c4320039e1aa012b205b028ebc4e00b2694f020b2704001fecbe01a64149009844a301f3314102cb055b016140c1028a498501fa1af701f68f7d015baed4011bac5701d9d3ce01144f3901a5483800ef41820226c92e00f0b81401d1d447002ffc6f02453a4c0161e83700b4567301c48e38008835b10136434902e01d0200a6e826006111ed01d94d5700d3411c0161eb0400aa232b00d762cc02e191e100f2738f0245dedc0123b17f011b77cf01a63c3502d0193e0189156702ab11a401b904ee01789f3d01f9124b0102c532024cc0bf02dacd9d0241731f0051faca01b59fa400a8be6901cf134c01acfeac0112519501bb69cb0155b2ac0193488e019dc4a0000d5e05020887e60215d252005f5dab0046ed3a00af183a0209b72a007cff8e00e05c5302672113024865e400b7b4ea017cd4a501c6840801326afa017c7acd 6837182 (by decide +kernel)
theorem seg448_16 : go 1572864 25166272 6837182 = 22984452 :=
  verified 96 14 25166272 6837182 0x15eb704025363420089435d017acba60186422a018a7d6a015a93ac00e3b26300aaa7f8011d7e6102e18a0c026cce760238249300f0ff9200ebace002553a3b001335750211c0c902d986ff014657de020e83430293fc6b0304dad602367888009fd27a006d00d4030e25d000b799aa02849af90185b209007462f6008bb0550134caa001f7672c0040408d005190cc01120f8001012de6000dfc0a00598c7d007f97cc023ae2450165bd1c003ef04c023cc10f00ab675d00c171db016415a402e1650101f6683d02a123db02458ebe017861ac030ff09c026390ca007a1162005015a6030de50e01b6088402ff00bd00beff09003a289301c62a42016d392f027dcbe7015d3ac1008cb2fc01c41a8801b9ba2001d9ffeb001e0c1d0102c5ef0239c2aa018b2803024513c600dfcc2702c38241005c997601898fb8002bb29c01d22ff5025a0ef601002d16018c9fb300c18a5c02074ee4009046210010cc6900e2516f015461fa012064cc029570de01db20b00225da5d02ec571600e00ae5006853be 22984452 (by decide +kernel)
theorem seg448_17 : go 1572864 26739136 22984452 = 25505380 :=
  verified 96 14 26739136 22984452 0x1852e640234ff6401d6c60501120fd402effcdb03524476004b2ca2003f279802ce907200d7f2ba02e98ce901cb4e3a014f9de800113bdf00c5e65602a6e1bd016838ef0157e2cd01819830018ce24d0181715f012d2d080249bb7002b25c1f0304d2d303248ae400e20fcb0146e0e202e2e47400980a8300aba4840074a5b70347b7c4008617350179251600bd1ded031e95b501bb414d02088a4000a1f633026db154008c37e70100dd6502723a5201c7a79802a9503d02affbcd0271f0a7032a4ac50346f1b402a8baf302fe8b2a01aca89a00daff11030f9d6e00c4f5e8020c9f0b01f3f55c0158966c02e0cf8602e63899004c70d501b4851f0057cf5b02317f5e027a3c49000e89f90088682f00ae219c027fc6f70133a37901e6d3db028a7b0a027ccba8031964b503291f4a0049f9b80017d8ce0108eb9c0031d61a008d2e260098e10b017b279001885476009859fc01e097b600be082f00f4331300787cb102129ae002429d2c018337690146e15a0000892b017d7a3b0209848c015eb704 25505380 (by decide +kernel)
theorem seg448_18 : go 1572864 28312000 25505380 = 14420499 :=
  verified 96 14 28312000 25505380 0xdc0a1300f22c8f02a27412009de3d401c95fc2002604950041227d03697f9c018c26010032ee7c022a3e43010c6747014561ea0104e28603058ab70015f70d00ce4f3301ad8ff700477ce20104f594001540f90253dcf70132e68700603f7e00c8ca2f01654f0e013d0cfd02d815b80157cbcc00c276dd01d27f57006c3c3e0206f6b9001ca1e803604bc50226ebe002de658902457041010c21ba02fec53700c18a3e0335a1d502d713310354d537020a917601f86f7b01f78b4601b41e6c0301bc5c034b9cd801455f8902e6a02400d9d4ec0351bbe10350a6990284b52b007c72d90019eece003e762600d9d4d2025644b502ac6d610330306d03418d1f02e1b5d502a43aaf000edcea01f0c98301cead1d02a3cefb00c339a90351fb0a01268e4d0044103100d4ddf80118837a027785e802a6a220002a15eb0285ee6b012ac9200155f4aa0268583402b035be00e48ddc035dfa4f007410610054b55000fe93d3014e939f00fd5300015c1cd8023053b10261420902a83e3d0026584f01852e64 14420499 (by decide +kernel)
theorem seg448_19 : go 1572864 29884864 14420499 = 14944512 :=
  verified 96 14 29884864 14420499 0xe40900007fa66401c2e0d4028670a402ff4b620168e270010508d200bef1fe023a41320052eb0400d55cb20247cba3028e13ca003fcd0902d164e9029b852c0018ff33017af5e203395f92000a63ff0278ad470103ef0e00c0235700360ba5010f688c016638e700f931310165aeb9038221300179841303b0a1ca00982bbf015b9eae026e05a400b409610184a39a03757e94027e3d4503126eb002cc3be20205fbcc00256fbb018e8488033ae44a017d5cab00fa85a1030339030184d63c013cdd4f021e712f0366d5870005d0ff0142ff330259bead01024d0400259685007af7b60220dc3d00cdd588029bfd4b008410ca01e491e1010756c201f65adc02b40e9000edb3af02a07db00043303f011b639400fa1e2e00e6695d022ee1de0026244300c175aa0169c9ff0166afbc0284ec2d01aa34fd02247dc100aa8f9c0310286c0375132c038e5314015ec40701931352024fc74301144eb20030fd2c024d31b400ba90c902c008d1002f7c240324778402d5f69c015fa0c300de93ff00dc0a13 14944512 (by decide +kernel)
theorem seg448_20 : go 1572864 31457728 14944512 = 59006939 :=
  verified 96 14 31457728 14944512 0x3845fdb0234390200757f3700302e48001a5426025dcd6c00fcac86002a1d65020c63240040ec72037af72c0393b48d007522f300ff14eb01f6a3e6027c7d32006adb2a0193ed1b016ccba902e5df98002389e6039741b9019dfb5f0168592f009b370b007de64e0044b884029d65b501d294ca021d414702d9ef82003fe0a8028acd0b027ac49a000102d00125064f023677ff0049d42a0106bafa01575be50399bb5400352d3502b4c6760042522400f65731026f121003d4e4a300a31858031dc66d0372e656025142da030923ad01499c9001f359ba011758f400bf609a025db4ed00282e2b010a557a03b6e54702f95102016d78c50125b983028bebce020e5b9a01dc1d66028c6d1400c4092b03bf4ced01fe887101e3a0260037b23d0025827d00fc498700992f2e026d4ffa023dc5a4012ff5c00302c6720053f64d026cbf2500fb75c8032798d100997f9201d4b4fc0075bf3a01f65373034ba58f00f1a60802d1421101b2a96102fa0ee3028eca920225c12500b8284600e218e900e40900 59006939 (by decide +kernel)
theorem seg448_21 : go 1572864 33030592 59006939 = 50515084 :=
  verified 96 14 33030592 59006939 0x302cc8c00e10c3a03f59115025f106102f10b2201feaee5007573b200ec6b110257250802b5fd830204b81e01f2434202ebb0b0026d4d4d0378592f022b481501acc3f703e65ffc03afd07f02ba330a0324f7b601e204e1010effde02b62c3e02dc772d019d5edd00a5cb770072f7ff0113c6470041cbca02653ddf03750bdc01a7497e012795dd025573c40245fce401486ccd01b85df00201538a01fe1beb00e3f32403969d180124d8b502b1dc76004293c701844a0e02db4a87037e8540027e83d000fad0c70321205500a6f3a803d0f38e0257b6140189f90f0147d39e034d51df009bea2b03cf311900c2eff000fa1d940316fb8103c29f730351287d00d8fac6030d7d0c002a902e02db58a90357c46f00802ad803525d3c03a044ac02a60a3403ac5e9b00f80bc4003c4de002c1d46302123bdc0137317801c4a26e013f3688031adceb016d9d7102e00caa010a045103de865a0052848603b2080a0196c02f0330ad3b007053da03837b9e01fa116500e48c8302f719aa037b6be603845fdb 50515084 (by decide +kernel)
theorem seg448_22 : go 983040 34603456 50515084 = 40374974 :=
  verified 60 14 34603456 50515084 0x26812be015b004e0387f49900dcbc740382332f02c9de7203224d5300927a080306b033018bde0001fbf49902af24ab038c987e001a0cbb023ae22f02c5b91703df2cf70155bc26034b8fcb03cc927f009bdb4c011afed7035a92fb0220f777036b43510197522100233431029a0cda019da58c02e68182002fb068004ff88400f433780285fc690325ce0703251a470146388501405814002602e80006358b03a42a5903c8de26022393b8033c04a501f0ee850229bfc0031f02620298ce8b01b1b4fd02b5eaed0111341d0406a431004b24140294ad120386a33a02314663010ca8c603e78a8703d26d4d039b2ac00302cc8c 40374974 (by decide +kernel)
set_option maxRecDepth 4096 in
theorem hit448 : ∃ t : Nat, go t 448 642 = 448 + t :=
  prepend_hit seg448_0 <|
  prepend_hit seg448_1 <|
  prepend_hit seg448_2 <|
  prepend_hit seg448_3 <|
  prepend_hit seg448_4 <|
  prepend_hit seg448_5 <|
  prepend_hit seg448_6 <|
  prepend_hit seg448_7 <|
  prepend_hit seg448_8 <|
  prepend_hit seg448_9 <|
  prepend_hit seg448_10 <|
  prepend_hit seg448_11 <|
  prepend_hit seg448_12 <|
  prepend_hit seg448_13 <|
  prepend_hit seg448_14 <|
  prepend_hit seg448_15 <|
  prepend_hit seg448_16 <|
  prepend_hit seg448_17 <|
  prepend_hit seg448_18 <|
  prepend_hit seg448_19 <|
  prepend_hit seg448_20 <|
  prepend_hit seg448_21 <|
  prepend_hit seg448_22 <|
  finish_hit 35586496 40374974 6675 (by decide +kernel)

theorem hit449 : ∃ t : Nat, go t 449 648 = 449 + t :=
  finish_hit 449 648 51 (by decide +kernel)

theorem hit450 : ∃ t : Nat, go t 450 654 = 450 + t :=
  finish_hit 450 654 70 (by decide +kernel)

theorem hit451 : ∃ t : Nat, go t 451 660 = 451 + t :=
  finish_hit 451 660 1044 (by decide +kernel)

theorem hit452 : ∃ t : Nat, go t 452 666 = 452 + t :=
  finish_hit 452 666 651 (by decide +kernel)

theorem hit453 : ∃ t : Nat, go t 453 672 = 453 + t :=
  finish_hit 453 672 291 (by decide +kernel)

theorem seg454_0 : go 81920 454 678 = 111815 :=
  verified 5 14 454 678 0x1b4c70000fc3200001cc50000687f0000150d000002a6 111815 (by decide +kernel)
theorem hit454 : ∃ t : Nat, go t 454 678 = 454 + t :=
  prepend_hit seg454_0 <|
  finish_hit 82374 111815 8823 (by decide +kernel)

theorem hit455 : ∃ t : Nat, go t 455 684 = 455 + t :=
  finish_hit 455 684 419 (by decide +kernel)

theorem hit456 : ∃ t : Nat, go t 456 690 = 456 + t :=
  finish_hit 456 690 7092 (by decide +kernel)

theorem hit457 : ∃ t : Nat, go t 457 696 = 457 + t :=
  finish_hit 457 696 1354 (by decide +kernel)

theorem hit458 : ∃ t : Nat, go t 458 702 = 458 + t :=
  finish_hit 458 702 1231 (by decide +kernel)

theorem hit459 : ∃ t : Nat, go t 459 708 = 459 + t :=
  finish_hit 459 708 3528 (by decide +kernel)

theorem hit460 : ∃ t : Nat, go t 460 714 = 460 + t :=
  finish_hit 460 714 620 (by decide +kernel)

theorem hit461 : ∃ t : Nat, go t 461 720 = 461 + t :=
  finish_hit 461 720 143 (by decide +kernel)

theorem hit462 : ∃ t : Nat, go t 462 726 = 462 + t :=
  finish_hit 462 726 193 (by decide +kernel)

theorem hit463 : ∃ t : Nat, go t 463 732 = 463 + t :=
  finish_hit 463 732 307 (by decide +kernel)

theorem hit464 : ∃ t : Nat, go t 464 738 = 464 + t :=
  finish_hit 464 738 611 (by decide +kernel)

theorem hit465 : ∃ t : Nat, go t 465 744 = 465 + t :=
  finish_hit 465 744 841 (by decide +kernel)

theorem hit466 : ∃ t : Nat, go t 466 750 = 466 + t :=
  finish_hit 466 750 1743 (by decide +kernel)

theorem hit467 : ∃ t : Nat, go t 467 756 = 467 + t :=
  finish_hit 467 756 6716 (by decide +kernel)

theorem hit468 : ∃ t : Nat, go t 468 762 = 468 + t :=
  finish_hit 468 762 293 (by decide +kernel)

theorem hit469 : ∃ t : Nat, go t 469 768 = 469 + t :=
  finish_hit 469 768 204 (by decide +kernel)

theorem hit470 : ∃ t : Nat, go t 470 774 = 470 + t :=
  finish_hit 470 774 473 (by decide +kernel)

theorem hit471 : ∃ t : Nat, go t 471 780 = 471 + t :=
  finish_hit 471 780 426 (by decide +kernel)

theorem seg472_0 : go 131072 472 786 = 155084 :=
  verified 8 14 472 786 0x25dcc00001bf4000028030000295e000133780000f6630000fbce0000633a00000312 155084 (by decide +kernel)
theorem hit472 : ∃ t : Nat, go t 472 786 = 472 + t :=
  prepend_hit seg472_0 <|
  finish_hit 131544 155084 15176 (by decide +kernel)

theorem hit473 : ∃ t : Nat, go t 473 792 = 473 + t :=
  finish_hit 473 792 4173 (by decide +kernel)

theorem seg474_0 : go 32768 474 798 = 4684 :=
  verified 2 14 474 798 0x124c00000b820000031e 4684 (by decide +kernel)
theorem hit474 : ∃ t : Nat, go t 474 798 = 474 + t :=
  prepend_hit seg474_0 <|
  finish_hit 33242 4684 8155 (by decide +kernel)

theorem seg475_0 : go 16384 475 804 = 11420 :=
  verified 1 14 475 804 0x2c9c00000324 11420 (by decide +kernel)
theorem hit475 : ∃ t : Nat, go t 475 804 = 475 + t :=
  prepend_hit seg475_0 <|
  finish_hit 16859 11420 558 (by decide +kernel)

theorem hit476 : ∃ t : Nat, go t 476 810 = 476 + t :=
  finish_hit 476 810 153 (by decide +kernel)

theorem hit477 : ∃ t : Nat, go t 477 816 = 477 + t :=
  finish_hit 477 816 148 (by decide +kernel)

theorem seg478_0 : go 32768 478 822 = 37236 :=
  verified 2 14 478 822 0x91740000084700000336 37236 (by decide +kernel)
theorem hit478 : ∃ t : Nat, go t 478 822 = 478 + t :=
  prepend_hit seg478_0 <|
  finish_hit 33246 37236 6264 (by decide +kernel)

theorem hit479 : ∃ t : Nat, go t 479 828 = 479 + t :=
  finish_hit 479 828 22 (by decide +kernel)

theorem hit480 : ∃ t : Nat, go t 480 834 = 480 + t :=
  finish_hit 480 834 1507 (by decide +kernel)

theorem seg481_0 : go 114688 481 840 = 101424 :=
  verified 7 14 481 840 0x18c300002f2ec000232c80001ea9f00014c60000041c00000101f00000348 101424 (by decide +kernel)
theorem hit481 : ∃ t : Nat, go t 481 840 = 481 + t :=
  prepend_hit seg481_0 <|
  finish_hit 115169 101424 2302 (by decide +kernel)

theorem hit482 : ∃ t : Nat, go t 482 846 = 482 + t :=
  finish_hit 482 846 314 (by decide +kernel)

theorem hit483 : ∃ t : Nat, go t 483 852 = 483 + t :=
  finish_hit 483 852 7017 (by decide +kernel)

theorem hit484 : ∃ t : Nat, go t 484 858 = 484 + t :=
  finish_hit 484 858 8717 (by decide +kernel)

theorem hit485 : ∃ t : Nat, go t 485 864 = 485 + t :=
  finish_hit 485 864 1398 (by decide +kernel)

theorem hit486 : ∃ t : Nat, go t 486 870 = 486 + t :=
  finish_hit 486 870 836 (by decide +kernel)

theorem hit487 : ∃ t : Nat, go t 487 876 = 487 + t :=
  finish_hit 487 876 4024 (by decide +kernel)

theorem hit488 : ∃ t : Nat, go t 488 882 = 488 + t :=
  finish_hit 488 882 856 (by decide +kernel)

theorem hit489 : ∃ t : Nat, go t 489 888 = 489 + t :=
  finish_hit 489 888 2898 (by decide +kernel)

theorem hit490 : ∃ t : Nat, go t 490 894 = 490 + t :=
  finish_hit 490 894 13688 (by decide +kernel)

theorem seg491_0 : go 589824 491 900 = 176571 :=
  verified 36 14 491 900 0x2b1bb000cab4e0009d6c9000e7a1d000d39550009ed36000a248c00044dfd0003f2ae00034b28000343b4000a602f000712ba0003e45d000219c00001e4b6000320010000894100021bf00007c28f0002a8190002b92f0000a3a40004f93a0004f9f60001bb7e0003d00700022f330003dc9a0001f78000005f8a00020524000083a80001632b0000ac4400003acc00000384 176571 (by decide +kernel)
theorem hit491 : ∃ t : Nat, go t 491 900 = 491 + t :=
  prepend_hit seg491_0 <|
  finish_hit 590315 176571 498 (by decide +kernel)

theorem hit492 : ∃ t : Nat, go t 492 906 = 492 + t :=
  finish_hit 492 906 556 (by decide +kernel)

theorem hit493 : ∃ t : Nat, go t 493 912 = 493 + t :=
  finish_hit 493 912 643 (by decide +kernel)

theorem seg494_0 : go 1572864 494 918 = 1864757 :=
  verified 96 14 494 918 0x1c74350006741a0008794700076271000ae31a002acd3400132420001f594700274f7e00033374001a7972000e33f0000b62ce00297654000faf2c001aaa65000d8f570014231b0024a662001930240020d41c000b9d93001233bf0022c699000bab3500233205001563990000c4500019be44001bf58e00124fba00037a0b001fd1730012e731000c55a1000ffb7400010118001c25640015c9fa000f7778000088c7001ad2d7000f53c400133031000b5869000eebe70017ae55000873e50017b789000206590012fe85000736120015749f000a413b00009587000fa09d00025cfa001328e10012fae80010654b000adf1400043fc70001dace00060313000438ea0006461c000c4822000dfd250000fecc000988c80009ef9d0007569a0004962b0006730c0009df8500022300000748f9000466fa0008ab370007f56f00009f1a0001f64e0002af4d0001133400046a6600052cd000019f25000115ba0003091d000242ee0001693a000070fa000142290000ebca000025a500006c4000000396 1864757 (by decide +kernel)
theorem seg494_1 : go 1572864 1573358 1864757 = 1555452 :=
  verified 96 14 1573358 1864757 0x17bbfc000ed1d300498651003ecd77002483cb001fce0700131647001c9cf400226742004b6b0a0029e4fc00211b1b0020c127003637c0003b2c77001af49f00172ab60038a20900474b8a000424af0055f8980032de800034cfb40047f8df002a098d00208cb3003a4d15000afbb600447593004c0a480041b03000216bf3003bb76f003607350039365f003dc7e8000d2a440013ade1002a0d08000ec7bf002f3e3b0034e88e0020d8c5001e52100006f257002e8f860037daaf00183ccc0004d48a003f172000409b2f0031d0140039498e003381e7001722310040c4a70033f0d70017101f0036e58d00122b71003d7ca2001f458b0038dcc60015354e00150d850001cbca00015b040039e4620011b55e000545f10039b85000005e960003734000094c70003584c900162b04001425c80017cc080025d0170003216b0025fcfa0017ae520023b1ef002406840000f36c0026c435002445810007e12b0003c68a000991a20011144f0016e5e900180682002a40530013282d001be622001c7435 1555452 (by decide +kernel)
theorem seg494_2 : go 1572864 3146222 1555452 = 2470884 :=
  verified 96 14 3146222 1555452 0x25b3e4003769bd0046a31100179c9e00741440006edbf90077e4ae0032b7940074d59c003d5c640076b707006407b100433e9b0088080d0020696e003c5aff005fe0cd006c5d760061ad570006f7e6004670ab00613d590028386200185c8400193e9a00561db8000a70c2004d2a240045342e005464a20055a1c5000841d00053d2260076e0ee00519fd40027c5df004bf7e100281d140000dcbd00368ba2002e33ee0054915200303a98001d31500045a10d00216ead000ef99600679f130031b36600515cea006862c3004523c600642f4a00727e97005ee7e60000599d00019ada00737f4c0027d3030069b26100551ee4000bbd4f001b611b0016e0f60050e60800434cd7006acb4f00383e87006e028e0021b867000b3ee80043abab0055183300051365004e12f3004606ec0000ae3400455f7d002e7505002fe0e1000fbbde005dc617005e5fd8002ef5bf004e3f8e001272860047be4600517084002daeef004b18f30040c99a0026c06c00025bfd0010d791001f1640005c99d20017bbfc 2470884 (by decide +kernel)
theorem seg494_3 : go 1572864 4719086 2470884 = 438594 :=
  verified 96 14 4719086 2470884 0x6b1420070d59200456f4600b9077e005e1e25003f0b80008870b8001e1cf6005235e8004b813f005fd96e00b0607200420c2a0087883700062da50081ff3c0093b4b80000ae6b0049997d004fa8ec00600deb000c80ea00018950005bbf2900ad21ae00969aaa0016df53005ac631004ecdfe00aecd23004ce26f0016976400511203003ed7ed000e0d290010bff30043f5620013250500360054003c2688006987500051090a00a59216002c6de2009368e50041be9b0015abfc008843c40083c4840044cfaa0091969c00891a7a0082e8cd004a01680053570e00733a4700544a1f001686610091c593008d878700645ee30022ce4b00758cbd0026d1720025e9ed0045ca1a008a3e410032a8d6003dc5a80030afb700725931008fc761003429fd008a87f5003ef06f000b3b9b004a147700056e800004345a005e699b00915e170037172b005ad405008d3469003d1942006420ce0015ae94001872e90083ca8e006c9a8d007e4c7e004a4299008c071a0025b78900798f3c0079f8c30025b3e4 438594 (by decide +kernel)
theorem seg494_4 : go 1572864 6291950 438594 = 13985920 :=
  verified 96 14 6291950 438594 0xd5688000b8264700e0117300738e9d0077d371004cbc2e009946500011a4df003788cf00947a19001ed18b003ade1a0080707c00300163008b202f0073d06000332011000b71de0080fbcd002041f100a602a9000eba22004acc4a005aad9a00d9da91000cd39c006ae958001b187e006825d70006f9df00cf19f800b5a1390086848100d207b600d90a1b00206fc6001ecf7600468ed6002b89c50057a48100af0580007d3476009b6e7500aa97b6000ea405003444bc001fee1d0022ebfe00d69f02000c6a9f0054983a006f90880015788b00aaa60500d4d43f006e89630026e91600207d6c005eca3500580b2e0024e77400a87820004b7fa40065dd91001464b2004d3e5500a0d3400099d1900040051e0041bb75008ccf8300627e55006db84c0018717c00724e670058df37009bb1a700c8c01d007281200016ed8000b90eb400753a3a001cbb7b0096501d0059d68400a0178f0040933c00ab5972004c6d45000eae69001674100015395b0025befc00af60550019825b00a4728d0006b142 13985920 (by decide +kernel)
theorem seg494_5 : go 868352 7864814 13985920 = 13167804 :=
  verified 53 14 7864814 13985920 0xc8ecbc00b4fbbf0042bbd8005f82e900a56294003d86520053f8ad00a27de30015ac7b001ab14a00b106560057ad11001f2ed90051055c007fc574000cf5a2005b9b84005f8f8f00bf708a0089e0b000576f6700f30d8d00fc54e90050e5ef0023691c004611f100e46581005fb58c00c5a5c00090982f0088eb1500b5440f004801090042f6c300cb40850031ca13000b64d100c2fdf100bf670500ac4af5001c02ce007a2acf00cf3e70005c7458006e087c00937b100052aada009f66ab002b182900ca1d1c00a0ba9d0076e851005ce1c500d56880 13167804 (by decide +kernel)
theorem hit494 : ∃ t : Nat, go t 494 918 = 494 + t :=
  prepend_hit seg494_0 <|
  prepend_hit seg494_1 <|
  prepend_hit seg494_2 <|
  prepend_hit seg494_3 <|
  prepend_hit seg494_4 <|
  prepend_hit seg494_5 <|
  finish_hit 8733166 13167804 13723 (by decide +kernel)

theorem hit495 : ∃ t : Nat, go t 495 924 = 495 + t :=
  finish_hit 495 924 1429 (by decide +kernel)

theorem hit496 : ∃ t : Nat, go t 496 930 = 496 + t :=
  finish_hit 496 930 828 (by decide +kernel)

theorem hit497 : ∃ t : Nat, go t 497 936 = 497 + t :=
  finish_hit 497 936 8185 (by decide +kernel)

theorem hit498 : ∃ t : Nat, go t 498 942 = 498 + t :=
  finish_hit 498 942 887 (by decide +kernel)

theorem hit499 : ∃ t : Nat, go t 499 948 = 499 + t :=
  finish_hit 499 948 351 (by decide +kernel)

theorem hit500 : ∃ t : Nat, go t 500 954 = 500 + t :=
  finish_hit 500 954 214 (by decide +kernel)

theorem hit501 : ∃ t : Nat, go t 501 960 = 501 + t :=
  finish_hit 501 960 2776 (by decide +kernel)

theorem hit502 : ∃ t : Nat, go t 502 966 = 502 + t :=
  finish_hit 502 966 3389 (by decide +kernel)

theorem hit503 : ∃ t : Nat, go t 503 972 = 503 + t :=
  finish_hit 503 972 1104 (by decide +kernel)

theorem hit504 : ∃ t : Nat, go t 504 978 = 504 + t :=
  finish_hit 504 978 205 (by decide +kernel)

theorem hit505 : ∃ t : Nat, go t 505 984 = 505 + t :=
  finish_hit 505 984 1411 (by decide +kernel)

theorem hit506 : ∃ t : Nat, go t 506 990 = 506 + t :=
  finish_hit 506 990 2534 (by decide +kernel)

theorem hit507 : ∃ t : Nat, go t 507 996 = 507 + t :=
  finish_hit 507 996 6346 (by decide +kernel)

theorem hit508 : ∃ t : Nat, go t 508 1002 = 508 + t :=
  finish_hit 508 1002 1648 (by decide +kernel)

theorem seg509_0 : go 802816 509 1008 = 48602 :=
  verified 49 14 509 1008 0xbdda0016c553000708eb00071c5100107fee001299d00000be0c0009a1520003cc300011ef0c000db7c900052a5d000d5bd8000c10aa0009b3ab000e4701000cbc4e000a37690000c91d0005ce84000897bd0004a1a30009bd1a0003a54600079f2d000225d500014cd20001bca0000909e8000022180002fdea00069df40003398000073f1c0006fe77000586fc0005b6670000e0880000043600043dc500011113000401e00001ed9200002a9b000031cc0000461900015fc800009ee10000573c000003f0 48602 (by decide +kernel)
theorem hit509 : ∃ t : Nat, go t 509 1008 = 509 + t :=
  prepend_hit seg509_0 <|
  finish_hit 803325 48602 15727 (by decide +kernel)

theorem seg510_0 : go 278528 510 1014 = 285549 :=
  verified 17 14 510 1014 0x45b6d0004656600065e3800066e1c0005f7a60001bbb000036dc500010d1200005c5f00015904000358af0002e5270002586c0000a0ae000170b90000e86d00005953000003f6 285549 (by decide +kernel)
theorem hit510 : ∃ t : Nat, go t 510 1014 = 510 + t :=
  prepend_hit seg510_0 <|
  finish_hit 279038 285549 5090 (by decide +kernel)

/-- The unfolded recurrence need only agree with the original one before a hit. -/
theorem transfer (n : Nat) (f : Nat → Nat) (h0 : 0 < f 0)
    (hf : ∀ t, f (t + 1) =
      if f t = 0 ∨ f t = n + t then 0
      else if f t < n + t then 2 * (n + t - f t) else 2 * (f t - (n + t)) - 1)
    (h : ∃ t, go t n (f 0) = n + t) : ∃ t, f t = n + t := by
  apply Classical.byContradiction
  intro hn
  have nh (i : Nat) : f i ≠ n + i := fun hi => hn ⟨i, hi⟩
  have eq (t i : Nat) (hpos : 0 < f i) : go t (n + i) (f i) = f (i + t) := by
    induction t generalizing i with
    | zero => rfl
    | succ t ih =>
      have hs : f (i + 1) = f0 (n+i) (f i) := by
        rw [hf, if_neg (fun hx => hx.elim (Nat.ne_of_gt hpos) (nh i))]
        change _ = 2 * (n+i - f i) + (2 * (f i - (n+i)) - 1)
        split <;> omega
      have hpos' : 0 < f (i + 1) := by
        rw [hs]
        change 0 < 2 * (n+i - f i) + (2 * (f i - (n+i)) - 1)
        have := nh i
        omega
      rw [go, ← hs, show n + i + 1 = n + (i + 1) by omega, ih (i + 1) hpos']
      rw [show i + 1 + t = i + (t + 1) by omega]
  obtain ⟨t, ht⟩ := h
  have he := eq t 0 h0
  rw [Nat.zero_add] at he
  exact nh t (he.symm.trans ht)

def Cover (M lo hi : Nat) : Prop :=
  ∀ n, lo ≤ n → n ≤ hi → ∃ t, go t n (6*n+2-4*M) = n+t

theorem extend {M lo hi : Nat}
    (h : ∃ t, go t lo (6*lo+2-4*M) = lo+t)
    (tail : Cover M (lo+1) hi) : Cover M lo hi := by
  intro n l r
  rcases Nat.eq_or_lt_of_le l with rfl | lt
  · exact h
  · exact tail n lt r

theorem single {M n : Nat} (h : ∃ t, go t n (6*n+2-4*M) = n+t) :
    Cover M n n := by
  intro m l r
  obtain rfl := Nat.le_antisymm l r
  exact h


theorem cover342 : Cover 512 342 374 :=
  extend hit342 <| extend hit343 <| extend hit344 <| extend hit345 <|
  extend hit346 <| extend hit347 <| extend hit348 <| extend hit349 <|
  extend hit350 <| extend hit351 <| extend hit352 <| extend hit353 <|
  extend hit354 <| extend hit355 <| extend hit356 <| extend hit357 <|
  extend hit358 <| extend hit359 <| extend hit360 <| extend hit361 <|
  extend hit362 <| extend hit363 <| extend hit364 <| extend hit365 <|
  extend hit366 <| extend hit367 <| extend hit368 <| extend hit369 <|
  extend hit370 <| extend hit371 <| extend hit372 <| extend hit373 <|
  single hit374

theorem cover375 : Cover 512 375 407 :=
  extend hit375 <| extend hit376 <| extend hit377 <| extend hit378 <|
  extend hit379 <| extend hit380 <| extend hit381 <| extend hit382 <|
  extend hit383 <| extend hit384 <| extend hit385 <| extend hit386 <|
  extend hit387 <| extend hit388 <| extend hit389 <| extend hit390 <|
  extend hit391 <| extend hit392 <| extend hit393 <| extend hit394 <|
  extend hit395 <| extend hit396 <| extend hit397 <| extend hit398 <|
  extend hit399 <| extend hit400 <| extend hit401 <| extend hit402 <|
  extend hit403 <| extend hit404 <| extend hit405 <| extend hit406 <|
  single hit407

theorem cover408 : Cover 512 408 440 :=
  extend hit408 <| extend hit409 <| extend hit410 <| extend hit411 <|
  extend hit412 <| extend hit413 <| extend hit414 <| extend hit415 <|
  extend hit416 <| extend hit417 <| extend hit418 <| extend hit419 <|
  extend hit420 <| extend hit421 <| extend hit422 <| extend hit423 <|
  extend hit424 <| extend hit425 <| extend hit426 <| extend hit427 <|
  extend hit428 <| extend hit429 <| extend hit430 <| extend hit431 <|
  extend hit432 <| extend hit433 <| extend hit434 <| extend hit435 <|
  extend hit436 <| extend hit437 <| extend hit438 <| extend hit439 <|
  single hit440

theorem cover441 : Cover 512 441 473 :=
  extend hit441 <| extend hit442 <| extend hit443 <| extend hit444 <|
  extend hit445 <| extend hit446 <| extend hit447 <| extend hit448 <|
  extend hit449 <| extend hit450 <| extend hit451 <| extend hit452 <|
  extend hit453 <| extend hit454 <| extend hit455 <| extend hit456 <|
  extend hit457 <| extend hit458 <| extend hit459 <| extend hit460 <|
  extend hit461 <| extend hit462 <| extend hit463 <| extend hit464 <|
  extend hit465 <| extend hit466 <| extend hit467 <| extend hit468 <|
  extend hit469 <| extend hit470 <| extend hit471 <| extend hit472 <|
  single hit473

theorem cover474 : Cover 512 474 506 :=
  extend hit474 <| extend hit475 <| extend hit476 <| extend hit477 <|
  extend hit478 <| extend hit479 <| extend hit480 <| extend hit481 <|
  extend hit482 <| extend hit483 <| extend hit484 <| extend hit485 <|
  extend hit486 <| extend hit487 <| extend hit488 <| extend hit489 <|
  extend hit490 <| extend hit491 <| extend hit492 <| extend hit493 <|
  extend hit494 <| extend hit495 <| extend hit496 <| extend hit497 <|
  extend hit498 <| extend hit499 <| extend hit500 <| extend hit501 <|
  extend hit502 <| extend hit503 <| extend hit504 <| extend hit505 <|
  single hit506

theorem cover507 : Cover 512 507 510 :=
  extend hit507 <| extend hit508 <| extend hit509 <|
  single hit510

end Kim

open Kim in
theorem OMA.solution : OMA.R_oeis_a007063_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  rintro n M hlo hhi ⟨k, hk⟩ hM hx f h0 hf
  apply transfer n f (by omega) hf
  rw [h0]
  have hk7 : k = 7 := by
    by_cases h : k ≤ 6
    · have hsmall : (2 : Nat)^(k+2) ≤ 2^8 := Nat.pow_le_pow_right (by decide) (by omega)
      change (2 : Nat)^(k+2) ≤ 256 at hsmall
      omega
    by_cases h' : 8 ≤ k
    · have hbig : (2 : Nat)^10 ≤ 2^(k+2) := Nat.pow_le_pow_right (by decide) (by omega)
      change 1024 ≤ (2 : Nat)^(k+2) at hbig
      omega
    omega
  subst k
  change M = 512 at hk
  subst M
  by_cases h374 : n ≤ 374
  · exact cover342 n (by omega) h374
  by_cases h407 : n ≤ 407
  · exact cover375 n (by omega) h407
  by_cases h440 : n ≤ 440
  · exact cover408 n (by omega) h440
  by_cases h473 : n ≤ 473
  · exact cover441 n (by omega) h473
  by_cases h506 : n ≤ 506
  · exact cover474 n (by omega) h506
  exact cover507 n (by omega) (by omega)
