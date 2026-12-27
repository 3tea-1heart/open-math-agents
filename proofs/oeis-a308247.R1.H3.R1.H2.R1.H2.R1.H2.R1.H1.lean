import OMAReductions.R_oeis_a308247_R1_H3_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a308247.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a308247.R1.H3.R1.H2.R1.H2.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H1 := ∃ m : ℕ, 1 < m ∧ 2 ∣ m ∧     ∀ x ∈ Nat.smoothNumbers 32, ∀ y ∈ Nat.smoothNumbers 32,     x ≤ 31^(m-1) → y ≤ 31^(m-1) → 2 ∣ x → ¬ x ≡ y + 51292187 [MOD m]

-- Source: Esteban Crespi de Valldaura, https://oeis.org/A308247
-- Credit: @Dugongue for the Lean statement
-- Credit: @evelyn-pearce3 for the computational solution and reduction
-- Source: https://github.com/evelyn-pearce3/open-math-agents/tree/ee54305c0777281d1b76fd0f550733b9c0d1a39b/research/oeis-a308247/six-terms
-- Credit: @TataSatyaPratheek for the formal power tests in case 7
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a308247.R1.H1.lean
-- Source: my earlier proof of the 29-smooth case, https://lefttosolve.com/r/147824
-- Source: my reduction of these cases, https://lefttosolve.com/r/147831
-- Source: my original proof https://lefttosolve.com/r/148852 and ternary lift in https://lefttosolve.com/r/153735

/-!
# The obstruction for 31-smooth numbers with the first operand even

We exhibit a modulus ruling out the difference 51292187 even without
the bounds on the two operands. The first variable of the search is
always even. For an even second operand we swap the variables and use
the negative of the difference modulo the chosen modulus.

Each allowed prime divides the modulus and is coprime to the gap.
Thus that prime occurs on at most one side. We enumerate the supports
and use two classes of residues to constrain exponent parities. Every
bit pattern has a slot in the starting mask. A surviving slot gives
positive exponents modulo 2 on the specified supports.

We first test whether any lift to period 4 is possible. Then the main
calculation refines the residues through periods 6, 12, 24, 48. A bit
represents a simultaneous choice of the next exponent digits. Modular
powers filter many choices at once. The tables are checked for every
possible residue and digit, with separate arguments for prime powers
and divisors of the gap. Each test only needs to preserve the bit of
a genuine solution. Reaching the end with no such bit is a contradiction.

The first implementation exceeded its server time limit (receipt 148852).
The ternary lift constructs its right-hand columns from the allowed
left-hand digits. Within this lift the left support uses reverse indexing,
both when building and when extracting bits. The updated proof also uses
bit intersections to extract blocks.

The extra pruning uses the identity v² ≡ 1 modulo 8 for odd v.
If the odd operand is b times such a square and b plus the gap
is nonzero modulo 8, the even operand a times u² is not divisible
by 8. Consequently u is odd. We can remove 2 from the remaining
exponent choices for all refinement stages.

All calculations are checked by the Lean kernel.
-/

namespace LiftGrid11p

/-- A true bit means that an exponent assignment is still possible.
Only the inclusion of actual solutions is needed for the argument. -/
def Has (v j : Nat) : Prop := v.testBit j = true

def flag (u j : Nat) : Bool := Nat.beq (Nat.mod (Nat.shiftRight u j) 2) 1
def full (n : Nat) := Nat.sub (Nat.shiftLeft 1 n) 1
def span (m : Nat) (ps : List Nat) := Nat.pow m ps.length

theorem flag_iff {u j : Nat} : flag u j = true ↔ Has u j := by
  unfold flag Has
  rw [Nat.beq_eq, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  change (u >>> j) % 2 = 1 ↔ _
  rw [Nat.shiftRight_eq_div_pow]

variable {a b c i j w m e : Nat}

theorem full_has (h : j < w) : Has (full w) j := by
  change ((1 <<< w : Nat) - 1).testBit j = true
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true h

theorem Has.ne (h : Has a i) : a ≠ 0 := by
  intro eq
  subst a
  have h0 := Nat.testBit_lt_two_pow (i := i) (Nat.pow_pos (show 0 < 2 by decide))
  exact Bool.noConfusion ((show Nat.testBit 0 i = true from h).symm.trans h0)

theorem Has.both (h : Has a j) (g : Has b j) : Has (Nat.land a b) j := by
  change (a &&& b).testBit j = true
  rw [Nat.testBit_and, Bool.and_eq_true]
  exact ⟨h,g⟩

theorem Has.left (h : Has a j) (r : Nat) : Has (Nat.lor a r) j := by
  change (a ||| r).testBit j = true
  rw [Nat.testBit_or, Bool.or_eq_true]
  exact .inl h

theorem Has.right (h : Has a j) (r : Nat) : Has (Nat.lor r a) j := by
  change (r ||| a).testBit j = true
  rw [Nat.testBit_or, Bool.or_eq_true]
  exact .inr h

theorem Has.move (h : Has a j) (v : Nat) : Has (Nat.shiftLeft a v) (j+v) := by
  change (a <<< v).testBit (j+v) = true
  rw [Nat.testBit_shiftLeft, Nat.add_sub_cancel, Bool.and_eq_true]
  exact ⟨decide_eq_true (by omega),h⟩

theorem Has.back (h : Has a (w+j)) : Has (Nat.shiftRight a w) j := by
  change (a >>> w).testBit j = true
  rw [Nat.testBit_shiftRight]
  exact h

theorem Has.low (h : Has a j) (hj : j < w) : Has (Nat.mod a (Nat.shiftLeft 1 w)) j := by
  change (a % ((1 : Nat) <<< w)).testBit j = true
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_mod_two_pow, Bool.and_eq_true]
  exact ⟨decide_eq_true hj,h⟩

def du (w a b : Nat) := Nat.lor a (Nat.shiftLeft b w)
def tri (w a b c : Nat) := du w a (du w b c)

theorem du0 (h : Has a j) : Has (du w a b) (j+w*0) := by
  rw [Nat.mul_zero, Nat.add_zero]
  exact h.left _

theorem du1 (h : Has b j) : Has (du w a b) (j+w*1) := by
  rw [Nat.mul_one]
  exact (h.move w).right _

theorem tri0 (h : Has a j) : Has (tri w a b c) (j+w*0) := du0 h
theorem tri1 (h : Has b j) : Has (tri w a b c) (j+w*1) := du1 (h.left _)
theorem tri2 (h : Has c j) : Has (tri w a b c) (j+w*2) := by
  rw [Nat.mul_two, ← Nat.add_assoc]
  exact (((h.move w).right _).move w).right _

structure Bands where
  x : Nat
  y : Nat
  z : Nat

def Bands.get (b : Bands) (i : Nat) := bif Nat.beq i 0 then b.x else
  bif Nat.beq i 1 then b.y else b.z

def extend (m w h : Nat) (b : Bands) : Bands :=
  bif Nat.beq m 2 then
    bif Nat.beq h 1 then ⟨du w b.x b.y, du w b.y b.x, 0⟩
    else ⟨du w b.x b.x, du w b.y b.y, 0⟩
  else
    bif Nat.beq h 1 then
      ⟨tri w b.x b.z b.y, tri w b.y b.x b.z, tri w b.z b.y b.x⟩
    else bif Nat.beq h 2 then
      ⟨tri w b.x b.y b.z, tri w b.y b.z b.x, tri w b.z b.x b.y⟩
    else
      ⟨tri w b.x b.x b.x, tri w b.y b.y b.y, tri w b.z b.z b.z⟩

def Base (m : Nat) : Prop := m = 2 ∨ m = 3

theorem Base.pos (hm : Base m) : 0 < m := by unfold Base at hm; omega

theorem extend_mem {q : Nat} {v : Bands} (hm : Base m)
    (he : e < m) (hi : i < m) (hq : q < m) (h : Has (v.get i) j) :
    Has ((extend m w q v).get ((i+e*q)%m)) (j+w*e) := by
  rcases hm with rfl | rfl
  · rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl <;>
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;>
      first | exact du0 h | exact du1 h
  · rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl <;>
      first | exact tri0 h | exact tri1 h | exact tri2 h

end LiftGrid11p

namespace LiftGrid11p

def addr (m : Nat) (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | p::ps => f p % m + m * addr m f ps

def shade (m : Nat) (f tone : Nat → Nat) : List Nat → Nat
  | [] => 0
  | p::ps => (f p % m * tone p + shade m f tone ps) % m

def paint (m : Nat) (tone : Nat → Nat) : List Nat → Nat → Bands → Bands
  | [], _, b => b
  | p::ps, w, b => paint m tone ps (Nat.mul w m) (extend m w (tone p) b)

variable {m w j i : Nat} {b : Bands} {tone : Nat → Nat} {us vs : List Nat}

theorem span_cons (m p : Nat) (ps : List Nat) : span m (p::ps) = m * span m ps := by
  change m ^ (ps.length+1) = m * m ^ ps.length
  rw [Nat.pow_succ, Nat.mul_comm]

theorem addr_lt (hm : Base m) (f : Nat → Nat) (us : List Nat) :
    addr m f us < span m us := by
  induction us with
  | nil => exact Nat.zero_lt_one
  | cons p ps ih =>
    rw [addr, span_cons]
    have hd := Nat.mod_lt (f p) hm.pos
    have hs := Nat.mul_le_mul_left m (show addr m f ps + 1 ≤ span m ps from ih)
    rw [Nat.mul_succ] at hs
    omega

theorem shade_lt (hm : Base m) (f t : Nat → Nat) (us : List Nat) : shade m f t us < m := by
  cases us with
  | nil => exact hm.pos
  | cons => rw [shade]; exact Nat.mod_lt _ hm.pos

theorem paint_mem (hm : Base m) (f : Nat → Nat) (ht : ∀ p ∈ us, tone p < m)
    (hi : i < m) (h : Has (b.get i) j) :
    Has ((paint m tone us w b).get ((i + shade m f tone us) % m)) (j + w * addr m f us) := by
  induction us generalizing w b i j with
  | nil =>
    simpa only [paint, shade, addr, Nat.add_zero, Nat.mul_zero, Nat.mod_eq_of_lt hi] using h
  | cons p ps ih =>
    have hh := extend_mem (w := w) hm (Nat.mod_lt (f p) hm.pos) hi (ht p (.head _)) h
    have hc := ih (w := w*m) (fun q hq => ht q (.tail _ hq)) (Nat.mod_lt _ hm.pos) hh
    rw [Nat.mod_add_mod, Nat.add_assoc i] at hc
    rw [paint, shade, addr, Nat.add_mod_mod, Nat.mul_add, ← Nat.mul_assoc w m, ← Nat.add_assoc j]
    exact hc

/-- The product index uses the places of the first support first. -/
def pos (m : Nat) (us vs : List Nat) (f g : Nat → Nat) :=
  addr m f us + span m us * addr m g vs

def width (m : Nat) (us vs : List Nat) := Nat.mul (span m us) (span m vs)

theorem pos_lt (hm : Base m) (f g : Nat → Nat) :
    pos m us vs f g < width m us vs := by
  unfold pos
  change _ < span m us * span m vs
  have hx := addr_lt hm f us
  have hy := Nat.mul_le_mul_left (span m us)
    (show addr m g vs + 1 ≤ span m vs from addr_lt hm g vs)
  rw [Nat.mul_succ] at hy
  omega

def leftSide (m : Nat) (us vs : List Nat) (t : Nat → Nat) :=
  paint m (fun _ => 0) vs (span m us) (paint m t us 1 ⟨1,0,0⟩)

def rightSide (m : Nat) (us vs : List Nat) (t : Nat → Nat) :=
  paint m t vs (span m us) ⟨full (span m us),0,0⟩

theorem sides_mem (hm : Base m) (f g : Nat → Nat) {t u : Nat → Nat}
    (ht : ∀ p ∈ us, t p < m) (hu : ∀ p ∈ vs, u p < m) :
    Has ((leftSide m us vs t).get (shade m f t us)) (pos m us vs f g) ∧
    Has ((rightSide m us vs u).get (shade m g u vs)) (pos m us vs f g) := by
  have hx := paint_mem (w := 1) (b := ⟨1,0,0⟩) (j := 0) hm f ht hm.pos (by rfl)
  rw [Nat.zero_add, Nat.mod_eq_of_lt (shade_lt hm f t us), Nat.zero_add, Nat.one_mul] at hx
  have he : shade m g (fun _ => 0) vs = 0 := by
    induction vs with
    | nil => rfl
    | cons p ps ih =>
      rw [shade, Nat.mul_zero, Nat.zero_add, ih (fun q hq => hu q (.tail _ hq)), Nat.zero_mod]
  have hl := paint_mem (w := span m us) (us := vs) (tone := fun _ => 0)
    hm g (fun _ _ => hm.pos) (shade_lt hm f t us) hx
  rw [he, Nat.add_zero, Nat.mod_eq_of_lt (shade_lt hm f t us)] at hl
  have hr := paint_mem (w := span m us) (b := ⟨full (span m us),0,0⟩) (j := addr m f us)
    hm g hu hm.pos (full_has (addr_lt hm f us))
  rw [Nat.zero_add, Nat.mod_eq_of_lt (shade_lt hm g u vs)] at hr
  exact ⟨hl,hr⟩

end LiftGrid11p

namespace LiftGrid11p

def twice (w x : Nat) := du w x x

def bank (w u v t k a : Nat) :=
  Nat.shiftLeft (twice (Nat.mul w t) (twice (Nat.mul w v) (twice (Nat.mul w u) a))) (Nat.mul w k)

def tape (w : Nat) (a b : Bands) :=
  Nat.lor (Nat.lor (bank w 2 4 8 1 (Nat.land a.x b.x)) (bank w 1 4 8 2 (Nat.land a.y b.x)))
    (Nat.lor (bank w 1 2 8 4 (Nat.land a.x b.y)) (bank w 1 2 4 8 (Nat.land a.y b.y)))

def pick2 (w code : Nat) (a b : Bands) :=
  Nat.shiftRight (tape w a b) (Nat.mul w code)

variable {w m c i j z x y a b u v t k : Nat}

theorem Has.twice_at (h : Has x z) (w : Nat) (hy : y < 2) :
    Has (twice w x) (z+w*y) := by
  rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl
  · exact du0 h
  · exact du1 h

theorem bank_at {d e f : Nat} (h : Has x z) (hd : d < 2) (he : e < 2) (hf : f < 2)
    (hc : c = u*d + v*e + t*f + k) :
    Has (bank w u v t k x) (w*c+z) := by
  have H := (((h.twice_at (w*u) hd).twice_at (w*v) he).twice_at (w*t) hf).move (w*k)
  rw [hc, Nat.add_comm _ z]
  simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc] at H ⊢
  exact H

theorem pick2_mem {A B : Bands} (hi : i < 2) (hj : j < 2)
    (hx : Has (A.get i) z) (hy : Has (B.get j) z)
    (hc : c < 16) (hb : Has c (i + 2*j)) :
    Has (pick2 w c A B) z := by
  have d : c % 2 < 2 := by omega
  have e : c / 2 % 2 < 2 := by omega
  have f : c / 4 % 2 < 2 := by omega
  have g : c / 8 % 2 < 2 := by omega
  apply Has.back
  change Has (tape w A B) (w*c+z)
  have h := hx.both hy
  unfold Has at hb
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hb
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · change c / 1 % 2 = 1 at hb
    apply Has.left
    apply Has.left
    exact bank_at h e f g (by omega)
  · change c / 4 % 2 = 1 at hb
    apply Has.right
    apply Has.left
    exact bank_at h d e g (by omega)
  · change c / 2 % 2 = 1 at hb
    apply Has.left
    apply Has.right
    exact bank_at h d f g (by omega)
  · change c / 8 % 2 = 1 at hb
    apply Has.right
    apply Has.right
    exact bank_at h d e f (by omega)

def marked (u i a : Nat) := bif flag u i then a else 0

def select3 (u : Nat) (a : Bands) :=
  Nat.lor (marked u 0 a.x) (Nat.lor (marked u 1 a.y) (marked u 2 a.z))

def pick3 (c : Nat) (a b : Bands) :=
  Nat.lor (Nat.land (select3 c a) b.x)
    (Nat.lor (Nat.land (select3 (Nat.shiftRight c 3) a) b.y)
      (Nat.land (select3 (Nat.shiftRight c 6) a) b.z))

theorem marked_mem (hc : Has c i) (h : Has a z) : Has (marked c i a) z := by
  rw [marked,flag_iff.mpr hc]
  exact h

theorem select3_mem {A : Bands} (hi : i < 3) (hx : Has (A.get i) z) (hc : Has c i) :
    Has (select3 c A) z := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · exact (marked_mem hc hx).left _
  · exact ((marked_mem hc hx).left _).right _
  · exact ((marked_mem hc hx).right _).right _

theorem pick3_mem {A B : Bands} (hi : i < 3) (hj : j < 3)
    (hx : Has (A.get i) z) (hy : Has (B.get j) z)
    (hb : Has c (i + 3*j)) : Has (pick3 c A B) z := by
  rw [Nat.add_comm] at hb
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · rw [Nat.mul_zero,Nat.zero_add] at hb
    exact ((select3_mem hi hx hb).both hy).left _
  · exact (((select3_mem hi hx (Has.back (w := 3) hb)).both hy).left _).right _
  · exact (((select3_mem hi hx (Has.back (w := 6) hb)).both hy).right _).right _

def pick (m w c : Nat) (A B : Bands) :=
  bif Nat.beq m 2 then pick2 w c A B else pick3 c A B

theorem pick_mem {A B : Bands} (hm : Base m) (hi : i < m) (hj : j < m)
    (hx : Has (A.get i) z) (hy : Has (B.get j) z)
    (hc : c < 2^(m*m)) (hb : Has c (i + m*j)) : Has (pick m w c A B) z := by
  rcases hm with rfl | rfl
  · exact pick2_mem hi hj hx hy hc hb
  · exact pick3_mem hi hj hx hy hb

end LiftGrid11p

namespace LiftGrid11p

/-- All exponents in pv are nonnegative. Earlier digits are kept in a. -/
def pv (f : Nat → Nat) : List Nat → Nat
  | [] => 1
  | p :: ps => p ^ f p * pv f ps

variable {c a b u v m k h g i j q t x y : Nat} {ps : List Nat} {f : Nat → Nat}

theorem split_pv (m : Nat) (f : Nat → Nat) (us : List Nat) :
    pv f us = pv (fun p => f p % m) us * (pv (fun p => f p / m) us) ^ m := by
  induction us with
  | nil => simp [pv]
  | cons p us ih =>
    rw [pv, pv, pv, ih, mul_pow]
    have hpow : p ^ (f p % m) * (p ^ (f p / m)) ^ m = p ^ f p := by
      rw [← pow_mul, Nat.mul_comm (f p / m) m, ← pow_add, Nat.mod_add_div]
    rw [← hpow]
    ac_rfl

def nextVal (a k m : Nat) (us : List Nat) (f : Nat → Nat) :=
  a * (pv (fun p => f p % m) us)^k

theorem higher (he : x = a * (pv f ps)^k) (m : Nat) :
    x = nextVal a k m ps f * (pv (fun p => f p / m) ps)^(k*m) := by
  unfold nextVal
  rw [he,split_pv m f ps,mul_pow, ← pow_mul, Nat.mul_comm m k,mul_assoc]

theorem replacePow (hr : c*u ≡ c*v [MOD q]) (n : Nat) :
    c*u^n ≡ c*v^n [MOD q] := by
  induction n with
  | zero => simp only [pow_zero]; exact Nat.ModEq.refl _
  | succ n ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    refine (ih.mul_right _).trans ?_
    rw [mul_assoc, mul_comm (v^n) u, ← mul_assoc, mul_assoc c (v^n) v, mul_comm (v^n) v, ← mul_assoc]
    exact hr.mul_right _

theorem turn_reduce (hr : g^m ≡ 1 [MOD q]) (n : Nat) :
    g^n ≡ g^(n%m) [MOD q] := by
  have r := (hr.pow (n/m)).mul_left (g^(n%m))
  rw [one_pow,mul_one, ← pow_mul, ← pow_add,Nat.mod_add_div] at r
  exact r

theorem rotated (hr : g^m ≡ 1 [MOD q]) (f tone : Nat → Nat)
    (ha : ∀ p ∈ ps, c*p^k ≡ c*g^(tone p) [MOD q]) :
    c * (pv f ps)^k ≡ c * g^(shade m f tone ps) [MOD q] := by
  induction ps with
  | nil => simp only [shade,pv,one_pow,pow_zero]; exact Nat.ModEq.refl _
  | cons p ps ih =>
    rw [pv,mul_pow,← pow_mul,Nat.mul_comm (f p) k,pow_mul,← mul_assoc]
    have hp := replacePow (ha p (.head _)) (f p)
    have hp' := ((turn_reduce hr (f p)).pow (tone p)).mul_left c
    rw [← pow_mul, Nat.mul_comm (f p) (tone p), pow_mul, ← pow_mul g (f p % m) (tone p)] at hp'
    refine ((hp.trans hp').mul_right _).trans ?_
    rw [mul_assoc, mul_comm (g^_), ← mul_assoc]
    refine ((ih (fun z hz => ha z (.tail _ hz))).mul_right _).trans ?_
    rw [mul_assoc, mul_comm (g^_), ← pow_add, shade]
    exact (turn_reduce hr _).mul_left _

theorem active_dvd (ht : t ∈ ps) (hf : f t ≠ 0) : t ∣ pv f ps := by
  induction ps with
  | nil => cases ht
  | cons p ps ih =>
    rw [pv]
    rcases List.mem_cons.mp ht with rfl | ht
    · exact dvd_mul_of_dvd_left (dvd_pow_self _ hf) _
    · exact dvd_mul_of_dvd_right (ih ht) _

/-- When t divides the old product, an additional factor t can force
zero modulo a new power of t. The other primes preserve this residue. -/
theorem special_case (he : x = a * (pv f ps)^k)
    (hd : t ∣ a) (hz : t^(k+1) ≡ 0 [MOD q])
    (hs : ∀ p ∈ ps, p ≠ t → t*p^k ≡ t [MOD q])
    {tone : Nat → Nat} (ht : ∀ p ∈ ps, p ≠ t → tone p = 0) (m : Nat) :
    (shade m f tone ps = 0 ∧ x ≡ a [MOD q]) ∨ x ≡ 0 [MOD q] := by
  by_cases act : t ∈ ps ∧ f t ≠ 0
  · right
    rw [he]
    apply Nat.modEq_zero_iff_dvd.mpr
    have hdiv := Nat.modEq_zero_iff_dvd.mp hz
    rw [pow_succ, mul_comm] at hdiv
    exact hdiv.trans (Nat.mul_dvd_mul hd (pow_dvd_pow_of_dvd (active_dvd act.1 act.2) k))
  left
  rw [he]
  clear he
  induction ps with
  | nil => rw [shade,pv,one_pow,mul_one]; exact ⟨rfl, Nat.ModEq.refl _⟩
  | cons p ps ih =>
    obtain ⟨e,r⟩ := ih (fun z hz => hs z (.tail _ hz))
      (fun z hz => ht z (.tail _ hz)) (fun h => act ⟨.tail _ h.1,h.2⟩)
    rw [pv,mul_pow, ← pow_mul, Nat.mul_comm (f p) k,pow_mul,← mul_assoc,shade,e,Nat.add_zero]
    by_cases h : p = t
    · subst p
      have hf : f t = 0 := by
        by_contra ne
        exact act ⟨.head _,ne⟩
      rw [hf,Nat.zero_mod,Nat.zero_mul,Nat.zero_mod,pow_zero,mul_one]
      exact ⟨rfl,r⟩
    rw [ht p (.head _) h,Nat.mul_zero,Nat.zero_mod]
    refine ⟨rfl, ?_⟩
    have hb : a*(p^k) ≡ a*1 [MOD q] := by
      obtain ⟨b,rfl⟩ := hd
      rw [mul_one, mul_comm t b,mul_assoc]
      exact (hs p (.head _) h).mul_left _
    have hh := replacePow hb (f p)
    rw [one_pow,mul_one] at hh
    exact (hh.mul_right _).trans r

end LiftGrid11p

namespace LiftGrid11p

structure Data where
  ps : List Nat
  gap : Nat
  base : Nat

/-- Powers are read modulo q. The residue g is the multiplier for one
step of the rotation. For an exceptional prime t the extra exponent of
t can force zero. The fields u,v encode the choices of the multipliers.
The final three fields encode the allowed pairs. -/
structure Rule where
  q : Nat
  h : Nat
  t : Nat
  g : Nat
  u : Nat
  v : Nat
  s : Nat
  tags : Nat
  bits : Nat

def Rule.mark (r : Rule) (p : Nat) :=
  bif flag r.u p then 1 else bif flag r.v p then 2 else 0

def Rule.bad (r : Rule) (a : Nat) :=
  !(Nat.beq r.t 0) && Nat.beq (Nat.mod a r.t) 0

def Rule.tone (r : Rule) (a : Nat) : Nat → Nat :=
  bif r.bad a then (fun p => bif Nat.beq p r.t then 1 else 0) else r.mark

def Rule.Rotates (d : Data) (k m : Nat) (r : Rule) : Prop :=
  0 < r.q ∧ 0 < r.h ∧ r.q ∣ d.base ∧ r.g^m ≡ 1 [MOD r.q] ∧
  (∀ p ∈ d.ps, r.mark p < m ∧
    ((r.t = 0 ∨ p ≠ r.t) → p*p^(k*r.h) ≡ p*r.g^(r.mark p) [MOD r.q])) ∧
  (r.t = 0 ∨ (r.h = 1 ∧ r.t ∣ r.q ∧ r.t^(k+1) ≡ 0 [MOD r.q] ∧
    ∀ p ∈ d.ps, p ≠ r.t → r.t*p^k ≡ r.t [MOD r.q]))

def Rule.View (r : Rule) (a i x : Nat) : Prop :=
  if r.bad a then (i = 0 ∧ x ≡ a [MOD r.q]) ∨ x ≡ 0 [MOD r.q]
  else x^r.h ≡ a^r.h * r.g^i [MOD r.q]

def Based (d : Data) (us : List Nat) (a : Nat) :=
  ∀ p ∈ us, p ∈ d.ps ∧ p ∣ a

variable {r : Rule} {k m a x p : Nat} {d : Data} {us : List Nat} {f : Nat → Nat}

theorem Rule.bad_eq : r.bad a = true ↔ r.t ≠ 0 ∧ r.t ∣ a := by
  unfold bad
  rw [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq]
  change (Nat.beq r.t 0 = false ∧ a % r.t = 0) ↔ _
  simp only [Bool.eq_false_iff, ne_eq, Nat.beq_eq, Nat.dvd_iff_mod_eq_zero]

theorem Rule.Rotates.bound (hr : Rule.Rotates d k m r) (hm : Base m) (a : Nat) (hp : p ∈ d.ps) :
    r.tone a p < m := by
  unfold tone
  cases r.bad a
  · exact (hr.2.2.2.2.1 p hp).1
  · change (bif Nat.beq p r.t then 1 else 0) < m
    cases Nat.beq p r.t <;> rcases hm with rfl | rfl <;> decide

theorem Rule.Rotates.view (hr : Rule.Rotates d k m r) (ha : Based d us a)
    (he : x = a * (pv f us)^k) :
    r.View a (shade m f (r.tone a) us) x := by
  obtain ⟨_, hh, _, hg, hp, hs⟩ := hr
  unfold View
  split
  · rename_i hb
    obtain ⟨ht,hd⟩ := Rule.bad_eq.mp hb
    obtain ⟨_,_,hz,hf⟩ := hs.resolve_left ht
    apply special_case he hd hz (fun p h => hf p (ha p h).1)
    intro p _ hne
    unfold Rule.tone
    simp [hb,show Nat.beq p r.t = false from Bool.eq_false_iff.mpr (fun e => hne (Nat.beq_eq.mp e))]
  · rename_i hb
    rw [he,mul_pow,← pow_mul]
    apply rotated hg
    intro p h
    obtain ⟨hin,hda⟩ := ha p h
    have ok : r.t = 0 ∨ p ≠ r.t := by
      by_cases ht : r.t = 0
      · exact .inl ht
      exact .inr fun e => hb (Rule.bad_eq.mpr ⟨ht,e ▸ hda⟩)
    have z := (hp p hin).2 ok
    obtain ⟨b,hb'⟩ := dvd_pow hda hh.ne'
    have ee := Bool.eq_false_iff.mpr hb
    rw [hb',Nat.mul_comm p b,Nat.mul_assoc,Nat.mul_assoc]
    simp only [Rule.tone,ee,cond_false]
    exact z.mul_left _

def smallPower (z h q : Nat) : Nat :=
  bif Nat.ble h 6000 then Nat.pow z h else
    Nat.mul (Nat.pow (Nat.mod (Nat.pow z 197) q) (Nat.div h 197)) (Nat.pow z (Nat.mod h 197))

theorem smallPower_ok (z h q : Nat) : smallPower z h q ≡ z^h [MOD q] := by
  unfold smallPower
  cases Nat.ble h 6000 with
  | true => exact Nat.ModEq.refl _
  | false =>
    change ((z ^ 197) % q) ^ (h / 197) * z ^ (h % 197) ≡ z ^ h [MOD q]
    have hx : (z ^ 197) % q ≡ z ^ 197 [MOD q] := Nat.mod_mod _ _
    refine ((hx.pow (h / 197)).mul_right (z ^ (h % 197))).trans ?_
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]

def Rule.value (r : Rule) (a : Nat) :=
  Nat.mod (smallPower (Nat.mod a r.q) r.h r.q) r.q

theorem Rule.value_eq (r : Rule) (a : Nat) : r.value a = a ^ r.h % r.q := by
  change smallPower (a % r.q) r.h r.q % r.q = _
  rw [show smallPower (a % r.q) r.h r.q % r.q = (a % r.q)^r.h % r.q from smallPower_ok _ _ _,
    ← Nat.pow_mod]

end LiftGrid11p

namespace LiftGrid11p

variable {r : Rule} {d : Data} {m a b x y k i j z t : Nat}

/-- A table may put different residues in the same slot. It need only
accept every attainable pair. When no table is given, compare directly. -/
def Rule.tag (r : Rule) (v : Nat) :=
  bif Nat.beq r.tags 0 then Nat.mod v r.s
  else Nat.mod (Nat.shiftRight r.tags (Nat.mul 8 v)) 256

def Rule.table (r : Rule) (m u v : Nat) :=
  let index := Nat.add (Nat.mul (r.tag u) r.s) (r.tag v)
  Nat.shiftRight r.bits (Nat.mul (Nat.mul m m) index)

def Rule.unwind (r : Rule) (m v i : Nat) :=
  Nat.mod (Nat.mul (r.value v) (Nat.pow r.g (Nat.sub m i))) r.q

def Rule.cmp (r : Rule) (a b e : Nat) : Bool :=
  Nat.beq (Nat.mod (Nat.mul a (Nat.pow r.g e)) r.q) b

def Rule.direct (r : Rule) (m u v : Nat) :=
  bif Nat.beq m 2 then
    Nat.lor (bif r.cmp u v 0 then 9 else 0) (bif r.cmp u v 1 then 6 else 0)
  else
    Nat.lor (bif r.cmp u v 0 then 273 else 0)
      (Nat.lor (bif r.cmp u v 1 then 98 else 0) (bif r.cmp u v 2 then 140 else 0))

def Rule.raw (r : Rule) (m a b : Nat) :=
  bif Nat.beq r.s 0 then r.direct m (r.value a) (r.value b)
  else r.table m (r.value a) (r.value b)

def Rule.code (r : Rule) (m a b : Nat) :=
  Nat.mod (r.raw m a b) (Nat.shiftLeft 1 (Nat.mul m m))

theorem Rule.code_lt : r.code m a b < 2^(m*m) := by
  change r.raw m a b % ((1:Nat) <<< (m*m)) < _
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem Rule.normal (ht : r.t = 0) (hv : r.View a i x) :
    x^r.h ≡ a^r.h * r.g^i [MOD r.q] := by
  have hn : ¬ r.bad a = true := fun h => (Rule.bad_eq.mp h).1 ht
  simpa only [View,if_neg hn] using hv

theorem Rule.undo (hg : r.g^m ≡ 1 [MOD r.q]) (hi : i < m)
    (hv : x^r.h ≡ a^r.h*r.g^i [MOD r.q]) (hx : x ≡ z [MOD r.q]) :
    r.value a = r.unwind m z i := by
  have t := ((hx.symm.pow r.h).trans hv).mul_right (r.g^(m-i))
  rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hi.le] at t
  have t' := t.trans (hg.mul_left (a^r.h))
  rw [mul_one] at t'
  change r.value a = r.value z * r.g^(m-i) % r.q
  rw [value_eq, value_eq, Nat.mod_mul_mod]
  exact t'.symm

theorem Rule.cmp_true (hg : r.g^m ≡ 1 [MOD r.q]) (hj : j < m)
    (he : a^r.h * r.g^i ≡ b^r.h * r.g^j [MOD r.q]) :
    r.cmp (r.value a) (r.value b) ((i+(m-j))%m) = true := by
  have ht := he.mul_right (r.g^(m-j))
  rw [mul_assoc, mul_assoc (b^r.h), ← pow_add, ← pow_add, Nat.add_sub_of_le hj.le] at ht
  have h := (((turn_reduce hg (i+(m-j))).symm.mul_left _).trans ht).trans (hg.mul_left _)
  rw [mul_one] at h
  unfold cmp
  rw [Nat.beq_eq,value_eq,value_eq]
  change (a^r.h%r.q) * r.g^((i+(m-j))%m) % r.q = _
  rw [Nat.mod_mul_mod]
  exact h

theorem Rule.direct_mem (hm : Base m) (hi : i < m) (hj : j < m)
    (h : r.cmp a b ((i+(m-j))%m) = true) :
    Has (r.direct m a b) (i+m*j) := by
  rcases hm with rfl | rfl
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · change r.cmp a b 0 = true at h
      unfold direct
      rw [h]
      exact Has.left (by rfl) _
    · change r.cmp a b 1 = true at h
      unfold direct
      rw [h]
      exact Has.right (by rfl) _
    · change r.cmp a b 1 = true at h
      unfold direct
      rw [h]
      exact Has.right (by rfl) _
    · change r.cmp a b 0 = true at h
      unfold direct
      rw [h]
      exact Has.left (by rfl) _
  · rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
      first
      | (change r.cmp a b 0 = true at h; unfold direct; rw [h]; exact Has.left (by rfl) _)
      | (change r.cmp a b 1 = true at h; unfold direct; rw [h]; exact Has.right (Has.left (by rfl) _) _)
      | (change r.cmp a b 2 = true at h; unfold direct; rw [h]; exact Has.right (Has.right (by rfl) _) _)

def Ordinary (d : Data) (m : Nat) (r : Rule) :=
  ∀ z ∈ List.range r.q, ∀ i ∈ List.range m, ∀ j ∈ List.range m,
    flag (r.table m (r.unwind m (z+d.gap) i) (r.unwind m z j)) (i+m*j) = true

theorem ordinary_sound (hr : Rule.Rotates d k m r) (ht : r.t = 0)
    (hv : if r.s = 0 then r.q ∣ d.gap else Ordinary d m r)
    (hm : Base m) (hi : i < m) (hj : j < m)
    (ha : r.View a i x) (hb : r.View b j y) (hc : x ≡ y + d.gap [MOD d.base]) :
    Has (r.raw m a b) (i+m*j) := by
  obtain ⟨hq,_,hd,hg,_⟩ := hr
  have hx := Rule.normal ht ha
  have hy := Rule.normal ht hb
  have hs := hc.of_dvd hd
  unfold Rule.raw
  by_cases eq : r.s = 0
  · rw [if_pos eq] at hv
    rw [show Nat.beq r.s 0 = true from Nat.beq_eq.mpr eq]
    apply Rule.direct_mem hm hi hj
    have hw := (Nat.modEq_zero_iff_dvd.mpr hv).add_left y
    rw [add_zero] at hw
    exact Rule.cmp_true hg hj (hx.symm.trans (((hs.trans hw).pow r.h).trans hy))
  · rw [if_neg eq] at hv
    have hy' : y ≡ y % r.q [MOD r.q] := (Nat.mod_mod _ _).symm
    rw [show Nat.beq r.s 0 = false from Bool.eq_false_iff.mpr (fun h => eq (Nat.beq_eq.mp h)),
      Rule.undo hg hi hx (hs.trans (hy'.add_right d.gap)), Rule.undo hg hj hy hy']
    exact flag_iff.mp (hv _ (List.mem_range.mpr (Nat.mod_lt y hq))
      _ (List.mem_range.mpr hi) _ (List.mem_range.mpr hj))

end LiftGrid11p

namespace LiftGrid11p

variable {r : Rule} {d : Data} {a b k m i j x y : Nat}

def Rule.project (r : Rule) (u i : Nat) :=
  if u % r.t = 0 then (if i = 0 then u else 0) else u * r.g^i

def Exceptional (d : Data) (m : Nat) (r : Rule) :=
  ∀ u ∈ List.range r.q, ∀ v ∈ List.range r.q, ∀ i ∈ List.range m, ∀ j ∈ List.range m,
    (r.project u i ≡ r.project v j + d.gap [MOD r.q] ∨
     (r.t ∣ u ∧ 0 ≡ r.project v j + d.gap [MOD r.q]) ∨
     (r.t ∣ v ∧ r.project u i ≡ d.gap [MOD r.q])) →
    flag (r.table m u v) (i+m*j) = true

theorem Rule.shown (ht : r.t ≠ 0) (hd : r.t ∣ r.q) (hh : r.h = 1)
    (hv : r.View a i x) :
    x ≡ r.project (a % r.q) i [MOD r.q] ∨
      (r.t ∣ a % r.q ∧ x ≡ 0 [MOD r.q]) := by
  have he : a ≡ a % r.q [MOD r.q] := (Nat.mod_mod _ _).symm
  unfold View at hv
  unfold project
  rw [Nat.mod_mod_of_dvd _ hd]
  split at hv
  · rename_i hb
    have hp := (Rule.bad_eq.mp hb).2
    rcases hv with ⟨rfl,hv⟩ | hz
    · rw [if_pos (Nat.mod_eq_zero_of_dvd hp),if_pos rfl]
      exact .inl (hv.trans he)
    · exact .inr ⟨(he.dvd_iff hd).mp hp, hz⟩
  · rename_i hb
    have he' : a % r.t ≠ 0 := fun h =>
      hb (Rule.bad_eq.mpr ⟨ht,Nat.dvd_of_mod_eq_zero h⟩)
    rw [if_neg he']
    rw [hh,pow_one,pow_one] at hv
    exact .inl (hv.trans (he.mul_right _))

theorem exceptional_sound (hr : Rule.Rotates d k m r) (ht : r.t ≠ 0)
    (hv : r.s ≠ 0 ∧ Exceptional d m r)
    (hi : i < m) (hj : j < m) (ha : r.View a i x) (hb : r.View b j y)
    (hc : x ≡ y + d.gap [MOD d.base]) (hdg : ¬ r.q ∣ d.gap) :
    Has (r.raw m a b) (i+m*j) := by
  obtain ⟨hq,_,hd,_,_,hs⟩ := hr
  obtain ⟨hh,htq,_,_⟩ := hs.resolve_left ht
  unfold Rule.raw
  rw [show Nat.beq r.s 0 = false from Bool.eq_false_iff.mpr (fun h => hv.1 (Nat.beq_eq.mp h)),
    Rule.value_eq,Rule.value_eq,hh,pow_one,pow_one]
  apply flag_iff.mp
  apply hv.2 _ (List.mem_range.mpr (Nat.mod_lt a hq))
    _ (List.mem_range.mpr (Nat.mod_lt b hq)) _ (List.mem_range.mpr hi) _ (List.mem_range.mpr hj)
  rcases Rule.shown ht htq hh ha with h | ⟨ha',h⟩ <;>
    rcases Rule.shown ht htq hh hb with g | ⟨hb',g⟩ <;>
    have v := h.symm.trans ((hc.of_dvd hd).trans (g.add_right d.gap))
  · exact .inl v
  · rw [zero_add] at v
    exact .inr (.inr ⟨hb',v⟩)
  · exact .inr (.inl ⟨ha',v⟩)
  · rw [zero_add] at v
    exact (hdg (Nat.modEq_zero_iff_dvd.mp v.symm)).elim

def Rule.Good (d : Data) (k m : Nat) (r : Rule) :=
  Rule.Rotates d k m r ∧
  if r.t = 0 then (if r.s = 0 then r.q ∣ d.gap else Ordinary d m r)
  else (r.s ≠ 0 ∧ Exceptional d m r) ∧ ¬ r.q ∣ d.gap

theorem Rule.Good.has (hr : Rule.Good d k m r) (hm : Base m) (hi : i < m) (hj : j < m)
    (ha : r.View a i x) (hb : r.View b j y) (hc : x ≡ y + d.gap [MOD d.base]) :
    Has (r.code m a b) (i+m*j) := by
  obtain ⟨hs,ht⟩ := hr
  apply Has.low
  · split at ht
    · rename_i he
      exact ordinary_sound hs he ht hm hi hj ha hb hc
    · rename_i he
      exact exceptional_sound hs he ht.1 hi hj ha hb hc ht.2
  · change i+m*j < m*m
    rcases hm with rfl | rfl <;> omega

/-- One bit for every combination of digits. A genuine pair keeps
its bit through every test. -/
def mask (m : Nat) (us vs : List Nat) (a b : Nat) (r : Rule) :=
  pick m (width m us vs) (r.code m a b)
    (leftSide m us vs (r.tone a)) (rightSide m us vs (r.tone b))

def sieve (m : Nat) (us vs : List Nat) (a b : Nat) : Nat → List Rule → Nat
  | z, [] => z
  | z, r::rs => bif Nat.beq z 0 then 0 else sieve m us vs a b (Nat.land z (mask m us vs a b r)) rs

theorem sieve_mem {us vs : List Nat} {f g : Nat → Nat} {rs : List Rule} {z : Nat}
    (hm : Base m) (hr : ∀ r ∈ rs, Rule.Good d k m r)
    (hu : Based d us a) (hv : Based d vs b)
    (hx : x = a * (pv f us)^k) (hy : y = b * (pv g vs)^k)
    (hc : x ≡ y + d.gap [MOD d.base]) (hz : Has z (pos m us vs f g)) :
    Has (sieve m us vs a b z rs) (pos m us vs f g) := by
  induction rs generalizing z with
  | nil => exact hz
  | cons r rs ih =>
    have h := hr r (.head _)
    obtain ⟨hl,hr'⟩ := sides_mem hm f g
      (fun p hp => h.1.bound hm a (hu p hp).1)
      (fun p hp => h.1.bound hm b (hv p hp).1)
    have H := h.has hm (shade_lt hm f _ us) (shade_lt hm g _ vs)
      (h.1.view hu hx) (h.1.view hv hy) hc
    rw [sieve,show Nat.beq z 0 = false from
        Bool.eq_false_iff.mpr (fun h => hz.ne (Nat.beq_eq.mp h)),cond_false]
    exact ih (fun t ht => hr t (.tail _ ht)) (hz.both
      (pick_mem hm (shade_lt hm _ _ _) (shade_lt hm _ _ _) hl hr' Rule.code_lt H))

end LiftGrid11p

namespace LiftGrid11p

/-- Traverse the most significant places first. A zero mask discharges
an entire subtree, including all choices of the remaining digits. -/
def rank (m : Nat) (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | p::ps => span m ps * (f p % m) + rank m f ps

variable {m n a z i k p : Nat} {ps us vs : List Nat} {f g : Nat → Nat}

theorem addr_snoc (m : Nat) (f : Nat → Nat) (ps : List Nat) (p : Nat) :
    addr m f (ps ++ [p]) = span m ps * (f p % m) + addr m f ps := by
  induction ps with
  | nil => simp [addr,span]
  | cons x xs ih =>
    rw [List.cons_append,addr,addr,ih,span_cons,Nat.mul_add,← Nat.mul_assoc]
    omega

theorem rank_reverse (m : Nat) (f : Nat → Nat) (ps : List Nat) :
    rank m f ps = addr m f ps.reverse := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [rank,List.reverse_cons,addr_snoc,ih]
    simp only [span,List.length_reverse]

theorem pv_snoc (f : Nat → Nat) (ps : List Nat) (p : Nat) :
    pv f (ps ++ [p]) = p^f p * pv f ps := by
  induction ps with
  | nil => rfl
  | cons q ps ih => rw [List.cons_append,pv,ih,pv]; ac_rfl

theorem pv_reverse (f : Nat → Nat) (ps : List Nat) : pv f ps.reverse = pv f ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [List.reverse_cons,pv_snoc,ih,pv]

def scan (m k n : Nat) (next : Nat → Nat → Bool) : List Nat → Nat → Nat → Bool
  | [], a, z => Nat.beq z 0 || next a z
  | p::ps, a, z =>
    Nat.beq z 0 ||
    let w := Nat.mul n (span m ps)
    let hi := Nat.shiftRight z w
    let lim := full w
    let b := Nat.mul a (Nat.pow p k)
    scan m k n next ps a (Nat.land z lim) &&
      (bif Nat.beq m 2 then scan m k n next ps b hi
       else scan m k n next ps b (Nat.land hi lim) &&
        scan m k n next ps (Nat.mul b (Nat.pow p k)) (Nat.shiftRight hi w))

theorem scan_has {next : Nat → Nat → Bool} (hm : Base m) (hi : i < n)
    (hz : Has z (n*rank m f ps+i)) (he : scan m k n next ps a z = true) :
    ∃ t, Has t i ∧ next (nextVal a k m ps f) t = true := by
  induction ps generalizing a z with
  | nil =>
    rw [rank,Nat.mul_zero,Nat.zero_add] at hz
    rw [scan,Bool.or_eq_true,Nat.beq_eq] at he
    refine ⟨z,hz,?_⟩
    rw [nextVal,pv,one_pow,mul_one]
    exact he.resolve_left hz.ne
  | cons p ps ih =>
    rw [scan,Bool.or_eq_true,Nat.beq_eq] at he
    have h := he.resolve_left hz.ne
    rw [Bool.and_eq_true] at h
    have hlt : n*rank m f ps+i < n*span m ps := by
      have h' := addr_lt hm f ps.reverse
      rw [← rank_reverse] at h'
      simp only [span,List.length_reverse] at h'
      have hh := Nat.mul_le_mul_left n (show rank m f ps + 1 ≤ span m ps from h')
      rw [Nat.mul_succ] at hh
      omega
    rw [rank,Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc] at hz
    rw [nextVal,pv,mul_pow,← Nat.mul_assoc]
    have hd := Nat.mod_lt (f p) hm.pos
    rcases hm with rfl | rfl
    · rcases (show f p % 2 = 0 ∨ f p % 2 = 1 by omega) with h0 | h1
      · rw [h0,Nat.mul_zero,Nat.zero_add] at hz
        rw [h0,pow_zero,one_pow,mul_one]
        exact ih (hz.both (full_has hlt)) h.1
      · rw [h1,Nat.mul_one] at hz
        rw [h1,pow_one]
        exact ih (Has.back hz) h.2
    · rcases (show f p % 3 = 0 ∨ f p % 3 = 1 ∨ f p % 3 = 2 by omega) with h0 | h1 | h2
      · rw [h0,Nat.mul_zero,Nat.zero_add] at hz
        rw [h0,pow_zero,one_pow,mul_one]
        exact ih (hz.both (full_has hlt)) h.1
      · rw [h1,Nat.mul_one] at hz
        rw [h1,pow_one]
        have hh := h.2
        simp only [show Nat.beq 3 2 = false by rfl,cond_false,Bool.and_eq_true] at hh
        exact ih ((Has.back hz).both (full_has hlt)) hh.1
      · rw [h2,Nat.mul_two,Nat.add_assoc] at hz
        rw [h2,pow_two,mul_pow,← Nat.mul_assoc]
        have hh := h.2
        simp only [show Nat.beq 3 2 = false by rfl,cond_false,Bool.and_eq_true] at hh
        exact ih (Has.back (Has.back hz)) hh.2

def check (m k : Nat) (us vs : List Nat) (a b z : Nat) (next : Nat → Nat → Bool) :=
  scan m k (span m us)
    (fun v w => scan m k 1 (fun u _ => next u v) us.reverse a w) vs.reverse b z

theorem check_has {b : Nat} {next : Nat → Nat → Bool} (hm : Base m)
    (hz : Has z (pos m us vs f g)) (he : check m k us vs a b z next = true) :
    next (nextVal a k m us f) (nextVal b k m vs g) = true := by
  unfold pos at hz
  rw [Nat.add_comm] at hz
  have eq : rank m g vs.reverse = addr m g vs := by rw [rank_reverse,List.reverse_reverse]
  rw [← eq] at hz
  unfold check at he
  obtain ⟨u,hu,hh⟩ := scan_has hm (addr_lt hm f us) hz he
  have hg : nextVal b k m vs.reverse g = nextVal b k m vs g := by unfold nextVal; rw [pv_reverse]
  rw [hg] at hh
  have hx : Has u (1*rank m f us.reverse+0) := by
    rw [Nat.one_mul,Nat.add_zero,rank_reverse,List.reverse_reverse]
    exact hu
  obtain ⟨_,_,hc⟩ := scan_has hm Nat.zero_lt_one hx hh
  unfold nextVal at hc
  rw [pv_reverse] at hc
  exact hc

end LiftGrid11p

namespace LiftGrid11p

variable {d : Data} {us vs : List Nat}
  {m k a b x y : Nat} {f g : Nat → Nat}

theorem Based.next (ha : Based d us a) : Based d us (nextVal a k m us f) :=
  fun p hp => ⟨(ha p hp).1,dvd_mul_of_dvd_left (ha p hp).2 _⟩

end LiftGrid11p

namespace LiftGrid11p

/-- Two sets of residues, interchanged by the primes whose bits are set
in flips. Only the stated finite closure conditions are used. -/
structure Color where
  q : Nat
  omitP : Nat
  flips : Nat
  pos : Nat
  neg : Nat

structure Row where
  p : Nat
  col : Nat
  color : Color
  x : Bool
  y : Bool

def primes (us : List Row) := us.map Row.p

def Color.Fits (c : Color) (x : Nat) (b : Bool) : Prop :=
  Has (bif b then c.neg else c.pos) (x%c.q)

def Color.Good (d : Data) (c : Color) : Prop :=
  0 < c.q ∧ c.Fits 1 false ∧
    ∀ p ∈ d.ps, p ≠ c.omitP → ∀ z ∈ List.range c.q, ∀ b ∈ [false,true],
      c.Fits z b → c.Fits (p*z) (Bool.xor (flag c.flips p) b)

def parity (mask : Nat) : List Row → Nat
  | [] => 0
  | p::ps =>
    bif flag mask p.p then Nat.xor p.col (parity mask ps) else parity mask ps

def oddBit (n : Nat) := Nat.beq (Nat.mod n 2) 1

def Aligned (j : Nat) (f : Nat → Nat) (rs : List Row) :=
  ∀ r ∈ rs, r.col.testBit j = oddBit (f r.p)

def rich : List Row → Nat → Bool
  | [], v => !(Nat.beq v 0)
  | r::rs, v =>
    rich rs (Nat.land v r.col) && rich rs (Nat.land v (Nat.xor v r.col))

variable {d : Data} {c : Color} {v j z p x y : Nat} {b : Bool} {rs : List Row}
  {f : Nat → Nat}

theorem rich_sound (h : rich rs v = true) (f : Nat → Nat) :
    ∃ j, Has v j ∧ Aligned j f rs := by
  induction rs generalizing v with
  | nil =>
    rw [rich,Bool.not_eq_true',Bool.eq_false_iff] at h
    have h : v ≠ 0 := fun hv => h (Nat.beq_eq.mpr hv)
    obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero h
    exact ⟨i,hi,by simp [Aligned]⟩
  | cons r rs ih =>
    rw [rich,Bool.and_eq_true] at h
    cases he : oddBit (f r.p) with
    | false =>
      obtain ⟨i,hi,ha⟩ := ih h.2
      change (v &&& (v ^^^ r.col)).testBit i = true at hi
      rw [Nat.testBit_and,Nat.testBit_xor,Bool.and_eq_true] at hi
      refine ⟨i,hi.1,?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · rw [he]
        have ht := hi.2
        simp [hi.1] at ht
        exact ht
      · exact ha s hs
    | true =>
      obtain ⟨i,hi,ha⟩ := ih h.1
      change (v &&& r.col).testBit i = true at hi
      rw [Nat.testBit_and,Bool.and_eq_true] at hi
      refine ⟨i,hi.1,?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact hi.2.trans he.symm
      · exact ha s hs

theorem Color.Fits.move (h : c.Fits x b) (e : x ≡ y [MOD c.q]) : c.Fits y b := by
  unfold Color.Fits at *
  rwa [← show x%c.q = y%c.q from e]

theorem Color.Good.step (h : c.Good d) (hp : p ∈ d.ps) (ho : p ≠ c.omitP)
    (hz : c.Fits z b) : c.Fits (p*z) (Bool.xor (flag c.flips p) b) := by
  have eq : z % c.q ≡ z [MOD c.q] := Nat.mod_mod z c.q
  exact (h.2.2 p hp ho _ (List.mem_range.mpr (Nat.mod_lt _ h.1)) b
    (by cases b <;> simp) (hz.move eq.symm)).move (eq.mul_left p)

theorem Color.Good.steps (h : c.Good d) (hp : p ∈ d.ps) (ho : p ≠ c.omitP)
    (hz : c.Fits z b) (n : Nat) :
    c.Fits (p^n*z) (bif flag c.flips p then Bool.xor (oddBit n) b else b) := by
  induction n with
  | zero => rw [pow_zero,one_mul]; cases flag c.flips p <;> cases b <;> exact hz
  | succ n ih =>
    rw [pow_succ',Nat.mul_assoc]
    have hi := h.step hp ho ih
    have hn : oddBit (n+1) = !(oddBit n) := by
      apply Bool.eq_iff_iff.mpr
      simp only [oddBit,Nat.beq_eq,Bool.not_eq_true',Bool.eq_false_iff,ne_eq]
      change (n+1)%2 = 1 ↔ ¬ n%2 = 1
      omega
    rw [hn]
    generalize flag c.flips p = t at hi ⊢
    generalize oddBit n = w at hi ⊢
    cases t <;> cases w <;> cases b <;> exact hi

theorem Color.Good.product (h : c.Good d) (ha : Aligned j f rs)
    (hp : ∀ r ∈ rs, r.p ∈ d.ps ∧ r.p ≠ c.omitP) :
    c.Fits (pv f (primes rs)) ((parity c.flips rs).testBit j) := by
  induction rs with
  | nil =>
    simp only [primes,List.map_nil,pv,parity,Nat.zero_testBit]
    exact h.2.1
  | cons r rs ih =>
    have m := hp r (.head _)
    have ht := ih (fun s hs => ha s (.tail _ hs)) (fun s hs => hp s (.tail _ hs))
    have hl := h.steps m.1 m.2 ht (f r.p)
    rw [← ha r (.head _)] at hl
    change c.Fits (r.p^f r.p * pv f (primes rs)) _
    rw [parity]
    generalize flag c.flips r.p = u at hl ⊢
    cases u
    · exact hl
    · simp only [cond_true]
      change c.Fits _ ((r.col ^^^ parity c.flips rs).testBit j)
      rw [Nat.testBit_xor]
      exact hl

end LiftGrid11p

namespace LiftGrid11p

def aim (all v : Nat) (neg : Bool) : Nat := bif neg then v else Nat.xor all v

def constrain (all : Nat) (left : Bool) (us : List Row) : List Row → Nat → Nat
  | [], m => m
  | p::ps, m => bif Nat.beq m 0 then 0 else
    constrain all left us ps
      (Nat.land m (aim all (parity p.color.flips us) (bif left then p.x else p.y)))

def Row.goal (r : Row) (d : Data) (left : Bool) (a : Nat) : Prop :=
  if left then a ≡ d.gap [MOD r.p] else 0 ≡ a + d.gap [MOD r.p]

def Row.Good (d : Data) (r : Row) : Prop :=
  r.p ∈ d.ps ∧ r.p ∣ d.base ∧ ¬r.p ∣ d.gap ∧ r.color.q = r.p ∧
  r.color.omitP = r.p ∧ r.color.Good d ∧
  ∀ a ∈ List.range r.p, ∀ b ∈ [false,true], r.color.Fits a b →
    ∀ left ∈ [false,true], r.goal d left a → b = (bif left then r.x else r.y)

structure Side (d : Data) (j : Nat) (f : Nat → Nat) (rs : List Row) (x : Nat) : Prop where
  sound : ∀ r ∈ rs, r.Good d ∧ 0 < f r.p
  bits : Aligned j f rs
  product : x = pv f (primes rs)

variable {d : Data} {r : Row} {all j x y v z p : Nat} {b left : Bool}
  {us vs rs : List Row} {f g : Nat → Nat}

theorem aim_bit (ha : Has all j) (v : Nat) (t : Bool) :
    (aim all v t).testBit j = (v.testBit j == t) := by
  cases t
  · change (all ^^^ v).testBit j = _
    rw [Nat.testBit_xor,show all.testBit j = true from ha]
    cases v.testBit j <;> rfl
  · change v.testBit j = _
    cases v.testBit j <;> rfl

theorem Has.aim_of (ha : Has all j) (h : v.testBit j = b) : Has (aim all v b) j := by
  unfold Has
  rw [aim_bit ha,h,beq_self_eq_true]

theorem Side.dvd (hx : Side d j f us x) (hr : r ∈ us) : r.p ∣ x := by
  rw [hx.product]
  exact active_dvd (List.mem_map.mpr ⟨_,hr,rfl⟩) (hx.sound r hr).2.ne'

theorem Side.fits {c : Color} (hx : Side d j f us x) (hc : c.Good d)
    (ho : ∀ r ∈ us, r.p ≠ c.omitP) :
    c.Fits x ((parity c.flips us).testBit j) := by
  rw [hx.product]
  exact hc.product hx.bits (fun r hr => ⟨(hx.sound r hr).1.1,ho r hr⟩)

theorem Row.Good.force (hr : r.Good d) (hc : r.goal d left x)
    (hx : Side d j f us x) :
    (parity r.color.flips us).testBit j = (bif left then r.x else r.y) := by
  obtain ⟨_,_,hgap,hq,ho,hv,hs⟩ := hr
  have ht : ¬r.p ∣ x := by
    intro hp
    apply hgap
    unfold Row.goal at hc
    split at hc
    · exact (hc.dvd_iff (dvd_refl _)).mp hp
    · exact (Nat.dvd_add_right hp).mp (Nat.modEq_zero_iff_dvd.mp hc.symm)
  have hd := hx.fits hv (fun s h he => ht ((he.trans ho) ▸ hx.dvd h))
  have he : x % r.p ≡ x [MOD r.p] := Nat.mod_mod _ _
  refine hs (x % r.p) (List.mem_range.mpr (Nat.mod_lt _ (hq ▸ hv.1))) _
    (by cases (parity r.color.flips us).testBit j <;> simp)
    (hd.move (by rw [hq]; exact he.symm)) left (by cases left <;> simp) ?_
  unfold Row.goal at hc ⊢
  split at hc <;> rename_i e <;> simp only [e,if_true]
  · exact he.trans hc
  · exact hc.trans (he.symm.add_right _)

theorem constrain_mem (ha : Has all j) (hx : Side d j f us x)
    (h : ∀ r ∈ rs, r.Good d ∧ r.goal d left x) (hz : Has z j) :
    Has (constrain all left us rs z) j := by
  induction rs generalizing z with
  | nil => exact hz
  | cons r rs ih =>
    obtain ⟨hr,hg⟩ := h r (.head _)
    rw [constrain, show Nat.beq z 0 = false from
      Bool.eq_false_iff.mpr (fun h => hz.ne (Nat.beq_eq.mp h)),cond_false]
    exact ih (fun s hs => h s (.tail _ hs)) (hz.both (ha.aim_of (hr.force hg hx)))

theorem single_left (_hx : Side d j f us x) (hy : Side d j g vs y)
    (hc : x ≡ y + d.gap [MOD d.base]) :
    ∀ r ∈ vs, r.Good d ∧ r.goal d true x := by
  intro r hr
  have h := (hy.sound r hr).1
  have hz := Nat.modEq_zero_iff_dvd.mpr (hy.dvd hr)
  refine ⟨h,?_⟩
  change x ≡ d.gap [MOD r.p]
  exact (hc.of_dvd h.2.1).trans (by simpa only [zero_add] using hz.add_right d.gap)

theorem single_right (hx : Side d j f us x) (_hy : Side d j g vs y)
    (hc : x ≡ y + d.gap [MOD d.base]) :
    ∀ r ∈ us, r.Good d ∧ r.goal d false y := by
  intro r hr
  have h := (hx.sound r hr).1
  exact ⟨h,(Nat.modEq_zero_iff_dvd.mpr (hx.dvd hr)).symm.trans (hc.of_dvd h.2.1)⟩

end LiftGrid11p

namespace LiftGrid11p

def member (p : Nat) (us : List Row) : Bool := us.any fun q => Nat.beq p q.p
def away (p : Nat) (us vs : List Row) := !(member p us || member p vs)

def line (all : Nat) (us vs : List Row) (r : Row) (n : Bool) :=
  Nat.land (aim all (parity r.color.flips us) n) (aim all (parity r.color.flips vs) r.x)

/-- For a missing prime, neither side vanishes modulo that prime.
The modulus 3 determines both colors. The modulus 5 forbids a pair. -/
def Row.Pair (d : Data) (includeLine : Bool) (r : Row) : Prop :=
  r.Good d ∧ ∀ a ∈ List.range r.p, ∀ b ∈ List.range r.p,
    ∀ e ∈ [false,true], ∀ f ∈ [false,true], r.color.Fits a e → r.color.Fits b f →
      a ≡ b + d.gap [MOD r.p] →
      (if includeLine then e = r.y ∧ f = r.x else ¬ (e = r.x ∧ f = r.x))

def pairTest (all : Nat) (us vs : List Row) (r : Row) (incl : Bool) (v : Nat) :=
  bif away r.p us vs then
    Nat.land v (bif incl then line all us vs r r.y else Nat.xor all (line all us vs r r.x))
  else v

variable {d : Data} {r : Row} {all j x y v p : Nat} {b incl : Bool}
  {us vs : List Row} {f g : Nat → Nat}

theorem missing (h : member p us = false) : ∀ r ∈ us, r.p ≠ p := by
  intro r hr e
  have hm : member p us = true := List.any_eq_true.mpr ⟨r,hr,Nat.beq_eq.mpr e.symm⟩
  exact Bool.noConfusion (h.symm.trans hm)

theorem line_bit (ha : Has all j) :
    Has (line all us vs r b) j ↔
    (parity r.color.flips us).testBit j = b ∧ (parity r.color.flips vs).testBit j = r.x := by
  change (_ &&& _ : Nat).testBit j = true ↔ _
  rw [Nat.testBit_and,Bool.and_eq_true,aim_bit ha,aim_bit ha,beq_iff_eq,beq_iff_eq]

theorem Has.negative (ha : Has all j) (h : ¬Has v j) : Has (Nat.xor all v) j := by
  change (all ^^^ v).testBit j = true
  rw [Nat.testBit_xor,show all.testBit j = true from ha,show v.testBit j = false from Bool.eq_false_iff.mpr h]
  rfl

theorem pair_mem (ha : Has all j) (hx : Side d j f us x) (hy : Side d j g vs y)
    (hc : x ≡ y + d.gap [MOD d.base]) (hr : r.Pair d incl) (hv : Has v j) :
    Has (pairTest all us vs r incl v) j := by
  unfold pairTest
  cases he : away r.p us vs
  · exact hv
  rw [away,Bool.not_eq_true',Bool.or_eq_false_iff] at he
  obtain ⟨⟨_,hd,_,hq,ho,hv',_⟩,hrel⟩ := hr
  have pos : 0 < r.p := hq ▸ hv'.1
  have ex : x ≡ x % r.p [MOD r.p] := (Nat.mod_mod _ _).symm
  have ey : y ≡ y % r.p [MOD r.p] := (Nat.mod_mod _ _).symm
  have fx := hx.fits hv' (by rw [ho]; exact missing he.1)
  have fy := hy.fits hv' (by rw [ho]; exact missing he.2)
  have h := hrel _ (List.mem_range.mpr (Nat.mod_lt x pos)) _ (List.mem_range.mpr (Nat.mod_lt y pos))
    _ (by cases (parity r.color.flips us).testBit j <;> simp)
    _ (by cases (parity r.color.flips vs).testBit j <;> simp)
    (fx.move (by rw [hq]; exact ex)) (fy.move (by rw [hq]; exact ey))
    (ex.symm.trans ((hc.of_dvd hd).trans (ey.add_right _)))
  apply hv.both
  cases incl
  · exact ha.negative (fun e => h ((line_bit ha).mp e))
  · exact (line_bit ha).mpr h

end LiftGrid11p

namespace LiftGrid11p

structure Octet where
  two : Row
  low : Color
  high : Color

def tail8 (d : Data) (t : Nat) := (t + 8 - d.gap%8)%8
def low8 (d : Data) (t : Nat) := Nat.beq (tail8 d t % 4) 3
def high8 (d : Data) (t : Nat) :=
  Nat.beq (tail8 d t) 3 || Nat.beq (tail8 d t) 5

def expected (d : Data) (all b c t : Nat) :=
  Nat.land (aim all b (low8 d t)) (aim all c (high8 d t))

def octTest (d : Data) (all twos a b c : Nat) :=
  Nat.lor (expected d all b c 0)
    (Nat.lor (Nat.land (Nat.xor all twos) (expected d all b c 4))
      (Nat.land twos (Nat.lor (Nat.land a (expected d all b c 6))
        (Nat.land (Nat.xor all a) (expected d all b c 2)))))

def Octet.Good (d : Data) (o : Octet) :=
  o.two.p = 2 ∧ 8 ∣ d.base ∧
  o.low.Good d ∧ o.low.q = 8 ∧ o.low.omitP = 2 ∧ flag o.low.flips 2 = false ∧
  o.high.Good d ∧ o.high.q = 8 ∧ o.high.omitP = 2 ∧
  ∀ u ∈ List.range 8, ∀ v ∈ List.range 8, ∀ a ∈ [false,true], ∀ b ∈ [false,true], ∀ c ∈ [false,true],
    o.low.Fits u a → o.low.Fits v b → o.high.Fits v c →
    (0 ≡ v + d.gap [MOD 8] → b = low8 d 0 ∧ c = high8 d 0) ∧
    (4*u ≡ v + d.gap [MOD 8] → b = low8 d 4 ∧ c = high8 d 4) ∧
    (2*u ≡ v + d.gap [MOD 8] →
      b = low8 d (bif a then 6 else 2) ∧ c = high8 d (bif a then 6 else 2))

def Tail (two : Row) (us : List Row) : Prop :=
  ∃ ls, us = ls ++ [two] ∧ ∀ r ∈ ls, r.p ≠ 2

variable {d : Data} {o : Octet} {all j x y v t a b c : Nat}
  {us vs : List Row} {f g : Nat → Nat}

theorem parity_snoc {r : Row} (ht : flag t r.p = false) (ls : List Row) :
    parity t (ls++[r]) = parity t ls := by
  induction ls with
  | nil => simp only [List.nil_append,parity,ht,cond_false]
  | cons p ls ih => rw [List.cons_append,parity,parity,ih]

theorem expected_ok (ha : Has all j)
    (h : b.testBit j = low8 d t ∧ c.testBit j = high8 d t) :
    Has (expected d all b c t) j := (ha.aim_of h.1).both (ha.aim_of h.2)

theorem oct_mem (ho : o.Good d) (ha : Has all j)
    (hx : Side d j f us x) (hy : Side d j g vs y)
    (hl : Tail o.two us) (hr : ∀ r ∈ vs, r.p ≠ 2)
    (hc : x ≡ y + d.gap [MOD d.base]) :
    Has (octTest d all o.two.col (parity o.low.flips us)
      (parity o.low.flips vs) (parity o.high.flips vs)) j := by
  obtain ⟨ls,rfl,hl⟩ := hl
  obtain ⟨h2,hd,c4,q4,s4,f4,c8,q8,s8,hh⟩ := ho
  let u := pv f (primes ls)
  have hm : o.two ∈ ls++[o.two] := by simp
  have hn : 0 < f 2 := h2 ▸ (hx.sound _ hm).2
  have he : o.two.col.testBit j = oddBit (f 2) := by rw [hx.bits _ hm,h2]
  have hx' : x = 2^f 2 * u := by
    rw [hx.product,primes,List.map_append,List.map_singleton,pv_snoc,h2]
    rfl
  have hu : o.low.Fits u ((parity o.low.flips ls).testBit j) := by
    apply c4.product (fun r h => hx.bits r (List.mem_append_left _ h))
    exact fun r h => ⟨(hx.sound r (List.mem_append_left _ h)).1.1,by rw [s4];exact hl r h⟩
  have hy4 := hy.fits c4 (by rw [s4];exact hr)
  have hy8 := hy.fits c8 (by rw [s8];exact hr)
  have eu : u ≡ u%8 [MOD 8] := (Nat.mod_mod _ _).symm
  have ey : y ≡ y%8 [MOD 8] := (Nat.mod_mod _ _).symm
  obtain ⟨hz,hw,ht⟩ := hh _ (List.mem_range.mpr (Nat.mod_lt u (by decide))) _
    (List.mem_range.mpr (Nat.mod_lt y (by decide)))
    _ (by cases (parity o.low.flips ls).testBit j <;> simp)
    _ (by cases (parity o.low.flips vs).testBit j <;> simp)
    _ (by cases (parity o.high.flips vs).testBit j <;> simp)
    (hu.move (by rw [q4]; exact eu)) (hy4.move (by rw [q4]; exact ey))
    (hy8.move (by rw [q8]; exact ey))
  have h := (hc.of_dvd hd).trans (ey.add_right _)
  rw [hx'] at h
  rw [parity_snoc (by rw [h2]; exact f4)]
  unfold octTest
  rcases (show f 2 = 1 ∨ f 2 = 2 ∨ 3 ≤ f 2 by omega) with h1 | h2' | h3
  · rw [h1] at he h
    have hi : Has o.two.col j := he
    have e := ht ((eu.symm.mul_left 2).trans h)
    apply Has.right
    apply Has.right
    apply hi.both
    cases hbit : (parity o.low.flips ls).testBit j <;> rw [hbit] at e
    · exact Has.right ((ha.negative (Bool.eq_false_iff.mp hbit)).both (expected_ok ha e)) _
    · exact Has.left ((show Has _ _ from hbit).both (expected_ok ha e)) _
  · rw [h2'] at he h
    have hi : ¬ Has o.two.col j := Bool.eq_false_iff.mp he
    exact Has.right (Has.left ((ha.negative hi).both
      (expected_ok ha (hw ((eu.symm.mul_left 4).trans h)))) _) _
  · have zero : 2^f 2*u ≡ 0 [MOD 8] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow 2 h3) _)
    exact Has.left (expected_ok ha (hz (zero.symm.trans h))) _

end LiftGrid11p

namespace LiftGrid11p

abbrev Solver := List Nat → List Nat → Nat → Nat → Bool

def Safe (d : Data) (go : Solver) : Prop :=
  ∀ {us vs : List Nat} {a b x y : Nat} {f g : Nat → Nat},
    2 ∣ a → Based d us a → Based d vs b →
    x = a * (pv f us)^2 → y = b * (pv g vs)^2 →
    x ≡ y + d.gap [MOD d.base] → go us vs a b = true → False

/-- On each support the exponent is positive. Keep one copy for an
odd exponent or two for an even exponent, then halve the remainder. -/
def lowExp (f : Nat → Nat) (p : Nat) := if oddBit (f p) then 1 else 2
def halfExp (f : Nat → Nat) (p : Nat) := (f p - 1)/2

def walk (next : Nat → Nat → Bool) : List Row → Nat → Nat → Bool
  | [], a, z => Nat.beq z 0 || next a z
  | r::rs, a, z =>
    Nat.beq z 0 ||
    let t := Nat.mul a r.p
    walk next rs t (Nat.land z r.col) &&
      walk next rs (Nat.mul t r.p) (Nat.land z (Nat.xor z r.col))

def drill (go : Solver) (us vs : List Row) (z : Nat) : Bool :=
  walk (fun a u => walk (fun b _ => go (primes us) (primes vs) a b) vs 1 u) us 1 z

variable {d : Data} {us vs rs : List Row} {a x y j z : Nat} {f g : Nat → Nat}

theorem low_high (hp : ∀ r ∈ rs, 0 < f r.p) :
    pv f (primes rs) = pv (lowExp f) (primes rs) * (pv (halfExp f) (primes rs))^2 := by
  induction rs with
  | nil => simp [primes,pv]
  | cons r rs ih =>
    have hi := ih (fun s h => hp s (.tail _ h))
    have h : f r.p = lowExp f r.p + halfExp f r.p * 2 := by
      have hn := hp r (.head _)
      unfold lowExp halfExp oddBit
      simp only [Nat.beq_eq]
      change f r.p = (if f r.p%2 = 1 then 1 else 2) + (f r.p-1)/2*2
      split <;> omega
    change r.p^f r.p * pv f (primes rs) =
      (r.p^lowExp f r.p * pv (lowExp f) (primes rs)) *
      (r.p^halfExp f r.p * pv (halfExp f) (primes rs))^2
    rw [hi,h,pow_add,pow_mul,mul_pow]
    ac_rfl

theorem Side.based (h : Side d j f us x) :
    Based d (primes us) (pv (lowExp f) (primes us)) := by
  intro p hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  exact ⟨(h.sound r hr).1.1,active_dvd hp (by unfold lowExp; split <;> decide)⟩

theorem walk_sound {next : Nat → Nat → Bool} (hal : Aligned j f rs) (hz : Has z j)
    (he : walk next rs a z = true) :
    ∃ t, Has t j ∧ next (a * pv (lowExp f) (primes rs)) t = true := by
  induction rs generalizing a z with
  | nil =>
    rw [walk,Bool.or_eq_true,Nat.beq_eq] at he
    exact ⟨z,hz,by simpa only [primes,List.map_nil,pv,mul_one] using he.resolve_left hz.ne⟩
  | cons r rs ih =>
    rw [walk,Bool.or_eq_true,Nat.beq_eq] at he
    have hh := he.resolve_left hz.ne
    rw [Bool.and_eq_true] at hh
    have hr := hal r (.head _)
    have ht : Aligned j f rs := fun s h => hal s (.tail _ h)
    change ∃ t, Has t j ∧ next (a * (r.p^lowExp f r.p * pv (lowExp f) (primes rs))) t = true
    rw [← Nat.mul_assoc]
    cases e : oddBit (f r.p)
    · have hn : ¬ Has r.col j := Bool.eq_false_iff.mp (hr.trans e)
      rw [show lowExp f r.p = 2 by simp [lowExp,e],pow_two,← Nat.mul_assoc]
      exact ih ht (hz.both (hz.negative hn)) hh.2
    · rw [show lowExp f r.p = 1 by simp [lowExp,e],pow_one]
      exact ih ht (hz.both (show Has r.col j from hr.trans e)) hh.1

theorem drill_sound {go : Solver} (h : Safe d go)
    (hx : Side d j f us x) (hy : Side d j g vs y)
    (hc : x ≡ y + d.gap [MOD d.base]) (ht : 2 ∈ primes us)
    (hz : Has z j) (he : drill go us vs z = true) : False := by
  obtain ⟨t,hh,he'⟩ := walk_sound hx.bits hz he
  rw [one_mul] at he'
  obtain ⟨_,_,hv⟩ := walk_sound hy.bits hh he'
  rw [one_mul] at hv
  exact h (hx.based 2 ht).2 hx.based hy.based
    (hx.product.trans (low_high (fun r hr => (hx.sound r hr).2)))
    (hy.product.trans (low_high (fun r hr => (hy.sound r hr).2))) hc hv

end LiftGrid11p

namespace LiftGrid11p

/-- The auxiliary character is used when a divisor of the gap forces
the product of the operands to be a square modulo that divisor. -/
def Color.Squares (d : Data) (c : Color) : Prop :=
  c.Good d ∧ c.q ∣ d.base ∧ c.q ∣ d.gap ∧ c.omitP ∉ d.ps ∧
    ∀ z ∈ List.range c.q, ¬ c.Fits (z*z) true

structure Seed where
  oct : Octet
  three : Row
  five : Row
  aux : Color
  all : Nat

def Seed.Good (d : Data) (s : Seed) :=
  s.oct.Good d ∧ s.three.Pair d true ∧ s.five.Pair d false ∧ s.aux.Squares d

def screen (d : Data) (s : Seed) (us vs : List Row) (z : Nat) :=
  let v := constrain s.all true us vs z
  bif Nat.beq v 0 then 0 else
  let v := constrain s.all false vs us v
  bif Nat.beq v 0 then 0 else
  let v := pairTest s.all us vs s.three true v
  let v := pairTest s.all us vs s.five false v
  bif Nat.beq v 0 then 0 else
  Nat.land v (octTest d s.all s.oct.two.col
    (parity s.oct.low.flips us) (parity s.oct.low.flips vs) (parity s.oct.high.flips vs))

def first (s : Seed) (rs : List Row) :=
  Nat.xor s.all (parity s.aux.flips rs)

variable {d : Data} {s : Seed} {rs us vs : List Row} {j z x y : Nat}
  {f g : Nat → Nat}

theorem pv_add (f g : Nat → Nat) (ps : List Nat) :
    pv (fun p => f p + g p) ps = pv f ps * pv g ps := by
  induction ps with
  | nil => simp [pv]
  | cons p ps ih =>
    rw [pv,pow_add,pv,pv,ih]
    ac_rfl

theorem first_mem (hs : s.Good d) (hp : primes rs = d.ps)
    (hc : pv f d.ps ≡ pv g d.ps + d.gap [MOD d.base])
    (ha : Has s.all j) (hal : Aligned j (fun p => f p + g p) rs) :
    Has (first s rs) j := by
  obtain ⟨h,hd,hg,hout,hb⟩ := hs.2.2.2
  have hl : ∀ r ∈ rs, r.p ∈ d.ps ∧ r.p ≠ s.aux.omitP := by
    intro r hr
    have hm : r.p ∈ d.ps := hp ▸ (show r.p ∈ primes rs from List.mem_map.mpr ⟨_,hr,rfl⟩)
    exact ⟨hm,fun e => hout (e ▸ hm)⟩
  have hfit := h.product hal hl
  rw [hp,pv_add] at hfit
  have he : pv f d.ps ≡ pv g d.ps [MOD s.aux.q] := by
    simpa only [Nat.add_zero] using
      (hc.of_dvd hd).trans ((Nat.modEq_zero_iff_dvd.mpr hg).add_left (pv g d.ps))
  have ey : pv g d.ps ≡ pv g d.ps % s.aux.q [MOD s.aux.q] := (Nat.mod_mod _ _).symm
  apply ha.negative
  intro hbit
  rw [show (parity s.aux.flips rs).testBit j = true from hbit] at hfit
  exact hb _ (List.mem_range.mpr (Nat.mod_lt _ h.1)) (hfit.move ((he.trans ey).mul ey))

theorem Has.nonempty (hz : Has z j) : Nat.beq z 0 = false :=
  Bool.eq_false_iff.mpr (fun h => hz.ne (Nat.beq_eq.mp h))

theorem screen_mem (hs : s.Good d) (ha : Has s.all j)
    (hx : Side d j f us x) (hy : Side d j g vs y)
    (hl : Tail s.oct.two us) (hr : ∀ r ∈ vs, r.p ≠ 2)
    (hc : x ≡ y + d.gap [MOD d.base]) (hz : Has z j) :
    Has (screen d s us vs z) j := by
  have t := constrain_mem ha hx (single_left hx hy hc) hz
  have u := constrain_mem ha hy (single_right hx hy hc) t
  have w := pair_mem ha hx hy hc hs.2.2.1 (pair_mem ha hx hy hc hs.2.1 u)
  unfold screen
  dsimp only
  rw [t.nonempty,cond_false,u.nonempty,cond_false,w.nonempty,cond_false]
  exact w.both (oct_mem hs.1 ha hx hy hl hr hc)

end LiftGrid11p

namespace LiftGrid11p

/-- Split the odd primes by support. The first operand is the even one
and hence always uses the prime 2. -/
def visit (d : Data) (s : Seed) (go : Solver) :
    List Row → List Row → List Row → Nat → Bool
  | [], us, vs, z =>
    let m := screen d s us vs z
    Nat.beq m 0 || drill go us vs m
  | r::rs, us, vs, z =>
    visit d s go rs us vs (Nat.land z (Nat.xor s.all r.col)) &&
    (visit d s go rs (r::us) vs z && visit d s go rs us (r::vs) z)

structure Part (d : Data) (j : Nat) (f : Nat → Nat) (rs us : List Row) (x : Nat) : Prop where
  sound : ∀ r ∈ us, r.Good d ∧ 0 < f r.p
  bits : Aligned j f us
  product : x = pv f (primes us) * pv f (primes rs)

variable {d : Data} {s : Seed} {go : Solver} {r : Row} {us vs rs : List Row}
  {x y z j : Nat} {f g : Nat → Nat}

theorem Part.finish (h : Part d j f [] us x) : Side d j f us x := by
  exact ⟨h.sound,h.bits,by simpa only [primes,List.map_nil,pv,mul_one] using h.product⟩

theorem Part.skip (h : Part d j f (r::rs) us x) (he : f r.p = 0) :
    Part d j f rs us x := by
  refine ⟨h.sound,h.bits,?_⟩
  have ht : x = pv f (primes us) * (r.p^f r.p * pv f (primes rs)) := h.product
  rwa [he,pow_zero,one_mul] at ht

theorem Part.take (h : Part d j f (r::rs) us x) (hr : r.Good d)
    (he : f r.p ≠ 0) (hb : r.col.testBit j = oddBit (f r.p)) :
    Part d j f rs (r::us) x := by
  constructor
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨hr,Nat.pos_of_ne_zero he⟩
    · exact h.sound _ hq
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hb
    · exact h.bits _ hq
  · have ht : x = pv f (primes us) * (r.p^f r.p * pv f (primes rs)) := h.product
    change x = r.p^f r.p * pv f (primes us) * pv f (primes rs)
    rw [ht]
    ac_rfl

theorem Tail.cons (h : Tail s.oct.two us) (hr : r.p ≠ 2) : Tail s.oct.two (r::us) := by
  obtain ⟨ls,rfl,h⟩ := h
  refine ⟨r::ls,rfl,?_⟩
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact hr
  · exact h _ ht

theorem visit_sound (hs : s.Good d) (hg : Safe d go) (ha : Has s.all j)
    (hc : x ≡ y + d.gap [MOD d.base])
    (hp : ∀ r ∈ rs, r.Good d ∧ r.p ≠ 2 ∧ (f r.p = 0 ∨ g r.p = 0))
    (hal : Aligned j (fun p => f p + g p) rs)
    (hx : Part d j f rs us x) (hy : Part d j g rs vs y)
    (hl : Tail s.oct.two us) (hr : ∀ r ∈ vs, r.p ≠ 2)
    (hz : Has z j) (he : visit d s go rs us vs z = true) : False := by
  induction rs generalizing us vs z with
  | nil =>
    have hm := screen_mem hs ha hx.finish hy.finish hl hr hc hz
    have ht : 2 ∈ primes us := by
      obtain ⟨ls,rfl,_⟩ := hl
      exact List.mem_map.mpr ⟨_,by simp,hs.1.1⟩
    rw [visit,Bool.or_eq_true,Nat.beq_eq] at he
    exact drill_sound hg hx.finish hy.finish hc ht hm (he.resolve_left hm.ne)
  | cons r rs ih =>
    have h := hp r (.head _)
    have ht : ∀ u ∈ rs, u.Good d ∧ u.p ≠ 2 ∧ (f u.p = 0 ∨ g u.p = 0) :=
      fun u hu => hp u (.tail _ hu)
    have hs' : Aligned j (fun p => f p + g p) rs := fun t h => hal t (.tail _ h)
    have hb : r.col.testBit j = oddBit (f r.p + g r.p) := hal _ (.head _)
    rw [visit,Bool.and_eq_true,Bool.and_eq_true] at he
    by_cases hf : f r.p = 0
    · by_cases hh : g r.p = 0
      · rw [hf,hh] at hb
        exact ih ht hs' (hx.skip hf) (hy.skip hh) hl hr
          (hz.both (ha.negative (Bool.eq_false_iff.mp hb))) he.1
      · rw [hf,Nat.zero_add] at hb
        have hnr : ∀ u ∈ r::vs, u.p ≠ 2 := by
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact h.2.1
          · exact hr _ hu
        exact ih ht hs' (hx.skip hf) (hy.take h.1 hh hb) hl hnr hz he.2.2
    · have hh := h.2.2.resolve_left hf
      rw [hh,Nat.add_zero] at hb
      exact ih ht hs' (hx.take h.1 hf hb) (hy.skip hh) (hl.cons h.2.1) hr hz he.2.1

theorem branch
    (skip : visit d s go rs us vs (Nat.land z (Nat.xor s.all r.col)) = true)
    (left : visit d s go rs (r::us) vs z = true)
    (right : visit d s go rs us (r::vs) z = true) :
    visit d s go (r::rs) us vs z = true := by
  rw [visit,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨skip,left,right⟩

def Prepared (d : Data) (s : Seed) (rs : List Row) :=
  s.Good d ∧ s.oct.two.Good d ∧ (∀ r ∈ rs, r.Good d ∧ r.p ≠ 2) ∧
    rich (s.oct.two::rs) s.all = true

theorem exhaust (hp : primes (s.oct.two::rs) = d.ps)
    (hv : Prepared d s rs) (hg : Safe d go)
    (he : visit d s go rs [s.oct.two] [] (first s (s.oct.two::rs)) = true)
    (h2 : f 2 ≠ 0) (hd : ∀ p ∈ d.ps, f p = 0 ∨ g p = 0) :
    ¬ pv f d.ps ≡ pv g d.ps + d.gap [MOD d.base] := by
  intro hc
  obtain ⟨hs,ht,hr,hm⟩ := hv
  obtain ⟨i,ha,hi⟩ := rich_sound hm (fun p => f p + g p)
  have hz := first_mem hs hp hc ha hi
  have hn : f s.oct.two.p ≠ 0 := by rwa [hs.1.1]
  have hy : g s.oct.two.p = 0 := (hd _ ht.1).resolve_left hn
  have px : Part d i f (s.oct.two::rs) [] (pv f d.ps) :=
    ⟨by simp,by simp [Aligned],by rw [hp];simp [primes,pv]⟩
  have py : Part d i g (s.oct.two::rs) [] (pv g d.ps) :=
    ⟨by simp,by simp [Aligned],by rw [hp];simp [primes,pv]⟩
  have hb : s.oct.two.col.testBit i = oddBit (f s.oct.two.p + g s.oct.two.p) := hi _ (.head _)
  rw [hy,Nat.add_zero] at hb
  exact visit_sound hs hg ha hc
    (fun r h => ⟨(hr r h).1,(hr r h).2,hd _ (hr r h).1.1⟩) (fun r h => hi r (.tail _ h))
    (px.take ht hn hb) (py.skip hy) ⟨[],rfl,by simp⟩ (by simp) hz he

end LiftGrid11p

namespace LiftGrid11p

instance fitsDec (c : Color) (x : Nat) (b : Bool) : Decidable (c.Fits x b) := by
  unfold Color.Fits Has
  infer_instance

instance colorDec (c : Color) (d : Data) : Decidable (c.Good d) := by
  unfold Color.Good
  infer_instance

instance goalDec (r : Row) (d : Data) (b : Bool) (x : Nat) : Decidable (r.goal d b x) := by
  unfold Row.goal
  infer_instance

instance rowDec (r : Row) (d : Data) : Decidable (r.Good d) := by
  unfold Row.Good
  infer_instance

instance pairDec (r : Row) (d : Data) (b : Bool) : Decidable (r.Pair d b) := by
  unfold Row.Pair
  infer_instance

instance sqDec (c : Color) (d : Data) : Decidable (c.Squares d) := by
  unfold Color.Squares
  infer_instance

instance octDec (o : Octet) (d : Data) : Decidable (o.Good d) := by
  unfold Octet.Good
  infer_instance

end LiftGrid11p

namespace LiftGrid11p

/-- Preconditions shared by all the lifting stages. -/
def EvenData (d : Data) :=
  16 ∣ d.base ∧ d.gap % 2 = 1

variable {d : Data} {a b k m x y p : Nat} {us vs : List Nat} {f g : Nat → Nat}

theorem right_odd (hd : EvenData d) (he : 2 ∣ a)
    (_ha : Based d us a) (hx : x = a * (pv f us)^k)
    (hy : y = b * (pv g vs)^k) (hc : x ≡ y + d.gap [MOD d.base]) : ¬2 ∣ b := by
  have h2 : 2 ∣ d.base := dvd_trans (by decide : 2 ∣ 16) hd.1
  have h : 2 ∣ x := hx.symm ▸ dvd_mul_of_dvd_left he _
  have hv : 2 ∣ y + d.gap := (hc.dvd_iff h2).mp h
  intro hb
  have h' : 2 ∣ y := hy.symm ▸ dvd_mul_of_dvd_left hb _
  have he' := Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_right h').mp hv)
  exact Nat.zero_ne_one (he'.symm.trans hd.2)

/-- Before lifting from period 2 to 6, independently try lifting to 4.
Modulo 16 an even number times a square has only three possibilities. -/
def switch16 (p : Nat) := bif Nat.beq (Nat.mod (Nat.pow (Nat.mod p 16) 2) 16) 9 then 1 else 0

def admits16 (a v : Nat) := Nat.beq (Nat.mod v 16) 0 ||
  (Nat.beq (Nat.mod v 16) (Nat.mod a 16) ||
   Nat.beq (Nat.mod v 16) (Nat.mod (Nat.mul 4 a) 16))

def screen16 (d : Data) (us vs : List Nat) (a b : Nat) :=
  let B := rightSide 2 us vs switch16
  Nat.lor (bif admits16 a (Nat.add b d.gap) then B.x else 0)
    (bif admits16 a (Nat.add (Nat.mul b 9) d.gap) then B.y else 0)

theorem square16 (ha : 2 ∣ a) (u : Nat) :
    admits16 a (a * u^2) = true := by
  have e : a%16 * (u%16)^2 ≡ a*u^2 [MOD 16] :=
    (show a%16 ≡ a [MOD 16] from Nat.mod_mod _ _).mul
      ((show u%16 ≡ u [MOD 16] from Nat.mod_mod _ _).pow _)
  have ho : 2 ∣ a%16 :=
    ((show a%16 ≡ a [MOD 16] from Nat.mod_mod _ _).dvd_iff (by decide)).mpr ha
  have h : ∀ t ∈ List.range 16, ∀ w ∈ List.range 16,
      2 ∣ t → admits16 t (t*w^2) = true := by decide +kernel
  have hr := h _ (List.mem_range.mpr (Nat.mod_lt a (by decide)))
    _ (List.mem_range.mpr (Nat.mod_lt u (by decide))) ho
  have eq : 4*(a%16) ≡ 4*a [MOD 16] :=
    (show a%16 ≡ a [MOD 16] from Nat.mod_mod _ _).mul_left _
  unfold admits16 at *
  change (Nat.beq (a%16*(u%16)^2%16) 0 ||
    (Nat.beq (a%16*(u%16)^2%16) (a%16%16) ||
     Nat.beq (a%16*(u%16)^2%16) (4*(a%16)%16))) = true at hr
  rw [show a%16*(u%16)^2%16 = a*u^2%16 from e,Nat.mod_mod,show 4*(a%16)%16 = 4*a%16 from eq] at hr
  exact hr

theorem screen16_mem (hd : EvenData d)
    (hp : ∀ p ∈ d.ps, p ≠ 2 → p^2 ≡ 9^switch16 p [MOD 16])
    (he : 2 ∣ a) (ha : Based d us a) (hb : Based d vs b)
    (hx : x = a * (pv f us)^2) (hy : y = b * (pv g vs)^2)
    (hc : x ≡ y + d.gap [MOD d.base]) : Has (screen16 d us vs a b) (pos 2 us vs f g) := by
  have nod := right_odd hd he ha hx hy hc
  have hs : y ≡ b * 9^(shade 2 g switch16 vs) [MOD 16] := by
    rw [hy]
    apply rotated (by decide)
    intro p h
    obtain ⟨h',hd'⟩ := hb p h
    exact (hp p h' (fun e => nod (e ▸ hd'))).mul_left _
  have h := (hc.of_dvd hd.1).trans (hs.add_right d.gap)
  have hi := square16 he (pv f us)
  rw [← hx] at hi
  have ht : admits16 a (b * 9^(shade 2 g switch16 vs) + d.gap) = true := by
    unfold admits16 at *
    change x.mod 16 = Nat.mod _ 16 at h
    rw [h] at hi
    exact hi
  have hm : Base 2 := Or.inl rfl
  have hu : ∀ p ∈ us, 0 < 2 := fun _ _ => by decide
  have hv : ∀ p ∈ vs, switch16 p < 2 := by
    intro p _
    unfold switch16
    cases Nat.beq ((p.mod 16).pow 2 |>.mod 16) 9 <;> decide
  have hside := (sides_mem hm f g (t := fun _ => 0) hu hv).2
  have he' := shade_lt hm g switch16 vs
  unfold screen16
  rcases (show shade 2 g switch16 vs = 0 ∨ shade 2 g switch16 vs = 1 by omega) with hs' | hs'
  · rw [hs',pow_zero,mul_one] at ht
    rw [hs'] at hside
    rw [show admits16 a (Nat.add b d.gap) = true from ht]
    exact hside.left _
  · rw [hs',pow_one] at ht
    rw [hs'] at hside
    rw [show admits16 a (Nat.add (Nat.mul b 9) d.gap) = true from ht]
    exact hside.right _

end LiftGrid11p

namespace LiftGrid11p

def stopMask (r : Rule) (p : Nat) : Nat := bif Nat.beq p r.t then 1 else 0

def ready (m : Nat) (us vs : List Nat) (u v : Nat → Nat) (c : Nat) :=
  pick m (width m us vs) c (leftSide m us vs u) (rightSide m us vs v)

def board (m : Nat) (us vs : List Nat) (a b : Nat) (r : Rule) :=
  let c := r.code m a b
  bif Nat.beq r.t 0 then ready m us vs r.mark r.mark c else
  bif r.bad a then
    bif r.bad b then ready m us vs (stopMask r) (stopMask r) c
    else ready m us vs (stopMask r) r.mark c
  else bif r.bad b then ready m us vs r.mark (stopMask r) c else ready m us vs r.mark r.mark c

def flatTag (r : Rule) (a : Nat) :=
  bif Nat.beq r.h 1 && Nat.beq r.s r.q then Nat.mod a r.q
  else Nat.mod (r.value a) r.s

def shortCode (r : Rule) (a b : Nat) :=
  bif Nat.beq r.s 0 then r.code 2 a b else
  bif Nat.beq r.tags 0 then
    Nat.mod (Nat.shiftRight r.bits (Nat.mul 4 (Nat.add (Nat.mul (flatTag r a) r.s) (flatTag r b)))) 16
  else r.code 2 a b

/-- In the binary stages, use a tape containing all 16 possible
unions. For the powers of two only the first operand can vanish. -/
def plate (m : Nat) (us vs : List Nat) (a b : Nat) (r : Rule) :=
  bif Nat.beq m 2 then
    bif Nat.beq r.t 0 then ready 2 us vs r.mark r.mark (shortCode r a b) else
    bif Nat.beq r.t 2 then ready 2 us vs (stopMask r) r.mark (shortCode r a b) else
    board m us vs a b r
  else board m us vs a b r

variable {r : Rule} {m k a b x y z : Nat} {us vs : List Nat} {d : Data}
  {f g : Nat → Nat}

theorem flatTag_eq (ht : r.tags = 0) (a : Nat) :
    flatTag r a = r.tag (r.value a) := by
  unfold flatTag Rule.tag
  rw [ht]
  have hh : Nat.beq 0 0 = true := rfl
  rw [hh,cond_true]
  cases he : (Nat.beq r.h 1 && Nat.beq r.s r.q)
  · rfl
  · rw [Bool.and_eq_true,Nat.beq_eq,Nat.beq_eq] at he
    rw [Rule.value_eq,he.1,he.2,pow_one]
    exact (Nat.mod_mod _ _).symm

theorem shortCode_eq (r : Rule) (a b : Nat) : shortCode r a b = r.code 2 a b := by
  unfold shortCode
  cases hs : Nat.beq r.s 0
  · cases ht : Nat.beq r.tags 0
    · rfl
    · unfold Rule.code Rule.raw
      rw [hs,flatTag_eq (Nat.beq_eq.mp ht),flatTag_eq (Nat.beq_eq.mp ht)]
      rfl
  · rfl

theorem board_eq (m : Nat) (us vs : List Nat) (a b : Nat) (r : Rule) :
    board m us vs a b r = mask m us vs a b r := by
  unfold board mask Rule.tone
  cases ht : Nat.beq r.t 0
  · cases r.bad a <;> cases r.bad b <;> rfl
  · have h (v : Nat) : r.bad v = false := by unfold Rule.bad; rw [ht]; rfl
    rw [h a,h b]
    rfl

theorem plate_eq (ha : 2 ∣ a) (hb : ¬2 ∣ b) (m : Nat) (us vs : List Nat) (r : Rule) :
    plate m us vs a b r = mask m us vs a b r := by
  unfold plate
  rw [shortCode_eq]
  cases hm : Nat.beq m 2
  · exact board_eq _ _ _ _ _ _
  · rw [Nat.beq_eq] at hm
    subst m
    simp only [cond_true]
    rw [← board_eq]
    unfold board
    cases ht : Nat.beq r.t 0
    · cases hu : Nat.beq r.t 2
      · rfl
      · have h : r.t = 2 := Nat.beq_eq.mp hu
        have hl : r.bad a = true := Rule.bad_eq.mpr (by rw [h];exact ⟨by decide,ha⟩)
        have hr : r.bad b = false :=
          Bool.eq_false_iff.mpr (fun e => hb (h ▸ (Rule.bad_eq.mp e).2))
        rw [hl,hr]
        rfl
    · rfl

end LiftGrid11p

namespace LiftGrid11p

abbrev Gate := List Nat → List Nat → Nat → Nat → Nat

/-- A gate retains every possible digit vector. A solver returns true
only for a branch without solutions. -/
def Keeps (d : Data) (k m : Nat) (gate : Gate) : Prop :=
  ∀ {us vs : List Nat} {a b x y : Nat} {f g : Nat → Nat},
    2 ∣ a → Based d us a → Based d vs b →
    x = a * (pv f us)^k → y = b * (pv g vs)^k →
    x ≡ y + d.gap [MOD d.base] → Has (gate us vs a b) (pos m us vs f g)

def Solves (d : Data) (k : Nat) (go : Solver) : Prop :=
  ∀ {us vs : List Nat} {a b x y : Nat} {f g : Nat → Nat},
    2 ∣ a → Based d us a → Based d vs b →
    x = a * (pv f us)^k → y = b * (pv g vs)^k →
    x ≡ y + d.gap [MOD d.base] → go us vs a b = true → False

def sweep (m : Nat) (us vs : List Nat) (a b : Nat) : Nat → List Rule → Nat
  | z, [] => z
  | z, [r] => Nat.land z (plate m us vs a b r)
  | z, r::t::rs =>
    let v := Nat.land (Nat.land z (plate m us vs a b r)) (plate m us vs a b t)
    bif Nat.beq v 0 then 0 else sweep m us vs a b v rs

variable {d : Data} {us vs : List Nat} {k m a b x y z : Nat} {f g : Nat → Nat}
  {rs : List Rule} {gate : Gate} {go : Solver}

theorem sweep_mem (he : 2 ∣ a) (ho : ¬2 ∣ b)
    (hm : Base m) (hr : ∀ r ∈ rs, Rule.Good d k m r)
    (hu : Based d us a) (hv : Based d vs b)
    (hx : x = a * (pv f us)^k) (hy : y = b * (pv g vs)^k)
    (hc : x ≡ y + d.gap [MOD d.base]) (hz : Has z (pos m us vs f g)) :
    Has (sweep m us vs a b z rs) (pos m us vs f g) := by
  have step (r : Rule) (h : r.Good d k m) {w : Nat} (hw : Has w (pos m us vs f g)) :
      Has (Nat.land w (plate m us vs a b r)) (pos m us vs f g) := by
    rw [plate_eq he ho]
    have hs := sieve_mem (rs := [r]) hm (by simpa only [List.forall_mem_singleton] using h)
      hu hv hx hy hc hw
    rw [sieve,hw.nonempty,cond_false] at hs
    exact hs
  induction z,rs using sweep.induct m us vs a b with
  | case1 z => exact hz
  | case2 z r => exact step r (hr r (.head _)) hz
  | case3 z r t rs v hzero =>
    have h := step t (hr t (.tail _ (.head _))) (step r (hr r (.head _)) hz)
    exact (h.ne (Nat.beq_eq.mp hzero)).elim
  | case4 z r t rs v _ ih =>
    have h := step t (hr t (.tail _ (.head _))) (step r (hr r (.head _)) hz)
    rw [sweep,h.nonempty,cond_false]
    exact ih (fun a h => hr a (.tail _ (.tail _ h))) h

theorem full_gate (hd : EvenData d) (hm : Base m) (hr : ∀ r ∈ rs, Rule.Good d k m r) :
    Keeps d k m (fun us vs a b => sweep m us vs a b (full (width m us vs)) rs) := by
  intro us vs a b x y f g he hu hv hx hy hc
  exact sweep_mem he (right_odd hd he hu hx hy hc) hm hr hu hv hx hy hc
    (full_has (pos_lt hm f g))

theorem four_gate (hd : EvenData d)
    (hp : ∀ p ∈ d.ps, p ≠ 2 → p^2 ≡ 9^switch16 p [MOD 16])
    (hr : ∀ r ∈ rs, Rule.Good d 2 2 r) :
    Keeps d 2 2 (fun us vs a b => sweep 2 us vs a b (screen16 d us vs a b) rs) := by
  intro us vs a b x y f g he hu hv hx hy hc
  exact sweep_mem he (right_odd hd he hu hx hy hc) (.inl rfl) hr hu hv hx hy hc
    (screen16_mem hd hp he hu hv hx hy hc)

theorem Solves.stop (h : Keeps d k m gate) :
    Solves d k (fun us vs a b => Nat.beq (gate us vs a b) 0) := by
  intro us vs a b x y f g he hu hv hx hy hc halt
  exact (h he hu hv hx hy hc).ne (Nat.beq_eq.mp halt)

theorem Solves.lift (hm : Base m) (h : Keeps d k m gate) (next : Solves d (k*m) go) :
    Solves d k (fun us vs a b => check m k us vs a b (gate us vs a b) (go us vs)) := by
  intro us vs a b x y f g he hu hv hx hy hc halt
  exact next (dvd_mul_of_dvd_left he _) hu.next hv.next (higher hx m) (higher hy m)
    hc (check_has hm (h he hu hv hx hy hc) halt)

theorem Solves.precheck (h : Keeps d 2 2 gate) (next : Solves d 2 go) :
    Safe d (fun us vs a b => Nat.beq (gate us vs a b) 0 || go us vs a b) := by
  intro us vs a b x y f g he hu hv hx hy hc halt
  rw [Bool.or_eq_true,Nat.beq_eq] at halt
  exact next he hu hv hx hy hc (halt.resolve_left (h he hu hv hx hy hc).ne)

end LiftGrid11p

namespace LiftGrid11p

variable {d : Data} {s : Seed} {go : Solver} {rs : List Row} {x y n M D : Nat}

theorem product_form {ps : List Nat} (hd : ps.Nodup) (hs : ps.toFinset = n.primesBelow)
    (hx : x ∈ n.smoothNumbers) : pv x.factorization ps = x := by
  have hp : x.factorization.support ⊆ ps.toFinset := by
    rw [hs,Nat.support_factorization]
    exact Nat.primeFactors_subset_of_mem_smoothNumbers hx
  calc
    _ = ∏ p ∈ ps.toFinset, p^x.factorization p := by
      rw [List.prod_toFinset _ hd]
      clear hd hs hp
      induction ps with
      | nil => simp [pv]
      | cons p ps ih => simp only [pv,List.map_cons,List.prod_cons,ih]
    _ = ∏ p ∈ x.factorization.support, p^x.factorization p := by
      symm
      apply Finset.prod_subset hp
      intro p _ h
      rw [Finsupp.notMem_support_iff.mp h,pow_zero]
    _ = x := Nat.prod_factorization_pow_eq_self (Nat.ne_zero_of_mem_smoothNumbers hx)

/-- A common prime factor would divide both the modulus and the gap.
This justifies the three support branches at each odd prime. -/
theorem universal
    (hd : d.ps.Nodup) (hs : d.ps.toFinset = n.primesBelow)
    (ha : ∀ p ∈ d.ps, p ∣ d.base ∧ ¬p ∣ d.gap)
    (hp : primes (s.oct.two::rs) = d.ps)
    (hv : Prepared d s rs) (hg : Safe d go)
    (he : visit d s go rs [s.oct.two] [] (first s (s.oct.two::rs)) = true)
    (hx : x ∈ n.smoothNumbers) (hy : y ∈ n.smoothNumbers) (ht : 2 ∣ x) :
    ¬ x ≡ y + d.gap [MOD d.base] := by
  intro hc
  have h2 := Nat.prime_two.factorization_pos_of_dvd (Nat.ne_zero_of_mem_smoothNumbers hx) ht
  have dis : ∀ p ∈ d.ps, x.factorization p = 0 ∨ y.factorization p = 0 := by
    intro p h
    by_cases hpx : p ∣ x
    · right
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hpy
      obtain ⟨hbase,hgap⟩ := ha p h
      exact hgap ((Nat.dvd_add_right hpy).mp ((hc.dvd_iff hbase).mp hpx))
    · exact .inl (Nat.factorization_eq_zero_of_not_dvd hpx)
  apply exhaust hp hv hg he h2.ne' dis
  rw [product_form hd hs hx,product_form hd hs hy]
  exact hc

theorem reverse_gap (hd : D ≤ M) (h : x ≡ y + D [MOD M]) : y ≡ x + (M-D) [MOD M] := by
  have he := h.add_right (M-D)
  rw [Nat.add_assoc,Nat.add_sub_of_le hd] at he
  exact (show y ≡ y+M [MOD M] from (Nat.add_mod_right _ _).symm).trans he.symm

end LiftGrid11p


namespace LiftGrid11p

/-- At the ternary step the first list uses its least significant place
at the end. The second list uses its least significant place at the head.
Initialize the three masks for the second list directly from the choices
allowed by the first, avoiding a pair of repeated full-size arrays. -/
def origin3 (c : Nat) (a : Bands) : Bands :=
  ⟨select3 c a, select3 (Nat.shiftRight c 6) a, select3 (Nat.shiftRight c 3) a⟩

def pr3 (u : Nat → Nat) : List Nat → Nat → Nat → Nat → Nat → Bands
  | [], _, x,y,z => ⟨x,y,z⟩
  | p :: rs, w, x,y,z =>
    let h := u p
    bif Nat.beq h 1 then pr3 u rs (Nat.mul w 3) (tri w x z y) (tri w y x z) (tri w z y x)
    else bif Nat.beq h 2 then pr3 u rs (Nat.mul w 3) (tri w x y z) (tri w y z x) (tri w z x y)
    else pr3 u rs (Nat.mul w 3) (tri w x x x) (tri w y y y) (tri w z z z)

def make3 (u : Nat → Nat) (n : Nat) : List Nat → Bands
  | [] => ⟨1,0,0⟩
  | p :: rs => extend 3 (Nat.mul n (span 3 rs)) (u p) (make3 u n rs)

def flat3 (us vs : List Nat) (u v : Nat → Nat) (c : Nat) : Nat :=
  let a := (make3 u 1 us)
  let b := origin3 c a
  (pr3 v vs (span 3 us) b.x b.y b.z).x

def merge3 (us vs : List Nat) (a b : Nat) (r : Rule) :=
  let c := r.code 3 a b
  bif Nat.beq r.t 0 then flat3 us vs r.mark r.mark c else
  bif r.bad a then
    bif r.bad b then flat3 us vs (stopMask r) (stopMask r) c
    else flat3 us vs (stopMask r) r.mark c
  else bif r.bad b then flat3 us vs r.mark (stopMask r) c else flat3 us vs r.mark r.mark c

def quick3 (us vs : List Nat) (w c : Nat) (r : Rule) : Nat :=
  bif Nat.beq c 511 then full w else
  bif Nat.beq c 0 then 0 else flat3 us vs r.mark r.mark c

variable {u v : Nat → Nat} {us vs : List Nat} {f g : Nat → Nat} {i j e c : Nat}

theorem pr3_eq (t : Nat → Nat) (rs : List Nat) (w x y z : Nat) :
    pr3 t rs w x y z = paint 3 t rs w ⟨x,y,z⟩ := by
  induction rs generalizing w x y z with
  | nil => rfl
  | cons p ps ih =>
    rw [pr3,paint,extend]
    cases h1 : Nat.beq (t p) 1 <;> cases h2 : Nat.beq (t p) 2 <;> exact ih _ _ _ _

theorem make3_has (hu : ∀ p ∈ us, u p < 3) (f : Nat → Nat) :
    Has ((make3 u 1 us).get (shade 3 f u us)) (addr 3 f us.reverse) := by
  rw [← rank_reverse]
  induction us with
  | nil => exact show Has 1 0 from rfl
  | cons p ps ih =>
    have h := extend_mem (w := 1*span 3 ps) (.inr rfl) (Nat.mod_lt (f p) (by decide : 0 < 3))
      (shade_lt (.inr rfl) f u ps) (hu p (.head _)) (ih (fun a ha => hu a (.tail _ ha)))
    rw [make3,shade,rank, Nat.add_comm (f p % 3 * u p), Nat.add_comm (span 3 ps * (f p % 3))]
    rw [Nat.one_mul] at h
    change Has ((extend 3 (1 * span 3 ps) _ _).get _) _
    rw [Nat.one_mul]
    exact h

theorem origin3_has {A : Bands} (hi : i < 3) (hj : j < 3)
    (hx : Has (A.get i) e) (hc : Has c (i + 3*j)) :
    Has ((origin3 c A).get ((3-j)%3)) e := by
  rw [Nat.add_comm] at hc
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · rw [Nat.mul_zero,Nat.zero_add] at hc
    exact select3_mem hi hx hc
  · exact select3_mem hi hx (Has.back (w := 3) hc)
  · exact select3_mem hi hx (Has.back (w := 6) hc)

theorem flat3_has (hu : ∀ p ∈ us, u p < 3) (hv : ∀ p ∈ vs, v p < 3)
    (hc : Has c (shade 3 f u us + 3 * shade 3 g v vs)) :
    Has (flat3 us vs u v c) (pos 3 us.reverse vs f g) := by
  have hlt := shade_lt (.inr rfl) g v vs
  have ho := origin3_has (shade_lt (.inr rfl) f u us) hlt (make3_has hu f) hc
  have h := paint_mem (w := span 3 us) (.inr rfl) g hv (Nat.mod_lt _ (by decide : 0 < 3)) ho
  rw [show ((3 - shade 3 g v vs) % 3 + shade 3 g v vs) % 3 = 0 by omega] at h
  unfold pos flat3
  simp only [span,List.length_reverse,pr3_eq]
  exact h

def launch3 (us vs : List Nat) (a b : Nat) (r : Rule) : Nat :=
  bif Nat.beq r.t 0 then quick3 us vs (width 3 us vs) (r.code 3 a b) r
  else merge3 us vs a b r

theorem launch3_has {d : Data} {k a b x y : Nat} {r : Rule}
    (hr : Rule.Good d k 3 r)
    (hu : Based d us a) (hv : Based d vs b)
    (hx : x = a * (pv f us)^k) (hy : y = b * (pv g vs)^k)
    (hc : x ≡ y + d.gap [MOD d.base]) :
    Has (launch3 us vs a b r) (pos 3 us.reverse vs f g) := by
  have h := hr.has (.inr rfl) (shade_lt (.inr rfl) f _ us) (shade_lt (.inr rfl) g _ vs)
    (hr.1.view hu hx) (hr.1.view hv hy) hc
  have hp := flat3_has (fun p hp => hr.1.bound (.inr rfl) a (hu p hp).1)
    (fun p hp => hr.1.bound (.inr rfl) b (hv p hp).1) h
  unfold launch3
  cases ht : Nat.beq r.t 0
  · simp only [cond_false]
    unfold merge3
    simp only [ht,cond_false]
    unfold Rule.tone at hp
    cases ha : r.bad a <;> cases hb : r.bad b <;> rw [ha,hb] at hp <;> exact hp
  · have hh (w : Nat) : r.bad w = false := by unfold Rule.bad; rw [ht]; rfl
    simp only [cond_true,quick3]
    cases hg : Nat.beq (r.code 3 a b) 511
    · rw [h.nonempty]
      unfold Rule.tone at hp
      rw [hh a,hh b] at hp
      exact hp
    · apply full_has
      simpa only [width,span,List.length_reverse] using pos_lt (us := us.reverse) (vs := vs) (.inr rfl : Base 3) f g

def sift3 (us vs : List Nat) (a b : Nat) : Nat → List Rule → Nat
  | z, [] => z
  | z, [r] => Nat.land z (launch3 us vs a b r)
  | z, r::t::rs =>
    let v := Nat.land (Nat.land z (launch3 us vs a b r)) (launch3 us vs a b t)
    bif Nat.beq v 0 then 0 else sift3 us vs a b v rs

variable {d : Data} {us vs : List Nat} {k m a b x y z : Nat} {f g : Nat → Nat}
  {rs : List Rule} {gate : Gate} {go : Solver}

theorem sift3_mem
    (hr : ∀ r ∈ rs, Rule.Good d k 3 r)
    (hu : Based d us a) (hv : Based d vs b)
    (hx : x = a * (pv f us)^k) (hy : y = b * (pv g vs)^k)
    (hc : x ≡ y + d.gap [MOD d.base]) (hz : Has z (pos 3 us.reverse vs f g)) :
    Has (sift3 us vs a b z rs) (pos 3 us.reverse vs f g) := by
  have step (r : Rule) (h : r.Good d k 3) {w : Nat} (hw : Has w (pos 3 us.reverse vs f g)) :
      Has (Nat.land w (launch3 us vs a b r)) (pos 3 us.reverse vs f g) :=
    hw.both (launch3_has h hu hv hx hy hc)
  induction z,rs using sift3.induct us vs a b with
  | case1 z => exact hz
  | case2 z r => exact step r (hr r (.head _)) hz
  | case3 z r t rs v hzero =>
    have h := step t (hr t (.tail _ (.head _))) (step r (hr r (.head _)) hz)
    exact (h.ne (Nat.beq_eq.mp hzero)).elim
  | case4 z r t rs v _ ih =>
    have h := step t (hr t (.tail _ (.head _))) (step r (hr r (.head _)) hz)
    rw [sift3,h.nonempty,cond_false]
    exact ih (fun a h => hr a (.tail _ (.tail _ h))) h


theorem ternary_step (hr : ∀ r ∈ rs, Rule.Good d k 3 r)
    (next : Solves d (k*3) go) :
    Solves d k (fun us vs a b => check 3 k us.reverse vs a b
      (sift3 us vs a b (full (width 3 us vs)) rs) (go us vs)) := by
  intro us vs a b x y f g he hu hv hx hy hc halt
  have h0 : Has (full (width 3 us vs)) (pos 3 us.reverse vs f g) := by
    apply full_has
    simpa only [width,span,List.length_reverse] using
      pos_lt (us := us.reverse) (vs := vs) (.inr rfl : Base 3) f g
  have hm := sift3_mem hr hu hv hx hy hc h0
  have h := check_has (.inr rfl) hm halt
  rw [show nextVal a k 3 us.reverse f = nextVal a k 3 us f by unfold nextVal; rw [pv_reverse]] at h
  exact next (dvd_mul_of_dvd_left he _) hu.next hv.next (higher hx 3) (higher hy 3) hc h

end LiftGrid11p


namespace LiftGrid11p

variable {d : Data} {us vs : List Nat} {go : Solver} {a b x y p k : Nat}
  {f g : Nat → Nat}

/-- If the remaining power is coprime to p, the slot for p can be deleted. -/
theorem pv_erase (h : ¬p ∣ pv f us) : pv f (us.erase p) = pv f us := by
  induction us with
  | nil => rfl
  | cons r us ih =>
    by_cases eq : r = p
    · subst r
      have hz : f p = 0 := by
        by_contra hpos
        exact h (active_dvd (.head _) hpos)
      simp [pv,hz]
    · have ht : ¬p ∣ pv f us := fun hv => h (by rw [pv]; exact dvd_mul_of_dvd_right hv _)
      rw [List.erase_cons_tail (by simpa using eq),pv,pv,ih ht]

theorem Based.erase (h : Based d us a) (p : Nat) : Based d (us.erase p) a :=
  fun t ht => h t (List.mem_of_mem_erase ht)

theorem oddSquare8 {z : Nat} (h : ¬2 ∣ z) : z^2 ≡ 1 [MOD 8] := by
  have hc : ∀ w ∈ List.range 8, ¬2 ∣ w → w^2 ≡ 1 [MOD 8] := by decide +kernel
  have he : z%8 ≡ z [MOD 8] := Nat.mod_mod _ _
  exact (he.symm.pow 2).trans (hc _ (List.mem_range.mpr (Nat.mod_lt z (by decide)))
    (fun hv => h ((he.dvd_iff (by decide)).mp hv)))

/-- If b plus the gap is nonzero modulo 8, the even operand cannot
receive any extra square of 2. This fixes its 2-adic valuation. -/
theorem pinTwo (hd : EvenData d) (hg : Safe d go) :
    Safe d (fun us vs a b =>
      bif Nat.beq (Nat.mod (Nat.add b d.gap) 8) 0 then go us vs a b
      else go (us.erase 2) vs a b) := by
  intro us vs a b x y f g he hu hv hx hy hc h
  have h8 : 8 ∣ d.base := dvd_trans (by decide : 8 ∣ 16) hd.1
  dsimp only at h
  cases ht : Nat.beq (Nat.mod (Nat.add b d.gap) 8) 0
  · have hn : ¬2 ∣ pv f us := by
      intro hw
      have hp : 8 ∣ x := hx.symm ▸ (Nat.mul_dvd_mul he (pow_dvd_pow_of_dvd hw 2))
      have hor : ¬2 ∣ y := by
        intro hdv
        have hm := (hc.dvd_iff (dvd_trans (by decide : 2 ∣ 8) h8)).mp
          (dvd_trans (by decide : 2 ∣ 8) hp)
        have hm' := Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_right hdv).mp hm)
        exact Nat.zero_ne_one (hm'.symm.trans hd.2)
      have hpo : ¬2 ∣ pv g vs := by
        intro hpt
        exact hor (hy.symm ▸ dvd_mul_of_dvd_right (dvd_pow hpt (by decide : 2 ≠ 0)) _)
      have hh : y ≡ b [MOD 8] := by
        rw [hy]
        simpa only [mul_one] using (oddSquare8 hpo).mul_left b
      have hz := ((hc.of_dvd h8).trans (hh.add_right _)).dvd_iff (dvd_refl 8)
      exact Bool.eq_false_iff.mp ht (Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd (hz.mp hp)))
    rw [ht,cond_false] at h
    exact hg he (hu.erase 2) hv (by rw [pv_erase hn];exact hx) hy hc h
  · rw [ht,cond_true] at h
    exact hg he hu hv hx hy hc h

end LiftGrid11p

namespace ElevenPos
open LiftGrid11p

def data : Data := ⟨[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31], 51292187,
  321825561778187944979251369303890619750303869436803926861903244739202918484090540990326143155440753805160464681779520⟩

def r2 : Row := ⟨2, 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
  ⟨2, 2, 0x0, 0x2, 0x0⟩, false, false⟩

def r3 : Row := ⟨3, 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
  ⟨3, 3, 0x20820824, 0x2, 0x4⟩, true, false⟩

def r5 : Row := ⟨5, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
  ⟨5, 5, 0x82208c, 0x12, 0xc⟩, true, true⟩

def r7 : Row := ⟨7, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
  ⟨7, 7, 0x800a2028, 0x16, 0x68⟩, false, true⟩

def r11 : Row := ⟨11, 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
  ⟨11, 11, 0x200a2084, 0x23a, 0x5c4⟩, false, true⟩

def r13 : Row := ⟨13, 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
  ⟨13, 13, 0x800808a4, 0x161a, 0x9e4⟩, true, true⟩

def r17 : Row := ⟨17, 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
  ⟨17, 17, 0xa08008a8, 0x1a316, 0x5ce8⟩, false, false⟩

def r19 : Row := ⟨19, 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000,
  ⟨19, 19, 0xa000200c, 0x30af2, 0x4f50c⟩, true, false⟩

def r23 : Row := ⟨23, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000,
  ⟨23, 23, 0xa08a0, 0x5335e, 0x7acca0⟩, false, true⟩

def r29 : Row := ⟨29, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  ⟨29, 29, 0x800a080c, 0x13d122f2, 0xc2edd0c⟩, true, true⟩

def r31 : Row := ⟨31, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  ⟨31, 31, 0x20822808, 0x121d47b6, 0x6de2b848⟩, true, false⟩

def odds : List Row := [r3, r5, r7, r11, r13, r17, r19, r23, r29, r31]

def seed : Seed :=
  ⟨⟨r2, ⟨8, 2, 0x80880888, 0x22, 0x88⟩, ⟨8, 2, 0x20082828, 0x82, 0x28⟩⟩,
   r3, r5, ⟨1, 0, 0x0, 0x1, 0x0⟩,
   0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff⟩

theorem prime_list : primes (seed.oct.two::odds) = data.ps := by rfl

set_option maxRecDepth 7000 in
set_option maxHeartbeats 7000000 in
theorem prepared : Prepared data seed odds := by
  unfold Prepared Seed.Good
  decide +kernel

theorem evenData : EvenData data := by unfold EvenData; decide +kernel

theorem roots16 : ∀ p ∈ data.ps, p ≠ 2 → p^2 ≡ 9^switch16 p [MOD 16] := by
  decide +kernel

def t4_5 : Rule := ⟨5, 1, 0, 4, 0x82208c, 0x0, 5, 0x0, 0x241804001a800251824003c00⟩
def t4_13 : Rule := ⟨13, 3, 0, 12, 0x800808a4, 0x0, 9, 0x0, 0x40010b0ea0000000000000000008002070d5000000000b00e0d070000000000700d0e0b0300c00000⟩
def t4_17 : Rule := ⟨17, 4, 0, 16, 0xa08008a8, 0x0, 7, 0x0, 0x70d0eb00000000b0e0d700000000e0b0eb5d070d7a00003c0⟩
def t4_29 : Rule := ⟨29, 7, 0, 28, 0x800a080c, 0x0, 10, 0x0, 0xff0000ff00fb0000efa00000000000000000000000000000000000000000f70000df50ff0000ff00030000c00⟩
def t4_41 : Rule := ⟨41, 10, 0, 40, 0x200a2888, 0x0, 6, 0x0, 0xeffb50ffff00ffff00dff7a0300c0⟩

def stage4 : List Rule := [t4_5, t4_13, t4_17, t4_29, t4_41]

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem pass4 : ∀ r ∈ stage4, Rule.Good data 2 2 r := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

def gate4 (us vs : List Nat) (a b : Nat) : Nat :=
  let n := width 2 us vs
  let z := screen16 data us vs a b
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t4_5.mark) (rightSide 2 us vs t4_5.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t4_5.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod a 5) 5) (Nat.mod b 5)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t4_13.mark) (rightSide 2 us vs t4_13.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t4_13.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 13) 3) 13) 9) 9) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 13) 3) 13) 9)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t4_17.mark) (rightSide 2 us vs t4_17.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t4_17.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 17) 4) 17) 7) 7) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 17) 4) 17) 7)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t4_29.mark) (rightSide 2 us vs t4_29.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t4_29.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 29) 7) 29) 10) 10) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 29) 7) 29) 10)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t4_41.mark) (rightSide 2 us vs t4_41.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t4_41.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 41) 10) 41) 6) 6) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 41) 10) 41) 6)))) 16)))
  z

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem numeric4 : Keeps data 2 2 gate4 := by
  have e : gate4 = fun us vs a b => sweep 2 us vs a b (screen16 data us vs a b) stage4 := by rfl
  rw [e]
  intro us vs a b x y f g he hu hv hx hy hc
  exact four_gate evenData roots16 pass4 he hu hv hx hy hc

def t6_7 : Rule := ⟨7, 1, 0, 4, 0x880024, 0x80020808, 7, 0x0, 0x20802040850050001040810054014000104008800048092082008802840840002080810004801240208081000480927000e001c0000000⟩
def t6_9 : Rule := ⟨9, 1, 3, 4, 0x20000884, 0x80802020, 9, 0x0, 0x12c000026800004950800005400002140000000720000720000023800000092800012600002490a000014200001500000001e00000e0800000f00000009600001260000248a8000042800005080000001c00001c0000000e00⟩
def t6_13 : Rule := ⟨13, 2, 0, 3, 0x2080080c, 0xa0080, 13, 0x0, 0xa00207020000000005007000e1240000000000000000000000000000008400446200000000042046008c24a42003206800000000218d00020c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140040a84000000000a00a801504925001123400000000028e800106000000000000000000000000000000012800890a400000000145480011401c0000e00000000000007000000000⟩
def t6_19 : Rule := ⟨19, 3, 0, 7, 0x2002c, 0x20802000, 13, 0x0, 0x1a84a8000035550028c0000002a449871680000d0b44007400000008b0000000000000000000000000000000000000000000000000000000000000f027000001e3880306000000313242aad00000a568800a900000011600000000000000000000000000000002b12300000571c00314000000391240000000000000000000000000000000000000000000000000000000000000000000000000000000000000001472900001a94c004680000001940000e00000000038000000000007000⟩
def t6_31 : Rule := ⟨31, 5, 0, 25, 0xa0088, 0x2820, 9, 0x0, 0x16beb5777400768016f248f2f5e9570068c01ea0037bcaf3be003360097925567ead63c00d5007c40000000000000000000000daf2f5cf9005d8005f49000000000000000000000eb3bd4b9c014e007700000038038000000007000⟩
def t6_37 : Rule := ⟨37, 6, 0, 26, 0x20004, 0x820a8, 14, 0x0, 0x7f79fe7fc0067c00000000000009f803db1ab7a8c017d00000000000001a892def3fddf9005dc00000000000003f803eca9db95401be00000000000002944900000000000000000000000000000002f7d7eefe800ef000000000000017e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ed9d1bf0e003ec0000000000000d0c9000380001c0000000000000000038000⟩
def t6_43 : Rule := ⟨43, 7, 0, 36, 0x80880028, 0x20022080, 8, 0x0, 0xf6eaefb5e005bdea00bbfebddd7006f57e49fb3d77dab006debc0077ff3bbe7005ee7e92000000000000000000edd79f6f50037f5600cffe7e7cf003f8ff241c0000e00007000000⟩
def t6_73 : Rule := ⟨73, 12, 0, 64, 0xa0082004, 0x800820, 10, 0x0, 0xfafec0000bf77c01af7fc937eff00003effb007fbbe00000000000000000000000000000000000000000000000ef7f40000ddfbc00f7bfa4affbf00003dffe007f7ee0000000000000000000000003d7fe00001fbf70057f7e497fdfc0000efff401fbf780380000000070000001c0000⟩
def t6_61 : Rule := ⟨61, 10, 0, 47, 0x20a4, 0xa00a0000, 9, 0x0, 0xe5ae7fe57ffffa480000ab6abfeb5ffffc9200007ffffffffffffe000000316f1ff97bffff9200001fffffffffffff8000000fffffffffffffc0000000e00e00e00000000⟩
def t6_109 : Rule := ⟨109, 18, 0, 63, 0x200020a8, 0x80000800, 10, 0x0, 0x1ff007fdfffffd803bf240000000000000000000000001ff007fefffffe803de92003fc01dff7feefe00fe80001ff007ff7fffff003ee49006fc01f7efff9fe00fd8000000000000000000000000005fc01effbff77e00ff00001c0000e00007000000000⟩
def t6_67 : Rule := ⟨67, 11, 0, 37, 0x8a2004, 0xa0000880, 16, 0x0, 0x7fffe00000000000007fffe00007fffe92007dffe00000000000007fbfe00006fffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffe00000000000007fffe00007fffe49007bffe00000000000007f7fe00005fffe00000000000000000000000000000000000000000000000000000000000000000000000000007fffe00000000000007fffe00007ffff240077ffe00000000000007effe00003fffe00000000e00000000000000007000000038000⟩
def t6_79 : Rule := ⟨79, 13, 0, 23, 0x200c, 0xa08808a0, 10, 0x0, 0x1ff007ffffffff803fe490000000000000000000000001ff007ffffffff803ff24007f4017ffffbffe00ff80001ff007ffffffff803fe92007ec00fffff7ffe00ff8000000000000000000000000007f801bffffdffe00ff8000000000007000e00000e00⟩
def t6_97 : Rule := ⟨97, 16, 0, 35, 0xa00020ac, 0x820800, 11, 0x0, 0x1fedfffc0000fbffffe4900003f6ffff80001dfffffe4800007ffffff00003ffffff800000000000000000000000000000000000000000000000000000003fb7fff80001efffffd2400007ffffff00003ffffff8000000ffffffe00007ffffff000000007e000000001c0000000⟩
def t6_139 : Rule := ⟨139, 23, 0, 96, 0x20082804, 0x800200a8, 10, 0x0, 0x1ffffffc0000ffffffe49007ffffff00003ffffffa4801fbefffc00007fffffe00000000000000000000000000000000000000000000000007ffffff00003ffffffc9001fdf7ffc0000bfffffe00007fbefff000037fffff8000000007000000000e00e00⟩
def t6_157 : Rule := ⟨157, 26, 0, 12, 0xa0828, 0x80002000, 10, 0x0, 0x7ffffffffffffe000000001fffffffffffff8000000007ffffefffdfffa920000001fffffffffffff8000000007ffffdfffbfff7240000001fffffdfffbfff1240000000000038007000e00⟩
def t6_223 : Rule := ⟨223, 37, 0, 183, 0x80880008, 0x20000820, 15, 0x0, 0x1ff007fffe000000001ffff803ff24000000000000000000000000000000000000007fc01ffff8000000007fffe00ffa480000df803efff000000000ff7fc01ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ff007fffe000000001ffff803fe4900002fe00f7ffc000000003fbff007fc00000000000000000000000000000000000000007f803bfff000000000fdffc01ff000000000000000e000000000001c0038000⟩
def t6_277 : Rule := ⟨277, 46, 0, 160, 0xa0000008, 0x8208a0, 14, 0x0, 0x3fc0000fdfffbfff00003ff240000000000000000000000000000000000000000000000000000000000000000000001bf00003fdfffbffc0000ff9240000007fc0000fffffffff00003fe0000000017f00003fbfff7ffc0000ffa480000007fc0000fffffffff00003fe000000000000000000000000000000000000000000000000000000000000000000000001ff00003ffffffffc0000ff8000000007000000038007000000000000⟩

def stage6 : List Rule := [t6_7, t6_9, t6_13, t6_19, t6_31, t6_37, t6_43, t6_73, t6_61, t6_109, t6_67, t6_79, t6_97, t6_139, t6_157, t6_223, t6_277]

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem pass6 : ∀ r ∈ stage6, Rule.Good data 2 3 r := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

def gate6 (us vs : List Nat) (a b : Nat) : Nat :=
  let n := width 3 us vs
  let z := full n
  let z := Nat.land z (quick3 us vs n (Nat.mod (Nat.shiftRight t6_7.bits (Nat.mul 9 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 7) 1) 7) 7) 7) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 7) 1) 7) 7)))) 512) t6_7)
  let z := Nat.land z (merge3 us vs a b t6_9)
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (quick3 us vs n (Nat.mod (Nat.shiftRight t6_13.bits (Nat.mul 9 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 13) 2) 13) 13) 13) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 13) 2) 13) 13)))) 512) t6_13)
  let z := Nat.land z (quick3 us vs n (Nat.mod (Nat.shiftRight t6_19.bits (Nat.mul 9 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 19) 3) 19) 13) 13) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 19) 3) 19) 13)))) 512) t6_19)
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (quick3 us vs n (Nat.mod (Nat.shiftRight t6_31.bits (Nat.mul 9 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 31) 5) 31) 9) 9) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 31) 5) 31) 9)))) 512) t6_31)
  let z := Nat.land z (quick3 us vs n (Nat.mod (Nat.shiftRight t6_37.bits (Nat.mul 9 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 37) 6) 37) 14) 14) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 37) 6) 37) 14)))) 512) t6_37)
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (quick3 us vs n (Nat.mod (Nat.shiftRight t6_43.bits (Nat.mul 9 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 43) 7) 43) 8) 8) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 43) 7) 43) 8)))) 512) t6_43)
  let z := Nat.land z (quick3 us vs n (Nat.mod (Nat.shiftRight t6_73.bits (Nat.mul 9 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 73) 12) 73) 10) 10) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 73) 12) 73) 10)))) 512) t6_73)
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (quick3 us vs n (Nat.mod (Nat.shiftRight t6_61.bits (Nat.mul 9 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 61) 10) 61) 9) 9) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 61) 10) 61) 9)))) 512) t6_61)
  let z := Nat.land z (quick3 us vs n (Nat.mod (Nat.shiftRight t6_109.bits (Nat.mul 9 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 109) 18) 109) 10) 10) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 109) 18) 109) 10)))) 512) t6_109)
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (quick3 us vs n (Nat.mod (Nat.shiftRight t6_67.bits (Nat.mul 9 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 67) 11) 67) 16) 16) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 67) 11) 67) 16)))) 512) t6_67)
  let z := Nat.land z (quick3 us vs n (Nat.mod (Nat.shiftRight t6_79.bits (Nat.mul 9 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 79) 13) 79) 10) 10) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 79) 13) 79) 10)))) 512) t6_79)
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (quick3 us vs n (Nat.mod (Nat.shiftRight t6_97.bits (Nat.mul 9 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 97) 16) 97) 11) 11) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 97) 16) 97) 11)))) 512) t6_97)
  let z := Nat.land z (quick3 us vs n (Nat.mod (Nat.shiftRight t6_139.bits (Nat.mul 9 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 139) 23) 139) 10) 10) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 139) 23) 139) 10)))) 512) t6_139)
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (quick3 us vs n (Nat.mod (Nat.shiftRight t6_157.bits (Nat.mul 9 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 157) 26) 157) 10) 10) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 157) 26) 157) 10)))) 512) t6_157)
  let z := Nat.land z (quick3 us vs n (Nat.mod (Nat.shiftRight t6_223.bits (Nat.mul 9 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 223) 37) 223) 15) 15) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 223) 37) 223) 15)))) 512) t6_223)
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (quick3 us vs n (Nat.mod (Nat.shiftRight t6_277.bits (Nat.mul 9 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 277) 46) 277) 14) 14) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 277) 46) 277) 14)))) 512) t6_277)
  z

def t12_16 : Rule := ⟨16, 1, 2, 9, 0x20082828, 0x0, 16, 0x0, 0x200000001000000c0400000301000000002000000010000c0004000300010050505070505050510c0000040300000010000000200000000d0000000700000000100000002000000c0100000304000000001000000020000c00010003000400a0a0a0b0a0a0a0a40c0000010300000020000000100000000c0000000300000⟩
def t12_5 : Rule := ⟨5, 1, 0, 4, 0x82208c, 0x0, 5, 0x0, 0x241804001a800251824003c00⟩
def t12_13 : Rule := ⟨13, 1, 0, 12, 0x800808a4, 0x0, 13, 0x0, 0x4080000002010000800002000510008002000400100082000400001002800400000012008400000002100480000002001400800002000410008002000400100080000400001000a80400000010200c00000000300⟩
def t12_37 : Rule := ⟨37, 3, 0, 36, 0xa08a2024, 0x0, 24, 0x0, 0x84a011440a1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048502288052100000000000000000000000001000000004090009826000604000000001004a000000a10a300000000c00300482100c0000000000000000000000000080000000020904003c001060800000000201010a41a0404040000000010202058250808040000000010608003c002090000000000000000000000000300000000c00300841200c00800000000200850000005205200000000806000641900090000000000000300000000c00⟩
def t12_17 : Rule := ⟨17, 4, 0, 16, 0xa08008a8, 0x0, 7, 0x0, 0x70d0eb00000000b0e0d700000000e0b0eb5d070d7a00003c0⟩
def t12_29 : Rule := ⟨29, 7, 0, 28, 0x800a080c, 0x0, 10, 0x0, 0xff0000ff00fb0000efa00000000000000000000000000000000000000000f70000df50ff0000ff00030000c00⟩
def t12_61 : Rule := ⟨61, 5, 0, 60, 0xa0820884, 0x0, 22, 0x0, 0x501a00a00a00a405a0000000000000000000000000000000000000000000000000a02500500500580a50000000000000000000000c00304048032008c02101000000000000000000000008002040660810042099010300c0106908c0032069040000000000000000000000000000a01109f00f60440a0300c020850f0000f05208000000000000000000000000000000000000000000000300c0104a0f0000f0a104000000502206f00f90880500000000000000000000000300c0209604c003109608040010809904200810660200000000000000000000000c00308084031004c012020300c000000000000000000⟩
def t12_73 : Rule := ⟨73, 6, 0, 72, 0xa00228a0, 0x0, 17, 0x0, 0x6b270d8e900c00300d0b30ce07004961004d6000971003bec0075080205d008552a000000000000000000ba04010ae004aa1508e90006b20037dc00e0730cd0b00869200971b0e4d600c003000000000000000000000000000000000000a2580258a0011440009d30c760001eb40006e30cb90002d780051a401a4500228800000c030000000000⟩
def t12_97 : Rule := ⟨97, 8, 0, 96, 0x208a20a0, 0x0, 33, 0x0, 0xec200900d00000410000070060083b000a7600100c00000c3000003004009da00046600300d00000aa00000700c0099100000000000000000000000000000000000000000000000000000000000000000000091500e00200000ff00000800b00546000000000000000000000000000000000000000000000000000000000000000000000bab00400000000be00000000100eae5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ac00f00d000001400000700f003a800015c00f00e000002800000b00f00354000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000757008000000007d00000000200d5da0000000000000000000000000000000000000000000000000000000000000000000062a00d00100000ff00000400700a8900000000000000000000000000000000000000000000000000000000000000000000089900300e000005500000b00c006620005b900200c00000c3000003008006e5000dc100600e000008200000b00900437000000000003000000000000c000000000⟩
def t12_109 : Rule := ⟨109, 9, 0, 108, 0x8a2804, 0x0, 24, 0x0, 0x4b700de100500a2008a00500bd90067e00e00d0000700b00e990066b00700de00b700d00000000000000000000000000000000000000000000000000d660099700b00ed007b00e007e6009bd00d00e0000b0070087b00ed200a0051004500a00000000000000000000000000000000000000000000000000c7e00bd300000bd007e000000000000000000000000000000000000000000000000000003dd0077c00b00bc003e00e0020700d0800d005200850075000000000000000000000000000000000000000000000000010b00e0400e00a1004a00ba03ee00bbc007007c003d00d00000000000000000000000000000000000000000000000000cbd007e3000007e00bd0000000000000000000c00300000⟩
def t12_157 : Rule := ⟨157, 13, 0, 156, 0x208000a4, 0x0, 20, 0x0, 0xa0b50fbef05e0a0a0003f0fd0febf07f0fc000000000000000000000000bf0610deb70490fe0000cd08d0fbef072073000000000000000000000000ff0df09be60f70ff0000b707b0bd7e0ed0de00007b0b707ebd0de0ed0000ff0ef067d90fb0ff000000000000000000000000ce04e0f7df0b10b300007f0920ed7b0860fd0000000000000000000000003f0fe0fd7f0bf0fc00000507a0f7df0ad0505000300000000000000c0⟩
def t12_181 : Rule := ⟨181, 15, 0, 180, 0x808a0084, 0x0, 32, 0x0, 0xbe00000bd0fd0d000000707f07e000007d000007e0fe0e000000b0bf0bd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000be00000470be0f000000f0be0d100000d700000eb0bd0f000000f07e0eb0000000000000000000000000000000000000ff00000bb0b107000000d04e0ee00000d7000007d08207000000d08207d5000000000000000000000000000000000000d700000ff0ee0d00000070bb0ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000eb00000ff0dd0e000000b0770ff0000000000000000000000000000000000000eb00000be0410b000000e0410bea0000ff00000770720b000000e08d0dd0000000000000000000000000000000000000eb00000d707e0f000000f0bd0d7000007d000008b07d0f000000f07d0e20000000000000000c0000000000300000⟩
def t12_193 : Rule := ⟨193, 16, 0, 192, 0x200a2820, 0x0, 29, 0x0, 0x9dfb0ef760e000e00000000b000b0b9ff0ff6e0d000700000000d00070ffee0bbff03000700000000d000c0dfe609bf70c000f00000000f0003000000000000000000000000000000efd9067fb0c000f00000000f00030ffdd077ff03000b00000000e000c076ff0ff9d0e000b00000000e000b06ef70dfb90d000d0000000070007000000000000000000000000000000eb5a0a5eb0e0005000000005000b5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e77f0fddb03000700000000d000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dbbf0fee703000b00000000e000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d7a505ad70d000a00000000a0007a000000000030000000000000000c0⟩
def t12_229 : Rule := ⟨229, 19, 0, 228, 0xa0802084, 0x0, 16, 0x0, 0xbb0ffff0ee0fd7f0bb0b14e0ee0bbeea0000000000000000fb04ff10ef0fbef0f80fd7f02f0dff70f40febf01f0effb0f708ff20df0f7df00000000000000000770728d0dd077dd5770ffff0dd0febf00000000000000000fb0fd7f0ef0bffe0db0bffe0e70fd7f0e707ffd0db0febf0f70febf0df07ffd003000000c0000000⟩
def t12_241 : Rule := ⟨241, 20, 0, 240, 0x808a2880, 0x0, 26, 0x0, 0x7000d00d7d7007000d0f07d0fa000000000000000000000000000000000000000000000000000000000000000000000000000000b000700b7de00d000e0f0ff0f00000000000000000000000000000000000000000000000000000b000d00ffff007000e0e07d0b07000700febf00d000d0e0ff0b0b000b00fd7f00e000e0d0ff0707000e00ffff00b000d0d0be07000000000000000000000000000000000000000000000000000007000b007bed00e000d0f0ff0f0000000000000000000000000000000000000000000000000000000000000000000000000000000b000e00ebeb00b000e0f0be0f500000000000000000000000000f000f00eebb00f000f070d70d0000000000000000000000000007000f007ffd00f000d0b0eb0e0b000f00bffe00f000e070d70d000000000000000000000000000f000f00dd7700f000f0b0eb0e0c0000000000000000300000000⟩
def t12_277 : Rule := ⟨277, 23, 0, 276, 0x80020824, 0x0, 37, 0x0, 0xdf0f00000000f0f700f000fb00000ef000f00f00700000000d00f00f0007f00000fd000f500000000000000000000000000000000000000fe0f00000000f0bf007000ff00000ff000d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fd0f00000000f07f00b000ff00000ff000e000000000000000000000000000000000000000f00b00000000e00f00f000bf00000fe000fa0ef0f00000000f0fb00f000f700000df000f0000000000000000000000000000000000000000000000000000000000000000000000000000ff0e00000000b0ff00d000ff00000ff000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe0f00000000f0bf00f000fd000007f000f00bf0f00000000f0fe00f000df00000f7000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f0f00000000f0fd00f000ef00000fb000f00fd0f00000000f07f00f000fe00000bf000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0d0000000070ff00e000ff00000ff000b000c0000000000003000000000000000000000⟩
def t12_313 : Rule := ⟨313, 26, 0, 312, 0x808200a0, 0x0, 30, 0x0, 0xf000ff0000ff000f0f00ff00ff00f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000ff0000ff000f0f00ff00ff00f0f000fe0000bf000f0500ea00ab0055000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000fd00007f000f0a00d5005700aaf000ff0000ff000f0f00ff00ff00f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000ff0000ff000f0f00ff00ff00f0000000000000000000000000000000f000f30000cf000f0700ff00ff00d0000000000000000000000000000000000000000000000000000000000000f000fe0000bf000f0f009f00f600f0f000fc00003f000f0f00f6009f00f0000000000000000000000000000000000000000000000000000000000000f000fc00003f000f0f00f9006f00f0f000fd00007f000f0f006f00f900f0000000000000000000000000000000000000000000000000000000000000f000f30000cf000f0b00ff00ff00e00000030000c0000000000000000000⟩
def t12_349 : Rule := ⟨349, 29, 0, 348, 0x2884, 0x0, 31, 0x0, 0xdf0300f00000000f00c0f70f0f0f0f0f60d00f00000000f00709f0f0f0f0f00000000000000000000000000000000ad0d00d00000000700707a0f0f0f0f500000000000000000000000000000000000000000000000000000000000000ff0d00f00000000f0070ff0f0f0f0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0e00f00000000f00b0ff0f0f0f0f0000000000000000000000000000000000000000000000000000000000000005e0e00e00000000b00b0b50f0f0f0fa0000000000000000000000000000000f90e00f00000000f00b06f0f0f0f0f0ef0300f00000000f00c0fb0f0f0f0f00000000000000000000000000000000ff0f00f00000000f00f0ff0f0f0f0f00000000000000000000000000000000ff0f00f00000000f00f0ff0f0b0e0f00000000000000000000000000000000ff0f00f00000000f00f0ff0f070d0f00000000000000000000000000000000ff0f00f00000000f00f0ff0f0f0f0f0000c000000000000003000000000000⟩
def t12_409 : Rule := ⟨409, 34, 0, 408, 0xa0082880, 0x0, 22, 0x0, 0xe00b000fffbf00fefff00000000000000000000000000000000000000000000000d007000fff7f00fdfff000000000000000000000000000000000000000000000000000000000000000000000f00f000ff7fb00efdff000f00f000f1ffb00eff4f500f00f0007ffff00ffffd000d007000fffff00fffff000f00f000ddfff00fff7700000000000000000000000000000000000000000000000f00f000eefff00fffbb000e00b000fffff00fffff000f00f000bffff00ffffe000f00f000f2ff700dff8fa00f00f000ffbf700dfeff00000000000300000000c00⟩
def t12_337 : Rule := ⟨337, 28, 0, 336, 0xa08a0820, 0x0, 25, 0x0, 0x7f0f00f0fd00f0ff000ff0f00ff0f00f0ff00f0fb000ef0f000000000000000000000000000ff0e00b0ff00f0f7000df0f0000000000000000000000000000000000000000000000000000ff0d0070ff00f0fb000ef0f000000000000000000000000000ff0f00f0ff00f0f7000df0f00bf0f00f0fe00f0ff000ff0f0000000000000000000000000000000000000000000000000000ff0f00f0ff00e0ff000ff0b000000000000000000000000000ff0f00f0ff00f0fb000ef0f00fd0700d07f00f0d7000d70fa0000000000000000000000000000000000000000000000000000000000000000000000000000fe0b00e0bf00f0eb000eb0f50ff0f00f0ff00f0f7000df0f000000000000000000000000000ff0f00f0ff00d0ff000ff0700000000000000000c00030000⟩
def t12_41 : Rule := ⟨41, 10, 0, 40, 0x200a2888, 0x0, 6, 0x0, 0xeffb50ffff00ffff00dff7a0300c0⟩
def t12_373 : Rule := ⟨373, 31, 0, 372, 0x880824, 0x0, 41, 0x0, 0xff0f0000000f0000ff0000f0000000f0ff00f0f00ff0d0000000f0000ff0000f000000070ff00f0f0000000000000000000000000000000000000000000fd020000000f0000d70000f0000000807f00f0f5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0f0000000b0000ff0000e0000000f0ff00f0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0d0000000f0000ff0000f000000070ff00f0f00ff0e0000000f0000ff0000f0000000b0ff00f0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0f000000070000ff0000d0000000f0ff00f0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe010000000f0000eb0000f000000040bf00f0fa000000000000000000000000000000000000000000ff0e0000000f0000ff0000f0000000b0ff00f0f00ff0f0000000f0000ff0000f0000000f0ff00f0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0f0000000f0000ff0000f0000000f0ff00d070000000000000000000000000000000000000000000ff0f0000000f0000ff0000f0000000f0ff00e0b00000c000000000000000000000000003000000000⟩
def t12_397 : Rule := ⟨397, 33, 0, 396, 0x220a4, 0x0, 27, 0x0, 0xf0f000700f00fdff7f00f00d500000000000000000000000000000f0f000b00f00feffbf00f00ea00000000000000000000000000000000000000000000000000000000000000000000000000000000000e0b000d00f00ffffff00f007000000000000000000000000000000000000000000000000000000000f0f000f00f00ffffff00f00f000000000000000000000000000000000000000000000000000000000f0f000f00f00ffffff00f00f000d07000f00f00fbffef00f00f000f0f000f00f00ffffff00f00f000f0f000f00f00ffffff00f00f000e0b000f00f00f7ffdf00f00f000f0f000f00f00ffffff00f00f000000000000000000000000000000000000000000000000000000000f0f000f00f00ffffff00f00f000000000000000000000000000000000000000000000000000000000d07000e00f00ffffff00f00b000c030000000000000000000000⟩
def t12_457 : Rule := ⟨457, 38, 0, 456, 0x80802820, 0x0, 16, 0x0, 0xf0ff0f0febffebf50000000000000000f07d0f0ffffffff0f0be0f0ffffffff00000000000000000f0ff0f0fd7ffd7fa0000000000000000f0ff0f0effffffb0e0ff0b0ffffffff0d0ff070ffffffff0f0ff0f0ffffffff0f0ff0f0ffffffff0e0ff0b0ffffffff0d0ff070ffffffff0f0ff0f0dffffff7030000c0000000000⟩
def t12_433 : Rule := ⟨433, 36, 0, 432, 0xa08800a0, 0x0, 31, 0x0, 0xff000f0f000fe000bf000f0f000ff50ff000f0f000ff000ff000f0f000ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000f0f000ff000ff000f0f000ff000000000000000000000000000000000ff000f0f000ff000ff000f0f000ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000f0f0007b000ed000f0f000ff00ef000f0f000df000f7000f0f000fb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000df000f0f000ef000fb000f0f000f700ff000f0f000b7000de000f0f000ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000f0f000ff000ff000f0f000ff000000000000000000000000000000000ff000f0f000ff000ff000f0f000ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000f0f000ff000ff000f0f000ff00ff000f0f000fd0007f000f0f000ffa03000000000000000000000000000c0⟩
def t12_421 : Rule := ⟨421, 35, 0, 420, 0x20882004, 0x0, 18, 0x0, 0xb0ff00ff0e0ffebffa000000000000000000f0ff00ff0f0ffffff0f0ff00ff0f0ffffff0000000000000000000000000000000000000f0ff00ff0f0ffffff0f0ff00ff0f0ffffff000000000000000000070ff00ff0d0ffd7ff5000000000000000000f0ff00ff0f0ffffff0f0ff00ff0f0ffffff070ff00ff0d0ffbeff0b0ff00ff0e0ff7dff0f0ff00ff0f0ffffff0f0ff00ff0f0ffffff0300000000c00000000⟩

def stage12 : List Rule := [t12_16, t12_5, t12_13, t12_37, t12_17, t12_29, t12_61, t12_73, t12_97, t12_109, t12_157, t12_181, t12_193, t12_229, t12_241, t12_277, t12_313, t12_349, t12_409, t12_337, t12_41, t12_373, t12_397, t12_457, t12_433, t12_421]

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem pass12 : ∀ r ∈ stage12, Rule.Good data 6 2 r := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

def gate12 (us vs : List Nat) (a b : Nat) : Nat :=
  let n := width 2 us vs
  let z := full n
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs (stopMask t12_16)) (rightSide 2 us vs t12_16.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_16.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod a 16) 16) (Nat.mod b 16)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_5.mark) (rightSide 2 us vs t12_5.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_5.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod a 5) 5) (Nat.mod b 5)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_13.mark) (rightSide 2 us vs t12_13.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_13.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod a 13) 13) (Nat.mod b 13)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_37.mark) (rightSide 2 us vs t12_37.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_37.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 37) 3) 37) 24) 24) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 37) 3) 37) 24)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_17.mark) (rightSide 2 us vs t12_17.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_17.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 17) 4) 17) 7) 7) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 17) 4) 17) 7)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_29.mark) (rightSide 2 us vs t12_29.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_29.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 29) 7) 29) 10) 10) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 29) 7) 29) 10)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_61.mark) (rightSide 2 us vs t12_61.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_61.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 61) 5) 61) 22) 22) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 61) 5) 61) 22)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_73.mark) (rightSide 2 us vs t12_73.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_73.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 73) 6) 73) 17) 17) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 73) 6) 73) 17)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_97.mark) (rightSide 2 us vs t12_97.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_97.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 97) 8) 97) 33) 33) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 97) 8) 97) 33)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_109.mark) (rightSide 2 us vs t12_109.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_109.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 109) 9) 109) 24) 24) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 109) 9) 109) 24)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_157.mark) (rightSide 2 us vs t12_157.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_157.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 157) 13) 157) 20) 20) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 157) 13) 157) 20)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_181.mark) (rightSide 2 us vs t12_181.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_181.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 181) 15) 181) 32) 32) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 181) 15) 181) 32)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_193.mark) (rightSide 2 us vs t12_193.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_193.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 193) 16) 193) 29) 29) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 193) 16) 193) 29)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_229.mark) (rightSide 2 us vs t12_229.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_229.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 229) 19) 229) 16) 16) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 229) 19) 229) 16)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_241.mark) (rightSide 2 us vs t12_241.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_241.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 241) 20) 241) 26) 26) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 241) 20) 241) 26)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_277.mark) (rightSide 2 us vs t12_277.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_277.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 277) 23) 277) 37) 37) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 277) 23) 277) 37)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_313.mark) (rightSide 2 us vs t12_313.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_313.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 313) 26) 313) 30) 30) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 313) 26) 313) 30)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_349.mark) (rightSide 2 us vs t12_349.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_349.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 349) 29) 349) 31) 31) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 349) 29) 349) 31)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_409.mark) (rightSide 2 us vs t12_409.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_409.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 409) 34) 409) 22) 22) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 409) 34) 409) 22)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_337.mark) (rightSide 2 us vs t12_337.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_337.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 337) 28) 337) 25) 25) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 337) 28) 337) 25)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_41.mark) (rightSide 2 us vs t12_41.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_41.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 41) 10) 41) 6) 6) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 41) 10) 41) 6)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_373.mark) (rightSide 2 us vs t12_373.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_373.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 373) 31) 373) 41) 41) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 373) 31) 373) 41)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_397.mark) (rightSide 2 us vs t12_397.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_397.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 397) 33) 397) 27) 27) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 397) 33) 397) 27)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_457.mark) (rightSide 2 us vs t12_457.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_457.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 457) 38) 457) 16) 16) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 457) 38) 457) 16)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_433.mark) (rightSide 2 us vs t12_433.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_433.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 433) 36) 433) 31) 31) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 433) 36) 433) 31)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_421.mark) (rightSide 2 us vs t12_421.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_421.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 421) 35) 421) 18) 18) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 421) 35) 421) 18)))) 16)))
  bif Nat.beq z 0 then 0 else
  z

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem numeric12 : Keeps data 6 2 gate12 := by
  have e : gate12 = fun us vs a b => sweep 2 us vs a b (full (width 2 us vs)) stage12 := by rfl
  rw [e]
  intro us vs a b x y f g he hu hv hx hy hc
  exact full_gate evenData (.inl rfl) pass12 he hu hv hx hy hc

def t24_32 : Rule := ⟨32, 1, 2, 17, 0x20082828, 0x0, 32, 0x0, 0x2000000000000000100000000000000c040000000000000301000000000000000020000000000000001000000000000c000400000000000300010050505050505050705050505050505051000000000c000004000000000300000010000000000000002000000000000000010000000c000000040000000300000000100000000000000020000000000000000100000c000000000400000300000000001000000000000000200000000000000001000c000000000004000300000000000010000000000000002000000000000000010c000000000000040300000000000000100000000000000020000000000000000d000000000000000700000000000000001000000000000000200000000000000c010000000000000304000000000000000010000000000000002000000000000c0001000000000003000400a0a0a0a0a0a0a0b0a0a0a0a0a0a0a0a4000000000c000001000000000300000020000000000000001000000000000000040000000c000000010000000300000000200000000000000010000000000000000400000c000000000100000300000000002000000000000000100000000000000004000c000000000001000300000000000020000000000000001000000000000000040c000000000000010300000000000000200000000000000010000000000000000c000000000000000300000⟩
def t24_73 : Rule := ⟨73, 3, 0, 72, 0xa00228a0, 0x0, 25, 0x18001700000016151413000000000000120000001110000f00000e00000d0000000000000000000000000c00000b00000a000908000000070000000000000605040300000002000100, 0xc003000201408000c00300000084081009006004201200005000080048082021002000050010020010281428040080040004020030800410020c0080100a0100400000000000010040aa0100a04810000004210a0040008080010841004120400202000040108102028080420401000201200042004100810008408009010008009006002000406008018400024000018000124020402480001800002400021801006020004006009001000809001021000810082004200048040008020420101404081080200004040020482008210800101000200508420000008120500800502008000000000000200805508010030400820010c00402000200100201428140800400800a0000400840410120010000a0000480420060090081021000000c003000102804000c003000000003000000000000c000000⟩
def t24_97 : Rule := ⟨97, 4, 0, 96, 0x208a20a0, 0x0, 25, 0x18000017001600001500000000000014000000000013001200000000000000001100100f0000000000000e0000000d00000c0000000b0000000000000a090008000000000000000007000600000000000500000000000004000003000200000100, 0x600004001868292400100009001c0008300214800c200034000a08501040028001040520a0000801110032828c0044402000003180200404101008024c000200100830c014030c200400800811480060800209002144200050005002080020800500050a102000640208208019000804080052a004001400100a8500206404008800600900220010190814821008100004200482142042841200420000810084128109808004400900600110020260400a1500800280020054a001020100098010410402600040800a000a001040010400a000a050422840090400106001288100100200430c028030c10080040003240100808202004018c00000402220031414c00888010000504a02080014002080a1050002c0004300128400c1000380090000800249416180020000600000000c00000000300000000⟩
def t24_17 : Rule := ⟨17, 2, 0, 16, 0xa08008a8, 0x0, 10, 0x0, 0x6902400180960180024000000000004101282840280403c010000850052a0004a00a15140803c020820214148000000c3000⟩
def t24_193 : Rule := ⟨193, 8, 0, 192, 0x200a2820, 0x0, 25, 0x18000000000017001600001500000014000000000000000000000000000000000000000000000000000013000000000012000000000011000000000000001000000000000000000000000000000000000f00000e0d000000000000000000000000000000000000000000000c0b00000a000000000000000000000000000000000009000000000000000800000000000700000000000600000000000000000000000000000000000000000000000000000500000004000003000200000000000100, 0x853a0910018002400460ac520384013042c82823810c4012c05200dc2440eaab01183700850c0084440e02d780b01112003001b207460201408091d08e40095a270e4402008011b0d8a56010422e621c05503489b8810400220624642941681918908800042e02126c5415398480b81001a0040a4a00be00a1a0100a4588e4040930769d0c60101b22004cb10322d6009788c04e310008c720311e9006b44c08d320044d8080630b96e0c902027110250080585007d00525020058a081d01219ca82a36484074200011091898168294262460440020811d912c0aa0384674420806a51b0d880100402270e45a9002710b890102804062e04d800c0048880d01eb407022210030a100ec1880d55702243b004a0348023081c41413420c8021c04a3506200240018008905ca1000000000030000c0000000000⟩
def t24_241 : Rule := ⟨241, 10, 0, 240, 0x808a2880, 0x0, 25, 0x1817001600000015000000000000141300000000000000000000000000120011000000000000000000000000000000000000000000000000000000100000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000d0c0000000000000b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a00000009000000000000000000000000000000000000000000000000000000080007000000000000000000000000000605000000000000040000000300020100, 0xe9184dc2a96a8371246b00000ea22fd244141187f88ab000ee60844012582584011209bb09c00e52298941626885b00360148e0e8c5012840532b0b21408423e10da901406a704bc81202f2480704ea14ab10d0218f80bb04ab00010aa04000ea10ee5a4193c2070b82e0d083c641a0424809e107caa3d04b6021810c23910c0da1414a703046c8309182411c8c2698323441824606241822c4c196431388241890c13620c0e528285b03089c430818406d20bc553e087901242058263c10b0741d0e043c98250770857000205508000d520dda1f1840b08d5285720e0124f404813d20e56028095b087c4210284d0d4ca021480a3170712806c00da116468291944a700390dd90488021a41a4802210677000d511fe18828224bf445700000d6248ec1569543b218970000000000300000000c00000000⟩
def t24_313 : Rule := ⟨313, 13, 0, 312, 0x808200a0, 0x0, 25, 0x180000001700000000000000000000000000000000000000160000001500000000000000000000000000140000000000000000000013000000000000000000000000000000000000000000000000000000000000000000000000000000000000001211000000000000000000000000000000000000000000000000001000000000000f000000000e00000000000000000d000000000000000000000000000000000000000000000c00000000000000000b000000000a0000000000090000000000000000000000000000000000000000000000000008070000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000500000000000000000000000000040000000300000000000000000000000000000000000000020000000100, 0xc19b347d0abea07d1ce64300527a996a19582564a966ad8508ed88739c053c5036cd227b209310cddbbbc003eee77304c60b9154e8d42a3ca8172b1546e0a9ed7b0644300c1190ed7b6a046ad1099b13bec4e66047a910e39bd6901ed007b40697e6cb0d85b44b89ac413a62e11e5270090b24873244118cd218e06003cc53aad542828157aac533c0b1a0a0b0441004110e0a0a4ea72505070882008220d05058d53cca355ea814142ab55ca33c00607184b3188224ce124d0900e4a7887465c823591d22da1b0d367e9602de00b78096bd9c70895e20667237dc8d9908b562056deb70988300c2260deb7950762a8d4e8153c542b172a89d06320cee777c003dddbb308c904de44b36c0a3ca039ce11b710a1b5669526a41a9856995e4a00c26738be057d50be2cd98300000000000003c000000000000⟩
def t24_337 : Rule := ⟨337, 14, 0, 336, 0xa08a0820, 0x0, 25, 0x1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000170000000000000000000000000000000000160000000000000000000000001500000000000000000000140000000000000000000000000000130000000000120000000000000000000011100000000000000000000000000000000000000f000000000000000e00000000000000000d0000000000000c00000000000000000b000000000000000a00000000000000000000000000000000000009080000000000000000000007000000000006000000000000000000000000000005000000000000000000000400000000000000000000000003000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100, 0x68b1e7854c63c93152db4e290803b1d2122bd7e884874ec020d50208075f07d0f5d0208057a1d4e487267eaabd98d21b1740e1026274bd28287e1d89804b07b8840b4513d7c451e0122ed084077dfa38e41b2caf7dd0120317422ce69814269b3881d4c02436d356e42eb81b95c79c180a4f7b1892077dd08624edf1a06d0e45e8478142d12b51b07905b7c8b21e71824db48e23de50a7bc4712db2418e784d13eda09e0d8ad48b4281e217a270b6058fb724610bbee04918def2501839e3a9d81d74276acb6c24032b811cd9642819673442e8c0480bbef534d8271c5fbee0210b7448078a23ebc8a2d0211de0d20191b87e1414bd2e46408702e8d84b19bd557e64e1272b80ea01040baf0be0fae01040ab540372e12117ebd4484b8dc0109472db4a8c93c632a1e78d16000c0000000000000000003000⟩
def t24_41 : Rule := ⟨41, 5, 0, 40, 0x200a2888, 0x0, 15, 0x0, 0xd070c2900006830000000000000000e0b0c16000094300000000000000005050dea0000ab70208070d000070d590603d2000087c000000000000000000000000000000000000000000000000000000000000060903e100004bc01040b0e0000b0eaa0a0ed5000057b000000c000000300⟩
def t24_433 : Rule := ⟨433, 18, 0, 432, 0xa08800a0, 0x0, 25, 0x180000000000001700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016000000000000000000150000000000000000000000000000140000000000000000000000000000000000000000000000000000000000000000000000130000000000000000000000000000000000120000000000001100000000000000100000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000e0d000000000000000000000000000000000000000000000000000000000000000000000c0b0000000000000000000000000000000000000a0000000000000000000000000000000000000000000000000000000000000900000000000000080000000000000700000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000500000000000000000000000000000400000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000100, 0xef2f13f127f69fd84fc4f8fb0f86b164657cbe3d59194e92f04675ccefb84c312efb335d910fd3740ab385d752cea01dc7f011a269dd8fbc3ef277698a44056a09817e7dff7dbd4260a950f2ecb1686317d4c9294e3b8f016fdb78623c143c892de7f94043d58e64f3b82ecf19b257c107788f7555802802555df22ddafa23db1ad01eb407a4e7c8af06dabaf7184e00b124dfaea7909e575fb248d007218ef5d5b60f513e725e02d780b58dbc45f0bb44fbaaa401401aaaef11ee583ea4d98f3741dcf2671abc2029fe7b4913c283c461edbf680f1dc7294932be8c6168d374f0a950642bdbeffbe7e819056a0225196ee4f7c3df1bb9645880fe3b805734aeba1cd502ecbf089baccdf748c321df733ae620f4972989abc7d3ea6268d61f0df1f23f21bf96fe48fc8f4f70000000000c000030000000000⟩
def t24_409 : Rule := ⟨409, 17, 0, 408, 0xa0082880, 0x0, 25, 0x180000000000170000000000000000000000000000000000000000000000160000000000001500000000000000000000140000001312000000000000000000000011000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000e00000000000000000d0000000000000000000000000000000000000000000000000c00000000000000000b0000000000000000000000000000000000000000000000000000000000000000000000000000000a0000000000000000000000000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000007060000000500000000000000000000040000000000000300000000000000000000000000000000000000000000000200000000000100, 0xdcd8208c79f41f6d320827370590f92b9f0782d0f6e86f0650d0d5d2502d2288780587570751fc007aec1f3cf43bad003f4029d02ed7f27bed8fd7b807680022e7d37bf87d2fedc7db88001bc3da2e4de7db71b8a7c3e405907ee70bacd73ae0dbbd0650ef25fb4b21fd7f48e1ef58fb090d82fd38d469172c7f827060fe2fe175f42eb81f5d4bf8bf0412abeedd6796d977bbea841082157ddee9b69e6bb77d54820fd1fd2baf81d742fae87f47f060e41fe34e8962b1cbf41b090df1af78712febf84d2dfa4f70a60bddb075ceb35d0e77e09a027c3e51d8edbe7b2745bc3d80011dbe3b7f4be1fdecbe7440016e01debf1b7de4feb740b9402fc00b5dc2f3cf8375e003f80e0eae1a01e1144b40a4bab0baa60f6176f0b41e0f9d49f09a0ece4104cb6f82f9e31041b3b000c0000000000000000003000⟩
def t24_457 : Rule := ⟨457, 19, 0, 456, 0x80802820, 0x0, 25, 0x180000000000000000000000000000000017000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000160000000000000000000000000000000000000000000000000000000000000000000000000000150014000000000000000000000000000000130000000000121100000000100000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000000000d000000000000000000000000000000000000000000000c0000000000000000000b0000000000000000000000000000000000000000000000000000000000000000000000000a0000000000000000000000000000000000000000000000000000000000000900000000080700000000000600000000000000000000000000000005000400000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000100, 0x4e35eb7d3bfbefec7deb5cb10793dbf2682dd778298fe7c6d0aa45bc6585ad7a52593e51aa0cdc0db9234b3ce1c86e7037307bbd4dbf0ef96fb0fe717eed0bf5bd99e4edeb7b1b667e5fe0e269b9970cd41730d66e698b0d6c2f7e237728ddc8bdf83970a11a040a4e4eb1b1a010a44aab2c4775e7bbbeeedb5dd138e0fd3bfdde4b0eb0e1b77fec7f0bdda97427b7beded81d6a77e07ee56b81b7b7dede42e95bbd0fe37feed870d70d27bbfdcbf071c8bbadb777ddde7aee234d0522508058d8d7272502058855e9c1fbd13bb14eec47ef436b0d196766b0ce82b30e99d964707fa7e66d8ded7b72799bdafd0b77e8e7f0df69f70fdb2bdde0cec0e7613873cd2c49db03b30558a7c9a4a5eb5a1a63da2550b63e7f1941eebb4164fdbc9e08d3ad7be37f7dfdcbed7ac720000000003000000c000000000⟩
def t24_577 : Rule := ⟨577, 24, 0, 576, 0x200020a0, 0x0, 25, 0x18000000000000001700000000000000000000000000001600000000000000000000000000000000000000000000000000000000000000001500000000000014000000000000000000000000000000001300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000000000000000000000000000000000000000001100000000000000001000000000000000000000000000000000000f0e000d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000b0a000000000000000000000000000000000009000000000000000008000000000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000500000000000004000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000002000000000000000100, 0x6ff5eead30dbe70c7abb5ff90f67fb75d6bcff3e975defd9f0f7166ede9ed3c7b6b7b994df03f61cf366f2ff8f99cf349fc0ed6a17353dfd7f7c5cd4a97b0e7ef773c931eb4c63cddfbdb0c3b555033deffb7cc0555ec30bbe63a5f792be86df5ac9bee056965957ef0be0fbd565969500defb5b9f7caa3df6e5efb700bab4f1e40afaafa01b4f1eae5df5fbefddcc693377fbef5f70efaf7dfeecc9633bbf7dfafb07578f2d805f55f50278f2d5da0edf7a76fbc553ef9dadf7b00a969a6abdf07d0f7ea9a696a077d935afb617d49efa5c67dd0c37aaa033edff7bcc0aaadc30dbdfbb3c632d78c93ceef7e70de952b3a3efebfbcace856b703f92cf399f1ff4f66cf386fc0fb299ded6de3cb797b7668ef0f9bf7bae97cff3d6baedfe6f09ffadd5e30e7db0cb577aff600000000000300c00000000000⟩
def t24_601 : Rule := ⟨601, 25, 0, 600, 0xa00a0880, 0x0, 25, 0x1800000017000000000000000000000000000000000000161500000000000000000000000000000000000000000000000000000000000000000014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000130000000012000000000000110000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000d000000000000000000000c0000000000000000000000000000000000000000000b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900000000000000000000000000000000000000000000000000000000000008000000000000070000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050000000000000000000000000000000000000000000000000000000000000000000403000000000000000000000000000000000000020000000100, 0xffc4cfb97fd827fd6ef313ff0f497eff7b8e55b2edffbd61f0596de78bebffffebe2db796504edd27afcffbeff3fad877b105772daf55f7d7df55fa78dd55ffee3bb83757d5dc2eecbbff0bf13fb9fd62ff897f6efc4fe09ebfc1fddfbffef77f43feb60eb75cadd9eb7deb677a35deb0f1bffe6f7d8d727df9bffe4f0d7ffec2bb1ffff4ee83bffd701cfbdeffedf96f7bffb7ef3402cf7edffdef69fb7ff7bdf380ebffdc1772ffff8dd437ffeb0f27ffd9fbe4eb1bef67ffd8f0d7bac5ee6d7bed79bb53aed706d7fc2feef7ffdfbbf83fd7907f23f76fe91ff46bf9dfc8fd0ffdd37743babeaec1ddc77ff0abb1e5faafbebefaaf5b4eeaa8dee1b5fcff7dff3f5e4bb720a69edb47d7ffffd7d1e7b69a0f86bdffb74daa71deff7e92f0ffc8cf76bfe41bfe9df323ff00000c00000000000000300000⟩
def t24_89 : Rule := ⟨89, 11, 0, 88, 0xa0882088, 0x0, 14, 0x0, 0xfc0ff03f0f00f05d0aa0750f00f500000000000000f30690cf0f00f0f30960cf0f00f000000000000000ae0550ba0f00fafc0ff03f0f00f000000000000000ff0ff0ff0900600000000000000000000000000000ff0ff0ff0600900c000030000000⟩
def t24_113 : Rule := ⟨113, 14, 0, 112, 0x208a0028, 0x0, 12, 0x0, 0xf0ff0f0febf0000000000000f07d0f0ffff0f0be0f0ffff0000000000000f0ff0f0fd7f0000000000000f0ff0f07ebd0e0ff0b0eebb5d0ff070dd77af0ff0f0bd7e0000000003c00⟩
def t24_137 : Rule := ⟨137, 17, 0, 136, 0xa0802028, 0x0, 22, 0x0, 0xb0f0f00f0f0e000700d0000000000000000000000000f0d0f00f070f000b00e0000000000000000000000000f0f0f00f0f0f000f00f00000000000000000000000000000000000000000000000f0f0f00f0f0f000f00f0000000000000000000000000f0e0f00f0b0f000700d000000000000000000000000070f0f00f0f0d000b00e000000000000000000000000000000000000000000000000000000000000000000000e0b0f00f0e0b000b00ea0000000000000000000000000000000000000000000000d070f00f0d07000700d500000000000000000300c0⟩
def t24_257 : Rule := ⟨257, 32, 0, 256, 0x800a8, 0x0, 13, 0x0, 0xff0e0ff0ff0b5ff0d0ff0ff07a0000000000000eb0f0ff0ff0f00000000000000ff0f07f0fd0f0ff0f0ff0ff0f00000000000000ff0f0ff0ff0f0ff0f0bf0fe0f00000000000000d70f0ff0ff0f03c00000000000⟩
def t24_233 : Rule := ⟨233, 29, 0, 232, 0x20828, 0x0, 14, 0x0, 0xffff0f00ff00f0ffff0f00ff00f0ffff0f00ff00f0ffff0f00ff00f000000000000000ffff0f00ff00f00000000000000000000000000000ffff0f00d700f5ffff0f00eb00fa0000000000000000000000000000ffff0f00ff00f000000000c30000⟩

def stage24 : List Rule := [t24_32, t24_73, t24_97, t24_17, t24_193, t24_241, t24_313, t24_337, t24_41, t24_433, t24_409, t24_457, t24_577, t24_601, t24_89, t24_113, t24_137, t24_257, t24_233]

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem pass24 : ∀ r ∈ stage24, Rule.Good data 12 2 r := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

def gate24 (us vs : List Nat) (a b : Nat) : Nat :=
  let n := width 2 us vs
  let z := full n
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs (stopMask t24_32)) (rightSide 2 us vs t24_32.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t24_32.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod a 32) 32) (Nat.mod b 32)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_73.mark) (rightSide 2 us vs t24_73.mark)) (Nat.mul n (shortCode t24_73 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_97.mark) (rightSide 2 us vs t24_97.mark)) (Nat.mul n (shortCode t24_97 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_17.mark) (rightSide 2 us vs t24_17.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t24_17.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 17) 2) 17) 10) 10) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 17) 2) 17) 10)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_193.mark) (rightSide 2 us vs t24_193.mark)) (Nat.mul n (shortCode t24_193 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_241.mark) (rightSide 2 us vs t24_241.mark)) (Nat.mul n (shortCode t24_241 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_313.mark) (rightSide 2 us vs t24_313.mark)) (Nat.mul n (shortCode t24_313 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_337.mark) (rightSide 2 us vs t24_337.mark)) (Nat.mul n (shortCode t24_337 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_41.mark) (rightSide 2 us vs t24_41.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t24_41.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 41) 5) 41) 15) 15) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 41) 5) 41) 15)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_433.mark) (rightSide 2 us vs t24_433.mark)) (Nat.mul n (shortCode t24_433 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_409.mark) (rightSide 2 us vs t24_409.mark)) (Nat.mul n (shortCode t24_409 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_457.mark) (rightSide 2 us vs t24_457.mark)) (Nat.mul n (shortCode t24_457 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_577.mark) (rightSide 2 us vs t24_577.mark)) (Nat.mul n (shortCode t24_577 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_601.mark) (rightSide 2 us vs t24_601.mark)) (Nat.mul n (shortCode t24_601 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_89.mark) (rightSide 2 us vs t24_89.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t24_89.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 89) 11) 89) 14) 14) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 89) 11) 89) 14)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_113.mark) (rightSide 2 us vs t24_113.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t24_113.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 113) 14) 113) 12) 12) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 113) 14) 113) 12)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_137.mark) (rightSide 2 us vs t24_137.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t24_137.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 137) 17) 137) 22) 22) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 137) 17) 137) 22)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_257.mark) (rightSide 2 us vs t24_257.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t24_257.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 257) 32) 257) 13) 13) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 257) 32) 257) 13)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_233.mark) (rightSide 2 us vs t24_233.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t24_233.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 233) 29) 233) 14) 14) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 233) 29) 233) 14)))) 16)))
  z

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem numeric24 : Keeps data 12 2 gate24 := by
  have e : gate24 = fun us vs a b => sweep 2 us vs a b (full (width 2 us vs)) stage24 := by rfl
  rw [e]
  intro us vs a b x y f g he hu hv hx hy hc
  exact full_gate evenData (.inl rfl) pass24 he hu hv hx hy hc

def t48_64 : Rule := ⟨64, 1, 2, 33, 0x20082828, 0x0, 64, 0x0, 0x10000000000000000000000000000000200000000000000000000000000000030100000000000000000000000000000c0400000000000000000000000000000000100000000000000000000000000000002000000000000000000000000000030001000000000000000000000000000c000400a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a4000000000000000000000000030000010000000000000000000000000c0000002000000000000000000000000000000010000000000000000000000000000000040000000000000000000000030000000100000000000000000000000c0000000020000000000000000000000000000000100000000000000000000000000000000400000000000000000000030000000001000000000000000000000c0000000000200000000000000000000000000000001000000000000000000000000000000004000000000000000000030000000000010000000000000000000c0000000000002000000000000000000000000000000010000000000000000000000000000000040000000000000000030000000000000100000000000000000c0000000000000020000000000000000000000000000000100000000000000000000000000000000400000000000000030000000000000001000000000000000c0000000000000000200000000000000000000000000000001000000000000000000000000000000004000000000000030000000000000000010000000000000c0000000000000000002000000000000000000000000000000010000000000000000000000000000000040000000000030000000000000000000100000000000c0000000000000000000020000000000000000000000000000000100000000000000000000000000000000400000000030000000000000000000001000000000c0000000000000000000000200000000000000000000000000000001000000000000000000000000000000004000000030000000000000000000000010000000c0000000000000000000000002000000000000000000000000000000010000000000000000000000000000000040000030000000000000000000000000100000c0000000000000000000000000020000000000000000000000000000000100000000000000000000000000000000400030000000000000000000000000001000c0000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000004030000000000000000000000000000010c0000000000000000000000000000002000000000000000000000000000000010000000000000000000000000000000070000000000000000000000000000000d0000000000000000000000000000000020000000000000000000000000000000100000000000000000000000000000030400000000000000000000000000000c0100000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000030004000000000000000000000000000c0001005050505050505050505050505050507050505050505050505050505050505051000000000000000000000000030000040000000000000000000000000c0000001000000000000000000000000000000020000000000000000000000000000000010000000000000000000000030000000400000000000000000000000c0000000010000000000000000000000000000000200000000000000000000000000000000100000000000000000000030000000004000000000000000000000c0000000000100000000000000000000000000000002000000000000000000000000000000001000000000000000000030000000000040000000000000000000c0000000000001000000000000000000000000000000020000000000000000000000000000000010000000000000000030000000000000400000000000000000c0000000000000010000000000000000000000000000000200000000000000000000000000000000100000000000000030000000000000004000000000000000c0000000000000000100000000000000000000000000000002000000000000000000000000000000001000000000000030000000000000000040000000000000c0000000000000000001000000000000000000000000000000020000000000000000000000000000000010000000000030000000000000000000400000000000c0000000000000000000010000000000000000000000000000000200000000000000000000000000000000100000000030000000000000000000004000000000c0000000000000000000000100000000000000000000000000000002000000000000000000000000000000001000000030000000000000000000000040000000c0000000000000000000000001000000000000000000000000000000020000000000000000000000000000000010000030000000000000000000000000400000c0000000000000000000000000010000000000000000000000000000000200000000000000000000000000000000100030000000000000000000000000004000c0000000000000000000000000000100000000000000000000000000000002000000000000000000000000000000001030000000000000000000000000000040c0000000000000000000000000000001000000000000000000000000000000020000000000000000000000000000000030000000000000000000000000000000c00000⟩
def t48_17 : Rule := ⟨17, 1, 0, 16, 0xa08008a8, 0x0, 17, 0x0, 0x241800000000000024001800000000002400001800000000240000001800000024000000001800002400000000001800240000000000001804000000000000001a800000000000000251800000000000024001800000000002400001800000000240000001800000024000000001800002400000000001800240000000000001824000000000000003c00000000⟩
def t48_97 : Rule := ⟨97, 2, 0, 96, 0x208a20a0, 0x0, 49, 0x302f2e2d002c002b2a00292800000027002600000025002423002200000021201f001e1d0000000000001c1b00001a191817000016150000000000001413001211100000000f000e0d000c0000000b000a00000009080007060005000403020100, 0x800040040000800000000000000200001001000200000000008010000000080004000000100020000000040200000000000000200000001010200000080404000000080000000000006000000004000000000082000000000010000000090000800000100000000004000080020000100000000004000002008000000000000000100012008400040000000000000002000000100020004002000000000000000080010008000400000010000000400080008000000000000200020001000000040020400040000000000002000000008000000000000100010800000000200340000000000000000000000001c00800000000000000000500020000000000000000000080005000000000a20000000020004000100000000000040001000800000000800002002000000000000400014000100000000000080080000000000080042000010000000000000040000810020000000000000000000000000040848002120100000000000000000000000004000000000001000282800040000000000010000000881000000000010000000000000000000040000000000422000002108000100000000000000000000000040002048000000010000000000021000800000000200048000000000004000000000004000200000800001400002000008000100000000002400000000000800000040000100000020000000000018000000010000000020000021000048000008000000004000000000084000000008400000000000000001200000000120000000080000000010080001000000004000200400000000200000004000000002004000200000000800010080000000010000000048000000004800000000000000002100000000210000000000200000000100000120000840000040000000080000000180000000000040000008000020000001000000000002400000000008000100000400002800001000004000200000000000200000000000120004000000001000840000000000080000000120400020000000000000000000000008000108400000442000000000020000000000000000000080000000000811000000080000000000020001414000800000000000200000000000000000000000008048400121020000000000000000000000000040081000020000000000000080000420010000000000010010000000000008000280002000000000000400400001000000001000800020000000000008000200040000000040000000000a0001000000000000000000004000a00000000050000000100380000000000000000000000002c004000000001080008000000000000100000000400000000000020002040020000000800040004000000000000100010002000000080000002000100080010000000000000000400200040008000000400000000000000020002100480008000000000000000100400000200000000008000040010000200000000008000001000090000000080000000000410000000000200000000600000000000010000000202010000004080800000004000000000000004020000000040008000000200010000000080100000000004000800800004000000000000001000020020001000000000000000c00000000000000000000000000300000000000⟩
def t48_193 : Rule := ⟨193, 4, 0, 192, 0x200a2820, 0x0, 49, 0x30002f2e00002d002c00002b0000002a0000000029000000000028270000000000000026000000000000250000240023222100000000200000001f00001e1d1c000000000000000000000000000000001b00001a19000000000000000000000000000000000000000000001817000016000000000000000000000000000000001514130000120000001100000000100f0e000d00000c0000000000000b000000000000000a09000000000008000000000700000006000005000400000302000100, 0x6000000009000802000010014004000080200060000000090008008000000204000081011440420000108000000200200008000000803c0401000000000000000040103c020000002000000110020200900004080000002010000600808004400000000102200000402042000040010000810801000008804000008014000000000804000281004280001020000000001402000000400028c00804400000000000000110200328000100000000000002081800800100004100004002002420800000000000840044000020000840020000800120000800001100120009000008006000020100100000000400408000090020000060005400a8000000200004000000001000080000002a001500000a000010000000000000a4001a000000000000040000a005040020084000000000a0050000500a000000000120080010080290080000000400000401004010000010000000200680200200480004400200100800000000200400800110002100800401000280000000000201408201408000000000028000401000002220010000100101000820004040040000400888000000000400080000000180002114480002400000002000100000000200012000c0040000804001020000100300084000800000800000001200080100180014002400402000840000000200110804000000020100880000000022004080000000102044000000800400c30020400000000000010800c3001002000000010021000002010001200008200008400040800000480040011000002000000088101008002004042200000008000004402200000100000004420200400100808110000000400000880020012000001020002100004100004800080400000840080000000400800c30010800000000000020400c300200100000022040800000001020044000000001100804000000020108800400000002100040200240028001800801000480000000100000100021000c00800004080020100002003000480004000000008000400000002400012288400018000000010002000000000111002000020020200041000808008000080044400000802000140000000000102804102804000000000014000802001008400088001002004000000001008004002200012004004016004000000080000080200802000002000000010094010080010048000000000500a0000a0050000000002100400200005000020000000000000580025000000000000080000500a00a800540000001000080000000020000400000015002a0006000004009000010200200000000800804000060010000090004800880000100004800100004002100004000022002100000000000104240040020000820000800100181040000000000000800014c0040880000000000000022010031400020000004028000000000408000142008140002010000000002801000002011000008010810000800200004204020000044080000000022001010060000804000000102000090040400880000004000000403c0802000000000000000080203c0100000010000400400000010800004202288081000020400000010010009000000006000401000020028008000040100090000000060000000000003000000000000000000000000c000000000000⟩
def t48_241 : Rule := ⟨241, 5, 0, 240, 0x808a2880, 0x0, 49, 0x302f002e0000002d00002c0000002b2a00002900002800000000000000270026000000000025000000000024000000000000000000000000000000230000222120000000000000000000001f00000000000000000000001e1d0000000000000000000000000000000000000000001c001b001a00000000191800000000170016001500000000000000000000000000000000000000000014130000000000000000000000120000000000000000000011100f00000e0000000000000000000000000000000d00000000000c00000000000b000a000000000000000900000800000706000000050000040000000300020100, 0x110000802802040804001000040010201080280200004400800000ca48040004000001000040000010001021a300000208008001000800200081005014050042000800200040020020001040020204a0400000102008040000010a1080800104000000401680008000200400090060001008000200029401000000008410110000000888000000002220000000440412000000580680000002000042040000001081000080000002902500130210000040000083200000000008c200000100000480c400400080000002200044014828214011000880000002000100210208000200004000041000000410000100008000208048010100004000044888000002828000002221100001000040400404100000000030002380800202c8000c00000000041010020030020204004800004001004001000021001080800c0080002000002040400290400006900001068001010800000800040040000041a100000008a0000a200000004a4100000100100400200000100200031380000002c4c00080040000080010010000001001009004200220820880081006004004000000400010014a4000000a2000000410000008a0000001a14004000408041224002040800000000000000002010800188410201000000100040a400a0000000000000000a001a01000400000a000800408801001120000480021000084400402201002000088c000004000003020004001400100080c000001000003220000290001021800000001090060400000002480400068000000800000201006001400080960200014009004080000020000040000010200900280004069010002800600804000001000000160002012400000002060090800000001840800094000044c000008000003010008002800200040c000002000003110000400804402002210000840012000048800801102001000000000200080580050000000000000000500250200080000058040821180010804000000000000000010204002448201020002002858000000510000008200000045000000252800800020000002002006008100110410440042009008008000000800800100000200100032340000001c8c0004008000004002008008000008252000000045000051000000085820000020020001000001080800160800009600002094002020400000400010030010108008400008002008002000012002040400c00400808200000000030001340400101c4000c000000000820200202000080000884440000014140000011122000020000808012010400010000800008200000082000020000400010408400800040000001100088028414128022000440000001000200230120000080000043100000000004c100000200000840c800a40940000001000081080000002042000040000001601a00000048202200000004440000000011100000008808210000000080294000400010080006009000200400010001680200000020800101085080000020100408000002052040400208000400400200040010004200a0280a0081000400100080010010400000c58408000800000200008000002000201253000001002200004014010804080020000800201020401401000088000000000000000000000300000000c00000000000000000000⟩
def t48_337 : Rule := ⟨337, 7, 0, 336, 0xa08a0820, 0x0, 49, 0x30000000000000000000000000000000000000000000000000000000002f000000000000002e002d000000000000000000000000002c000000002b00000000002a00000000000029000000000000000000000000280000000000000000000027000000000000000026000000000025000000000024000000000000000000002322000000210000000020001f00000000001e001d000000001c00001b0000000000001a00190000000000001800170000000000001600001500000000140013000000000012001100000000100000000f0e000000000000000000000d00000000000c00000000000b00000000000000000a000000000000000000000900000000000000000000000008000000000000070000000000060000000005000000000000000000000000000400030000000000000002000000000000000000000000000000000000000000000000000000000100, 0x2400010188000002306030140c090c80000022404000180020c0104800040812200100c0030040088420100021040308045084012a020050800020000000080002050080a8401205100010400284020000041848200821241000008012800104000084421000240080102801000000402804020018000481120000008080010000020c69044001106930800000400202000008480010646040000842000200800081200001091904002120012200690000110810020003c0008004204400006900884008031004004300180200408028020100802400c1001004c020100428604240488000009000000600000221018109281004010204000a40201d0000000b00e0000000740801a00010804004020040002040024820840410120821800108000100801000000000804040010a01803e14bc0240a0400101020000000001c01008818000120480000c30000210840002422004034000800000011d08890000850082005200006220744000000200021082010002020401400012840001401080800040820480022000018200430000021031414c04800000c1008240000880a0042540000104080080a004100a0200201040000158100a00008162000028104219010000004064810428000089420000682109024000101080004008200100020404000180604829000048000090100c003842000000812c003004060000210000a00104001004a000a00000000000000a000a10040010400aa0502042000b070088000000140000002200d0e000810805008000000a20048512440100800200401184521008a000000204000000510084a21880200400100802248a120045000000100a0108100070b0044000000280000001100e0d00042040a00500208002008500050000000000000050005200800208005500084000060200c003481000000421c0030080900001200009412060180002020400080041002000108080002409084160000429100001420812602000000809842081400004681000050081a800002080400405008200501001020800002a42005011000024100830000012032828c08400000c200418000044001204102000101080280002148000280204040008041084000400000022e044600004a004100a100009110b8800000010002c02004424000210840000c30000120480001811008038000000000408080020502403d287c0180508002020100000000080100800010800184104808202104124002040002004020020108000580102e0000000700d0000000b80402500020408020081490818084400000600000090000011202420614200804032008008300240100804014010200401800c2002008c010021100960000220420010003c000400810880000960044800484002098908000048100010040004210000206260800121000004040020000010c9608800220963040000080010100000048812000180040201402000000801408010024000842210000208001480100000824841004121820000040214002080008a04802150100a04000100000000400010a00405480210a2010c0208400080421100200c0030080044810200012080304001800020244000001309030280c060c40000011808000240000000000000000000000030000c0000000000000000000000⟩
def t48_433 : Rule := ⟨433, 9, 0, 432, 0xa08800a0, 0x0, 49, 0x300000000000002f0000000000000000000000002e00000000000000000000000000000000000000000000002d00000000000000002c0000000000000000002b00000000000000002a000000290028000000000000000000000027000000000000000000000000000000000000000000000026000000000000000000000000000000000025000000002400230000000000000022000021000000000000000000000000002000001f0000001e0000000000001d0000001c00000000000000000000001b00001a19000000000000000000000000000000000000000000000000000000000000000000001817000016000000000000000000000015000000140000000000001300000012000011000000000000000000000000001000000f000000000000000e000d000000000c00000000000000000000000000000000000b00000000000000000000000000000000000000000000000a00000000000000000000000900080000000700000000000000000600000000000000000005000000000000000004000000000000000000000000000000000000000000000003000000000000000000000000020000000000000100, 0x224020490059108240020018240080018204650061080188020440a143002000410ac000000003a041000800c14a0110804424520000010020800a00a55a00a00208004000008518110044040000408014020a408a96a201a080140201000010110020c404083040004000182cc2833824000100010c201013080032040010281040063028109604280c900104280400108c00480000080800205c28580110044025283508002020000021094001810046000900008268002982000060009100424001600a00a0004100a0000a010110044040a0000a0041000a00a0a000402148000510285a0a000000a0a5280450002148010000c0004106004400020a0a49000061a0a0800011009041000309281080000498009940200114400801660026100002042860800000203c0101840024c4c2831318001240403c0800000200008040008008912820050955605008284620020001020000102440c9000018060122c20000838840902400006301180402400005002294269902010000004080669816880050000180481206200109010992400002800001866040604008908421000000a103c34028020401c014034010802801c3c04a000000030380c0030020224400010410400011880800c00302c0c002534121180324020000002082080000008018c0244841c5800000210203405c580800200820080020253501c0804800000000158868090402005820000000082500801060292254000080335081800859000000000820000000006520024205cc02010c9290000082c0028411010040441280038200000686304020c6160000041c001482202008088214003410000094930804033a0424004a6000000000410000000009a1001810acc0100002a449406080100a410000000041a004020901611a80000000012010380aca404001004100400101a3a02c04084000001a38212240318010000001041040000004024c0188482ca40030340c0030010118800020820800022440400c00301c0c00000005203c38014010802c028038020401402c3c0850000008421091002060206618000014000024990809080046048120180000a0011681966010200000080409964294400a0000240201880c6000024090211c100004344806018000093022408000040800040046214100a06aa90a004148910010002010000400000103c0202480018c8c1432324002180803c0400000106142040000864006680100228800402990019200001081490c000820900880001050586000092505040002200608200030000801284000a2014a505000000505a1408a00012840200000500500082005000050202200880805000050082000500505680024200890006000041940016410000900062008180029084000004040010ac14a4022008801a143a040010100000120031080020142080093014206908140c600208140800204c0010c808043080008000241cc1433418000200020c10202304008808000080402801058045695102504028010200002022008818a100000200104005005aa500500104008000004a242201088052830010008205c0000000035082000400c2850220401180108600a62041800100241800400241089a00920402440000000003000000000000000000000000000000c000000000⟩
def t48_577 : Rule := ⟨577, 12, 0, 576, 0x200020a0, 0x0, 49, 0x30002f000000002e2d0000000000000000002c000000002b00002a00000000000000000000000000000000000000000000000000000000002900000000280027260000000000252400000000000000002300000000000000000000000000000000000000000000000000000000000000000000000000000022000000000000000000000000000000000000000000000000000000000000210000000000000000000000000000000000002000000000000000000000000000001f00000000001e00001d00000000000000000000000000000000001c1b001a00000000000000000000000000000000000000000000000000001900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000017001615000000000000000000000000000000000014000013000000000012000000000000000000000000000011000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000e00000000000000000d0c00000000000b0a00090000000008000000000000000000000000000000000000000000000000000000000007000006000000000500000000000000000004030000000002000100, 0x2a81850401265460430008002000c109159840105242a80040704a0824202250011608a00a2094400588081820a10d010c7000a00860609400601c440011340900160909200a000d308000180a028c5072041c0024180034108d053280a02400020120108c08412884446280c0690302891112284120320408408cc88000a9101601480cd000000730214094046a0002233203000a000c00049cc5600c30000c3009533610003000a000c0080c000e2109210150420c996630810540486048b0003020024808ca401320000344002555580011c00008c401a320218002642901100220301a00da4001a700a40c0880044068198001408110050802024544824a00a18211518080205004420140406a4009440055204822098002608821085500116001a9010640381240443081888240046910018222420c1101842c019034908691000386410230c20000830c804192c0004692061c0232720a0054412000024024aa1801800008411500a08d8c80600421a100208100e01502169480540b004208004a4810090000022335132800e60c0000960000309b0028c45cc8800000216268602c2884000100c10000430040001228380929894805101400220244541a08024200818020a41511808800140450061a8a04008420230007044c3110d000c808120010a2a490000a00ba00b400a000a401010040401a000a001e00ae00a0050820a05a4c29044401220003c000884011106831a50a082008c24000932c8202100421060090481004808238c60001832000026009300060c6900a05069050a0069309000c60098000000019006300090c960050a0960a050096306000c9006400004c18000631c4101200812090060842008404134c900024310041050a58c16088802110003c0004480222094325a050410000500750078005000580202008080250005002d005d00500a0925450800481013000b088c3220e000c4042100205158600a202800110188a82504018100424010582a224044002808a0129194901c1448000200c200008300800021143406164684000001133a231400d90c000069000030670014c8acc44000009008125200104200d02a01296840a80700810400858420060131b10500a8821000018018552402400004822a00504e4c4038604962000349820130c10000430c408261c0008961092c0980342180883042444180089620024111810c2202481c0260809580068800aa10841106400190441204aa002290025602028042200a0401018a88418500524122a2404010a00881028001981602200110302500e580025b00580c04400880942640018404c5802310000388001aaaa40022c00004c80253101240040c000d12061202a0810c669930420a8084908470003010030005000c00086cca900c30000c3006a339200030005000c04cc4400056202902840ce000000b301280680895000113310210204c04821448889140c09603014622211482103108048040002405014ca0b1082c0018240038204e0a3140501800010cb000500490906800902c8800223806002906061005000e3080b08504181011a002290450051068800a44042410520e020015424a080219a890830004001000c2062a648020a1815400000000000000000000003000000c000000000000000000000⟩
def t48_673 : Rule := ⟨673, 14, 0, 672, 0x800a0820, 0x0, 49, 0x302f002e0000002d000000000000002c000000002b000000000000002a00002900000000000000000028000000000000000000000000000000270000000000260000000000000000000000000000000000000025000000000000000000000000000000000000000000000000000000000000002400000000000000000000002300000000000000000000000000000000000000000000000000000000000000002200210000000020000000000000000000000000000000000000000000000000000000000000000000000000000000001f000000000000000000000000000000000000000000001e000000000000000000000000000000000000000000001d1c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b0000001a00000000000000000019180000000000000000001700000016000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015140000000000000000000000000000000000000000000013000000000000000000000000000000000000000000001200000000000000000000000000000000000000000000000000000000000000000000000000000000110000000010000f00000000000000000000000000000000000000000000000000000000000000000e00000000000000000000000d000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000b00000000000a00000000000000000000000000000009000000000000000000080000070000000000000006000000000500000000000000040000000300020100, 0x62c8206b0564020420506aa9050810801950e90823890000140c0026422924118843881422c1224418688198003014006215088088a42254000a05614950a00015881a2202205489040301259a18a40280090cf0000f306002801a24a65840c010aa010a000a10110a0004005aa5001000a04404a000a040aa58084c880801212484c4c184001243131218484020223120204083080f06302940e84129000068412b01680c90f020c2010040900f1853a1290ac4008200820013a0684ac524f0060100668c080864592204904e01182440b10610886519202032990d281c063203141c024a03180024c0a1803414c08c9034287004c81155350220202220a0a41a0a08880808805c554423100342c040c91400888f7004009600100df222001463010381c0694211414240681282010022880040828429018141448169024401494410886280103822c3882c04028922041161401180023402290a4814607160004aa100094d091421a068801c8004128c8002008480080105e5be5b5040200212008002328410010002ec944f807800415202808541002d02f1163b800040028000a8a024741100610474001d104900441d180a2a000280480902222c4000612196031414c096484900013888806021002c02a10e00015001061d808202749040054000b04a803800350a014005c20803320b60228809e08cc02083500140a05c0083f08981100040e47580042810025d1b01000442620fc2006860320418c044230210420c30810480c8110324108c09290c110c00080294acd402844a00a11280173a16802000304430c220c000401685ce8014885005221402b35294010003088309490310824c088130120810c30420840c4220318204c06160043f04642200080d8ba4008142001ae2702000881910fc1003a0502800ac10403310790114406d04cc01043a0028050ac001c01520d0002a002092e404101b860800a80007085403400840601111c8000921269032828c069848600023444409012014000545018b822009208b8002e208600882e240515000140020001dc688f40b40082a101404a82001e01f2293740008008214c400100484004020ada7da7a0801001210040013148200138011605842890b29000855200068e0628125094402c40018802868820449140203411c3441c080146110822928022409681228281809421410200114400804148160242828842960381c080c62800444fb008006900200ef111002893020342c008c422aa3a0110101110505825050444040440acaa8813200e142c093103282c018503240018c052403828c04c603814b0994c040498a61108608d02241880720920449a26101031660080600f24a3521605c8004100410023509485ca18f00902008043040f09301680d48216000094821702940c60f010c10204048c440402121848c8c248002183232124848010113210105502050005202205000800a55a0020005088085000508055a803021a6524580140060cf0000f30900140251859a480c020912a0440445811a800050a9286a050002a4425110110a84600280c0019811618224483442811c2118824944264003028000091c410970a98010810a095560a04204026a0d60413460000000300000000000000000000000000000000000000c00000⟩
def t48_769 : Rule := ⟨769, 16, 0, 768, 0x20802880, 0x0, 49, 0x30002f00000000002e0000000000000000002d000000000000002c0000000000000000000000002b000000000000000000000000000000002a0000000029000000000000000000000000000000000000280000000000000000000000000000000000000000000000000000000000000000000000000000270000000000000000000000000000002600000000000000000000000000000000000000000000000000000025000000000000240023000000000000000000000000220000000000000000000000000000000000000000000000002100000000000000000000000000000000000000000000000000000000000000200000000000001f00000000001e00000000000000000000000000000000000000001d0000000000000000000000000000000000000000000000000000000000000000001c00001b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a1900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000181700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016000015000000000000000000000000000000000000000000000000000000000000000000140000000000000000000000000000000000000000130000000000120000000000001100000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000f0000000000000000000000000e000d0000000000000c0000000000000000000000000000000000000000000000000000000b0000000000000000000000000000000a000000000000000000000000000000000000000000000000000000000000000000000000000009000000000000000000000000000000000000080000000007000000000000000000000000000000000600000000000000000000000005000000000000000400000000000000000003000000000002000100, 0x4084400847b208c136890000629c43208ed12001120100001131093012a005958a8868822922a256500a840c604c44002101524000048b8b0481cd8142734210e2e21000018540480051607132a004c324c84080eb02012318c3100a8c4d094500813012038510e0263488c403c013221c980b0452c0840c420204741032933441a4082920820868201a411cc68c041d1080292100688d42464600c9104aa104630091918172290048680050555805582025000222580025888000580825502555050a000484836019b28860591ad007a46509228e6409c21210000810c39b306808010dc9410600904163704020290ce6c304202400152818820ac45b003051450c00e513a082242854001807c2005449040248803c09b2008e603c0221801061150083d0d082e220d80404a089484011440121620a101027088b8207040da026440c226c08124121964841842039883011980a70100385412381a8ca10c82045200851082304a32a42c84152c0089d46c60802800010e1c0152854034b040002802093917620a30252006b3088a00801c4741d1340200a220ce9008580ca0182a20000ad5918e804300996600c102b24657a00008a82405c8888a4390a2441026000355c0009804118a06c1a2222350681284949200820a15068a1554a29054a082008616128429088a0a91411592120a0081007d004200a08486544146a0a22096b82403c00d0431200c0661499030084c107003c0182e96008800028b63411437951060eb090456dc1441c9e280002200081e58c000101904293371e82b4dcc68106404000325b4200042da4c0002026081633b2d4178ecc9420980800031a781000440001479382283b6a2090d70608a9ec2882c6d14000110069741803c00e0832100c0992866030048c20b003c0241d6904450562822a612105004200be008100504849a8828950511094214868610041052a09452aa85160a850410049292148160ac444458360518820190003aac0006408224509c2511113a02415100005ea624d408300669900c2017189ab500004541805301a100973044500402c8b82e23801005110cd6004a40c5046e89c90401400020d2c02a14a8038708000140106362b910034a82134254c520c4108a1004a2041308531581c482a1c0080e5019880c119c042182126984824810364430226405b020e041d110e408085046848022880212910520201b0447410b0bc100a886080184403c0671004d903c01124020922a0043e018002a14244105c8a70030a28a0c00da2350411814a800240420c367309404020ec6820900608293b08010160cd9c30810000848439026714490a625e00b589a06114d9806c121200000a0aaa40aa4101a000111a4001a444000a4041aa01aaa0a05161200944e81898900c6208552089300626242b1160084940108b82031633882580416104104941025822cc94c082e2040423021034a20d0193844c803c023112c640708a1c0480c8100a290b2315008c318c48040d701021324c320054c8e068a001202a180000847470842ce4281b38120d1d12000024a8084002232063021500a6a45449441161151a9a005480c908c880000804880048b7104c239460000916c83104de2100221020000000000c00000000000000000000000000000000300000000⟩
def t48_1009 : Rule := ⟨1009, 21, 0, 1008, 0x808a2800, 0x0, 49, 0x3000000000000000000000002f00000000002e00000000000000000000000000000000000000000000002d0000000000000000000000000000000000002c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b00000000000000002a29000000000000000028000000272600000000000000250000000000000000000024230000000000000000000000000000000000000000000000000000000000000000000000000000000000002200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000210000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000001f0000000000000000000000001e1d0000000000000000000000001c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b0000000000000000000000000000000000001a000000000000000019000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001800000000000000001700000000000000000000000000000000000016000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001500000000000000000000000014130000000000000000000000001200000000000000001100000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0d000000000000000000000c000000000000000b0a000000090000000000000000080700000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050000000000000000000000000000000000000400000000000000000000000000000000000000000000000300000000000200000000000000000000000100, 0x22c522424088353510a0ca2418a30a045c5c2201818853880204032028245191ba1451b2d78e4514ae4645182808c01080540ad46c8f950888a9cb41428141e36a222056f23917a0150c034430830b9c48b08641cc3c3341920e2136e0c20c11c0302ad40692c96001310fb9522418856ef04c400963869017a80224a66a292011156a10140514501404a954440868a99a188040609303861fcff20e073891462cd0b08ff3f492c0c609010225122a0caa51c04055a54a82a15a55010345aa30a8845880411a591528520a1a0a60a552855a09a0a4a085285465a441002f09263196007d02f067068290d90f807d00964c9860f800149b6083c6901846001b99928666e40091240693c209e61401cc908fc200908d0f1361fe96bf49c4f072060083f2063340a805085800802005505505a00a505505500802002520502a5c91488f53e1100aa56812d83c2784295aa0044bc5f2214630a811acf08d4d03909865e72418db592606c071720f3a442a0cb1b86243060c309e1e4646149191b4b60c3090c1892e4e3083300300020fcc970c24f27d7d8f1830d633f08000c00cc200891f87c3f0806185014ab0000ea1405249020fc3d2f462003456b00c608ac1672868533c3cc52928d943a209300e951c00cb498e306b6c8c444194c0be031641113239e90cb261e3005848c4ac3e980276f3c40100004013cf9d8026bc3a13212503b852014c09fcde42ba5809416025ae81b73f603140852ec022452c93c6973126e0a0099556600a0b984cd693c638518804d2a488121290a48d05b04c28310e50721a068484221a87108e15844212160584e0a708c14320da0b12509484811254b20118a1c63c96b3219d050066aa9900507648ce963c934a2440374a1028c06fced8175a40682901a5d427b3f9032804a1dc0a484c85c3d6401b9f3c80200008023cf6e40197c3523121a00c7864d30979c4c888268c07d032982223136d60c7192d30038a9700c9045c29b1494a33c3cca1614e6835106300d6a2c00462f4bc3f040924a028570000d5280a186010fc3e1f8910043300300010fcc6b0c18f1bebe4f2430e933f04000c00cc10c72749183090c306d2d898928626278790c3060c2461d8d3054225cf04e8e0360649adb1824e7a61909c0b2b10f3588150c62844fa3d220055a9421e43c1b4816a5500887caf1128930540a04a40040100aa0aa0a5005a0aa0aa00401001a10a015a2cc604fc100604e0f2392fd697f86c8f0b1090043f109338028679043c9602489002766614999d80062180963c106d928001f0619326900be01f09b094160e60f40be00698c6490f4008225a62a14a1052505905aa14aa5065058504a14a89a5882011a21150c55a2c080aa5a854152a5aa02038a55305448a44080906303492fcff10d0b3462891ce0704ff3f861c0c90602011859951610222a9520280a28a0280856a88804945665244015e80961c69002320f76a118244a9df08c80069349602b540c03883043076c84704982cc3c3382610d1239d0c10c22c030a805e89c4f6a044456c782814282d3951110a9f1362b502a010803101418a2627528a271eb4d8a285d898a241404c0204011ca118180443a3a2050c51824530508acac11024244a3440000000000000c000000000000000000000030000000000000⟩
def t48_113 : Rule := ⟨113, 7, 0, 112, 0x208a0028, 0x0, 17, 0x10000000000000000000000000000f00000e000000000000000000000000000000000d000000000c000b000a000000090000000000000000000000000000000008000000070006000500000000040000000000000000000000000000000003000002000000000000000000000000000100, 0x6cd3182824c7390062321d0690748c8905ab181782d424ea50d28d8c04103272870a811443bec11442a08d85498822615272010e0a10be04a0b04a2614b1b00e4e14980192872700d8d2864020d05207d085070854e4a86441192a1b1054228837dc2288150e14e4c082031b14b0a57242b41e818d5a091312e0960b84c46009ce3241418cb3600000000300c0000000⟩
def t48_1153 : Rule := ⟨1153, 24, 0, 1152, 0x800a00a0, 0x0, 49, 0x30000000000000000000000000000000002f000000000000000000000000000000000000000000000000000000000000000000002e000000000000000000002d00002c000000000000002b00000000000000000000002a00000000290000000000000000000000000000000000000000000000000000000000002800000000000000000000000000000000270000000000000000000000000000002600000000000000000000000000250000000000000000000000000000000000240000000000000000230022000000000000000000000000000021000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e00000000001d000000000000000000000000001c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b1a0000000000000000000000001900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018000000000000000000000000171600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000150000000000000000000000000014000000000013000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000f000e00000000000000000d00000000000000000000000000000000000c000000000000000000000000000b0000000000000000000000000000000a0000000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000080000000007000000000000000000000006000000000000000500000400000000000000000000030000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000100, 0x6b90036c50e7caa07062d70be0d7890d0aa3db0539c006e90def06343236c122897505240018505d6288439c8c1c90fb709f60991da40cf8a742192e53c5b86481da2f301a746609f6000014a0a40011511aa0fbaaaaaaef0aa44544001a0a14000506929c43810469255a62221aa48889a558691042c13686900559ca0f28f82633c7e4041b3ce4101bd3cc982f28f0a3655062102f665f70504cec64086eb920193b31050df599f804890a5bc5460b0031c82045f9ad007a6f5108234c00e09153e5a034c2883d69cc4232e16484496112194b8c8133697c22831c005201ff09f54c128e00cc8a00a23300b284315f60ff408500e6000870a368aa4c6f02455d755180f931aa29ca0d20009b07aa12405a2811ca92cd05152854507386a34428a50184aad0a1f166312ac182188545295695685152248243a84c994f4a0c483950a41ca412c0163c2855283c9403841a341a056c2130c4c14528542c148826af6aac3aa9fa982214381528514313008713aa448a98a815870594551650d2542a26a211aac4d200792c37e0ee6480436a5024700d1805a9c10219bb0bdc386d0074ccea210fa3168c0dcf920086f3703294caf048ab331d0063106263600b26c73b641467d91419ecd398e009c98904c90409f402f2a4035f00a20916d794608a00f5c01a8f801f6010b34d42098a234a634f19090be06064f1c9a1c8a2608171ce074ec418c283194c9292198696926486863164c2832413b1d0023c1d6b2c3338c27466060eb090991d832ccc38e9743c800d05cc5e090b463a3007bd9e00b67ed00cac91e060b5335070e0accad06078935300b7e6d0079bde00c5c62d0907a33a0b0013c2e971c3334c1b899090d7060662e431ccc34d6b83c400b8dc824c143268c6161264969619849493298c143182372e0738e8106451385938f260607d09098f2c652c4519042b2cd0806f801f15803af00510629eb68904500fac0254f402f902093209193900719cb3798289be62826dce364d006c64608c600b8ccd5120f53294c0ecf610049f3b03168c5f08457332e00b61c3bd0dd98408395a018b00e240a56c201267707ec349e004b2355884564542a4b0a68aa29a0e1a81519512255c8e100c8c28a14a81c2844195f955c3556f5641128342a14a283230c8436a0582c5821c0293c14aa143c6803482538250a9c123052f2993215c241244a8a16a96a94a2a1184183548c668f850b552180a51422c561ce0a2a14a8a0b3495388145a024855e0d90004b05394558c9f018aaebaa240f6325516c50e10006700a102ff06fa8c214d00cc4500513300714832af90ff804a0038c1443e96cc8131d2984886922126874c423396bc11432c05a7ca89070032c4108af65e00b59fa204138c00d062a3da5091201f99afb0a08cdc98049d76102637320a0efa66f408460aa6c50f14f41933cbd808273cd82027e3cc641f14f0539aa009616c834208961aa59111255844465aa4962081c239496000002850580022a22550f7555555df05588a8800250528000a6f90662e580cf45b81261da3ca749842e51f3025b89906f90edf09383139c21146ba0a180024a0ae9144836c4c2c60f7b09760039ca0dbc550b091eb07d0eb460e0553e70a36c009d6000030000000000000000000000000000000000000000c0000⟩
def t48_1201 : Rule := ⟨1201, 25, 0, 1200, 0xa0822800, 0x0, 49, 0x3000000000002f00000000000000000000000000000000000000000000000000000000000000000000000000000000002e000000000000000000000000000000000000000000000000000000000000000000000000000000002d000000000000000000000000002c00000000002b000000000000000000000000000000000000000000000000000000000000002a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029000000000000000000000000000000000000000000000000000000000000000000000000000000002800000000270000000000000000000000000000000000000000000000000000000000000000000000000000260000000000000000000000000000250000000000000000000000000000000000000000000000000000000000000000000000240000000000000000000000002300220000000000000000000000000000000000000000000000000000000021000000000000200000000000000000000000000000000000000000000000000000000000000000000000001f00000000000000000000000000000000000000000000000000000000000000000000000000000000001e000000000000000000000000000000000000000000000000001d00000000000000000000000000000000000000000000000000000000000000000000001c000000000000000000000000000000000000000000000000000000000000000000001b1a000000000000000000000000000019000000000000000000000000000000000000000000000000000000001800000000000000000000000000001716000000000000000000000000000000000000000000000000000000000000000000001500000000000000000000000000000000000000000000000000000000000000000000001400000000000000000000000000000000000000000000000000130000000000000000000000000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000000000000000000000000000000000000000000000001100000000000010000000000000000000000000000000000000000000000000000000000f000e0000000000000000000000000d00000000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000b00000000000000000000000000000000000000000000000000000000000000000000000000000a00000000090000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000060000000000050000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000100, 0xd4b4954a11a402b6b805e6ec3b9b502e9e801a44a1561e17049c10a272b7a6d6201c9835d75c263408979ade8d8a043610b50283d416ba262309a605714d509a60c898ae9417c2805e048205ec39aab4eb5017297d7d7d68d405eb1eaa6c3b508210901c4ad4247ca1c4bb3c180410243cee134a3d1817a134060c3a73db6dac3005282077019640dd0828500c3a79e7cdac3042d5db04ce0a6299394e1b4001e4b16c6689a0b310e7578103e4a4640e940384e464ac1e14b43a191b12c016b0191a1bc082892d5723638d750068422c388129005d72c9c8d578628208b634379ab02b0344a057d81427d50a11c0e80ea6dc1c9e203eb3e5046046d10ab02956b69e95680ea0479109105bcebc0433b5a30a26b145e7121b10be04e484db514e98a0ca5ecc100624306a1bd8477bb0a45c2968351a0eedd127e4a90c189002d678021d084e0e6780381d96742c02d9b0b12074802d9780b62b5c94ea0ce7034c49452288516131c0db30ab1635e89e062ac4297c437b6a032dd05428150778c0a9edc13d6813a890b000b1a404bebe4a0ab0000140000ea0a1bebe101a4e000ea1898b296030801523d1dae5005ba747c854020c0968e26240053ea0446022304db893da1144a7c62e710c8809110abc500c9625e731c984a9d0da27801402d8a7076a12634cdb58963071098e854ecbc14003de931aa4c6b7c00143e3b152b2604d06ace10b82d6858cc0731a054150a4cd0332529782e04b3a907ced084721b02d240c808cd96732023018780e48d1207b3d05d8e4908586b99228088349d761c22028866e9252061b2750ae4d8604a49766114044386eb92c11014499d61a109271ba0bcde048b12701e180c404ce69b31013024b40d84e210b73e095cd20741e94a4cc0b3250a82a058ce0331a16b41d0873560b2064d4a8dc7c28003ed632558c97bc00283d372a171908e0c691adb32c64856e0e51b402801e45b0b9521938ce7a469300a3d50889011308e7463e522885bc91db20c440622057ca0024647169030402a13e2e5da00a75b8bc4a8010c0694d1918070007258087d7d850570000280000d50527d7d20258d000d5915c816bc83b795031ee0a8142a0bb4c056dec23e942354607917ac68d50cdb038c868a1144a29232c0e73057293ad46d01e9b4012e048d0d9b40342e69b81c01e6707210b8401e6b400918309527e48bb77058ac16943a250ddee21bd8560c246008337a530519728adb2127207d08d848e7a28d6450c5adcc203d73da089089e2057016a9796d6a940d508b620620a7cd7c0479383b657017038850abe4281bea0522c0d40d59ec2c6d1041461eab13934eba0094811c34421600aeb1c6c4eab4914103d858980d680348d8985c2d287835262721c02970262527c081eae708cd059166368d278002d8729c9946507320dbab420c35b3e79e5c300a1410bb026980ee0414a00c35b6dbce5c30602c85e818bc52c8773c240820183cdd23853e242b52380908410adc365578d7a02b16bebebe94e80ad72d559c37a041207a0143e82975191306590ab28ea06590c4645d682bc140ad086c2051b17b59e9102c643aebac1938046b65ed4e45083920e8786a8522580179740ad9dc3767a01d6d40258852a92d2b00000000000000000300000000000000c00000000000000000⟩
def t48_257 : Rule := ⟨257, 16, 0, 256, 0x800a8, 0x0, 22, 0x0, 0xec7d3b0fd0ff0000ff07f0a8ff2a09307b0410ed0c607f69fd0ee0fd03c07f0bb0bf96fe0dd0fe03c0bf077054ff150630b70820de0c90dcbe370fe0ff0000ff0bf00000000000000000000000f9eb6f08507c04103d0520b5eb5e0360f70be0df09c00000000000000000000000f7ffdf07f0060be0900fd0fdbe7f0a706703c0d90da0000000000000000000000002558002d0d50ff057078a01aa4001e0ea0ff0ab0b450000000000000000000000fe7dbf05b09b03c0e60e50fbffef0bf00907d0600fe000000000000000000000007ad7ad0390fb07d0ef06c0f6d79f04a0bc08203e0a100000000000000c30000000⟩
def t48_353 : Rule := ⟨353, 22, 0, 352, 0x800020a8, 0x0, 17, 0x10000000000000000000000000000000000000000000000000000000000000000000000f00000000000e0000000000000d000000000000000000000c0000000000000000000b00000000000000000000000000000000000000000000000000000000000a00000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000600000000000000000005000000000000000000000400000000000003000000000002000000000000000000000000000000000000000000000000000000000000000000000100, 0xf3ffa5ffff5affcf0577f782ff82dfdd5af71e67f3cfd9b4df0ffeed9dc3767bbff0c76bfdbffe7fe9d303879beffffbe6d2c0f4fbdf8ff2f7ef1f0ff5afff69fffa5ff0ffa5fff96fff5aff0f8f7ef4ff1fbdf2f034b67dffff7d9e1c0cb97fe7ffdbfd6e30ffdde6ec3b9b77ff0fb2d9bf3cfe678ef0abbfb41ff41efeea5f3ff5affffa5ffcf00c000000000000300⟩
def t48_401 : Rule := ⟨401, 25, 0, 400, 0x808a2008, 0x0, 36, 0x0, 0x90f000df00ffff00f7000f060000effb0000000000000000000000000000000000000000f0b000f70077dd00df000e0f0000eebb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0f000b700bffe00de000f070000ffff0000f0e000e600ffff009b000b0f0000f7df0000000000000000000000000000000000000000000000000000000000000000000000000000f0e000bf00baae00fe000b0f0000b55ea000f0e000ff003ffc00ff000b0f0000f7df0000f0d000ff003ffc00ff00070f0000fbef0000f0d0007f00755d00fd00070f00007aad5000000000000000000000000000000000000000000000000000000000000000000000000000f0d000d900ffff006700070f0000fbef0000e0f0007b007ffd00ed000f0b0000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f07000fb00bbee00ef000d0f0000dd77000000000000000000000000000000000000000060f000ef00ffff00fb000f090000dff70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000707000ff00bffe00ff000d0d0000bffe0000f07000fe00ceb300bf000d0f0000ffff0000f0b000fd00cd73007f000e0f0000ffff0000b0b000ff007ffd00ff000e0e00007ffd00000000000000300c0000000000000000000⟩
def t48_449 : Rule := ⟨449, 28, 0, 448, 0xa00a2008, 0x0, 36, 0x0, 0x70e0f00f00f00f0b0d0f0ffc0000003ff0f0000000000000000000000000000000000000e070f00f00f00f0d0b0f0f6f000000f9f0f0000000000000000000000000000000000000f0f0f00700d00f0f0f050ffd0000007ff050000000000000000000000000000000000000000000000000000000000000000000000000f0f0700600900d0f0f0f0ffe000000bff0f0000000000000000000000000000000000000000000000000000000000000000000000000f0f0b00900600e0f0f0f0ffd0000007ff0f0000000000000000000000000000000000000000000000000000000000000000000000000f0f0f00b00e00f0f0f0a0ffe000000bff0a0000000000000000000000000000000000000d0b0f00f00f00f0e070f0f9f000000f6f0f0000000000000000000000000000000000000b0d0f00f00f00f070e0f0ffc0000003ff0f0000000000000000000000000000000000000f0f0300f00f00c0f0f0f0bfd0000007fe0f0000000000000000000000000000000000000f0f0f00f00f00f0f0f0d075f000000f5d070f060f00f00f00f090f0f037e000000bdc0f0a0f0b00e00b00e0f0a0b0fee000000bbf0e500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050f0700d00700d0f05070fdd00000077f0daf090f00f00f00f060f0f03bd0000007ec0f0f0f0f00f00f00f0f0f0e0baf000000fae0b0000000000000000000000000000000000000f0f0300f00f00c0f0f0f07fe000000bfd0f0000000000000000000000003000000c00000⟩
def t48_1249 : Rule := ⟨1249, 26, 0, 1248, 0x20880880, 0x0, 49, 0x3000000000000000000000000000000000000000000000000000000000000000002f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e2d0000002c00002b000000000000000000000000000000000000000000002a00000000000000000000000029000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028000000000000000000000000000000000000000000000000000000000000000000000000000000000027000000000000000000000000000000000000000000000000000000000000000000000000000000260000000000000000000000000000000000000000002500000000000000000000000000000000000000000000000024000000000000000000000000000000000000000000000000000000000000000023000000000000000000002200000000002100000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f000000000000000000000000000000000000000000000000000000001e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d0000001c00001b0000000000000000000000000000000000000000000000000000000000001a00000000000000000000000000190000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000000000000000000017000000000000000000000000000000000000000000000000000000000000160000150000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013000000000000000000000000000000000000000000000000000000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001100000000000000000000000000000000000000000000000000001000000000000f000000000000000000000e00000000000000000000000000000000000000000000000000000000000000000d0000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000b0000000000000000000000000000000000000000000000000000000000000000000000000000000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000700000000000000000000000000000000000000000000060000050000000403000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000100, 0xdf191f403fc602ad52b21a41a48e857a8093fc01f464f700b1304f80af13740498f2a597d65a8f26101dc4fa02f10c4e0f5656110a98c153c65a6cdceb3739a593c54326a0449595f0103edc506312a61c077a54cd7315add0349a84c90537bc040926b08101860737c5885e9baae6b52253dcd09240420e98601f1a866846f164804d4b503c3c05e17102194f912992a4f40f8131683863a4b140cf07145514d0f3014e1ac92c294c42f020000850dd050d0d55d05dd7d77507557070507705200008a0cc6128b7734a645db2b62041089e8e7519a1cdde284933005f95866b7748159202493410041c6180865421dde99256f50f1816f5052e67170894764200819d1620d4d9b8505f9424f0a5a401c32867b96a433d31b00e4c7cc1a96ed928c3401a5a0671c7620c17d00cd60519a3ebca6450973007d43089d34d90023652db631906a2e458c76559d3251b8a9064c9e7859c800405178102976ac04dcb331baae4cce37103a9d68042d45010c2aaa02b340cb427c132f468291f8c43d81e301ce80aaa830b9603203b0826eba72106b2d78e9048daeb9820ec08c096e038378ba3d49502a14e1716782d94d4b14a805617cae2dc2c04fc782fb422533d5110c470000d1304457cc5881ef82d3f10d46c3d00d97b185407a03c96963c0ad01524ed67007c391704ca3e37365659a5f61250c9416305849f5a65959cdcbca31013b2901b4221c712d67aa65d759aad9784d34881e4068ec40c9aad52b014d56d64709930140c660d197957140e857aa63027ebca372000e3c8b8062b1694e8902e23cb0008dca3ebd801bd7c53b1000d3c47409172968d4601d13c70004ec53d7e40c655ea17028ea9e98b06630280c990e26b6ab280d4ab55930237160278112cb21e9b559aeba655e6b48e38442d8094dc808c53d3b39a9a65af921a0c682930a486fa59a6a6cec7c5320e89c3e00e6b724a80b503c69693c05e02a18de9b00bc362b08fcb41f7811a33ea220c8b0000e23088abcca442df41e3f20343b4753e86a01528d2b29b41e68e8728540a92bc5d1ec1c07690310370419d75b120971eb4d6084e5d76410dc04c069d0c1555017380c781bc231f894162f4c83e42d302cd4055543080a2b42016b95c08ec7332755d8ccd3b20356e94081e8a0200139a1e793260951d8a4cb9aa6e31a27456098c6db4a6c4009b2cb910c2be00ce90a2653d7c598a06b300be83046e38e605a5802c3149b7695833e32700d8cbcc2569de614c38025a50f2429fa0a1d9b2b0468b98100426e2910e8e674a0af6818f0af6a4997bb842a6101863820082c924049a812eed661a9fa00cc92147bb38598ae71791082046d4dba2652ceed14863300100004a0ee0a0e0eaae0aeebebba0baab0b0a0bb0a1000045f4232943493587280cf0b28aa28e0f3028d25c61c168c81f02f25499489f298408e87a03c3c0ad2b201268f62166158f80619704202490b3bca44ad6755d97a11a3ece06180810d6490203deca09321592c0bb5a8ceb32a5ee0386548c60a3b7c080fa9a9220564c2a3c9a59cecd73b365a63ca831950886a6af072308f405f23b80864f15a6be9a54f19202ec8f501f20c8d00ef262f803fc9015ea1712582584d4ab54063fc02f898fb000000000c00000000000000000000000000000000300000000⟩
def t48_1297 : Rule := ⟨1297, 27, 0, 1296, 0xa0020820, 0x0, 49, 0x30000000002f00000000000000000000000000000000000000000000000000000000002e0000000000000000000000000000000000000000000000002d0000000000000000000000000000000000000000002c00000000000000000000000000000000000000000000000000000000000000000000000000000000002b000000000000000000000000000000000000000000000000000000000000002a00000000000000000000000029000000000000000000000000000000000000002800000000000000000000000000000027000000000000000000260000000000000000000000000025000000000000240000000000000000000000000000000000000000000000000000000000000000000000000000002300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002200000000000000000021200000000000000000000000000000000000000000000000000000001f0000001e00000000001d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c0000000000000000000000000000000000000000000000000000000000000000001b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016000000000000000000000000000000000000000000000000000000000000000000150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140000000000130000001200000000000000000000000000000000000000000000000000000011100000000000000000000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000d0000000000000c000000000000000000000000000b0000000000000000000a0000000000000000000000000000000900000000000000000000000000000000000000080000000000000000000000000700000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000050000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000002000000000100, 0xb40d549b74a8b10d834e6ccaa339b1c2704e2a1de615701e040b1eeb301e35ee3f849a15d754a612fcbb5cb40cebb4e0100bbe4c4ee6a4950d1f85b16be94e52f470561a9bb131bee00d872a66f862705c04c6a870690d2a9310350d892f99a8d270c743b86b09434b0020b25a741da58e0800e1c160e92ec1d3047561924ece0c4c19b3aa4a41a1aace643130b3b186495d109b466204a436940a16483696969c2194a0169c1a108991e60ba7fb440cab94112c0b11643c1944e0384416ea3011efdae0e0710735bf040adaf025920be086580fa7a010fe5cd04d0b048669543f09cb81a9d42862698928176a42e360fc15699210373247ab090811e6579a41ebeb41a6d59b442060ead18cdc01a4ea0694519e3cc12d6ae4411ba978433cb6451690ab1a40bc9045940b8706ed88b1a103c04a4e227b90d2e01651063e087ccb448318a690544af85f82f52fa115069a24c211e33d2007050508d87570225d0008782d200075880d5d27205050d05dad008323365dc293f084a782da120fc683759cc8c2007a701f842985f9c814ca068b5d4aa175e290a314236f526812f40a1f50b600de214df6b32532288c58ce9f7148b7009e05f4a04416ba4b249db3001a4c4ef69fb131a400ce7618e1ae9411079c32318c2368f01b2543a341cac158e40f29c8324c8c36d063b1c3a891433104cc4a0c2c3830a133104cc1462ac34ec90588e346626878c13da7352128485cda7c432d298991cb22505c60e39402740fee42fa28d55728af81bbf01d8016cb093503db6446ab6b4a111326452c28385198c444a1e9ea9119e7c03e798895797852223198a1c1434a264c88852d6d56226dbc0ac90d36801b80fdd81f514eaab145f4277f02e4029c7063a0a44d3899194b4c23e5b3a121484ace5bc831e164662c711a09372c35462833208cc850c1c34305233208cc28915c38dc60b6c31324c1394f0271a835382c5c2a4d80f16c4318c4c39e088297587186e7300258c8df96f72325800cdb924d25d6822052fa07900ed128ef9731a31144ca4cd6fb2847b006d0af8502f48164af6c428c50947ae8552bad1605328139fa19421f80e5e00431339aec163f0485b41e5210fc943ba6cc4c100b5b00b0a0a04e4bab011ae0004b41e1000ba440eae1b10a0a0e0a4bcc78843245960a885f4af41fa1f522a096518c122d33e107c608a68074b09de44725203c0858d11b760e1d029a2093d0258d50968a26d3cc21e95d8822756b4833c798a29605725803b318b57060422d9ab6582d7d78259ea67881090d5e24cec084996a83f06c74256e814919646142b9581d390fc2a966120d0b20b3a7f0805e5f01a6107d049a40f5b5020fdace08e07075bf7880c5768221c0722983c2688d0348829d53022dfe5d0678991085839680529843969696c126850296c25204662d908ba92618dcd0c8c26735585825255cd98323073724986ae20cb837497068387001071a5b82e5a4d0400d2c290d61dc2e30e4b1599f491b0ac08c954b0960e1563203a0e461f6654e1b0077d8c8dd9586a0e2f4a7297d68da1f8b0a9256772327dd008072dd7302d3add3f48652aeba85921fc77ac780cd778d020780ea867b854720e438d9cc5533672c1b08d152ed92ab02d000000000000000c0000000000000000003000000000000000⟩

def stage48 : List Rule := [t48_64, t48_17, t48_97, t48_193, t48_241, t48_337, t48_433, t48_577, t48_673, t48_769, t48_1009, t48_113, t48_1153, t48_1201, t48_257, t48_353, t48_401, t48_449, t48_1249, t48_1297]

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem pass48 : ∀ r ∈ stage48, Rule.Good data 24 2 r := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

def gate48 (us vs : List Nat) (a b : Nat) : Nat :=
  let n := width 2 us vs
  let z := full n
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs (stopMask t48_64)) (rightSide 2 us vs t48_64.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t48_64.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod a 64) 64) (Nat.mod b 64)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_17.mark) (rightSide 2 us vs t48_17.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t48_17.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod a 17) 17) (Nat.mod b 17)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_97.mark) (rightSide 2 us vs t48_97.mark)) (Nat.mul n (shortCode t48_97 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_193.mark) (rightSide 2 us vs t48_193.mark)) (Nat.mul n (shortCode t48_193 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_241.mark) (rightSide 2 us vs t48_241.mark)) (Nat.mul n (shortCode t48_241 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_337.mark) (rightSide 2 us vs t48_337.mark)) (Nat.mul n (shortCode t48_337 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_433.mark) (rightSide 2 us vs t48_433.mark)) (Nat.mul n (shortCode t48_433 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_577.mark) (rightSide 2 us vs t48_577.mark)) (Nat.mul n (shortCode t48_577 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_673.mark) (rightSide 2 us vs t48_673.mark)) (Nat.mul n (shortCode t48_673 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_769.mark) (rightSide 2 us vs t48_769.mark)) (Nat.mul n (shortCode t48_769 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_1009.mark) (rightSide 2 us vs t48_1009.mark)) (Nat.mul n (shortCode t48_1009 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_113.mark) (rightSide 2 us vs t48_113.mark)) (Nat.mul n (shortCode t48_113 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_1153.mark) (rightSide 2 us vs t48_1153.mark)) (Nat.mul n (shortCode t48_1153 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_1201.mark) (rightSide 2 us vs t48_1201.mark)) (Nat.mul n (shortCode t48_1201 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_257.mark) (rightSide 2 us vs t48_257.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t48_257.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 257) 16) 257) 22) 22) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 257) 16) 257) 22)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_353.mark) (rightSide 2 us vs t48_353.mark)) (Nat.mul n (shortCode t48_353 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_401.mark) (rightSide 2 us vs t48_401.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t48_401.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 401) 25) 401) 36) 36) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 401) 25) 401) 36)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_449.mark) (rightSide 2 us vs t48_449.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t48_449.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 449) 28) 449) 36) 36) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 449) 28) 449) 36)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_1249.mark) (rightSide 2 us vs t48_1249.mark)) (Nat.mul n (shortCode t48_1249 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_1297.mark) (rightSide 2 us vs t48_1297.mark)) (Nat.mul n (shortCode t48_1297 a b)))
  bif Nat.beq z 0 then 0 else
  z

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem numeric48 : Keeps data 24 2 gate48 := by
  have e : gate48 = fun us vs a b => sweep 2 us vs a b (full (width 2 us vs)) stage48 := by rfl
  rw [e]
  intro us vs a b x y f g he hu hv hx hy hc
  exact full_gate evenData (.inl rfl) pass48 he hu hv hx hy hc

def go48 (us vs : List Nat) (a b : Nat) : Bool :=
  Nat.beq (gate48 us vs a b) 0

theorem safe48 : Solves data 24 go48 := by
  intro us vs a b x y f g he hu hv hx hy hc h
  exact Solves.stop numeric48 he hu hv hx hy hc h

def go24 (us vs : List Nat) (a b : Nat) : Bool :=
  check 2 12 us vs a b (gate24 us vs a b) (go48 us vs)

theorem safe24 : Solves data 12 go24 := by
  intro us vs a b x y f g he hu hv hx hy hc h
  exact Solves.lift (.inl rfl) numeric24 safe48 he hu hv hx hy hc h

def go12 (us vs : List Nat) (a b : Nat) : Bool :=
  check 2 6 us vs a b (gate12 us vs a b) (go24 us vs)

theorem safe12 : Solves data 6 go12 := by
  intro us vs a b x y f g he hu hv hx hy hc h
  exact Solves.lift (.inl rfl) numeric12 safe24 he hu hv hx hy hc h

def go6 (us vs : List Nat) (a b : Nat) : Bool :=
  check 3 2 us.reverse vs a b (gate6 us vs a b) (go12 us vs)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem safe6 : Solves data 2 go6 := by
  have e : gate6 = fun us vs a b => sift3 us vs a b (full (width 3 us vs)) stage6 := by rfl
  unfold go6
  rw [e]
  intro us vs a b x y f g he hu hv hx hy hc h
  exact ternary_step pass6 safe12 he hu hv hx hy hc h

def step4 (us vs : List Nat) (a b : Nat) : Bool :=
  Nat.beq (gate4 us vs a b) 0 || go6 us vs a b

def go4 (us vs : List Nat) (a b : Nat) : Bool :=
  bif Nat.beq (Nat.mod (Nat.add b data.gap) 8) 0 then step4 us vs a b
  else step4 (us.erase 2) vs a b

theorem verified : Safe data go4 := by
  intro us vs a b x y f g he hu hv hx hy hc h
  exact pinTwo (go := step4) evenData (Solves.precheck numeric4 safe6) he hu hv hx hy hc h

end ElevenPos

namespace ElevenPos
open LiftGrid11p

def startSet := first seed (seed.oct.two::odds)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1000 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r2] [] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1001 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r7, r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1002 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r2] [r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1010 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r5, r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case10110 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r7, r5, r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case101110 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r7, r5, r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case101111 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r7, r5, r2] [] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case101112 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r7, r5, r2] [r13] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case10112 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r7, r5, r2] [r11] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case10120 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r5, r2] [r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case10121 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r5, r2] [r7] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case10122 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r5, r2] [r11, r7] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1020 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r2] [r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case102100 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r2] [r5] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1021010 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r2] [r5] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r11.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1021011 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r7, r2] [r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1021012 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r2] [r17, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case102102 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r2] [r13, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case10211 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r7, r2] [r5] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case102120 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r2] [r11, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1021210 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r2] [r11, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1021211 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r7, r2] [r11, r5] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case10212120 :
    visit data seed go4 [r23, r29, r31] [r13, r7, r2] [r17, r11, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case10212121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r7, r2] [r17, r11, r5] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case10212122 :
    visit data seed go4 [r23, r29, r31] [r13, r7, r2] [r19, r17, r11, r5] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case102122 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r2] [r13, r11, r5] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case10220 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r2] [r7, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case10221 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r2] [r7, r5] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case102220 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r2] [r11, r7, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case102221 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r2] [r11, r7, r5] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case102222 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r2] [r13, r11, r7, r5] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11000 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r3, r2] [] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110010 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r3, r2] [] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110011 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r3, r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110012 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r3, r2] [r13] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110020 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r3, r2] [r11] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110021 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r3, r2] [r11] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110022 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r3, r2] [r13, r11] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110100 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r3, r2] [] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110101 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r7, r3, r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110102 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r3, r2] [r13] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110110 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r7, r3, r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1101110 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r7, r3, r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1101111 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r11, r7, r3, r2] [] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11011120 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r7, r3, r2] [r17] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11011121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r11, r7, r3, r2] [r17] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110111220 :
    visit data seed go4 [r29, r31] [r13, r11, r7, r3, r2] [r19, r17] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1101112210 :
    visit data seed go4 [r31] [r23, r13, r11, r7, r3, r2] [r19, r17] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11011122110 :
    visit data seed go4 [] [r29, r23, r13, r11, r7, r3, r2] [r19, r17] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11011122111 :
    visit data seed go4 [] [r31, r29, r23, r13, r11, r7, r3, r2] [r19, r17] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11011122112 :
    visit data seed go4 [] [r29, r23, r13, r11, r7, r3, r2] [r31, r19, r17] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1101112212 :
    visit data seed go4 [r31] [r23, r13, r11, r7, r3, r2] [r29, r19, r17] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110111222 :
    visit data seed go4 [r29, r31] [r13, r11, r7, r3, r2] [r23, r19, r17] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1101120 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r3, r2] [r13] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1101121 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r7, r3, r2] [r13] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1101122 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r3, r2] [r17, r13] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110120 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r3, r2] [r11] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110121 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r7, r3, r2] [r11] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110122 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r3, r2] [r13, r11] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110200 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r3, r2] [r7] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110201 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r3, r2] [r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110202 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r3, r2] [r13, r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110210 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r3, r2] [r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1102110 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r3, r2] [r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1102111 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r11, r3, r2] [r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1102112 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r3, r2] [r17, r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1102120 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r3, r2] [r13, r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1102121 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r3, r2] [r13, r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1102122 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r3, r2] [r17, r13, r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110220 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r3, r2] [r11, r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1102210 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r3, r2] [r11, r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1102211 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r3, r2] [r11, r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1102212 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r3, r2] [r17, r11, r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110222 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r3, r2] [r13, r11, r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11100 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r5, r3, r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111010 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r5, r3, r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111011 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r5, r3, r2] [] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111012 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r5, r3, r2] [r13] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1110200 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r3, r2] [r11] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1110201 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r5, r3, r2] [r11] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1110202 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r3, r2] [r17, r11] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1110210 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r5, r3, r2] [r11] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1110211 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r5, r3, r2] [r11] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1110212 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r5, r3, r2] [r17, r11] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1110220 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r3, r2] [r13, r11] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1110221 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r5, r3, r2] [r13, r11] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1110222 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r3, r2] [r17, r13, r11] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111100 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r5, r3, r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111101 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r7, r5, r3, r2] [] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111020 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r5, r3, r2] [r13] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111021 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r7, r5, r3, r2] [r13] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11110220 :
    visit data seed go4 [r23, r29, r31] [r7, r5, r3, r2] [r17, r13] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11110221 :
    visit data seed go4 [r23, r29, r31] [r19, r7, r5, r3, r2] [r17, r13] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11110222 :
    visit data seed go4 [r23, r29, r31] [r7, r5, r3, r2] [r19, r17, r13] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111110 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r7, r5, r3, r2] [] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111110 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r7, r5, r3, r2] [] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111111 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r11, r7, r5, r3, r2] [] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11111120 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r7, r5, r3, r2] [r17] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111111210 :
    visit data seed go4 [r29, r31] [r19, r13, r11, r7, r5, r3, r2] [r17] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111111211 :
    visit data seed go4 [r29, r31] [r23, r19, r13, r11, r7, r5, r3, r2] [r17] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111112120 :
    visit data seed go4 [r31] [r19, r13, r11, r7, r5, r3, r2] [r23, r17] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111112121 :
    visit data seed go4 [r31] [r29, r19, r13, r11, r7, r5, r3, r2] [r23, r17] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11111121220 :
    visit data seed go4 [] [r19, r13, r11, r7, r5, r3, r2] [r29, r23, r17] (Nat.land startSet (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11111121221 :
    visit data seed go4 [] [r31, r19, r13, r11, r7, r5, r3, r2] [r29, r23, r17] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11111121222 :
    visit data seed go4 [] [r19, r13, r11, r7, r5, r3, r2] [r31, r29, r23, r17] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11111122 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r7, r5, r3, r2] [r19, r17] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111120 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r5, r3, r2] [r13] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111112100 :
    visit data seed go4 [r29, r31] [r17, r11, r7, r5, r3, r2] [r13] (Nat.land (Nat.land startSet (Nat.xor seed.all r19.col)) (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111112101 :
    visit data seed go4 [r29, r31] [r23, r17, r11, r7, r5, r3, r2] [r13] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111112102 :
    visit data seed go4 [r29, r31] [r17, r11, r7, r5, r3, r2] [r23, r13] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11111211 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r11, r7, r5, r3, r2] [r13] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111112120 :
    visit data seed go4 [r29, r31] [r17, r11, r7, r5, r3, r2] [r19, r13] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111112121 :
    visit data seed go4 [r29, r31] [r23, r17, r11, r7, r5, r3, r2] [r19, r13] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111112122 :
    visit data seed go4 [r29, r31] [r17, r11, r7, r5, r3, r2] [r23, r19, r13] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11111220 :
    visit data seed go4 [r23, r29, r31] [r11, r7, r5, r3, r2] [r17, r13] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11111221 :
    visit data seed go4 [r23, r29, r31] [r19, r11, r7, r5, r3, r2] [r17, r13] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11111222 :
    visit data seed go4 [r23, r29, r31] [r11, r7, r5, r3, r2] [r19, r17, r13] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111200 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r5, r3, r2] [r11] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111201 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r7, r5, r3, r2] [r11] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11112020 :
    visit data seed go4 [r23, r29, r31] [r7, r5, r3, r2] [r17, r11] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11112021 :
    visit data seed go4 [r23, r29, r31] [r19, r7, r5, r3, r2] [r17, r11] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11112022 :
    visit data seed go4 [r23, r29, r31] [r7, r5, r3, r2] [r19, r17, r11] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111210 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r5, r3, r2] [r11] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111211 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r7, r5, r3, r2] [r11] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11112120 :
    visit data seed go4 [r23, r29, r31] [r13, r7, r5, r3, r2] [r17, r11] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111212100 :
    visit data seed go4 [r31] [r19, r13, r7, r5, r3, r2] [r17, r11] (Nat.land (Nat.land startSet (Nat.xor seed.all r23.col)) (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111212101 :
    visit data seed go4 [r31] [r29, r19, r13, r7, r5, r3, r2] [r17, r11] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111212102 :
    visit data seed go4 [r31] [r19, r13, r7, r5, r3, r2] [r29, r17, r11] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111121211 :
    visit data seed go4 [r29, r31] [r23, r19, r13, r7, r5, r3, r2] [r17, r11] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111212120 :
    visit data seed go4 [r31] [r19, r13, r7, r5, r3, r2] [r23, r17, r11] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111212121 :
    visit data seed go4 [r31] [r29, r19, r13, r7, r5, r3, r2] [r23, r17, r11] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11112121220 :
    visit data seed go4 [] [r19, r13, r7, r5, r3, r2] [r29, r23, r17, r11] (Nat.land startSet (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11112121221 :
    visit data seed go4 [] [r31, r19, r13, r7, r5, r3, r2] [r29, r23, r17, r11] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11112121222 :
    visit data seed go4 [] [r19, r13, r7, r5, r3, r2] [r31, r29, r23, r17, r11] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11112122 :
    visit data seed go4 [r23, r29, r31] [r13, r7, r5, r3, r2] [r19, r17, r11] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111220 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r5, r3, r2] [r13, r11] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111221 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r7, r5, r3, r2] [r13, r11] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11112220 :
    visit data seed go4 [r23, r29, r31] [r7, r5, r3, r2] [r17, r13, r11] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11112221 :
    visit data seed go4 [r23, r29, r31] [r19, r7, r5, r3, r2] [r17, r13, r11] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111122220 :
    visit data seed go4 [r29, r31] [r7, r5, r3, r2] [r19, r17, r13, r11] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111222210 :
    visit data seed go4 [r31] [r23, r7, r5, r3, r2] [r19, r17, r13, r11] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111222211 :
    visit data seed go4 [r31] [r29, r23, r7, r5, r3, r2] [r19, r17, r13, r11] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11112222120 :
    visit data seed go4 [] [r23, r7, r5, r3, r2] [r29, r19, r17, r13, r11] (Nat.land startSet (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11112222121 :
    visit data seed go4 [] [r31, r23, r7, r5, r3, r2] [r29, r19, r17, r13, r11] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11112222122 :
    visit data seed go4 [] [r23, r7, r5, r3, r2] [r31, r29, r19, r17, r13, r11] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111122222 :
    visit data seed go4 [r29, r31] [r7, r5, r3, r2] [r23, r19, r17, r13, r11] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112000 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r3, r2] [r7] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112001 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r5, r3, r2] [r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112002 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r3, r2] [r17, r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112010 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r5, r3, r2] [r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112011 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r5, r3, r2] [r7] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11120120 :
    visit data seed go4 [r23, r29, r31] [r13, r5, r3, r2] [r17, r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11120121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r5, r3, r2] [r17, r7] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11120122 :
    visit data seed go4 [r23, r29, r31] [r13, r5, r3, r2] [r19, r17, r7] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112020 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r3, r2] [r13, r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112021 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r5, r3, r2] [r13, r7] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11120220 :
    visit data seed go4 [r23, r29, r31] [r5, r3, r2] [r17, r13, r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11120221 :
    visit data seed go4 [r23, r29, r31] [r19, r5, r3, r2] [r17, r13, r7] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11120222 :
    visit data seed go4 [r23, r29, r31] [r5, r3, r2] [r19, r17, r13, r7] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112100 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r5, r3, r2] [r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112101 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r5, r3, r2] [r7] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112102 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r5, r3, r2] [r17, r7] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112110 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r5, r3, r2] [r7] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112111 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r11, r5, r3, r2] [r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121120 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r5, r3, r2] [r17, r7] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111211210 :
    visit data seed go4 [r29, r31] [r19, r13, r11, r5, r3, r2] [r17, r7] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121121100 :
    visit data seed go4 [] [r23, r19, r13, r11, r5, r3, r2] [r17, r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r29.col)) (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121121101 :
    visit data seed go4 [] [r31, r23, r19, r13, r11, r5, r3, r2] [r17, r7] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121121102 :
    visit data seed go4 [] [r23, r19, r13, r11, r5, r3, r2] [r31, r17, r7] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112112111 :
    visit data seed go4 [r31] [r29, r23, r19, r13, r11, r5, r3, r2] [r17, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121121120 :
    visit data seed go4 [] [r23, r19, r13, r11, r5, r3, r2] [r29, r17, r7] (Nat.land startSet (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121121121 :
    visit data seed go4 [] [r31, r23, r19, r13, r11, r5, r3, r2] [r29, r17, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121121122 :
    visit data seed go4 [] [r23, r19, r13, r11, r5, r3, r2] [r31, r29, r17, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111211212 :
    visit data seed go4 [r29, r31] [r19, r13, r11, r5, r3, r2] [r23, r17, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111211220 :
    visit data seed go4 [r29, r31] [r13, r11, r5, r3, r2] [r19, r17, r7] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112112210 :
    visit data seed go4 [r31] [r23, r13, r11, r5, r3, r2] [r19, r17, r7] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112112211 :
    visit data seed go4 [r31] [r29, r23, r13, r11, r5, r3, r2] [r19, r17, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112112212 :
    visit data seed go4 [r31] [r23, r13, r11, r5, r3, r2] [r29, r19, r17, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111211222 :
    visit data seed go4 [r29, r31] [r13, r11, r5, r3, r2] [r23, r19, r17, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112120 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r5, r3, r2] [r13, r7] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121210 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r5, r3, r2] [r13, r7] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121211 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r11, r5, r3, r2] [r13, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111212120 :
    visit data seed go4 [r29, r31] [r17, r11, r5, r3, r2] [r19, r13, r7] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111212121 :
    visit data seed go4 [r29, r31] [r23, r17, r11, r5, r3, r2] [r19, r13, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111212122 :
    visit data seed go4 [r29, r31] [r17, r11, r5, r3, r2] [r23, r19, r13, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121220 :
    visit data seed go4 [r23, r29, r31] [r11, r5, r3, r2] [r17, r13, r7] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121221 :
    visit data seed go4 [r23, r29, r31] [r19, r11, r5, r3, r2] [r17, r13, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111212220 :
    visit data seed go4 [r29, r31] [r11, r5, r3, r2] [r19, r17, r13, r7] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111212221 :
    visit data seed go4 [r29, r31] [r23, r11, r5, r3, r2] [r19, r17, r13, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111212222 :
    visit data seed go4 [r29, r31] [r11, r5, r3, r2] [r23, r19, r17, r13, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112200 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r3, r2] [r11, r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112201 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r5, r3, r2] [r11, r7] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122020 :
    visit data seed go4 [r23, r29, r31] [r5, r3, r2] [r17, r11, r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122021 :
    visit data seed go4 [r23, r29, r31] [r19, r5, r3, r2] [r17, r11, r7] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122022 :
    visit data seed go4 [r23, r29, r31] [r5, r3, r2] [r19, r17, r11, r7] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122100 :
    visit data seed go4 [r23, r29, r31] [r13, r5, r3, r2] [r11, r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r17.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122101 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r5, r3, r2] [r11, r7] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122102 :
    visit data seed go4 [r23, r29, r31] [r13, r5, r3, r2] [r19, r11, r7] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122110 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r5, r3, r2] [r11, r7] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122111 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r13, r5, r3, r2] [r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111221120 :
    visit data seed go4 [r29, r31] [r17, r13, r5, r3, r2] [r19, r11, r7] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111221121 :
    visit data seed go4 [r29, r31] [r23, r17, r13, r5, r3, r2] [r19, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112211220 :
    visit data seed go4 [r31] [r17, r13, r5, r3, r2] [r23, r19, r11, r7] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122112210 :
    visit data seed go4 [] [r29, r17, r13, r5, r3, r2] [r23, r19, r11, r7] (Nat.land startSet (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122112211 :
    visit data seed go4 [] [r31, r29, r17, r13, r5, r3, r2] [r23, r19, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122112212 :
    visit data seed go4 [] [r29, r17, r13, r5, r3, r2] [r31, r23, r19, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112211222 :
    visit data seed go4 [r31] [r17, r13, r5, r3, r2] [r29, r23, r19, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122120 :
    visit data seed go4 [r23, r29, r31] [r13, r5, r3, r2] [r17, r11, r7] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111221210 :
    visit data seed go4 [r29, r31] [r19, r13, r5, r3, r2] [r17, r11, r7] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111221211 :
    visit data seed go4 [r29, r31] [r23, r19, r13, r5, r3, r2] [r17, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112212120 :
    visit data seed go4 [r31] [r19, r13, r5, r3, r2] [r23, r17, r11, r7] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122121210 :
    visit data seed go4 [] [r29, r19, r13, r5, r3, r2] [r23, r17, r11, r7] (Nat.land startSet (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122121211 :
    visit data seed go4 [] [r31, r29, r19, r13, r5, r3, r2] [r23, r17, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122121212 :
    visit data seed go4 [] [r29, r19, r13, r5, r3, r2] [r31, r23, r17, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112212122 :
    visit data seed go4 [r31] [r19, r13, r5, r3, r2] [r29, r23, r17, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111221220 :
    visit data seed go4 [r29, r31] [r13, r5, r3, r2] [r19, r17, r11, r7] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111221221 :
    visit data seed go4 [r29, r31] [r23, r13, r5, r3, r2] [r19, r17, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111221222 :
    visit data seed go4 [r29, r31] [r13, r5, r3, r2] [r23, r19, r17, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112220 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r3, r2] [r13, r11, r7] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122210 :
    visit data seed go4 [r23, r29, r31] [r17, r5, r3, r2] [r13, r11, r7] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122211 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r5, r3, r2] [r13, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122212 :
    visit data seed go4 [r23, r29, r31] [r17, r5, r3, r2] [r19, r13, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111222200 :
    visit data seed go4 [r29, r31] [r5, r3, r2] [r17, r13, r11, r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r19.col)) (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111222201 :
    visit data seed go4 [r29, r31] [r23, r5, r3, r2] [r17, r13, r11, r7] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111222202 :
    visit data seed go4 [r29, r31] [r5, r3, r2] [r23, r17, r13, r11, r7] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122221 :
    visit data seed go4 [r23, r29, r31] [r19, r5, r3, r2] [r17, r13, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111222220 :
    visit data seed go4 [r29, r31] [r5, r3, r2] [r19, r17, r13, r11, r7] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112222210 :
    visit data seed go4 [r31] [r23, r5, r3, r2] [r19, r17, r13, r11, r7] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112222211 :
    visit data seed go4 [r31] [r29, r23, r5, r3, r2] [r19, r17, r13, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122222120 :
    visit data seed go4 [] [r23, r5, r3, r2] [r29, r19, r17, r13, r11, r7] (Nat.land startSet (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122222121 :
    visit data seed go4 [] [r31, r23, r5, r3, r2] [r29, r19, r17, r13, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122222122 :
    visit data seed go4 [] [r23, r5, r3, r2] [r31, r29, r19, r17, r13, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111222222 :
    visit data seed go4 [r29, r31] [r5, r3, r2] [r23, r19, r17, r13, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112000 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r3, r2] [r5] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112001 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r3, r2] [r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112002 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r3, r2] [r13, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112010 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r3, r2] [r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1120110 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r3, r2] [r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1120111 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r11, r3, r2] [r5] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1120112 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r3, r2] [r17, r5] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112012 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r3, r2] [r13, r5] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1120200 :
    visit data seed go4 [r19, r23, r29, r31] [r3, r2] [r11, r5] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1120201 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r3, r2] [r11, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1120202 :
    visit data seed go4 [r19, r23, r29, r31] [r3, r2] [r17, r11, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1120210 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r3, r2] [r11, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11202110 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r3, r2] [r11, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11202111 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r13, r3, r2] [r11, r5] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11202112 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r3, r2] [r19, r11, r5] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1120212 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r3, r2] [r17, r11, r5] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1120220 :
    visit data seed go4 [r19, r23, r29, r31] [r3, r2] [r13, r11, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1120221 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r3, r2] [r13, r11, r5] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1120222 :
    visit data seed go4 [r19, r23, r29, r31] [r3, r2] [r17, r13, r11, r5] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112100 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r3, r2] [r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121010 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r3, r2] [r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11210110 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r7, r3, r2] [r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11210111 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r13, r7, r3, r2] [r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11210112 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r7, r3, r2] [r19, r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121012 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r3, r2] [r17, r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121020 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r3, r2] [r13, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121021 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r7, r3, r2] [r13, r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121022 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r3, r2] [r17, r13, r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121100 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r3, r2] [r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121101 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r7, r3, r2] [r5] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121102 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r3, r2] [r17, r5] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11211100 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r7, r3, r2] [r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r17.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11211101 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r11, r7, r3, r2] [r5] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11211102 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r7, r3, r2] [r19, r5] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11211110 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r11, r7, r3, r2] [r5] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11211111 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r13, r11, r7, r3, r2] [r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112111120 :
    visit data seed go4 [r29, r31] [r17, r13, r11, r7, r3, r2] [r19, r5] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121111210 :
    visit data seed go4 [r31] [r23, r17, r13, r11, r7, r3, r2] [r19, r5] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121111211 :
    visit data seed go4 [r31] [r29, r23, r17, r13, r11, r7, r3, r2] [r19, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11211112120 :
    visit data seed go4 [] [r23, r17, r13, r11, r7, r3, r2] [r29, r19, r5] (Nat.land startSet (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11211112121 :
    visit data seed go4 [] [r31, r23, r17, r13, r11, r7, r3, r2] [r29, r19, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11211112122 :
    visit data seed go4 [] [r23, r17, r13, r11, r7, r3, r2] [r31, r29, r19, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112111122 :
    visit data seed go4 [r29, r31] [r17, r13, r11, r7, r3, r2] [r23, r19, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11211120 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r7, r3, r2] [r17, r5] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11211121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r11, r7, r3, r2] [r17, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112111220 :
    visit data seed go4 [r29, r31] [r13, r11, r7, r3, r2] [r19, r17, r5] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121112210 :
    visit data seed go4 [r31] [r23, r13, r11, r7, r3, r2] [r19, r17, r5] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11211122110 :
    visit data seed go4 [] [r29, r23, r13, r11, r7, r3, r2] [r19, r17, r5] (Nat.land startSet (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11211122111 :
    visit data seed go4 [] [r31, r29, r23, r13, r11, r7, r3, r2] [r19, r17, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11211122112 :
    visit data seed go4 [] [r29, r23, r13, r11, r7, r3, r2] [r31, r19, r17, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121112212 :
    visit data seed go4 [r31] [r23, r13, r11, r7, r3, r2] [r29, r19, r17, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112111222 :
    visit data seed go4 [r29, r31] [r13, r11, r7, r3, r2] [r23, r19, r17, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121120 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r3, r2] [r13, r5] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11211210 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r7, r3, r2] [r13, r5] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11211211 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r11, r7, r3, r2] [r13, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112112120 :
    visit data seed go4 [r29, r31] [r17, r11, r7, r3, r2] [r19, r13, r5] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121121210 :
    visit data seed go4 [r31] [r23, r17, r11, r7, r3, r2] [r19, r13, r5] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121121211 :
    visit data seed go4 [r31] [r29, r23, r17, r11, r7, r3, r2] [r19, r13, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121121212 :
    visit data seed go4 [r31] [r23, r17, r11, r7, r3, r2] [r29, r19, r13, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112112122 :
    visit data seed go4 [r29, r31] [r17, r11, r7, r3, r2] [r23, r19, r13, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11211220 :
    visit data seed go4 [r23, r29, r31] [r11, r7, r3, r2] [r17, r13, r5] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11211221 :
    visit data seed go4 [r23, r29, r31] [r19, r11, r7, r3, r2] [r17, r13, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112112220 :
    visit data seed go4 [r29, r31] [r11, r7, r3, r2] [r19, r17, r13, r5] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112112221 :
    visit data seed go4 [r29, r31] [r23, r11, r7, r3, r2] [r19, r17, r13, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112112222 :
    visit data seed go4 [r29, r31] [r11, r7, r3, r2] [r23, r19, r17, r13, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121200 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r3, r2] [r11, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121201 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r7, r3, r2] [r11, r5] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121202 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r3, r2] [r17, r11, r5] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121210 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r3, r2] [r11, r5] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11212110 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r7, r3, r2] [r11, r5] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11212111 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r13, r7, r3, r2] [r11, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112121120 :
    visit data seed go4 [r29, r31] [r17, r13, r7, r3, r2] [r19, r11, r5] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112121121 :
    visit data seed go4 [r29, r31] [r23, r17, r13, r7, r3, r2] [r19, r11, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112121122 :
    visit data seed go4 [r29, r31] [r17, r13, r7, r3, r2] [r23, r19, r11, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11212120 :
    visit data seed go4 [r23, r29, r31] [r13, r7, r3, r2] [r17, r11, r5] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11212121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r7, r3, r2] [r17, r11, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11212122 :
    visit data seed go4 [r23, r29, r31] [r13, r7, r3, r2] [r19, r17, r11, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121220 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r3, r2] [r13, r11, r5] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11212210 :
    visit data seed go4 [r23, r29, r31] [r17, r7, r3, r2] [r13, r11, r5] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11212211 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r7, r3, r2] [r13, r11, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112122120 :
    visit data seed go4 [r29, r31] [r17, r7, r3, r2] [r19, r13, r11, r5] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112122121 :
    visit data seed go4 [r29, r31] [r23, r17, r7, r3, r2] [r19, r13, r11, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112122122 :
    visit data seed go4 [r29, r31] [r17, r7, r3, r2] [r23, r19, r13, r11, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121222 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r3, r2] [r17, r13, r11, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122000 :
    visit data seed go4 [r19, r23, r29, r31] [r3, r2] [r7, r5] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122001 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r3, r2] [r7, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122002 :
    visit data seed go4 [r19, r23, r29, r31] [r3, r2] [r17, r7, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122010 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r3, r2] [r7, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122011 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r3, r2] [r7, r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11220120 :
    visit data seed go4 [r23, r29, r31] [r13, r3, r2] [r17, r7, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11220121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r3, r2] [r17, r7, r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11220122 :
    visit data seed go4 [r23, r29, r31] [r13, r3, r2] [r19, r17, r7, r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122020 :
    visit data seed go4 [r19, r23, r29, r31] [r3, r2] [r13, r7, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11220210 :
    visit data seed go4 [r23, r29, r31] [r17, r3, r2] [r13, r7, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11220211 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r3, r2] [r13, r7, r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11220212 :
    visit data seed go4 [r23, r29, r31] [r17, r3, r2] [r19, r13, r7, r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122022 :
    visit data seed go4 [r19, r23, r29, r31] [r3, r2] [r17, r13, r7, r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122100 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r3, r2] [r7, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122101 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r3, r2] [r7, r5] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122102 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r3, r2] [r17, r7, r5] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11221100 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r3, r2] [r7, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r17.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11221101 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r11, r3, r2] [r7, r5] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11221102 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r3, r2] [r19, r7, r5] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11221110 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r11, r3, r2] [r7, r5] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11221111 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r13, r11, r3, r2] [r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112211120 :
    visit data seed go4 [r29, r31] [r17, r13, r11, r3, r2] [r19, r7, r5] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112211121 :
    visit data seed go4 [r29, r31] [r23, r17, r13, r11, r3, r2] [r19, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112211122 :
    visit data seed go4 [r29, r31] [r17, r13, r11, r3, r2] [r23, r19, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11221120 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r3, r2] [r17, r7, r5] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112211210 :
    visit data seed go4 [r29, r31] [r19, r13, r11, r3, r2] [r17, r7, r5] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112211211 :
    visit data seed go4 [r29, r31] [r23, r19, r13, r11, r3, r2] [r17, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112211212 :
    visit data seed go4 [r29, r31] [r19, r13, r11, r3, r2] [r23, r17, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112211220 :
    visit data seed go4 [r29, r31] [r13, r11, r3, r2] [r19, r17, r7, r5] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112211221 :
    visit data seed go4 [r29, r31] [r23, r13, r11, r3, r2] [r19, r17, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112211222 :
    visit data seed go4 [r29, r31] [r13, r11, r3, r2] [r23, r19, r17, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122120 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r3, r2] [r13, r7, r5] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122121 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r3, r2] [r13, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11221220 :
    visit data seed go4 [r23, r29, r31] [r11, r3, r2] [r17, r13, r7, r5] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11221221 :
    visit data seed go4 [r23, r29, r31] [r19, r11, r3, r2] [r17, r13, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11221222 :
    visit data seed go4 [r23, r29, r31] [r11, r3, r2] [r19, r17, r13, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122200 :
    visit data seed go4 [r19, r23, r29, r31] [r3, r2] [r11, r7, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122201 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r3, r2] [r11, r7, r5] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122202 :
    visit data seed go4 [r19, r23, r29, r31] [r3, r2] [r17, r11, r7, r5] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122210 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r3, r2] [r11, r7, r5] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11222110 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r3, r2] [r11, r7, r5] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11222111 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r13, r3, r2] [r11, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112221120 :
    visit data seed go4 [r29, r31] [r17, r13, r3, r2] [r19, r11, r7, r5] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112221121 :
    visit data seed go4 [r29, r31] [r23, r17, r13, r3, r2] [r19, r11, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112221122 :
    visit data seed go4 [r29, r31] [r17, r13, r3, r2] [r23, r19, r11, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11222120 :
    visit data seed go4 [r23, r29, r31] [r13, r3, r2] [r17, r11, r7, r5] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112221210 :
    visit data seed go4 [r29, r31] [r19, r13, r3, r2] [r17, r11, r7, r5] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112221211 :
    visit data seed go4 [r29, r31] [r23, r19, r13, r3, r2] [r17, r11, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112221212 :
    visit data seed go4 [r29, r31] [r19, r13, r3, r2] [r23, r17, r11, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11222122 :
    visit data seed go4 [r23, r29, r31] [r13, r3, r2] [r19, r17, r11, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122220 :
    visit data seed go4 [r19, r23, r29, r31] [r3, r2] [r13, r11, r7, r5] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11222210 :
    visit data seed go4 [r23, r29, r31] [r17, r3, r2] [r13, r11, r7, r5] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112222110 :
    visit data seed go4 [r29, r31] [r19, r17, r3, r2] [r13, r11, r7, r5] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112222111 :
    visit data seed go4 [r29, r31] [r23, r19, r17, r3, r2] [r13, r11, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122221120 :
    visit data seed go4 [r31] [r19, r17, r3, r2] [r23, r13, r11, r7, r5] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11222211210 :
    visit data seed go4 [] [r29, r19, r17, r3, r2] [r23, r13, r11, r7, r5] (Nat.land startSet (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11222211211 :
    visit data seed go4 [] [r31, r29, r19, r17, r3, r2] [r23, r13, r11, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11222211212 :
    visit data seed go4 [] [r29, r19, r17, r3, r2] [r31, r23, r13, r11, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122221122 :
    visit data seed go4 [r31] [r19, r17, r3, r2] [r29, r23, r13, r11, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11222212 :
    visit data seed go4 [r23, r29, r31] [r17, r3, r2] [r19, r13, r11, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122222 :
    visit data seed go4 [r19, r23, r29, r31] [r3, r2] [r17, r13, r11, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12000 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r2] [r3] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12001 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r2] [r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120020 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r2] [r11, r3] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120021 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r2] [r11, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120022 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r2] [r13, r11, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120100 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r2] [r3] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120101 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r7, r2] [r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120102 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r2] [r13, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120110 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r7, r2] [r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1201110 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r7, r2] [r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1201111 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r11, r7, r2] [r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12011120 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r7, r2] [r17, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12011121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r11, r7, r2] [r17, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12011122 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r7, r2] [r19, r17, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1201120 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r2] [r13, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1201121 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r7, r2] [r13, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1201122 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r2] [r17, r13, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120120 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r2] [r11, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1201210 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r2] [r11, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1201211 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r7, r2] [r11, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1201212 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r2] [r17, r11, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1201220 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r2] [r13, r11, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1201221 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r7, r2] [r13, r11, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1201222 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r2] [r17, r13, r11, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120200 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r2] [r7, r3] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120201 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r2] [r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120202 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r2] [r13, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120210 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r2] [r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1202110 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r2] [r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1202111 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r11, r2] [r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1202112 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r2] [r17, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1202120 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r2] [r13, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12021210 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r2] [r13, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12021211 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r11, r2] [r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12021212 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r2] [r19, r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1202122 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r2] [r17, r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120220 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r2] [r11, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120221 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r2] [r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120222 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r2] [r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121000 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r5, r2] [r3] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121001 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r5, r2] [r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121002 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r5, r2] [r13, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121010 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r5, r2] [r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121011 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r5, r2] [r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1210120 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r5, r2] [r13, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1210121 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r5, r2] [r13, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1210122 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r5, r2] [r17, r13, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121020 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r5, r2] [r11, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1210210 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r5, r2] [r11, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1210211 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r5, r2] [r11, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1210212 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r5, r2] [r17, r11, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121022 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r5, r2] [r13, r11, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121100 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r5, r2] [r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121101 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r7, r5, r2] [r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211020 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r5, r2] [r13, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211021 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r7, r5, r2] [r13, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211022 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r5, r2] [r17, r13, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211100 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r5, r2] [r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211101 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r7, r5, r2] [r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12111020 :
    visit data seed go4 [r23, r29, r31] [r11, r7, r5, r2] [r17, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121110210 :
    visit data seed go4 [r29, r31] [r19, r11, r7, r5, r2] [r17, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121110211 :
    visit data seed go4 [r29, r31] [r23, r19, r11, r7, r5, r2] [r17, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121110212 :
    visit data seed go4 [r29, r31] [r19, r11, r7, r5, r2] [r23, r17, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12111022 :
    visit data seed go4 [r23, r29, r31] [r11, r7, r5, r2] [r19, r17, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211110 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r7, r5, r2] [r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211111 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r11, r7, r5, r2] [r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12111120 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r7, r5, r2] [r17, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12111121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r11, r7, r5, r2] [r17, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12111122 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r7, r5, r2] [r19, r17, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211120 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r5, r2] [r13, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12111210 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r7, r5, r2] [r13, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12111211 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r11, r7, r5, r2] [r13, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12111212 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r7, r5, r2] [r19, r13, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12111220 :
    visit data seed go4 [r23, r29, r31] [r11, r7, r5, r2] [r17, r13, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121112210 :
    visit data seed go4 [r29, r31] [r19, r11, r7, r5, r2] [r17, r13, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121112211 :
    visit data seed go4 [r29, r31] [r23, r19, r11, r7, r5, r2] [r17, r13, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121112212 :
    visit data seed go4 [r29, r31] [r19, r11, r7, r5, r2] [r23, r17, r13, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121112220 :
    visit data seed go4 [r29, r31] [r11, r7, r5, r2] [r19, r17, r13, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121112221 :
    visit data seed go4 [r29, r31] [r23, r11, r7, r5, r2] [r19, r17, r13, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211122220 :
    visit data seed go4 [r31] [r11, r7, r5, r2] [r23, r19, r17, r13, r3] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211122221 :
    visit data seed go4 [r31] [r29, r11, r7, r5, r2] [r23, r19, r17, r13, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211122222 :
    visit data seed go4 [r31] [r11, r7, r5, r2] [r29, r23, r19, r17, r13, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211200 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r5, r2] [r11, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211201 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r7, r5, r2] [r11, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211202 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r5, r2] [r17, r11, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12112100 :
    visit data seed go4 [r23, r29, r31] [r13, r7, r5, r2] [r11, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r17.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121121010 :
    visit data seed go4 [r29, r31] [r19, r13, r7, r5, r2] [r11, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r17.col)) (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121121011 :
    visit data seed go4 [r29, r31] [r23, r19, r13, r7, r5, r2] [r11, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121121012 :
    visit data seed go4 [r29, r31] [r19, r13, r7, r5, r2] [r23, r11, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12112102 :
    visit data seed go4 [r23, r29, r31] [r13, r7, r5, r2] [r19, r11, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12112110 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r7, r5, r2] [r11, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12112111 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r13, r7, r5, r2] [r11, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12112112 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r7, r5, r2] [r19, r11, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12112120 :
    visit data seed go4 [r23, r29, r31] [r13, r7, r5, r2] [r17, r11, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121121210 :
    visit data seed go4 [r29, r31] [r19, r13, r7, r5, r2] [r17, r11, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121121211 :
    visit data seed go4 [r29, r31] [r23, r19, r13, r7, r5, r2] [r17, r11, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121121212 :
    visit data seed go4 [r29, r31] [r19, r13, r7, r5, r2] [r23, r17, r11, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12112122 :
    visit data seed go4 [r23, r29, r31] [r13, r7, r5, r2] [r19, r17, r11, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211220 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r5, r2] [r13, r11, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12112210 :
    visit data seed go4 [r23, r29, r31] [r17, r7, r5, r2] [r13, r11, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12112211 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r7, r5, r2] [r13, r11, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12112212 :
    visit data seed go4 [r23, r29, r31] [r17, r7, r5, r2] [r19, r13, r11, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12112220 :
    visit data seed go4 [r23, r29, r31] [r7, r5, r2] [r17, r13, r11, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12112221 :
    visit data seed go4 [r23, r29, r31] [r19, r7, r5, r2] [r17, r13, r11, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12112222 :
    visit data seed go4 [r23, r29, r31] [r7, r5, r2] [r19, r17, r13, r11, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121200 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r5, r2] [r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212010 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r5, r2] [r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212011 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r5, r2] [r7, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12120120 :
    visit data seed go4 [r23, r29, r31] [r13, r5, r2] [r17, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12120121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r5, r2] [r17, r7, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12120122 :
    visit data seed go4 [r23, r29, r31] [r13, r5, r2] [r19, r17, r7, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212020 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r2] [r13, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12120210 :
    visit data seed go4 [r23, r29, r31] [r17, r5, r2] [r13, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12120211 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r5, r2] [r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12120212 :
    visit data seed go4 [r23, r29, r31] [r17, r5, r2] [r19, r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12120220 :
    visit data seed go4 [r23, r29, r31] [r5, r2] [r17, r13, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12120221 :
    visit data seed go4 [r23, r29, r31] [r19, r5, r2] [r17, r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12120222 :
    visit data seed go4 [r23, r29, r31] [r5, r2] [r19, r17, r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212100 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r5, r2] [r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212101 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r5, r2] [r7, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121020 :
    visit data seed go4 [r23, r29, r31] [r11, r5, r2] [r17, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121021 :
    visit data seed go4 [r23, r29, r31] [r19, r11, r5, r2] [r17, r7, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121022 :
    visit data seed go4 [r23, r29, r31] [r11, r5, r2] [r19, r17, r7, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212110 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r5, r2] [r7, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212111 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r11, r5, r2] [r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121120 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r5, r2] [r17, r7, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r11, r5, r2] [r17, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121122 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r5, r2] [r19, r17, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212120 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r5, r2] [r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121210 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r5, r2] [r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121211 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r11, r5, r2] [r13, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121212120 :
    visit data seed go4 [r29, r31] [r17, r11, r5, r2] [r19, r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121212121 :
    visit data seed go4 [r29, r31] [r23, r17, r11, r5, r2] [r19, r13, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121212122 :
    visit data seed go4 [r29, r31] [r17, r11, r5, r2] [r23, r19, r13, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121220 :
    visit data seed go4 [r23, r29, r31] [r11, r5, r2] [r17, r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121221 :
    visit data seed go4 [r23, r29, r31] [r19, r11, r5, r2] [r17, r13, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121222 :
    visit data seed go4 [r23, r29, r31] [r11, r5, r2] [r19, r17, r13, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212200 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r2] [r11, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122010 :
    visit data seed go4 [r23, r29, r31] [r17, r5, r2] [r11, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122011 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r5, r2] [r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122012 :
    visit data seed go4 [r23, r29, r31] [r17, r5, r2] [r19, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212202 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r2] [r17, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212210 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r5, r2] [r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122110 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r5, r2] [r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122111 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r13, r5, r2] [r11, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121221120 :
    visit data seed go4 [r29, r31] [r17, r13, r5, r2] [r19, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121221121 :
    visit data seed go4 [r29, r31] [r23, r17, r13, r5, r2] [r19, r11, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212211220 :
    visit data seed go4 [r31] [r17, r13, r5, r2] [r23, r19, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212211221 :
    visit data seed go4 [r31] [r29, r17, r13, r5, r2] [r23, r19, r11, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212211222 :
    visit data seed go4 [r31] [r17, r13, r5, r2] [r29, r23, r19, r11, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122120 :
    visit data seed go4 [r23, r29, r31] [r13, r5, r2] [r17, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r5, r2] [r17, r11, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122122 :
    visit data seed go4 [r23, r29, r31] [r13, r5, r2] [r19, r17, r11, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212220 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r2] [r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122210 :
    visit data seed go4 [r23, r29, r31] [r17, r5, r2] [r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121222110 :
    visit data seed go4 [r29, r31] [r19, r17, r5, r2] [r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121222111 :
    visit data seed go4 [r29, r31] [r23, r19, r17, r5, r2] [r13, r11, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212221120 :
    visit data seed go4 [r31] [r19, r17, r5, r2] [r23, r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122211210 :
    visit data seed go4 [] [r29, r19, r17, r5, r2] [r23, r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122211211 :
    visit data seed go4 [] [r31, r29, r19, r17, r5, r2] [r23, r13, r11, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122211212 :
    visit data seed go4 [] [r29, r19, r17, r5, r2] [r31, r23, r13, r11, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212221122 :
    visit data seed go4 [r31] [r19, r17, r5, r2] [r29, r23, r13, r11, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122212 :
    visit data seed go4 [r23, r29, r31] [r17, r5, r2] [r19, r13, r11, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212222 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r2] [r17, r13, r11, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122000 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r2] [r5, r3] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122001 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r2] [r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1220020 :
    visit data seed go4 [r19, r23, r29, r31] [r2] [r13, r5, r3] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1220021 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r2] [r13, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1220022 :
    visit data seed go4 [r19, r23, r29, r31] [r2] [r17, r13, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122010 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r2] [r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122011 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r2] [r5, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1220120 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r2] [r13, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1220121 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r2] [r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1220122 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r2] [r17, r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122020 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r2] [r11, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122021 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r2] [r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1220220 :
    visit data seed go4 [r19, r23, r29, r31] [r2] [r13, r11, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1220221 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r2] [r13, r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1220222 :
    visit data seed go4 [r19, r23, r29, r31] [r2] [r17, r13, r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221000 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r2] [r5, r3] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221001 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r7, r2] [r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221002 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r2] [r17, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221010 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r2] [r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221011 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r7, r2] [r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12210120 :
    visit data seed go4 [r23, r29, r31] [r13, r7, r2] [r17, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122101210 :
    visit data seed go4 [r29, r31] [r19, r13, r7, r2] [r17, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122101211 :
    visit data seed go4 [r29, r31] [r23, r19, r13, r7, r2] [r17, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122101212 :
    visit data seed go4 [r29, r31] [r19, r13, r7, r2] [r23, r17, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12210122 :
    visit data seed go4 [r23, r29, r31] [r13, r7, r2] [r19, r17, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221020 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r2] [r13, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12210210 :
    visit data seed go4 [r23, r29, r31] [r17, r7, r2] [r13, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12210211 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r7, r2] [r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12210212 :
    visit data seed go4 [r23, r29, r31] [r17, r7, r2] [r19, r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12210220 :
    visit data seed go4 [r23, r29, r31] [r7, r2] [r17, r13, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12210221 :
    visit data seed go4 [r23, r29, r31] [r19, r7, r2] [r17, r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122102220 :
    visit data seed go4 [r29, r31] [r7, r2] [r19, r17, r13, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122102221 :
    visit data seed go4 [r29, r31] [r23, r7, r2] [r19, r17, r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122102222 :
    visit data seed go4 [r29, r31] [r7, r2] [r23, r19, r17, r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221100 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r2] [r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221101 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r7, r2] [r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12211020 :
    visit data seed go4 [r23, r29, r31] [r11, r7, r2] [r17, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12211021 :
    visit data seed go4 [r23, r29, r31] [r19, r11, r7, r2] [r17, r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12211022 :
    visit data seed go4 [r23, r29, r31] [r11, r7, r2] [r19, r17, r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221110 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r7, r2] [r5, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221111 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r11, r7, r2] [r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12211120 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r7, r2] [r17, r5, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122111210 :
    visit data seed go4 [r29, r31] [r19, r13, r11, r7, r2] [r17, r5, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221112110 :
    visit data seed go4 [r31] [r23, r19, r13, r11, r7, r2] [r17, r5, r3] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12211121110 :
    visit data seed go4 [] [r29, r23, r19, r13, r11, r7, r2] [r17, r5, r3] (Nat.land startSet (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12211121111 :
    visit data seed go4 [] [r31, r29, r23, r19, r13, r11, r7, r2] [r17, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12211121112 :
    visit data seed go4 [] [r29, r23, r19, r13, r11, r7, r2] [r31, r17, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221112112 :
    visit data seed go4 [r31] [r23, r19, r13, r11, r7, r2] [r29, r17, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122111212 :
    visit data seed go4 [r29, r31] [r19, r13, r11, r7, r2] [r23, r17, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122111220 :
    visit data seed go4 [r29, r31] [r13, r11, r7, r2] [r19, r17, r5, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122111221 :
    visit data seed go4 [r29, r31] [r23, r13, r11, r7, r2] [r19, r17, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122111222 :
    visit data seed go4 [r29, r31] [r13, r11, r7, r2] [r23, r19, r17, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221120 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r2] [r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12211210 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r7, r2] [r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122112110 :
    visit data seed go4 [r29, r31] [r19, r17, r11, r7, r2] [r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122112111 :
    visit data seed go4 [r29, r31] [r23, r19, r17, r11, r7, r2] [r13, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122112112 :
    visit data seed go4 [r29, r31] [r19, r17, r11, r7, r2] [r23, r13, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122112120 :
    visit data seed go4 [r29, r31] [r17, r11, r7, r2] [r19, r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221121210 :
    visit data seed go4 [r31] [r23, r17, r11, r7, r2] [r19, r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221121211 :
    visit data seed go4 [r31] [r29, r23, r17, r11, r7, r2] [r19, r13, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221121212 :
    visit data seed go4 [r31] [r23, r17, r11, r7, r2] [r29, r19, r13, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122112122 :
    visit data seed go4 [r29, r31] [r17, r11, r7, r2] [r23, r19, r13, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12211220 :
    visit data seed go4 [r23, r29, r31] [r11, r7, r2] [r17, r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122112210 :
    visit data seed go4 [r29, r31] [r19, r11, r7, r2] [r17, r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122112211 :
    visit data seed go4 [r29, r31] [r23, r19, r11, r7, r2] [r17, r13, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122112212 :
    visit data seed go4 [r29, r31] [r19, r11, r7, r2] [r23, r17, r13, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122112220 :
    visit data seed go4 [r29, r31] [r11, r7, r2] [r19, r17, r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122112221 :
    visit data seed go4 [r29, r31] [r23, r11, r7, r2] [r19, r17, r13, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221122220 :
    visit data seed go4 [r31] [r11, r7, r2] [r23, r19, r17, r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221122221 :
    visit data seed go4 [r31] [r29, r11, r7, r2] [r23, r19, r17, r13, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12211222220 :
    visit data seed go4 [] [r11, r7, r2] [r29, r23, r19, r17, r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12211222221 :
    visit data seed go4 [] [r31, r11, r7, r2] [r29, r23, r19, r17, r13, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12211222222 :
    visit data seed go4 [] [r11, r7, r2] [r31, r29, r23, r19, r17, r13, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221200 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r2] [r11, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221201 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r7, r2] [r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221202 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r2] [r17, r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221210 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r2] [r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221211 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r7, r2] [r11, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12212120 :
    visit data seed go4 [r23, r29, r31] [r13, r7, r2] [r17, r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122121210 :
    visit data seed go4 [r29, r31] [r19, r13, r7, r2] [r17, r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122121211 :
    visit data seed go4 [r29, r31] [r23, r19, r13, r7, r2] [r17, r11, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122121212 :
    visit data seed go4 [r29, r31] [r19, r13, r7, r2] [r23, r17, r11, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122121220 :
    visit data seed go4 [r29, r31] [r13, r7, r2] [r19, r17, r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122121221 :
    visit data seed go4 [r29, r31] [r23, r13, r7, r2] [r19, r17, r11, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122121222 :
    visit data seed go4 [r29, r31] [r13, r7, r2] [r23, r19, r17, r11, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221220 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r2] [r13, r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12212210 :
    visit data seed go4 [r23, r29, r31] [r17, r7, r2] [r13, r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12212211 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r7, r2] [r13, r11, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12212212 :
    visit data seed go4 [r23, r29, r31] [r17, r7, r2] [r19, r13, r11, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12212220 :
    visit data seed go4 [r23, r29, r31] [r7, r2] [r17, r13, r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12212221 :
    visit data seed go4 [r23, r29, r31] [r19, r7, r2] [r17, r13, r11, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122122220 :
    visit data seed go4 [r29, r31] [r7, r2] [r19, r17, r13, r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221222210 :
    visit data seed go4 [r31] [r23, r7, r2] [r19, r17, r13, r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221222211 :
    visit data seed go4 [r31] [r29, r23, r7, r2] [r19, r17, r13, r11, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221222212 :
    visit data seed go4 [r31] [r23, r7, r2] [r29, r19, r17, r13, r11, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122122222 :
    visit data seed go4 [r29, r31] [r7, r2] [r23, r19, r17, r13, r11, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222000 :
    visit data seed go4 [r19, r23, r29, r31] [r2] [r7, r5, r3] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222001 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r2] [r7, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222002 :
    visit data seed go4 [r19, r23, r29, r31] [r2] [r17, r7, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222010 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r2] [r7, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222011 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r2] [r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12220120 :
    visit data seed go4 [r23, r29, r31] [r13, r2] [r17, r7, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12220121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r2] [r17, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122201220 :
    visit data seed go4 [r29, r31] [r13, r2] [r19, r17, r7, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122201221 :
    visit data seed go4 [r29, r31] [r23, r13, r2] [r19, r17, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122201222 :
    visit data seed go4 [r29, r31] [r13, r2] [r23, r19, r17, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222020 :
    visit data seed go4 [r19, r23, r29, r31] [r2] [r13, r7, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12220210 :
    visit data seed go4 [r23, r29, r31] [r17, r2] [r13, r7, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122202110 :
    visit data seed go4 [r29, r31] [r19, r17, r2] [r13, r7, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122202111 :
    visit data seed go4 [r29, r31] [r23, r19, r17, r2] [r13, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122202112 :
    visit data seed go4 [r29, r31] [r19, r17, r2] [r23, r13, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122202120 :
    visit data seed go4 [r29, r31] [r17, r2] [r19, r13, r7, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122202121 :
    visit data seed go4 [r29, r31] [r23, r17, r2] [r19, r13, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222021220 :
    visit data seed go4 [r31] [r17, r2] [r23, r19, r13, r7, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222021221 :
    visit data seed go4 [r31] [r29, r17, r2] [r23, r19, r13, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12220212220 :
    visit data seed go4 [] [r17, r2] [r29, r23, r19, r13, r7, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12220212221 :
    visit data seed go4 [] [r31, r17, r2] [r29, r23, r19, r13, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12220212222 :
    visit data seed go4 [] [r17, r2] [r31, r29, r23, r19, r13, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222022 :
    visit data seed go4 [r19, r23, r29, r31] [r2] [r17, r13, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222100 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r2] [r7, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12221010 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r2] [r7, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12221011 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r11, r2] [r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12221012 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r2] [r19, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12221020 :
    visit data seed go4 [r23, r29, r31] [r11, r2] [r17, r7, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12221021 :
    visit data seed go4 [r23, r29, r31] [r19, r11, r2] [r17, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122210220 :
    visit data seed go4 [r29, r31] [r11, r2] [r19, r17, r7, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122210221 :
    visit data seed go4 [r29, r31] [r23, r11, r2] [r19, r17, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222102220 :
    visit data seed go4 [r31] [r11, r2] [r23, r19, r17, r7, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222102221 :
    visit data seed go4 [r31] [r29, r11, r2] [r23, r19, r17, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12221022220 :
    visit data seed go4 [] [r11, r2] [r29, r23, r19, r17, r7, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12221022221 :
    visit data seed go4 [] [r31, r11, r2] [r29, r23, r19, r17, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12221022222 :
    visit data seed go4 [] [r11, r2] [r31, r29, r23, r19, r17, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222110 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r2] [r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12221110 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r11, r2] [r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12221111 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r13, r11, r2] [r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122211120 :
    visit data seed go4 [r29, r31] [r17, r13, r11, r2] [r19, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122211121 :
    visit data seed go4 [r29, r31] [r23, r17, r13, r11, r2] [r19, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122211122 :
    visit data seed go4 [r29, r31] [r17, r13, r11, r2] [r23, r19, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12221120 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r2] [r17, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122211210 :
    visit data seed go4 [r29, r31] [r19, r13, r11, r2] [r17, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122211211 :
    visit data seed go4 [r29, r31] [r23, r19, r13, r11, r2] [r17, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122211212 :
    visit data seed go4 [r29, r31] [r19, r13, r11, r2] [r23, r17, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122211220 :
    visit data seed go4 [r29, r31] [r13, r11, r2] [r19, r17, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122211221 :
    visit data seed go4 [r29, r31] [r23, r13, r11, r2] [r19, r17, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222112220 :
    visit data seed go4 [r31] [r13, r11, r2] [r23, r19, r17, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222112221 :
    visit data seed go4 [r31] [r29, r13, r11, r2] [r23, r19, r17, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12221122220 :
    visit data seed go4 [] [r13, r11, r2] [r29, r23, r19, r17, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12221122221 :
    visit data seed go4 [] [r31, r13, r11, r2] [r29, r23, r19, r17, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12221122222 :
    visit data seed go4 [] [r13, r11, r2] [r31, r29, r23, r19, r17, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222120 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r2] [r13, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12221210 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r2] [r13, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122212110 :
    visit data seed go4 [r29, r31] [r19, r17, r11, r2] [r13, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122212111 :
    visit data seed go4 [r29, r31] [r23, r19, r17, r11, r2] [r13, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122212112 :
    visit data seed go4 [r29, r31] [r19, r17, r11, r2] [r23, r13, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122212120 :
    visit data seed go4 [r29, r31] [r17, r11, r2] [r19, r13, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122212121 :
    visit data seed go4 [r29, r31] [r23, r17, r11, r2] [r19, r13, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222121220 :
    visit data seed go4 [r31] [r17, r11, r2] [r23, r19, r13, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222121221 :
    visit data seed go4 [r31] [r29, r17, r11, r2] [r23, r19, r13, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12221212220 :
    visit data seed go4 [] [r17, r11, r2] [r29, r23, r19, r13, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12221212221 :
    visit data seed go4 [] [r31, r17, r11, r2] [r29, r23, r19, r13, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12221212222 :
    visit data seed go4 [] [r17, r11, r2] [r31, r29, r23, r19, r13, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12221220 :
    visit data seed go4 [r23, r29, r31] [r11, r2] [r17, r13, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12221221 :
    visit data seed go4 [r23, r29, r31] [r19, r11, r2] [r17, r13, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12221222 :
    visit data seed go4 [r23, r29, r31] [r11, r2] [r19, r17, r13, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122220 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r2] [r11, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222210 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r2] [r11, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12222110 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r2] [r11, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12222111 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r13, r2] [r11, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12222112 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r2] [r19, r11, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12222120 :
    visit data seed go4 [r23, r29, r31] [r13, r2] [r17, r11, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12222121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r2] [r17, r11, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12222122 :
    visit data seed go4 [r23, r29, r31] [r13, r2] [r19, r17, r11, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222220 :
    visit data seed go4 [r19, r23, r29, r31] [r2] [r13, r11, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12222210 :
    visit data seed go4 [r23, r29, r31] [r17, r2] [r13, r11, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122222110 :
    visit data seed go4 [r29, r31] [r19, r17, r2] [r13, r11, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122222111 :
    visit data seed go4 [r29, r31] [r23, r19, r17, r2] [r13, r11, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222221120 :
    visit data seed go4 [r31] [r19, r17, r2] [r23, r13, r11, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12222211210 :
    visit data seed go4 [] [r29, r19, r17, r2] [r23, r13, r11, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12222211211 :
    visit data seed go4 [] [r31, r29, r19, r17, r2] [r23, r13, r11, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12222211212 :
    visit data seed go4 [] [r29, r19, r17, r2] [r31, r23, r13, r11, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222221122 :
    visit data seed go4 [r31] [r19, r17, r2] [r29, r23, r13, r11, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12222212 :
    visit data seed go4 [r23, r29, r31] [r17, r2] [r19, r13, r11, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222222 :
    visit data seed go4 [r19, r23, r29, r31] [r2] [r17, r13, r11, r7, r5, r3] startSet = true := by decide +kernel

theorem case100 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31] [r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r5.col)) = true :=
  branch case1000 case1001 case1002

theorem case10111 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r7, r5, r2] [] (Nat.land startSet (Nat.xor seed.all r3.col)) = true :=
  branch case101110 case101111 case101112

theorem case1011 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r7, r5, r2] [] (Nat.land startSet (Nat.xor seed.all r3.col)) = true :=
  branch case10110 case10111 case10112

theorem case1012 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r5, r2] [r7] (Nat.land startSet (Nat.xor seed.all r3.col)) = true :=
  branch case10120 case10121 case10122

theorem case101 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31] [r5, r2] [] (Nat.land startSet (Nat.xor seed.all r3.col)) = true :=
  branch case1010 case1011 case1012

theorem case102101 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r7, r2] [r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r11.col)) = true :=
  branch case1021010 case1021011 case1021012

theorem case10210 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r7, r2] [r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r11.col)) = true :=
  branch case102100 case102101 case102102

theorem case1021212 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r2] [r17, r11, r5] (Nat.land startSet (Nat.xor seed.all r3.col)) = true :=
  branch case10212120 case10212121 case10212122

theorem case102121 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r7, r2] [r11, r5] (Nat.land startSet (Nat.xor seed.all r3.col)) = true :=
  branch case1021210 case1021211 case1021212

theorem case10212 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r7, r2] [r11, r5] (Nat.land startSet (Nat.xor seed.all r3.col)) = true :=
  branch case102120 case102121 case102122

theorem case1021 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r7, r2] [r5] (Nat.land startSet (Nat.xor seed.all r3.col)) = true :=
  branch case10210 case10211 case10212

theorem case10222 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r2] [r11, r7, r5] (Nat.land startSet (Nat.xor seed.all r3.col)) = true :=
  branch case102220 case102221 case102222

theorem case1022 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r2] [r7, r5] (Nat.land startSet (Nat.xor seed.all r3.col)) = true :=
  branch case10220 case10221 case10222

theorem case102 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31] [r2] [r5] (Nat.land startSet (Nat.xor seed.all r3.col)) = true :=
  branch case1020 case1021 case1022

theorem case10 :
    visit data seed go4 [r5, r7, r11, r13, r17, r19, r23, r29, r31] [r2] [] (Nat.land startSet (Nat.xor seed.all r3.col)) = true :=
  branch case100 case101 case102

theorem case11001 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r3, r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) = true :=
  branch case110010 case110011 case110012

theorem case11002 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r3, r2] [r11] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) = true :=
  branch case110020 case110021 case110022

theorem case1100 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r3, r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) = true :=
  branch case11000 case11001 case11002

theorem case11010 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r7, r3, r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) = true :=
  branch case110100 case110101 case110102

theorem case1101112211 :
    visit data seed go4 [r31] [r29, r23, r13, r11, r7, r3, r2] [r19, r17] (Nat.land startSet (Nat.xor seed.all r5.col)) = true :=
  branch case11011122110 case11011122111 case11011122112

theorem case110111221 :
    visit data seed go4 [r29, r31] [r23, r13, r11, r7, r3, r2] [r19, r17] (Nat.land startSet (Nat.xor seed.all r5.col)) = true :=
  branch case1101112210 case1101112211 case1101112212

theorem case11011122 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r7, r3, r2] [r19, r17] (Nat.land startSet (Nat.xor seed.all r5.col)) = true :=
  branch case110111220 case110111221 case110111222

theorem case1101112 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r7, r3, r2] [r17] (Nat.land startSet (Nat.xor seed.all r5.col)) = true :=
  branch case11011120 case11011121 case11011122

theorem case110111 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r7, r3, r2] [] (Nat.land startSet (Nat.xor seed.all r5.col)) = true :=
  branch case1101110 case1101111 case1101112

theorem case110112 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r7, r3, r2] [r13] (Nat.land startSet (Nat.xor seed.all r5.col)) = true :=
  branch case1101120 case1101121 case1101122

theorem case11011 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r7, r3, r2] [] (Nat.land startSet (Nat.xor seed.all r5.col)) = true :=
  branch case110110 case110111 case110112

theorem case11012 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r7, r3, r2] [r11] (Nat.land startSet (Nat.xor seed.all r5.col)) = true :=
  branch case110120 case110121 case110122

theorem case1101 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r7, r3, r2] [] (Nat.land startSet (Nat.xor seed.all r5.col)) = true :=
  branch case11010 case11011 case11012

theorem case11020 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r3, r2] [r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) = true :=
  branch case110200 case110201 case110202

theorem case110211 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r3, r2] [r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true :=
  branch case1102110 case1102111 case1102112

theorem case110212 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r3, r2] [r13, r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true :=
  branch case1102120 case1102121 case1102122

theorem case11021 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r3, r2] [r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true :=
  branch case110210 case110211 case110212

theorem case110221 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r3, r2] [r11, r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true :=
  branch case1102210 case1102211 case1102212

theorem case11022 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r3, r2] [r11, r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true :=
  branch case110220 case110221 case110222

theorem case1102 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r3, r2] [r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true :=
  branch case11020 case11021 case11022

theorem case110 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31] [r3, r2] [] (Nat.land startSet (Nat.xor seed.all r5.col)) = true :=
  branch case1100 case1101 case1102

theorem case11101 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r5, r3, r2] [] (Nat.land startSet (Nat.xor seed.all r7.col)) = true :=
  branch case111010 case111011 case111012

theorem case111020 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r5, r3, r2] [r11] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r13.col)) = true :=
  branch case1110200 case1110201 case1110202

theorem case111021 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r5, r3, r2] [r11] (Nat.land startSet (Nat.xor seed.all r7.col)) = true :=
  branch case1110210 case1110211 case1110212

theorem case111022 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r5, r3, r2] [r13, r11] (Nat.land startSet (Nat.xor seed.all r7.col)) = true :=
  branch case1110220 case1110221 case1110222

theorem case11102 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r5, r3, r2] [r11] (Nat.land startSet (Nat.xor seed.all r7.col)) = true :=
  branch case111020 case111021 case111022

theorem case1110 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r5, r3, r2] [] (Nat.land startSet (Nat.xor seed.all r7.col)) = true :=
  branch case11100 case11101 case11102

theorem case1111022 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r5, r3, r2] [r17, r13] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case11110220 case11110221 case11110222

theorem case111102 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r5, r3, r2] [r13] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case1111020 case1111021 case1111022

theorem case11110 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r7, r5, r3, r2] [] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case111100 case111101 case111102

theorem case1111112122 :
    visit data seed go4 [r31] [r19, r13, r11, r7, r5, r3, r2] [r29, r23, r17] startSet = true :=
  branch case11111121220 case11111121221 case11111121222

theorem case111111212 :
    visit data seed go4 [r29, r31] [r19, r13, r11, r7, r5, r3, r2] [r23, r17] startSet = true :=
  branch case1111112120 case1111112121 case1111112122

theorem case11111121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r11, r7, r5, r3, r2] [r17] startSet = true :=
  branch case111111210 case111111211 case111111212

theorem case1111112 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r7, r5, r3, r2] [r17] startSet = true :=
  branch case11111120 case11111121 case11111122

theorem case111111 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r7, r5, r3, r2] [] startSet = true :=
  branch case1111110 case1111111 case1111112

theorem case11111210 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r7, r5, r3, r2] [r13] (Nat.land startSet (Nat.xor seed.all r19.col)) = true :=
  branch case111112100 case111112101 case111112102

theorem case11111212 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r7, r5, r3, r2] [r19, r13] startSet = true :=
  branch case111112120 case111112121 case111112122

theorem case1111121 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r7, r5, r3, r2] [r13] startSet = true :=
  branch case11111210 case11111211 case11111212

theorem case1111122 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r5, r3, r2] [r17, r13] startSet = true :=
  branch case11111220 case11111221 case11111222

theorem case111112 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r7, r5, r3, r2] [r13] startSet = true :=
  branch case1111120 case1111121 case1111122

theorem case11111 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r7, r5, r3, r2] [] startSet = true :=
  branch case111110 case111111 case111112

theorem case1111202 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r5, r3, r2] [r17, r11] (Nat.land startSet (Nat.xor seed.all r13.col)) = true :=
  branch case11112020 case11112021 case11112022

theorem case111120 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r5, r3, r2] [r11] (Nat.land startSet (Nat.xor seed.all r13.col)) = true :=
  branch case1111200 case1111201 case1111202

theorem case111121210 :
    visit data seed go4 [r29, r31] [r19, r13, r7, r5, r3, r2] [r17, r11] (Nat.land startSet (Nat.xor seed.all r23.col)) = true :=
  branch case1111212100 case1111212101 case1111212102

theorem case1111212122 :
    visit data seed go4 [r31] [r19, r13, r7, r5, r3, r2] [r29, r23, r17, r11] startSet = true :=
  branch case11112121220 case11112121221 case11112121222

theorem case111121212 :
    visit data seed go4 [r29, r31] [r19, r13, r7, r5, r3, r2] [r23, r17, r11] startSet = true :=
  branch case1111212120 case1111212121 case1111212122

theorem case11112121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r7, r5, r3, r2] [r17, r11] startSet = true :=
  branch case111121210 case111121211 case111121212

theorem case1111212 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r5, r3, r2] [r17, r11] startSet = true :=
  branch case11112120 case11112121 case11112122

theorem case111121 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r7, r5, r3, r2] [r11] startSet = true :=
  branch case1111210 case1111211 case1111212

theorem case1111222212 :
    visit data seed go4 [r31] [r23, r7, r5, r3, r2] [r29, r19, r17, r13, r11] startSet = true :=
  branch case11112222120 case11112222121 case11112222122

theorem case111122221 :
    visit data seed go4 [r29, r31] [r23, r7, r5, r3, r2] [r19, r17, r13, r11] startSet = true :=
  branch case1111222210 case1111222211 case1111222212

theorem case11112222 :
    visit data seed go4 [r23, r29, r31] [r7, r5, r3, r2] [r19, r17, r13, r11] startSet = true :=
  branch case111122220 case111122221 case111122222

theorem case1111222 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r5, r3, r2] [r17, r13, r11] startSet = true :=
  branch case11112220 case11112221 case11112222

theorem case111122 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r5, r3, r2] [r13, r11] startSet = true :=
  branch case1111220 case1111221 case1111222

theorem case11112 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r7, r5, r3, r2] [r11] startSet = true :=
  branch case111120 case111121 case111122

theorem case1111 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r7, r5, r3, r2] [] startSet = true :=
  branch case11110 case11111 case11112

theorem case111200 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r5, r3, r2] [r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true :=
  branch case1112000 case1112001 case1112002

theorem case1112012 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r5, r3, r2] [r17, r7] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case11120120 case11120121 case11120122

theorem case111201 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r5, r3, r2] [r7] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case1112010 case1112011 case1112012

theorem case1112022 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r3, r2] [r17, r13, r7] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case11120220 case11120221 case11120222

theorem case111202 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r5, r3, r2] [r13, r7] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case1112020 case1112021 case1112022

theorem case11120 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r5, r3, r2] [r7] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case111200 case111201 case111202

theorem case111210 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r5, r3, r2] [r7] (Nat.land startSet (Nat.xor seed.all r13.col)) = true :=
  branch case1112100 case1112101 case1112102

theorem case1112112110 :
    visit data seed go4 [r31] [r23, r19, r13, r11, r5, r3, r2] [r17, r7] (Nat.land startSet (Nat.xor seed.all r29.col)) = true :=
  branch case11121121100 case11121121101 case11121121102

theorem case1112112112 :
    visit data seed go4 [r31] [r23, r19, r13, r11, r5, r3, r2] [r29, r17, r7] startSet = true :=
  branch case11121121120 case11121121121 case11121121122

theorem case111211211 :
    visit data seed go4 [r29, r31] [r23, r19, r13, r11, r5, r3, r2] [r17, r7] startSet = true :=
  branch case1112112110 case1112112111 case1112112112

theorem case11121121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r11, r5, r3, r2] [r17, r7] startSet = true :=
  branch case111211210 case111211211 case111211212

theorem case111211221 :
    visit data seed go4 [r29, r31] [r23, r13, r11, r5, r3, r2] [r19, r17, r7] startSet = true :=
  branch case1112112210 case1112112211 case1112112212

theorem case11121122 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r5, r3, r2] [r19, r17, r7] startSet = true :=
  branch case111211220 case111211221 case111211222

theorem case1112112 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r5, r3, r2] [r17, r7] startSet = true :=
  branch case11121120 case11121121 case11121122

theorem case111211 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r5, r3, r2] [r7] startSet = true :=
  branch case1112110 case1112111 case1112112

theorem case11121212 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r5, r3, r2] [r19, r13, r7] startSet = true :=
  branch case111212120 case111212121 case111212122

theorem case1112121 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r5, r3, r2] [r13, r7] startSet = true :=
  branch case11121210 case11121211 case11121212

theorem case11121222 :
    visit data seed go4 [r23, r29, r31] [r11, r5, r3, r2] [r19, r17, r13, r7] startSet = true :=
  branch case111212220 case111212221 case111212222

theorem case1112122 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r5, r3, r2] [r17, r13, r7] startSet = true :=
  branch case11121220 case11121221 case11121222

theorem case111212 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r5, r3, r2] [r13, r7] startSet = true :=
  branch case1112120 case1112121 case1112122

theorem case11121 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r5, r3, r2] [r7] startSet = true :=
  branch case111210 case111211 case111212

theorem case1112202 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r3, r2] [r17, r11, r7] (Nat.land startSet (Nat.xor seed.all r13.col)) = true :=
  branch case11122020 case11122021 case11122022

theorem case111220 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r5, r3, r2] [r11, r7] (Nat.land startSet (Nat.xor seed.all r13.col)) = true :=
  branch case1112200 case1112201 case1112202

theorem case1112210 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r5, r3, r2] [r11, r7] (Nat.land startSet (Nat.xor seed.all r17.col)) = true :=
  branch case11122100 case11122101 case11122102

theorem case1112211221 :
    visit data seed go4 [r31] [r29, r17, r13, r5, r3, r2] [r23, r19, r11, r7] startSet = true :=
  branch case11122112210 case11122112211 case11122112212

theorem case111221122 :
    visit data seed go4 [r29, r31] [r17, r13, r5, r3, r2] [r23, r19, r11, r7] startSet = true :=
  branch case1112211220 case1112211221 case1112211222

theorem case11122112 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r5, r3, r2] [r19, r11, r7] startSet = true :=
  branch case111221120 case111221121 case111221122

theorem case1112211 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r5, r3, r2] [r11, r7] startSet = true :=
  branch case11122110 case11122111 case11122112

theorem case1112212121 :
    visit data seed go4 [r31] [r29, r19, r13, r5, r3, r2] [r23, r17, r11, r7] startSet = true :=
  branch case11122121210 case11122121211 case11122121212

theorem case111221212 :
    visit data seed go4 [r29, r31] [r19, r13, r5, r3, r2] [r23, r17, r11, r7] startSet = true :=
  branch case1112212120 case1112212121 case1112212122

theorem case11122121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r5, r3, r2] [r17, r11, r7] startSet = true :=
  branch case111221210 case111221211 case111221212

theorem case11122122 :
    visit data seed go4 [r23, r29, r31] [r13, r5, r3, r2] [r19, r17, r11, r7] startSet = true :=
  branch case111221220 case111221221 case111221222

theorem case1112212 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r5, r3, r2] [r17, r11, r7] startSet = true :=
  branch case11122120 case11122121 case11122122

theorem case111221 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r5, r3, r2] [r11, r7] startSet = true :=
  branch case1112210 case1112211 case1112212

theorem case1112221 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r5, r3, r2] [r13, r11, r7] startSet = true :=
  branch case11122210 case11122211 case11122212

theorem case11122220 :
    visit data seed go4 [r23, r29, r31] [r5, r3, r2] [r17, r13, r11, r7] (Nat.land startSet (Nat.xor seed.all r19.col)) = true :=
  branch case111222200 case111222201 case111222202

theorem case1112222212 :
    visit data seed go4 [r31] [r23, r5, r3, r2] [r29, r19, r17, r13, r11, r7] startSet = true :=
  branch case11122222120 case11122222121 case11122222122

theorem case111222221 :
    visit data seed go4 [r29, r31] [r23, r5, r3, r2] [r19, r17, r13, r11, r7] startSet = true :=
  branch case1112222210 case1112222211 case1112222212

theorem case11122222 :
    visit data seed go4 [r23, r29, r31] [r5, r3, r2] [r19, r17, r13, r11, r7] startSet = true :=
  branch case111222220 case111222221 case111222222

theorem case1112222 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r3, r2] [r17, r13, r11, r7] startSet = true :=
  branch case11122220 case11122221 case11122222

theorem case111222 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r5, r3, r2] [r13, r11, r7] startSet = true :=
  branch case1112220 case1112221 case1112222

theorem case11122 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r5, r3, r2] [r11, r7] startSet = true :=
  branch case111220 case111221 case111222

theorem case1112 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r5, r3, r2] [r7] startSet = true :=
  branch case11120 case11121 case11122

theorem case111 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31] [r5, r3, r2] [] startSet = true :=
  branch case1110 case1111 case1112

theorem case11200 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r3, r2] [r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) = true :=
  branch case112000 case112001 case112002

theorem case112011 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r3, r2] [r5] (Nat.land startSet (Nat.xor seed.all r7.col)) = true :=
  branch case1120110 case1120111 case1120112

theorem case11201 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r3, r2] [r5] (Nat.land startSet (Nat.xor seed.all r7.col)) = true :=
  branch case112010 case112011 case112012

theorem case112020 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r3, r2] [r11, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r13.col)) = true :=
  branch case1120200 case1120201 case1120202

theorem case1120211 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r3, r2] [r11, r5] (Nat.land startSet (Nat.xor seed.all r7.col)) = true :=
  branch case11202110 case11202111 case11202112

theorem case112021 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r3, r2] [r11, r5] (Nat.land startSet (Nat.xor seed.all r7.col)) = true :=
  branch case1120210 case1120211 case1120212

theorem case112022 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r3, r2] [r13, r11, r5] (Nat.land startSet (Nat.xor seed.all r7.col)) = true :=
  branch case1120220 case1120221 case1120222

theorem case11202 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r3, r2] [r11, r5] (Nat.land startSet (Nat.xor seed.all r7.col)) = true :=
  branch case112020 case112021 case112022

theorem case1120 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r3, r2] [r5] (Nat.land startSet (Nat.xor seed.all r7.col)) = true :=
  branch case11200 case11201 case11202

theorem case1121011 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r7, r3, r2] [r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case11210110 case11210111 case11210112

theorem case112101 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r7, r3, r2] [r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case1121010 case1121011 case1121012

theorem case112102 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r3, r2] [r13, r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case1121020 case1121021 case1121022

theorem case11210 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r7, r3, r2] [r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case112100 case112101 case112102

theorem case112110 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r7, r3, r2] [r5] (Nat.land startSet (Nat.xor seed.all r13.col)) = true :=
  branch case1121100 case1121101 case1121102

theorem case1121110 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r7, r3, r2] [r5] (Nat.land startSet (Nat.xor seed.all r17.col)) = true :=
  branch case11211100 case11211101 case11211102

theorem case1121111212 :
    visit data seed go4 [r31] [r23, r17, r13, r11, r7, r3, r2] [r29, r19, r5] startSet = true :=
  branch case11211112120 case11211112121 case11211112122

theorem case112111121 :
    visit data seed go4 [r29, r31] [r23, r17, r13, r11, r7, r3, r2] [r19, r5] startSet = true :=
  branch case1121111210 case1121111211 case1121111212

theorem case11211112 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r11, r7, r3, r2] [r19, r5] startSet = true :=
  branch case112111120 case112111121 case112111122

theorem case1121111 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r11, r7, r3, r2] [r5] startSet = true :=
  branch case11211110 case11211111 case11211112

theorem case1121112211 :
    visit data seed go4 [r31] [r29, r23, r13, r11, r7, r3, r2] [r19, r17, r5] startSet = true :=
  branch case11211122110 case11211122111 case11211122112

theorem case112111221 :
    visit data seed go4 [r29, r31] [r23, r13, r11, r7, r3, r2] [r19, r17, r5] startSet = true :=
  branch case1121112210 case1121112211 case1121112212

theorem case11211122 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r7, r3, r2] [r19, r17, r5] startSet = true :=
  branch case112111220 case112111221 case112111222

theorem case1121112 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r7, r3, r2] [r17, r5] startSet = true :=
  branch case11211120 case11211121 case11211122

theorem case112111 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r7, r3, r2] [r5] startSet = true :=
  branch case1121110 case1121111 case1121112

theorem case112112121 :
    visit data seed go4 [r29, r31] [r23, r17, r11, r7, r3, r2] [r19, r13, r5] startSet = true :=
  branch case1121121210 case1121121211 case1121121212

theorem case11211212 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r7, r3, r2] [r19, r13, r5] startSet = true :=
  branch case112112120 case112112121 case112112122

theorem case1121121 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r7, r3, r2] [r13, r5] startSet = true :=
  branch case11211210 case11211211 case11211212

theorem case11211222 :
    visit data seed go4 [r23, r29, r31] [r11, r7, r3, r2] [r19, r17, r13, r5] startSet = true :=
  branch case112112220 case112112221 case112112222

theorem case1121122 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r3, r2] [r17, r13, r5] startSet = true :=
  branch case11211220 case11211221 case11211222

theorem case112112 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r7, r3, r2] [r13, r5] startSet = true :=
  branch case1121120 case1121121 case1121122

theorem case11211 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r7, r3, r2] [r5] startSet = true :=
  branch case112110 case112111 case112112

theorem case112120 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r3, r2] [r11, r5] (Nat.land startSet (Nat.xor seed.all r13.col)) = true :=
  branch case1121200 case1121201 case1121202

theorem case11212112 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r7, r3, r2] [r19, r11, r5] startSet = true :=
  branch case112121120 case112121121 case112121122

theorem case1121211 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r7, r3, r2] [r11, r5] startSet = true :=
  branch case11212110 case11212111 case11212112

theorem case1121212 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r3, r2] [r17, r11, r5] startSet = true :=
  branch case11212120 case11212121 case11212122

theorem case112121 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r7, r3, r2] [r11, r5] startSet = true :=
  branch case1121210 case1121211 case1121212

theorem case11212212 :
    visit data seed go4 [r23, r29, r31] [r17, r7, r3, r2] [r19, r13, r11, r5] startSet = true :=
  branch case112122120 case112122121 case112122122

theorem case1121221 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r7, r3, r2] [r13, r11, r5] startSet = true :=
  branch case11212210 case11212211 case11212212

theorem case112122 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r3, r2] [r13, r11, r5] startSet = true :=
  branch case1121220 case1121221 case1121222

theorem case11212 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r7, r3, r2] [r11, r5] startSet = true :=
  branch case112120 case112121 case112122

theorem case1121 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r7, r3, r2] [r5] startSet = true :=
  branch case11210 case11211 case11212

theorem case112200 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r3, r2] [r7, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true :=
  branch case1122000 case1122001 case1122002

theorem case1122012 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r3, r2] [r17, r7, r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case11220120 case11220121 case11220122

theorem case112201 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r3, r2] [r7, r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case1122010 case1122011 case1122012

theorem case1122021 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r3, r2] [r13, r7, r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case11220210 case11220211 case11220212

theorem case112202 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r3, r2] [r13, r7, r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case1122020 case1122021 case1122022

theorem case11220 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r3, r2] [r7, r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case112200 case112201 case112202

theorem case112210 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r3, r2] [r7, r5] (Nat.land startSet (Nat.xor seed.all r13.col)) = true :=
  branch case1122100 case1122101 case1122102

theorem case1122110 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r3, r2] [r7, r5] (Nat.land startSet (Nat.xor seed.all r17.col)) = true :=
  branch case11221100 case11221101 case11221102

theorem case11221112 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r11, r3, r2] [r19, r7, r5] startSet = true :=
  branch case112211120 case112211121 case112211122

theorem case1122111 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r11, r3, r2] [r7, r5] startSet = true :=
  branch case11221110 case11221111 case11221112

theorem case11221121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r11, r3, r2] [r17, r7, r5] startSet = true :=
  branch case112211210 case112211211 case112211212

theorem case11221122 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r3, r2] [r19, r17, r7, r5] startSet = true :=
  branch case112211220 case112211221 case112211222

theorem case1122112 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r3, r2] [r17, r7, r5] startSet = true :=
  branch case11221120 case11221121 case11221122

theorem case112211 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r3, r2] [r7, r5] startSet = true :=
  branch case1122110 case1122111 case1122112

theorem case1122122 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r3, r2] [r17, r13, r7, r5] startSet = true :=
  branch case11221220 case11221221 case11221222

theorem case112212 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r3, r2] [r13, r7, r5] startSet = true :=
  branch case1122120 case1122121 case1122122

theorem case11221 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r3, r2] [r7, r5] startSet = true :=
  branch case112210 case112211 case112212

theorem case112220 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r3, r2] [r11, r7, r5] (Nat.land startSet (Nat.xor seed.all r13.col)) = true :=
  branch case1122200 case1122201 case1122202

theorem case11222112 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r3, r2] [r19, r11, r7, r5] startSet = true :=
  branch case112221120 case112221121 case112221122

theorem case1122211 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r3, r2] [r11, r7, r5] startSet = true :=
  branch case11222110 case11222111 case11222112

theorem case11222121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r3, r2] [r17, r11, r7, r5] startSet = true :=
  branch case112221210 case112221211 case112221212

theorem case1122212 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r3, r2] [r17, r11, r7, r5] startSet = true :=
  branch case11222120 case11222121 case11222122

theorem case112221 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r3, r2] [r11, r7, r5] startSet = true :=
  branch case1122210 case1122211 case1122212

theorem case1122221121 :
    visit data seed go4 [r31] [r29, r19, r17, r3, r2] [r23, r13, r11, r7, r5] startSet = true :=
  branch case11222211210 case11222211211 case11222211212

theorem case112222112 :
    visit data seed go4 [r29, r31] [r19, r17, r3, r2] [r23, r13, r11, r7, r5] startSet = true :=
  branch case1122221120 case1122221121 case1122221122

theorem case11222211 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r3, r2] [r13, r11, r7, r5] startSet = true :=
  branch case112222110 case112222111 case112222112

theorem case1122221 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r3, r2] [r13, r11, r7, r5] startSet = true :=
  branch case11222210 case11222211 case11222212

theorem case112222 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r3, r2] [r13, r11, r7, r5] startSet = true :=
  branch case1122220 case1122221 case1122222

theorem case11222 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r3, r2] [r11, r7, r5] startSet = true :=
  branch case112220 case112221 case112222

theorem case1122 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r3, r2] [r7, r5] startSet = true :=
  branch case11220 case11221 case11222

theorem case112 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31] [r3, r2] [r5] startSet = true :=
  branch case1120 case1121 case1122

theorem case11 :
    visit data seed go4 [r5, r7, r11, r13, r17, r19, r23, r29, r31] [r3, r2] [] startSet = true :=
  branch case110 case111 case112

theorem case12002 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r2] [r11, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) = true :=
  branch case120020 case120021 case120022

theorem case1200 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r2] [r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) = true :=
  branch case12000 case12001 case12002

theorem case12010 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r7, r2] [r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) = true :=
  branch case120100 case120101 case120102

theorem case1201112 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r7, r2] [r17, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true :=
  branch case12011120 case12011121 case12011122

theorem case120111 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r7, r2] [r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true :=
  branch case1201110 case1201111 case1201112

theorem case120112 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r7, r2] [r13, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true :=
  branch case1201120 case1201121 case1201122

theorem case12011 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r7, r2] [r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true :=
  branch case120110 case120111 case120112

theorem case120121 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r7, r2] [r11, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true :=
  branch case1201210 case1201211 case1201212

theorem case120122 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r2] [r13, r11, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true :=
  branch case1201220 case1201221 case1201222

theorem case12012 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r7, r2] [r11, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true :=
  branch case120120 case120121 case120122

theorem case1201 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r7, r2] [r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true :=
  branch case12010 case12011 case12012

theorem case12020 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r2] [r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) = true :=
  branch case120200 case120201 case120202

theorem case120211 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r2] [r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true :=
  branch case1202110 case1202111 case1202112

theorem case1202121 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r2] [r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true :=
  branch case12021210 case12021211 case12021212

theorem case120212 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r2] [r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true :=
  branch case1202120 case1202121 case1202122

theorem case12021 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r2] [r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true :=
  branch case120210 case120211 case120212

theorem case12022 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r2] [r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true :=
  branch case120220 case120221 case120222

theorem case1202 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r2] [r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true :=
  branch case12020 case12021 case12022

theorem case120 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31] [r2] [r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true :=
  branch case1200 case1201 case1202

theorem case12100 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r5, r2] [r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) = true :=
  branch case121000 case121001 case121002

theorem case121012 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r5, r2] [r13, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true :=
  branch case1210120 case1210121 case1210122

theorem case12101 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r5, r2] [r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true :=
  branch case121010 case121011 case121012

theorem case121021 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r5, r2] [r11, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true :=
  branch case1210210 case1210211 case1210212

theorem case12102 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r5, r2] [r11, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true :=
  branch case121020 case121021 case121022

theorem case1210 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r5, r2] [r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true :=
  branch case12100 case12101 case12102

theorem case121102 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r5, r2] [r13, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case1211020 case1211021 case1211022

theorem case12110 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r7, r5, r2] [r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case121100 case121101 case121102

theorem case12111021 :
    visit data seed go4 [r23, r29, r31] [r19, r11, r7, r5, r2] [r17, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true :=
  branch case121110210 case121110211 case121110212

theorem case1211102 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r5, r2] [r17, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true :=
  branch case12111020 case12111021 case12111022

theorem case121110 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r7, r5, r2] [r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true :=
  branch case1211100 case1211101 case1211102

theorem case1211112 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r7, r5, r2] [r17, r3] startSet = true :=
  branch case12111120 case12111121 case12111122

theorem case121111 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r7, r5, r2] [r3] startSet = true :=
  branch case1211110 case1211111 case1211112

theorem case1211121 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r7, r5, r2] [r13, r3] startSet = true :=
  branch case12111210 case12111211 case12111212

theorem case12111221 :
    visit data seed go4 [r23, r29, r31] [r19, r11, r7, r5, r2] [r17, r13, r3] startSet = true :=
  branch case121112210 case121112211 case121112212

theorem case121112222 :
    visit data seed go4 [r29, r31] [r11, r7, r5, r2] [r23, r19, r17, r13, r3] startSet = true :=
  branch case1211122220 case1211122221 case1211122222

theorem case12111222 :
    visit data seed go4 [r23, r29, r31] [r11, r7, r5, r2] [r19, r17, r13, r3] startSet = true :=
  branch case121112220 case121112221 case121112222

theorem case1211122 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r5, r2] [r17, r13, r3] startSet = true :=
  branch case12111220 case12111221 case12111222

theorem case121112 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r7, r5, r2] [r13, r3] startSet = true :=
  branch case1211120 case1211121 case1211122

theorem case12111 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r7, r5, r2] [r3] startSet = true :=
  branch case121110 case121111 case121112

theorem case121120 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r5, r2] [r11, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true :=
  branch case1211200 case1211201 case1211202

theorem case12112101 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r7, r5, r2] [r11, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true :=
  branch case121121010 case121121011 case121121012

theorem case1211210 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r5, r2] [r11, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true :=
  branch case12112100 case12112101 case12112102

theorem case1211211 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r7, r5, r2] [r11, r3] startSet = true :=
  branch case12112110 case12112111 case12112112

theorem case12112121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r7, r5, r2] [r17, r11, r3] startSet = true :=
  branch case121121210 case121121211 case121121212

theorem case1211212 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r5, r2] [r17, r11, r3] startSet = true :=
  branch case12112120 case12112121 case12112122

theorem case121121 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r7, r5, r2] [r11, r3] startSet = true :=
  branch case1211210 case1211211 case1211212

theorem case1211221 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r7, r5, r2] [r13, r11, r3] startSet = true :=
  branch case12112210 case12112211 case12112212

theorem case1211222 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r5, r2] [r17, r13, r11, r3] startSet = true :=
  branch case12112220 case12112221 case12112222

theorem case121122 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r5, r2] [r13, r11, r3] startSet = true :=
  branch case1211220 case1211221 case1211222

theorem case12112 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r7, r5, r2] [r11, r3] startSet = true :=
  branch case121120 case121121 case121122

theorem case1211 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r7, r5, r2] [r3] startSet = true :=
  branch case12110 case12111 case12112

theorem case1212012 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r5, r2] [r17, r7, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case12120120 case12120121 case12120122

theorem case121201 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r5, r2] [r7, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case1212010 case1212011 case1212012

theorem case1212021 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r5, r2] [r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case12120210 case12120211 case12120212

theorem case1212022 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r2] [r17, r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case12120220 case12120221 case12120222

theorem case121202 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r5, r2] [r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case1212020 case1212021 case1212022

theorem case12120 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r5, r2] [r7, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case121200 case121201 case121202

theorem case1212102 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r5, r2] [r17, r7, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true :=
  branch case12121020 case12121021 case12121022

theorem case121210 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r5, r2] [r7, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true :=
  branch case1212100 case1212101 case1212102

theorem case1212112 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r5, r2] [r17, r7, r3] startSet = true :=
  branch case12121120 case12121121 case12121122

theorem case121211 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r5, r2] [r7, r3] startSet = true :=
  branch case1212110 case1212111 case1212112

theorem case12121212 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r5, r2] [r19, r13, r7, r3] startSet = true :=
  branch case121212120 case121212121 case121212122

theorem case1212121 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r5, r2] [r13, r7, r3] startSet = true :=
  branch case12121210 case12121211 case12121212

theorem case1212122 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r5, r2] [r17, r13, r7, r3] startSet = true :=
  branch case12121220 case12121221 case12121222

theorem case121212 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r5, r2] [r13, r7, r3] startSet = true :=
  branch case1212120 case1212121 case1212122

theorem case12121 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r5, r2] [r7, r3] startSet = true :=
  branch case121210 case121211 case121212

theorem case1212201 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r5, r2] [r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true :=
  branch case12122010 case12122011 case12122012

theorem case121220 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r5, r2] [r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true :=
  branch case1212200 case1212201 case1212202

theorem case121221122 :
    visit data seed go4 [r29, r31] [r17, r13, r5, r2] [r23, r19, r11, r7, r3] startSet = true :=
  branch case1212211220 case1212211221 case1212211222

theorem case12122112 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r5, r2] [r19, r11, r7, r3] startSet = true :=
  branch case121221120 case121221121 case121221122

theorem case1212211 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r5, r2] [r11, r7, r3] startSet = true :=
  branch case12122110 case12122111 case12122112

theorem case1212212 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r5, r2] [r17, r11, r7, r3] startSet = true :=
  branch case12122120 case12122121 case12122122

theorem case121221 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r5, r2] [r11, r7, r3] startSet = true :=
  branch case1212210 case1212211 case1212212

theorem case1212221121 :
    visit data seed go4 [r31] [r29, r19, r17, r5, r2] [r23, r13, r11, r7, r3] startSet = true :=
  branch case12122211210 case12122211211 case12122211212

theorem case121222112 :
    visit data seed go4 [r29, r31] [r19, r17, r5, r2] [r23, r13, r11, r7, r3] startSet = true :=
  branch case1212221120 case1212221121 case1212221122

theorem case12122211 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r5, r2] [r13, r11, r7, r3] startSet = true :=
  branch case121222110 case121222111 case121222112

theorem case1212221 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r5, r2] [r13, r11, r7, r3] startSet = true :=
  branch case12122210 case12122211 case12122212

theorem case121222 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r5, r2] [r13, r11, r7, r3] startSet = true :=
  branch case1212220 case1212221 case1212222

theorem case12122 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r5, r2] [r11, r7, r3] startSet = true :=
  branch case121220 case121221 case121222

theorem case1212 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r5, r2] [r7, r3] startSet = true :=
  branch case12120 case12121 case12122

theorem case121 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31] [r5, r2] [r3] startSet = true :=
  branch case1210 case1211 case1212

theorem case122002 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r2] [r13, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) = true :=
  branch case1220020 case1220021 case1220022

theorem case12200 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r2] [r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) = true :=
  branch case122000 case122001 case122002

theorem case122012 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r2] [r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true :=
  branch case1220120 case1220121 case1220122

theorem case12201 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r2] [r5, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true :=
  branch case122010 case122011 case122012

theorem case122022 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r2] [r13, r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true :=
  branch case1220220 case1220221 case1220222

theorem case12202 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r2] [r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true :=
  branch case122020 case122021 case122022

theorem case1220 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r2] [r5, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true :=
  branch case12200 case12201 case12202

theorem case122100 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r2] [r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true :=
  branch case1221000 case1221001 case1221002

theorem case12210121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r7, r2] [r17, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case122101210 case122101211 case122101212

theorem case1221012 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r2] [r17, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case12210120 case12210121 case12210122

theorem case122101 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r7, r2] [r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case1221010 case1221011 case1221012

theorem case1221021 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r7, r2] [r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case12210210 case12210211 case12210212

theorem case12210222 :
    visit data seed go4 [r23, r29, r31] [r7, r2] [r19, r17, r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case122102220 case122102221 case122102222

theorem case1221022 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r2] [r17, r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case12210220 case12210221 case12210222

theorem case122102 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r2] [r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case1221020 case1221021 case1221022

theorem case12210 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r7, r2] [r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case122100 case122101 case122102

theorem case1221102 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r2] [r17, r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true :=
  branch case12211020 case12211021 case12211022

theorem case122110 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r7, r2] [r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true :=
  branch case1221100 case1221101 case1221102

theorem case1221112111 :
    visit data seed go4 [r31] [r29, r23, r19, r13, r11, r7, r2] [r17, r5, r3] startSet = true :=
  branch case12211121110 case12211121111 case12211121112

theorem case122111211 :
    visit data seed go4 [r29, r31] [r23, r19, r13, r11, r7, r2] [r17, r5, r3] startSet = true :=
  branch case1221112110 case1221112111 case1221112112

theorem case12211121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r11, r7, r2] [r17, r5, r3] startSet = true :=
  branch case122111210 case122111211 case122111212

theorem case12211122 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r7, r2] [r19, r17, r5, r3] startSet = true :=
  branch case122111220 case122111221 case122111222

theorem case1221112 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r7, r2] [r17, r5, r3] startSet = true :=
  branch case12211120 case12211121 case12211122

theorem case122111 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r7, r2] [r5, r3] startSet = true :=
  branch case1221110 case1221111 case1221112

theorem case12211211 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r11, r7, r2] [r13, r5, r3] startSet = true :=
  branch case122112110 case122112111 case122112112

theorem case122112121 :
    visit data seed go4 [r29, r31] [r23, r17, r11, r7, r2] [r19, r13, r5, r3] startSet = true :=
  branch case1221121210 case1221121211 case1221121212

theorem case12211212 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r7, r2] [r19, r13, r5, r3] startSet = true :=
  branch case122112120 case122112121 case122112122

theorem case1221121 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r7, r2] [r13, r5, r3] startSet = true :=
  branch case12211210 case12211211 case12211212

theorem case12211221 :
    visit data seed go4 [r23, r29, r31] [r19, r11, r7, r2] [r17, r13, r5, r3] startSet = true :=
  branch case122112210 case122112211 case122112212

theorem case1221122222 :
    visit data seed go4 [r31] [r11, r7, r2] [r29, r23, r19, r17, r13, r5, r3] startSet = true :=
  branch case12211222220 case12211222221 case12211222222

theorem case122112222 :
    visit data seed go4 [r29, r31] [r11, r7, r2] [r23, r19, r17, r13, r5, r3] startSet = true :=
  branch case1221122220 case1221122221 case1221122222

theorem case12211222 :
    visit data seed go4 [r23, r29, r31] [r11, r7, r2] [r19, r17, r13, r5, r3] startSet = true :=
  branch case122112220 case122112221 case122112222

theorem case1221122 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r2] [r17, r13, r5, r3] startSet = true :=
  branch case12211220 case12211221 case12211222

theorem case122112 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r7, r2] [r13, r5, r3] startSet = true :=
  branch case1221120 case1221121 case1221122

theorem case12211 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r7, r2] [r5, r3] startSet = true :=
  branch case122110 case122111 case122112

theorem case122120 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r2] [r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true :=
  branch case1221200 case1221201 case1221202

theorem case12212121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r7, r2] [r17, r11, r5, r3] startSet = true :=
  branch case122121210 case122121211 case122121212

theorem case12212122 :
    visit data seed go4 [r23, r29, r31] [r13, r7, r2] [r19, r17, r11, r5, r3] startSet = true :=
  branch case122121220 case122121221 case122121222

theorem case1221212 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r2] [r17, r11, r5, r3] startSet = true :=
  branch case12212120 case12212121 case12212122

theorem case122121 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r7, r2] [r11, r5, r3] startSet = true :=
  branch case1221210 case1221211 case1221212

theorem case1221221 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r7, r2] [r13, r11, r5, r3] startSet = true :=
  branch case12212210 case12212211 case12212212

theorem case122122221 :
    visit data seed go4 [r29, r31] [r23, r7, r2] [r19, r17, r13, r11, r5, r3] startSet = true :=
  branch case1221222210 case1221222211 case1221222212

theorem case12212222 :
    visit data seed go4 [r23, r29, r31] [r7, r2] [r19, r17, r13, r11, r5, r3] startSet = true :=
  branch case122122220 case122122221 case122122222

theorem case1221222 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r2] [r17, r13, r11, r5, r3] startSet = true :=
  branch case12212220 case12212221 case12212222

theorem case122122 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r2] [r13, r11, r5, r3] startSet = true :=
  branch case1221220 case1221221 case1221222

theorem case12212 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r7, r2] [r11, r5, r3] startSet = true :=
  branch case122120 case122121 case122122

theorem case1221 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r7, r2] [r5, r3] startSet = true :=
  branch case12210 case12211 case12212

theorem case122200 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r2] [r7, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true :=
  branch case1222000 case1222001 case1222002

theorem case12220122 :
    visit data seed go4 [r23, r29, r31] [r13, r2] [r19, r17, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case122201220 case122201221 case122201222

theorem case1222012 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r2] [r17, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case12220120 case12220121 case12220122

theorem case122201 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r2] [r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case1222010 case1222011 case1222012

theorem case12220211 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r2] [r13, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case122202110 case122202111 case122202112

theorem case1222021222 :
    visit data seed go4 [r31] [r17, r2] [r29, r23, r19, r13, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case12220212220 case12220212221 case12220212222

theorem case122202122 :
    visit data seed go4 [r29, r31] [r17, r2] [r23, r19, r13, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case1222021220 case1222021221 case1222021222

theorem case12220212 :
    visit data seed go4 [r23, r29, r31] [r17, r2] [r19, r13, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case122202120 case122202121 case122202122

theorem case1222021 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r2] [r13, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case12220210 case12220211 case12220212

theorem case122202 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r2] [r13, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case1222020 case1222021 case1222022

theorem case12220 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r2] [r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true :=
  branch case122200 case122201 case122202

theorem case1222101 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r2] [r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true :=
  branch case12221010 case12221011 case12221012

theorem case1222102222 :
    visit data seed go4 [r31] [r11, r2] [r29, r23, r19, r17, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true :=
  branch case12221022220 case12221022221 case12221022222

theorem case122210222 :
    visit data seed go4 [r29, r31] [r11, r2] [r23, r19, r17, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true :=
  branch case1222102220 case1222102221 case1222102222

theorem case12221022 :
    visit data seed go4 [r23, r29, r31] [r11, r2] [r19, r17, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true :=
  branch case122210220 case122210221 case122210222

theorem case1222102 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r2] [r17, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true :=
  branch case12221020 case12221021 case12221022

theorem case122210 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r2] [r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true :=
  branch case1222100 case1222101 case1222102

theorem case12221112 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r11, r2] [r19, r7, r5, r3] startSet = true :=
  branch case122211120 case122211121 case122211122

theorem case1222111 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r11, r2] [r7, r5, r3] startSet = true :=
  branch case12221110 case12221111 case12221112

theorem case12221121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r11, r2] [r17, r7, r5, r3] startSet = true :=
  branch case122211210 case122211211 case122211212

theorem case1222112222 :
    visit data seed go4 [r31] [r13, r11, r2] [r29, r23, r19, r17, r7, r5, r3] startSet = true :=
  branch case12221122220 case12221122221 case12221122222

theorem case122211222 :
    visit data seed go4 [r29, r31] [r13, r11, r2] [r23, r19, r17, r7, r5, r3] startSet = true :=
  branch case1222112220 case1222112221 case1222112222

theorem case12221122 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r2] [r19, r17, r7, r5, r3] startSet = true :=
  branch case122211220 case122211221 case122211222

theorem case1222112 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r2] [r17, r7, r5, r3] startSet = true :=
  branch case12221120 case12221121 case12221122

theorem case122211 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r2] [r7, r5, r3] startSet = true :=
  branch case1222110 case1222111 case1222112

theorem case12221211 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r11, r2] [r13, r7, r5, r3] startSet = true :=
  branch case122212110 case122212111 case122212112

theorem case1222121222 :
    visit data seed go4 [r31] [r17, r11, r2] [r29, r23, r19, r13, r7, r5, r3] startSet = true :=
  branch case12221212220 case12221212221 case12221212222

theorem case122212122 :
    visit data seed go4 [r29, r31] [r17, r11, r2] [r23, r19, r13, r7, r5, r3] startSet = true :=
  branch case1222121220 case1222121221 case1222121222

theorem case12221212 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r2] [r19, r13, r7, r5, r3] startSet = true :=
  branch case122212120 case122212121 case122212122

theorem case1222121 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r2] [r13, r7, r5, r3] startSet = true :=
  branch case12221210 case12221211 case12221212

theorem case1222122 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r2] [r17, r13, r7, r5, r3] startSet = true :=
  branch case12221220 case12221221 case12221222

theorem case122212 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r2] [r13, r7, r5, r3] startSet = true :=
  branch case1222120 case1222121 case1222122

theorem case12221 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r2] [r7, r5, r3] startSet = true :=
  branch case122210 case122211 case122212

theorem case1222211 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r2] [r11, r7, r5, r3] startSet = true :=
  branch case12222110 case12222111 case12222112

theorem case1222212 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r2] [r17, r11, r7, r5, r3] startSet = true :=
  branch case12222120 case12222121 case12222122

theorem case122221 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r2] [r11, r7, r5, r3] startSet = true :=
  branch case1222210 case1222211 case1222212

theorem case1222221121 :
    visit data seed go4 [r31] [r29, r19, r17, r2] [r23, r13, r11, r7, r5, r3] startSet = true :=
  branch case12222211210 case12222211211 case12222211212

theorem case122222112 :
    visit data seed go4 [r29, r31] [r19, r17, r2] [r23, r13, r11, r7, r5, r3] startSet = true :=
  branch case1222221120 case1222221121 case1222221122

theorem case12222211 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r2] [r13, r11, r7, r5, r3] startSet = true :=
  branch case122222110 case122222111 case122222112

theorem case1222221 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r2] [r13, r11, r7, r5, r3] startSet = true :=
  branch case12222210 case12222211 case12222212

theorem case122222 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r2] [r13, r11, r7, r5, r3] startSet = true :=
  branch case1222220 case1222221 case1222222

theorem case12222 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r2] [r11, r7, r5, r3] startSet = true :=
  branch case122220 case122221 case122222

theorem case1222 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r2] [r7, r5, r3] startSet = true :=
  branch case12220 case12221 case12222

theorem case122 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31] [r2] [r5, r3] startSet = true :=
  branch case1220 case1221 case1222

theorem case12 :
    visit data seed go4 [r5, r7, r11, r13, r17, r19, r23, r29, r31] [r2] [r3] startSet = true :=
  branch case120 case121 case122

theorem case1 :
    visit data seed go4 [r3, r5, r7, r11, r13, r17, r19, r23, r29, r31] [r2] [] startSet = true :=
  branch case10 case11 case12

end ElevenPos

namespace ElevenPos
open LiftGrid11p

theorem excluded {x y : ℕ} (hx : x ∈ Nat.smoothNumbers 32)
    (hy : y ∈ Nat.smoothNumbers 32) (ht : 2 ∣ x) :
    ¬ x ≡ y + data.gap [MOD data.base] := by
  apply universal (s := seed) (go := go4) (rs := odds)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    prime_list prepared verified case1 hx hy ht

end ElevenPos

theorem OMA.solution : OMA.R_oeis_a308247_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨ElevenPos.data.base,by decide +kernel,by decide +kernel,?_⟩
  intro x hx y hy _ _ ht h
  exact ElevenPos.excluded hx hy ht h
