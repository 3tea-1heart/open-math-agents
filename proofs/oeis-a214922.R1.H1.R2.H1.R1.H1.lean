import OMAReductions.R_oeis_a214922_R1_H1_R2_H1_R1

-- Step oeis-a214922.R1.H1.R2.H1.R1.H1 from reduction PR 347779.
-- Credit: @Falcury. Source: https://oeis.org/A214922
/-
For m = 8n+1 find n = x(x+1)/2 + 2y² + t³. We verify the whole range
500000 ≤ n < 500000000, using 120 pages of 2^22 consecutive indices.

Multiplying two base-256 integers encodes the sums of triangular numbers
and twice squares. To justify reading digits we must rule out carries.
Splitting into four lanes and reducing each modulo 2^32-1 gives a lower
bound on the sum of the digits. The kernel checks that this already
accounts for all 8192*4096 pairs. The telescoping identity in total shows
that every carry would decrease this sum by at least 255.

For a page, slice the product at each selected cube offset and OR the
bytes. One bit per byte tests coverage. The remaining 6044 indices are
supplied as explicit triples (x,y,t) packed into x + 2^16*y + 2^32*t.
Each page is a separate certificate so the kernel can release the large
intermediate integers before checking the next one.
-/

namespace CubeBand
open Nat Finset

def f (d : Bool) (x : Nat) : Nat :=
  if d then 2*x*x else x*(x+1)/2

def poly (d : Bool) (h : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
    (fun i r n =>
      let m := n+2^i
      Nat.add (r n) (Nat.shiftLeft (r m) (8*(f d m - f d n)))) h

def raw (i : Nat) := Nat.mul (poly false (i+1) 0) (poly true i 0)

def span (w : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 w) 1
def stripe (w : Nat) := Nat.div (span (8*w)) 255

def cut (z : Nat) (w d : Nat) (i : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun u _ => u)
    (fun j r s l => let n := 2^j
                    let a := 8*w*n
                    if l < n then r (Nat.land s (span a)) l
                    else r (Nat.shiftRight s a) (l-n)) d z i

def width := 4194304


def get (i : Nat) : Nat :=
  if i < 16 then cut (raw 12) width 4 i else 0
def block (j t : Nat) : Nat :=
  let v := (j+1)*width - t^3
  let i := v/width
  let o := 8*(v%width)
  let a := if 1 ≤ i then Nat.shiftRight (get (i-1)) o else 0
  let b := Nat.shiftLeft (get i) (8*width-o)
  Nat.lor a b

def assemble (j t l : Nat) := Nat.rec (motive := fun _ => Nat) 0
  (fun i r => Nat.lor (block j (t+i)) r) l

def smear (z : Nat) : Nat :=
  let u := Nat.lor z (Nat.shiftRight z 1)
  let v := Nat.lor u (Nat.shiftRight u 2)
  Nat.lor v (Nat.shiftRight v 4)


def bar (n : Nat) := Nat.mul 255 (Nat.div (span (32*n)) 4294967295)
def lane (z n : Nat) := Nat.land z (bar n)
def scan (z n : Nat) := Nat.mod (lane z n) 4294967295
def check (z n : Nat) : Nat :=
  scan z n + scan (z >>> 8) n + scan (z >>> 16) n + scan (z >>> 24) n

def value (e : Nat) : Nat :=
  f false (e % 65536) + f true (e / 65536 % 65536) + (e / 4294967296)^3

def extras (es : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun e _ r b =>
      let y := value e
      if b ≤ y then Nat.shiftLeft (Nat.lor 1 (r y)) (8*(y-b)) else 0) es

def need (j : Nat) : Nat :=
  Nat.land (stripe (min width (500000000-j*width)))
    (Nat.shiftLeft (span (8*width)) (8*(500000-j*width)))

def ok (j t l : Nat) (es : List Nat) : Bool :=
  let z := Nat.lor (extras es (j*width)) (smear (assemble j t l))
  Nat.beq (Nat.land (need j) z) (need j)

def valid (j : Nat) : Prop := ∃ t l es, ok j t l es = true
end CubeBand

namespace CubeBand
open Nat Finset

def digit (z i : ℕ) := z / 256^i % 256
def weight (z n : ℕ) := ∑ i ∈ range n, digit z i

lemma bar_rec (n : ℕ) : bar (n+1) = 255 + 2^32 * bar n := by
  let r (i : ℕ) := (2^(32*i)-1)/4294967295
  have E (i : ℕ) : r i * 4294967295 + 1 = 2^(32*i) := by
    induction i with
    | zero => norm_num [r]
    | succ i ih =>
      have h : 2^(32*(i+1)) - 1 = (1 + 2^32*r i)*4294967295 := by
        rw [Nat.mul_succ 32 i,pow_add, ← ih]; omega
      have hr : r (i+1) = 1+2^32*r i := Nat.div_eq_of_eq_mul_left (by decide) (by omega)
      rw [hr, Nat.mul_succ 32 i,pow_add, ← ih]; ring
  have h := E (n+1)
  rw [Nat.mul_succ 32 n, pow_add, ← E n] at h
  have k (i : ℕ) : bar i = 255*r i := by
    change 255*(((1 <<< (32*i)) - 1)/4294967295) = _
    rw [Nat.shiftLeft_eq,one_mul]
  rw [k,k]
  omega

lemma lane_rec (z n : ℕ) : lane z (n+1) = z%256 + 2^32 * lane (z/2^32) n := by
  have h (x y : ℕ) : (x &&& y) / 2^32 = x/2^32 &&& y/2^32 := by
    simp only [← Nat.shiftRight_eq_div_pow]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_shiftRight,Nat.testBit_and]
  change z &&& bar (n+1) = _
  rw [bar_rec, ← Nat.mod_add_div (z &&& (255+2^32*bar n)) (2^32),
      Nat.and_mod_two_pow, h, Nat.add_mul_div_left _ _ (by decide),
      Nat.add_mul_mod_self_left, show 255%2^32=255 by decide,
      show 255/2^32=0 by decide,zero_add]
  rw [show 255=(2:ℕ)^8-1 by decide,Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide : 8 ≤ 32))]
  rfl

lemma scan_le (z n : ℕ) : scan z (n+1) ≤ z%256 + scan (z/2^32) n := by
  let y := lane (z/2^32) n
  change lane z (n+1) % 4294967295 ≤ z%256 + y%4294967295
  rw [lane_rec]
  change (z%256 + 2^32*y) % 4294967295 ≤ _
  omega

lemma check_le (z n : ℕ) : check z n ≤ weight z (4*n) := by
  induction n generalizing z with
  | zero =>
    have h (x : ℕ) : scan x 0 = 0 := by
      change (x &&& 0)%4294967295 = 0
      simp
    simp [check, h,weight]
  | succ n ih =>
    have D (k : ℕ) : z >>> (8*k) = z/256^k := by
      rw [Nat.shiftRight_eq_div_pow,pow_mul]; rfl
    have W : weight z (4*(n+1)) = z%256 + (z>>>8)%256 + (z>>>16)%256 +
        (z>>>24)%256 + weight (z/2^32) (4*n) := by
      rw [show 4*(n+1)=4+4*n by omega, weight, sum_range_add]
      have h (k : ℕ) : digit z (4+k) = digit (z/2^32) k := by
        unfold digit
        rw [pow_add,← Nat.div_div_eq_div_mul];rfl
      simp only [h]
      change _ + weight (z/2^32) (4*n) = _
      congr 1
      rw [show z >>> 8 = _ from D 1, show z >>> 16 = _ from D 2, show z >>> 24 = _ from D 3]
      norm_num [Finset.sum_range_succ, digit]
    have h (k : ℕ) : (z >>> k)/2^32 = (z/2^32) >>> k := by
      rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,
        Nat.div_div_eq_div_mul,mul_comm (2^k)]
    have a := scan_le z n
    have b := scan_le (z>>>8) n
    have c := scan_le (z>>>16) n
    have d := scan_le (z>>>24) n
    rw [h] at b c d
    rw [W]
    specialize ih (z/2^32)
    unfold check at ih ⊢
    omega
end CubeBand

namespace CubeBand
open Nat Finset

def high (z n : ℕ) := ∑ i ∈ range n, z/256^(i+1)

lemma total (z n : ℕ) : weight z n + z/256^n + 255*high z n = z := by
  induction n with
  | zero => simp [weight,high]
  | succ n ih =>
    unfold weight high at *
    rw [sum_range_succ,sum_range_succ,pow_succ]
    unfold digit
    rw [← Nat.div_div_eq_div_mul]
    have := Nat.mod_add_div (z/256^n) 256
    unfold digit at ih
    omega

lemma powDigit (k i : ℕ) : digit (256^k) i = if i=k then 1 else 0 := by
  unfold digit
  rcases lt_trichotomy i k with h|h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ k from h)
    rw [if_neg (by omega), add_assoc, pow_add, Nat.mul_div_cancel_left _ (by positivity)]
    exact Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega))
  · subst k; rw [if_pos rfl, Nat.div_self (by positivity)]
  · rw [if_neg (by omega), Nat.div_eq_of_lt (by exact Nat.pow_lt_pow_right (by decide) h)]

lemma powMass (k n : ℕ) (hk : k < n) :
    1 + 255*high (256^k) n = 256^k := by
  have h := total (256^k) n
  have w : weight (256^k) n = 1 := by simp [weight,powDigit,hk]
  rw [w, Nat.div_eq_of_lt (show 256^k < 256^n from Nat.pow_lt_pow_right (by decide) hk),
    add_zero] at h
  exact h

lemma divSum {α : Type} (P : Finset α) (F : α → ℕ) (i : ℕ) :
    ∑ p ∈ P, F p / 256^i ≤ (∑ p ∈ P, F p) / 256^i := by
  rw [Nat.le_div_iff_mul_le (by positivity),Finset.sum_mul]
  exact sum_le_sum fun p _ => Nat.div_mul_le_self _ _

set_option maxHeartbeats 800000 in
lemma locate {α : Type} (P : Finset α) (g : α → ℕ) (z n : ℕ)
    (form : z = ∑ p ∈ P, 256^(g p)) (bound : ∀ p ∈ P, g p < n)
    (count : P.card ≤ weight z n) (i : ℕ) (hit : digit z i ≠ 0) :
    ∃ p ∈ P, g p = i := by
  let F (p : α) := 256^(g p)
  have e : P.card + 255 * (∑ j ∈ range n, ∑ p ∈ P, F p / 256^(j+1)) = z := by
    rw [sum_comm]
    have h := sum_congr (s₁:=P) (s₂:=P) rfl (fun p hp => powMass (g p) n (bound p hp))
    rw [sum_add_distrib, ← mul_sum] at h
    simpa [F,high,form] using h
  have le (j : ℕ) (_hj : j ∈ range n) :
      ∑ p ∈ P, F p / 256^(j+1) ≤ z/256^(j+1) := by
    rw [form]
    exact divSum P F _
  have l := sum_le_sum le
  have h := total z n
  unfold high at h
  have nz := Nat.zero_le (z / 256^n)
  have eq := (sum_eq_sum_iff_of_le le).mp (le_antisymm l (by omega))
  have hi : i < n := by
    by_contra! hge
    have hz : z/256^n = 0 := by omega
    have hz' : z < 256^n := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 256^n)).mp (show z/256^n < 1 by omega) |>.trans_le (by simp)
    exact hit (by rw [digit, Nat.div_eq_of_lt (hz'.trans_le (Nat.pow_le_pow_right (by decide) hge))])
  have b := eq i (mem_range.mpr hi)
  have a : ∑ p ∈ P, F p / 256^i = z/256^i := by
    cases i with
    | zero => simpa [F] using form.symm
    | succ k => exact eq k (mem_range.mpr (by omega))
  by_contra! no
  have div (p : α) (hp : p ∈ P) : F p/256^i = 256*(F p/256^(i+1)) := by
    rw [pow_succ,← Nat.div_div_eq_div_mul]
    have t : F p / 256^i % 256 = 0 := by
      change digit (256^(g p)) i = 0
      rw [powDigit, if_neg (Ne.symm (no p hp))]
    have := Nat.mod_add_div (F p/256^i) 256
    omega
  rw [sum_congr rfl div, ← mul_sum, b] at a
  exact hit (Nat.mod_eq_zero_of_dvd ⟨_, a.symm⟩)
end CubeBand

namespace CubeBand
open Nat Finset

lemma mono_f (d : Bool) : Monotone (f d) := by
  intro i j h
  cases d
  · exact Nat.div_le_div_right (Nat.mul_le_mul h (by omega))
  · exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 h) h

lemma poly_eval (d : Bool) (h n : ℕ) :
    256^(f d n)*poly d h n = ∑ i ∈ range (2^h), 256^(f d (n+i)) := by
  induction h generalizing n with
  | zero =>
    change 256^(f d n)*1 = ∑ i ∈ range (2^0), 256^(f d (n+i))
    simp
  | succ h ih =>
    let m := n+2^h
    change 256^(f d n)*(poly d h n + (poly d h m <<< (8*(f d m - f d n)))) = _
    rw [mul_add, ih, Nat.shiftLeft_eq,pow_mul, show (2:ℕ)^8=256 by decide,
      mul_comm (poly d h m), ← mul_assoc, ← pow_add,
      Nat.add_sub_of_le (mono_f d (Nat.le_add_right n (2^h))), ih,
      pow_succ 2, mul_two, sum_range_add]
    simp only [add_assoc]

lemma poly_full (d : Bool) (h : ℕ) :
    poly d h 0 = ∑ i ∈ range (2^h), 256^(f d i) := by
  simpa only [zero_add, show f d 0 = 0 by cases d <;> decide,pow_zero,one_mul] using poly_eval d h 0

def pairs (h : ℕ) : Finset (ℕ × ℕ) := range (2^(h+1)) ×ˢ range (2^h)
def order (p : ℕ × ℕ) := f false p.1 + f true p.2

lemma raw_form (h : ℕ) : raw h = ∑ p ∈ pairs h, 256^(order p) := by
  change poly false (h+1) 0 * poly true h 0 = _
  rw [poly_full,poly_full,Finset.sum_mul,pairs,sum_product]
  simp only [mul_sum, ← pow_add,order]

lemma order_bound (h n : ℕ) (lt : f false (2^(h+1)-1) + f true (2^h-1) < n)
    (p : ℕ × ℕ) (hp : p ∈ pairs h) : order p < n := by
  rw [pairs,Finset.mem_product,Finset.mem_range,Finset.mem_range] at hp
  have x := mono_f false (show p.1 ≤ 2^(h+1)-1 by omega)
  have y := mono_f true (show p.2 ≤ 2^h-1 by omega)
  exact lt_of_le_of_lt (Nat.add_le_add x y) lt

lemma card_pairs (h : ℕ) : (pairs h).card = 2^(h+1) * 2^h := by simp [pairs]

set_option maxHeartbeats 0 in
theorem verified : check (raw 12) 16777216 = 33554432 := by decide +kernel

theorem read (i : ℕ) (hit : digit (raw 12) i ≠ 0) :
    ∃ x y : ℕ, i = f false x + f true y := by
  have card : (pairs 12).card = 33554432 := card_pairs 12
  have count : (pairs 12).card ≤ weight (raw 12) 67108864 :=
    card.le.trans (verified.ge.trans (check_le _ _))
  obtain ⟨p,_,hp⟩ := locate (pairs 12) order (raw 12) 67108864 (raw_form 12) (order_bound 12 67108864 (by decide)) count i hit
  exact ⟨p.1,p.2,hp.symm⟩
end CubeBand

namespace CubeBand
open Nat Finset

lemma span_eq (a : ℕ) : span a = 2^a-1 := by
  change (1 <<< a)-1 = _
  rw [Nat.shiftLeft_eq,one_mul]

lemma cut_bit {z w d i k : ℕ} (hi : i < 2^d) (h : (cut z w d i).testBit k) :
    z.testBit (8*w*i+k) := by
  induction d generalizing z i k with
  | zero =>
    change z.testBit k at h
    rw [show i=0 by omega,mul_zero,zero_add]; exact h
  | succ d ih =>
    change (if i < 2^d then cut (z &&& span (8*w*2^d)) w d i
      else cut (z >>> (8*w*2^d)) w d (i-2^d)).testBit k at h
    split at h
    · have hh := ih (by assumption) h
      rw [Nat.testBit_and, Bool.and_eq_true] at hh
      exact hh.1
    · rename_i hge
      rw [pow_succ] at hi
      have hh := ih (by omega) h
      rw [Nat.testBit_shiftRight, ← add_assoc, ← Nat.mul_add,
        Nat.add_sub_of_le (by omega : 2^d ≤ i)] at hh
      exact hh

lemma get_bit {i k : ℕ} (h : (get i).testBit k) :
    (raw 12).testBit (8*width*i+k) := by
  unfold get at h
  split at h
  · exact cut_bit (by assumption) h
  · simp at h

lemma smear_bit {z i : ℕ} (h : (smear z).testBit i) :
    ∃ r : ℕ, r < 8 ∧ z.testBit (i+r) := by
  change (((z ||| z >>> 1) ||| (z ||| z >>> 1) >>> 2) |||
    ((z ||| z >>> 1) ||| (z ||| z >>> 1) >>> 2) >>> 4).testBit i at h
  simp only [Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at h
  rcases h with ((h|h)|(h|h))|((h|h)|(h|h))
  · exact ⟨0,by decide,by convert h using 2; omega⟩
  · exact ⟨1,by decide,by convert h using 2; omega⟩
  · exact ⟨2,by decide,by convert h using 2; omega⟩
  · exact ⟨3,by decide,by convert h using 2; omega⟩
  · exact ⟨4,by decide,by convert h using 2; omega⟩
  · exact ⟨5,by decide,by convert h using 2; omega⟩
  · exact ⟨6,by decide,by convert h using 2; omega⟩
  · exact ⟨7,by decide,by convert h using 2; omega⟩

lemma assembled {j t l k : ℕ} (h : (assemble j t l).testBit k) :
    ∃ u, (block j u).testBit k := by
  induction l with
  | zero => change (0:ℕ).testBit k at h; simp at h
  | succ l ih =>
    change (block j (t+l) ||| assemble j t l).testBit k at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    exact h.elim (fun h => ⟨_,h⟩) ih

lemma picked {j t x r : ℕ} (hx : x < width) (hr : r < 8)
    (h : (block j t).testBit (8*x+r)) :
    ∃ i, j*width+x = i+t^3 ∧ (raw 12).testBit (8*i+r) := by
  let v := (j+1)*width-t^3
  let i := v/width
  let o := 8*(v%width)
  change ((if 1 ≤ i then get (i-1) >>> o else 0) ||| (get i <<< (8*width-o))).testBit _ at h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  unfold o i v width at *
  rw [Nat.add_mul,one_mul] at h
  rcases h with h|h
  · split at h
    · rw [Nat.testBit_shiftRight] at h
      have b := get_bit h
      unfold width at b
      exact ⟨j*4194304+x-t^3,by omega,by convert b using 2; omega⟩
    · simp at h
  · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    have b := get_bit h.2
    unfold width at b
    exact ⟨j*4194304+x-t^3,by omega,by convert b using 2; omega⟩

end CubeBand

namespace CubeBand
open Nat Finset

lemma stripe_rec (n : ℕ) : stripe (n+1) = 1 + 2^8 * stripe n := by
  let r (i : ℕ) := (2^(8*i)-1)/255
  have E (i : ℕ) : r i * 255 + 1 = 2^(8*i) := by
    induction i with
    | zero => norm_num [r]
    | succ i ih =>
      have h : 2^(8*(i+1)) - 1 = (1 + 2^8*r i)*255 := by
        rw [Nat.mul_succ 8 i,pow_add, ← ih]; omega
      have hr : r (i+1) = 1+2^8*r i := Nat.div_eq_of_eq_mul_left (by decide) (by omega)
      rw [hr, Nat.mul_succ 8 i,pow_add, ← ih]; ring
  have h := E (n+1)
  rw [Nat.mul_succ 8 n, pow_add, ← E n] at h
  have k (i : ℕ) : stripe i = r i := by
    change span (8*i) / 255 = _
    rw [span_eq]
  rw [k,k]
  omega

lemma stripe_bit {w x : ℕ} (h : x < w) : (stripe w).testBit (8*x) := by
  induction w generalizing x with
  | zero => omega
  | succ w ih =>
    rw [stripe_rec]
    cases x with
    | zero => rw [Nat.mul_zero,Nat.testBit_zero,decide_eq_true_eq]; omega
    | succ x =>
      rw [show 8*(x+1) = 8+8*x by omega, ← Nat.testBit_shiftRight,
        Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by decide),
        show 1/2^8=0 by decide,zero_add]
      exact ih (by omega)

lemma need_bit {w j x : ℕ} (h : x < w) (lo : 500000 ≤ j*w+x)
    (hi : j*w+x < 500000000) :
    (stripe (min w (500000000-j*w)) &&& (span (8*w) <<< (8*(500000-j*w)))).testBit (8*x) := by
  rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftLeft, Bool.and_eq_true,
    span_eq,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,decide_eq_true_eq]
  exact ⟨stripe_bit (by omega),by omega,by omega⟩

lemma must {j x : ℕ} (h : x < width) (lo : 500000 ≤ j*width+x)
    (hi : j*width+x < 500000000) : (need j).testBit (8*x) :=
  need_bit h lo hi

def goodIndex (i : ℕ) : Prop := ∃ x y t : ℕ, i = f false x + f true y + t^3

lemma exIndex {b x : ℕ} {es : List ℕ} (h : (extras es b).testBit (8*x)) : goodIndex (b+x) := by
  induction es generalizing b x with
  | nil => change (0:ℕ).testBit _ at h; simp at h
  | cons e es ih =>
    change (if b ≤ value e then (1 ||| extras es (value e)) <<< (8*(value e-b))
      else 0).testBit (8*x) at h
    split at h
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_or,
        Bool.or_eq_true] at h
      rcases h with ⟨l,h|h⟩
      · have hb : (1:ℕ).testBit (8*x-8*(value e-b)) = decide (0=8*x-8*(value e-b)) :=
          Nat.testBit_two_pow (n:=0)
        rw [hb,decide_eq_true_eq] at h
        rw [show b+x = value e by omega]
        exact ⟨_,_,_,rfl⟩
      · rw [show 8*x-8*(value e-b)=8*(x-(value e-b)) by omega] at h
        rw [show b+x = value e+(x-(value e-b)) by omega]
        exact ih h
    · simp at h

lemma digit_hit {z i r : ℕ} (hr : r < 8) (h : z.testBit (8*i+r)) :
    digit z i ≠ 0 := by
  intro e
  have he : (z >>> (8*i)) % 2^8 = 0 := by
    rw [Nat.shiftRight_eq_div_pow,pow_mul]
    exact e
  have hh : ((z >>> (8*i)) % 2^8).testBit r := by
    rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight, Bool.and_eq_true]
    exact ⟨decide_eq_true hr,h⟩
  rw [he] at hh
  simp at hh

lemma solveIndex {j x : ℕ} (hx : x < width) (lo : 500000 ≤ j*width+x)
    (hi : j*width+x < 500000000) (h : valid j) : goodIndex (j*width+x) := by
  obtain ⟨t,l,es,h⟩ := h
  change (Nat.beq (need j &&& (extras es (j*width) ||| smear (assemble j t l))) (need j)) = true at h
  have he := Nat.eq_of_beq_eq_true h
  have hh := must hx lo hi
  rw [← he,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true] at hh
  rcases hh.2 with he|ha
  · exact exIndex he
  obtain ⟨r,hr,hb⟩ := smear_bit ha
  obtain ⟨u,hc⟩ := assembled hb
  obtain ⟨i,hi,hit⟩ := picked hx hr hc
  obtain ⟨a,b,hab⟩ := read i (digit_hit hr hit)
  exact ⟨a,b,u,by rw [hi,hab]⟩

lemma allIndices (pages : ∀ j < 120, valid j) (i : ℕ)
    (lo : 500000 ≤ i) (hi : i < 500000000) : goodIndex i := by
  let j := i/width
  let x := i%width
  have h : j*width+x = i := by
    unfold j x width
    omega
  rw [← h]
  exact solveIndex (by unfold x width;omega) (by omega) (by omega) (pages j (by unfold j width;omega))
end CubeBand

namespace CubeBand
open Nat Finset

lemma triangle (x : ℕ) : 2 * f false x = x * (x+1) := by
  change 2 * (x*(x+1)/2) = _
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd x with ⟨k,h⟩|⟨k,h⟩
  · exact dvd_mul_of_dvd_left ⟨k,by omega⟩ _
  · exact dvd_mul_of_dvd_right ⟨k+1,by omega⟩ _

theorem band (pages : ∀ j < 120, valid j) :
    OMA.R_oeis_a214922_R1_H1_R2_H1_R1.H1 := by
  intro m lo hi hm
  obtain ⟨x,y,t,h⟩ := allIndices pages (m/8) (by omega) (by omega)
  have e : m = (2*x+1)^2+(4*y)^2+(2*t)^3 := by
    have d : f true y = 2*y*y := rfl
    rw [d] at h
    have a : m = 8*(m/8)+1 := by omega
    rw [a,h]
    nlinarith [triangle x]
  refine ⟨t,by omega,Nat.eq_sq_add_sq_iff.mp ?_⟩
  exact ⟨2*x+1,4*y,by omega⟩
end CubeBand




namespace CubeBand
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page0 : { _u : Unit // valid 0 } :=
  ⟨(),0,70,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page1 : { _u : Unit // valid 1 } :=
  ⟨(),139,65,[27265756,24382203,17221749301,35719817,61409460,21481720670,6359922,12891720568,34385300261,4327803618,7343000,22023000,92406735,35916503,
   30079454125,28445521,14814128,25788484538,8667137950,75106310,8916177],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page2 : { _u : Unit // valid 2 } :=
  ⟨(),168,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page3 : { _u : Unit // valid 3 } :=
  ⟨(),191,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page4 : { _u : Unit // valid 4 } :=
  ⟨(),211,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page5 : { _u : Unit // valid 5 } :=
  ⟨(),229,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page6 : { _u : Unit // valid 6 } :=
  ⟨(),244,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page7 : { _u : Unit // valid 7 } :=
  ⟨(),258,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page8 : { _u : Unit // valid 8 } :=
  ⟨(),271,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page9 : { _u : Unit // valid 9 } :=
  ⟨(),283,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page10 : { _u : Unit // valid 10 } :=
  ⟨(),294,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page11 : { _u : Unit // valid 11 } :=
  ⟨(),305,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page12 : { _u : Unit // valid 12 } :=
  ⟨(),315,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page13 : { _u : Unit // valid 13 } :=
  ⟨(),324,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page14 : { _u : Unit // valid 14 } :=
  ⟨(),333,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page15 : { _u : Unit // valid 15 } :=
  ⟨(),342,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page16 : { _u : Unit // valid 16 } :=
  ⟨(),350,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page17 : { _u : Unit // valid 17 } :=
  ⟨(),358,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page18 : { _u : Unit // valid 18 } :=
  ⟨(),366,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page19 : { _u : Unit // valid 19 } :=
  ⟨(),373,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page20 : { _u : Unit // valid 20 } :=
  ⟨(),380,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page21 : { _u : Unit // valid 21 } :=
  ⟨(),387,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page22 : { _u : Unit // valid 22 } :=
  ⟨(),394,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page23 : { _u : Unit // valid 23 } :=
  ⟨(),401,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page24 : { _u : Unit // valid 24 } :=
  ⟨(),407,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page25 : { _u : Unit // valid 25 } :=
  ⟨(),413,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page26 : { _u : Unit // valid 26 } :=
  ⟨(),419,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page27 : { _u : Unit // valid 27 } :=
  ⟨(),425,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page28 : { _u : Unit // valid 28 } :=
  ⟨(),431,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page29 : { _u : Unit // valid 29 } :=
  ⟨(),437,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page30 : { _u : Unit // valid 30 } :=
  ⟨(),442,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page31 : { _u : Unit // valid 31 } :=
  ⟨(),447,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page32 : { _u : Unit // valid 32 } :=
  ⟨(),453,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page33 : { _u : Unit // valid 33 } :=
  ⟨(),458,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page34 : { _u : Unit // valid 34 } :=
  ⟨(),463,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page35 : { _u : Unit // valid 35 } :=
  ⟨(),468,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page36 : { _u : Unit // valid 36 } :=
  ⟨(),473,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page37 : { _u : Unit // valid 37 } :=
  ⟨(),478,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page38 : { _u : Unit // valid 38 } :=
  ⟨(),482,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page39 : { _u : Unit // valid 39 } :=
  ⟨(),487,65,[17703314004],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page40 : { _u : Unit // valid 40 } :=
  ⟨(),492,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page41 : { _u : Unit // valid 41 } :=
  ⟨(),496,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page42 : { _u : Unit // valid 42 } :=
  ⟨(),500,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page43 : { _u : Unit // valid 43 } :=
  ⟨(),505,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page44 : { _u : Unit // valid 44 } :=
  ⟨(),509,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page45 : { _u : Unit // valid 45 } :=
  ⟨(),513,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page46 : { _u : Unit // valid 46 } :=
  ⟨(),517,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page47 : { _u : Unit // valid 47 } :=
  ⟨(),522,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page48 : { _u : Unit // valid 48 } :=
  ⟨(),526,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page49 : { _u : Unit // valid 49 } :=
  ⟨(),530,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page50 : { _u : Unit // valid 50 } :=
  ⟨(),534,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page51 : { _u : Unit // valid 51 } :=
  ⟨(),537,65,[599402285],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page52 : { _u : Unit // valid 52 } :=
  ⟨(),541,65,[43214719800],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page53 : { _u : Unit // valid 53 } :=
  ⟨(),545,65,[34571439723],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page54 : { _u : Unit // valid 54 } :=
  ⟨(),549,65,[608840159,30441162466],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page55 : { _u : Unit // valid 55 } :=
  ⟨(),552,65,[133321386],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page56 : { _u : Unit // valid 56 } :=
  ⟨(),556,65,[],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page57 : { _u : Unit // valid 57 } :=
  ⟨(),560,65,[46159280],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page58 : { _u : Unit // valid 58 } :=
  ⟨(),563,65,[30653493955],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page59 : { _u : Unit // valid 59 } :=
  ⟨(),567,65,[17397601097,8722077172],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page60 : { _u : Unit // valid 60 } :=
  ⟨(),570,65,[17681760367,380390259,245191446,107829084],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page61 : { _u : Unit // valid 61 } :=
  ⟨(),574,65,[43063793598,491340549],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page62 : { _u : Unit // valid 62 } :=
  ⟨(),578,64,[5040899850,13239144208,170022739,4567487400],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page63 : { _u : Unit // valid 63 } :=
  ⟨(),582,64,[8795608712,17288354077,591149093,5026354989,4333656610,1595996,97933749],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page64 : { _u : Unit // valid 64 } :=
  ⟨(),587,62,[642592859,4623782454,17940744355,180967563,9350678843],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page65 : { _u : Unit // valid 65 } :=
  ⟨(),591,61,[4312750899,13402260348,21566020309,17730125779,8819070820,4882971391,4871044320],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page66 : { _u : Unit // valid 66 } :=
  ⟨(),595,61,[13577103567,9001324016,432950370,56582477707,30724730928,713106411],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page67 : { _u : Unit // valid 67 } :=
  ⟨(),599,60,[64498195549,8825428080,53238941,634140136,8838010908,13407307032,21777765823,17294777374,5076549699,4527708405,620509385],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page68 : { _u : Unit // valid 68 } :=
  ⟨(),602,60,[17476048508,8759565114,696331015,4306918826,8967246385,4594226887,9128526957,9097988018,9044315321,8839584027],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page69 : { _u : Unit // valid 69 } :=
  ⟨(),606,59,[4466564032,30795899770,8741149804,17509602735,4837688471,21573033374,51703733335,74276358,9365230473,13143988564,8789646201,8982319682,781979754],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page70 : { _u : Unit // valid 70 } :=
  ⟨(),610,58,[12940828270,352146651,8658116189,34568362852,4892933740,4942870245,43504780245,8959120386,94330452,13355011356],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page71 : { _u : Unit // valid 71 } :=
  ⟨(),614,57,[800522695,17980064593,9187573688,13064297772,21660130590,324360078,34412519302,308828293,72310661,94068547],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page72 : { _u : Unit // valid 72 } :=
  ⟨(),617,58,[30722373496,556483955,30821785873,21954252103,13133175667,8808062129,106192779,800329210,39377578850,746202466,231496830,9146615358],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page73 : { _u : Unit // valid 73 } :=
  ⟨(),621,57,[9273685008,785389661,125394843,808388895,4472397437,52123616080,113860590,9089797250,26367050210,26371375456,21694733700,72442048,808586259,9151923806,
   17457109860,77671651088,233331999,17596699543,26531799736,1728831],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page74 : { _u : Unit // valid 74 } :=
  ⟨(),625,56,[13291312236,21791267262,17297989730,326130002,809897266,30818182668,69134406684,4464926580,13057744743,21521981818,9239083935,677983973,12914418105,9055785088,
   590365673,30108770729,21492294093,116154602,26312395149],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page75 : { _u : Unit // valid 75 } :=
  ⟨(),628,56,[21543215526,155541567,30188855557,20013639,720056311,21491245666,64980207820,8767365181,426005621,30435006496,34711623996],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page76 : { _u : Unit // valid 76 } :=
  ⟨(),632,55,[13049028790,664025835,43595742646,26044488986,129720702,26051828955,8630330020,813044491,4440285523,34810974964,632700921,34360484589,4343292616,8674632310,
   232808195,4491468866,17881118019,13629140044,4556676645,25876324965,312237060],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page77 : { _u : Unit // valid 77 } :=
  ⟨(),635,55,[412046928,12673870,832897719,17999073857,60723316199,4632042249,547572510,85877502,13670425029,12920382337,122184335,4409025205,43749416201,60230951676,
   8989726620,9152121356,21499765723],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page78 : { _u : Unit // valid 78 } :=
  ⟨(),639,53,[490557711,4584201681,321674324,4582432264,462705539,60129829910,5596191,4927275496,4554186567,47014940,95131091160,5066205217,30747867807,94631191273,
   23159888,156197532,4789719356,21576770471,4960042390,841090324,434722308,5097135796,138765077,8838799360,4474692142,4943331389,395925691,171336301],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page79 : { _u : Unit // valid 79 } :=
  ⟨(),642,53,[9291970501,8742986470,34447516680,4700264509,17369227785,13336401151,25866626041,9283385708,175465080,11560105,34442011707,26406240839,17606858488,4455228153,
   9381946223,9413269293,9265036488,35153096,17233241264,4821045000,69386255925,8657134765,519589839,60950190469,5140711426,236085544,11625768,9176041778],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page80 : { _u : Unit // valid 80 } :=
  ⟨(),646,52,[9166015067,717305405,13618918137,179659528,34425562377,439047881,4779561811,21566022865,34562335357,13526712979,658522180,30808551781,4340540769,22318943640,
   47864169907,5100740885,620447146,22047509319,22327264068,690699180,26622166166,21598659747,34756778507,4365968742,30496217046,21865781886,312696508,247619952,
   13095363246],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page81 : { _u : Unit // valid 81 } :=
  ⟨(),649,52,[21493081549,30683383360,96429374,9012664472,400185884,21539481005,4678769442,294543305,17437253965,17895536643,252273035,447698706,406804971,837752234,
   22198892214,34731219996,21521964,4360398313,21715575330,9428211107,9168112520,60277089470,643253176,430135435,30875394480,17290782084,627066363,43801120135,
   9417726808,17182189162,21630248123,56321201263],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page82 : { _u : Unit // valid 82 } :=
  ⟨(),652,52,[60838066685,619857664,30280934205,4959584536,26624592757,43798040875,30916415167,30294237922,381901814,22234869820,5037962221,583093153,4807152289,9019218202,
   13728027998,56661253429,21740937680,22048885959,4883237700,4467942605,17248249492,21922600959,26063495375,60262081987,17781180930,75065003],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page83 : { _u : Unit // valid 83 } :=
  ⟨(),656,51,[13251468639,75065014,30866417340,4645281358,4482426037,860818080,17367262395,805840316,39320044043,22228906680,578309329,10446645,64568452554,612649215,
   22330806260,22291096263,17628551274,30621454136,13459737959,4300367717,178414901,17533132405,4417390,51663824486,351166113,9379916515,17987741154,43813833246,
   684736429,22085978513,4879895692,790964943,30187939463,47610486260,22267046550,22205642785,28534680,642663891,17872142013,9366875793,47482954681],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page84 : { _u : Unit // valid 84 } :=
  ⟨(),659,51,[21701026848,12938471295,69450610760,39116560370,764096959,18012970533,420960990,26056548869,25896773300,144270946,620972238,8833229750,64620291376,398023785,
   301031807,17875484313,191522142,43793914340,65269668236,41510868,160785964,178152905,22197058130,633489278,759051079,58877896,156657239,206267672,
   25929606731,552751241,81605322787,5167973349,8693507948,9308552000,5091568337,257778570,314990895,26099540102,34673680718,69178513602,12902230082,21846449774,
   427383556],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page85 : { _u : Unit // valid 85 } :=
  ⟨(),662,50,[4323567687,22261738929,575819416,17421526108,17902746360,13692905556,21819973632,30222542525,17396688186,169567891,39217266,255812619,877396581,308109815,
   22285920255,51708782253,13002827697,38743599131,21694276949,8616765598,461265168,502158821,114386895,51821896486,4365510760,5068632495,4470433452,17906547447,
   51805250534,5174395114,22122481390,30429241195,90719802387,30421704663,17494467055,654984714,351625256,16738529,30923822781,148465511],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page86 : { _u : Unit // valid 86 } :=
  ⟨(),665,50,[22021231180,450779689,26144628479,746469303,8808457653,822486413,419781719,18031450867,65278515678,30101629173,10119438,56689629567,8680466564,692470019,
   4893003057,12997257272,606293064,282485650,627329503,26582264066,68852738045,272917521,17269090483,363159533,17761849128,4859384050,21545969900,4786575232,
   9249506832,60260902954,17535295603,52365436295,4489242312,13018556454,45836607,8952373287,30818252592,30132037920,394813016,26168483361,8769201988,34656314206,
   4840248081,17987939082,4758067695],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page87 : { _u : Unit // valid 87 } :=
  ⟨(),668,50,[8780539662,4607533759,250766651,30347584520,56224538313,17966313618,13366155428,8938414354,374497200,4408567993,17311426671,475945235,30840140568,68960019877,
   13432214286,4592067457,34607031662,817768649,13566755736,21645191108,21526309270,26309645305,186476399,411983285,13322247184,26416138375,43530473479,4373637481,
   34515740721,849223395,695943611,287466534,187918197,409296369,22360557535,144664709,12939520446,26296014182,13578224214,846143623,4515456684,666060341,
   81160590,790442128,22111537665,4827403500,4376193430,9292103970,64448969,30352106596,726678840,21713479218,90487743538],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page88 : { _u : Unit // valid 88 } :=
  ⟨(),671,50,[21638768721,158427248,22258463329,25899198725,86009145690,30133742044,780874518,17937086449,476535226,21494000179,38955410431,385769414,13007808827,21734843811,
   654460964,17706735032,832906724,17477493805,21890620930,851713896,21950585314,884215193,17797827745,39052336933,21518314028,8626072120,30166772125,9481159708,
   17532936613,35152933032,30865567456,30264158130,26096067334,60285020355,4331563597,242443876,22100724698,338190971,90970469520,1600112,17990298804,21598398831,
   144206097,60277156099,47650332381,17610005843,38780430707,22329630501,9130497245,786444974,12942207578,21540989516,9056312050,4741225570,12935719538,4649411050,
   844833555,166029516,30680370532,13572916274,348283457,153315607,238315224,4464011464,4468074672,502487118,275735942,4522338104,60691534610,30202620276,
   8771889281],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page89 : { _u : Unit // valid 89 } :=
  ⟨(),675,48,[893912613,34586715970,34618369587,30329234943,55836043971,17755886017,4932979440,58223249,30165264927,4472268979,8786438199,577393074,5180493930,17491256365,
   4950411484,30587901631,4453067050,17540211158,4715470429,30088981201,22199680734,8724179367,9415436715,792146445,166619396,142895494,393764875,34755338224,
   4411255298,8992153491,30593472102,236807976,34941129086,9189412765,43553738529,78007518017,508123191,4497041482,25949792483,39478373038,38910977694,4953622741,
   4663632299,589254879,22080278313,637094800,291988820,17366477011,30342079985,235628399,73773365626,13054667074,56024524998,34466523760,21484497713,514742249,
   17371392193,611798683,30963205466,21961726509,9158153005,169503065,311452841,8789190818,26615620792,4997006124],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page90 : { _u : Unit // valid 90 } :=
  ⟨(),678,48,[211970129,56072234889,441277844,13729801526,73410044023,30205176336,30712416930,187853068,56032258251,646138595,416833343,17679341939,383213901,4383206138,
   8983306429,17516028868,839264101,598233209,30936800125,9276114380,4507723903,22126676565,494361080,529356569,13633076253,5131872310,201746649,21828035327,
   9170080361,347562829,26046457452,30533377015,21552786227,100756210,30190365337,9423628643,4344408959,3173291,39294422019,8736500290,30583773220,69419090976,
   21667211583,9100417250,21739038468,55963970206,43411332253,334128158,21918080489,65629052,113535723,580801179,5108543239,77407284011,874584945,120023773,
   22240835926,14707664,56640286989,26476430169,4925574490,30346339974,5041569017,30164544315,904135911,30852789526,692536701,8837425100,4420102880,317220114,
   22253352723,8619191260],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page91 : { _u : Unit // valid 91 } :=
  ⟨(),681,48,[803287499,22045414351,30716021502,26579382360,30503100023,4510607577,21599644399,325280963,8866260690,73539409918,26544191496,4812855450,353002357,755645330,
   9158611988,30206356141,310207869,839788693,130116328,79915931,9332342261,40463343,421420968,511727919,886773355,30277789962,9181483492,5070403581,
   735592239,22155773790,90464151350,43638736459,30749574883,75590591,343368729,12960623558,13649984034,522082421,4623262935,18049343222,4379208629,30654943798,
   213608747,21743232863,763116186,30130596847,43724978259,490822418,4320357436,4770454594,113535856,9441191376,905054563,503929374,231303358,21625268945,
   600527178,4606748095,626478716,17449183099,52371008475,657148646,43755647529,214788433,25805024334,491084601,13064301123,4680808,441867969,4527450323,
   777402443,708330510,5084952012,70282274,13302784088,30399947993,881924800,21983615474,26551138209,30333429678],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page92 : { _u : Unit // valid 92 } :=
  ⟨(),684,47,[256272420,580146093,26605660964,9248852727,13559351557,414343355,909444775,800732118,17841146555,606687501,13283058102,469130531,30972447158,782120901,
   4616381866,21722196115,9490862221,446914236,120155070,214657443,466378086,8880678661,901648430,63925358,6253746,168782546,4501694944,4513229214,
   38300846,30596225143,30076267725,161049371,157903661,37907641,13382998833,5028069599,9061293366,809251429,679168190,5026496801,64650111353,39127506210,
   4664615820,13375724494,73807705590,492002235,819605526,4546521264,26203348956,290350916,30864585895,73160354693,578704458,672811443,149318519,9171325963,
   21546101916,222587306,635194965,17250872478,5154940131,814231936,51997897,30207929247,413557040,30766679517,22352436901,217737697,13554240073,34824609251,
   21552262306,737493116,65432772,30066830605,654068799,4339952876,8826677591,13175646058,632573648,8761535269,60482544804,254830790,13338566338],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page93 : { _u : Unit // valid 93 } :=
  ⟨(),687,47,[30186040360,685000805,4413811766,430137431,30506377116,47148289,30184467516,621367349,13762830109,854402909,9011880172,13520359079,115960914,740638788,
   648760608,4417809468,17837542417,207121001,30194625572,126643251,584668196,71331060,22333695549,482696430,13275259626,447962978,904925615,9263991326,
   13161228348,4355222805,9500429606,219965988,34550934254,12916124997,62614805,135556131,38835481395,868950793,1928539,56230961823,8633281852,4385107156,
   4705575371,12906884437,98397372,579359951,4982786147,557602524,9010766130,21486333281,8831396233,17432471850,359490728,51869607450,235694528,9074334965,
   4445137912,841624509,22286316339,908595131,65288348951,35213224027,43807549194,207579810,13550570347,8592452988,589321210,8889788288,310077203,56228668140,
   9490273738,8689249505,902108354,30624798420,21582277833,30950890752,4970531397,22241557614,30148947228,648826269,30876119935,8851581195,26644193741,25771732372,
   25927183351,39134322045,13188622191,700073738,899356354,164522965,481320291,4607272728,837037409,4451101702,18091216559,812921669,265906426,4335627666],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page94 : { _u : Unit // valid 94 } :=
  ⟨(),690,46,[239233519,4370492761,8969675763,64627174152,4453854228,832515795,917506296,593843166,895490434,21632543780,26082371391,4343950753,9196753560,18015727140,
   4434455690,230255186,5037375747,729498384,17471793193,9152517880,242641394,26601402182,5200679972,17672330452,4835203321,340682253,13244589343,5110969096,
   30248102828,43322795133,436494541,4332350928,5150746870,8777395110,31747554,4859451124,13037694062,4525484666,12901445108,8640163280,111832363,469589675,
   22222028935,47459625720,90437675548,68840883,388981698,8928192091,8825170530,885923546,819606175,60596838118,191589285,8878712968,512252816,16215563,
   17555743880,546920623,5214636515,17738389417,9066798663,248867333,35274624794,918621110,311191475,34760581949,492264759,8967251089,17673248040,609374934,
   17322437860,9182074021,436756775,8681975219,13501813283,227568348,5134298706,22241885596,17476053108,598758411,4551174645],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page95 : { _u : Unit // valid 95 } :=
  ⟨(),692,47,[17579271033,105278867,794900595,4313607751,21505076803,8655367695,30934181338,306735134,9131612545,34381196887,633819255,5095765869,889134805,48093539362,
   22378911738,80834046,809186749,13021113657,670977060,34811895914,34459643348,582440430,925107923,281700678,924190864,59010636,8595205765,13558238211,
   30078889609,471359288,21659806809,30984310402,13104999278,256993860,22275504099,8754392283,521362303,8692133360,5222237212,13474813288,147549502,4529416976,
   4761739174,110587358,30285720442,21475651240,442458440,410542916,218786703,813643094,9255603501,4349128322,30137937502,26694781427,280193423,43109870863,
   21558685254,93613611,13045624082,103509520,4863645595,178089146,9416356523,38731476583,352085640,90728258222,360015396,21605674416,39551900907,34707629759,
   479223538,34648451416,921636491,9348857861],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page96 : { _u : Unit // valid 96 } :=
  ⟨(),695,46,[39213815957,183856301,64647162788,17981650990,17451018765,4672677201,43745032569,22308335924,43366114086,21880005585,30454932651,21556981366,99774018,18060092395,
   5157300642,21879088102,5155793436,773209525,887169395,323577856,129789401,56390146306,13708440497,8912201752,202075216,794769860,8689708628,43645749680,
   4414467598,234056554,422273771,56307703704,51755576315,9079185016,43028475553,21727767260,9137576400,906238376,26223862005,564549718,22258072608,303917306,
   13766108173,12974059149,81772309822,17935450363,4817837040,21952094055,67858121,38725185220,304244994,4926951846,362243677,60483528390,22091748169,30863604030,
   9475334838,215837720,30087147285,24866580,9358360295,5124207302,18000852137,363685461,228027331,26210820587,769343175,931071455,922030228,26597471027,
   4463947099,30691250791,53374727,399402113,102067851,9006703488,124612154,26380817425,8603594553,30284016672,4443958738,868034780,17618592307,931202944,
   22305256138,76246757,8666246885,5064769262,50229022,762396728,22398701570,22054721336,926027300,8831462275,25981774949,739853288,25929936297,866199954,
   13526651102,4832844544,927272241,22158396379,56671940941,18111596452,17786164399,5001595084,327837760,25902476853,22359188434,187395348,484204343,8980555045,
   8969610686,9400235880,9231552751,8655892244,93875918,4325011280,312371451,4930228657,34377854815,13785767324,774127208,52311178976,90335964704,463102151,
   473391123],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page97 : { _u : Unit // valid 97 } :=
  ⟨(),698,46,[43251034490,17665384248,34391158622,17755297745,5062803342,52179587385,34661034368,9392634147,508845441,824390811,4567231140,4596984192,34997555591,43302348608,
   21749066389,802634040,131034728,832385764,5228267431,8657661755,23949181,22391363176,918361425,263023369,5218701814,30936148155,291727877,13820756559,
   13279061302,13558828403,189033803,34845908829,5204023976,420963248,39034709504,276064935,4380520230,9501612400,4312100761,4369575747,21478862750,409298021,
   4407193298,407069831,47256924064,4418662057,8706354887,4482821472,8799743183,8904337708,712919151,47463296149,40791954,127495844,5108545380,13627769876,
   135556743,922227670,43710824748,34745378261,5222764501,43511273844,21639949821,937034496,767115325,8860887806,4669204089,30943553266,662982410,5142163429,
   227699822,35144023367,151350866,4594231794,680152314,45445035,8912464124,546331361,622351270,34715625331,30302694441,13070724507,47776226339,292907584,
   8923736200,21792450879,861744191,17438501766,92041043,39591740945,4490554729,8707600126,8985077115,633819780,4495273298,272329496,43135495602,17260048260,
   13115747459,22116651449,695749428,21950718086,7434230,80506766,56718534114,547314438,13315892099],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page98 : { _u : Unit // valid 98 } :=
  ⟨(),701,46,[154234492,5154286929,428762031,5234622830,56483598597,569727256,4813708652,34658609722,4589644391,17189335054,17373359530,17675476794,156397185,38760116060,
   5121062272,71135168,157118081,813316163,30404733064,816199605,38842822106,17276956552,44593154,4341067776,30117359610,25838645211,56514792829,207580517,
   21649714741,946218,682249539,144797400,583948283,30741908973,831009973,12941291523,919803871,8653402102,43595289004,30250331653,13402725819,5075582655,
   35298543773,30289784064,122384205,30538490118,39579555117,17469369048,61108235,22395164649,5035148659,84176858,24997955,30067552333,30265273787,153448144,
   13205531037,339962049,22089913623,4416565090,30390708580,8596189267,39428046895,333408529,26898506,75263999,8606019671,843919884,460087826,13182659230,
   18088533484,747062411,87060455,5236065964,34859016022,135622457,102264764,12916518999,34699897046,4879177794,13053882011,13157297062,8869669731,4374229005,
   145518363,4349915203,133328723,238775499,4312690800,9244332292,30388939167,105344965,4826094844,259812392,773341309,21945672066,8865541019,17454689187,
   501702479,881928218,26312203287,4744110840,525819251,13711259241,43673143373,42627181,35156088,4773601542,9298463335],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page99 : { _u : Unit // valid 99 } :=
  ⟨(),704,45,[790379933,114782149,4503858644,500326280,73045536914,9064636771,30250593904,39182622060,22111933236,227568985,9535160417,4421414827,22060619889,9410066441,
   35263357208,169045733,12964294736,30295682382,574183825,23818419,231501135,317680178,55472270,60962518378,129396659,138768269,13394140938,18101246353,
   764559980,17427229915,365193226,8742596430,922491150,582572258,47822821707,30906135456,4619463159,8884939571,676286190,90599502,56246887822,946471040,
   30324124803,30105825466,21594140659,34579508677,13636486312,13530256026,9245315451,22018022520,428565675,4346114236,262958198,431449221,30910526167,8700981286,
   205680188,13066137304,18122476358,22170193075,417686881,21675667043,9245839751,22238348009,30831297133,56651973,20410611,4448874362,22394510161,5230039680,
   703548345,4307120380,22028245949,42989940966,4562775142,34976060892,55987236744,5156777749,39471888715,5241112390,60143333635,25260284,21986893604,547118164,
   8593895690,13640156252,18087944344,4928394277,4536102233,260598967,17209454857,508780405,182873850,497573964,5125912214,62484699,43209026764,17336070032,
   5224011517,34424254681,5167262851,94007438,9122766233,4331106572,4798701537,335309270],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page100 : { _u : Unit // valid 100 } :=
  ⟨(),707,45,[144601041,21857789829,18124311347,209874519,9320876077,4406341725,501178391,26230416111,228224469,17800910227,13658505618,21597876275,13354361434,139751405,
   4884813994,51731394260,669274181,948634808,30411417951,17426902346,895886721,632509548,13015216159,4342116622,531455439,17184289075,87322809,30557954238,
   21949538829,666390699,509501326,30282509879,13674102534,437150861,8594551109,203320998,17607583015,17735310313,17635697509,13824823473,279669829,4838350065,
   21776264048,25784639,356018446,13111684616,69013564351,211119738,14381388,9418192798,60797374630,4409356416,425092446,22339989245,4551109925,69651076781,
   8870915147,64919789765,405169806,472343139,17987746768,38792491052,141193247,13609224572,22004588075,21916771431,232222197,122122356,17392496262,55965216852,
   17336135645,22317577373,583817610,13617219687,4738475095,606689118,309881660,842085585,7762286,49312074,113537186,409888354,38433114,13429792006,
   22050921041,30961837546,17927456318,9462754638,4416237712,262761750,905126711,17978441168,30684108343,427386223,4454510568,5181745499,37974383,370894993,
   30627093412,31003251558,17181274507,9104220052,30933003957,55995953130,38658142606,69637447261,5730708,17238880605,498950346,13427498343,103444722,31015307350,
   51571159438,56548543302,421225965,35166829682,29651347,114979021,17852223629,162033659,13831245224,120287418,30880774847,21699522160,13411573433,60701891297,
   121014928704,4894775384,13747499117,5106711459,39112303545,7369131,944967494,653546190,21521199504,12972093753],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page101 : { _u : Unit // valid 101 } :=
  ⟨(),710,44,[22165081724,391997358,4856175607,30383631151,30555922815,9399843872,13564006373,43350255420,34408526234,385116183,476734094,8809901751,38880636557,43280001729,
   699616616,21966315919,30467319600,56759491629,82291609344,26137618695,34944539128,338913896,9044911121,25806401983,60418845819,35285048351,43499412756,4777468476,
   595876085,30934118173,21926601804,8610148817,4995173739,117272829,47716262657,375089333,21805755086,4537675296,51610743181,22392872821,96104779,247098879,
   304114678,4727268754,13096742674,34748000276,68841885,22001180435,145191063,135426248,921050731,13730526489,437019991,5144720430,34473275686,649679771,
   5032921205,26508413021,937825833,29651435,5018700412,21761649851,39081960953,30634477,233336458,760890633,38755791195,5036918764,916594818,13423042109,
   5215690459,4316426748,30330482055,287403200,470639428,13537334114,847721681,30416923141,141521094,759907656,929045303,30502643046,151220382,928586616,
   47347691876,46625260,17304482071,5025122744,4624116507,591747494,17955439315,17338036354,854602583,227765966,118583605,753157733,22408010069,85960716763,
   30209306826,782909861,30310428232,99013455563,18040697325,38796685535,81949111,511139971,4308562465,9282866886,26528269739,8739385535,18135713480,9275592622,
   5042423641,823016025,461792256,193163214,4819935097,18130144824,22142669270,17814017427,30520992870,22297393794,18003933753,118059347,47992751956,282750237,
   856306485,386951289,12978188715,17270600116,21509206565,35052277491,13390012691,38660108859,13740815201,13264644324,140407043,526802801,497246638],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page102 : { _u : Unit // valid 102 } :=
  ⟨(),712,44,[21782228027,4500582299,879963475,176779344,903685664,43324827945,30435273062,5064967189,13176630494,13763096026,96170423,25896776009,55951978863,129397058,
   5074666125,25804567102,293498071,13770238964,4811415639,47434330132,8815341348,23556687,856044441,25937277080,17460194652,4908931039,12932969015,771900393,
   21655679056,34478453116,340617963,4395921852,17887743284,119763322,317877226,666391116,849098058,19821150,13101133684,39376604002,4396970434,745228313,
   894445950,626480815,263613958,47446781917,739002635,829700496,485581496,13585567291,21572252123,5253629495,248016529,17238356541,13395845351,8910891999,
   9289223792,4690110547,94988231118,18043449872,4728317480,17405275975,4884617820,26673948312,13779610013,407463853,9031869863,8830021342,43732189803,17260048925,
   17603126991,17664598753,34447651340,77548580588,958793576,9530971935,13058470055,805846625,22005964661,4675103031,25653894,13597035761,22372165904,22224783275,
   462185591,26653240620,111899088,39527133218,8816914268,30909347518,13249505802,62157407,26350738260,754992888,4494684190,610818181,221802375,12941816429,
   756434630,4412240326,30715106417,26334485706,43308444252,35290815663,350907069,9116344307,4432949623,13164244407,25870692873,9109856378,939923560,60679872014,
   373713324,64466547346,303852752,815873223,13845661208,607344885,684722,30571913593,4314002094,34748131570,9212680050,4836187864,478307210,561798435,
   12921172643,13840158186,30469679123,34512662852,282291632,77623900,17419628319,8609559223,9090195975,607148298,27292339,76378723,18105966419,585587478,
   210857978,22436709590,336751492,556752289,285568410,18028246594,390162671,13115617136,13048115487,483353414,359492220,871510226,17488899256,21681369119,
   225341339,4900215115,55210652,4573916641,347564817,30345293268,675500504,269250109,954601286,798441528],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page103 : { _u : Unit // valid 103 } :=
  ⟨(),715,44,[68973191,4480069807,12993196569,18141218720,8719004114,70414989,21927322986,4863057097,17766963993,30198952389,17343082813,294743397,854603043,4577455579,
   370436630,17421791040,842545118,18143904114,30535672906,368208440,13804708469,34524262722,4820000874,4725171936,160395611,4385174134,810368598,30941655006,
   9492899943,23950065,852178396,38812217712,60388037,828324593,26106948543,21819059055,4297945857,17920313787,30592426057,539778900,4647643919,17355141403,
   17753988210,64760671189,491610878,8700523080,157905278,451503534,12931658473,21802282041,5060773380,60188095190,30395296792,22329374076,529489974,4664420946,
   22183300653,696471474,13595397613,4337464059,9027282588,18144756778,141062621,102396531,13322249887,4488851652,43451507290,511533476,12893057821,35287080992,
   116721207162,22220917021,22295559346,9553184891,182022420,4337464072,4824064087,30090752796,30494713631,5019487275,17466355194,4637289393,503996995,39417366198,
   13192621359,13351347423,4314592041,30325829351,50492168,922952221,17698611504,17586022534,25891336776,13292234871,73822941,591747863,30966622575,4714424272,
   13817486927,13148843738,22436907833,966656401,17482411381,4575030862,17218761511,5261296512,43079397942,9014241169,21838719690,13502863527,8806821974,724192356,
   38849573097,26704616832,8701768321,26302898224,615471341,21590798965,69173994952,9098715665,227766290,43888876446,164917665,218591318,198602973,22376753588,
   320957643,821181689,22439070059,637228745,4599737719,30115656494,5042030926,9298005661,12909835087,943921509,43473527040,26348182656,707219138,17196741466,
   61040371458,21759422022],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page104 : { _u : Unit // valid 104 } :=
  ⟨(),718,43,[21674815715,26192406479,22017171348,55945097891,30579384765,4480921919,748112189,42997412674,38766932639,26645442872,30180668052,744835516,30519682532,81700221659,
   545283938,110850731,13119746044,30935560830,8807149694,13852018127,4318524264,13180956139,22419413370,28144487,601250436,8873209449,388590019,237596655,
   34511614473,13386867392,4361319219,22075431578,60368777190,21902944151,358705991,691687646,4735264482,8731718209,453535249,391145900,4809974230,21804575900,
   9090589412,8987830609,22155252284,392915349,13227748361,22062914510,30146130714,21595910812,4577783422,22042926489,634148704,747391376,17263981339,8969611856,
   21775936982,8603399051,9550106598,4664879826,4989210796,965020446,21891410013,5105467245,189296987,43629171316,22058982465,969605135,148927032,56781838516,
   8659694411,30190760605,475948218,211316948,429156270,30930121782,4847001360,30456834498,72053582,30372294057,240676869,56481568297,584604748,39189831800,
   21784849815,4695484759,73291886291,4707215539,9546306426,222720148,961482646,195850571,69021167090,30397131951,4296700846,21328807,4825047271,941628414,
   30270714126,43316243232,29651876,5202520321,17982046497,21694935215,65434480,4757611959,26254795834,9344600262,13824105786,26390583542,282881714,535847038,
   8796664081,26151643749,17376964944,691491129,60516166185,13157101336,4663831312,21663871369,13428547562,8630072234,282095303,21569696570,8773661105,13799532278,
   5251666947,73839754512,21559276379,660886750,846280924,52100226707,38761755417,17738063562,13265758859,4854406832,30406372461,35274303257,21905762259,17889775387,
   72905604,971767895,184250814,8885661275,13640616151,902638320,47886653179,843397523,4806042255,22325704711,21581230895,309423579,43789662804,681005748,
   12917371859,17622394673,35222336889,30307290,39210999570,38666400744,13353117081,56580524638,30263243132,43064521501,30242402810],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page105 : { _u : Unit // valid 105 } :=
  ⟨(),721,43,[13601951313,9510069640,965873030,13454106113,146654517442,17968808909,12912456677,449341140,165442114,252538875,960107169,34239459,17645528528,21720887345,
   30510114585,30315016208,17729609647,8769860090,18137093320,8615326706,39510030154,901196733,18048496713,25911128774,73967277973,4336940009,681202398,21956093145,
   17321063116,550133688,8885071505,39566125243,8635184104,13374743621,426141779,531128639,314928589,8681517959,39478377945,869020754,4592791167,13799532488,
   13288499617,17360515599,225931496,17292030798,26224453287,52409414705,21690085687,13852544274,13020852980,30977960023,43802376213,945298413,60897773403,60316217843,
   4623723850,499606443,35484680,960566075,34566664566,306212410,12989657970,12350492,9563996493,30439598895,192180697,763054131,4405293924,41251849,
   183988749,17702281737,34408330240,56585439748,22380751555,9860133,812073009,725962108,30799973437,21945411000,12903216164,34941459763,17183110187,806240578,
   27096096,798507673,9086198780,793002888,693719450,61032639405,21903009886,13433462792,26425710065,243363970,18011864202,43654271051,39053715973,723275240,
   8874061609,21590012773,462120533,30964198618,13513545942,264073185,8715072323,13694681283,780879266,537420033,956438196,5080499429,21869980233,538861798,
   43275087256,22248376014,365784006,22431798893,9925698,48172114944,43351894510,4620971415,47314990073,370502544,43342457455,444819325,17464979253,30780378890,
   8669590504,43688348665,808075563,56769978637,21556458469,4446188262,9308229302,21596500839,763512939,18105902244,47543341,30973504095,21583655832,142177044,
   695816589,17259459568,8620110918,9220872383,5049960885,38875263314,46101556,848247176,21587194769,47251747928,4599410316,718687931,8827793625,108032932,
   9110970982,240611526,21759422288,927474764,30167364537,4954412494,43498496064,17352520333,30144230400,30437960589,47532109627,13024523058,128873313,25985315207,
   13051916975,8744432367,960763083,8841097342,21806673276,22019727515,73456707530,21895538959,8704914331,34822776448,970919054,73823255,25977975232,51679884090,
   34582065508,34658217697,684282654,17905962475,8704390057,5243476971,43854670819,975701524,65000463894,360934461],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page106 : { _u : Unit // valid 106 } :=
  ⟨(),723,43,[34864980918,625695100,964694691,380136276,30171493327,436037701,17503972843,30527219365,26380884720,9566356806,30128239687,9219954968,22100203920,60130227335,
   24736896,26052554639,4653018226,4299125901,22428719511,21521986669,4640763145,4447499044,8921902502,342715694,21505602692,202863114,8739386165,34935823927,
   36926593,13563483126,34383754382,30204064616,26368695345,13527177203,17338299154,35033076887,4512772527,977405168,34582131089,13176303444,769411080,20608154,
   9149439917,18106754394,217674167,5272830987,9518785711,22330357920,17723318532,13647497501,178746035,30131778663,35278891036,22428916239,357002405,67204200,
   161772313,43883176749,17239864446,30917409120,43553872858,60169680032,30703573111,425027880,659707460,736906464,670520595,13135737049,30111331485,562651023,
   39176004310,496919709,5015097124,9160974047,4485182091,433350840,43557608335,594566349,17242092682,8715662288,38779712467,30445300637,8740434791,846084834,
   30144361576,8869867503,22282256941,25846903923,56157498954,13477633287,21597221865,30123521182,26443666645,21599187939,30805019797,13036712814,39019768943,26453496761,
   9516295726,566583129,8824975728,39550922580,828587631,956701046,4326520011,22075038820,127497181,30267765333,842808243,13454106408,17863693248,21868800774,
   25802077392,4442452876,30515029972,278949901,8608576733,614488854,8717628390,21697950165,22450277383,238317926,13651888347,30070895848,18141615843,136475592,
   5091181639,22285009385,393702168,21742317695,6845678,4603408129,485778839,362179758,324103776,25195751,30454147926,22372298553,43191791958,26647278677,
   22251587446,358051046,35336227694,21639689038,13460332223,30700165412,593583398,73995845716,60292035425,56055394815,4897004649,43650077178,43498496259,8825434522,
   30843356998,21645980475,26673884572],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page107 : { _u : Unit // valid 107 } :=
  ⟨(),726,42,[507995173,461268816,190411473,578903689,43868432713,30132368581,21736485073,30209962947,21985911794,303066966,55858525444,22033555523,5107433919,21996397360,
   81702581370,30686141097,21583066204,4575293492,22170325674,982122673,102134899,353463614,4360205524,351038811,22224915353,285175820,4555370727,4330321156,
   34568630892,4939864150,225669628,782911169,124744748,980092974,60446502620,30322880773,43532443215,9571534162,17251464403,12964426945,13866959898,73971276470,
   17591069289,362900705,169964389,8703931487,779634520,34565157524,30138201303,931407213,13278866266,17330697162,52127751652,978258814,4305876269,302346113,
   21975950545,427321738,9528812225,9119163076,4861288399,13204352729,35326203278,9363277925,9558692891,4634471940,166294409,26747473047,983367761,21849074795,
   143684603,542925250,9300824325,5273619361,22902070,4522668559,5020077879,797721750,5146294969,30807444705,13612109556,697062076,596598076,56393425026,
   702435866,25992720954,8631579949,21915134180,17542638855,399141687,5264905152,13245050153,195195640,60839973162,125006938,34719755564,9573237890,4396053681,
   4594364353,5171066226,26621393617,8657204494,21496558925,31880517,962205884,4318655822,22108854723,475489983,30516275271,100234429,22292480346,39594959553,
   13628230897,554721523,5203569964,367226083,846150656,4297946461,30558545290,614030271,25796441427,22208400970,790119946,5164709640,22111738245,9455024146,
   531915465,43260145510,358378838,47549018020,26092662503,900607868,12935394622,418146891,60659163900,13402530786,978914538,709906786,42962548070,624122580,
   940843710,4383274225,5050682192,30256296750,9557710305,300773329,607476848,34825594743,60423041048,21540795690,9360394540,34972654577,12987626700,22274786445,
   984744836,52503124096,537551468,594042290,30170576068,26158984165,648042615,9394471885,51660616848,43014976818,22389009364,26379377737,13344663524,21708435998,
   4484920132,43508523201,857946571,17329583132,4635520573,13542643583,30817733583,805258174,161838053,4652166530,26180086485,214921899,57898315,55889196369,
   501245229,95082929613,56379662823,422144559,26755530766,984221316,22106888749,13823058964,4589776930,43117474764,35318078348,399600494,13523442057,367553808,
   379088001,4772226779,43472806819,22146602508,5253176252,25825473884,22363845343,42958747021,780552153,9252984582,274624745,796607823,761809579,21788042,
   22144636493],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page108 : { _u : Unit // valid 108 } :=
  ⟨(),729,42,[8999037692,133271221399,9292108436,5238432337,923281764,17353307074,153318442,296185899,86460031169,34871469194,62879068,214069964,13461839717,9495981702,
   30890344546,227373680,304639965,56084492743,26280486051,39639058437,31050957748,4659309903,34808883389,26128903569,5272833991,938681419,13856150738,43110396946,
   589258338,22461743509,22282584990,30909676755,60887223144,13184036897,60213654844,839466469,56145047475,430795232,39621105659,9294926430,655775733,21582148861,
   5033381406,937174275,248476135,73070441856,17186518448,21938989024,4413027545,867711015,915418136,4595740699,30852007690,28997030,30104253851,26100723431,
   61070648227,5245247486,22132840390,13285878675,43155616545,17668662858,39053519794,38836728757,9365113073,218002131,30192596157,30569901,22199291909,13202517883,
   13258353919,9067390737,21604103354,21693559505,21704569475,734416571,22362665880,43155223338,43933698609,26145221865,26899892,143357057,43934288239,39581198553,
   13210513197,47300965777,18049873864,4615663458,9317863325,38864712468,22014354089,656824314,742542768,631462548,26545113344,4869021659,17254413681,8903618480,
   56046678793,39588472448,139752601,22149551628,55735705,4899364144,237204057,4685655090,930817929,43852836811,17750319153,12898104779,26452317492,34442671461,
   12994114839,47505437091,22096468888,4755318850,4680674427,22321839290,22101973779,854145868,167867422,5201931994,559702304,21891476191,39059090314,61896095,
   86254775801,5186204419,8766321655,9229916630,86537576,61089848330,867448974,9302135233,9161105461,26752453902,52116152257,577396655,4396119360,372469041,
   8889790547,534733608,611277993,5252521326,4536431184,105280822,13024720051,8943463960,22229961758,895693303,881079691,38041038,428960314,30869308560,
   21663478715,13639633969,13866962424,17576520705,22110362199,342781592,9424093017,917318678,8788013956,222065381,379350244,4565070190,483550941,9115952092,
   24344033,955850328,13097726760,38630869,34447521141,9215499098,153318528,60453252975,9561773578,4907293857,980815723,748965135,5258681005,5042031955,
   30865048922,30328320431,13862048388,467167225,30121358785,61025169954,958274919,52484055857,978784599,4616253330,22180025025,60198712748,8971840723,42970346992,
   421817015,448620839,18133426069,34873697491,21979817336,938091931,207975257,21598270736,9269958075,9338899747,30215861403,34502124,4600655930,8976100517,
   182809592,5105140684,796345879,5125062729,4494226327,8728704215,9465378582,766397106,8739779750,4486427592,8608904703,13300230946,43204309518,4716391117,
   9331101250,4980233521,21601940749,182547458,9369569475,554787268,4526469827,17191826951,3700234,4536889976,30691842911,4675235073,60329784222,744377825,
   9401871,4941699436,60159194629,34503816403,38774207800,17353897023,626744178,13187313779,258109956,34746756279,4476400666,175273021,9421996060,65244447308,
   34739875090,22463907568,9209469997,56390214091,35297240633,22336977463],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page109 : { _u : Unit // valid 109 } :=
  ⟨(),731,42,[587489055,4321474068,21623829704,21604955418,13043659931,143881443,30075549221,12894696998,69192148956,5229651801,34429302240,17252709852,8970988826,190804985,
   906899394,18038930178,8756688002,13624299199,458582220,8804528998,4949760196,8938745510,21979620798,947528411,22345889918,641096239,33256997,30284346185,
   342060791,22194770258,4841628327,648567156,17764605825,20280887,25899988280,34506700016,22465807655,9062344698,388197585,974591496,26548783416,642669078,
   339570461,215577455,5286789802,22423478945,18013700119,30373933156,47986200214,8753083564,21492889155,34375366214,5027418064,26050130299,21640869026,531588070,
   834682878,60351804236,881407583,17944890205,580411383,599612999,21624354038,22061080440,911814335,4751255829,714625568,654203136,8742991083,558588371,
   21507044934,608132489,198931441,17567804655,164328630,153187568,8817374007,51592918577,43128484974,4504908721,21973526108,4657999405,8859578862,25978237886,
   34857248372,21746774491,942089588,17621346828,878065488,13769520591,22366336044,56790163518,73082762780,51690566916,21583001008,8688727502,163387700339,5249507517,
   56108413393,5198524720,30316458636,13038613757,17510461355,30424264293,21521528394,4320097891,8960044519,21834198633,8666510868,564683121,26193652510,5163268497,
   18051840198,4788217554,105018825,22373216924,18118354667,244347602,4416107923,54359624,20412017,34643407242,8777397336,21681632225,12903413364,21702800210,
   13642779818,417819525,536044491,60866514822,21614458196,38714570314,17643563219,56092095094,17217320556,755453194,248607424,13170667908,80049698,51836317982,
   34895475,4510610356,31054040048,21894228857,13637995878,4413158833,22390582834,26269410941,556556860,9056053430,13012006290,30160877054,8922361787,186283125,
   30427475556,4573721038,52301679665,624712773,21485418129,911945566,73227662292,241070862,993920283,21684909036,322138165,21672588347,13046084872,26148826537,
   43068061123,5040918141,77990876783,5015491024,9084167925,725111106,13862966764,107873789595,21666690154,13133902558,21496297117,978785666,21755097560,30964593335,
   21884529699,9541395161,8618800795],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page110 : { _u : Unit // valid 110 } :=
  ⟨(),734,42,[9410528042,30898143460,9502535525,30348308928,364998247,60323165287,4492063826,43661546230,26347921566,65306048294,17295242721,47792153375,14710443,9065097292,
   13643238633,56798748061,350318363,23164586,21660333215,9359477590,940713713,21816635264,9477764550,7698102,434662096,17459409395,246182666,8917774364,
   4364269168,13389096549,944645538,8748823862,175600865,825115269,603741810,4876886114,590634915,30986087727,5182207492,13142749880,13628690181,351498018,
   26529189092,13429334906,30814195270,369978953,675043166,9535563128,64736817359,52105863617,699552924,21984965,22274459368,52337854242,248869643,43649881228,
   933308846,8960044626,940386146,13881638989,540632019,9011358638,22294578075,34811636202,460613986,900150031,21686481952,4610027711,301691204,13300558853,
   43582643153,5168707899,4835206114,13401089453,321876092,319778963,143685021,13617418403,4606488810,35215129878,829833704,34996509562,26022015745,13449126403,
   18172021737,17559023091,4923153492,8917250124,944055889,5069949652,742805333,60526587152,5126963602,5193085879,77624971,22139918494,970988345,22397267265,
   21669377184,13151531669,21814734795,680089341,958275845,22105054253,21658039525,13188297033,30256755890,453929445,242512731,9535235585,38843020489,12911081186,
   30962824142,17322898868,35013024228,855129415,4349916867,21782294825,13838132013,668620879,13567219408,43235832312,22352771218,21643294019,22470002978,189691089,
   38958824,22225768040,5001663501,22336715788,13340076522,4796409576,22470723660,81828213754,43669017223,30303482769,25837270719,69291762056,21586671174,34433169078,
   13124858764,8981933436,13474750478,308048188,12930938603,26764053309,4440880584,8725558773,5112939602,13249965779,21595059763,13537794588,30740535217,5157698565,
   4570509941,4955658576,871250498,30413189019,364015334,8915873938,21956094045,90207899,13713556103,90357069186,406482125,51698365847,34483172913,769805294,
   52465708213,85358252,60709757177,13780792514,752307815,787171681,8781722856,181171494,510879330,30079285021,12912326421,854605248,48723709,34645111340,
   4974204772,81950396,975968679,91518627,63403750,46233347,340881408,26174647535,25821738748,34545693969,882915290,34961776414,30114215683,5181945590,
   13378873242,579100963,8920264826,26205776702,13212348569,4497568947,18087948760,34707959734,22222688023,34926060086,282686032,4824261915,633035839,173700446,
   5263531407,48091643734,13163852406,186545434],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page111 : { _u : Unit // valid 111 } :=
  ⟨(),736,42,[31051551552,13089076400,215118953,175273308,284914244,12930676501,886847254,8718218811,17885123719,38968848687,26764381319,34700947474,13471277207,30447660582,
   4834747489,76904162,21696377927,4497044680,990056708,350973867,13593826339,21487384382,998770373,262566675,86408259244,52360725536,22449691338,8770123088,
   30350799433,4584927781,386887165,131298876,73352572992,722948723,774130575,22469938278,8689055407,187921702,64561444390,9067391185,121927266,22410111585,
   5295374900,30245811535,13866506018,34707369946,467298683,998508506,22118357851,137721385,18053937688,4331370298,584671445,22416337016,853032551,840646849,
   30673034945,133658175,9196756708,775310200,60647958034,498886515,458975755,9276839628,22092013043,5133451570,5116412985,9432547445,34821269994,617307640,
   21530834731,5184698046,48069297075,68384533,21702014016,17191630683,17218303816,1000866754,5074078462,13264318073,249852826,52056188485,97089233,86578649015,
   975117106,8602482527,18155641565,21840817952,17357763964,603545413,30090688344,411462872,728977885,790055263,4338841414,47702043191,12959708943,17941613957,
   17497616698,304837051,22398316091,1000277540,86081369449,263746352,21525788480,31013545546,988025765,4921777444,56719161,8967712411,56473770997,52465839491,
   9368259378,13681379442,30311871421,9526717015,401042802,4485576000,8689186520,26574014270,4349720387,4391597795,4458640855,4491080995,693261888,594894880,
   995691889,4717702222,580673883,5232339516,22429049983,513697428,5276112984,34603627489,4777404601,442460980,8767174040,21650437537,304443865,13246885742,
   147617329,38881031273,60240787138,24344438,4603867567,22415878446,38751729393,4881015030,13024523864,39648170003,4853424964,987043073,412380404,113604291,
   17412158536,548496401,568681076,5062741220,4584600177,18057279970,616324685,4574180049,13227618393,4765936011,4347950945,309621174,30708226996,8887759402,
   25793689478,179926431,190149989,402943358,22157154211,4939144102,275477240,9377040926,30320456607,4946746086,855391864,13398730421,39441812005,4579881642,
   13287779718,21860806243,38936146634,770722959,60801833158,13400041122,39365203058,9425994270,987370818,3045275,661346803,5246166544,8912924990,5210976465,
   13645532674,5081549379,4692602322,9480255275,17236785004,9555877990,9426518543,25852081976,680941534,650926859,13271068266,31011448753,26177727822,17364120987,
   21533128561,5003105482,351563793,145716833,64650572947,290026125,4922236266,4677136037,73416469926,107856357621,4838483101,34464102150,172848612,30734047542,
   47924074525,9096292185,4367611743,615931525,13816507558,13708969059,4836779206,13686294558,8901194189,12896794546,4901134192,9593488451,13778564764,8645801863,
   21819060343,21963565206,5253112799,30167234328,4520572074,127563457,17320408717,5125456726],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page112 : { _u : Unit // valid 112 } :=
  ⟨(),739,41,[9516822048,789334541,9220611378,943401245,8817702047,60353836216,704599385,4814783,923938560,8940646455,21627696731,315257268,18061146493,347435102,
   30156027715,9346764482,17403507906,319713674,609443639,9457646688,17286919959,22203355773,61002365784,73556387038,31068521868,17581501903,18098892918,259421116,
   13067843019,12679113,4843463777,21521135531,9324745145,425880707,30810198106,60178855849,60697502425,9335558232,5003629815,769215775,18172940933,30450544294,
   4563628920,41252794,195786121,694572704,4883833119,41514939,4924267891,60181804972,884291840,47397762673,9168445955,22167115495,540632330,9586216970,
   26522177406,581001680,43296977018,4969158892,875576046,26100658480,34823105121,43942286123,9399912201,39161063313,39498170693,8711206658,5236140606,4617826698,
   38713194415,8725755595,13439624194,39088909349,8833430612,30159566685,61107149873,17621871540,17361827310,319517108,21482141674,26633977187,30771074410,30363513480,
   13059388960,30275630408,120682261,43268534725,787892893,9471998395,60329850255,4578505498,5296884537,4886782215,142309059,8850338786,9139545216,8598550519,
   5143806069,9384970641,483420475,22318825824,183334395,22314041921,26714843471,9284310751,13749206402,8931864797,673077563,396127826,17734722594,4325930995,
   105740120,30691253745,228029668,13570758619,18139587653,21507569652,12916914165,43321814917,47612391354,13256978311,93878144,989992415,30461161045,9293944271,
   9032002519,13664930791,983374285,13525212323,90363295316,30752266165,4838417679,17370084833,4599411309,411987338,30919245705,30957123495,803424356,13052376674,
   5246166900,520775364,282817339,13167850298,773672159,60336928126,8730015462,18181786698,94336906,30355649268,622157421,794839488,315912708,4764428861,
   82130462310,8696133481,4400641899,60258219801,21527033837,679172274,12958922692,534472140,17360385574,4755909321,12963903417,5296884880,4400248688,8966139753,
   22466991324,678254801,21722592364,13579343624,47492854890,13121516738,13051459191,30091606035,4953496299,22005114404,139556598,8641017847,205616536,4369577931,
   131495706,759910119,55985403592,17239275501,22140508723,524117661,22466205083,5003761000,31042641173,5017785274,78303335399,59930607,13830793598,60205922255,
   13108868391,21831643233,22417255073,5235419966,4778191220,30732409351,13514202591,4792739966,13826599647,30723103488,93157287,60465508684,276853644,22457948828,
   171406958,17705166484,51681457916,5601326,662002341,21769253619,5194593859,9535891863,13250228231,4946877362,17556860797,618684141,5190596414,21554755541,
   13682624906,839729808,252802144,4709117340,30189778762,21872537211,26561563256,709907814,599351474,13595923781,13253701607,21677635014,9470098101,4309547064,
   26760844886,43504919649,4616122875,35161000201,4836124025,465922726,13268578101,515729241,523855556,5167987776,219510112,30258263559,155940561,8930554164],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page113 : { _u : Unit // valid 113 } :=
  ⟨(),741,41,[17599196515,19101759,4847985816,52485433821,916664895,340619574,60674106688,22209385076,65426558473,8943464615,86761356931,4462900890,29849658,562652121,
   157120209,13349186252,350384334,755257286,21543811074,998248853,30532725397,8999300597,228881706,725242791,21591390079,13240529046,17719715237,724128716,
   13732102496,303461054,1006766199,69228062702,399863418,325939680,150238971,81771067051,355496094,8638593072,639655191,26692825272,296186635,345993486,
   13467673157,920924505,22187693374,17252513806,30551796082,779439240,5175524077,317026892,35206807947,25065561,8899424920,4425545569,4645744870,30963480303,
   21643294390,152598276,8991174270,30094882905,78068797283,26297853604,8716318582,21595649931,9197150265,17997383353,4586107726,160855778,68883412691,419523980,
   13872732469,4354635831,832390205,35213623387,669407794,22292809389,9509614038,26409196862,43252085481,73857581657,13756218617,605315183,9491527262,13605557356,
   9386936841,30496681188,13895139961,5235747829,218068382,8930029934,22096994028,659512136,21933026145,108689350,39442140038,44529757,13141832838,30742894935,
   43039291395,4314855543,77767928673,131168121,13818932751,13011416972,81950745,9228279150,17619840124,22105513515,8599009406,43827280843,22458735524,807880814,
   8733423432,35370565876,9182405027,951724189,8631122023,119240618,21620881215,30188468124,142309201,17583730300,22378621,4453529351,73478597395,22148307430,
   13233451301,202995220,406285920,4964047455,5097343321,926625854,4414601137,4745685991,8948510901,4533876001,56151274108,860307294,850608436,4972894581,
   4763577045,30645248697,130512781,13745995579,9328742997,22454869446,34792959218,13579671454,8641673321,39619929094,30452576091,9076435381,465136401,9356988057,
   42967464079,30253545078,30597932665,480799256,80771124,9581041706,4571624449,30639285061,22264957780,4822820581,13882692603,56041502224,941173833,8888152900,
   13536025686,93943835,4300044448,5286205507,5252851429,17466028981,30212257624,43139954299,5138760345,993859259,228881795,9596898315,940125354,13062338247,
   56227360561,13063517889,407596655,328954394,42039437,13547821869,21681698332,314471088,17255135315,667703984,118978517,1012203833,30735293032,12908918948,
   910636215,30320522436,13666503859,22483503695,13889113939,21729342672,60221650992,17794752482,9599650015,21573629982,4433541007,52543492018,241595702,9400764491,
   30200461213,21609609121,4405360636,11237555,9123030690,39248028115,9402550,970072743,60271523719,73969575968,73440193931,9516626102,13836953902,156923718,
   741167688,168195855,26131198154,12984809510,8880026542,17501811322,21900455312,9546442678,633822766,9595653713,639720861,81657165972,9009341,30610384315,
   30963480498,30133811319,892352803,31045852683,9263274551,65203621164,4495930971,3045572,4554847419,56125322161,955983870,38777550818,21922540633,1002115535,
   379023364,60142876870,4662194323,13483270522,932130654,73457953948,21675669094,582312668],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page114 : { _u : Unit // valid 114 } :=
  ⟨(),744,41,[13059782396,879115286,22225506599,30794077152,60398662775,100235318,243823938,21797040778,12969015396,4373182579,4326848704,8659040392,13762640999,39457081808,
   4390221897,34631808099,39155900,90624453992,5264122722,30926127025,4348475563,43351568112,8975445955,8948838661,13014759386,13531353,56507259501,684480810,
   13237121366,18193711408,444755102,680614296,4657148134,17904522380,5667039,268399760,73952013835,22235795429,184973018,8669198467,84179063,8943841,
   18193580848,34664510284,4625625673,797133501,523724679,5225263139,64444266719,86145142,22439535951,17828437235,194999973,289960923,47349463105,77354531017,
   21848682597,13054605108,259880160,22401593638,187856595,965944551,1008733369,22335078420,13828697171,47085771,12957546653,4347164868,21872537407,9149899991,
   834028761,884816680,421752317,34971148417,346190253,747852216,13268512757,382169095,13189018464,48855244,41122007,22481342254,4340873425,561276096,
   319910598,984685860,1012140129,13095958093,278033490,240612736,17186191603,39498040129,213415488,8705964074,452029515,526870369,4402542664,497772905,
   8863577212,31004110276,25822918862,38939292702,9337524687,22269414209,649026818,144603071,9478683242,26347332477,30692106012,555574593,889731640,22288222303,
   452750410,583885560,8722806772,4397299809,8988356425,21512157418,368144578,4919222121,65173696,38566122,4985739434,52284248636,86846548864,952773054,
   9306985895,22162462980,471624489,38870677054,39490569388,35355236273,17346164577,21658236678,798706355,889469525,22019532320,30469156609,26129101104,38776567845,
   9146885423,30877436041,22467254659,17232918748,5300883555,949168885,773672544,30743878137,22287829120,9553585693,17371723482,676223561,9605284017,4951727184,
   105805922,9256328020,30170904673,15890695,56323041822,21493217543,60571217153,68859164647,661543896,82933927,765022109,51615004857,21855170624,5115955010,
   30269535891,13373041193,61143582360,21834527031,30151178400,17478087611,31054502697,13057423184,47326329006,13892849379,9025121638,4521293320,9046551591,5020144840,
   13365570219,26312074851,4988295294,43130124073,81985957944,30632404075,241595805,4837893720,17316149247,22460177775,86809982379,8840901976,8799745661,4430002183,
   530540360,8609364246,1011813098,4710755969,5035610856,985603433,4993406967,17970514962,319582969,17678756228,8980492241,4466767713,4394678410,98859149,
   140343287,30176082022,43868631985,22346350153,26535939987,22061277933,51698038695,21670229728,401174348,534996734,961750815,18008393254,60872282799,43621243630,
   216757853,4648366488,4518540848,7174439,5068443289,192640758,8847062328,13107492408,30357550087,1016397896,896678158,26750033931,153057225,30457032648,
   21797827300,22362471180,13753335548,666852215,4822099870,616980560,26756586784,335114858,43902904863,30512737482,8747448250,21596895313,4842874391,369520873,
   17889253075,30389334749,4495210197,356544899,4919549862,21641852817,30365479883,30135711980,19495218,21938793438,30295356944,4794116509,30346802296,902182896,
   22087819450,13378087428,5254096971,293041174,5300556310,13791540974,82614488600,30389727970,22318040010,21631629258,402616150,811944196,4904214805,4732448116,
   9221791490,4445337577,30238013305,483748520,43363102408,26009892307,9066343202,47459694212,30583908423,7174466,238056933,342192690,4698238804,21493807422,
   30789358877,30482067096,753553783,30506970424,413888201,8826091000,25798408510,17325324301,591159995,112228496,22347857490,628121456,21583132830,656563375,
   22391567536,608592189,21926800564,56653596677],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page115 : { _u : Unit // valid 115 } :=
  ⟨(),747,40,[75921661,26185133764,631987995,212629159,9568264567,35376465304,99046028608,121256679442,13606671758,4422858848,60848416,13735314096,4841104999,39373460974,
   18072025713,524118025,56268189132,9250430041,43350335,22382262021,5142954792,409104163,5028729891,26787905647,56306985859,21703128647,25808828744,55934220490,
   4802570551,18197840484,775114420,30180210840,8701311142,25963558697,34986745763,4789398044,30219204602,4853294467,30070045027,752177620,8592587109,4457723862,
   21634971619,9588054041,22083625298,408842032,30540262235,26013890013,4353718579,9207767171,17669188217,21536471343,636378826,4406147247,9168249841,88307957,
   17262213381,4555371874,228554323,26002880051,766857195,8692136144,4749749415,21600434304,85900294509,17940697278,60718867212,502622623,49314122,13791803213,
   21992466583,841565295,974922556,9469050206,758993155,9349779686,40401242,38773618847,21695198870,34409118034,8748496892,30595311540,8924263102,8926425767,
   704468931,5114906655,8803481287,25992328844,26191294106,4387666170,8613230963,4436031568,17224268126,34862557611,17263130900,17256642852,8756164573,17855896299,
   4750339249,9523835047,8952705418,945237360,34741121196,30513720596,955525704,17268898057,125859986,904149015,9186337416,113342656,187922285,343110252,
   9050811491,8764946358,55802199,21783475155,171603915,43963387105,630873975,2652551,43963649178,30130665799,77523810001,58423638,9026891216,48216745127,
   8783099735,681007733,21987748108,17728104063,8888742970,561800564,417230573,554788353,26229828735,18187293409,13704120423,18092340810,665082921,50690412,
   38948009072,29325702,5070868199,17325783123,4482299778,181303205,12954794316,17750320330,18040242508,25986365138,17401214642,4857881959,655187250,12963379516,
   619995279,148404302,852312785,4772621171,165115904,84179249,13037303870,9136006840,8754198534,47449143077,4387535133,1007948498,21693101774,38862878480,
   30687322203,616653029,398094332,8670378304,180189113,4665930064,81711757558,434400785,43018451293,35146321277,4804798815,689002939,9212616800,26254732041,
   17393546996,52413087463,9364000583,21700966049,552232526,840844529,4554978724,648437234,86210873,883768536,210859785,5258553366,4747128082,35367359317,
   17769980740,22489992336,12900661671,363884973,8838411779,40204692,26641448784,30443335936,43412712561,9177817978,318337950,8920396578,31048605810,73785036752,
   847332318,30515948842,245200418,30735686586,839730486,81622170030,21675341653,30493273719,13060634595,17230363022,289043643,45644183,18190045620,785796538,
   25459119,34460498209,17712244703,8603269560,12024249,4423186630,4522407598,30177655039,12919208366,13564795611,297628792,987963105,30598588366,97941810,
   8873014525,5100358371,22493595853,318141366,273642835,9404959083,9035738515,973219080,18083166435,9050811568,94795494447,8711403756,9596638407,21550233974,
   121731309,12994640151,20740549,12984482104,26315155200,9149769188,12897319371,4589253797,104429867,269841788,22434425308,30380684248,4623725398,4530009741,
   376467776,359952899,706304010,34548053948,60339025724,994974668,8718219484,21586016538,13160641871,4537349722,5272839016,9262947248,22301067191,30421447213,
   13331688852,81690065256,893532968,13413083216,30633452862,8820389557,76446081,21529459116,4494555009,30181062927],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page116 : { _u : Unit // valid 116 } :=
  ⟨(),749,40,[26461690291,9581501852,21520611772,5060513985,13649334504,950217968,5198002462,272790898,60418323687,56365049901,65388554381,8768419839,970466900,55965284575,
   103212415189,891435948,22047450359,1004672661,272332154,21508225489,18138016395,385642722,30898644,56153764812,35059488992,55989139581,64834858917,8768419846,
   17224989127,181499895,221542146,18080348617,4760628362,8837428810,741102596,4667765127,22245101620,26711175079,38843545554,43832917368,21617866937,86612727646,
   400322610,205354865,47612588483,924070980,22228587115,22490844685,35270113174,13888329638,20740584,39570650694,4660031975,255161876,1009259481,8933765848,
   4422990075,804277081,13782235788,43897007619,724391450,164526171,38955873418,25932232806,466840706,30431539671,4669075840,4597970043,25917930,34429827499,
   30110874069,485190495,93747570,4485052374,47280912866,9173754920,13869523236,386691307,13171651860,12969802124,985669820,39676479089,38762346828,276723054,
   906049710,8703277370,13269496073,17618923054,21957536654,8610806260,18173861118,742478835,51755251520,574842093,13032650935,17471927532,8611199480,21657581577,
   9116608666,13053163606,43092834508,273380753,560686608,35060865248,84244887,4834158516,43780949806,112048959820,717772540,4784614182,111769929,354251386,
   8775628798,31080582911,4976892672,9093343807,21696313122,4356340174,21995219221,30065916423,34369534470,8609692162,980886255,30083217924,17603325724,4387928458,
   26069791920,9063132218,22252310376,60848887512,717510416,13807006986,149780669,38890272455,39582053308,183990289,43299271354,52405682462,9470754367,375812492,
   172718161,5052387879,65246415056,9023024798,55926356373,34667787374,5025125789,38986609536,30485671758,39572223555,433024678,8757606515,175536203,22483703064,
   8773728287,275215773,5088431416,695687583,8893199522,82166244889,309032043,192968684,21510322697,30157339036,13078853607,73693644,9149572680,500198034,
   9397947153,4633228101,17215814155,5014050555,1009128714,194934756,81828607785,35008700032,30444908905,5178867136,4660490776,4423645482,991698609,892156943,
   17238292977,9487072001,4586108188,336753500,43413171439,1023870141,490236739,38812285106,13876731567,43105220796,26762419794,9213206773,829573045,4298340903,
   4651643524,21548136920,8621947417,30208129269,17899411195,9437529257,73106749866,145389805,43131893815,8716908857,489450325,60189014518,203061183,25810205203,
   144603379,18104267970,16022057,9399061246,5157110290,30302238427,604529323,48164451816,306279580,78281174,1024001411,39572354677,22399825066,12915997220,
   56489827834,26324002510,5107698300,17219090974,30801745143,13341781354,197097458,30767660,60695406062,13058340984,22119079706,949169731,13258813907,4749815184,
   13908314048,302544078,223508303,13836889461,325940202,60293150896,372994530,13122500334,43917781083,21490465343,9228083127,164919468,168917144,48527905,
   52029713256,13434054469,4675629450,858604260,4880965,73152690472,452947381,34479765871,84376028,487091100,815155770,8615918141,344093490,5320736806,
   201947108,690248310,18205704495,31090671703,9610529902,81899386146,4504909750,9182798800,8720251215,65960460,30239455364,17257232884,73452580505,638345155,
   5133387396,9613412540,12969933286,43435977654,4994324869,30246467685,295007531,728651301,51770324788,8819144511,4369185284,13571349234,15891027,4664029737,
   766726485,43556233906,17940042293,8890447101,442723938,21803267052,22100926709,13048641738,21577234879,858014504,4517492595,21549513225,5189745655,22190905261,
   892746854,30220122357,993402579,122255743,471362741,10123869,829900806,22331409265,140081466,9237978856,12989856187,30363055384,21501344341],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page117 : { _u : Unit // valid 117 } :=
  ⟨(),752,40,[26557435517,13408037196,13634982798,13022558534,30292801363,925316356,804998133,26715434920,35269589171,30333040163,17256512012,736253261,109148594,168851641,
   22408082181,4416436616,423260034,804473871,21527135,4910637557,30343394767,17909372452,17838202352,12908722784,18082380389,5174607657,13079771184,26424925764,
   168851647,210991053,994057911,246183642,368144969,21626845459,891632831,274626039,22362668425,8866723301,199325721,149322016,70220324,13755957468,
   955460841,911292536,1024133435,30448447890,355300064,21731702412,13643174551,9339098052,21477489266,618684863,22218167429,30087871086,912472133,62159423,
   30480232452,282424770,9153767011,4614157419,4443830576,4576736713,708401336,915158960,73628410423,21576710626,8668871201,35003129731,705845510,311784633,
   1025967846,64588904684,1012995225,326267946,22435933023,614949415,5128275890,9315047120,21793698934,911620238,21760341424,77625897,17567543670,35055426093,
   38774733229,569533948,590177358,4736904861,8705112511,9522000802,9518265493,9608630340,34395814514,4394875377,21728556731,18053808253,386363786,22223016963,
   21711648571,4809845260,4969553011,30985893472,223836055,4556617343,362377899,369586776,72251964,375943695,4587943287,21737731705,31086153190,5155799806,
   200439859,8591604365,48067463545,42993613425,924530075,17382864933,17413076829,26609796779,30170053098,9182667813,325809215,51786905335,520448436,197097547,
   1018695838,30313903851,21977656043,21503441543,17459148280,30125357661,9603126507,30822912720,21845996113,890649924,725112555,641097688,368931436,834357159,
   17879030244,12974520862,8890447164,30701740093,4996880791,21839180451,15825555,4462311669,4987247272,4553078443,13145175706,22338355861,8959259243,56669521812,
   306672901,365851284,22047253979,197097556,334066676,22112198713,87259689,483159100,17559876078,4446583108,21539682909,546138086,8966140446,44989055,
   22183041260,30827106897,4401691124,26188541951,38972781724,13549985163,30953979301,74742348,4687032670,858080161,12938672757,22179043684,77840869631,8740305232,
   51645938170,9403517710,8839984885,19561117,21567207972,12957547093,13185086798,4556813979,22389995530,26167111970,8728377736,8672279105,4404378100,8887104876,
   22209254886,21988665923,17237113462,43949432059,8812591039,30066899623,8878758,4341987975,9310197656,21539420778,5005858989,170227960,22490977100,326136918,
   4943339327,22419484833,5172248602,8785066096,9014898615,4882064574,39030714927,17889581267,13271789995,8632760976,48267398536,21632284986,4483217562,68814731813,
   453930520,21589096939,17423365939,9600243555,13012072895,565601920,4764101941,34411936393,4375607889,4676088314,18209112309,523266473,859128724,38677543596,
   13763428337,814304015,5227819999,9617344395,494824346,9092164381,8958341781,82082387,5324276199,30439862857,5044720665,4342839959,9129912445,22422237191,
   18089261450,30496943973,55852956342,1019678974,4581914080,21584837129,13197800687,8772679883,21789701341,4783369231,30233557270,30149933652,9360200056,21612624294,
   4338252453,35388982237,21937221040,215382027,17310316997,846874074,87718481,4650267450,4728778584,21889445985,5323752866,251950859,22050072023,166295850,
   4896547752,949432214,917714876,192706716,115898880,8678963794,22340387469,194672786,707549500,25797491390,65197723936,849626476,39626942607,973482019,
   18026874337,22129499854,718690296,75463287,43612848,510749349,5042951280,38761429540,13141964523,26604750831,35371030376,9003430011,972695668,900086718,
   4366891650,5325128002,5204359606,8638593709,4578702865,9139480547,66747023,5238042996,35021610528,73061399217,47327115885,30279170082,13840952779,969943408,
   21906157452,390820262,9291389433,21585754654,201619573,5234635367,577791413,4388715091,13669519264,552757163,533883153,13111490517,17274403410,21747431031,
   8952378110,548759546,30167169596,13404826128,546859039,34657826200,4612650205,4540561231,634937540,1020662013,9017192396,8910107846,22373415976,212170809,
   60954855829,4296571611,22282783814,30972787230,34785161192,120945155,64446692054,940388939,43149850759,432107405,22479575913,13048707407,12900661979,13204288723,
   13188167023,30687060468,448949916,4958477835,12983499346,9112349168,85752438,4600722780,13069023466,30506381068,472935731,21683140700],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page118 : { _u : Unit // valid 118 } :=
  ⟨(),754,40,[77696430569,60359669709,869089823,95844959,30143969931,47797331906,31002473243,859522019,4854015815,435646311,17401739274,4379277954,388985303,184056051,
   64889646518,17628229300,21590407720,9541070721,81897879001,923743911,8944366,13601822816,5145773435,248936270,801262951,278099555,91034568522,30804759972,
   4972764331,21681633395,8941564821,30710652891,867713654,30916887877,372208298,5166875054,43165775929,43150702745,21836034860,8836642660,21817226237,17709033868,
   768627200,52479472298,26012186501,4597314960,1000938939,18205904075,17286134357,129661443,9563285705,39579760247,21995219508,405106974,30313641821,4933247140,
   26588826320,30312724327,5187059154,30337300132,196114629,91082079925,17832107860,430272464,60802817339,471297393,39211919244,4549801782,349860797,8605891330,
   260798216,790712081,753030180,117078590,39394104793,35341280783,30347195993,388788732,4710494371,508717841,4870858270,8665856695,292976126,545286268,
   43605122834,419983466,4856309575,883472,30075222799,77395884706,4503468168,4697649490,43809981448,887504610,8872425057,494431244,235567062,21533719266,
   9471017005,4739854100,108886631,26201845710,43323912891,12894567192,519989851,30259378405,163608972,602170371,12899613464,26473945614,9535631735,298481115,
   736056923,347567086,666394126,655384358,17843117663,34533898586,65428397291,21886365932,22315026330,124845717019,4538922915,4304960286,4381440689,25940621678,
   52532224522,26746169387,13124728772,558065565,985867455,17228200704,8962667223,8653011688,366113573,980100836,8835397533,796675683,836126801,266172157,
   9365246307,4547049327,22420533655,30275631249,2980649,364540734,30208522743,946352493,13605296202,17426118558,22454282039,472739205,889863834,12959578842,
   385839684,21499116324,43115772307,4677726828,341079112,244217778,17184291631,22490650269,18083953580,8942154705,13831909723,34787061808,39269786373,270431980,
   1029573349,5051143170,9514923775,129399360,21966711904,9495067523,79133405,99184505245,26128249749,300709350,184908094,30204656153,503475105,13493822358,
   30386124065,4409096827,346453020,4703088954,524315190,1000808163,18121700049,8594291517,25784974139,236877816,13311111243,351826918,4552685405,26143191792,
   31097226911,26253749484,4416240232,5153178816,56113985197,48100230456,82737886,12974521037,5160911712,5268253092,8996417882,17331616241,914962805,217806980,
   17796719348,30104648497,8635448106,43175540815,60243475082,12929104686,757027844,125925986,4972371247,17919202877,8593767247,9298598357,4940193891,4325014339,
   9183257860,34545563983,43660433818,18078448922,832850214,8990912942,25771342674,47810176836,518417081,13140522881,689986534,8721955411,30242273665,52569115708,
   42960190293,56804780764,4378688240,26540659271,5112220584,21733472111,22031329278,4556814166,996483389,21621078557,26529977265,9352532833,34812817127,5107633246,
   17182522203,22013110619,4435704375,30122933035,309687734,303461873,21839704946,43888817108,17480644107,34990547408,4657148820,4614747480,18203611687,634282368,
   1014962224,263550802,768627364,252409770,704862813,62159660,587949456,883834941,633364891,21603777136,296580666,9202197377,850806350,4422335097,
   638148910,17751369449],by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def page119 : { _u : Unit // valid 119 } :=
  ⟨(),756,38,[21813752990,86924333411,9525802185,26313582855,13146355564,21591718562,4343429962,4712263925,69704623610,25896319616,4754337437,81713003199,4484921686,12614508,
   12961544984,111508151,479292778,13275460178,13199111582,17572459065,812665984,26664844819,13389097938,9582486320,30248958330,8954540939,5021390845,4730941435,
   8785197373,165837276,147946032,9105599248,30761769808,600269979,65401530611,46562134,30047081,641294579,76184353,9386938073,34704749674,823741144,
   21581691600,9281297393,73023716216,734287640,4612584840,11893625,22172293965,13143144342,136870503,658530131,4824984090,52562039770,776425920,555903028,
   30733983300,785338505,18179760203,659054408,13050870246,4574639850,30286575781,8810559661,22081266725,514616115,13508960921,21502786424,13426321744,34596288577,
   114326211,22074778805,4573918965,5275133966,13786823886,133266046,21832365039,8865543954,26802915714,13353184817,17546310539,30456312414],by decide +kernel⟩
set_option maxHeartbeats 2000000 in
theorem all_valid : ∀ j < 120, valid j := by
  intro j hj
  interval_cases j
  · exact page0.property
  · exact page1.property
  · exact page2.property
  · exact page3.property
  · exact page4.property
  · exact page5.property
  · exact page6.property
  · exact page7.property
  · exact page8.property
  · exact page9.property
  · exact page10.property
  · exact page11.property
  · exact page12.property
  · exact page13.property
  · exact page14.property
  · exact page15.property
  · exact page16.property
  · exact page17.property
  · exact page18.property
  · exact page19.property
  · exact page20.property
  · exact page21.property
  · exact page22.property
  · exact page23.property
  · exact page24.property
  · exact page25.property
  · exact page26.property
  · exact page27.property
  · exact page28.property
  · exact page29.property
  · exact page30.property
  · exact page31.property
  · exact page32.property
  · exact page33.property
  · exact page34.property
  · exact page35.property
  · exact page36.property
  · exact page37.property
  · exact page38.property
  · exact page39.property
  · exact page40.property
  · exact page41.property
  · exact page42.property
  · exact page43.property
  · exact page44.property
  · exact page45.property
  · exact page46.property
  · exact page47.property
  · exact page48.property
  · exact page49.property
  · exact page50.property
  · exact page51.property
  · exact page52.property
  · exact page53.property
  · exact page54.property
  · exact page55.property
  · exact page56.property
  · exact page57.property
  · exact page58.property
  · exact page59.property
  · exact page60.property
  · exact page61.property
  · exact page62.property
  · exact page63.property
  · exact page64.property
  · exact page65.property
  · exact page66.property
  · exact page67.property
  · exact page68.property
  · exact page69.property
  · exact page70.property
  · exact page71.property
  · exact page72.property
  · exact page73.property
  · exact page74.property
  · exact page75.property
  · exact page76.property
  · exact page77.property
  · exact page78.property
  · exact page79.property
  · exact page80.property
  · exact page81.property
  · exact page82.property
  · exact page83.property
  · exact page84.property
  · exact page85.property
  · exact page86.property
  · exact page87.property
  · exact page88.property
  · exact page89.property
  · exact page90.property
  · exact page91.property
  · exact page92.property
  · exact page93.property
  · exact page94.property
  · exact page95.property
  · exact page96.property
  · exact page97.property
  · exact page98.property
  · exact page99.property
  · exact page100.property
  · exact page101.property
  · exact page102.property
  · exact page103.property
  · exact page104.property
  · exact page105.property
  · exact page106.property
  · exact page107.property
  · exact page108.property
  · exact page109.property
  · exact page110.property
  · exact page111.property
  · exact page112.property
  · exact page113.property
  · exact page114.property
  · exact page115.property
  · exact page116.property
  · exact page117.property
  · exact page118.property
  · exact page119.property
end CubeBand

theorem OMA.solution : OMA.R_oeis_a214922_R1_H1_R2_H1_R1.H1 :=
  CubeBand.band CubeBand.all_valid
