import OMAReductions.R_oeis_a276533_R1_H2_R1_H2_R1

/-!
# Counts 1301 through 2600 on the 1-3-5 square slice

This extends @Cameron-Lyons's proof through 1000 for the reduction by
@vmancier, reusing its line recurrence, polynomial encoding, extraction
and primality checks. Source: lefttosolve2/open-math-agents commit
acc98a6bb36cd73c14731e0a29aa65017ecc91d5, proofs/oeis-a276533.R1.H1.lean.
Copyright 2026 Guillaume Baud and Left to Solve contributors, Apache 2.0.

The coefficient tensor has two labels, squared length and the linear
form x+3y+5z. Multiplication contracts the four coordinate factors by
addition of labels, and we keep square linear labels. For fixed energy
the projection (x,y,z) ↦ (x,y,x+3y+5z) has determinant 5. Its rank
drop modulo 5 fixes the square of the last label's root modulo 5.
The archimedean bound s < 80 leaves only 16 quotients and at most
two signs, so (x,y,mark s) injects into a box of size 650²·32.
This gives 24-bit slots instead of the 29 bits of a full triple box.
See recover_root, project_bound and small below.

The untrusted evaluation hints are all checked by the kernel. The
witness primes are existential, with no claim of minimality.
-/

namespace Rep135

def width : ℕ := 24
def cap : ℕ := 421607
def modN : ℕ := 1 <<< (width * (cap+1))

def unitAt (u : ℕ) : ℕ := if u ≤ cap then 1 <<< (width*u) else 0

def edge (r : ℕ) : ℕ :=
  unitAt (r*r) +
  (if 3 ≤ r then unitAt ((r-3)*(r-3)+1) else 0) +
  (if 6 ≤ r then unitAt ((r-6)*(r-6)+4) else 0) +
  (if 9 ≤ r ∧ r%3 = 0 then unitAt ((r/3)*(r/3)) else 0)

def rows (b : ℕ) : ℕ → ℕ
  | 0 => edge b
  | k+1 =>
    let r := b+10*k
    ((rows b k <<< (width*(2*r+10))) + edge (r+10)) % modN

def zs (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | s+1 =>
    let d := s*s-r
    if r ≤ s*s ∧ d%5 = 0 ∧ d/5 ≤ 649 then
      zs r s + unitAt ((d/5)*(d/5))
    else zs r s

def line (b k : ℕ) : ℕ :=
  let z := zs (b+10*k) 77
  if z == 0 then 0 else rows b k * z % modN

def lane (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => lane b k + line b k

def allLanes : ℕ → ℕ
  | 0 => 0
  | b+1 => allLanes b + lane b 260

def ws : ℕ → ℕ
  | 0 => 0
  | w+1 => ws w + unitAt (w*w)

-- A named product. Comparing a closed `a * b` with a constant would make the
-- kernel evaluate every lane again.
def product (x y : ℕ) : ℕ := x * y

def expansion : ℕ := product (allLanes 10) (ws 650)

end Rep135

namespace Rep135

-- These are untrusted arithmetic hints. Each is compared to the full
-- recurrence in the kernel before being used.
-- The comparisons are stored in definitions so that they run one at a time,
-- which keeps the memory needed by the kernel small.
def packed0 : ℕ := eval% lane 0 260

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
def checked0 : PLift (lane 0 260 = packed0) := ⟨by decide +kernel⟩

def packed1 : ℕ := eval% lane 1 260

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
def checked1 : PLift (lane 1 260 = packed1) := ⟨by decide +kernel⟩

def packed2 : ℕ := eval% lane 2 260

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
def checked2 : PLift (lane 2 260 = packed2) := ⟨by decide +kernel⟩

def packed3 : ℕ := eval% lane 3 260

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
def checked3 : PLift (lane 3 260 = packed3) := ⟨by decide +kernel⟩

def packed4 : ℕ := eval% lane 4 260

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
def checked4 : PLift (lane 4 260 = packed4) := ⟨by decide +kernel⟩

def packed5 : ℕ := eval% lane 5 260

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
def checked5 : PLift (lane 5 260 = packed5) := ⟨by decide +kernel⟩

def packed6 : ℕ := eval% lane 6 260

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
def checked6 : PLift (lane 6 260 = packed6) := ⟨by decide +kernel⟩

def packed7 : ℕ := eval% lane 7 260

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
def checked7 : PLift (lane 7 260 = packed7) := ⟨by decide +kernel⟩

def packed8 : ℕ := eval% lane 8 260

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
def checked8 : PLift (lane 8 260 = packed8) := ⟨by decide +kernel⟩

def packed9 : ℕ := eval% lane 9 260

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
def checked9 : PLift (lane 9 260 = packed9) := ⟨by decide +kernel⟩


def collect : ℕ := product (0 + packed0 + packed1 + packed2 + packed3 + packed4 + packed5 + packed6 + packed7 + packed8 + packed9) (ws 650)

def hint : ℕ := eval% collect

set_option maxHeartbeats 10000000 in
def collected : PLift (collect = hint) := ⟨by decide +kernel⟩

theorem lanes_add (b : ℕ) {x y : ℕ} (h : allLanes b = x) (hl : lane b 260 = y) :
    allLanes (b+1) = x + y := by rw [allLanes, h, hl]

theorem lanes_ten : allLanes 10 =
    0 + packed0 + packed1 + packed2 + packed3 + packed4 + packed5 + packed6 + packed7 + packed8 + packed9 :=
  lanes_add 9 (lanes_add 8 (lanes_add 7 (lanes_add 6 (lanes_add 5 (lanes_add 4 (lanes_add 3 (lanes_add 2 (lanes_add 1 (lanes_add 0 rfl checked0.down) checked1.down) checked2.down) checked3.down) checked4.down) checked5.down) checked6.down) checked7.down) checked8.down) checked9.down

theorem expansion_eq : expansion = hint :=
  (congrArg (fun x => product x (ws 650)) lanes_ten).trans collected.down

end Rep135

namespace Rep135
open Finset

def B : ℕ := 2^width

theorem base_pos : 0 < B := by decide

theorem modulus_eq : modN = B^(cap+1) := by
  rw [modN, Nat.shiftLeft_eq, one_mul, pow_mul, B]

theorem unitAt_spec (u : ℕ) : unitAt u ≡ B^u [MOD modN] := by
  unfold unitAt
  split
  · rw [Nat.shiftLeft_eq, one_mul, pow_mul, B]
  · exact (Nat.modEq_zero_iff_dvd.mpr
      (by rw [modulus_eq]; exact pow_dvd_pow B (by omega))).symm

-- A r sums over x + 3y = r by eliminating x.
def A (r : ℕ) : ℕ := ∑ y ∈ range (r/3+1), B^((r-3*y)^2+y^2)

def E (r : ℕ) : ℕ :=
  B^(r^2) +
  (if 3 ≤ r then B^((r-3)^2+1) else 0) +
  (if 6 ≤ r then B^((r-6)^2+4) else 0) +
  (if 9 ≤ r ∧ r%3 = 0 then B^((r/3)^2) else 0)

theorem edge_spec (r : ℕ) : edge r ≡ E r [MOD modN] := by
  have h (p : Prop) [Decidable p] (a : ℕ) :
      (if p then unitAt a else 0) ≡ (if p then B^a else 0) [MOD modN] := by
    split
    · exact unitAt_spec _
    · rfl
  unfold E edge
  simp only [sq]
  exact (((unitAt_spec (r*r)).add (h _ _)).add (h _ _)).add (h _ _)

theorem init (r : ℕ) (hr : r < 10) : A r = E r := by
  interval_cases r <;> norm_num [A, E, sum_range_succ]

-- Adding (1,3) to (x,y) raises x+3y by 10 and the squared
-- length by 2r+10, independently of the particular representation.
theorem advance (r : ℕ) : A (r+10) = A r * B^(2*r+10) + E (r+10) := by
  let f := fun y : ℕ => B^((r+10-3*y)^2+y^2)
  have mid : (∑ y ∈ range (r/3+1), f (3+y)) = A r * B^(2*r+10) := by
    rw [A, sum_mul]
    refine sum_congr rfl ?_
    intro y hy
    have yl := mem_range.mp hy
    have eq : r+10-3*(3+y) = (r-3*y)+1 := by omega
    have xx : r-3*y + 3*y = r := by omega
    unfold f
    rw [eq, ← pow_add]
    congr 1
    nlinarith only [xx]
  have first : (∑ y ∈ range 3, f y) =
      B^((r+10)^2) + B^((r+10-3)^2+1) + B^((r+10-6)^2+4) := by
    norm_num [sum_range_succ, f]
  change (∑ y ∈ range ((r+10)/3+1), f y) = _
  unfold E
  rw [if_pos (by omega : 3 ≤ r+10), if_pos (by omega : 6 ≤ r+10)]
  by_cases hd : (r+10)%3 = 0
  · have he : f (3+(r/3+1)) = B^(((r+10)/3)^2) := by
      have e : 3+(r/3+1) = (r+10)/3 := by omega
      have z : r+10-3*((r+10)/3) = 0 := by omega
      unfold f
      rw [e, z, zero_pow (by decide : 2 ≠ 0), zero_add]
    rw [show (r+10)/3+1 = 3+(r/3+1)+1 by omega,
      sum_range_succ, sum_range_add, mid, first, he,
      if_pos (show 9 ≤ r+10 ∧ (r+10)%3 = 0 from ⟨by omega,hd⟩)]
    ac_rfl
  · rw [show (r+10)/3+1 = 3+(r/3+1) by omega, sum_range_add, mid, first,
      if_neg (by omega : ¬ (9 ≤ r+10 ∧ (r+10)%3 = 0)), add_zero]
    ac_rfl

theorem rows_spec (b k : ℕ) (hb : b < 10) :
    rows b k ≡ A (b+10*k) [MOD modN] := by
  induction k with
  | zero =>
    rw [rows, mul_zero, add_zero, init b hb]
    exact edge_spec _
  | succ k ih =>
    rw [show b+10*(k+1) = (b+10*k)+10 by omega, advance, rows]
    simp only [Nat.shiftLeft_eq, pow_mul]
    exact (Nat.mod_modEq _ modN).trans ((ih.mul_right _).add (edge_spec _))

end Rep135

namespace Rep135
open Finset

def wanted (r s : ℕ) : Prop :=
  r ≤ s*s ∧ (s*s-r)%5 = 0 ∧ (s*s-r)/5 ≤ 649

instance (r s : ℕ) : Decidable (wanted r s) := by unfold wanted; infer_instance

def Zset (r : ℕ) := (range 650).filter fun z => IsSquare (r+5*z)
def Z (r : ℕ) : ℕ := ∑ z ∈ Zset r, B^(z^2)

theorem squareScan (r k : ℕ) :
    zs r k = ∑ s ∈ (range k).filter (wanted r), unitAt (((s*s-r)/5)^2) := by
  rw [sum_filter]
  induction k with
  | zero => simp [zs]
  | succ k ih =>
    rw [zs, sum_range_succ, ih]
    by_cases h : wanted r k
    · rw [if_pos h, if_pos (show r ≤ k*k ∧ (k*k-r)%5 = 0 ∧ (k*k-r)/5 ≤ 649 from h), sq]
    · rw [if_neg h, if_neg (show ¬ (r ≤ k*k ∧ (k*k-r)%5 = 0 ∧ (k*k-r)/5 ≤ 649) from h),
        add_zero]

theorem zs_spec (r : ℕ) (hr : r < 2600) : zs r 77 ≡ Z r [MOD modN] := by
  have eq : zs r 77 = ∑ z ∈ Zset r, unitAt (z^2) := by
    rw [squareScan]
    refine sum_bij (fun s _ => (s*s-r)/5) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro s hs
      rw [Zset, mem_filter, mem_range]
      have h := (mem_filter.mp hs).2
      unfold wanted at h
      exact ⟨by omega, s, by omega⟩
    · intro i hi j hj e
      have a := (mem_filter.mp hi).2
      have b := (mem_filter.mp hj).2
      unfold wanted at a b
      apply Nat.mul_self_inj.mp
      omega
    · intro z hz
      obtain ⟨hz, s, he⟩ := mem_filter.mp hz
      have hl := mem_range.mp hz
      have sl : s < 77 := by
        by_contra! hn
        have := Nat.mul_self_le_mul_self hn
        omega
      exact ⟨s, mem_filter.mpr ⟨mem_range.mpr sl, by unfold wanted; omega⟩, by omega⟩
  rw [eq, Z]
  exact Nat.ModEq.sum fun _ _ => unitAt_spec _

theorem line_spec (b k : ℕ) (hb : b < 10) (hk : k < 260) :
    line b k ≡ A (b+10*k) * Z (b+10*k) [MOD modN] := by
  have h := (rows_spec b k hb).mul (zs_spec (b+10*k) (by omega))
  unfold line
  dsimp only
  split
  · have hz : zs (b+10*k) 77 = 0 := eq_of_beq (by assumption)
    rw [hz, mul_zero] at h
    exact h
  · exact (Nat.mod_modEq _ modN).trans h

theorem lane_sum (b m : ℕ) : lane b m = ∑ k ∈ range m, line b k := by
  induction m with
  | zero => simp [lane]
  | succ k ih => rw [lane, sum_range_succ, ih]

theorem all_sum (m : ℕ) : allLanes m = ∑ b ∈ range m, lane b 260 := by
  induction m with
  | zero => simp [allLanes]
  | succ b ih => rw [allLanes, sum_range_succ, ih]

theorem all_spec : allLanes 10 ≡ ∑ r ∈ range 2600, A r * Z r [MOD modN] := by
  rw [all_sum]
  have e : (∑ r ∈ range 2600, A r * Z r) =
      ∑ b ∈ range 10, ∑ k ∈ range 260, A (b+10*k) * Z (b+10*k) := by
    let g := fun p : ℕ × ℕ => A (p.1+10*p.2) * Z (p.1+10*p.2)
    rw [← show (∑ p ∈ range 10 ×ˢ range 260, g p) = _ from sum_product _ _ g]
    symm
    refine sum_bij (fun p _ => p.1+10*p.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      simp only [mem_product, mem_range] at hp ⊢
      omega
    · intro p hp q hq h
      simp only [mem_product, mem_range] at hp hq
      exact Prod.ext (by omega) (by omega)
    · intro r hr
      have l := mem_range.mp hr
      exact ⟨(r%10,r/10), by simp only [mem_product, mem_range]; omega, by dsimp; omega⟩
  rw [e]
  apply Nat.ModEq.sum
  intro b hb
  rw [lane_sum]
  exact Nat.ModEq.sum fun k hk => line_spec b k (mem_range.mp hb) (mem_range.mp hk)

theorem ws_spec (n : ℕ) : ws n ≡ ∑ w ∈ range n, B^(w^2) [MOD modN] := by
  induction n with
  | zero => rw [ws, range_zero, sum_empty]
  | succ w ih =>
    rw [ws, sum_range_succ, sq]
    exact ih.add (unitAt_spec _)

end Rep135

namespace Rep135
open Finset

variable {α : Type} (s : Finset α) (f : α → ℕ)

def multiplicity (p : ℕ) : ℕ := (s.filter (fun t => f t = p)).card

-- Reindex the sum by the lengths up to a fixed place.
theorem grouping (p : ℕ) :
    (∑ t ∈ s, B^(f t)) ≡ ∑ j ∈ range (p+1), B^j * multiplicity s f j
      [MOD B^(p+1)] := by
  have e := sum_fiberwise_eq_sum_filter' s (range (p+1)) f (fun j => B^j)
  have h : (∑ j ∈ range (p+1), B^j * multiplicity s f j) =
      ∑ t ∈ s with f t ∈ range (p+1), B^(f t) := by
    rw [← e]
    apply sum_congr rfl
    intro j _
    simp [multiplicity, mul_comm]
  rw [h, sum_filter]
  apply Nat.ModEq.sum
  intro t _
  split
  · rfl
  · apply Nat.modEq_zero_iff_dvd.mpr
    apply pow_dvd_pow
    simp only [mem_range] at *
    omega

theorem low_bound (p : ℕ) (h : ∀ j < p, multiplicity s f j < B) :
    ∑ j ∈ range p, B^j * multiplicity s f j < B^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    have e := ih (fun j hj => h j (by omega))
    have c := Nat.mul_le_mul_left (B^p) (h p (Nat.lt_succ_self p))
    rw [Nat.mul_succ] at c
    rw [sum_range_succ, pow_succ]
    omega

def slot (v p : ℕ) := (v >>> (width*p)) % B

theorem read_slot {v p : ℕ} (he : v ≡ ∑ t ∈ s, B^(f t) [MOD modN])
    (hp : p ≤ cap) (hb : ∀ j ≤ cap, multiplicity s f j < B) :
    slot v p = multiplicity s f p := by
  have hd : B^(p+1) ∣ modN := by rw [modulus_eq]; exact pow_dvd_pow B (by omega)
  have hx := (he.of_dvd hd).trans (grouping s f p)
  have small := low_bound s f p (fun j hj => hb j (by omega))
  have hm := hb p hp
  have hpow : 0 < B^p := Nat.pow_pos base_pos
  rw [sum_range_succ] at hx
  have high : (∑ j ∈ range p, B^j * multiplicity s f j) +
      B^p * multiplicity s f p < B^p * B := by
    have c := Nat.mul_le_mul_left (B^p) hm
    rw [Nat.mul_succ] at c
    omega
  have hdv : v % (B^p*B) = (∑ j ∈ range p, B^j * multiplicity s f j) +
      B^p * multiplicity s f p := by
    unfold Nat.ModEq at hx
    rw [pow_succ, Nat.mod_eq_of_lt high] at hx
    exact hx
  rw [slot, Nat.shiftRight_eq_div_pow, pow_mul]
  change v / B^p % B = _
  rw [← Nat.mod_mul_right_div_self, hdv, Nat.add_mul_div_left _ _ hpow,
    Nat.div_eq_of_lt small, zero_add]

end Rep135

namespace Rep135
open Finset

variable (R : ℕ)

def part (u : (ℕ × ℕ × ℕ)) := u.1^2 + u.2.1^2 + u.2.2^2

def index (u : (ℕ × ℕ × ℕ)) := u.1 + 3*u.2.1

def triples : Finset (ℕ × ℕ × ℕ) :=
  (range R ×ˢ range R ×ˢ range 650).filter fun u =>
    index u < R ∧ IsSquare (index u + 5*u.2.2)

def box := (triples R) ×ˢ range 650
def energy (u : (ℕ × ℕ × ℕ) × ℕ) := part u.1 + u.2^2

set_option maxRecDepth 7000 in
theorem fixed_index (r : ℕ) (hr : r < R) :
    A r * Z r = ∑ u ∈ (triples R) with index u = r, B^(part u) := by
  let g := fun p : ℕ × ℕ => B^((r-3*p.1)^2+p.1^2) * B^(p.2^2)
  have e : A r * Z r = ∑ p ∈ range (r/3+1) ×ˢ Zset r, g p := by
    rw [A, Z, sum_mul_sum, sum_product]
  rw [e]
  refine sum_bij (fun p _ => (r-3*p.1, p.1, p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨y,z⟩ hp
    simp only [mem_filter, triples, Zset, mem_product, mem_range] at hp ⊢
    dsimp only [index]
    rw [show r-3*y+3*y = r by omega]
    exact ⟨⟨⟨by omega, by omega, hp.2.1⟩, hr, hp.2.2⟩, rfl⟩
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ h
    exact congrArg Prod.snd h
  · rintro ⟨x,y,z⟩ hu
    simp only [mem_filter, triples, mem_product, mem_range] at hu
    dsimp only [index] at hu
    obtain ⟨⟨⟨_, _, hz⟩, _, hsq⟩, eq⟩ := hu
    rw [eq] at hsq
    exact ⟨(y,z), mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),
      mem_filter.mpr ⟨mem_range.mpr hz, hsq⟩⟩, by dsimp; rw [show r-3*y = x by omega]⟩
  · rintro ⟨y,z⟩ _
    exact (pow_add B ((r-3*y)^2+y^2) (z^2)).symm

set_option maxRecDepth 7000 in
theorem meaning {x : ℕ} (spec : x ≡ ∑ r ∈ range R, A r * Z r [MOD modN]) : x * ws 650 ≡ ∑ u ∈ (box R), B^(energy u) [MOD modN] := by
  have toRange : ∀ u ∈ (triples R), index u ∈ range R :=
    by
      intro t ht
      unfold triples at ht
      rw [mem_filter] at ht
      exact mem_range.mpr ht.2.1
  have e : (∑ r ∈ range R, A r * Z r) = ∑ u ∈ (triples R), B^(part u) := by
    rw [← sum_fiberwise_of_maps_to toRange (fun u => B^(part u))]
    exact sum_congr rfl fun i hi => fixed_index R i (mem_range.mp hi)
  have op : (∑ u ∈ (box R), B^(energy u)) =
      (∑ r ∈ range R, A r * Z r) * (∑ w ∈ range 650, B^(w^2)) := by
    rw [e, sum_mul_sum]
    unfold box
    rw [sum_product]
    simp only [energy, pow_add]
  rw [op]
  exact spec.mul (ws_spec 650)

-- This is exactly the triple set in step H1.
def targets (p : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range (p.sqrt+1) ×ˢ range (p.sqrt+1) ×ˢ range (p.sqrt+1)).filter fun t =>
    part t ≤ p ∧ IsSquare (p-part t) ∧ IsSquare (index t + 5*t.2.2)

theorem bounds (p : ℕ) (hp : p ≤ cap) : p.sqrt < 650 := by
  exact Nat.sqrt_lt.mpr (lt_of_le_of_lt hp (by decide))

theorem coord {a d : ℕ} (h : a^2 ≤ d) : a ≤ d.sqrt :=
  Nat.le_sqrt.mpr (by simpa [sq] using h)

set_option maxRecDepth 7000 in
theorem count (hR : 2600 ≤ R) (p : ℕ) (hp : p ≤ cap) :
    multiplicity (box R) energy p = (targets p).card := by
  unfold multiplicity
  refine card_bij (fun u _ => u.1) ?_ ?_ ?_
  · rintro ⟨⟨x,y,z⟩,w⟩ hu
    simp only [box, triples, targets, mem_filter, mem_product, mem_range] at hu ⊢
    dsimp only [energy, part, index] at hu ⊢
    obtain ⟨⟨⟨_, _, hsq⟩, _⟩, he⟩ := hu
    refine ⟨⟨Nat.lt_succ_of_le (coord (by omega)), Nat.lt_succ_of_le (coord (by omega)),
      Nat.lt_succ_of_le (coord (by omega))⟩, by omega, ⟨w, ?_⟩, hsq⟩
    rw [← sq]
    omega
  · rintro ⟨u,w⟩ hu ⟨v,j⟩ hv h
    change u = v at h
    rw [mem_filter] at hu hv
    have e := hu.2
    have d := hv.2
    simp only [energy, sq] at e d
    rw [h] at e
    have wj := Nat.mul_self_inj.mp (show w*w = j*j by omega)
    exact Prod.ext h wj
  · rintro ⟨x,y,z⟩ hu
    simp only [targets, mem_filter, mem_product, mem_range] at hu
    dsimp only [index, part] at hu
    obtain ⟨⟨hx,hy,hz⟩, hl, ⟨w, hw⟩, hs⟩ := hu
    have hm := bounds p hp
    have he : x^2+y^2+z^2+w^2=p := by rw [sq w]; omega
    have wl := coord (show w^2 ≤ p by omega)
    refine ⟨((x,y,z),w), ?_, rfl⟩
    simp only [box, triples, mem_filter, mem_product, mem_range]
    dsimp only [energy, part, index]
    exact ⟨⟨⟨⟨by omega, by omega, by omega⟩, by omega, hs⟩, by omega⟩, he⟩

/- The matrix sending (x,y,z) to (x,y,x+3y+5z) has elementary
   divisors 1,1,5. At 5 the last coordinate is forced by the first
   two. A square root has at most two possible residues, so we only
   retain its quotient by 5 and the choice of sign. -/
def mark (s : ℕ) : ℕ := 2*(s/5) + if s%5 ≤ 2 then 0 else 1

lemma recover_root {s t : ℕ} (hs : s*s%5 = t*t%5) (he : mark s = mark t) : s = t := by
  have unique : ∀ a b : Fin 5, a.val*a.val%5 = b.val*b.val%5 →
      (a.val ≤ 2 ↔ b.val ≤ 2) → a.val = b.val := by decide
  rw [Nat.mul_mod, Nat.mul_mod t t] at hs
  unfold mark at he
  have h : s%5 = t%5 := unique ⟨s%5, Nat.mod_lt _ (by decide)⟩
    ⟨t%5, Nat.mod_lt _ (by decide)⟩ hs (by dsimp; split_ifs at he <;> omega)
  split_ifs at he <;> omega

def project (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (t.1,t.2.1,mark (Nat.sqrt (index t + 5*t.2.2)))

set_option maxRecDepth 7000 in
lemma project_bound (p : ℕ) (hp : p ≤ cap) :
    (targets p).card ≤ (range 650 ×ˢ range 650 ×ˢ range 32).card := by
  refine card_le_card_of_injOn project ?_ ?_
  · rintro ⟨x,y,z⟩ h
    have hh := Finset.mem_filter.mp (show (x,y,z) ∈ targets p from h)
    simp only [mem_product, mem_range, index] at hh
    obtain ⟨⟨hx,hy,hz⟩, _, _, s, hs⟩ := hh
    have m := bounds p hp
    have sm : s < 80 := by
      by_contra! h
      have := Nat.mul_self_le_mul_self h
      omega
    change (x,y,mark (Nat.sqrt (x+3*y+5*z))) ∈ range 650 ×ˢ range 650 ×ˢ range 32
    rw [hs, Nat.sqrt_eq]
    simp only [mem_product, mem_range, mark]
    split_ifs <;> omega
  · rintro ⟨x,y,z⟩ h ⟨u,v,w⟩ g e
    obtain ⟨s,hs⟩ := (Finset.mem_filter.mp (show (x,y,z) ∈ targets p from h)).2.2.2
    obtain ⟨t,ht⟩ := (Finset.mem_filter.mp (show (u,v,w) ∈ targets p from g)).2.2.2
    dsimp only [index] at hs ht
    simp only [project, index, Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,e⟩ := e
    rw [hs, ht, Nat.sqrt_eq, Nat.sqrt_eq] at e
    have he : s = t := recover_root (by omega) e
    subst t
    have hz : z = w := by omega
    rw [hz]

theorem small (hR : 2600 ≤ R) (p : ℕ) (hp : p ≤ cap) : multiplicity (box R) energy p < B := by
  rw [count R hR p hp]
  refine lt_of_le_of_lt (project_bound p hp) ?_
  simp only [card_product, card_range]
  decide


theorem recover_aux (hR : 2600 ≤ R) {x : ℕ}
    (spec : x ≡ ∑ r ∈ range R, A r * Z r [MOD modN]) {p : ℕ} (hp : p ≤ cap) :
    slot (product x (ws 650)) p = (targets p).card :=
  (read_slot (box R) energy (meaning R spec) hp (small R hR)).trans (count R hR p hp)

theorem recover_count {p : ℕ} (hp : p ≤ cap) :
    slot expansion p = (targets p).card :=
  recover_aux 2600 le_rfl all_spec hp

end Rep135

namespace Rep135

-- Only p ≤ 421607 is used. Thus division by 2 through 649 suffices.
def trial (p : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => (decide (p < (k+2)*(k+2)) || p%(k+2) != 0) && trial p k

theorem trial_spec {p k : ℕ} (ht : trial p k = true) :
    ∀ m : ℕ, 2 ≤ m → m ≤ k+1 → m*m ≤ p → ¬ m ∣ p := by
  induction k with
  | zero => intro m hm hk; omega
  | succ k ih =>
    rw [trial, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at ht
    intro m hm hk he
    rcases Nat.eq_or_lt_of_le hk with rfl | lt
    · exact fun hd => ht.1.elim (fun h => Nat.not_lt_of_ge he h) (fun h => h (Nat.mod_eq_zero_of_dvd hd))
    · exact ih ht.2 m hm (by omega) he

def examine (v start : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, table =>
    let p := table%524288
    decide (2 ≤ p ∧ p ≤ cap) && trial p 648 && (slot v p == start+k) &&
      examine v start k (table/524288)

theorem examine_spec {v start m t : ℕ} (ht : examine v start m t = true) :
    ∀ n : ℕ, start ≤ n → n < start+m →
      ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot v p = n := by
  induction m generalizing t with
  | zero => intro n hn hi; omega
  | succ m ih =>
    rw [examine] at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
    obtain ⟨⟨⟨⟨hp,hu⟩, ht⟩, eq⟩, rest⟩ := ht
    intro n hn hi
    by_cases en : n = start+m
    · refine ⟨t%524288, Nat.prime_def_le_sqrt.mpr ⟨hp, ?_⟩, hu, eq.trans en.symm⟩
      intro a ha hy
      have up := Nat.sqrt_lt.mpr (show t%524288 < 650*650 from hu.trans_lt (by decide))
      exact trial_spec ht a ha (by omega) (Nat.le_sqrt.mp hy)
    · exact ih rest n hn (by omega)

end Rep135

namespace Rep135

-- Blocks of 100 witnesses, 19 bits per prime.

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 90000 in
def table1301 : PLift (examine hint 1301 100
    0x4a6928a7051274a0969447228ba4507b4a35b13f6628d0650370a5e014cc42882451ed0a2df9430d2973852170a22e94d7328aba51414a2d094a4229292521c4a4a51464a290c650b5ca6659504468872531d8a24214e7129054528aca6849468c292b051fe8a52b93efd28d1c51f84a9bc949b62a468537dca5361483c28ef053e3ca310151782963c54270a80f94490291c252240a35f9466429676558c4a4269457128a6052bb4a59494cbf2927453ae8ab1e3476928db8526c8a56194665291f0522c4a7e094ee42919051c0ca563146402896e53430a715144de292ce52ad4a5d894db72978655c4ba8ed9 = true) :=
  ⟨by decide +kernel⟩

theorem part1301 : ∀ n : ℕ, 1301 ≤ n → n < 1401 →
    ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot hint p = n :=
  examine_spec table1301.down

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 90000 in
def table1401 : PLift (examine hint 1401 100
    0x51cc2904c54394a4ec9516029b7a552f1a3b614eae29eaa52a80a49e952da2a08655cc0a4b8155b6ea066543dca8a394e0329af053a7ca5a294a30291cc5425ca72395450291a851e7ca2b714a852a82254630a50014f882a784d3ce8a7e6950f929a3052fc0a71314fca297e454738a9ef151592973e53eb0a5f5151542984454d84a8a094d69293ca531f0a6ee14d5e2a52a548f8a62c952d62a19254be8a6d614e9e2a26453efcaa8b1472b2b759d3d94a96514f3e2aa5e560e3ae3a34db82aeb4547b0a8de15ab32a28453778abdb14dff2976054f58a8fc153752b7de56a70a80014c552a75054378a89f9 = true) :=
  ⟨by decide +kernel⟩

theorem part1401 : ∀ n : ℕ, 1401 ≤ n → n < 1501 →
    ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot hint p = n :=
  examine_spec table1401.down

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 90000 in
def table1501 : PLift (examine hint 1501 100
    0x56a829a865524ca9f994e772b24855ee4a9729578f2b5bc54f3ca998152612a4fa5a148aede954242a77656928a9321579e2af4a56340a729952a42ae5a56cc4ab43952be2b4d653e9caa3a959302b2565598caea7158bb2a93c56184a910150b82b1f057138a87595ca22b6a8d4accaa5b959332b2c0553e0aaf595a832ac6655144aeec1697aea67a554f4ab00156182afea56de4ab5915d292bd1c56044adff157842c76054b98aa8d156cc2ac1257cf1ac35951772bc1655e60a8ca9602c2a69c58401ac69954412b33256f08ae9c158312a90655c98b0c6161432ab8e55864aae215a8c2b40457808ab2d1 = true) :=
  ⟨by decide +kernel⟩

theorem part1501 : ∀ n : ℕ, 1501 ≤ n → n < 1601 →
    ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot hint p = n :=
  examine_spec table1501.down

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 90000 in
def table1601 : PLift (examine hint 1601 100
    0x58f72b916556f8ad0615f062dc3cd5e04ad68958f42b63a57084ae6b158e32b3805b1bcb24a75ac22bacc58fb0b43b7629d2b58a57dd4acda1528b2c394555f4b06a95e1c2c5aa576dcb021161cd2c1e056b80b27d360062b1dc59644b07c15fbd2b632576acafa596bac2c52658438ba0c765d82b04459680b08a16c20ec52859bd4ae3d9608f2bf7c5ad98b35e161312d379d7cf4b61a362792c46858b90b08b95f132bec058d40b3e93690e2bbba59754b7787640e2c03457d18b7b0762b22c6e258ee4b4b1961682cc8a5a364b2a796c1a2d66e57a20b760763ff2c83a5a544b09416d252bb12573d0aecc9 = true) :=
  ⟨by decide +kernel⟩

theorem part1601 : ∀ n : ℕ, 1601 ≤ n → n < 1701 →
    ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot hint p = n :=
  examine_spec table1601.down

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 90000 in
def table1701 : PLift (examine hint 1701 100
    0x62de2c2ec58d4cb0e4166b72c62a57aa8b0ed15f0f2c71e587bcb040961ad2b3145a7fcb2f2170502d5845a49cb10b164b82c89e58608b0c2969f52c1ba58618b0181685a2ca1a59658b72b965152d278589b4b5d7967102d3b4dab6bb1e596b452b3ec59380b08696f9e2c0125abd0b2341653c2bf565ea29b8f836b042b23259aa0b496166a42e34c59898b11e963982dcaa5b261b15d963262e0b059c88b58d96c2c2cfd0598f8b5021748a2c29e5ad38b29096d4c2c3545a1e0b2e4969662ec24db7f4b2e31679e2d64a5a390b1ec169862c0d05d2a4bb26169592d5e25d964b2a896c772e7705cea8bdb97 = true) :=
  ⟨by decide +kernel⟩

theorem part1701 : ∀ n : ℕ, 1701 ≤ n → n < 1801 →
    ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot hint p = n :=
  examine_spec table1701.down

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 90000 in
def table1801 : PLift (examine hint 1801 100
    0x67762d3925b7c4b18596ad12d2e45c17cb7e316ab32da1a5ae68b547964b52d8a65a468b8a8971632dd205b8ccb909168392d0ba5ab38bb62177e12f3d1dbef4b70096eea2dc485eb4bb25c96e752e8c85c50cb53516b872d5065b5e4baea16a322d8fc5a474b5ae96a282de2a5c1f0b76016e422d08c5c8f8b6e7171972e37a5d408bb08169c02d80c5c404b71a1682a2da825a070bd9996efa2d8f45bab0b68516a3b2e0f45deecbc3297ef6ee3bc5b6bcb6ed17c732e5da5c7b8bd01974c42d62461899b920978fb2ecc45bb88b755970bb2e0e05c878bdfb771342cf005de34b9ab170322f9785ab10c12f7 = true) :=
  ⟨by decide +kernel⟩

theorem part1801 : ∀ n : ℕ, 1801 ≤ n → n < 1901 →
    ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot hint p = n :=
  examine_spec table1801.down

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 90000 in
def table1901 : PLift (examine hint 1901 100
    0x70162d6da5eff8b7e61746a2f79c5ca88bc409688e301085e914bcbb16d012dd745db88bcd09792e2f68a602b0bd24974dc2f3a65bc50be5516fc82f77a5c6a4b82316ef72f5fe5f97cb7709789b2e3a6603f4b983971812f05a5d84cba9f1770c2df965fd78b6cc175502f47e5c6b0ba0a979c42f6fc5dcfcb96e974722df6063ba3bbb3173ca2e4225dd74bc1b1784b305405eabcb9719744f3069e60234be3217c612fe0a5e998bbb99809d2e4a25d8f8bc48188546ea185e0a8c48617cfb31410e5379bbf397c893018c5d474b91c1740f2f51c5f890ba5a9732e2f76c5d18cc3b31752d2f22e5db64bcb51 = true) :=
  ⟨by decide +kernel⟩

theorem part1901 : ∀ n : ℕ, 1901 ≤ n → n < 2001 →
    ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot hint p = n :=
  examine_spec table1901.down

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 90000 in
def table2001 : PLift (examine hint 2001 100
    0x79fd2f0ee5fcc4ba90179d6303065ed10c0f917964309865e170bd4c97c052eb3c5eb00be9e96f8731329dd75cbeb217fd02f2385f670c52037e51312b45d8e8c15d97e9031f80dfae8c18f184842f67c5ea04be5f18beb30d946180cbb7417bea2f3965ea2cbc0597d5a2f9a85f0bcc8ff784213008a5cd94bd54188d72f2105fd84cc543818f31591e23e0bf8698c0a2fc8261b54bd7a179293191a5f88cbdc997d46307ac5fee4c058988653077061ef4c3e198864304aa60a44c82117d6d2fd3e6352cc58a17b65311065f73cc05e9943831ebc606acbc41988b9313aa604a8c3a517af72fcf0616ecc0361 = true) :=
  ⟨by decide +kernel⟩

theorem part2001 : ∀ n : ℕ, 2001 ≤ n → n < 2101 →
    ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot hint p = n :=
  examine_spec table2001.down

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 90000 in
def table2101 : PLift (examine hint 2101 100
    0x87fc3048c5f6ecc1c4186bb31db460054c099986a22fce862868c5e298c66306a262e0cc416187ea304ee5fbd8ca31186163147c62c5cbf2719d0a71440636a0ce9379228311226160cbd13981f5306e660ec8c48c19fb4f12a85fdf0c1f898399325ec64ed8c7e63947a303d863508c80898dd733af5e29e8c62a19fb2706b0697f3c40517f5f319ee61344c321186573039c65284bd921834c3087e61674c384989e13336665290c1699874d327fe63000c970983c9312a461d5cc7a41a44470d0860e7cc1aa980993097a613f8c7369878c3118e642a8c15c1863931bc8652d4c3301823731ab465770c8781 = true) :=
  ⟨by decide +kernel⟩

theorem part2101 : ∀ n : ℕ, 2101 ≤ n → n < 2201 →
    ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot hint p = n :=
  examine_spec table2101.down

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 90000 in
def table2201 : PLift (examine hint 2201 100
    0x971d3286a60b28c2e0989b1323ae6372cc15c98a0b3393262a3cc36919cd672b74e2680c5f31906b32844626f4ccf7987e731f6a62fe8c456987e6315e4644d0c9a6991b5303da61650c32318bac32a6e63420c5d79825e33735e7408c65d1908d30d9262310cd28192f032edc62ac4d7e5789943182665f70c6c3191fe31ec0628b0c6ec18ef23318663120c80a18d1434a9069318cd0118b1a316706438cc50498c2a323ee62ed8cafb9940e32eac67f74c64b19ce1333e4670e0cac218d6532a5c653a0c790990bf32ee664540ce73193f035be4e4090cef29986c31dbe665c8ca8818e2534ce867410cc799 = true) :=
  ⟨by decide +kernel⟩

theorem part2201 : ∀ n : ℕ, 2201 ≤ n → n < 2301 →
    ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot hint p = n :=
  examine_spec table2201.down

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 90000 in
def table2301 : PLift (examine hint 2301 100
    0x9bea32b3263484cfce18d3b33f8a66b50cfad194cb3334463e38cdec196a531dd064504cc3399dd9324d4661cccaf59a7cc32af265c14d062994da32eb66609cce8398e9b33e7863f7ccb7f991733223462d9cd82979e403467466e34c7f69909931fc464554d131995c033aa465af4c923198ac34da267690cc4519944332c466420c9961974133c9e659a4d11819e0734ce6674e8d5e239dd4344a068f1cd0f11a14b339a468560ca189967533234698dccda11981633560675f4cdee1b0a4735ea65bc8cdfc9ad84328e867f3ccd2a9a9e33303c645a8cf391a21d36b20e5298d7763a17c32910671d0d40b9 = true) :=
  ⟨by decide +kernel⟩

theorem part2301 : ∀ n : ℕ, 2301 ≤ n → n < 2401 →
    ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot hint p = n :=
  examine_spec table2301.down

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 90000 in
def table2401 : PLift (examine hint 2401 100
    0x9fe1327de660c0cb4199ff0348b466624d05f99f7a3329c69951d0bc1a26c33c36671e0cfae19a11331f4691eccca899ca8349686546cce2d19d173419a65980cf2e9987b3319868e84d2399a50e336e06a764d2b49973d33adc67938d59c1a13d337566d7c1cf8d9a793341e46879cce239a2f23597c69a8cc9ed19c81350ac6edf9cc4219b813417c6a32ccf831a75536b01e5b60d464997643630e665bcd0449a6553447c68260d6af1a03e341ac69a18d6861a32c3414c6c3e8ced99ad8e357f066ed0dbfb7a2033441c68388ce491b1e634ad069370ce9d999453482a67798d99699ed035bc86c1ecd4901 = true) :=
  ⟨by decide +kernel⟩

theorem part2401 : ∀ n : ℕ, 2401 ≤ n → n < 2501 →
    ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot hint p = n :=
  examine_spec table2401.down

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 90000 in
def table2501 : PLift (examine hint 2501 100
    0xa23534fc269474d50c1a9b5367a4692a0d344198f736440699b8d3099a3793439a6811cda391afaa3501c6e1e4d8529a12436de6699a0d9c399f6c33e6a6a9ccd9569aee1354626a828d6cb9b1d434b566bc14d6371b6a936452682bcd2e91b33336fc069ec4da589afdd34c5c6f18cd5129ba683564e6c6b8d3ed9a17239bb9ea18cd1769acd134c3a6c124d7f61b17137f1a6c108d5309be68355886925cde189b8263400a6e2a8d1c31a29f354986abc4d4761a7c135e586e778d1ab1a8db357d271a3cd4d79a6a9364f86c0b8d8729a907364bc6d078d1001a77235e326d7e8dc7b9b89735d30699e4d4ba1 = true) :=
  ⟨by decide +kernel⟩

theorem part2501 : ∀ n : ℕ, 2501 ≤ n → n < 2601 →
    ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot hint p = n :=
  examine_spec table2501.down

theorem witnesses (n : ℕ) (hl : 1300 < n) (hu : n ≤ 2600) :
    ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot hint p = n := by
  by_cases h1301 : n < 1401
  · exact part1301 n (by omega) h1301
  by_cases h1401 : n < 1501
  · exact part1401 n (by omega) h1401
  by_cases h1501 : n < 1601
  · exact part1501 n (by omega) h1501
  by_cases h1601 : n < 1701
  · exact part1601 n (by omega) h1601
  by_cases h1701 : n < 1801
  · exact part1701 n (by omega) h1701
  by_cases h1801 : n < 1901
  · exact part1801 n (by omega) h1801
  by_cases h1901 : n < 2001
  · exact part1901 n (by omega) h1901
  by_cases h2001 : n < 2101
  · exact part2001 n (by omega) h2001
  by_cases h2101 : n < 2201
  · exact part2101 n (by omega) h2101
  by_cases h2201 : n < 2301
  · exact part2201 n (by omega) h2201
  by_cases h2301 : n < 2401
  · exact part2301 n (by omega) h2301
  by_cases h2401 : n < 2501
  · exact part2401 n (by omega) h2401
  exact part2501 n (by omega) (by omega)

end Rep135

open Rep135

theorem OMA.solution : OMA.R_oeis_a276533_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu
  obtain ⟨p, hp, hc, he⟩ := witnesses n hl hu
  refine ⟨p, hp, ?_⟩
  change (targets p).card = n
  exact (recover_count hc).symm.trans ((congrArg (fun a => slot a p) expansion_eq).trans he)
