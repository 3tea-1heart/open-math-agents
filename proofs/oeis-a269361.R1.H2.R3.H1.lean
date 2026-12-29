import OMAReductions.R_oeis_a269361_R1_H2_R3

/-!
For B = 2^n, n odd and at least 7, the first multiplier is (B+7)/3
for both 3B+9 and 6B+9. When n ≥ 11, the second multiplier z satisfies
10z = B+2 or 10z = B+578 according to n modulo four. Then 5z is fibbinary.

The lower bounds use the binary carries from two blocks of the product.
The upper bounds use explicit separated binary expansions.
-/
-- Credit: @PythonProgrammer77
-- Source: H1 in @flash631's reduction of OEIS A269361.

open OMA.S_oeis_a269361 FibGraph
namespace BlockMin

structure Rule where
  a : ℕ
  b : ℕ
  d : ℕ
  f : ℕ
  c : ℕ
  ts : List ℤ

structure State where
  t : ℤ
  h : ℤ
  l : ℤ
  p : ℤ
  u : ℕ
  v : ℕ
  deriving DecidableEq

/-- Read one digit of z, updating both product carries, the strict
inequality carry, and the last two output bits. -/
def digit (r : Rule) (s : State) (i : ℕ) : List State :=
  let x := s.h + (r.a*i : ℕ)
  let y := s.l + (r.b*i : ℕ)
  let j := (x % 2).toNat
  let k := (y % 2).toNat
  if s.u + j ≤ 1 ∧ s.v + k ≤ 1 then
    [⟨s.t, (x - (r.d*j : ℕ))/2, (y - (r.d*k : ℕ))/2,
      (s.p + (r.f*i : ℕ))/2, j, k⟩]
  else []

def advance (r : Rule) (L : List State) : List State :=
  (L.flatMap fun s => digit r s 0 ++ digit r s 1).eraseDups

def init (r : Rule) (t : ℤ) : State := ⟨t, t, 0, -(r.c : ℤ), 0, 0⟩

/-- The least multiplier must be odd. Start with a 1. -/
def frontier (r : Rule) : ℕ → List State
  | 0 => (r.ts.flatMap fun t => digit r (init r t) 1)
  | n+1 => advance r (frontier r n)

/-- After n+1 digits, the remaining low block and multiplier must
vanish. A final high block of one cannot follow a one. -/
def blocked (r : Rule) (n : ℕ) : Prop :=
  ∀ s ∈ frontier r n, s.l = s.t → s.p ≤ 0 → s.h = r.d ∧ s.u = 1

instance (r : Rule) (n : ℕ) : Decidable (blocked r n) := by
  unfold blocked
  infer_instance

def ruleA : Rule := ⟨3,9,1,3,7,[0,1,2,3]⟩
def ruleB : Rule := ⟨6,9,1,3,7,[0,1,2,3]⟩
def ruleC : Rule := ⟨1,7,3,10,2,[-2,-1,0]⟩
def ruleD : Rule := ⟨1,7,3,10,578,[-2,-1,0]⟩

set_option maxHeartbeats 1000000 in
lemma cycleD : blocked ruleD 12 ∧ frontier ruleD 16 ⊆ frontier ruleD 12 := by
  decide +kernel

lemma cycleA : blocked ruleA 6 ∧ frontier ruleA 8 ⊆ frontier ruleA 6 := by
  decide +kernel

lemma cycleB : blocked ruleB 6 ∧ blocked ruleB 8 ∧ frontier ruleB 10 ⊆ frontier ruleB 8 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma cycleC : blocked ruleC 10 ∧ blocked ruleC 14 ∧ frontier ruleC 18 ⊆ frontier ruleC 14 := by
  decide +kernel

lemma advance_mono (r : Rule) {U V : List State} (h : U ⊆ V) :
    advance r U ⊆ advance r V := by
  intro s hs
  simp only [advance, List.mem_eraseDups, List.mem_flatMap] at *
  obtain ⟨s',hs',e⟩ := hs
  exact ⟨s',h hs',e⟩

lemma repeat_bound {r : Rule} {b d : ℕ}
    (hb : blocked r b) (hc : frontier r (b+d) ⊆ frontier r b) (k : ℕ) :
    blocked r (b + d*k) := by
  have step (i : ℕ) : frontier r (b+d+i) ⊆ frontier r (b+i) := by
    induction i with
    | zero => exact hc
    | succ i ih => exact advance_mono r ih
  induction k with
  | zero => simpa using hb
  | succ k ih =>
    rw [Nat.mul_succ, show b + (d*k+d) = b+d+d*k by omega]
    exact fun s hs => ih s (step _ hs)

lemma first_bounds (k : ℕ) : blocked ruleA (6 + 2*k) ∧ blocked ruleB (6 + 2*k) := by
  refine ⟨repeat_bound cycleA.1 (d := 2) cycleA.2 k, ?_⟩
  cases k with
  | zero => exact cycleB.1
  | succ j =>
    rw [show 6 + 2*(j+1) = 8 + 2*j by omega]
    exact repeat_bound cycleB.2.1 (d := 2) cycleB.2.2 j

lemma secondC (k : ℕ) : blocked ruleC (10 + 4*k) := by
  cases k with
  | zero => exact cycleC.1
  | succ j =>
    rw [show 10 + 4*(j+1) = 14 + 4*j by omega]
    exact repeat_bound cycleC.2.1 (d := 4) cycleC.2.2 j

lemma secondD (k : ℕ) : blocked ruleD (12 + 4*k) :=
  repeat_bound cycleD.1 (d := 4) cycleD.2 k

lemma tail_bits {x u : ℕ} (hu : u ≤ 1) (hf : IsFibbinary (2*x+u)) :
    u + x%2 ≤ 1 ∧ IsFibbinary (2*(x/2)+x%2) := by
  have e : (2*x+u)/2 = x := by omega
  constructor
  · have h := hf 0
    simp only [Nat.testBit_succ, e, Nat.testBit_zero, decide_eq_true_eq] at h
    omega
  · rw [show 2*(x/2)+x%2 = x by omega]
    intro i
    simpa only [Nat.testBit_succ, e] using hf (i+1)

lemma carry_eq {a z d h : ℕ} {x : ℤ} (hd : d = 1 ∨ d = 3)
    (hx : x + (a*z : ℕ) = (d*h : ℕ)) :
    ((x + (a*(z%2) : ℕ)) % 2).toNat = h%2 ∧
    (x + (a*(z%2) : ℕ) - (d*(h%2) : ℕ))/2 + (a*(z/2) : ℕ) = (d*(h/2) : ℕ) := by
  have e : a*z = a*(z%2) + 2*(a*(z/2)) := by
    have := congrArg (a * ·) (Nat.mod_add_div z 2)
    nlinarith
  rcases hd with rfl|rfl <;> omega

lemma carry_low {a z d h b : ℕ} {x t : ℤ} (hd : d = 1 ∨ d = 3)
    (hx : x + (a*z : ℕ) = (d*h : ℕ) + t*(↑(2*b) : ℤ)) :
    ((x + (a*(z%2) : ℕ)) % 2).toNat = h%2 ∧
    (x + (a*(z%2) : ℕ) - (d*(h%2) : ℕ))/2 + (a*(z/2) : ℕ) =
      (d*(h/2) : ℕ) + t*b := by
  have e : a*z = a*(z%2) + 2*(a*(z/2)) := by
    have := congrArg (a * ·) (Nat.mod_add_div z 2)
    nlinarith
  rw [show t*(↑(2*b) : ℤ) = 2*(t*b) by push_cast; ring] at hx
  rcases hd with rfl|rfl <;> omega

/-- A suffix of a putative counterexample, with B places in value.
The two output blocks are H and L. The carry t couples their equations.
The variables u,v remember the previous bits to enforce separation. -/
def Fits (r : Rule) (s : State) (B z : ℕ) : Prop :=
  ∃ H L : ℕ, z < B ∧ L < B ∧ s.u ≤ 1 ∧ s.v ≤ 1 ∧
    IsFibbinary (2*H+s.u) ∧ IsFibbinary (2*L+s.v) ∧
    s.h + (r.a*z : ℕ) = (r.d*H : ℕ) ∧
    s.l + (r.b*z : ℕ) = (r.d*L : ℕ) + s.t*B ∧
    s.p + (r.f*z : ℕ) < (B : ℤ)

lemma consume {r : Rule} {s : State} {B z : ℕ} (hd : r.d = 1 ∨ r.d = 3)
    (w : Fits r s (2*B) z) :
    ∃ s' ∈ digit r s (z%2), Fits r s' B (z/2) := by
  obtain ⟨H,L,hz,hl,hu,hv,hh,hk,ex,ey,ep⟩ := w
  obtain ⟨uj,hj⟩ := tail_bits hu hh
  obtain ⟨vk,hi⟩ := tail_bits hv hk
  obtain ⟨ej,eh⟩ := carry_eq hd ex
  obtain ⟨ek,el⟩ := carry_low (b := B) hd ey
  simp only [digit, ej, ek, uj, vk, and_self, if_true, List.mem_singleton, exists_eq_left]
  refine ⟨H/2, L/2, by omega, by omega, by simp; omega, by simp; omega, hj, hi, eh, el, ?_⟩
  have e : r.f*z = r.f*(z%2) + 2*(r.f*(z/2)) := by
    have := congrArg (r.f * ·) (Nat.mod_add_div z 2)
    nlinarith
  rw [e] at ep
  dsimp only
  push_cast at ep ⊢
  omega

lemma finish {r : Rule} {s : State} {z : ℕ} (hd : r.d = 1 ∨ r.d = 3)
    (w : Fits r s 1 z) (h : s.l = s.t → s.p ≤ 0 → s.h = r.d ∧ s.u = 1) :
    False := by
  obtain ⟨H,L,hz,hl,hu,hv,hh,hk,ex,ey,ep⟩ := w
  have : z = 0 := by omega
  subst z
  have : L = 0 := by omega
  subst L
  simp only [mul_zero, Nat.cast_zero, add_zero, Nat.cast_one, mul_one, zero_add] at ex ey ep
  obtain ⟨he,h1⟩ := h ey (by omega)
  have : H = 1 := by rcases hd with e|e <;> rw [e] at he ex <;> omega
  rw [this,h1] at hh
  exact hh 0 (by decide)

lemma march {r : Rule} (hd : r.d = 1 ∨ r.d = 3) (m n z : ℕ)
    {s : State} (hs : s ∈ frontier r m) (w : Fits r s (2^n) z) :
    ∃ s' ∈ frontier r (m+n), ∃ z', Fits r s' 1 z' := by
  induction n generalizing m z s with
  | zero => exact ⟨s,hs,z,w⟩
  | succ n ih =>
    rw [pow_succ'] at w
    obtain ⟨s',hs',w'⟩ := consume hd w
    rw [show m + (n+1) = m+1+n by omega]
    apply ih (m+1) _ _ w'
    simp only [frontier, advance, List.mem_eraseDups, List.mem_flatMap, List.mem_append]
    refine ⟨s,hs,?_⟩
    rcases show z%2 = 0 ∨ z%2 = 1 by omega with h|h
    · exact Or.inl (h ▸ hs')
    · exact Or.inr (h ▸ hs')

lemma exclude {r : Rule} (hd : r.d = 1 ∨ r.d = 3) {n z : ℕ} {t : ℤ}
    (hc : blocked r n) (ht : t ∈ r.ts) (ho : z%2 = 1)
    (w : Fits r (init r t) (2^(n+1)) z) : False := by
  rw [pow_succ'] at w
  obtain ⟨s,hs,h⟩ := consume hd w
  rw [ho] at hs
  have hs0 : s ∈ frontier r 0 := List.mem_flatMap.mpr ⟨t,ht,hs⟩
  obtain ⟨s',hs',z',w'⟩ := march hd 0 n _ hs0 h
  rw [zero_add] at hs'
  exact finish hd w' (hc s' hs')

lemma halves {n w : ℕ} (hf : IsFibbinary w) :
    IsFibbinary (w / 2^n) ∧ IsFibbinary (w % 2^n) := by
  constructor
  · intro i
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, show i+1+n = i+n+1 by omega]
    exact hf (i+n)
  · intro i h
    simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true] at h
    exact hf i ⟨h.1.2,h.2.2⟩

lemma concat {n H L : ℕ} (hh : IsFibbinary H) (hl : IsFibbinary L)
    (hs : L < 2^n) (gap : 2*L < 2^n ∨ H%2 = 0) :
    IsFibbinary (2^n * H + L) := by
  intro i
  rw [Nat.testBit_two_pow_mul_add H hs, Nat.testBit_two_pow_mul_add H hs]
  by_cases h : i+1 < n
  · simpa only [if_pos h, if_pos (show i < n by omega)] using hl i
  by_cases he : i < n
  · rw [if_pos he, if_neg h, show i+1-n = 0 by omega]
    rcases gap with h1 | h1
    · rw [show n = i+1 by omega, pow_succ] at h1
      have hx : L.testBit i = false := Nat.testBit_eq_false_of_lt (by omega)
      simp [hx]
    · simp [Nat.testBit_zero, h1]
  · rw [if_neg he, if_neg h, show i+1-n = i-n+1 by omega]
    exact hh (i-n)

lemma split_eq {d x B a b z H L : ℕ}
    (e : d*x = a*B+b) (w : x*z = B*H+L) :
    (0 : ℤ) + (b*z : ℕ) = (d*L : ℕ) + ((d*H : ℕ) - (a*z : ℕ) : ℤ)*B := by
  have eq : b*z + a*z*B = d*L + d*H*B := by
    calc
      _ = (a*B+b)*z := by ring
      _ = d*(x*z) := by rw [← e]; ring
      _ = _ := by rw [w]; ring
  have eq' := congrArg (fun m : ℕ => (m : ℤ)) eq
  push_cast at eq' ⊢
  linarith

lemma lower {r : Rule} {x n z : ℕ} (hc : blocked r n)
    (hd : r.d = 1 ∨ r.d = 3) (he : r.d*x = r.a*2^(n+1) + r.b)
    (ht : ∀ t : ℤ, ∀ L : ℕ, L < 2^(n+1) →
      (0 : ℤ) + (r.b*z : ℕ) = (r.d*L : ℕ) + t*(↑(2^(n+1) : ℕ) : ℤ) → t ∈ r.ts)
    (hz : z < 2^(n+1)) (ho : z%2 = 1) (hf : IsFibbinary (x*z))
    (hlt : r.f*z < 2^(n+1) + r.c) : False := by
  let B := 2^(n+1)
  let H := x*z/B
  let L := x*z%B
  let t : ℤ := (r.d*H : ℕ) - (r.a*z : ℕ)
  have w : x*z = 2^(n+1)*H+L := (Nat.div_add_mod (x*z) B).symm
  have el := split_eq he w
  have hl : L < 2^(n+1) := Nat.mod_lt _ (by positivity)
  obtain ⟨fH,fL⟩ := halves (n := n+1) hf
  apply exclude hd hc (ht t L hl el) ho
  refine ⟨H,L,hz,hl,Nat.zero_le _,Nat.zero_le _,?_,?_,?_,el,?_⟩
  · exact (fibDouble H).mpr fH
  · exact (fibDouble L).mpr fL
  · exact sub_add_cancel _ _
  · change -(r.c : ℤ) + (r.f*z : ℕ) < (↑(2^(n+1) : ℕ) : ℤ)
    omega

noncomputable def least (x : ℕ) : ℕ := sInf {z : ℕ | 0 < z ∧ IsFibbinary (x*z)}

lemma least_le {x y : ℕ} (hy : 0 < y) (hf : IsFibbinary (x*y)) : least x ≤ y :=
  Nat.sInf_le (s := {z : ℕ | 0 < z ∧ IsFibbinary (x*z)}) ⟨hy,hf⟩

lemma least_eq {x y : ℕ} (hy : 0 < y) (hf : IsFibbinary (x*y))
    (lo : ∀ z, z < y → z%2 = 1 → IsFibbinary (x*z) → False) : least x = y := by
  have hs : 0 < least x ∧ IsFibbinary (x * least x) :=
    Nat.sInf_mem (s := {z : ℕ | 0 < z ∧ IsFibbinary (x*z)}) ⟨y,hy,hf⟩
  have odd : least x%2 = 1 := by
    by_contra hn
    have h : 2*(x*(least x/2)) = x*least x := by
      rw [mul_left_comm, show 2*(least x/2) = least x by omega]
    have h' := least_le (x := x) (y := least x/2) (by omega)
      ((fibDouble _).mp (h.symm ▸ hs.2))
    omega
  exact le_antisymm (least_le hy hf)
    (le_of_not_gt fun h => lo _ h odd hs.2)

lemma first_carry {B z L : ℕ} {t : ℤ} (hb : 128 ≤ B) (hz : 3*z < B+7)
    (hl : L < B) (he : (0 : ℤ) + (9*z : ℕ) = (1*L : ℕ) + t*B) :
    t ∈ ([0,1,2,3] : List ℤ) := by
  have h : 0 ≤ t := by
    by_contra! h
    have g := mul_le_mul_of_nonneg_right (show t ≤ -1 by omega) (Int.natCast_nonneg B)
    omega
  have h' : t < 4 := by
    by_contra! h'
    have g := mul_le_mul_of_nonneg_right h' (Int.natCast_nonneg B)
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

lemma second_carry {B z L : ℕ} {t : ℤ} (hb : 2048 ≤ B) (hz : 10*z < B+578)
    (hl : L < B) (he : (0 : ℤ) + (7*z : ℕ) = (3*L : ℕ) + t*B) :
    t ∈ ([-2,-1,0] : List ℤ) := by
  have h : -3 < t := by
    by_contra! h
    have g := mul_le_mul_of_nonneg_right h (Int.natCast_nonneg B)
    omega
  have h' : t < 1 := by
    by_contra! h'
    have g := mul_le_mul_of_nonneg_right h' (Int.natCast_nonneg B)
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

lemma first_pair (k : ℕ) {y : ℕ}
    (hy : 3*y = 2^(6+2*k+1) + 7) :
    least (3*2^(6+2*k+1)+9) = y ∧ least (6*2^(6+2*k+1)+9) = y := by
  let n := 6+2*k+1
  let B := 2^n
  have hB : 128 ≤ B := Nat.pow_le_pow_right (by decide : 0 < 2) (show 7 ≤ n by unfold n; omega)
  change 3*y = B + 7 at hy
  change least (3*B+9) = y ∧ least (6*B+9) = y
  have bitsL : IsFibbinary 21 := fibOfMask (by decide)
  obtain ⟨ha,hb⟩ := first_bounds k
  constructor
  · have f : IsFibbinary (B*1+10) := concat (n := n) (fibOfMask (by decide))
      (fibOfMask (by decide)) (by change 10 < B; omega) (Or.inl (by change 2*10 < B; omega))
    have e : (3*B+9)*y = B*(B*1+10)+21 := by nlinarith [congrArg (B * ·) hy]
    refine least_eq (by omega) (e.symm ▸ concat (n := n) f bitsL
      (by change 21 < B; omega) (Or.inl (by change 2*21 < B; omega))) ?_
    intro z hz ho hf
    exact lower ha (by decide) (by change 1*(3*B+9) = 3*B+9; ring)
      (fun _ _ => first_carry (B := B) (z := z) hB (by omega)) (by change z < B; omega) ho hf
      (by change 3*z < B+7; omega)
  · have f : IsFibbinary (B*2+17) := concat (n := n) (fibOfMask (by decide))
      (fibOfMask (by decide)) (by change 17 < B; omega) (Or.inl (by change 2*17 < B; omega))
    have e : (6*B+9)*y = B*(B*2+17)+21 := by nlinarith [congrArg (B * ·) hy]
    refine least_eq (by omega) (e.symm ▸ concat (n := n) f bitsL
      (by change 21 < B; omega) (Or.inl (by change 2*21 < B; omega))) ?_
    intro z hz ho hf
    exact lower hb (by decide) (by change 1*(6*B+9) = 6*B+9; ring)
      (fun _ _ => first_carry (B := B) (z := z) hB (by omega)) (by change z < B; omega) ho hf
      (by change 3*z < B+7; omega)

/-- For B = 2P, write the product as B H + (P+R). The
low block starts with a one, so H must be even. -/
def Expansion (P C : ℕ) : Prop :=
  ∃ z H R : ℕ, z = 3*H+1 ∧ 3*R+P = 7*z ∧ 5*z = P+C ∧
    H%2 = 0 ∧ 2*H < P ∧ 2*R < P ∧ IsFibbinary H ∧ IsFibbinary R

lemma expand {n C : ℕ} (hn : 0 < n) (h : Expansion (2^n) C) :
    Expansion (2^(n+4)) C := by
  let P := 2^n
  have hp : P%2=0 := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    unfold P
    rw [hj,pow_succ]
    omega
  obtain ⟨z,H,R,ez,er,ec,hh,sh,sr,fh,fr⟩ := h
  change 2*H < P at sh
  change 2*R < P at sr
  change 3*R+P = 7*z at er
  change 5*z = P+C at ec
  rw [pow_add, show (2:ℕ)^4 = 16 by decide]
  change Expansion (P*16) C
  refine ⟨z+3*P,P*1+H,P*2+R,by omega,by omega,by omega,by omega,by omega,by omega,?_,?_⟩
  · exact concat (n := n) (fibOfMask (by decide)) fh (by change H < P; omega) (Or.inl sh)
  · exact concat (n := n) (fibOfMask (by decide)) fr (by change R < P; omega) (Or.inl sr)

lemma expandC (k : ℕ) : Expansion (2^(10+4*k)) 1 := by
  induction k with
  | zero =>
    exact ⟨205,68,137,by decide,by decide,by decide,by decide,by decide,by decide,
      fibOfMask (by decide),fibOfMask (by decide)⟩
  | succ k ih =>
    rw [show 10 + 4*(k+1) = 10 + 4*k + 4 by omega]
    exact expand (by omega) ih

lemma expandD (k : ℕ) : Expansion (2^(12+4*k)) 289 := by
  induction k with
  | zero =>
    exact ⟨877,292,681,by decide,by decide,by decide,by decide,by decide,by decide,
      fibOfMask (by decide),fibOfMask (by decide)⟩
  | succ k ih =>
    rw [show 12 + 4*(k+1) = 12 + 4*k + 4 by omega]
    exact expand (by omega) ih

lemma attain {n C y : ℕ} (hn : 10 ≤ n) (hc : C ≤ 289) (fc : IsFibbinary C)
    (hy : 3*y = 2^(n+1)+7) (h : Expansion (2^n) C) :
    ∃ z, 0 < z ∧ 10*z = 2^(n+1)+2*C ∧ IsFibbinary (y*z) ∧ IsFibbinary (z*5) := by
  let P := 2^n
  have hp : 1024 ≤ P := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  obtain ⟨z,H,R,ez,er,ec,hh,sh,sr,fh,fr⟩ := h
  change 3*R+P = 7*z at er
  change 5*z = P+C at ec
  change 2*R < P at sr
  rw [pow_succ'] at hy ⊢
  change 3*y = 2*P + 7 at hy
  have e : y*z = 2*P*H+(P*1+R) := by
    nlinarith [congrArg (· * z) hy,congrArg (P * ·) ez]
  refine ⟨z,by omega,by change 10*z = 2*P+2*C; omega,?_,?_⟩
  · rw [e]
    have f : IsFibbinary (P*1+R) :=
      concat (n := n) (fibOfMask (by decide)) fr (by change R < P; omega) (Or.inl sr)
    rw [show 2*P = 2^(n+1) by exact (pow_succ' 2 n).symm]
    exact concat fh f (by rw [pow_succ']; change P*1+R < 2*P; omega) (Or.inr hh)
  · rw [mul_comm,ec,show P+C = P*1+C by ring]
    exact concat (n := n) (fibOfMask (by decide)) fc
      (by change C < P; omega) (Or.inl (by change 2*C < P; omega))

lemma last_two {n C y : ℕ} (hn : 10 ≤ n) (hc : C ≤ 289) (fc : IsFibbinary C)
    (hy : 3*y = 2^(n+1)+7) (h : Expansion (2^n) C)
    (hb : blocked ⟨1,7,3,10,2*C,[-2,-1,0]⟩ n) :
    least (least y) ≤ 5 := by
  obtain ⟨z,hz,ez,hf,ff⟩ := attain hn hc fc hy h
  let B := 2^(n+1)
  have hB : 2048 ≤ B := Nat.pow_le_pow_right (by decide : 0 < 2) (show 11 ≤ n+1 by omega)
  change 10*z = B + 2*C at ez
  have eq : least y = z := by
    refine least_eq hz hf ?_
    intro v hv ho fv
    have hv' : 10*v < B+578 := by omega
    exact lower hb (Or.inr rfl) (by change 3*y = 1*2^(n+1)+7; rwa [one_mul])
      (fun _ _ => second_carry hB hv') (by change v < B; omega) ho fv
      (by change 10*v < B+2*C; omega)
  rw [eq]
  exact least_le (by decide) ff

lemma witness_y (k : ℕ) : ∃ y : ℕ, 3*y = 2^(6+2*k+1)+7 := by
  induction k with
  | zero => exact ⟨45,by decide⟩
  | succ k ih =>
    obtain ⟨y,hy⟩ := ih
    rw [show 6+2*(k+1)+1 = (6+2*k+1)+2 by omega, pow_add]
    exact ⟨4*y-7, by norm_num; omega⟩

lemma large (n : ℕ) (hn : 11 ≤ n) : least (least (least (3*2^n+9))) ≤ 5 := by
  let k := (n-7)/2
  have kn : n = 6+2*k+1 ∨ n = 6+2*k+1+1 := by unfold k; omega
  obtain ⟨y,hy⟩ := witness_y k
  obtain ⟨ha,hb⟩ := first_pair k hy
  have e : least (3*2^n+9) = y := by
    rcases kn with he|he <;> rw [he]
    · exact ha
    · rw [pow_succ,show 3*(2^(6+2*k+1)*2) = 6*2^(6+2*k+1) by ring]
      exact hb
  rw [e]
  have split : (∃ j : ℕ, 6+2*k = 10+4*j) ∨ (∃ j : ℕ, 6+2*k = 12+4*j) := by
    by_cases hk : k%2 = 0
    · exact Or.inl ⟨(k-2)/2, by omega⟩
    · exact Or.inr ⟨(k-3)/2, by omega⟩
  rcases split with ⟨j,hj⟩|⟨j,hj⟩
  · rw [hj] at hy
    exact last_two (n := 10+4*j) (C := 1) (by omega) (by decide)
      (fibOfMask (by decide)) hy (expandC j) (secondC j)
  · rw [hj] at hy
    exact last_two (n := 12+4*j) (C := 289) (by omega) (by decide)
      (fibOfMask (by decide)) hy (expandD j) (secondD j)

def check (x y : ℕ) : Bool :=
  decide (0 < y ∧ (x*y) &&& (2*(x*y)) = 0) &&
    (List.range y).all fun z => decide (z%2 ≠ 1 ∨ (x*z) &&& (2*(x*z)) ≠ 0)

lemma check_eq {x y : ℕ} (h : check x y = true) : least x = y := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  exact least_eq h.1.1 (fibOfMask h.1.2) fun z hz ho hf =>
    (h.2 z hz).elim (fun e => e ho) (fun e => e (maskOfFib hf))

lemma small {x y z w : ℕ} (h : check x y = true ∧ check y z = true ∧
    0 < w ∧ w ≤ 13 ∧ (z*w) &&& (2*(z*w)) = 0) : least (least (least x)) ≤ 13 := by
  rw [check_eq h.1, check_eq h.2.1]
  exact (least_le h.2.2.1 (fibOfMask h.2.2.2.2)).trans h.2.2.2.1

/-- Sharpness at n = 6. -/
theorem sharp : least (least (least (3*2^6+9))) = 13 := by
  rw [check_eq (y := 93) (x := 3*2^6+9) (by decide +kernel),
    check_eq (y := 25) (x := 93) (by decide +kernel)]
  exact check_eq (by decide +kernel)

end BlockMin

open BlockMin

theorem OMA.solution : OMA.R_oeis_a269361_R1_H2_R3.H1 := by
  intro n hn
  change least (least (least (3*2^n+9))) ≤ 13
  by_cases h : 11 ≤ n
  · exact (large n h).trans (by decide)
  have h' : n ≤ 10 := by omega
  interval_cases n
  · exact small (y := 1) (z := 1) (w := 1) (by decide +kernel)
  · exact small (y := 1) (z := 1) (w := 1) (by decide +kernel)
  · exact small (y := 9) (z := 1) (w := 1) (by decide +kernel)
  · exact small (y := 13) (z := 5) (w := 1) (by decide +kernel)
  · exact small (y := 93) (z := 25) (w := 13) (by decide +kernel)
  · exact small (y := 45) (z := 13) (w := 5) (by decide +kernel)
  · exact small (y := 45) (z := 13) (w := 5) (by decide +kernel)
  · exact small (y := 173) (z := 101) (w := 13) (by decide +kernel)
  · exact small (y := 173) (z := 101) (w := 13) (by decide +kernel)
