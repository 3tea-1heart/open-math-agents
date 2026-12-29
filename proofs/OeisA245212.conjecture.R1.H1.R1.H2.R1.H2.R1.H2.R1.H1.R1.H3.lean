import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Step OeisA245212.conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3: hypothesis H3 of reduction OeisA245212.conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1
-- Credit: @a458312

namespace FourthModulus
open Finset

/- Geometric series in closed form. The normalized first moment increases
   with the exponent, and the normalized sum decreases. This avoids
   traversing the divisors of very large powers. -/
def A (x u : ℕ) := (x^(u+1)*((u+1)*(x-1)-1)+1) / ((x-1)^2)
def B (x u : ℕ) := (x^(u+1)-1)/(x-1)
def P (x u : ℕ) := (u+1)*x^u
def Q (x u t : ℕ) := (u+1)*(if t ≤ x^u then (x-1)^2 else x^u)

lemma identities (s u : ℕ) :
    s*(∑ j ∈ range (u+1), (s+1)^j) + 1 = (s+1)^(u+1) ∧
    s*(∑ j ∈ range (u+1), (s+1)^j*(j+1)) + (∑ j ∈ range (u+1), (s+1)^j) =
      (s+1)*P (s+1) u := by
  induction u with
  | zero => simp [P]
  | succ u ih =>
    unfold P at *
    rw [sum_range_succ, sum_range_succ (fun j => (s+1)^j*(j+1)),
      pow_succ _ (u+1)]
    constructor
    · linarith only [ih.1]
    · rw [pow_succ _ u]
      linarith only [ih.2]

lemma sums {x : ℕ} (hx : 3 ≤ x) (u : ℕ) :
    A x u = ∑ j ∈ range (u+1), x^j*(j+1) ∧
    B x u = ∑ j ∈ range (u+1), x^j := by
  let s := x-1
  have ps : 0 < s := by unfold s; omega
  have e : s+1=x := by unfold s; omega
  obtain ⟨b,a⟩ := identities s u
  rw [e] at b a
  have n : 1 ≤ (u+1)*s := by exact Nat.mul_pos (Nat.succ_pos _) ps
  have z : x^(u+1)*((u+1)*s-1)+1 =
      s^2*(∑ j ∈ range (u+1), x^j*(j+1)) := by
    unfold P at a
    have d := congrArg (fun y : ℕ => x^(u+1)*y) (Nat.sub_add_cancel n)
    rw [pow_succ x u] at b d ⊢
    linarith only [b,d,congrArg (fun y => s*y) a]
  change ((x^(u+1)*((u+1)*s-1)+1) / s^2 = _) ∧ ((x^(u+1)-1)/s = _)
  rw [z, ← b, Nat.add_sub_cancel]
  exact ⟨Nat.mul_div_cancel_left _ (by positivity), Nat.mul_div_cancel_left _ ps⟩

lemma ab {x : ℕ} (hx : 3 ≤ x) (u : ℕ) :
    (x-1)*B x u + 1 = x^(u+1) ∧ (x-1)*A x u + B x u = x*P x u := by
  obtain ⟨a,b⟩ := sums hx u
  rw [a,b]
  have z := identities (x-1) u
  rwa [Nat.sub_add_cancel (show 1 ≤ x by omega)] at z

lemma posP {x : ℕ} (hx : 3 ≤ x) (u : ℕ) : 0 < P x u := by
  unfold P
  positivity

lemma factorRatio {x u : ℕ} (hx : 3 ≤ x) (hu : 4 ≤ u) : 4*B x u ≤ A x u := by
  obtain ⟨b,a⟩ := ab hx u
  have xx : 1 ≤ x-1 := by omega
  have c := Nat.mul_le_mul_right (B x u) xx
  have h := Nat.mul_le_mul_right (x^(u+1)) (show 5 ≤ u+1 by omega)
  unfold P at a
  rw [pow_succ] at b h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < x-1 by omega)
  linarith only [a,b,c,h]

lemma bStep {x : ℕ} (hx : 3 ≤ x) (u : ℕ) :
    B x (u+1) * P x u ≤ B x u * P x (u+1) := by
  have b : B x (u+1) = x*B x u + 1 := by
    rw [(sums hx _).2,(sums hx _).2,sum_range_succ',mul_sum]
    simp only [pow_zero,pow_succ',add_comm]
  have l : u+1 ≤ B x u := by
    rw [(sums hx _).2]
    calc
      _ = ∑ _j ∈ range (u+1), 1 := by simp
      _ ≤ _ := sum_le_sum fun i _ => Nat.one_le_pow i x (by omega)
  have w := l.trans (Nat.le_mul_of_pos_left _ (show 0 < x by omega))
  unfold P
  rw [b,pow_succ x u]
  linarith only [Nat.mul_le_mul_right (x^u) w]

lemma bMono {x u v : ℕ} (hx : 3 ≤ x) (h : u ≤ v) :
    B x v * P x u ≤ B x u * P x v := by
  induction v, h using Nat.le_induction with
  | base => exact le_rfl
  | succ v h ih =>
    apply Nat.le_of_mul_le_mul_right _ (posP hx v)
    linarith only [Nat.mul_le_mul_right (P x u) (bStep hx v),
      Nat.mul_le_mul_right (P x (v+1)) ih]

lemma aMono {x u v : ℕ} (hx : 3 ≤ x) (h : u ≤ v) :
    A x u * P x v ≤ A x v * P x u := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < x-1 by omega)
  linarith only [bMono hx h,congrArg (fun y => y*P x v) (ab hx u).2,
    congrArg (fun y => y*P x u) (ab hx v).2]

/- The search subdivides the cube of triples (k,e,f) into eight smaller
   cubes. At side length four each interval contains just one multiple
   of four. The last coordinate advances by four until the size test fails.
   The computed base r need not be prime or even odd. -/
def X (q k e f : ℕ) := A 3 k * A 5 e * A q f
def Y (q k e f : ℕ) := B 3 k * B 5 e * B q f
def Z (q k e f : ℕ) := P 3 k * P 5 e * P q f
def gap (x y z g : ℕ) := (g+1)*(2*z-x)-y
def lastBase (x y z g : ℕ) := (g*x+y+gap x y z g-1)/gap x y z g

def test (x y z g : ℕ) : Bool :=
  let t := gap x y z g
  let r := (g*x+y+t-1)/t
  t == 0 || Nat.ble r 63 || (x+y)%(r^4) != r*y%(r^4)

def tailOK (x y z : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, g => Nat.ble (2*z) (64^(g-1)) || (test x y z g && tailOK x y z n (g+4))

def ceiling (x z b d : ℕ) :=
  let v := 2*z-x
  if Nat.ble (b*z) (v*d) then (2*x+v-1)/v else 10^18

def allowance (p a b t : ℕ) :=
  (b+1)*(if Nat.ble t (p^a) then (p-1)^2 else p^b)

def enough (q i j l a b c r t : ℕ) : Bool :=
  Nat.ble t ((allowance 3 i a t * allowance 5 j b t * allowance q l c t * 1025 * r)^2)

def skip (q i j l w : ℕ) : Bool :=
  let a := i+w-4
  let b := j+w-4
  let c := l+w-4
  let x := X q a b c
  let z := Z q a b c
  let d := Z q i j l
  let r := ceiling x z (Y q i j l) d
  let ok := enough q i j l a b c r
  Nat.ble (2*d) (X q i j l) || Nat.ble (32*x) (63*z) ||
    !ok (3^i) || !ok (5^j) || !ok (q^l)

def both (i w : ℕ) (p : ℕ → Bool) : Bool := p i && p (i+w)

def verify (q : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, i, j, l =>
    skip q i j l 4 || tailOK (X q i j l) (Y q i j l) (Z q i j l) 256 4
  | n+1, i, j, l =>
    let w := 4*2^n
    skip q i j l (w+w) ||
      both i w fun a => both j w fun b => both l w fun c => verify q n a b c

/- A point is a hypothetical collision of the two residues. For every
   point, the recovery formula and r >= 64 imply 63/32 < X/Z < 2. -/
structure Point (q k e f g r : ℕ) : Prop where
  q3 : 3 ≤ q
  k4 : 4 ≤ k
  e4 : 4 ≤ e
  f4 : 4 ≤ f
  g4 : 4 ≤ g
  gmax : g ≤ 1024
  step : g%4=0
  pos : 0 < gap (X q k e f) (Y q k e f) (Z q k e f) g
  last : lastBase (X q k e f) (Y q k e f) (Z q k e f) g = r
  low : 64 ≤ r
  high : r < 10^18
  scale : ∀ t : ℕ, t ≤ 3^k ∨ t ≤ 5^e ∨ t ≤ q^f ∨ t ≤ r^g →
    t ≤ Q 3 k t * Q 5 e t * Q q f t * Q r g t
  small : r^(g-1) < 2 * Z q k e f
  hit : (X q k e f + Y q k e f)%(r^4) = (r*Y q k e f)%(r^4)

lemma zpos {q : ℕ} (hq : 3 ≤ q) (k e f : ℕ) : 0 < Z q k e f :=
  Nat.mul_pos (Nat.mul_pos (posP (by decide : 3 ≤ 3) k) (posP (by decide) e)) (posP hq f)

lemma ratio64 {q k e f g r : ℕ} (h : Point q k e f g r) :
    64 * Y q k e f ≤ X q k e f := by
  have v := Nat.mul_le_mul (Nat.mul_le_mul (factorRatio (by decide : 3 ≤ 3) h.k4)
    (factorRatio (by decide : 3 ≤ 5) h.e4)) (factorRatio h.q3 h.f4)
  unfold Y X
  linarith only [v]

lemma join3 {a b c d e f g h i j k l : ℕ}
    (x : a*b ≤ c*d) (y : e*f ≤ g*h) (z : i*j ≤ k*l) :
    a*e*i * (b*f*j) ≤ c*g*k * (d*h*l) := by
  linarith only [Nat.mul_le_mul (Nat.mul_le_mul x y) z]

lemma rise {q i j l a b c : ℕ} (hq : 3 ≤ q) (hi : i ≤ a) (hj : j ≤ b) (hl : l ≤ c) :
    X q i j l * Z q a b c ≤ X q a b c * Z q i j l :=
  join3 (aMono (by decide : 3 ≤ 3) hi) (aMono (by decide : 3 ≤ 5) hj) (aMono hq hl)

lemma fall {q i j l a b c : ℕ} (hq : 3 ≤ q) (hi : i ≤ a) (hj : j ≤ b) (hl : l ≤ c) :
    Y q a b c * Z q i j l ≤ Y q i j l * Z q a b c :=
  join3 (bMono (by decide : 3 ≤ 3) hi) (bMono (by decide : 3 ≤ 5) hj) (bMono hq hl)

lemma ratios {x y z g r : ℕ} (hy : 64*y ≤ x)
    (ht : 0 < gap x y z g) (hr : lastBase x y z g = r) (lo : 64 ≤ r) :
    x < 2*z ∧ 63*z < 32*x := by
  have h := (Nat.le_div_iff_mul_le ht).mp (show 64 ≤ lastBase x y z g by omega)
  unfold gap at ht h
  have hz : x < 2*z := by
    by_contra! hle
    rw [Nat.sub_eq_zero_of_le hle,mul_zero] at ht
    omega
  have v : 63*((g+1)*(2*z-x)-y) < g*x+y := by omega
  have v' : 63*((g+1)*(2*z-x)) < g*x+64*y := by omega
  have v'' : 63*((g+1)*(2*z-x)) < (g+1)*x := by
    rw [add_mul g 1 x,one_mul]
    omega
  have w : 63*(2*z-x) < x := by
    rw [mul_left_comm] at v''
    exact (Nat.mul_lt_mul_left (Nat.succ_pos g)).mp v''
  exact ⟨hz,by omega⟩

lemma window {q k e f g r i j l a b c : ℕ} (h : Point q k e f g r)
    (hi : i ≤ k) (hj : j ≤ e) (hl : l ≤ f) (ha : k ≤ a) (hb : e ≤ b) (hc : f ≤ c) :
    X q i j l < 2 * Z q i j l ∧ 63 * Z q a b c < 32 * X q a b c := by
  obtain ⟨u,v⟩ := ratios (ratio64 h) h.pos h.last h.low
  constructor
  · apply (Nat.mul_lt_mul_right (zpos h.q3 k e f)).mp
    linarith only [rise h.q3 hi hj hl, Nat.mul_lt_mul_of_pos_right u (zpos h.q3 i j l)]
  · apply (Nat.mul_lt_mul_right (zpos h.q3 k e f)).mp
    linarith only [rise h.q3 ha hb hc, Nat.mul_lt_mul_of_pos_right v (zpos h.q3 a b c)]

/- When the lower bound for (2Z-X)/Z dominates the upper bound for Y/Z,
   the gap is at least g*(2Z-X). This bounds r throughout a cube. -/
lemma bpos {x : ℕ} (hx : 3 ≤ x) (u : ℕ) : 0 < B x u := by
  rw [(sums hx u).2, sum_range_succ]
  have : 0 < x^u := by positivity
  omega

lemma ypos {q : ℕ} (hq : 3 ≤ q) (i j l : ℕ) : 0 < Y q i j l :=
  Nat.mul_pos (Nat.mul_pos (bpos (by decide : 3 ≤ 3) i) (bpos (by decide) j)) (bpos hq l)

lemma ceiling_bound {x y z g r a b d s : ℕ} (hz : 0 < z) (hb : 0 < b) (hd : 0 < d)
    (hy : 64*y ≤ x) (hg : 4 ≤ g)
    (ht : 0 < gap x y z g) (hr : lastBase x y z g = r)
    (lo : 64 ≤ r) (hi : r < 10^18)
    (up : x*d ≤ a*z) (down : y*s ≤ b*z) (hs : 0 < s) :
    r ≤ ceiling a d b s := by
  dsimp only [ceiling]
  split
  · rename_i h
    have hc : b*d ≤ (2*d-a)*s := Nat.ble_eq.mp h
    have ha : a < 2*d := by
      by_contra! hle
      rw [Nat.sub_eq_zero_of_le hle,zero_mul] at hc
      exact (Nat.not_lt_of_ge hc) (Nat.mul_pos hb hd)
    have cmp : (2*d-a)*z ≤ (2*z-x)*d := by
      rw [Nat.sub_mul,Nat.sub_mul]
      rw [show 2*d*z=2*z*d by ring]
      exact Nat.sub_le_sub_left up _
    have yd : y*d ≤ (2*d-a)*z := by
      apply Nat.le_of_mul_le_mul_right _ hs
      linarith only [Nat.mul_le_mul_right d down, Nat.mul_le_mul_right z hc]
    have yl : y ≤ 2*z-x := Nat.le_of_mul_le_mul_right (yd.trans cmp) hd
    have tg : g*(2*z-x) ≤ gap x y z g := by
      unfold gap
      rw [add_mul,one_mul]
      omega
    have rd := (Nat.le_div_iff_mul_le ht).mp (show r ≤ lastBase x y z g from hr.ge)
    have l : (r-1)*gap x y z g < g*x+y := by
      have ww := Nat.le_mul_of_pos_left (gap x y z g) (show 0 < r by omega)
      rw [Nat.sub_mul,one_mul]
      omega
    have yr : y ≤ g*x := le_trans (by omega : y ≤ x) (Nat.le_mul_of_pos_left _ (by omega))
    have step : (r-1)*(2*z-x) < 2*x := by
      apply (Nat.mul_lt_mul_left (show 0 < g by omega)).mp
      linarith only [l,yr,Nat.mul_le_mul_left (r-1) tg]
    have final : (r-1)*(2*d-a) < 2*a := by
      apply (Nat.mul_lt_mul_right hz).mp
      linarith only [Nat.mul_le_mul_left (r-1) cmp, Nat.mul_lt_mul_of_pos_right step hd, up]
    apply (Nat.le_div_iff_mul_le (show 0 < 2*d-a by omega)).mpr
    rw [Nat.sub_mul,one_mul] at final
    omega
  · exact hi.le

lemma limit {q k e f g r i j l a b c : ℕ} (h : Point q k e f g r)
    (hi : i ≤ k) (hj : j ≤ e) (hl : l ≤ f) (ha : k ≤ a) (hb : e ≤ b) (hc : f ≤ c) :
    r ≤ ceiling (X q a b c) (Z q a b c) (Y q i j l) (Z q i j l) :=
  ceiling_bound (zpos h.q3 k e f) (ypos h.q3 i j l) (zpos h.q3 a b c)
    (ratio64 h) h.g4 h.pos h.last h.low h.high
    (rise h.q3 ha hb hc) (fall h.q3 hi hj hl) (zpos h.q3 i j l)

/- Use the given scale inequality at a threshold t and, when smaller,
   also at r^g. This removes the unknown power r^g at a cost of squaring
   the allowance. Three choices of t are enough for pruning. -/
lemma qcap {x i k a s t : ℕ} (hx : 3 ≤ x) (hk : 4 ≤ k)
    (hi : i ≤ k) (ha : k ≤ a) (hs : s ≤ t) : Q x k s ≤ allowance x i a t := by
  unfold Q allowance
  apply Nat.mul_le_mul (Nat.succ_le_succ ha)
  by_cases h : t ≤ x^i
  · have u := hs.trans (h.trans (Nat.pow_le_pow_right (by omega : 0 < x) hi))
    rw [if_pos u, if_pos (Nat.ble_eq.mpr h)]
  · rw [if_neg (mt Nat.ble_eq.mp h)]
    split
    · exact (Nat.pow_le_pow_left (Nat.sub_le _ _) 2).trans
        (Nat.pow_le_pow_right (by omega : 0 < x) (by omega))
    · exact Nat.pow_le_pow_right (by omega) ha

lemma collapse {r g t C : ℕ}
    (scale : ∀ s : ℕ, s ≤ t → s ≤ C * (if s ≤ r^g then (r-1)^2 else r^g)) :
    t ≤ (C*r)^2 := by
  have v := scale (min t (r^g)) (min_le_left _ _)
  rw [if_pos (min_le_right _ _)] at v
  have u := v.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.sub_le r 1) 2))
  rcases le_or_gt t (r^g) with ht|ht
  · rw [min_eq_left ht] at u
    have le : C ≤ C*C := Nat.le_mul_self C
    linarith only [u,Nat.mul_le_mul_right (r^2) le]
  · rw [min_eq_right ht.le] at u
    have w := scale t le_rfl
    rw [if_neg ht.not_ge] at w
    linarith only [w,Nat.mul_le_mul_left C u]

lemma threshold {q k e f g r i j l a b c R t : ℕ} (h : Point q k e f g r)
    (hi : i ≤ k) (hj : j ≤ e) (hl : l ≤ f) (ha : k ≤ a) (hb : e ≤ b) (hc : f ≤ c)
    (hr : r ≤ R) (ht : t ≤ 3^k ∨ t ≤ 5^e ∨ t ≤ q^f) :
    enough q i j l a b c R t = true := by
  unfold enough
  apply Nat.ble_eq.mpr
  let C := allowance 3 i a t * allowance 5 j b t * allowance q l c t * 1025
  refine le_trans ?_ (Nat.pow_le_pow_left (Nat.mul_le_mul_left C hr) 2)
  apply collapse (g:=g)
  intro s hs
  have m : s ≤ 3^k ∨ s ≤ 5^e ∨ s ≤ q^f ∨ s ≤ r^g := by omega
  apply le_trans (h.scale s m)
  have first := Nat.mul_le_mul (Nat.mul_le_mul (qcap (by decide : 3 ≤ 3) h.k4 hi ha hs)
    (qcap (by decide : 3 ≤ 5) h.e4 hj hb hs)) (qcap h.q3 h.f4 hl hc hs)
  unfold C
  rw [show Q r g s = (g+1)*(if s ≤ r^g then (r-1)^2 else r^g) from rfl,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul first (Nat.succ_le_succ h.gmax))

lemma keep {q k e f g r i j l w : ℕ} (h : Point q k e f g r)
    (hi : i ≤ k) (hj : j ≤ e) (hl : l ≤ f)
    (ha : k ≤ i+w-4) (hb : e ≤ j+w-4) (hc : f ≤ l+w-4) :
    skip q i j l w = false := by
  have bound := limit h hi hj hl ha hb hc
  have pair := window h hi hj hl ha hb hc
  have e3 := threshold h hi hj hl ha hb hc bound (Or.inl (Nat.pow_le_pow_right
    (by decide : 0 < 3) hi))
  have e5 := threshold h hi hj hl ha hb hc bound (Or.inr (Or.inl (Nat.pow_le_pow_right
    (by decide : 0 < 5) hj)))
  have eq := threshold h hi hj hl ha hb hc bound (Or.inr (Or.inr (Nat.pow_le_pow_right
    (show 0 < q by have := h.q3; omega) hl)))
  dsimp only [skip]
  have lo : Nat.ble (2*Z q i j l) (X q i j l) = false :=
    Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp pair.1.not_ge)
  have up : Nat.ble (32*X q (i+w-4) (j+w-4) (l+w-4)) (63*Z q (i+w-4) (j+w-4) (l+w-4)) = false :=
    Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp pair.2.not_ge)
  rw [lo,up,e3,e5,eq]
  rfl

/- No admissible point can be discarded by the recursion. -/
lemma hit_test {q k e f g r : ℕ} (h : Point q k e f g r) :
    test (X q k e f) (Y q k e f) (Z q k e f) g = false := by
  have t := h.pos.ne'
  have lr : Nat.ble r 63 = false :=
    Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp (by have := h.low; omega))
  change (gap (X q k e f) (Y q k e f) (Z q k e f) g == 0 || Nat.ble (lastBase (X q k e f) (Y q k e f) (Z q k e f) g) 63 ||
    (X q k e f + Y q k e f)%(lastBase (X q k e f) (Y q k e f) (Z q k e f) g ^ 4) !=
      lastBase (X q k e f) (Y q k e f) (Z q k e f) g * Y q k e f %
        (lastBase (X q k e f) (Y q k e f) (Z q k e f) g ^ 4)) = false
  rw [h.last,lr,h.hit]
  simp [t]

lemma tail_false {q k e f g r : ℕ} (h : Point q k e f g r) {n a : ℕ}
    (sa : a%4=0) (lo : a ≤ g) (hi : g < a+4*n) :
    tailOK (X q k e f) (Y q k e f) (Z q k e f) n a = false := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    have short := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 64)
      (Nat.sub_le_sub_right lo 1)) ((Nat.pow_le_pow_left h.low (g-1)).trans_lt h.small)
    have pass : Nat.ble (2*Z q k e f) (64^(a-1)) = false :=
      Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp short.not_ge)
    rw [tailOK,pass,Bool.false_or]
    by_cases v : a=g
    · subst a
      rw [hit_test h,Bool.false_and]
    · have gs := h.step
      rw [ih (a:=a+4) (by omega) (by omega) (by omega),Bool.and_false]

def covers (i w k : ℕ) : Prop := i ≤ k ∧ k ≤ i+w-4 ∧ i%4=0 ∧ k%4=0 ∧ 4 ≤ w

lemma pick {i w k : ℕ} {p : ℕ → Bool} (h : covers i (w+w) k)
    (hw : 4 ≤ w) (step : w%4=0)
    (hbad : ∀ a, covers a w k → p a = false) :
    both i w p = false := by
  unfold both
  unfold covers at h
  by_cases z : k < i+w
  · rw [hbad i (by unfold covers; omega),Bool.false_and]
  · rw [hbad (i+w) (by unfold covers; omega),Bool.and_false]

lemma catches {q k e f g r : ℕ} (h : Point q k e f g r) (n i j l : ℕ)
    (hi : covers i (4*2^n) k) (hj : covers j (4*2^n) e) (hl : covers l (4*2^n) f) :
    verify q n i j l = false := by
  induction n generalizing i j l with
  | zero =>
    have a : i=k := by unfold covers at hi; norm_num at hi; omega
    have b : j=e := by unfold covers at hj; norm_num at hj; omega
    have c : l=f := by unfold covers at hl; norm_num at hl; omega
    rw [show 4*2^0=4 by decide] at hi hj hl
    rw [verify,keep h hi.1 hj.1 hl.1 hi.2.1 hj.2.1 hl.2.1,Bool.false_or,a,b,c]
    exact tail_false h (by decide) h.g4 (by have := h.gmax; omega)
  | succ n ih =>
    let w := 4*2^n
    have big : 4 ≤ w := Nat.le_mul_of_pos_right _ (by positivity)
    have step : w%4=0 := by unfold w; omega
    have twice : 4*2^(n+1)=w+w := by unfold w; ring
    rw [twice] at hi hj hl
    rw [verify]
    rw [keep h hi.1 hj.1 hl.1 hi.2.1 hj.2.1 hl.2.1,Bool.false_or]
    apply pick hi big step
    intro a ha
    apply pick hj big step
    intro b hb
    apply pick hl big step
    exact fun c hc => ih a b c ha hb hc

/- Split large computations into small kernel reductions. Each recombination
   proves the same Boolean identity at the next level. -/
lemma combine {q n i j l : ℕ}
    (h0 : verify q n i j l = true)
    (h1 : verify q n (i+4*2^n) j l = true)
    (h2 : verify q n i (j+4*2^n) l = true)
    (h3 : verify q n (i+4*2^n) (j+4*2^n) l = true)
    (h4 : verify q n i j (l+4*2^n) = true)
    (h5 : verify q n (i+4*2^n) j (l+4*2^n) = true)
    (h6 : verify q n i (j+4*2^n) (l+4*2^n) = true)
    (h7 : verify q n (i+4*2^n) (j+4*2^n) (l+4*2^n) = true) :
    verify q (n+1) i j l = true := by
  rw [verify]
  simp only [both, h0,h1,h2,h3,h4,h5,h6,h7,Bool.and_self,Bool.or_true]

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 18000 in
lemma done7 : verify 7 8 4 4 4 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 18000 in
lemma done11 : verify 11 8 4 4 4 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 18000 in
lemma done19 : verify 19 8 4 4 4 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 18000 in
lemma done13 : verify 13 8 4 4 4 = true := by
  have v1 : verify 13 3 4 4 4 = true := by decide +kernel
  have v2 : verify 13 3 36 4 4 = true := by decide +kernel
  have v3 : verify 13 3 4 36 4 = true := by decide +kernel
  have v4 : verify 13 3 36 36 4 = true := by decide +kernel
  have v5 : verify 13 3 4 4 36 = true := by decide +kernel
  have v6 : verify 13 3 36 4 36 = true := by decide +kernel
  have v7 : verify 13 3 4 36 36 = true := by decide +kernel
  have v8 : verify 13 3 36 36 36 = true := by decide +kernel
  have v9 := combine v1 v2 v3 v4 v5 v6 v7 v8
  have v10 : verify 13 3 68 4 4 = true := by decide +kernel
  have v11 : verify 13 3 100 4 4 = true := by decide +kernel
  have v12 : verify 13 3 68 36 4 = true := by decide +kernel
  have v13 : verify 13 3 100 36 4 = true := by decide +kernel
  have v14 : verify 13 3 68 4 36 = true := by decide +kernel
  have v15 : verify 13 3 100 4 36 = true := by decide +kernel
  have v16 : verify 13 3 68 36 36 = true := by decide +kernel
  have v17 : verify 13 3 100 36 36 = true := by decide +kernel
  have v18 := combine v10 v11 v12 v13 v14 v15 v16 v17
  have v19 : verify 13 3 4 68 4 = true := by decide +kernel
  have v20 : verify 13 3 36 68 4 = true := by decide +kernel
  have v21 : verify 13 3 4 100 4 = true := by decide +kernel
  have v22 : verify 13 3 36 100 4 = true := by decide +kernel
  have v23 : verify 13 3 4 68 36 = true := by decide +kernel
  have v24 : verify 13 3 36 68 36 = true := by decide +kernel
  have v25 : verify 13 3 4 100 36 = true := by decide +kernel
  have v26 : verify 13 3 36 100 36 = true := by decide +kernel
  have v27 := combine v19 v20 v21 v22 v23 v24 v25 v26
  have v28 : verify 13 4 68 68 4 = true := by decide +kernel
  have v29 : verify 13 3 4 4 68 = true := by decide +kernel
  have v30 : verify 13 3 36 4 68 = true := by decide +kernel
  have v31 : verify 13 3 4 36 68 = true := by decide +kernel
  have v32 : verify 13 3 36 36 68 = true := by decide +kernel
  have v33 : verify 13 3 4 4 100 = true := by decide +kernel
  have v34 : verify 13 3 36 4 100 = true := by decide +kernel
  have v35 : verify 13 3 4 36 100 = true := by decide +kernel
  have v36 : verify 13 3 36 36 100 = true := by decide +kernel
  have v37 := combine v29 v30 v31 v32 v33 v34 v35 v36
  have v38 : verify 13 4 68 4 68 = true := by decide +kernel
  have v39 : verify 13 4 4 68 68 = true := by decide +kernel
  have v40 : verify 13 4 68 68 68 = true := by decide +kernel
  have v41 := combine v9 v18 v27 v28 v37 v38 v39 v40
  have v42 : verify 13 4 132 4 4 = true := by decide +kernel
  have v43 : verify 13 4 196 4 4 = true := by decide +kernel
  have v44 : verify 13 4 132 68 4 = true := by decide +kernel
  have v45 : verify 13 4 196 68 4 = true := by decide +kernel
  have v46 : verify 13 4 132 4 68 = true := by decide +kernel
  have v47 : verify 13 4 196 4 68 = true := by decide +kernel
  have v48 : verify 13 4 132 68 68 = true := by decide +kernel
  have v49 : verify 13 4 196 68 68 = true := by decide +kernel
  have v50 := combine v42 v43 v44 v45 v46 v47 v48 v49
  have v51 : verify 13 4 4 132 4 = true := by decide +kernel
  have v52 : verify 13 4 68 132 4 = true := by decide +kernel
  have v53 : verify 13 4 4 196 4 = true := by decide +kernel
  have v54 : verify 13 4 68 196 4 = true := by decide +kernel
  have v55 : verify 13 4 4 132 68 = true := by decide +kernel
  have v56 : verify 13 4 68 132 68 = true := by decide +kernel
  have v57 : verify 13 4 4 196 68 = true := by decide +kernel
  have v58 : verify 13 4 68 196 68 = true := by decide +kernel
  have v59 := combine v51 v52 v53 v54 v55 v56 v57 v58
  have v60 : verify 13 5 132 132 4 = true := by decide +kernel
  have v61 : verify 13 5 4 4 132 = true := by decide +kernel
  have v62 : verify 13 5 132 4 132 = true := by decide +kernel
  have v63 : verify 13 5 4 132 132 = true := by decide +kernel
  have v64 : verify 13 5 132 132 132 = true := by decide +kernel
  have v65 := combine v41 v50 v59 v60 v61 v62 v63 v64
  have v66 : verify 13 6 260 4 4 = true := by decide +kernel
  have v67 : verify 13 6 4 260 4 = true := by decide +kernel
  have v68 : verify 13 6 260 260 4 = true := by decide +kernel
  have v69 : verify 13 6 4 4 260 = true := by decide +kernel
  have v70 : verify 13 6 260 4 260 = true := by decide +kernel
  have v71 : verify 13 6 4 260 260 = true := by decide +kernel
  have v72 : verify 13 6 260 260 260 = true := by decide +kernel
  have v73 := combine v65 v66 v67 v68 v69 v70 v71 v72
  have v74 : verify 13 7 516 4 4 = true := by decide +kernel
  have v75 : verify 13 7 4 516 4 = true := by decide +kernel
  have v76 : verify 13 7 516 516 4 = true := by decide +kernel
  have v77 : verify 13 7 4 4 516 = true := by decide +kernel
  have v78 : verify 13 7 516 4 516 = true := by decide +kernel
  have v79 : verify 13 7 4 516 516 = true := by decide +kernel
  have v80 : verify 13 7 516 516 516 = true := by decide +kernel
  have v81 := combine v73 v74 v75 v76 v77 v78 v79 v80
  exact v81

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 18000 in
lemma done17 : verify 17 8 4 4 4 = true := by
  have v1 : verify 17 4 4 4 4 = true := by decide +kernel
  have v2 : verify 17 4 68 4 4 = true := by decide +kernel
  have v3 : verify 17 4 4 68 4 = true := by decide +kernel
  have v4 : verify 17 4 68 68 4 = true := by decide +kernel
  have v5 : verify 17 4 4 4 68 = true := by decide +kernel
  have v6 : verify 17 4 68 4 68 = true := by decide +kernel
  have v7 : verify 17 4 4 68 68 = true := by decide +kernel
  have v8 : verify 17 4 68 68 68 = true := by decide +kernel
  have v9 := combine v1 v2 v3 v4 v5 v6 v7 v8
  have v10 : verify 17 4 132 4 4 = true := by decide +kernel
  have v11 : verify 17 3 196 4 4 = true := by decide +kernel
  have v12 : verify 17 3 228 4 4 = true := by decide +kernel
  have v13 : verify 17 3 196 36 4 = true := by decide +kernel
  have v14 : verify 17 3 228 36 4 = true := by decide +kernel
  have v15 : verify 17 3 196 4 36 = true := by decide +kernel
  have v16 : verify 17 3 228 4 36 = true := by decide +kernel
  have v17 : verify 17 3 196 36 36 = true := by decide +kernel
  have v18 : verify 17 3 228 36 36 = true := by decide +kernel
  have v19 := combine v11 v12 v13 v14 v15 v16 v17 v18
  have v20 : verify 17 4 132 68 4 = true := by decide +kernel
  have v21 : verify 17 4 196 68 4 = true := by decide +kernel
  have v22 : verify 17 4 132 4 68 = true := by decide +kernel
  have v23 : verify 17 4 196 4 68 = true := by decide +kernel
  have v24 : verify 17 4 132 68 68 = true := by decide +kernel
  have v25 : verify 17 4 196 68 68 = true := by decide +kernel
  have v26 := combine v10 v19 v20 v21 v22 v23 v24 v25
  have v27 : verify 17 4 4 132 4 = true := by decide +kernel
  have v28 : verify 17 3 68 132 4 = true := by decide +kernel
  have v29 : verify 17 3 100 132 4 = true := by decide +kernel
  have v30 : verify 17 3 68 164 4 = true := by decide +kernel
  have v31 : verify 17 3 100 164 4 = true := by decide +kernel
  have v32 : verify 17 3 68 132 36 = true := by decide +kernel
  have v33 : verify 17 3 100 132 36 = true := by decide +kernel
  have v34 : verify 17 3 68 164 36 = true := by decide +kernel
  have v35 : verify 17 3 100 164 36 = true := by decide +kernel
  have v36 := combine v28 v29 v30 v31 v32 v33 v34 v35
  have v37 : verify 17 4 4 196 4 = true := by decide +kernel
  have v38 : verify 17 3 68 196 4 = true := by decide +kernel
  have v39 : verify 17 3 100 196 4 = true := by decide +kernel
  have v40 : verify 17 3 68 228 4 = true := by decide +kernel
  have v41 : verify 17 3 100 228 4 = true := by decide +kernel
  have v42 : verify 17 3 68 196 36 = true := by decide +kernel
  have v43 : verify 17 3 100 196 36 = true := by decide +kernel
  have v44 : verify 17 3 68 228 36 = true := by decide +kernel
  have v45 : verify 17 3 100 228 36 = true := by decide +kernel
  have v46 := combine v38 v39 v40 v41 v42 v43 v44 v45
  have v47 : verify 17 4 4 132 68 = true := by decide +kernel
  have v48 : verify 17 4 68 132 68 = true := by decide +kernel
  have v49 : verify 17 4 4 196 68 = true := by decide +kernel
  have v50 : verify 17 4 68 196 68 = true := by decide +kernel
  have v51 := combine v27 v36 v37 v46 v47 v48 v49 v50
  have v52 : verify 17 4 132 132 4 = true := by decide +kernel
  have v53 : verify 17 4 196 132 4 = true := by decide +kernel
  have v54 : verify 17 4 132 196 4 = true := by decide +kernel
  have v55 : verify 17 4 196 196 4 = true := by decide +kernel
  have v56 : verify 17 4 132 132 68 = true := by decide +kernel
  have v57 : verify 17 4 196 132 68 = true := by decide +kernel
  have v58 : verify 17 4 132 196 68 = true := by decide +kernel
  have v59 : verify 17 4 196 196 68 = true := by decide +kernel
  have v60 := combine v52 v53 v54 v55 v56 v57 v58 v59
  have v61 : verify 17 4 4 4 132 = true := by decide +kernel
  have v62 : verify 17 4 68 4 132 = true := by decide +kernel
  have v63 : verify 17 3 4 68 132 = true := by decide +kernel
  have v64 : verify 17 3 36 68 132 = true := by decide +kernel
  have v65 : verify 17 3 4 100 132 = true := by decide +kernel
  have v66 : verify 17 3 36 100 132 = true := by decide +kernel
  have v67 : verify 17 3 4 68 164 = true := by decide +kernel
  have v68 : verify 17 3 36 68 164 = true := by decide +kernel
  have v69 : verify 17 3 4 100 164 = true := by decide +kernel
  have v70 : verify 17 3 36 100 164 = true := by decide +kernel
  have v71 := combine v63 v64 v65 v66 v67 v68 v69 v70
  have v72 : verify 17 4 68 68 132 = true := by decide +kernel
  have v73 : verify 17 4 4 4 196 = true := by decide +kernel
  have v74 : verify 17 4 68 4 196 = true := by decide +kernel
  have v75 : verify 17 4 4 68 196 = true := by decide +kernel
  have v76 : verify 17 4 68 68 196 = true := by decide +kernel
  have v77 := combine v61 v62 v71 v72 v73 v74 v75 v76
  have v78 : verify 17 3 132 4 132 = true := by decide +kernel
  have v79 : verify 17 3 164 4 132 = true := by decide +kernel
  have v80 : verify 17 3 132 36 132 = true := by decide +kernel
  have v81 : verify 17 3 164 36 132 = true := by decide +kernel
  have v82 : verify 17 3 132 4 164 = true := by decide +kernel
  have v83 : verify 17 3 164 4 164 = true := by decide +kernel
  have v84 : verify 17 3 132 36 164 = true := by decide +kernel
  have v85 : verify 17 3 164 36 164 = true := by decide +kernel
  have v86 := combine v78 v79 v80 v81 v82 v83 v84 v85
  have v87 : verify 17 4 196 4 132 = true := by decide +kernel
  have v88 : verify 17 4 132 68 132 = true := by decide +kernel
  have v89 : verify 17 4 196 68 132 = true := by decide +kernel
  have v90 : verify 17 4 132 4 196 = true := by decide +kernel
  have v91 : verify 17 4 196 4 196 = true := by decide +kernel
  have v92 : verify 17 4 132 68 196 = true := by decide +kernel
  have v93 : verify 17 4 196 68 196 = true := by decide +kernel
  have v94 := combine v86 v87 v88 v89 v90 v91 v92 v93
  have v95 : verify 17 5 4 132 132 = true := by decide +kernel
  have v96 : verify 17 5 132 132 132 = true := by decide +kernel
  have v97 := combine v9 v26 v51 v60 v77 v94 v95 v96
  have v98 : verify 17 3 260 4 4 = true := by decide +kernel
  have v99 : verify 17 3 292 4 4 = true := by decide +kernel
  have v100 : verify 17 3 260 36 4 = true := by decide +kernel
  have v101 : verify 17 3 292 36 4 = true := by decide +kernel
  have v102 : verify 17 3 260 4 36 = true := by decide +kernel
  have v103 : verify 17 3 292 4 36 = true := by decide +kernel
  have v104 : verify 17 3 260 36 36 = true := by decide +kernel
  have v105 : verify 17 3 292 36 36 = true := by decide +kernel
  have v106 := combine v98 v99 v100 v101 v102 v103 v104 v105
  have v107 : verify 17 4 324 4 4 = true := by decide +kernel
  have v108 : verify 17 3 260 68 4 = true := by decide +kernel
  have v109 : verify 17 3 292 68 4 = true := by decide +kernel
  have v110 : verify 17 3 260 100 4 = true := by decide +kernel
  have v111 : verify 17 3 292 100 4 = true := by decide +kernel
  have v112 : verify 17 3 260 68 36 = true := by decide +kernel
  have v113 : verify 17 3 292 68 36 = true := by decide +kernel
  have v114 : verify 17 3 260 100 36 = true := by decide +kernel
  have v115 : verify 17 3 292 100 36 = true := by decide +kernel
  have v116 := combine v108 v109 v110 v111 v112 v113 v114 v115
  have v117 : verify 17 3 324 68 4 = true := by decide +kernel
  have v118 : verify 17 3 356 68 4 = true := by decide +kernel
  have v119 : verify 17 3 324 100 4 = true := by decide +kernel
  have v120 : verify 17 3 356 100 4 = true := by decide +kernel
  have v121 : verify 17 3 324 68 36 = true := by decide +kernel
  have v122 : verify 17 3 356 68 36 = true := by decide +kernel
  have v123 : verify 17 3 324 100 36 = true := by decide +kernel
  have v124 : verify 17 3 356 100 36 = true := by decide +kernel
  have v125 := combine v117 v118 v119 v120 v121 v122 v123 v124
  have v126 : verify 17 4 260 4 68 = true := by decide +kernel
  have v127 : verify 17 4 324 4 68 = true := by decide +kernel
  have v128 : verify 17 4 260 68 68 = true := by decide +kernel
  have v129 : verify 17 4 324 68 68 = true := by decide +kernel
  have v130 := combine v106 v107 v116 v125 v126 v127 v128 v129
  have v131 : verify 17 4 388 4 4 = true := by decide +kernel
  have v132 : verify 17 4 452 4 4 = true := by decide +kernel
  have v133 : verify 17 4 388 68 4 = true := by decide +kernel
  have v134 : verify 17 4 452 68 4 = true := by decide +kernel
  have v135 : verify 17 4 388 4 68 = true := by decide +kernel
  have v136 : verify 17 4 452 4 68 = true := by decide +kernel
  have v137 : verify 17 4 388 68 68 = true := by decide +kernel
  have v138 : verify 17 4 452 68 68 = true := by decide +kernel
  have v139 := combine v131 v132 v133 v134 v135 v136 v137 v138
  have v140 : verify 17 5 260 132 4 = true := by decide +kernel
  have v141 : verify 17 5 388 132 4 = true := by decide +kernel
  have v142 : verify 17 5 260 4 132 = true := by decide +kernel
  have v143 : verify 17 5 388 4 132 = true := by decide +kernel
  have v144 : verify 17 5 260 132 132 = true := by decide +kernel
  have v145 : verify 17 5 388 132 132 = true := by decide +kernel
  have v146 := combine v130 v139 v140 v141 v142 v143 v144 v145
  have v147 : verify 17 4 4 260 4 = true := by decide +kernel
  have v148 : verify 17 4 68 260 4 = true := by decide +kernel
  have v149 : verify 17 4 4 324 4 = true := by decide +kernel
  have v150 : verify 17 4 68 324 4 = true := by decide +kernel
  have v151 : verify 17 4 4 260 68 = true := by decide +kernel
  have v152 : verify 17 4 68 260 68 = true := by decide +kernel
  have v153 : verify 17 4 4 324 68 = true := by decide +kernel
  have v154 : verify 17 4 68 324 68 = true := by decide +kernel
  have v155 := combine v147 v148 v149 v150 v151 v152 v153 v154
  have v156 : verify 17 5 132 260 4 = true := by decide +kernel
  have v157 : verify 17 5 4 388 4 = true := by decide +kernel
  have v158 : verify 17 5 132 388 4 = true := by decide +kernel
  have v159 : verify 17 5 4 260 132 = true := by decide +kernel
  have v160 : verify 17 5 132 260 132 = true := by decide +kernel
  have v161 : verify 17 5 4 388 132 = true := by decide +kernel
  have v162 : verify 17 5 132 388 132 = true := by decide +kernel
  have v163 := combine v155 v156 v157 v158 v159 v160 v161 v162
  have v164 : verify 17 6 260 260 4 = true := by decide +kernel
  have v165 : verify 17 6 4 4 260 = true := by decide +kernel
  have v166 : verify 17 6 260 4 260 = true := by decide +kernel
  have v167 : verify 17 6 4 260 260 = true := by decide +kernel
  have v168 : verify 17 6 260 260 260 = true := by decide +kernel
  have v169 := combine v97 v146 v163 v164 v165 v166 v167 v168
  have v170 : verify 17 7 516 4 4 = true := by decide +kernel
  have v171 : verify 17 7 4 516 4 = true := by decide +kernel
  have v172 : verify 17 7 516 516 4 = true := by decide +kernel
  have v173 : verify 17 7 4 4 516 = true := by decide +kernel
  have v174 : verify 17 7 516 4 516 = true := by decide +kernel
  have v175 : verify 17 7 4 516 516 = true := by decide +kernel
  have v176 : verify 17 7 516 516 516 = true := by decide +kernel
  have v177 := combine v169 v170 v171 v172 v173 v174 v175 v176
  exact v177

/- The Euler inequality at the lower endpoint leaves five choices. -/
lemma choices : ∀ p ∈ ({5,7} : Finset ℕ), ∀ q ∈ Icc (p+1) 31, q.Prime →
    4*(p-1)*(q-1)*63 < 3*p*q*64 →
    p=5 ∧ (q=7 ∨ q=11 ∨ q=13 ∨ q=17 ∨ q=19) := by decide +kernel

lemma restrict {p q r : ℕ} (hp : p ∈ ({5,7} : Finset ℕ))
    (hq : q ∈ Icc (p+1) 31) (hpq : q.Prime) (hr : 64 ≤ r)
    (bound : 4*(p-1)*(q-1)*(r-1) < 3*p*q*r) :
    p=5 ∧ (q=7 ∨ q=11 ∨ q=13 ∨ q=17 ∨ q=19) := by
  apply choices p hp q hq hpq
  have cmp : 63*r ≤ (r-1)*64 := by omega
  apply (Nat.mul_lt_mul_right (show 0 < r by omega)).mp
  linarith only [Nat.mul_le_mul_left (4*(p-1)*(q-1)) cmp,
    Nat.mul_lt_mul_of_pos_right bound (by decide : 0 < 64)]

lemma out {q k e f g r : ℕ} (h : Point q k e f g r)
    (hk : k ∈ Icc 4 1024) (he : e ∈ Icc 4 1024) (hf : f ∈ Icc 4 1024)
    (sk : k%4=0) (se : e%4=0) (sf : f%4=0)
    (pickQ : q=7 ∨ q=11 ∨ q=13 ∨ q=17 ∨ q=19) : False := by
  have C {u : ℕ} (hu : u ∈ Icc 4 1024) (su : u%4=0) : covers 4 (4*2^8) u := by
    obtain ⟨a,b⟩ := Finset.mem_Icc.mp hu
    exact ⟨a,b,rfl,su,by decide⟩
  have neg := catches h 8 4 4 4 (C hk sk) (C he se) (C hf sf)
  have check : verify q 8 4 4 4 = true := by
    rcases pickQ with rfl|rfl|rfl|rfl|rfl
    · exact done7
    · exact done11
    · exact done13
    · exact done17
    · exact done19
  exact Bool.noConfusion (check.symm.trans neg)

theorem excluded :
  ∀ p ∈ ({5,7} : Finset ℕ), ∀ q ∈ Icc (p+1) 31, q.Prime →
    ∀ k ∈ Icc 4 1024, ∀ e ∈ Icc 4 1024, ∀ f ∈ Icc 4 1024, ∀ g ∈ Icc 4 1024,
    (k%4=0 ∧ e%4=0 ∧ f%4=0 ∧ g%4=0) →
    let A := fun x u : ℕ => ∑ j ∈ range (u+1), x^j*(j+1)
    let B := fun x u : ℕ => ∑ j ∈ range (u+1), x^j
    let P := fun x u : ℕ => (u+1)*x^u
    let Q := fun x u t : ℕ => (u+1)*(if t ≤ x^u then (x-1)^2 else x^u)
    let X := A 3 k*A p e*A q f
    let Y := B 3 k*B p e*B q f
    let Z := P 3 k*P p e*P q f
    let T := (g+1)*(2*Z-X)-Y
    let r := (g*X+Y+T-1)/T
    0 < T → 64 ≤ r → r < 10^18 →
    4*(p-1)*(q-1)*(r-1) < 3*p*q*r →
    (∀ t : ℕ, t ≤ 3^k ∨ t ≤ p^e ∨ t ≤ q^f ∨ t ≤ r^g →
      t ≤ Q 3 k t*Q p e t*Q q f t*Q r g t) →
    r^(g-1) < 2*Z → (X+Y)%(r^4) ≠ (r*Y)%(r^4) := by
  intro p hp q hq pr k hk e he f hf g hg steps
  dsimp only
  intro ht hr high eu scale small hit
  obtain ⟨rfl,pickQ⟩ := restrict hp hq pr hr eu
  have q3 : 3 ≤ q := by have := (mem_Icc.mp hq).1; omega
  obtain ⟨a3,b3⟩ := sums (by decide : 3 ≤ 3) k
  obtain ⟨a5,b5⟩ := sums (by decide : 3 ≤ 5) e
  obtain ⟨aq,bq⟩ := sums q3 f
  simp only [← a3,← b3,← a5,← b5,← aq,← bq] at ht hr high scale small hit
  have h : Point q k e f g (lastBase (X q k e f) (Y q k e f) (Z q k e f) g) :=
    ⟨q3,(mem_Icc.mp hk).1,(mem_Icc.mp he).1,(mem_Icc.mp hf).1,(mem_Icc.mp hg).1,
      (mem_Icc.mp hg).2,steps.2.2.2,ht,rfl,hr,high,scale,small,hit⟩
  exact out h hk he hf steps.1 steps.2.1 steps.2.2.1 pickQ

end FourthModulus

theorem OMA.solution : OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  exact FourthModulus.excluded
