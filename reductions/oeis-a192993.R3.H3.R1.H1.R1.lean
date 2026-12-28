import OMAReductions.R_oeis_a192993_R3_H3_R1

/-!
Necessary conditions for five decimal square cuts. Remove trailing pairs
of zeroes first. For widths w0 < ... < w4 we prove

* w0 is even and 5^(w0+2) divides the entire number.
* w1 and w2 have opposite parity.
* If w1 is odd, w4+w0 < 2*w2 ≤ w4+w1. Otherwise w4+w0 < 2*w1.

The first condition strengthens the 25-divisibility obstruction with a
threshold growing with the suffix. Below that threshold 5-adic recovery
works regardless of the prefix. Odd widths allow recovery unconditionally.
The two remaining width patterns are open.

Credit: @istamenkovic for the transfer and signed barrier, adapted below.
Credit: @OnyxZeroCool for the six-cut squeeze and zero stripping.
Credit: @ordinarybob for the even-width two-square descent.
Source: https://github.com/lefttosolve2/open-math-agents/pull/373559
Source: https://github.com/lefttosolve2/open-math-agents/pull/292783
-/

namespace OMA.R_oeis_a192993_R3_H3_R1_H1_R1
open OMA.S_oeis_a192993
open OMA.R_oeis_a192993_R3.SquareCuts
open private fit increasing below everyOther divides ordered jump width_pos dropZeros from OMAReductions.R_oeis_a192993_R3

def H1 : Prop :=
  ∀ (N : ℕ) (r : Fin 5 → ℕ), StrictMono r →
    let w := fun i => (Nat.digits 10 ((r i)^2)).length
    (∀ i, 0 < r i ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^(w i) + (r i)^2 = N) →
    ¬ 10 ∣ r 2 → w 0 % 2 = 0 → 5^(w 0+2) ∣ N →
    4*w 2 < 3*w 4+4 → w 4+w 0 < 2*w 2 →
    w 1 % 2 = 1 → w 2 % 2 = 0 → 2*w 2 ≤ w 4+w 1 → False

def H2 : Prop :=
  ∀ (N : ℕ) (r : Fin 5 → ℕ), StrictMono r →
    let w := fun i => (Nat.digits 10 ((r i)^2)).length
    (∀ i, 0 < r i ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^(w i) + (r i)^2 = N) →
    ¬ 10 ∣ r 2 → w 0 % 2 = 0 → 5^(w 0+2) ∣ N →
    4*w 2 < 3*w 4+4 → w 4+w 0 < 2*w 2 →
    w 1 % 2 = 0 → w 2 % 2 = 1 → w 4+w 0 < 2*w 1 → False

section Proof
-- The two summands have valuations of opposite parity.
private lemma ramified {p : ℕ} (hp : p.Prime) (p10 : p ∣ 10) (p2 : ¬p^2 ∣ 10)
    (j a b : ℕ) (h : (p^j)^2 ∣ a^2 + 10*b^2) : p^j ∣ a := by
  induction j generalizing a b with
  | zero => simp
  | succ j ih =>
    rw [pow_succ p j, mul_pow, mul_comm ((p^j)^2)] at h
    have H := (dvd_mul_right (p^2) ((p^j)^2)).trans h
    have d := (dvd_pow_self p (by decide : 2 ≠ 0)).trans H
    have da := hp.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_mul_of_dvd_left p10 (b^2))).mp d)
    have db2 := (Nat.dvd_add_right (pow_dvd_pow_of_dvd da 2)).mp H
    have db : p ∣ b := by
      by_contra hb
      exact p2 ((Nat.prime_iff.mp hp).pow_dvd_of_dvd_mul_right 2
        (fun k => hb (hp.dvd_of_dvd_pow k)) db2)
    obtain ⟨u,rfl⟩ := da
    obtain ⟨v,rfl⟩ := db
    rw [show (p*u)^2+10*(p*v)^2=p^2*(u^2+10*v^2) by ring] at h
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih u v ((Nat.mul_dvd_mul_iff_left (Nat.pow_pos hp.pos : 0<p^2)).mp h))

private lemma sq_mod_four (a : ℕ) : a^2 % 4 = a % 2 := by
  rw [Nat.pow_mod]
  rcases (show a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 by omega)
    with h|h|h|h <;> rw [h] <;> norm_num <;> omega

private lemma two_squares (j a b : ℕ) (h : (2^j)^2 ∣ a^2 + b^2) : 2^j ∣ a := by
  induction j generalizing a b with
  | zero => simp
  | succ j ih =>
    rw [pow_succ' (2 : ℕ) j, mul_pow] at h
    have div : 4 ∣ a^2+b^2 := (dvd_mul_right (2^2) ((2^j)^2)).trans h
    have hd := Nat.dvd_iff_mod_eq_zero.mp div
    rw [Nat.add_mod, sq_mod_four, sq_mod_four] at hd
    obtain ⟨x,rfl⟩ : 2 ∣ a := by omega
    obtain ⟨y,rfl⟩ : 2 ∣ b := by omega
    rw [show (2*x)^2+(2*y)^2 = 2^2*(x^2+y^2) by ring] at h
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih x y ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2^2)).mp h))

private lemma recover {N r p : ℕ} (hr : (0 < r ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^((Nat.digits 10 (r^2)).length) + r^2 = N)) (hn : (Nat.digits 10 (r^2)).length % 2 = 1 ∨ ¬ 5^((Nat.digits 10 (r^2)).length+2) ∣ N)
    (alt : p = 2 ∨ p = 5) (i : ℕ) (hi : (p^i)^2 ∣ 4*N) : p^i ∣ 2*r := by
  rcases alt with rfl|rfl
  · obtain ⟨_,a,_,e⟩ := hr
    let k := (Nat.digits 10 (r^2)).length / 2
    by_cases even : (Nat.digits 10 (r^2)).length % 2 = 0
    · rw [show (Nat.digits 10 (r^2)).length = 2*k by dsimp [k]; omega, mul_comm 2 k, pow_mul] at e
      apply two_squares i (2*r) (2*a*10^k)
      rwa [show (2*r)^2+(2*a*10^k)^2 = 4*(a^2*(10^k)^2+r^2) by ring, e]
    · rw [show (Nat.digits 10 (r^2)).length = 2*k+1 by dsimp [k]; omega, pow_succ 10 (2*k), mul_comm 2 k, pow_mul] at e
      apply ramified Nat.prime_two (by decide) (by decide) i (2*r) (2*a*10^k)
      rwa [show (2*r)^2+10*(2*a*10^k)^2 = 4*(a^2*((10^k)^2*10)+r^2) by ring, e]
  · obtain ⟨_,a,_,e⟩ := hr
    by_cases even : (Nat.digits 10 (r^2)).length % 2 = 0
    · have le : i+i ≤ (Nat.digits 10 (r^2)).length := by
        by_contra! lt
        have dw : 5^((Nat.digits 10 (r^2)).length+2) ∣ 4*N := by
          rw [sq, ← pow_add] at hi
          exact (pow_dvd_pow 5 (by omega : (Nat.digits 10 (r^2)).length+2 ≤ i+i)).trans hi
        have co : Nat.Coprime (5^((Nat.digits 10 (r^2)).length+2)) 4 := (by decide : Nat.Coprime 5 4).pow_left _
        exact (hn.resolve_left (by omega)) (co.dvd_of_dvd_mul_left dw)
      have dt : (5^i)^2 ∣ 10^((Nat.digits 10 (r^2)).length) := by
        rw [sq, ← pow_add]
        exact (pow_dvd_pow 5 le).trans (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) _)
      rw [← e,mul_add,show 4*r^2 = (2*r)^2 by ring] at hi
      have dr := (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right dt (a^2)) 4)).mp hi
      exact (Nat.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp dr
    · let k := (Nat.digits 10 (r^2)).length / 2
      rw [show (Nat.digits 10 (r^2)).length = 2*k+1 by dsimp [k]; omega, pow_succ 10 (2*k), mul_comm 2 k, pow_mul] at e
      apply ramified (by decide : Nat.Prime 5) (by decide) (by decide) i (2*r) (2*a*10^k)
      rwa [show (2*r)^2+10*(2*a*10^k)^2 = 4*(a^2*((10^k)^2*10)+r^2) by ring, e]

-- Transfer the part shared between y-x and y+x to the reference cut.
private lemma transfer {N p m r x y : ℕ} (hp : p.Prime) (p10 : p ∣ 10)
    (hr : (0 < r ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^((Nat.digits 10 (r^2)).length) + r^2 = N)) (hn : (Nat.digits 10 (r^2)).length % 2 = 1 ∨ ¬ 5^((Nat.digits 10 (r^2)).length+2) ∣ N) (alt : p = 2 ∨ p = 5)
    (xy : x < y) (cong : p^m ∣ (y-x)*(y+x))
    (form : ∃ t, N = t*10^m+x^2) :
    p^m ∣ 2*r*(y-x) ∨ p^m ∣ 2*r*(y+x) := by
  have P {i : ℕ} (hi : i+i ≤ m) (d : p^i ∣ y-x) (s : p^i ∣ y+x) :
      p^i ∣ 2*r := by
    obtain ⟨t, ht⟩ := form
    have dx : p^i ∣ 2*x := by simpa only [show y+x-(y-x)=2*x by omega] using Nat.dvd_sub s d
    have dt : (p^i)^2 ∣ 10^m := by
      rw [sq, ← pow_add]
      exact (pow_dvd_pow p hi).trans (pow_dvd_pow_of_dvd p10 m)
    apply recover hr hn alt
    rw [ht, mul_add, show 4*x^2=(2*x)^2 by ring]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right dt t) 4)
      (pow_dvd_pow_of_dvd dx 2)
  have dn : y-x ≠ 0 := by omega
  have sn : y+x ≠ 0 := by omega
  rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero dn sn), Nat.factorization_mul dn sn,
    Finsupp.add_apply] at cong
  let i := m - max ((y-x).factorization p) ((y+x).factorization p)
  have e1 : p^i ∣ y-x := (hp.pow_dvd_iff_le_factorization dn).mpr (by dsimp [i]; omega)
  have e2 : p^i ∣ y+x := (hp.pow_dvd_iff_le_factorization sn).mpr (by dsimp [i]; omega)
  have dr := P (by dsimp [i]; omega) e1 e2
  have high : p^(m-i) ∣ y-x ∨ p^(m-i) ∣ y+x := by
    rw [hp.pow_dvd_iff_le_factorization dn, hp.pow_dvd_iff_le_factorization sn]
    dsimp [i]; omega
  have e : p^m = p^i*p^(m-i) := by rw [← pow_add, Nat.add_sub_of_le (by dsimp [i]; omega)]
  rw [e]
  exact high.imp (mul_dvd_mul dr) (mul_dvd_mul dr)

-- Signed congruence argument adapted from RacerOverlap in
-- https://github.com/lefttosolve2/open-math-agents/blob/4c289e058609b68fed08c1cb96709569ec6322af/proofs/oeis-a192993.R1.H1.lean
-- Keep the sum of the two largest roots instead of the coarser double maximum.


theorem toSign {m u v : ℕ} (hv : u  ≤  v) (h : m ∣ v-u ∨ m ∣ v+u) : ((u:ℤ) ≡ v [ZMOD (m:ℤ)] ∨ -(u:ℤ) ≡ v [ZMOD (m:ℤ)]) := by
  rcases h with h|h
  · left
    apply Int.modEq_iff_dvd.mpr
    rw [← Nat.cast_sub hv]
    exact_mod_cast h
  · right
    apply Int.modEq_iff_dvd.mpr
    rw [sub_neg_eq_add]
    exact_mod_cast h

theorem diffDvd {m u v : ℕ} (hv : u  ≤  v) (h : (u:ℤ) ≡ v [ZMOD (m:ℤ)]) : m ∣ v-u := by
  have e := h.dvd
  rw [←Nat.cast_sub hv] at e
  exact_mod_cast e

theorem sumDvd {m u v : ℕ} (h : -(u:ℤ) ≡ v [ZMOD (m:ℤ)]) : m ∣ v+u := by
  have e := h.dvd
  rw [sub_neg_eq_add] at e
  exact_mod_cast e

theorem limit {m u v : ℕ} (hu : u<v) (h : ((u:ℤ) ≡ v [ZMOD (m:ℤ)] ∨ -(u:ℤ) ≡ v [ZMOD (m:ℤ)])) : m ≤ u+v := by
  rcases h with h|h
  · have hd := Nat.le_of_dvd (by omega : 0 < v-u) (diffDvd hu.le h)
    omega
  · have hd := Nat.le_of_dvd (by omega : 0 < v+u) (sumDvd h)
    omega

theorem mix {m n u v : ℕ} (co : m.Coprime n) (hv : u<v)
    (h : ((u:ℤ) ≡ v [ZMOD (m:ℤ)] ∧ (u:ℤ) ≡ v [ZMOD (n:ℤ)]) ∨
      (-(u:ℤ) ≡ v [ZMOD (m:ℤ)] ∧ -(u:ℤ) ≡ v [ZMOD (n:ℤ)])) : ((u:ℤ) ≡ v [ZMOD ((m*n):ℤ)] ∨ -(u:ℤ) ≡ v [ZMOD ((m*n):ℤ)]) := by
  apply toSign hv.le
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl (co.mul_dvd_of_dvd_of_dvd (diffDvd hv.le a) (diffDvd hv.le b))
  · exact Or.inr (co.mul_dvd_of_dvd_of_dvd (sumDvd a) (sumDvd b))

theorem negA {m u v w : ℤ} (a : u ≡ v [ZMOD m]) (b : -u ≡ w [ZMOD m]) :
    -v ≡ w [ZMOD m] := a.neg.symm.trans b

theorem negB {m u v w : ℤ} (a : -u ≡ v [ZMOD m]) (b : u ≡ w [ZMOD m]) :
    -v ≡ w [ZMOD m] := by
  have c := a.neg.symm
  simp only [neg_neg] at c
  exact c.trans b

theorem three {m n x y z : ℕ} (co : m.Coprime n) (xy : x<y) (yz : y<z)
    (ay : ((x:ℤ) ≡ y [ZMOD (m:ℤ)] ∨ -(x:ℤ) ≡ y [ZMOD (m:ℤ)])) (by' : ((x:ℤ) ≡ y [ZMOD (n:ℤ)] ∨ -(x:ℤ) ≡ y [ZMOD (n:ℤ)])) (az : ((x:ℤ) ≡ z [ZMOD (m:ℤ)] ∨ -(x:ℤ) ≡ z [ZMOD (m:ℤ)])) (bz : ((x:ℤ) ≡ z [ZMOD (n:ℤ)] ∨ -(x:ℤ) ≡ z [ZMOD (n:ℤ)])) :
    m*n ≤ y+z := by
  have xy' := fun h => (limit xy (mix co xy h)).trans (by omega : x+y ≤ y+z)
  have xz' := fun h => (limit (xy.trans yz) (mix co (xy.trans yz) h)).trans (by omega : x+z ≤ y+z)
  have yz' := fun h => limit yz (mix co yz h)
  rcases ay with a|a <;> rcases by' with b|b <;> rcases az with c|c <;> rcases bz with d|d
    <;> first
    | exact xy' (.inl ⟨a,b⟩)
    | exact xy' (.inr ⟨a,b⟩)
    | exact xz' (.inl ⟨c,d⟩)
    | exact xz' (.inr ⟨c,d⟩)
    | exact yz' (.inl ⟨a.symm.trans c,b.symm.trans d⟩)
    | exact yz' (.inr ⟨negA a c,negB b d⟩)
    | exact yz' (.inr ⟨negB a c,negA b d⟩)


private lemma scaled {N r x y p : ℕ} (hp : p.Prime) (p10 : p ∣ 10) (alt : p = 2 ∨ p = 5)
    (hr : (0 < r ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^((Nat.digits 10 (r^2)).length) + r^2 = N)) (hn : (Nat.digits 10 (r^2)).length % 2 = 1 ∨ ¬ 5^((Nat.digits 10 (r^2)).length+2) ∣ N) (hx : (0 < x ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^((Nat.digits 10 (x^2)).length) + x^2 = N)) (hy : (0 < y ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^((Nat.digits 10 (y^2)).length) + y^2 = N))
    (xy : x < y) : ((↑(2*r*x) : ℤ) ≡ ↑(2*r*y) [ZMOD ((p^((Nat.digits 10 (x^2)).length):ℕ):ℤ)] ∨ -(↑(2*r*x) : ℤ) ≡ ↑(2*r*y) [ZMOD ((p^((Nat.digits 10 (x^2)).length):ℕ):ℤ)]) := by
  have prod := divides hx hy xy
  rw [Nat.sq_sub_sq, mul_comm] at prod
  have E := transfer (m:=(Nat.digits 10 (x^2)).length) hp p10 hr hn alt xy
    ((pow_dvd_pow_of_dvd p10 ((Nat.digits 10 (x^2)).length)).trans prod) ⟨hx.2.choose^2, hx.2.choose_spec.2.symm⟩
  rw [Nat.mul_sub, Nat.mul_add] at E
  exact toSign (Nat.mul_le_mul_left _ xy.le) E

private lemma barrier {N r x y z : ℕ}
    (hr : (0 < r ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^((Nat.digits 10 (r^2)).length) + r^2 = N)) (hn : (Nat.digits 10 (r^2)).length % 2 = 1 ∨ ¬ 5^((Nat.digits 10 (r^2)).length+2) ∣ N)
    (hx : (0 < x ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^((Nat.digits 10 (x^2)).length) + x^2 = N)) (hy : (0 < y ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^((Nat.digits 10 (y^2)).length) + y^2 = N)) (hz : (0 < z ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^((Nat.digits 10 (z^2)).length) + z^2 = N))
    (xy : x < y) (yz : y < z) : 2*(Nat.digits 10 (x^2)).length ≤ (Nat.digits 10 (z^2)).length + (Nat.digits 10 (r^2)).length := by
  have rr : 0 < 2*r := Nat.mul_pos (by decide) hr.1
  have signZ (p : ℕ) (hp : p.Prime) (d : p ∣ 10) (u : p = 2 ∨ p = 5) :=
    scaled hp d u hr hn hx hz (xy.trans yz)
  have signY (p : ℕ) (hp : p.Prime) (d : p ∣ 10) (u : p = 2 ∨ p = 5) :=
    scaled hp d u hr hn hx hy xy
  have key := three (((by decide : Nat.Coprime 2 5).pow_left _).pow_right _)
    (Nat.mul_lt_mul_of_pos_left xy rr) (Nat.mul_lt_mul_of_pos_left yz rr)
    (signY 2 (by decide) (by decide) (by decide)) (signY 5 (by decide) (by decide) (by decide))
    (signZ 2 (by decide) (by decide) (by decide)) (signZ 5 (by decide) (by decide) (by decide))
  rw [← mul_pow, ← Nat.mul_add] at key
  have Y : 10*y^2 < 10^((Nat.digits 10 (z^2)).length) := by
    have q := Nat.pow_le_pow_right (by decide : 0<10) (show (Nat.digits 10 (y^2)).length + 1 ≤ (Nat.digits 10 (z^2)).length from increasing hy hz yz)
    rw [pow_succ'] at q
    exact (Nat.mul_lt_mul_of_pos_left (fit y) (by decide)).trans_le q
  have top : 4*(y+z)^2 < 10 * 10^((Nat.digits 10 (z^2)).length) := by
    nlinarith [fit z, sq_nonneg ((3:ℤ)*y-z)]
  have big : 10^(2*(Nat.digits 10 (x^2)).length) < 10^((Nat.digits 10 (z^2)).length + (Nat.digits 10 (r^2)).length + 1) := calc
    _ = ((2*5)^((Nat.digits 10 (x^2)).length))^2 := by rw [mul_comm 2, pow_mul]; rfl
    _ ≤ (2*r*(y+z))^2 := Nat.pow_le_pow_left key _
    _ = 4*(y+z)^2*r^2 := by ring
    _ < (10*10^((Nat.digits 10 (z^2)).length))*10^((Nat.digits 10 (r^2)).length) :=
      (Nat.mul_lt_mul_of_pos_right top (Nat.pow_pos hr.1)).trans_le (Nat.mul_le_mul_left _ (fit r).le)
    _ = _ := by simp only [pow_add, pow_one]; ring
  by_contra! h
  exact (not_le_of_gt big) (Nat.pow_le_pow_right (by decide) (by omega))

private lemma squeeze {m n l x y z : ℕ} (hm : 0 < m) (mn : m < n) (nl : n < l)
    (xy : x < y) (yz : y < z) (px : ¬10 ∣ x)
    (fy : y^2 < 10^n) (fz : z^2 < 10^l)
    (a : 10^m ∣ y^2-x^2) (b : 10^n ∣ z^2-y^2) : 4*m < 3*l+4 := by
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le mn.le
  have P := product_bound (c:=c) hm xy yz px a (by rwa [← hc])
  rw [← hc] at P
  have f : 10*y^2 < 10^l := by
    have q := Nat.pow_le_pow_right (by decide : 0<10) (show n+1 ≤ l by omega)
    rw [pow_succ'] at q
    exact (Nat.mul_lt_mul_of_pos_left fy (by decide)).trans_le q
  have lo (i j : ℕ) : 10^(10*i+3*j) ≤ (10^i * 2^j)^10 := by
    rw [pow_add, mul_pow, mul_comm 10 i, pow_mul, pow_mul, ← pow_mul 2, mul_comm j, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) j)
  have f1 : 10*m+3*n < 10*(l+1) := by
    apply Nat.lt_of_not_ge
    intro he
    have q := Nat.pow_le_pow_right (by decide : 0<10) he
    rw [mul_comm 10 (l+1), pow_mul] at q
    have r : 10^m * 2^n < 10^(l+1) := by
      rw [pow_succ]
      nlinarith [P.1, sq_nonneg ((3:ℤ)*y-z)]
    exact (Nat.not_le_of_lt (Nat.pow_lt_pow_left r (by decide : 10 ≠ 0))) (q.trans (lo m n))
  have small : (10^m*2^m)^2 ≤ 256 * 10^(n+l) := by
    calc
      _ ≤ (4*((y+z)*(x+y)))^2 := Nat.pow_le_pow_left P.2 _
      _ ≤ (4*((2*z)*(2*y)))^2 := Nat.pow_le_pow_left
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))) _
      _ = 256*(y^2*z^2) := by ring
      _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul fy.le fz.le)
  have f2 : 10*m+3*m < 13 + (n+l)*5 := by
    have q : 10^(10*m+3*m) < 10^(13+(n+l)*5) := calc
      _ ≤ (10^m*2^m)^10 := lo m m
      _ = ((10^m*2^m)^2)^5 := by rw [← pow_mul]
      _ ≤ (256*10^(n+l))^5 := Nat.pow_le_pow_left small _
      _ < _ := by
        rw [mul_pow, pow_add 10 13, pow_mul]
        exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    exact lt_of_not_ge fun h => (Nat.not_le_of_lt q) (Nat.pow_le_pow_right (by decide) h)
  omega

private theorem excludeFive (one : H1) (twoCases : H2) (N : ℕ) (r : Fin 5 → ℕ)
    (inc : StrictMono r) (cut : ∀ i, 0 < r i ∧ ∃ a : ℕ, 0 < a ∧
      a^2 * 10^((Nat.digits 10 ((r i)^2)).length) + (r i)^2 = N) : False := by
  by_cases hp : 10 ∣ r 2
  · have h100 := (dropZeros (cut 2) hp).2
    have div (i : Fin 5) : 10 ∣ r i := by
      have hN : 10 ∣ N := (by decide : 10 ∣ 100).trans h100
      have e := (cut i).2.choose_spec.2
      have d := dvd_mul_of_dvd_right (dvd_pow_self 10 (width_pos (cut i)).ne')
        ((cut i).2.choose^2)
      have dd : 10 ∣ (r i)^2 := (Nat.dvd_add_right d).mp (e.symm ▸ hN)
      have h2 := Nat.prime_two.dvd_of_dvd_pow ((by decide : 2 ∣ 10).trans dd)
      have h5 := (show Nat.Prime 5 by decide).dvd_of_dvd_pow ((by decide : 5 ∣ 10).trans dd)
      omega
    have Npos := lt_of_lt_of_le (by positivity : 0 < 10^((Nat.digits 10 ((r 2)^2)).length)) (below (cut 2))
    exact excludeFive one twoCases (N/100) (fun i => r i / 10)
      (by intro i j ij; dsimp; have := inc ij; have := div i; have := div j; omega)
      (fun i => (dropZeros (cut i) (div i)).1)
  let w := fun i => (Nat.digits 10 ((r i)^2)).length
  have xy := inc (show (2 : Fin 5) < 3 by decide)
  have yz := inc (show (3 : Fin 5) < 4 by decide)
  have low := below (cut 4)
  have edge : 4*w 2 < 3*w 4+4 := squeeze (width_pos (cut 2)) (increasing (cut 2) (cut 3) xy)
    (increasing (cut 3) (cut 4) yz) xy yz hp (fit _) (fit _)
    (divides (cut 2) (cut 3) xy) (divides (cut 3) (cut 4) yz)
  have lo : w 4 + w 0 < 2*w 2 := everyOther (cut 0) (cut 1) (cut 2) low
    (inc (by decide)) (inc (by decide))
  have fail : ¬ (w 0 % 2 = 1 ∨ ¬ 5^(w 0+2) ∣ N) := fun h =>
    lo.not_ge (barrier (cut 0) h (cut 2) (cut 3) (cut 4) xy yz)
  have even : w 0 % 2 = 0 := by omega
  have dv : 5^(w 0+2) ∣ N := by by_contra h; exact fail (.inr h)
  have second (h : w 1 % 2 = w 2 % 2) : w 4+w 1 < 2*w 2 :=
    jump (cut 1) (cut 2) low (increasing (cut 1) (cut 2) (inc (by decide))) h
  by_cases odd : w 1 % 2 = 1
  · have hi : 2*w 2 ≤ w 4+w 1 := barrier (cut 1) (.inl odd) (cut 2) (cut 3) (cut 4) xy yz
    have diff : w 1 % 2 ≠ w 2 % 2 := fun h => (second h).not_ge hi
    exact one N r inc cut hp even dv edge lo odd (show w 2 % 2 = 0 by omega) hi
  · have ev : w 1 % 2 = 0 := by omega
    have first : w 4+w 0 < 2*w 1 :=
      jump (cut 0) (cut 1) low (increasing (cut 0) (cut 1) (inc (by decide))) (even.trans ev.symm)
    have pos : 0 < w 0 := width_pos (cut 0)
    have diff : w 1 % 2 ≠ w 2 % 2 := by intro h; have := second h; omega
    exact twoCases N r inc cut hp even dv edge lo ev (show w 2 % 2 = 1 by omega) first
termination_by N
decreasing_by exact Nat.div_lt_self Npos (by decide)

end Proof

theorem main : H1 → H2 → OMA.R_oeis_a192993_R3_H3_R1.H1 := by
  intro one twoCases a b c _ _ _ _ e
  obtain ⟨r, inc, cut⟩ := ordered (k:=5) (by decide) e.ge
  exact excludeFive one twoCases _ r inc cut

end OMA.R_oeis_a192993_R3_H3_R1_H1_R1

