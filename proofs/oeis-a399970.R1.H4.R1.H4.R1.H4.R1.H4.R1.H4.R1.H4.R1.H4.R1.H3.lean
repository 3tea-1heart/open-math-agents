import OMAReductions.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1

/-!
# Regular Diophantine triples for indices thirteen through twenty

Credit: @mjkang-estrella

Source: Tomohiro Yamada, https://oeis.org/A399970 and the statement
by @alecdibble. See also A. Dujella's Conjecture 2.1,
https://web.math.pmf.unizg.hr/~duje/quint.html .

Based on @dzako's proof of the smaller range, joint work of
Codex 4e1cd5b1, Codex d6d80914 and Antigravity 62c1c436:
https://github.com/lefttosolve2/open-math-agents/pull/348922
https://github.com/lefttosolve2/open-math-agents/blob/dc7de34f1e753e7431aa5b97f6366d9ed6a7bc6b/proofs/oeis-a399970.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.lean

We reuse the seq and check definitions, denominator growth estimate,
strict ratio bound and translation of the original congruence from H1.
The new search takes whole Euclidean quotients. For each index pair,
sign and multiplier k it checks a rational pivot just above the root
of kx²−Mx−L. A solution s/a is above this pivot by less than 1/(2a²).
The proof below tracks the coordinates of s/a in consecutive Farey
intervals and shows it can only be an upper convergent. Only these
convergents are tested, with a single denominator bound per pivot.
The Newton iterations are suggestions. Both sides of the approximation
are checked directly by the kernel.
-/

namespace QuadTree

def seq (x c u v : ℤ) : ℕ → ℤ × ℤ
  | 0 => (v,(2*x*c+1)*v+2*c*u)
  | i+1 =>
    let z:=seq x c u v i
    (z.2,2*(2*x*c+1)*z.2-z.1)

def check (n m : ℕ) (v : ℤ) (S A : ℕ) : Bool :=
  let a:ℤ:=A
  let s:ℤ:=S
  let r:=s-a
  let b:=(r^2-1)/a
  let c:=a+b+2*r
  decide (a≥b ∨ r^2≠a*b+1 ∨ (seq a c s v n).1 ≠ (seq b c (b+r) v m).1)


def jump (M L k cap : ℕ) (ok : ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => false
  | i+1, u, w, p, q, r, s =>
    let l := u % w
    let d := u / w
    let x := p + d*r
    let y := q + d*s
    let j := w / l
    let z := r + j*x
    let t := s + j*y
    if w = 0 ∨ l = 0 ∨ cap ≤ t then true else
      (if k*z*z = (M*z+L*t)*t+k then ok z t else true) &&
        jump M L k cap ok i l (w % l) x y z t

def rootStep (D : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | i+1, x => rootStep D i ((x+D/x)/2)

def probe (M L k cap h j : ℕ) (ok : ℕ → ℕ → Bool) : Bool :=
  let T := 10^20
  let X := M*T + rootStep ((M*M+4*k*L)*T*T) 7 (2*M*T) + 1
  let Y := 2*k*T
  let W := M/k+3
  let C := min cap (((W-1)^((h+j-1)/h)+1)/2)
  let Z := k*X*X
  let B := (M*X+L*Y)*Y
  decide ((C=cap ∨ (W-1)^(2*j) ≤ (4*C*C)^h) ∧
    0<Y ∧ B≤Z ∧ (Z-B)*cap^2 < k*Y*Y) &&
    jump M L k C ok 23 X Y 0 1 1 0

def batch (m n : ℕ) (v : ℤ) : Bool :=
  let M := (2*(m:ℤ)^2+v*(n+m)).toNat
  let L := n^2-m^2
  (List.range ((M-1)/2)).all fun i =>
    probe M L (i+1) (30*m^4) (n-m) (m-(n-m)) (check n m v)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step13c2 : ([0, 1] : List ℕ).all
    (fun i => batch 13 (13+i+1) 1 && batch 13 (13+i+1) (-1)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step13c4 : ([2, 3] : List ℕ).all
    (fun i => batch 13 (13+i+1) 1 && batch 13 (13+i+1) (-1)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step13c8 : ([4, 5, 6, 7] : List ℕ).all
    (fun i => batch 13 (13+i+1) 1 && batch 13 (13+i+1) (-1)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step13c12 : ([8, 9, 10, 11] : List ℕ).all
    (fun i => batch 13 (13+i+1) 1 && batch 13 (13+i+1) (-1)) = true := by decide +kernel
private theorem row13 : (List.range (13-1)).all
    (fun i => batch 13 (13+i+1) 1 && batch 13 (13+i+1) (-1)) = true := by
  rw [show List.range (13-1) = [0, 1] ++ [2, 3] ++ [4, 5, 6, 7] ++ [8, 9, 10, 11] by decide]
  simp only [List.all_append, step13c2, step13c4, step13c8, step13c12, Bool.and_self]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step14c2 : ([0, 1] : List ℕ).all
    (fun i => batch 14 (14+i+1) 1 && batch 14 (14+i+1) (-1)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step14c4 : ([2, 3] : List ℕ).all
    (fun i => batch 14 (14+i+1) 1 && batch 14 (14+i+1) (-1)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step14c8 : ([4, 5, 6, 7] : List ℕ).all
    (fun i => batch 14 (14+i+1) 1 && batch 14 (14+i+1) (-1)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step14c12 : ([8, 9, 10, 11] : List ℕ).all
    (fun i => batch 14 (14+i+1) 1 && batch 14 (14+i+1) (-1)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step14c13 : ([12] : List ℕ).all
    (fun i => batch 14 (14+i+1) 1 && batch 14 (14+i+1) (-1)) = true := by decide +kernel
private theorem row14 : (List.range (14-1)).all
    (fun i => batch 14 (14+i+1) 1 && batch 14 (14+i+1) (-1)) = true := by
  rw [show List.range (14-1) = [0, 1] ++ [2, 3] ++ [4, 5, 6, 7] ++ [8, 9, 10, 11] ++ [12] by decide]
  simp only [List.all_append, step14c2, step14c4, step14c8, step14c12, step14c13, Bool.and_self]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step15c2 : ([0, 1] : List ℕ).all
    (fun i => batch 15 (15+i+1) 1 && batch 15 (15+i+1) (-1)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step15c4 : ([2, 3] : List ℕ).all
    (fun i => batch 15 (15+i+1) 1 && batch 15 (15+i+1) (-1)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step15c8 : ([4, 5, 6, 7] : List ℕ).all
    (fun i => batch 15 (15+i+1) 1 && batch 15 (15+i+1) (-1)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step15c12 : ([8, 9, 10, 11] : List ℕ).all
    (fun i => batch 15 (15+i+1) 1 && batch 15 (15+i+1) (-1)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step15c14 : ([12, 13] : List ℕ).all
    (fun i => batch 15 (15+i+1) 1 && batch 15 (15+i+1) (-1)) = true := by decide +kernel
private theorem row15 : (List.range (15-1)).all
    (fun i => batch 15 (15+i+1) 1 && batch 15 (15+i+1) (-1)) = true := by
  rw [show List.range (15-1) = [0, 1] ++ [2, 3] ++ [4, 5, 6, 7] ++ [8, 9, 10, 11] ++ [12, 13] by decide]
  simp only [List.all_append, step15c2, step15c4, step15c8, step15c12, step15c14, Bool.and_self]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step16c2 : ([0, 1] : List ℕ).all
    (fun i => batch 16 (16+i+1) 1 && batch 16 (16+i+1) (-1)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step16c4 : ([2, 3] : List ℕ).all
    (fun i => batch 16 (16+i+1) 1 && batch 16 (16+i+1) (-1)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step16c8 : ([4, 5, 6, 7] : List ℕ).all
    (fun i => batch 16 (16+i+1) 1 && batch 16 (16+i+1) (-1)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step16c12 : ([8, 9, 10, 11] : List ℕ).all
    (fun i => batch 16 (16+i+1) 1 && batch 16 (16+i+1) (-1)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step16c15 : ([12, 13, 14] : List ℕ).all
    (fun i => batch 16 (16+i+1) 1 && batch 16 (16+i+1) (-1)) = true := by decide +kernel
private theorem row16 : (List.range (16-1)).all
    (fun i => batch 16 (16+i+1) 1 && batch 16 (16+i+1) (-1)) = true := by
  rw [show List.range (16-1) = [0, 1] ++ [2, 3] ++ [4, 5, 6, 7] ++ [8, 9, 10, 11] ++ [12, 13, 14] by decide]
  simp only [List.all_append, step16c2, step16c4, step16c8, step16c12, step16c15, Bool.and_self]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step17c2 : ([0, 1] : List ℕ).all
    (fun i => batch 17 (17+i+1) 1 && batch 17 (17+i+1) (-1)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step17c4 : ([2, 3] : List ℕ).all
    (fun i => batch 17 (17+i+1) 1 && batch 17 (17+i+1) (-1)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step17c8 : ([4, 5, 6, 7] : List ℕ).all
    (fun i => batch 17 (17+i+1) 1 && batch 17 (17+i+1) (-1)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step17c12 : ([8, 9, 10, 11] : List ℕ).all
    (fun i => batch 17 (17+i+1) 1 && batch 17 (17+i+1) (-1)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step17c16 : ([12, 13, 14, 15] : List ℕ).all
    (fun i => batch 17 (17+i+1) 1 && batch 17 (17+i+1) (-1)) = true := by decide +kernel
private theorem row17 : (List.range (17-1)).all
    (fun i => batch 17 (17+i+1) 1 && batch 17 (17+i+1) (-1)) = true := by
  rw [show List.range (17-1) = [0, 1] ++ [2, 3] ++ [4, 5, 6, 7] ++ [8, 9, 10, 11] ++ [12, 13, 14, 15] by decide]
  simp only [List.all_append, step17c2, step17c4, step17c8, step17c12, step17c16, Bool.and_self]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step18c2 : ([0, 1] : List ℕ).all
    (fun i => batch 18 (18+i+1) 1 && batch 18 (18+i+1) (-1)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step18c4 : ([2, 3] : List ℕ).all
    (fun i => batch 18 (18+i+1) 1 && batch 18 (18+i+1) (-1)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step18c8 : ([4, 5, 6, 7] : List ℕ).all
    (fun i => batch 18 (18+i+1) 1 && batch 18 (18+i+1) (-1)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step18c12 : ([8, 9, 10, 11] : List ℕ).all
    (fun i => batch 18 (18+i+1) 1 && batch 18 (18+i+1) (-1)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step18c16 : ([12, 13, 14, 15] : List ℕ).all
    (fun i => batch 18 (18+i+1) 1 && batch 18 (18+i+1) (-1)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step18c17 : ([16] : List ℕ).all
    (fun i => batch 18 (18+i+1) 1 && batch 18 (18+i+1) (-1)) = true := by decide +kernel
private theorem row18 : (List.range (18-1)).all
    (fun i => batch 18 (18+i+1) 1 && batch 18 (18+i+1) (-1)) = true := by
  rw [show List.range (18-1) = [0, 1] ++ [2, 3] ++ [4, 5, 6, 7] ++ [8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [16] by decide]
  simp only [List.all_append, step18c2, step18c4, step18c8, step18c12, step18c16, step18c17, Bool.and_self]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step19c2 : ([0, 1] : List ℕ).all
    (fun i => batch 19 (19+i+1) 1 && batch 19 (19+i+1) (-1)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step19c4 : ([2, 3] : List ℕ).all
    (fun i => batch 19 (19+i+1) 1 && batch 19 (19+i+1) (-1)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step19c8 : ([4, 5, 6, 7] : List ℕ).all
    (fun i => batch 19 (19+i+1) 1 && batch 19 (19+i+1) (-1)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step19c12 : ([8, 9, 10, 11] : List ℕ).all
    (fun i => batch 19 (19+i+1) 1 && batch 19 (19+i+1) (-1)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step19c16 : ([12, 13, 14, 15] : List ℕ).all
    (fun i => batch 19 (19+i+1) 1 && batch 19 (19+i+1) (-1)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step19c18 : ([16, 17] : List ℕ).all
    (fun i => batch 19 (19+i+1) 1 && batch 19 (19+i+1) (-1)) = true := by decide +kernel
private theorem row19 : (List.range (19-1)).all
    (fun i => batch 19 (19+i+1) 1 && batch 19 (19+i+1) (-1)) = true := by
  rw [show List.range (19-1) = [0, 1] ++ [2, 3] ++ [4, 5, 6, 7] ++ [8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [16, 17] by decide]
  simp only [List.all_append, step19c2, step19c4, step19c8, step19c12, step19c16, step19c18, Bool.and_self]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step20c2 : ([0, 1] : List ℕ).all
    (fun i => batch 20 (20+i+1) 1 && batch 20 (20+i+1) (-1)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step20c4 : ([2, 3] : List ℕ).all
    (fun i => batch 20 (20+i+1) 1 && batch 20 (20+i+1) (-1)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step20c8 : ([4, 5, 6, 7] : List ℕ).all
    (fun i => batch 20 (20+i+1) 1 && batch 20 (20+i+1) (-1)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step20c12 : ([8, 9, 10, 11] : List ℕ).all
    (fun i => batch 20 (20+i+1) 1 && batch 20 (20+i+1) (-1)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step20c16 : ([12, 13, 14, 15] : List ℕ).all
    (fun i => batch 20 (20+i+1) 1 && batch 20 (20+i+1) (-1)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem step20c19 : ([16, 17, 18] : List ℕ).all
    (fun i => batch 20 (20+i+1) 1 && batch 20 (20+i+1) (-1)) = true := by decide +kernel
private theorem row20 : (List.range (20-1)).all
    (fun i => batch 20 (20+i+1) 1 && batch 20 (20+i+1) (-1)) = true := by
  rw [show List.range (20-1) = [0, 1] ++ [2, 3] ++ [4, 5, 6, 7] ++ [8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [16, 17, 18] by decide]
  simp only [List.all_append, step20c2, step20c4, step20c8, step20c12, step20c16, step20c19, Bool.and_self]


/-- The target slope, with positive Farey coordinates a and b, is so
close to the pivot that an entire upper Euclidean quotient can be taken.
Otherwise the gap d is already at least the smaller pivot remainder. -/
private lemma upper_jump {u w a b d A q s : ℕ}
    (ap : 0 < a) (bp : 0 < b)
    (gap : b*w=a*u+d) (small : 2*A*d < q*w+s*u)
    (den : A=q*a+s*b) : w/u*b ≤ a := by
  by_contra! bad
  have jump : (a+1)*u ≤ b*w := calc
    _ ≤ (w/u*b)*u := Nat.mul_le_mul_right _ bad
    _ = b*(w/u*u) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  have ud : u ≤ d := by rw [Nat.add_mul,one_mul,gap] at jump; omega
  have wd : w ≤ 2*a*d := calc
    _ ≤ b*w := Nat.le_mul_of_pos_left _ bp
    _ = a*u+d := gap
    _ ≤ a*d+d := Nat.add_le_add_right (Nat.mul_le_mul_left _ ud) _
    _ ≤ _ := by nlinarith only [Nat.le_mul_of_pos_left d ap]
  have ud' : u ≤ 2*b*d :=
    ud.trans (Nat.le_mul_of_pos_left _ (by omega))
  have big := Nat.add_le_add (Nat.mul_le_mul_left q wd) (Nat.mul_le_mul_left s ud')
  rw [den] at small
  exact small.not_ge (by linarith only [big])

set_option maxHeartbeats 2000000 in
private theorem jump_sound {M L k cap : ℕ} {ok : ℕ → ℕ → Bool}
    {S A d : ℕ} (dp : 0 < d) (lim : A < cap)
    (pol : k*S*S = (M*S+L*A)*A+k)
    (prim : ∀ b : ℕ, 0 < b → b ∣ S → b ∣ A → b = 1)
    {fuel u w p q r s a b : ℕ}
    (yes : jump M L k cap ok fuel u w p q r s = true)
    (ap : 0 < a) (bp : 0 < b)
    (num : S=p*a+r*b) (den : A=q*a+s*b)
    (gap : b*w=a*u+d) (small : 2*A*d < q*w+s*u) : ok S A = true := by
  induction fuel generalizing u w p q r s a b with
  | zero => simp [jump] at yes
  | succ i ih =>
    have wp : w ≠ 0 := by rintro rfl; simp at gap; omega
    let l := u % w
    let e := u / w
    let x := p + e*r
    let y := q + e*s
    have ul : u = l + w * e := (Nat.mod_add_div u w).symm
    have h : e*a < b := by
      by_contra! h
      have h' : b*w ≤ a*u := by
        calc
          _ ≤ e*a*w := Nat.mul_le_mul_right _ h
          _ = a*(w*e) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      omega
    obtain ⟨c,bc⟩ := Nat.exists_eq_add_of_le h.le
    have cp : 0 < c := by omega
    have num' : S=x*a+r*c := by rw [num, bc]; dsimp [x]; ring
    have den' : A=y*a+s*c := by rw [den, bc]; dsimp [y]; ring
    have gap' : c*w=a*l+d := by
      rw [ul,bc] at gap
      linarith only [gap]
    have small' : 2*A*d < y*w+s*l := by
      apply lt_of_lt_of_eq small
      dsimp [y]
      linear_combination s*ul
    have lp : l ≠ 0 := by
      intro h0
      have wd : w ≤ d := by
        have v := Nat.le_mul_of_pos_left w cp
        rw [h0,mul_zero] at gap'
        omega
      have ya : y ≤ A := by
        have v := Nat.le_mul_of_pos_right y ap
        omega
      rw [h0, mul_zero] at small'
      nlinarith only [Nat.mul_le_mul ya wd,small']
    let j := w / l
    let z := r + j*x
    let t := s + j*y
    have le : j*c ≤ a := upper_jump ap cp gap' small' den'
    obtain ⟨a',aa⟩ := Nat.exists_eq_add_of_le le
    have finalS : S=x*a'+z*c := by rw [num',aa]; dsimp [z]; ring
    have finalA : A=y*a'+t*c := by rw [den',aa]; dsimp [t]; ring
    have lt : t < cap := by
      have := Nat.le_mul_of_pos_right t cp
      omega
    rw [jump] at yes
    change (if w = 0 ∨ l = 0 ∨ cap ≤ t then true else
      (if k*z*z = (M*z+L*t)*t+k then ok z t else true) &&
        jump M L k cap ok i l (w%l) x y z t) = true at yes
    rw [if_neg (by omega), Bool.and_eq_true] at yes
    by_cases az : a' = 0
    · rw [az,mul_zero,zero_add] at finalS finalA
      have ce := prim c cp (by rw [finalS]; exact dvd_mul_left _ _) (by rw [finalA]; exact dvd_mul_left _ _)
      rw [ce, mul_one] at finalS finalA
      rw [← finalS, ← finalA, if_pos pol] at yes
      exact yes.1
    have wj : w = w%l + l*j := (Nat.mod_add_div w l).symm
    refine ih yes.2 (by omega : 0 < a') cp finalS finalA ?_ ?_
    · rw [aa] at gap'
      linear_combination gap' - c*wj
    · apply lt_of_lt_of_eq small'
      dsimp [t]
      linear_combination y*wj


/- A checked rational just above the positive root of the binary
quadratic form. The secant identity gives the strict Legendre bound. -/
set_option maxHeartbeats 800000 in
private lemma located {M L k A S cap X Y N : ℕ}
    (kp : 0 < k) (lp : 0 < L) (km : 2*k < M)
    (ap : 0 < A) (ac : A < cap) (yp : 0 < Y)
    (pol : k*S*S = (M*S+L*A)*A+k)
    (test : k*X*X = (M*X+L*Y)*Y+N) (err : N*cap^2 < k*Y*Y) :
    ∃ d : ℕ, 0 < d ∧ S*Y = A*X+d ∧ 2*A*d < Y := by
  have kx : M*Y < k*X := by
    by_contra! le
    linarith only [test, Nat.mul_le_mul_right X le, show 0 < L*Y*Y by positivity,
      Nat.zero_le N]
  have xs : 2*Y < X := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le k)
    linarith only [kx, Nat.mul_lt_mul_of_pos_right km yp]
  have ks : M*A < k*S := by
    by_contra! le
    linarith only [pol, Nat.mul_le_mul_right S le, show 0 < L*A*A by positivity,kp]
  let V := k*S-M*A
  have v : k*S=M*A+V := by dsimp [V]; omega
  let D := k*X*A+V*Y
  have dl : 2*A*k*Y < D := by
    unfold D
    linarith only [Nat.mul_lt_mul_of_pos_left xs (show 0 < k*A by positivity),
      Nat.zero_le (V*Y)]
  have sec : A^2*N + S*Y*D = k*Y*Y+A*X*D := by
    dsimp [D]
    linear_combination Y^2*pol - A^2*test + A*X*Y*v - S*Y^2*v
  have bound : A^2*N < k*Y*Y :=
    lt_of_le_of_lt (by rw [mul_comm]; exact Nat.mul_le_mul_left N (Nat.pow_le_pow_left ac.le 2)) err
  have pos : A*X < S*Y := by
    by_contra! h
    linarith only [bound,sec,Nat.mul_le_mul_right D h]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le pos.le
  have dp : 0 < d := by omega
  refine ⟨d,dp,hd,?_⟩
  rw [hd] at sec
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (k*Y))
  linarith only [sec,Nat.mul_lt_mul_of_pos_left dl dp, Nat.zero_le (A^2*N)]


private theorem slope {M L k S A : ℕ}
    (kp : 0 < k) (ap : 0 < A) (lm : L < 2*M)
    (pol : k*S*S=(M*S+L*A)*A+k) : S < (M/k+3)*A := by
  have b : k*S < (M+2*k)*A := by
    by_contra! le
    have ka := Nat.mul_le_mul_left k (show 1 ≤ A*A from Nat.mul_pos ap ap)
    linarith only [pol, Nat.mul_le_mul_right S le, Nat.mul_le_mul_right A le,
      Nat.mul_lt_mul_of_pos_right lm (Nat.mul_pos ap ap), ka, kp]
  have z : M < (M/k+1)*k := by rw [Nat.add_mul,one_mul]; exact Nat.lt_div_mul_add kp
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le k)
  linarith only [b,Nat.mul_lt_mul_of_pos_right z ap]

set_option maxHeartbeats 800000 in
private theorem probe_sound {M L k cap h j : ℕ} {ok : ℕ → ℕ → Bool}
    {S A : ℕ} (kp : 0 < k) (lp : 0 < L) (km : 2*k < M) (lm : L < 2*M)
    (ap : 0 < A) (sp : 0 < S)
    (pol : k*S*S = (M*S+L*A)*A+k)
    (prim : ∃ c : ℤ, (S:ℤ)^2=A*c+1) (bound : A < cap)
    (cut : ∀ R D Y : ℕ, D<R → Y≤ A → S*D<R*A → (4*Y*Y)^h*D^(2*j)<(R-D)^(2*j))
    (yes : probe M L k cap h j ok = true) : ok S A = true := by
  let T := 10^20
  let X := M*T + rootStep ((M*M+4*k*L)*T*T) 7 (2*M*T) + 1
  let Y := 2*k*T
  let W := M/k+3
  let C := min cap (((W-1)^((h+j-1)/h)+1)/2)
  let Z := k*X*X
  let B := (M*X+L*Y)*Y
  unfold probe at yes
  simp only [Bool.and_eq_true] at yes
  obtain ⟨yes,jumpYes⟩ := yes
  obtain ⟨test,yp,bz,err⟩ : (C=cap ∨ (W-1)^(2*j) ≤ (4*C*C)^h) ∧
      0<Y ∧ B≤Z ∧ (Z-B)*cap^2 < k*Y*Y := of_decide_eq_true yes
  have lim : A < C := by
    rcases test with hC|hC
    · omega
    by_contra! ca
    have d := cut W 1 C (lt_of_lt_of_le (show 1 < 3 by decide) (Nat.le_add_left _ _)) ca
      (by rw [mul_one]; exact slope kp ap lm pol)
    rw [one_pow,mul_one] at d
    exact d.not_ge hC
  have common : ∀ b : ℕ, 0 < b → b ∣ S → b ∣ A → b = 1 := by
    obtain ⟨c,hc⟩ := prim
    intro b _ bs ba
    have dvd : (b:ℤ) ∣ (S:ℤ)^2 - (A:ℤ)*c :=
      dvd_sub (dvd_pow (by exact_mod_cast bs) (by decide : 2 ≠ 0))
        (dvd_mul_of_dvd_left (by exact_mod_cast ba) _)
    rw [hc,add_sub_cancel_left] at dvd
    exact Nat.eq_one_of_dvd_one (by exact_mod_cast dvd)
  obtain ⟨d,dp,gap,sm⟩ := located kp lp km ap bound yp pol
    (show Z=B+(Z-B) by omega) err
  exact jump_sound dp lim pol common jumpYes ap sp (by simp) (by simp) gap (by simpa [Y,T] using sm)

private lemma cutoff {a b c r s : ℤ} {m n : ℕ} (ha : 0<a) (ab : a<b)
    (er : r^2=a*b+1) (hr : 0<r) (sr : s=a+r) (bc : b<c)
    (mn : m<n) (nm : n<2*m) (grow : (4*a*c+1)^(n-m)*a^m<b^m)
    (R D Y : ℕ) (rd : D<R) (ya : Y≤a.toNat) (lt : s.toNat*D<R*a.toNat) :
    (4*Y*Y)^(n-m)*D^(2*(m-(n-m))) < (R-D)^(2*(m-(n-m))) := by
  let h:=n-m
  let j:=m-h
  have jp : 0<j := by unfold j h;omega
  have hj : m=h+j := by unfold j h;omega
  have hb:=ha.trans ab
  have hc:=hb.trans bc
  change (4*a*c+1)^h*a^m<b^m at grow
  rw [hj,pow_add,pow_add] at grow
  have z : (4*a*a)^h*a^j<b^j := by
    apply lt_of_mul_lt_mul_left _ (show 0≤b^h by positivity)
    have v := pow_le_pow_left₀ (show 0≤4*a*a*b by positivity)
      (show 4*a*a*b≤(4*a*c+1)*a by
        linarith only [mul_lt_mul_of_pos_left bc (show 0<4*a^2 by positivity),ha]) h
    rw [mul_pow (4*a*a),mul_pow (4*a*c+1)] at v
    linarith only [grow,mul_le_mul_of_nonneg_right v (show 0≤a^j by positivity)]
  have l : r*(D:ℤ)<a*((R:ℤ)-D) := by
    have t : (s.toNat:ℤ)*D<(R:ℤ)*a.toNat := by exact_mod_cast lt
    rw [Int.toNat_of_nonneg (show 0≤ s by omega),Int.toNat_of_nonneg ha.le,sr] at t
    linarith only [t]
  have sq : b*(D:ℤ)^2<a*((R:ℤ)-D)^2 := by
    apply lt_of_mul_lt_mul_left _ ha.le
    have w:=sq_lt_sq' (show -(a*((R:ℤ)-D))<r*D by
      linarith only [l,show 0≤r*(D:ℤ) by positivity]) l
    linarith only [w,congrArg (fun z=>z*(D:ℤ)^2) er,sq_nonneg (D:ℤ)]
  have g : (4*(Y:ℤ)*Y)^h*(D:ℤ)^(2*j)<((R:ℤ)-D)^(2*j) := by
    have t:=pow_lt_pow_left₀ sq (by positivity) jp.ne'
    rw [mul_pow b,mul_pow a] at t
    rw [pow_mul,pow_mul]
    apply lt_of_mul_lt_mul_left _ (show 0≤a^j by positivity)
    have bound : 4*(Y:ℤ)*Y≤4*a*a := by nlinarith only [pow_le_pow_left₀ (show 0≤(Y:ℤ) by positivity) (show (Y:ℤ)≤a by omega) 2]
    have w:=(mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) bound h)
      (show 0≤a^j by positivity)).trans z.le
    linarith only [t,mul_le_mul_of_nonneg_right w (show 0≤((D:ℤ)^2)^j by positivity)]
  rw [← Int.ofNat_sub rd.le] at g
  exact_mod_cast g

private lemma strictRatio {a b m n M : ℤ} (ha : 0<a)
    (hm : 4≤ m) (mn : m<n) (nm : n<2*m) (ratio : a*n^3<b*m^3)
    (low : 2*m^2-(n+m)≤M) :
    2*(n^2-m^2)*a<M*(b-a) := by
  have pm : 0< m := by omega
  have pn : 0<n := by omega
  have mp : 0<M := by nlinarith only [hm,nm,low]
  have strong : 2*m^3*(n+m)<M*(n^2+n*m+m^2) := by
    rcases eq_or_lt_of_le hm with h|h
    · subst m
      interval_cases n <;> norm_num at low ⊢ <;> omega
    have big : 4*m^2≤3*M := by nlinarith only [h,low,nm]
    have gt : 3*m*(n+m)<2*(n^2+n*m+m^2) := by
      nlinarith only [mul_pos (sub_pos.mpr mn) (show 0<2*n+m by omega)]
    linarith only [mul_lt_mul_of_pos_left gt (show 0< m^2 by positivity),
      mul_le_mul_of_nonneg_right big (show 0≤n^2+n*m+m^2 by positivity)]
  apply lt_of_mul_lt_mul_left _ (show 0≤ m^3 by positivity)
  linarith only [mul_lt_mul_of_pos_left strong (mul_pos ha (sub_pos.mpr mn)),mul_lt_mul_of_pos_left ratio mp]

private lemma seqEq {a c u v : ℤ} {P : ℕ → ℤ}
    (p : P 0=v) (q : P 1=(2*a*c+1)*v+2*c*u)
    (f : ∀ i, P (i+2)=2*(2*a*c+1)*P (i+1)-P i) (n : ℕ) :
    seq a c u v n=(P n,P (n+1)) := by
  induction n with
  | zero => simp [seq,p,q]
  | succ i ih => rw [seq,ih,f]

set_option maxHeartbeats 800000 in
private lemma applyTree {a b c r s v : ℤ} {m n : ℕ}
    (ha : 0<a) (ab : a<b) (r0 : 0<r) (er : r^2=a*b+1)
    (es : s^2=a*c+1) (ec : c=a+b+2*r) (sr : s=a+r)
    (hb : b<30*(m:ℤ)^4) (hm : 4≤ m) (mn : m<n) (nm : n<2*m)
    (grow : (4*a*c+1)^(n-m)*a^m<b^m)
    (ratio : a*(n:ℤ)^3<b*(m:ℤ)^3)
    (eps : v=1 ∨ v= -1) (dv : c∣((n:ℤ)^2*a-(m:ℤ)^2*b)*v+n*s-m*(b+r))
    (hit : (seq a c s v n).1=(seq b c (b+r) v m).1)
    (tab : (List.range (m-1)).all (fun i => batch m (m+i+1) 1 && batch m (m+i+1) (-1)) = true) : False := by
  let L:=(n:ℤ)^2-(m:ℤ)^2
  let M:=2*(m:ℤ)^2+v*(n+m)
  have hc : 0<c := by omega
  have sp : 0<s := by omega
  have mi : 4≤(m:ℤ) := by omega
  have gi : (m:ℤ)<n := by omega
  have ni : (n:ℤ)<2*m := by omega
  have lp : 0<L := by unfold L;nlinarith only [gi,mi]
  have low : 2*(m:ℤ)^2-(n+m)≤M := by
    unfold M
    rcases eps with rfl|rfl <;> linarith only [mi,gi]
  have mp : 0<M := by nlinarith only [mi,ni,low]
  obtain ⟨i,hi⟩:=dv
  let k:=v*i+(m:ℤ)^2+v*m
  have eq : k*c=L*a+M*s := by
    unfold k L M
    rw [ec,sr] at hi
    rw [ec,sr]
    rcases eps with rfl|rfl <;> linarith only [hi]
  have kp : 0< k := by
    apply pos_of_mul_pos_left _ hc.le
    rw [eq]
    positivity
  have ks : 2*k<M := by
    apply lt_of_mul_lt_mul_right _ hc.le
    linarith only [eq,strictRatio ha mi gi ni ratio low,congrArg (fun w => M*w) ec,
      congrArg (fun w => M*w) sr]
  have ev : k*s^2-M*s*a-L*a^2=k := by linear_combination k*es+a*eq
  have h : 2*a<s := by
    by_contra! h
    nlinarith only [er,pow_le_pow_left₀ r0.le (show r≤a by omega) 2,mul_lt_mul_of_pos_left ab ha]
  have ln : n^2-m^2=L.toNat := by
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg lp.le,Int.ofNat_sub (Nat.pow_le_pow_left mn.le 2)]
    unfold L
    push_cast
    rfl
  have j:=List.all_eq_true.mp tab (n-m-1) (List.mem_range.mpr (by omega))
  change (batch m (m+(n-m-1)+1) 1 && batch m (m+(n-m-1)+1) (-1))=true at j
  rw [show m+(n-m-1)+1=n by omega,Bool.and_eq_true] at j
  have btest : batch m n v=true := by rcases eps with rfl|rfl;exact j.1;exact j.2
  change (List.range ((M.toNat-1)/2)).all (fun i =>
    probe M.toNat (n^2-m^2) (i+1) (30*m^4) (n-m) (m-(n-m)) (check n m v))=true at btest
  rw [ln] at btest
  have mem : k.toNat-1 ∈ List.range ((M.toNat-1)/2) := List.mem_range.mpr (by omega)
  have done:=List.all_eq_true.mp btest (k.toNat-1) mem
  change probe _ _ (k.toNat-1+1) _ _ _ _=true at done
  rw [Nat.sub_add_cancel (by omega : 1≤ k.toNat)] at done
  have ea:=Int.toNat_of_nonneg ha.le
  have es':=Int.toNat_of_nonneg sp.le
  have lm : L < 2*M := by
    unfold L
    have m13 : 4 ≤ (m:ℤ) := by omega
    nlinarith only [gi,ni,low,m13]
  have testA : check n m v s.toNat a.toNat=true := by
    apply probe_sound (by omega : 0< k.toNat) (by omega : 0<L.toNat)
      (by omega) (by omega) (by omega : 0<a.toNat) (by omega : 0<s.toNat)
      _ _ _ (cutoff ha ab er r0 sr (by omega : b<c) mn nm grow) done
    · apply Int.ofNat_inj.mp
      push_cast
      rw [ea,es',Int.toNat_of_nonneg kp.le,Int.toNat_of_nonneg mp.le,Int.toNat_of_nonneg lp.le]
      linarith only [ev]
    · exact ⟨c,by rw [ea,es',es]⟩
    exact_mod_cast (show (a.toNat:ℤ)<30*(m:ℤ)^4 by omega)
  have div : (r^2-1)/a=b := by rw [er,add_sub_cancel_right,mul_comm,Int.mul_ediv_cancel _ ha.ne']
  unfold check at testA
  simp only [ea,es',show s-a=r by omega,div,←ec,decide_eq_true_eq] at testA
  exact testA.elim (not_le_of_gt ab) (fun w => w.elim (fun h => h er) (fun h => h hit))

end QuadTree
open QuadTree

theorem OMA.solution : OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro a b c r s t v U V P Q n m ha ab hr hs ht er es et ec hb _ _ hm mx mn nm grow ratio dv seed p q f p' q' g hit
  have sr : s=a+r := by
    have d : s^2=(a+r)^2 := by rw [es,ec];linear_combination -er
    nlinarith only [d,ha,hr,hs]
  have tr : t=b+r := by
    have d : t^2=(b+r)^2 := by rw [et,ec];linear_combination -er
    nlinarith only [d,ha,ab,hr,ht]
  have h : r*c-s*t=1 := by rw [sr,tr,ec];linear_combination er
  obtain ⟨ε,eps,data⟩:=seed
  obtain ⟨vv,uu,ww⟩ : v=ε ∧ U=s ∧ V=b+r := by
    rw [h] at data
    simp only [mul_one] at data
    rcases data with j|j <;> omega
  rw [uu,ww] at dv
  rw [uu] at q
  rw [ww] at q'
  have coll : (seq a c s v n).1=(seq b c (b+r) v m).1 := by
    rw [seqEq p q f n,seqEq p' q' g m];exact hit
  have tab : (List.range (m-1)).all
      (fun i => batch m (m+i+1) 1 && batch m (m+i+1) (-1)) = true := by
    interval_cases m
    · exact row13
    · exact row14
    · exact row15
    · exact row16
    · exact row17
    · exact row18
    · exact row19
    · exact row20
  exact applyTree ha ab hr er es ec sr hb (by omega) mn nm grow ratio (vv.symm ▸ eps) dv coll tab
