import OMAReductions.R_oeis_a062730_R2_H1_R2

-- Credit: @PythonProgrammer77
-- Source: https://gist.github.com/PythonProgrammer77/71133ff2f89aaaed14abcd158f77654c

/-!
A finite arithmetic checker for the fourth subgoal of OEIS A062730.R2.H1.R2.
The prior reduction and finite search were given by PythonProgrammer77.
Set p = 5 * (w / gcd(w,28)). The square difference of any two terms
in a progression with step p is divisible by p, and 140*w divides 784*p.
Consequently the relevant quartic has constant residue modulo 140*w.
The least positive distance g from that residue to zero bounds the row:
once g*d^2 exceeds 900*w^3 all remaining d in that progression are excluded.
At most one multiple of 2940*w is close enough. Its quotient must pass every
square-residue test below. The kernel verifies each residue table and each
block of rows. Exhausting the fuel returns false, so no cutoff is assumed.
-/

namespace PascalIntervals

noncomputable section

def allBelow (n : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun i ok => Bool.rec false ok (f i)) n

def tables : List (Nat × Nat) :=
  [(64,0x202021202030213), (45,0x11482090613), (77,0xc91522143002c1ca13),
   (13,0x161b), (17,0x1a317), (19,0x30af3), (23,0x5335f), (29,0x13d122f3),
   (31,0x121d47b7), (37,0x165e211e9b), (41,0x1b382b50737),
   (43,0x35883a3ee53), (47,0x4351b2753df), (53,0x12dd703303aed3),
   (59,0x22b62183e7b92bb)]

def hit (b : Nat × Nat) (q : Nat) : Bool :=
  Nat.beq (Nat.land 1 (Nat.shiftRight b.2 (Nat.mod q b.1))) 1

def valid (bs : List (Nat × Nat)) : Bool :=
  bs.all fun b => allBelow b.1 fun x => hit b (Nat.mul x x)

def maySquare (q : Nat) : Bool :=
  tables.all fun b => hit b q

def N (w D : Nat) : Nat :=
  Nat.add (Nat.mul D (Nat.sub (Nat.add (Nat.mul 784 D) (Nat.mul 1540 w)) 3920))
    (Nat.add (Nat.mul w (Nat.add (Nat.mul 475 w) 1820)) 3136)

def gap (m v : Nat) : Nat :=
  let r := Nat.mod v m
  Bool.rec (Bool.rec (Nat.sub m r) r (Nat.ble (Nat.add r r) m)) m (Nat.beq r 0)

def checkD (m H D v : Nat) : Bool :=
  Bool.rec true (Bool.not (maySquare (Nat.div (Nat.add v (Nat.div m 2)) m)))
    (Nat.ble (Nat.mul (gap m v) D) H)

def row (p w g H : Nat) (fuel d : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => false)
    (fun _ next n =>
      let D := Nat.mul n n
      Bool.rec true
        (Bool.rec false (next (Nat.add n p)) (checkD (Nat.mul 2940 w) H D (N w D)))
        (Nat.ble (Nat.mul g D) H)) fuel d

def period (w : Nat) : Nat :=
  Nat.mul 5 (Nat.div w (Nat.gcd w 28))

def lower (w : Nat) : Nat :=
  Nat.add (Nat.sqrt (Nat.sub (Nat.mul 1600 w) 1)) 1

def sweep (w : Nat) : Bool :=
  let p := period w
  let H := Nat.mul (Nat.mul 900 w) (Nat.mul w w)
  allBelow p fun r =>
    let d := Nat.add (lower w) r
    let g := gap (Nat.mul 140 w) (N w (Nat.mul d d))
    row p w g H 1024 d

def block (a n : Nat) : Bool :=
  allBelow n fun i => sweep (Nat.add a i)

end
end PascalIntervals

namespace PascalIntervals
noncomputable section
private theorem allBelow_get {n i : Nat} {f : Nat → Bool} (h : allBelow n f = true)
    (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (Bool.rec false (allBelow n f) (f n)) = true at h
    cases e : f n with
    | false => rw [e] at h; contradiction
    | true =>
      rw [e] at h
      by_cases eq : i = n
      · exact eq.symm ▸ e
      · exact ih h (by omega)

private theorem table_valid : valid tables = true := by decide +kernel

private theorem square_passes (x : Nat) : maySquare (x*x) = true := by
  apply List.all_eq_true.mpr
  intro b hb
  have h : allBelow b.1 (fun y => hit b (Nat.mul y y)) = true :=
    List.all_eq_true.mp table_valid b hb
  have hpos : 0 < b.1 := by
    simp only [tables, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst b <;> decide
  have hg := allBelow_get h (Nat.mod_lt x hpos)
  unfold hit at *
  change (Nat.beq (Nat.land 1 (Nat.shiftRight b.2 ((x%b.1 * (x%b.1))%b.1))) 1 = true) at hg
  change (Nat.beq (Nat.land 1 (Nat.shiftRight b.2 ((x*x)%b.1))) 1 = true)
  rw [Nat.mul_mod]
  exact hg

def distance (a b : Nat) : Nat := a-b + (b-a)

private theorem gap_congr {v u m : Nat} (h : v%m = u%m) : gap m v = gap m u := by
  unfold gap
  change (Nat.mod v m = Nat.mod u m) at h
  rw [h]

private theorem gap_bound (m v : Nat) (hm : 0 < m) :
    gap m v ≤ m ∧ (0 < v%m → gap m v ≤ v%m) ∧ gap m v ≤ m-v%m := by
  have hr := Nat.mod_lt v hm
  generalize er : v%m = r at *
  change Nat.mod v m = r at er
  unfold gap
  rw [er]
  dsimp only
  cases e : r.beq 0 with
  | true =>
    have h : r = 0 := by exact (Nat.beq_eq.mp e)
    rw [h]
    simp
  | false =>
    have hne : r ≠ 0 := by
      intro h
      have hh : r.beq 0 = true := Nat.beq_eq.mpr h
      rw [e] at hh
      contradiction
    cases ee : (Nat.add r r).ble m with
    | true =>
      have hle : r+r ≤ m := Nat.le_of_ble_eq_true ee
      change r ≤ m ∧ (0 < r → r ≤ r) ∧ r ≤ m-r
      omega
    | false =>
      have hgt : ¬r+r ≤ m := by
        intro h
        have hh : (Nat.add r r).ble m = true := Nat.ble_eq_true_of_le h
        rw [ee] at hh
        contradiction
      change m-r ≤ m ∧ (0 < r → m-r ≤ r) ∧ m-r ≤ m-r
      omega

private theorem gap_le {m v k : Nat} (hm : 0 < m) (h : 0 < distance (m*k) v) :
    gap m v ≤ distance (m*k) v := by
  obtain ⟨ha,hb,hc⟩ := gap_bound m v hm
  have he := Nat.div_add_mod v m
  unfold distance at *
  by_cases e : k = v/m
  · subst k
    have := hb (by omega)
    omega
  by_cases e' : k < v/m
  · have hl := Nat.mul_le_mul_left m (show k+1 ≤ v/m by omega)
    rw [Nat.mul_add, Nat.mul_one] at hl
    omega
  · have hr := Nat.mul_le_mul_left m (show v/m+1 ≤ k by omega)
    rw [Nat.mul_add, Nat.mul_one] at hr
    omega

private theorem round_eq {m v k : Nat} (hm : 0 < m) (h : distance (m*k) v < m/2) :
    (v+m/2)/m = k := by
  unfold distance at h
  rw [Nat.mul_comm m k] at h
  have lo : k ≤ (v+m/2)/m := (Nat.le_div_iff_mul_le hm).mpr (by omega)
  have hi : (v+m/2)/m < k+1 := (Nat.div_lt_iff_lt_mul hm).mpr (by
    rw [Nat.add_mul, Nat.one_mul]
    omega)
  omega

private theorem noSquare {m H D v x : Nat} (hm : 0 < m)
    (ok : checkD m H D v = true) (hne : 0 < distance (m*(x*x)) v)
    (hsmall : distance (m*(x*x)) v < m/2)
    (hbound : distance (m*(x*x)) v * D ≤ H) : False := by
  have hle := Nat.le_trans (Nat.mul_le_mul_right D (gap_le hm hne)) hbound
  have hble : (Nat.mul (gap m v) D).ble H = true := Nat.ble_eq_true_of_le hle
  have heq : Nat.div (Nat.add v (Nat.div m 2)) m = x*x := round_eq hm hsmall
  unfold checkD at ok
  rw [hble, heq, square_passes] at ok
  contradiction

private theorem N_expand {w D : Nat} (hD : 5 ≤ D) :
    N w D + 3920*D =
      784*(D*D) + 1540*D*w + 475*(w*w) + 1820*w + 3136 := by
  change D * (784*D + 1540*w - 3920) + (w*(475*w+1820)+3136) + 3920*D = _
  have hp : 3920 ≤ 784*D+1540*w := by omega
  rw [Nat.add_right_comm, Nat.mul_comm 3920 D, ← Nat.mul_add, Nat.sub_add_cancel hp]
  grind only

private theorem period_pos {w : Nat} (hw : 0 < w) : 0 < period w := by
  have ht := Nat.mul_div_cancel' (Nat.gcd_dvd_left w 28)
  have hp : 0 < w.gcd 28 * (w / w.gcd 28) := ht.symm ▸ hw
  exact Nat.mul_pos (by decide) (Nat.pos_of_mul_pos_left hp)

private theorem period_dvd (w : Nat) : 140*w ∣ 784*period w := by
  obtain ⟨u,hu⟩ := Nat.gcd_dvd_right w 28
  have ht := Nat.mul_div_cancel' (Nat.gcd_dvd_left w 28)
  let a := w.gcd 28
  let b := w / a
  change 28 = a*u at hu
  change a*b=w at ht
  refine ⟨u,?_⟩
  change 784*(5*b) = 140*w*u
  calc
    _ = 140*(28*b) := by grind only
    _ = 140*(a*u*b) := by rw [hu]
    _ = 140*(a*b)*u := by grind only
    _ = _ := by rw [ht]

private theorem N_add {w R D p j : Nat} (hr : 5 ≤ R) (he : D = R+p*j) :
    N w D = N w R + 784*p*(j*(D+(R-5))) + 1540*w*p*j := by
  have hl : 5 ≤ D := by omega
  have t1 := N_expand (w:=w) hl
  have t2 := N_expand (w:=w) hr
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hr
  rw [hv, Nat.add_sub_cancel_left]
  rw [hv] at t2 he
  rw [he] at t1 ⊢
  grind only

private theorem N_mod {w a d k : Nat} (ha : 5 ≤ a*a) (he : d = a+period w*k) :
    (N w (a*a)) % (140*w) = (N w (d*d)) % (140*w) := by
  have hD : d*d = a*a + period w * (k*(d+a)) := by rw [he]; grind only
  obtain ⟨u,hu⟩ := period_dvd w
  have hm : 1540*w*period w*(k*(d+a)) = 140*w*(11*period w*(k*(d+a))) := by grind only
  rw [N_add ha hD, hu, hm, Nat.add_mul_mod_self_left, Nat.mul_assoc (140*w) u,
    Nat.add_mul_mod_self_left]

private theorem lower_ok {d w : Nat} (hw : 1 ≤ w) (h : 1600*w ≤ d*d) :
    lower w ≤ d ∧ 5 ≤ lower w * lower w := by
  have h1 := Nat.sqrt_le (1600*w-1)
  have h2 := Nat.lt_succ_sqrt (1600*w-1)
  change 1600*w-1 < (Nat.sqrt (1600*w-1)+1) * (Nat.sqrt (1600*w-1)+1) at h2
  have h3 : Nat.sqrt (1600*w-1) < d := Nat.mul_self_lt_mul_self_iff.mp (by omega)
  change Nat.sqrt (1600*w-1)+1 ≤ d ∧
    5 ≤ (Nat.sqrt (1600*w-1)+1) * (Nat.sqrt (1600*w-1)+1)
  omega

private theorem small_error {e d w : Nat} (hw : 1 ≤ w) (hb : w ≤ 781)
    (hd : 1600*w ≤ d*d) (he : e*(d*d) ≤ 900*w^3) : e < (2940*w)/2 := by
  have h : 1600*e*w ≤ 900*(w*w)*w := by
    calc
      _ = e*(1600*w) := by grind only
      _ ≤ e*(d*d) := Nat.mul_le_mul_left _ hd
      _ ≤ 900*w^3 := he
      _ = _ := by grind only
  have h' := Nat.le_of_mul_le_mul_right h hw
  have h'' := Nat.mul_le_mul_right w hb
  omega

private theorem row_step {p w g H n d : Nat} (ok : row p w g H (n+1) d = true)
    (h : g*(d*d) ≤ H) :
    checkD (2940*w) H (d*d) (N w (d*d)) = true ∧ row p w g H n (d+p) = true := by
  change Bool.rec true
    (Bool.rec false (row p w g H n (d+p)) (checkD (2940*w) H (d*d) (N w (d*d))))
    (Nat.ble (g*(d*d)) H) = true at ok
  rw [Nat.ble_eq_true_of_le h] at ok
  cases e : checkD (2940*w) H (d*d) (N w (d*d)) with
  | false => rw [e] at ok; contradiction
  | true => rw [e] at ok; exact ⟨rfl, ok⟩

private theorem row_sound {p w g H n a d k : Nat} (ok : row p w g H n a = true)
    (he : d = a+p*k) (h : g*(d*d) ≤ H) :
    checkD (2940*w) H (d*d) (N w (d*d)) = true := by
  induction k generalizing n a with
  | zero =>
    rw [Nat.mul_zero, Nat.add_zero] at he
    subst d
    cases n with
    | zero => contradiction
    | succ n => exact (row_step ok h).1
  | succ k ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      have hle : a ≤ d := by omega
      have hs := Nat.le_trans (Nat.mul_le_mul_left g (Nat.mul_self_le_mul_self hle)) h
      have hnext := (row_step ok hs).2
      exact ih hnext (by rw [Nat.mul_succ] at he; omega)

private theorem sweep_sound {w d x : Nat} (ok : sweep w = true) (hw : 1 ≤ w)
    (hb : w ≤ 781) (hd : 1600*w ≤ d*d)
    (hne : 0 < distance (2940*w*(x*x)) (N w (d*d)))
    (hbound : distance (2940*w*(x*x)) (N w (d*d)) * (d*d) ≤ 900*w^3) : False := by
  obtain ⟨hl,hl5⟩ := lower_ok hw hd
  let p := period w
  let r := (d-lower w) % p
  let a := lower w + r
  let k := (d-lower w) / p
  let H := 900*w^3
  let g := gap (140*w) (N w (a*a))
  have hp : 0 < p := period_pos hw
  have hr : r < p := Nat.mod_lt _ hp
  have he : d = a+p*k := by
    have he' : r+p*k = d-lower w := Nat.mod_add_div (d-lower w) p
    unfold a
    omega
  have h5 : 5 ≤ a*a := Nat.le_trans hl5 (Nat.mul_self_le_mul_self (Nat.le_add_right _ _))
  have ok' : row p w g (900*w*(w*w)) 1024 a = true := by
    unfold sweep at ok
    have ho := allBelow_get (n:=p) (i:=r) ok hr
    exact ho
  have hi : 900*w*(w*w) = H := by unfold H; grind only
  rw [hi] at ok'
  have hstep : g*(d*d) ≤ H := by
    have heq : 2940*w*(x*x) = 140*w*(21*(x*x)) := by grind only
    have hsmall : gap (140*w) (N w (d*d)) ≤ distance (2940*w*(x*x)) (N w (d*d)) := by
      rw [heq] at hne ⊢
      exact gap_le (by omega) hne
    have hg : g = gap (140*w) (N w (d*d)) := gap_congr (N_mod h5 he)
    rw [hg]
    exact Nat.le_trans (Nat.mul_le_mul_right _ hsmall) hbound
  have hcheck := row_sound ok' he hstep
  exact noSquare (by omega) hcheck hne (small_error hw hb hd hbound) hbound

def Covered (a b : Nat) : Prop :=
  ∀ w, a ≤ w → w < b → sweep w = true

theorem combine {a b c : Nat} (l : Covered a b) (r : Covered b c) : Covered a c := by
  intro w lo hi
  by_cases h : w < b
  · exact l w lo h
  · exact r w (by omega) hi

theorem cover (a n : Nat) (ok : block a n = true) : Covered a (a+n) := by
  intro w lo hi
  obtain ⟨k,he⟩ := Nat.exists_eq_add_of_le lo
  have h : k < n := by omega
  rw [he]
  unfold block at ok
  have ho := allBelow_get (n:=n) (i:=k) ok h
  exact ho

theorem result (pack : Covered 1 782) (d w : Nat) (_ : 4 ≤ d) (hw : 1 ≤ w)
    (hb : w ≤ 781) (hd : 1600*w ≤ d^2) (_ : d^2 ≤ 900*w^3)
    (x : Nat) (_ : x ≤ 2^48) :
    let e := distance (2940*w*x^2+3920*d^2)
      (784*(d^2)^2+1540*d^2*w+475*w^2+1820*w+3136)
    0 < e → 900*w^3 < e*d^2 := by
  dsimp only
  simp only [Nat.pow_two] at hd ⊢
  have h5 : 5 ≤ d*d := by omega
  rw [← N_expand (w:=w) h5]
  have ht : ∀ a b c, distance (a+c) (b+c) = distance a b := by
    intro a b c
    unfold distance
    omega
  rw [ht]
  intro hne
  exact Nat.lt_of_not_ge fun hle =>
    sweep_sound (pack w hw (by omega)) hw hb hd hne hle

end
end PascalIntervals

namespace PascalIntervals

section

set_option maxRecDepth 32768 in
private theorem test1 : block 1 46 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test47 : block 47 20 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test67 : block 67 14 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test81 : block 81 12 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test93 : block 93 10 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test103 : block 103 10 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test113 : block 113 9 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test122 : block 122 8 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test130 : block 130 8 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test138 : block 138 7 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test145 : block 145 7 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test152 : block 152 7 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test159 : block 159 6 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test165 : block 165 6 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test171 : block 171 6 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test177 : block 177 6 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test183 : block 183 5 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test188 : block 188 6 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test194 : block 194 5 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test199 : block 199 6 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test205 : block 205 4 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test209 : block 209 4 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test213 : block 213 5 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test218 : block 218 4 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test222 : block 222 4 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test226 : block 226 4 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test230 : block 230 5 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test235 : block 235 4 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test239 : block 239 4 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test243 : block 243 4 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test247 : block 247 4 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test251 : block 251 4 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test255 : block 255 4 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test259 : block 259 4 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test263 : block 263 4 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test267 : block 267 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test270 : block 270 4 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test274 : block 274 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test277 : block 277 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test280 : block 280 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test283 : block 283 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test286 : block 286 4 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test290 : block 290 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test293 : block 293 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test296 : block 296 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test299 : block 299 4 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test303 : block 303 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test306 : block 306 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test309 : block 309 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test311 : block 311 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test314 : block 314 4 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test318 : block 318 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test321 : block 321 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test324 : block 324 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test327 : block 327 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test330 : block 330 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test333 : block 333 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test335 : block 335 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test338 : block 338 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test341 : block 341 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test344 : block 344 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test347 : block 347 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test349 : block 349 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test351 : block 351 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test353 : block 353 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test355 : block 355 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test358 : block 358 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test361 : block 361 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test363 : block 363 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test365 : block 365 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test367 : block 367 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test369 : block 369 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test372 : block 372 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test375 : block 375 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test377 : block 377 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test379 : block 379 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test381 : block 381 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test383 : block 383 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test386 : block 386 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test388 : block 388 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test390 : block 390 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test393 : block 393 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test395 : block 395 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test397 : block 397 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test399 : block 399 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test402 : block 402 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test404 : block 404 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test407 : block 407 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test409 : block 409 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test411 : block 411 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test414 : block 414 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test416 : block 416 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test418 : block 418 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test420 : block 420 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test422 : block 422 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test424 : block 424 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test426 : block 426 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test429 : block 429 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test431 : block 431 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test433 : block 433 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test435 : block 435 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test437 : block 437 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test439 : block 439 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test441 : block 441 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test443 : block 443 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test445 : block 445 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test447 : block 447 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test449 : block 449 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test451 : block 451 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test453 : block 453 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test455 : block 455 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test457 : block 457 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test459 : block 459 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test461 : block 461 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test463 : block 463 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test465 : block 465 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test467 : block 467 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test469 : block 469 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test471 : block 471 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test473 : block 473 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test475 : block 475 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test477 : block 477 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test479 : block 479 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test481 : block 481 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test483 : block 483 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test485 : block 485 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test487 : block 487 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test489 : block 489 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test491 : block 491 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test493 : block 493 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test494 : block 494 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test495 : block 495 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test497 : block 497 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test499 : block 499 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test501 : block 501 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test502 : block 502 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test503 : block 503 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test505 : block 505 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test506 : block 506 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test507 : block 507 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test509 : block 509 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test510 : block 510 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test513 : block 513 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test514 : block 514 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test515 : block 515 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test517 : block 517 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test519 : block 519 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test521 : block 521 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test522 : block 522 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test523 : block 523 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test525 : block 525 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test527 : block 527 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test529 : block 529 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test530 : block 530 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test531 : block 531 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test533 : block 533 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test534 : block 534 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test535 : block 535 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test537 : block 537 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test538 : block 538 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test540 : block 540 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test542 : block 542 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test543 : block 543 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test545 : block 545 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test547 : block 547 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test548 : block 548 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test549 : block 549 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test550 : block 550 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test551 : block 551 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test552 : block 552 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test554 : block 554 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test555 : block 555 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test556 : block 556 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test557 : block 557 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test558 : block 558 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test559 : block 559 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test561 : block 561 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test562 : block 562 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test563 : block 563 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test564 : block 564 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test565 : block 565 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test566 : block 566 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test568 : block 568 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test569 : block 569 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test570 : block 570 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test571 : block 571 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test572 : block 572 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test573 : block 573 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test575 : block 575 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test576 : block 576 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test577 : block 577 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test578 : block 578 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test579 : block 579 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test580 : block 580 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test582 : block 582 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test583 : block 583 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test584 : block 584 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test585 : block 585 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test586 : block 586 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test587 : block 587 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test589 : block 589 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test590 : block 590 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test591 : block 591 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test592 : block 592 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test593 : block 593 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test594 : block 594 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test596 : block 596 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test597 : block 597 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test598 : block 598 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test599 : block 599 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test600 : block 600 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test601 : block 601 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test602 : block 602 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test603 : block 603 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test604 : block 604 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test605 : block 605 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test606 : block 606 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test607 : block 607 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test608 : block 608 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test610 : block 610 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test611 : block 611 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test612 : block 612 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test613 : block 613 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test614 : block 614 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test615 : block 615 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test616 : block 616 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test617 : block 617 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test618 : block 618 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test619 : block 619 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test620 : block 620 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test621 : block 621 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test622 : block 622 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test624 : block 624 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test625 : block 625 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test626 : block 626 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test627 : block 627 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test628 : block 628 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test629 : block 629 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test630 : block 630 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test631 : block 631 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test632 : block 632 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test633 : block 633 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test634 : block 634 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test635 : block 635 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test636 : block 636 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test638 : block 638 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test639 : block 639 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test640 : block 640 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test641 : block 641 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test642 : block 642 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test643 : block 643 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test644 : block 644 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test645 : block 645 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test646 : block 646 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test647 : block 647 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test648 : block 648 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test649 : block 649 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test650 : block 650 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test652 : block 652 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test653 : block 653 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test654 : block 654 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test655 : block 655 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test656 : block 656 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test657 : block 657 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test658 : block 658 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test659 : block 659 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test660 : block 660 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test661 : block 661 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test662 : block 662 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test663 : block 663 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test664 : block 664 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test666 : block 666 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test667 : block 667 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test668 : block 668 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test669 : block 669 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test670 : block 670 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test671 : block 671 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test672 : block 672 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test673 : block 673 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test674 : block 674 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test675 : block 675 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test676 : block 676 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test677 : block 677 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test678 : block 678 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test680 : block 680 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test681 : block 681 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test682 : block 682 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test683 : block 683 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test684 : block 684 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test685 : block 685 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test686 : block 686 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test687 : block 687 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test688 : block 688 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test689 : block 689 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test690 : block 690 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test691 : block 691 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test692 : block 692 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test694 : block 694 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test695 : block 695 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test696 : block 696 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test697 : block 697 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test698 : block 698 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test699 : block 699 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test700 : block 700 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test701 : block 701 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test702 : block 702 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test703 : block 703 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test704 : block 704 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test705 : block 705 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test706 : block 706 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test708 : block 708 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test709 : block 709 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test710 : block 710 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test711 : block 711 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test712 : block 712 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test713 : block 713 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test714 : block 714 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test715 : block 715 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test716 : block 716 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test717 : block 717 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test718 : block 718 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test719 : block 719 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test720 : block 720 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test722 : block 722 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test723 : block 723 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test724 : block 724 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test725 : block 725 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test726 : block 726 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test727 : block 727 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test728 : block 728 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test729 : block 729 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test730 : block 730 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test731 : block 731 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test732 : block 732 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test733 : block 733 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test734 : block 734 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test736 : block 736 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test737 : block 737 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test738 : block 738 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test739 : block 739 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test740 : block 740 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test741 : block 741 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test742 : block 742 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test743 : block 743 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test744 : block 744 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test745 : block 745 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test746 : block 746 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test747 : block 747 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test748 : block 748 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test750 : block 750 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test751 : block 751 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test752 : block 752 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test753 : block 753 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test754 : block 754 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test755 : block 755 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test756 : block 756 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test757 : block 757 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test758 : block 758 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test759 : block 759 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test760 : block 760 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test761 : block 761 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test762 : block 762 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test764 : block 764 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test765 : block 765 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test766 : block 766 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test767 : block 767 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test768 : block 768 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test769 : block 769 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test770 : block 770 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test771 : block 771 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test772 : block 772 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test773 : block 773 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test774 : block 774 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test775 : block 775 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test776 : block 776 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test778 : block 778 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test779 : block 779 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test780 : block 780 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem test781 : block 781 1 = true := by decide +kernel

end

private theorem c0_1 : Covered 1 67 := combine (b:=47) (cover 1 46 test1) (cover 47 20 test47)
private theorem c0_67 : Covered 67 93 := combine (b:=81) (cover 67 14 test67) (cover 81 12 test81)
private theorem c0_93 : Covered 93 113 := combine (b:=103) (cover 93 10 test93) (cover 103 10 test103)
private theorem c0_113 : Covered 113 130 := combine (b:=122) (cover 113 9 test113) (cover 122 8 test122)
private theorem c0_130 : Covered 130 145 := combine (b:=138) (cover 130 8 test130) (cover 138 7 test138)
private theorem c0_145 : Covered 145 159 := combine (b:=152) (cover 145 7 test145) (cover 152 7 test152)
private theorem c0_159 : Covered 159 171 := combine (b:=165) (cover 159 6 test159) (cover 165 6 test165)
private theorem c0_171 : Covered 171 183 := combine (b:=177) (cover 171 6 test171) (cover 177 6 test177)
private theorem c0_183 : Covered 183 194 := combine (b:=188) (cover 183 5 test183) (cover 188 6 test188)
private theorem c0_194 : Covered 194 205 := combine (b:=199) (cover 194 5 test194) (cover 199 6 test199)
private theorem c0_205 : Covered 205 213 := combine (b:=209) (cover 205 4 test205) (cover 209 4 test209)
private theorem c0_213 : Covered 213 222 := combine (b:=218) (cover 213 5 test213) (cover 218 4 test218)
private theorem c0_222 : Covered 222 230 := combine (b:=226) (cover 222 4 test222) (cover 226 4 test226)
private theorem c0_230 : Covered 230 239 := combine (b:=235) (cover 230 5 test230) (cover 235 4 test235)
private theorem c0_239 : Covered 239 247 := combine (b:=243) (cover 239 4 test239) (cover 243 4 test243)
private theorem c0_247 : Covered 247 255 := combine (b:=251) (cover 247 4 test247) (cover 251 4 test251)
private theorem c0_255 : Covered 255 263 := combine (b:=259) (cover 255 4 test255) (cover 259 4 test259)
private theorem c0_263 : Covered 263 270 := combine (b:=267) (cover 263 4 test263) (cover 267 3 test267)
private theorem c0_270 : Covered 270 277 := combine (b:=274) (cover 270 4 test270) (cover 274 3 test274)
private theorem c0_277 : Covered 277 283 := combine (b:=280) (cover 277 3 test277) (cover 280 3 test280)
private theorem c0_283 : Covered 283 290 := combine (b:=286) (cover 283 3 test283) (cover 286 4 test286)
private theorem c0_290 : Covered 290 296 := combine (b:=293) (cover 290 3 test290) (cover 293 3 test293)
private theorem c0_296 : Covered 296 303 := combine (b:=299) (cover 296 3 test296) (cover 299 4 test299)
private theorem c0_303 : Covered 303 309 := combine (b:=306) (cover 303 3 test303) (cover 306 3 test306)
private theorem c0_309 : Covered 309 314 := combine (b:=311) (cover 309 2 test309) (cover 311 3 test311)
private theorem c0_314 : Covered 314 321 := combine (b:=318) (cover 314 4 test314) (cover 318 3 test318)
private theorem c0_321 : Covered 321 327 := combine (b:=324) (cover 321 3 test321) (cover 324 3 test324)
private theorem c0_327 : Covered 327 333 := combine (b:=330) (cover 327 3 test327) (cover 330 3 test330)
private theorem c0_333 : Covered 333 338 := combine (b:=335) (cover 333 2 test333) (cover 335 3 test335)
private theorem c0_338 : Covered 338 344 := combine (b:=341) (cover 338 3 test338) (cover 341 3 test341)
private theorem c0_344 : Covered 344 349 := combine (b:=347) (cover 344 3 test344) (cover 347 2 test347)
private theorem c0_349 : Covered 349 353 := combine (b:=351) (cover 349 2 test349) (cover 351 2 test351)
private theorem c0_353 : Covered 353 358 := combine (b:=355) (cover 353 2 test353) (cover 355 3 test355)
private theorem c0_358 : Covered 358 363 := combine (b:=361) (cover 358 3 test358) (cover 361 2 test361)
private theorem c0_363 : Covered 363 367 := combine (b:=365) (cover 363 2 test363) (cover 365 2 test365)
private theorem c0_367 : Covered 367 372 := combine (b:=369) (cover 367 2 test367) (cover 369 3 test369)
private theorem c0_372 : Covered 372 377 := combine (b:=375) (cover 372 3 test372) (cover 375 2 test375)
private theorem c0_377 : Covered 377 381 := combine (b:=379) (cover 377 2 test377) (cover 379 2 test379)
private theorem c0_381 : Covered 381 386 := combine (b:=383) (cover 381 2 test381) (cover 383 3 test383)
private theorem c0_386 : Covered 386 390 := combine (b:=388) (cover 386 2 test386) (cover 388 2 test388)
private theorem c0_390 : Covered 390 395 := combine (b:=393) (cover 390 3 test390) (cover 393 2 test393)
private theorem c0_395 : Covered 395 399 := combine (b:=397) (cover 395 2 test395) (cover 397 2 test397)
private theorem c0_399 : Covered 399 404 := combine (b:=402) (cover 399 3 test399) (cover 402 2 test402)
private theorem c0_404 : Covered 404 409 := combine (b:=407) (cover 404 3 test404) (cover 407 2 test407)
private theorem c0_409 : Covered 409 414 := combine (b:=411) (cover 409 2 test409) (cover 411 3 test411)
private theorem c0_414 : Covered 414 418 := combine (b:=416) (cover 414 2 test414) (cover 416 2 test416)
private theorem c0_418 : Covered 418 422 := combine (b:=420) (cover 418 2 test418) (cover 420 2 test420)
private theorem c0_422 : Covered 422 426 := combine (b:=424) (cover 422 2 test422) (cover 424 2 test424)
private theorem c0_426 : Covered 426 431 := combine (b:=429) (cover 426 3 test426) (cover 429 2 test429)
private theorem c0_431 : Covered 431 435 := combine (b:=433) (cover 431 2 test431) (cover 433 2 test433)
private theorem c0_435 : Covered 435 439 := combine (b:=437) (cover 435 2 test435) (cover 437 2 test437)
private theorem c0_439 : Covered 439 443 := combine (b:=441) (cover 439 2 test439) (cover 441 2 test441)
private theorem c0_443 : Covered 443 447 := combine (b:=445) (cover 443 2 test443) (cover 445 2 test445)
private theorem c0_447 : Covered 447 451 := combine (b:=449) (cover 447 2 test447) (cover 449 2 test449)
private theorem c0_451 : Covered 451 455 := combine (b:=453) (cover 451 2 test451) (cover 453 2 test453)
private theorem c0_455 : Covered 455 459 := combine (b:=457) (cover 455 2 test455) (cover 457 2 test457)
private theorem c0_459 : Covered 459 463 := combine (b:=461) (cover 459 2 test459) (cover 461 2 test461)
private theorem c0_463 : Covered 463 467 := combine (b:=465) (cover 463 2 test463) (cover 465 2 test465)
private theorem c0_467 : Covered 467 471 := combine (b:=469) (cover 467 2 test467) (cover 469 2 test469)
private theorem c0_471 : Covered 471 475 := combine (b:=473) (cover 471 2 test471) (cover 473 2 test473)
private theorem c0_475 : Covered 475 479 := combine (b:=477) (cover 475 2 test475) (cover 477 2 test477)
private theorem c0_479 : Covered 479 483 := combine (b:=481) (cover 479 2 test479) (cover 481 2 test481)
private theorem c0_483 : Covered 483 487 := combine (b:=485) (cover 483 2 test483) (cover 485 2 test485)
private theorem c0_487 : Covered 487 491 := combine (b:=489) (cover 487 2 test487) (cover 489 2 test489)
private theorem c0_491 : Covered 491 494 := combine (b:=493) (cover 491 2 test491) (cover 493 1 test493)
private theorem c0_494 : Covered 494 497 := combine (b:=495) (cover 494 1 test494) (cover 495 2 test495)
private theorem c0_497 : Covered 497 501 := combine (b:=499) (cover 497 2 test497) (cover 499 2 test499)
private theorem c0_501 : Covered 501 503 := combine (b:=502) (cover 501 1 test501) (cover 502 1 test502)
private theorem c0_503 : Covered 503 506 := combine (b:=505) (cover 503 2 test503) (cover 505 1 test505)
private theorem c0_506 : Covered 506 509 := combine (b:=507) (cover 506 1 test506) (cover 507 2 test507)
private theorem c0_509 : Covered 509 513 := combine (b:=510) (cover 509 1 test509) (cover 510 3 test510)
private theorem c0_513 : Covered 513 515 := combine (b:=514) (cover 513 1 test513) (cover 514 1 test514)
private theorem c0_515 : Covered 515 519 := combine (b:=517) (cover 515 2 test515) (cover 517 2 test517)
private theorem c0_519 : Covered 519 522 := combine (b:=521) (cover 519 2 test519) (cover 521 1 test521)
private theorem c0_522 : Covered 522 525 := combine (b:=523) (cover 522 1 test522) (cover 523 2 test523)
private theorem c0_525 : Covered 525 529 := combine (b:=527) (cover 525 2 test525) (cover 527 2 test527)
private theorem c0_529 : Covered 529 531 := combine (b:=530) (cover 529 1 test529) (cover 530 1 test530)
private theorem c0_531 : Covered 531 534 := combine (b:=533) (cover 531 2 test531) (cover 533 1 test533)
private theorem c0_534 : Covered 534 537 := combine (b:=535) (cover 534 1 test534) (cover 535 2 test535)
private theorem c0_537 : Covered 537 540 := combine (b:=538) (cover 537 1 test537) (cover 538 2 test538)
private theorem c0_540 : Covered 540 543 := combine (b:=542) (cover 540 2 test540) (cover 542 1 test542)
private theorem c0_543 : Covered 543 547 := combine (b:=545) (cover 543 2 test543) (cover 545 2 test545)
private theorem c0_547 : Covered 547 549 := combine (b:=548) (cover 547 1 test547) (cover 548 1 test548)
private theorem c0_549 : Covered 549 551 := combine (b:=550) (cover 549 1 test549) (cover 550 1 test550)
private theorem c0_551 : Covered 551 554 := combine (b:=552) (cover 551 1 test551) (cover 552 2 test552)
private theorem c0_554 : Covered 554 556 := combine (b:=555) (cover 554 1 test554) (cover 555 1 test555)
private theorem c0_556 : Covered 556 558 := combine (b:=557) (cover 556 1 test556) (cover 557 1 test557)
private theorem c0_558 : Covered 558 561 := combine (b:=559) (cover 558 1 test558) (cover 559 2 test559)
private theorem c0_561 : Covered 561 563 := combine (b:=562) (cover 561 1 test561) (cover 562 1 test562)
private theorem c0_563 : Covered 563 565 := combine (b:=564) (cover 563 1 test563) (cover 564 1 test564)
private theorem c0_565 : Covered 565 568 := combine (b:=566) (cover 565 1 test565) (cover 566 2 test566)
private theorem c0_568 : Covered 568 570 := combine (b:=569) (cover 568 1 test568) (cover 569 1 test569)
private theorem c0_570 : Covered 570 572 := combine (b:=571) (cover 570 1 test570) (cover 571 1 test571)
private theorem c0_572 : Covered 572 575 := combine (b:=573) (cover 572 1 test572) (cover 573 2 test573)
private theorem c0_575 : Covered 575 577 := combine (b:=576) (cover 575 1 test575) (cover 576 1 test576)
private theorem c0_577 : Covered 577 579 := combine (b:=578) (cover 577 1 test577) (cover 578 1 test578)
private theorem c0_579 : Covered 579 582 := combine (b:=580) (cover 579 1 test579) (cover 580 2 test580)
private theorem c0_582 : Covered 582 584 := combine (b:=583) (cover 582 1 test582) (cover 583 1 test583)
private theorem c0_584 : Covered 584 586 := combine (b:=585) (cover 584 1 test584) (cover 585 1 test585)
private theorem c0_586 : Covered 586 589 := combine (b:=587) (cover 586 1 test586) (cover 587 2 test587)
private theorem c0_589 : Covered 589 591 := combine (b:=590) (cover 589 1 test589) (cover 590 1 test590)
private theorem c0_591 : Covered 591 593 := combine (b:=592) (cover 591 1 test591) (cover 592 1 test592)
private theorem c0_593 : Covered 593 596 := combine (b:=594) (cover 593 1 test593) (cover 594 2 test594)
private theorem c0_596 : Covered 596 598 := combine (b:=597) (cover 596 1 test596) (cover 597 1 test597)
private theorem c0_598 : Covered 598 600 := combine (b:=599) (cover 598 1 test598) (cover 599 1 test599)
private theorem c0_600 : Covered 600 602 := combine (b:=601) (cover 600 1 test600) (cover 601 1 test601)
private theorem c0_602 : Covered 602 604 := combine (b:=603) (cover 602 1 test602) (cover 603 1 test603)
private theorem c0_604 : Covered 604 606 := combine (b:=605) (cover 604 1 test604) (cover 605 1 test605)
private theorem c0_606 : Covered 606 608 := combine (b:=607) (cover 606 1 test606) (cover 607 1 test607)
private theorem c0_608 : Covered 608 611 := combine (b:=610) (cover 608 2 test608) (cover 610 1 test610)
private theorem c0_611 : Covered 611 613 := combine (b:=612) (cover 611 1 test611) (cover 612 1 test612)
private theorem c0_613 : Covered 613 615 := combine (b:=614) (cover 613 1 test613) (cover 614 1 test614)
private theorem c0_615 : Covered 615 617 := combine (b:=616) (cover 615 1 test615) (cover 616 1 test616)
private theorem c0_617 : Covered 617 619 := combine (b:=618) (cover 617 1 test617) (cover 618 1 test618)
private theorem c0_619 : Covered 619 621 := combine (b:=620) (cover 619 1 test619) (cover 620 1 test620)
private theorem c0_621 : Covered 621 624 := combine (b:=622) (cover 621 1 test621) (cover 622 2 test622)
private theorem c0_624 : Covered 624 626 := combine (b:=625) (cover 624 1 test624) (cover 625 1 test625)
private theorem c0_626 : Covered 626 628 := combine (b:=627) (cover 626 1 test626) (cover 627 1 test627)
private theorem c0_628 : Covered 628 630 := combine (b:=629) (cover 628 1 test628) (cover 629 1 test629)
private theorem c0_630 : Covered 630 632 := combine (b:=631) (cover 630 1 test630) (cover 631 1 test631)
private theorem c0_632 : Covered 632 634 := combine (b:=633) (cover 632 1 test632) (cover 633 1 test633)
private theorem c0_634 : Covered 634 636 := combine (b:=635) (cover 634 1 test634) (cover 635 1 test635)
private theorem c0_636 : Covered 636 639 := combine (b:=638) (cover 636 2 test636) (cover 638 1 test638)
private theorem c0_639 : Covered 639 641 := combine (b:=640) (cover 639 1 test639) (cover 640 1 test640)
private theorem c0_641 : Covered 641 643 := combine (b:=642) (cover 641 1 test641) (cover 642 1 test642)
private theorem c0_643 : Covered 643 645 := combine (b:=644) (cover 643 1 test643) (cover 644 1 test644)
private theorem c0_645 : Covered 645 647 := combine (b:=646) (cover 645 1 test645) (cover 646 1 test646)
private theorem c0_647 : Covered 647 649 := combine (b:=648) (cover 647 1 test647) (cover 648 1 test648)
private theorem c0_649 : Covered 649 652 := combine (b:=650) (cover 649 1 test649) (cover 650 2 test650)
private theorem c0_652 : Covered 652 654 := combine (b:=653) (cover 652 1 test652) (cover 653 1 test653)
private theorem c0_654 : Covered 654 656 := combine (b:=655) (cover 654 1 test654) (cover 655 1 test655)
private theorem c0_656 : Covered 656 658 := combine (b:=657) (cover 656 1 test656) (cover 657 1 test657)
private theorem c0_658 : Covered 658 660 := combine (b:=659) (cover 658 1 test658) (cover 659 1 test659)
private theorem c0_660 : Covered 660 662 := combine (b:=661) (cover 660 1 test660) (cover 661 1 test661)
private theorem c0_662 : Covered 662 664 := combine (b:=663) (cover 662 1 test662) (cover 663 1 test663)
private theorem c0_664 : Covered 664 667 := combine (b:=666) (cover 664 2 test664) (cover 666 1 test666)
private theorem c0_667 : Covered 667 669 := combine (b:=668) (cover 667 1 test667) (cover 668 1 test668)
private theorem c0_669 : Covered 669 671 := combine (b:=670) (cover 669 1 test669) (cover 670 1 test670)
private theorem c0_671 : Covered 671 673 := combine (b:=672) (cover 671 1 test671) (cover 672 1 test672)
private theorem c0_673 : Covered 673 675 := combine (b:=674) (cover 673 1 test673) (cover 674 1 test674)
private theorem c0_675 : Covered 675 677 := combine (b:=676) (cover 675 1 test675) (cover 676 1 test676)
private theorem c0_677 : Covered 677 680 := combine (b:=678) (cover 677 1 test677) (cover 678 2 test678)
private theorem c0_680 : Covered 680 682 := combine (b:=681) (cover 680 1 test680) (cover 681 1 test681)
private theorem c0_682 : Covered 682 684 := combine (b:=683) (cover 682 1 test682) (cover 683 1 test683)
private theorem c0_684 : Covered 684 686 := combine (b:=685) (cover 684 1 test684) (cover 685 1 test685)
private theorem c0_686 : Covered 686 688 := combine (b:=687) (cover 686 1 test686) (cover 687 1 test687)
private theorem c0_688 : Covered 688 690 := combine (b:=689) (cover 688 1 test688) (cover 689 1 test689)
private theorem c0_690 : Covered 690 692 := combine (b:=691) (cover 690 1 test690) (cover 691 1 test691)
private theorem c0_692 : Covered 692 695 := combine (b:=694) (cover 692 2 test692) (cover 694 1 test694)
private theorem c0_695 : Covered 695 697 := combine (b:=696) (cover 695 1 test695) (cover 696 1 test696)
private theorem c0_697 : Covered 697 699 := combine (b:=698) (cover 697 1 test697) (cover 698 1 test698)
private theorem c0_699 : Covered 699 701 := combine (b:=700) (cover 699 1 test699) (cover 700 1 test700)
private theorem c0_701 : Covered 701 703 := combine (b:=702) (cover 701 1 test701) (cover 702 1 test702)
private theorem c0_703 : Covered 703 705 := combine (b:=704) (cover 703 1 test703) (cover 704 1 test704)
private theorem c0_705 : Covered 705 708 := combine (b:=706) (cover 705 1 test705) (cover 706 2 test706)
private theorem c0_708 : Covered 708 710 := combine (b:=709) (cover 708 1 test708) (cover 709 1 test709)
private theorem c0_710 : Covered 710 712 := combine (b:=711) (cover 710 1 test710) (cover 711 1 test711)
private theorem c0_712 : Covered 712 714 := combine (b:=713) (cover 712 1 test712) (cover 713 1 test713)
private theorem c0_714 : Covered 714 716 := combine (b:=715) (cover 714 1 test714) (cover 715 1 test715)
private theorem c0_716 : Covered 716 718 := combine (b:=717) (cover 716 1 test716) (cover 717 1 test717)
private theorem c0_718 : Covered 718 720 := combine (b:=719) (cover 718 1 test718) (cover 719 1 test719)
private theorem c0_720 : Covered 720 723 := combine (b:=722) (cover 720 2 test720) (cover 722 1 test722)
private theorem c0_723 : Covered 723 725 := combine (b:=724) (cover 723 1 test723) (cover 724 1 test724)
private theorem c0_725 : Covered 725 727 := combine (b:=726) (cover 725 1 test725) (cover 726 1 test726)
private theorem c0_727 : Covered 727 729 := combine (b:=728) (cover 727 1 test727) (cover 728 1 test728)
private theorem c0_729 : Covered 729 731 := combine (b:=730) (cover 729 1 test729) (cover 730 1 test730)
private theorem c0_731 : Covered 731 733 := combine (b:=732) (cover 731 1 test731) (cover 732 1 test732)
private theorem c0_733 : Covered 733 736 := combine (b:=734) (cover 733 1 test733) (cover 734 2 test734)
private theorem c0_736 : Covered 736 738 := combine (b:=737) (cover 736 1 test736) (cover 737 1 test737)
private theorem c0_738 : Covered 738 740 := combine (b:=739) (cover 738 1 test738) (cover 739 1 test739)
private theorem c0_740 : Covered 740 742 := combine (b:=741) (cover 740 1 test740) (cover 741 1 test741)
private theorem c0_742 : Covered 742 744 := combine (b:=743) (cover 742 1 test742) (cover 743 1 test743)
private theorem c0_744 : Covered 744 746 := combine (b:=745) (cover 744 1 test744) (cover 745 1 test745)
private theorem c0_746 : Covered 746 748 := combine (b:=747) (cover 746 1 test746) (cover 747 1 test747)
private theorem c0_748 : Covered 748 751 := combine (b:=750) (cover 748 2 test748) (cover 750 1 test750)
private theorem c0_751 : Covered 751 753 := combine (b:=752) (cover 751 1 test751) (cover 752 1 test752)
private theorem c0_753 : Covered 753 755 := combine (b:=754) (cover 753 1 test753) (cover 754 1 test754)
private theorem c0_755 : Covered 755 757 := combine (b:=756) (cover 755 1 test755) (cover 756 1 test756)
private theorem c0_757 : Covered 757 759 := combine (b:=758) (cover 757 1 test757) (cover 758 1 test758)
private theorem c0_759 : Covered 759 761 := combine (b:=760) (cover 759 1 test759) (cover 760 1 test760)
private theorem c0_761 : Covered 761 764 := combine (b:=762) (cover 761 1 test761) (cover 762 2 test762)
private theorem c0_764 : Covered 764 766 := combine (b:=765) (cover 764 1 test764) (cover 765 1 test765)
private theorem c0_766 : Covered 766 768 := combine (b:=767) (cover 766 1 test766) (cover 767 1 test767)
private theorem c0_768 : Covered 768 770 := combine (b:=769) (cover 768 1 test768) (cover 769 1 test769)
private theorem c0_770 : Covered 770 772 := combine (b:=771) (cover 770 1 test770) (cover 771 1 test771)
private theorem c0_772 : Covered 772 774 := combine (b:=773) (cover 772 1 test772) (cover 773 1 test773)
private theorem c0_774 : Covered 774 776 := combine (b:=775) (cover 774 1 test774) (cover 775 1 test775)
private theorem c0_776 : Covered 776 779 := combine (b:=778) (cover 776 2 test776) (cover 778 1 test778)
private theorem c0_779 : Covered 779 781 := combine (b:=780) (cover 779 1 test779) (cover 780 1 test780)
private theorem c1_1 : Covered 1 93 := combine (b:=67) c0_1 c0_67
private theorem c1_93 : Covered 93 130 := combine (b:=113) c0_93 c0_113
private theorem c1_130 : Covered 130 159 := combine (b:=145) c0_130 c0_145
private theorem c1_159 : Covered 159 183 := combine (b:=171) c0_159 c0_171
private theorem c1_183 : Covered 183 205 := combine (b:=194) c0_183 c0_194
private theorem c1_205 : Covered 205 222 := combine (b:=213) c0_205 c0_213
private theorem c1_222 : Covered 222 239 := combine (b:=230) c0_222 c0_230
private theorem c1_239 : Covered 239 255 := combine (b:=247) c0_239 c0_247
private theorem c1_255 : Covered 255 270 := combine (b:=263) c0_255 c0_263
private theorem c1_270 : Covered 270 283 := combine (b:=277) c0_270 c0_277
private theorem c1_283 : Covered 283 296 := combine (b:=290) c0_283 c0_290
private theorem c1_296 : Covered 296 309 := combine (b:=303) c0_296 c0_303
private theorem c1_309 : Covered 309 321 := combine (b:=314) c0_309 c0_314
private theorem c1_321 : Covered 321 333 := combine (b:=327) c0_321 c0_327
private theorem c1_333 : Covered 333 344 := combine (b:=338) c0_333 c0_338
private theorem c1_344 : Covered 344 353 := combine (b:=349) c0_344 c0_349
private theorem c1_353 : Covered 353 363 := combine (b:=358) c0_353 c0_358
private theorem c1_363 : Covered 363 372 := combine (b:=367) c0_363 c0_367
private theorem c1_372 : Covered 372 381 := combine (b:=377) c0_372 c0_377
private theorem c1_381 : Covered 381 390 := combine (b:=386) c0_381 c0_386
private theorem c1_390 : Covered 390 399 := combine (b:=395) c0_390 c0_395
private theorem c1_399 : Covered 399 409 := combine (b:=404) c0_399 c0_404
private theorem c1_409 : Covered 409 418 := combine (b:=414) c0_409 c0_414
private theorem c1_418 : Covered 418 426 := combine (b:=422) c0_418 c0_422
private theorem c1_426 : Covered 426 435 := combine (b:=431) c0_426 c0_431
private theorem c1_435 : Covered 435 443 := combine (b:=439) c0_435 c0_439
private theorem c1_443 : Covered 443 451 := combine (b:=447) c0_443 c0_447
private theorem c1_451 : Covered 451 459 := combine (b:=455) c0_451 c0_455
private theorem c1_459 : Covered 459 467 := combine (b:=463) c0_459 c0_463
private theorem c1_467 : Covered 467 475 := combine (b:=471) c0_467 c0_471
private theorem c1_475 : Covered 475 483 := combine (b:=479) c0_475 c0_479
private theorem c1_483 : Covered 483 491 := combine (b:=487) c0_483 c0_487
private theorem c1_491 : Covered 491 497 := combine (b:=494) c0_491 c0_494
private theorem c1_497 : Covered 497 503 := combine (b:=501) c0_497 c0_501
private theorem c1_503 : Covered 503 509 := combine (b:=506) c0_503 c0_506
private theorem c1_509 : Covered 509 515 := combine (b:=513) c0_509 c0_513
private theorem c1_515 : Covered 515 522 := combine (b:=519) c0_515 c0_519
private theorem c1_522 : Covered 522 529 := combine (b:=525) c0_522 c0_525
private theorem c1_529 : Covered 529 534 := combine (b:=531) c0_529 c0_531
private theorem c1_534 : Covered 534 540 := combine (b:=537) c0_534 c0_537
private theorem c1_540 : Covered 540 547 := combine (b:=543) c0_540 c0_543
private theorem c1_547 : Covered 547 551 := combine (b:=549) c0_547 c0_549
private theorem c1_551 : Covered 551 556 := combine (b:=554) c0_551 c0_554
private theorem c1_556 : Covered 556 561 := combine (b:=558) c0_556 c0_558
private theorem c1_561 : Covered 561 565 := combine (b:=563) c0_561 c0_563
private theorem c1_565 : Covered 565 570 := combine (b:=568) c0_565 c0_568
private theorem c1_570 : Covered 570 575 := combine (b:=572) c0_570 c0_572
private theorem c1_575 : Covered 575 579 := combine (b:=577) c0_575 c0_577
private theorem c1_579 : Covered 579 584 := combine (b:=582) c0_579 c0_582
private theorem c1_584 : Covered 584 589 := combine (b:=586) c0_584 c0_586
private theorem c1_589 : Covered 589 593 := combine (b:=591) c0_589 c0_591
private theorem c1_593 : Covered 593 598 := combine (b:=596) c0_593 c0_596
private theorem c1_598 : Covered 598 602 := combine (b:=600) c0_598 c0_600
private theorem c1_602 : Covered 602 606 := combine (b:=604) c0_602 c0_604
private theorem c1_606 : Covered 606 611 := combine (b:=608) c0_606 c0_608
private theorem c1_611 : Covered 611 615 := combine (b:=613) c0_611 c0_613
private theorem c1_615 : Covered 615 619 := combine (b:=617) c0_615 c0_617
private theorem c1_619 : Covered 619 624 := combine (b:=621) c0_619 c0_621
private theorem c1_624 : Covered 624 628 := combine (b:=626) c0_624 c0_626
private theorem c1_628 : Covered 628 632 := combine (b:=630) c0_628 c0_630
private theorem c1_632 : Covered 632 636 := combine (b:=634) c0_632 c0_634
private theorem c1_636 : Covered 636 641 := combine (b:=639) c0_636 c0_639
private theorem c1_641 : Covered 641 645 := combine (b:=643) c0_641 c0_643
private theorem c1_645 : Covered 645 649 := combine (b:=647) c0_645 c0_647
private theorem c1_649 : Covered 649 654 := combine (b:=652) c0_649 c0_652
private theorem c1_654 : Covered 654 658 := combine (b:=656) c0_654 c0_656
private theorem c1_658 : Covered 658 662 := combine (b:=660) c0_658 c0_660
private theorem c1_662 : Covered 662 667 := combine (b:=664) c0_662 c0_664
private theorem c1_667 : Covered 667 671 := combine (b:=669) c0_667 c0_669
private theorem c1_671 : Covered 671 675 := combine (b:=673) c0_671 c0_673
private theorem c1_675 : Covered 675 680 := combine (b:=677) c0_675 c0_677
private theorem c1_680 : Covered 680 684 := combine (b:=682) c0_680 c0_682
private theorem c1_684 : Covered 684 688 := combine (b:=686) c0_684 c0_686
private theorem c1_688 : Covered 688 692 := combine (b:=690) c0_688 c0_690
private theorem c1_692 : Covered 692 697 := combine (b:=695) c0_692 c0_695
private theorem c1_697 : Covered 697 701 := combine (b:=699) c0_697 c0_699
private theorem c1_701 : Covered 701 705 := combine (b:=703) c0_701 c0_703
private theorem c1_705 : Covered 705 710 := combine (b:=708) c0_705 c0_708
private theorem c1_710 : Covered 710 714 := combine (b:=712) c0_710 c0_712
private theorem c1_714 : Covered 714 718 := combine (b:=716) c0_714 c0_716
private theorem c1_718 : Covered 718 723 := combine (b:=720) c0_718 c0_720
private theorem c1_723 : Covered 723 727 := combine (b:=725) c0_723 c0_725
private theorem c1_727 : Covered 727 731 := combine (b:=729) c0_727 c0_729
private theorem c1_731 : Covered 731 736 := combine (b:=733) c0_731 c0_733
private theorem c1_736 : Covered 736 740 := combine (b:=738) c0_736 c0_738
private theorem c1_740 : Covered 740 744 := combine (b:=742) c0_740 c0_742
private theorem c1_744 : Covered 744 748 := combine (b:=746) c0_744 c0_746
private theorem c1_748 : Covered 748 753 := combine (b:=751) c0_748 c0_751
private theorem c1_753 : Covered 753 757 := combine (b:=755) c0_753 c0_755
private theorem c1_757 : Covered 757 761 := combine (b:=759) c0_757 c0_759
private theorem c1_761 : Covered 761 766 := combine (b:=764) c0_761 c0_764
private theorem c1_766 : Covered 766 770 := combine (b:=768) c0_766 c0_768
private theorem c1_770 : Covered 770 774 := combine (b:=772) c0_770 c0_772
private theorem c1_774 : Covered 774 779 := combine (b:=776) c0_774 c0_776
private theorem c1_779 : Covered 779 782 := combine (b:=781) c0_779 (cover 781 1 test781)
private theorem c2_1 : Covered 1 130 := combine (b:=93) c1_1 c1_93
private theorem c2_130 : Covered 130 183 := combine (b:=159) c1_130 c1_159
private theorem c2_183 : Covered 183 222 := combine (b:=205) c1_183 c1_205
private theorem c2_222 : Covered 222 255 := combine (b:=239) c1_222 c1_239
private theorem c2_255 : Covered 255 283 := combine (b:=270) c1_255 c1_270
private theorem c2_283 : Covered 283 309 := combine (b:=296) c1_283 c1_296
private theorem c2_309 : Covered 309 333 := combine (b:=321) c1_309 c1_321
private theorem c2_333 : Covered 333 353 := combine (b:=344) c1_333 c1_344
private theorem c2_353 : Covered 353 372 := combine (b:=363) c1_353 c1_363
private theorem c2_372 : Covered 372 390 := combine (b:=381) c1_372 c1_381
private theorem c2_390 : Covered 390 409 := combine (b:=399) c1_390 c1_399
private theorem c2_409 : Covered 409 426 := combine (b:=418) c1_409 c1_418
private theorem c2_426 : Covered 426 443 := combine (b:=435) c1_426 c1_435
private theorem c2_443 : Covered 443 459 := combine (b:=451) c1_443 c1_451
private theorem c2_459 : Covered 459 475 := combine (b:=467) c1_459 c1_467
private theorem c2_475 : Covered 475 491 := combine (b:=483) c1_475 c1_483
private theorem c2_491 : Covered 491 503 := combine (b:=497) c1_491 c1_497
private theorem c2_503 : Covered 503 515 := combine (b:=509) c1_503 c1_509
private theorem c2_515 : Covered 515 529 := combine (b:=522) c1_515 c1_522
private theorem c2_529 : Covered 529 540 := combine (b:=534) c1_529 c1_534
private theorem c2_540 : Covered 540 551 := combine (b:=547) c1_540 c1_547
private theorem c2_551 : Covered 551 561 := combine (b:=556) c1_551 c1_556
private theorem c2_561 : Covered 561 570 := combine (b:=565) c1_561 c1_565
private theorem c2_570 : Covered 570 579 := combine (b:=575) c1_570 c1_575
private theorem c2_579 : Covered 579 589 := combine (b:=584) c1_579 c1_584
private theorem c2_589 : Covered 589 598 := combine (b:=593) c1_589 c1_593
private theorem c2_598 : Covered 598 606 := combine (b:=602) c1_598 c1_602
private theorem c2_606 : Covered 606 615 := combine (b:=611) c1_606 c1_611
private theorem c2_615 : Covered 615 624 := combine (b:=619) c1_615 c1_619
private theorem c2_624 : Covered 624 632 := combine (b:=628) c1_624 c1_628
private theorem c2_632 : Covered 632 641 := combine (b:=636) c1_632 c1_636
private theorem c2_641 : Covered 641 649 := combine (b:=645) c1_641 c1_645
private theorem c2_649 : Covered 649 658 := combine (b:=654) c1_649 c1_654
private theorem c2_658 : Covered 658 667 := combine (b:=662) c1_658 c1_662
private theorem c2_667 : Covered 667 675 := combine (b:=671) c1_667 c1_671
private theorem c2_675 : Covered 675 684 := combine (b:=680) c1_675 c1_680
private theorem c2_684 : Covered 684 692 := combine (b:=688) c1_684 c1_688
private theorem c2_692 : Covered 692 701 := combine (b:=697) c1_692 c1_697
private theorem c2_701 : Covered 701 710 := combine (b:=705) c1_701 c1_705
private theorem c2_710 : Covered 710 718 := combine (b:=714) c1_710 c1_714
private theorem c2_718 : Covered 718 727 := combine (b:=723) c1_718 c1_723
private theorem c2_727 : Covered 727 736 := combine (b:=731) c1_727 c1_731
private theorem c2_736 : Covered 736 744 := combine (b:=740) c1_736 c1_740
private theorem c2_744 : Covered 744 753 := combine (b:=748) c1_744 c1_748
private theorem c2_753 : Covered 753 761 := combine (b:=757) c1_753 c1_757
private theorem c2_761 : Covered 761 770 := combine (b:=766) c1_761 c1_766
private theorem c2_770 : Covered 770 779 := combine (b:=774) c1_770 c1_774
private theorem c3_1 : Covered 1 183 := combine (b:=130) c2_1 c2_130
private theorem c3_183 : Covered 183 255 := combine (b:=222) c2_183 c2_222
private theorem c3_255 : Covered 255 309 := combine (b:=283) c2_255 c2_283
private theorem c3_309 : Covered 309 353 := combine (b:=333) c2_309 c2_333
private theorem c3_353 : Covered 353 390 := combine (b:=372) c2_353 c2_372
private theorem c3_390 : Covered 390 426 := combine (b:=409) c2_390 c2_409
private theorem c3_426 : Covered 426 459 := combine (b:=443) c2_426 c2_443
private theorem c3_459 : Covered 459 491 := combine (b:=475) c2_459 c2_475
private theorem c3_491 : Covered 491 515 := combine (b:=503) c2_491 c2_503
private theorem c3_515 : Covered 515 540 := combine (b:=529) c2_515 c2_529
private theorem c3_540 : Covered 540 561 := combine (b:=551) c2_540 c2_551
private theorem c3_561 : Covered 561 579 := combine (b:=570) c2_561 c2_570
private theorem c3_579 : Covered 579 598 := combine (b:=589) c2_579 c2_589
private theorem c3_598 : Covered 598 615 := combine (b:=606) c2_598 c2_606
private theorem c3_615 : Covered 615 632 := combine (b:=624) c2_615 c2_624
private theorem c3_632 : Covered 632 649 := combine (b:=641) c2_632 c2_641
private theorem c3_649 : Covered 649 667 := combine (b:=658) c2_649 c2_658
private theorem c3_667 : Covered 667 684 := combine (b:=675) c2_667 c2_675
private theorem c3_684 : Covered 684 701 := combine (b:=692) c2_684 c2_692
private theorem c3_701 : Covered 701 718 := combine (b:=710) c2_701 c2_710
private theorem c3_718 : Covered 718 736 := combine (b:=727) c2_718 c2_727
private theorem c3_736 : Covered 736 753 := combine (b:=744) c2_736 c2_744
private theorem c3_753 : Covered 753 770 := combine (b:=761) c2_753 c2_761
private theorem c3_770 : Covered 770 782 := combine (b:=779) c2_770 c1_779
private theorem c4_1 : Covered 1 255 := combine (b:=183) c3_1 c3_183
private theorem c4_255 : Covered 255 353 := combine (b:=309) c3_255 c3_309
private theorem c4_353 : Covered 353 426 := combine (b:=390) c3_353 c3_390
private theorem c4_426 : Covered 426 491 := combine (b:=459) c3_426 c3_459
private theorem c4_491 : Covered 491 540 := combine (b:=515) c3_491 c3_515
private theorem c4_540 : Covered 540 579 := combine (b:=561) c3_540 c3_561
private theorem c4_579 : Covered 579 615 := combine (b:=598) c3_579 c3_598
private theorem c4_615 : Covered 615 649 := combine (b:=632) c3_615 c3_632
private theorem c4_649 : Covered 649 684 := combine (b:=667) c3_649 c3_667
private theorem c4_684 : Covered 684 718 := combine (b:=701) c3_684 c3_701
private theorem c4_718 : Covered 718 753 := combine (b:=736) c3_718 c3_736
private theorem c4_753 : Covered 753 782 := combine (b:=770) c3_753 c3_770
private theorem c5_1 : Covered 1 353 := combine (b:=255) c4_1 c4_255
private theorem c5_353 : Covered 353 491 := combine (b:=426) c4_353 c4_426
private theorem c5_491 : Covered 491 579 := combine (b:=540) c4_491 c4_540
private theorem c5_579 : Covered 579 649 := combine (b:=615) c4_579 c4_615
private theorem c5_649 : Covered 649 718 := combine (b:=684) c4_649 c4_684
private theorem c5_718 : Covered 718 782 := combine (b:=753) c4_718 c4_753
private theorem c6_1 : Covered 1 491 := combine (b:=353) c5_1 c5_353
private theorem c6_491 : Covered 491 649 := combine (b:=579) c5_491 c5_579
private theorem c6_649 : Covered 649 782 := combine (b:=718) c5_649 c5_718
private theorem c7_1 : Covered 1 649 := combine (b:=491) c6_1 c6_491
private theorem c8_1 : Covered 1 782 := combine (b:=649) c7_1 c6_649

theorem verified : Covered 1 782 := c8_1

theorem h4 : ∀ d w : Nat, 4 ≤ d → 1 ≤ w → w ≤ 781 → 1600*w ≤ d^2 → d^2 ≤ 900*w^3 →
    ∀ x : Nat, x ≤ 2^48 →
      let e := distance (2940*w*x^2+3920*d^2)
        (784*(d^2)^2+1540*d^2*w+475*w^2+1820*w+3136)
      0 < e → 900*w^3 < e*d^2 :=
  result verified

end PascalIntervals

theorem OMA.solution : OMA.R_oeis_a062730_R2_H1_R2.H4 :=
  PascalIntervals.h4
