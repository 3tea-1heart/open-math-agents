import OMAStatements.S_mo_384366

open OMA.S_mo_384366

private def disc (f : Form) := 4*f.1*f.2.2 - f.2.1^2

private theorem disc_same {f g : Form} (h : proper f g) : disc f = disc g := by
  obtain ⟨p,q,r,s,hd,h1,h2,h3⟩ := h
  unfold disc
  rw [h1,h2,h3]
  unfold value
  linear_combination -(4*f.1*f.2.2-f.2.1^2)*(p*s-q*r+1)*hd

private def modValue (n : ℕ) [NeZero n] (f : Form) (x y : ZMod n) : ZMod n :=
  (f.1 : ZMod n)*x^2 + (f.2.1 : ZMod n)*x*y + (f.2.2 : ZMod n)*y^2

private theorem eliminate {a m c d : ℤ} {f : Form} {n : ℕ} [NeZero n] {R : List (ZMod n)}
    (hr : ∀ x y, modValue n f x y ∈ R)
    (hval : ∃ x y, a = value f x y) (hval' : ∃ x y, a*c = value f x y)
    (he : 4*a^2 = m^2*c+d) {D : ℤ} (prod : c*d = D) (hc : 0 < c)
    (u v : ℤ) (e : c.toNat = u.toNat) (hu : 0 < u := by decide)
    (hp : u * v = D := by decide)
    (h : ∀ a ∈ R, a*(u : ZMod n) ∈ R → ∀ m : ZMod n,
      4*a^2 ≠ m^2*(u : ZMod n)+(v : ZMod n) := by decide) : False := by
  have ec : c = u := by omega
  subst c
  have ed : d = v := mul_left_cancel₀ hu.ne' (prod.trans hp.symm)
  subst d
  obtain ⟨x,y,ha⟩ := hval
  obtain ⟨y₁,y₂,hac⟩ := hval'
  have mem (x y : ℤ) : ((value f x y : ℤ) : ZMod n) ∈ R := by
    simpa [modValue, value] using hr (x : ZMod n) (y : ZMod n)
  have h' := h (a : ZMod n) (ha ▸ mem x y) (by simpa using (hac ▸ mem y₁ y₂ : ((a*u : ℤ) : ZMod n) ∈ R)) (m : ZMod n)
  exact h' (by exact_mod_cast congrArg (fun t : ℤ => (t : ZMod n)) he)

private theorem pell_residue (a : ℤ) (h : (2*a)%3=2) : (a : ZMod 3) = 1 := by
  have he : (2 : ZMod 3) * (a : ZMod 3) = 2 := by
    have eq : ((2*a : ℤ) : ZMod 3) = ((2:ℤ) : ZMod 3) :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr (show (2*a)%3 = (2:ℤ)%3 from h)
    simpa using eq
  exact (by decide : ∀ u : ZMod 3, 2*u=2 → u=1) _ he

private theorem pell14 (n : ℕ) (X : ℤ) (hx : 0 < X)
    (he : X^2-390*(n : ℤ)^2=4) : X % 3 = 2 := by
  induction n using Nat.strong_induction_on generalizing X with
  | h n ih =>
    by_cases hn : n < 8
    · interval_cases n
      · norm_num at he
        have lo : (2 : ℤ) ≤ X := by nlinarith
        have hi : X ≤ (2 : ℤ) := by nlinarith
        omega
      · norm_num at he
        by_cases small : X ≤ 19
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ 19-X by omega) (show (0:ℤ) ≤ 19+X by omega)]
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ X-20 by omega) (show (0:ℤ) ≤ X+20 by omega)]
      · norm_num at he
        by_cases small : X ≤ 39
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ 39-X by omega) (show (0:ℤ) ≤ 39+X by omega)]
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ X-40 by omega) (show (0:ℤ) ≤ X+40 by omega)]
      · norm_num at he
        by_cases small : X ≤ 59
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ 59-X by omega) (show (0:ℤ) ≤ 59+X by omega)]
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ X-60 by omega) (show (0:ℤ) ≤ X+60 by omega)]
      · norm_num at he
        by_cases small : X ≤ 79
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ 79-X by omega) (show (0:ℤ) ≤ 79+X by omega)]
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ X-80 by omega) (show (0:ℤ) ≤ X+80 by omega)]
      · norm_num at he
        by_cases small : X ≤ 98
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ 98-X by omega) (show (0:ℤ) ≤ 98+X by omega)]
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ X-99 by omega) (show (0:ℤ) ≤ X+99 by omega)]
      · norm_num at he
        by_cases small : X ≤ 118
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ 118-X by omega) (show (0:ℤ) ≤ 118+X by omega)]
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ X-119 by omega) (show (0:ℤ) ≤ X+119 by omega)]
      · norm_num at he
        by_cases small : X ≤ 138
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ 138-X by omega) (show (0:ℤ) ≤ 138+X by omega)]
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ X-139 by omega) (show (0:ℤ) ≤ X+139 by omega)]
    · let Y : ℤ := n
      let Z := 79*Y-4*X
      let W := 79*X-1560*Y
      have hy : 8 ≤ Y := by dsimp [Y]; omega
      change X^2 - 390*Y^2 = 4 at he
      have hz : 0 ≤ Z := by
        dsimp [Z]
        by_contra! contra
        nlinarith [mul_pos (show 0 < 4*X-79*Y by omega) (show 0 < 4*X+79*Y by omega), mul_nonneg (show 0 ≤ Y-8 by omega) (show 0 ≤ Y+8 by omega)]
      have hzlt : Z < Y := by
        dsimp [Z]
        by_contra! contra
        nlinarith [mul_nonneg (show 0 ≤ (79-1)*Y-4*X by linarith) (show 0 ≤ (79-1)*Y+4*X by linarith)]
      have hw : 0 < W := by
        dsimp [W]
        by_contra! contra
        nlinarith [mul_nonneg (show 0 ≤ 1560*Y-79*X by linarith) (show 0 ≤ 1560*Y+79*X by linarith)]
      have he' : W^2 - 390*Z^2 = 4 := by dsimp [W,Z]; linear_combination he
      have hh := ih Z.toNat (by dsimp [Y] at hzlt; omega) W hw (by simpa [Int.toNat_of_nonneg hz] using he')
      dsimp [W] at hh
      omega

private def vals14_3 : List (ZMod 3) := [0,2]
private theorem repr14_3 : ∀ x y, modValue 3 (14,8,29) x y ∈ vals14_3 := by decide
private def vals14_4 : List (ZMod 4) := [0,1,2,3]
private theorem repr14_4 : ∀ x y, modValue 4 (14,8,29) x y ∈ vals14_4 := by decide
private def vals14_5 : List (ZMod 5) := [0,1,4]
private theorem repr14_5 : ∀ x y, modValue 5 (14,8,29) x y ∈ vals14_5 := by decide
private def vals14_9 : List (ZMod 9) := [0,2,5,6,8]
private theorem repr14_9 : ∀ x y, modValue 9 (14,8,29) x y ∈ vals14_9 := by decide
private def vals14_13 : List (ZMod 13) := [0,1,3,4,9,10,12]
private theorem repr14_13 : ∀ x y, modValue 13 (14,8,29) x y ∈ vals14_13 := by decide
private def vals14_16 : List (ZMod 16) := [0,2,3,4,5,8,11,12,13,14]
private theorem repr14_16 : ∀ x y, modValue 16 (14,8,29) x y ∈ vals14_16 := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3200000 in
private theorem not_nice14 : ¬ nice (14,8,29) := by
  rintro ⟨a,m,c,he⟩
  have hd := disc_same he
  change 4*14*29-8^2 = 4*a*(a*c)-(m*c)^2 at hd
  obtain ⟨p,q,r,s,hdet,hp,_,hq⟩ := he
  have hval : ∃ x y, a = value (14,8,29) x y := ⟨p,r,hp⟩
  have hval' : ∃ x y, a*c = value (14,8,29) x y := ⟨q,s,hq⟩
  change a = 14*p^2+8*p*r+29*r^2 at hp
  change a*c = 14*q^2+8*q*s+29*s^2 at hq
  have ha : 0 < a := by
    by_contra! h
    have hs : p ≠ 0 ∨ r ≠ 0 := by by_contra! e; simp [e.1,e.2] at hdet
    rcases hs with hn | hn <;> nlinarith [sq_nonneg (p+r),sq_nonneg p,sq_nonneg r,sq_pos_of_ne_zero hn]
  have hc : 0 < c := by
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos ha.le h
    have hs : q ≠ 0 ∨ s ≠ 0 := by by_contra! e; simp [e.1,e.2] at hdet
    rcases hs with hn | hn <;> nlinarith [sq_nonneg (q+s),sq_nonneg q,sq_nonneg s,sq_pos_of_ne_zero hn]
  let d := 4*a^2-m^2*c
  have heq : 4*a^2 = m^2*c+d := by dsimp [d]; ring
  have prod : c*d = 1560 := by dsimp [d]; nlinarith only [hd]
  have dpos : 0 < d := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hc.le h]
  have dv : c.toNat ∣ 1560 := by
    refine ⟨d.toNat, ?_⟩
    exact_mod_cast (show (1560 : ℤ) = (c.toNat : ℤ) * (d.toNat : ℤ) by simpa [Int.toNat_of_nonneg hc.le,Int.toNat_of_nonneg dpos.le] using prod.symm)
  have hdiv : c.toNat ∈ (1560 : ℕ).divisors := Nat.mem_divisors.mpr ⟨dv, by decide⟩
  rw [show (1560 : ℕ).divisors = {1,2,3,4,5,6,8,10,12,13,15,20,24,26,30,39,40,52,60,65,78,104,120,130,156,195,260,312,390,520,780,1560} by decide] at hdiv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdiv
  rcases hdiv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact eliminate repr14_16 hval hval' heq prod hc 1 1560 h
  · exact eliminate repr14_9 hval hval' heq prod hc 2 780 h
  · exact eliminate repr14_16 hval hval' heq prod hc 3 520 h
  · exact eliminate repr14_4 hval hval' heq prod hc 4 390 h
  · exact eliminate repr14_5 hval hval' heq prod hc 5 312 h
  · exact eliminate repr14_3 hval hval' heq prod hc 6 260 h
  · exact eliminate repr14_4 hval hval' heq prod hc 8 195 h
  · exact eliminate repr14_5 hval hval' heq prod hc 10 156 h
  · exact eliminate repr14_4 hval hval' heq prod hc 12 130 h
  · exact eliminate repr14_13 hval hval' heq prod hc 13 120 h
  · exact eliminate repr14_3 hval hval' heq prod hc 15 104 h
  · exact eliminate repr14_4 hval hval' heq prod hc 20 78 h
  · exact eliminate repr14_3 hval hval' heq prod hc 24 65 h
  · exact eliminate repr14_9 hval hval' heq prod hc 26 60 h
  · exact eliminate repr14_5 hval hval' heq prod hc 30 52 h
  · exact eliminate repr14_13 hval hval' heq prod hc 39 40 h
  · exact eliminate repr14_4 hval hval' heq prod hc 40 39 h
  · exact eliminate repr14_4 hval hval' heq prod hc 52 30 h
  · exact eliminate repr14_3 hval hval' heq prod hc 60 26 h
  · exact eliminate repr14_9 hval hval' heq prod hc 65 24 h
  · exact eliminate repr14_3 hval hval' heq prod hc 78 20 h
  · exact eliminate repr14_4 hval hval' heq prod hc 104 15 h
  · exact eliminate repr14_4 hval hval' heq prod hc 120 13 h
  · exact eliminate repr14_5 hval hval' heq prod hc 130 12 h
  · exact eliminate repr14_4 hval hval' heq prod hc 156 10 h
  · exact eliminate repr14_3 hval hval' heq prod hc 195 8 h
  · exact eliminate repr14_4 hval hval' heq prod hc 260 6 h
  · exact eliminate repr14_3 hval hval' heq prod hc 312 5 h
  · have ec : c = 390 := by omega
    subst c
    have ed : d = 4 := by linarith only [prod]
    rw [ed] at heq
    have h := pell14 m.natAbs (2*a) (by omega) (by rw [Int.natCast_natAbs, sq_abs]; nlinarith only [heq])
    have hm : ((a : ℤ) : ZMod 3) ≠ 1 := by
      have v : ((value (14,8,29) p r : ℤ) : ZMod 3) ∈ vals14_3 := by
        simpa [value, modValue] using repr14_3 (p : ZMod 3) (r : ZMod 3)
      have ha' : a = value (14,8,29) p r := hp
      rw [← ha'] at v
      intro bad
      rw [bad] at v
      exact (by decide : (1 : ZMod 3) ∉ vals14_3) v
    apply hm
    exact pell_residue a h
  · exact eliminate repr14_4 hval hval' heq prod hc 520 3 h
  · exact eliminate repr14_3 hval hval' heq prod hc 780 2 h
  · exact eliminate repr14_4 hval hval' heq prod hc 1560 1 h
private theorem pell9 (n : ℕ) (X : ℤ) (hx : 0 < X)
    (he : X^2-90*(n : ℤ)^2=4) : X % 3 = 2 := by
  induction n using Nat.strong_induction_on generalizing X with
  | h n ih =>
    by_cases hn : n < 4
    · interval_cases n
      · norm_num at he
        have lo : (2 : ℤ) ≤ X := by nlinarith
        have hi : X ≤ (2 : ℤ) := by nlinarith
        omega
      · norm_num at he
        by_cases small : X ≤ 9
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ 9-X by omega) (show (0:ℤ) ≤ 9+X by omega)]
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ X-10 by omega) (show (0:ℤ) ≤ X+10 by omega)]
      · norm_num at he
        by_cases small : X ≤ 19
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ 19-X by omega) (show (0:ℤ) ≤ 19+X by omega)]
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ X-20 by omega) (show (0:ℤ) ≤ X+20 by omega)]
      · norm_num at he
        by_cases small : X ≤ 28
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ 28-X by omega) (show (0:ℤ) ≤ 28+X by omega)]
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ X-29 by omega) (show (0:ℤ) ≤ X+29 by omega)]
    · let Y : ℤ := n
      let Z := 19*Y-2*X
      let W := 19*X-180*Y
      have hy : 4 ≤ Y := by dsimp [Y]; omega
      change X^2 - 90*Y^2 = 4 at he
      have hz : 0 ≤ Z := by
        dsimp [Z]
        by_contra! contra
        nlinarith [mul_pos (show 0 < 2*X-19*Y by omega) (show 0 < 2*X+19*Y by omega), mul_nonneg (show 0 ≤ Y-4 by omega) (show 0 ≤ Y+4 by omega)]
      have hzlt : Z < Y := by
        dsimp [Z]
        by_contra! contra
        nlinarith [mul_nonneg (show 0 ≤ (19-1)*Y-2*X by linarith) (show 0 ≤ (19-1)*Y+2*X by linarith)]
      have hw : 0 < W := by
        dsimp [W]
        by_contra! contra
        nlinarith [mul_nonneg (show 0 ≤ 180*Y-19*X by linarith) (show 0 ≤ 180*Y+19*X by linarith)]
      have he' : W^2 - 90*Z^2 = 4 := by dsimp [W,Z]; linear_combination he
      have hh := ih Z.toNat (by dsimp [Y] at hzlt; omega) W hw (by simpa [Int.toNat_of_nonneg hz] using he')
      dsimp [W] at hh
      omega

private def vals9_3 : List (ZMod 3) := [0,2]
private theorem repr9_3 : ∀ x y, modValue 3 (9,6,11) x y ∈ vals9_3 := by decide
private def vals9_4 : List (ZMod 4) := [0,1,2,3]
private theorem repr9_4 : ∀ x y, modValue 4 (9,6,11) x y ∈ vals9_4 := by decide
private def vals9_5 : List (ZMod 5) := [0,1,4]
private theorem repr9_5 : ∀ x y, modValue 5 (9,6,11) x y ∈ vals9_5 := by decide
private def vals9_9 : List (ZMod 9) := [0,2,5,8]
private theorem repr9_9 : ∀ x y, modValue 9 (9,6,11) x y ∈ vals9_9 := by decide
private def vals9_16 : List (ZMod 16) := [0,1,3,4,8,9,10,11,12,14]
private theorem repr9_16 : ∀ x y, modValue 16 (9,6,11) x y ∈ vals9_16 := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3200000 in
private theorem not_nice9 : ¬ nice (9,6,11) := by
  rintro ⟨a,m,c,he⟩
  have hd := disc_same he
  change 4*9*11-6^2 = 4*a*(a*c)-(m*c)^2 at hd
  obtain ⟨p,q,r,s,hdet,hp,_,hq⟩ := he
  have hval : ∃ x y, a = value (9,6,11) x y := ⟨p,r,hp⟩
  have hval' : ∃ x y, a*c = value (9,6,11) x y := ⟨q,s,hq⟩
  change a = 9*p^2+6*p*r+11*r^2 at hp
  change a*c = 9*q^2+6*q*s+11*s^2 at hq
  have ha : 0 < a := by
    by_contra! h
    have hs : p ≠ 0 ∨ r ≠ 0 := by by_contra! e; simp [e.1,e.2] at hdet
    rcases hs with hn | hn <;> nlinarith [sq_nonneg (p+r),sq_nonneg p,sq_nonneg r,sq_pos_of_ne_zero hn]
  have hc : 0 < c := by
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos ha.le h
    have hs : q ≠ 0 ∨ s ≠ 0 := by by_contra! e; simp [e.1,e.2] at hdet
    rcases hs with hn | hn <;> nlinarith [sq_nonneg (q+s),sq_nonneg q,sq_nonneg s,sq_pos_of_ne_zero hn]
  let d := 4*a^2-m^2*c
  have heq : 4*a^2 = m^2*c+d := by dsimp [d]; ring
  have prod : c*d = 360 := by dsimp [d]; nlinarith only [hd]
  have dpos : 0 < d := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hc.le h]
  have dv : c.toNat ∣ 360 := by
    refine ⟨d.toNat, ?_⟩
    exact_mod_cast (show (360 : ℤ) = (c.toNat : ℤ) * (d.toNat : ℤ) by simpa [Int.toNat_of_nonneg hc.le,Int.toNat_of_nonneg dpos.le] using prod.symm)
  have hdiv : c.toNat ∈ (360 : ℕ).divisors := Nat.mem_divisors.mpr ⟨dv, by decide⟩
  rw [show (360 : ℕ).divisors = {1,2,3,4,5,6,8,9,10,12,15,18,20,24,30,36,40,45,60,72,90,120,180,360} by decide] at hdiv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdiv
  rcases hdiv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact eliminate repr9_16 hval hval' heq prod hc 1 360 h
  · exact eliminate repr9_16 hval hval' heq prod hc 2 180 h
  · exact eliminate repr9_9 hval hval' heq prod hc 3 120 h
  · exact eliminate repr9_4 hval hval' heq prod hc 4 90 h
  · exact eliminate repr9_5 hval hval' heq prod hc 5 72 h
  · exact eliminate repr9_9 hval hval' heq prod hc 6 60 h
  · exact eliminate repr9_4 hval hval' heq prod hc 8 45 h
  · exact eliminate repr9_16 hval hval' heq prod hc 9 40 h
  · exact eliminate repr9_5 hval hval' heq prod hc 10 36 h
  · exact eliminate repr9_4 hval hval' heq prod hc 12 30 h
  · exact eliminate repr9_9 hval hval' heq prod hc 15 24 h
  · exact eliminate repr9_3 hval hval' heq prod hc 18 20 h
  · exact eliminate repr9_4 hval hval' heq prod hc 20 18 h
  · exact eliminate repr9_4 hval hval' heq prod hc 24 15 h
  · exact eliminate repr9_5 hval hval' heq prod hc 30 12 h
  · exact eliminate repr9_4 hval hval' heq prod hc 36 10 h
  · exact eliminate repr9_4 hval hval' heq prod hc 40 9 h
  · exact eliminate repr9_3 hval hval' heq prod hc 45 8 h
  · exact eliminate repr9_4 hval hval' heq prod hc 60 6 h
  · exact eliminate repr9_3 hval hval' heq prod hc 72 5 h
  · have ec : c = 90 := by omega
    subst c
    have ed : d = 4 := by linarith only [prod]
    rw [ed] at heq
    have h := pell9 m.natAbs (2*a) (by omega) (by rw [Int.natCast_natAbs, sq_abs]; nlinarith only [heq])
    have hm : ((a : ℤ) : ZMod 3) ≠ 1 := by
      have v : ((value (9,6,11) p r : ℤ) : ZMod 3) ∈ vals9_3 := by
        simpa [value, modValue] using repr9_3 (p : ZMod 3) (r : ZMod 3)
      have ha' : a = value (9,6,11) p r := hp
      rw [← ha'] at v
      intro bad
      rw [bad] at v
      exact (by decide : (1 : ZMod 3) ∉ vals9_3) v
    apply hm
    exact pell_residue a h
  · exact eliminate repr9_4 hval hval' heq prod hc 120 3 h
  · exact eliminate repr9_3 hval hval' heq prod hc 180 2 h
  · exact eliminate repr9_4 hval hval' heq prod hc 360 1 h


private theorem four14 : orderFour (14,8,29) := by
  refine ⟨29, 514, 79, ⟨195, -11, by norm_num⟩,
    ⟨0,-1,1,9, by norm_num [value]⟩,
    ⟨13,-4,-42,13, by norm_num [value]⟩, ?_⟩
  rintro ⟨x,y,h⟩
  let X := (7 : ℤ)*x+(2)*y
  let Y := (3 : ℤ)*x+(1)*y
  have eq : 10*X^2+39*Y^2=1 := by
    dsimp [X,Y]
    change (29:ℤ)^2*x^2+(514:ℤ)*x*y+79*y^2=1 at h
    linear_combination h
  by_cases hn : X = 0
  · rw [hn] at eq
    omega
  · nlinarith [sq_pos_of_ne_zero hn,sq_nonneg Y]


private theorem four9 : orderFour (9,6,11) := by
  refine ⟨11, -94, 19, ⟨-17, -2, by norm_num⟩,
    ⟨0,-1,1,-4, by norm_num [value]⟩,
    ⟨5,2,12,5, by norm_num [value]⟩, ?_⟩
  rintro ⟨x,y,h⟩
  let X := (3 : ℤ)*x+(-1)*y
  let Y := (-2 : ℤ)*x+(1)*y
  have eq : 9*X^2+10*Y^2=1 := by
    dsimp [X,Y]
    change (11:ℤ)^2*x^2+(-94:ℤ)*x*y+19*y^2=1 at h
    linear_combination h
  by_cases hn : X = 0
  · rw [hn] at eq
    omega
  · nlinarith [sq_pos_of_ne_zero hn,sq_nonneg Y]

theorem OMA.solution : type_of% @OMA.S_mo_384366.main := by
  refine ⟨four14, not_nice14, (9,6,11), ?_, four9, ?_, not_nice9⟩
  · intro x y h
    change 0 < 9*x^2+6*x*y+11*y^2
    rcases h with h | h <;> nlinarith [sq_nonneg (x+y), sq_nonneg x, sq_nonneg y, sq_pos_of_ne_zero h]
  intro he
  have hd := disc_same he
  norm_num [disc] at hd
