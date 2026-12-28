import OMAReductions.R_oeis_a402459_R3

-- Reduction oeis-a402459.R3.H2.R1 of step oeis-a402459.R3.H2
-- Credit: @PythonProgrammer77

namespace OMA.R_oeis_a402459_R3_H2_R1

/-
Source https://oeis.org/A402459 and the two-block formulation of
@mn4wdrvvbk-concorde in oeis-a402459.R3.  This treats precisely the
no-carry case H2 of that formulation, for total word length 2*n.

Three deductions are independent of any bound on the length.

* For q an odd power of 3 up to 3^n, put s = 1 + ((2*u-1) % q).
  Then q ≤ s^2 + 2.  Indeed 4*(u^2 % q) is at least 2*q - 2 and
  congruent to s^2 modulo q.  A smaller s^2 would leave just the
  multiples 2*q and 3*q for the difference, both impossible mod 4.
* With T = 3^n, d = T-u-x and e = T-u+x one has 2*d*e+1 = T^2.
  Write d = a*b with a dividing T-1 and b dividing T+1.  For either
  m = T ± 1, a common divisor of m and d has square dividing
  4*m*d - 2*d^2 - m^2.  Positivity and cancellation in that expression
  give upper bounds for a,b, hence also lower bounds via their product.
* Leading digits separate the two parities of n.  In the even case
  100*u^2 < 57*T, in the odd case 3*T < 4*u^2.

We also settle n ≤ 92 here.  Simultaneously lift residues of u from
width 3 through 46.  The next digit of 2*u-1 must differ from 2,
and the next digit of u^2 from 0.  When u stops growing we can test
the remaining upper digits of its square.  Only 7,20,412,3787 require
a final explicit check.  The recursion is checked in the kernel with
a cut at width 20.  All numerical and congruence restrictions below
are necessary conditions proved here.  H1 and H2 are still open.
-/

private lemma complement {x y m : ℕ} (hm : 0 < m) (hd : m ∣ x+y+1) :
    x % m + y % m + 1 = m := by
  have h : m ∣ x % m + y % m + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    exact Eq.trans (((Nat.mod_modEq x m).add (Nat.mod_modEq y m)).add_right 1)
      (Nat.mod_eq_zero_of_dvd hd)
  have a := Nat.mod_lt x hm
  have b := Nat.mod_lt y hm
  obtain ⟨k,hk⟩ := h
  rcases k with _|_|k
  · simp at hk
  · simpa using hk
  · rw [Nat.mul_succ, Nat.mul_succ] at hk
    omega

private lemma digit {x j : ℕ} :
    x % (3*3^j) / 3^j = x / 3^j % 3 := by
  rw [mul_comm 3, Nat.mod_mul_right_div_self]

private lemma readBlocks {n u : ℕ} (hu : u^2 < 3^n)
    (ha : ∀ i : ℕ, (2*u-1)/3^i%3 ≤ 1)
    (hb : ∀ i : ℕ, (3^n-1-u^2)/3^i%3 ≤ 1) :
    (∀ j : ℕ, (2*u-1) % (3*3^j) < 2*3^j) ∧
    (∀ j : ℕ, 3^j ≤ u^2 → 3^j ≤ u^2 % (3*3^j)) := by
  have h (x j : ℕ) (hx : x/3^j%3 ≤ 1) : x % (3*3^j) < 2*3^j := by
    rw [← digit] at hx
    rw [← Nat.div_lt_iff_lt_mul (by positivity : 0 < 3^j)]
    omega
  refine ⟨fun j => h _ _ (ha j), ?_⟩
  intro j hj
  have hjn : j < n := by
    by_contra! hn
    have := Nat.pow_le_pow_right (by decide : 0 < 3) hn
    omega
  have hd : 3*3^j ∣ u^2 + (3^n-1-u^2) + 1 := by
    rw [show u^2 + (3^n-1-u^2) + 1 = 3^n by omega, ← pow_succ']
    exact Nat.pow_dvd_pow 3 hjn
  have hc := complement (by positivity) hd
  have := h _ _ (hb j)
  omega

private lemma congruent {d u b : ℕ} (h : b = u % (3*d))
    (a : (2*u-1) % (3*d) < 2*d) (c : d ≤ u^2 % (3*d)) :
    (2*b-1) % (3*d) < 2*d ∧ d ≤ b*b % (3*d) := by
  have h1 : b ≡ u [MOD 3*d] := h ▸ Nat.mod_modEq u (3*d)
  have h2 : b*b % (3*d) = u^2 % (3*d) := by rw [sq]; exact h1.mul h1
  have h3 : b ≤ u := h ▸ Nat.mod_le _ _
  have h4 : 0 < b := by
    by_contra! he
    rw [show b=0 by omega,zero_mul,Nat.zero_mod] at h2
    omega
  have he : (2*b-1) % (3*d) = (2*u-1) % (3*d) :=
    Nat.ModEq.sub (by omega) (by omega) (h1.mul_left 2) (Nat.ModEq.refl _)
  rwa [he,h2, and_iff_right a]

private lemma child (u d : ℕ) (hd : 0 < d) :
    u % (3*d) = u%d ∨ u % (3*d) = u%d + d ∨ u % (3*d) = u%d + 2*d := by
  have h := Nat.mod_add_div (u % (3*d)) d
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_left d 3)] at h
  have hi : u%(3*d)/d < 3 := (Nat.div_lt_iff_lt_mul hd).mpr (Nat.mod_lt _ (by omega))
  interval_cases u % (3*d) / d <;> omega

private lemma residue {n u x : ℕ} (hn : 4 ≤ n) (hx : 3 ∣ x)
    (ha : ∀ j : ℕ, (2*u-1) % (3*3^j) < 2*3^j)
    (eq : 2*x^2 + 4*u*3^n = (3^n)^2 + 2*u^2 + 1) :
    ¬ 9 ∣ x ∧ (u%27 = 7 ∨ u%27 = 20) := by
  have test : ∀ r s : Fin 81, s.val % 3 = 0 →
      (2*r.val + 80)%81 < 54 → (2*r.val + 80)%27 < 18 →
      (2*s.val^2)%81 = (2*r.val^2+1)%81 →
      s.val % 9 ≠ 0 ∧ (r.val%27 = 7 ∨ r.val%27 = 20) := by decide +kernel
  have ht : 3^n ≡ 0 [MOD 81] := Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 3 hn)
  have hh : 2*x^2 ≡ 2*u^2+1 [MOD 81] := by
    have h₁ := (Nat.ModEq.refl (2*x^2)).add (ht.mul_left (4*u))
    have h₂ := ((ht.pow 2).add_right (2*u^2)).add_right 1
    rw [eq, mul_zero, add_zero] at h₁
    rw [zero_pow (by decide : 2 ≠ 0), zero_add] at h₂
    exact h₁.symm.trans h₂
  have hu : 0 < u := by
    by_contra! hu
    rw [show u=0 by omega] at hh
    have h₁ : 2*x^2 ≡ 2*0^2+1 [MOD 3] := hh.of_dvd (by decide)
    have h₂ : x ≡ 0 [MOD 3] := Nat.modEq_zero_iff_dvd.mpr hx
    have := ((h₂.pow 2).mul_left 2).symm.trans h₁
    exact absurd this (by decide)
  have he : (2*(u%81)+80)%81 = (2*u-1)%81 := by
    refine Eq.trans (((Nat.mod_modEq u 81).mul_left 2).add_right 80) ?_
    rw [show 2*u+80 = (2*u-1)+81 by omega,Nat.add_mod_right]
  have h₁ := ha 3
  have h₂ := ha 2
  have he' : (2*(u%81)+80)%27 = (2*u-1)%27 :=
    Nat.ModEq.of_dvd (by decide : 27 ∣ 81) he
  have hs : (x%81)%3 = 0 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 81),Nat.mod_eq_zero_of_dvd hx]
  have hk := test ⟨u%81, Nat.mod_lt _ (by decide)⟩ ⟨x%81,Nat.mod_lt _ (by decide)⟩
    hs (he.trans_lt h₁) (he'.trans_lt h₂)
    ((((Nat.mod_modEq x 81).pow 2).mul_left 2).trans
      (hh.trans ((((Nat.mod_modEq u 81).pow 2).mul_left 2).add_right 1).symm))
  dsimp only at hk
  rw [Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 81),
    Nat.mod_mod_of_dvd _ (by decide : 27 ∣ 81)] at hk
  exact ⟨fun h => hk.1 (Nat.mod_eq_zero_of_dvd h),hk.2⟩

private lemma join_check {u : ℕ} (hu : 27 ≤ u) (hu₁ : u%27 = 7 ∨ u%27 = 20)
    (F : (ℕ → Bool) → ℕ → ℕ → ℕ → Bool) (test : ℕ → Bool)
    (walk : ∀ (last : ℕ → Bool) (k j : ℕ), 3^j ≤ u →
      F last k (3^j) (u % 3^j) = true →
      3^(j+k) ≤ u ∧ last (u % 3^(j+k)) = true)
    (ha : F test 17 27 7 = true) (hb : F test 17 27 20 = true)
    (hc : ∀ x, test x = true → F (fun _ => true) 26 (3^20) x = true) :
    3^46 ≤ u := by
  have top : F test 17 27 (u%27) = true := by
    rcases hu₁ with h|h
    · rw [h]; exact ha
    · rw [h]; exact hb
  obtain ⟨ht,hs⟩ := walk test 17 3 hu top
  exact (walk (fun _ => true) 26 20 ht (hc _ hs)).1

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem head7 (F : (ℕ → Bool) → ℕ → ℕ → ℕ → Bool)
    (hF : F = (
  have high : ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g a => !Nat.beq a 0 && (Nat.beq (a%3) 0 || g (a/3)))
  have term := fun b e : ℕ =>
    Nat.beq b 7 || Nat.beq b 20 || Nat.beq b 412 || Nat.beq b 3787 || high 48 (b*b/e)
  have tree : (ℕ → Bool) → ℕ → ℕ → ℕ → Bool := fun last =>
    Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ => last)
      (fun _ g d a =>
        have e := 3*d
        have part := fun b =>
          Nat.ble (2*d) ((2*b-1)%e) || Nat.ble (b*b%e) (d-1) ||
            (term b e && g e b)
        part a && part (a+d) && part (a+2*d))
  tree))
    (test : ℕ → Bool) (ht : test = (fun z => (Nat.beq z 64672189 || Nat.beq z 65380777 || Nat.beq z 71748322 || Nat.beq z 72643804 ||
      Nat.beq z 86979589 || Nat.beq z 193812352 || Nat.beq z 223573048 || Nat.beq z 224932241 ||
      Nat.beq z 283094440 || Nat.beq z 290180320 || Nat.beq z 589204456 || Nat.beq z 591507367 ||
      Nat.beq z 603540241 || Nat.beq z 676801433 || Nat.beq z 677155727 || Nat.beq z 840221755 ||
      Nat.beq z 846589300 || Nat.beq z 847484782 || Nat.beq z 849787693 || Nat.beq z 861820567 ||
      Nat.beq z 1744289255 || Nat.beq z 1751465923 || Nat.beq z 1753768834 || Nat.beq z 1810365086 ||
      Nat.beq z 1815258526 || Nat.beq z 1816301725 || Nat.beq z 1832776396 || Nat.beq z 1839062900 ||
      Nat.beq z 1839862276 || Nat.beq z 1937988592 || Nat.beq z 1968557357 || Nat.beq z 2002569581 ||
      Nat.beq z 2008850767 || Nat.beq z 2009746249 || Nat.beq z 2012049160 || Nat.beq z 2325409081 ||
      Nat.beq z 2346856990 || Nat.beq z 2389903711 || Nat.beq z 2389990070 || Nat.beq z 2411502523 ||
      Nat.beq z 2418601525 || Nat.beq z 2518335286 || Nat.beq z 2528609812 || Nat.beq z 2542159343 ||
      Nat.beq z 2548095982 || Nat.beq z 2585580041 || Nat.beq z 2607617374 || Nat.beq z 2614703254))) :
  F test 17 27 7 = true := by
  subst F test
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem head20 (F : (ℕ → Bool) → ℕ → ℕ → ℕ → Bool)
    (hF : F = (
  have high : ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g a => !Nat.beq a 0 && (Nat.beq (a%3) 0 || g (a/3)))
  have term := fun b e : ℕ =>
    Nat.beq b 7 || Nat.beq b 20 || Nat.beq b 412 || Nat.beq b 3787 || high 48 (b*b/e)
  have tree : (ℕ → Bool) → ℕ → ℕ → ℕ → Bool := fun last =>
    Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ => last)
      (fun _ g d a =>
        have e := 3*d
        have part := fun b =>
          Nat.ble (2*d) ((2*b-1)%e) || Nat.ble (b*b%e) (d-1) ||
            (term b e && g e b)
        part a && part (a+d) && part (a+2*d))
  tree))
    (test : ℕ → Bool) (ht : test = (fun z => (Nat.beq z 64672189 || Nat.beq z 65380777 || Nat.beq z 71748322 || Nat.beq z 72643804 ||
      Nat.beq z 86979589 || Nat.beq z 193812352 || Nat.beq z 223573048 || Nat.beq z 224932241 ||
      Nat.beq z 283094440 || Nat.beq z 290180320 || Nat.beq z 589204456 || Nat.beq z 591507367 ||
      Nat.beq z 603540241 || Nat.beq z 676801433 || Nat.beq z 677155727 || Nat.beq z 840221755 ||
      Nat.beq z 846589300 || Nat.beq z 847484782 || Nat.beq z 849787693 || Nat.beq z 861820567 ||
      Nat.beq z 1744289255 || Nat.beq z 1751465923 || Nat.beq z 1753768834 || Nat.beq z 1810365086 ||
      Nat.beq z 1815258526 || Nat.beq z 1816301725 || Nat.beq z 1832776396 || Nat.beq z 1839062900 ||
      Nat.beq z 1839862276 || Nat.beq z 1937988592 || Nat.beq z 1968557357 || Nat.beq z 2002569581 ||
      Nat.beq z 2008850767 || Nat.beq z 2009746249 || Nat.beq z 2012049160 || Nat.beq z 2325409081 ||
      Nat.beq z 2346856990 || Nat.beq z 2389903711 || Nat.beq z 2389990070 || Nat.beq z 2411502523 ||
      Nat.beq z 2418601525 || Nat.beq z 2518335286 || Nat.beq z 2528609812 || Nat.beq z 2542159343 ||
      Nat.beq z 2548095982 || Nat.beq z 2585580041 || Nat.beq z 2607617374 || Nat.beq z 2614703254))) :
  F test 17 27 20 = true := by
  subst F test
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem lower (F : (ℕ → Bool) → ℕ → ℕ → ℕ → Bool)
    (hF : F = (
  have high : ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g a => !Nat.beq a 0 && (Nat.beq (a%3) 0 || g (a/3)))
  have term := fun b e : ℕ =>
    Nat.beq b 7 || Nat.beq b 20 || Nat.beq b 412 || Nat.beq b 3787 || high 48 (b*b/e)
  have tree : (ℕ → Bool) → ℕ → ℕ → ℕ → Bool := fun last =>
    Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ => last)
      (fun _ g d a =>
        have e := 3*d
        have part := fun b =>
          Nat.ble (2*d) ((2*b-1)%e) || Nat.ble (b*b%e) (d-1) ||
            (term b e && g e b)
        part a && part (a+d) && part (a+2*d))
  tree))
    (test : ℕ → Bool) (ht : test = (fun z => (Nat.beq z 64672189 || Nat.beq z 65380777 || Nat.beq z 71748322 || Nat.beq z 72643804 ||
      Nat.beq z 86979589 || Nat.beq z 193812352 || Nat.beq z 223573048 || Nat.beq z 224932241 ||
      Nat.beq z 283094440 || Nat.beq z 290180320 || Nat.beq z 589204456 || Nat.beq z 591507367 ||
      Nat.beq z 603540241 || Nat.beq z 676801433 || Nat.beq z 677155727 || Nat.beq z 840221755 ||
      Nat.beq z 846589300 || Nat.beq z 847484782 || Nat.beq z 849787693 || Nat.beq z 861820567 ||
      Nat.beq z 1744289255 || Nat.beq z 1751465923 || Nat.beq z 1753768834 || Nat.beq z 1810365086 ||
      Nat.beq z 1815258526 || Nat.beq z 1816301725 || Nat.beq z 1832776396 || Nat.beq z 1839062900 ||
      Nat.beq z 1839862276 || Nat.beq z 1937988592 || Nat.beq z 1968557357 || Nat.beq z 2002569581 ||
      Nat.beq z 2008850767 || Nat.beq z 2009746249 || Nat.beq z 2012049160 || Nat.beq z 2325409081 ||
      Nat.beq z 2346856990 || Nat.beq z 2389903711 || Nat.beq z 2389990070 || Nat.beq z 2411502523 ||
      Nat.beq z 2418601525 || Nat.beq z 2518335286 || Nat.beq z 2528609812 || Nat.beq z 2542159343 ||
      Nat.beq z 2548095982 || Nat.beq z 2585580041 || Nat.beq z 2607617374 || Nat.beq z 2614703254))) (x : ℕ) (h : test x = true) :
  F (fun _ => true) 26 (3^20) x = true := by
  subst F test
  simp only [Bool.or_eq_true, Nat.beq_eq] at h
  rcases h with (((((((((((((((((((((((((((((((((((((((((((((((rfl|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)
  all_goals decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private lemma gap {u : ℕ} (hu : 27 ≤ u)
    (a : ∀ j : ℕ, (2*u-1) % (3*3^j) < 2*3^j)
    (b : ∀ j : ℕ, 3^j ≤ u^2 → 3^j ≤ u^2 % (3*3^j))
    (hu₁ : u%27 = 7 ∨ u%27 = 20)
    (hn₁ : u ≠ 412) (hn₂ : u ≠ 3787) : 3^46 ≤ u := by
  let high : ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g a => !Nat.beq a 0 && (Nat.beq (a%3) 0 || g (a/3)))
  let term := fun b e : ℕ =>
    Nat.beq b 7 || Nat.beq b 20 || Nat.beq b 412 || Nat.beq b 3787 || high 48 (b*b/e)
  let tree : (ℕ → Bool) → ℕ → ℕ → ℕ → Bool := fun last =>
    Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ => last)
      (fun _ g d a =>
        have e := 3*d
        have part := fun b =>
          Nat.ble (2*d) ((2*b-1)%e) || Nat.ble (b*b%e) (d-1) ||
            (term b e && g e b)
        part a && part (a+d) && part (a+2*d))
  have high_ok (k j : ℕ) : high k (u*u/3^j) = false := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih =>
      let q := u*u/3^j
      change (!Nat.beq q 0 && (Nat.beq (q%3) 0 || high k (q/3))) = false
      by_cases h : q = 0
      · rw [h]; rfl
      have ht : 3^j ≤ u^2 := by
        rw [sq]
        exact le_of_not_gt (fun hh => h (Nat.div_eq_of_lt hh))
      have hq : q%3 ≠ 0 := by
        dsimp [q]
        rw [← sq, ← digit]
        exact (Nat.div_pos (b j ht) (by positivity)).ne'
      have hr : high k (q/3) = false := by
        dsimp [q]
        rw [Nat.div_div_eq_div_mul, ← pow_succ]
        exact ih (j+1)
      have hq' : Nat.beq (q%3) 0 = false := by
        apply Bool.eq_false_iff.mpr
        intro hbad
        rw [Nat.beq_eq] at hbad
        exact hq hbad
      rw [hq',hr]
      simp
  have walk (last : ℕ → Bool) (k j : ℕ) (hj : 3^j ≤ u)
      (ht : tree last k (3^j) (u % 3^j) = true) :
      3^(j+k) ≤ u ∧ last (u % 3^(j+k)) = true := by
    induction k generalizing j with
    | zero => exact ⟨hj,ht⟩
    | succ k ih =>
      let d := 3^j
      let e := 3*d
      let c := u % d
      let s := u % e
      let P := fun z => Nat.ble (2*d) ((2*z-1)%e) || Nat.ble (z*z%e) (d-1) ||
          (term z e && tree last k e z)
      change (P c && P (c+d) && P (c+2*d)) = true at ht
      rw [Bool.and_eq_true,Bool.and_eq_true] at ht
      have hd : 0 < d := by unfold d; positivity
      have hs : P s = true := by
        rcases child u d hd with h|h|h
        · unfold s e; rw [h];exact ht.1.1
        · unfold s e; rw [h];exact ht.1.2
        · unfold s e; rw [h];exact ht.2
      obtain ⟨h₁,h₂⟩ := congruent (u:=u) (b:=s) (d:=d) rfl (a j)
        (b j (by rw [sq]; exact hj.trans (Nat.le_mul_of_pos_left _ (by omega))))
      change (2*s-1)%e < 2*d at h₁
      change d ≤ s*s%e at h₂
      simp only [P, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hs
      obtain ⟨he,hg⟩ := hs.resolve_left (by omega)
      have ep : e = 3^(j+1) := (pow_succ' 3 j).symm
      have hle : e ≤ u := by
        by_contra! hl
        have se : s = u := Nat.mod_eq_of_lt hl
        rw [se,ep] at he
        unfold term at he
        rw [high_ok 48 (j+1)] at he
        simp only [Bool.or_eq_true, Nat.beq_eq, Bool.false_eq_true] at he
        rcases he with (((h|h)|h)|h)|h <;> first | contradiction | omega
      rw [show j+k.succ = (j+1)+k by omega]
      rw [ep] at hle
      apply ih (j+1) hle
      rw [← ep]
      exact hg

  let test := fun z => (Nat.beq z 64672189 || Nat.beq z 65380777 || Nat.beq z 71748322 || Nat.beq z 72643804 ||
      Nat.beq z 86979589 || Nat.beq z 193812352 || Nat.beq z 223573048 || Nat.beq z 224932241 ||
      Nat.beq z 283094440 || Nat.beq z 290180320 || Nat.beq z 589204456 || Nat.beq z 591507367 ||
      Nat.beq z 603540241 || Nat.beq z 676801433 || Nat.beq z 677155727 || Nat.beq z 840221755 ||
      Nat.beq z 846589300 || Nat.beq z 847484782 || Nat.beq z 849787693 || Nat.beq z 861820567 ||
      Nat.beq z 1744289255 || Nat.beq z 1751465923 || Nat.beq z 1753768834 || Nat.beq z 1810365086 ||
      Nat.beq z 1815258526 || Nat.beq z 1816301725 || Nat.beq z 1832776396 || Nat.beq z 1839062900 ||
      Nat.beq z 1839862276 || Nat.beq z 1937988592 || Nat.beq z 1968557357 || Nat.beq z 2002569581 ||
      Nat.beq z 2008850767 || Nat.beq z 2009746249 || Nat.beq z 2012049160 || Nat.beq z 2325409081 ||
      Nat.beq z 2346856990 || Nat.beq z 2389903711 || Nat.beq z 2389990070 || Nat.beq z 2411502523 ||
      Nat.beq z 2418601525 || Nat.beq z 2518335286 || Nat.beq z 2528609812 || Nat.beq z 2542159343 ||
      Nat.beq z 2548095982 || Nat.beq z 2585580041 || Nat.beq z 2607617374 || Nat.beq z 2614703254)
  exact join_check hu hu₁ tree test walk (head7 tree rfl test rfl)
    (head20 tree rfl test rfl) (lower tree rfl test rfl)

private lemma fixedPower {u n j : ℕ} (hl : u^2 < 3^n) (hr : 3^n ≤ 2*u^2+1)
    (a : 3^j ≤ 3*u^2) (b : 2*u^2+1 < 3^(j+1)) : n=j := by
  have p : j ≤ n := by
    by_contra! h
    have hv := Nat.pow_le_pow_right (by decide : 0 < 3) h
    rw [pow_succ'] at hv
    omega
  have q : n < j+1 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) h
    omega
  omega

private lemma sandwich (x y : ℕ) (hl : y^2 < x^2) (hr : x^2 < (y+1)^2) : False := by
  have h : y < x := lt_of_not_ge (fun h => (Nat.pow_le_pow_left h 2).not_gt hl)
  exact (Nat.pow_le_pow_left h 2).not_gt hr

private lemma small {n u x : ℕ} (hl : u^2 < 3^n) (hr : 3^n ≤ 2*u^2+1)
    (eq : 2*x^2 + 4*u*3^n = (3^n)^2 + 2*u^2 + 1) :
    u ≠ 7 ∧ u ≠ 20 ∧ u ≠ 412 ∧ u ≠ 3787 := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro rfl
    have h := fixedPower (j:=4) hl hr (by decide) (by decide)
    rw [h] at eq
    apply sandwich x 46 <;> norm_num at * <;> omega
  · rintro rfl
    have h := fixedPower (j:=6) hl hr (by decide) (by decide)
    rw [h] at eq
    apply sandwich x 486 <;> norm_num at * <;> omega
  · rintro rfl
    have h := fixedPower (j:=11) hl hr (by decide) (by decide)
    rw [h] at eq
    apply sandwich x 124678 <;> norm_num at * <;> omega
  · rintro rfl
    have h := fixedPower (j:=15) hl hr (by decide) (by decide)
    rw [h] at eq
    apply sandwich x 10140853 <;> norm_num at * <;> omega

private lemma window {T u x : ℕ} (hu : 10000 ≤ u)
    (hl : u^2 < T) (eq : 2*x^2 + 4*u*T = T^2 + 2*u^2 + 1) :
    ∃ d e : ℕ, 292*T < 1000*d ∧ 1000*d < 295*T ∧
      2*d*e + 1 = T^2 ∧ 2*d^2 + T^2 + 4*u*d = 4*T*d + 1 ∧
      e = d + 2*x ∧ d + e + 2*u = 2*T := by
  have hus : 10000*u < T := by nlinarith
  have hux := Nat.mul_lt_mul_of_pos_right hus (by omega : 0 < T)
  have ha : 705*T < 1000*x := by
    by_contra! h
    nlinarith [Nat.pow_le_pow_left h 2]
  have hb : 10000*x < 7079*T := by
    by_contra! h
    nlinarith [Nat.pow_le_pow_left h 2, Nat.mul_le_mul_left T hu]
  let d := T - u - x
  have hd : T = d + u + x := by unfold d; omega
  refine ⟨d,d+2*x,by omega,by omega,?_,?_,rfl,by omega⟩
  · rw [hd] at eq ⊢
    nlinarith only [eq]
  · rw [hd] at eq ⊢
    nlinarith only [eq]

private lemma factorEstimate {T u d g m : ℕ} (hu : 10000 ≤ u)
    (hl : u^2 < T) (hd : 292*T < 1000*d) (hf : 1000*d < 295*T)
    (eq : 2*d^2 + T^2 + 4*u*d = 4*T*d + 1)
    (hm : m+1=T ∨ m=T+1) (hg : g ∣ d) (hg' : g ∣ m) :
    25*g^4 < 36*T^3 := by
  have ht : 0 < T := by omega
  have hl' := Nat.mul_lt_mul_of_pos_right hd (by omega : 0 < u)
  have hf' := Nat.mul_lt_mul_of_pos_right hf (by omega : 0 < u)
  have ht' := Nat.mul_le_mul_left T hu
  have hr : 2*d^2+m^2 < 4*m*d ∧ 5*(4*m*d) < 5*(2*d^2+m^2)+6*T*u := by
    rcases hm with h|h
    · subst T
      constructor <;> nlinarith only [eq,hd,hf,hl',hf',ht',ht]
    · subst m
      constructor <;> nlinarith only [eq,hd,hf,hl',hf',ht',ht]
  have hdiv : g^2 ∣ 4*m*d - (2*d^2+m^2) := by
    apply Nat.dvd_sub
    · rw [mul_assoc, sq]
      exact dvd_mul_of_dvd_right (mul_dvd_mul hg' hg) _
    exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hg 2) _) (pow_dvd_pow_of_dvd hg' 2)
  have he := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.1) hdiv
  have hfin : 5*g^2 < 6*T*u := by omega
  have hs := Nat.pow_le_pow_left hfin.le 2
  nlinarith only [hs, Nat.mul_lt_mul_of_pos_left hl (by positivity : 0 < T^2)]


private lemma lowerDivisor {T a b : ℕ} (hd : 292*T < 1000*(a*b))
    (hb : 25*b^4 < 36*T^3) : T < 200*a^4 := by
  by_contra! h
  have ht : 0 < T := by by_contra! h0; rw [show T=0 by omega] at hb; simp at hb
  have hp := Nat.pow_le_pow_left hd.le 4
  have hs := Nat.mul_le_mul h hb.le
  nlinarith only [hs,hp,show 0 < T^4 by positivity]

private lemma splitProduct {T d e u : ℕ} (hu : 10000 ≤ u)
    (hl : u^2 < T) (hd : 292*T < 1000*d) (hf : 1000*d < 295*T)
    (he : 2*d*e + 1 = T^2) (eq : 2*d^2 + T^2 + 4*u*d = 4*T*d + 1) :
    ∃ a b : ℕ, a*b = d ∧ a ∣ T-1 ∧ b ∣ T+1 ∧
    T < 200*a^4 ∧ T < 200*b^4 ∧ 25*a^4 < 36*T^3 ∧ 25*b^4 < 36*T^3 := by
  have ht : T-1+1 = T := by omega
  have hdv : d ∣ (T-1)*(T+1) := by
    refine ⟨2*e, ?_⟩
    have h := congrArg (fun z => z*(T+1)) ht
    nlinarith only [h, he]
  obtain ⟨a,b,ha,hb,hab⟩ := Nat.dvd_mul.mp hdv
  subst d
  have ha' := factorEstimate hu hl hd hf eq (Or.inl ht) (dvd_mul_right a b) ha
  have hb' := factorEstimate hu hl hd hf eq (Or.inr rfl) (dvd_mul_left b a) hb
  exact ⟨a,b,rfl,ha,hb,lowerDivisor hd hb',lowerDivisor (by rw [mul_comm b];exact hd) ha',ha',hb'⟩

private lemma leadingBound {A : ℕ} (a : ∀ j : ℕ, A % (3*3^j) < 2*3^j) (k : ℕ) :
    2*(A % 3^k) < 3^k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [pow_succ']
    have := a k
    rcases child A (3^k) (by positivity) with h|h|h <;> omega

private lemma evenBound {k u : ℕ} (hu : 10000 ≤ u) (hl : u^2 < 3^(k+k))
    (a : ∀ j : ℕ, (2*u-1) % (3*3^j) < 2*3^j) :
    100*u^2 < 57*3^(k+k) := by
  rw [pow_add] at hl ⊢
  have h : u < 3^k := by by_contra! hr; nlinarith [Nat.pow_le_pow_left hr 2]
  have hx := leadingBound a (k+1)
  rw [pow_succ',Nat.mod_eq_of_lt (by omega : 2*u-1 < 3*3^k)] at hx
  have hv : 400*u ≤ 301*3^k := by omega
  nlinarith [Nat.pow_le_pow_left hv 2]

private lemma oddBound {k u : ℕ} (hu : 10000 ≤ u)
    (hr : 3^(2*k+1) ≤ 2*u^2+1)
    (a : ∀ j : ℕ, (2*u-1) % (3*3^j) < 2*3^j) :
    3*3^(2*k+1) < 4*u^2 := by
  rw [show 3^(2*k+1) = 3*(3^k)^2 by rw [pow_succ',mul_comm 2 k,pow_mul]] at hr ⊢
  have h : 3^k < u := by by_contra! h; nlinarith [Nat.pow_le_pow_left h 2]
  have ha : 3*3^k ≤ 2*u-1 := by
    by_contra! hx
    have he := a k
    rw [Nat.mod_eq_of_lt hx] at he
    omega
  nlinarith [show 0 < 3^k by positivity, Nat.pow_le_pow_left (show 3*3^k+1 ≤ 2*u by omega) 2]

private lemma suffixCore {q r s : ℕ} (hq : q%4 = 3) (hr : r < q)
    (hr' : q ≤ 2*r+1) (he : 4*r ≡ s^2 [MOD q]) : q ≤ s^2+2 := by
  by_contra! hs
  have hx : 4*r%q = s^2 := Eq.trans he (Nat.mod_eq_of_lt (by omega))
  have hy := Nat.mod_add_div (4*r) q
  rw [hx] at hy
  have hu : 4*r/q < 4 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  have hz : s^2%4 = 0 ∨ s^2%4 = 1 := by
    rw [Nat.pow_mod]
    have hv := Nat.mod_lt s (by decide : 0 < 4)
    interval_cases s%4 <;> decide
  interval_cases 4*r/q <;> omega

private lemma suffix {n u : ℕ} (hu : 0 < u) (hl : u^2 < 3^n)
    (hb : ∀ i : ℕ, (3^n-1-u^2)/3^i%3 ≤ 1)
    (j : ℕ) (hj : 2*j+1 ≤ n) :
    3^(2*j+1) ≤ ((2*u-1)%3^(2*j+1)+1)^2+2 := by
  let q := 3^(2*j+1)
  have hq : 0 < q := by unfold q; positivity
  have hq4 : q%4 = 3 := by
    have h : 3^2 ≡ 1 [MOD 4] := by decide
    have hv := (h.pow j).mul_left 3
    rw [one_pow,mul_one,← pow_mul,← pow_succ'] at hv
    exact hv
  have hd : q ∣ u^2 + (3^n-1-u^2) + 1 := by
    rw [show u^2 + (3^n-1-u^2) + 1 = 3^n by omega]
    exact Nat.pow_dvd_pow 3 hj
  have he := complement hq hd
  have ha : 2*((3^n-1-u^2)%q) < q := by
    apply leadingBound
    intro i
    rw [← Nat.div_lt_iff_lt_mul (by positivity : 0 < 3^i), digit]
    have := hb i
    omega
  apply suffixCore (r:=u^2%q) hq4 (Nat.mod_lt _ hq) (by omega)
  have hv := (Nat.mod_modEq (2*u-1) q).add_right 1
  rw [show 2*u-1+1 = 2*u by omega] at hv
  apply (Nat.ModEq.mul_left 4 (Nat.mod_modEq (u^2) q)).trans
  rw [show 4*u^2=(2*u)^2 by ring]
  exact (hv.pow 2).symm

/-- Exclude the even half-length by finding a forbidden digit in at least one block. -/
def H1 : Prop := ∀ k a b e : ℕ,
    let n := k+k
    let T := 3^n
    let d := a*b
    let u := T - (d+e)/2
    93 ≤ n → a ∣ T-1 → b ∣ T+1 →
    T < 200*a^4 → T < 200*b^4 → 25*a^4 < 36*T^3 → 25*b^4 < 36*T^3 →
    292*T < 1000*d → 1000*d < 295*T → 2*d*e+1 = T^2 →
    ((e-d)%18 = 6 ∨ (e-d)%18 = 12) →
    3^46 ≤ u → (u%27 = 7 ∨ u%27 = 20) →
    u^2 < T → T ≤ 2*u^2+1 → 100*u^2 < 57*T →
    (∀ j : ℕ, 2*j+1 ≤ n → 3^(2*j+1) ≤ ((2*u-1)%3^(2*j+1)+1)^2+2) →
    ∃ i : ℕ, (2*u-1)/3^i%3 = 2 ∨ (T-1-u^2)/3^i%3 = 2

/-- Exclude the odd half-length by finding a forbidden digit in at least one block. -/
def H2 : Prop := ∀ k a b e : ℕ,
    let n := 2*k+1
    let T := 3^n
    let d := a*b
    let u := T - (d+e)/2
    93 ≤ n → a ∣ T-1 → b ∣ T+1 →
    T < 200*a^4 → T < 200*b^4 → 25*a^4 < 36*T^3 → 25*b^4 < 36*T^3 →
    292*T < 1000*d → 1000*d < 295*T → 2*d*e+1 = T^2 →
    ((e-d)%18 = 6 ∨ (e-d)%18 = 12) →
    3^46 ≤ u → (u%27 = 7 ∨ u%27 = 20) →
    u^2 < T → T ≤ 2*u^2+1 → 3*T < 4*u^2 →
    (∀ j : ℕ, 2*j+1 ≤ n → 3^(2*j+1) ≤ ((2*u-1)%3^(2*j+1)+1)^2+2) →
    ∃ i : ℕ, (2*u-1)/3^i%3 = 2 ∨ (T-1-u^2)/3^i%3 = 2

theorem main : H1 → H2 → OMA.R_oeis_a402459_R3.H2 := by
  intro h₁ h₂ n u x _ hu h10 hx hl hr hA hB eq
  have hn : 4 ≤ n := by
    by_contra! h
    have ht := Nat.pow_le_pow_right (by decide : 0 < 3) (show n ≤ 3 by omega)
    have hu2 : u ≤ 2 := by omega
    nlinarith [Nat.pow_le_pow_left hu2 2]
  obtain ⟨hA',hB'⟩ := readBlocks hl hA hB
  obtain ⟨hx9,h27⟩ := residue hn hx hA' eq
  obtain ⟨h7,h20,h412,h3787⟩ := small hl hr eq
  have hu27 : 27 ≤ u := by
    by_contra! h
    rw [Nat.mod_eq_of_lt h] at h27
    omega
  have hu46 := gap hu27 hA' hB' h27 h412 h3787
  have hn93 : 93 ≤ n := by
    have h : 3^(46*2) < 3^n := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left hu46 2).trans_lt hl
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp h
  have hus : 10000 ≤ u := le_trans (by decide) hu46
  obtain ⟨d,e,hd,hf,he,hd',he',hde⟩ := window hus hl eq
  obtain ⟨a,b,hab,ha,hb,ha₁,hb₁,ha₂,hb₂⟩ := splitProduct hus hl hd hf he hd'
  have hx' : (e-d)%18 = 6 ∨ (e-d)%18 = 12 := by omega
  have hdu : 3^n - (d+e)/2 = u := by omega
  have hs := suffix hu hl hB
  suffices ∃ i : ℕ, (2*u-1)/3^i%3 = 2 ∨ (3^n-1-u^2)/3^i%3 = 2 by
    obtain ⟨i,hi⟩ := this
    have := hA i
    have := hB i
    omega
  rcases Nat.even_or_odd n with ⟨k,rfl⟩|⟨k,rfl⟩
  · have h := h₁ k a b e hn93 ha hb ha₁ hb₁ ha₂ hb₂
    rw [hab,hdu] at h
    exact h hd hf he hx' hu46 h27 hl hr (evenBound hus hl hA') hs
  · have h := h₂ k a b e hn93 ha hb ha₁ hb₁ ha₂ hb₂
    rw [hab,hdu] at h
    exact h hd hf he hx' hu46 h27 hl hr (oddBound hus hr hA') hs

end OMA.R_oeis_a402459_R3_H2_R1
