import OMAReductions.R_oeis_a062730_R2_H1_R2

-- Credit: @PythonProgrammer77, @yuka30240, @UlteriorAI
-- Source: https://gist.github.com/PythonProgrammer77/71133ff2f89aaaed14abcd158f77654c

/-!
Finite verification for OEIS A062730.R2.H1.R2.H3. The row bounds and the
original prime-gap computation are due to PythonProgrammer77. We use a
different finite check based on the short-interval divisibility in the
parent reduction. A single nondivisor of a common multiple rules out a
whole interval of possible starting points. The small leftover cases are
checked by multiplying descending factorials.
-/

namespace PascalRuns

noncomputable section

def desc (n k : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 1 (fun i r => Nat.mul (Nat.sub n i) r) k

def Multiple (a k : Nat) : Prop := ∀ z : Nat, 1 ≤ z → z ≤ k → z ∣ a

private structure Facts (j d x : Nat) : Prop where
  hd : 4 ≤ d
  hu : d < 1600
  hx : 2*d ≤ x
  ht : x ≤ 25*d
  hr : 2*j+x ≤ 500*d^2
  hj : d*(x-d) < j+d
  hv : ∀ a b c e : Nat, Multiple a d → Multiple b (2*d) → Multiple c (3*d) →
    Multiple e (x+d) → ∀ z : Nat, j < z → z ≤ j+d → z ∣ a*b*c*e
  he : 2*desc (j+x+d) d * desc (j+d) d =
    desc j d * desc (j+d) d + desc (j+x+d) d * desc (j+x) d

private def allBelow (n : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i r => Bool.rec false r (f i)) n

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

private def dividesBlock (a lo count : Nat) : Bool :=
  allBelow count fun i => Nat.beq (Nat.mod a (Nat.add lo (Nat.add i 1))) 0

private def MultipleIn (a lo hi : Nat) : Prop :=
  ∀ z : Nat, lo < z → z ≤ hi → z ∣ a

private theorem dividesBlock_ok {a lo hi : Nat} (h : dividesBlock a lo (hi-lo) = true) :
    MultipleIn a lo hi := by
  intro z hl hu
  have hh := allBelow_get (i := z-lo-1) h (by omega)
  have he : a % (lo+(z-lo-1+1)) = 0 := Nat.beq_eq.mp hh
  rw [show lo+(z-lo-1+1) = z by omega] at he
  exact Nat.dvd_of_mod_eq_zero he

private theorem multiple_merge {a i j k : Nat} (h : MultipleIn a i j)
    (h' : MultipleIn a j k) : MultipleIn a i k := by
  intro z hl hu
  by_cases e : z ≤ j
  · exact h z hl e
  · exact h' z (by omega) hu

private theorem multiple_all {a k : Nat} (h : MultipleIn a 0 k) : Multiple a k :=
  fun z hl hu => h z hl hu

/-- Scan the interval from right to left. If it contains no nondivisor, return j. -/
private def first (N j : Nat) (h : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) j
    (fun i z =>
      let v := Nat.add j (Nat.add i 1)
      Bool.rec v z (Nat.beq (Nat.mod N v) 0)) h

private theorem first_ok (N j h : Nat) :
    first N j h ≤ j+h ∧ (j < first N j h → ¬first N j h ∣ N) := by
  induction h with
  | zero =>
    change j ≤ j+0 ∧ (j < j → ¬j ∣ N)
    omega
  | succ h ih =>
    have e : first N j (h+1) =
        Bool.rec (j+(h+1)) (first N j h) (Nat.beq (N % (j+(h+1))) 0) := rfl
    rw [e]
    cases he : Nat.beq (N % (j+(h+1))) 0 with
    | true =>
      change first N j h ≤ j+(h+1) ∧ (j < first N j h → ¬first N j h ∣ N)
      exact ⟨by omega, ih.2⟩
    | false =>
      refine ⟨Nat.le_refl _, fun _ hd => ?_⟩
      have hf : Nat.beq (N % (j+(h+1))) 0 = true :=
        Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hd)
      rw [he] at hf
      contradiction

private def leap (N h b : Nat) (finish : Nat → Bool) (fuel j : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun n => Nat.ble b n)
    (fun _ next n =>
      Bool.rec
        (let z := first N n h
         Bool.rec (next z) (Bool.rec false (next (Nat.add n 1)) (finish n)) (Nat.beq z n))
        true (Nat.ble b n)) fuel j

private def Covered (N h : Nat) (finish : Nat → Bool) (a b : Nat) : Prop :=
  ∀ k, a ≤ k → k < b → (∀ z : Nat, k < z → z ≤ k+h → z ∣ N) → finish k = true

private theorem leap_ok {N h b fuel a : Nat} {finish : Nat → Bool}
    (hc : leap N h b finish fuel a = true) : Covered N h finish a b := by
  induction fuel generalizing a with
  | zero =>
    have ht : b ≤ a := Nat.le_of_ble_eq_true hc
    intro k ha hb
    omega
  | succ fuel ih =>
    intro k ha hb hd
    have he : Nat.ble b a = false := by
      cases e : Nat.ble b a with
      | false => rfl
      | true =>
        have := Nat.le_of_ble_eq_true e
        omega
    change Bool.rec
      (Bool.rec (leap N h b finish fuel (first N a h))
        (Bool.rec false (leap N h b finish fuel (a+1)) (finish a))
        (Nat.beq (first N a h) a)) true (Nat.ble b a) = true at hc
    rw [he] at hc
    cases ez : Nat.beq (first N a h) a with
    | true =>
      rw [ez] at hc
      cases ef : finish a with
      | false => rw [ef] at hc; contradiction
      | true =>
        rw [ef] at hc
        by_cases e : k = a
        · exact e.symm ▸ ef
        · exact ih hc k (by omega) hb hd
    | false =>
      rw [ez] at hc
      apply ih hc k _ hb hd
      by_cases es : first N a h ≤ k
      · exact es
      · obtain ⟨hu,hn⟩ := first_ok N a h
        exact False.elim (hn (by omega) (hd _ (by omega) (by omega)))

private theorem cover_merge {N h a b c : Nat} {finish : Nat → Bool}
    (p : Covered N h finish a b) (q : Covered N h finish b c) :
    Covered N h finish a c := by
  intro k hl hu hd
  by_cases e : k < b
  · exact p k hl e hd
  · exact q k (by omega) hu hd

private def lower (d : Nat) : Nat := d*(d-1)+1
private def upper (d : Nat) : Nat := 250*(d*d)+1

private theorem limits {j d x : Nat} (p : Facts j d x) :
    lower d ≤ j ∧ j < upper d := by
  have ht := p.hr
  rw [Nat.pow_two] at ht
  have hu := p.hj
  have hx := p.hx
  have hs := Nat.mul_le_mul_left d (show d ≤ x-d by omega)
  have hd := p.hd
  have hdd := Nat.mul_le_mul_left d (show 1 ≤ d by omega)
  rw [Nat.mul_one] at hdd
  unfold lower upper
  rw [Nat.mul_sub, Nat.mul_one]
  omega

private theorem lower_mono {d e : Nat} (h : d ≤ e) : lower d ≤ lower e :=
  Nat.add_le_add_right (Nat.mul_le_mul h (by omega)) 1

private theorem upper_mono {d e : Nat} (h : d ≤ e) : upper d ≤ upper e :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul h h)) 1

private def fails (j d x : Nat) : Bool :=
  let A := desc (Nat.add (Nat.add j x) d) d
  let B := desc j d
  let C := desc (Nat.add j x) d
  let E := desc (Nat.add j d) d
  Bool.not (Nat.beq (Nat.mul (Nat.mul 2 A) E)
    (Nat.add (Nat.mul B E) (Nat.mul A C)))

private def xMax (d j : Nat) : Nat :=
  Nat.min (Nat.mul 25 d) (Nat.add (Nat.div (Nat.sub (Nat.add j d) 1) d) d)

private def finishD (d j : Nat) : Bool :=
  allBelow (Nat.sub (Nat.add (xMax d j) 1) (Nat.mul 2 d)) fun i =>
    fails j d (Nat.add i (Nat.mul 2 d))

private theorem finishD_ok {j d x : Nat} (p : Facts j d x)
    (hf : finishD d j = true) : False := by
  have hd := p.hd
  have hx := p.hx
  have ht := p.ht
  have hj := p.hj
  have hs : x-d ≤ (j+d-1)/d := (Nat.le_div_iff_mul_le (by omega)).mpr (by
    rw [Nat.mul_comm]
    omega)
  have hk : x ≤ xMax d j := by
    change x ≤ min (25*d) ((j+d-1)/d+d)
    omega
  have hn : x-2*d < xMax d j + 1 - 2*d := by omega
  have he := allBelow_get (i := x-2*d) hf hn
  change fails j d (x-2*d+2*d) = true at he
  rw [Nat.sub_add_cancel hx] at he
  have hq : Nat.beq (Nat.mul (Nat.mul 2 (desc (j+x+d) d)) (desc (j+d) d))
      (Nat.add (Nat.mul (desc j d) (desc (j+d) d))
        (Nat.mul (desc (j+x+d) d) (desc (j+x) d))) = true := Nat.beq_eq.mpr p.he
  change Bool.not (Nat.beq (Nat.mul (Nat.mul 2 (desc (j+x+d) d)) (desc (j+d) d))
      (Nat.add (Nat.mul (desc j d) (desc (j+d) d))
        (Nat.mul (desc (j+x+d) d) (desc (j+x) d)))) = true at he
  rw [hq] at he
  contradiction

private def Small (l r : Nat) : Prop :=
  ∀ {j d x : Nat}, Facts j d x → l ≤ d → d < r → False

private theorem small_merge {l r s : Nat} (h : Small l r) (h' : Small r s) : Small l s := by
  intro j d x p ha hb
  by_cases e : d < r
  · exact h p ha e
  · exact h' p (by omega) hb

private theorem small {d u v w z : Nat} (hu : Multiple u d) (hv : Multiple v (2*d))
    (hw : Multiple w (3*d)) (hz : Multiple z (26*d))
    (check : Covered (u*v*w*z) d (finishD d) (lower d) (upper d)) : Small d (d+1) := by
  intro j e x p ha hb
  have eq : e = d := by omega
  subst e
  obtain ⟨hl,hr⟩ := limits p
  have hk := p.ht
  exact finishD_ok p (check j hl hr (p.hv u v w z hu hv hw
    (fun i hi hi' => hz i hi (by omega))))

/-- Check the constants used on the interval [a,b).
The bounds h ≤ d ≤ D, x+d ≤ k follow from these tests whenever d ≥ 32. -/
private def Fit (a b h D k q : Nat) : Prop :=
  (h ≤ 32 ∨ upper (h-1) ≤ a) ∧
  (1599 ≤ D ∨ b ≤ lower (D+1)) ∧
  (26*D ≤ k ∨ (26*q ≤ k ∧ b ≤ (q+1)*(k-2*D)))

private theorem fit_ok {j d x a b h D k q : Nat} (p : Facts j d x)
    (hd : 32 ≤ d) (ha : a ≤ j) (hb : j < b) (hfit : Fit a b h D k q) :
    h ≤ d ∧ d ≤ D ∧ x+d ≤ k := by
  obtain ⟨l,r,s⟩ := hfit
  obtain ⟨hl,hr⟩ := limits p
  have ht := p.ht
  have hu := p.hu
  have hx := p.hx
  have hj := p.hj
  have hf : h ≤ d := by
    by_cases e : h ≤ d
    · exact e
    · have := upper_mono (show d ≤ h-1 by omega)
      omega
  have hg : d ≤ D := by
    by_cases e : d ≤ D
    · exact e
    · have := lower_mono (show D+1 ≤ d by omega)
      omega
  refine ⟨hf,hg,?_⟩
  by_cases he : x+d ≤ k
  · exact he
  rcases s with s | ⟨s,t⟩
  · omega
  have hm : (q+1)*(k-2*D) ≤ d*(x-d-1) := Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.mul_sub d (x-d) 1, Nat.mul_one] at hm
  omega

private def Large (a b : Nat) : Prop :=
  ∀ {j d x : Nat}, Facts j d x → 32 ≤ d → a ≤ j → j < b → False

private theorem large_merge {a b c : Nat} (h : Large a b) (h' : Large b c) :
    Large a c := by
  intro j d x p hd ha hb
  by_cases e : j < b
  · exact h p hd ha e
  · exact h' p hd (by omega) hb

private def reject (_ : Nat) : Bool := false

private theorem large {a b h D k q u v w z : Nat} (hf : Fit a b h D k q)
    (hu : Multiple u D) (hv : Multiple v (2*D)) (hw : Multiple w (3*D))
    (hz : Multiple z k) (check : Covered (u*v*w*z) h reject a b) : Large a b := by
  intro j d x p hd ha hb
  obtain ⟨ht,hn,hm⟩ := fit_ok p hd ha hb hf
  have hh := p.hv u v w z (fun i hi hi' => hu i hi (by omega))
    (fun i hi hi' => hv i hi (by omega)) (fun i hi hi' => hw i hi (by omega))
    (fun i hi hi' => hz i hi (by omega))
  have : false = true := check j ha hb (fun i hi hi' => hh i hi (by omega))
  contradiction

private theorem combine (hs : Small 4 32) (hl : Large (lower 32) (upper 1599))
    {j d x : Nat} (p : Facts j d x) : False := by
  by_cases hd : d < 32
  · exact hs p p.hd hd
  · obtain ⟨h₁,h₂⟩ := limits p
    exact hl p (by omega) (Nat.le_trans (lower_mono (by omega)) h₁)
      (Nat.lt_of_lt_of_le h₂ (upper_mono (Nat.le_of_lt_succ p.hu)))

private def m4 : Nat := 0xc

set_option maxRecDepth 32768 in
private theorem legal4_0 :
    dividesBlock m4 0 4 = true := by decide +kernel

private theorem ok4 : Multiple m4 4 :=
  multiple_all (dividesBlock_ok (hi := 4) legal4_0)

private def m5 : Nat := 0x3c

set_option maxRecDepth 32768 in
private theorem legal5_0 :
    dividesBlock m5 0 5 = true := by decide +kernel

private theorem ok5 : Multiple m5 5 :=
  multiple_all (dividesBlock_ok (hi := 5) legal5_0)

private def m6 : Nat := 0x3c

set_option maxRecDepth 32768 in
private theorem legal6_0 :
    dividesBlock m6 0 6 = true := by decide +kernel

private theorem ok6 : Multiple m6 6 :=
  multiple_all (dividesBlock_ok (hi := 6) legal6_0)

private def m7 : Nat := 0x1a4

set_option maxRecDepth 32768 in
private theorem legal7_0 :
    dividesBlock m7 0 7 = true := by decide +kernel

private theorem ok7 : Multiple m7 7 :=
  multiple_all (dividesBlock_ok (hi := 7) legal7_0)

private def m8 : Nat := 0x348

set_option maxRecDepth 32768 in
private theorem legal8_0 :
    dividesBlock m8 0 8 = true := by decide +kernel

private theorem ok8 : Multiple m8 8 :=
  multiple_all (dividesBlock_ok (hi := 8) legal8_0)

private def m9 : Nat := 0x9d8

set_option maxRecDepth 32768 in
private theorem legal9_0 :
    dividesBlock m9 0 9 = true := by decide +kernel

private theorem ok9 : Multiple m9 9 :=
  multiple_all (dividesBlock_ok (hi := 9) legal9_0)

private def m10 : Nat := 0x9d8

set_option maxRecDepth 32768 in
private theorem legal10_0 :
    dividesBlock m10 0 10 = true := by decide +kernel

private theorem ok10 : Multiple m10 10 :=
  multiple_all (dividesBlock_ok (hi := 10) legal10_0)

private def m11 : Nat := 0x6c48

set_option maxRecDepth 32768 in
private theorem legal11_0 :
    dividesBlock m11 0 11 = true := by decide +kernel

private theorem ok11 : Multiple m11 11 :=
  multiple_all (dividesBlock_ok (hi := 11) legal11_0)

private def m12 : Nat := 0x6c48

set_option maxRecDepth 32768 in
private theorem legal12_0 :
    dividesBlock m12 0 12 = true := by decide +kernel

private theorem ok12 : Multiple m12 12 :=
  multiple_all (dividesBlock_ok (hi := 12) legal12_0)

private def m13 : Nat := 0x57fa8

set_option maxRecDepth 32768 in
private theorem legal13_0 :
    dividesBlock m13 0 13 = true := by decide +kernel

private theorem ok13 : Multiple m13 13 :=
  multiple_all (dividesBlock_ok (hi := 13) legal13_0)

private def m14 : Nat := 0x57fa8

set_option maxRecDepth 32768 in
private theorem legal14_0 :
    dividesBlock m14 0 14 = true := by decide +kernel

private theorem ok14 : Multiple m14 14 :=
  multiple_all (dividesBlock_ok (hi := 14) legal14_0)

private def m15 : Nat := 0x57fa8

set_option maxRecDepth 32768 in
private theorem legal15_0 :
    dividesBlock m15 0 15 = true := by decide +kernel

private theorem ok15 : Multiple m15 15 :=
  multiple_all (dividesBlock_ok (hi := 15) legal15_0)

private def m16 : Nat := 0xaff50

set_option maxRecDepth 32768 in
private theorem legal16_0 :
    dividesBlock m16 0 16 = true := by decide +kernel

private theorem ok16 : Multiple m16 16 :=
  multiple_all (dividesBlock_ok (hi := 16) legal16_0)

private def m17 : Nat := 0xbaf450

set_option maxRecDepth 32768 in
private theorem legal17_0 :
    dividesBlock m17 0 17 = true := by decide +kernel

private theorem ok17 : Multiple m17 17 :=
  multiple_all (dividesBlock_ok (hi := 17) legal17_0)

private def m18 : Nat := 0xbaf450

set_option maxRecDepth 32768 in
private theorem legal18_0 :
    dividesBlock m18 0 18 = true := by decide +kernel

private theorem ok18 : Multiple m18 18 :=
  multiple_all (dividesBlock_ok (hi := 18) legal18_0)

private def m19 : Nat := 0xde021f0

set_option maxRecDepth 32768 in
private theorem legal19_0 :
    dividesBlock m19 0 19 = true := by decide +kernel

private theorem ok19 : Multiple m19 19 :=
  multiple_all (dividesBlock_ok (hi := 19) legal19_0)

private def m20 : Nat := 0xde021f0

set_option maxRecDepth 32768 in
private theorem legal20_0 :
    dividesBlock m20 0 20 = true := by decide +kernel

private theorem ok20 : Multiple m20 20 :=
  multiple_all (dividesBlock_ok (hi := 20) legal20_0)

private def m21 : Nat := 0xde021f0

set_option maxRecDepth 32768 in
private theorem legal21_0 :
    dividesBlock m21 0 21 = true := by decide +kernel

private theorem ok21 : Multiple m21 21 :=
  multiple_all (dividesBlock_ok (hi := 21) legal21_0)

private def m22 : Nat := 0xde021f0

set_option maxRecDepth 32768 in
private theorem legal22_0 :
    dividesBlock m22 0 22 = true := by decide +kernel

private theorem ok22 : Multiple m22 22 :=
  multiple_all (dividesBlock_ok (hi := 22) legal22_0)

private def m23 : Nat := 0x13f230c90

set_option maxRecDepth 32768 in
private theorem legal23_0 :
    dividesBlock m23 0 23 = true := by decide +kernel

private theorem ok23 : Multiple m23 23 :=
  multiple_all (dividesBlock_ok (hi := 23) legal23_0)

private def m24 : Nat := 0x13f230c90

set_option maxRecDepth 32768 in
private theorem legal24_0 :
    dividesBlock m24 0 24 = true := by decide +kernel

private theorem ok24 : Multiple m24 24 :=
  multiple_all (dividesBlock_ok (hi := 24) legal24_0)

private def m25 : Nat := 0x63baf3ed0

set_option maxRecDepth 32768 in
private theorem legal25_0 :
    dividesBlock m25 0 25 = true := by decide +kernel

private theorem ok25 : Multiple m25 25 :=
  multiple_all (dividesBlock_ok (hi := 25) legal25_0)

private def m26 : Nat := 0x63baf3ed0

set_option maxRecDepth 32768 in
private theorem legal26_0 :
    dividesBlock m26 0 26 = true := by decide +kernel

private theorem ok26 : Multiple m26 26 :=
  multiple_all (dividesBlock_ok (hi := 26) legal26_0)

private def m27 : Nat := 0x12b30dbc70

set_option maxRecDepth 32768 in
private theorem legal27_0 :
    dividesBlock m27 0 27 = true := by decide +kernel

private theorem ok27 : Multiple m27 27 :=
  multiple_all (dividesBlock_ok (hi := 27) legal27_0)

private def m28 : Nat := 0x12b30dbc70

set_option maxRecDepth 32768 in
private theorem legal28_0 :
    dividesBlock m28 0 28 = true := by decide +kernel

private theorem ok28 : Multiple m28 28 :=
  multiple_all (dividesBlock_ok (hi := 28) legal28_0)

private def m29 : Nat := 0x21e488e58b0

set_option maxRecDepth 32768 in
private theorem legal29_0 :
    dividesBlock m29 0 29 = true := by decide +kernel

private theorem ok29 : Multiple m29 29 :=
  multiple_all (dividesBlock_ok (hi := 29) legal29_0)

private def m30 : Nat := 0x21e488e58b0

set_option maxRecDepth 32768 in
private theorem legal30_0 :
    dividesBlock m30 0 30 = true := by decide +kernel

private theorem ok30 : Multiple m30 30 :=
  multiple_all (dividesBlock_ok (hi := 30) legal30_0)

private def m31 : Nat := 0x41aac93cbd50

set_option maxRecDepth 32768 in
private theorem legal31_0 :
    dividesBlock m31 0 31 = true := by decide +kernel

private theorem ok31 : Multiple m31 31 :=
  multiple_all (dividesBlock_ok (hi := 31) legal31_0)

private def m32 : Nat := 0x835592797aa0

set_option maxRecDepth 32768 in
private theorem legal32_0 :
    dividesBlock m32 0 32 = true := by decide +kernel

private theorem ok32 : Multiple m32 32 :=
  multiple_all (dividesBlock_ok (hi := 32) legal32_0)

private def m33 : Nat := 0x835592797aa0

set_option maxRecDepth 32768 in
private theorem legal33_0 :
    dividesBlock m33 0 33 = true := by decide +kernel

private theorem ok33 : Multiple m33 33 :=
  multiple_all (dividesBlock_ok (hi := 33) legal33_0)

private def m34 : Nat := 0x835592797aa0

set_option maxRecDepth 32768 in
private theorem legal34_0 :
    dividesBlock m34 0 34 = true := by decide +kernel

private theorem ok34 : Multiple m34 34 :=
  multiple_all (dividesBlock_ok (hi := 34) legal34_0)

private def m36 : Nat := 0x835592797aa0

set_option maxRecDepth 32768 in
private theorem legal36_0 :
    dividesBlock m36 0 36 = true := by decide +kernel

private theorem ok36 : Multiple m36 36 :=
  multiple_all (dividesBlock_ok (hi := 36) legal36_0)

private def m38 : Nat := 0x12fb5e2b8eb920

set_option maxRecDepth 32768 in
private theorem legal38_0 :
    dividesBlock m38 0 38 = true := by decide +kernel

private theorem ok38 : Multiple m38 38 :=
  multiple_all (dividesBlock_ok (hi := 38) legal38_0)

private def m39 : Nat := 0x12fb5e2b8eb920

set_option maxRecDepth 32768 in
private theorem legal39_0 :
    dividesBlock m39 0 39 = true := by decide +kernel

private theorem ok39 : Multiple m39 39 :=
  multiple_all (dividesBlock_ok (hi := 39) legal39_0)

private def m40 : Nat := 0x12fb5e2b8eb920

set_option maxRecDepth 32768 in
private theorem legal40_0 :
    dividesBlock m40 0 40 = true := by decide +kernel

private theorem ok40 : Multiple m40 40 :=
  multiple_all (dividesBlock_ok (hi := 40) legal40_0)

private def m42 : Nat := 0x30a4214f9dba620

set_option maxRecDepth 32768 in
private theorem legal42_0 :
    dividesBlock m42 0 42 = true := by decide +kernel

private theorem ok42 : Multiple m42 42 :=
  multiple_all (dividesBlock_ok (hi := 42) legal42_0)

private def m44 : Nat := 0x82b91985f7e4e760

set_option maxRecDepth 32768 in
private theorem legal44_0 :
    dividesBlock m44 0 44 = true := by decide +kernel

private theorem ok44 : Multiple m44 44 :=
  multiple_all (dividesBlock_ok (hi := 44) legal44_0)

private def m45 : Nat := 0x82b91985f7e4e760

set_option maxRecDepth 32768 in
private theorem legal45_0 :
    dividesBlock m45 0 45 = true := by decide +kernel

private theorem ok45 : Multiple m45 45 :=
  multiple_all (dividesBlock_ok (hi := 45) legal45_0)

private def m46 : Nat := 0x82b91985f7e4e760

set_option maxRecDepth 32768 in
private theorem legal46_0 :
    dividesBlock m46 0 46 = true := by decide +kernel

private theorem ok46 : Multiple m46 46 :=
  multiple_all (dividesBlock_ok (hi := 46) legal46_0)

private def m48 : Nat := 0x17fffbaf9883067aa0

set_option maxRecDepth 32768 in
private theorem legal48_0 :
    dividesBlock m48 0 48 = true := by decide +kernel

private theorem ok48 : Multiple m48 48 :=
  multiple_all (dividesBlock_ok (hi := 48) legal48_0)

private def m50 : Nat := 0xa7ffe1cd2b952d5a60

set_option maxRecDepth 32768 in
private theorem legal50_0 :
    dividesBlock m50 0 50 = true := by decide +kernel

private theorem ok50 : Multiple m50 50 :=
  multiple_all (dividesBlock_ok (hi := 50) legal50_0)

private def m51 : Nat := 0xa7ffe1cd2b952d5a60

set_option maxRecDepth 32768 in
private theorem legal51_0 :
    dividesBlock m51 0 51 = true := by decide +kernel

private theorem ok51 : Multiple m51 51 :=
  multiple_all (dividesBlock_ok (hi := 51) legal51_0)

private def m52 : Nat := 0xa7ffe1cd2b952d5a60

set_option maxRecDepth 32768 in
private theorem legal52_0 :
    dividesBlock m52 0 52 = true := by decide +kernel

private theorem ok52 : Multiple m52 52 :=
  multiple_all (dividesBlock_ok (hi := 52) legal52_0)

private def m54 : Nat := 0x22c7f9bf7a05e263b5e0

set_option maxRecDepth 32768 in
private theorem legal54_0 :
    dividesBlock m54 0 54 = true := by decide +kernel

private theorem ok54 : Multiple m54 54 :=
  multiple_all (dividesBlock_ok (hi := 54) legal54_0)

private def m56 : Nat := 0x22c7f9bf7a05e263b5e0

set_option maxRecDepth 32768 in
private theorem legal56_0 :
    dividesBlock m56 0 56 = true := by decide +kernel

private theorem ok56 : Multiple m56 56 :=
  multiple_all (dividesBlock_ok (hi := 56) legal56_0)

private def m57 : Nat := 0x22c7f9bf7a05e263b5e0

set_option maxRecDepth 32768 in
private theorem legal57_0 :
    dividesBlock m57 0 57 = true := by decide +kernel

private theorem ok57 : Multiple m57 57 :=
  multiple_all (dividesBlock_ok (hi := 57) legal57_0)

private def m58 : Nat := 0x22c7f9bf7a05e263b5e0

set_option maxRecDepth 32768 in
private theorem legal58_0 :
    dividesBlock m58 0 58 = true := by decide +kernel

private theorem ok58 : Multiple m58 58 :=
  multiple_all (dividesBlock_ok (hi := 58) legal58_0)

private def m60 : Nat := 0x804168f211f5b2cfaeaa0

set_option maxRecDepth 32768 in
private theorem legal60_0 :
    dividesBlock m60 0 60 = true := by decide +kernel

private theorem ok60 : Multiple m60 60 :=
  multiple_all (dividesBlock_ok (hi := 60) legal60_0)

private def m62 : Nat := 0x1e8f9601ae478b9b7c9e820

set_option maxRecDepth 32768 in
private theorem legal62_0 :
    dividesBlock m62 0 62 = true := by decide +kernel

private theorem ok62 : Multiple m62 62 :=
  multiple_all (dividesBlock_ok (hi := 62) legal62_0)

private def m63 : Nat := 0x1e8f9601ae478b9b7c9e820

set_option maxRecDepth 32768 in
private theorem legal63_0 :
    dividesBlock m63 0 63 = true := by decide +kernel

private theorem ok63 : Multiple m63 63 :=
  multiple_all (dividesBlock_ok (hi := 63) legal63_0)

private def m64 : Nat := 0x3d1f2c035c8f1736f93d040

set_option maxRecDepth 32768 in
private theorem legal64_0 :
    dividesBlock m64 0 64 = true := by decide +kernel

private theorem ok64 : Multiple m64 64 :=
  multiple_all (dividesBlock_ok (hi := 64) legal64_0)

private def m66 : Nat := 0x3d1f2c035c8f1736f93d040

set_option maxRecDepth 32768 in
private theorem legal66_0 :
    dividesBlock m66 0 66 = true := by decide +kernel

private theorem ok66 : Multiple m66 66 :=
  multiple_all (dividesBlock_ok (hi := 66) legal66_0)

private def m69 : Nat := 0xfff2884e1397313633af80c0

set_option maxRecDepth 32768 in
private theorem legal69_0 :
    dividesBlock m69 0 69 = true := by decide +kernel

private theorem ok69 : Multiple m69 69 :=
  multiple_all (dividesBlock_ok (hi := 69) legal69_0)

private def m72 : Nat := 0x46fc43cda76eeea60855acb540

set_option maxRecDepth 32768 in
private theorem legal72_0 :
    dividesBlock m72 0 72 = true := by decide +kernel

private theorem ok72 : Multiple m72 72 :=
  multiple_all (dividesBlock_ok (hi := 72) legal72_0)

private def m75 : Nat := 0x143def55a4bea20d58606e3faf40

set_option maxRecDepth 32768 in
private theorem legal75_0 :
    dividesBlock m75 0 75 = true := by decide +kernel

private theorem ok75 : Multiple m75 75 :=
  multiple_all (dividesBlock_ok (hi := 75) legal75_0)

private def m78 : Nat := 0x143def55a4bea20d58606e3faf40

set_option maxRecDepth 32768 in
private theorem legal78_0 :
    dividesBlock m78 0 78 = true := by decide +kernel

private theorem ok78 : Multiple m78 78 :=
  multiple_all (dividesBlock_ok (hi := 78) legal78_0)

private def m81 : Nat := 0x12bd569249847c065ad14610f53e40

set_option maxRecDepth 32768 in
private theorem legal81_0 :
    dividesBlock m81 0 81 = true := by decide +kernel

private theorem ok81 : Multiple m81 81 :=
  multiple_all (dividesBlock_ok (hi := 81) legal81_0)

private def m84 : Nat := 0x61363116dd5f4360f71d9b77f832ec0

set_option maxRecDepth 32768 in
private theorem legal84_0 :
    dividesBlock m84 0 84 = true := by decide +kernel

private theorem ok84 : Multiple m84 84 :=
  multiple_all (dividesBlock_ok (hi := 84) legal84_0)

private def m87 : Nat := 0x61363116dd5f4360f71d9b77f832ec0

set_option maxRecDepth 32768 in
private theorem legal87_0 :
    dividesBlock m87 0 87 = true := by decide +kernel

private theorem ok87 : Multiple m87 87 :=
  multiple_all (dividesBlock_ok (hi := 87) legal87_0)

private def m90 : Nat := 0x21cbd710f2f61e6cb5e94b0cb549b40c0

set_option maxRecDepth 32768 in
private theorem legal90_0 :
    dividesBlock m90 0 90 = true := by decide +kernel

private theorem ok90 : Multiple m90 90 :=
  multiple_all (dividesBlock_ok (hi := 90) legal90_0)

private def m93 : Nat := 0x21cbd710f2f61e6cb5e94b0cb549b40c0

set_option maxRecDepth 32768 in
private theorem legal93_0 :
    dividesBlock m93 0 93 = true := by decide +kernel

private theorem ok93 : Multiple m93 93 :=
  multiple_all (dividesBlock_ok (hi := 93) legal93_0)

private def m104 : Nat := 0x20860c41cbe2ff3d8b93f010ecd85b7e0e1240

set_option maxRecDepth 32768 in
private theorem legal104_0 :
    dividesBlock m104 0 104 = true := by decide +kernel

private theorem ok104 : Multiple m104 104 :=
  multiple_all (dividesBlock_ok (hi := 104) legal104_0)

private def m127 : Nat := 0x45b5b958f486887e2d3e2fd27f8830e26b0eb0a3c593c0

set_option maxRecDepth 32768 in
private theorem legal127_0 :
    dividesBlock m127 0 127 = true := by decide +kernel

private theorem ok127 : Multiple m127 127 :=
  multiple_all (dividesBlock_ok (hi := 127) legal127_0)

private def m128 : Nat := 0x8b6b72b1e90d10fc5a7c5fa4ff1061c4d61d61478b2780

set_option maxRecDepth 32768 in
private theorem legal128_0 :
    dividesBlock m128 0 128 = true := by decide +kernel

private theorem ok128 : Multiple m128 128 :=
  multiple_all (dividesBlock_ok (hi := 128) legal128_0)

private def m130 : Nat := 0x8b6b72b1e90d10fc5a7c5fa4ff1061c4d61d61478b2780

set_option maxRecDepth 32768 in
private theorem legal130_0 :
    dividesBlock m130 0 130 = true := by decide +kernel

private theorem ok130 : Multiple m130 130 :=
  multiple_all (dividesBlock_ok (hi := 130) legal130_0)

private def m135 : Nat := 0x4757fbb10a41afb1224da4f16e856207b99108c79c353680

set_option maxRecDepth 32768 in
private theorem legal135_0 :
    dividesBlock m135 0 135 = true := by decide +kernel

private theorem ok135 : Multiple m135 135 :=
  multiple_all (dividesBlock_ok (hi := 135) legal135_0)

private def m156 : Nat := 0x71df0cced3c057be368715f7d2eea003af4162b233bc37e5310ca80

set_option maxRecDepth 32768 in
private theorem legal156_0 :
    dividesBlock m156 0 156 = true := by decide +kernel

private theorem ok156 : Multiple m156 156 :=
  multiple_all (dividesBlock_ok (hi := 156) legal156_0)

private def m179 : Nat := 0xb22e4166ea693cdec3a42de10f0e18401ffe25b82317d3e97534fd3d3c9736380

set_option maxRecDepth 32768 in
private theorem legal179_0 :
    dividesBlock m179 0 179 = true := by decide +kernel

private theorem ok179 : Multiple m179 179 :=
  multiple_all (dividesBlock_ok (hi := 179) legal179_0)

private def m180 : Nat := 0xb22e4166ea693cdec3a42de10f0e18401ffe25b82317d3e97534fd3d3c9736380

set_option maxRecDepth 32768 in
private theorem legal180_0 :
    dividesBlock m180 0 180 = true := by decide +kernel

private theorem ok180 : Multiple m180 180 :=
  multiple_all (dividesBlock_ok (hi := 180) legal180_0)

private def m182 : Nat := 0x7dfab43dc3bc6809805314701fa4f725569eb0ab30cfd8d40fde770c4bd6e955980

set_option maxRecDepth 32768 in
private theorem legal182_0 :
    dividesBlock m182 0 182 = true := by decide +kernel

private theorem ok182 : Multiple m182 182 :=
  multiple_all (dividesBlock_ok (hi := 182) legal182_0)

private def m192 : Nat := 0x5dfe0c7a1509919f16bdfc3fa79c1464dba065cfb96b12c637d6fad22c955816dc680

set_option maxRecDepth 32768 in
private theorem legal192_0 :
    dividesBlock m192 0 192 = true := by decide +kernel

private theorem ok192 : Multiple m192 192 :=
  multiple_all (dividesBlock_ok (hi := 192) legal192_0)

private def m208 : Nat := 0x2a637d13b11df5d994ff157461700617d3dab7b913fab93ce2634fd7397064e6985891f4380

set_option maxRecDepth 32768 in
private theorem legal208_0 :
    dividesBlock m208 0 208 = true := by decide +kernel

private theorem ok208 : Multiple m208 208 :=
  multiple_all (dividesBlock_ok (hi := 208) legal208_0)

private def m234 : Nat := 0x15f8a1a60f542836a4f20c6c524ea0600d6d6dd5fb1b0458167c4ccfbe6bf5ca09bad71aa680f17f34e80

set_option maxRecDepth 32768 in
private theorem legal234_0 :
    dividesBlock m234 0 234 = true := by decide +kernel

private theorem ok234 : Multiple m234 234 :=
  multiple_all (dividesBlock_ok (hi := 234) legal234_0)

private def m253 : Nat := 0x38cca8bd6aad5c736238e883de69982fab5bfb714cfc5bab863233ab7e5828aac71a1852d9f77b11561e0ec9980

set_option maxRecDepth 32768 in
private theorem legal253_0 :
    dividesBlock m253 0 253 = true := by decide +kernel

private theorem ok253 : Multiple m253 253 :=
  multiple_all (dividesBlock_ok (hi := 253) legal253_0)

private def m254 : Nat := 0x38cca8bd6aad5c736238e883de69982fab5bfb714cfc5bab863233ab7e5828aac71a1852d9f77b11561e0ec9980

set_option maxRecDepth 32768 in
private theorem legal254_0 :
    dividesBlock m254 0 254 = true := by decide +kernel

private theorem ok254 : Multiple m254 254 :=
  multiple_all (dividesBlock_ok (hi := 254) legal254_0)

private def m260 : Nat := 0x720aeacc5030139fab3642d8c490038fb60eaed97c92b00e6370cbbe53ad01a6e3c264d659a2e518cee859b0c3300

set_option maxRecDepth 32768 in
private theorem legal260_0 :
    dividesBlock m260 0 260 = true := by decide +kernel

private theorem ok260 : Multiple m260 260 :=
  multiple_all (dividesBlock_ok (hi := 260) legal260_0)

private def m270 : Nat := 0x7b1c4f05bd14563f1e585c5b76f92308345d8bbaa19d6df41852f4c19ede444783e08ad0f0d57be62ee40d4a744522100

set_option maxRecDepth 32768 in
private theorem legal270_0 :
    dividesBlock m270 0 270 = true := by decide +kernel

private theorem ok270 : Multiple m270 270 :=
  multiple_all (dividesBlock_ok (hi := 270) legal270_0)

private def m286 : Nat := 0xab1c5b2118a07070b7af681f2e0e097835985430e17a7815bc8c4fad73f0ac86a002d1058e855c5cf75bb00f74deead5fb36ab100

set_option maxRecDepth 32768 in
private theorem legal286_0 :
    dividesBlock m286 0 286 = true := by decide +kernel

private theorem ok286 : Multiple m286 286 :=
  multiple_all (dividesBlock_ok (hi := 286) legal286_0)

private def m312 : Nat := 0x12f258a552519839760b058edd415f5514d45d68cfe7b9767834b7678b3370ae1a0c5007e0826689ef2cb9bad3b0954dde76289a7dec82900

set_option maxRecDepth 32768 in
private theorem legal312_0 :
    dividesBlock m312 0 312 = true := by decide +kernel

private theorem ok312 : Multiple m312 312 :=
  multiple_all (dividesBlock_ok (hi := 312) legal312_0)

private def m338 : Nat := 0x30d2f970b90f7c8e8650e43b043e574628a665eceebed2629904bec0f4a56eea4315067b247b75623c0390e17ecf602ee4217ca8ae42dbc0edf466f00

set_option maxRecDepth 32768 in
private theorem legal338_0 :
    dividesBlock m338 0 338 = true := by decide +kernel

private theorem ok338 : Multiple m338 338 :=
  multiple_all (dividesBlock_ok (hi := 338) legal338_0)

private def m357 : Nat := 0x366d8fce25f3a21c34db4f1f5c407c27edd0ce000e7f76cf9e25a93fd5ea1c8649aed0fcfa7b21a3e4076ffa343d62531d11fb694f76a066e2f0c6f69fbe2700

set_option maxRecDepth 32768 in
private theorem legal357_0 :
    dividesBlock m357 0 357 = true := by decide +kernel

private theorem ok357 : Multiple m357 357 :=
  multiple_all (dividesBlock_ok (hi := 357) legal357_0)

private def m358 : Nat := 0x366d8fce25f3a21c34db4f1f5c407c27edd0ce000e7f76cf9e25a93fd5ea1c8649aed0fcfa7b21a3e4076ffa343d62531d11fb694f76a066e2f0c6f69fbe2700

set_option maxRecDepth 32768 in
private theorem legal358_0 :
    dividesBlock m358 0 358 = true := by decide +kernel

private theorem ok358 : Multiple m358 358 :=
  multiple_all (dividesBlock_ok (hi := 358) legal358_0)

private def m360 : Nat := 0x4c53a4aa1738a8558e1f8bf4fa5e6e1bfe7fd0e21454bf9d26c6d05884fb4e0051542712c342ac2cd4c66e07df4214e28dc43790ae6f5af0483fa703da03a8b100

set_option maxRecDepth 32768 in
private theorem legal360_0 :
    dividesBlock m360 0 360 = true := by decide +kernel

private theorem ok360 : Multiple m360 360 :=
  multiple_all (dividesBlock_ok (hi := 360) legal360_0)

private def m364 : Nat := 0x5aa35389fb9347e598c57632e95022c13e37c80c7824a38a9e0c17691dea6ca06093ee6647df2c753caba2a9591e78cd085901fbcf243bfd55cb965492e45852300

set_option maxRecDepth 32768 in
private theorem legal364_0 :
    dividesBlock m364 0 364 = true := by decide +kernel

private theorem ok364 : Multiple m364 364 :=
  multiple_all (dividesBlock_ok (hi := 364) legal364_0)

private def m381 : Nat := 0x11849b9dbf59d2ae6e1dccec1551b0d1e8e02810787e1aeea68da58253970d601b07ba7680379e0013f2b0b52390e7d8eae243aebc8ffb97061376d3c5f247d7ac678cab00

set_option maxRecDepth 32768 in
private theorem legal381_0 :
    dividesBlock m381 0 381 = true := by decide +kernel

private theorem ok381 : Multiple m381 381 :=
  multiple_all (dividesBlock_ok (hi := 381) legal381_0)

private def m390 : Nat := 0x27d3223196f1783770ef994bb7db4d64c3540eb4a99c56c407fcc5820e7dc6753a930ac2c32df01e175959fe5b51bd429ec1cf73ee45a7296ddd21c421e1f198eabd0bc702a900

set_option maxRecDepth 32768 in
private theorem legal390_0 :
    dividesBlock m390 0 390 = true := by decide +kernel

private theorem ok390 : Multiple m390 390 :=
  multiple_all (dividesBlock_ok (hi := 390) legal390_0)

private def m416 : Nat := 0x9a8ed36a9241b715c8f30b4c995f1a1359c08f105dad064da0b5bd14987d1fd2ead8a38328e954732d0446c30fbdb9662f3356292bef6868e98ca7bc97dc3d2e2563b4e49d7440addd00

set_option maxRecDepth 32768 in
private theorem legal416_0 :
    dividesBlock m416 0 416 = true := by decide +kernel

private theorem ok416 : Multiple m416 416 :=
  multiple_all (dividesBlock_ok (hi := 416) legal416_0)

private def m442 : Nat := 0x7ef807a2514576a248531dfa70aadea50ccfa52bede64bd2309c6565f628a4a2a4c806e1aade76413f054b98127f0e8114b82f4a2fdd5826a14551f144c6c6175e417aa0e9dcd776965e51c36a84b00

set_option maxRecDepth 32768 in
private theorem legal442_0 :
    dividesBlock m442 0 442 = true := by decide +kernel

private theorem ok442 : Multiple m442 442 :=
  multiple_all (dividesBlock_ok (hi := 442) legal442_0)

private def m468 : Nat := 0xff72b11b913686f7757a3ede3a8e7c1b68a72df0aea6e2c21e4eacc54a04975713276c0e9661ca240adedf851f9fcc2706a4356b299712dfe8a5415ce601c5bc3f8d2b8e3e7fadff2e2fed2d01e3835e4dbde4abc900

set_option maxRecDepth 32768 in
private theorem legal468_0 :
    dividesBlock m468 0 468 = true := by decide +kernel

private theorem ok468 : Multiple m468 468 :=
  multiple_all (dividesBlock_ok (hi := 468) legal468_0)

private def m494 : Nat := 0x6cfed9f30748e03093c83251ce2811cfd887885ad9d1b561c7b50e78dfb4ec2f7ef529306766aa13437c82dd723d7a48b14a5dddeaea69f551b6e1861fc672431b5b098fec287e36ec908e8d69714814aa7b080bddd40742b00

set_option maxRecDepth 32768 in
private theorem legal494_0 :
    dividesBlock m494 0 494 = true := by decide +kernel

private theorem ok494 : Multiple m494 494 :=
  multiple_all (dividesBlock_ok (hi := 494) legal494_0)

private def m505 : Nat := 0x1a1716acff3f54e886bedeb2028949c7fcce4cbed1b5c573236316126559ed5d5c3b787b91ef444fd79267cdf88888e3729e9b6526db5bac189ee6fea83f0331b1d64013652d1f1abf0b37fc67e46d8b50e10e5081a9c0db29b3a700

set_option maxRecDepth 32768 in
private theorem legal505_0 :
    dividesBlock m505 0 505 = true := by decide +kernel

private theorem ok505 : Multiple m505 505 :=
  multiple_all (dividesBlock_ok (hi := 505) legal505_0)

private def m506 : Nat := 0x1a1716acff3f54e886bedeb2028949c7fcce4cbed1b5c573236316126559ed5d5c3b787b91ef444fd79267cdf88888e3729e9b6526db5bac189ee6fea83f0331b1d64013652d1f1abf0b37fc67e46d8b50e10e5081a9c0db29b3a700

set_option maxRecDepth 32768 in
private theorem legal506_0 :
    dividesBlock m506 0 506 = true := by decide +kernel

private theorem ok506 : Multiple m506 506 :=
  multiple_all (dividesBlock_ok (hi := 506) legal506_0)

private def m512 : Nat := 0x67bfd02bef01d7a4a7d3018fde15ef65434c5d2ecdecd32bdab805c5270799e540c47d1b625175a57f3c30c90e4ef05875cab5f03c844a8a59e7e290a90a92b39d2dfacd20556db05bb29ca1b5225b9bff9ef2ec239d08e783d4661600

set_option maxRecDepth 32768 in
private theorem legal512_0 :
    dividesBlock m512 0 512 = true := by decide +kernel

private theorem ok512 : Multiple m512 512 :=
  multiple_all (dividesBlock_ok (hi := 512) legal512_0)

private def m520 : Nat := 0x67bfd02bef01d7a4a7d3018fde15ef65434c5d2ecdecd32bdab805c5270799e540c47d1b625175a57f3c30c90e4ef05875cab5f03c844a8a59e7e290a90a92b39d2dfacd20556db05bb29ca1b5225b9bff9ef2ec239d08e783d4661600

set_option maxRecDepth 32768 in
private theorem legal520_0 :
    dividesBlock m520 0 520 = true := by decide +kernel

private theorem ok520 : Multiple m520 520 :=
  multiple_all (dividesBlock_ok (hi := 520) legal520_0)

private def m537 : Nat := 0x26c162f0fe5e5cf987167b951dbaa335d268fb81eb0674961a7937ce61dd92c60efb782b1e832c84cfe3e689f19c1653a7fef994315ad07a4483006db6cffa42ccd0f869008d67056b5f59c8ad659c7fe14e4b26a41ac44ef3954f8ef711ae00

set_option maxRecDepth 32768 in
private theorem legal537_0 :
    dividesBlock m537 0 537 = true := by decide +kernel

private theorem ok537 : Multiple m537 537 :=
  multiple_all (dividesBlock_ok (hi := 537) legal537_0)

private def m546 : Nat := 0x51e6ae17498d6a7b527a832a1fd36ae8bda7db818daca46135f22aef24d13f2c8da96cf31f7b3514ab549e318396db2eca05d56e2c4cea9262c8d7e7db5583df2ad59cf5e62ad2b673e880bd166fbbba3f2274d0a8cc90dad8c2892120205cb600

set_option maxRecDepth 32768 in
private theorem legal546_0 :
    dividesBlock m546 0 546 = true := by decide +kernel

private theorem ok546 : Multiple m546 546 :=
  multiple_all (dividesBlock_ok (hi := 546) legal546_0)

private def m572 : Nat := 0x10375926c02040ceb91199c384ab29631035e5e48b3fb58dd48c16aacc0b639bbd5a24df4fbcd32f12dfd0bb5c37a72c765eab5b9b7a9176619478b873b3b7273246b89950775994e20f4e3378fc9e6dfe2762af81bc1fb622a42f99b8dc4feb41be29815dea00

set_option maxRecDepth 32768 in
private theorem legal572_0 :
    dividesBlock m572 0 572 = true := by decide +kernel

private theorem ok572 : Multiple m572 572 :=
  multiple_all (dividesBlock_ok (hi := 572) legal572_0)

private def m598 : Nat := 0xc221e1bd1296bca747881ba7ae3ad071008f1636ecc93caccbe146eb7923d83b84abe0acff175bafa077adb2c4c0f54c7152aa6065a152e30b098226e080f211424da04cc192b5c24660ab5866d354f53f5cf1f2e89527279de9f7ce3781b341c6ac430fe8efe0a76e00

set_option maxRecDepth 32768 in
private theorem legal598_0 :
    dividesBlock m598 0 598 = true := by decide +kernel

private theorem ok598 : Multiple m598 598 :=
  multiple_all (dividesBlock_ok (hi := 598) legal598_0)

private def m624 : Nat := 0x89d488e173f519b948183316efa1ad9077b62cdec5ede2727e6ddb35015a7e22d70c0c8979c83ad30b2e0e0f5e7b7c0483d0f4186a61b83d794597acf9238916949e5714851b8f2e9333376c4f01e568b116ed36a1ffddd5ad0a04b2b5d64a16d0e3dc934c796d00c51fb3492620933200

set_option maxRecDepth 32768 in
private theorem legal624_0 :
    dividesBlock m624 0 624 = true := by decide +kernel

private theorem ok624 : Multiple m624 624 :=
  multiple_all (dividesBlock_ok (hi := 624) legal624_0)

private def m650 : Nat := 0x697797c385f1988990e368bc9260787ff3b2b9b307026d400559a221ac796cae916fded692f395cd5484245c007d4c21a1be2ba924789455aa082dd3a4c285776904a94b8beafee601cc4213f53f0c65d8f2da67587a70bbda85ca042677ef6111e5126d549e42705d5341b6a51274e030f1e5c26e00

set_option maxRecDepth 32768 in
private theorem legal650_0 :
    dividesBlock m650 0 650 = true := by decide +kernel

private theorem ok650 : Multiple m650 650 :=
  multiple_all (dividesBlock_ok (hi := 650) legal650_0)

private def m676 : Nat := 0x125cced5398b8f5e8fa4e29d46f7984d39426bf996ff0960e43d8624b3f3c19e383e66fd02936da6d05c1f8c4eb86efd4fac8830cb9a7c32b0b9b9f87f39075c2e3f3ad5724f1fc5545aca87652ae1f877785a894148f663aa588b6b0695ca8e35d72207fe6e7e1d68feae40f6d5f77d61740d8e83643093a20a00

set_option maxRecDepth 32768 in
private theorem legal676_0 :
    dividesBlock m676 0 676 = true := by decide +kernel

private theorem ok676 : Multiple m676 676 :=
  multiple_all (dividesBlock_ok (hi := 676) legal676_0)

private def m702 : Nat := 0x3bd9633e923a8e395fed9a9d05185afd22a84f4ad6792fb6e8a952f02ab4055e51d546425215e92b3cb1ba85f919900e98360db033893a628c0900dd31876f5d235f8dc2802a9a1ff23fb7bbc96e8d7716afc64729d8399903488681228277415c81fc03427d2e4f300c0971e2bf8007594c19e9ec4fd394fd793824ce1ca00

set_option maxRecDepth 32768 in
private theorem legal702_0 :
    dividesBlock m702 0 702 = true := by decide +kernel

private theorem ok702 : Multiple m702 702 :=
  multiple_all (dividesBlock_ok (hi := 702) legal702_0)

private def m714 : Nat := 0xa5c10fdc4afc2be4e6ad0d34df1c73ff10fc239a43fda125925cf2b3264492de38a3ab95ad56aec4bf1839950ae3cbf86b8db3e8febb0eb2edd4ef649a2c176cf2f7a39bacf5fcda79ea77db14df2dcad1d4d02316e3d784c617dc83a49354480533fef50724b1415011562868fc5d945a4fc3c4db7914fba200b87deed547200

set_option maxRecDepth 32768 in
private theorem legal714_0 :
    dividesBlock m714 0 714 = true := by decide +kernel

private theorem ok714 : Multiple m714 714 :=
  multiple_all (dividesBlock_ok (hi := 714) legal714_0)

private def m720 : Nat := 0x1d1893b8bb69a3f47e3e008177ea0e9c960b427fe44f5579886130da5287a987e2113aee961d674da94b509b99995c9deb612fc4b636f5e4889f90c5b8d01d5cafe6584823ac6e1299c6986a04f9ed19ca354b4928d49ea4de85d0455bb39c9b6469d09122f100dd66fe0b0fb7edccad3a9a606d5e46911eebc000629b1c902c2e00

set_option maxRecDepth 32768 in
private theorem legal720_0 :
    dividesBlock m720 0 720 = true := by decide +kernel

private theorem ok720 : Multiple m720 720 :=
  multiple_all (dividesBlock_ok (hi := 720) legal720_0)

private def m728 : Nat := 0x52a0cb819c39009b5282136fab89af7eae19f9d9315d4bbc224c01bc005f4270e2feee5b8c4d805d8bc4e1e9e13286047770fea7a176144bfffd24217fd70362378724b4dd4eac96d2b2fad51421c0543d3d58ccc2f3ce8633ee0274f76b11bd4a287f4c2a3a6974bf7b7169a354503ff16c67d696ba661ecf7e4118067e1d6d76a200

set_option maxRecDepth 32768 in
private theorem legal728_0 :
    dividesBlock m728 0 728 = true := by decide +kernel

private theorem ok728 : Multiple m728 728 :=
  multiple_all (dividesBlock_ok (hi := 728) legal728_0)

private def m754 : Nat := 0x4424d077961e5531858d2dbc433e58d44ce95a018eb34297591057227b44d8884ab887b778a08089805b002b813ae37341698a48abefbd29cfbaa5a9e13a5a5766dbf80c84b8a66c5feafc3dc084c64cfcff503221b907a9343acd259b347e7affd8c74b7e41c775bcdf542ec074cc97af9a5d7f6601e203035b9c6583cdae697c7c3baf9b0c7a00

set_option maxRecDepth 32768 in
private theorem legal754_0 :
    dividesBlock m754 0 754 = true := by decide +kernel

private theorem ok754 : Multiple m754 754 :=
  multiple_all (dividesBlock_ok (hi := 754) legal754_0)

private def m759 : Nat := 0xc980dc719ee7b1eb6fea783db2d75cabc76e07269af813e98a5d51a8f682944b04f3a95187b29c16988d1780a5232293d06d15e8e46bea5ca342ebdf57018d247328747d0476041e77a1dbe29a489e61a81ef8243db823a75771e0a033f23a01b68c05523c5882cf278063ee3f1960fc8a437679b8a39152e8ede5782ebf34bded1b5c7e457be4c200

set_option maxRecDepth 32768 in
private theorem legal759_0 :
    dividesBlock m759 0 759 = true := by decide +kernel

private theorem ok759 : Multiple m759 759 :=
  multiple_all (dividesBlock_ok (hi := 759) legal759_0)

private def m780 : Nat := 0x15392a3dcf90722f63b462b950803c39075e70edd8d7ffe82dd4fe6891e4ae1060bbb8e351b79132e6326148b569e8388ffd5be4ff7d600a82971c11ece7049250741df2ce09284249a01776a1d5eb4626b25bd5af689c921db480e4aae18c2d02ecad40d105d4469f1072938b657e67982e7ea58499c8e0784715819caf0a23e151fd04c90b3a61330d9b7a00

set_option maxRecDepth 32768 in
private theorem legal780_0 :
    dividesBlock m780 0 780 = true := by decide +kernel

private theorem ok780 : Multiple m780 780 :=
  multiple_all (dividesBlock_ok (hi := 780) legal780_0)

private def m806 : Nat := 0xcb2051f8fbdf03caed6c894c8ea683e2f535f427797f380402ff6637862cc3af42434c08aeb03e903dcf38b6aa43338fb2a4a90e9500cd3e37640fa8d3f600f1f841884e47d106af86b757f0ebe3ed3c3606d80f0644e35e3a8c000c0e3897e320d88424b549a16f350da409808b9031b03527215a3ef7e1d94a9ea6b4420db5edd9faf557c8156c1f670108439600

set_option maxRecDepth 32768 in
private theorem legal806_0 :
    dividesBlock m806 0 806 = true := by decide +kernel

private theorem ok806 : Multiple m806 806 :=
  multiple_all (dividesBlock_ok (hi := 806) legal806_0)

private def m1009 : Nat := 0xec70340ba495ea5a82280f736c69deb10c5207d38fb358375c4449564e47618f884def71da9fc8170fe49002bc8079c3e2d24c9531eafe216008ef9cb5014a8ebfbd6adfb4693194d649954dbf61f2af3591eef93163f9070186ebdb33f5f53bf804414de33667834203eecbab304b13b200b59b6b53e61386f52a5ceb080c1833828942ac3b9947572f238d42f14efc45a16c196038d56a1152626353eac72f01a6d3aa70b2c9a4cfe1064bc3c46fc9b24e91da00

set_option maxRecDepth 32768 in
private theorem legal1009_0 :
    dividesBlock m1009 0 1009 = true := by decide +kernel

private theorem ok1009 : Multiple m1009 1009 :=
  multiple_all (dividesBlock_ok (hi := 1009) legal1009_0)

private def m1010 : Nat := 0xec70340ba495ea5a82280f736c69deb10c5207d38fb358375c4449564e47618f884def71da9fc8170fe49002bc8079c3e2d24c9531eafe216008ef9cb5014a8ebfbd6adfb4693194d649954dbf61f2af3591eef93163f9070186ebdb33f5f53bf804414de33667834203eecbab304b13b200b59b6b53e61386f52a5ceb080c1833828942ac3b9947572f238d42f14efc45a16c196038d56a1152626353eac72f01a6d3aa70b2c9a4cfe1064bc3c46fc9b24e91da00

set_option maxRecDepth 32768 in
private theorem legal1010_0 :
    dividesBlock m1010 0 1010 = true := by decide +kernel

private theorem ok1010 : Multiple m1010 1010 :=
  multiple_all (dividesBlock_ok (hi := 1010) legal1010_0)

private def m1016 : Nat := 0x3a797fdf21245385825088523bbfeee3295c098f827a0ac13101a363283c0750cf65c647d861a42c341e36ddad3e861d4208a290a5e86df9a11035c27183e1c06dcb887e734e44131f3f12bcca64e954f4efa76a010709868b90ae34a649c43664c68d6693416479a64398febec661914ef5cce9fffb2fd6b450820a1ae06d7dbc3d38924d387d5874bfd87adf9e4dd8c3f87c0c069c0e47cb68aff530b10062d018923916ff377e92a956de9cda84e591e90e723a200

set_option maxRecDepth 32768 in
private theorem legal1016_0 :
    dividesBlock m1016 0 1016 = true := by decide +kernel

private theorem ok1016 : Multiple m1016 1016 :=
  multiple_all (dividesBlock_ok (hi := 1016) legal1016_0)

private def m1071 : Nat := 0x8d2e60d9f2f59a4fcc757d5e5c2b672372cc3e8ea36bc294ad68f939b65b133c4d167596cf4e9dff7de252888d5c87384ba5453a608169bd0e01ac5dfba5ccb45e71b308f445b1fb8af238f69f39690faa34f192f0b6a3103595e9c1be5a3f91aa7537c5ce54936b04855eece3ce441f31d86b05303552f983ed67b0d1dfe5c64f0a7b2cf871e76b0fb3c9db052ce23c097cc7c12d6e0df950b5d62d05ac6cc9a75b6219bc963719efc79c1357c3e95213846a33fdbb9fc7704d9c0e188000977dec00

set_option maxRecDepth 32768 in
private theorem legal1071_0 :
    dividesBlock m1071 0 1071 = true := by decide +kernel

private theorem ok1071 : Multiple m1071 1071 :=
  multiple_all (dividesBlock_ok (hi := 1071) legal1071_0)

private def m1427 : Nat := 0x493e67ac364655c00f4f1ec722e241480b4bfa3687c8c86e58181bf2dd252d2268d1409535c36b3906f4016321dc639ac378344c52ebfea907044a006c7adf4e141c8055384bea3083c9e2d3078d3f884848942c8927f0de299ce1abaf53cb2d36622ac055711e826707cf015424431abff57c981a63dffe0b3032b0cdc44643d051a0832fa526b883827ccd31a2f1eb7143eca6b6534d62a6d331e25220a516cd6556b631e2788642f76760db0626e7f7b513d5969640f373a6fbf0d8e934797fb359428ab84a78d65d7134855f7e27bccea1a3873c23658a658040f7f62b3965f83d5d0d3aad4a04672478f5efafb1de1be0bdc53f6867c2a32b2c0400

set_option maxRecDepth 32768 in
private theorem legal1427_0 :
    dividesBlock m1427 0 1427 = true := by decide +kernel

private theorem ok1427 : Multiple m1427 1427 :=
  multiple_all (dividesBlock_ok (hi := 1427) legal1427_0)

private def m1428 : Nat := 0x493e67ac364655c00f4f1ec722e241480b4bfa3687c8c86e58181bf2dd252d2268d1409535c36b3906f4016321dc639ac378344c52ebfea907044a006c7adf4e141c8055384bea3083c9e2d3078d3f884848942c8927f0de299ce1abaf53cb2d36622ac055711e826707cf015424431abff57c981a63dffe0b3032b0cdc44643d051a0832fa526b883827ccd31a2f1eb7143eca6b6534d62a6d331e25220a516cd6556b631e2788642f76760db0626e7f7b513d5969640f373a6fbf0d8e934797fb359428ab84a78d65d7134855f7e27bccea1a3873c23658a658040f7f62b3965f83d5d0d3aad4a04672478f5efafb1de1be0bdc53f6867c2a32b2c0400

set_option maxRecDepth 32768 in
private theorem legal1428_0 :
    dividesBlock m1428 0 1428 = true := by decide +kernel

private theorem ok1428 : Multiple m1428 1428 :=
  multiple_all (dividesBlock_ok (hi := 1428) legal1428_0)

private def m1432 : Nat := 0x198d958b44af69ca91574a6cd95b8f667270f1bb263f3c6cff1be9402ac7084f113180d80e51bd58553d00bbe5c0337fee51dfbee0adf5485842af1145d89e07ed643185bb33fc240cfa5ef23f92773a3bb7d231c999bf3881e48b7b359aebd236091f8a39cf06f4de91e96826aae6a945185507d0b4f815514740af4ec989c3889d7a4fc48f4e123f61762a5661290673f4027fe97befef7ad38e574547039884886ad0704752ac573cf040fa699572cd9b5c7b74194b88ef4931c576acdc1ea35d421407056b7b4849798ea2c7e0b33d0ed6c45d1e2b195cd8894eaa8211f476632ae886ad8894e2a93be9734d2efbbdcd19d834e0af1cb3178cffcb25400

set_option maxRecDepth 32768 in
private theorem legal1432_0 :
    dividesBlock m1432 0 1432 = true := by decide +kernel

private theorem ok1432 : Multiple m1432 1432 :=
  multiple_all (dividesBlock_ok (hi := 1432) legal1432_0)

private def m1515 : Nat := 0xfe6803f51b3597b68fbe88294392278159a4706c33e9864bb3a13b2140b8db5a8d97915c0196c639e073de188b09b0f4eb01976a1ca9072b8063389b67b02167dad3f805b8eee1fd64bffe22de39ae1d3b9a6484587f5a0ae8ea4b9d76f795d01bc60458dca59979f4c89abf2dac22c542d516050f2c8788eb76a7b02b46ea527ea8c6c6b69c22af4516749aa8a49771c2af2b8833a6533828f06c53f84ccc51213325c2c5557564c60272061a48c59fbdcf521bcfcfebdee6b4fe72da5643349373b516a4778318558e841232963ab0ec3259f05076e017aace41af0714ea4297a89931e264d8a152fb992776afda47f17511f3a72a2605d556687309326929abfce43d03391f1a61172ef4cb589cdcc00

set_option maxRecDepth 32768 in
private theorem legal1515_0 :
    dividesBlock m1515 0 1515 = true := by decide +kernel

private theorem ok1515 : Multiple m1515 1515 :=
  multiple_all (dividesBlock_ok (hi := 1515) legal1515_0)

private def m1599 : Nat := 0x1960ae3c6608b493c103acb86cad3048952710478dfa5438a62c546f0912f20a07cd29de44ef0e850d8e14aa836e57b4cec73f90ffe9d36d94b925b5c604d35e54b0b081a939d7e3b5bd833131464deda6fb1bbbb82eedbd4f52f6fa947d21a2ce123e91bf62496d5a7e84188fa6be9f2557971d978a5b30333c8f4790bc7de766a02fac5b70b799eddb9e37d32a5e66ef5ef6547830bbad9b88c6536be675c3fc6f53ed1c4c8138420c24872bfbeef2a75900b8ec72cc0b9489fa6bb046c4779136f2c5f13f56464ba270e52507a50e48ab7772e83d89612bc3a5e7f999fa62e63d39fbe158c45bd0d38e6ae87b4bf52290fcc9dba3afe5cdeb249c401cee33a22e708d52e450dba902c3c5d9607e2b240d78565be44ef0909e6bd3c3bceec00

set_option maxRecDepth 32768 in
private theorem legal1599_0 :
    dividesBlock m1599 0 1599 = true := by decide +kernel

private theorem ok1599 : Multiple m1599 1599 :=
  multiple_all (dividesBlock_ok (hi := 1599) legal1599_0)

private def m2018 : Nat := 0x4f11b46185d284fc6dc9d65a77b3f8de756421c4986f89d299b6c1bb2980b5e390632ba35435123206426dd6b94efcc1970444c459453671f011b37ca7f3f9f7911fdf2a6c799be5eeb97b2b2a9fad8436514038215a379071d8d4890f1025b89d4a5020c580f783d9b0a25b811bc2ba6643c1b7233057e36351b86a51583f130e2ee1125412c8f10668b9ef4485490ad39bd2e9229c55fb0a4d81930b43fa16a15f92f21a1195600eccd93c99c99e9b09b6f5234ae0bff125f8dee02401a7f48ca2c3f908e4a6a720afbcd866484ccd3ed35486ae3872ebf29927abdfea55e68db899d4bdd1786040e036ca09ed731fbfe9dcf7d4b07799fa92bda1904bf9d21af083588f5b9e6c1baead6730014675c55d52a6e33d20e451bde019e9440b007dd7ee78af6aa06a0e00a8ebac087697d24f2b7183d715b0985656bf48be227f7e446b401139be663632442c93444cbf26b936b0565cecbdee63d6f713af2075e785a3e3d34bd4280645d400

set_option maxRecDepth 32768 in
private theorem legal2018_0 :
    dividesBlock m2018 0 2018 = true := by decide +kernel

private theorem ok2018 : Multiple m2018 2018 :=
  multiple_all (dividesBlock_ok (hi := 2018) legal2018_0)

private def m2024 : Nat := 0x4f11b46185d284fc6dc9d65a77b3f8de756421c4986f89d299b6c1bb2980b5e390632ba35435123206426dd6b94efcc1970444c459453671f011b37ca7f3f9f7911fdf2a6c799be5eeb97b2b2a9fad8436514038215a379071d8d4890f1025b89d4a5020c580f783d9b0a25b811bc2ba6643c1b7233057e36351b86a51583f130e2ee1125412c8f10668b9ef4485490ad39bd2e9229c55fb0a4d81930b43fa16a15f92f21a1195600eccd93c99c99e9b09b6f5234ae0bff125f8dee02401a7f48ca2c3f908e4a6a720afbcd866484ccd3ed35486ae3872ebf29927abdfea55e68db899d4bdd1786040e036ca09ed731fbfe9dcf7d4b07799fa92bda1904bf9d21af083588f5b9e6c1baead6730014675c55d52a6e33d20e451bde019e9440b007dd7ee78af6aa06a0e00a8ebac087697d24f2b7183d715b0985656bf48be227f7e446b401139be663632442c93444cbf26b936b0565cecbdee63d6f713af2075e785a3e3d34bd4280645d400

set_option maxRecDepth 32768 in
private theorem legal2024_0 :
    dividesBlock m2024 0 2024 = true := by decide +kernel

private theorem ok2024 : Multiple m2024 2024 :=
  multiple_all (dividesBlock_ok (hi := 2024) legal2024_0)

private def m2142 : Nat := 0x6ccb189addc68c15ab3cc60e1a35a5c2d6d9031b54ff4069f76846deaec2f1191b66a48f3c5858b896b4fbf5bb77107ab4f9a75d9445ea7de412976ee45beae4cd27db85c1b9d75cb198c3918a202cc66511eafcc96e8f46df9aec6cd46775467168655a1e7382f3ba4bc790ff1092489168e4a4e2af6a5104009c7991907c4ea342691f514538547cdaf55a706f48785caf603a2e574b1c2c7b6058c9355210bc157a0b91914e56fe437f6da0813444d8ee73c0d33a46201b866927e0b76aeda79fffac6c51050fa1576a0bc56bd48bb643006d88156a6b25851e404025869a0fa3a23f708c84f45abd06457c250ef0106e394681998765a4612fe9d883a37871236a397b065985c1b0a4d08c6bd2d5ab19262917887bf23b42dd6cf852dd77c1c08207c6fd861920164e4c102b7119eac012c2b084f0015c1060e81bac28f03cf329e8d165edb2f9524a8c95ea49461b97682bbda183ff31b2b8d90cf0ab3858726059209671c15e1cf857d67775ec396eab5f5e9c205137ab44cd8ff5dd9852de800

set_option maxRecDepth 32768 in
private theorem legal2142_0 :
    dividesBlock m2142 0 2142 = true := by decide +kernel

private theorem ok2142 : Multiple m2142 2142 :=
  multiple_all (dividesBlock_ok (hi := 2142) legal2142_0)

private def m2854 : Nat := 0x2b9006ffc35b211a4b9e92c396d2eb059b1cf34d9f02d9250464b655008842c0e00f3a75a1bb66dda162ce68f871f80abcad4ccf3a9640d4bc3758e25306bfc7757f888374afbe34cd7357b80d366d017842049da61ae8b775d86b4b45f3c5b1b1acc105980be73c13e2e14c71affdb8f33ed0229e7aa61264b765fd45c7a142f172fd1d5b7c4e5fb3f0b7cc6e3d3630b0ceb676b94f58674a6d3617168dfaa747b58f189e9d8247fcbbec1ae008e250ca9cc166f8c0e52d6696dff05d11c1a988ba5efba9281decaba418945dd42860a54f534be642f530611fc283ef4954e79e20be6654b5cf51b81a666132186215ee4bdb71b9185bffba2587fc7b1bcd3cc24515dcda7136ae0b1b9b04d2b9f833c38c520dc6481eb8737a346c8f6cc404015a386e756c8d852727bcb3ed5b5d40fbc2199c60ae9111067dea2501b13ee789fd5eb612f6116ef8c4c41e3be73140f7c7f785c871af9ead6f7bac7ebf6dd6a96ddcba516e0d7153bbda88df8f4dc8b9e4919b6854884d92bd3f76dce8e6cc6a43a3090302456f861b85cc6ac8a92d80e925638cca74cd4b4132d52899d5a9c39951aeb755e942b7f0fa87f38630f902bad44dd23f7baeee13a7e63747256103f2cda5dbeb07411bcf0f9e51c5a1e3647abb2125605c891f756a22984fcfbbc2406ec315165b34b9f141f51ddb52108bb80d77ae6af065c167d8963e3413d776562be150800

set_option maxRecDepth 32768 in
private theorem legal2854_0 :
    dividesBlock m2854 0 2854 = true := by decide +kernel

private theorem ok2854 : Multiple m2854 2854 :=
  multiple_all (dividesBlock_ok (hi := 2854) legal2854_0)

private def m2856 : Nat := 0x2b9006ffc35b211a4b9e92c396d2eb059b1cf34d9f02d9250464b655008842c0e00f3a75a1bb66dda162ce68f871f80abcad4ccf3a9640d4bc3758e25306bfc7757f888374afbe34cd7357b80d366d017842049da61ae8b775d86b4b45f3c5b1b1acc105980be73c13e2e14c71affdb8f33ed0229e7aa61264b765fd45c7a142f172fd1d5b7c4e5fb3f0b7cc6e3d3630b0ceb676b94f58674a6d3617168dfaa747b58f189e9d8247fcbbec1ae008e250ca9cc166f8c0e52d6696dff05d11c1a988ba5efba9281decaba418945dd42860a54f534be642f530611fc283ef4954e79e20be6654b5cf51b81a666132186215ee4bdb71b9185bffba2587fc7b1bcd3cc24515dcda7136ae0b1b9b04d2b9f833c38c520dc6481eb8737a346c8f6cc404015a386e756c8d852727bcb3ed5b5d40fbc2199c60ae9111067dea2501b13ee789fd5eb612f6116ef8c4c41e3be73140f7c7f785c871af9ead6f7bac7ebf6dd6a96ddcba516e0d7153bbda88df8f4dc8b9e4919b6854884d92bd3f76dce8e6cc6a43a3090302456f861b85cc6ac8a92d80e925638cca74cd4b4132d52899d5a9c39951aeb755e942b7f0fa87f38630f902bad44dd23f7baeee13a7e63747256103f2cda5dbeb07411bcf0f9e51c5a1e3647abb2125605c891f756a22984fcfbbc2406ec315165b34b9f141f51ddb52108bb80d77ae6af065c167d8963e3413d776562be150800

set_option maxRecDepth 32768 in
private theorem legal2856_0 :
    dividesBlock m2856 0 2856 = true := by decide +kernel

private theorem ok2856 : Multiple m2856 2856 :=
  multiple_all (dividesBlock_ok (hi := 2856) legal2856_0)

private def m3027 : Nat := 0xedbd9015eecdc59e7475042cf02cedbf224131ed8d00c53674bb4cc929c283c894236c909e0fa5845603345a14a7c085e6847d127226c9967aa2edb1bb8f10d155d5e6a591a0276700f8cfed952a741bf4dae09b2e187d0443cb95c94a5769a82141412caef11337ffc2d541ed52a1046ad4827a324ca220ee4d412db6f6c87a547fbf8af1e4f38c3cc6498ec21918d62286581f9750d0e58ecb100023f29020892b898660648794eb3d2bcddfd5e8c2cd22054d20c2349a73f018d01a7ae970ebbc213b9f06a4357735001d95537c0cd12f634729df12921e398b09388e64a7467b9305d756539125396627ba874321d05ec5b1bba117f6934394354b0b6a97264759e934134e8d543bda09c8d5442d055619690d426328758a1b0a89b07e650f4fb9f860eebcc90d84710453d8a287cfccb98b3115ab99e34f3c21af2cfd106a9bf574f2ab6e592b82b39264be5454e1f1543740ce9fbdf3cdfbc16112892d2159a1a3d120e0e012bb90f0bac67d210813f81bcc09fcd766a12695acd0b959d15b42a644af6b3023d494aab76163c1e141d902febf9e5b837e6bc048142417a8aaf1509bb5b0a9aeb4f1408e81c57001f0218360489260c27557498cd872059a2b2be56be964efdcfdc95bd3d1bdab6e3eee15df98aac02b8b47c229d2f50693dc828b7ff6ab4eec8baa39473a51e7f1062eb1990e7e247b18774d32d27b477b5f0c2ba14aae11717f4fcb91277f8e1e5afbfa84da36e3190e4d1d8f1bd8e3105800

set_option maxRecDepth 32768 in
private theorem legal3027_0 :
    dividesBlock m3027 0 3027 = true := by decide +kernel

private theorem ok3027 : Multiple m3027 3027 :=
  multiple_all (dividesBlock_ok (hi := 3027) legal3027_0)

private def m3198 : Nat := 0x887d28a2b0b1fdd56c7bf7354f29de8f92c716d20c7db27b86f9c34031c4f0dc30892953f56899010b5a298ae7d3fde5144dff4c27e767a3ee3588c20f0d3de50753b32a123cb01c28973e04afd73c499813792461f34b433bc37024736be4b6475cf4d41f77645de348a5db3c2ce96da4d414190227164046dd75a3697f4a60ad670e10c38d0539fe2acc3455eacf18dcc9d8bb5b93eab324311477fcae26446931c511752f625402985a61f969109a307e7aecffbb65b02c2621fa01fe02c195b017775cca4a9765c7907cfdd9e916177332c5ce873fe5fb68138a215c47963ec8bfec47146f2ea2184067e3dd0318d67c22bf6d72f27d59a3d4409ac23cfec45f45c70f3381815a373cce7eb43c9f959d39bcbd3b5b62e9fd229a7d99d58b6a3c252dd6ff362d5651648e96be5ce4d83d08ca7bdac490f200dd9b577ef6796bb8947fbd0b21b88a730a9fdb92336c66af5d45a719aaefaa1134489a01d28d470f3271a97a884abeb5d32526fae13222ea560364b38145756aa776360ab8719f039a718a8e51b1ede961270f3032fc55b65e9f5cd49ae3b5fad01340367d901bf32b4e93a5684d2348f4a9a6d4e0d0ef932150c0c9121108bb0c9d4f4a4af863b575c2aa097f9aaf9c373abec64519cf643bec9dea2389730ea832e20919e51e7bda127d1ad95596bc0841ad3c9a33efce7bd0cf01c1e59742b7460d4e34d0dfc6306b4febc1443d18334400e063077e0765d8f836c71ad4bf2e6f752f7380b77e3a50073dad8491ef0cd375bd134f7d75cf2c8e1320be4ca402db800

set_option maxRecDepth 32768 in
private theorem legal3198_0 :
    dividesBlock m3198 0 3198 = true := by decide +kernel

private theorem ok3198 : Multiple m3198 3198 :=
  multiple_all (dividesBlock_ok (hi := 3198) legal3198_0)

private def m4040 : Nat := 0xcd7c23c68d7d3fbf79c704d47d9febe45eab0e16d6f594389aa9f52c8f865ddb3907cec6b974f2320b3b1cffc887a8434cd33e4783012258eadbea4b3e0723c1d838fb044e568956b0b454d1937a9ea81b8cedb971ded6cc994a869e8c2ab401ec0fe89b2365a77a6fe1ce34eca1eb72be4f7f8da83e447fa108b6eaf5e3f7ba697af946c4867c73061ab1bdd64c0b61907e80e3cafcba8e905b4c77c88d6ef6e6f7b36a79543683f7782fe180f915dce28a7bc51750595e276aedf2f44420bcef84afb9aeb0d1cbe13eb56d5366b413c870d70755f760770001972bd442ddea0b884133530f4b247a2d1fb057ea606f25a8524ffa2f68b9953b61fa407d42dbc5927731149042dc8ff6e5bb20e7bce0e481890759e0d512c56e9db511a8ab80b5d1315aeabbcb680b504b446d349d84fee4294c37e22bbe9182ac3724cb9ec3f15985c1fd72e7b3fa8d053647f59c1d5080ae843f54546750543a03b9a9ed810740c5e215aa51744e472c75c7431da4c6f00dea01fba1fae9dc24aa1dcc185b205795bf728d343bcba1809351ae69032ec5bb98a6e87f9fc3d4111477aa25e7ae0be9efda04dfe5d0aa971282145280df4abff5fa28797afb2b29c24cedea06d650b8be4e88560c427e2a3743ab86185a00c64e9d7288223dc117abd6a8cd679e8c4385a588621ce86edc9541a2c499227c5dc13a337f432f58dadc7605b1244656e39c2d61ed63aadb8291ff155bd710aa30afbbbccba0c2e2a6aa39230941b1b2cca58124252d23a15fcb14500714c5fb326cf55dbc3bf3844fc28404c92ecf2d29e4757be6ac57760d2a1d225696e8acbeaf6dd438984fd9569fc5f356178494ccac872bd7ce129567036b7b548e875890aa2707a8f18313b1e5465dd769e19a3bc5cd01387883d4d3718e654d6bbfa4ab6b66bec832343453539f0fd5919b79955e443dcf35f64bbbcde1fdee94816ba273d42fe7cf75458003a396f925fc1778272b0fe85ccbd66f758bbd4deaecbeb70a553493729800

set_option maxRecDepth 32768 in
private theorem legal4040_0 :
    dividesBlock m4040 0 4040 = true := by decide +kernel

private theorem ok4040 : Multiple m4040 4040 :=
  multiple_all (dividesBlock_ok (hi := 4040) legal4040_0)

private def m4281 : Nat := 0x2a9341b3913def6c9ef887c0394952bd5651ff195702a7db9e6690217810fbceed100b2fb1bdb07df273bf34d1d18ef7d5825142013f4457d3aba20b87045f319c3f711640cd09c43e2061aefd7e447d57692b901f8acd2f74664d0477ed44fe49638149708da32d7894a3fb74c94a4a5f87d8d7db87d8a472e64f68c7a37e3e9e70bff2bf5b4bbeb0f78005f40cdbb3289b422ac559927aa2f0b3874fd55dfdd7d5ca38253ab04e9ece6ae17826dbed5967de6aa01670c4b5a1b8f0fceb074d10158387d50a3da887977f7dee667d1bcf3a8e4f00d30635e3e2a173a7fe3cd3f73febd9142f6d9b549faa5c8f9e8bc536d7faf6161cb21a56779c56a1725928631d36ed7082386b52d7b2a7628fce3056f0cf98290dbedd25ef6e6a8bc94ad06e4df4db9105ac49d90a6a64d6234fb4c37f3d759cda1bb2057a0199aa57b99dd69e70a2797d3ec9557b69a0bd9be5dc1b00812a4b1e952389d8fd3681f79976dc63423f1014cd6c10195e67b2ecf485ab5db9df833b19808aa0c6770f5bbdefa3a6d908ead60a49dedfb7c1a1de568a0c93787d92d2f5044513ca24e0c65f5843a0e623c44216590c5d99f5da6e6268933d72ba9b0f769c02963e764ffb71a43c6d9db41d2dc17a587d3b831e6e029064fa35cec220c5ef548d561b11775a9d288d4ba5fc1a22425775de1e99cc9dcbf9432dc12bb1cd217e7800c93c46ac5fe78a9f2188633267280ccd9d3a0bdf7a61f8a98b88a9f4d12edf3cb81bb46060fe2ac5e39ff783576d2134db553341c1c77b4c064fa9ac1159d41c78dfd464a664f833ab5e49affb0598523fdbe65e2364b736371b23dd3b69fab9d6eb5da310fc2e64128a6a4819317a1786b2511036c2bad18fa42028083d7b0177b2ffb8d70c22d911e3a9fc6c02685b963612f9ff5cc433b409192fd84d208043492925fed7c98af7ca51d5ff1c1f6237f35a19f3d3d18a7aed29a3bd8973f47277c642bf7af9479e68ebe1abc1790a8562f4a733532c809aa895209d83b2ebb97e6cfdb86a401df3bd082573dd6efc2541f18f31598a607fc0238af23c4b0948023be42b369a44713acb000

set_option maxRecDepth 32768 in
private theorem legal4281_0 :
    dividesBlock m4281 0 4281 = true := by decide +kernel

private theorem ok4281 : Multiple m4281 4281 :=
  multiple_all (dividesBlock_ok (hi := 4281) legal4281_0)

private def m4797 : Nat := 0x120c2ccfe8db921fcd128faa631f3c2c6986ac4c83dc78b40468c0c832819d79b25300b39b03ee4691f975e571667cd61b0489cd95d5e6018e476623124fa0ffc952cf373885853b89a4cb3c51c6937a4164475b0d04c2d5a656a11856f7637dc6a5cdd2eb4a97d98842a2f3edd1902a60fe98a8efb6e682f97e69676b1f5c584e6dd87ad67124b161d2e2f7f912d3b3b3154a51dfc5eef3e3b7accc4b52a2c316470f589e96b2eba6de973e210016469fe883d9b63c7a9a69c568aa6638f6e46718ffcff912ba101f22af9d2c52743641278c21e2257135dec0a2637d51b12bf1f99dfe580521d77f298da791cf32e44c0f74c64ac06e22208f5b7dd861b9eb64ee35a1b7470e4a4d5d50eb7257b4d1f0e8ea86f9f1168c5a0bb650a8b304f6058efb5acf5d03e9e46f859b54cc2208146196429923518d1a07ed9e92b772b2e6f298e78f8613ec5fb9bd71182191ff7939a0f6bee81428a8233163a8178563cd59a5c0396ab079f55d3dded6c042b98aec81e3b8a327c998fa8257bdf8624b7088b441be428a86d8566122a8820e4f72a5c62c421176df5b9e2e78a7c1ec38beaf0f73694d8d211995b2fd12b39c27fcbe195f18df13a7d4abf47e96a7300ecd7f2d466af5f0bf8e0b9248382c0605da4959df11c3d668307fa0bf5ddfb7adeb11c7fba32febc8b14821fe60f1ab57d8e08f3ce02a7f4dd711b5b363eae549efa4f3542579ab5b50d543a20cbe2fdad7e7f4ef5e72019dda3e106cf1a36ccec7c6eb02cd2e0a9599676dc707b5134539ba369ac70efbc5ee454e29e6ba5acee8cae27947f528d75cc78e00496298c9001f9dc95819443152933472e8fb38e768c4701597237747294463dbabef9c9d47ca2c140a392baa693de13065cb44be078807345a3819e082850638cb68420d880165da9e8950edbc5a959a8b3f0665a538a0bf7210f690f7f3815e81edef084dc1ae026b63019c3d4fafa2ed86374bd8682d21024861dd6b800529352a9e75f2d4b5084ab8322668b32b778297abd6441b1ff108f53a92405d17468567f08bb49254b6b669b8f7a9974bb1798df40f6c6d47e04fdff9245b8dc72d8b12b52ae2ce2b8c2ee47365cb7cdc1bc060f7ee8c96e21d34786654cfd8e5c23d2968839b4172ef2e09a015f55dfdda50342d37d472f04fde6a1050618299beb24075bd99cfae4d898bbf10557e79de1b889d000

set_option maxRecDepth 32768 in
private theorem legal4797_0 :
    dividesBlock m4797 0 4797 = true := by decide +kernel

private theorem ok4797 : Multiple m4797 4797 :=
  multiple_all (dividesBlock_ok (hi := 4797) legal4797_0)

private def m5712 : Nat := 0x8b0d92cd95811cc5f42d8853e44ab5e10ee4658615f148d232624e24d76d1a0b5e2fc9f9f0eb7ec210a37252b9e4a9a9148a36518d0c7e73bd00627d6062f25b294b173837e11b4b6b3d6418b23876c6409ce38e3c9dd55ed5c213fbb500d232ded3b07601cc477561732336c464f77d893890ecc77fd787dc5bccbb6b368e59ae3c8ecd6d082e55c4f9916d70ebab6fe2c5d8172cb638e2b011c7d0d89c245627f2405bc5d1423cd98f6ad510dcd16e2ad76d117db786366754bc8453aab88b76eda7d92e93965446885efcb97b9e888cbac67720844939d16d2f9c2a3558b7a7e5615c5778c19c366037ee7d408a88cf03baeeeaedb412f2ec571a0943850034381f0662a11b58997d43497f760752bef3c66e617d2acf0795d1e50cb973c7e0a2f39ffc6629441a49205399bfda5c8158604bcb2d2ed795123e0c17bd84e47a46d4a9576cbed2b4240d5cd929cc389f85a747222adf577a6f0ee2ff4c26748e7331ba6d225f59e56f88df7848ac872bb32e95e888a6b55ba3c8aa1ed720aa219185e9e2a36d0d7b311d36bf1361f94d3ae5bd7782b28c75cfc286422696eee3bc9a1c4d5a4ffd580655dadb62f0de867cdc5711adc4cc9086553cbefd2a02989d07e19d534e36411a601d78523b2ed24d2d81c5e6cc14e073d6658099a25c0acce0dd844684cc32e3e09a9c80433d858eb9aba761fd534d3d1161d7e05be382284c3526aa2cfaa5fc15789628aec4e593435e90ca6478fa3fe8428fedff72f87b02d8de6285bb6132b246ddc65967fc5e0e989bd2eac79e417fa4c7fce7b64b4a3fbf0bf9fc2b22e3938fee6711d4f14a1256eae9affd03d7141becac3529aac88f4f538a00b31c0acd1ae9502c98da864ab3b54435306ee31b5674741888d27209ca6f3f885455738ab868e9d05fb892afcbfa3e48afe376f5f9b59633dd7b3e273c6296b0b92b60e8e3d9b632a32eaff664c13dbd5bfe38e09db7dfbe1f37f9ba17277c0cdb86506799de78668c1c31b3fff4e5c4eb761dc7ed1e8ca4eb74f2090b6d58c90c00355fe16e016c5660e6a5e078acf876ab77cd69f61845eba0af99ee5dbe3baa7fbb6526bcc9daf291c45466ff27418e11689ac75ff8f529747fee60aeaf11c8de80218abd7e3c39a6a04f078be32a51be70c275209400e92ec61a9da3b7739cc0e955a46120280e356d36f3eec8e1aaf532813f30eba62dec6cd92ae7d21ad517ad4b2c85142ffa200e00c40544507df145219d7e108665e4253d0db57ab1c21d065fdeb37e606e110ac0084594652e988d762118f60e3d8f3baf124057b8b851ff4bfbc72191428f81f9a6f43059cf951eca44fc7166ee8acfb39898143d8ef5008e6203d4ce75d3edf3292c70a2a8a8674f59d1b42c096dbe8851f6b4c63e7992d0f686bb3ee9c36e8f6a3edcafd5ab62c1042d644fc7856df252314d000

set_option maxRecDepth 32768 in
private theorem legal5712_0 :
    dividesBlock m5712 0 4800 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem legal5712_4800 :
    dividesBlock m5712 4800 912 = true := by decide +kernel

private theorem ok5712 : Multiple m5712 5712 :=
  multiple_all (multiple_merge (dividesBlock_ok (hi := 4800) legal5712_0) (dividesBlock_ok (hi := 5712)
    legal5712_4800))

private def m8072 : Nat := 0x413862338cce0c205f3705630f4f0669fcd49173ee042f8493654313df042b01ef854a7847ebde28aa15fea8c03a0f44e324d436d3db09b10e0fe6030148f33844377e40ca04b428141e8b6101f33fc1fb667ae22db48a780ca341fbed6ac8fa34eb316c136bb9b6dc39c94a1549e2e837b8148ad272dc6bcd245ab32652e974a8e260e564c71b9a99b474c9b46ef2a1913f2113bbdfa327b3fea090ad0b0df1b38542548bf58d4045fc207a64d9e6f004d652ee9de090262bf25e1dbe45db8f90f023ed04c4c17fd894da6f1d82f10db29b6eab0d2073d346a20360e28dbb1bb3858d0df16becc8b9209f4d2761869dff7e29083da495b03cd400237ac484d8a71ad442e02512698ecc60bcf2f5f92f797ce9f9cef6ffa664583b0168135db48b8134fb0fc1df0a82a7932d65e63ea0a313a257335a76df2eaff239d8b534bf88de9972e624a29684314105f58bc4412b222f9706a66f069f2ad80c3d58f11f9585fd912d6e4f5e7f357521baf69a3d7cc95d7a11d024523a67e6ccb706a3dee2b72a462b46fc8d56a0a8f79579e0f0c61070ba8b10cd35a8b7970ae9958e1330a576266b89cfccd03c44a7eb233e34fcba0171c7f10a7e4d3ccc3c5c304c37c01e4c317be99e016bfdaf39b64ebb7bf75e8f33cbfc2368bf5c13c0900832793329588afec0439536959e346a4c16941220fad25e74b9b763481f4569160412112d56dedb2efeb754d3e834a84a80a2443697d1acdba8eca087be06461dfd428a6a103bd62dcd93df974a21a4b57941a8a18aee01ea46dedc8b28251d77cd3704f36828026f9070e81160b32f8f045e4d1d7a84a44fc64528fd26b6377bca9e6923bf1a72815fbec429be4755e779cfca50aad06af9a86bd7fa7fe93e719d3bf39af4c542673fbb7d517e8721e200ad17a6b476ad96ee6dad405e287c3d0cd24809b201ca769b74c4d56f7571e5e7962901a9f34cc792dab5dcc02e32d631531a0c3e8ac87a0a04a488e1ec6101bb7374229fbaf6613fce619ac1b4b9e4d8e08c93abdd28eec8df3631459fbbaff861de7837e71b420f11f4ca4e243ec0c0641184388007d0fa93f7582e4d6eddeb775ea9226dfae48a20ca6dcb024f01f8bcad6dab18459a91d83f31c9cf85e6bd8b154081d9aaaa5f896f9048ac387fc5842dd31f9a0989b73b5470bcb9b85b3bd79f8e5dfae012ea0176dc50c7df9ac386eff9c8ee7878b1589905c298c690594846cc87a0d89c98f89400ca795bd28881020832c6ed1f1f46098493a17b91c761c6c3fb0c44f8138b309376d15cfd1af3f4295ef5337c60a1759ccdc887b6aa347267e783c3219124e1f23275236d1b6bca83087f8c0716273ac0a7b8a54d60246299688b402d0e7d03b89836da33286736fd6e6a44af2a5a7e353b75974b8bd5d938e33e71b702f2b676805d82f56197fd20ac70e15796ee2650309f1390fe3ae144b526be1502e345160bf16d69fff8af8589eb6dd804250e55797dc3dfd3b47d1a4e6bbe7cf14c447969389ada4c01ef13968437e5f0fe8eee6582c5298434d97750d5146a529ac5d350b7bd9e59d0c3945d7e72c04fe1675179073ef9abb2ff0da05a40aa4b013346c0530439e7182d77ceba23f9e6c34559841e3f9fc3568e880fce8cb57b81d8ecff97fe4a7292ccf59ce6e3974e9b23284a23b5849340c07f9f3f4d1449325679fe50432d292b5c8654d06dc45b7fe4d8b85f045d5167e86359e984521d4ca6f3c52b76cd016491883cae6ea0f413eb5a183bd19db19d0a59d2637da426a6abafb51a50ae2dbabfa7152d3f891371ac63d932cb5f5511ac502112d3ac6faed8a21db61f1e67064704c06201bf0585b48e049dda885fc235a8e5b2c8a4b6a8d5d0afb224ec7a51a18b9032b1adceeb7ef00dbf21bb05e1a6cf476f8c8474ac70725958581e135c3a57313e6f88f276e657871971c12bb56eb661f5b4b17a401e73bb84fbc91b93f36c7615e0fc55c478d1cbd1e631a4a36e7b0f61a6ad211db0319c37816828ea0d7bbf66d2f81c14f7f6f000

set_option maxRecDepth 32768 in
private theorem legal8072_0 :
    dividesBlock m8072 0 4800 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem legal8072_4800 :
    dividesBlock m8072 4800 3272 = true := by decide +kernel

private theorem ok8072 : Multiple m8072 8072 :=
  multiple_all (multiple_merge (dividesBlock_ok (hi := 4800) legal8072_0) (dividesBlock_ok (hi := 8072)
    legal8072_4800))

private def m11416 : Nat := 0x1546129bf8582f485011d7bb3341d2c110b2ea4331e95b2a3dba8ed3913c409ef85a53702a3d191ed685f49b1462186b4f3dca9b7ed9b284c64a0069506e4d9554833183275924620cbcddde6453e2f68ebde107fce6fee0e13cd7c9991dba306f2f86d9fa4baa60c2c82648dd369d8948032362e807c84562ef25c9376cedbe361492fc4d3a345beb911f0f2810d35d74e01337f10f229e331c1ec1e9682df0d3929aee040d384047f67c577ee55eaa400f3e30f4c619f6f6359a658292771d1ebea1cc792c438d55e6d7d77199d7e2dc6b153cd877917637b67ce491c2629f31ccea8eed88fa4c4a1f0ef558c204569d7b6e7dca98cba5876416c5ed453be5c3b1aadc322fd6a194527fa2876017cfc276908fa538b73ceb07ba521f482f3741e7efb22dd5acba56bd8df048783fa80c079ef3aefe1ccd9292d819447723058ab0141b49f64e1b03fad994ce2607c253301cd858787cf438feca520a2c5bacac9c88f6279b7371fcd2fbddb570d7a5444cabbcdb2d0583b4a1b50d8059055418f16563f64cddafa9d7b12185a697efc7e047e055162b1d6d243905dc270e38ca8b74afb57d82e0e24a11e51c7bc4a54c5fa3cec61693e96ebf67d8a750582a90bb9aeef87cf784c7eb01a96772ce36b7d6e4734b5f03380c9190c654791c73fdb2456e0a67de3b55b5c799dbc71a34ee92be921dfc9eded8785c4a645e586c6b09a26f58eea41a4d90d69a9afbd4e66ff4c42362789deab5bfcb90d43c3ab88ca9267be3736bba9ba4af15d55b44827f0c7e365a09d1c98aa768a5005fef6f0fd9c22158a4b3bb8016e9c26b15f4a440f0a4d06cb7b17f2e5a048be08c9802c6fe46254dc5aed56f170728911a3eb85b90f99fc90e83e50576574885c95cee782acb7da75c4db996e2ce225a4389383a1e359a33acfda22a1e3019791bb6da15fcf790c3ebad01484170eaf30db1948d35160b6041637c401db93ae26e2d8c97546a7e62e3b2ebfed2f0e8e0486c3f02cf75380c761adcd9537b46e2e0fcc42822b3179f7534fca5c8655350870ecac7faab68cbc7b70c84c554945955e8d0de03d7fd720ed6fcad1eca19782f05dcc7748611e085ff999e373551256b0506775d0f8e05410f3a6e988803301683ed21f0d6de344db89e2358d7af8d6e1de6a2f8bbdd9b6942c5e71c01adffe7ca6aa2587727cc84f582e08029cfd85e9d8ef417ed023c4fcc0a5dbe2f2fd17355460338032dfbaf24524fa2210ca7e7916ba169b16a5d5f3a7460ea5f838a2ca3a836dbccf241592b4a9b5c8ab60ab773e37924d0416d611f43f288be2fa4d6740f827b0d028b56f415d14a8165ebc654fb868834aa935ed26bfdb7cf21891c3ec0eb1a55f54b5286ae64d51a68290ae9b3854c157ac0c1208f99372806547671962fb1d4e87a40386acad34553604bcd27feb0aa0631fd0aa628feb3e89547fccf8647e4844a1d2dc33fd29db768a62489f5634c83d3e82bc9703a812ec52cff5cf033f3a54f6898c48c643cd66f7594be6665bd08f4423e08395effed10a4c196e61258302cffd160194f545570a9eb682908b19f5c2b2ddbbdcaa2922071fd78f398cfd5473c3fcb5cbc5e5249540d71a714a2fbfcfa9a491f2cc3a4399c34d93d892d3efcfe3bc0b4f04487b093b1e5c6bdb4bfaaf9b4e9f99b02d802154286a039bf525c4ad1a2c242153981a7e9309ea9e269ced22e1f8a5c18a0b462623f997378f01fc696fb439fe28c6a7da5072fd586a7e9a73429ccff2286a9bda759f4176e59b69cd45b3b8766304381065f73a553f6eb26a6112fe7913f9820334369aac4f9fff33ea8ecc8d999ef83385a728c38d08e8b730bcabdc24550b5065ea167b4c90524fb896ed6debc70209b2b5ff9a805080ad2d0e478d3929220c9fa00c966f380b7922b588a4e0d2989536bedbc629c213fa8a474b8cca29d685fd6e8bc8ae6925dd072e12b76e984e1008ef222182b5cc9f465700f1e5deba733d2d0a41160abf6fba633a34ad5d3a21cb4dc59a87b7dda5481e97ab162af91b841e24fa5998095c32c1d6ea602d86dd77f3c2a05fdf40f5dc34c51f66e4668f68c394b8ed25620c1a2dcee0d16541a839bbdf26bd7284445ec7368af95263a629ff65a46a17dff098aa5487f6c8c3e9c927a974938f63a692f3d25b24e30c24dbf237470ce7cc2493ccd98951f45828891d6396730db6652e9938de11cf2d3dca18750611c34dbc7891d01bc5985928faa6679641b2b903f1ac770068b5e685ff075a9332bbc639a174e466ec134d33c0bf23db0237425e4c3d5bc4fb89f2c05142182d8349bcfd9fe99051f7080caf505ffce9ecdfe9dfc6d03473024d6e5f1448bde224d7470ae5ddbaa7f6bd17cfb14eca8d1f0afff68619148d367836bd3125416b50276ed5c48fb640877f20a138730824131cb57748bd60ed6ff3c4bada66bdddceca77ea170a6e827ee468a5956a38f993c01cf727454c32222c1e848c22a6a2daadea74eeb7425c640cff9cc9dd6e42d34804e2e18b31d37e2579579f009b71f07324af2fb1f793d56022b3b1a87dc7f74f8f964b80c6f0fa1671718ca9b14fb460ddbf781470f2ceb5c084b3ecab3f8752318b597daf70ec98e6a3ab0de260bbbe4bf6e556d30073f5a35a6803f38e48403782e721bb05a5dd33f6b34a15592fa318fe34160f50afe0ec8fda0c9a63bf3ce343683c500b8daafd7b23545cce461a234d32a30929cc9b207601f87d56d04c33f95c1669def2c11bae3067cae08660dabba89784ea759e3937f074c4d6492b03318f91a756d900583878ba710a98524cd9ec5401f43a353fdbd554d02922bd84c6812ecabbb2173f2669d3c4a1eddc47e9029b5bb43d07bb404a081d1911471a6000

set_option maxRecDepth 32768 in
private theorem legal11416_0 :
    dividesBlock m11416 0 4800 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem legal11416_4800 :
    dividesBlock m11416 4800 4800 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem legal11416_9600 :
    dividesBlock m11416 9600 1816 = true := by decide +kernel

private theorem ok11416 : Multiple m11416 11416 :=
  multiple_all (multiple_merge (dividesBlock_ok (hi := 4800) legal11416_0) (multiple_merge (dividesBlock_ok
    (hi := 9600) legal11416_4800) (dividesBlock_ok (hi := 11416) legal11416_9600)))

private def m16136 : Nat := 0x34ec6e5ce320a9b4925c6c449bff08cfde0c1915b3043f5949aafa93698d7f6bce7dfc1ed99544b248252574c0521cf487f8dea795fdc14dd18ca6edbeedaa71d45e1148de87865c8a0cc96d07027f0e5dcb4d827dc39832893bda1fb1dedaa7c18d710790a56cc339ac2c40006dc88adca993d4dee40bb7a7f393a0c3c93cfd352d2787c7058556382317c1206a1fd462817c487bde7ef8a164740fcb05eb4c21eff9ede62712d441deb2b173cce6f7ec538d2aaf96604427b1f8d039c48e7ecb1c0c48699e36864628241bcbac6e2d73e617fde84b61b44c0485dceecc681906ca30b190fa28482c418b761106065233f57afbabea35e3fc5bfc99b599d61192d0d7b174f694896033f7854138c75ea0ed63eb1451f5c0c9e82c56a4610b360a2c631a12b9a1322eeae39910fb866acc21bd3d53f416618199f2c4c3804c1d36b291484841c59104e03f8f95d98ebeba9fe0dbb7cad102d4673c22646bd993d376bd9a9bc466848643fcd95d762bb83dc4c4136e640c46373820776f557a71ba08f11829e5e7dbfb939b80b7ce702e83c6798ae8b285c2c4ca5d1cde50023c7fd863073b50ccd4d7601b93de5b633622db45495979341c664575e7aad48a44770c440dbcf4f23c5c1ddd9e0b8d2168d092d8839d6d31d6635a6b6a86077d372790da1a67da5db5d6fa80aff9e5a5eecc98945c254a55a912121d05357bc7fd7627ba78131b935ac5ee7508f10a0c5389fb65f94cd6a1c991e9963424ac29b0742a86aa858748eb35886b65ca182a017d55e69c0df29877e9fed422740fe339bb4809ee1d887c304e44d7f5388967eb4011450d0047df34099282fde251338dcd47843f1c45eb07c3fab5f518cc6e7fbae95f30011c8e215530cde97f7e017245cc4b1de6f31b9efe2220c4f0a6d9e2b9666053dec4f185984a15f8595d83c9d312fb806ade5327823d47f95b375c811155cb208912ce5884bcee1855951e342f98269d9bdb1bb76c45b68641b3c2dbbd5140bc5e7700912b07b1d28515761cabbb830cf4f268e188fcdc667fd508fcd874a4f65b11b6fb9cf6f894a42ad7d92cc1c2581ecf2f636715824709a785fd7f9f569ff10d6fec14f6a6e51e24c68717056a641afc98d90c7f307934c8a71f2be1171bf811ff3f5046c0f66c7cbccbd270396a9393f7bb07d17ae7d17bc9ad04b4eb71600a9cab5b3d384900408aa68da9b0d8958d7ce63b41948443aec1ab57ef7af5c21624f3d29ee7f8555dd85c378a79a53f3ff62e292d68efe5d710434344fa592fbf3767a7d6b3bec8b6031af6fd52dc82f4976bf06300beef79b4a6d5f04dc2335a3e5dbbe6f604a6ddc4152782e37c8c160f96294bddc2fa65e03b6bf79df0f7c95dde64880cf4da3491b1f82bc6ff25f4ab6571f7adb62e581c5219a01ba1e572a88c89790b462f26261ec4fa804ed16424a37df8d87fc8c1eacee14082b9a54209105298349d68cbe27a526016aa720f18776c7a07625c6bb14f2e8fabe41c36134c039e2622c263c5b03fcf4bb2addbebea390d000758a841a32a4de37892497525532bda81ac7ffe180d60fd2dccb34032890ff5862ab4833b3c341b479aada09c3383df8ad0f6c135ada8e7b925e8bc667245722efa8700d3848fc102ece8a3c5dbfbf3a3ccb0e4fc60d888bda76941ce49bfdf6bd3ab9c2e59d8cc3dc5f2cdd65261e6a3eb5efe56fca7cc0d267c7fbaa4a750efd9206870b6c537c44049bbb673a348f74eed568abf0804ad7b216646e669d9455f803f9df42936ca415350e33d79953be5ca97bfe186f08466be35cd129c727d3033ec841bfa74abb426bc84d1133692c2a08bbf3fbe6865918987684bee331c2210e53384333d670e676a23c8cd633f0d38f210fa24204736cd259e36c1733708ffc7221fe55c72217bed2ccddbf993b1ca1889961eb95ffd6c59bef5172d5ac2b35f45c1662bfd13a8f5156032b5f22ead63782832835cc0ce02fda704f959c584d3a51c88ee64e794198ebe4dc5ff561b5781efa1ee74089465d6d0550997651d6b01f566746f565a855084cd3a6ceb87f1148c6ae80543af5bc639bfde7a49381186a770f9d52772b32d334031ce1d0435a8708774748966b0c967163903e72f3c96828e5282f46a91623257829619f00b4abebd9fa0887c2c0a0cea81acfe73bcba0c3d0006fe5c820172ce2fe1f1a6e694a290cb237941cf456d8329fcf413c12cb3dcee1e5219a91e766ff57936f220a850da3445922d757ba7b6f0bc01b4041bb3c212ca26d73ddb3c84122135f2dbe1a3a2c5c20f4e2b42b732c0e68829f5a3ab26755e07436410c9d98045751e6e2e084ff3076e7b9f1a1b3b6cc33d84d9c825e4674296494c2df91db759c4195e7f58f5ccd45ab1954f80eda78346ff2f4ef638b30a33d7d4bbbe7ff50a8ca1c7502d8a87abfe68c82f1fbcf8cec32143f3799ff014cd6487ce24d548312b804b9cedc986c602353434d19cb392eb60e090e0eb2f147732082f5ac5907370d55919070b376f9169efb8af055a549075e0adfc5cca80f056f7238777e1f8b1e7280f2498bb6bf8c1300f775562357a091edf8936cba5646c26e2acffb400d49f46115b3c652d5725ebfa49d8206581ba0ac31f95f400c3c8e7ca61db80e6f071e651c8b6dd618520851899253465cb0f1eaa5da88da15677ad34a69cd0bf0e1a4f66b58a83db84f8f337e08276f60dbceec9a69a5b1b70b0da5bd8ba707077a3bbfcd37e9de828358693c355c624427966414b9c9fe3a08d8b75f4ad6e71ec886563efbb6feb7e5fce71ce742f6586e387fe20756c0fb800768f2c0d32b702fa203b81d52615714129e44b31cfa4272235b506e84bf7b19ca9a0ed9dba45e16c88ac1962ce38c3280c5539f1f39883855e529a0883a79553923f69e4a4c7b2fe9f43e0a8cfc0f7c730aa86ef6e51e1312c4284ac097e8b8123f49a4a10fe086b1f24597fa122bca8f239a2e592878f8a7cb25c841e8b47dd73329935f989f760b6f329afb3e1612afd1cbb26a04e4f29a6186007afc054d8375331be203081bd44f100ef1602aabfcab1a42ecd8b86db9cc8b84d023aaf45c8fb0923eda1cc72cec297e11934d0118dc38a5ca166a3f88752dc640f2cea427b0e29fa78ca4151cfd4c8eea8751270c99ac42357e0f50e19755bfbaf21603a937a808fb0b91cd4ffb1b9144ebb9da0253b891fec02290a01d2e4e0a0aac196efd9b1ba05d699b4106f5190257f8b42d468901ba145b44a13c9b8da1be4d919eb20015ea1616c9ed5dc747f4d2c70aec0425c7c47fd48ed11b63a1ec25bfd1a0c1438e6da1e11446943532cdcfd8caf638f74857918dc10326b820f93816d50728593c624144850e3c9e7e2fdd9408152350677ccf74ad96b5661d80b11d7ef77837734aa6d27e0f4c3b4ef23cd890e461f6af041b9cb1b5f3d12d1159bcc0eefc2359be58fe691c124d31f4b84cbce3421fecc4e59cce06f6e728e4d8a7c60774acce8334b7c7e225f9beb503a9f982ed5e89bceb1aa154e6b28fd202c1baca17989e28f5c5ff617f5a6b6982f8fcf61de3b114bf24c2a7c60fb19b633426c3f008d0b5afc52b02be2b5e1650945204f9f8e91952a16c8ddae36934ded5f4a9decefdd6e1cf301c828ec4bf454c3b0a03b9dfc969bbf3a2f97fdd1903aa635d3c5222dbde066be694febe63d18b1f2b8742b08cad8b2260f4f97a3cd43dd3a1a17a32c0241e1ee85aae993b1c66508278fb7a50c0871fe791715ad37f0396ee27776cd0c80208ae336e13aa680a43d84c0200fbc0297e39e23a1d17f5facfd9495c419857e243800266bb5477b6a492123f731617ea02034af2fc9819d161914488ddb7fdc70d1c6a4b8684a72f8ce3b64b4fea4ffca5e2ab2b818ac52552781e42999fcb9d6e0f0743f2439ed668e0c5df5b564f07cbea634b9335010a53eda0a0006518b2422603ac4f5741ad4b444a42b09307afc76014c03c35a3d2baccfc0cd12b3e33b7bf5b01212d9ca996064c7a7bf5e6eef02aa89846f2071783c1b629427163209ddecb6d26861c4e128f9a6ac29f4e85426151dd819145be2b3ee0b1cfaef3a8c2b3b75ece8f0d08d6000

set_option maxRecDepth 32768 in
private theorem legal16136_0 :
    dividesBlock m16136 0 4800 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem legal16136_4800 :
    dividesBlock m16136 4800 4800 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem legal16136_9600 :
    dividesBlock m16136 9600 4800 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem legal16136_14400 :
    dividesBlock m16136 14400 1736 = true := by decide +kernel

private theorem ok16136 : Multiple m16136 16136 :=
  multiple_all (multiple_merge (multiple_merge (dividesBlock_ok (hi := 4800) legal16136_0) (dividesBlock_ok
    (hi := 9600) legal16136_4800)) (multiple_merge (dividesBlock_ok (hi := 14400) legal16136_9600)
    (dividesBlock_ok (hi := 16136) legal16136_14400)))

private def m22824 : Nat := 0x2f3bdc24e6ae800d66c651bc9aa442d3b52f59305bedf5541c41b133aad3aace40e564fc21a23427760deaacd4d547ec38c6afc60e4d95241ab7d366220073a29845531086d02ba6e6c14d9304f42f667b854a9406933cc09209e77ae254d7a7a255bb62eba07ba2ad300e5e83052112be36da8980034fff2c37786effdb8635a5bb76631e92cf995ef660385d6aaa99d1edf01417a91a47bc45c23b53b2c4a921f4a9a79687e73685e2d82532d0a7d28eab2e09d42b6be60545ddeeb01ebe6425a537fdfb76f29b42359d0c8e96150ac61c6b7dd41f670b1571b3b6e871468cc125cd04f5f8e7d8a19442a30fe4b90d8c530a1a56b86498a78fccfe128d400640b159469d09d93bdbc911df06d3f629fe8b644568ac5a4b308a5b7ae8e273c921b8df3ddb90cdccbcc15062fa89d532af3c82331ea58c35d08b5c1524d028b731ff5dee7ac86d6a0a084ac0a286f30d42dee605a83cdc6bf3de479f6e0c8e9d4d1a4e58dbc4c1a2fa167c5ea2075ac948d30f6ec891e875c44d4486ed559a0e36bfcf4405d631d6155219280507ff050560ea29132e3a482af40e5b27ec170823fefe81c06992dc7dbeb4443c848228065a17f56c513e76a7a27d841cecde00f2c37c8dc9b47c8b729b670468ab6ca72d1599597b65912d943cca6abb8e790b44cc4e58c6f50c7dc77c560210fa18757d1108e7606d8e35110c18c18fb49a416ad54fa1474b651f5b7fe76d1bb8d59f9755cbd172a1731dc3ba48d9bc651cedb6b928ea17e4c8edb02be371d052ebbef261ef4f4c93f821e99282222c8e9acb681b35cc82d83e9ea53d51eb57540334a63b25a99d5a253a62ca2834f28363efd8d2de5eb8758d943c796e38081079e79e66bdcb7ff764514ff610dbff018386cbb579c185338090fb126b2370f022e862432214a3915feb927f1a3794dab91abe41e5234056d28101ccd8b23ae2c977668107764a0ce51525333258c248887e606a22b9e54a4f1afb33a0f10800a48883409fb468d8ab007118f1b161570bbaef6dbac6c161a9663e6826dd027cce567cacc5f2add46992bf03555855610509d519b4eee3905a71899562a198933112657dc2beb69b663a15ec187ba3c50f1e3c878c54c44b13c991de811bb801c4aeb2e5a5d2f722d4cdd6b60c33e0617fa448008dee3cbb74b1ac36e3948b3d017f3bf3835c6a79f132fb0d122f2cad48a72eafd62321658742a8e7a8b04cea3c61460f0aa761b0ccd05f2a42ad0e8073235e186a2894fbbc6f6e661a4e3a9c186b8a4d6517f9f821c64c97f98d8c28066bab3ffb8fe2b03a31aeb53f896d3e4ea5e0c2bf4cc75031af24d65bf4aa3b08de386e6464a5a0edf14028f3a47604c915839decfa2e415b913bc4019a61b3d8be6cb154b4a561e9420f6587b0a2f057054d09075e5afc8fde5eaf2530d972b0254ee284065f1da2dcb2e0c86e23ccb5adcb1f3bb0aa91cb14522d2d5d3732a522f165d4e7ca8faf77cc67c2cd938e12376b64a2a585f9fde40622d3c97f309a49eab3e6b895547df5757cfb77e4ec8d177ddc66691663af68925e7d9f6847a61f9d47938a385ac11709cf6f48af9e8c0439a8758789d4776ee552992ae2f76529ef6d4254b5183b82665691f32f518793c0dee013e6ed5b3291f780a24f0a4a40681c143c4bc7f8a005ee316c4f8b5ab3f2646b3ee53465853ffc9dd59e5e9b4eb1aa8edfac773e21df7dc74bc7e1c6795bac497e44e2712b770548867f66957a58bf0442fe1bf42297ca04b8b0830125dd2652ea5a0ab47d20bec63e52b7653af3bb643b2a56a7874660440c3a6a229d72d1252fdee367a6f88677db57472341b715df1dd69f7c7713b631980927c0fec918b2e734eaf2ed8e44e9fc340f5a7e91eaa7eab6d8f0edffa15f665f0aee646f2cf48f7c36faba3d63a83961edd21d8e09588f960f2289cee31239ff1f6910def4da55f9e6fddbd4ef45a100343cb9fbd85a0611cc928e3dfcf7039b9e198634782113a8ed047891ab958c2f621da536c46692ef2baadc6950dc24613cc72e754a4187533a94e3ce021f81c2403cabe94a7c8742631f812d0bb0b05bea5d13ab13f9d1b19ce7d790bc16d051f7f2485288665d94cbce529ca2f2bd748f462ec95ff8981e6a0a62d2c18be559886d549fdfe5d47f64303ce50b2e5e4bfd96ddb2945adbdec6bbf9dcdce1ecc8b8f7b474a68122a85d356f2141babe5b2270639dedca8387a9c0a0def2683f042d7bc0685a80f9d972093d48b9a6e40adf49986c27eebcdf4a797bf97b348bb68d41a7fa7496695f2a46b3fe1ba41423d8d3e10708db7d75e3788e352d027c020f08f5400d9bfa489bfe39f95afaeab038734bcba05f8165d2f7e23f0e0294af78cbe81ee52043a92ecffec5e7918c03d10fc8c5b6742c6e9ce9d03b4da84b45dadd23f8bde60acb8d220fd6158112dd09574f08ff79868eaa6298836d83ac55d5bb061de738ccc480845a54fbf88a73b341417af5dba9cedb70287b385b3fe0b8718c91822ebdeb13a7f8db2c0f61030668988bf949a5e9360b40eaf58d50322728d84ef8f89e6c8c8324b82fda8b381603df0855133cde35b3b5391f788f4e438c2d01e8a308396fc0ce11104111e2ddd5a547ddcbc9d77fab7de411589851d1ea590666af39e6f6350621341d909e0d65597bdcf16cc2d11a219e2fd70d7a7d7ffcbb0def0804bc70e45450e5de34111d6076ffae5f908adf2dc0f4eb4822da6abedcc9ad0a8883d58a1e564dada7887bc7996eba05ffb7f0bcee37eff23d4f18e54e04765716b47bc1ac645e751b7e69640d01ab0dcca7ef67d2c8464a094a30b81ed843302d7ef2074abcf7292c61bf4b006db11c6ba7bd2ee7e0dd42f27c8db44c61e114704250d2bb2af7a72e520cb4c454449bf614e64867e6013de82f39ae585606317cfbe620788947f89fcc7dfae66cec2f7923208f40c0461bf6a83c82d1d6be01c1ca57079cba2c4d2049d0dbefe5c4fa346999024abc57256c740386e736b7cc161defcb60712cf00ec81a600620c73b0db4db83ca47623ffbe4c99705f9c7dc4b262c5d5acd8312a3e02f2cea9964d70d5aabfee2099cb4d01d25d070940a21f7b221eba266c1424339f38f646346dfb6296a0c2f2e75f538123deab4e14afd0d073809f7a7bf32bc7c0c4b9550904f06185a495266fcffb59e919f14c58d40772d94bc0ac9e15689548cc97eb7e62c09eef64bca3af67a6f1c96a366e58caf3348192c59bce2c7d7085eaa0675208f1878c2a9a064acc86b10b8a57309b2dc148c09caf1ac8251dfe009d47ee779708aeec54697c012679f659a0a34e4a07268e9263de29878c36d7923e8f9e88a5287313c659f0b9ccc18f75d876ca694b37a4d4cc83229ddb6f504794a20e4f8a071110984c199b77c4cd780539a1cdac217701c1145c73e77c92c0b6d39511a51c576aca473ff4699c4dda2f8545d0c9a2857ab13a9e94ce8c604b174fb4d4eefac463c2b49207de14b3e9a2ac2a93b5741e6dd72d517d2733add7472a556eda2bc2ae57206b0ce71b8ffaf4ba75300092ec53243c08ca77a1516d729061981670993e64d722a69804217bb0e83d48cce4070c728dadc51dff24601dc83d7f99ea63c5b1a23f5f95ab93a1ca50f7ad3788d6895f21c79fd4189178330c4d70fe65414fa9c2fba3427758b0df721d4bb75119b8b3e514c082d5dadcf754773df3bd9ab0dd61391e275a219b70cec86db4b2cac69796ed4bd647899f68b28d5eb2c0b91aca973c205ea3b1fcb72f6739a60ee6a07a67fbf7d0e100fecf1df00afee18b067f124b5ffe77a659e43b17791778282d5312e3cd14cd14afd90819a4a075c185a385ae3b211d32c7cc8fdee1a2df6f2f4723e72f90680d28c65b610056377c160763d1be9abc48e99caea6076ac13e888bb42e6d2d2bd3a2235fee7c3d7fcab176099baf26cb46d220ef62bb63796a6146481e1868c4e2cc293526ec9355869faf3b0402993de704f74a9e1a86ac7e528baa331aa6271c93ea512b2c7603cf7613f8c2942acd9fdf00bb5e7aeab9a56c3837d03de164f7d7d04439f11b8e902356a2dc83f47c185ffb88a28629a8a4f64afe5b6723b00d43841a78fafb850327728e6862e5d69d2f6fac8ca400b753b3a5825601a80ff92991165de833832ff5962bcf735cd4465397c68181d3a697db40f69d1466717e740fcf3ba77d3a6fccf6369294ae83091e513f7b67058951b45f01376f2da051dd315158f3ad0f2ecc9054ed1147aba231d18d55dbc6e0174a928176d160fa889a48a4fd396b9ff9689a1d5f422b91af2e851a7650f52cf1feff186e59737f5ac6ae5abc3d3ac9bc03ba041f99119df8d7b91044c710e856935546801ea572732e0730cddbde90633151e54b712eb26cbbbdb684559206804e914e21431060410cfe6aa0d44dcfa771e7e167e04054248b467ec0b497af7d9b87ad1e8613964fee5b86f0c8b66b18ece0ca948051a6e7095e1859f7e224a49afae3c689c8a2cc5f122d44fe699e7729d66428ab08bb50995a8f0c16ce9e7be62b0bb41565328df8a431ac0301fc42baa286eeadf02c469c0737dc6ec124d4e72c3cfb28e0feb655b17a52a1b732ff190902963aa66a88178b39ed6c7128df56b0be9fbfd99fdc8dcf56e4eed6dcaeaa24003abc0c0697d08144d14903799b50e9ee09f2d6109dcbfc3cc1ac87b62213dbc4dec1a11428ddab9ef198cf7a3dbae36230e7a77ca3e3b9cd3aea799156c1a8e819e8ffe513eb2a7f8086c3bc9e66b05e34dcfa33eb1c52b8f380d5113aa3a3cb0a580d20a9f4c486e0b6fed307470a50f5b87cedf9654ea53c5e0bcb71a51143429b20ddb9f9ca4b4b474df887e3865ae628b780de2f855642660a5d39628ca971e2d67f171749ff179c0c50187cb5f2ef4ba6cf00f6de98f38a3be6a77305a9aba78cfc34a6bdc25f16b4df7ee0c117e06bb7d2f588d5ebbd8dd1ee61b02f814bcf001cb55ed8f1b1ceb087043c9785f86ef45b93b8c09f25634b4e2a7cbb9d318365d082c696f7c3d159a96533d1b91c9a49cb3cb66aed09f2a6e304718aaab03411d29191c95dc4317fbc4de1539bb9f8f4217133962fc9ca2c05ae25343716a693abb314df0b7ecff7ade79c9ee19718447e106c212b18f9b8062afefd95dd3b91f0c0d0208a967dd937c49801031115fa66eda505d6f2ef0579e4e72654a277f3d18b6bc13cbd0770885bd967b83ed4a4e6165ae0272c5388624f2f22ee55aa45f4855af3e980c2a7c85e989fa92e4652f8d1b21180cdc684e6397ca5fca05e3cf82e9e4946b281ae34654494604cdefb6ab909bcc23418391b30ab49cca345494482ebd11442dc3f731e02e6bdb0569961af724e905a30bc5f11cb1503cff571864bf16b5a8b891cd2d15a54f6cfae9b5c2d9bfd1faa1a74ebc53384bcfd051c235f3a737e67610175f903a66dab4fd1e3016a399e926980d6ea6f745f1e0c06d4b9a362d328c145b54418103558217848c9e40f8fb3f2f563cd02119ace57c3fc085d915d9b535e3fc8040849f82cc880b3c6fb7d2859bec66356c8129debee38f7e3399dd3aaa2585c12c5ad333fbf18d765d9e9f079fdc2190e4b539892d324f8ca30ae3c1ccae8a52437c69574439ea48fb420653562c9fae063b96ecd79ff019f33f6fd55bc4f155993d81d5439d52f0d2173c351964ee98143f7541f2ec914d17eb892feb20946f133d51ef84515d42e319dcc71c1e914b3355a155222c4251f2bffbb58e60857c114e336277b8231a3b425f6b60d14796c074ac000

set_option maxRecDepth 32768 in
private theorem legal22824_0 :
    dividesBlock m22824 0 4800 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem legal22824_4800 :
    dividesBlock m22824 4800 4800 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem legal22824_9600 :
    dividesBlock m22824 9600 4800 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem legal22824_14400 :
    dividesBlock m22824 14400 4800 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem legal22824_19200 :
    dividesBlock m22824 19200 3624 = true := by decide +kernel

private theorem ok22824 : Multiple m22824 22824 :=
  multiple_all (multiple_merge (multiple_merge (dividesBlock_ok (hi := 4800) legal22824_0) (dividesBlock_ok
    (hi := 9600) legal22824_4800)) (multiple_merge (dividesBlock_ok (hi := 14400) legal22824_9600)
    (multiple_merge (dividesBlock_ok (hi := 19200) legal22824_14400) (dividesBlock_ok (hi := 22824)
    legal22824_19200))))

private def m32272 : Nat := 0x16a549359f053b197b2d8852b71d2d2dda9c5c4d19f693f0a3c028b88fc531df410d75f3984ab330bb4e7bfda0fd3e921740bb034878219a5e5fcef64e05bea18d6789c4a534e3a67a524a863257236a0fc6d88a3edb104640a1764f87c0aeea5ed755ed3661ac4c7ef984e7842a6c15cdf5f8543effb7c09bf277888b34b5bc99cde365046f1d684d5b5d3a639b1b21dc21f94ade619bd83b2a52c8db28caa5a16457a0823377e7c2bc3dc7f8f9efa61ce362d7a04bebce1d7fc1750092a764e3874da5b571bb098568423b6456cb656026db2aee4a6dfdffe5d0da1a272b5490d9ce2419cf52dc7cbd0d5c7b5405f140b9ca512e004ef08a6421ce7db52ca72582f344e3782c65e365ce997b1b02cf3f6b494acc40a338dd5886e087dfa6052b300d373ee0d0170ae71deb5e228404d30d27b54b44050a2986924e3f473deda394796815154136e62822426a335484527acdfd93c7c820848af3bdfced7d1ef88df6a3e1e7cebb1e15136ef591d95ef337c7c54777295221bae6074d14bd5784e7f33544ef555a23de85406526048c4e4f7feced43d9a930d4de36993ce7a8b9b438acd92af049c8e3e2fa460a966698ef2b4183a3659b0b36a4560bf11392b9e347d03e3a701721e9333057495ccac82166d9dc893c2f9d83d900ae523bbff2f4393bfe7a499b47e7b345cee2f2e783dfa31c5987729165c723faa6f4ef4d82763e813e564ce5589b3670ed1adcb2ae3a374cd7b60348bbf6a5decece79ff0e16928475730f4d2472c04b048a8ecc3c9f71a1889565ae0782c114618e87e0ddfc1dd30a9a28cc39b69ab6858dd537bdc33b266b3dd66eb449aaa4053b0d5e38782e67fd66857ea08d563ac6b778063b0b15a8d8044b90d772b293ebb227fe4fa9226eecd9bedd96bd34cfa728a6a571aefd5f236c63addca78c5e04e63ec4adc579387b439e456f49d7b0a129963fda8ef376c2242d717e2d9911fc017f9246a6372e50027d135fdee2a4132e8d033f46b033c5cd7d61a34538ebfd938125b6db408f22c7f19256207d735e6ed4fa55a8dd869af7a4efb1a20f3ce4daea9625605515a439b4e417c2035b615b62ebdb146fb9c085f5d59e761864d0445c01c3da3ee99f710888d41e4c89b681236cd0faee6cb68fd5fb80cf4b7cd3050358adf56d3281e683d3d3ff89179f8837227b42a97cd7794dbe07f2641fb03dba106482cd5f754e390e372b6820c0eef8ce21ed0507ded1ab19fbadf83a3fa0811ebe7ccc86062088774604c2852de87aa35eb438f58712bb68941ee124777c209195497f3180a7e07f26d9851de3644c7dbaae22533919fafb1476a47cb3baa5ac43908d03e0be64e791f5ce8e2a40c039c1a2f35907b3f0afb2338ba21a29231d40c38ae7b08046142b2285b5c21271b241739ee5e0ca442f0ab2eb4c793e747689c89e8362d175fd2a7add76b0bfc08291181906fc0fb60b16101a0aba0fbd53e2160bf1f2a9cb9c6898af4c22583d04ef2ef516217a5c316066c0f0e6b1fa7fa7b94c66e2ce6cdaf7ab66f832e8d1a4de50a3d0b7325d59bfd69266b68553aa72870be2c5f6ba3ed57153da9c996926c683100180d088960a6be3bc38206640d9f62ea3dda9fd231eba5aa568204b5b721f61c50cb1651beea1339c0d83c5f5c8cf6a3717c55d93e555aac89a9584940d73504eed39f537f9e2c907f8ab84ad2895382384c4cf2548c2aeb8ac9aedf06929882c7667f56d4a6e561f9c57c47df46d6f464e2e0d2aa1aa0b84b77508e89752467359612f62fef7227e5716caf78eaaa7e824f854cfe7ff8e28bc07c3d3d3573343b7f3949ee2bc78bca1ebcc3705edca695d31582e41d48a58af6df6ef39946fb91512a02b14cdabc9b33d96b2ce1c26ad4e48b60f68ba0791d2146986178dad50bb2cff2ef05e820c232f4371fc0471c1243472124b03e1224a3dc310f501009edf1936d639b3cb331e9d399272db237ed472b15e59b90f0465bb18c6cb6eb7b75bfa427b561b7d65acfda656ea37810441e9489bf7d2e8ea4013c1fd9ffaeea54f78f2e9ce982706e4ff91a93bfca65b3a108757a868709af657d3c6fb80a3d266ec40642bb68daa6b2c4dc0aa3964f0b2e271caffe9e98c5966a6f36b5dffdac40472add097df4d982cb7aec3cd82f72ad6ece1fda95fdeeb72e5da1b2b8330483f4fd44ac4d7272b84fffe2bb6b4c2b4cb4ffdb54f1cef8f3d2f8203f92cfae64c7f8bf4a08ea36e3576be5379a03165e86d3ffed858cd39cd8bffac60f72287d3d0ffd376dc162f529d54727dd5da4762e818df0aabbeced5c9cadd9a0fc83018ebefc173b9312c255666748615f2b42a6346bc29ee426cb276c0d710684ef21615611b1333ee0137981a75109e0c64d6873e56cd12ef0a1bad64a55f5cd43ba3a45e2574a7b280fcdac99d63ab1b213c5575b1ebd1e508ed3823439c548629c857efcace6c4990963fccbf0feaec2be64479f4276e3d4b7e4c42874d2ab2bd8e9f117ef618a7133d150e3de8c6bf7920d5f235583b916bb819b0536da1342122f5bde844e1db638ee5066b54ea8ddbff2ffbdd8be5c7c53e2655ffcbe47e671cea923300f8eb0a9d606fd85cf73f768e6933929baf945db4848fd2449f93ccd7167ca933121d82ff47c6fdaeb43251424c57f4a72bae74a6ede29d3ecc388b96eef31ab2825aa1fb2d9466893a1d06f7f4d45170292df11a7831d66e114cbceec2aa24e9a011e3241e718e928b9567263a26bfec77be308727d3eafef0fcff6d55e49da6230e5c4eee778050cf8e25efd5a226c9c6dd90e6f68a1688621243a0b509b95c46a8e38441df6f3203e78936d90e339eeccf48985cef1ce2fc8bc5bce02bf3a77d527929c38e32943c2c18772093850f8c5403ab9af4270232033163cd9adbd37cc1e1460bf07b7de308b5f1c816c06e0f97b746e7fecbd592b04398c249371bf9a253aad335416041705416d835546592f42e665666daf164fbd14084fdb976dedf8d2403fb2323b1c3b5548d3053ebb86580548287f3362cf9c69e75376dab994a45796bac911126dbb1998837d8e2fff08ad1b50c187f2d889182ec36c48d1c10d9fd67b35d0d3a9e2069f40ad686794a3cac7924a3e2ec354ac68a4da2a004a961415e47ca7eaaf7080b113cb0ada876765dc1b683090d127f23a61ba01cbe3afd48ecc22a338c77133a53ede156329cca78a7207782919fe424a68448925cfc8eb76d28be363148a8d42b7bc1d83f1c150f4467331687d8c9a27f0d1e047f94e80418043d705e71e016956a24ff869b5eacdeac0ea56cd7e6a53054c3554e6ad042546ee05e578bae57bacc4668a4f6a769fd54c2055ff7b8473fcc7acec753c56ccced8eb018df444eb78055702a9543eba204c559164d925160d4ee575f673ccd33af195d081510e6530e868b6ad1b640609e2d7c2a1cf380b957703c3c25de3fc0b835c980139437d29704493bf719488f95f7151464c51e698410063438fc1ce6baf972fb6b0b1f2e129f99640fb6bfbd006cb5a9aeea2398aa7707f334df6a924ec65de60909b4fec8f3d1c92422b8e1190cd0cbad00a2a02ac0646a9e341dd3d271899016a2d04c33e3380a84728bcd8c5a36ab45a4f9b312b31eca1b4c5925acfc268c2e26971ca10dd093bdf65b3fb59b178cd249a0b34433b253a03f6245a271d863d596a74f65f65ca8f9478fadbdc23bc7e25cf07d8297dfcc4c3e2ebdd1d5668d964ea981703a53d9d7af3d354d15d8da6766a44a521132739e492bbb7bd70efa13ff60369ce47e63c0bb3f8a1fa83776a24761953706462b3f832894acb750c828d8b016d97a5e4b5034b1506838fbe8eccde378b44488db560b8b1240734032355bf230c8cfb0d8e6a107e0dd50bec9bd6b7322862663010002dbec586aa6d10ba661e263be20f19586d32f86bf8c5451f1a672da301ebbfdb2e97f8d9262f8886150fa030c883ad2c1eafbe6568761bba5ea6213e4ddedb71ff54409491f02e3a266e4992af7e46897c0567f454fc3f58ff86f69bd83ad436b5a91e18ecee1eb415928c14ad3505948368041546cf4d28e0589bfdbd28e37ef1cc785a08027257714d99bfaf205621914fce886554eecedea4e7c0fd967bd72bd6baf3afbbe2296f89a7a30fd666c1e3fca6b08fdb2a5885a1e3e8e5b7712634c0a2c4f2c9874dae15193aef0f11e5207fdea924a5762e92d280e5609dabf9bb63e3177d4b137d188f328e2206ff45abf7a73c37a392a035450682f5f2539e885f20357126bf95c95fa73a5943e74e6aa55f730991713ac53ef6e8c4315eaf929b89e23371a0a0c8f11601735e243b25be81e9498a133bed507056f899f0b2118a9ca6a3814e9e477c840030146ad2b57d0a4392e8f68c0b8a7185a9fca9b10c02f0f6184726efd3143b85cbe15faa7147f0ebd479ec5d00d0abc2a7f52160b0db41e88e99a50b399c90996a694739e4f39a5e46d3db188cb9f3cae0a4e8234c7dab1e595662cb6a76ea378bac94a21d8870f1d622d8165f9904eb87d0f1afaaacab636fbedb006a80fb17c62a0cac8b7c353a11fb42592f1b472234a60f6df17e82d87f0bf78512608916e0b26e0d4a4327a519e099397d59f43ac2543f25f9ad4e36b60dcd471eeefac244016660c51a8a8efe88246e4408d76491e858fd5facc8af5addc9d6c236d4a407248f2adf66fe234267631151134900c038b148f9e933641a7918e78863d743f400f6db7b54493a3f5149ba0dc09ceced4d784689007d46066450040372ddfa8265f72486fed600fee8ad122bdde0116ae47938b5ed2e8ca9169774489d1edae3b8fdb9dc31376a44dc6f40f243eaaaa620cdfcda322236078c16b649e6454425ed9c860df9af7db596620bb2af3cf0d3a8f803dcbc7df9bc7587cdec5146cca434002f217ac006ea4552c719b20575f9f42a0f578c19970b0e4a260692d0575e04c04dfc4ba0ab52c6857db408c4e288241331b379d51a1c7ebdf2ec7f542a73d47dc2c6c8a6cb93fac61333bccd08edd6a168cf838d5ad468bf609ec0b7862cf998f8d3721e1392bfb88ae36310123fbaaa41cfe8c35eaf5a4788f8aa2f5f682cdee122b44f720d0c1f389288ed3309424687dd2d8b67f0ad6c4446d8944ee21fa31b10c36fd2a2427f83e9b9462221368760c531bb2525ef57393965e1d1018aba5ebfcce7db0c20bf6f7fc66ff69b0d6cc7fe21329c0373fd0be031fb5a7b6f995c4211c0840b43b43b9f99b37fec00560b70a022e70ef27226bb8507b9280d3f5f9e29881355da10d702216b37229f056888beb7d245d300a394817ce53c119c93ffc94d7d466e4d8950afe6bc52015d706d2ba01bff90c8792f8c36c07019318f93138742d312d9ae712ee8c95796b958f6b6599c8e6738e8f133cb59c0478c9cae7c3f6194148334416bad036dec798310713879d49d20f884ef7d59825add22989d592804861f9dd477ed4c17edc8f85b11e7bcbaae45051fe5cf3dbedf09b9c479492d3ea16a00b31f66179879da305850a31c4952bbe189237863ba75aa8f3af6fbc98afc1f5aebc523640316246268eff9990c891bf19bdf155c73c35c4571e117016405483f77de196a2306cbaf5117de1e59139c1525b925c936281ec907f9fcb1d6b3bc24cef1004e09ca4b99f218156dfc4d6c551e4d8d0bccb44506da6578f849251a11e6e06d89fbd7af4693b5bc63fd064fe8d2966cbfa5c0354bb6888e94e30d0d908dfef4840c43116784cee8de04e40d50cb721c9d484f643bbd8a7482714dbb6190767f32e445b1f37b6efe4d31cb9195818259c2b4fd73abfae04ad8e98f00e8b6445dc28d72346fa5e744ef545d0c47da7e595ae4a835ab696755e4c294f7347e7a3ebf45d82e0fd5b56e72a0c1eadfc748d057d1beb70f8954956bde11f46161cda9bf2af17f028252016aeb127941280a73bbd499e91466e0a729c4f26dac9e5b0370a60c5b37e1da6e5d0c8fa739ace07a785f020d7307e612a5d11fc5d786824425be0a8c6e64fb73ac2c839652b314e41291e582d3ac9b89411bfe3b6e461aed085ffc90706b9eba153eef1e019ea1f0d4b1ea994e83de3fd5d68943ad01346f119133d39c1b918f29fcfb5ab660203fee6045deb28c2d4180e0734bb924fe570f468c6985f07b936af786fa603945d274688a8b37dcf239e7ce6b3d4f462273e81e3d523a8423e025974aa6de4f2ee7fd0a9fdb85a4c8f025d34e507074abcd857106dfafeef8ef56e7ae871fa02a82a693952782f771cea1c4e3cebf8f7b555434194935985b052ced9b550790507bd5db9c3467e86f06846e85e0e37a8ef28cd51420230a210fc2ee992dbebb3210a012ba33a7acf33de502cc4f003dd3094de7b44446b0f7ecf19d8d87f6c8f3e3591afb27cfda45ce86dbbb163b475aae6dfd6a8fa2e2dc26ff0a5e059f3fd0971d576044703e277c629b97bfdec2548f81ad00629ecb0b9900fb19921ea3ddc520ca9c28bb042f4e69a0f5bdadf86b01aae95420094c01cfb8050539fa572a004e14940c7dfa9383529b59d20cb2dd331674b44adba8ddbb69d3b550fc9e47ca8122661f7b05c850358bc393df6151f2ab27b21f1978db298d025a569802bd35875e0b46fa8061a9d46606acaf0a8765d74bf2f5fbcdb6007f1c660c6e5576d35aad9871460f8c4b74279e213ecbd534685582872f4d689a4f85f983450042c0072d86bcaa47634630eb57d0f86b34987b5562ccd3c1ef1421f14084ab5d695598fd53b67c0f04757271ad3fdbd71703dead6aae8348ec2ee0d4845156bd6cc82246e61b8b1d5644bc353bd79e79bf3da1fb44dee66cd7ec571f7de0b0866ffd601d302a946eb489354a664c5884ee9698353a5afd23c893f0f323db6c43630d28c20191b95df0fd69ea031b55203f9f5b6df4ebe626641014ae7558b3a48ecd3b01fa8b56d0204bfaac6c9f3c99b48b66e0fa6a36b2c253f616b3be046fd7428ec93167af644dcdc48cbd32ec36583d6de4d4c1f0f1eb6ea8b41376c57fdbdafc5b52772fd013e112431b321dcec4629d135d630bfc78ddbc4f412c9a4184946cab65bed48a9cfb4d9c24921548e8f6d22eacac9db953fffc64836d2b58bf6d3effe2e164d261450c0540f11082dfb7faf4169b346cc53ad4206d2e3c1b3ef538117270926851c130302c3898e2a5484c3f6414f1d69d047550cdecfd0d1cefa2308faa9c72a58bb6f926bf788b78641ac4b3ef62ec8193cbc1a1593d9f49ececcc4b6713ebaf0222707f6ffec923087934fbf78ed17cae0bdba3680b1752ce08a1f5966364976ed682839426848ac171ddffddfc41fedf28eb013083001f89089d23e24a15bd8f2e4e946e8261d06639697b6b19d2f4ad0665e8b7b58777757be0b7f621fd9d44727d7b9474633019409e3b4a4bb7153c03fcf19fda3781951ee4fc185671eb39d23f49a4a27c3f069c463a152e16ef97299710b041490762dbc9c14070d7c4093b705f6b21f67e198ee5f34993f5cf6f255330393bf2e80b4234b196adfa79b3ca1818fcddc6e1f401191393513bcc0cfc5ff9a0fd17f44c4d0a966e0a144019c55bb95c1d9165eca06a73163163d13a10f0ba6e71e19750310d218a3ed06af398c0d2e081e580e0d0ee994097bc8c34eb293930ef265c0cb3eb681a9665ded0102adbf13b39c0136169200ebcd9bf1ee091acaf47980330c8a22f3d12e891b3da6e1f9b875d6c4796c668c0765e13f6465ef3e5f0fda0991ced2ef72813d555c01f0cdb780013d26094083d6ab86b02fb572fcbfa58e93e42cdbf08505e263dc66c66ba72a99d5b5fa565e25b16543f938e187a664fb78430679fbecd55c54a07c3e61a171b11233f365f471e20d5406ffa6ba3bd3af12f4f2ac501256521d69c6e3ec55c56aff384e50ffb8f6fb9bd7afcc4abf7a46ed7fa0100b201d0eefc9f574159b41428c008a9588afd20330064a71468ee5ef46fc447e5713bd44e227619b95eeaa190f3e48f0b79a936a0d22b520dc7d29f1d2a11ea186e37791dc22f45c158f2d7774c7e07955ada96fccec0c6ff4bfdc7eafe151479ad700004380c7395b0f03c51ed965c02a378f1af6fc81e32bdad7833630fe8cc12b896db914b6ea5d1c014e0fcfc9f686968c4cd7d5c6e24a0f4428282f23d339b0f3ac000

set_option maxRecDepth 32768 in
private theorem legal32272_0 :
    dividesBlock m32272 0 4800 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem legal32272_4800 :
    dividesBlock m32272 4800 4800 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem legal32272_9600 :
    dividesBlock m32272 9600 4800 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem legal32272_14400 :
    dividesBlock m32272 14400 4800 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem legal32272_19200 :
    dividesBlock m32272 19200 4800 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem legal32272_24000 :
    dividesBlock m32272 24000 4800 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem legal32272_28800 :
    dividesBlock m32272 28800 3472 = true := by decide +kernel

private theorem ok32272 : Multiple m32272 32272 :=
  multiple_all (multiple_merge (multiple_merge (dividesBlock_ok (hi := 4800) legal32272_0) (multiple_merge
    (dividesBlock_ok (hi := 9600) legal32272_4800) (dividesBlock_ok (hi := 14400)
    legal32272_9600))) (multiple_merge (multiple_merge (dividesBlock_ok (hi := 19200)
    legal32272_14400) (dividesBlock_ok (hi := 24000) legal32272_19200)) (multiple_merge
    (dividesBlock_ok (hi := 28800) legal32272_24000) (dividesBlock_ok (hi := 32272)
    legal32272_28800))))

private def m41574 : Nat := 0x18b08b3683f24ee3a87bd441444e1c7404d9b959134fa2a390033f3ea109bc7c8ab83d32a994e779449a48ed623ede7dd5ebcecb669ccc04272e0a88c826c8d33910bba873507c285c90a2ae704067b71feb560dab2a97ad2bbb976716d376b6623ecfc7ef5093fadf83078ee5771235bdf78b7532db1e84268d95d4a24fe6c55bffdaeea0d3c122c1809444aa45da60364e02f3a7dce4bfaac97ccd19b219979d8f60f465e6c533107d2f2c61d0c24057885bd780048051bc415141da43ab75818c517f2c49400c0bfb911de17e5858517a7d77c1c551e579bd1c8278e29b583d1c810b735060b65a15c10b8764672708c43636f35be9c1d73da157e238240a8b92192e998663c4ae9e773ad37ccbe6f77f18d4a6e591648a1c9f964be6d941c79767b789b76999d35a418c57d54790a56853154a888c5388522da8ca31100c77eb1f5714ae92d0302082e5599e6fcc34c0bd4c35924e4913dd9c0531230bf095f1c0875a7917de638aecc35c7e4ce4a04bfb4c853fb81e7dc9cd0d0776eface3f2884720dd11fa082aa1626913f6d70b2e63d5d7e677372fd54bda3eebc4ef2edcd30f41e612dc6ff43ad80e9e1aa03768062422b853cb791e0f62e5d9222ade86a6275648c48d0ada5f71c2f3aa676537b16afbd891613b17a5d0ed8a7df52f8c75d5b86c4a035e13900c86951b0cc1fd737c241cb667614f4c6ae698b3bed45019a8f5a8ec9f6e10a36ea5e63df970c37ce350a3b05d86bef3d89352432058969eac5e29c2a1038ed829e859c49fca639fcd2c681538620176f94946b966896f1933f372cd2ca6720ddb4f076409122805be3bc2e97c17e91a09bdc4dbd0c1485884486897cb452466c3ff790cd212d72751b31539467b76fb405ad93fb9d37c369972f9c8301b2654f8bd97ea438f7fe32c6eeb9ae195262e728d7cb7d65dff3f885fa8bfdc7b331dd32485fce86d90cf9fcf19ad9e9567adfd844cf2beadaa50549881f6d5b05e085bcb5394d4f28267fd27416626c5b89c8480f4f99074d894864e7bb897c34a681dcfdaeff65ed2ce602a0593b7c5fbc1061be33dc093798e3f4943c58ac49e936d9531975f9231c5c1e7e5ff46626a1a04e48a166953bc32388cab31dc00be41eaa5d56be481f7c8e2aa00b4deaa8991f815fa028689035a1f4adf0783208547e212b2715ffb61007f7682b6fbe73b9e04da74625994fb696fd5c31778b1866db97cd0d3dbde6dedd3ccf21465f12603a390cd8062c504fd69437b66b3d155148a64cfdfc6837eb3459a800d4862b5d90ba89d7ca3ca9dca8842413885796fdf0676a395ccdd2eae953b537261a517a53d054b8cd36031ac492fc6aa5519e178d1cf7f84109b3ee199ae36ed719890736c457a28d72c074ff01069740969a6f9f78fde0f24414e958721c9f02ee18fa01c69ca3fb1f15f0c401ecd822b917bda3d822dcea585aa77b9a4bc0acc9b85d2e6f5d76e8bdcb364b10413e18894b24e635a254577d7a1b985e2a6181903ca59d83851e97b32c30412c80d0a18fa4c55e5b79af35d84d07118191d5b065ecb5546d1f165b7b8b952d5b85186244ae57c30462f636f9c99fdd3322b7476e7f3663e61fa80177edf9e456c8b9c80a7f73bf8c35b141ae3663120c98ebc57ed71046e3a1535e07e7205cd3fd29fd55fe564cf9fac202e6bd8567ea9900b6440e61dd4e12dfe1ab266757da3aeb9da88fb73a0b36ceee8c8c5b56c0107f794d21dae84f2f8f3b87286423d82c16b0191f312049aa2bba60e20303553ce025ab2494862187482dbd93443f61f3545809bede9adbad56a1c01c6520781b09b8383c6a4b26d00d7552086d6b424b985ce64a10fbdeaa21677582a174bf272331a85588ed02bad1b42c92c05a2a97694b37e3095a7e0d783c5b98fb6a10d5573fb2dae8340c41d9228abfd974d10f4eb3bbe5a7a3ac198ec67087d56b6ae98659692e7bea6b7b4641d8829024d8aad2de0f2b167aa4d6a8842f2926965003eedc3ad72101a8f97db8a20fec9fd30d47aad230fa5a288c5af6c654d415dfbc59a1423edab99f847afd7e0d597bc53ff61c25094f14fa9a1564bdf859dcd6ff7986369fec383431dde54450eae5ef1e8cba1e2e0b2eb85d2ad0c10fd9d14d468b4f176594139ea919b0a6713d8426bcd928bd3dd6f33e5aaca88fb724ccad0afe53cf26c30c95f231a3bb24ee2aafdca390544f62ea1332776d9db5b01d406b351fe963dcc07db84340fabdc24a047fbef433cf12d910806b02b62afb507ea219890743126d5493047b9b559d0984e53b71b2ac52a844bf8165e9e2f720f4df57aa29318d896188cd78c485afd6506873d821de5352c42ffde25517d2f7a35e329724b256a71f02d88f51e8a88e450596d47c53a7732c4ffebfd5d747b91cb766df35916670bd1a47931b02c86684395dc8ca6fe4e7c34ef0ae29824675a679f42719c38595d10fe97d9fe5ac0f55d418e2ecb9a34a6bc2e85d511bf03d529d0dc5990dcdbb9a16dcfe02c73e41dc5ea9bc30822afbae1e6af8207095e8fc587a00e3b981543c40693827770280c7ecfc77d70320300fef30d6250350884ee2d09600c80dd1fc41a9fc6fbf1fbfd2abb0f8eb5a4f648edaf2bd5ce42f8ec340551565578ee24ea0acd6be231774bf54f92a58cfc46e1f586d7c4c4d0972820a21f2c1a825fb559e47ebbcf6c38efb40ec75fa60c5a35acef56eac7c4ad6dc9d8221c83f360831499e466c0c17b809ca3276b725cbff498dd138631418fa64f5ec78703df21913b372e90974ffb92172252dad7fe328250e36a1b14d6531444be505a71aa984481c3bc07b2322d806ebdb554be4dca89ce790e593a16230664cf2de5b24d48aeecd9eced1d39a08b2ddca2342a7726c8d737d549bb2cdfca791565b79c010ed2eea2ae82f4a417c4e57dd3ad9601a1301d5d5a5414bec0c78f4235aeffd5c2efe3b853df8585ed5d5dd6a22854e83d321267bba9fd3dd68b4fe158707cedf5fe04378236782f30cd8e5a9c1eda44e166ae5ef0ef030351348badfafe049bffcce0a83314c0c32581740f720f59d4106cdc72b234c480486e35d0542df7e6ecd2c66233ca4d93ce2fea681cc8198683ecfa1589b9e5f1acf325e1320d19a4c982ca6fb81b6bb1ba3f37bbdf2dc3e16c27b3739957d8225657f6046c7e9c0e030884a3b597cc8004e37812b96799f2c7710017a34918164dc429ffb6e9608626377f774dbdbb788b1677df670220ddf61cb2b455b3c5958c24e2e8c6ca8786363c4283c12d3f5ad8e07da98f4c1bf735dd0a4bcf85585ad319549c185c064f89c4e3230f39a6dbc6da2f9baa9ae368c57e33e76b1d6ea0d288c5612d0f0c14a159413226b291f6836607347331c4e6fdcb1bb68f7e0228d59343304da2ef34ab2df004793974cc9c1ab8096c1ed1038a4699dacd50d249d56ad8a0ad5d0c749f2bbad4f51dd77699fa142878d0ece2c7e02a6e87bd1e4312e1365c9a253fa955ba8516eeff0f9136ffcd45273b2b392b42ad3d5f9ba1c1887da2a81989540071615faf43a31d127e2bc7f23b0d15034c0bc8c02f8d1aa549d8b13ae1a1663303cafca9e406a4278e9e16a6420a15a8dfa6cc5fda44d0814c5c9483c3f40c3767daee3ba8ef67343ea5f11b693ab1d9e3226c565593bf2abab372ace574604d7fc0ee88ca958933b8f0b263e850f17d390590888663d47d6bb10a50cc99a76d0d633c5a7b0f76e4c0fa58ca4ccf70bf0b0e7d6221d633b2d4cf761c5d8562ce854b5439afa1e3c67d69f6993ae5bb3b45b47f2e19e75ff02ff26d2097442f8af81cda026a11a4af7e6aca1d172ca7ffcf716333579e8c04b4f08b2332696657c79d5c59b59809e5d8a75c615effe2b92c43abb519ed0ba0e595eea7bf85322606c9d96c65937f194b40395301b55ee23749819c7964e9f2e1727e9959d35d71bc7988754eee91a7b6cd4df31451eb68712ea2875fa3b6cb8363495973a4423261011bd70953d54bf239e3e0b882b2e6f0c42ccd9c487d51193aab9387a1a98a8f88a48c1158169361c968d321479ce5bc569a4bd0a63c6ae8cfe854d236347ddd221d3c1702cb2674e5bfcd2e213e164e3fa7b4851a4c518545f7da53134411a845c7b9c3cfcd8cfffee842ef9884313555526cf404098b24e6500f357270525a0cf640e521f3afb8b9acebb672541c9395226bd95f89da613a9c4c6ae7571bb0ad9cf6dd34186b936deea42931e934b937a7d8b526ae32973ca51a72673bfe08e2f58d0cc2cd879ebdd5582b293fc3236fdbf7ff81d908305ca6e21e58ab683cbc9a073c41b4caeed96175b80749df4301c4c2480b8aad94a07b07fa2d5f71b888ddc9e11046753e7385d41fdd6ca0357aaf0d4b590318fed9d94cddddd2d373e34de75c9675938a85dad0302293914236d12bb9168fcc001a1e001be053d4f3c8442e4db588e1fbeb50dcdcc17e507235ac90981b0cf82a0839b070afd4ff66115ec6217b5a45a39802382aa17d5889d054ea1e234ab687c267e7807ee663ed0e5c8d30c844d736da78447c0a3e139ab2c5e49a63e89c14c78fae5d8d4602a8ad0cd0fb661c87265d43fbdec4eb9eb7242e07345a9faf9652ef1678269d6201d32e972e5e0ad76209d986594fcd63129682ce4b9ed9a6e31c6d8ec10ff4b8432be78545c003a38e493aba0f2bd8e188b6fb573308ebf7f04febfcf0bacc97b7bc5117b1f011f6eb3f1c466df5d4077ceec9a59b05a7466d332adad72fc3f72e1a1a0eda3797c4eb152ed36ab9499a04dbc4008532955ccadf3d8e0f1750251404e40a0feafa7ef6e3c253788e4012da6cc5902c0397347f17873c4b77f8d56332919ee727f8c4d156f6c227c67dea723aec1ea85194ee9d6d3bfbafd476160859fa3291893ca7397a885ccbb2d3eb38396a9df138e46eae478a0d481fe21c656a4eb5cb9a7df28eadf8a052dd87c34f54af4fa2d9639487046b4dc091e65283d9e773c2134c03893e47fcaed9d423afedcbe7293eba2fe660f1e2bfd2f383056565a3122ae3d0c5b51e1442333ced828b2aadd83419d9f0bc0f9463658b28f59247956686a457015895c8970d533c1277a3f32725c4066a6686e28b87ca13661e1d5abcadc808ca6361479f068d80fcdb68e0eddfe8c7f3dc8c89335e16c386f62b0b62e63407e835e49b3180f285ba61cb68a40aee71e6d18b853f3daaf9bb9351b0aa3a9d067f499921f4c98cf2355c7565391adf7a10bb6c629b60094f0c5ea6e5761fdc5e1d69be72afec1c610b853d8db7c41648294a5153bc7033d87a2c0cf45ba63bc08076f195f9f9870d4cf441104672bedcf34aa38eb8315f9698c8bd8622196a51af52841c77322cb438cf6aa09f6b26508ddd1f7f44453e9152a801bcfe3b3e7bc22607830b89e92e035ca73ccb96f79972b6f88f2ae811c66983082f7821f5020f4cb4f716243df0cd9387bed0aad55208a6efd22dab535a271ffe102572a0d21aa79093e6a122d1dea33dc348bd1dda3f23d4c0979b65932bd8f2211c0dd93cfacfb81113de5d22eda9a63bdb8f8fbc17ff71371b16737485936c00ca24902a97d7804feb5d4d322b487bd0436a18b805bb7fbecc42203a4f449528d9e46d5ab77c6704d49cafb0875814e8e3886f26c7d13327cf9542a32b1314fb6877cda030c145cc8ba6abb76f96a345734437e92d751acc89f13c7e88088170f4d640a2e28d4b2ede48f08b76a56d437cca1b2e8fef61185f2747c0744bd686789e32a3dd7d220ccc1ac029181c7ad2894dba7facd0e8d8fa2baada29e3133c5750308bcdf61a511cc373901f42a59ec1c0f3329879a1f94307d802d08b4b6ca7f3ed400a97e80ecafabf9e776dfa1acf4e16f2bd238737233b02ffdb6d833602001108031ddbf19669d99fc5f08414963b09a0b694b90373c60892faa4b35f1dc68b0aaaf708238f4abf3959e0d8e11026ce5e01c4c8bb94ce34388945067117843edd2e43544a3096ba8619abbbd94ff380a5ae80443f498720894b57102c91ad981f7fec1efd10434f4568451b8a7efc7e5bbae1fe1cf54f5ed8138d72d972f0f4fdf1d4913438d44d161f117af3466350ebc9403a19fda723d8a2d716e6b23d4a796847572cfa236df5198ad966f19ea9b41c6eb492a971638084728548e3b57e69781550f5be6a1510e30717df1bd6e09fef8bc60aa05b68f67e7cea770e7d832a9d4570ef8e582260bbb42b194fd360db73b08ef857197613ece095e40a0f19144cfe522c165924b34c1ea011f7d1d4ca4c46bf8eee336f3e15443a2c096fe8c4ee8cb58ac155c5fca7bba15737c07077f3232fd9c2772101dad33edd92da4ee5bc3f9e1a84f09b219cd90848d8749788d335bdd8e0c2f20e0e7c3d295f7f60c064a6da6892c13e1efe4d87366e261fec0ac8d7627a235dfc4134a5f4900a11ba270820c4b9252fc7f3f0d3aec0e8c2d41961ee03d03aedb666906c3ed77f87d653f34151eacb82c67e048d2825cc833df03e768be9405044c903bfa36e1ba46582b7e9f4811eee912573a76371228f76d5e52356c941594225db47343a0614660b7f8508b97afe001ed62b567cd60b3c278968b97a8889061a9c58e19c9c5c0c00ce00f2b2843bf58818b790d69c16a7b7b561b790d691fd69fb32f6b96d5f549a60a8cb1ac4782cfe8dc0469419414857963b54c6e92870f0980d61fabbae00c75c44bb887f97df2a2388cb184d9cf0440dc401352ce8a1f6fed43f0c8e7e621b3a5436485d5ed23994e3b5815c6819c9f3abdbb269bfa3daffda356e33c435855c60f8f4e54d693490f1ca18705c47cd00516fa53e7814a59ccc68dedf26f4172e613d89b2cfc9f33e2d9ae5efd9833e2c00d5d8a0b3ac352378d4b340d1804ed1e194e20e7c95cf276311f1714f85f7eba9833b4975941a22f743782a9a4f8ab607488599b02cb1b866d68cd9ab01981f6b5d8d008754c5f054d4ac6e09e625f333c47ac9ea6e2679acd4203569c10ef16bdb2883a391f82820de98f9aceecdec97545561fca831273d71a85144f672d5d634b6b1aba287710e0a5fddc949164f0f8b41890b18a78a4ee361187b731fb2d6bb88d7374e41804374df8cc93a61b0f71c6958e0a42c172f414e604b37848859e86883ffa6bf47d01018cb5e2be46ad0270c233239367c0f833aa17896c285e435f1d3ae9bc0633bb2d351f0abf606c7cbfa6c31a3aaaf2db5168a4540bf7d8df9495ec267a5dea14e8d1ac4f29b0eba366668ea908126a0dfe4846c07371bc84f288d761228e68f8b2382028fb96872a1c4cdce83b5a5daeaf2b59ec1ecce175d1a935f695a0f2beb37c1624463e79304949ab1cb8dde67c384af56753ad2173d133077c28659601bcb009fa01b349b6985344e4e3236603ce07b593c48651b03012dd46d2dba1abfe568ab0ad5e694d6fe676cf83a22b6bf79e9c4fa2d9edd98c1e9984dc3cbb1c54b10e584a91124482dd9e3d1914d2f7718b09c5de27c7485c333fe58d5fa7403104579aeb34ababc2b6417978cad412f19a5af396c73ddcd74ff1a16270a2e8301648860ea015b5ce123c0e9b251cf21e367b0a4c9662b0856b23762e0a381a078f9a50d09e518d9afe2dd8c68ca301c5f41c414b67c6f9ed8671f420afbb20a24a2b541e9eaeba5974d5bcde87759dc79f4af5e695a78919de42c1d0810556bb1080a71d7235f1a2337fe67ed98d96cf7a6ab3692e7a5fc2ad422b96aaed0d829bf67c68ff23bd08deec9976663f0808482088c5e583be37b0f3ae330d001dac012733e82f02e6bf12e110e3316f12b464c13e3c2223398d9c4f9b009054273d9c485a8be35271ad73b22518e73e3c10d1cdf51b23e0d1aee96ab6f5f806d3d4ee10af496d7931269a85c13d043036db4b018e19cf20a9d75f2281e9bb7187478f6be0af9b9deed7627d1e73ae9985906d983ba7361802a11d9c364c6972e4edfbf1dc0a029ee61eef50573ae7f6070d197323b51ecd312a32eaf42264861c2929a3f1bec719364d015b06423652fee55595560eae0375c9fc752e86abba38eba8a72d3bcabb5dc03e1e6e8b2bf8e09e05d0248d6be0646093e2e460bb126970ed6d39bdf9f56e80eb1d99a79d6d30114fd7e659ac2e902d80c563790b3f0f58720b03aaf102e24687cce1a3a336a79f692a5090fdaa672e5a570b86ee4f8d6eefdd08ca8e30d3f5e124d32800fffcc687887dfb16d2d0bed982f010fdfb7c0b9bc5e4e4f250cead619f70b3ac223fddefd7ae56b08ebad204f2dbcdffc0097c522b860d301d5a04678fe4585de0aeae58f5ce0c3faa0f6df65545eb662f68a86bacbc4ed6a7d01dc0aa3918b1ec261652ea36c307f550229e08d8527d8363adcfa4dd649d836891600ead6f196b7531ffca59bcc31146a604c7b7e4241ed7ed49b85a098aca641d272e7f3b0163852c116c36e21a40e8714b62721e61cfd1c700356a4efd3a170de52081e30e01c3aafb449ea1da4b3260adc40f68282df47b666b48037a31434614457f4b71659b0cfdb250f79b312dd1cf6d918f8957566c67a73cf703d634f0d759c7e4dd6dcbe67ba960128cbbef382536b9febbaed95fee3cddea146c21d3d0c41c311400842616b3f6b61fcb46ecb20024b3ac94103ca7221e2701ca19949e16abc0c9a2b97837a17c3a81f7bd01394eb13235f14d85a6c9f387d57239ddc628c018e80cd3fd960bd2921633b72170ab6781500b28dfd0e4daa3cc3a0535de1fba61d5252eb00a4e3da9a3148c91482e9958e1b3cb2354c5d2659228d9bc96708a73bf5faac484357fff0375dcc0f4780dffb24f2b84a4d80163d3c39d64cfce145a96b2cdede5377f94ad65c6bba116d3950fa3ba725e2b9d5447d0b6318a127bea0644159cc50e1e41043af216330e54615ac787205159f66194d83f9e8df4fbd941a8e13abf78b506c9b0edc80a064fb8ed31dad89fcd08011389a5e634c59475ccce04d96146383aa1ea0124b14448dfbd99e1b6574072fcb534918ec419ca1b5029765f7895611530adc2e4b89a3b12a4a3bbfbccb083846fc736d57eb5517a331dac763046c7b7517df6b91f869c21ddded5dea7751d8974155c1f3ed7e0d83a8ad87dd9c7a6124078c205a1405aee0c85fe4d93671e9c658c664931f75b632b76f4878d224523b8da1b0ada3509af10834687057efea68adf3e0d524a894d3fd41ff815e6d5371618e5ef121062f90b69fcb3df8577bc2317cd1825718e43d5dbdd124a20c56bd2f1cd879adcf1417ff6a55d8747a83d830e03bde74142718451fc4d5bd2c6c8963ca93ea4a66275a737601e8b4dabaf17a4384be040ead7c28e8da8d165d874d67be9388233d66c2de144964c146e185f0aced4662b3cffa1f7b5b33f174787756f703f2a4f3eee2c53c52637ed9b9890daad73d8610d79123e751ea606ccc2bde9387de0da87d9b82b2a067ae1802f0cc84f89b1674e1c7b56af08717baaa012de2e784f37584c7e1440acac67e1df77bab2535a89049c912b8f1387fff6e11e06e3df4d0f3e114873c2a307505626a90c50909a2414b9816c9f4add9b78690dbb3bf98ed5de6f896752879b4b1d5a0fb72169fcabc50ff123b9431583217b9ffd232f88e9941264743516887490360db367ffc4eb894cbfdc2c45ec8c9b41f5a43fa415416548c0844270a30d123617e5b3c923f1d9e5eba0a523f444621714e11fb206646653655e7108bfb7f6e0cbf21aa115100b6739f76f211b8cc950a44ad19250ee999be3a4469bfd073ac5e8841abd3bc46a8d7e2507a82f9af0979b323001e92e99d0345884f2ea5b11311ae4ae22905cafe815e5ea413ba381135962d6112bec27c2bc64563788dc85ea38e3c8010dd314bc85ebd0bfd8000df611ec6be212be012b19542f942057f1d3b53bdba921192390c4e8092cff60879df54909154db606250298c06bd99829e34adc74f82ab3178f293670c767643a8aff097a51a80be0ac7f0718dbd7538f97c8023d19b7f179d9805738cb93db356eacfd1b68ad7d74c5a1b6aeb810f2bcf3fa367b588dbfc8cc3610fcbfef8636d6e6c27fdbf549d1cd72e596d4abd6ba557ed264645ce09caeeeb9fb19b3571c2300aca389d829680364a93f5ac6461642f591495f8e3533e70fac6ca6f867f657c1bec0c70e7ffce39de240976a9e902e60657c42abc759a13a1f294ee22af380a1a46383708ab32bb8f43affcca127a71d0abad3e79816820c403644d7ccff155a12261bf4aa68d70c0fb9d0a81a0bbabed49007823d59fc2bbefe4b15cb2cf9eda80fbe19e68c92ab032999b21c950321f9ca339de86bacf575769396f4b2b1406c4c97cd79088a0feb81b0bc338fc3f0c10f315331dd9a9bd613b05ba4006dd37e8e9000629c76dfae7fed446620ce1f2ded54557c25f4a9a18f048cd248f14fd7c08f16ade065fd12a1870b773b4f3748574c702f4318803f67b4c7617ef5d58dccfc099a804f7956d5226ca88e6a60c7309b693bb93d123394933ff58352d8c3647286d0c171460ad2548ae8000

set_option maxRecDepth 32768 in
private theorem legal41574_0 :
    dividesBlock m41574 0 4800 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem legal41574_4800 :
    dividesBlock m41574 4800 4800 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem legal41574_9600 :
    dividesBlock m41574 9600 4800 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem legal41574_14400 :
    dividesBlock m41574 14400 4800 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem legal41574_19200 :
    dividesBlock m41574 19200 4800 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem legal41574_24000 :
    dividesBlock m41574 24000 4800 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem legal41574_28800 :
    dividesBlock m41574 28800 4800 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem legal41574_33600 :
    dividesBlock m41574 33600 4800 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem legal41574_38400 :
    dividesBlock m41574 38400 3174 = true := by decide +kernel

private theorem ok41574 : Multiple m41574 41574 :=
  multiple_all (multiple_merge (multiple_merge (multiple_merge (dividesBlock_ok (hi := 4800) legal41574_0)
    (dividesBlock_ok (hi := 9600) legal41574_4800)) (multiple_merge (dividesBlock_ok (hi := 14400)
    legal41574_9600) (dividesBlock_ok (hi := 19200) legal41574_14400))) (multiple_merge
    (multiple_merge (dividesBlock_ok (hi := 24000) legal41574_19200) (dividesBlock_ok (hi := 28800)
    legal41574_24000)) (multiple_merge (dividesBlock_ok (hi := 33600) legal41574_28800)
    (multiple_merge (dividesBlock_ok (hi := 38400) legal41574_33600) (dividesBlock_ok (hi := 41574)
    legal41574_38400)))))

set_option maxRecDepth 32768 in
private theorem tests4_0 :
    leap (m4*m8*m12*m104) 4 77 (finishD 4) 64 13 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests4_1 :
    leap (m4*m8*m12*m104) 4 114 (finishD 4) 30 77 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests4_2 :
    leap (m4*m8*m12*m104) 4 153 (finishD 4) 25 114 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests4_3 :
    leap (m4*m8*m12*m104) 4 202 (finishD 4) 24 153 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests4_4 :
    leap (m4*m8*m12*m104) 4 244 (finishD 4) 20 202 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests4_5 :
    leap (m4*m8*m12*m104) 4 294 (finishD 4) 22 244 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests4_6 :
    leap (m4*m8*m12*m104) 4 363 (finishD 4) 25 294 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests4_7 :
    leap (m4*m8*m12*m104) 4 403 (finishD 4) 15 363 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests4_8 :
    leap (m4*m8*m12*m104) 4 424 (finishD 4) 11 403 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests4_9 :
    leap (m4*m8*m12*m104) 4 493 (finishD 4) 24 424 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests4_10 :
    leap (m4*m8*m12*m104) 4 531 (finishD 4) 15 493 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests4_11 :
    leap (m4*m8*m12*m104) 4 582 (finishD 4) 19 531 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests4_12 :
    leap (m4*m8*m12*m104) 4 663 (finishD 4) 29 582 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests4_13 :
    leap (m4*m8*m12*m104) 4 728 (finishD 4) 23 663 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests4_14 :
    leap (m4*m8*m12*m104) 4 781 (finishD 4) 20 728 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests4_15 :
    leap (m4*m8*m12*m104) 4 900 (finishD 4) 39 781 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests4_16 :
    leap (m4*m8*m12*m104) 4 1024 (finishD 4) 39 900 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests4_17 :
    leap (m4*m8*m12*m104) 4 1159 (finishD 4) 44 1024 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests4_18 :
    leap (m4*m8*m12*m104) 4 1272 (finishD 4) 37 1159 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests4_19 :
    leap (m4*m8*m12*m104) 4 1455 (finishD 4) 57 1272 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests4_20 :
    leap (m4*m8*m12*m104) 4 1768 (finishD 4) 97 1455 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests4_21 :
    leap (m4*m8*m12*m104) 4 2132 (finishD 4) 112 1768 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests4_22 :
    leap (m4*m8*m12*m104) 4 2573 (finishD 4) 131 2132 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests4_23 :
    leap (m4*m8*m12*m104) 4 2847 (finishD 4) 83 2573 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests4_24 :
    leap (m4*m8*m12*m104) 4 3483 (finishD 4) 185 2847 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests4_25 :
    leap (m4*m8*m12*m104) 4 4001 (finishD 4) 148 3483 = true := by decide +kernel

private theorem s4 : Small 4 5 :=
  small (d := 4) ok4 ok8 ok12 ok104
    (cover_merge (cover_merge (cover_merge (cover_merge (leap_ok tests4_0) (cover_merge (leap_ok
    tests4_1) (leap_ok tests4_2))) (cover_merge (leap_ok tests4_3) (cover_merge (leap_ok tests4_4)
    (leap_ok tests4_5)))) (cover_merge (cover_merge (leap_ok tests4_6) (cover_merge (leap_ok
    tests4_7) (leap_ok tests4_8))) (cover_merge (cover_merge (leap_ok tests4_9) (leap_ok
    tests4_10)) (cover_merge (leap_ok tests4_11) (leap_ok tests4_12))))) (cover_merge (cover_merge
    (cover_merge (leap_ok tests4_13) (cover_merge (leap_ok tests4_14) (leap_ok tests4_15)))
    (cover_merge (leap_ok tests4_16) (cover_merge (leap_ok tests4_17) (leap_ok tests4_18))))
    (cover_merge (cover_merge (leap_ok tests4_19) (cover_merge (leap_ok tests4_20) (leap_ok
    tests4_21))) (cover_merge (cover_merge (leap_ok tests4_22) (leap_ok tests4_23)) (cover_merge
    (leap_ok tests4_24) (leap_ok tests4_25))))))

set_option maxRecDepth 32768 in
private theorem tests5_0 :
    leap (m5*m10*m15*m130) 5 89 (finishD 5) 68 21 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests5_1 :
    leap (m5*m10*m15*m130) 5 118 (finishD 5) 29 89 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests5_2 :
    leap (m5*m10*m15*m130) 5 183 (finishD 5) 31 118 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests5_3 :
    leap (m5*m10*m15*m130) 5 215 (finishD 5) 19 183 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests5_4 :
    leap (m5*m10*m15*m130) 5 284 (finishD 5) 26 215 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests5_5 :
    leap (m5*m10*m15*m130) 5 341 (finishD 5) 20 284 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests5_6 :
    leap (m5*m10*m15*m130) 5 423 (finishD 5) 25 341 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests5_7 :
    leap (m5*m10*m15*m130) 5 473 (finishD 5) 17 423 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests5_8 :
    leap (m5*m10*m15*m130) 5 531 (finishD 5) 17 473 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests5_9 :
    leap (m5*m10*m15*m130) 5 608 (finishD 5) 23 531 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests5_10 :
    leap (m5*m10*m15*m130) 5 711 (finishD 5) 30 608 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests5_11 :
    leap (m5*m10*m15*m130) 5 869 (finishD 5) 42 711 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests5_12 :
    leap (m5*m10*m15*m130) 5 900 (finishD 5) 12 869 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests5_13 :
    leap (m5*m10*m15*m130) 5 1218 (finishD 5) 80 900 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests5_14 :
    leap (m5*m10*m15*m130) 5 1272 (finishD 5) 16 1218 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests5_15 :
    leap (m5*m10*m15*m130) 5 1648 (finishD 5) 90 1272 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests5_16 :
    leap (m5*m10*m15*m130) 5 2622 (finishD 5) 228 1648 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests5_17 :
    leap (m5*m10*m15*m130) 5 3549 (finishD 5) 216 2622 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests5_18 :
    leap (m5*m10*m15*m130) 5 4896 (finishD 5) 303 3549 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests5_19 :
    leap (m5*m10*m15*m130) 5 5828 (finishD 5) 208 4896 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests5_20 :
    leap (m5*m10*m15*m130) 5 6251 (finishD 5) 95 5828 = true := by decide +kernel

private theorem s5 : Small 5 6 :=
  small (d := 5) ok5 ok10 ok15 ok130
    (cover_merge (cover_merge (cover_merge (cover_merge (leap_ok tests5_0) (leap_ok tests5_1))
    (cover_merge (leap_ok tests5_2) (cover_merge (leap_ok tests5_3) (leap_ok tests5_4))))
    (cover_merge (cover_merge (leap_ok tests5_5) (leap_ok tests5_6)) (cover_merge (leap_ok
    tests5_7) (cover_merge (leap_ok tests5_8) (leap_ok tests5_9))))) (cover_merge (cover_merge
    (cover_merge (leap_ok tests5_10) (leap_ok tests5_11)) (cover_merge (leap_ok tests5_12)
    (cover_merge (leap_ok tests5_13) (leap_ok tests5_14)))) (cover_merge (cover_merge (leap_ok
    tests5_15) (cover_merge (leap_ok tests5_16) (leap_ok tests5_17))) (cover_merge (leap_ok
    tests5_18) (cover_merge (leap_ok tests5_19) (leap_ok tests5_20))))))

set_option maxRecDepth 32768 in
private theorem tests6_0 :
    leap (m6*m12*m18*m156) 6 102 (finishD 6) 71 31 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests6_1 :
    leap (m6*m12*m18*m156) 6 133 (finishD 6) 31 102 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests6_2 :
    leap (m6*m12*m18*m156) 6 200 (finishD 6) 32 133 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests6_3 :
    leap (m6*m12*m18*m156) 6 245 (finishD 6) 21 200 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests6_4 :
    leap (m6*m12*m18*m156) 6 300 (finishD 6) 19 245 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests6_5 :
    leap (m6*m12*m18*m156) 6 403 (finishD 6) 28 300 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests6_6 :
    leap (m6*m12*m18*m156) 6 425 (finishD 6) 10 403 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests6_7 :
    leap (m6*m12*m18*m156) 6 548 (finishD 6) 30 425 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests6_8 :
    leap (m6*m12*m18*m156) 6 867 (finishD 6) 67 548 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests6_9 :
    leap (m6*m12*m18*m156) 6 871 (finishD 6) 4 867 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests6_10 :
    leap (m6*m12*m18*m156) 6 1269 (finishD 6) 82 871 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests6_11 :
    leap (m6*m12*m18*m156) 6 1309 (finishD 6) 11 1269 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests6_12 :
    leap (m6*m12*m18*m156) 6 1648 (finishD 6) 70 1309 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests6_13 :
    leap (m6*m12*m18*m156) 6 2623 (finishD 6) 190 1648 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests6_14 :
    leap (m6*m12*m18*m156) 6 4895 (finishD 6) 429 2623 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests6_15 :
    leap (m6*m12*m18*m156) 6 9001 (finishD 6) 749 4895 = true := by decide +kernel

private theorem s6 : Small 6 7 :=
  small (d := 6) ok6 ok12 ok18 ok156
    (cover_merge (cover_merge (cover_merge (cover_merge (leap_ok tests6_0) (leap_ok tests6_1))
    (cover_merge (leap_ok tests6_2) (leap_ok tests6_3))) (cover_merge (cover_merge (leap_ok
    tests6_4) (leap_ok tests6_5)) (cover_merge (leap_ok tests6_6) (leap_ok tests6_7))))
    (cover_merge (cover_merge (cover_merge (leap_ok tests6_8) (leap_ok tests6_9)) (cover_merge
    (leap_ok tests6_10) (leap_ok tests6_11))) (cover_merge (cover_merge (leap_ok tests6_12)
    (leap_ok tests6_13)) (cover_merge (leap_ok tests6_14) (leap_ok tests6_15)))))

set_option maxRecDepth 32768 in
private theorem tests7_0 :
    leap (m7*m14*m21*m182) 7 116 (finishD 7) 73 43 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests7_1 :
    leap (m7*m14*m21*m182) 7 148 (finishD 7) 32 116 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests7_2 :
    leap (m7*m14*m21*m182) 7 172 (finishD 7) 24 148 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests7_3 :
    leap (m7*m14*m21*m182) 7 214 (finishD 7) 24 172 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests7_4 :
    leap (m7*m14*m21*m182) 7 298 (finishD 7) 26 214 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests7_5 :
    leap (m7*m14*m21*m182) 7 339 (finishD 7) 16 298 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests7_6 :
    leap (m7*m14*m21*m182) 7 468 (finishD 7) 30 339 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests7_7 :
    leap (m7*m14*m21*m182) 7 710 (finishD 7) 50 468 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests7_8 :
    leap (m7*m14*m21*m182) 7 868 (finishD 7) 31 710 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests7_9 :
    leap (m7*m14*m21*m182) 7 900 (finishD 7) 9 868 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests7_10 :
    leap (m7*m14*m21*m182) 7 1270 (finishD 7) 65 900 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests7_11 :
    leap (m7*m14*m21*m182) 7 1647 (finishD 7) 65 1270 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests7_12 :
    leap (m7*m14*m21*m182) 7 2664 (finishD 7) 171 1647 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests7_13 :
    leap (m7*m14*m21*m182) 7 5246 (finishD 7) 420 2664 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests7_14 :
    leap (m7*m14*m21*m182) 7 11020 (finishD 7) 905 5246 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests7_15 :
    leap (m7*m14*m21*m182) 7 12251 (finishD 7) 189 11020 = true := by decide +kernel

private theorem s7 : Small 7 8 :=
  small (d := 7) ok7 ok14 ok21 ok182
    (cover_merge (cover_merge (cover_merge (cover_merge (leap_ok tests7_0) (leap_ok tests7_1))
    (cover_merge (leap_ok tests7_2) (leap_ok tests7_3))) (cover_merge (cover_merge (leap_ok
    tests7_4) (leap_ok tests7_5)) (cover_merge (leap_ok tests7_6) (leap_ok tests7_7))))
    (cover_merge (cover_merge (cover_merge (leap_ok tests7_8) (leap_ok tests7_9)) (cover_merge
    (leap_ok tests7_10) (leap_ok tests7_11))) (cover_merge (cover_merge (leap_ok tests7_12)
    (leap_ok tests7_13)) (cover_merge (leap_ok tests7_14) (leap_ok tests7_15)))))

set_option maxRecDepth 32768 in
private theorem tests8_0 :
    leap (m8*m16*m24*m208) 8 132 (finishD 8) 75 57 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests8_1 :
    leap (m8*m16*m24*m208) 8 165 (finishD 8) 33 132 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests8_2 :
    leap (m8*m16*m24*m208) 8 190 (finishD 8) 25 165 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests8_3 :
    leap (m8*m16*m24*m208) 8 284 (finishD 8) 31 190 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests8_4 :
    leap (m8*m16*m24*m208) 8 323 (finishD 8) 17 284 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests8_5 :
    leap (m8*m16*m24*m208) 8 527 (finishD 8) 40 323 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests8_6 :
    leap (m8*m16*m24*m208) 8 867 (finishD 8) 57 527 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests8_7 :
    leap (m8*m16*m24*m208) 8 1155 (finishD 8) 47 867 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests8_8 :
    leap (m8*m16*m24*m208) 8 3471 (finishD 8) 339 1155 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests8_9 :
    leap (m8*m16*m24*m208) 8 4895 (finishD 8) 202 3471 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests8_10 :
    leap (m8*m16*m24*m208) 8 6473 (finishD 8) 220 4895 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests8_11 :
    leap (m8*m16*m24*m208) 8 16001 (finishD 8) 1284 6473 = true := by decide +kernel

private theorem s8 : Small 8 9 :=
  small (d := 8) ok8 ok16 ok24 ok208
    (cover_merge (cover_merge (cover_merge (leap_ok tests8_0) (cover_merge (leap_ok tests8_1)
    (leap_ok tests8_2))) (cover_merge (leap_ok tests8_3) (cover_merge (leap_ok tests8_4) (leap_ok
    tests8_5)))) (cover_merge (cover_merge (leap_ok tests8_6) (cover_merge (leap_ok tests8_7)
    (leap_ok tests8_8))) (cover_merge (leap_ok tests8_9) (cover_merge (leap_ok tests8_10) (leap_ok
    tests8_11)))))

set_option maxRecDepth 32768 in
private theorem tests9_0 :
    leap (m9*m18*m27*m234) 9 149 (finishD 9) 76 73 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests9_1 :
    leap (m9*m18*m27*m234) 9 183 (finishD 9) 34 149 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests9_2 :
    leap (m9*m18*m27*m234) 9 209 (finishD 9) 26 183 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests9_3 :
    leap (m9*m18*m27*m234) 9 242 (finishD 9) 24 209 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests9_4 :
    leap (m9*m18*m27*m234) 9 422 (finishD 9) 39 242 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests9_5 :
    leap (m9*m18*m27*m234) 9 664 (finishD 9) 41 422 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests9_6 :
    leap (m9*m18*m27*m234) 9 889 (finishD 9) 35 664 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests9_7 :
    leap (m9*m18*m27*m234) 9 1332 (finishD 9) 63 889 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests9_8 :
    leap (m9*m18*m27*m234) 9 1335 (finishD 9) 3 1332 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests9_9 :
    leap (m9*m18*m27*m234) 9 3471 (finishD 9) 276 1335 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests9_10 :
    leap (m9*m18*m27*m234) 9 5246 (finishD 9) 217 3471 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests9_11 :
    leap (m9*m18*m27*m234) 9 20251 (finishD 9) 1796 5246 = true := by decide +kernel

private theorem s9 : Small 9 10 :=
  small (d := 9) ok9 ok18 ok27 ok234
    (cover_merge (cover_merge (cover_merge (leap_ok tests9_0) (cover_merge (leap_ok tests9_1)
    (leap_ok tests9_2))) (cover_merge (leap_ok tests9_3) (cover_merge (leap_ok tests9_4) (leap_ok
    tests9_5)))) (cover_merge (cover_merge (leap_ok tests9_6) (cover_merge (leap_ok tests9_7)
    (leap_ok tests9_8))) (cover_merge (leap_ok tests9_9) (cover_merge (leap_ok tests9_10) (leap_ok
    tests9_11)))))

set_option maxRecDepth 32768 in
private theorem tests10_0 :
    leap (m10*m20*m30*m260) 10 168 (finishD 10) 77 91 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests10_1 :
    leap (m10*m20*m30*m260) 10 202 (finishD 10) 34 168 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests10_2 :
    leap (m10*m20*m30*m260) 10 228 (finishD 10) 26 202 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests10_3 :
    leap (m10*m20*m30*m260) 10 251 (finishD 10) 23 228 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests10_4 :
    leap (m10*m20*m30*m260) 10 511 (finishD 10) 45 251 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests10_5 :
    leap (m10*m20*m30*m260) 10 1330 (finishD 10) 104 511 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests10_6 :
    leap (m10*m20*m30*m260) 10 1333 (finishD 10) 3 1330 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests10_7 :
    leap (m10*m20*m30*m260) 10 3471 (finishD 10) 249 1333 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests10_8 :
    leap (m10*m20*m30*m260) 10 25001 (finishD 10) 2297 3471 = true := by decide +kernel

private theorem s10 : Small 10 11 :=
  small (d := 10) ok10 ok20 ok30 ok260
    (cover_merge (cover_merge (cover_merge (leap_ok tests10_0) (leap_ok tests10_1)) (cover_merge
    (leap_ok tests10_2) (leap_ok tests10_3))) (cover_merge (cover_merge (leap_ok tests10_4)
    (leap_ok tests10_5)) (cover_merge (leap_ok tests10_6) (cover_merge (leap_ok tests10_7) (leap_ok
    tests10_8)))))

set_option maxRecDepth 32768 in
private theorem tests11_0 :
    leap (m11*m22*m33*m286) 11 189 (finishD 11) 78 111 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests11_1 :
    leap (m11*m22*m33*m286) 11 224 (finishD 11) 35 189 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests11_2 :
    leap (m11*m22*m33*m286) 11 251 (finishD 11) 27 224 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests11_3 :
    leap (m11*m22*m33*m286) 11 274 (finishD 11) 23 251 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests11_4 :
    leap (m11*m22*m33*m286) 11 524 (finishD 11) 46 274 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests11_5 :
    leap (m11*m22*m33*m286) 11 1330 (finishD 11) 98 524 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests11_6 :
    leap (m11*m22*m33*m286) 11 1333 (finishD 11) 3 1330 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests11_7 :
    leap (m11*m22*m33*m286) 11 17341 (finishD 11) 1592 1333 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests11_8 :
    leap (m11*m22*m33*m286) 11 30251 (finishD 11) 1239 17341 = true := by decide +kernel

private theorem s11 : Small 11 12 :=
  small (d := 11) ok11 ok22 ok33 ok286
    (cover_merge (cover_merge (cover_merge (leap_ok tests11_0) (leap_ok tests11_1)) (cover_merge
    (leap_ok tests11_2) (leap_ok tests11_3))) (cover_merge (cover_merge (leap_ok tests11_4)
    (leap_ok tests11_5)) (cover_merge (leap_ok tests11_6) (cover_merge (leap_ok tests11_7) (leap_ok
    tests11_8)))))

set_option maxRecDepth 32768 in
private theorem tests12_0 :
    leap (m12*m24*m36*m312) 12 212 (finishD 12) 79 133 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests12_1 :
    leap (m12*m24*m36*m312) 12 247 (finishD 12) 35 212 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests12_2 :
    leap (m12*m24*m36*m312) 12 274 (finishD 12) 27 247 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests12_3 :
    leap (m12*m24*m36*m312) 12 297 (finishD 12) 23 274 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests12_4 :
    leap (m12*m24*m36*m312) 12 1330 (finishD 12) 117 297 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests12_5 :
    leap (m12*m24*m36*m312) 12 1333 (finishD 12) 3 1330 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests12_6 :
    leap (m12*m24*m36*m312) 12 36001 (finishD 12) 3064 1333 = true := by decide +kernel

private theorem s12 : Small 12 13 :=
  small (d := 12) ok12 ok24 ok36 ok312
    (cover_merge (cover_merge (leap_ok tests12_0) (cover_merge (leap_ok tests12_1) (leap_ok
    tests12_2))) (cover_merge (cover_merge (leap_ok tests12_3) (leap_ok tests12_4)) (cover_merge
    (leap_ok tests12_5) (leap_ok tests12_6))))

set_option maxRecDepth 32768 in
private theorem tests13_0 :
    leap (m13*m26*m39*m338) 13 237 (finishD 13) 80 157 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests13_1 :
    leap (m13*m26*m39*m338) 13 273 (finishD 13) 36 237 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests13_2 :
    leap (m13*m26*m39*m338) 13 301 (finishD 13) 28 273 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests13_3 :
    leap (m13*m26*m39*m338) 13 324 (finishD 13) 23 301 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests13_4 :
    leap (m13*m26*m39*m338) 13 528 (finishD 13) 34 324 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests13_5 :
    leap (m13*m26*m39*m338) 13 1332 (finishD 13) 78 528 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests13_6 :
    leap (m13*m26*m39*m338) 13 42251 (finishD 13) 3349 1332 = true := by decide +kernel

private theorem s13 : Small 13 14 :=
  small (d := 13) ok13 ok26 ok39 ok338
    (cover_merge (cover_merge (leap_ok tests13_0) (cover_merge (leap_ok tests13_1) (leap_ok
    tests13_2))) (cover_merge (cover_merge (leap_ok tests13_3) (leap_ok tests13_4)) (cover_merge
    (leap_ok tests13_5) (leap_ok tests13_6))))

set_option maxRecDepth 32768 in
private theorem tests14_0 :
    leap (m14*m28*m42*m364) 14 263 (finishD 14) 80 183 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests14_1 :
    leap (m14*m28*m42*m364) 14 299 (finishD 14) 36 263 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests14_2 :
    leap (m14*m28*m42*m364) 14 327 (finishD 14) 28 299 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests14_3 :
    leap (m14*m28*m42*m364) 14 351 (finishD 14) 24 327 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests14_4 :
    leap (m14*m28*m42*m364) 14 1331 (finishD 14) 94 351 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests14_5 :
    leap (m14*m28*m42*m364) 14 49001 (finishD 14) 3592 1331 = true := by decide +kernel

private theorem s14 : Small 14 15 :=
  small (d := 14) ok14 ok28 ok42 ok364
    (cover_merge (cover_merge (leap_ok tests14_0) (cover_merge (leap_ok tests14_1) (leap_ok
    tests14_2))) (cover_merge (leap_ok tests14_3) (cover_merge (leap_ok tests14_4) (leap_ok
    tests14_5))))

set_option maxRecDepth 32768 in
private theorem tests15_0 :
    leap (m15*m30*m45*m390) 15 291 (finishD 15) 80 211 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests15_1 :
    leap (m15*m30*m45*m390) 15 328 (finishD 15) 37 291 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests15_2 :
    leap (m15*m30*m45*m390) 15 356 (finishD 15) 28 328 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests15_3 :
    leap (m15*m30*m45*m390) 15 380 (finishD 15) 24 356 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests15_4 :
    leap (m15*m30*m45*m390) 15 5851 (finishD 15) 423 380 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests15_5 :
    leap (m15*m30*m45*m390) 15 48503 (finishD 15) 2980 5851 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests15_6 :
    leap (m15*m30*m45*m390) 15 56251 (finishD 15) 536 48503 = true := by decide +kernel

private theorem s15 : Small 15 16 :=
  small (d := 15) ok15 ok30 ok45 ok390
    (cover_merge (cover_merge (leap_ok tests15_0) (cover_merge (leap_ok tests15_1) (leap_ok
    tests15_2))) (cover_merge (cover_merge (leap_ok tests15_3) (leap_ok tests15_4)) (cover_merge
    (leap_ok tests15_5) (leap_ok tests15_6))))

set_option maxRecDepth 32768 in
private theorem tests16_0 :
    leap (m16*m32*m48*m416) 16 322 (finishD 16) 81 241 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests16_1 :
    leap (m16*m32*m48*m416) 16 359 (finishD 16) 37 322 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests16_2 :
    leap (m16*m32*m48*m416) 16 388 (finishD 16) 29 359 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests16_3 :
    leap (m16*m32*m48*m416) 16 1330 (finishD 16) 88 388 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests16_4 :
    leap (m16*m32*m48*m416) 16 64001 (finishD 16) 4120 1330 = true := by decide +kernel

private theorem s16 : Small 16 17 :=
  small (d := 16) ok16 ok32 ok48 ok416
    (cover_merge (cover_merge (leap_ok tests16_0) (leap_ok tests16_1)) (cover_merge (leap_ok
    tests16_2) (cover_merge (leap_ok tests16_3) (leap_ok tests16_4))))

set_option maxRecDepth 32768 in
private theorem tests17_0 :
    leap (m17*m34*m51*m442) 17 354 (finishD 17) 81 273 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests17_1 :
    leap (m17*m34*m51*m442) 17 391 (finishD 17) 37 354 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests17_2 :
    leap (m17*m34*m51*m442) 17 420 (finishD 17) 29 391 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests17_3 :
    leap (m17*m34*m51*m442) 17 61836 (finishD 17) 3813 420 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests17_4 :
    leap (m17*m34*m51*m442) 17 72251 (finishD 17) 631 61836 = true := by decide +kernel

private theorem s17 : Small 17 18 :=
  small (d := 17) ok17 ok34 ok51 ok442
    (cover_merge (cover_merge (leap_ok tests17_0) (leap_ok tests17_1)) (cover_merge (leap_ok
    tests17_2) (cover_merge (leap_ok tests17_3) (leap_ok tests17_4))))

set_option maxRecDepth 32768 in
private theorem tests18_0 :
    leap (m18*m36*m54*m468) 18 388 (finishD 18) 81 307 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests18_1 :
    leap (m18*m36*m54*m468) 18 426 (finishD 18) 38 388 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests18_2 :
    leap (m18*m36*m54*m468) 18 455 (finishD 18) 29 426 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests18_3 :
    leap (m18*m36*m54*m468) 18 19579 (finishD 18) 1152 455 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests18_4 :
    leap (m18*m36*m54*m468) 18 81001 (finishD 18) 3532 19579 = true := by decide +kernel

private theorem s18 : Small 18 19 :=
  small (d := 18) ok18 ok36 ok54 ok468
    (cover_merge (cover_merge (leap_ok tests18_0) (leap_ok tests18_1)) (cover_merge (leap_ok
    tests18_2) (cover_merge (leap_ok tests18_3) (leap_ok tests18_4))))

set_option maxRecDepth 32768 in
private theorem tests19_0 :
    leap (m19*m38*m57*m494) 19 424 (finishD 19) 81 343 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests19_1 :
    leap (m19*m38*m57*m494) 19 462 (finishD 19) 38 424 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests19_2 :
    leap (m19*m38*m57*m494) 19 25399 (finishD 19) 1425 462 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests19_3 :
    leap (m19*m38*m57*m494) 19 90251 (finishD 19) 3529 25399 = true := by decide +kernel

private theorem s19 : Small 19 20 :=
  small (d := 19) ok19 ok38 ok57 ok494
    (cover_merge (cover_merge (leap_ok tests19_0) (leap_ok tests19_1)) (cover_merge (leap_ok
    tests19_2) (leap_ok tests19_3)))

set_option maxRecDepth 32768 in
private theorem tests20_0 :
    leap (m20*m40*m60*m520) 20 462 (finishD 20) 81 381 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests20_1 :
    leap (m20*m40*m60*m520) 20 500 (finishD 20) 38 462 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests20_2 :
    leap (m20*m40*m60*m520) 20 100001 (finishD 20) 5176 500 = true := by decide +kernel

private theorem s20 : Small 20 21 :=
  small (d := 20) ok20 ok40 ok60 ok520
    (cover_merge (leap_ok tests20_0) (cover_merge (leap_ok tests20_1) (leap_ok tests20_2)))

set_option maxRecDepth 32768 in
private theorem tests21_0 :
    leap (m21*m42*m63*m546) 21 502 (finishD 21) 81 421 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests21_1 :
    leap (m21*m42*m63*m546) 21 44815 (finishD 21) 2241 502 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests21_2 :
    leap (m21*m42*m63*m546) 21 110251 (finishD 21) 3200 44815 = true := by decide +kernel

private theorem s21 : Small 21 22 :=
  small (d := 21) ok21 ok42 ok63 ok546
    (cover_merge (leap_ok tests21_0) (cover_merge (leap_ok tests21_1) (leap_ok tests21_2)))

set_option maxRecDepth 32768 in
private theorem tests22_0 :
    leap (m22*m44*m66*m572) 22 544 (finishD 22) 81 463 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests22_1 :
    leap (m22*m44*m66*m572) 22 85953 (finishD 22) 4056 544 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests22_2 :
    leap (m22*m44*m66*m572) 22 121001 (finishD 22) 1632 85953 = true := by decide +kernel

private theorem s22 : Small 22 23 :=
  small (d := 22) ok22 ok44 ok66 ok572
    (cover_merge (leap_ok tests22_0) (cover_merge (leap_ok tests22_1) (leap_ok tests22_2)))

set_option maxRecDepth 32768 in
private theorem tests23_0 :
    leap (m23*m46*m69*m598) 23 29379 (finishD 23) 1398 507 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests23_1 :
    leap (m23*m46*m69*m598) 23 132251 (finishD 23) 4603 29379 = true := by decide +kernel

private theorem s23 : Small 23 24 :=
  small (d := 23) ok23 ok46 ok69 ok598
    (cover_merge (leap_ok tests23_0) (leap_ok tests23_1))

set_option maxRecDepth 32768 in
private theorem tests24_0 :
    leap (m24*m48*m72*m624) 24 61485 (finishD 24) 2700 553 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests24_1 :
    leap (m24*m48*m72*m624) 24 144001 (finishD 24) 3522 61485 = true := by decide +kernel

private theorem s24 : Small 24 25 :=
  small (d := 24) ok24 ok48 ok72 ok624
    (cover_merge (leap_ok tests24_0) (leap_ok tests24_1))

set_option maxRecDepth 32768 in
private theorem tests25_0 :
    leap (m25*m50*m75*m650) 25 108586 (finishD 25) 4501 601 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests25_1 :
    leap (m25*m50*m75*m650) 25 156251 (finishD 25) 1949 108586 = true := by decide +kernel

private theorem s25 : Small 25 26 :=
  small (d := 25) ok25 ok50 ok75 ok650
    (cover_merge (leap_ok tests25_0) (leap_ok tests25_1))

set_option maxRecDepth 32768 in
private theorem tests26_0 :
    leap (m26*m52*m78*m676) 26 114653 (finishD 26) 4536 651 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests26_1 :
    leap (m26*m52*m78*m676) 26 169001 (finishD 26) 2134 114653 = true := by decide +kernel

private theorem s26 : Small 26 27 :=
  small (d := 26) ok26 ok52 ok78 ok676
    (cover_merge (leap_ok tests26_0) (leap_ok tests26_1))

set_option maxRecDepth 32768 in
private theorem tests27_0 :
    leap (m27*m54*m81*m702) 27 1334 (finishD 27) 35 703 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests27_1 :
    leap (m27*m54*m81*m702) 27 142335 (finishD 27) 5400 1334 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests27_2 :
    leap (m27*m54*m81*m702) 27 182251 (finishD 27) 1511 142335 = true := by decide +kernel

private theorem s27 : Small 27 28 :=
  small (d := 27) ok27 ok54 ok81 ok702
    (cover_merge (leap_ok tests27_0) (cover_merge (leap_ok tests27_1) (leap_ok tests27_2)))

set_option maxRecDepth 32768 in
private theorem tests28_0 :
    leap (m28*m56*m84*m728) 28 30147 (finishD 28) 1116 757 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests28_1 :
    leap (m28*m56*m84*m728) 28 177787 (finishD 28) 5400 30147 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests28_2 :
    leap (m28*m56*m84*m728) 28 196001 (finishD 28) 663 177787 = true := by decide +kernel

private theorem s28 : Small 28 29 :=
  small (d := 28) ok28 ok56 ok84 ok728
    (cover_merge (leap_ok tests28_0) (cover_merge (leap_ok tests28_1) (leap_ok tests28_2)))

set_option maxRecDepth 32768 in
private theorem tests29_0 :
    leap (m29*m58*m87*m754) 29 63188 (finishD 29) 2250 813 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests29_1 :
    leap (m29*m58*m87*m754) 29 210251 (finishD 29) 5185 63188 = true := by decide +kernel

private theorem s29 : Small 29 30 :=
  small (d := 29) ok29 ok58 ok87 ok754
    (cover_merge (leap_ok tests29_0) (leap_ok tests29_1))

set_option maxRecDepth 32768 in
private theorem tests30_0 :
    leap (m30*m60*m90*m780) 30 90608 (finishD 30) 3096 871 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests30_1 :
    leap (m30*m60*m90*m780) 30 225001 (finishD 30) 4562 90608 = true := by decide +kernel

private theorem s30 : Small 30 31 :=
  small (d := 30) ok30 ok60 ok90 ok780
    (cover_merge (leap_ok tests30_0) (leap_ok tests30_1))

set_option maxRecDepth 32768 in
private theorem tests31_0 :
    leap (m31*m62*m93*m806) 31 119471 (finishD 31) 3957 931 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem tests31_1 :
    leap (m31*m62*m93*m806) 31 240251 (finishD 31) 3969 119471 = true := by decide +kernel

private theorem s31 : Small 31 32 :=
  small (d := 31) ok31 ok62 ok93 ok806
    (cover_merge (leap_ok tests31_0) (leap_ok tests31_1))

set_option maxRecDepth 32768 in
private theorem testr993_0 :
    leap (m45*m90*m135*m360) 32 1986 reject 34 993 = true := by decide +kernel

private theorem r993 : Large 993 1986 :=
  large (h := 32) (D := 45) (k := 360) (q := 13)
    (by unfold Fit; decide) ok45 ok90 ok135 ok360
    (leap_ok testr993_0)

set_option maxRecDepth 32768 in
private theorem testr1986_0 :
    leap (m64*m128*m192*m512) 32 3972 reject 66 1986 = true := by decide +kernel

private theorem r1986 : Large 1986 3972 :=
  large (h := 32) (D := 64) (k := 512) (q := 19)
    (by unfold Fit; decide) ok64 ok128 ok192 ok512
    (leap_ok testr1986_0)

set_option maxRecDepth 32768 in
private theorem testr3972_0 :
    leap (m90*m180*m270*m720) 32 7944 reject 134 3972 = true := by decide +kernel

private theorem r3972 : Large 3972 7944 :=
  large (h := 32) (D := 90) (k := 720) (q := 27)
    (by unfold Fit; decide) ok90 ok180 ok270 ok720
    (leap_ok testr3972_0)

set_option maxRecDepth 32768 in
private theorem testr7944_0 :
    leap (m127*m254*m381*m1016) 32 15888 reject 261 7944 = true := by decide +kernel

private theorem r7944 : Large 7944 15888 :=
  large (h := 32) (D := 127) (k := 1016) (q := 39)
    (by unfold Fit; decide) ok127 ok254 ok381 ok1016
    (leap_ok testr7944_0)

set_option maxRecDepth 32768 in
private theorem testr15888_0 :
    leap (m179*m358*m537*m1432) 32 31776 reject 522 15888 = true := by decide +kernel

private theorem r15888 : Large 15888 31776 :=
  large (h := 32) (D := 179) (k := 1432) (q := 55)
    (by unfold Fit; decide) ok179 ok358 ok537 ok1432
    (leap_ok testr15888_0)

set_option maxRecDepth 32768 in
private theorem testr31776_0 :
    leap (m253*m506*m759*m2024) 32 63552 reject 1041 31776 = true := by decide +kernel

private theorem r31776 : Large 31776 63552 :=
  large (h := 32) (D := 253) (k := 2024) (q := 77)
    (by unfold Fit; decide) ok253 ok506 ok759 ok2024
    (leap_ok testr31776_0)

set_option maxRecDepth 32768 in
private theorem testr63552_0 :
    leap (m357*m714*m1071*m2856) 32 127104 reject 2072 63552 = true := by decide +kernel

private theorem r63552 : Large 63552 127104 :=
  large (h := 32) (D := 357) (k := 2856) (q := 109)
    (by unfold Fit; decide) ok357 ok714 ok1071 ok2856
    (leap_ok testr63552_0)

set_option maxRecDepth 32768 in
private theorem testr127104_0 :
    leap (m505*m1010*m1515*m4040) 32 254208 reject 4141 127104 = true := by decide +kernel

private theorem r127104 : Large 127104 254208 :=
  large (h := 32) (D := 505) (k := 4040) (q := 155)
    (by unfold Fit; decide) ok505 ok1010 ok1515 ok4040
    (leap_ok testr127104_0)

set_option maxRecDepth 32768 in
private theorem testr254208_0 :
    leap (m714*m1428*m2142*m5712) 32 427008 reject 10800 254208 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr254208_1 :
    leap (m714*m1428*m2142*m5712) 32 508416 reject 10800 427008 = true := by decide +kernel

private theorem r254208 : Large 254208 508416 :=
  large (h := 32) (D := 714) (k := 5712) (q := 219)
    (by unfold Fit; decide) ok714 ok1428 ok2142 ok5712
    (cover_merge (leap_ok testr254208_0) (leap_ok testr254208_1))

set_option maxRecDepth 32768 in
private theorem testr508416_0 :
    leap (m1009*m2018*m3027*m8072) 45 751416 reject 10800 508416 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr508416_1 :
    leap (m1009*m2018*m3027*m8072) 45 994416 reject 10800 751416 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr508416_2 :
    leap (m1009*m2018*m3027*m8072) 45 1016832 reject 10800 994416 = true := by decide +kernel

private theorem r508416 : Large 508416 1016832 :=
  large (h := 45) (D := 1009) (k := 8072) (q := 310)
    (by unfold Fit; decide) ok1009 ok2018 ok3027 ok8072
    (cover_merge (leap_ok testr508416_0) (cover_merge (leap_ok testr508416_1) (leap_ok
    testr508416_2)))

set_option maxRecDepth 32768 in
private theorem testr1016832_0 :
    leap (m1427*m2854*m4281*m11416) 63 1357032 reject 10800 1016832 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr1016832_1 :
    leap (m1427*m2854*m4281*m11416) 63 1697232 reject 10800 1357032 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr1016832_2 :
    leap (m1427*m2854*m4281*m11416) 63 2033664 reject 10800 1697232 = true := by decide +kernel

private theorem r1016832 : Large 1016832 2033664 :=
  large (h := 63) (D := 1427) (k := 11416) (q := 439)
    (by unfold Fit; decide) ok1427 ok2854 ok4281 ok11416
    (cover_merge (leap_ok testr1016832_0) (cover_merge (leap_ok testr1016832_1) (leap_ok
    testr1016832_2)))

set_option maxRecDepth 32768 in
private theorem testr2033664_0 :
    leap (m1599*m3198*m4797*m16136) 90 2519664 reject 10800 2033664 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr2033664_1 :
    leap (m1599*m3198*m4797*m16136) 90 3005664 reject 10800 2519664 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr2033664_2 :
    leap (m1599*m3198*m4797*m16136) 90 3491664 reject 10800 3005664 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr2033664_3 :
    leap (m1599*m3198*m4797*m16136) 90 3977664 reject 10800 3491664 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr2033664_4 :
    leap (m1599*m3198*m4797*m16136) 90 4067328 reject 10800 3977664 = true := by decide +kernel

private theorem r2033664 : Large 2033664 4067328 :=
  large (h := 90) (D := 1599) (k := 16136) (q := 620)
    (by unfold Fit; decide) ok1599 ok3198 ok4797 ok16136
    (cover_merge (cover_merge (leap_ok testr2033664_0) (leap_ok testr2033664_1)) (cover_merge
    (leap_ok testr2033664_2) (cover_merge (leap_ok testr2033664_3) (leap_ok testr2033664_4))))

set_option maxRecDepth 32768 in
private theorem testr4067328_0 :
    leap (m1599*m3198*m4797*m22824) 127 4753128 reject 10800 4067328 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr4067328_1 :
    leap (m1599*m3198*m4797*m22824) 127 5438928 reject 10800 4753128 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr4067328_2 :
    leap (m1599*m3198*m4797*m22824) 127 6124728 reject 10800 5438928 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr4067328_3 :
    leap (m1599*m3198*m4797*m22824) 127 6810528 reject 10800 6124728 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr4067328_4 :
    leap (m1599*m3198*m4797*m22824) 127 7496328 reject 10800 6810528 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr4067328_5 :
    leap (m1599*m3198*m4797*m22824) 127 8134656 reject 10800 7496328 = true := by decide +kernel

private theorem r4067328 : Large 4067328 8134656 :=
  large (h := 127) (D := 1599) (k := 22824) (q := 877)
    (by unfold Fit; decide) ok1599 ok3198 ok4797 ok22824
    (cover_merge (cover_merge (leap_ok testr4067328_0) (cover_merge (leap_ok testr4067328_1)
    (leap_ok testr4067328_2))) (cover_merge (leap_ok testr4067328_3) (cover_merge (leap_ok
    testr4067328_4) (leap_ok testr4067328_5))))

set_option maxRecDepth 32768 in
private theorem testr8134656_0 :
    leap (m1599*m3198*m4797*m32272) 180 9106656 reject 10800 8134656 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr8134656_1 :
    leap (m1599*m3198*m4797*m32272) 180 10078656 reject 10800 9106656 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr8134656_2 :
    leap (m1599*m3198*m4797*m32272) 180 11050656 reject 10800 10078656 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr8134656_3 :
    leap (m1599*m3198*m4797*m32272) 180 12022656 reject 10800 11050656 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr8134656_4 :
    leap (m1599*m3198*m4797*m32272) 180 12994656 reject 10800 12022656 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr8134656_5 :
    leap (m1599*m3198*m4797*m32272) 180 13966656 reject 10800 12994656 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr8134656_6 :
    leap (m1599*m3198*m4797*m32272) 180 14938656 reject 10800 13966656 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr8134656_7 :
    leap (m1599*m3198*m4797*m32272) 180 15910656 reject 10800 14938656 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr8134656_8 :
    leap (m1599*m3198*m4797*m32272) 180 16269312 reject 10800 15910656 = true := by decide +kernel

private theorem r8134656 : Large 8134656 16269312 :=
  large (h := 180) (D := 1599) (k := 32272) (q := 1241)
    (by unfold Fit; decide) ok1599 ok3198 ok4797 ok32272
    (cover_merge (cover_merge (cover_merge (leap_ok testr8134656_0) (leap_ok testr8134656_1))
    (cover_merge (leap_ok testr8134656_2) (leap_ok testr8134656_3))) (cover_merge (cover_merge
    (leap_ok testr8134656_4) (leap_ok testr8134656_5)) (cover_merge (leap_ok testr8134656_6)
    (cover_merge (leap_ok testr8134656_7) (leap_ok testr8134656_8)))))

set_option maxRecDepth 32768 in
private theorem testr16269312_0 :
    leap (m1599*m3198*m4797*m41574) 255 17646312 reject 10800 16269312 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr16269312_1 :
    leap (m1599*m3198*m4797*m41574) 255 19023312 reject 10800 17646312 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr16269312_2 :
    leap (m1599*m3198*m4797*m41574) 255 20400312 reject 10800 19023312 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr16269312_3 :
    leap (m1599*m3198*m4797*m41574) 255 21777312 reject 10800 20400312 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr16269312_4 :
    leap (m1599*m3198*m4797*m41574) 255 23154312 reject 10800 21777312 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr16269312_5 :
    leap (m1599*m3198*m4797*m41574) 255 24531312 reject 10800 23154312 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr16269312_6 :
    leap (m1599*m3198*m4797*m41574) 255 25908312 reject 10800 24531312 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr16269312_7 :
    leap (m1599*m3198*m4797*m41574) 255 27285312 reject 10800 25908312 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr16269312_8 :
    leap (m1599*m3198*m4797*m41574) 255 28662312 reject 10800 27285312 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr16269312_9 :
    leap (m1599*m3198*m4797*m41574) 255 30039312 reject 10800 28662312 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr16269312_10 :
    leap (m1599*m3198*m4797*m41574) 255 31416312 reject 10800 30039312 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr16269312_11 :
    leap (m1599*m3198*m4797*m41574) 255 32538624 reject 10800 31416312 = true := by decide +kernel

private theorem r16269312 : Large 16269312 32538624 :=
  large (h := 255) (D := 1599) (k := 41574) (q := 1599)
    (by unfold Fit; decide) ok1599 ok3198 ok4797 ok41574
    (cover_merge (cover_merge (cover_merge (leap_ok testr16269312_0) (cover_merge (leap_ok
    testr16269312_1) (leap_ok testr16269312_2))) (cover_merge (leap_ok testr16269312_3)
    (cover_merge (leap_ok testr16269312_4) (leap_ok testr16269312_5)))) (cover_merge (cover_merge
    (leap_ok testr16269312_6) (cover_merge (leap_ok testr16269312_7) (leap_ok testr16269312_8)))
    (cover_merge (leap_ok testr16269312_9) (cover_merge (leap_ok testr16269312_10) (leap_ok
    testr16269312_11)))))

set_option maxRecDepth 32768 in
private theorem testr32538624_0 :
    leap (m1599*m3198*m4797*m41574) 360 34482624 reject 10800 32538624 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr32538624_1 :
    leap (m1599*m3198*m4797*m41574) 360 36426624 reject 10800 34482624 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr32538624_2 :
    leap (m1599*m3198*m4797*m41574) 360 38370624 reject 10800 36426624 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr32538624_3 :
    leap (m1599*m3198*m4797*m41574) 360 40314624 reject 10800 38370624 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr32538624_4 :
    leap (m1599*m3198*m4797*m41574) 360 42258624 reject 10800 40314624 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr32538624_5 :
    leap (m1599*m3198*m4797*m41574) 360 44202624 reject 10800 42258624 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr32538624_6 :
    leap (m1599*m3198*m4797*m41574) 360 46146624 reject 10800 44202624 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr32538624_7 :
    leap (m1599*m3198*m4797*m41574) 360 48090624 reject 10800 46146624 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr32538624_8 :
    leap (m1599*m3198*m4797*m41574) 360 50034624 reject 10800 48090624 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr32538624_9 :
    leap (m1599*m3198*m4797*m41574) 360 51978624 reject 10800 50034624 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr32538624_10 :
    leap (m1599*m3198*m4797*m41574) 360 53922624 reject 10800 51978624 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr32538624_11 :
    leap (m1599*m3198*m4797*m41574) 360 55866624 reject 10800 53922624 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr32538624_12 :
    leap (m1599*m3198*m4797*m41574) 360 57810624 reject 10800 55866624 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr32538624_13 :
    leap (m1599*m3198*m4797*m41574) 360 59754624 reject 10800 57810624 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr32538624_14 :
    leap (m1599*m3198*m4797*m41574) 360 61698624 reject 10800 59754624 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr32538624_15 :
    leap (m1599*m3198*m4797*m41574) 360 63642624 reject 10800 61698624 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr32538624_16 :
    leap (m1599*m3198*m4797*m41574) 360 65077248 reject 10800 63642624 = true := by decide +kernel

private theorem r32538624 : Large 32538624 65077248 :=
  large (h := 360) (D := 1599) (k := 41574) (q := 1599)
    (by unfold Fit; decide) ok1599 ok3198 ok4797 ok41574
    (cover_merge (cover_merge (cover_merge (cover_merge (leap_ok testr32538624_0) (leap_ok
    testr32538624_1)) (cover_merge (leap_ok testr32538624_2) (leap_ok testr32538624_3)))
    (cover_merge (cover_merge (leap_ok testr32538624_4) (leap_ok testr32538624_5)) (cover_merge
    (leap_ok testr32538624_6) (leap_ok testr32538624_7)))) (cover_merge (cover_merge (cover_merge
    (leap_ok testr32538624_8) (leap_ok testr32538624_9)) (cover_merge (leap_ok testr32538624_10)
    (leap_ok testr32538624_11))) (cover_merge (cover_merge (leap_ok testr32538624_12) (leap_ok
    testr32538624_13)) (cover_merge (leap_ok testr32538624_14) (cover_merge (leap_ok
    testr32538624_15) (leap_ok testr32538624_16))))))

set_option maxRecDepth 32768 in
private theorem testr65077248_0 :
    leap (m1599*m3198*m4797*m41574) 510 67831248 reject 10800 65077248 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr65077248_1 :
    leap (m1599*m3198*m4797*m41574) 510 70585248 reject 10800 67831248 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr65077248_2 :
    leap (m1599*m3198*m4797*m41574) 510 73339248 reject 10800 70585248 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr65077248_3 :
    leap (m1599*m3198*m4797*m41574) 510 76093248 reject 10800 73339248 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr65077248_4 :
    leap (m1599*m3198*m4797*m41574) 510 78847248 reject 10800 76093248 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr65077248_5 :
    leap (m1599*m3198*m4797*m41574) 510 81601248 reject 10800 78847248 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr65077248_6 :
    leap (m1599*m3198*m4797*m41574) 510 84355248 reject 10800 81601248 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr65077248_7 :
    leap (m1599*m3198*m4797*m41574) 510 87109248 reject 10800 84355248 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr65077248_8 :
    leap (m1599*m3198*m4797*m41574) 510 89863248 reject 10800 87109248 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr65077248_9 :
    leap (m1599*m3198*m4797*m41574) 510 92617248 reject 10800 89863248 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr65077248_10 :
    leap (m1599*m3198*m4797*m41574) 510 95371248 reject 10800 92617248 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr65077248_11 :
    leap (m1599*m3198*m4797*m41574) 510 98125248 reject 10800 95371248 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr65077248_12 :
    leap (m1599*m3198*m4797*m41574) 510 100879248 reject 10800 98125248 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr65077248_13 :
    leap (m1599*m3198*m4797*m41574) 510 103633248 reject 10800 100879248 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr65077248_14 :
    leap (m1599*m3198*m4797*m41574) 510 106387248 reject 10800 103633248 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr65077248_15 :
    leap (m1599*m3198*m4797*m41574) 510 109141248 reject 10800 106387248 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr65077248_16 :
    leap (m1599*m3198*m4797*m41574) 510 111895248 reject 10800 109141248 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr65077248_17 :
    leap (m1599*m3198*m4797*m41574) 510 114649248 reject 10800 111895248 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr65077248_18 :
    leap (m1599*m3198*m4797*m41574) 510 117403248 reject 10800 114649248 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr65077248_19 :
    leap (m1599*m3198*m4797*m41574) 510 120157248 reject 10800 117403248 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr65077248_20 :
    leap (m1599*m3198*m4797*m41574) 510 122911248 reject 10800 120157248 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr65077248_21 :
    leap (m1599*m3198*m4797*m41574) 510 125665248 reject 10800 122911248 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr65077248_22 :
    leap (m1599*m3198*m4797*m41574) 510 128419248 reject 10800 125665248 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr65077248_23 :
    leap (m1599*m3198*m4797*m41574) 510 130154496 reject 10800 128419248 = true := by decide +kernel

private theorem r65077248 : Large 65077248 130154496 :=
  large (h := 510) (D := 1599) (k := 41574) (q := 1599)
    (by unfold Fit; decide) ok1599 ok3198 ok4797 ok41574
    (cover_merge (cover_merge (cover_merge (cover_merge (leap_ok testr65077248_0) (cover_merge
    (leap_ok testr65077248_1) (leap_ok testr65077248_2))) (cover_merge (leap_ok testr65077248_3)
    (cover_merge (leap_ok testr65077248_4) (leap_ok testr65077248_5)))) (cover_merge (cover_merge
    (leap_ok testr65077248_6) (cover_merge (leap_ok testr65077248_7) (leap_ok testr65077248_8)))
    (cover_merge (leap_ok testr65077248_9) (cover_merge (leap_ok testr65077248_10) (leap_ok
    testr65077248_11))))) (cover_merge (cover_merge (cover_merge (leap_ok testr65077248_12)
    (cover_merge (leap_ok testr65077248_13) (leap_ok testr65077248_14))) (cover_merge (leap_ok
    testr65077248_15) (cover_merge (leap_ok testr65077248_16) (leap_ok testr65077248_17))))
    (cover_merge (cover_merge (leap_ok testr65077248_18) (cover_merge (leap_ok testr65077248_19)
    (leap_ok testr65077248_20))) (cover_merge (leap_ok testr65077248_21) (cover_merge (leap_ok
    testr65077248_22) (leap_ok testr65077248_23))))))

set_option maxRecDepth 32768 in
private theorem testr130154496_0 :
    leap (m1599*m3198*m4797*m41574) 721 134047896 reject 10800 130154496 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr130154496_1 :
    leap (m1599*m3198*m4797*m41574) 721 137941296 reject 10800 134047896 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr130154496_2 :
    leap (m1599*m3198*m4797*m41574) 721 141834696 reject 10800 137941296 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr130154496_3 :
    leap (m1599*m3198*m4797*m41574) 721 145728096 reject 10800 141834696 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr130154496_4 :
    leap (m1599*m3198*m4797*m41574) 721 149621496 reject 10800 145728096 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr130154496_5 :
    leap (m1599*m3198*m4797*m41574) 721 153514896 reject 10800 149621496 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr130154496_6 :
    leap (m1599*m3198*m4797*m41574) 721 157408296 reject 10800 153514896 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr130154496_7 :
    leap (m1599*m3198*m4797*m41574) 721 161301696 reject 10800 157408296 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr130154496_8 :
    leap (m1599*m3198*m4797*m41574) 721 165195096 reject 10800 161301696 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr130154496_9 :
    leap (m1599*m3198*m4797*m41574) 721 169088496 reject 10800 165195096 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr130154496_10 :
    leap (m1599*m3198*m4797*m41574) 721 172981896 reject 10800 169088496 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr130154496_11 :
    leap (m1599*m3198*m4797*m41574) 721 176875296 reject 10800 172981896 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr130154496_12 :
    leap (m1599*m3198*m4797*m41574) 721 180768696 reject 10800 176875296 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr130154496_13 :
    leap (m1599*m3198*m4797*m41574) 721 184662096 reject 10800 180768696 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr130154496_14 :
    leap (m1599*m3198*m4797*m41574) 721 188555496 reject 10800 184662096 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr130154496_15 :
    leap (m1599*m3198*m4797*m41574) 721 192448896 reject 10800 188555496 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr130154496_16 :
    leap (m1599*m3198*m4797*m41574) 721 196342296 reject 10800 192448896 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr130154496_17 :
    leap (m1599*m3198*m4797*m41574) 721 200235696 reject 10800 196342296 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr130154496_18 :
    leap (m1599*m3198*m4797*m41574) 721 204129096 reject 10800 200235696 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr130154496_19 :
    leap (m1599*m3198*m4797*m41574) 721 208022496 reject 10800 204129096 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr130154496_20 :
    leap (m1599*m3198*m4797*m41574) 721 211915896 reject 10800 208022496 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr130154496_21 :
    leap (m1599*m3198*m4797*m41574) 721 215809296 reject 10800 211915896 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr130154496_22 :
    leap (m1599*m3198*m4797*m41574) 721 219702696 reject 10800 215809296 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr130154496_23 :
    leap (m1599*m3198*m4797*m41574) 721 223596096 reject 10800 219702696 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr130154496_24 :
    leap (m1599*m3198*m4797*m41574) 721 227489496 reject 10800 223596096 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr130154496_25 :
    leap (m1599*m3198*m4797*m41574) 721 231382896 reject 10800 227489496 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr130154496_26 :
    leap (m1599*m3198*m4797*m41574) 721 235276296 reject 10800 231382896 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr130154496_27 :
    leap (m1599*m3198*m4797*m41574) 721 239169696 reject 10800 235276296 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr130154496_28 :
    leap (m1599*m3198*m4797*m41574) 721 243063096 reject 10800 239169696 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr130154496_29 :
    leap (m1599*m3198*m4797*m41574) 721 246956496 reject 10800 243063096 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr130154496_30 :
    leap (m1599*m3198*m4797*m41574) 721 250849896 reject 10800 246956496 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr130154496_31 :
    leap (m1599*m3198*m4797*m41574) 721 254743296 reject 10800 250849896 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr130154496_32 :
    leap (m1599*m3198*m4797*m41574) 721 258636696 reject 10800 254743296 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr130154496_33 :
    leap (m1599*m3198*m4797*m41574) 721 260308992 reject 10800 258636696 = true := by decide +kernel

private theorem r130154496 : Large 130154496 260308992 :=
  large (h := 721) (D := 1599) (k := 41574) (q := 1599)
    (by unfold Fit; decide) ok1599 ok3198 ok4797 ok41574
    (cover_merge (cover_merge (cover_merge (cover_merge (cover_merge (leap_ok testr130154496_0)
    (leap_ok testr130154496_1)) (cover_merge (leap_ok testr130154496_2) (leap_ok
    testr130154496_3))) (cover_merge (cover_merge (leap_ok testr130154496_4) (leap_ok
    testr130154496_5)) (cover_merge (leap_ok testr130154496_6) (leap_ok testr130154496_7))))
    (cover_merge (cover_merge (cover_merge (leap_ok testr130154496_8) (leap_ok testr130154496_9))
    (cover_merge (leap_ok testr130154496_10) (leap_ok testr130154496_11))) (cover_merge
    (cover_merge (leap_ok testr130154496_12) (leap_ok testr130154496_13)) (cover_merge (leap_ok
    testr130154496_14) (cover_merge (leap_ok testr130154496_15) (leap_ok testr130154496_16))))))
    (cover_merge (cover_merge (cover_merge (cover_merge (leap_ok testr130154496_17) (leap_ok
    testr130154496_18)) (cover_merge (leap_ok testr130154496_19) (leap_ok testr130154496_20)))
    (cover_merge (cover_merge (leap_ok testr130154496_21) (leap_ok testr130154496_22)) (cover_merge
    (leap_ok testr130154496_23) (leap_ok testr130154496_24)))) (cover_merge (cover_merge
    (cover_merge (leap_ok testr130154496_25) (leap_ok testr130154496_26)) (cover_merge (leap_ok
    testr130154496_27) (leap_ok testr130154496_28))) (cover_merge (cover_merge (leap_ok
    testr130154496_29) (leap_ok testr130154496_30)) (cover_merge (leap_ok testr130154496_31)
    (cover_merge (leap_ok testr130154496_32) (leap_ok testr130154496_33)))))))

set_option maxRecDepth 32768 in
private theorem testr260308992_0 :
    leap (m1599*m3198*m4797*m41574) 1020 265816992 reject 10800 260308992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_1 :
    leap (m1599*m3198*m4797*m41574) 1020 271324992 reject 10800 265816992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_2 :
    leap (m1599*m3198*m4797*m41574) 1020 276832992 reject 10800 271324992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_3 :
    leap (m1599*m3198*m4797*m41574) 1020 282340992 reject 10800 276832992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_4 :
    leap (m1599*m3198*m4797*m41574) 1020 287848992 reject 10800 282340992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_5 :
    leap (m1599*m3198*m4797*m41574) 1020 293356992 reject 10800 287848992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_6 :
    leap (m1599*m3198*m4797*m41574) 1020 298864992 reject 10800 293356992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_7 :
    leap (m1599*m3198*m4797*m41574) 1020 304372992 reject 10800 298864992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_8 :
    leap (m1599*m3198*m4797*m41574) 1020 309880992 reject 10800 304372992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_9 :
    leap (m1599*m3198*m4797*m41574) 1020 315388992 reject 10800 309880992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_10 :
    leap (m1599*m3198*m4797*m41574) 1020 320896992 reject 10800 315388992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_11 :
    leap (m1599*m3198*m4797*m41574) 1020 326404992 reject 10800 320896992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_12 :
    leap (m1599*m3198*m4797*m41574) 1020 331912992 reject 10800 326404992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_13 :
    leap (m1599*m3198*m4797*m41574) 1020 337420992 reject 10800 331912992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_14 :
    leap (m1599*m3198*m4797*m41574) 1020 342928992 reject 10800 337420992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_15 :
    leap (m1599*m3198*m4797*m41574) 1020 348436992 reject 10800 342928992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_16 :
    leap (m1599*m3198*m4797*m41574) 1020 353944992 reject 10800 348436992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_17 :
    leap (m1599*m3198*m4797*m41574) 1020 359452992 reject 10800 353944992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_18 :
    leap (m1599*m3198*m4797*m41574) 1020 364960992 reject 10800 359452992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_19 :
    leap (m1599*m3198*m4797*m41574) 1020 370468992 reject 10800 364960992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_20 :
    leap (m1599*m3198*m4797*m41574) 1020 375976992 reject 10800 370468992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_21 :
    leap (m1599*m3198*m4797*m41574) 1020 381484992 reject 10800 375976992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_22 :
    leap (m1599*m3198*m4797*m41574) 1020 386992992 reject 10800 381484992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_23 :
    leap (m1599*m3198*m4797*m41574) 1020 392500992 reject 10800 386992992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_24 :
    leap (m1599*m3198*m4797*m41574) 1020 398008992 reject 10800 392500992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_25 :
    leap (m1599*m3198*m4797*m41574) 1020 403516992 reject 10800 398008992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_26 :
    leap (m1599*m3198*m4797*m41574) 1020 409024992 reject 10800 403516992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_27 :
    leap (m1599*m3198*m4797*m41574) 1020 414532992 reject 10800 409024992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_28 :
    leap (m1599*m3198*m4797*m41574) 1020 420040992 reject 10800 414532992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_29 :
    leap (m1599*m3198*m4797*m41574) 1020 425548992 reject 10800 420040992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_30 :
    leap (m1599*m3198*m4797*m41574) 1020 431056992 reject 10800 425548992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_31 :
    leap (m1599*m3198*m4797*m41574) 1020 436564992 reject 10800 431056992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_32 :
    leap (m1599*m3198*m4797*m41574) 1020 442072992 reject 10800 436564992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_33 :
    leap (m1599*m3198*m4797*m41574) 1020 447580992 reject 10800 442072992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_34 :
    leap (m1599*m3198*m4797*m41574) 1020 453088992 reject 10800 447580992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_35 :
    leap (m1599*m3198*m4797*m41574) 1020 458596992 reject 10800 453088992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_36 :
    leap (m1599*m3198*m4797*m41574) 1020 464104992 reject 10800 458596992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_37 :
    leap (m1599*m3198*m4797*m41574) 1020 469612992 reject 10800 464104992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_38 :
    leap (m1599*m3198*m4797*m41574) 1020 475120992 reject 10800 469612992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_39 :
    leap (m1599*m3198*m4797*m41574) 1020 480628992 reject 10800 475120992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_40 :
    leap (m1599*m3198*m4797*m41574) 1020 486136992 reject 10800 480628992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_41 :
    leap (m1599*m3198*m4797*m41574) 1020 491644992 reject 10800 486136992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_42 :
    leap (m1599*m3198*m4797*m41574) 1020 497152992 reject 10800 491644992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_43 :
    leap (m1599*m3198*m4797*m41574) 1020 502660992 reject 10800 497152992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_44 :
    leap (m1599*m3198*m4797*m41574) 1020 508168992 reject 10800 502660992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_45 :
    leap (m1599*m3198*m4797*m41574) 1020 513676992 reject 10800 508168992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_46 :
    leap (m1599*m3198*m4797*m41574) 1020 519184992 reject 10800 513676992 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr260308992_47 :
    leap (m1599*m3198*m4797*m41574) 1020 520617984 reject 10800 519184992 = true := by decide +kernel

private theorem r260308992 : Large 260308992 520617984 :=
  large (h := 1020) (D := 1599) (k := 41574) (q := 1599)
    (by unfold Fit; decide) ok1599 ok3198 ok4797 ok41574
    (cover_merge (cover_merge (cover_merge (cover_merge (cover_merge (leap_ok testr260308992_0)
    (cover_merge (leap_ok testr260308992_1) (leap_ok testr260308992_2))) (cover_merge (leap_ok
    testr260308992_3) (cover_merge (leap_ok testr260308992_4) (leap_ok testr260308992_5))))
    (cover_merge (cover_merge (leap_ok testr260308992_6) (cover_merge (leap_ok testr260308992_7)
    (leap_ok testr260308992_8))) (cover_merge (leap_ok testr260308992_9) (cover_merge (leap_ok
    testr260308992_10) (leap_ok testr260308992_11))))) (cover_merge (cover_merge (cover_merge
    (leap_ok testr260308992_12) (cover_merge (leap_ok testr260308992_13) (leap_ok
    testr260308992_14))) (cover_merge (leap_ok testr260308992_15) (cover_merge (leap_ok
    testr260308992_16) (leap_ok testr260308992_17)))) (cover_merge (cover_merge (leap_ok
    testr260308992_18) (cover_merge (leap_ok testr260308992_19) (leap_ok testr260308992_20)))
    (cover_merge (leap_ok testr260308992_21) (cover_merge (leap_ok testr260308992_22) (leap_ok
    testr260308992_23)))))) (cover_merge (cover_merge (cover_merge (cover_merge (leap_ok
    testr260308992_24) (cover_merge (leap_ok testr260308992_25) (leap_ok testr260308992_26)))
    (cover_merge (leap_ok testr260308992_27) (cover_merge (leap_ok testr260308992_28) (leap_ok
    testr260308992_29)))) (cover_merge (cover_merge (leap_ok testr260308992_30) (cover_merge
    (leap_ok testr260308992_31) (leap_ok testr260308992_32))) (cover_merge (leap_ok
    testr260308992_33) (cover_merge (leap_ok testr260308992_34) (leap_ok testr260308992_35)))))
    (cover_merge (cover_merge (cover_merge (leap_ok testr260308992_36) (cover_merge (leap_ok
    testr260308992_37) (leap_ok testr260308992_38))) (cover_merge (leap_ok testr260308992_39)
    (cover_merge (leap_ok testr260308992_40) (leap_ok testr260308992_41)))) (cover_merge
    (cover_merge (leap_ok testr260308992_42) (cover_merge (leap_ok testr260308992_43) (leap_ok
    testr260308992_44))) (cover_merge (leap_ok testr260308992_45) (cover_merge (leap_ok
    testr260308992_46) (leap_ok testr260308992_47)))))))

set_option maxRecDepth 32768 in
private theorem testr520617984_0 :
    leap (m1599*m3198*m4797*m41574) 1443 528410184 reject 10800 520617984 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr520617984_1 :
    leap (m1599*m3198*m4797*m41574) 1443 536202384 reject 10800 528410184 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr520617984_2 :
    leap (m1599*m3198*m4797*m41574) 1443 543994584 reject 10800 536202384 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr520617984_3 :
    leap (m1599*m3198*m4797*m41574) 1443 551786784 reject 10800 543994584 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr520617984_4 :
    leap (m1599*m3198*m4797*m41574) 1443 559578984 reject 10800 551786784 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr520617984_5 :
    leap (m1599*m3198*m4797*m41574) 1443 567371184 reject 10800 559578984 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr520617984_6 :
    leap (m1599*m3198*m4797*m41574) 1443 575163384 reject 10800 567371184 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr520617984_7 :
    leap (m1599*m3198*m4797*m41574) 1443 582955584 reject 10800 575163384 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr520617984_8 :
    leap (m1599*m3198*m4797*m41574) 1443 590747784 reject 10800 582955584 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr520617984_9 :
    leap (m1599*m3198*m4797*m41574) 1443 598539984 reject 10800 590747784 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr520617984_10 :
    leap (m1599*m3198*m4797*m41574) 1443 606332184 reject 10800 598539984 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr520617984_11 :
    leap (m1599*m3198*m4797*m41574) 1443 614124384 reject 10800 606332184 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr520617984_12 :
    leap (m1599*m3198*m4797*m41574) 1443 621916584 reject 10800 614124384 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr520617984_13 :
    leap (m1599*m3198*m4797*m41574) 1443 629708784 reject 10800 621916584 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr520617984_14 :
    leap (m1599*m3198*m4797*m41574) 1443 637500984 reject 10800 629708784 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem testr520617984_15 :
    leap (m1599*m3198*m4797*m41574) 1443 639200251 reject 10800 637500984 = true := by decide +kernel

private theorem r520617984 : Large 520617984 639200251 :=
  large (h := 1443) (D := 1599) (k := 41574) (q := 1599)
    (by unfold Fit; decide) ok1599 ok3198 ok4797 ok41574
    (cover_merge (cover_merge (cover_merge (cover_merge (leap_ok testr520617984_0) (leap_ok
    testr520617984_1)) (cover_merge (leap_ok testr520617984_2) (leap_ok testr520617984_3)))
    (cover_merge (cover_merge (leap_ok testr520617984_4) (leap_ok testr520617984_5)) (cover_merge
    (leap_ok testr520617984_6) (leap_ok testr520617984_7)))) (cover_merge (cover_merge (cover_merge
    (leap_ok testr520617984_8) (leap_ok testr520617984_9)) (cover_merge (leap_ok testr520617984_10)
    (leap_ok testr520617984_11))) (cover_merge (cover_merge (leap_ok testr520617984_12) (leap_ok
    testr520617984_13)) (cover_merge (leap_ok testr520617984_14) (leap_ok testr520617984_15)))))

private theorem small_all : Small 4 32 :=
  (small_merge (small_merge (small_merge (small_merge s4 (small_merge s5 s6)) (small_merge
    (small_merge s7 s8) (small_merge s9 s10))) (small_merge (small_merge s11 (small_merge s12 s13))
    (small_merge (small_merge s14 s15) (small_merge s16 s17)))) (small_merge (small_merge
    (small_merge s18 (small_merge s19 s20)) (small_merge (small_merge s21 s22) (small_merge s23
    s24))) (small_merge (small_merge s25 (small_merge s26 s27)) (small_merge (small_merge s28 s29)
    (small_merge s30 s31)))))

private theorem large_all : Large (lower 32) (upper 1599) :=
  (large_merge (large_merge (large_merge (large_merge r993 r1986) (large_merge r3972 (large_merge
    r7944 r15888))) (large_merge (large_merge r31776 r63552) (large_merge r127104 (large_merge
    r254208 r508416)))) (large_merge (large_merge (large_merge r1016832 r2033664) (large_merge
    r4067328 (large_merge r8134656 r16269312))) (large_merge (large_merge r32538624 r65077248)
    (large_merge r130154496 (large_merge r260308992 r520617984)))))

theorem exclude {j d x : Nat} (hd : 4 ≤ d) (hu : d < 1600) (hx : 2*d ≤ x)
    (ht : x ≤ 25*d) (hr : 2*j+x ≤ 500*d^2) (hj : d*(x-d) < j+d)
    (hv : ∀ a b c e : Nat, Multiple a d → Multiple b (2*d) → Multiple c (3*d) →
      Multiple e (x+d) → ∀ z : Nat, j < z → z ≤ j+d → z ∣ a*b*c*e)
    (he : 2*desc (j+x+d) d * desc (j+d) d =
      desc j d * desc (j+d) d + desc (j+x+d) d * desc (j+x) d) : False :=
  combine small_all large_all (j := j) (d := d) (x := x) ⟨hd,hu,hx,ht,hr,hj,hv,he⟩

end
end PascalRuns

namespace PascalRuns

open OMA.R_oeis_a062730_R2_H1_R2

private theorem lcm_of_multiple {a k : ℕ} (h : Multiple a k) :
    k.lcmUpto ∣ a := by
  unfold Nat.lcmUpto
  exact Finset.lcm_dvd fun i hi => h i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2

private theorem binom_of_multiple {n k a : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (h : Multiple a n) : n.choose k ∣ a := by
  refine (dvd_mul_left _ k).trans (strip_dvd hk hn ?_)
  exact fun z hl hu => h z (by omega) hu

private theorem strip_of_equality {j d x : ℕ} (hd : 4 ≤ d) (hx : 2*d ≤ x)
    (h : 2*(j+x+d).choose d * (j+d).choose d =
      j.choose d * (j+d).choose d + (j+x+d).choose d * (j+x).choose d)
    (a b c e : ℕ) (ha : Multiple a d) (hb : Multiple b (2*d)) (hc : Multiple c (3*d))
    (he : Multiple e (x+d)) (z : ℕ) (hl : j < z) (hu : z ≤ j+d) :
    z ∣ a*b*c*e := by
  have h₀ : z ∣ d.lcmUpto * (j+d).choose d := short_multiple (by omega) (by omega) hu
  have h₁ := transfer j d x hd hx h
  have h₂ : (x+d).choose (3*d) ∣ e := binom_of_multiple (by omega) (by omega) he
  have h₃ : (2*d).choose d ∣ b := binom_of_multiple (by omega) (by omega) hb
  suffices z ∣ a * (c*e*b) by rwa [show a*b*c*e = a * (c*e*b) by ring]
  exact h₀.trans (Nat.mul_dvd_mul (lcm_of_multiple ha) (h₁.trans
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul (lcm_of_multiple hc) h₂) h₃)))

private theorem desc_eq (n k : ℕ) : desc n k = k.factorial * n.choose k := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  induction k with
  | zero => rfl
  | succ k ih =>
    change (n-k) * desc n k = _
    rw [ih, Nat.descFactorial_succ]

private theorem desc_of_equality {j d x : ℕ}
    (h : 2*(j+x+d).choose d * (j+d).choose d =
      j.choose d * (j+d).choose d + (j+x+d).choose d * (j+x).choose d) :
    2*desc (j+x+d) d * desc (j+d) d =
      desc j d * desc (j+d) d + desc (j+x+d) d * desc (j+x) d := by
  simp only [desc_eq]
  calc
    _ = d.factorial^2 * (2*(j+x+d).choose d * (j+d).choose d) := by ring
    _ = _ := by rw [h]; ring

theorem finite_exclusion : H3 := by
  intro j d x hd hu _ hx ht hr hj _ he
  exact exclude hd hu hx ht hr hj (strip_of_equality hd hx he) (desc_of_equality he)

end PascalRuns

theorem OMA.solution : OMA.R_oeis_a062730_R2_H1_R2.H3 :=
  PascalRuns.finite_exclusion
