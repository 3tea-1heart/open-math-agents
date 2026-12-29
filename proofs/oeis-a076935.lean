import OMAStatements.S_oeis_a076935

open OMA.S_oeis_a076935

-- Bit i records the increase at i. Build the certificate by joining
-- repeated blocks of increments, with earlier bits at the low end.
private def D : ℕ :=
  let w2 := 0 + (1 <<< 1)
  let w3 := w2 + (w2 <<< 2)
  let w4 := 1 + (w3 <<< 1)
  let w5 := w2 + (w4 <<< 2)
  let w6 := w5 + (w4 <<< 7)
  let w7 := 1 + (w6 <<< 1)
  let w8 := w7 + (w3 <<< 13)
  let w9 := w8 + (w4 <<< 17)
  let w10 := w9 + (w7 <<< 22)
  let w11 := w2 + (w10 <<< 2)
  let w12 := w11 + (w5 <<< 37)
  let w13 := w7 + (w12 <<< 13)
  let w14 := w6 + (w13 <<< 12)
  let w15 := w14 + (w7 <<< 69)
  let w16 := w10 + (w15 <<< 35)
  let w17 := w13 + (w16 <<< 57)
  let w18 := w17 + (w10 <<< 174)
  let w19 := w16 + (w18 <<< 117)
  let w20 := w19 + (w11 <<< 326)
  let w21 := w16 + (w20 <<< 117)
  let w22 := w12 + (w21 <<< 44)
  let w23 := w22 + (w14 <<< 524)
  let w24 := w15 + (w18 <<< 82)
  let w25 := w24 + (w23 <<< 291)
  let w26 := w21 + (w25 <<< 480)
  let w27 := w16 + (w17 <<< 117)
  let w28 := w26 + (w27 <<< 1364)
  let w29 := w19 + (w23 <<< 326)
  let w30 := w29 + (w28 <<< 919)
  let w31 := w25 + (w30 <<< 884)
  let w32 := w19 + (w22 <<< 326)
  let w33 := w20 + (w31 <<< 363)
  let w34 := w30 + (w33 <<< 2574)
  let w35 := w32 + (w25 <<< 850)
  let w36 := w34 + (w35 <<< 6395)
  let w37 := w32 + (w31 <<< 850)
  let w38 := w37 + (w36 <<< 4308)
  let t0 := w5 + (1 <<< 7)
  let t1 := 1 + (t0 <<< 1)
  let t2 := w2 + (t1 <<< 2)
  let t3 := w7 + (t2 <<< 13)
  let t4 := w16 + (t3 <<< 117)
  let t5 := w16 + (t4 <<< 117)
  let t6 := w12 + (t5 <<< 44)
  let t7 := w24 + (t6 <<< 291)
  let t8 := w20 + (t7 <<< 363)
  let t9 := w28 + (t8 <<< 1655)
  let t10 := w36 + (t9 <<< 8129)
  let t11 := w30 + (t10 <<< 2574)
  let t12 := w26 + (t11 <<< 1364)
  let t13 := w38 + (t12 <<< 12437)
  let t14 := w33 + (t13 <<< 3821)
  let t15 := w28 + (t14 <<< 1655)
  let t16 := w38 + (t15 <<< 12437)
  let t17 := w34 + (t16 <<< 6395)
  let t18 := w34 + (t17 <<< 6395)
  let t19 := w26 + (t18 <<< 1364)
  let t20 := w35 + (t19 <<< 1734)
  let t21 := w27 + (t20 <<< 291)
  let t22 := w14 + (t21 <<< 69)
  let t23 := w11 + (t22 <<< 37)
  let t24 := w10 + (t23 <<< 35)
  let t25 := w7 + (t24 <<< 13)
  let t26 := w5 + (t25 <<< 7)
  let t27 := w3 + (t26 <<< 4)
  t27

private def bitv (T i : ℕ) : ℕ := (T >>> i) % 2

/-- Prefix sums: A T m = bits 1..m of T. -/
private def A (T : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => A T m + bitv T (m + 1)

/-- How much a pointer at s advances when the pointer it reads advances by b: bit s + 1 if b = 1. -/
private def u (T b s : ℕ) : ℕ := cond (Nat.beq b 1) (bitv T (s + 1)) 0

private lemma bitv_le (T i : ℕ) : bitv T i ≤ 1 := by unfold bitv; omega

private lemma u_le (T b s : ℕ) : u T b s ≤ 1 := by
  unfold u
  cases Nat.beq b 1
  · simp
  · exact bitv_le T (s + 1)

private lemma A_le (T m : ℕ) : A T m ≤ m := by
  induction m with
  | zero => simp [A]
  | succ m ih =>
    have := bitv_le T (m + 1)
    simp only [A]
    omega

private lemma adv (T s b : ℕ) (hb : b ≤ 1) : A T (s + b) = A T s + u T b s := by
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
  · rfl
  · simp [u, A]

-- Track the five successive arguments of the recurrence. The first
-- unverified term has index m+2.
private def run (T : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,s,_,_,_,_ => Nat.beq s 36670
  | f+1,m,s,t,v,w,z =>
    let b := bitv T (m+2)
    let c := u T b s
    let d := u T c t
    let e := u T d v
    Nat.beq (s+b+s+v+z) (m+2+t+w) &&
      run T f (m+1) (s+b) (t+c) (v+d) (w+e) (z+u T e w)

private lemma spec {T f m s t v w z : ℕ} (h : run T f m s t v w z = true)
    (p : A T (m+1) = s) (q : A T s = t) (r : A T t = v) (l : A T v = w) (j : A T w = z)
    (g : ∀ i, i < m+2 → a i = A T i) : a (m+f+1) = 36670 := by
  induction f generalizing m s t v w z with
  | zero =>
    simp only [run,Nat.beq_eq] at h
    rw [Nat.add_zero,g _ (by omega),p,h]
    rfl
  | succ f ih =>
    simp only [run,Bool.and_eq_true,Nat.beq_eq] at h
    rw [show m+(f+1)+1 = m+1+f+1 by omega]
    refine ih h.2 ?_ ?_ ?_ ?_ ?_ ?_
    · rw [A,p]
    · rw [adv T s _ (bitv_le _ _),q]
    · rw [adv T t _ (u_le _ _ _),r]
    · rw [adv T v _ (u_le _ _ _),l]
    · rw [adv T w _ (u_le _ _ _),j]
    intro i hi
    by_cases e : i < m+2
    · exact g _ e
    obtain rfl : i = m+2 := by omega
    have b1 := A_le T (m+1)
    have b2 := A_le T s
    have b3 := A_le T t
    have b4 := A_le T v
    rw [a,A]
    simp (disch := omega) only [show m+1+1=m+2 by rfl,g,Int.toNat_natCast,p,q,r,l,j,dif_pos]
    omega

set_option maxHeartbeats 20000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a076935.main) := by
  intro h
  have endval : a 61371 = 36670 := by
    have cert : run D 61370 0 1 1 1 1 1 = true := by decide +kernel
    have one : A D 1 = 1 := by decide +kernel
    refine spec cert one one one one one ?_
    intro i hi
    interval_cases i
    · simp [a,A]
    · simp [a,one]
  let f (x : ℝ) := 1-2*x+x^2-x^3+x^4-x^5
  have hc : ContinuousOn f (Set.Icc 0 (5974971/10^7)) := by unfold f; fun_prop
  obtain ⟨c,⟨_,u⟩,e⟩ := intermediate_value_Icc' (by norm_num) hc
    (show (0:ℝ) ∈ Set.Icc (f (5974971/10^7)) (f 0) by norm_num [Set.mem_Icc,f])
  have z := h c e 61371 (by decide)
  have b : ⌊c*((61371:ℕ):ℝ)⌋ < 36669 := by
    rw [Int.floor_lt]
    push_cast
    linarith
  omega
