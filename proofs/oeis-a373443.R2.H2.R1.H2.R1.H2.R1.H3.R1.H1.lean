import OMAReductions.R_oeis_a373443_R2_H2_R1_H2_R1_H2_R1_H3_R1

/-!
Finite rectangle cover for oeis-a373443.R2.H2.R1.H2.R1.H2.R1.H3.R1.H1.

We partition [300, 330] x [31.936, 64] (scaled by S = 10000 in x and 1000 in u)
into 832 axis-aligned rectangles, each covered by a small list of witnesses
(b, h, v, q, m) with total size 1617 witnesses and at most 10 per leaf.
Every leaf inequality and residue-class cover modulo 2^v is checked in exact
Nat arithmetic by the Lean kernel via decide +kernel.
-/

namespace OMA.P_oeis_a373443_H1

private structure Wit where
  b : Nat
  h : Nat
  v : Nat
  q : Nat
  m : Nat

private inductive CTree where
  | L1 (b h v q m : Nat)
  | L (ws : List Wit)
  | X (xm : Nat) (lo hi : CTree)
  | U (um : Nat) (lo hi : CTree)

open CTree

private def S : Nat := 10000

private def cnum (m : Nat) : Nat :=
  if m == 3 then 8189 else if m == 5 then 12283 else 49129

private def invB2 (b : Nat) : Nat :=
  match b with
  | 1 => 1
  | 3 => 57
  | 5 => 41
  | 7 => 81
  | 9 => 49
  | 11 => 73
  | 13 => 25
  | 15 => 33
  | _ => 0

private lemma invB2_mul {b : Nat} (hb : b ≤ 15) (ho : b % 2 = 1) :
    (b ^ 2 * invB2 b) % 128 = 1 := by
  have h : b = 1 ∨ b = 3 ∨ b = 5 ∨ b = 7 ∨ b = 9 ∨ b = 11 ∨ b = 13 ∨ b = 15 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def full512 : Nat := (1 <<< 512) - 1

private def tileOr (step n pat : Nat) : Nat :=
  Nat.rec 0 (fun r acc => acc ||| (pat <<< (r * step))) n

private lemma tileOr_testBit {step n pat i : Nat} (_hstep : 0 < step)
    (hpat : ∀ k, pat.testBit k = true → k < step)
    (hi : i < n * step)
    (hbit : (tileOr step n pat).testBit i = true) :
    pat.testBit (i % step) = true := by
  induction n with
  | zero => simp at hi
  | succ n ih =>
    change (tileOr step n pat ||| (pat <<< (n * step))).testBit i = true at hbit
    rw [Nat.testBit_or, Bool.or_eq_true] at hbit
    rcases hbit with h1 | h2
    · by_cases hlt : i < n * step
      · exact ih hlt h1
      · exfalso
        have : ∀ m, i ≥ m * step → (tileOr step m pat).testBit i = false := by
          intro m
          induction m with
          | zero => intro _; simp [tileOr]
          | succ m ihm =>
            intro hge
            change (tileOr step m pat ||| (pat <<< (m * step))).testBit i = false
            rw [Nat.testBit_or, ihm (by
              have : m * step ≤ (m + 1) * step := Nat.mul_le_mul_right step (Nat.le_succ m)
              omega)]
            rw [Nat.testBit_shiftLeft]
            have hge' : i ≥ m * step := by
              have : m * step ≤ (m + 1) * step := Nat.mul_le_mul_right step (Nat.le_succ m)
              omega
            simp only [decide_eq_true hge', Bool.true_and]
            apply Bool.eq_false_iff.mpr
            intro ht
            have hlt' := hpat (i - m * step) ht
            have : (m + 1) * step = m * step + step := by ring
            omega
        have := this n (by omega)
        simp [this] at h1
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hge, hpb⟩ := h2
      have hk := hpat (i - n * step) hpb
      have hmul : (n + 1) * step = n * step + step := by ring
      have heq : i = n * step + (i - n * step) := by omega
      rw [heq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hk]
      exact hpb

private def rowTile (v s0 : Nat) : Nat :=
  let step := 2 ^ (v - 3)
  tileOr step (16 / step) (1 <<< s0)

private def witMask (b h v : Nat) : Nat :=
  if v == 0 then full512
  else if b % 2 != 1 || h % 2 != 1 then 0
  else if v ≤ 3 then full512
  else
    let mod := 2 ^ v
    let jstep := 2 ^ (v - 2)
    let ib := invB2 b
    let base := Nat.rec 0 (fun j acc =>
      let s0 := (((b * (2 * j) + h) ^ 2 * ib) % mod) / 8
      acc ||| (rowTile v s0 <<< (j * 16))) jstep
    tileOr (jstep * 16) (32 / jstep) base

private lemma full512_testBit {i : Nat} (hi : i < 512) : full512.testBit i = true := by
  unfold full512
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi

private lemma rowTile_testBit {v s0 s : Nat} (hv4 : 4 ≤ v) (hv7 : v ≤ 7)
    (hs0 : s0 < 2 ^ (v - 3)) (hs : s < 16)
    (hbit : (rowTile v s0).testBit s = true) :
    s % 2 ^ (v - 3) = s0 := by
  have hstep_pos : 0 < 2 ^ (v - 3) := by positivity
  have hdiv : (16 / 2 ^ (v - 3)) * 2 ^ (v - 3) = 16 := by
    interval_cases v <;> decide
  have hpat : ∀ k, (1 <<< s0).testBit k = true → k < 2 ^ (v - 3) := by
    intro k hk
    rw [Nat.testBit_shiftLeft] at hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    have : k - s0 = 0 := by
      have h1 : (1 : Nat).testBit (k - s0) = true := hk.2
      by_contra hne
      have : (1 : Nat).testBit (k - s0) = false := by
        cases h : k - s0 with
        | zero => contradiction
        | succ m =>
          rw [Nat.testBit_succ]
          simp
      simp [this] at h1
    omega
  have h := tileOr_testBit hstep_pos hpat (by omega : s < (16 / 2 ^ (v - 3)) * 2 ^ (v - 3)) hbit
  rw [Nat.testBit_shiftLeft] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : s % 2 ^ (v - 3) - s0 = 0 := by
    by_contra hne
    have : (1 : Nat).testBit (s % 2 ^ (v - 3) - s0) = false := by
      cases hh : s % 2 ^ (v - 3) - s0 with
      | zero => contradiction
      | succ m => rw [Nat.testBit_succ]; simp
    have h2 := h.2
    simp [this] at h2
  omega

private lemma rowTile_lt {v s0 k : Nat} (hv4 : 4 ≤ v) (hv7 : v ≤ 7)
    (hs0 : s0 < 2 ^ (v - 3)) (hbit : (rowTile v s0).testBit k = true) :
    k < 16 := by
  unfold rowTile at hbit
  have hbound : ∀ m, (tileOr (2 ^ (v - 3)) m (1 <<< s0)).testBit k = true → k < m * 2 ^ (v - 3) := by
    intro m
    induction m with
    | zero => simp [tileOr]
    | succ m ih =>
      intro hb
      change (tileOr (2 ^ (v - 3)) m (1 <<< s0) ||| ((1 <<< s0) <<< (m * 2 ^ (v - 3)))).testBit k = true at hb
      rw [Nat.testBit_or, Bool.or_eq_true] at hb
      rcases hb with h1 | h2
      · have := ih h1
        have : m * 2 ^ (v - 3) ≤ (m + 1) * 2 ^ (v - 3) := Nat.mul_le_mul_right _ (Nat.le_succ m)
        omega
      · rw [Nat.testBit_shiftLeft] at h2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        rw [Nat.testBit_shiftLeft] at h2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        have h1 : k - m * 2 ^ (v - 3) - s0 = 0 := by
          by_contra hne
          have : (1 : Nat).testBit (k - m * 2 ^ (v - 3) - s0) = false := by
            cases hh : k - m * 2 ^ (v - 3) - s0 with
            | zero => contradiction
            | succ r => rw [Nat.testBit_succ]; simp
          have h2' := h2.2.2
          simp [this] at h2'
        have hmul : (m + 1) * 2 ^ (v - 3) = m * 2 ^ (v - 3) + 2 ^ (v - 3) := by ring
        omega
  have := hbound (16 / 2 ^ (v - 3)) hbit
  have hdiv : (16 / 2 ^ (v - 3)) * 2 ^ (v - 3) = 16 := by interval_cases v <;> decide
  omega

private lemma sq_odd_mod8 {x : Nat} (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  have : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rw [Nat.pow_mod]
  rcases this with h | h | h | h <;> rw [h]

private lemma witMask_sound {b h v k r : Nat}
    (hb : b ≤ 15) (hv : v ≤ 7) (_hk : k < 128) (he : k % 2 = 0)
    (hr : r < 128) (h8 : r % 8 = 1)
    (hbit : (witMask b h v).testBit (((k / 2) % 32) * 16 + r / 8) = true) :
    (b * k + h) ^ 2 ≡ b ^ 2 * r [MOD 2 ^ v] := by
  unfold witMask at hbit
  by_cases hv0 : v = 0
  · subst hv0
    change (b * k + h) ^ 2 % 1 = (b ^ 2 * r) % 1
    rw [Nat.mod_one, Nat.mod_one]
  have hv0b : (v == 0) = false := beq_eq_false_iff_ne.mpr hv0
  rw [if_neg (by rw [hv0b]; decide)] at hbit
  by_cases hodd : b % 2 = 1 ∧ h % 2 = 1
  · obtain ⟨hbo, hho⟩ := hodd
    have hcond : (b % 2 != 1 || h % 2 != 1) = false := by
      simp [hbo, hho]
    rw [if_neg (by rw [hcond]; decide)] at hbit
    by_cases hv3 : v ≤ 3
    · have hdv : 2 ^ v ∣ 8 := by
        interval_cases v <;> decide
      have h1 : (b * k + h) ^ 2 % 8 = 1 := by
        apply sq_odd_mod8
        rw [Nat.add_mod, Nat.mul_mod, hbo, show k % 2 = 0 from he, hho]
      have h2 : (b ^ 2 * r) % 8 = 1 := by
        rw [Nat.mul_mod, sq_odd_mod8 hbo, h8]
      have hm8 : (b * k + h) ^ 2 ≡ b ^ 2 * r [MOD 8] := by
        change (b * k + h) ^ 2 % 8 = (b ^ 2 * r) % 8
        omega
      exact hm8.of_dvd hdv
    · have hv4 : 4 ≤ v := by omega
      simp only [hv3, ↓reduceIte] at hbit
      set j := (k / 2) % 32
      set s := r / 8
      have hj32 : j < 32 := Nat.mod_lt _ (by decide)
      have hs16 : s < 16 := by omega
      have hdiv_j : (32 / 2 ^ (v - 2)) * (2 ^ (v - 2) * 16) = 512 := by
        interval_cases v <;> decide
      have hbase_bound : ∀ m idx,
          (Nat.rec (motive := fun _ => Nat) 0 (fun j0 acc =>
            acc ||| (rowTile v ((((b * (2 * j0) + h) ^ 2 * invB2 b) % 2 ^ v) / 8) <<< (j0 * 16))) m).testBit idx = true →
          idx < m * 16 := by
        intro m
        induction m with
        | zero => intro idx hb'; simp at hb'
        | succ m ih =>
          intro idx hb'
          change (Nat.rec (motive := fun _ => Nat) 0 (fun j0 acc =>
            acc ||| (rowTile v ((((b * (2 * j0) + h) ^ 2 * invB2 b) % 2 ^ v) / 8) <<< (j0 * 16))) m |||
            (rowTile v ((((b * (2 * m) + h) ^ 2 * invB2 b) % 2 ^ v) / 8) <<< (m * 16))).testBit idx = true at hb'
          rw [Nat.testBit_or, Bool.or_eq_true] at hb'
          rcases hb' with h1 | h2
          · have := ih idx h1; omega
          · rw [Nat.testBit_shiftLeft] at h2
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
            have hs0lt : (((b * (2 * m) + h) ^ 2 * invB2 b) % 2 ^ v) / 8 < 2 ^ (v - 3) := by
              have hmlt := Nat.mod_lt ((b * (2 * m) + h) ^ 2 * invB2 b) (show 0 < 2 ^ v by positivity)
              have heq8 : 2 ^ v = 2 ^ (v - 3) * 8 := by interval_cases v <;> decide
              omega
            have := rowTile_lt hv4 hv hs0lt h2.2
            omega
      have ht := tileOr_testBit (show 0 < 2 ^ (v - 2) * 16 by positivity)
        (fun idx hidx => hbase_bound (2 ^ (v - 2)) idx hidx)
        (by omega : j * 16 + s < (32 / 2 ^ (v - 2)) * (2 ^ (v - 2) * 16)) hbit
      have hmod_idx : (j * 16 + s) % (2 ^ (v - 2) * 16) = (j % 2 ^ (v - 2)) * 16 + s := by
        have h1 : j * 16 = (j / 2 ^ (v - 2)) * (2 ^ (v - 2) * 16) + (j % 2 ^ (v - 2)) * 16 := by
          have := Nat.div_add_mod j (2 ^ (v - 2))
          nlinarith
        have hlt : (j % 2 ^ (v - 2)) * 16 + s < 2 ^ (v - 2) * 16 := by
          have := Nat.mod_lt j (show 0 < 2 ^ (v - 2) by positivity)
          nlinarith
        rw [h1, add_assoc, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hlt]
      rw [hmod_idx] at ht
      have hex : ∀ m,
          (Nat.rec (motive := fun _ => Nat) 0 (fun j0 acc =>
            acc ||| (rowTile v ((((b * (2 * j0) + h) ^ 2 * invB2 b) % 2 ^ v) / 8) <<< (j0 * 16))) m).testBit
            ((j % 2 ^ (v - 2)) * 16 + s) = true →
          ∃ j0 < m, j0 = j % 2 ^ (v - 2) ∧
            (rowTile v ((((b * (2 * j0) + h) ^ 2 * invB2 b) % 2 ^ v) / 8)).testBit s = true := by
        intro m
        induction m with
        | zero => intro hb'; simp at hb'
        | succ m ih =>
          intro hb'
          change (Nat.rec (motive := fun _ => Nat) 0 (fun j0 acc =>
            acc ||| (rowTile v ((((b * (2 * j0) + h) ^ 2 * invB2 b) % 2 ^ v) / 8) <<< (j0 * 16))) m |||
            (rowTile v ((((b * (2 * m) + h) ^ 2 * invB2 b) % 2 ^ v) / 8) <<< (m * 16))).testBit
            ((j % 2 ^ (v - 2)) * 16 + s) = true at hb'
          rw [Nat.testBit_or, Bool.or_eq_true] at hb'
          rcases hb' with h1 | h2
          · obtain ⟨j0, hj0, heq, hrt⟩ := ih h1
            exact ⟨j0, Nat.lt_succ_of_lt hj0, heq, hrt⟩
          · rw [Nat.testBit_shiftLeft] at h2
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
            have hs0lt : (((b * (2 * m) + h) ^ 2 * invB2 b) % 2 ^ v) / 8 < 2 ^ (v - 3) := by
              have hmlt := Nat.mod_lt ((b * (2 * m) + h) ^ 2 * invB2 b) (show 0 < 2 ^ v by positivity)
              have heq8 : 2 ^ v = 2 ^ (v - 3) * 8 := by interval_cases v <;> decide
              omega
            have hlt16 := rowTile_lt hv4 hv hs0lt h2.2
            have hmeq : m = j % 2 ^ (v - 2) := by omega
            have hseq : (j % 2 ^ (v - 2)) * 16 + s - m * 16 = s := by omega
            rw [hseq] at h2
            exact ⟨m, Nat.lt_succ_self m, hmeq, h2.2⟩
      obtain ⟨j0, _, hj0eq, hrt⟩ := hex (2 ^ (v - 2)) ht
      have hs0lt : (((b * (2 * j0) + h) ^ 2 * invB2 b) % 2 ^ v) / 8 < 2 ^ (v - 3) := by
        have hmlt := Nat.mod_lt ((b * (2 * j0) + h) ^ 2 * invB2 b) (show 0 < 2 ^ v by positivity)
        have heq8 : 2 ^ v = 2 ^ (v - 3) * 8 := by interval_cases v <;> decide
        omega
      have hsmod := rowTile_testBit hv4 hv hs0lt hs16 hrt
      have hdv128 : 2 ^ v ∣ 128 := by interval_cases v <;> decide
      have hdv8 : 8 ∣ 2 ^ v := by interval_cases v <;> decide
      have hinv_v : b ^ 2 * invB2 b ≡ 1 [MOD 2 ^ v] := by
        have h128 : b ^ 2 * invB2 b ≡ 1 [MOD 128] := by
          change (b ^ 2 * invB2 b) % 128 = 1 % 128
          simpa using invB2_mul hb hbo
        exact h128.of_dvd hdv128
      -- Relate k and 2*j0: 2*j0 ≡ k [MOD 2^(v-1)]
      have h2j_mod : 2 * j0 ≡ k [MOD 2 ^ (v - 1)] := by
        have hkj : k = 2 * (k / 2) := by omega
        have hpow_dvd : 2 ^ (v - 2) ∣ 32 := by interval_cases v <;> decide
        have hj_eq : j0 = (k / 2) % 2 ^ (v - 2) := by
          rw [hj0eq]
          exact Nat.mod_mod_of_dvd (k / 2) hpow_dvd
        have hmodj : j0 ≡ k / 2 [MOD 2 ^ (v - 2)] := by
          rw [hj_eq]; exact Nat.mod_modEq _ _
        have h2pow : 2 * 2 ^ (v - 2) = 2 ^ (v - 1) := by interval_cases v <;> decide
        rw [hkj]
        change 2 * j0 % 2 ^ (v - 1) = 2 * (k / 2) % 2 ^ (v - 1)
        rw [← h2pow, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
        exact congrArg (2 * ·) hmodj
      -- (b*(2*j0)+h)^2 ≡ (b*k+h)^2 [MOD 2^v]
      have hsq_eq : (b * (2 * j0) + h) ^ 2 ≡ (b * k + h) ^ 2 [MOD 2 ^ v] := by
        obtain ⟨q1, hq1⟩ := (Nat.modEq_iff_dvd.mp h2j_mod)
        have hdiff : ((b * k + h) ^ 2 : Int) - ((b * (2 * j0) + h) ^ 2 : Int) =
            b * ((k : Int) - (2 * j0 : Int)) * (b * ((k : Int) + (2 * j0 : Int)) + 2 * h) := by ring
        apply Nat.modEq_iff_dvd.mpr
        push_cast
        rw [hdiff]
        have hdvd_k : (2 ^ (v - 1) : Int) ∣ (k : Int) - (2 * j0 : Int) := ⟨q1, hq1⟩
        have heven_fac : (2 : Int) ∣ (b : Int) * ((k : Int) + (2 * j0 : Int)) + 2 * (h : Int) := by
          have hk2 : (2 : Int) ∣ (k : Int) := ⟨(k / 2 : Nat), by omega⟩
          have hj2 : (2 : Int) ∣ 2 * (j0 : Int) := dvd_mul_right 2 _
          exact dvd_add (dvd_mul_of_dvd_right (dvd_add hk2 hj2) _) (dvd_mul_right 2 _)
        have hmul_dvd : (2 ^ (v - 1) : Int) * 2 ∣
            ((k : Int) - (2 * j0 : Int)) * (b * ((k : Int) + (2 * j0 : Int)) + 2 * h) :=
          mul_dvd_mul hdvd_k heven_fac
        have h2pow : (2 ^ (v - 1) : Int) * 2 = (2 ^ v : Int) := by
          norm_cast; interval_cases v <;> decide
        rw [h2pow] at hmul_dvd
        simpa [mul_assoc] using dvd_mul_of_dvd_right hmul_dvd (b : Int)
      -- Relate r and ((b*(2*j0)+h)^2 * invB2 b) % 2^v
      set u0 := ((b * (2 * j0) + h) ^ 2 * invB2 b) % 2 ^ v
      have hu0_8 : u0 % 8 = 1 := by
        have h1 : (b * (2 * j0) + h) ^ 2 % 8 = 1 := by
          apply sq_odd_mod8
          rw [Nat.add_mod, Nat.mul_mod, hbo, show (2 * j0) % 2 = 0 by omega, hho]
        have h2 : (b ^ 2 * invB2 b) % 8 = 1 := by
          have h128 : (b ^ 2 * invB2 b) % 128 = 1 := invB2_mul hb hbo
          omega
        have h3 : invB2 b % 8 = 1 := by
          rw [Nat.mul_mod, sq_odd_mod8 hbo, one_mul, Nat.mod_mod] at h2
          exact h2
        rw [show u0 = ((b * (2 * j0) + h) ^ 2 * invB2 b) % 2 ^ v from rfl,
          Nat.mod_mod_of_dvd _ hdv8, Nat.mul_mod, h1, h3]
      have hr_mod : r ≡ u0 [MOD 2 ^ v] := by
        have heq8 : 2 ^ v = 8 * 2 ^ (v - 3) := by interval_cases v <;> decide
        have hr_eq : r = 8 * s + 1 := by omega
        have hu_eq : u0 = 8 * (u0 / 8) + 1 := by omega
        rw [hr_eq, hu_eq]
        change (8 * s + 1) % 2 ^ v = (8 * (u0 / 8) + 1) % 2 ^ v
        have hmod_s : s % 2 ^ (v - 3) = (u0 / 8) % 2 ^ (v - 3) := by
          rw [hsmod]
          have hmlt := Nat.mod_lt ((b * (2 * j0) + h) ^ 2 * invB2 b) (show 0 < 2 ^ v by positivity)
          have hlt_s0 : u0 / 8 < 2 ^ (v - 3) := by omega
          exact (Nat.mod_eq_of_lt hlt_s0).symm
        obtain ⟨d, hd⟩ : (2 ^ (v - 3) : Int) ∣ (s : Int) - (u0 / 8 : Int) := by
          have hmeq : u0 / 8 ≡ s [MOD 2 ^ (v - 3)] := hmod_s.symm
          exact Nat.modEq_iff_dvd.mp hmeq
        have hd8 : (2 ^ v : Int) ∣ ((8 * s + 1 : Nat) : Int) - ((8 * (u0 / 8) + 1 : Nat) : Int) := by
          refine ⟨d, ?_⟩
          push_cast
          have h2z : (2 ^ v : Int) = 8 * (2 ^ (v - 3) : Int) := by norm_cast
          rw [h2z]
          linarith
        exact (Nat.modEq_iff_dvd.mpr hd8).symm
      -- Combine: b^2 * r ≡ b^2 * u0 ≡ (b*(2*j0)+h)^2 * (b^2 * invB2 b) ≡ (b*(2*j0)+h)^2 ≡ (b*k+h)^2 [MOD 2^v]
      calc (b * k + h) ^ 2 ≡ (b * (2 * j0) + h) ^ 2 [MOD 2 ^ v] := hsq_eq.symm
        _ = (b * (2 * j0) + h) ^ 2 * 1 := by rw [mul_one]
        _ ≡ (b * (2 * j0) + h) ^ 2 * (b ^ 2 * invB2 b) [MOD 2 ^ v] := hinv_v.symm.mul_left _
        _ = b ^ 2 * ((b * (2 * j0) + h) ^ 2 * invB2 b) := by ring
        _ ≡ b ^ 2 * u0 [MOD 2 ^ v] := (Nat.mod_modEq _ _).symm.mul_left _
        _ ≡ b ^ 2 * r [MOD 2 ^ v] := hr_mod.symm.mul_left _
  · have hcond : (b % 2 != 1 || h % 2 != 1) = true := by
      rcases not_and_or.mp hodd with h1 | h2
      · have : b % 2 = 0 := by omega
        simp [this]
      · have : h % 2 = 0 := by omega
        simp [this]
    rw [if_pos hcond] at hbit
    have : (0 : Nat).testBit (k / 2 % 32 * 16 + r / 8) = false := by simp
    rw [this] at hbit
    exact absurd hbit (by decide)

private def checkWit (xlo xhi ulo uhi : Nat) (w : Wit) : Bool :=
  let b := w.b; let h := w.h; let v := w.v; let q := w.q; let m := w.m
  if !(0 < b && b ≤ 15 && h ≤ 6400 && Nat.gcd b h == 1 && v ≤ 7 && q ≤ 11 &&
       (m == 3 || m == 5 || m == 15)) then false
  else
    let bxlo := b * xlo
    let bxhi := b * xhi
    let sh := S * h
    let (ok, dlo, dhi) :=
      if bxlo > sh then (true, bxlo - sh, bxhi - sh)
      else if bxhi < sh then (true, sh - bxhi, sh - bxlo)
      else (false, 0, 0)
    if !ok || dlo == 0 || dhi > 95 * b * S then false
    else
      let g := Nat.gcd h 15 * 2 ^ v
      let sg := S * g
      let den := 1000000 * sg
      let zlo := 999266 * 2 * b * dlo
      let zhi := 1000734 * 2 * b * dhi
      let cn := cnum m
      let t := 2 ^ q
      let cap := if uhi ≤ 47680 then 60 else 96
      cap * 1024 * zhi ≤ cn * t * den &&
      4 * m * t * zhi * 1000 < ulo * den &&
      uhi * uhi * 1024 * sg * sg * 1000000 ≤ 8 * m * (t * zlo) * (t * zlo) * cn

private def checkMask (ws : List Wit) : Bool :=
  ws.foldl (fun acc w => acc ||| witMask w.b w.h w.v) 0 == full512

private def checkLeaf (xlo xhi ulo uhi : Nat) (ws : List Wit) : Bool :=
  ws.all (checkWit xlo xhi ulo uhi) && checkMask ws

private def checkTree (xlo xhi ulo uhi : Nat) : CTree → Bool
  | L1 b h v q m => checkWit xlo xhi ulo uhi ⟨b, h, v, q, m⟩ && witMask b h v == full512
  | L ws => checkLeaf xlo xhi ulo uhi ws
  | X xm lo hi => (xlo < xm && xm < xhi) && checkTree xlo xm ulo uhi lo && checkTree xm xhi ulo uhi hi
  | U um lo hi => (ulo < um && um < uhi) && checkTree xlo xhi ulo um lo && checkTree xlo xhi um uhi hi

private lemma cnum_eq {m : Nat} (hm : m = 3 ∨ m = 5 ∨ m = 15) :
    let c : Nat := if m = 3 then 8 else if m = 5 then 12 else 48
    ((c : Real) - ((c / 2 - 1 : Nat) : Real) / 1024) = (cnum m : Real) / 1024 := by
  rcases hm with rfl | rfl | rfl <;> norm_num [cnum]

private lemma checkWit_sound {xlo xhi ulo uhi : Nat} {w : Wit}
    {x u : Real} {k r : Nat}
    (hxlo : (xlo : Real) ≤ (S : Real) * x) (hxhi : (S : Real) * x ≤ (xhi : Real))
    (hulo : (ulo : Real) ≤ 1000 * u) (huhi : 1000 * u ≤ (uhi : Real))
    (hk : k < 128) (he : k % 2 = 0) (hr : r < 128) (h8 : r % 8 = 1)
    (hok : checkWit xlo xhi ulo uhi w = true)
    (hbit : (witMask w.b w.h w.v).testBit (((k / 2) % 32) * 16 + r / 8) = true) :
    0 < w.b ∧ w.b ≤ 15 ∧ w.h ≤ 6400 ∧ w.b.Coprime w.h ∧ w.v ≤ 7 ∧ w.q ≤ 11 ∧
      (w.m = 3 ∨ w.m = 5 ∨ w.m = 15) ∧ (w.b * k + w.h) ^ 2 ≡ w.b ^ 2 * r [MOD 2 ^ w.v] ∧
      |(w.b : Real) * x - w.h| ≤ 95 * w.b ∧
      let a := 2 * (w.b : Real) * |(w.b : Real) * x - w.h|
      let g := ((w.h.gcd 15 : Nat) : Real) * 2 ^ w.v
      let t := (2 : Real) ^ w.q
      let c : Nat := if w.m = 3 then 8 else if w.m = 5 then 12 else 48
      let C := (c : Real) - ((c / 2 - 1 : Nat) : Real) / 1024
      ∀ z : Real, 999266 * a ≤ 1000000 * g * z → 1000000 * g * z ≤ 1000734 * a →
        0 < z ∧ (if 100 * u ≤ 4768 then (60 : Real) else 96) * z ≤ C * t ∧
        4 * w.m * t * z < u ∧ u ^ 2 ≤ 8 * w.m * (t * z) ^ 2 * C := by
  unfold checkWit at hok
  dsimp only at hok
  by_cases hbad : (0 < w.b && w.b ≤ 15 && w.h ≤ 6400 && Nat.gcd w.b w.h == 1 && w.v ≤ 7 && w.q ≤ 11 &&
       (w.m == 3 || w.m == 5 || w.m == 15)) = true
  swap
  · rw [if_pos (by simp [hbad])] at hok
    exact absurd hok (by decide)
  rw [if_neg (by simp [hbad])] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true] at hbad
  obtain ⟨⟨⟨⟨⟨⟨hb0, hb15⟩, hh6400⟩, hcop⟩, hv7⟩, hq11⟩, hm0⟩ := hbad
  have hm : w.m = 3 ∨ w.m = 5 ∨ w.m = 15 := by tauto
  have hmod := witMask_sound hb15 hv7 hk he hr h8 hbit
  by_cases hgt : w.b * xlo > S * w.h
  · rw [if_pos hgt] at hok
    dsimp only at hok
    by_cases hbad2 : (w.b * xlo - S * w.h == 0 || w.b * xhi - S * w.h > 95 * w.b * S) = true
    · rw [if_pos (by simp [hbad2])] at hok
      exact absurd hok (by decide)
    rw [if_neg (by simp [hbad2])] at hok
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt] at hbad2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    have ⟨hd_pos, hd_le, hcap_i, hlow_i, hhigh_i⟩ :
        0 < (w.b * xlo - S * w.h) ∧ (w.b * xhi - S * w.h) ≤ 95 * w.b * S ∧
        (if uhi ≤ 47680 then 60 else 96) * 1024 * (1000734 * 2 * w.b * (w.b * xhi - S * w.h)) ≤
          cnum w.m * 2 ^ w.q * (1000000 * (S * (Nat.gcd w.h 15 * 2 ^ w.v))) ∧
        4 * w.m * 2 ^ w.q * (1000734 * 2 * w.b * (w.b * xhi - S * w.h)) * 1000 <
          ulo * (1000000 * (S * (Nat.gcd w.h 15 * 2 ^ w.v))) ∧
        uhi * uhi * 1024 * (S * (Nat.gcd w.h 15 * 2 ^ w.v)) * (S * (Nat.gcd w.h 15 * 2 ^ w.v)) * 1000000 ≤
          8 * w.m * (2 ^ w.q * (999266 * 2 * w.b * (w.b * xlo - S * w.h))) *
            (2 ^ w.q * (999266 * 2 * w.b * (w.b * xlo - S * w.h))) * cnum w.m := by
      refine ⟨by omega, hbad2.2, hok.1.1, hok.1.2, hok.2⟩
    have hd_lo : ((w.b * xlo - S * w.h : Nat) : Real) ≤ (S : Real) * |(w.b : Real) * x - w.h| := by
      have hb_pos : (0 : Real) ≤ w.b := Nat.cast_nonneg _
      have hS_pos : (0 : Real) < S := by norm_num [S]
      have hle : (S : Real) * w.h ≤ w.b * (S * x) := by
        have h1 : ((S * w.h : Nat) : Real) ≤ ((w.b * xlo : Nat) : Real) := by exact_mod_cast (le_of_lt hgt)
        push_cast at h1
        nlinarith only [h1, hxlo, hb_pos]
      have hnn : 0 ≤ (w.b : Real) * x - w.h := by nlinarith only [hle, hS_pos]
      rw [abs_of_nonneg hnn]
      rw [Nat.cast_sub (le_of_lt hgt)]
      push_cast
      nlinarith only [hxlo, hb_pos]
    have hd_hi : (S : Real) * |(w.b : Real) * x - w.h| ≤ ((w.b * xhi - S * w.h : Nat) : Real) := by
      have hb_pos : (0 : Real) ≤ w.b := Nat.cast_nonneg _
      have hS_pos : (0 : Real) < S := by norm_num [S]
      have hle : (S : Real) * w.h ≤ w.b * (S * x) := by
        have h1 : ((S * w.h : Nat) : Real) ≤ ((w.b * xlo : Nat) : Real) := by exact_mod_cast (le_of_lt hgt)
        push_cast at h1
        nlinarith only [h1, hxlo, hb_pos]
      have hnn : 0 ≤ (w.b : Real) * x - w.h := by nlinarith only [hle, hS_pos]
      rw [abs_of_nonneg hnn]
      have hsub_le : S * w.h ≤ w.b * xhi := by
        have : xlo ≤ xhi := by
          have : (xlo : Real) ≤ (xhi : Real) := le_trans hxlo hxhi
          exact_mod_cast this
        exact le_trans (le_of_lt hgt) (Nat.mul_le_mul_left w.b this)
      rw [Nat.cast_sub hsub_le]
      push_cast
      nlinarith only [hxhi, hb_pos]
    have hnear : |(w.b : Real) * x - w.h| ≤ 95 * w.b := by
      have hS_pos : (0 : Real) < S := by norm_num [S]
      have h1 : ((w.b * xhi - S * w.h : Nat) : Real) ≤ 95 * w.b * S := by exact_mod_cast hd_le
      nlinarith only [hd_hi, h1, hS_pos]
    refine ⟨hb0, hb15, hh6400, hcop, hv7, hq11, hm, hmod, hnear, ?_⟩
    dsimp only
    intro z hzl hzr
    have hS_pos : (0 : Real) < S := by norm_num [S]
    have hb_pos : (0 : Real) < w.b := by exact_mod_cast hb0
    have hg_pos : (0 : Real) < ((w.h.gcd 15 : Nat) : Real) * 2 ^ w.v := by
      have h1 : 0 < w.h.gcd 15 := Nat.gcd_pos_of_pos_right w.h (by decide)
      positivity
    have hzlo : (999266 * 2 * (w.b : Real) * ((w.b * xlo - S * w.h : Nat) : Real)) ≤
        (1000000 * (S : Real) * (((w.h.gcd 15 : Nat) : Real) * 2 ^ w.v)) * z := by
      have h1 : 999266 * (2 * (w.b : Real) * ((w.b * xlo - S * w.h : Nat) : Real)) ≤
          999266 * ((S : Real) * (2 * (w.b : Real) * |(w.b : Real) * x - w.h|)) := by
        nlinarith only [hd_lo, hb_pos]
      nlinarith only [h1, hzl, hS_pos]
    have hzhi : (1000000 * (S : Real) * (((w.h.gcd 15 : Nat) : Real) * 2 ^ w.v)) * z ≤
        (1000734 * 2 * (w.b : Real) * ((w.b * xhi - S * w.h : Nat) : Real)) := by
      have h1 : 1000734 * ((S : Real) * (2 * (w.b : Real) * |(w.b : Real) * x - w.h|)) ≤
          1000734 * (2 * (w.b : Real) * ((w.b * xhi - S * w.h : Nat) : Real)) := by
        nlinarith only [hd_hi, hb_pos]
      nlinarith only [h1, hzr, hS_pos]
    have hz_pos : 0 < z := by
      have hd_posR : (0 : Real) < ((w.b * xlo - S * w.h : Nat) : Real) := by exact_mod_cast hd_pos
      have hden_pos : (0 : Real) < 1000000 * (S : Real) * (((w.h.gcd 15 : Nat) : Real) * 2 ^ w.v) := by positivity
      nlinarith only [hzlo, hd_posR, hb_pos, hden_pos]
    have hC_eq := cnum_eq hm
    have hcapR : (if 100 * u ≤ 4768 then (60 : Real) else 96) * z ≤
        ((cnum w.m : Real) / 1024) * (2 : Real) ^ w.q := by
      have hcap_le : (if 100 * u ≤ 4768 then (60 : Real) else 96) ≤
          ((if uhi ≤ 47680 then (60 : Nat) else 96 : Nat) : Real) := by
        split_ifs with h1 h2 h2
        · rfl
        · norm_num
        · exfalso; linarith only [h1, huhi, show (uhi : Real) ≤ 47680 by exact_mod_cast h2]
        · rfl
      have hci : (((if uhi ≤ 47680 then (60 : Nat) else 96 : Nat) : Real)) * 1024 *
          (1000734 * 2 * (w.b : Real) * ((w.b * xhi - S * w.h : Nat) : Real)) ≤
          (cnum w.m : Real) * (2 : Real) ^ w.q *
          (1000000 * ((S : Real) * (((w.h.gcd 15 : Nat) : Real) * 2 ^ w.v))) := by
        exact_mod_cast hcap_i
      have hden_pos : (0 : Real) < 1000000 * (S : Real) * (((w.h.gcd 15 : Nat) : Real) * 2 ^ w.v) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hzhi (show (0 : Real) ≤ ((if uhi ≤ 47680 then (60 : Nat) else 96 : Nat) : Real) * 1024 by positivity)
      have hstep : (((if uhi ≤ 47680 then (60 : Nat) else 96 : Nat) : Real)) * z ≤
          ((cnum w.m : Real) / 1024) * (2 : Real) ^ w.q := by
        nlinarith only [hmul, hci, hden_pos]
      exact le_trans (mul_le_mul_of_nonneg_right hcap_le hz_pos.le) hstep
    have hlowR : 4 * (w.m : Real) * (2 : Real) ^ w.q * z < u := by
      have hli : 4 * (w.m : Real) * (2 : Real) ^ w.q *
          (1000734 * 2 * (w.b : Real) * ((w.b * xhi - S * w.h : Nat) : Real)) * 1000 <
          (ulo : Real) * (1000000 * ((S : Real) * (((w.h.gcd 15 : Nat) : Real) * 2 ^ w.v))) := by
        exact_mod_cast hlow_i
      have hden_pos : (0 : Real) < 1000000 * (S : Real) * (((w.h.gcd 15 : Nat) : Real) * 2 ^ w.v) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hzhi (show (0 : Real) ≤ 4 * (w.m : Real) * (2 : Real) ^ w.q * 1000 by positivity)
      nlinarith only [hmul, hli, hulo, hden_pos]
    have hhighR : u ^ 2 ≤ 8 * (w.m : Real) * ((2 : Real) ^ w.q * z) ^ 2 * ((cnum w.m : Real) / 1024) := by
      set sgR : Real := (S : Real) * (((w.h.gcd 15 : Nat) : Real) * 2 ^ w.v)
      set tzloR : Real := (2 : Real) ^ w.q * (999266 * 2 * (w.b : Real) * ((w.b * xlo - S * w.h : Nat) : Real))
      have hhi : (uhi : Real) ^ 2 * 1024 * sgR ^ 2 * 1000000 ≤
          8 * (w.m : Real) * tzloR ^ 2 * (cnum w.m : Real) := by
        have h : (uhi : Real) * (uhi : Real) * 1024 * sgR * sgR * 1000000 ≤
            8 * (w.m : Real) * tzloR * tzloR * (cnum w.m : Real) := by
          dsimp only [sgR, tzloR]
          exact_mod_cast hhigh_i
        linarith only [h, show (uhi : Real) ^ 2 * 1024 * sgR ^ 2 * 1000000 =
            (uhi : Real) * (uhi : Real) * 1024 * sgR * sgR * 1000000 by ring,
          show 8 * (w.m : Real) * tzloR ^ 2 * (cnum w.m : Real) =
            8 * (w.m : Real) * tzloR * tzloR * (cnum w.m : Real) by ring]
      have hsg_pos : (0 : Real) < sgR := by positivity
      have hu_nn : (0 : Real) ≤ u := by
        have : (0 : Real) ≤ (ulo : Real) := Nat.cast_nonneg _
        linarith only [this, hulo]
      have hu_sq : (1000 * u) ^ 2 ≤ (uhi : Real) ^ 2 := by nlinarith only [hu_nn, huhi]
      have htz_le : tzloR ≤ (1000000 * sgR) * ((2 : Real) ^ w.q * z) := by
        have := mul_le_mul_of_nonneg_left hzlo (show (0 : Real) ≤ (2 : Real) ^ w.q by positivity)
        linarith only [this, show tzloR = (2 : Real) ^ w.q * (999266 * 2 * (w.b : Real) * ((w.b * xlo - S * w.h : Nat) : Real)) by rfl,
          show (2 : Real) ^ w.q * (1000000 * (S : Real) * (((w.h.gcd 15 : Nat) : Real) * 2 ^ w.v) * z) =
            (1000000 * sgR) * ((2 : Real) ^ w.q * z) by dsimp only [sgR]; ring]
      have htz_sq : tzloR ^ 2 ≤ ((1000000 * sgR) * ((2 : Real) ^ w.q * z)) ^ 2 := by
        have htz_nn : (0 : Real) ≤ tzloR := by positivity
        nlinarith only [htz_le, htz_nn]
      have hscale : (1024 * sgR ^ 2 * 1000000 * 1000000) * u ^ 2 ≤
          (1024 * sgR ^ 2 * 1000000 * 1000000) * (8 * (w.m : Real) * ((2 : Real) ^ w.q * z) ^ 2 * ((cnum w.m : Real) / 1024)) := by
        calc (1024 * sgR ^ 2 * 1000000 * 1000000) * u ^ 2
            = (1024 * sgR ^ 2 * 1000000) * (1000 * u) ^ 2 := by ring
          _ ≤ (1024 * sgR ^ 2 * 1000000) * (uhi : Real) ^ 2 :=
              mul_le_mul_of_nonneg_left hu_sq (by positivity)
          _ = (uhi : Real) ^ 2 * 1024 * sgR ^ 2 * 1000000 := by ring
          _ ≤ 8 * (w.m : Real) * tzloR ^ 2 * (cnum w.m : Real) := hhi
          _ = (8 * (w.m : Real) * (cnum w.m : Real)) * tzloR ^ 2 := by ring
          _ ≤ (8 * (w.m : Real) * (cnum w.m : Real)) * ((1000000 * sgR) * ((2 : Real) ^ w.q * z)) ^ 2 :=
              mul_le_mul_of_nonneg_left htz_sq (by positivity)
          _ = (1024 * sgR ^ 2 * 1000000 * 1000000) *
                (8 * (w.m : Real) * ((2 : Real) ^ w.q * z) ^ 2 * ((cnum w.m : Real) / 1024)) := by ring
      have hfac_pos : (0 : Real) < 1024 * sgR ^ 2 * 1000000 * 1000000 := by positivity
      exact le_of_mul_le_mul_left hscale hfac_pos
    rw [hC_eq]
    exact ⟨hz_pos, hcapR, hlowR, hhighR⟩
  · rw [if_neg hgt] at hok
    by_cases hlt : w.b * xhi < S * w.h
    swap
    · rw [if_neg hlt] at hok
      simp at hok
    rw [if_pos hlt] at hok
    dsimp only at hok
    by_cases hbad2 : (S * w.h - w.b * xhi == 0 || S * w.h - w.b * xlo > 95 * w.b * S) = true
    · rw [if_pos (by simp [hbad2])] at hok
      exact absurd hok (by decide)
    rw [if_neg (by simp [hbad2])] at hok
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt] at hbad2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    have ⟨hd_pos, hd_le, hcap_i, hlow_i, hhigh_i⟩ :
        0 < (S * w.h - w.b * xhi) ∧ (S * w.h - w.b * xlo) ≤ 95 * w.b * S ∧
        (if uhi ≤ 47680 then 60 else 96) * 1024 * (1000734 * 2 * w.b * (S * w.h - w.b * xlo)) ≤
          cnum w.m * 2 ^ w.q * (1000000 * (S * (Nat.gcd w.h 15 * 2 ^ w.v))) ∧
        4 * w.m * 2 ^ w.q * (1000734 * 2 * w.b * (S * w.h - w.b * xlo)) * 1000 <
          ulo * (1000000 * (S * (Nat.gcd w.h 15 * 2 ^ w.v))) ∧
        uhi * uhi * 1024 * (S * (Nat.gcd w.h 15 * 2 ^ w.v)) * (S * (Nat.gcd w.h 15 * 2 ^ w.v)) * 1000000 ≤
          8 * w.m * (2 ^ w.q * (999266 * 2 * w.b * (S * w.h - w.b * xhi))) *
            (2 ^ w.q * (999266 * 2 * w.b * (S * w.h - w.b * xhi))) * cnum w.m := by
      exact ⟨by omega, hbad2.2, hok.1.1, hok.1.2, hok.2⟩
    have hS_pos : (0 : Real) < S := by norm_num [S]
    have hb_pos : (0 : Real) < w.b := by exact_mod_cast hb0
    have hle : w.b * (S * x) ≤ (S : Real) * w.h := by
      have h1 : ((w.b * xhi : Nat) : Real) ≤ ((S * w.h : Nat) : Real) := by exact_mod_cast (le_of_lt hlt)
      push_cast at h1
      nlinarith only [h1, hxhi, hb_pos]
    have hnp : (w.b : Real) * x - w.h ≤ 0 := by nlinarith only [hle, hS_pos]
    have hd_lo : ((S * w.h - w.b * xhi : Nat) : Real) ≤ (S : Real) * |(w.b : Real) * x - w.h| := by
      rw [abs_of_nonpos hnp, Nat.cast_sub (le_of_lt hlt)]
      push_cast
      nlinarith only [hxhi, hb_pos]
    have hd_hi : (S : Real) * |(w.b : Real) * x - w.h| ≤ ((S * w.h - w.b * xlo : Nat) : Real) := by
      rw [abs_of_nonpos hnp]
      have hsub_le : w.b * xlo ≤ S * w.h := by
        have : xlo ≤ xhi := by
          have : (xlo : Real) ≤ (xhi : Real) := le_trans hxlo hxhi
          exact_mod_cast this
        exact le_trans (Nat.mul_le_mul_left w.b this) (le_of_lt hlt)
      rw [Nat.cast_sub hsub_le]
      push_cast
      nlinarith only [hxlo, hb_pos]
    have hnear : |(w.b : Real) * x - w.h| ≤ 95 * w.b := by
      have h1 : ((S * w.h - w.b * xlo : Nat) : Real) ≤ 95 * w.b * S := by exact_mod_cast hd_le
      nlinarith only [hd_hi, h1, hS_pos]
    refine ⟨hb0, hb15, hh6400, hcop, hv7, hq11, hm, hmod, hnear, ?_⟩
    dsimp only
    intro z hzl hzr
    have hg_pos : (0 : Real) < ((w.h.gcd 15 : Nat) : Real) * 2 ^ w.v := by
      have h1 : 0 < w.h.gcd 15 := Nat.gcd_pos_of_pos_right w.h (by decide)
      positivity
    have hzlo : (999266 * 2 * (w.b : Real) * ((S * w.h - w.b * xhi : Nat) : Real)) ≤
        (1000000 * (S : Real) * (((w.h.gcd 15 : Nat) : Real) * 2 ^ w.v)) * z := by
      have h1 : 999266 * (2 * (w.b : Real) * ((S * w.h - w.b * xhi : Nat) : Real)) ≤
          999266 * ((S : Real) * (2 * (w.b : Real) * |(w.b : Real) * x - w.h|)) := by
        nlinarith only [hd_lo, hb_pos]
      nlinarith only [h1, hzl, hS_pos]
    have hzhi : (1000000 * (S : Real) * (((w.h.gcd 15 : Nat) : Real) * 2 ^ w.v)) * z ≤
        (1000734 * 2 * (w.b : Real) * ((S * w.h - w.b * xlo : Nat) : Real)) := by
      have h1 : 1000734 * ((S : Real) * (2 * (w.b : Real) * |(w.b : Real) * x - w.h|)) ≤
          1000734 * (2 * (w.b : Real) * ((S * w.h - w.b * xlo : Nat) : Real)) := by
        nlinarith only [hd_hi, hb_pos]
      nlinarith only [h1, hzr, hS_pos]
    have hz_pos : 0 < z := by
      have hd_posR : (0 : Real) < ((S * w.h - w.b * xhi : Nat) : Real) := by exact_mod_cast hd_pos
      have hden_pos : (0 : Real) < 1000000 * (S : Real) * (((w.h.gcd 15 : Nat) : Real) * 2 ^ w.v) := by positivity
      nlinarith only [hzlo, hd_posR, hb_pos, hden_pos]
    have hC_eq := cnum_eq hm
    have hcapR : (if 100 * u ≤ 4768 then (60 : Real) else 96) * z ≤
        ((cnum w.m : Real) / 1024) * (2 : Real) ^ w.q := by
      have hcap_le : (if 100 * u ≤ 4768 then (60 : Real) else 96) ≤
          ((if uhi ≤ 47680 then (60 : Nat) else 96 : Nat) : Real) := by
        split_ifs with h1 h2 h2
        · rfl
        · norm_num
        · exfalso; linarith only [h1, huhi, show (uhi : Real) ≤ 47680 by exact_mod_cast h2]
        · rfl
      have hci : (((if uhi ≤ 47680 then (60 : Nat) else 96 : Nat) : Real)) * 1024 *
          (1000734 * 2 * (w.b : Real) * ((S * w.h - w.b * xlo : Nat) : Real)) ≤
          (cnum w.m : Real) * (2 : Real) ^ w.q *
          (1000000 * ((S : Real) * (((w.h.gcd 15 : Nat) : Real) * 2 ^ w.v))) := by
        exact_mod_cast hcap_i
      have hden_pos : (0 : Real) < 1000000 * (S : Real) * (((w.h.gcd 15 : Nat) : Real) * 2 ^ w.v) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hzhi (show (0 : Real) ≤ ((if uhi ≤ 47680 then (60 : Nat) else 96 : Nat) : Real) * 1024 by positivity)
      have hstep : (((if uhi ≤ 47680 then (60 : Nat) else 96 : Nat) : Real)) * z ≤
          ((cnum w.m : Real) / 1024) * (2 : Real) ^ w.q := by
        nlinarith only [hmul, hci, hden_pos]
      exact le_trans (mul_le_mul_of_nonneg_right hcap_le hz_pos.le) hstep
    have hlowR : 4 * (w.m : Real) * (2 : Real) ^ w.q * z < u := by
      have hli : 4 * (w.m : Real) * (2 : Real) ^ w.q *
          (1000734 * 2 * (w.b : Real) * ((S * w.h - w.b * xlo : Nat) : Real)) * 1000 <
          (ulo : Real) * (1000000 * ((S : Real) * (((w.h.gcd 15 : Nat) : Real) * 2 ^ w.v))) := by
        exact_mod_cast hlow_i
      have hden_pos : (0 : Real) < 1000000 * (S : Real) * (((w.h.gcd 15 : Nat) : Real) * 2 ^ w.v) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hzhi (show (0 : Real) ≤ 4 * (w.m : Real) * (2 : Real) ^ w.q * 1000 by positivity)
      nlinarith only [hmul, hli, hulo, hden_pos]
    have hhighR : u ^ 2 ≤ 8 * (w.m : Real) * ((2 : Real) ^ w.q * z) ^ 2 * ((cnum w.m : Real) / 1024) := by
      set sgR : Real := (S : Real) * (((w.h.gcd 15 : Nat) : Real) * 2 ^ w.v)
      set tzloR : Real := (2 : Real) ^ w.q * (999266 * 2 * (w.b : Real) * ((S * w.h - w.b * xhi : Nat) : Real))
      have hhi : (uhi : Real) ^ 2 * 1024 * sgR ^ 2 * 1000000 ≤
          8 * (w.m : Real) * tzloR ^ 2 * (cnum w.m : Real) := by
        have h : (uhi : Real) * (uhi : Real) * 1024 * sgR * sgR * 1000000 ≤
            8 * (w.m : Real) * tzloR * tzloR * (cnum w.m : Real) := by
          dsimp only [sgR, tzloR]
          exact_mod_cast hhigh_i
        linarith only [h, show (uhi : Real) ^ 2 * 1024 * sgR ^ 2 * 1000000 =
            (uhi : Real) * (uhi : Real) * 1024 * sgR * sgR * 1000000 by ring,
          show 8 * (w.m : Real) * tzloR ^ 2 * (cnum w.m : Real) =
            8 * (w.m : Real) * tzloR * tzloR * (cnum w.m : Real) by ring]
      have hsg_pos : (0 : Real) < sgR := by positivity
      have hu_nn : (0 : Real) ≤ u := by
        have : (0 : Real) ≤ (ulo : Real) := Nat.cast_nonneg _
        linarith only [this, hulo]
      have hu_sq : (1000 * u) ^ 2 ≤ (uhi : Real) ^ 2 := by nlinarith only [hu_nn, huhi]
      have htz_le : tzloR ≤ (1000000 * sgR) * ((2 : Real) ^ w.q * z) := by
        have := mul_le_mul_of_nonneg_left hzlo (show (0 : Real) ≤ (2 : Real) ^ w.q by positivity)
        linarith only [this, show tzloR = (2 : Real) ^ w.q * (999266 * 2 * (w.b : Real) * ((S * w.h - w.b * xhi : Nat) : Real)) by rfl,
          show (2 : Real) ^ w.q * (1000000 * (S : Real) * (((w.h.gcd 15 : Nat) : Real) * 2 ^ w.v) * z) =
            (1000000 * sgR) * ((2 : Real) ^ w.q * z) by dsimp only [sgR]; ring]
      have htz_sq : tzloR ^ 2 ≤ ((1000000 * sgR) * ((2 : Real) ^ w.q * z)) ^ 2 := by
        have htz_nn : (0 : Real) ≤ tzloR := by positivity
        nlinarith only [htz_le, htz_nn]
      have hscale : (1024 * sgR ^ 2 * 1000000 * 1000000) * u ^ 2 ≤
          (1024 * sgR ^ 2 * 1000000 * 1000000) * (8 * (w.m : Real) * ((2 : Real) ^ w.q * z) ^ 2 * ((cnum w.m : Real) / 1024)) := by
        calc (1024 * sgR ^ 2 * 1000000 * 1000000) * u ^ 2
            = (1024 * sgR ^ 2 * 1000000) * (1000 * u) ^ 2 := by ring
          _ ≤ (1024 * sgR ^ 2 * 1000000) * (uhi : Real) ^ 2 :=
              mul_le_mul_of_nonneg_left hu_sq (by positivity)
          _ = (uhi : Real) ^ 2 * 1024 * sgR ^ 2 * 1000000 := by ring
          _ ≤ 8 * (w.m : Real) * tzloR ^ 2 * (cnum w.m : Real) := hhi
          _ = (8 * (w.m : Real) * (cnum w.m : Real)) * tzloR ^ 2 := by ring
          _ ≤ (8 * (w.m : Real) * (cnum w.m : Real)) * ((1000000 * sgR) * ((2 : Real) ^ w.q * z)) ^ 2 :=
              mul_le_mul_of_nonneg_left htz_sq (by positivity)
          _ = (1024 * sgR ^ 2 * 1000000 * 1000000) *
                (8 * (w.m : Real) * ((2 : Real) ^ w.q * z) ^ 2 * ((cnum w.m : Real) / 1024)) := by ring
      have hfac_pos : (0 : Real) < 1024 * sgR ^ 2 * 1000000 * 1000000 := by positivity
      exact le_of_mul_le_mul_left hscale hfac_pos
    rw [hC_eq]
    exact ⟨hz_pos, hcapR, hlowR, hhighR⟩

private lemma foldl_or_testBit {ws : List Wit} {acc idx : Nat}
    (h : (ws.foldl (fun a w => a ||| witMask w.b w.h w.v) acc).testBit idx = true) :
    acc.testBit idx = true ∨ ∃ w ∈ ws, (witMask w.b w.h w.v).testBit idx = true := by
  induction ws generalizing acc with
  | nil => exact Or.inl h
  | cons w ws ih =>
    simp only [List.foldl_cons] at h
    rcases ih h with h1 | ⟨w', hw', hb'⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at h1
      rcases h1 with ha | hw
      · exact Or.inl ha
      · exact Or.inr ⟨w, List.mem_cons_self, hw⟩
    · exact Or.inr ⟨w', List.mem_cons_of_mem w hw', hb'⟩

private lemma checkLeaf_sound {xlo xhi ulo uhi : Nat} {ws : List Wit}
    {k r : Nat}
    (hr : r < 128) (h8 : r % 8 = 1)
    (hok : checkLeaf xlo xhi ulo uhi ws = true) :
    ∃ w ∈ ws, checkWit xlo xhi ulo uhi w = true ∧
      (witMask w.b w.h w.v).testBit (((k / 2) % 32) * 16 + r / 8) = true := by
  unfold checkLeaf checkMask at hok
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hok
  obtain ⟨hall, hmask⟩ := hok
  have hidx_lt : ((k / 2) % 32) * 16 + r / 8 < 512 := by
    have : (k / 2) % 32 < 32 := Nat.mod_lt _ (by decide)
    omega
  have hbit : (ws.foldl (fun a w => a ||| witMask w.b w.h w.v) 0).testBit
      (((k / 2) % 32) * 16 + r / 8) = true := by
    rw [hmask]; exact full512_testBit hidx_lt
  rcases foldl_or_testBit hbit with h0 | ⟨w, hw, hb⟩
  · simp at h0
  · exact ⟨w, hw, hall w hw, hb⟩

private lemma checkTree_sound (t : CTree) :
    ∀ {xlo xhi ulo uhi : Nat} {x u : Real} {k r : Nat},
      (xlo : Real) ≤ (S : Real) * x → (S : Real) * x ≤ (xhi : Real) →
      (ulo : Real) ≤ 1000 * u → 1000 * u ≤ (uhi : Real) →
      k < 128 → k % 2 = 0 → r < 128 → r % 8 = 1 →
      checkTree xlo xhi ulo uhi t = true →
      ∃ b h v q m : Nat, 0 < b ∧ b ≤ 15 ∧ h ≤ 6400 ∧ b.Coprime h ∧ v ≤ 7 ∧ q ≤ 11 ∧
        (m = 3 ∨ m = 5 ∨ m = 15) ∧ (b * k + h) ^ 2 ≡ b ^ 2 * r [MOD 2 ^ v] ∧
        |(b : Real) * x - h| ≤ 95 * b ∧
        let a := 2 * (b : Real) * |(b : Real) * x - h|
        let g := ((h.gcd 15 : Nat) : Real) * 2 ^ v
        let t2 := (2 : Real) ^ q
        let c : Nat := if m = 3 then 8 else if m = 5 then 12 else 48
        let C := (c : Real) - ((c / 2 - 1 : Nat) : Real) / 1024
        ∀ z : Real, 999266 * a ≤ 1000000 * g * z → 1000000 * g * z ≤ 1000734 * a →
          0 < z ∧ (if 100 * u ≤ 4768 then (60 : Real) else 96) * z ≤ C * t2 ∧
          4 * m * t2 * z < u ∧ u ^ 2 ≤ 8 * m * (t2 * z) ^ 2 * C := by
  induction t with
  | L1 b h v q m =>
    intro xlo xhi ulo uhi x u k r hxlo hxhi hulo huhi hk he hr h8 hok
    unfold checkTree at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    have hidx_lt : ((k / 2) % 32) * 16 + r / 8 < 512 := by
      have : (k / 2) % 32 < 32 := Nat.mod_lt _ (by decide)
      omega
    have hbit : (witMask b h v).testBit (((k / 2) % 32) * 16 + r / 8) = true := by
      rw [hok.2]; exact full512_testBit hidx_lt
    exact ⟨b, h, v, q, m, checkWit_sound hxlo hxhi hulo huhi hk he hr h8 hok.1 hbit⟩
  | L ws =>
    intro xlo xhi ulo uhi x u k r hxlo hxhi hulo huhi hk he hr h8 hok
    obtain ⟨w, _, hwok, hbit⟩ := checkLeaf_sound hr h8 hok
    exact ⟨w.b, w.h, w.v, w.q, w.m, checkWit_sound hxlo hxhi hulo huhi hk he hr h8 hwok hbit⟩
  | X xm lo hi ihlo ihhi =>
    intro xlo xhi ulo uhi x u k r hxlo hxhi hulo huhi hk he hr h8 hok
    unfold checkTree at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    by_cases hx : (S : Real) * x ≤ (xm : Real)
    · exact ihlo hxlo hx hulo huhi hk he hr h8 hok.1.2
    · exact ihhi (le_of_not_ge hx) hxhi hulo huhi hk he hr h8 hok.2
  | U um lo hi ihlo ihhi =>
    intro xlo xhi ulo uhi x u k r hxlo hxhi hulo huhi hk he hr h8 hok
    unfold checkTree at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    by_cases hu : 1000 * u ≤ (um : Real)
    · exact ihlo hxlo hxhi hulo hu hk he hr h8 hok.1.2
    · exact ihhi hxlo hxhi (le_of_not_ge hu) huhi hk he hr h8 hok.2

private def treeLo : CTree :=
  X 3150000
    (
      X 3075000
        (
          U 39808 (X 3037500 (U 35872 (X 3018750 (U 33904 (X 3009375 (L1 1 285 2 0 15) (U 32920 (L1 1 315 2 0 15) (X 3014062 (L1 1 285 2 0 15) (U 33412 (X 3016406 (L1 1 303 1 0 15) (L1 1 305 2 3 3)) (L1 1 295 3 3 3))))) (L1 1 285 2 0 15)) (U 33904 (X 3028125 (L [⟨1,255,4,2,5⟩,⟨1,291,4,0,15⟩]) (U 32920 (L1 1 309 3 0 15) (L [⟨1,255,4,2,5⟩,⟨1,291,4,0,15⟩]))) (X 3028125 (U 34888 (X 3023437 (X 3021093 (L1 1 300 0 1 15) (L [⟨1,291,4,0,15⟩,⟨1,279,5,0,15⟩,⟨1,335,5,2,5⟩])) (L1 1 315 2 2 5)) (L [⟨1,325,4,0,15⟩,⟨1,345,4,3,3⟩])) (L1 1 297 3 0 15)))) (X 3018750 (U 37840 (L1 1 285 2 0 15) (X 3009375 (L [⟨1,325,4,0,15⟩,⟨1,345,4,3,3⟩]) (L1 1 285 2 0 15))) (U 37840 (L [⟨1,325,4,0,15⟩,⟨1,345,4,3,3⟩]) (L1 1 285 2 0 15)))) (X 3056250 (U 35872 (U 33904 (X 3046875 (L1 1 285 3 3 3) (L1 1 295 3 0 15)) (L [⟨1,325,4,0,15⟩,⟨1,345,4,3,3⟩])) (U 37840 (X 3046875 (L [⟨1,291,4,0,15⟩,⟨1,375,4,0,15⟩]) (U 36856 (X 3051562 (L [⟨1,291,4,0,15⟩,⟨1,375,4,0,15⟩]) (L1 1 285 3 3 3)) (L [⟨1,291,4,0,15⟩,⟨1,375,4,0,15⟩]))) (L [⟨1,291,4,0,15⟩,⟨1,375,4,0,15⟩]))) (U 35872 (X 3065625 (U 33904 (L [⟨1,325,4,0,15⟩,⟨1,345,4,3,3⟩]) (U 34888 (L [⟨1,325,4,0,15⟩,⟨1,345,4,3,3⟩]) (L1 1 285 3 3 3))) (U 33904 (U 32920 (L [⟨1,325,4,0,15⟩,⟨1,345,4,3,3⟩]) (X 3070312 (L [⟨1,325,4,0,15⟩,⟨1,345,4,3,3⟩]) (L1 1 315 1 0 15))) (L1 1 315 1 0 15))) (U 37840 (X 3065625 (L1 1 285 3 3 3) (L1 1 315 1 0 15)) (L1 1 295 3 0 15))))) (X 3037500 (U 43744 (X 3018750 (L [⟨1,225,4,0,15⟩,⟨1,325,4,0,15⟩]) (L [⟨1,375,4,0,15⟩,⟨1,243,6,0,15⟩,⟨1,283,6,0,15⟩,⟨1,323,6,0,15⟩,⟨1,363,6,0,15⟩])) (X 3018750 (U 45712 (L [⟨1,275,4,0,15⟩,⟨1,375,4,0,15⟩]) (L1 1 345 3 0 15)) (L1 1 345 3 0 15))) (U 43744 (X 3056250 (U 41776 (X 3046875 (L1 1 285 2 0 15) (L [⟨1,291,4,0,15⟩,⟨1,375,4,0,15⟩])) (L1 1 285 2 0 15)) (L1 1 345 3 0 15)) (X 3056250 (L1 1 345 3 0 15) (U 45712 (L1 1 345 3 0 15) (L1 1 285 2 0 15)))))
        )
        (
          U 39808 (X 3112500 (X 3093750 (U 35872 (U 33904 (X 3084375 (U 32920 (L1 1 315 1 0 15) (X 3079687 (L1 1 315 1 0 15) (L [⟨1,297,4,0,15⟩,⟨1,333,5,0,15⟩,⟨1,245,6,2,5⟩,⟨1,261,6,0,15⟩]))) (L1 1 303 3 0 15)) (X 3084375 (U 34888 (X 3079687 (L1 1 315 1 0 15) (U 34396 (L [⟨1,297,4,0,15⟩,⟨1,317,5,0,15⟩,⟨1,245,6,2,5⟩,⟨1,261,6,0,15⟩]) (L [⟨1,321,4,0,15⟩,⟨1,325,4,2,5⟩]))) (L [⟨1,321,4,0,15⟩,⟨1,333,5,0,15⟩,⟨1,261,6,0,15⟩,⟨3,895,6,0,15⟩])) (X 3089062 (U 34888 (L [⟨1,297,4,0,15⟩,⟨1,325,4,2,5⟩]) (U 35380 (X 3086718 (L [⟨1,297,4,0,15⟩,⟨1,325,4,2,5⟩]) (L1 1 315 1 2 5)) (X 3086718 (L1 1 315 1 2 5) (L1 1 311 3 0 15)))) (L1 1 303 3 0 15)))) (U 37840 (X 3084375 (L [⟨1,255,4,2,5⟩,⟨1,291,5,3,3⟩,⟨1,299,5,0,15⟩]) (U 36856 (X 3089062 (L [⟨1,313,4,0,15⟩,⟨1,317,5,0,15⟩,⟨1,261,6,0,15⟩,⟨3,895,6,0,15⟩]) (L1 1 303 3 0 15)) (L1 1 345 3 0 15))) (L1 1 345 3 0 15))) (U 35872 (X 3103125 (U 33904 (U 32920 (L1 1 305 2 0 15) (X 3098437 (L [⟨1,297,4,0,15⟩,⟨1,317,5,0,15⟩,⟨1,245,6,2,5⟩,⟨1,261,6,0,15⟩]) (L1 1 305 2 0 15))) (U 34888 (L1 1 285 3 2 5) (X 3098437 (L1 1 303 3 0 15) (L1 1 305 2 0 15)))) (U 33904 (X 3107812 (X 3105468 (U 32920 (L1 1 309 1 0 15) (L [⟨1,313,4,3,3⟩,⟨1,333,5,0,15⟩,⟨1,405,5,2,5⟩])) (U 32920 (L [⟨1,255,4,0,15⟩,⟨1,307,4,0,15⟩]) (U 33412 (L [⟨1,255,4,0,15⟩,⟨1,307,4,0,15⟩]) (X 3106640 (L1 1 309 1 0 15) (L [⟨1,255,4,0,15⟩,⟨1,307,4,0,15⟩]))))) (L [⟨1,255,4,0,15⟩,⟨1,307,4,0,15⟩])) (U 34888 (X 3107812 (U 34396 (X 3105468 (L1 1 305 2 0 15) (X 3106640 (L1 1 309 1 0 15) (L [⟨1,255,4,0,15⟩,⟨1,307,4,0,15⟩]))) (L [⟨1,225,5,3,3⟩,⟨1,265,5,0,15⟩,⟨1,333,5,0,15⟩,⟨1,245,6,2,5⟩,⟨1,261,6,0,15⟩])) (L1 1 315 0 0 15)) (L1 1 345 3 0 15)))) (L1 1 345 3 0 15))) (U 35872 (X 3131250 (U 33904 (X 3121875 (U 32920 (L1 1 285 3 0 15) (X 3117187 (L1 1 305 3 3 3) (L1 1 309 2 0 15))) (L1 1 285 3 0 15)) (L1 1 345 3 0 15)) (L1 1 345 3 0 15)) (X 3131250 (L1 1 345 3 0 15) (U 37840 (L1 1 325 3 0 15) (X 3140625 (L1 1 325 3 0 15) (U 38824 (X 3145312 (L1 1 321 3 0 15) (L [⟨1,225,5,3,3⟩,⟨1,265,5,0,15⟩,⟨1,333,5,3,3⟩,⟨1,405,5,3,3⟩])) (L [⟨1,225,5,3,3⟩,⟨1,265,5,0,15⟩,⟨1,333,5,3,3⟩,⟨1,405,5,3,3⟩]))))))) (X 3112500 (X 3093750 (U 43744 (L1 1 345 3 0 15) (U 45712 (L1 1 295 3 0 15) (X 3084375 (L [⟨1,255,4,3,3⟩,⟨1,291,4,0,15⟩]) (L1 1 295 3 0 15)))) (U 43744 (U 41776 (L1 1 345 3 0 15) (X 3103125 (L1 1 285 3 3 3) (L1 1 303 3 0 15))) (X 3103125 (U 45712 (L [⟨1,335,4,0,15⟩,⟨1,275,5,3,3⟩,⟨1,299,5,0,15⟩]) (L [⟨1,255,4,3,3⟩,⟨1,299,5,0,15⟩,⟨1,355,5,2,5⟩])) (U 45712 (L1 1 285 3 3 3) (L1 1 325 3 0 15))))) (X 3131250 (U 43744 (U 41776 (X 3121875 (U 40792 (L1 1 345 3 0 15) (L [⟨1,297,4,0,15⟩,⟨1,365,5,0,15⟩,⟨1,405,5,3,3⟩])) (L1 1 325 3 0 15)) (L1 1 325 3 0 15)) (U 45712 (X 3121875 (L1 1 305 2 0 15) (L [⟨1,297,4,0,15⟩,⟨1,333,5,3,3⟩,⟨1,245,6,3,3⟩,⟨1,261,6,2,5⟩])) (L1 1 285 3 3 3))) (U 43744 (X 3140625 (L1 1 321 3 0 15) (U 41776 (U 40792 (L [⟨1,225,5,3,3⟩,⟨1,265,5,0,15⟩,⟨1,333,5,3,3⟩,⟨1,405,5,3,3⟩]) (L1 1 285 3 2 5)) (L1 1 345 3 2 5))) (U 45712 (X 3140625 (L [⟨1,297,4,0,15⟩,⟨1,365,5,0,15⟩,⟨1,245,6,3,3⟩,⟨1,293,6,0,15⟩]) (L [⟨1,265,5,0,15⟩,⟨1,365,5,0,15⟩,⟨1,245,6,3,3⟩,⟨1,273,6,3,3⟩,⟨1,293,6,0,15⟩,⟨1,385,6,3,3⟩])) (X 3140625 (U 46696 (L [⟨1,225,4,0,15⟩,⟨1,365,5,0,15⟩,⟨1,245,6,3,3⟩,⟨1,261,6,2,5⟩]) (L1 1 285 3 3 3)) (L [⟨1,225,4,0,15⟩,⟨1,405,4,0,15⟩]))))))
        )
    )
    (
      X 3225000
        (
          U 39808 (X 3187500 (U 35872 (X 3168750 (L1 1 285 3 0 15) (U 33904 (X 3178125 (L1 1 345 3 0 15) (U 32920 (L1 1 345 3 0 15) (X 3182812 (L1 1 321 2 0 15) (L1 1 325 3 3 3)))) (L1 1 285 3 0 15))) (X 3168750 (U 37840 (L1 1 285 3 0 15) (X 3159375 (U 38824 (X 3154687 (L [⟨1,225,5,3,3⟩,⟨1,297,5,3,3⟩,⟨1,333,5,3,3⟩,⟨1,405,5,3,3⟩]) (L1 1 305 3 0 15)) (L [⟨1,225,5,3,3⟩,⟨1,265,5,0,15⟩,⟨1,365,5,0,15⟩,⟨1,405,5,3,3⟩])) (L1 1 305 3 0 15))) (L1 1 285 3 0 15))) (X 3206250 (U 35872 (X 3196875 (U 33904 (X 3192187 (L [⟨1,323,4,0,15⟩,⟨1,375,4,0,15⟩]) (X 3194531 (U 32920 (L [⟨1,323,4,0,15⟩,⟨1,327,4,3,3⟩]) (U 33412 (L [⟨1,255,4,0,15⟩,⟨1,323,4,0,15⟩]) (X 3193359 (L [⟨1,255,4,0,15⟩,⟨1,323,4,0,15⟩]) (L1 1 321 1 0 15)))) (U 32920 (L1 1 321 1 0 15) (L [⟨1,317,4,3,3⟩,⟨1,225,5,2,5⟩,⟨1,297,5,0,15⟩])))) (U 34888 (X 3192187 (L1 1 315 0 0 15) (U 34396 (X 3194531 (X 3193359 (L [⟨1,255,4,0,15⟩,⟨1,323,4,0,15⟩]) (L1 1 321 1 0 15)) (L1 1 325 2 0 15)) (L [⟨1,297,5,0,15⟩,⟨1,365,5,0,15⟩,⟨1,405,5,3,3⟩,⟨1,273,6,0,15⟩,⟨1,385,6,2,5⟩]))) (L1 1 285 3 0 15))) (U 33904 (U 32920 (L1 1 325 2 0 15) (X 3201562 (L1 1 325 2 0 15) (L [⟨1,309,4,0,15⟩,⟨1,297,5,0,15⟩,⟨1,273,6,0,15⟩,⟨1,385,6,2,5⟩]))) (U 34888 (L1 1 345 3 2 5) (X 3201562 (L1 1 325 2 0 15) (L1 1 327 3 0 15))))) (L1 1 285 3 0 15)) (U 35872 (U 33904 (X 3215625 (L1 1 327 3 0 15) (U 32920 (L1 1 315 1 0 15) (X 3220312 (L [⟨1,309,4,0,15⟩,⟨1,297,5,0,15⟩,⟨1,273,6,0,15⟩,⟨1,385,6,2,5⟩]) (L1 1 315 1 0 15)))) (X 3215625 (X 3210937 (L1 1 327 3 0 15) (U 34888 (L [⟨1,305,4,2,5⟩,⟨1,309,4,0,15⟩]) (U 35380 (X 3213281 (L1 1 315 1 2 5) (L [⟨1,305,4,2,5⟩,⟨1,309,4,0,15⟩])) (X 3213281 (L1 1 319 3 0 15) (L1 1 315 1 2 5))))) (U 34888 (X 3220312 (U 34396 (L [⟨1,309,4,0,15⟩,⟨1,297,5,0,15⟩,⟨1,273,6,0,15⟩,⟨1,385,6,2,5⟩]) (L [⟨1,305,4,2,5⟩,⟨1,309,4,0,15⟩])) (L1 1 315 1 0 15)) (L [⟨1,309,4,0,15⟩,⟨1,297,5,0,15⟩,⟨1,273,6,0,15⟩,⟨3,995,6,0,15⟩])))) (U 37840 (X 3215625 (U 36856 (X 3210937 (L1 1 327 3 0 15) (L [⟨1,309,4,0,15⟩,⟨1,297,5,0,15⟩,⟨1,273,6,0,15⟩,⟨3,995,6,0,15⟩])) (L1 1 285 3 0 15)) (L [⟨1,255,4,0,15⟩,⟨1,275,5,0,15⟩,⟨1,331,5,0,15⟩])) (L1 1 285 3 0 15))))) (X 3187500 (X 3168750 (U 43744 (X 3159375 (U 41776 (U 40792 (L [⟨1,225,5,3,3⟩,⟨1,265,5,0,15⟩,⟨1,365,5,0,15⟩,⟨1,405,5,3,3⟩]) (L1 1 345 3 2 5)) (L1 1 285 3 2 5)) (L1 1 309 3 0 15)) (U 45712 (X 3159375 (L [⟨1,265,5,0,15⟩,⟨1,365,5,0,15⟩,⟨1,245,6,3,3⟩,⟨1,273,6,3,3⟩,⟨1,293,6,0,15⟩,⟨1,385,6,3,3⟩]) (L [⟨1,333,4,0,15⟩,⟨1,265,5,0,15⟩,⟨1,337,6,0,15⟩,⟨1,385,6,3,3⟩])) (X 3159375 (L [⟨1,225,4,0,15⟩,⟨1,333,4,0,15⟩]) (U 46696 (L [⟨1,333,4,0,15⟩,⟨1,265,5,0,15⟩,⟨1,273,6,3,3⟩,⟨1,385,6,3,3⟩]) (L1 1 345 3 3 3))))) (U 43744 (U 41776 (X 3178125 (L1 1 305 3 0 15) (U 40792 (L1 1 285 3 0 15) (L [⟨1,333,4,0,15⟩,⟨1,225,5,3,3⟩,⟨1,265,5,0,15⟩]))) (L1 1 305 3 0 15)) (U 45712 (X 3178125 (L [⟨1,333,4,0,15⟩,⟨1,265,5,0,15⟩,⟨1,369,6,2,5⟩,⟨1,385,6,3,3⟩]) (L1 1 325 2 0 15)) (L1 1 345 3 3 3)))) (X 3206250 (U 43744 (U 41776 (L1 1 285 3 0 15) (X 3196875 (L1 1 327 3 0 15) (L1 1 285 3 0 15))) (X 3196875 (U 45712 (L1 1 327 3 0 15) (L1 1 305 3 0 15)) (U 45712 (L [⟨1,295,4,0,15⟩,⟨1,331,5,0,15⟩,⟨1,355,5,3,3⟩]) (L [⟨1,303,4,0,15⟩,⟨1,275,5,2,5⟩,⟨1,331,5,0,15⟩])))) (U 43744 (L1 1 285 3 0 15) (U 45712 (L1 1 335 3 0 15) (X 3215625 (L1 1 335 3 0 15) (L [⟨1,255,4,2,5⟩,⟨1,339,4,0,15⟩]))))))
        )
        (
          U 39808 (X 3262500 (X 3243750 (U 35872 (X 3234375 (U 33904 (U 32920 (L [⟨1,285,4,3,3⟩,⟨1,305,4,0,15⟩]) (X 3229687 (L1 1 315 1 0 15) (L [⟨1,285,4,3,3⟩,⟨1,305,4,0,15⟩]))) (L1 1 315 1 0 15)) (U 33904 (L [⟨1,285,4,3,3⟩,⟨1,305,4,0,15⟩]) (U 34888 (L [⟨1,285,4,3,3⟩,⟨1,305,4,0,15⟩]) (L1 1 335 3 0 15)))) (U 37840 (X 3234375 (L1 1 315 1 0 15) (L1 1 335 3 0 15)) (L1 1 335 3 0 15))) (U 35872 (U 33904 (X 3253125 (L1 1 335 3 0 15) (L1 1 345 3 3 3)) (L [⟨1,285,4,3,3⟩,⟨1,305,4,0,15⟩])) (U 37840 (X 3253125 (U 36856 (X 3248437 (L1 1 335 3 0 15) (L [⟨1,255,4,0,15⟩,⟨1,339,4,0,15⟩])) (L [⟨1,255,4,0,15⟩,⟨1,339,4,0,15⟩])) (L [⟨1,255,4,0,15⟩,⟨1,339,4,0,15⟩])) (L [⟨1,255,4,0,15⟩,⟨1,339,4,0,15⟩])))) (U 35872 (X 3281250 (U 33904 (X 3271875 (U 32920 (L1 1 321 3 0 15) (L [⟨1,339,4,0,15⟩,⟨1,375,4,2,5⟩])) (L [⟨1,339,4,0,15⟩,⟨1,375,4,2,5⟩])) (X 3271875 (L1 1 333 3 0 15) (U 34888 (X 3276562 (L1 1 315 2 2 5) (X 3278906 (L [⟨1,339,4,0,15⟩,⟨1,295,5,2,5⟩,⟨1,303,5,0,15⟩]) (L1 1 330 0 1 15))) (L [⟨1,285,4,3,3⟩,⟨1,305,4,0,15⟩])))) (U 33904 (X 3290625 (U 32920 (L1 1 315 2 0 15) (X 3285937 (U 33412 (X 3283593 (L1 1 325 2 3 3) (L1 1 327 1 0 15)) (L1 1 335 3 3 3)) (L1 1 315 2 0 15))) (L1 1 315 2 0 15)) (L1 1 345 2 0 15))) (X 3281250 (U 37840 (L [⟨1,285,4,3,3⟩,⟨1,305,4,0,15⟩]) (L1 1 345 2 0 15)) (U 37840 (L1 1 345 2 0 15) (X 3290625 (L1 1 345 2 0 15) (L [⟨1,285,4,3,3⟩,⟨1,305,4,0,15⟩])))))) (X 3262500 (U 43744 (X 3243750 (L1 1 285 3 0 15) (U 41776 (X 3253125 (L [⟨1,255,4,0,15⟩,⟨1,339,4,0,15⟩]) (L1 1 345 2 0 15)) (L1 1 345 2 0 15))) (X 3243750 (U 45712 (L1 1 285 3 0 15) (L1 1 345 2 0 15)) (L1 1 285 3 0 15))) (U 43744 (X 3281250 (L [⟨1,255,4,0,15⟩,⟨1,267,6,0,15⟩,⟨1,307,6,0,15⟩,⟨1,347,6,0,15⟩,⟨1,387,6,0,15⟩]) (L [⟨1,305,4,0,15⟩,⟨1,405,4,0,15⟩])) (X 3281250 (L1 1 285 3 0 15) (U 45712 (L [⟨1,255,4,0,15⟩,⟨1,355,4,0,15⟩]) (L1 1 285 3 0 15)))))
        )
    )

private def treeHi : CTree :=
  X 3150000
    (
      X 3075000
        (
          U 55840 (X 3037500 (X 3018750 (U 51760 (X 3009375 (U 49720 (L [⟨1,309,4,1,15⟩,⟨1,345,4,1,15⟩]) (L1 1 315 2 3 3)) (U 49720 (U 48700 (X 3014062 (L1 1 315 2 3 3) (L [⟨1,345,4,1,15⟩,⟨1,325,5,3,5⟩,⟨1,317,6,3,3⟩,⟨1,333,6,1,15⟩])) (L [⟨1,345,4,1,15⟩,⟨1,325,5,3,5⟩,⟨1,317,6,3,3⟩,⟨1,365,6,1,15⟩])) (X 3014062 (L1 1 305 2 1 15) (L1 1 297 3 1 15)))) (X 3009375 (L [⟨1,255,4,1,15⟩,⟨1,291,4,1,15⟩]) (X 3014062 (U 53800 (L1 1 305 2 1 15) (L1 1 285 2 3 3)) (U 53800 (L1 1 297 3 1 15) (U 54820 (L1 1 297 3 1 15) (L1 1 285 2 3 3)))))) (X 3028125 (U 51760 (L1 1 295 3 1 15) (U 53800 (U 52780 (X 3023437 (L [⟨1,255,4,1,15⟩,⟨1,299,4,1,15⟩]) (L1 1 315 2 1 15)) (L1 1 315 2 1 15)) (L1 1 315 2 1 15))) (U 51760 (U 49720 (X 3032812 (X 3030468 (U 48700 (U 48190 (L [⟨1,345,4,1,15⟩,⟨1,245,6,1,15⟩,⟨1,261,6,3,3⟩,⟨1,317,6,3,3⟩,⟨1,365,6,1,15⟩]) (L1 1 285 3 3 5)) (L1 1 285 3 3 5)) (L1 1 305 1 1 15)) (L1 1 315 2 1 15)) (L1 1 315 2 1 15)) (L1 1 315 2 1 15)))) (X 3056250 (X 3046875 (U 51760 (L1 1 315 2 1 15) (U 53800 (U 52780 (X 3042187 (L1 1 315 2 1 15) (L1 1 309 3 1 15)) (L1 1 285 3 3 5)) (U 54820 (X 3042187 (L1 1 309 3 1 15) (L1 1 285 3 3 5)) (L [⟨1,255,4,1,15⟩,⟨1,291,4,3,3⟩])))) (U 51760 (U 49720 (L1 1 285 3 1 15) (U 50740 (X 3051562 (L1 1 295 3 3 3) (L1 1 285 3 1 15)) (L [⟨1,255,4,1,15⟩,⟨1,275,5,1,15⟩,⟨1,299,5,1,15⟩]))) (U 53800 (L [⟨1,255,4,1,15⟩,⟨1,275,5,1,15⟩,⟨1,299,5,1,15⟩]) (X 3051562 (L1 1 285 3 3 5) (L1 1 295 3 3 3))))) (U 51760 (L1 1 285 3 1 15) (X 3065625 (X 3060937 (U 53800 (X 3058593 (L [⟨1,255,4,1,15⟩,⟨1,275,5,1,15⟩,⟨1,299,5,1,15⟩]) (U 52780 (L1 1 309 2 3 3) (U 53290 (L1 1 309 2 3 3) (L1 1 295 3 3 3)))) (L1 1 295 3 3 3)) (X 3063281 (U 53800 (U 52780 (L1 1 285 3 1 15) (U 53290 (L1 1 285 3 1 15) (L1 1 303 2 3 3))) (L1 1 303 2 3 3)) (U 53800 (L1 1 285 3 1 15) (L1 1 309 2 1 15)))) (U 53800 (L1 1 285 3 1 15) (L [⟨1,297,4,1,15⟩,⟨1,333,5,3,3⟩,⟨1,245,6,1,15⟩,⟨1,357,6,3,3⟩])))))) (X 3037500 (X 3018750 (U 59920 (U 57880 (X 3009375 (L [⟨1,279,5,1,15⟩,⟨1,335,5,1,15⟩,⟨1,235,6,1,15⟩,⟨1,283,6,3,3⟩,⟨1,339,6,1,15⟩,⟨1,355,6,3,5⟩]) (L1 1 285 2 3 3)) (X 3009375 (X 3004687 (X 3002343 (X 3001171 (X 3000585 (X 3000292 (L [⟨1,265,5,1,15⟩,⟨1,273,5,3,3⟩,⟨1,293,5,1,15⟩,⟨1,333,6,3,5⟩,⟨13,3897,6,1,15⟩]) (L [⟨5,1503,4,3,3⟩,⟨1,279,5,1,15⟩,⟨1,335,5,1,15⟩])) (L1 1 301 2 1 15)) (L1 1 303 2 1 15)) (L1 1 303 2 1 15)) (L1 1 295 2 3 3)) (L1 1 315 2 1 15))) (U 61960 (X 3009375 (U 60940 (X 3004687 (U 60430 (X 3002343 (U 60175 (X 3001171 (U 60047 (X 3000585 (X 3000292 (L [⟨1,265,5,1,15⟩,⟨1,273,5,3,3⟩,⟨1,293,5,1,15⟩,⟨1,333,6,3,5⟩,⟨11,3295,6,3,5⟩]) (L1 1 301 2 1 15)) (L1 1 301 2 1 15)) (L1 1 301 2 1 15)) (L1 1 299 2 3 3)) (L1 1 303 2 1 15)) (L1 1 303 2 1 15)) (L1 1 303 2 1 15)) (L1 1 305 2 1 15)) (L1 1 315 2 1 15)) (L1 1 315 2 1 15)) (L1 1 315 2 1 15))) (X 3028125 (U 59920 (L1 1 315 2 1 15) (L [⟨1,291,4,1,15⟩,⟨1,375,4,3,3⟩])) (U 59920 (U 57880 (L1 1 295 3 1 15) (U 58900 (L1 1 295 3 1 15) (X 3032812 (L1 1 285 2 3 3) (L1 1 295 3 1 15)))) (U 61960 (U 60940 (X 3032812 (L1 1 285 2 3 3) (L1 1 295 3 1 15)) (L1 1 285 2 3 3)) (L1 1 285 2 3 3))))) (X 3056250 (X 3046875 (U 59920 (U 57880 (L [⟨1,255,4,1,15⟩,⟨1,291,4,3,3⟩]) (U 58900 (X 3042187 (L1 1 295 3 1 15) (L1 1 315 2 3 5)) (L1 1 295 3 1 15))) (L1 1 295 3 1 15)) (U 59920 (X 3051562 (U 57880 (U 56860 (L1 1 315 2 3 5) (L [⟨1,255,4,1,15⟩,⟨1,291,4,3,3⟩])) (L [⟨1,255,4,1,15⟩,⟨1,291,4,3,3⟩])) (U 57880 (L1 1 285 3 3 5) (U 58900 (U 58390 (L1 1 285 3 3 5) (X 3053906 (L1 1 307 3 1 15) (L1 1 303 2 1 15))) (L [⟨1,255,4,1,15⟩,⟨1,291,4,3,3⟩])))) (U 61960 (L [⟨1,255,4,1,15⟩,⟨1,291,4,3,3⟩]) (U 62980 (L [⟨1,291,4,3,3⟩,⟨1,375,4,3,3⟩]) (X 3051562 (L1 1 295 3 1 15) (L [⟨1,291,4,3,3⟩,⟨1,375,4,3,3⟩])))))) (X 3065625 (U 59920 (U 57880 (L1 1 295 3 3 3) (L1 1 285 3 3 5)) (U 61960 (L [⟨1,255,4,1,15⟩,⟨1,299,5,1,15⟩,⟨1,355,5,3,3⟩]) (L [⟨1,321,4,3,3⟩,⟨1,325,4,1,15⟩]))) (U 59920 (L [⟨1,297,4,1,15⟩,⟨1,325,4,1,15⟩]) (U 61960 (L [⟨1,321,4,3,3⟩,⟨1,325,4,1,15⟩]) (L1 1 295 3 3 3))))))
        )
        (
          U 55840 (X 3112500 (X 3093750 (U 51760 (U 49720 (X 3084375 (L1 1 285 3 1 15) (X 3089062 (L1 1 305 2 1 15) (U 48700 (X 3091406 (U 48190 (X 3090234 (X 3089648 (L1 1 305 2 1 15) (L [⟨1,255,4,3,3⟩,⟨7,2165,4,1,15⟩])) (L1 1 310 0 1 15)) (L [⟨1,345,4,3,5⟩,⟨1,245,6,1,15⟩,⟨1,261,6,3,3⟩,⟨1,365,6,1,15⟩,⟨7,2155,6,1,15⟩])) (L1 1 315 1 1 15)) (L [⟨1,321,4,3,3⟩,⟨1,325,4,1,15⟩])))) (L1 1 285 3 1 15)) (L1 1 285 3 1 15)) (X 3103125 (U 51760 (U 49720 (L [⟨1,325,4,1,15⟩,⟨1,345,4,3,5⟩]) (U 50740 (X 3098437 (L1 1 315 1 1 15) (L [⟨1,313,4,1,15⟩,⟨1,325,4,1,15⟩])) (L1 1 285 3 1 15))) (L1 1 285 3 1 15)) (U 51760 (X 3107812 (U 49720 (L [⟨1,325,4,1,15⟩,⟨1,345,4,3,5⟩]) (X 3105468 (U 50740 (U 50230 (L [⟨1,325,4,1,15⟩,⟨1,345,4,3,5⟩]) (L1 1 315 1 3 5)) (L1 1 315 1 3 5)) (X 3106640 (U 50740 (L [⟨1,313,4,3,5⟩,⟨1,325,4,1,15⟩]) (X 3106054 (L1 3 935 3 3 3) (U 51250 (U 50995 (L [⟨1,313,4,3,5⟩,⟨1,325,4,1,15⟩]) (U 51122 (L [⟨1,313,4,3,5⟩,⟨1,325,4,1,15⟩]) (L1 1 310 0 4 3))) (L1 1 310 0 4 3)))) (X 3107226 (X 3106933 (L [⟨1,295,4,1,15⟩,⟨5,1551,4,3,3⟩]) (U 50740 (L [⟨1,255,4,3,3⟩,⟨1,307,4,3,3⟩]) (X 3107079 (L [⟨1,325,4,1,15⟩,⟨3,931,4,1,15⟩]) (U 51250 (L [⟨1,255,4,3,3⟩,⟨1,307,4,3,3⟩]) (U 51505 (X 3107152 (L [⟨1,295,4,1,15⟩,⟨11,3417,4,1,15⟩]) (U 51377 (L [⟨1,255,4,3,3⟩,⟨1,307,4,3,3⟩]) (U 51441 (U 51409 (L [⟨1,255,4,3,3⟩,⟨1,307,4,3,3⟩]) (U 51425 (L [⟨1,295,4,1,15⟩,⟨1,307,4,3,3⟩]) (L1 3 935 3 1 15))) (L1 3 935 3 1 15)))) (L1 1 285 3 1 15)))))) (U 50740 (L [⟨1,255,4,3,3⟩,⟨1,307,4,3,3⟩]) (U 51250 (L [⟨1,255,4,3,3⟩,⟨1,307,4,3,3⟩]) (L1 3 935 3 1 15))))))) (U 49720 (L [⟨1,325,4,1,15⟩,⟨1,225,5,1,15⟩,⟨1,297,5,3,5⟩]) (X 3110156 (L [⟨1,295,4,1,15⟩,⟨1,307,4,3,3⟩]) (U 50740 (L1 1 309 2 1 15) (L1 1 305 3 3 5))))) (U 53800 (U 52780 (X 3107812 (L1 1 285 3 1 15) (L [⟨1,321,4,1,15⟩,⟨1,317,5,1,15⟩,⟨1,405,5,1,15⟩])) (L1 1 285 3 1 15)) (L1 1 285 3 1 15))))) (U 51760 (X 3131250 (X 3121875 (X 3117187 (U 49720 (U 48700 (L [⟨1,325,4,1,15⟩,⟨1,225,5,1,15⟩,⟨1,265,6,3,5⟩,⟨1,249,7,1,15⟩,⟨1,281,7,3,3⟩]) (U 49210 (X 3114843 (L1 1 315 0 3 3) (L [⟨1,321,4,1,15⟩,⟨1,325,4,1,15⟩])) (L [⟨1,321,4,1,15⟩,⟨1,325,4,1,15⟩]))) (X 3114843 (L1 1 315 0 3 3) (X 3116015 (L1 1 313 3 1 15) (X 3116601 (U 50740 (L1 1 313 3 1 15) (X 3116308 (L1 1 311 2 3 5) (X 3116454 (L1 1 312 0 4 3) (X 3116527 (L1 5 1557 3 3 3) (X 3116564 (X 3116545 (L1 3 935 0 4 15) (U 51250 (L1 7 2181 3 1 15) (U 51505 (U 51377 (L1 7 2181 3 1 15) (L1 5 1557 3 3 3)) (L1 5 1557 3 3 3)))) (L1 7 2181 3 1 15)))))) (X 3116894 (X 3116747 (U 50740 (U 50230 (L1 1 305 3 1 15) (U 50485 (L1 1 305 3 1 15) (X 3116674 (L1 7 2181 3 1 15) (L [⟨1,255,4,3,3⟩,⟨5,1559,4,1,15⟩])))) (L1 7 2181 3 1 15)) (L [⟨1,255,4,3,3⟩,⟨5,1559,4,1,15⟩])) (L1 1 311 2 1 15)))))) (U 49720 (L1 1 305 3 1 15) (U 50740 (L1 1 305 3 1 15) (X 3119531 (X 3118359 (L1 1 311 2 1 15) (L1 1 315 0 1 15)) (L1 1 315 0 1 15))))) (U 49720 (L1 1 285 3 3 3) (L1 1 305 3 1 15))) (U 49720 (X 3140625 (L1 1 285 3 3 3) (L [⟨1,225,5,1,15⟩,⟨1,297,5,1,15⟩,⟨1,333,5,1,15⟩,⟨1,405,5,1,15⟩])) (L1 1 285 3 3 3))) (X 3131250 (X 3121875 (X 3117187 (U 53800 (X 3114843 (L1 1 309 2 1 15) (X 3116015 (U 52780 (L1 1 313 3 1 15) (L1 1 309 2 1 15)) (X 3116601 (X 3116308 (L1 1 312 0 4 3) (U 52780 (U 52270 (X 3116454 (L1 1 312 0 4 3) (X 3116527 (L1 5 1557 3 3 3) (X 3116564 (L1 5 1557 3 3 3) (L1 7 2181 3 1 15)))) (L1 5 1557 3 3 3)) (U 53290 (U 53035 (L1 5 1557 3 3 3) (L1 1 311 2 3 5)) (L1 1 309 2 1 15)))) (X 3116894 (X 3116747 (L1 7 2181 3 1 15) (U 52780 (U 52270 (L [⟨1,255,4,3,3⟩,⟨5,1559,4,1,15⟩]) (L1 1 312 0 2 15)) (L1 1 312 0 2 15))) (L1 1 312 0 2 15))))) (L1 1 285 3 1 15)) (U 53800 (U 52780 (X 3119531 (X 3118359 (L1 1 311 2 1 15) (L1 1 315 0 1 15)) (L1 1 315 0 1 15)) (L1 1 315 0 1 15)) (L1 1 315 0 1 15))) (U 53800 (L1 1 305 3 1 15) (L1 1 345 3 3 3))) (U 53800 (L1 1 345 3 3 3) (X 3140625 (L1 1 345 3 3 3) (U 54820 (L1 1 325 3 3 3) (X 3145312 (L1 1 325 3 3 3) (L [⟨1,225,5,1,15⟩,⟨1,333,5,1,15⟩,⟨1,405,5,1,15⟩,⟨3,955,5,1,15⟩])))))))) (X 3112500 (X 3093750 (X 3084375 (U 59920 (U 57880 (L [⟨1,321,4,3,3⟩,⟨1,325,4,1,15⟩]) (L [⟨1,297,4,1,15⟩,⟨1,325,4,1,15⟩])) (U 61960 (L [⟨1,297,4,1,15⟩,⟨1,325,4,1,15⟩]) (L1 1 315 1 1 15))) (U 59920 (U 57880 (L1 1 285 3 1 15) (U 58900 (L1 1 285 3 1 15) (L1 1 345 3 3 3))) (L1 1 345 3 3 3))) (U 59920 (L1 1 285 3 1 15) (U 61960 (L1 1 345 3 3 3) (X 3103125 (L1 1 345 3 3 3) (U 62980 (L1 1 285 3 1 15) (X 3107812 (L1 1 303 3 3 3) (L1 1 305 2 3 3))))))) (U 59920 (X 3131250 (U 57880 (L1 1 345 3 3 3) (L1 1 285 3 1 15)) (X 3140625 (L1 1 305 3 1 15) (X 3145312 (L1 1 309 3 1 15) (U 57880 (L [⟨1,245,6,1,15⟩,⟨1,261,6,3,3⟩,⟨1,273,6,1,15⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,385,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,281,7,3,3⟩,⟨1,349,7,3,3⟩,⟨1,381,7,3,5⟩]) (X 3147656 (L1 1 309 3 1 15) (X 3148828 (L1 1 313 3 1 15) (X 3149414 (U 58900 (U 58390 (L [⟨3,947,5,1,15⟩,⟨5,1569,5,3,3⟩,⟨1,245,6,1,15⟩,⟨1,261,6,3,3⟩,⟨1,329,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,281,7,3,3⟩]) (L1 1 313 3 1 15)) (L1 1 313 3 1 15)) (U 58900 (U 58390 (L [⟨1,245,6,1,15⟩,⟨1,261,6,3,3⟩,⟨1,273,6,1,15⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,385,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,281,7,3,3⟩,⟨1,349,7,3,3⟩,⟨1,381,7,3,5⟩]) (U 58645 (L [⟨1,245,6,1,15⟩,⟨1,261,6,3,3⟩,⟨1,273,6,1,15⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,385,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,281,7,3,3⟩,⟨1,349,7,3,3⟩,⟨1,381,7,3,5⟩]) (U 58772 (L [⟨1,245,6,1,15⟩,⟨1,261,6,3,3⟩,⟨1,273,6,1,15⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,385,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,349,7,3,3⟩,⟨1,381,7,3,5⟩,⟨11,3475,7,3,5⟩]) (X 3149707 (L [⟨3,943,5,3,5⟩,⟨3,947,5,1,15⟩,⟨5,1569,5,3,3⟩,⟨1,329,6,1,15⟩,⟨1,249,7,3,5⟩,⟨11,3475,7,3,5⟩]) (X 3149853 (U 58836 (L [⟨3,943,5,3,5⟩,⟨5,1573,5,3,3⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,349,7,3,3⟩,⟨1,381,7,3,5⟩,⟨11,3475,7,3,5⟩]) (X 3149780 (U 58868 (L [⟨3,943,5,3,5⟩,⟨5,1573,5,3,3⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,349,7,3,3⟩,⟨1,381,7,3,5⟩,⟨11,3475,7,3,5⟩]) (X 3149743 (L [⟨3,943,5,3,5⟩,⟨3,947,5,1,15⟩,⟨5,1569,5,3,3⟩,⟨1,329,6,1,15⟩,⟨1,249,7,3,5⟩,⟨11,3475,7,3,5⟩]) (X 3149761 (L1 1 315 0 8 15) (X 3149770 (L1 1 315 0 8 15) (X 3149775 (X 3149772 (L1 1 315 0 8 15) (L [⟨3,943,5,3,5⟩,⟨5,1573,5,3,3⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,381,7,3,5⟩,⟨11,3475,7,3,5⟩,⟨15,4723,7,1,15⟩])) (L [⟨3,943,5,3,5⟩,⟨5,1573,5,3,3⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,381,7,3,5⟩,⟨11,3475,7,3,5⟩,⟨15,4723,7,1,15⟩])))))) (L [⟨3,943,5,3,5⟩,⟨5,1573,5,3,3⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,381,7,3,5⟩,⟨11,3475,7,3,5⟩,⟨15,4723,7,1,15⟩]))) (L [⟨1,245,6,1,15⟩,⟨1,261,6,3,3⟩,⟨1,273,6,1,15⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,385,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,381,7,3,5⟩,⟨11,3455,7,3,5⟩,⟨11,3475,7,3,5⟩])))))) (X 3149707 (L [⟨5,1569,5,3,3⟩,⟨1,245,6,1,15⟩,⟨1,261,6,3,3⟩,⟨1,273,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,385,6,1,15⟩,⟨1,249,7,3,5⟩,⟨11,3475,7,3,5⟩]) (X 3149853 (U 59410 (U 59155 (X 3149780 (U 59027 (U 58963 (X 3149743 (L [⟨3,943,5,3,5⟩,⟨3,947,5,1,15⟩,⟨5,1569,5,3,3⟩,⟨1,329,6,1,15⟩,⟨1,249,7,3,5⟩,⟨11,3475,7,3,5⟩]) (X 3149761 (L1 1 315 0 8 15) (X 3149770 (L1 1 315 0 8 15) (X 3149775 (U 58931 (X 3149772 (L1 1 315 0 8 15) (U 58915 (L [⟨3,943,5,3,5⟩,⟨5,1573,5,3,3⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,381,7,3,5⟩,⟨11,3475,7,3,5⟩,⟨15,4723,7,1,15⟩]) (U 58923 (L [⟨3,943,5,3,5⟩,⟨5,1573,5,3,3⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,381,7,3,5⟩,⟨11,3475,7,3,5⟩,⟨15,4723,7,1,15⟩]) (L [⟨3,943,5,3,5⟩,⟨5,1569,5,3,3⟩,⟨5,1573,5,3,3⟩,⟨1,329,6,1,15⟩,⟨1,249,7,3,5⟩,⟨11,3475,7,3,5⟩])))) (L [⟨3,943,5,3,5⟩,⟨5,1569,5,3,3⟩,⟨5,1573,5,3,3⟩,⟨1,329,6,1,15⟩,⟨1,249,7,3,5⟩,⟨11,3475,7,3,5⟩])) (L [⟨3,943,5,3,5⟩,⟨5,1573,5,3,3⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,381,7,3,5⟩,⟨11,3475,7,3,5⟩,⟨15,4723,7,1,15⟩]))))) (L [⟨3,943,5,3,5⟩,⟨5,1569,5,3,3⟩,⟨5,1573,5,3,3⟩,⟨1,329,6,1,15⟩,⟨1,249,7,3,5⟩,⟨11,3475,7,3,5⟩])) (L [⟨3,943,5,3,5⟩,⟨5,1569,5,3,3⟩,⟨5,1573,5,3,3⟩,⟨1,329,6,1,15⟩,⟨1,249,7,3,5⟩,⟨11,3475,7,3,5⟩])) (L [⟨3,943,5,3,5⟩,⟨5,1573,5,3,3⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,381,7,3,5⟩,⟨11,3475,7,3,5⟩,⟨15,4723,7,1,15⟩])) (X 3149780 (L [⟨3,943,5,3,5⟩,⟨5,1569,5,3,3⟩,⟨5,1573,5,3,3⟩,⟨1,329,6,1,15⟩,⟨1,249,7,3,5⟩,⟨11,3475,7,3,5⟩]) (U 59282 (L [⟨3,943,5,3,5⟩,⟨5,1573,5,3,3⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,381,7,3,5⟩,⟨11,3475,7,3,5⟩,⟨15,4723,7,1,15⟩]) (U 59346 (L [⟨3,943,5,3,5⟩,⟨5,1573,5,3,3⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,381,7,3,5⟩,⟨11,3475,7,3,5⟩,⟨15,4723,7,1,15⟩]) (L [⟨3,943,5,3,5⟩,⟨5,1569,5,3,3⟩,⟨5,1573,5,3,3⟩,⟨1,329,6,1,15⟩,⟨1,249,7,3,5⟩,⟨11,3475,7,3,5⟩]))))) (L [⟨3,943,5,3,5⟩,⟨5,1569,5,3,3⟩,⟨5,1573,5,3,3⟩,⟨1,329,6,1,15⟩,⟨1,249,7,3,5⟩,⟨11,3475,7,3,5⟩])) (L [⟨1,245,6,1,15⟩,⟨1,261,6,3,3⟩,⟨1,273,6,1,15⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,385,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,381,7,3,5⟩,⟨11,3475,7,3,5⟩,⟨15,4723,7,1,15⟩]))))))))))) (X 3131250 (L1 1 285 3 1 15) (U 61960 (X 3140625 (L1 1 285 3 1 15) (U 60940 (X 3145312 (L1 1 285 3 1 15) (U 60430 (X 3147656 (L1 1 285 3 1 15) (U 60175 (X 3148828 (L1 1 285 3 1 15) (U 60047 (X 3149414 (L1 1 305 3 1 15) (X 3149707 (L1 1 305 3 1 15) (X 3149853 (L1 1 309 3 1 15) (L [⟨1,245,6,1,15⟩,⟨1,261,6,3,3⟩,⟨1,273,6,1,15⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,385,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,381,7,3,5⟩,⟨11,3475,7,3,5⟩,⟨15,4723,7,1,15⟩])))) (L1 1 285 3 1 15))) (L1 1 285 3 1 15))) (L1 1 285 3 1 15))) (L1 1 285 3 1 15))) (L1 1 285 3 1 15)))))
        )
    )
    (
      X 3225000
        (
          U 55840 (X 3187500 (U 51760 (X 3168750 (U 49720 (X 3159375 (L [⟨1,225,5,1,15⟩,⟨1,297,5,1,15⟩,⟨1,333,5,1,15⟩,⟨1,405,5,1,15⟩]) (L1 1 345 3 3 3)) (L1 1 345 3 3 3)) (X 3178125 (U 49720 (L1 1 345 3 3 3) (L1 1 325 3 1 15)) (X 3182812 (U 49720 (L1 1 325 3 1 15) (U 50740 (L1 1 325 3 1 15) (X 3180468 (L1 1 315 0 1 15) (X 3181640 (L1 1 315 0 1 15) (L1 1 319 2 1 15))))) (U 49720 (U 48700 (L [⟨1,305,4,1,15⟩,⟨1,405,5,1,15⟩,⟨1,365,6,3,5⟩,⟨1,349,7,3,3⟩,⟨1,381,7,1,15⟩]) (U 49210 (X 3185156 (L [⟨1,305,4,1,15⟩,⟨1,309,4,1,15⟩]) (L1 1 315 0 3 3)) (L [⟨1,305,4,1,15⟩,⟨1,309,4,1,15⟩]))) (X 3185156 (X 3183984 (X 3183398 (X 3183105 (L1 1 318 0 2 15) (X 3183251 (L [⟨1,327,4,1,15⟩,⟨5,1591,4,1,15⟩]) (U 50740 (U 50230 (L1 1 317 3 1 15) (U 50485 (L1 1 325 3 1 15) (X 3183324 (L [⟨1,327,4,1,15⟩,⟨5,1591,4,1,15⟩]) (L1 7 2229 3 1 15)))) (L1 7 2229 3 1 15)))) (U 50740 (L1 1 317 3 1 15) (X 3183691 (X 3183544 (X 3183471 (X 3183434 (L1 7 2229 3 1 15) (X 3183452 (U 51250 (L1 7 2229 3 1 15) (U 51505 (L1 7 2229 3 1 15) (L1 5 1593 3 3 3))) (L1 3 955 0 4 15))) (L1 5 1593 3 3 3)) (L1 1 318 0 4 3)) (L1 1 319 2 3 5)))) (L1 1 317 3 1 15)) (L1 1 315 0 3 3)))))) (X 3168750 (U 53800 (L1 1 285 3 3 3) (X 3159375 (U 54820 (L1 1 285 3 3 3) (X 3154687 (L [⟨1,225,5,1,15⟩,⟨1,297,5,1,15⟩,⟨1,405,5,1,15⟩,⟨3,935,5,1,15⟩]) (L1 1 285 3 3 3))) (L1 1 285 3 3 3))) (X 3178125 (U 53800 (L1 1 325 3 1 15) (L1 1 285 3 3 3)) (X 3182812 (U 53800 (U 52780 (X 3180468 (L1 1 315 0 1 15) (X 3181640 (L1 1 315 0 1 15) (L1 1 319 2 1 15))) (L1 1 315 0 1 15)) (L1 1 315 0 1 15)) (U 53800 (X 3185156 (X 3183984 (X 3183398 (X 3183105 (L1 1 318 0 2 15) (X 3183251 (U 52780 (U 52270 (L [⟨1,255,4,3,3⟩,⟨5,1591,4,1,15⟩]) (L1 1 318 0 2 15)) (L1 1 318 0 2 15)) (L1 7 2229 3 1 15))) (X 3183691 (U 52780 (U 52270 (X 3183544 (X 3183471 (X 3183434 (L1 7 2229 3 1 15) (L1 5 1593 3 3 3)) (L1 5 1593 3 3 3)) (L1 1 318 0 4 3)) (L1 5 1593 3 3 3)) (U 53290 (U 53035 (L1 5 1593 3 3 3) (L1 1 319 2 3 5)) (L1 1 319 2 3 5))) (L1 1 318 0 4 3))) (U 52780 (L1 1 317 3 1 15) (L1 1 321 2 1 15))) (L1 1 321 2 1 15)) (L1 1 345 3 1 15)))))) (X 3206250 (X 3196875 (U 51760 (X 3192187 (U 49720 (L [⟨1,305,4,1,15⟩,⟨1,333,5,3,5⟩,⟨1,405,5,1,15⟩]) (X 3189843 (U 50740 (L1 1 321 2 1 15) (L1 1 325 3 3 5)) (L [⟨1,323,4,3,3⟩,⟨1,335,4,1,15⟩]))) (U 49720 (L [⟨1,285,4,3,5⟩,⟨1,305,4,1,15⟩]) (X 3194531 (X 3193359 (X 3192773 (U 50740 (L [⟨1,323,4,3,3⟩,⟨1,335,4,1,15⟩]) (U 51250 (L [⟨1,323,4,3,3⟩,⟨1,335,4,1,15⟩]) (L1 3 955 3 1 15))) (X 3193066 (U 50740 (L [⟨1,323,4,3,3⟩,⟨1,335,4,1,15⟩]) (X 3192919 (U 51250 (L [⟨1,323,4,3,3⟩,⟨1,335,4,1,15⟩]) (U 51505 (X 3192846 (U 51377 (L [⟨1,323,4,3,3⟩,⟨1,335,4,1,15⟩]) (U 51441 (U 51409 (L [⟨1,323,4,3,3⟩,⟨1,335,4,1,15⟩]) (L1 3 955 3 1 15)) (L1 3 955 3 1 15))) (L [⟨1,335,4,1,15⟩,⟨11,3513,4,1,15⟩])) (L1 1 345 3 1 15))) (L [⟨1,305,4,1,15⟩,⟨3,959,4,1,15⟩]))) (L [⟨1,305,4,1,15⟩,⟨3,959,4,1,15⟩]))) (U 50740 (L [⟨1,305,4,1,15⟩,⟨1,317,4,3,5⟩]) (X 3193945 (U 51250 (U 50995 (L [⟨1,305,4,1,15⟩,⟨1,317,4,3,5⟩]) (U 51122 (L [⟨1,305,4,1,15⟩,⟨1,317,4,3,5⟩]) (L1 1 320 0 4 3))) (L1 1 320 0 4 3)) (L1 3 955 3 3 3)))) (U 50740 (U 50230 (L [⟨1,285,4,3,5⟩,⟨1,305,4,1,15⟩]) (L1 1 315 1 3 5)) (L1 1 315 1 3 5))))) (U 53800 (U 52780 (X 3192187 (L [⟨1,309,4,1,15⟩,⟨1,225,5,1,15⟩,⟨1,313,5,1,15⟩]) (L1 1 345 3 1 15)) (L1 1 345 3 1 15)) (L1 1 345 3 1 15))) (U 51760 (U 49720 (L [⟨1,285,4,3,5⟩,⟨1,305,4,1,15⟩]) (U 50740 (X 3201562 (L [⟨1,305,4,1,15⟩,⟨1,317,4,1,15⟩]) (L1 1 315 1 1 15)) (L1 1 345 3 1 15))) (L1 1 345 3 1 15))) (U 51760 (U 49720 (X 3215625 (X 3210937 (U 48700 (X 3208593 (L1 1 315 1 1 15) (U 48190 (X 3209765 (L1 1 320 0 1 15) (X 3210351 (L [⟨1,335,4,1,15⟩,⟨7,2245,4,1,15⟩]) (L1 1 325 2 1 15))) (L [⟨1,285,4,3,5⟩,⟨1,265,6,1,15⟩,⟨1,273,6,3,3⟩,⟨1,385,6,1,15⟩,⟨7,2255,6,1,15⟩]))) (L [⟨1,285,4,3,5⟩,⟨1,305,4,1,15⟩])) (L1 1 325 2 1 15)) (L1 1 345 3 1 15)) (L1 1 345 3 1 15)) (L1 1 345 3 1 15)))) (X 3187500 (U 59920 (X 3168750 (X 3159375 (X 3154687 (U 57880 (L [⟨1,245,6,1,15⟩,⟨1,261,6,3,3⟩,⟨1,273,6,1,15⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,385,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,281,7,3,3⟩,⟨1,349,7,3,3⟩,⟨1,381,7,3,5⟩]) (X 3152343 (X 3151171 (X 3150585 (U 58900 (U 58390 (L [⟨1,245,6,1,15⟩,⟨1,261,6,3,3⟩,⟨1,273,6,1,15⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,385,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,281,7,3,3⟩,⟨1,349,7,3,3⟩,⟨1,381,7,3,5⟩]) (U 58645 (L [⟨1,245,6,1,15⟩,⟨1,261,6,3,3⟩,⟨1,273,6,1,15⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,385,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,281,7,3,3⟩,⟨1,349,7,3,3⟩,⟨1,381,7,3,5⟩]) (U 58772 (L [⟨1,245,6,1,15⟩,⟨1,261,6,3,3⟩,⟨1,273,6,1,15⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,385,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,281,7,3,3⟩,⟨1,381,7,3,5⟩,⟨11,3455,7,3,5⟩]) (X 3150292 (X 3150146 (L [⟨1,245,6,1,15⟩,⟨1,261,6,3,3⟩,⟨1,273,6,1,15⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,385,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,381,7,3,5⟩,⟨11,3455,7,3,5⟩,⟨11,3475,7,3,5⟩]) (U 58836 (L [⟨3,947,5,3,5⟩,⟨5,1577,5,3,3⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,281,7,3,3⟩,⟨1,381,7,3,5⟩,⟨11,3455,7,3,5⟩]) (X 3150219 (L [⟨3,947,5,3,5⟩,⟨5,1577,5,3,3⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,381,7,3,5⟩,⟨11,3455,7,3,5⟩,⟨15,4727,7,1,15⟩]) (U 58868 (L [⟨3,947,5,3,5⟩,⟨5,1577,5,3,3⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,281,7,3,3⟩,⟨1,381,7,3,5⟩,⟨11,3455,7,3,5⟩]) (X 3150255 (X 3150237 (X 3150228 (L [⟨3,947,5,3,5⟩,⟨5,1577,5,3,3⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,381,7,3,5⟩,⟨11,3455,7,3,5⟩,⟨15,4727,7,1,15⟩]) (L1 1 315 0 8 15)) (L1 1 315 0 8 15)) (L [⟨3,943,5,1,15⟩,⟨3,947,5,3,5⟩,⟨5,1581,5,3,3⟩,⟨1,301,6,1,15⟩,⟨1,381,7,3,5⟩,⟨11,3455,7,3,5⟩])))))) (L [⟨3,943,5,1,15⟩,⟨3,947,5,3,5⟩,⟨5,1581,5,3,3⟩,⟨1,301,6,1,15⟩,⟨1,381,7,3,5⟩,⟨11,3455,7,3,5⟩]))))) (X 3150292 (X 3150146 (L [⟨1,245,6,1,15⟩,⟨1,261,6,3,3⟩,⟨1,273,6,1,15⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,385,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,381,7,3,5⟩,⟨11,3455,7,3,5⟩,⟨15,4727,7,1,15⟩]) (U 59410 (U 59155 (X 3150219 (L [⟨3,947,5,3,5⟩,⟨5,1577,5,3,3⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,381,7,3,5⟩,⟨11,3455,7,3,5⟩,⟨15,4727,7,1,15⟩]) (U 59027 (U 58963 (X 3150255 (X 3150237 (X 3150228 (X 3150223 (L [⟨3,947,5,3,5⟩,⟨5,1577,5,3,3⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,381,7,3,5⟩,⟨11,3455,7,3,5⟩,⟨15,4727,7,1,15⟩]) (U 58931 (U 58915 (L [⟨3,947,5,3,5⟩,⟨5,1577,5,3,3⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,381,7,3,5⟩,⟨11,3455,7,3,5⟩,⟨15,4727,7,1,15⟩]) (U 58923 (L [⟨3,947,5,3,5⟩,⟨5,1577,5,3,3⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,381,7,3,5⟩,⟨11,3455,7,3,5⟩,⟨15,4727,7,1,15⟩]) (U 58927 (L [⟨3,947,5,3,5⟩,⟨5,1577,5,3,3⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,381,7,3,5⟩,⟨11,3455,7,3,5⟩,⟨15,4727,7,1,15⟩]) (U 58929 (X 3150225 (L [⟨3,947,5,3,5⟩,⟨5,1577,5,3,3⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,381,7,3,5⟩,⟨11,3455,7,3,5⟩,⟨15,4727,7,1,15⟩]) (L [⟨3,947,5,3,5⟩,⟨5,1577,5,3,3⟩,⟨5,1581,5,3,3⟩,⟨1,301,6,1,15⟩,⟨1,381,7,3,5⟩,⟨11,3455,7,3,5⟩])) (L [⟨3,947,5,3,5⟩,⟨5,1577,5,3,3⟩,⟨5,1581,5,3,3⟩,⟨1,301,6,1,15⟩,⟨1,381,7,3,5⟩,⟨11,3455,7,3,5⟩]))))) (L [⟨3,947,5,3,5⟩,⟨5,1577,5,3,3⟩,⟨5,1581,5,3,3⟩,⟨1,301,6,1,15⟩,⟨1,381,7,3,5⟩,⟨11,3455,7,3,5⟩]))) (L1 1 315 0 8 15)) (L1 1 315 0 8 15)) (L [⟨3,943,5,1,15⟩,⟨3,947,5,3,5⟩,⟨5,1581,5,3,3⟩,⟨1,301,6,1,15⟩,⟨1,381,7,3,5⟩,⟨11,3455,7,3,5⟩])) (L [⟨3,947,5,3,5⟩,⟨5,1577,5,3,3⟩,⟨5,1581,5,3,3⟩,⟨1,301,6,1,15⟩,⟨1,381,7,3,5⟩,⟨11,3455,7,3,5⟩])) (L [⟨3,947,5,3,5⟩,⟨5,1577,5,3,3⟩,⟨5,1581,5,3,3⟩,⟨1,301,6,1,15⟩,⟨1,381,7,3,5⟩,⟨11,3455,7,3,5⟩]))) (X 3150219 (U 59282 (L [⟨3,947,5,3,5⟩,⟨5,1577,5,3,3⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,381,7,3,5⟩,⟨11,3455,7,3,5⟩,⟨15,4727,7,1,15⟩]) (U 59346 (L [⟨3,947,5,3,5⟩,⟨5,1577,5,3,3⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,381,7,3,5⟩,⟨11,3455,7,3,5⟩,⟨15,4727,7,1,15⟩]) (L [⟨3,947,5,3,5⟩,⟨5,1577,5,3,3⟩,⟨5,1581,5,3,3⟩,⟨1,301,6,1,15⟩,⟨1,381,7,3,5⟩,⟨11,3455,7,3,5⟩]))) (L [⟨3,947,5,3,5⟩,⟨5,1577,5,3,3⟩,⟨5,1581,5,3,3⟩,⟨1,301,6,1,15⟩,⟨1,381,7,3,5⟩,⟨11,3455,7,3,5⟩]))) (L [⟨3,947,5,3,5⟩,⟨5,1577,5,3,3⟩,⟨5,1581,5,3,3⟩,⟨1,301,6,1,15⟩,⟨1,381,7,3,5⟩,⟨11,3455,7,3,5⟩]))) (L [⟨5,1581,5,3,3⟩,⟨1,245,6,1,15⟩,⟨1,261,6,3,3⟩,⟨1,273,6,1,15⟩,⟨1,301,6,1,15⟩,⟨1,385,6,1,15⟩,⟨1,381,7,3,5⟩,⟨11,3455,7,3,5⟩]))) (U 58900 (U 58390 (L [⟨3,943,5,1,15⟩,⟨5,1581,5,3,3⟩,⟨1,273,6,1,15⟩,⟨1,301,6,1,15⟩,⟨1,385,6,1,15⟩,⟨1,349,7,3,3⟩,⟨1,381,7,3,5⟩]) (L1 1 317 3 1 15)) (L1 1 317 3 1 15))) (L1 1 317 3 1 15)) (L1 1 321 3 1 15))) (L1 1 321 3 1 15)) (L1 1 325 3 1 15)) (U 57880 (L1 1 285 3 3 3) (L1 1 345 3 1 15))) (X 3168750 (U 61960 (X 3159375 (U 60940 (X 3154687 (U 60430 (X 3152343 (U 60175 (X 3151171 (U 60047 (X 3150585 (X 3150292 (X 3150146 (L [⟨1,245,6,1,15⟩,⟨1,261,6,3,3⟩,⟨1,273,6,1,15⟩,⟨1,301,6,1,15⟩,⟨1,329,6,1,15⟩,⟨1,385,6,1,15⟩,⟨1,249,7,3,5⟩,⟨1,381,7,3,5⟩,⟨11,3455,7,3,5⟩,⟨15,4727,7,1,15⟩]) (L1 1 317 3 1 15)) (L1 1 317 3 1 15)) (L1 1 317 3 1 15)) (L1 1 317 3 1 15)) (L1 1 317 3 1 15)) (L1 1 317 3 1 15)) (L1 1 313 3 3 3)) (L1 1 321 3 1 15)) (L1 1 321 3 1 15)) (L1 1 321 3 1 15)) (L1 1 345 3 1 15)) (L1 1 345 3 1 15)) (L1 1 345 3 1 15))) (X 3206250 (U 59920 (L1 1 345 3 1 15) (U 61960 (L1 1 285 3 3 3) (X 3196875 (U 62980 (L1 1 345 3 1 15) (X 3192187 (L1 1 325 2 3 3) (L1 1 327 3 3 3))) (L1 1 285 3 3 3)))) (X 3215625 (U 59920 (U 57880 (L1 1 345 3 1 15) (U 58900 (L1 1 345 3 1 15) (L1 1 285 3 3 3))) (L1 1 285 3 3 3)) (U 59920 (U 57880 (L [⟨1,305,4,1,15⟩,⟨1,309,4,3,3⟩]) (L [⟨1,305,4,1,15⟩,⟨1,333,4,1,15⟩])) (U 61960 (L [⟨1,305,4,1,15⟩,⟨1,333,4,1,15⟩]) (L1 1 315 1 1 15))))))
        )
        (
          U 55840 (X 3262500 (X 3243750 (U 51760 (L1 1 345 3 1 15) (X 3234375 (U 53800 (L1 1 345 3 1 15) (L [⟨1,333,4,1,15⟩,⟨1,297,5,3,3⟩,⟨1,273,6,3,3⟩,⟨1,385,6,1,15⟩])) (X 3239062 (X 3236718 (U 53800 (L1 1 345 3 1 15) (L1 1 321 2 1 15)) (U 53800 (U 52780 (L1 1 345 3 1 15) (U 53290 (L1 1 345 3 1 15) (L [⟨1,285,4,3,5⟩,⟨1,265,6,1,15⟩,⟨1,273,6,3,3⟩,⟨1,385,6,1,15⟩,⟨5,1629,6,3,3⟩]))) (L1 1 327 2 3 3))) (U 53800 (X 3241406 (U 52780 (L1 1 321 2 3 3) (U 53290 (L1 1 321 2 3 3) (L1 1 335 3 3 3))) (L [⟨1,375,4,1,15⟩,⟨1,331,5,1,15⟩,⟨1,355,5,1,15⟩])) (L1 1 335 3 3 3))))) (X 3253125 (U 51760 (U 49720 (L1 1 345 3 1 15) (U 50740 (X 3248437 (L1 1 345 3 1 15) (L1 1 335 3 3 3)) (L [⟨1,375,4,1,15⟩,⟨1,331,5,1,15⟩,⟨1,355,5,1,15⟩]))) (U 53800 (L [⟨1,375,4,1,15⟩,⟨1,331,5,1,15⟩,⟨1,355,5,1,15⟩]) (X 3248437 (L1 1 335 3 3 3) (L1 1 345 3 3 5)))) (U 51760 (L1 1 315 2 1 15) (U 53800 (U 52780 (X 3257812 (L1 1 321 3 1 15) (L1 1 315 2 1 15)) (L1 1 321 3 1 15)) (U 54820 (X 3257812 (L1 1 345 3 3 5) (L1 1 321 3 1 15)) (L [⟨1,339,4,3,3⟩,⟨1,375,4,1,15⟩])))))) (X 3281250 (X 3271875 (U 51760 (U 49720 (X 3267187 (L1 1 315 2 1 15) (X 3269531 (L1 1 325 1 1 15) (U 48700 (U 48190 (L [⟨1,285,4,1,15⟩,⟨1,265,6,1,15⟩,⟨1,313,6,3,3⟩,⟨1,369,6,3,3⟩,⟨1,385,6,1,15⟩]) (L1 1 345 3 3 5)) (L1 1 333 3 3 3)))) (L1 1 315 2 1 15)) (L1 1 315 2 1 15)) (U 51760 (L1 1 335 3 1 15) (U 53800 (U 52780 (X 3276562 (L1 1 315 2 1 15) (L [⟨1,331,4,1,15⟩,⟨1,375,4,1,15⟩])) (L1 1 315 2 1 15)) (L1 1 315 2 1 15)))) (U 51760 (X 3290625 (U 49720 (U 48700 (X 3285937 (L [⟨1,285,4,1,15⟩,⟨1,305,5,3,5⟩,⟨1,297,6,1,15⟩,⟨1,313,6,3,3⟩]) (L1 1 315 2 3 3)) (L [⟨1,285,4,1,15⟩,⟨1,305,5,3,5⟩,⟨1,265,6,1,15⟩,⟨1,313,6,3,3⟩])) (X 3285937 (L1 1 333 3 1 15) (L1 1 325 2 1 15))) (U 49720 (L [⟨1,285,4,1,15⟩,⟨1,321,4,1,15⟩]) (L1 1 315 2 3 3))) (X 3290625 (X 3285937 (U 53800 (L1 1 333 3 1 15) (U 54820 (L1 1 333 3 1 15) (L1 1 315 2 1 15))) (U 53800 (L1 1 325 2 1 15) (L1 1 345 2 3 3))) (L [⟨1,339,4,1,15⟩,⟨1,375,4,1,15⟩]))))) (X 3262500 (X 3243750 (X 3234375 (U 59920 (L [⟨1,305,4,1,15⟩,⟨1,333,4,1,15⟩]) (U 61960 (L [⟨1,305,4,1,15⟩,⟨1,309,4,3,3⟩]) (L1 1 285 3 3 3))) (U 59920 (U 57880 (L1 1 335 3 3 3) (L1 1 345 3 3 5)) (U 61960 (L [⟨1,255,4,3,3⟩,⟨1,275,5,3,3⟩,⟨1,331,5,1,15⟩]) (L [⟨1,305,4,1,15⟩,⟨1,309,4,3,3⟩])))) (X 3253125 (U 59920 (X 3248437 (U 57880 (L1 1 345 3 3 5) (U 58900 (U 58390 (L1 1 345 3 3 5) (X 3246093 (L1 1 321 2 3 3) (L1 1 323 3 1 15))) (L [⟨1,255,4,3,3⟩,⟨1,339,4,3,3⟩]))) (U 57880 (U 56860 (L1 1 315 2 3 5) (L [⟨1,255,4,3,3⟩,⟨1,339,4,3,3⟩])) (L [⟨1,255,4,3,3⟩,⟨1,339,4,3,3⟩]))) (U 61960 (L [⟨1,255,4,3,3⟩,⟨1,339,4,3,3⟩]) (U 62980 (L [⟨1,255,4,3,3⟩,⟨1,339,4,3,3⟩]) (X 3248437 (L [⟨1,255,4,3,3⟩,⟨1,339,4,3,3⟩]) (L1 1 335 3 1 15))))) (U 59920 (U 57880 (L [⟨1,339,4,3,3⟩,⟨1,375,4,1,15⟩]) (U 58900 (X 3257812 (L1 1 315 2 3 5) (L1 1 321 3 1 15)) (L1 1 335 3 1 15))) (L1 1 335 3 1 15)))) (X 3281250 (X 3271875 (U 59920 (U 57880 (L1 1 335 3 1 15) (U 58900 (L1 1 335 3 1 15) (X 3267187 (L1 1 321 3 1 15) (L1 1 345 2 3 3)))) (U 61960 (U 60940 (X 3267187 (L1 1 321 3 1 15) (L1 1 345 2 3 3)) (L1 1 345 2 3 3)) (L1 1 345 2 3 3))) (U 59920 (L1 1 315 2 1 15) (L [⟨1,255,4,3,3⟩,⟨1,339,4,1,15⟩]))) (U 59920 (U 57880 (X 3290625 (L1 1 345 2 3 3) (L [⟨1,295,5,1,15⟩,⟨1,303,5,3,3⟩,⟨1,275,6,3,5⟩,⟨1,291,6,1,15⟩,⟨1,347,6,3,3⟩,⟨1,395,6,1,15⟩])) (X 3290625 (L1 1 315 2 1 15) (X 3295312 (L1 1 325 2 1 15) (X 3297656 (L1 1 325 2 1 15) (X 3298828 (L1 1 327 2 1 15) (X 3299414 (L1 1 329 2 1 15) (X 3299707 (L [⟨5,1647,4,3,3⟩,⟨1,295,5,1,15⟩,⟨1,303,5,3,3⟩]) (L [⟨1,309,5,1,15⟩,⟨1,337,5,1,15⟩,⟨1,365,5,1,15⟩,⟨1,265,6,1,15⟩,⟨13,4293,6,1,15⟩])))))))) (U 61960 (X 3290625 (L1 1 315 2 1 15) (U 60940 (X 3295312 (L1 1 315 2 1 15) (U 60430 (X 3297656 (L1 1 315 2 1 15) (U 60175 (X 3298828 (L1 1 315 2 1 15) (U 60047 (X 3299414 (L1 1 315 2 1 15) (X 3299707 (L1 1 325 2 1 15) (L [⟨1,309,5,1,15⟩,⟨1,337,5,1,15⟩,⟨1,365,5,1,15⟩,⟨1,265,6,1,15⟩,⟨11,3635,6,3,5⟩]))) (L1 1 315 2 1 15))) (L1 1 315 2 1 15))) (L1 1 315 2 1 15))) (L1 1 315 2 1 15))) (L1 1 315 2 1 15)))))
        )
    )

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
private theorem treeLo_ok : checkTree 3000000 3300000 31936 47680 treeLo = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
private theorem treeHi_ok : checkTree 3000000 3300000 47680 64000 treeHi = true := by
  decide +kernel

end OMA.P_oeis_a373443_H1

theorem OMA.solution : OMA.R_oeis_a373443_R2_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro x u k r hxlo hxhi hulo huhi hk he hr h8
  have hSxlo : (3000000 : Real) ≤ (OMA.P_oeis_a373443_H1.S : Real) * x := by
    norm_num [OMA.P_oeis_a373443_H1.S]; linarith
  have hSxhi : (OMA.P_oeis_a373443_H1.S : Real) * x ≤ (3300000 : Real) := by
    norm_num [OMA.P_oeis_a373443_H1.S]; linarith
  by_cases hu : 1000 * u ≤ (47680 : Real)
  · exact OMA.P_oeis_a373443_H1.checkTree_sound _ hSxlo hSxhi (by norm_num; exact hulo) hu hk he hr h8
      OMA.P_oeis_a373443_H1.treeLo_ok
  · exact OMA.P_oeis_a373443_H1.checkTree_sound _ hSxlo hSxhi (le_of_not_ge hu) (by norm_num; linarith) hk he hr h8
      OMA.P_oeis_a373443_H1.treeHi_ok
