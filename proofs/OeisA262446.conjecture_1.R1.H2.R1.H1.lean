import OMAReductions.R_OeisA262446_conjecture_1_R1_H2_R1

/-!
# OeisA262446.conjecture_1.R1.H2.R1.H1

The single case `n = 3001`. Here `T(3001) + 1 = 4504502`, `T(3000) + 1 = 4501501` and
`T(49) + 1 = 1226`. There are exactly 200 primes in `(4501501, 4504502]` and exactly 200 primes
up to `1226`, so `b(3001) = b(3000) + b(49)`. The pair `k = 49, m = 3000` is counted, and
a(3001) ≥ 1.

Both prime counts are checked by the kernel with trial division (`isP` below), counted by the
structural recursion `cnt`, which `count_eq_cnt` proves equal to `Nat.count`. The counts go in
blocks of 100, one declaration each, joined by `cnt_add`, so that no single kernel check grows large. `isP_iff` proves that
`isP x = true` is equivalent to `Nat.Prime x` for every `x < 2123 * 2123 = 4507129`, which covers
both ranges.
-/

namespace OeisA262446Step3001

/-- Trial division: `true` iff no `m` with `d ≤ m < d + f` and `m * m ≤ x` divides `x`. -/
def nd (x : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, d => if x < d * d then true else if x % d = 0 then false else nd x f (d + 1)

theorem nd_iff (x : ℕ) :
    ∀ f d, nd x f d = true ↔ ∀ m, d ≤ m → m < d + f → m * m ≤ x → ¬ m ∣ x := by
  intro f
  induction f with
  | zero =>
    intro d
    simp only [nd, true_iff]
    intro m h1 h2
    exfalso
    omega
  | succ f ih =>
    intro d
    by_cases hx : x < d * d
    · simp only [nd, hx, if_true, true_iff]
      intro m hm _ hmm
      have : d * d ≤ m * m := Nat.mul_le_mul hm hm
      exfalso
      omega
    · by_cases hd : x % d = 0
      · simp only [nd, hx, hd, if_false, if_true, Bool.false_eq_true, false_iff, not_forall,
          not_not]
        exact ⟨d, le_refl d, by omega, by omega, Nat.dvd_of_mod_eq_zero hd⟩
      · simp only [nd, hx, hd, if_false]
        rw [ih]
        constructor
        · intro h m hm1 hm2 hmm
          rcases Nat.eq_or_lt_of_le hm1 with rfl | hlt
          · exact fun hdv => hd (Nat.mod_eq_zero_of_dvd hdv)
          · exact h m hlt (by omega) hmm
        · intro h m hm1 hm2 hmm
          exact h m (by omega) (by omega) hmm

/-- Primality by trial division up to `2122`, valid below `2123 * 2123`. -/
def isP (x : ℕ) : Bool := decide (2 ≤ x) && nd x 2121 2

theorem isP_iff (x : ℕ) (hx : x < 2123 * 2123) : Nat.Prime x ↔ isP x = true := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq, nd_iff]
  constructor
  · intro hp
    refine ⟨hp.two_le, fun m hm1 _ hmm hdv => ?_⟩
    rcases hp.eq_one_or_self_of_dvd m hdv with h | h
    · omega
    · subst h
      have : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm1
      omega
  · rintro ⟨h2, h⟩
    rw [Nat.prime_def_le_sqrt]
    refine ⟨h2, fun m hm1 hm2 hdv => h m hm1 ?_ (Nat.le_sqrt.mp hm2) hdv⟩
    have hmm : m * m ≤ x := Nat.le_sqrt.mp hm2
    by_contra hc
    have h3 : 2123 ≤ m := by omega
    have : 2123 * 2123 ≤ m * m := Nat.mul_le_mul h3 h3
    omega

/-- Counts `k < n` with `g k = true`, by plain structural recursion (no Finset layer). -/
def cnt (g : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => cnt g n + (if g n then 1 else 0)

theorem count_eq_cnt (p : ℕ → Prop) [DecidablePred p] (g : ℕ → Bool) :
    ∀ n, (∀ k, k < n → (p k ↔ g k = true)) → Nat.count p n = cnt g n := by
  intro n
  induction n with
  | zero => intro _; simp [cnt]
  | succ n ih =>
    intro h
    rw [Nat.count_succ, cnt, ih (fun k hk => h k (by omega))]
    by_cases hp : p n
    · have hg : g n = true := (h n (by omega)).mp hp
      simp [hp, hg]
    · have hg : g n = false := by
        cases hgn : g n
        · rfl
        · exact absurd ((h n (by omega)).mpr hgn) hp
      simp [hp, hg]

theorem cnt_add (g : ℕ → Bool) (m : ℕ) :
    ∀ n, cnt g (m + n) = cnt g m + cnt (fun k => g (m + k)) n
  | 0 => by simp [cnt]
  | n + 1 => by
    have h := cnt_add g m n
    show cnt g (m + n) + (if g (m + n) then 1 else 0) =
      cnt g m + (cnt (fun k => g (m + k)) n + (if g (m + n) then 1 else 0))
    rw [h, Nat.add_assoc]

/-- The top range, shifted to start at `0`. -/
def G (k : ℕ) : Bool := isP (4501502 + k)

/- Each block of 100 is its own declaration, so each kernel check stays small. -/

theorem top_s1 : cnt G 100 = 4 := by decide +kernel
theorem top_b1 : cnt (fun k => G (100 + k)) 100 = 5 := by decide +kernel
theorem top_s2 : cnt G 200 = 9 := by
  rw [show (200 : ℕ) = 100 + 100 from rfl, cnt_add, top_s1, top_b1]
theorem top_b2 : cnt (fun k => G (200 + k)) 100 = 4 := by decide +kernel
theorem top_s3 : cnt G 300 = 13 := by
  rw [show (300 : ℕ) = 200 + 100 from rfl, cnt_add, top_s2, top_b2]
theorem top_b3 : cnt (fun k => G (300 + k)) 100 = 6 := by decide +kernel
theorem top_s4 : cnt G 400 = 19 := by
  rw [show (400 : ℕ) = 300 + 100 from rfl, cnt_add, top_s3, top_b3]
theorem top_b4 : cnt (fun k => G (400 + k)) 100 = 8 := by decide +kernel
theorem top_s5 : cnt G 500 = 27 := by
  rw [show (500 : ℕ) = 400 + 100 from rfl, cnt_add, top_s4, top_b4]
theorem top_b5 : cnt (fun k => G (500 + k)) 100 = 7 := by decide +kernel
theorem top_s6 : cnt G 600 = 34 := by
  rw [show (600 : ℕ) = 500 + 100 from rfl, cnt_add, top_s5, top_b5]
theorem top_b6 : cnt (fun k => G (600 + k)) 100 = 7 := by decide +kernel
theorem top_s7 : cnt G 700 = 41 := by
  rw [show (700 : ℕ) = 600 + 100 from rfl, cnt_add, top_s6, top_b6]
theorem top_b7 : cnt (fun k => G (700 + k)) 100 = 9 := by decide +kernel
theorem top_s8 : cnt G 800 = 50 := by
  rw [show (800 : ℕ) = 700 + 100 from rfl, cnt_add, top_s7, top_b7]
theorem top_b8 : cnt (fun k => G (800 + k)) 100 = 8 := by decide +kernel
theorem top_s9 : cnt G 900 = 58 := by
  rw [show (900 : ℕ) = 800 + 100 from rfl, cnt_add, top_s8, top_b8]
theorem top_b9 : cnt (fun k => G (900 + k)) 100 = 7 := by decide +kernel
theorem top_s10 : cnt G 1000 = 65 := by
  rw [show (1000 : ℕ) = 900 + 100 from rfl, cnt_add, top_s9, top_b9]
theorem top_b10 : cnt (fun k => G (1000 + k)) 100 = 6 := by decide +kernel
theorem top_s11 : cnt G 1100 = 71 := by
  rw [show (1100 : ℕ) = 1000 + 100 from rfl, cnt_add, top_s10, top_b10]
theorem top_b11 : cnt (fun k => G (1100 + k)) 100 = 7 := by decide +kernel
theorem top_s12 : cnt G 1200 = 78 := by
  rw [show (1200 : ℕ) = 1100 + 100 from rfl, cnt_add, top_s11, top_b11]
theorem top_b12 : cnt (fun k => G (1200 + k)) 100 = 4 := by decide +kernel
theorem top_s13 : cnt G 1300 = 82 := by
  rw [show (1300 : ℕ) = 1200 + 100 from rfl, cnt_add, top_s12, top_b12]
theorem top_b13 : cnt (fun k => G (1300 + k)) 100 = 6 := by decide +kernel
theorem top_s14 : cnt G 1400 = 88 := by
  rw [show (1400 : ℕ) = 1300 + 100 from rfl, cnt_add, top_s13, top_b13]
theorem top_b14 : cnt (fun k => G (1400 + k)) 100 = 5 := by decide +kernel
theorem top_s15 : cnt G 1500 = 93 := by
  rw [show (1500 : ℕ) = 1400 + 100 from rfl, cnt_add, top_s14, top_b14]
theorem top_b15 : cnt (fun k => G (1500 + k)) 100 = 8 := by decide +kernel
theorem top_s16 : cnt G 1600 = 101 := by
  rw [show (1600 : ℕ) = 1500 + 100 from rfl, cnt_add, top_s15, top_b15]
theorem top_b16 : cnt (fun k => G (1600 + k)) 100 = 9 := by decide +kernel
theorem top_s17 : cnt G 1700 = 110 := by
  rw [show (1700 : ℕ) = 1600 + 100 from rfl, cnt_add, top_s16, top_b16]
theorem top_b17 : cnt (fun k => G (1700 + k)) 100 = 4 := by decide +kernel
theorem top_s18 : cnt G 1800 = 114 := by
  rw [show (1800 : ℕ) = 1700 + 100 from rfl, cnt_add, top_s17, top_b17]
theorem top_b18 : cnt (fun k => G (1800 + k)) 100 = 7 := by decide +kernel
theorem top_s19 : cnt G 1900 = 121 := by
  rw [show (1900 : ℕ) = 1800 + 100 from rfl, cnt_add, top_s18, top_b18]
theorem top_b19 : cnt (fun k => G (1900 + k)) 100 = 9 := by decide +kernel
theorem top_s20 : cnt G 2000 = 130 := by
  rw [show (2000 : ℕ) = 1900 + 100 from rfl, cnt_add, top_s19, top_b19]
theorem top_b20 : cnt (fun k => G (2000 + k)) 100 = 8 := by decide +kernel
theorem top_s21 : cnt G 2100 = 138 := by
  rw [show (2100 : ℕ) = 2000 + 100 from rfl, cnt_add, top_s20, top_b20]
theorem top_b21 : cnt (fun k => G (2100 + k)) 100 = 8 := by decide +kernel
theorem top_s22 : cnt G 2200 = 146 := by
  rw [show (2200 : ℕ) = 2100 + 100 from rfl, cnt_add, top_s21, top_b21]
theorem top_b22 : cnt (fun k => G (2200 + k)) 100 = 5 := by decide +kernel
theorem top_s23 : cnt G 2300 = 151 := by
  rw [show (2300 : ℕ) = 2200 + 100 from rfl, cnt_add, top_s22, top_b22]
theorem top_b23 : cnt (fun k => G (2300 + k)) 100 = 4 := by decide +kernel
theorem top_s24 : cnt G 2400 = 155 := by
  rw [show (2400 : ℕ) = 2300 + 100 from rfl, cnt_add, top_s23, top_b23]
theorem top_b24 : cnt (fun k => G (2400 + k)) 100 = 6 := by decide +kernel
theorem top_s25 : cnt G 2500 = 161 := by
  rw [show (2500 : ℕ) = 2400 + 100 from rfl, cnt_add, top_s24, top_b24]
theorem top_b25 : cnt (fun k => G (2500 + k)) 100 = 9 := by decide +kernel
theorem top_s26 : cnt G 2600 = 170 := by
  rw [show (2600 : ℕ) = 2500 + 100 from rfl, cnt_add, top_s25, top_b25]
theorem top_b26 : cnt (fun k => G (2600 + k)) 100 = 9 := by decide +kernel
theorem top_s27 : cnt G 2700 = 179 := by
  rw [show (2700 : ℕ) = 2600 + 100 from rfl, cnt_add, top_s26, top_b26]
theorem top_b27 : cnt (fun k => G (2700 + k)) 100 = 7 := by decide +kernel
theorem top_s28 : cnt G 2800 = 186 := by
  rw [show (2800 : ℕ) = 2700 + 100 from rfl, cnt_add, top_s27, top_b27]
theorem top_b28 : cnt (fun k => G (2800 + k)) 100 = 8 := by decide +kernel
theorem top_s29 : cnt G 2900 = 194 := by
  rw [show (2900 : ℕ) = 2800 + 100 from rfl, cnt_add, top_s28, top_b28]
theorem top_b29 : cnt (fun k => G (2900 + k)) 100 = 6 := by decide +kernel
theorem top_s30 : cnt G 3000 = 200 := by
  rw [show (3000 : ℕ) = 2900 + 100 from rfl, cnt_add, top_s29, top_b29]
theorem top_b30 : cnt (fun k => G (3000 + k)) 1 = 0 := by decide +kernel
theorem top_s31 : cnt G 3001 = 200 := by
  rw [show (3001 : ℕ) = 3000 + 1 from rfl, cnt_add, top_s30, top_b30]

theorem low_s1 : cnt isP 100 = 25 := by decide +kernel
theorem low_b1 : cnt (fun k => isP (100 + k)) 100 = 21 := by decide +kernel
theorem low_s2 : cnt isP 200 = 46 := by
  rw [show (200 : ℕ) = 100 + 100 from rfl, cnt_add, low_s1, low_b1]
theorem low_b2 : cnt (fun k => isP (200 + k)) 100 = 16 := by decide +kernel
theorem low_s3 : cnt isP 300 = 62 := by
  rw [show (300 : ℕ) = 200 + 100 from rfl, cnt_add, low_s2, low_b2]
theorem low_b3 : cnt (fun k => isP (300 + k)) 100 = 16 := by decide +kernel
theorem low_s4 : cnt isP 400 = 78 := by
  rw [show (400 : ℕ) = 300 + 100 from rfl, cnt_add, low_s3, low_b3]
theorem low_b4 : cnt (fun k => isP (400 + k)) 100 = 17 := by decide +kernel
theorem low_s5 : cnt isP 500 = 95 := by
  rw [show (500 : ℕ) = 400 + 100 from rfl, cnt_add, low_s4, low_b4]
theorem low_b5 : cnt (fun k => isP (500 + k)) 100 = 14 := by decide +kernel
theorem low_s6 : cnt isP 600 = 109 := by
  rw [show (600 : ℕ) = 500 + 100 from rfl, cnt_add, low_s5, low_b5]
theorem low_b6 : cnt (fun k => isP (600 + k)) 100 = 16 := by decide +kernel
theorem low_s7 : cnt isP 700 = 125 := by
  rw [show (700 : ℕ) = 600 + 100 from rfl, cnt_add, low_s6, low_b6]
theorem low_b7 : cnt (fun k => isP (700 + k)) 100 = 14 := by decide +kernel
theorem low_s8 : cnt isP 800 = 139 := by
  rw [show (800 : ℕ) = 700 + 100 from rfl, cnt_add, low_s7, low_b7]
theorem low_b8 : cnt (fun k => isP (800 + k)) 100 = 15 := by decide +kernel
theorem low_s9 : cnt isP 900 = 154 := by
  rw [show (900 : ℕ) = 800 + 100 from rfl, cnt_add, low_s8, low_b8]
theorem low_b9 : cnt (fun k => isP (900 + k)) 100 = 14 := by decide +kernel
theorem low_s10 : cnt isP 1000 = 168 := by
  rw [show (1000 : ℕ) = 900 + 100 from rfl, cnt_add, low_s9, low_b9]
theorem low_b10 : cnt (fun k => isP (1000 + k)) 100 = 16 := by decide +kernel
theorem low_s11 : cnt isP 1100 = 184 := by
  rw [show (1100 : ℕ) = 1000 + 100 from rfl, cnt_add, low_s10, low_b10]
theorem low_b11 : cnt (fun k => isP (1100 + k)) 100 = 12 := by decide +kernel
theorem low_s12 : cnt isP 1200 = 196 := by
  rw [show (1200 : ℕ) = 1100 + 100 from rfl, cnt_add, low_s11, low_b11]
theorem low_b12 : cnt (fun k => isP (1200 + k)) 27 = 4 := by decide +kernel
theorem low_s13 : cnt isP 1227 = 200 := by
  rw [show (1227 : ℕ) = 1200 + 27 from rfl, cnt_add, low_s12, low_b12]

theorem cnt_top : cnt G 3001 = 200 := top_s31

theorem cnt_low : cnt isP 1227 = 200 := low_s13

/-- The 200 primes in `(4501501, 4504502]`. -/
theorem count_top : Nat.count (fun k => Nat.Prime (4501502 + k)) 3001 = 200 := by
  rw [count_eq_cnt _ G 3001 (fun k hk => isP_iff _ (by omega))]
  exact cnt_top

/-- The 200 primes up to `1226`. -/
theorem count_low : Nat.count Nat.Prime 1227 = 200 := by
  rw [count_eq_cnt _ isP 1227 (fun k hk => isP_iff _ (by omega))]
  exact cnt_low

theorem b_eq (n : ℕ) : OeisA262446.b n = Nat.count Nat.Prime (Nat.triangular n + 2) := rfl

theorem key : OeisA262446.b 3001 = OeisA262446.b 49 + OeisA262446.b 3000 := by
  have t1 : Nat.triangular 3001 + 2 = 4501502 + 3001 := by norm_num [Nat.triangular]
  have t2 : Nat.triangular 49 + 2 = 1227 := by norm_num [Nat.triangular]
  have t3 : Nat.triangular 3000 + 2 = 4501502 := by norm_num [Nat.triangular]
  rw [b_eq, b_eq, b_eq, t1, t2, t3, Nat.count_add, count_top, count_low]
  omega

end OeisA262446Step3001

theorem OMA.solution : OMA.R_OeisA262446_conjecture_1_R1_H2_R1.H1 := by
  intro n _ hn
  subst hn
  unfold OeisA262446.a
  dsimp only
  have hk : (49 : ℕ) ∈ Finset.Ico 1 3001 := Finset.mem_Ico.mpr ⟨by norm_num, by norm_num⟩
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk)
  apply Finset.card_pos.mpr
  exact ⟨3000, Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨by norm_num, by norm_num⟩, OeisA262446Step3001.key⟩⟩
