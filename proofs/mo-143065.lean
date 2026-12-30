import OMAStatements.S_mo_143065

namespace OMA.W239b
open OMA.S_mo_143065

lemma N_eq (z : O) : N z = z.re * z.re + z.re * z.im + 3 * z.im * z.im := by
  simp only [N, QuadraticAlgebra.norm_def]; ring

lemma N_nonneg (z : O) : 0 ≤ N z := by
  rw [N_eq]; nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]

lemma N_eq_zero (z : O) : N z = 0 ↔ z = 0 := by
  constructor
  · intro h
    rw [N_eq] at h
    have h1 : z.im = 0 := by nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]
    have h2 : z.re = 0 := by rw [h1] at h; nlinarith
    ext <;> simp [h1, h2]
  · rintro rfl; simp [N]

lemma N_mul (z w : O) : N (z * w) = N z * N w := by
  simp only [N, map_mul]

lemma bnd (z : O) (n : ℤ) (h : N z < n) : 11 * z.im ^ 2 < 4 * n ∧ (2 * z.re + z.im) ^ 2 < 4 * n := by
  rw [N_eq] at h
  constructor <;> nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]

lemma sqb (y K : ℤ) (hK : 0 ≤ K) (h : y ^ 2 < (K + 1) ^ 2) : -K ≤ y ∧ y ≤ K := by
  constructor <;> nlinarith

lemma euclid (a b : O) (hb : b ≠ 0) : ∃ q r : O, a = q * b + r ∧ N r < N b := by
  have hn : 0 < N b := lt_of_le_of_ne (N_nonneg b) (fun h => hb ((N_eq_zero b).1 h.symm))
  set n := N b with hn_def
  set u := a.re * b.re + a.re * b.im + 3 * a.im * b.im
  set v := a.im * b.re - a.re * b.im
  set t := (2 * v + n) / (2 * n)
  set f := v - t * n
  set s := (2 * u + f + n) / (2 * n)
  set e := u - s * n
  have h2n : 0 < 2 * n := by linarith
  have hf1 := Int.emod_nonneg (2 * v + n) (ne_of_gt h2n)
  have hf2 := Int.emod_lt_of_pos (2 * v + n) h2n
  have hf3 := Int.mul_ediv_add_emod (2 * v + n) (2 * n)
  have he1 := Int.emod_nonneg (2 * u + f + n) (ne_of_gt h2n)
  have he2 := Int.emod_lt_of_pos (2 * u + f + n) h2n
  have he3 := Int.mul_ediv_add_emod (2 * u + f + n) (2 * n)
  have hF1 : -n ≤ 2 * f := by simp only [f]; nlinarith
  have hF2 : 2 * f < n := by simp only [f]; nlinarith
  have hE1 : -n ≤ 2 * e + f := by simp only [e]; nlinarith
  have hE2 : 2 * e + f < n := by simp only [e]; nlinarith
  refine ⟨⟨s, t⟩, a - ⟨s, t⟩ * b, by ring, ?_⟩
  have key : N (a - ⟨s, t⟩ * b) * n = e * e + e * f + 3 * f * f := by
    simp only [e, f, u, v, hn_def, N_eq, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    ring
  have hsq1 : (2 * e + f) ^ 2 ≤ n ^ 2 := by nlinarith
  have hsq2 : (2 * f) ^ 2 ≤ n ^ 2 := by nlinarith
  have : N (a - ⟨s, t⟩ * b) * n < n * n := by nlinarith
  exact lt_of_mul_lt_mul_right this (le_of_lt hn)

lemma isDomain : IsDomain O := by
  have : NoZeroDivisors O := ⟨fun {z w} h => by
    have := congrArg N h
    rw [N_mul, show N 0 = 0 from (N_eq_zero 0).2 rfl] at this
    rcases mul_eq_zero.1 this with h1 | h1
    · exact Or.inl ((N_eq_zero z).1 h1)
    · exact Or.inr ((N_eq_zero w).1 h1)⟩
  exact NoZeroDivisors.to_isDomain O

lemma go {P : Prop} (x y : O) (n i j u v z w : ℤ)
    (hp : let a := x; let b := y; let n := n; let kIm := i; let kRe := j; let sLo := u; let sHi := v; let tLo := z; let tHi := w; P := by
      intro a b n kIm kRe sLo sHi tLo tHi
      obtain ⟨⟨⟨s, t⟩, hq⟩, hn⟩ := h
      have hr : r = a - ⟨s, t⟩ * b := by simp only [a, b]; rw [hq]; ring
      subst hr
      have hb : N b = n := by simp only [b, n]; norm_num [N, QuadraticAlgebra.norm_def]
      rw [hb] at hn
      obtain ⟨h1, h2⟩ := bnd _ _ hn
      have hy := sqb (a - ⟨s, t⟩ * b).im kIm (by simp only [kIm]; norm_num) (by simp only [a, b]; linarith)
      have hz := sqb (2 * (a - ⟨s, t⟩ * b).re + (a - ⟨s, t⟩ * b).im) kRe
        (by simp only [kRe]; norm_num) (by simp only [a, b]; linarith)
      simp only [a, b, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul] at hy hz
      have hs1 : sLo ≤ s := by omega
      have hs2 : s ≤ sHi := by omega
      have ht1 : tLo ≤ t := by omega
      have ht2 : t ≤ tHi := by omega
      simp only [sLo, sHi, tLo, tHi] at hs1 hs2 ht1 ht2
      interval_cases s <;> interval_cases t <;>
        first | (norm_num [N, QuadraticAlgebra.norm_def] at hn; done) | (norm_num [QuadraticAlgebra.ext_iff])) :
    P := hp

lemma rem_m3_4_m5_2 (r : O) (h : IsRem ⟨-3, 4⟩ ⟨-5, 2⟩ r) : r = ⟨-4, -1⟩ ∨ r = ⟨1, -3⟩ ∨ r = ⟨2, 2⟩ := by
  exact go ⟨-3, 4⟩ ⟨-5, 2⟩ 27 3 10 (-1) 3 (-2) 1

lemma rem_m5_2_m4_m1 (r : O) (h : IsRem ⟨-5, 2⟩ ⟨-4, -1⟩ r) : r = ⟨2, -2⟩ := by
  exact go ⟨-5, 2⟩ ⟨-4, -1⟩ 23 2 9 (-1) 2 (-2) 1

lemma rem_m4_m1_2_m2 (r : O) (h : IsRem ⟨-4, -1⟩ ⟨2, -2⟩ r) : r = ⟨0, 1⟩ ∨ r = ⟨2, -1⟩ := by
  exact go ⟨-4, -1⟩ ⟨2, -2⟩ 12 2 6 (-1) 2 (-2) 0

lemma rem_2_m2_0_1 (r : O) (h : IsRem ⟨2, -2⟩ ⟨0, 1⟩ r) : r = ⟨-1, 0⟩ := by
  exact go ⟨2, -2⟩ ⟨0, 1⟩ 3 1 3 (-3) 0 (-2) 0

lemma rem_2_m2_2_m1 (r : O) (h : IsRem ⟨2, -2⟩ ⟨2, -1⟩ r) : r = ⟨-2, 0⟩ ∨ r = ⟨0, -1⟩ := by
  exact go ⟨2, -2⟩ ⟨2, -1⟩ 5 1 4 0 3 (-2) 1

lemma rem_m5_2_1_m3 (r : O) (h : IsRem ⟨-5, 2⟩ ⟨1, -3⟩ r) : r = ⟨-4, -1⟩ ∨ r = ⟨4, 0⟩ := by
  exact go ⟨-5, 2⟩ ⟨1, -3⟩ 25 3 9 (-2) 1 (-2) 1

lemma rem_1_m3_m4_m1 (r : O) (h : IsRem ⟨1, -3⟩ ⟨-4, -1⟩ r) : r = ⟨-2, 2⟩ := by
  exact go ⟨1, -3⟩ ⟨-4, -1⟩ 23 2 9 (-1) 2 (-1) 2

lemma rem_m4_m1_m2_2 (r : O) (h : IsRem ⟨-4, -1⟩ ⟨-2, 2⟩ r) : r = ⟨0, 1⟩ ∨ r = ⟨2, -1⟩ := by
  exact go ⟨-4, -1⟩ ⟨-2, 2⟩ 12 2 6 (-2) 1 0 2

lemma rem_1_m3_4_0 (r : O) (h : IsRem ⟨1, -3⟩ ⟨4, 0⟩ r) : r = ⟨-3, 1⟩ ∨ r = ⟨1, 1⟩ := by
  exact go ⟨1, -3⟩ ⟨4, 0⟩ 16 2 7 (-1) 2 (-2) 0

lemma rem_4_0_m3_1 (r : O) (h : IsRem ⟨4, 0⟩ ⟨-3, 1⟩ r) : r = ⟨1, 1⟩ := by
  exact go ⟨4, 0⟩ ⟨-3, 1⟩ 9 1 5 (-2) 1 (-1) 1

lemma rem_4_0_1_1 (r : O) (h : IsRem ⟨4, 0⟩ ⟨1, 1⟩ r) : r = ⟨-1, 0⟩ ∨ r = ⟨0, 1⟩ := by
  exact go ⟨4, 0⟩ ⟨1, 1⟩ 5 1 4 0 3 (-2) 0

lemma rem_m5_2_2_2 (r : O) (h : IsRem ⟨-5, 2⟩ ⟨2, 2⟩ r) : r = ⟨1, -2⟩ ∨ r = ⟨3, 0⟩ := by
  exact go ⟨-5, 2⟩ ⟨2, 2⟩ 20 2 8 (-2) 1 0 2

lemma rem_2_2_1_m2 (r : O) (h : IsRem ⟨2, 2⟩ ⟨1, -2⟩ r) : r = ⟨-3, 1⟩ ∨ r = ⟨-2, -1⟩ ∨ r = ⟨3, 0⟩ := by
  exact go ⟨2, 2⟩ ⟨1, -2⟩ 11 1 6 (-3) 0 0 2

lemma rem_1_m2_m3_1 (r : O) (h : IsRem ⟨1, -2⟩ ⟨-3, 1⟩ r) : r = ⟨1, 1⟩ := by
  exact go ⟨1, -2⟩ ⟨-3, 1⟩ 9 1 5 (-2) 1 0 2

lemma rem_1_m2_m2_m1 (r : O) (h : IsRem ⟨1, -2⟩ ⟨-2, -1⟩ r) : r = ⟨-2, 1⟩ := by
  exact go ⟨1, -2⟩ ⟨-2, -1⟩ 9 1 5 (-1) 2 0 2

lemma rem_1_m2_3_0 (r : O) (h : IsRem ⟨1, -2⟩ ⟨3, 0⟩ r) : r = ⟨-2, 1⟩ ∨ r = ⟨1, 1⟩ := by
  exact go ⟨1, -2⟩ ⟨3, 0⟩ 9 1 5 (-1) 2 (-1) 0

lemma rem_2_2_3_0 (r : O) (h : IsRem ⟨2, 2⟩ ⟨3, 0⟩ r) : r = ⟨-1, -1⟩ ∨ r = ⟨2, -1⟩ := by
  exact go ⟨2, 2⟩ ⟨3, 0⟩ 9 1 5 (-1) 2 0 1

lemma rem_3_0_m1_m1 (r : O) (h : IsRem ⟨3, 0⟩ ⟨-1, -1⟩ r) : r = ⟨-2, 0⟩ ∨ r = ⟨-1, 1⟩ := by
  exact go ⟨3, 0⟩ ⟨-1, -1⟩ 5 1 4 (-3) 0 (-1) 2

lemma rem_3_0_2_m1 (r : O) (h : IsRem ⟨3, 0⟩ ⟨2, -1⟩ r) : r = ⟨-2, 0⟩ ∨ r = ⟨0, -1⟩ := by
  exact go ⟨3, 0⟩ ⟨2, -1⟩ 5 1 4 (-1) 2 (-1) 2

lemma rem_m1_m1_m1_1 (r : O) (h : IsRem ⟨-1, -1⟩ ⟨-1, 1⟩ r) : r = ⟨1, 0⟩ := by
  exact go ⟨-1, -1⟩ ⟨-1, 1⟩ 3 1 3 (-2) 0 0 2

lemma rem_m1_1_1_0 (r : O) (h : IsRem ⟨-1, 1⟩ ⟨1, 0⟩ r) : r = ⟨0, 0⟩ := by
  exact go ⟨-1, 1⟩ ⟨1, 0⟩ 1 0 1 (-2) 0 1 1

lemma rem_2_m1_0_m1 (r : O) (h : IsRem ⟨2, -1⟩ ⟨0, -1⟩ r) : r = ⟨-1, 0⟩ := by
  exact go ⟨2, -1⟩ ⟨0, -1⟩ 3 1 3 (-1) 2 0 2

lemma rem_0_m1_m1_0 (r : O) (h : IsRem ⟨0, -1⟩ ⟨-1, 0⟩ r) : r = ⟨0, 0⟩ := by
  exact go ⟨0, -1⟩ ⟨-1, 0⟩ 1 0 1 (-1) 1 1 1

lemma rem_0_1_m1_0 (r : O) (h : IsRem ⟨0, 1⟩ ⟨-1, 0⟩ r) : r = ⟨0, 0⟩ := by
  exact go ⟨0, 1⟩ ⟨-1, 0⟩ 1 0 1 (-1) 1 (-1) (-1)
lemma chain_pos {g : Bool} {a b : O} {k : ℕ} (h : Chain g a b k) : 1 ≤ k := by
  cases h <;> omega

lemma lower {a b : O} {t : ℕ}
    (h : ∀ r, IsRem a b r → r ≠ 0 ∧ ∀ k, Chain false b r k → t ≤ k) :
    ∀ k, Chain false a b k → t+1 ≤ k := by
  intro k hk
  cases hk with
  | last q => exact ((h _ q).1 rfl).elim
  | step hr _ _ hc => exact Nat.succ_le_succ ((h _ hr).2 _ hc)

lemma ok (q : O) {a b r : O} (e : a = q*b+r := by norm_num [QuadraticAlgebra.ext_iff])
    (h : N r < N b := by norm_num [N_eq]) : IsRem a b r := ⟨⟨q,e⟩,h⟩

lemma ng_2_m2_0_1 : ∀ k, Chain false ⟨2, -2⟩ ⟨0, 1⟩ k → 2 ≤ k := by
  apply lower (t := 1)
  intro r h
  rcases rem_2_m2_0_1 r h with rfl <;>
    refine ⟨by simp [QuadraticAlgebra.ext_iff],?_⟩
  all_goals exact fun _ q => chain_pos q

lemma ng_2_m2_2_m1 : ∀ k, Chain false ⟨2, -2⟩ ⟨2, -1⟩ k → 2 ≤ k := by
  apply lower (t := 1)
  intro r h
  rcases rem_2_m2_2_m1 r h with rfl | rfl <;>
    refine ⟨by simp [QuadraticAlgebra.ext_iff],?_⟩
  all_goals exact fun _ q => chain_pos q

lemma ng_m4_m1_m2_2 : ∀ k, Chain false ⟨-4, -1⟩ ⟨-2, 2⟩ k → 2 ≤ k := by
  apply lower (t := 1)
  intro r h
  rcases rem_m4_m1_m2_2 r h with rfl | rfl <;>
    refine ⟨by simp [QuadraticAlgebra.ext_iff],?_⟩
  all_goals exact fun _ q => chain_pos q

lemma ng_4_0_m3_1 : ∀ k, Chain false ⟨4, 0⟩ ⟨-3, 1⟩ k → 2 ≤ k := by
  apply lower (t := 1)
  intro r h
  rcases rem_4_0_m3_1 r h with rfl <;>
    refine ⟨by simp [QuadraticAlgebra.ext_iff],?_⟩
  all_goals exact fun _ q => chain_pos q

lemma ng_4_0_1_1 : ∀ k, Chain false ⟨4, 0⟩ ⟨1, 1⟩ k → 2 ≤ k := by
  apply lower (t := 1)
  intro r h
  rcases rem_4_0_1_1 r h with rfl | rfl <;>
    refine ⟨by simp [QuadraticAlgebra.ext_iff],?_⟩
  all_goals exact fun _ q => chain_pos q

lemma ng_1_m2_m3_1 : ∀ k, Chain false ⟨1, -2⟩ ⟨-3, 1⟩ k → 2 ≤ k := by
  apply lower (t := 1)
  intro r h
  rcases rem_1_m2_m3_1 r h with rfl <;>
    refine ⟨by simp [QuadraticAlgebra.ext_iff],?_⟩
  all_goals exact fun _ q => chain_pos q

lemma ng_1_m2_m2_m1 : ∀ k, Chain false ⟨1, -2⟩ ⟨-2, -1⟩ k → 2 ≤ k := by
  apply lower (t := 1)
  intro r h
  rcases rem_1_m2_m2_m1 r h with rfl <;>
    refine ⟨by simp [QuadraticAlgebra.ext_iff],?_⟩
  all_goals exact fun _ q => chain_pos q

lemma ng_1_m2_3_0 : ∀ k, Chain false ⟨1, -2⟩ ⟨3, 0⟩ k → 2 ≤ k := by
  apply lower (t := 1)
  intro r h
  rcases rem_1_m2_3_0 r h with rfl | rfl <;>
    refine ⟨by simp [QuadraticAlgebra.ext_iff],?_⟩
  all_goals exact fun _ q => chain_pos q

lemma ng_3_0_m1_m1 : ∀ k, Chain false ⟨3, 0⟩ ⟨-1, -1⟩ k → 2 ≤ k := by
  apply lower (t := 1)
  intro r h
  rcases rem_3_0_m1_m1 r h with rfl | rfl <;>
    refine ⟨by simp [QuadraticAlgebra.ext_iff],?_⟩
  all_goals exact fun _ q => chain_pos q

lemma ng_3_0_2_m1 : ∀ k, Chain false ⟨3, 0⟩ ⟨2, -1⟩ k → 2 ≤ k := by
  apply lower (t := 1)
  intro r h
  rcases rem_3_0_2_m1 r h with rfl | rfl <;>
    refine ⟨by simp [QuadraticAlgebra.ext_iff],?_⟩
  all_goals exact fun _ q => chain_pos q

lemma ng_m4_m1_2_m2 : ∀ k, Chain false ⟨-4, -1⟩ ⟨2, -2⟩ k → 3 ≤ k := by
  apply lower (t := 2)
  intro r h
  rcases rem_m4_m1_2_m2 r h with rfl | rfl <;>
    refine ⟨by simp [QuadraticAlgebra.ext_iff],?_⟩
  · exact ng_2_m2_0_1
  · exact ng_2_m2_2_m1

lemma ng_1_m3_m4_m1 : ∀ k, Chain false ⟨1, -3⟩ ⟨-4, -1⟩ k → 3 ≤ k := by
  apply lower (t := 2)
  intro r h
  rcases rem_1_m3_m4_m1 r h with rfl <;>
    refine ⟨by simp [QuadraticAlgebra.ext_iff],?_⟩
  · exact ng_m4_m1_m2_2

lemma ng_1_m3_4_0 : ∀ k, Chain false ⟨1, -3⟩ ⟨4, 0⟩ k → 3 ≤ k := by
  apply lower (t := 2)
  intro r h
  rcases rem_1_m3_4_0 r h with rfl | rfl <;>
    refine ⟨by simp [QuadraticAlgebra.ext_iff],?_⟩
  · exact ng_4_0_m3_1
  · exact ng_4_0_1_1

lemma ng_2_2_1_m2 : ∀ k, Chain false ⟨2, 2⟩ ⟨1, -2⟩ k → 3 ≤ k := by
  apply lower (t := 2)
  intro r h
  rcases rem_2_2_1_m2 r h with rfl | rfl | rfl <;>
    refine ⟨by simp [QuadraticAlgebra.ext_iff],?_⟩
  · exact ng_1_m2_m3_1
  · exact ng_1_m2_m2_m1
  · exact ng_1_m2_3_0

lemma ng_2_2_3_0 : ∀ k, Chain false ⟨2, 2⟩ ⟨3, 0⟩ k → 3 ≤ k := by
  apply lower (t := 2)
  intro r h
  rcases rem_2_2_3_0 r h with rfl | rfl <;>
    refine ⟨by simp [QuadraticAlgebra.ext_iff],?_⟩
  · exact ng_3_0_m1_m1
  · exact ng_3_0_2_m1

lemma ng_m5_2_m4_m1 : ∀ k, Chain false ⟨-5, 2⟩ ⟨-4, -1⟩ k → 4 ≤ k := by
  apply lower (t := 3)
  intro r h
  rcases rem_m5_2_m4_m1 r h with rfl <;>
    refine ⟨by simp [QuadraticAlgebra.ext_iff],?_⟩
  · exact ng_m4_m1_2_m2

lemma ng_m5_2_1_m3 : ∀ k, Chain false ⟨-5, 2⟩ ⟨1, -3⟩ k → 4 ≤ k := by
  apply lower (t := 3)
  intro r h
  rcases rem_m5_2_1_m3 r h with rfl | rfl <;>
    refine ⟨by simp [QuadraticAlgebra.ext_iff],?_⟩
  · exact ng_1_m3_m4_m1
  · exact ng_1_m3_4_0

lemma ng_m5_2_2_2 : ∀ k, Chain false ⟨-5, 2⟩ ⟨2, 2⟩ k → 4 ≤ k := by
  apply lower (t := 3)
  intro r h
  rcases rem_m5_2_2_2 r h with rfl | rfl <;>
    refine ⟨by simp [QuadraticAlgebra.ext_iff],?_⟩
  · exact ng_2_2_1_m2
  · exact ng_2_2_3_0

lemma ng_m3_4_m5_2 : ∀ k, Chain false ⟨-3, 4⟩ ⟨-5, 2⟩ k → 5 ≤ k := by
  apply lower (t := 4)
  intro r h
  rcases rem_m3_4_m5_2 r h with rfl | rfl | rfl <;>
    refine ⟨by simp [QuadraticAlgebra.ext_iff],?_⟩
  · exact ng_m5_2_m4_m1
  · exact ng_m5_2_1_m3
  · exact ng_m5_2_2_2

lemma g_m1_1_1_0 : ∀ k, Chain true ⟨-1, 1⟩ ⟨1, 0⟩ k → k = 1 := by
  intro k h
  cases h with
  | last h0 => rfl
  | step hr hne hmin hc =>
    rcases rem_m1_1_1_0 _ hr with rfl
    · exact absurd rfl hne

lemma g_0_m1_m1_0 : ∀ k, Chain true ⟨0, -1⟩ ⟨-1, 0⟩ k → k = 1 := by
  intro k h
  cases h with
  | last h0 => rfl
  | step hr hne hmin hc =>
    rcases rem_0_m1_m1_0 _ hr with rfl
    · exact absurd rfl hne

lemma g_m1_m1_m1_1 : ∀ k, Chain true ⟨-1, -1⟩ ⟨-1, 1⟩ k → k = 2 := by
  intro k h
  cases h with
  | last h0 => rcases rem_m1_m1_m1_1 0 h0 with h <;> simp_all [QuadraticAlgebra.ext_iff]
  | step hr hne hmin hc =>
    rcases rem_m1_m1_m1_1 _ hr with rfl
    · have := g_m1_1_1_0 _ hc; omega

lemma g_2_m1_0_m1 : ∀ k, Chain true ⟨2, -1⟩ ⟨0, -1⟩ k → k = 2 := by
  intro k h
  cases h with
  | last h0 => rcases rem_2_m1_0_m1 0 h0 with h <;> simp_all [QuadraticAlgebra.ext_iff]
  | step hr hne hmin hc =>
    rcases rem_2_m1_0_m1 _ hr with rfl
    · have := g_0_m1_m1_0 _ hc; omega

lemma g_3_0_m1_m1 : ∀ k, Chain true ⟨3, 0⟩ ⟨-1, -1⟩ k → k = 3 := by
  intro k h
  cases h with
  | last h0 => rcases rem_3_0_m1_m1 0 h0 with h | h <;> simp_all [QuadraticAlgebra.ext_iff]
  | step hr hne hmin hc =>
    rcases rem_3_0_m1_m1 _ hr with rfl | rfl
    · have := hmin rfl _ (ok ⟨-1, 1⟩ : IsRem ⟨3, 0⟩ ⟨-1, -1⟩ ⟨-1, 1⟩); norm_num [N_eq] at this
    · have := g_m1_m1_m1_1 _ hc; omega

lemma g_3_0_2_m1 : ∀ k, Chain true ⟨3, 0⟩ ⟨2, -1⟩ k → k = 3 := by
  intro k h
  cases h with
  | last h0 => rcases rem_3_0_2_m1 0 h0 with h | h <;> simp_all [QuadraticAlgebra.ext_iff]
  | step hr hne hmin hc =>
    rcases rem_3_0_2_m1 _ hr with rfl | rfl
    · have := hmin rfl _ (ok ⟨0, 1⟩ : IsRem ⟨3, 0⟩ ⟨2, -1⟩ ⟨0, -1⟩); norm_num [N_eq] at this
    · have := g_2_m1_0_m1 _ hc; omega

lemma g_2_2_3_0 : ∀ k, Chain true ⟨2, 2⟩ ⟨3, 0⟩ k → k = 4 := by
  intro k h
  cases h with
  | last h0 => rcases rem_2_2_3_0 0 h0 with h | h <;> simp_all [QuadraticAlgebra.ext_iff]
  | step hr hne hmin hc =>
    rcases rem_2_2_3_0 _ hr with rfl | rfl
    · have := g_3_0_m1_m1 _ hc; omega
    · have := g_3_0_2_m1 _ hc; omega

lemma g_m5_2_2_2 : ∀ k, Chain true ⟨-5, 2⟩ ⟨2, 2⟩ k → k = 5 := by
  intro k h
  cases h with
  | last h0 => rcases rem_m5_2_2_2 0 h0 with h | h <;> simp_all [QuadraticAlgebra.ext_iff]
  | step hr hne hmin hc =>
    rcases rem_m5_2_2_2 _ hr with rfl | rfl
    · have := hmin rfl _ (ok ⟨-1, 1⟩ : IsRem ⟨-5, 2⟩ ⟨2, 2⟩ ⟨3, 0⟩); norm_num [N_eq] at this
    · have := g_2_2_3_0 _ hc; omega

lemma g_m3_4_m5_2 : ∀ k, Chain true ⟨-3, 4⟩ ⟨-5, 2⟩ k → k = 6 := by
  intro k h
  cases h with
  | last h0 => rcases rem_m3_4_m5_2 0 h0 with h | h | h <;> simp_all [QuadraticAlgebra.ext_iff]
  | step hr hne hmin hc =>
    rcases rem_m3_4_m5_2 _ hr with rfl | rfl | rfl
    · have := hmin rfl _ (ok ⟨1, 0⟩ : IsRem ⟨-3, 4⟩ ⟨-5, 2⟩ ⟨2, 2⟩); norm_num [N_eq] at this
    · have := hmin rfl _ (ok ⟨1, 0⟩ : IsRem ⟨-3, 4⟩ ⟨-5, 2⟩ ⟨2, 2⟩); norm_num [N_eq] at this
    · have := g_m5_2_2_2 _ hc; omega

lemma c5 : Chain false ⟨-3, 4⟩ ⟨-5, 2⟩ 5 :=
  Chain.step (ok ⟨1, -1⟩ : IsRem ⟨-3, 4⟩ ⟨-5, 2⟩ ⟨-4, -1⟩) (by simp [QuadraticAlgebra.ext_iff]) (by simp)
    (Chain.step (ok ⟨1, -1⟩ : IsRem ⟨-5, 2⟩ ⟨-4, -1⟩ ⟨2, -2⟩) (by simp [QuadraticAlgebra.ext_iff]) (by simp)
    (Chain.step (ok ⟨1, -1⟩ : IsRem ⟨-4, -1⟩ ⟨2, -2⟩ ⟨0, 1⟩) (by simp [QuadraticAlgebra.ext_iff]) (by simp)
    (Chain.step (ok ⟨-1, -1⟩ : IsRem ⟨2, -2⟩ ⟨0, 1⟩ ⟨-1, 0⟩) (by simp [QuadraticAlgebra.ext_iff]) (by simp)
    (Chain.last (ok ⟨0, -1⟩ : IsRem ⟨0, 1⟩ ⟨-1, 0⟩ 0)))))

lemma c6 : Chain true ⟨-3, 4⟩ ⟨-5, 2⟩ 6 :=
  Chain.step (ok ⟨1, 0⟩ : IsRem ⟨-3, 4⟩ ⟨-5, 2⟩ ⟨2, 2⟩) (by simp [QuadraticAlgebra.ext_iff]) (fun _ r' h' => by rcases rem_m3_4_m5_2 r' h' with rfl | rfl | rfl <;> norm_num [N_eq])
    (Chain.step (ok ⟨-1, 1⟩ : IsRem ⟨-5, 2⟩ ⟨2, 2⟩ ⟨3, 0⟩) (by simp [QuadraticAlgebra.ext_iff]) (fun _ r' h' => by rcases rem_m5_2_2_2 r' h' with rfl | rfl <;> norm_num [N_eq])
    (Chain.step (ok ⟨1, 1⟩ : IsRem ⟨2, 2⟩ ⟨3, 0⟩ ⟨-1, -1⟩) (by simp [QuadraticAlgebra.ext_iff]) (fun _ r' h' => by rcases rem_2_2_3_0 r' h' with rfl | rfl <;> norm_num [N_eq])
    (Chain.step (ok ⟨-1, 1⟩ : IsRem ⟨3, 0⟩ ⟨-1, -1⟩ ⟨-1, 1⟩) (by simp [QuadraticAlgebra.ext_iff]) (fun _ r' h' => by rcases rem_3_0_m1_m1 r' h' with rfl | rfl <;> norm_num [N_eq])
    (Chain.step (ok ⟨-1, 1⟩ : IsRem ⟨-1, -1⟩ ⟨-1, 1⟩ ⟨1, 0⟩) (by simp [QuadraticAlgebra.ext_iff]) (fun _ r' h' => by rcases rem_m1_m1_m1_1 r' h' with rfl <;> norm_num [N_eq])
    (Chain.last (ok ⟨-1, 1⟩ : IsRem ⟨-1, 1⟩ ⟨1, 0⟩ 0))))))

end OMA.W239b

theorem OMA.solution : type_of% @OMA.S_mo_143065.main :=
  ⟨OMA.W239b.isDomain, fun z => ⟨OMA.W239b.N_nonneg z, OMA.W239b.N_eq_zero z⟩,
    OMA.W239b.euclid, OMA.W239b.c5, OMA.W239b.ng_m3_4_m5_2, OMA.W239b.c6, OMA.W239b.g_m3_4_m5_2⟩
