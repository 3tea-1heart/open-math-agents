import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1

/-!
# Effective bounds for the high-power weighted comparison

For n = r+1 and A = a+1, compare the two consecutive ratios after
normalization by A^l. Two exact binomial deletion formulas give a
weighted first and third moment identity. A pointwise estimate for
the trapezoidal error of a geometric sum and Young's inequality give
a uniform denominator error. The normalized numerator has a strictly
positive correction even at the exceptional integral center.

This leaves the polynomial window n < 128 A^4 l^4 with l < 128a,
or the exact center with a separate effective bound and 2l dividing A.
The power estimate also applies to l = 2 through 6 when a ≥ 127.
The remaining small-power comparison concerns only 62 odd weights.
The endpoint comparison needed below is a consequence of the known
unimodality theorem of Zhihong Li.
Credits to xg7 for the weighted moment method, o4 for the row series, @damred for the upstream
LowPair reduction and finite moment approach, and Scott Schubr for
the first-digit argument and peak offset (Location and uniqueness
of the maximum in generalized Glasby-Paseman sequences, ed. 9).
-/

namespace ModalBound
open Finset

lemma bern (x : ℝ) (hx : 0 ≤ x) (l : ℕ) :
    1 + l * (x-1) ≤ x^l := by
  simpa using one_add_mul_le_pow (show -2 ≤ x-1 by linarith) l

lemma euler (x : ℝ) (hx : 0 ≤ x) (l : ℕ) :
    0 ≤ (l:ℝ) * x^l * (x-1) - (x^l-1) ∧
    (l:ℝ) * x^l * (x-1) - (x^l-1) ≤ l * ((x-1)*(x^l-1)) := by
  constructor
  · induction l with
    | zero => simp
    | succ l ih =>
      push_cast
      rw [pow_succ]
      linarith only [ih, show 0 ≤ ((l:ℝ)+1)*x^l*(x-1)^2 by positivity]
  · linarith only [bern x hx l]

lemma step_size (x : ℝ) (hx : 0 ≤ x) (l : ℕ) :
    0 ≤ (x-1)*(x^l-1) ∧ (x-1)*(x^l-1) ≤ (x-1)*(x^(l+1)-1) := by
  constructor
  · rcases le_total x 1 with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr
        (pow_le_one₀ hx h))
    · exact mul_nonneg (by linarith) (sub_nonneg.mpr (one_le_pow₀ h))
  · rw [pow_succ]
    linarith only [show 0 ≤ x^l*(x-1)^2 by positivity]

lemma trap (x : ℝ) (hx : 0 ≤ x) (l : ℕ) :
    |2 * (x^l-1-l*(x-1)) - ((l:ℝ)-1)*((x-1)*(x^l-1))| ≤
      (l:ℝ)^2 * |x-1| * ((x-1)*(x^l-1)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    push_cast
    have h := euler x hx l
    have g := step_size x hx l
    rw [show 2 * (x^(l+1)-1-((l:ℝ)+1)*(x-1)) - ((l:ℝ)+1-1)*((x-1)*(x^(l+1)-1)) =
        2 * (x^l-1-l*(x-1)) - ((l:ℝ)-1)*((x-1)*(x^l-1)) -
          (x-1)*(l*x^l*(x-1)-(x^l-1)) by rw [pow_succ]; ring]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_nonneg h.1]
    apply (add_le_add ih (mul_le_mul_of_nonneg_left h.2 (abs_nonneg _))).trans
    calc
      _ = ((l:ℝ)^2+l) * |x-1| * ((x-1)*(x^l-1)) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α:=ℝ) l])
        (abs_nonneg _)) g.2 g.1 (by positivity)

lemma point (a Y Z : ℝ) (ha : 1 ≤ a) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hz : a * (Z-1) = -(Y-1)) (hy : Y ≤ a+1) (l : ℕ) (hl : 1 ≤ l) :
    let G := (Y-1)*(Y^l-Z^l)
    0 ≤ G ∧ (Y-1)^2*Y^l ≤ (a+1)*G ∧
    |2*(Y^l+a*Z^l-(a+1))-((l:ℝ)-1)*G| ≤ (l:ℝ)^2 * |Y-1| * G := by
  intro G
  have ha0 : 0 < a := by linarith
  have split : G = (Y-1)*(Y^l-1)+a*((Z-1)*(Z^l-1)) := by
    dsimp [G]; rw [← mul_assoc, hz]; ring
  have g0 := (step_size Y hY l).1
  have g1 := (step_size Z hZ l).1
  have g2 : 0 ≤ G := by rw [split]; positivity
  refine ⟨g2, ?_, ?_⟩
  · rcases le_total Y 1 with t|t
    · have h1 : 1 ≤ Z := by nlinarith
      have h2 : Y^l ≤ Y := by simpa using pow_le_pow_of_le_one hY t hl
      have hg : (Y-1)^2 ≤ G := by
        dsimp [G]; nlinarith [mul_nonneg (sub_nonneg.mpr t)
          (sub_nonneg.mpr (show 1-Y ≤ Z^l-Y^l by linarith [one_le_pow₀ (n:=l) h1]))]
      calc
        _ ≤ (Y-1)^2 * 1 := mul_le_mul_of_nonneg_left (h2.trans t) (sq_nonneg _)
        _ ≤ _ := by nlinarith
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl
      rw [add_comm 1 k, pow_succ]
      have ht : (Y-1)*(Y^k*Y-1) ≤ G := by
        rw [split, add_comm 1 k, pow_succ Y]; rw [add_comm 1 k] at g1; exact le_add_of_nonneg_right (mul_nonneg ha0.le g1)
      have hu : (Y-1)^2*Y^k ≤ G := by
        apply le_trans _ ht
        nlinarith [mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr (one_le_pow₀ (n:=k) t))]
      calc
        _ = ((Y-1)^2*Y^k)*Y := by ring
        _ ≤ _ := by rw [mul_comm (a+1)]; exact mul_le_mul hu hy hY g2
  · have hab : |Z-1| ≤ |Y-1| := by
      have h := congrArg abs hz
      rw [abs_mul, abs_of_pos ha0, abs_neg] at h
      nlinarith [abs_nonneg (Z-1)]
    have e2 := (trap Z hZ l).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab (sq_nonneg (l:ℝ))) g1)
    rw [split]
    rw [show 2*(Y^l+a*Z^l-(a+1))-((l:ℝ)-1)*((Y-1)*(Y^l-1)+a*((Z-1)*(Z^l-1))) =
      (2*(Y^l-1-l*(Y-1))-((l:ℝ)-1)*((Y-1)*(Y^l-1))) +
       a*(2*(Z^l-1-l*(Z-1))-((l:ℝ)-1)*((Z-1)*(Z^l-1))) by
          linarith only [congrArg (fun u : ℝ => (l:ℝ)*u) hz]]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_pos ha0]
    exact (add_le_add (trap Y hY l) (mul_le_mul_of_nonneg_left e2 ha0.le)).trans (le_of_eq (by ring))

lemma young_sum (S : Finset ℕ) (y U V W : ℕ → ℝ) (a n h Q : ℝ) (l : ℕ)
    (ha : 1 ≤ a) (hn : 0 < n) (hh : 0 < h) (h1 : h ≤ 1)
    (eh : n*h = a+1) (hq : 0 < Q) (hl : 0 < l)
    (hnq : 128*(a+1)^2 * Q^2 * (l:ℝ)^4 ≤ n)
    (u0 : ∀ i ∈ S, 0 ≤ U i)
    (u1 : ∑ i ∈ S, U i = 1) (v1 : ∑ i ∈ S, V i = 1)
    (moment : ∀ P : ℝ → ℝ, ∑ i ∈ S, P (y i) * V i = ∑ i ∈ S, P (y i-h) * U i)
    (pointwise : ∀ i ∈ S, let G := y i*(U i - V i)
      0 ≤ G ∧ (y i)^2*U i ≤ (a+1)*G ∧
      |2*(U i+a*V i-(a+1)*W i)-((l:ℝ)-1)*G| ≤ (l:ℝ)^2 * |y i| * G) :
    4*Q*|2*n*(1-∑ i ∈ S, W i)-((l:ℝ)-1)| ≤ 1 := by
  let G (i : ℕ) := y i*(U i - V i)
  have g0 (i) (hi : i ∈ S) : 0 ≤ G i := (pointwise i hi).1
  have gsum (P : ℝ → ℝ) : ∑ i ∈ S, P (y i) * (U i - V i) =
      ∑ i ∈ S, (P (y i)-P (y i-h)) * U i := by
    simp only [mul_sub, sub_mul, sum_sub_distrib, moment P]
  have gt : ∑ i ∈ S, G i = h := by
    simpa [G, ← sum_mul, ← mul_sum, u1] using gsum (fun x => x)
  have gt2 : ∑ i ∈ S, (y i)^2 * G i ≤ 8*(a+1)*h^2 := by
    calc
      _ = ∑ i ∈ S, (y i^3 - (y i-h)^3)*U i := by
        refine Eq.trans ?_ (gsum (fun x => x^3))
        exact sum_congr rfl fun i _ => by dsimp [G]; ring
      _ ≤ ∑ i ∈ S, (5*h*(a+1)*G i+3*h^3*U i) := by
        apply sum_le_sum
        intro i hi
        have e : y i^3 - (y i-h)^3 ≤ 5*h*y i^2+3*h^3 := by
          linarith only [mul_nonneg hh.le (sq_nonneg (y i+h)), mul_nonneg hh.le (sq_nonneg (y i-h))]
        linarith only [mul_le_mul_of_nonneg_right e (u0 i hi),
          mul_le_mul_of_nonneg_left (pointwise i hi).2.1 hh.le]
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, gt, u1]
        linarith only [mul_le_mul_of_nonneg_right (by linarith : h ≤ a+1) (sq_nonneg h)]
  let K := 4*Q*(l:ℝ)^2
  have hk : 0 < K := by dsimp [K]; positivity
  have sz : K^2 * (8*(a+1)*h^2) ≤ h := by
    have he : 128*(a+1) * Q^2 * (l:ℝ)^4 * h ≤ 1 := by
      apply le_of_mul_le_mul_left _ hn
      rw [show n*(128*(a+1) * Q^2 * (l:ℝ)^4 * h) =
        128*(a+1) * Q^2 * (l:ℝ)^4 * (n*h) by ring, eh]
      linarith only [hnq]
    dsimp [K]; linarith only [mul_le_mul_of_nonneg_right he hh.le]
  let E (i : ℕ) := 2*(U i + a*V i - (a+1)*W i)-((l:ℝ)-1)*G i
  have b : 8*Q*|∑ i ∈ S, E i| ≤ 2*h := by
    apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs E S) (by positivity : 0 ≤ 8*Q)).trans
    rw [mul_sum]
    calc
      _ ≤ ∑ i ∈ S, (G i + K^2 * ((y i)^2 * G i)) := by
        refine sum_le_sum fun i hi => ?_
        have he : |E i| ≤ (l:ℝ)^2 * |y i| * G i := (pointwise i hi).2.2
        have hb : 2*K*|y i| ≤ 1+K^2*(y i)^2 := by
          have sq := sq_nonneg (1-K*|y i|)
          rw [sub_sq,mul_pow,sq_abs] at sq
          linarith
        dsimp [K] at hb ⊢
        linarith only [mul_le_mul_of_nonneg_left he hq.le, mul_le_mul_of_nonneg_right hb (g0 i hi)]
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, gt]
        linarith only [(mul_le_mul_of_nonneg_left gt2 (sq_nonneg K)).trans sz]
  have ee : ∑ i ∈ S, E i = h*(2*n*(1-∑ i ∈ S, W i)-((l:ℝ)-1)) := by
    simp only [E, sum_sub_distrib, sum_add_distrib, ← mul_sum, gt, u1, v1]
    rw [show h*(2*n*(1-∑ i ∈ S, W i)-((l:ℝ)-1)) =
      2*(n*h)*(1-∑ i ∈ S, W i)-((l:ℝ)-1)*h by ring, eh]
    ring
  rw [ee, abs_mul, abs_of_pos hh] at b
  apply le_of_mul_le_mul_left _ hh
  linarith only [b]

lemma pos_sum (m r l : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    0 < ∑ i ∈ range (r+1), ((m.choose i:ℝ)*a^i)^l := by
  apply sum_pos' (fun _ _ => by positivity)
  exact ⟨0, by simp, by simp⟩

set_option maxHeartbeats 1500000 in
lemma denominator (r l : ℕ) (a Q : ℝ) (ha : 1 ≤ a) (hq : 0 < Q) (hl : 1 ≤ l)
    (hn : a+1 ≤ (r:ℝ)+1)
    (hnq : 128*(a+1)^2 * Q^2 * (l:ℝ)^4 ≤ (r:ℝ)+1) :
    let D (m : ℕ) := ∑ i ∈ range (m+1), ((m.choose i:ℝ)*a^i)^l
    4*Q*|2*((r:ℝ)+1)*(1-D (r+1)/((a+1)^l*D r))-((l:ℝ)-1)| ≤ 1 := by
  intro D
  let n : ℝ := r+1
  let A := a+1
  have ha0 : 0 < a := by linarith
  have hp : 0 < n := by dsimp [n]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  let h := A/n
  let Y (i : ℕ) := A*(n-i)/n
  let Z (i : ℕ) := A*i/(a*n)
  let y (i : ℕ) := Y i - 1
  let W (i : ℕ) := (((r+1).choose i:ℝ)*a^i)^l / (A^l*D r)
  let U (i : ℕ) := W i * Y i ^ l
  let V (i : ℕ) := W i * Z i ^ l
  let S := range (r+1+1)
  have dp : 0 < D r := pos_sum r r l a ha0.le
  have w0 (i) : 0 ≤ W i := by dsimp [W]; positivity
  have y0 (i) (hi : i ∈ S) : 0 ≤ Y i := by
    have ii : i ≤ r+1 := Nat.le_of_lt_succ (mem_range.mp hi)
    have hi' : (i:ℝ) ≤ n := by dsimp [n]; exact_mod_cast ii
    dsimp [Y]; exact div_nonneg (mul_nonneg hA.le (sub_nonneg.mpr hi')) hp.le
  have u (i : ℕ) (hi : i ≤ r+1) : U i = ((r.choose i:ℝ)*a^i)^l / D r := by
    have e : (r.choose i:ℝ)*n = ((r+1).choose i:ℝ)*(n-i) := by
      have e' := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq r i)
      push_cast [Nat.cast_sub hi] at e'
      exact e'
    have e' : ((r+1).choose i:ℝ)*a^i * Y i = (r.choose i:ℝ)*a^i * A := by
      dsimp [Y]
      field_simp
      linarith only [e]
    dsimp [U,W]
    rw [div_mul_eq_mul_div, ← mul_pow, e', mul_pow]
    field_simp
  have v (i : ℕ) : V (i+1) = ((r.choose i:ℝ)*a^i)^l / D r := by
    have e : n*(r.choose i:ℝ) = ((r+1).choose (i+1):ℝ)*((i:ℝ)+1) := by
      dsimp [n]; exact_mod_cast Nat.add_one_mul_choose_eq r i
    have e' : ((r+1).choose (i+1):ℝ)*a^(i+1) * Z (i+1) = (r.choose i:ℝ)*a^i * A := by
      dsimp [Z]
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      field_simp
      linarith only [e]
    dsimp [V,W]
    rw [div_mul_eq_mul_div, ← mul_pow, e', mul_pow]
    field_simp
  have ul : U (r+1) = 0 := by rw [u _ le_rfl]; simp [zero_pow (by omega : l ≠ 0)]
  have vf : V 0 = 0 := by simp [V,Z,zero_pow (by omega : l ≠ 0)]
  have us : ∑ i ∈ S, U i = 1 := by
    dsimp [S]
    rw [sum_range_succ, ul, add_zero]
    calc
      _ = ∑ i ∈ range (r+1), ((r.choose i:ℝ)*a^i)^l / D r :=
        sum_congr rfl fun i hi => u i (mem_range.mp hi).le
      _ = 1 := by rw [← sum_div]; exact div_self dp.ne'
  have moment (P : ℝ → ℝ) :
      ∑ i ∈ S, P (y i)*V i = ∑ i ∈ S, P (y i-h)*U i := by
    dsimp [S]
    rw [sum_range_succ' _ (r+1), vf, mul_zero, add_zero, sum_range_succ _ (r+1), ul, mul_zero, add_zero]
    refine sum_congr rfl fun i hi => ?_
    rw [u _ (mem_range.mp hi).le, v, show y (i+1) = y i-h by
      dsimp [y,Y,h]; push_cast; ring]
  have vs : ∑ i ∈ S, V i = 1 := by simpa [us] using moment (fun _ => 1)
  have ws : ∑ i ∈ S, W i = D (r+1)/(A^l*D r) := by dsimp [S,W]; rw [← sum_div]
  rw [← ws]
  apply young_sum S y U V W a n h Q l ha hp (by dsimp [h]; positivity)
    ((div_le_one hp).mpr hn) (by dsimp [h,A]; field_simp) hq hl hnq
    (fun i hi => mul_nonneg (w0 i) (pow_nonneg (y0 i hi) _)) us vs moment
  intro i hi G
  have z0 : 0 ≤ Z i := by dsimp [Z]; positivity
  have hz : a*(Z i-1) = -(Y i-1) := by dsimp [Z,Y,A]; field_simp; ring
  have hy : Y i ≤ a+1 := by
    apply (div_le_iff₀ hp).mpr
    dsimp [A]; nlinarith [show 0 ≤ (a+1)*i by positivity]
  obtain ⟨g0,g1,g2⟩ := point a (Y i) (Z i) ha (y0 i hi) z0 hz hy l hl
  have eg : G = W i*((Y i-1)*(Y i^l-Z i^l)) := by dsimp [G,y,U,V]; ring
  rw [eg]
  refine ⟨mul_nonneg (w0 i) g0, ?_, ?_⟩
  · dsimp [y,U]; linarith only [mul_le_mul_of_nonneg_left g1 (w0 i)]
  · rw [show 2*(U i+a*V i-(a+1)*W i)-((l:ℝ)-1)*(W i*((Y i-1)*(Y i^l-Z i^l))) =
        W i*(2*(Y i^l+a*Z i^l-(a+1))-((l:ℝ)-1)*((Y i-1)*(Y i^l-Z i^l))) by
          dsimp [U,V]; ring, abs_mul, abs_of_nonneg (w0 i)]
    dsimp [y]
    linarith only [mul_le_mul_of_nonneg_left g2 (w0 i)]

lemma weighted_index (r : ℕ) (b : ℕ → ℝ) (bp : 0 ≤ b 0)
    (hb : ∀ i < r, 2*b i ≤ b (i+1)) :
    ∑ i ∈ range (r+1), ((r:ℝ)+1-i)*b i ≤ 2*∑ i ∈ range (r+1), b i := by
  have t : ∑ i ∈ range (r+1), ((r:ℝ)-i)* (2*b i) ≤
      ∑ i ∈ range (r+1), ((r:ℝ)+1-i)*b i := by
    rw [sum_range_succ, sub_self, zero_mul, add_zero, sum_range_succ' _ r]
    apply le_add_of_le_of_nonneg _ (by simp; positivity)
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    rw [Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub]
    exact mul_le_mul_of_nonneg_left (hb i hi') (sub_nonneg.mpr (by exact_mod_cast hi'.le))
  simp only [sub_mul, add_mul, one_mul, mul_left_comm _ (2:ℝ), sum_sub_distrib, sum_add_distrib,
    ← mul_sum] at t ⊢
  linarith

lemma ratio_defect (n i M : ℝ) (l : ℕ) (hl : 1 ≤ l) (hn : 1 ≤ n)
    (hi : 0 ≤ i) (hi' : i+1 ≤ n) (hm : n ≤ M) :
    let z := i*M/(n*(M+(n-i)))
    1 ≤ n*(1-z^l) ∧ n*(1-z^l) ≤ 2*l*(n-i) := by
  intro z
  have hn0 : 0 < n := by linarith
  have hm0 : 0 < M+(n-i) := by linarith
  have hz : 0 ≤ z := div_nonneg (mul_nonneg hi (by linarith)) (by positivity)
  have eq : n*z = i*M/(M+(n-i)) := by dsimp [z]; field_simp
  have up : n*z ≤ i := by rw [eq]; apply (div_le_iff₀ hm0).mpr; nlinarith
  have lo : i-(n-i) ≤ n*z := by
    rw [eq]; apply (le_div_iff₀ hm0).mpr
    linarith only [mul_nonneg (by linarith : 0 ≤ n-i) (by linarith : 0 ≤ M+n-i-i)]
  have hz1 : z ≤ 1 := le_of_mul_le_mul_left (by linarith : n*z ≤ n*1) hn0
  have ez : z^l ≤ z := by simpa using pow_le_pow_of_le_one hz hz1 hl
  constructor
  · nlinarith
  · linarith only [mul_le_mul_of_nonneg_left (bern z hz l) hn0.le,
      mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) l)]

set_option maxHeartbeats 1000000 in
lemma numerator (m r l : ℕ) (a : ℝ) (ha : 3 ≤ a) (hl : 1 ≤ l)
    (hm : 2*r+1 ≤ m) :
    let N (k : ℕ) := ∑ i ∈ range (k+1), ((m.choose i:ℝ)*a^i)^l
    let n := (r:ℝ)+1
    let B := a*((m:ℝ)-r)/n
    1 ≤ n*(N (r+1) / N r - B^l) ∧ n*(N (r+1) / N r - B^l) ≤ 4*l := by
  intro N n B
  let M := (m:ℝ)-r
  let b (i : ℕ) := ((m.choose i:ℝ)*a^i)^l
  let z (i : ℕ) := i*M / (n*(M+(n-i)))
  have hn : 1 ≤ n := by dsimp [n]; simp
  have hn0 : 0 < n := by linarith
  have hm' : n ≤ M := by
    dsimp [n,M]; rw [le_sub_iff_add_le]; exact_mod_cast (by omega : r+1+r ≤ m)
  have ha0 : 0 < a := by linarith
  have hp : 0 < N r := pos_sum m r l a ha0.le
  have bp (i) : 0 ≤ b i := by dsimp [b]; positivity
  have step (i : ℕ) (hi : i ≤ r) :
      (m.choose (i+1):ℝ)*a^(i+1)*((i:ℝ)+1) =
        (m.choose i:ℝ)*a^i*(a*((m:ℝ)-i)) := by
    have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq m i)
    push_cast [Nat.cast_sub (by omega : i ≤ m)] at e
    rw [pow_succ]
    linarith only [congrArg (fun x : ℝ => x*a^i*a) e]
  have grow (i : ℕ) (hi : i < r) : 2*b i ≤ b (i+1) := by
    have h : 2*((m.choose i:ℝ)*a^i) ≤ (m.choose (i+1):ℝ)*a^(i+1) := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (i:ℝ)+1)
      rw [step i hi.le]
      have hmi : (i:ℝ)+1 ≤ (m:ℝ)-i := by
        rw [le_sub_iff_add_le]; exact_mod_cast (by omega : i+1+i ≤ m)
      linarith only [mul_le_mul_of_nonneg_left (by nlinarith : 2*((i:ℝ)+1) ≤ a*((m:ℝ)-i))
        (by positivity : 0 ≤ (m.choose i:ℝ)*a^i)]
    have h' := pow_le_pow_left₀ (by positivity) h l
    rw [mul_pow] at h'
    have tt : (2:ℝ) ≤ 2^l := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl
    exact (mul_le_mul_of_nonneg_right tt (bp i)).trans h'
  have ws : ∑ i ∈ range (r+1), z i ^ l * b i = B^l * ∑ i ∈ range r, b i := by
    rw [sum_range_succ', show z 0 = 0 by simp [z], zero_pow (by omega : l ≠ 0), zero_mul,
      add_zero, mul_sum]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    dsimp [b]
    rw [← mul_pow, ← mul_pow]
    congr 1
    have e : M+(n-((i+1:ℕ):ℝ)) = (m:ℝ)-i := by dsimp [M,n]; push_cast; ring
    have hi0 : (0:ℝ) < m-i := sub_pos.mpr (by exact_mod_cast (by omega : i < m))
    dsimp [z]
    rw [e,Nat.cast_add,Nat.cast_one]
    change _ = (a*M/n)*_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, show ((i:ℝ)+1)*M*((m.choose (i+1):ℝ)*a^(i+1)) =
        M*((m.choose (i+1):ℝ)*a^(i+1)*((i:ℝ)+1)) by ring, step i hi'.le]
    field_simp
  have last : b (r+1) = B^l * b r := by
    dsimp [b]; rw [← mul_pow B]
    congr 1
    dsimp [B,n]
    rw [div_mul_eq_mul_div, eq_div_iff hn0.ne', step _ le_rfl]; ring
  have eq : ∑ i ∈ range (r+1), n*(1-z i^l)*b i = n*(N (r+1)-B^l*N r) := by
    simp only [mul_assoc, sub_mul, one_mul, ← mul_sum, sum_sub_distrib, ws]
    change n*((∑ i ∈ range (r+1), b i)-B^l*∑ i ∈ range r, b i) =
      n*((∑ i ∈ range (r+1+1), b i)-B^l*∑ i ∈ range (r+1), b i)
    rw [sum_range_succ _ (r+1), last, sum_range_succ]
    ring
  have zi (i) (hi : i ∈ range (r+1)) : 1 ≤ n*(1-z i^l) ∧ n*(1-z i^l) ≤ 2*l*(n-i) :=
    ratio_defect n i M l hl hn (by positivity)
      (by dsimp [n]; exact_mod_cast (mem_range.mp hi : i+1 ≤ r+1)) hm'
  rw [div_sub' hp.ne', mul_comm (N r) (B^l), ← mul_div_assoc, le_div_iff₀ hp, div_le_iff₀ hp, ← eq, one_mul]
  constructor
  · exact sum_le_sum fun i hi => le_mul_of_one_le_left (bp _) (zi i hi).1
  · calc
      _ ≤ ∑ i ∈ range (r+1), 2*l*(n-i)*b i :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (zi i hi).2 (bp _)
      _ ≤ _ := by
        simp only [mul_assoc, ← mul_sum]
        change _ ≤ 4*((l:ℝ)*∑ i ∈ range (r+1), b i)
        dsimp [n]
        linarith only [mul_le_mul_of_nonneg_left (weighted_index r b (bp 0) grow)
          (Nat.cast_nonneg (α:=ℝ) l)]

lemma big_power (A : ℝ) (l : ℕ) (ha : 4 ≤ A) (hl : 7 ≤ l) : 64*l*A ≤ A^l := by
  induction l, hl using Nat.le_induction with
  | base =>
    norm_num
    have h := pow_le_pow_left₀ (by norm_num) ha 6
    rw [show A^7=A^6*A by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num at h; linarith) (by linarith)
  | succ l hl ih =>
    rw [pow_succ]
    push_cast
    have hl' : (7:ℝ) ≤ l := by exact_mod_cast hl
    linarith only [mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ A),
      mul_le_mul_of_nonneg_right (by nlinarith : (l:ℝ)+1 ≤ l*A) (by linarith : 0 ≤ A)]

lemma big_weight (A : ℝ) (l : ℕ) (ha : 128 ≤ A) (hl : 2 ≤ l) : 64*l*A ≤ A^l := by
  induction l, hl using Nat.le_induction with
  | base => push_cast; nlinarith
  | succ l hl ih =>
    rw [pow_succ]
    push_cast
    have hl' : (2:ℝ) ≤ l := by exact_mod_cast hl
    linarith only [mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ A),
      mul_le_mul_of_nonneg_right (by nlinarith : (l:ℝ)+1 ≤ l*A) (by linarith : 0 ≤ A)]

lemma close_center (A n F R : ℝ) (l : ℕ) (ha : 4 ≤ A) (hl : 2 ≤ l) (hpower : 64*l*A ≤ A^l)
    (hn : 128*A^4 * (l:ℝ)^4 ≤ n) (hF : 0 ≤ F) (hf : n*(1-F) ≤ 3)
    (num : 1 ≤ n*(A^l*R-(A*F)^l) ∧ n*(A^l*R-(A*F)^l) ≤ 4*l)
    (den : 4*A*|2*n*(1-R)-((l:ℝ)-1)| ≤ 1) :
    |2*l*A*n*(1-F) - ((l:ℝ)-1)*A| < 1 := by
  have hp : 0 < A := by linarith
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hl' : (2:ℝ) ≤ l := by exact_mod_cast hl
  rw [mul_pow] at num
  have z : 0 ≤ n*(R-F^l) := by
    apply nonneg_of_mul_nonneg_left _ (pow_pos hp l)
    linarith only [num.1]
  have z' : 16*A*(n*(R-F^l)) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (by linarith : (0:ℝ) < 4*l)
    linarith only [mul_le_mul_of_nonneg_right hpower z, num.2]
  have h1 := mul_le_mul_of_nonneg_left (le_abs_self (2*n*(1-R)-((l:ℝ)-1))) hp.le
  have h2 := mul_le_mul_of_nonneg_left (neg_le_abs (2*n*(1-R)-((l:ℝ)-1))) hp.le
  have hb := mul_le_mul_of_nonneg_left (bern F hF l) hn0.le
  have lb : -1 < 2*l*A*n*(1-F)-((l:ℝ)-1)*A := by
    linarith only [den,h2,mul_le_mul_of_nonneg_left hb hp.le,mul_nonneg hp.le z]
  have he : F ≤ 1 := by
    by_contra! hh
    have t : 0 ≤ 2*(l:ℝ)*A*n*(F-1) := by exact mul_nonneg (by positivity) (by linarith)
    nlinarith only [lb,t,mul_le_mul_of_nonneg_right hl' hp.le,ha]
  have taylor : F^l-1+l*(1-F) ≤ (l:ℝ)^2*(1-F)^2 := by
    linarith only [(euler F hF l).1, mul_le_mul_of_nonneg_left (bern F hF l)
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) l) (sub_nonneg.mpr he))]
  have scl : 72*A*(l:ℝ)^2 ≤ n := by
    have h : A ≤ A^4 := by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ A) (by decide : 1 ≤ 4)
    have j : (l:ℝ)^2 ≤ (l:ℝ)^4 := pow_le_pow_right₀ (by linarith) (by decide)
    exact le_trans (by gcongr; norm_num : 72*A*(l:ℝ)^2 ≤ 128*A^4*(l:ℝ)^4) hn
  have err : 8*A*n*(F^l-1+l*(1-F)) ≤ 1 := by
    apply le_of_mul_le_mul_left _ hn0
    have h : (n*(1-F))^2 ≤ 3^2 := pow_le_pow_left₀ (mul_nonneg hn0.le (sub_nonneg.mpr he)) hf 2
    linarith only [mul_le_mul_of_nonneg_left taylor (by positivity : 0 ≤ A*n^2),
      mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ A*(l:ℝ)^2),scl]
  exact abs_lt.mpr ⟨lb, by linarith only [den,h1,z',err]⟩

lemma center_impossible (A n F R : ℝ) (l : ℕ) (ha : 4 ≤ A) (hn : 0 < n)
    (hF : 0 ≤ F) (num : 1 ≤ n*(A^l*R-(A*F)^l))
    (den : 4*A^l*|2*n*(1-R)-((l:ℝ)-1)| ≤ 1)
    (eq : 2*l*A*n*(1-F) = ((l:ℝ)-1)*A) : False := by
  have hp : 0 < A := by linarith
  have h := mul_le_mul_of_nonneg_left (neg_le_abs (2*n*(1-R)-((l:ℝ)-1))) (pow_pos hp l).le
  have e : 2*l*n*(1-F) = (l:ℝ)-1 := mul_left_cancel₀ hp.ne' (by linarith only [eq])
  rw [mul_pow] at num
  linarith only [num, den, h, congrArg (fun x : ℝ => A^l*x) e,
    mul_le_mul_of_nonneg_left (bern F hF l) (by positivity : 0 ≤ A^l*n)]

open OMA.S_arxiv_2604_14639

set_option maxHeartbeats 1600000 in
theorem cutoff (a l m r : ℕ) (ha : 3 ≤ a) (hl : 2 ≤ l) (reg : 7 ≤ l ∨ 127 ≤ a) (hr : a ≤ r)
    (hm : r ≤ (a*m+a+2)/(2*a+1)) (tie : x m l a r = x m l a (r+1))
    (h : 128*(a+1)^4*l^4 ≤ r+1) :
    2*l*((a+1)*(r+1))+(a+1) = l*(a+1)+2*l*(a*(m-r)) ∧
    r+1 < 128*(a+1)^2*((a+1)^l)^2*l^4 := by
  rw [Nat.le_div_iff_mul_le (by omega)] at hm
  have hlarge : a+4 ≤ r := by
    have h1 : a+1 ≤ (a+1)^4 := Nat.le_self_pow (by decide) _
    have h2 := Nat.le_mul_of_pos_right (128*(a+1)^4) (by positivity : 0 < l^4)
    omega
  have hm' : 2*r+1 ≤ m := by
    by_contra! hc
    nlinarith
  have hmr : r ≤ m := by omega
  let A : ℝ := a+1
  let n : ℝ := r+1
  let D (k : ℕ) := ∑ i ∈ range (k+1), ((k.choose i:ℝ)*(a:ℝ)^i)^l
  let N (k : ℕ) := ∑ i ∈ range (k+1), ((m.choose i:ℝ)*(a:ℝ)^i)^l
  let B := (a:ℝ)*((m:ℝ)-r)/n
  let F := B/A
  let R := D (r+1)/(A^l*D r)
  have ha3 : (3:ℝ) ≤ a := by exact_mod_cast ha
  have ha4 : 4 ≤ A := by dsimp [A]; linarith
  have hn0 : 0 < n := by dsimp [n]; positivity
  have hA : 0 < A := by linarith
  have han : A ≤ n := by dsimp [A,n]; exact_mod_cast Nat.add_le_add_right hr 1
  have hf : 0 ≤ F := by
    have : (0:ℝ) ≤ m-r := sub_nonneg.mpr (by exact_mod_cast hmr)
    dsimp [F,B]; positivity
  have eq : A*n*(1-F) = A*n-a*((m:ℝ)-r) := by dsimp [F,B]; field_simp
  have hf' : n*(1-F) ≤ 3 := by
    apply le_of_mul_le_mul_left _ hA
    have hh : (r:ℝ)*(2*a+1) ≤ (a:ℝ)*m+a+2 := by exact_mod_cast hm
    dsimp [A,n] at eq ⊢
    linarith only [hh,eq,ha3]
  have dp (k : ℕ) : 0 < D k := pos_sum k k l a (by positivity)
  have np : 0 < N r := pos_sum m r l a (by positivity)
  change N r / D r = N (r+1) / D (r+1) at tie
  have link : A^l * R = N (r+1)/N r := by
    have e := (div_eq_div_iff (dp r).ne' (dp (r+1)).ne').mp tie
    have dr := dp r
    dsimp [R]
    rw [← mul_div_assoc, div_eq_div_iff (by positivity) np.ne']
    linarith only [congrArg (fun x : ℝ => A^l*x) e]
  have num : 1 ≤ n*(A^l*R-(A*F)^l) ∧ n*(A^l*R-(A*F)^l) ≤ 4*l := by
    rw [link, show A*F=B by dsimp [F]; field_simp]
    exact numerator m r l a ha3 (by omega) hm'
  have den (Q : ℝ) (hq : 0 < Q) (b : 128*A^2*Q^2*(l:ℝ)^4 ≤ n) :
      4*Q*|2*n*(1-R)-((l:ℝ)-1)| ≤ 1 :=
    denominator r l a Q (by linarith) hq (by omega) han b
  have hn : 128*A^4*(l:ℝ)^4 ≤ n := by dsimp [A,n]; exact_mod_cast h
  have hpower : 64*l*A ≤ A^l := by
    rcases reg with h7 | h127
    · exact big_power A l ha4 h7
    · exact big_weight A l (by dsimp [A]; exact_mod_cast (show 128 ≤ a+1 by omega)) hl
  have close := close_center A n F R l ha4 hl hpower hn hf hf' num
    (den A hA (by linarith only [hn]))
  have eq' : 2*(l:ℝ)*A*n*(1-F)-((l:ℝ)-1)*A =
      (2*l*(A*n)+A) - (l*A+2*l*(a*((m:ℝ)-r))) := by
    linarith only [congrArg (fun x : ℝ => (l:ℝ)*x) eq]
  have exact_c : 2*l*((a+1)*(r+1))+(a+1) = l*(a+1)+2*l*(a*(m-r)) := by
    rw [eq', abs_lt] at close
    dsimp [A,n] at close
    have e1 : (2:ℝ)*l*((a+1:ℝ)*(r+1))+(a+1:ℝ) < (l*(a+1:ℝ)+2*l*(a*((m-r:ℕ):ℝ)))+1 := by
      rw [Nat.cast_sub hmr]; linarith
    have en1 : 2*l*((a+1)*(r+1))+(a+1) < l*(a+1)+2*l*(a*(m-r))+1 := by exact_mod_cast e1
    · have e := close.1
      have e' : l*(a+1:ℝ)+2*l*(a*((m-r:ℕ):ℝ)) < (2:ℝ)*l*((a+1:ℝ)*(r+1))+(a+1:ℝ)+1 := by
        rw [Nat.cast_sub hmr]; linarith
      have en : l*(a+1)+2*l*(a*(m-r)) < 2*l*((a+1)*(r+1))+(a+1)+1 := by exact_mod_cast e'
      omega
  refine ⟨exact_c, ?_⟩
  by_contra! hh
  have cc : 2*(l:ℝ)*(A*n)+A = l*A+2*l*(a*((m:ℝ)-r)) := by
    dsimp [A,n]; rw [← Nat.cast_sub hmr]; exact_mod_cast exact_c
  exact center_impossible A n F R l ha4 hn0 hf num.1
    (den (A^l) (by positivity) (by dsimp [A,n]; exact_mod_cast hh)) (by linarith only [cc,eq'])

lemma dominate (p l : ℕ) (hp : 3 ≤ p) (hl : 128*p ≤ l) :
    (128*l^8)^(2*p) ≤ p^l := by
  induction l, hl using Nat.le_induction with
  | base =>
    rw [pow_mul, pow_mul p 128 p]
    apply Nat.pow_le_pow_left
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul p, ← mul_assoc] -- split the exponent
    have e := Nat.pow_le_pow_left hp 112
    rw [show p^128=p^112*p^(8*2) by rw [← pow_add]]
    exact Nat.mul_le_mul_right _ ((by decide : 128^2*(128^8)^2 ≤ 3^112).trans e)
  | succ l hl ih =>
    have hl' : (128:ℝ)*p ≤ l := by exact_mod_cast hl
    have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
    have h : (0:ℝ) < l+1 := by positivity
    have e := bern ((l:ℝ)/(l+1)) (by positivity) (8*(2*p))
    have b : (1:ℝ)/2 ≤ ((l:ℝ)/(l+1))^(8*(2*p)) := by
      apply le_trans _ e
      push_cast
      field_simp
      linarith
    rw [div_pow, le_div_iff₀ (by positivity)] at b
    have c : (l+1)^(8*(2*p)) ≤ 2*l^(8*(2*p)) := by
      exact_mod_cast (show ((l:ℝ)+1)^(8*(2*p)) ≤ 2*(l:ℝ)^(8*(2*p)) by linarith)
    rw [pow_succ p l]
    apply le_trans _ (Nat.mul_le_mul ih (show 2 ≤ p by omega))
    rw [mul_pow 128, mul_pow 128, ← pow_mul (l+1), ← pow_mul l]
    exact (Nat.mul_le_mul_left (128^(2*p)) c).trans (le_of_eq (by ring))

lemma exponent_limit {a l r p : ℕ} [hp : Fact p.Prime] (ha : 3 ≤ a) (ho : Odd a)
    (hl : 2 ≤ l) (hd : a^l ∣ (r+1)^l-r^l) (pa : p ∣ a)
    (bound : r+1 < 128*(a+1)^4*l^4) : l < 128*a := by
  have h3 : 3 ≤ p := by
    have := hp.out.two_le
    have hn : ¬ 2 ∣ a := by obtain ⟨u,hu⟩ := ho; omega
    by_contra! h; exact hn ((by omega : p = 2) ▸ pa)
  have odd := hp.out.odd_of_ne_two (by omega)
  have hl0 : 0 < l := by omega
  have hq : 0 < p-1 := by omega
  have hd' := (pow_dvd_pow_of_dvd pa l).trans hd
  have he := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (by omega : r ≤ r+1) l)).mpr hd'
  have hx : ¬ p ∣ r := by
    intro h
    have h' := hp.out.dvd_of_dvd_pow ((he.dvd_iff (dvd_pow_self p hl0.ne')).mp (dvd_pow h hl0.ne'))
    have := Nat.dvd_sub h' h
    simp [hp.out.not_dvd_one] at this
  have hy : ¬ p ∣ r+1 := fun h => hx (hp.out.dvd_of_dvd_pow
    ((he.dvd_iff (dvd_pow_self p hl0.ne')).mpr (dvd_pow h hl0.ne')))
  let q := p-1
  have t : r^q < (r+1)^q := Nat.pow_lt_pow_left (by omega) hq.ne'
  have hmod (x : ℕ) (h : ¬p ∣ x) : x^q ≡ 1 [MOD p] := by
    simpa [Nat.totient_prime hp.out, q] using Nat.ModEq.pow_totient
      (hp.out.coprime_iff_not_dvd.mpr h).symm
  have e := he.pow q
  rw [← pow_mul, ← pow_mul, Nat.mul_comm l q, pow_mul, pow_mul] at e
  have h := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left t.le l)).mp e
  rw [padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_left t hl0.ne')),
    padicValNat.pow_sub_pow odd t ((Nat.modEq_iff_dvd' t.le).mp
      ((hmod _ hx).trans (hmod _ hy).symm)) (fun d => hy (hp.out.dvd_of_dvd_pow d)) hl0.ne'] at h
  have hval : 2*padicValNat p l ≤ l := by
    have d (s : ℕ) : 2*s ≤ p^s := by
      induction s with
      | zero => simp
      | succ s ih => rw [pow_succ]; nlinarith [show 0 < p^s by positivity]
    exact (d _).trans (Nat.le_of_dvd hl0 ((padicValNat_dvd_iff_le hl0.ne').mpr le_rfl))
  let k := padicValNat p ((r+1)^q-r^q)
  have hpw : p^l ≤ ((r+1)^q)^2 := by
    have hdv : p^k ∣ (r+1)^q-r^q := (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt t)).mpr le_rfl
    calc
      _ ≤ p^(k*2) := Nat.pow_le_pow_right hp.out.pos (by dsimp [k]; omega)
      _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left ((Nat.le_of_dvd
        (Nat.sub_pos_of_lt t) hdv).trans (Nat.sub_le _ _)) _
  by_contra! big
  have hpa := Nat.le_of_dvd (by omega : 0 < a) pa
  have e1 : r+1 < 128*l^8 := by
    apply bound.trans_le
    rw [show 8=4+4 by decide, pow_add, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  apply (not_lt_of_ge ((dominate p l h3 (by omega)).trans hpw))
  rw [← pow_mul, mul_comm 2 p]
  exact (Nat.pow_lt_pow_left e1 (by dsimp [q]; omega : q*2 ≠ 0)).trans_le
    (Nat.pow_le_pow_right (by positivity) (by dsimp [q]; omega))

lemma center_mod (a l r m : ℕ) (ha : 3 ≤ a) (ho : Odd a) (hl : 2 ≤ l)
    (cc : 2*l*((a+1)*(r+1))+(a+1) = l*(a+1)+2*l*(a*(m-r)))
    (hd : a^l ∣ (r+1)^l-r^l) :
    2*l ∣ a+1 ∧ (l-1)^l ≡ ((a-1)*(l+1))^l [MOD a] := by
  constructor
  · have hh : 2*l ∣ l*(a+1) := by
      obtain ⟨k,hk⟩ := ho
      exact ⟨k+1, by rw [hk]; ring⟩
    exact (Nat.dvd_add_right (dvd_mul_right (2*l) _)).mp
      (cc.symm ▸ dvd_add hh (dvd_mul_right _ _) : 2*l ∣ 2*l*((a+1)*(r+1))+(a+1))
  have hm : a+1 ≡ 1 [MOD a] := by simp [Nat.ModEq]
  have he : 2*l*(r+1)+1 ≡ l [MOD a] := by
    have h := ((hm.mul_right (r+1)).mul_left (2*l)).add hm
    rw [cc, one_mul] at h
    apply h.symm.trans
    rw [show 2*l*(a*(m-r)) = a*(2*l*(m-r)) by ring]
    apply Nat.ModEq.trans _ (show l*1 ≡ l [MOD a] by simp [Nat.ModEq])
    apply Nat.ModEq.trans _ (hm.mul_left l)
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_right a _)
  have hr : 2*l*r ≡ (a-1)*(l+1) [MOD a] := by
    apply Nat.ModEq.add_right_cancel' (2*l+1)
    conv_lhs => rw [show 2*l*r+(2*l+1) = 2*l*(r+1)+1 by ring]
    apply he.trans
    rw [show (a-1)*(l+1)+(2*l+1) = l+a*(l+1) by nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ a)]]
    exact (Nat.add_modEq_left_iff.mpr (dvd_mul_right a _)).symm
  have hn : 2*l*(r+1) ≡ l-1 [MOD a] :=
    Nat.ModEq.add_right_cancel' 1 (by rw [Nat.sub_add_cancel (by omega : 1 ≤ l)]; exact he)
  have hh := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (by omega : r ≤ r+1) l)).mpr
    ((dvd_pow_self a (by omega : l ≠ 0)).trans hd)
  apply (hn.pow l).symm.trans
  apply Nat.ModEq.trans _ (hr.pow l)
  rw [mul_pow,mul_pow (2*l)]
  exact hh.symm.mul_left _


lemma forced (l a m r : ℕ) (ha : 2 ≤ a) (hl : 0 < l) (hr : 1 ≤ r)
    (tie : x m l a r = x m l a (r+1)) :
    let D (k : ℕ) := ∑ i ∈ range (k+1), (k.choose i*a^i)^l
    Odd a ∧ 2 ≤ l ∧ a ≤ r ∧ a^l ∣ (r+1)^l-r^l ∧
      D r ≡ D (r+1) [MOD a^(l*(r+1))] := by
  intro D
  let N (k : ℕ) := ∑ i ∈ range (k+1), (m.choose i*a^i)^l
  let B := a^l
  have ha0 : 0 < a := by omega
  have base (m r : ℕ) : (∑ i ∈ range (r+1), (m.choose i*a^i)^l) =
      1+B*∑ i ∈ range r, (m.choose (i+1)*a^i)^l := by
    rw [sum_range_succ', add_comm, mul_sum]
    simp only [Nat.choose_zero_right,pow_zero,one_mul,one_pow]
    congr 1
    apply sum_congr rfl
    intro i _
    dsimp [B]; rw [pow_succ]; ring
  have co : (N r).Coprime a := by
    refine Nat.coprime_of_mul_modEq_one 1 ?_
    rw [mul_one]
    dsimp [N]
    rw [base]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_pow_self a hl.ne') _)
  unfold x at tie
  rw [div_eq_div_iff (pos_sum r r l a (by positivity)).ne'
      (pos_sum (r+1) (r+1) l a (by positivity)).ne'] at tie
  have eq : N r * D (r+1) = N (r+1) * D r := by dsimp [N,D]; exact_mod_cast tie
  have test : D r ≡ D (r+1) [MOD a^(l*(r+1))] := by
    apply Nat.ModEq.cancel_left_of_coprime (co.symm.pow_left _).gcd_eq_one
    rw [eq]
    apply Nat.ModEq.mul_right
    apply Nat.ModEq.symm
    dsimp [N]
    rw [sum_range_succ _ (r+1)]
    rw [mul_pow, ← pow_mul, mul_comm (r+1)]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_left _ _)
  have trunc (n : ℕ) (hn : 1 ≤ n) : D n ≡ 1+B*n^l [MOD B*B] := by
    dsimp [D]
    rw [base]
    apply Nat.ModEq.add_left
    apply Nat.ModEq.mul_left'
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [sum_range_succ',add_comm]
    simp only [zero_add, Nat.choose_one_right,pow_zero,mul_one]
    apply Nat.add_modEq_left_iff.mpr
    apply dvd_sum
    intro i _
    exact pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _) _
  have b0 : 0 < B := pow_pos ha0 _
  have e : B*B ∣ a^(l*(r+1)) := by
    dsimp [B]; rw [← pow_add]; exact pow_dvd_pow _ (by nlinarith)
  have first := (trunc r hr).symm.trans ((test.of_dvd e).trans (trunc _ (by omega)))
  have mf := Nat.ModEq.mul_left_cancel' b0.ne' (Nat.ModEq.add_left_cancel' 1 first)
  have dh := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (by omega : r ≤ r+1) l)).mp mf
  have lt := Nat.pow_lt_pow_left (by omega : r < r+1) hl.ne'
  have size : a^l ≤ (r+1)^l-r^l := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) dh
  have ao : Odd a := by
    by_contra h
    have e2 : 2 ∣ a := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp h)
    have t := mf.of_dvd (dvd_pow e2 hl.ne')
    have h2 := t.dvd_iff (dvd_refl 2)
    have p (x : ℕ) : 2 ∣ x^l ↔ 2 ∣ x :=
      ⟨Nat.prime_two.dvd_of_dvd_pow,fun h => dvd_pow h hl.ne'⟩
    rw [p,p] at h2
    omega
  refine ⟨ao, ?_, ?_, dh, test⟩
  · by_contra! h
    rw [show l = 1 by omega, pow_one, pow_one, pow_one] at size
    omega
  · by_contra! h
    have := Nat.pow_le_pow_left (by omega : r+1 ≤ a) l
    have rp : 0 < r^l := by positivity
    omega

end ModalBound

namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R2
open OMA.S_arxiv_2604_14639 Finset ModalBound

/-- Weak comparison at equal window endpoints, implied by known unimodality. -/
def H1 : Prop :=
  ∀ l a m r : ℕ, 0 < l → 2 ≤ a → 5 ≤ m → (a*m+a+2)/(2*a+1) = r+1 →
    x m l a r = x m l a (r+2) → x m l a r ≤ x m l a (r+1)

/-- Only small powers at the first 62 odd weights need a separate estimate. -/
def H2 : Prop :=
  ∀ a l m r : ℕ, 3 ≤ a → a < 127 → Odd a → 2 ≤ l → l ≤ 6 → 5 ≤ m →
    a ≤ r → (a*m+a+2)/(2*a+1) ≤ r+1 → r ≤ (a*m+a+2)/(2*a+1) →
    a^l ∣ (r+1)^l-r^l → x m l a r ≠ x m l a (r+1)

/-- For the regular window, a polynomially bounded congruence test at each weight. -/
def H3 : Prop :=
  let D (a l k : ℕ) := ∑ i ∈ range (k+1), (k.choose i*a^i)^l
  ∀ a l r : ℕ, 3 ≤ a → Odd a → 2 ≤ l → (7 ≤ l ∨ 127 ≤ a) →
    l < 128*a → a ≤ r → r+1 < 128*(a+1)^4*l^4 → a^l ∣ (r+1)^l-r^l →
    ¬ D a l r ≡ D a l (r+1) [MOD a^(l*(r+1))]

/-- For longer rows only the exact center can give a tie. The center fixes
the value of m and restricts the exponent and the weight simultaneously. -/
def H4 : Prop :=
  let D (a l k : ℕ) := ∑ i ∈ range (k+1), (k.choose i*a^i)^l
  ∀ a l r m : ℕ, 3 ≤ a → Odd a → 2 ≤ l → (7 ≤ l ∨ 127 ≤ a) → 2*l ∣ a+1 →
    (l-1)^l ≡ ((a-1)*(l+1))^l [MOD a] →
    128*(a+1)^4*l^4 ≤ r+1 → r+1 < 128*(a+1)^2*((a+1)^l)^2*l^4 →
    2*l*((a+1)*(r+1))+(a+1) = l*(a+1)+2*l*(a*(m-r)) →
    a^l ∣ (r+1)^l-r^l → D a l r ≡ D a l (r+1) [MOD a^(l*(r+1))] →
    x m l a r ≠ x m l a (r+1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1.H1 := by
  intro weak low short long l a m r s hl ha hm wr wr' ws ws' hrs _ tie
  have hr : 1 ≤ r := by
    have h : 2 ≤ (a*m+a+2)/(2*a+1) := by rw [Nat.le_div_iff_mul_le (by omega)]; nlinarith
    omega
  have hm' : r ≤ (a*m+a+2)/(2*a+1) := by omega
  by_cases best : x m l a r < x m l a (r+1)
  · exact ⟨r+1,by omega,by omega,best⟩
  have adj : x m l a r = x m l a (r+1) := by
    rcases show s=r+1 ∨ s=r+2 by omega with h|h
    · exact h ▸ tie
    · rw [h] at tie
      exact le_antisymm (weak l a m r hl ha hm (by omega) tie) (le_of_not_gt best)
  obtain ⟨ho,hl2,har,hd,test⟩ := forced l a m r ha hl hr adj
  have ha3 : 3 ≤ a := by obtain ⟨k,hk⟩ := ho; omega
  exfalso
  by_cases reg : 7 ≤ l ∨ 127 ≤ a
  · rcases lt_or_ge (r+1) (128*(a+1)^4*l^4) with small|large
    · have : Fact (a.minFac.Prime) := ⟨Nat.minFac_prime (by omega)⟩
      have el := exponent_limit ha3 ho hl2 hd (Nat.minFac_dvd a) small
      exact short a l r ha3 ho hl2 reg el har small hd test
    · obtain ⟨cc,ub⟩ := cutoff a l m r ha3 hl2 reg har hm' adj large
      obtain ⟨dv,md⟩ := center_mod a l r m ha3 ho hl2 cc hd
      exact long a l r m ha3 ho hl2 reg dv md large ub cc hd test adj
  · exact low a l m r ha3 (by omega) ho hl2 (by omega) hm har wr hm' hd adj

end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R2
