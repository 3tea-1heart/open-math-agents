import OMAReductions.R_Constant7b_c7b_upper_bound_R2
import Mathlib
/-!
本步将 H3 的同步逼近下界转化为 Γ(1/4) 的有理逼近下界。
高度取分子绝对值与分母较大者的自然对数。

改编自 Prajay Basu, github.com/prajaybasu/gamma-measure, 8ffad043。
适配 Lean 4.33.1 并重新选取估计常数。
MIT License

Copyright (c) 2026 Prajay Basu

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
noncomputable section
section
namespace GammaMeasure
open Finset
theorem summed_diaz {ι : Type*} (I : Finset ι) (e d τ w B : ι → ℝ)
    (D t β C : ℝ) (hD : 1 ≤ D)
    (he : ∀ i ∈ I, 0 ≤ e i) (hd : ∀ i ∈ I, 1 ≤ d i ∧ d i ≤ D)
    (hτ : ∀ i ∈ I, 0 ≤ τ i)
    (deg : ∑ i ∈ I, e i * d i ≤ D) (mass : ∑ i ∈ I, e i * τ i ≤ t)
    (cost : ∑ i ∈ I, e i * B i ≤ C) (weight : β * D * t ≤ ∑ i ∈ I, e i * w i)
    (root : ∀ i ∈ I, w i ≤ d i * τ i / 3 + 2 * B i + d i * Real.log 2 + d i * Real.log (d i) / 6) :
    β*D*t ≤ D*t/3 + 2*C + D*(Real.log 2 + Real.log D/6) := by
  let l := Real.log 2 + Real.log D/6
  have hl : 0 ≤ l := by dsimp [l]; positivity [Real.log_nonneg hD]
  have hi (i : ι) (h : i ∈ I) :
      e i*w i ≤ (D/3)*(e i*τ i) + 2*(e i*B i) + l*(e i*d i) := by
    have hlog := Real.log_le_log (by linarith [(hd i h).1]) (hd i h).2
    have ht := mul_le_mul_of_nonneg_right (hd i h).2 (hτ i h)
    have hs := mul_le_mul_of_nonneg_left hlog (show 0 ≤ d i by linarith [(hd i h).1])
    apply (mul_le_mul_of_nonneg_left (root i h) (he i h)).trans
    dsimp [l]
    nlinarith [mul_nonneg (he i h) (sub_nonneg.mpr ht),
      mul_nonneg (he i h) (sub_nonneg.mpr hs)]
  have total := weight.trans (sum_le_sum hi)
  simp only [sum_add_distrib, ← mul_sum] at total
  calc
    _ ≤ _ := total
    _ ≤ (D/3)*t + 2*C + l*D := by gcongr
    _ = _ := by dsimp [l]; ring
theorem conversion_contradiction {D m h β U c K η ℓ : ℝ}
    (hD : 0 < D) (hm : 0 < m) (hh : 0 < h)
    (accept : U * D + c * K * m + 1 < η * D * m)
    (margin : 2 * η < β - 1 / 3 - ℓ / (m * h)) :
    ¬ β*D*(m*h) ≤ D*(m*h)/3 + 2*((U*D+c*K*m)*h) + D*ℓ := by
  have hmh := mul_pos hm hh
  have hbudget : ℓ/(m*h) < β-1/3-2*η := by linarith
  have hlog := (div_lt_iff₀ hmh).mp hbudget
  nlinarith [mul_lt_mul_of_pos_left hlog hD, mul_lt_mul_of_pos_right accept hh]
theorem separation_cost {ι : Type*} (I : Finset ι) (e d τ : ι → ℝ)
    (D m K U c h : ℝ) (hK : 0 ≤ K) (hc : 0 ≤ c) (hh : 0 ≤ h)
    (degree : ∑ i ∈ I, e i * d i ≤ D) (height : ∑ i ∈ I, e i * τ i ≤ m * h)
    (number : ∑ i ∈ I, e i ≤ D) (margin : 10 * K + Real.log 100 ≤ (U - K) * h)
    (hD : 0 ≤ D) :
    ∑ i ∈ I, e i*(K*d i*(h+10)+c*K*τ i+Real.log 100) ≤ (U*D+c*K*m)*h := by
  calc
    _ = (K*(h+10))*(∑ i ∈ I, e i*d i) + (c*K)*(∑ i ∈ I, e i*τ i) +
        Real.log 100*(∑ i ∈ I, e i) := by
      simp only [mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intros; ring
    _ ≤ (K*(h+10))*D + c*K*(m*h) + Real.log 100*D := by gcongr
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right margin hD]
theorem height_to_denominator (x : ℝ) (hx : |x| < 4) (H₀ J ε : ℝ)
    (hJ : 0 ≤ J) (hε : 0 < ε) (a : ℤ) (q : ℕ) (hq : 1 < q)
    (large : H₀ ≤ Real.log q) (loss : J * Real.log 5 < ε * Real.log q)
    (estimate : let h := Real.log (max |(a : ℝ)| (q : ℝ))
                H₀ ≤ h → Real.exp (-J * h) < |x - (a : ℝ) / q|) :
    (q:ℝ)^(-(J+ε)) < |x-(a:ℝ)/q| := by
  have hq1 : (1:ℝ) < q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := zero_lt_one.trans hq1
  have bound := estimate (large.trans (Real.log_le_log hq0 (le_max_right _ _)))
  rw [Real.rpow_def_of_pos hq0]
  by_cases close : |x-(a:ℝ)/q| ≤ 1
  · have hratio : |(a:ℝ)/q| < 5 := by
      have := abs_sub_le ((a:ℝ)/q) x 0
      rw [sub_zero,sub_zero,abs_sub_comm] at this
      linarith
    rw [abs_div, abs_of_pos hq0] at hratio
    have hmax : max |(a:ℝ)| (q:ℝ) ≤ 5*q :=
      max_le (le_of_lt ((div_lt_iff₀ hq0).mp hratio)) (by linarith)
    have hlog := Real.log_le_log (hq0.trans_le (le_max_right _ _)) hmax
    rw [Real.log_mul (by norm_num) hq0.ne'] at hlog
    apply lt_trans _ bound
    apply Real.exp_lt_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hlog hJ]
  · apply (Real.exp_lt_one_iff.mpr ?_).trans (lt_of_not_ge close)
    exact mul_neg_of_pos_of_neg (Real.log_pos hq1) (by linarith)
theorem diaz_log_weight (d : ℕ) (hd : 0 < d) (v R B τ : ℝ)
    (hv : 0 ≤ v) (far : Real.exp (-B) ≤ R)
    (diaz : R ^ 6 ≤ v ^ 3 * (2 : ℝ) ^ (3 * d) * (d : ℝ) ^ ((d : ℝ) / 2) * Real.exp (τ * d)) :
    0 < v ∧ -Real.log v ≤ (d:ℝ)*τ/3 + 2*B + d*Real.log 2 + d*Real.log d/6 := by
  have hR := (Real.exp_pos _).trans_le far
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hv' : 0 < v := by
    rcases hv.eq_or_lt with he|h
    · rw [← he] at diaz
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at diaz
      exact False.elim ((not_le.mpr (pow_pos hR 6)) diaz)
    · exact h
  have hl := Real.log_le_log (pow_pos hR 6) diaz
  have hlR := Real.log_le_log (Real.exp_pos _) far
  rw [Real.log_exp] at hlR
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_rpow hd',Real.log_exp] at hl
  push_cast at hl
  exact ⟨hv', by linarith⟩
theorem three_term_exclusion {a b c P : ℝ} (ha : a < Real.exp (-P) / 3)
    (hb : b < Real.exp (-P) / 3) (hc : c < Real.exp (-P) / 3) :
    ¬ Real.exp (-P) ≤ a+b+c := by linarith
theorem interval_pigeonhole {ι : Type*} [Fintype ι] (f : ι → ℝ) (W : ℝ)
    (hW : 0 < W) (n : ℕ) (hn : 0 < n) (hc : n + 1 < Fintype.card ι)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ W) :
    ∃ i j, i ≠ j ∧ |f i-f j| < W/n := by
  let g (i : ι) := (n:ℝ)*f i/W
  have h₀ i : 0 ≤ g i := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hf i).1) hW.le
  have h₁ i : g i ≤ n := (div_le_iff₀ hW).mpr (by gcongr; exact (hf i).2)
  let bin (i : ι) : Fin (n+1) := ⟨⌊g i⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (h₁ i))⟩
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt bin (by simpa)
  have he : ⌊g i⌋₊ = ⌊g j⌋₊ := congrArg Fin.val eq
  have a := Nat.floor_le (h₀ i)
  have b := Nat.floor_le (h₀ j)
  have c := Nat.lt_floor_add_one (g i)
  have d := Nat.lt_floor_add_one (g j)
  rw [he] at a c
  have hdist : |g i-g j| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  dsimp [g] at hdist
  rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos hW, abs_of_nonneg (Nat.cast_nonneg n),
    div_lt_one hW] at hdist
  exact ⟨i,j,ne,(lt_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mpr (by linarith)⟩
theorem dirichlet_box (D H : ℕ) (hD : 0 < D) (hH : 0 < H) (x : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ∃ a : Fin (D+1) → ℤ, a ≠ 0 ∧ (∀ i, |a i| ≤ (H:ℤ)) ∧
      |∑ i, (a i:ℝ)*x^i.val| < (D+1:ℝ)/(H:ℝ)^D := by
  let f (w : Fin (D+1) → Fin (H+1)) := ∑ i, (w i : ℝ)*x^i.val
  have hH' : (0:ℝ) < H := by exact_mod_cast hH
  have size : H^(D+1)+1 < (H+1)^(D+1) := by
    have hl : H^D < (H+1)^D := Nat.pow_lt_pow_left (Nat.lt_succ_self H) (Nat.ne_of_gt hD)
    have hpow : 1 ≤ H^D := Nat.one_le_pow _ _ hH
    rw [pow_succ,pow_succ]
    nlinarith [Nat.mul_le_mul_right H (Nat.succ_le_of_lt hl)]
  obtain ⟨u,v,hne,hclose⟩ := interval_pigeonhole f ((D+1:ℝ)*H) (by positivity) (H^(D+1))
    (by positivity) (by simpa using size) (by
      intro w; constructor
      · exact sum_nonneg (fun _ _ ↦ by positivity)
      · calc
          _ ≤ ∑ _i : Fin (D+1), (H:ℝ)*1 := sum_le_sum (fun i _ ↦
            mul_le_mul (by exact_mod_cast Nat.le_of_lt_succ (w i).isLt)
              (pow_le_one₀ hx hx') (pow_nonneg hx _) (Nat.cast_nonneg _))
          _ = _ := by simp)
  refine ⟨fun i ↦ ((u i).val:ℤ)-(v i).val, ?_, ?_, ?_⟩
  · intro he
    apply hne
    funext i; apply Fin.ext
    have h := congrFun he i
    change ((u i).val:ℤ)-(v i).val = 0 at h
    omega
  · intro i
    have hu := (u i).isLt
    have hv := (v i).isLt
    change |((u i).val : ℤ)-(v i).val| ≤ (H:ℤ)
    rw [abs_le]; omega
  · push_cast
    simp_rw [sub_mul,sum_sub_distrib]
    apply hclose.trans_le
    push_cast; rw [pow_succ]
    field_simp
    exact le_rfl
theorem separated_factors_impossible {ι : Type*} (I : Finset ι)
    (e : ι → ℝ) (deg : ι → ℕ) (τ value dist : ι → ℝ)
    (D m K U c h β η : ℝ) (hD : 1 ≤ D) (hm : 0 < m) (hh : 0 < h)
    (hK : 0 ≤ K) (hc : 0 ≤ c)
    (he : ∀ i ∈ I, 0 ≤ e i) (hd : ∀ i ∈ I, 0 < deg i ∧ (deg i : ℝ) ≤ D)
    (hτ : ∀ i ∈ I, 0 ≤ τ i) (hv : ∀ i ∈ I, 0 ≤ value i)
    (totalDeg : ∑ i ∈ I, e i * deg i ≤ D) (totalMass : ∑ i ∈ I, e i * τ i ≤ m * h)
    (weight : β * D * (m * h) ≤ ∑ i ∈ I, e i * (-Real.log (value i)))
    (far : ∀ i ∈ I, Real.exp (-(K * deg i * (h + 10) + c * K * τ i + Real.log 100)) ≤ dist i)
    (diaz : ∀ i ∈ I, (dist i) ^ 6 ≤ (value i) ^ 3 * (2 : ℝ) ^ (3 * deg i) *
           (deg i : ℝ) ^ ((deg i : ℝ) / 2) * Real.exp (τ i * deg i))
    (heightBudget : 10 * K + Real.log 100 ≤ (U - K) * h)
    (accept : U * D + c * K * m + 1 < η * D * m)
    (margin : 2 * η < β - 1 / 3 - (Real.log 2 + Real.log D / 6) / (m * h)) : False := by
  let B (i : ι) := K*deg i*(h+10)+c*K*τ i+Real.log 100
  have hdeg (i : ι) (hi : i ∈ I) : (1:ℝ) ≤ deg i := by exact_mod_cast (hd i hi).1
  have number : ∑ i ∈ I, e i ≤ D := (sum_le_sum (fun i hi ↦
    le_mul_of_one_le_right (he i hi) (hdeg i hi))).trans totalDeg
  have cost := separation_cost I e (fun i ↦ (deg i:ℝ)) τ D m K U c h hK hc hh.le
    totalDeg totalMass number heightBudget (by linarith)
  have weighted := summed_diaz I e (fun i ↦ (deg i:ℝ)) τ (fun i ↦ -Real.log (value i))
    B D (m*h) β ((U*D+c*K*m)*h) hD he (fun i hi ↦ ⟨hdeg i hi,(hd i hi).2⟩) hτ
    totalDeg totalMass cost weight (fun i hi ↦ (diaz_log_weight (deg i) (hd i hi).1
      (value i) (dist i) (B i) (τ i) (hv i hi) (far i hi) (diaz i hi)).2)
  exact conversion_contradiction (by linarith) hm hh accept margin weighted
open Polynomial in
theorem auxiliary_polynomial (D H : ℕ) (hD : 0 < D) (hH : 0 < H) (x : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ D ∧
      (P.map (Int.castRingHom ℂ)).mahlerMeasure ≤ Real.sqrt (D+1) * H ∧
      |P.eval₂ (Int.castRingHom ℝ) x| < (D+1:ℝ)/(H:ℝ)^D := by
  obtain ⟨a, ha, hab, hsmall⟩ := dirichlet_box D H hD hH x hx hx'
  let P := ofFn (D+1) a
  have hdeg : P.natDegree ≤ D := Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) a)
  refine ⟨P, fun hp ↦ ha (injective_ofFn _ (hp.trans (ofFn_zero _).symm)), hdeg, ?_, ?_⟩
  · let Q := P.map (Int.castRingHom ℂ)
    have hqdeg : Q.natDegree ≤ D := natDegree_map_le.trans hdeg
    obtain ⟨i,hi⟩ := Q.exists_eq_supNorm
    have hn : Q.supNorm ≤ H := by
      rw [hi]
      dsimp only [Q, P]; rw [coeff_map]
      by_cases hlt : i < D+1
      · rw [ofFn_coeff_eq_val_of_lt a hlt]
        change ‖((a ⟨i,hlt⟩ : ℤ):ℂ)‖ ≤ H
        rw [Complex.norm_intCast]; exact_mod_cast hab ⟨i,hlt⟩
      · simp [ofFn_coeff_eq_zero_of_ge a (Nat.le_of_not_gt hlt)]
    apply Q.mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm.trans
    gcongr
    exact Q.supNorm_nonneg
  · simpa [P,ofFn_eq_sum_monomial, eval₂_finsetSum,eval₂_monomial] using hsmall
open InnerProductSpace in
theorem projected_determinant {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ E)
    (f : Fin n → E) (hd : Module.finrank ℂ E = Fintype.card (Fin n))
    (budget : Fin n → ℝ)
    (proj : ∀ i, ‖inner ℂ ((gramSchmidtOrthonormalBasis hd f) i) (f i)‖ ≤ budget i) :
    ‖b.toBasis.det f‖ ≤ ∏ i, budget i := by
  let g := gramSchmidtOrthonormalBasis hd f
  have changeBasis : b.toBasis.det f = b.toBasis.det g * g.toBasis.det f := by
    conv_lhs => rw [b.toBasis.det.eq_smul_basis_det g.toBasis]
    rfl
  rw [changeBasis, norm_mul, OrthonormalBasis.det_to_matrix_orthonormalBasis,one_mul]
  change ‖(gramSchmidtOrthonormalBasis hd f).toBasis.det f‖ ≤ _
  rw [gramSchmidtOrthonormalBasis_det, norm_prod]
  exact Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ proj i)
theorem finite_height_polynomial (D : ℕ) (hD : 0 < D) (x t β : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hβ : 0 ≤ β) (ht : 0 ≤ t)
    (margin : Real.log (2 * Real.sqrt (D + 1)) + Real.log (D + 1) / D < (1 - β) * t) :
    ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ D ∧
      (P.map (Int.castRingHom ℂ)).mahlerMeasure ≤ Real.exp t ∧
      |P.eval₂ (Int.castRingHom ℝ) x| < Real.exp (-β*D*t) := by
  let R := Real.sqrt ((D:ℝ)+1)
  have hR : 0 < R := by dsimp [R]; positivity
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have hlog : 0 ≤ Real.log ((D:ℝ)+1) := Real.log_nonneg (by linarith)
  change Real.log (2*R) + _ < _ at margin
  have h2 : 2*R < Real.exp t := by
    rw [← Real.exp_log (show 0 < 2*R by positivity), Real.exp_lt_exp]
    nlinarith [div_nonneg hlog hd.le, mul_nonneg hβ ht]
  let H := ⌊Real.exp t/R⌋₊
  have floor_lo := Nat.lt_floor_add_one (Real.exp t/R)
  change Real.exp t/R < (H:ℝ)+1 at floor_lo
  have hratio : 2 < Real.exp t/R := (lt_div_iff₀ hR).mpr h2
  have hH : 0 < H := by
    by_contra! h
    have hz : H = 0 := by omega
    rw [hz, Nat.cast_zero, zero_add] at floor_lo
    linarith
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  have hhalf : Real.exp t/(2*R) ≤ H := by
    rw [div_mul_eq_div_div_swap]
    linarith [show (1:ℝ) ≤ H by exact_mod_cast hH]
  obtain ⟨P,hP,hdeg,hM,hval⟩ := auxiliary_polynomial D H hD hH x hx hx'
  refine ⟨P,hP,hdeg,hM.trans ?_,hval.trans_le ?_⟩
  · have hh := Nat.floor_le (show 0 ≤ Real.exp t/R by positivity)
    exact (mul_comm R (H:ℝ)) ▸ (le_div_iff₀ hR).mp hh
  · have lower := Real.log_le_log (show 0 < Real.exp t/(2*R) by positivity) hhalf
    rw [Real.log_div (Real.exp_ne_zero _) (by positivity), Real.log_exp] at lower
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_pow]
    nlinarith [(div_lt_iff₀ hd).mp (show Real.log ((D:ℝ)+1)/D < (1-β)*t-Real.log (2*R) by linarith),
      mul_le_mul_of_nonneg_left lower hd.le]
theorem chart_power (z x : ℂ) (hz : ‖z‖ ≤ 2) (hx : ‖x‖ ≤ 1) (n : ℕ) :
    ‖z^n-x^n‖ ≤ ((2:ℝ)^n-1)*‖z-x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := norm_add_le (z*(z^n-x^n)) ((z-x)*x^n)
    rw [← show z*z^n+x^n*(-x) = z*(z^n-x^n)+(z-x)*x^n by ring] at h₁
    simp only [norm_mul,norm_pow] at h₁
    have h₂ := mul_le_mul hz ih (norm_nonneg _) (by norm_num)
    have h₃ := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hx (n :=
      n)) (norm_nonneg (z-x))
    rw [show z^(n+1)-x^(n+1) = z*z^n+x^n*(-x) by ring,pow_succ (2:ℝ)]
    linarith
theorem conversion_charts (z x v y : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 4)
    (near : ‖z - x‖ ≤ 1) :
    let R := 100*max ‖z-x‖ ‖v-y‖
    (‖z^3*v-x^3*y‖ ≤ R ∧ ‖2*z^4-2*x^4‖ ≤ R) ∧
    (‖2*z^2*v/3-2*x^2*y/3‖ ≤ R ∧ ‖8*z^3/9-8*x^3/9‖ ≤ R) := by
  have hz : ‖z‖ ≤ 2 := by linarith [show ‖z‖ ≤ ‖z-x‖ + ‖x‖ by simpa using norm_add_le (z-x) x]
  let R := max ‖z-x‖ ‖v-y‖
  have hr₁ : ‖z-x‖ ≤ R := le_max_left _ _
  have hr₂ : ‖v-y‖ ≤ R := le_max_right _ _
  have hr : 0 ≤ R := (norm_nonneg _).trans hr₁
  have prod (n : ℕ) : ‖z^n*v-x^n*y‖ ≤ (2:ℝ)^n*R+((2:ℝ)^n-1)*R*4 := by
    rw [show z^n*v-x^n*y = z^n*(v-y)+(z^n-x^n)*y by ring]
    apply (norm_add_le _ _).trans
    simp only [norm_mul,norm_pow]
    have hp : 0 ≤ (2:ℝ)^n-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    exact add_le_add (mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz n) hr₂ (norm_nonneg _) (by
        positivity))
      (mul_le_mul ((chart_power z x hz hx n).trans (mul_le_mul_of_nonneg_left hr₁ hp)) hy
          (norm_nonneg _) (mul_nonneg hp hr))
  have p₂ := prod 2; have p₃ := prod 3
  have d₃ := chart_power z x hz hx 3; have d₄ := chart_power z x hz hx 4
  change (_ ≤ 100*R ∧ _ ≤ 100*R) ∧ (_ ≤ 100*R ∧ _ ≤ 100*R)
  rw [show 2*z^4-2*x^4 = 2*(z^4-x^4) by ring,
      show 2*z^2*v/3-2*x^2*y/3 = 2*(z^2*v-x^2*y)/3 by ring,
      show 8*z^3/9-8*x^3/9 = 8*(z^3-x^3)/9 by ring]
  norm_num [norm_div,norm_mul] at *
  constructor <;> constructor <;> linarith
theorem integer_factor_separation (x A B : ℝ) (hB : 0 ≤ B) (D : ℕ) (P : Polynomial ℤ)
    (factor : ∀ Q : Polynomial ℤ, Q ∣ P → Irreducible Q → 0 < Q.natDegree → Q.natDegree ≤ D →
      Real.exp (-(A*Q.natDegree+B*Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure))) ≤
        |Q.eval₂ (Int.castRingHom ℝ) x|) (hp : P ≠ 0) (hd : P.natDegree ≤ D) :
    Real.exp (-(A*P.natDegree+B*Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure))) ≤
      |P.eval₂ (Int.castRingHom ℝ) x| := by
  let good (Q : Polynomial ℤ) := Real.exp (-(A*Q.natDegree+
      B*Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure))) ≤ |Q.eval₂ (Int.castRingHom ℝ) x|
  have const (Q : Polynomial ℤ) (nz : Q ≠ 0) (deg : Q.natDegree = 0) : good Q := by
    have h₁ := Polynomial.one_le_mahlerMeasure_of_ne_zero nz
    have hv : 1 ≤ |Q.eval₂ (Int.castRingHom ℝ) x| := by
      obtain ⟨c, hc⟩ : ∃ c : ℤ, Q = Polynomial.C c :=
        ⟨_,Polynomial.eq_C_of_natDegree_eq_zero deg⟩
      have hn : c ≠ 0 := by intro h; simp [hc,h] at nz
      rw [hc,Polynomial.eval₂_C]
      change (1:ℝ) ≤ |(c:ℝ)|
      exact_mod_cast (Int.one_le_abs hn)
    change Real.exp _ ≤ _
    apply le_trans _ hv
    rw [deg,Nat.cast_zero,mul_zero,zero_add]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hB (Real.log_nonneg h₁)))
  change good P
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hp rfl).elim
  | h₂ Q h => exact const Q hp (Polynomial.natDegree_eq_zero_of_isUnit h)
  | h₃ Q R nz pr ih =>
    have de := Polynomial.natDegree_mul pr.ne_zero nz
    rw [de] at hd
    have hQ := ih (fun F hf ↦ factor F (dvd_mul_of_dvd_right hf R)) nz (by omega)
    have hR : good R := by
      by_cases h : R.natDegree = 0
      · exact const R pr.ne_zero h
      · exact factor R (dvd_mul_right R Q) pr.irreducible (Nat.pos_of_ne_zero h) (by omega)
    have pos (F : Polynomial ℤ) (hne : F ≠ 0) : 0 < (F.map (Int.castRingHom ℂ)).mahlerMeasure :=
      lt_of_lt_of_le zero_lt_one (Polynomial.one_le_mahlerMeasure_of_ne_zero hne)
    dsimp only [good] at *
    rw [de,Nat.cast_add,Polynomial.map_mul,Polynomial.mahlerMeasure_mul,Real.log_mul (pos R
        pr.ne_zero).ne' (pos Q nz).ne',
      Polynomial.eval₂_mul,abs_mul]
    rw [show -(A*((R.natDegree:ℝ)+Q.natDegree)+B*(Real.log ((R.map (Int.castRingHom
        ℂ)).mahlerMeasure)+
      Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure))) =
      -(A*R.natDegree+B*Real.log ((R.map (Int.castRingHom ℂ)).mahlerMeasure)) +
      -(A*Q.natDegree+B*Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure)) by ring,Real.exp_add]
    exact mul_le_mul hR hQ (Real.exp_pos _).le (abs_nonneg _)
theorem small_irreducible (D : ℕ) (hD : 0 < D) (x t β A B : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hβ : 0 ≤ β) (ht : 0 ≤ t)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (box : Real.log (2 * Real.sqrt (D + 1)) + Real.log (D + 1) / D < (1 - β) * t)
    (budget : A * D + B * t ≤ β * D * t) :
    ∃ Q : Polynomial ℤ, Irreducible Q ∧ 0 < Q.natDegree ∧ Q.natDegree ≤ D ∧
      Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure) ≤ t ∧
      |Q.eval₂ (Int.castRingHom ℝ) x| <
        Real.exp (-(A*Q.natDegree+B*Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure))) := by
  obtain ⟨P,hp,hd,hm,hv⟩ := finite_height_polynomial D hD x t β hx hx' hβ ht box
  let τ (Q : Polynomial ℤ) := Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure)
  have pos (Q : Polynomial ℤ) (nz : Q ≠ 0) : 0 < (Q.map (Int.castRingHom ℂ)).mahlerMeasure :=
    zero_lt_one.trans_le (Polynomial.one_le_mahlerMeasure_of_ne_zero nz)
  have mass : τ P ≤ t := (Real.log_le_iff_le_exp (pos P hp)).mpr hm
  by_contra! none
  have allFactors (Q : Polynomial ℤ) (div : Q ∣ P) (irr : Irreducible Q) (h₁ : 0 < Q.natDegree)
      (h₂ : Q.natDegree ≤ D) : Real.exp (-(A*Q.natDegree+B*τ Q)) ≤ |Q.eval₂ (Int.castRingHom ℝ)
          x| := by
    apply none Q irr h₁ h₂
    apply le_trans _ mass
    obtain ⟨R,eq⟩ := div
    have nz : R ≠ 0 := by intro hz; simp [eq,hz] at hp
    dsimp [τ]; rw [eq,Polynomial.map_mul,Polynomial.mahlerMeasure_mul,
      Real.log_mul (pos Q irr.ne_zero).ne' (pos R nz).ne']
    linarith [Real.log_nonneg (Polynomial.one_le_mahlerMeasure_of_ne_zero nz)]
  have bound := integer_factor_separation x A B hB D P allFactors hp hd
  apply (not_lt_of_ge bound) (hv.trans_le ?_)
  apply Real.exp_le_exp.mpr
  have hd' : (P.natDegree:ℝ) ≤ D := by exact_mod_cast hd
  change -β*D*t ≤ -(A*P.natDegree+B*τ P)
  linarith [mul_le_mul_of_nonneg_left hd' hA,mul_le_mul_of_nonneg_left mass hB]
theorem conversion_root (D : ℕ) (x m h β η U K c : ℝ)
    (hD : 0 < D) (hx : 0 ≤ x) (hx' : x ≤ 1) (hm : 0 < m) (hh : 0 < h)
    (hβ : 0 ≤ β) (hK : 0 ≤ K) (hc : 0 ≤ c) (hU : 0 ≤ U)
    (box : Real.log (2 * Real.sqrt (D + 1)) + Real.log (D + 1) / D < (1 - β) * (m * h))
    (heightBudget : 10 * K + Real.log 100 ≤ (U - K) * h)
    (accept : U * D + c * K * m + 1 < η * D * m)
    (margin : 2 * η < β - 1 / 3 - (Real.log 2 + Real.log D / 6) / (m * h))
    (diaz : ∀ Q : Polynomial ℤ, Irreducible Q → 0 < Q.natDegree →
      |Q.eval₂ (Int.castRingHom ℝ) x| ≤ 1 → ∃ z : ℂ, Q.eval₂ (Int.castRingHom ℂ) z = 0 ∧
      ‖(x:ℂ)-z‖^6 ≤ |Q.eval₂ (Int.castRingHom ℝ) x|^3*(2:ℝ)^(3*Q.natDegree)*
        (Q.natDegree:ℝ)^((Q.natDegree:ℝ)/2)*
        Real.exp (Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure)*Q.natDegree)) :
    ∃ (Q : Polynomial ℤ) (z : ℂ), Irreducible Q ∧ 0 < Q.natDegree ∧ Q.natDegree ≤ D ∧
      Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure) ≤ m*h ∧ Q.eval₂ (Int.castRingHom ℂ) z
          = 0 ∧
      ‖(x:ℂ)-z‖ < Real.exp (-(K*Q.natDegree*(h+10)+c*K*
        Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure)+Real.log 100)) := by
  let ℓ := Real.log 2+Real.log D/6
  let A := 2*U*h+ℓ
  let B := (D:ℝ)/3+2*c*K
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hl : 0 ≤ ℓ := by dsimp [ℓ]; positivity [Real.log_nonneg hd]
  have ha : 0 ≤ A := by dsimp [A]; positivity
  have hb : 0 ≤ B := by dsimp [B]; positivity
  have cost := lt_of_not_ge (conversion_contradiction (by linarith : 0 < (D:ℝ)) hm hh accept margin)
  have bud : A*D+B*(m*h) ≤ β*D*(m*h) := by dsimp [A,B,ℓ]; nlinarith [cost]
  obtain ⟨Q,irr,hq,hqd,mass,small⟩ := small_irreducible D hD x (m*h) β A B hx hx' hβ
    (mul_pos hm hh).le ha hb box bud
  let d : ℝ := Q.natDegree
  let τ := Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure)
  let v := |Q.eval₂ (Int.castRingHom ℝ) x|
  let C := K*d*(h+10)+c*K*τ+Real.log 100
  have hτ : 0 ≤ τ := Real.log_nonneg (Polynomial.one_le_mahlerMeasure_of_ne_zero irr.ne_zero)
  have hq' : 1 ≤ d := by dsimp [d]; exact_mod_cast hq
  have hqd' : d ≤ D := by dsimp [d]; exact_mod_cast hqd
  change v < Real.exp (-(A*d+B*τ)) at small
  obtain ⟨z,hz,dz⟩ := diaz Q irr hq (small.le.trans (Real.exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (add_nonneg (mul_nonneg ha (by linarith)) (mul_nonneg hb hτ)))))
  refine ⟨Q,z,irr,hq,hqd,mass,hz,?_⟩
  by_contra! far
  obtain ⟨vp,w⟩ := diaz_log_weight Q.natDegree hq v _ C τ (abs_nonneg _) far dz
  have hs := (Real.log_lt_iff_lt_exp vp).mpr small
  change -Real.log v ≤ d*τ/3+2*C+d*Real.log 2+d*Real.log d/6 at w
  have boundC : C ≤ U*d*h+c*K*τ := by
    dsimp [C]
    nlinarith [mul_le_mul_of_nonneg_left heightBudget (show 0 ≤ d by linarith),
      mul_nonneg (sub_nonneg.mpr hq') (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 100))]
  have logBound := Real.log_le_log (by linarith : 0 < d) hqd'
  dsimp [A,B,ℓ] at hs
  nlinarith [mul_le_mul_of_nonneg_right hqd' hτ,
    mul_le_mul_of_nonneg_left logBound (show 0 ≤ d by linarith)]
noncomputable def chartDistance (square : Bool) (z x v y : ℂ) : ℝ :=
  if square then max ‖z^3*v-x^3*y‖ ‖2*z^4-2*x^4‖
  else max ‖2*z^2*v/3-2*x^2*y/3‖ ‖8*z^3/9-8*x^3/9‖
theorem chart_separation (square : Bool) (z x v y : ℂ) (d τ K c U D m h : ℝ)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 4) (hh : 0 < h) (hK : 0 ≤ K)
    (hc : 0 ≤ c) (hU : 0 ≤ U) (hd : 1 ≤ d) (hD : d ≤ D) (hτ : 0 ≤ τ) (mass : τ ≤ m * h)
    (height : 10 * K + Real.log 100 ≤ (U - K) * h)
    (close : ‖x - z‖ < Real.exp (-(K * d * (h + 10) + c * K * τ + Real.log 100)))
    (sep : Real.exp (-(K * d * (h + 10) + c * K * τ)) ≤ chartDistance square z x v y) :
    Real.exp (-((U*D+c*K*m+1)*h)) < ‖v-y‖ := by
  let C := K*d*(h+10)+c*K*τ+Real.log 100
  have hlg : 0 ≤ Real.log 100 := Real.log_nonneg (by norm_num)
  have hd₀ : 0 ≤ d := by linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbudget : C < (U*D+c*K*m+1)*h := by
    dsimp [C]
    nlinarith [mul_le_mul_of_nonneg_left height hd₀, mul_nonneg (sub_nonneg.mpr hd) hlg,
      mul_nonneg (mul_nonneg hU hh.le) (sub_nonneg.mpr hD),
      mul_le_mul_of_nonneg_left mass (mul_nonneg hc hK)]
  by_contra! hv
  have nearv : ‖v-y‖ < Real.exp (-C) := hv.trans_lt (Real.exp_lt_exp.mpr (by linarith))
  rw [norm_sub_rev] at close
  change ‖z-x‖ < Real.exp (-C) at close
  have ch := conversion_charts z x v y hx hy (close.le.trans (Real.exp_le_one_iff.mpr (by
      linarith)))
  have upper : chartDistance square z x v y ≤ 100*max ‖z-x‖ ‖v-y‖ := by
    cases square <;> simp only [chartDistance, Bool.false_eq_true, ite_false, ite_true,
        max_le_iff] <;> tauto
  have strict := (sep.trans upper).trans_lt (mul_lt_mul_of_pos_left (max_lt close nearv) (by
      norm_num : (0:ℝ) < 100))
  have eqn : 100*Real.exp (-C) = Real.exp (-(K*d*(h+10)+c*K*τ)) := by
    calc
      _ = Real.exp (Real.log 100+(-C)) := by rw [Real.exp_add,Real.exp_log (by norm_num :
          (0:ℝ)<100)]
      _ = _ := by congr 1; dsimp [C]; ring
  exact (lt_irrefl _) (strict.trans_eq eqn)
theorem separation_to_approximation (D : ℕ) (square : Bool) (x y v m h β η U K c : ℝ) (hy : |y| ≤ 4)
    (hD : 0 < D) (hx : 0 ≤ x) (hx' : x ≤ 1) (hm : 0 < m) (hh : 0 < h)
    (hβ : 0 ≤ β) (hK : 0 ≤ K) (hc : 0 ≤ c) (hU : 0 ≤ U)
    (box : Real.log (2 * Real.sqrt (D + 1)) + Real.log (D + 1) / D < (1 - β) * (m * h))
    (heightBudget : 10 * K + Real.log 100 ≤ (U - K) * h)
    (accept : U * D + c * K * m + 1 < η * D * m)
    (margin : 2 * η < β - 1 / 3 - (Real.log 2 + Real.log D / 6) / (m * h))
    (diaz : ∀ Q : Polynomial ℤ, Irreducible Q → 0 < Q.natDegree →
      |Q.eval₂ (Int.castRingHom ℝ) x| ≤ 1 → ∃ z : ℂ, Q.eval₂ (Int.castRingHom ℂ) z = 0 ∧
      ‖(x:ℂ)-z‖^6 ≤ |Q.eval₂ (Int.castRingHom ℝ) x|^3*(2:ℝ)^(3*Q.natDegree)*
        (Q.natDegree:ℝ)^((Q.natDegree:ℝ)/2)*
        Real.exp (Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure)*Q.natDegree))
    (separation : ∀ (Q : Polynomial ℤ) (z : ℂ), Irreducible Q → 0 < Q.natDegree → Q.natDegree ≤ D →
      Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure) ≤ m*h → Q.eval₂ (Int.castRingHom ℂ) z
          = 0 →
      Real.exp (-(K*Q.natDegree*(h+10)+c*K*Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure))) ≤
        chartDistance square z x v y) :
    Real.exp (-((U*D+c*K*m+1)*h)) < |v-y| := by
  obtain ⟨Q,z,irr,dpos,dbound,mass,hroot,close⟩ :=
    conversion_root D x m h β η U K c hD hx hx' hm hh hβ hK hc hU box heightBudget accept margin
        diaz
  have h := chart_separation square z (x:ℂ) (v:ℂ) (y:ℂ) _ _ K c U D m h
    (by simpa [abs_of_nonneg hx]) (by simpa using hy) hh hK hc hU (by exact_mod_cast dpos)
    (by exact_mod_cast dbound) (Real.log_nonneg (Polynomial.one_le_mahlerMeasure_of_ne_zero
        irr.ne_zero)) mass
    heightBudget close (separation Q z irr dpos dbound mass hroot)
  simpa only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using h
open InnerProductSpace in
theorem hadamard_det_norm_le {L : ℕ} (M : Matrix (Fin L) (Fin L) ℂ) (C : Fin L → ℝ)
    (hC : ∀ j, 0 ≤ C j) (hM : ∀ i j, ‖M i j‖ ≤ C j) :
    ‖M.det‖ ≤ (Real.sqrt L) ^ L * ∏ j, C j := by
  let b := EuclideanSpace.basisFun (Fin L) ℂ
  let f : Fin L → EuclideanSpace ℂ (Fin L) := fun j ↦ WithLp.toLp 2 (fun i ↦ M i j)
  have hmat : b.toBasis.toMatrix f = M := by
    ext i j
    rw [b.toBasis.toMatrix_apply]
    rfl
  have hdet : b.toBasis.det f = M.det := by
    rw [b.toBasis.det_apply, hmat]
  have hd : Module.finrank ℂ (EuclideanSpace ℂ (Fin L)) = Fintype.card (Fin L) := by
    simp
  have hproj (j : Fin L) :
      ‖inner ℂ ((gramSchmidtOrthonormalBasis hd f) j) (f j)‖ ≤ Real.sqrt L * C j := by
    have hcs := norm_inner_le_norm (𝕜 := ℂ) ((gramSchmidtOrthonormalBasis hd f) j) (f j)
    have hunit : ‖(gramSchmidtOrthonormalBasis hd f) j‖ = 1 :=
      (gramSchmidtOrthonormalBasis hd f).orthonormal.norm_eq_one j
    rw [hunit, one_mul] at hcs
    refine hcs.trans ?_
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin L, ‖(f j).ofLp i‖ ^ 2 ≤ (L : ℝ) * (C j) ^ 2 := by
      calc
        ∑ i : Fin L, ‖(f j).ofLp i‖ ^ 2
            ≤ ∑ _i : Fin L, (C j) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hij : ‖M i j‖ ≤ C j := hM i j
              simpa [f] using pow_le_pow_left₀ (norm_nonneg _) hij 2
        _ = (L : ℝ) * (C j) ^ 2 := by simp
    calc
      Real.sqrt (∑ i : Fin L, ‖(f j).ofLp i‖ ^ 2)
          ≤ Real.sqrt ((L : ℝ) * (C j) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt L * Real.sqrt ((C j) ^ 2) := Real.sqrt_mul (Nat.cast_nonneg L) _
      _ = Real.sqrt L * C j := by rw [Real.sqrt_sq (hC j)]
  have hpd := projected_determinant b f hd (fun j ↦ Real.sqrt L * C j) hproj
  rw [hdet, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hpd
  exact hpd
end GammaMeasure
open Real Polynomial
namespace GammaMeasure
def quarterXi : ℝ := sqrt (2*π) / Real.Gamma (1/4)
def thirdXi : ℝ := sqrt 3 * π / Real.Gamma (1/3)^2
private theorem gamma_chord {u v a b : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Real.Gamma (a*u+b*v) ≤ a*Real.Gamma u+b*Real.Gamma v :=
  Real.convexOn_Gamma.2 hu hv ha hb hab
private theorem gamma_half_bounds :
    7/8 < Real.Gamma (3/2) ∧ Real.Gamma (3/2) < 1 := by
  refine ⟨?_,Real.Gamma_three_div_two_lt_one⟩
  rw [show (3/2:ℝ)=1/2+1 by norm_num,Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq]
  nlinarith [Real.pi_gt_d2,Real.sq_sqrt Real.pi_pos.le,Real.sqrt_nonneg Real.pi]
theorem quarter_inputs :
    (0 ≤ quarterXi ∧ quarterXi ≤ 1) ∧ |Real.Gamma (1/4)| < 4 := by
  have h := gamma_half_bounds
  have hu := gamma_chord (u:=1) (v:=3/2) (a:=1/2) (b:=1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hl := gamma_chord (u:=1/4+1) (v:=2) (a:=2/3) (b:=1/3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num only [Real.Gamma_one,Real.Gamma_two] at hu hl
  rw [show (5/4:ℝ)=1/4+1 by norm_num,Real.Gamma_add_one (by norm_num)] at hu hl
  have hp := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<1/4)
  refine ⟨⟨by unfold quarterXi; positivity, (div_le_one hp).mpr ?_⟩,?_⟩
  · apply (Real.sqrt_le_iff).mpr
    exact ⟨hp.le,by nlinarith [Real.pi_lt_four]⟩
  · rw [abs_of_pos hp]; linarith
def DiazAt (x : ℝ) : Prop :=
  ∀ Q : Polynomial ℤ, Irreducible Q → 0 < Q.natDegree →
      |Q.eval₂ (Int.castRingHom ℝ) x| ≤ 1 → ∃ z : ℂ, Q.eval₂ (Int.castRingHom ℂ) z = 0 ∧
      ‖(x:ℂ)-z‖^6 ≤ |Q.eval₂ (Int.castRingHom ℝ) x|^3*(2:ℝ)^(3*Q.natDegree)*
        (Q.natDegree:ℝ)^((Q.natDegree:ℝ)/2)*
        Real.exp (Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure)*Q.natDegree)
def RootSeparation (D : ℕ) (square : Bool) (x y v m h K c : ℝ) : Prop :=
  ∀ (Q : Polynomial ℤ) (z : ℂ), Irreducible Q → 0 < Q.natDegree → Q.natDegree ≤ D →
    Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure) ≤ m*h → Q.eval₂ (Int.castRingHom ℂ) z = 0 →
    Real.exp (-(K*Q.natDegree*(h+10)+c*K*Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure))) ≤
      chartDistance square z x v y
private theorem conversion_log (x : ℝ) (hx : 0 < x) (h : x ≤ 2 ^ 40) : log x ≤ 40 := by
  have h₁ := Real.log_le_log hx h
  rw [Real.log_pow] at h₁
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  norm_num at h₁ h₂
  linarith
theorem concrete_conversion (D : ℕ) (K U c m J x y v h : ℝ) (square : Bool)
    (hD : 1 ≤ D) (hm : 10 ^ 9 ≤ m) (hd : (D : ℝ) + 1 ≤ 2 ^ 40) (hH : 1000000 ≤ h)
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hU : K ≤ U)
    (height : 10 * K + 100 ≤ (U - K) * 1000000)
    (acc : J < 208 / 625 * D * m) (hJ : J = U * D + c * K * m + 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : |y| ≤ 4)
    (diaz : DiazAt x) (separate : RootSeparation D square x y v m h K c) :
    exp (-J*h) < |v-y| := by
  have dpos : (0:ℝ) < D := by exact_mod_cast hD
  have dge : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hlog := conversion_log _ (by positivity : (0:ℝ)<D+1) hd
  have hlog' := conversion_log _ dpos ((by linarith : (D:ℝ)≤D+1).trans hd)
  have hl₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hl₁ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100)
  have mh : (10:ℝ)^15 ≤ m*h := by
    calc (10:ℝ)^15 = 10^9*1000000 := by norm_num
         _ ≤ _ := mul_le_mul hm hH (by norm_num) (by linarith)
  rw [hJ,neg_mul]
  apply separation_to_approximation D square x y v m h (999/1000) (208/625) U K c hy hD hx hx'
    (by linarith) (by linarith) (by norm_num) hK hc (hK.trans hU) _ _ (hJ ▸ acc) _ diaz separate
  · rw [Real.log_mul (by norm_num) (by positivity),Real.log_sqrt (by positivity)]
    have hq : log ((D:ℝ)+1)/D ≤ 40 := (div_le_iff₀ dpos).mpr (by linarith)
    linarith
  · have hbud := mul_le_mul_of_nonneg_left hH (sub_nonneg.mpr hU)
    linarith
  · have hquot : (log 2 + log D/6)/(m*h) < 1/10000000 := by
      rw [div_lt_iff₀ (show 0 < m * h by linarith)]
      linarith
    linarith
end GammaMeasure
namespace GammaMeasure
open Finset Matrix
theorem diaz_vandermonde_tail {n : ℕ} (v : Fin n → ℂ) :
    ‖(vandermonde v).det‖ ≤ (Real.sqrt n) ^ n * ∏ j, (max 1 ‖v j‖) ^ (n - 1) := by
  rw [← Matrix.det_transpose]
  apply hadamard_det_norm_le
  · intro j
    positivity
  · intro i j
    rw [transpose_apply, vandermonde_apply, norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left 1 _) (by omega : i.val ≤ n - 1))
theorem diaz_three_distances {n : ℕ} (x z₁ z₂ z₃ : ℂ) (v : Fin n → ℂ)
    (h₁₂ : ‖x - z₁‖ ≤ ‖x - z₂‖) (h₂₃ : ‖x - z₂‖ ≤ ‖x - z₃‖)
    (hv : ∀ j, ‖x - z₃‖ ≤ ‖x - v j‖) :
    ‖x - z₁‖ ^ 6 * (‖z₂ - z₁‖ * ‖z₃ - z₁‖ * ‖z₃ - z₂‖ *
      ∏ j, (‖v j - z₁‖ * ‖v j - z₂‖ * ‖v j - z₃‖)) ≤
    2 ^ (3 * n + 3) * (‖x - z₁‖ * ‖x - z₂‖ * ‖x - z₃‖ * ∏ j, ‖x - v j‖) ^ 3 := by
  have near (a b : ℂ) (h : ‖x - a‖ ≤ ‖x - b‖) : ‖b - a‖ ≤ 2 * ‖x - b‖ := by
    calc ‖b - a‖ ≤ ‖b - x‖ + ‖x - a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
         _ ≤ 2 * ‖x - b‖ := by rw [norm_sub_rev b]; linarith
  have tail : (∏ j, (‖v j - z₁‖ * ‖v j - z₂‖ * ‖v j - z₃‖)) ≤
      ∏ j, ((2 * ‖x - v j‖) ^ 3) := by
    apply Finset.prod_le_prod (fun _ _ ↦ by positivity)
    intro j _
    rw [pow_succ, pow_two]
    gcongr
    · exact near _ _ (h₁₂.trans (h₂₃.trans (hv j)))
    · exact near _ _ (h₂₃.trans (hv j))
    · exact near _ _ (hv j)
  have first : ‖x - z₁‖ ^ 6 ≤ ‖x - z₁‖ ^ 3 * ‖x - z₂‖ ^ 2 * ‖x - z₃‖ := by
    calc _ = ‖x - z₁‖ ^ 3 * ‖x - z₁‖ ^ 2 * ‖x - z₁‖ := by ring
         _ ≤ _ := by
           gcongr
           exact h₁₂.trans h₂₃
  calc
    _ ≤ (‖x - z₁‖ ^ 3 * ‖x - z₂‖ ^ 2 * ‖x - z₃‖) *
        ((2 * ‖x - z₂‖) * (2 * ‖x - z₃‖) * (2 * ‖x - z₃‖) * ∏ j, (2 * ‖x - v j‖)^3) := by
          gcongr
          · exact near _ _ h₁₂
          · exact near _ _ (h₁₂.trans h₂₃)
          · exact near _ _ h₂₃
    _ = _ := by
      rw [prod_pow, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, pow_add,
        Nat.mul_comm 3 n, pow_mul]
      ring
end GammaMeasure
namespace GammaMeasure
open Polynomial Finset Matrix
private theorem pair_product (n : ℕ) (v : Fin n → ℂ) :
    (∏ i, ∏ j, (if i = j then 1 else ‖v i - v j‖)) = ‖(vandermonde v).det‖^2 := by
  classical
  let f (i j : Fin n) : ℝ := if i < j then ‖v j - v i‖ else 1
  have fac (i j : Fin n) : (if i = j then 1 else ‖v i - v j‖) = f i j * f j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [f, h, h.ne, h.not_gt, norm_sub_rev]
    · subst j; simp [f]
    · simp [f, h, h.ne', h.not_gt]
  have vdet : (∏ i, ∏ j, f i j) = ‖(vandermonde v).det‖ := by
    rw [det_vandermonde, norm_prod]
    apply prod_congr rfl
    intro i _
    rw [norm_prod]
    change (∏ j : Fin n, if i < j then _ else 1) = _
    rw [← prod_filter]
    congr 1
    ext j
    simp
  simp_rw [fac, prod_mul_distrib]
  rw [prod_comm (f := fun i j ↦ f j i), vdet, pow_two]
private theorem separable_complex {Q : ℤ[X]} (hi : Irreducible Q) (hd : 0 < Q.natDegree) :
    (Q.map (Int.castRingHom ℂ)).Separable := by
  have prim := hi.isPrimitive hd.ne'
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast prim).mp hi
  simpa only [Polynomial.map_map, show (Rat.castHom ℂ).comp (Int.castRingHom ℚ) =
    Int.castRingHom ℂ from Subsingleton.elim _ _] using (h.separable.map (f := Rat.castHom ℂ))
private theorem enumerate_roots {P : ℂ[X]} (hp : P.Separable) (x : ℂ) :
    ∃ v : Fin P.natDegree → ℂ, Function.Injective v ∧
      Monotone (fun i ↦ ‖x-v i‖) ∧ P.roots = univ.val.map v := by
  classical
  have hn := nodup_roots hp
  have hc : Fintype.card P.roots.toFinset = P.natDegree := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup hn,
      ← (IsAlgClosed.splits P).natDegree_eq_card_roots]
  let e := (Fintype.equivFinOfCardEq hc).symm
  let perm := Tuple.sort (fun i ↦ ‖x-(e i : ℂ)‖)
  let f := perm.trans e
  refine ⟨(fun i ↦ (f i : ℂ)), Subtype.val_injective.comp f.injective,
    Tuple.monotone_sort (fun i ↦ ‖x-(e i : ℂ)‖), ?_⟩
  apply (Multiset.Nodup.ext hn (univ.nodup.map (Subtype.val_injective.comp f.injective))).2
  · intro y
    simp only [Multiset.mem_map, mem_val, mem_univ, true_and]
    constructor
    · intro hy
      exact ⟨f.symm ⟨y, by simpa using hy⟩, by simp⟩
    · rintro ⟨i,rfl⟩
      exact Multiset.mem_toFinset.mp (f i).property
private theorem norm_eval_root_derivative {P : ℂ[X]} {n : ℕ} {v : Fin n → ℂ}
    (roots : P.roots = univ.val.map v) (i : Fin n) :
    ‖P.derivative.eval (v i)‖ =
      ‖P.leadingCoeff‖ * ∏ j, (if i = j then 1 else ‖v i-v j‖) := by
  classical
  have hi : v i ∈ P.roots := by simp [roots]
  have deriv : P.derivative.eval (v i) =
      P.leadingCoeff * ((P.roots.erase (v i)).map (fun t ↦ v i - t)).prod := by
    conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
    rw [derivative_C_mul, eval_mul, eval_C, eval_multiset_prod_X_sub_C_derivative hi]
  rw [deriv, norm_mul, roots]
  congr 1
  rw [← Multiset.map_erase_of_mem _ _ (by simp : i ∈ (univ : Finset (Fin n)).val)]
  simp only [Multiset.map_map]
  change ‖∏ j ∈ univ.erase i, (v i - v j)‖ = _
  rw [norm_prod, ← mul_prod_erase univ (fun j ↦ if i = j then 1 else ‖v i-v j‖) (mem_univ i)]
  simp only [one_mul, ↓reduceIte]
  apply prod_congr rfl
  intro j hj
  simp [(mem_erase.mp hj).1.symm]
private theorem det_head {n : ℕ} (v : Fin (n + 1) → ℂ) :
    ‖(vandermonde v).det‖ = (∏ j : Fin n, ‖v j.succ - v 0‖) * ‖(vandermonde (Fin.tail v)).det‖ := by
  simp only [det_vandermonde, norm_prod, Fin.tail_def]
  rw [Fin.prod_univ_succ]
  simp [Fin.Ioi_zero_eq_map, Fin.prod_Ioi_succ]
private theorem vander_lower {Q : ℤ[X]} (hi : Irreducible Q) (hd : 0 < Q.natDegree)
    {n : ℕ} (hn : Q.natDegree = n) (v : Fin n → ℂ)
    (roots : (Q.map (Int.castRingHom ℂ)).roots = univ.val.map v) :
    1 ≤ ‖((Q.leadingCoeff : ℤ) : ℂ)‖ ^ n * ‖(vandermonde v).det‖ := by
  classical
  let P := Q.map (Int.castRingHom ℂ)
  let A := ‖P.leadingCoeff‖
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have deg : P.natDegree = n := (natDegree_map_eq_of_injective hinj Q).trans hn
  have lc : P.leadingCoeff = (Q.leadingCoeff : ℂ) :=
    leadingCoeff_map_of_injective hinj _
  have age : 1 ≤ A := by
    rw [show A = _ from congrArg norm lc, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hi.ne_zero)
  let R := resultant Q Q.derivative Q.natDegree (Q.natDegree-1)
  have castR : (R : ℂ) = resultant P P.derivative P.natDegree (P.natDegree-1) := by
    dsimp only [R, P]
    rw [derivative_map, resultant_map_map, natDegree_map_eq_of_injective hinj]
    rfl
  have sep := separable_complex hi hd
  have nz : R ≠ 0 := by
    intro h
    have := resultant_ne_zero P P.derivative sep
    apply this
    rw [natDegree_derivative, ← castR, h, Int.cast_zero]
  have low : 1 ≤ ‖(R : ℂ)‖ := by
    rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs nz
  have eqR : ‖(R : ℂ)‖ = (A^(n-1)*A^n) * ‖(vandermonde v).det‖^2 := by
    rw [castR, resultant_eq_prod_eval _ _ _ (by simp [natDegree_derivative]) (IsAlgClosed.splits P),
      deg, roots, Multiset.map_map, norm_mul, norm_pow]
    change _ * ‖∏ j, P.derivative.eval (v j)‖ = _
    rw [norm_prod]
    change A^(n-1) * (∏ j, ‖P.derivative.eval (v j)‖) = _
    simp_rw [norm_eval_root_derivative (P := P) roots]
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, pair_product, mul_assoc]
  change 1 ≤ ‖(Q.leadingCoeff : ℂ)‖ ^ n * ‖(vandermonde v).det‖
  rw [← lc]
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [one_pow, mul_pow, sq (‖P.leadingCoeff‖ ^ n)]
  exact (low.trans_eq eqR).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ age (Nat.sub_le n 1)) (by positivity))
    (sq_nonneg _))
private theorem three_roots_bound {n : ℕ} (x : ℂ) (v : Fin (n + 3) → ℂ)
    (mon : Monotone fun i ↦ ‖x - v i‖) (A : ℝ) (ha : 1 ≤ A)
    (lower : 1 ≤ A ^ (n + 3) * ‖(vandermonde v).det‖) :
    ‖x-v 0‖^6 ≤ (A * ∏ i, ‖x-v i‖)^3 * (2:ℝ)^(3*(n+3)) *
      ((n+3:ℕ):ℝ)^(((n+3:ℕ):ℝ)/2) * (A * ∏ i, max 1 ‖v i‖)^(n+3) := by
  classical
  let z₁ := v 0
  let z₂ := Fin.tail v 0
  let z₃ := Fin.tail (Fin.tail v) 0
  let u := Fin.tail (Fin.tail (Fin.tail v))
  let H := ∏ j, max 1 ‖u j‖
  let X := ∏ i, ‖x-v i‖
  let M := ∏ i, max 1 ‖v i‖
  have small := diaz_three_distances x z₁ z₂ z₃ u
    (mon (Fin.zero_le _))
    (mon (show (0 : Fin (n+2)).succ ≤ (0 : Fin (n+1)).succ.succ by change (1:ℕ) ≤ 2; decide))
    (fun j ↦ mon (show (0 : Fin (n+1)).succ.succ ≤ j.succ.succ.succ by
      change 2 ≤ j.val + 3; omega))
  let U := ‖z₂-z₁‖ * ‖z₃-z₁‖ * ‖z₃-z₂‖ *
    ∏ j, (‖u j-z₁‖ * ‖u j-z₂‖ * ‖u j-z₃‖)
  have hx : ‖x-z₁‖^6 * U ≤ 2^(3*n+3) * X^3 := by
    convert small using 2
    dsimp only [X, z₁, z₂, z₃, u]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ (n := n+1), Fin.prod_univ_succ (n := n)]
    simp [Fin.tail_def, mul_assoc]
  have dv : ‖(vandermonde v).det‖ = U * ‖(vandermonde u).det‖ := by
    rw [det_head v, det_head (Fin.tail v), det_head (Fin.tail (Fin.tail v))]
    dsimp only [U, z₁, z₂, z₃, u]
    rw [Fin.prod_univ_succ (n := n+1), Fin.prod_univ_succ (n := n),
      Fin.prod_univ_succ (n := n)]
    simp only [Fin.tail_def, prod_mul_distrib]
    ring
  have htail : ‖(vandermonde u).det‖ ≤ (Real.sqrt n)^n * H^(n-1) := by
    simpa only [H, prod_pow] using diaz_vandermonde_tail u
  have hH : 1 ≤ H := Finset.one_le_prod fun j _ ↦ le_max_left _ _
  have hM : H ≤ M := by
    dsimp only [M]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ (n := n+1), Fin.prod_univ_succ (n := n)]
    change H ≤ max 1 _ * (max 1 _ * (max 1 _ * H))
    exact (le_mul_of_one_le_left (by linarith) (le_max_left ..)).trans
      ((le_mul_of_one_le_left (by positivity) (le_max_left ..)).trans
      (le_mul_of_one_le_left (by positivity) (le_max_left ..)))
  have qH : H^(n-1) ≤ M^(n+3) :=
    (pow_le_pow_left₀ (by linarith) hM _).trans (pow_le_pow_right₀ (hH.trans hM) (by omega))
  have q2 : (2:ℝ)^(3*n+3) ≤ 2^(3*(n+3)) := pow_le_pow_right₀ (by norm_num) (by omega)
  have qn : (Real.sqrt n)^n ≤ ((n+3:ℕ):ℝ)^(((n+3:ℕ):ℝ)/2) := by
    have h1 : 1 ≤ Real.sqrt ((n+3:ℕ):ℝ) := by rw [Real.one_le_sqrt]; push_cast; linarith
    calc
      _ ≤ (Real.sqrt ((n+3:ℕ):ℝ))^n := by gcongr; exact_mod_cast (by omega : n ≤ n+3)
      _ ≤ (Real.sqrt ((n+3:ℕ):ℝ))^(n+3) := pow_le_pow_right₀ h1 (by omega)
      _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]; congr 1; ring
  have x0 : 0 ≤ X := prod_nonneg fun _ _ ↦ norm_nonneg _
  have xa : X^3 ≤ (A*X)^3 :=
    pow_le_pow_left₀ x0 (le_mul_of_one_le_left x0 ha) _
  change ‖x-z₁‖^6 ≤ _ * _ * _ * (A*M)^(n+3)
  calc
    _ ≤ ‖x-z₁‖^6 * (A^(n+3)*‖(vandermonde v).det‖) :=
      le_mul_of_one_le_right (by positivity) lower
    _ = (‖x-z₁‖^6 * U) * ‖(vandermonde u).det‖ * A^(n+3) := by rw [dv]; ring
    _ ≤ (2^(3*n+3) * X^3) * ((Real.sqrt n)^n * H^(n-1)) * A^(n+3) := by
      gcongr
    _ ≤ (2^(3*(n+3)) * (A*X)^3) * (((n+3:ℕ):ℝ)^(((n+3:ℕ):ℝ)/2) * M^(n+3)) * A^(n+3) := by
      gcongr
    _ = _ := by rw [mul_pow]; ring
private theorem selected_root {n : ℕ} (x : ℂ) (v : Fin n → ℂ)
    (hn : 0 < n) (mon : Monotone fun i ↦ ‖x - v i‖) (A : ℝ) (ha : 1 ≤ A)
    (he : A * (∏ i, ‖x - v i‖) ≤ 1) (lower : 1 ≤ A ^ n * ‖(vandermonde v).det‖) :
    ∃ i, ‖x-v i‖^6 ≤ (A * ∏ j, ‖x-v j‖)^3 * (2:ℝ)^(3*n) *
      (n:ℝ)^((n:ℝ)/2) * (A * ∏ j, max 1 ‖v j‖)^n := by
  by_cases big : 3 ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' big
    exact ⟨0, three_roots_bound x v mon A ha lower⟩
  let i : Fin n := ⟨0,hn⟩
  let t := ‖x-v i‖
  let E := A * ∏ j, ‖x-v j‖
  have hE : t^n ≤ E := by
    calc
      t^n = ∏ _j : Fin n, t := by simp
      _ ≤ ∏ j, ‖x-v j‖ := Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _)
        (fun j _ ↦ mon (show i ≤ j from Nat.zero_le _))
      _ ≤ E := le_mul_of_one_le_left (prod_nonneg fun _ _ ↦ norm_nonneg _) ha
  have ht : t ≤ 1 := le_of_pow_le_pow_left₀ hn.ne' zero_le_one (by simpa using hE.trans he)
  have tn : 0 ≤ t := norm_nonneg _
  have h₆ : t^6 ≤ E^3 := by
    calc
      _ ≤ t^(n*3) := pow_le_pow_of_le_one tn ht (by omega)
      _ = (t^n)^3 := pow_mul _ _ _
      _ ≤ E^3 := pow_le_pow_left₀ (pow_nonneg tn _) hE _
  have nd : (1:ℝ) ≤ n := by exact_mod_cast hn
  have cp : 1 ≤ (n:ℝ)^((n:ℝ)/2) := Real.one_le_rpow nd (by positivity)
  have mp : 1 ≤ A * ∏ j, max 1 ‖v j‖ := one_le_mul_of_one_le_of_one_le ha
    (Finset.one_le_prod fun _ _ ↦ le_max_left ..)
  refine ⟨i,h₆.trans ?_⟩
  change E^3 ≤ E^3 * _ * _ * _
  calc
    E^3 ≤ E^3 * (2:ℝ)^(3*n) :=
      le_mul_of_one_le_right (by dsimp [E]; positivity) (one_le_pow₀ (by norm_num))
    _ ≤ _ := (le_mul_of_one_le_right (by dsimp [E]; positivity) cp).trans
      (le_mul_of_one_le_right (by dsimp [E]; positivity) (one_le_pow₀ mp))
theorem diazAt_all (x : ℝ) : DiazAt x := by
  classical
  intro Q hi hd he
  let P := Q.map (Int.castRingHom ℂ)
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have deg : P.natDegree = Q.natDegree := natDegree_map_eq_of_injective hinj _
  have lc : P.leadingCoeff = (Q.leadingCoeff : ℂ) := leadingCoeff_map_of_injective hinj _
  obtain ⟨v, _, mon, roots⟩ := enumerate_roots (separable_complex hi hd) (x:ℂ)
  have ev : ‖P.eval (x:ℂ)‖ = |Q.eval₂ (Int.castRingHom ℝ) x| := by
    have coe : P.eval (x:ℂ) = (Q.eval₂ (Int.castRingHom ℝ) x : ℝ) := by
      change (Q.map (Int.castRingHom ℂ)).eval (x:ℂ) = Complex.ofRealHom _
      rw [eval_map, hom_eval₂, show Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ
          from Subsingleton.elim _ _, Complex.ofRealHom_eq_coe]
    rw [coe, Complex.norm_real, Real.norm_eq_abs]
  have value : ‖P.eval (x:ℂ)‖ = ‖P.leadingCoeff‖ * ∏ i, ‖(x:ℂ)-v i‖ := by
    rw [(IsAlgClosed.splits P).eval_eq_prod_roots, roots, Multiset.map_map, norm_mul]
    exact congrArg (_ * ·) (norm_prod _ _)
  have measure : P.mahlerMeasure = ‖P.leadingCoeff‖ * ∏ i, max 1 ‖v i‖ := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, roots, Multiset.map_map]
    rfl
  have ha : 1 ≤ ‖P.leadingCoeff‖ := by
    rw [lc, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hi.ne_zero)
  have low := vander_lower hi hd deg.symm v roots
  rw [← lc] at low
  obtain ⟨i,bound⟩ := selected_root (x:ℂ) v (deg ▸ hd) mon _ ha
    (by rwa [← value, ev]) low
  refine ⟨v i, ?_, ?_⟩
  · have hr : v i ∈ P.roots := by rw [roots]; simp
    simpa only [P, IsRoot, eval_map] using (isRoot_of_mem_roots hr)
  · have pos := (zero_lt_one.trans_le (Polynomial.one_le_mahlerMeasure_of_ne_zero hi.ne_zero))
    rw [← value, ev, ← measure, deg] at bound
    rw [mul_comm (Real.log _) _, Real.exp_nat_mul, Real.exp_log pos]
    exact bound
end GammaMeasure
end
section
namespace GammaMeasure
open Finset NumberField Height
section AffineHeight
def affineLift {R : Type*} [One R] {α : Type*} (c : α → R) : Option α → R :=
  Option.elim' 1 c
lemma affineLift_ne_zero {K : Type*} [Field K] {ι : Type*} (c : ι → K) :
    affineLift c ≠ 0 := by
  intro h
  have h0 : affineLift c none = 0 := congrFun h none
  simp [affineLift] at h0
section BasicBounds
variable {K : Type*} [Field K] {ι : Type*} [Finite ι]
lemma one_le_iSup_affineLift (v : AbsoluteValue K ℝ) (c : ι → K) :
    1 ≤ ⨆ i, v (affineLift c i) := by
  simpa [affineLift] using Finite.le_ciSup_of_le (f := fun i ↦ v (affineLift c i)) none le_rfl
lemma apply_le_iSup_affineLift (v : AbsoluteValue K ℝ) (c : ι → K) (i : ι) :
    v (c i) ≤ ⨆ k, v (affineLift c k) := by
  simpa [affineLift] using Finite.le_ciSup_of_le (f := fun k ↦ v (affineLift c k)) (some i) le_rfl
lemma iSup_affineLift_nonneg (v : AbsoluteValue K ℝ) (c : ι → K) :
    0 ≤ ⨆ i, v (affineLift c i) :=
  zero_le_one.trans (one_le_iSup_affineLift v c)
end BasicBounds
variable {K : Type*} [Field K] [NumberField K] {ι : Type*}
noncomputable def mulAffHeight (c : ι → K) : ℝ :=
  Height.mulHeight (affineLift c)
noncomputable def relAffLogHeight (c : ι → K) : ℝ :=
  Height.logHeight (affineLift c)
noncomputable def absAffLogHeight (c : ι → K) : ℝ :=
  relAffLogHeight c / (Module.finrank ℚ K : ℝ)
lemma relAffLogHeight_eq_log_mulAffHeight (c : ι → K) :
    relAffLogHeight c = Real.log (mulAffHeight c) :=
  rfl
lemma relAffLogHeight_eq_finrank_mul_abs (c : ι → K) :
    relAffLogHeight c = (Module.finrank ℚ K : ℝ) * absAffLogHeight c := by
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  dsimp [absAffLogHeight]
  field_simp [hd]
lemma mulAffHeight_eq (c : ι → K) :
    mulAffHeight c =
      (∏ v : InfinitePlace K, (⨆ i, v (affineLift c i)) ^ v.mult) *
        ∏ᶠ v : FinitePlace K, ⨆ i, v (affineLift c i) :=
  NumberField.mulHeight_eq (affineLift_ne_zero c)
lemma one_le_mulAffHeight [Finite ι] (c : ι → K) : 1 ≤ mulAffHeight c := by
  rw [mulAffHeight_eq]
  have hinf : (1 : ℝ) ≤ ∏ v : InfinitePlace K, (⨆ i, v (affineLift c i)) ^ v.mult :=
    Finset.prod_induction _ (fun x : ℝ ↦ (1 : ℝ) ≤ x)
      (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl
      (fun v _ ↦ one_le_pow₀ (one_le_iSup_affineLift v.val c))
  exact one_le_mul_of_one_le_of_one_le hinf
    (one_le_finprod fun v ↦ one_le_iSup_affineLift v.val c)
lemma mulAffHeight_pos [Finite ι] (c : ι → K) : 0 < mulAffHeight c :=
  zero_lt_one.trans_le (one_le_mulAffHeight c)
lemma zero_le_relAffLogHeight [Finite ι] (c : ι → K) : 0 ≤ relAffLogHeight c :=
  Real.log_nonneg (one_le_mulAffHeight c)
lemma zero_le_absAffLogHeight [Finite ι] (c : ι → K) : 0 ≤ absAffLogHeight c :=
  div_nonneg (zero_le_relAffLogHeight c) (Nat.cast_nonneg _)
lemma hasFiniteMulSupport_iSup_affineLift [Finite ι] (c : ι → K) :
    Function.HasFiniteMulSupport (fun v : FinitePlace K ↦ ⨆ i, v (affineLift c i)) := by
  classical
  have hsub :
      Function.mulSupport (fun v : FinitePlace K ↦ ⨆ i, v (affineLift c i)) ⊆
        ⋃ i : ι, {v : FinitePlace K | c i ≠ 0 ∧ v (c i) ≠ 1} := by
    intro v hv
    simp only [Function.mem_mulSupport] at hv
    have hgt : 1 < ⨆ k, v (affineLift c k) :=
      lt_of_le_of_ne (one_le_iSup_affineLift v.val c) (Ne.symm hv)
    obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ v (affineLift c k))
    rw [← hk] at hgt
    cases k with
    | none =>
      simp [affineLift] at hgt
    | some i =>
      simp only [affineLift, Option.elim'_some] at hgt
      refine Set.mem_iUnion.mpr ⟨i, ?_, ne_of_gt hgt⟩
      intro hci
      rw [hci, map_zero] at hgt
      linarith
  refine Set.Finite.subset (Set.finite_iUnion fun i ↦ ?_) hsub
  by_cases hci : c i = 0
  · simp [hci]
  · refine (FinitePlace.hasFiniteMulSupport hci).subset fun v hv ↦ ?_
    exact hv.2
end AffineHeight
end GammaMeasure
end
section
namespace GammaMeasure
open Finset PowerSeries NumberField
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
theorem finite_nat (v : FinitePlace K) (n : ℕ) : v (n:K) ≤ 1 :=
  (show IsNonarchimedean (v ·) from FinitePlace.add_le v).apply_natCast_le_one
theorem finite_integer (v : FinitePlace K) (n : ℤ) : v (n:K) ≤ 1 :=
  (show IsNonarchimedean (v ·) from FinitePlace.add_le v).apply_intCast_le_one
theorem height_of_local_budgets {ι κ : Type*} [Finite ι] [Finite κ]
    (raw : ι → K) (param : κ → K) (D b : ℕ) (C : ℝ) (hD : 0 < D) (hC : 1 ≤ C)
    (arch : ∀ (v : InfinitePlace K) i, v (raw i) ≤ C * (⨆ k, v (affineLift param k)) ^ b)
    (finite : ∀ (v : FinitePlace K) i, v ((D : K) * raw i) ≤ (⨆ k, v (affineLift param k)) ^ b) :
    absAffLogHeight raw ≤ Real.log D + Real.log C + b * absAffLogHeight param := by
  classical
  let a (v : AbsoluteValue K ℝ) := ⨆ k, v (affineLift param k)
  let u (v : AbsoluteValue K ℝ) := ⨆ k, v (affineLift raw k)
  let n := Module.finrank ℚ K
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr Module.finrank_pos
  have hd : (D:K) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hc₀ := zero_lt_one.trans_le hC
  have arch' (v : InfinitePlace K) : u v.val ≤ C*(a v.val)^b := by
    apply ciSup_le; intro i
    cases i with
    | none =>
      simpa [a, affineLift, InfinitePlace.coe_apply] using one_le_mul_of_one_le_of_one_le hC
        (one_le_pow₀ (one_le_iSup_affineLift v.val param) (n:=b))
    | some i => exact arch v i
  have finite' (v : FinitePlace K) : v (D:K)*u v.val ≤ (a v.val)^b := by
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ v (affineLift raw k))
    change v _ * (⨆ k, v (affineLift raw k)) ≤ _
    rw [← hi]
    cases i with
    | none =>
      simpa [a, affineLift, FinitePlace.coe_apply] using (finite_nat v D).trans
        (one_le_pow₀ (one_le_iSup_affineLift v.val param) (n:=b))
    | some i => simpa [a, affineLift,map_mul, FinitePlace.coe_apply] using finite v i
  have hu : Function.HasFiniteMulSupport (fun v : FinitePlace K ↦ u v.val) :=
    hasFiniteMulSupport_iSup_affineLift raw
  have ha : Function.HasFiniteMulSupport (fun v : FinitePlace K ↦ a v.val) :=
    hasFiniteMulSupport_iSup_affineLift param
  have hdv := FinitePlace.hasFiniteMulSupport hd
  have hf : (∏ᶠ v : FinitePlace K, v (D:K)) * (∏ᶠ v : FinitePlace K, u v.val) ≤
      (∏ᶠ v : FinitePlace K, a v.val)^b := by
    rw [← finprod_mul_distrib hdv hu, finprod_pow ha]
    apply finprod_le_finprod (hdv.mul hu) (fun v ↦ mul_nonneg (apply_nonneg v.val _)
      (iSup_affineLift_nonneg v.val raw)) _ finite'
    exact ha.pow b
  have hi : (∏ v : InfinitePlace K, (u v.val)^v.mult) ≤
      C^n * (∏ v : InfinitePlace K, (a v.val)^v.mult)^b := by
    calc
      _ ≤ ∏ v : InfinitePlace K, (C*(a v.val)^b)^v.mult :=
        prod_le_prod (fun v _ ↦ pow_nonneg (iSup_affineLift_nonneg v.val raw) _)
          (fun v _ ↦ pow_le_pow_left₀ (iSup_affineLift_nonneg v.val raw) (arch' v) _)
      _ = _ := by simp_rw [mul_pow, pow_right_comm (a _ ) b]; rw [prod_mul_distrib,
                       prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, prod_pow]
  have pf := NumberField.prod_abs_eq_one hd
  have dinf (v : InfinitePlace K) : v (D:K) = D := by
    rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]
  simp_rw [dinf] at pf
  rw [prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq] at pf
  have mulbd : mulAffHeight raw ≤ (D:ℝ)^n * C^n * (mulAffHeight param)^b := by
    rw [mulAffHeight_eq, mulAffHeight_eq, mul_pow]
    change (∏ v : InfinitePlace K, (u v.val)^v.mult) * (∏ᶠ v : FinitePlace K, u v.val) ≤
      (D:ℝ)^n*C^n*((∏ v : InfinitePlace K, (a v.val)^v.mult)^b * (∏ᶠ v : FinitePlace K, a v.val)^b)
    calc
      _ = (D:ℝ)^n * ((∏ v : InfinitePlace K, (u v.val)^v.mult) *
          ((∏ᶠ v : FinitePlace K, v (D:K)) * (∏ᶠ v : FinitePlace K, u v.val))) := by
            have h := congrArg (fun z : ℝ ↦ z * (∏ v : InfinitePlace K, (u v.val)^v.mult) *
                (∏ᶠ v : FinitePlace K, u v.val)) pf
            simp only [one_mul] at h
            simpa only [mul_assoc,mul_left_comm,mul_comm,n] using h.symm
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_left (mul_le_mul hi hf
          (mul_nonneg (finprod_nonneg fun v ↦ apply_nonneg v.val _)
            (finprod_nonneg fun v ↦ iSup_affineLift_nonneg v.val raw))
          (mul_nonneg (pow_nonneg hc₀.le _) (pow_nonneg (prod_nonneg fun v _ ↦
            pow_nonneg (iSup_affineLift_nonneg v.val param) _) _))) (by positivity)).trans_eq
        ring
  have logs := Real.log_le_log (mulAffHeight_pos raw) mulbd
  rw [Real.log_mul (by positivity) (pow_pos (mulAffHeight_pos param) b).ne',
      Real.log_mul (by positivity) (pow_pos hc₀ n).ne', Real.log_pow, Real.log_pow,
          Real.log_pow] at logs
  change Real.log (mulAffHeight raw) / n ≤ _ + _ + _ * (Real.log (mulAffHeight param) / n)
  rw [div_le_iff₀ hn]
  refine logs.trans_eq ?_
  field_simp
end
end GammaMeasure
end
namespace GammaMeasure
def rationalLogHeight (a : ℤ) (q : ℕ) : ℝ := Real.log (max |(a:ℝ)| (q:ℝ))
end GammaMeasure
section
namespace GammaMeasure
open NumberField Polynomial Real
def chartPair {K : Type*} [Field K] (square : Bool) (z v : K) : Fin 2 → K :=
  if square then ![z^3*v,2*z^4] else ![2*z^2*v/3,8*z^3/9]
def chartDegree (square : Bool) : ℕ := if square then 4 else 3
theorem cleared_monomial_height {K : Type*} [Field K] [NumberField K]
    (z : K) (raw : Fin 2 → K) (D d : ℕ) (hD : 0 < D) (A : ℝ) (hA : 1 ≤ A)
    (c : Fin 2 → ℤ) (e : Fin 2 → ℕ) (he : ∀ i, e i ≤ d)
    (hsize : ∀ i, |(c i : ℝ)| ≤ A * (D : ℝ))
    (clr : ∀ i, (D : K) * raw i = (c i : K) * z ^ (e i)) :
    absAffLogHeight raw ≤ log D + log A + d*absAffLogHeight (fun _ : Unit => z) := by
  apply height_of_local_budgets _ _ D d A hD hA
  · intro v i
    let B := ⨆ k, v (affineLift (fun _ : Unit => z) k)
    have hB : 1 ≤ B := one_le_iSup_affineLift v.val _
    have hz : v z ≤ B := apply_le_iSup_affineLift v.val (fun _ : Unit => z) ()
    have hpow := (pow_le_pow_left₀ (apply_nonneg v.val _) hz (e i)).trans (pow_le_pow_right₀ hB
        (he i))
    have dn : v (D : K) = D := by
      rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]
    have cn : v (c i:K) = |(c i:ℝ)| := by
      rw [← InfinitePlace.norm_embedding_eq,map_intCast,Complex.norm_intCast]
    have eqn := congrArg (fun t => v t) (clr i)
    simp only [map_mul,map_pow,dn,cn] at eqn
    have bnd := mul_le_mul (hsize i) hpow (pow_nonneg (apply_nonneg v.val _) _) (by positivity)
    change v (raw i) ≤ A*B^d
    apply (mul_le_mul_iff_right₀ (show (0:ℝ)<D by exact_mod_cast hD)).mp
    calc _ = |(c i:ℝ)| * v z^e i := by linarith only [eqn]
         _ ≤ _ := bnd
         _ = _ := by ring
  · intro v i
    rw [clr,map_mul,map_pow]
    let B := ⨆ k, v (affineLift (fun _ : Unit => z) k)
    have hB : 1 ≤ B := one_le_iSup_affineLift v.val _
    have hz : v z ≤ B := apply_le_iSup_affineLift v.val (fun _ : Unit => z) ()
    have hpow := (pow_le_pow_left₀ (apply_nonneg v.val _) hz (e i)).trans (pow_le_pow_right₀ hB
        (he i))
    exact (mul_le_mul (finite_integer v _) hpow (pow_nonneg (apply_nonneg v.val _) _)
        zero_le_one).trans_eq (one_mul _)
theorem chart_pair_height {K : Type*} [Field K] [NumberField K] (square : Bool)
    (z : K) (a : ℤ) (q : ℕ) (hq : 0 < q) :
    absAffLogHeight (chartPair square z ((a:K)/q)) ≤
      rationalLogHeight a q + (chartDegree square:ℝ)*absAffLogHeight (fun _ : Unit => z)+10 := by
  let H := max |(a:ℝ)| (q:ℝ)
  let e : Fin 2 → ℕ := if square then ![3,4] else ![2,3]
  let c : Fin 2 → ℤ := if square then ![9*a,18*(q:ℤ)] else ![6*a,8*(q:ℤ)]
  have hqr : (0:ℝ)<q := by exact_mod_cast hq
  have hqK : (q:K)≠0 := Nat.cast_ne_zero.mpr hq.ne'
  have hH : (q:ℝ)≤H := le_max_right _ _
  have hH' : |(a:ℝ)|≤H := le_max_left _ _
  have hHp : 0<H := hqr.trans_le hH
  have hA : 1≤2*H/q := (le_div_iff₀ hqr).mpr (by linarith)
  have size (i : Fin 2) : |(c i:ℝ)| ≤ 2*H/q*((9*q:ℕ):ℝ) := by
    rw [Nat.cast_mul,Nat.cast_ofNat,show 2*H/q*(9*q)=18*H by field_simp; ring]
    cases square <;> fin_cases i <;> simp [c,abs_mul,abs_of_nonneg hqr.le] <;> linarith
  have bound := cleared_monomial_height z (chartPair square z ((a:K)/q)) (9*q) (chartDegree square)
    (by omega) (2*H/q) hA c e (by intro i; cases square <;> fin_cases i <;> decide) size (by
        intro i; cases square <;> fin_cases i <;> simp [c,e,chartPair] <;> field_simp <;> ring)
  have sumlog : log ((9*q : ℕ):ℝ)+log (2*H/q)=log 18+log H := by
    rw [← Real.log_mul (by positivity) (by positivity),← Real.log_mul (by norm_num) hHp.ne']
    congr 1; push_cast; field_simp; ring
  have l18 : log 18 ≤ 10 := by
    have t := Real.log_le_log (by norm_num : (0:ℝ)<18) (by norm_num : (18:ℝ)≤2^5)
    rw [Real.log_pow] at t
    norm_num at t
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  rw [sumlog] at bound
  change _ ≤ log H + _ + 10
  linarith
def RootHeightComparison : Prop :=
  ∀ (Q : Polynomial ℤ) (z : ℂ), Irreducible Q → 0<Q.natDegree →
    Q.eval₂ (Int.castRingHom ℂ) z=0 →
    ∃ (F : IntermediateField ℚ ℂ) (_nf : NumberField F) (u : F),
      (u:ℂ)=z ∧ Module.finrank ℚ F ≤ Q.natDegree ∧
      (Q.natDegree:ℝ)*absAffLogHeight (fun _ : Unit => u) ≤
        log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure)
def PeriodPairSeparation (D : ℕ) (square : Bool) (x y K : ℝ) : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (α : Fin 2 → F) (d : ℕ) (H : ℝ),
    Module.finrank ℚ F ≤ d → d ≤ D → 1000000 ≤ H → absAffLogHeight α ≤ H →
    exp (-(K*d*H)) ≤ max ‖((α 0: F):ℂ) - chartPair square (x:ℂ) (y:ℂ) 0‖
      ‖((α 1:F):ℂ) - chartPair square (x:ℂ) (y:ℂ) 1‖
theorem separation_from_period_pair_all (D : ℕ) (square : Bool) (x y m K : ℝ) (hK : 0 ≤ K)
    (compare : RootHeightComparison) (separate : PeriodPairSeparation D square x y K) :
    ∀ (a : ℤ) (q : ℕ), 0 < q → 1000000 ≤ rationalLogHeight a q →
      RootSeparation D square x y ((a : ℝ) / q) m (rationalLogHeight a q) K
        (chartDegree square) := by
  intro a q hq hH Q z hQ hd hD hM hz
  obtain ⟨F,nf,u,hu,dim,mass⟩ := compare Q z hQ hd hz
  let α := chartPair square u ((a:F)/q)
  let h := rationalLogHeight a q
  let b := absAffLogHeight (fun _ : Unit => u)
  let c : ℝ := chartDegree square
  have hb : 0≤b := by
    unfold b absAffLogHeight relAffLogHeight
    exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)
  have hc : 0≤c := Nat.cast_nonneg _
  have hα : absAffLogHeight α ≤ h+c*b+10 := chart_pair_height square u a q hq
  have hp := separate F α Q.natDegree (h+c*b+10) dim hD (by nlinarith [mul_nonneg hc hb]) hα
  have cmp : exp (-(K*Q.natDegree*(h+10)+c*K*log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure))) ≤
      exp (-(K*Q.natDegree*(h+c*b+10))) := by
    apply Real.exp_le_exp.mpr
    change (Q.natDegree:ℝ)*b ≤ _ at mass
    nlinarith [mul_le_mul_of_nonneg_left mass (mul_nonneg hc hK)]
  apply cmp.trans
  refine hp.trans_eq ?_
  cases square <;> simp [chartDistance,chartPair,α,hu] <;> norm_cast
end GammaMeasure
end
section
namespace GammaMeasure
open AddSubgroup Finset Polynomial
theorem cyclic_extension_index {G : Type*} [AddCommGroup G] (L : AddSubgroup G)
    (x : G) (c : ℤ) (hc : c • x ∈ L) :
    L.relIndex (L ⊔ zmultiples x) ∣ c.natAbs := by
  rw [relIndex_sup_left,← range_zmultiplesHom,← index_comap]
  rw [← Int.index_zmultiples]
  exact index_dvd_of_le (zmultiples_le.mpr hc)
def powerLattice {K : Type*} [Field K] (z : K) : ℕ → AddSubgroup K
  | 0 => ⊥
  | k+1 => powerLattice z k ⊔ zmultiples (z^k)
theorem power_lattice_contains {K : Type*} [Field K] (z : K) {i k : ℕ} (hi : i < k) :
    z^i ∈ powerLattice z k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases eqn : i=k
    · subst i; exact (le_sup_right : zmultiples (z^k) ≤ powerLattice z (k+1)) (mem_zmultiples _)
    · exact (le_sup_left : powerLattice z k ≤ powerLattice z (k+1)) (ih (by omega))
theorem power_lattice_index {K : Type*} [Field K] (z : K) (Q : Polynomial ℤ)
    (root : Q.eval₂ (Int.castRingHom K) z = 0) (k : ℕ) :
    (powerLattice z Q.natDegree).relIndex (powerLattice z (Q.natDegree+k)) ∣
        Q.leadingCoeff.natAbs^k := by
  have step (j : ℕ) : (powerLattice z (Q.natDegree+j)).relIndex (powerLattice z
      (Q.natDegree+j+1)) ∣ Q.leadingCoeff.natAbs := by
    apply cyclic_extension_index
    let L := powerLattice z (Q.natDegree+j)
    have sumMem : ∑ i ∈ range Q.natDegree, (Q.coeff i:K)*z^(i+j) ∈ L := by
      apply L.sum_mem
      intro i hi
      rw [← zsmul_eq_mul]
      exact L.zsmul_mem (power_lattice_contains z (Nat.add_lt_add_right (mem_range.mp hi) j)) _
    apply L.neg_mem sumMem |> Eq.mpr ?_
    congr 1
    rw [zsmul_eq_mul,← eq_neg_of_add_eq_zero_left (show
      (Q.leadingCoeff:K)*z^(Q.natDegree+j)+(∑ i ∈ range Q.natDegree, (Q.coeff i:K)*z^(i+j))=0 by
        rw [eval₂_eq_sum_range,sum_range_succ] at root
        simp only [Int.coe_castRingHom] at root
        simp_rw [pow_add,← mul_assoc,← sum_mul]
        rw [← add_mul,add_comm]
        simpa only [coeff_natDegree,root,zero_mul] using congrArg (fun w : K => w*z^j) root)]
  induction k with
  | zero => simp
  | succ k ih =>
    have inc : ∀ j, powerLattice z Q.natDegree ≤ powerLattice z (Q.natDegree+j) := by
      intro j; induction j with
      | zero => simp
      | succ j ih => exact ih.trans le_sup_left
    rw [Nat.add_succ,pow_succ,← relIndex_mul_relIndex _ _ _ (inc k) (show powerLattice z
        (Q.natDegree+k) ≤ powerLattice z (Q.natDegree+k+1) from le_sup_left)]
    exact Nat.mul_dvd_mul ih (step k)
theorem shifted_mem_power_lattice {K : Type*} [Field K] (z : K) (k d : ℕ) :
    ∀ x ∈ powerLattice z d, z^k*x ∈ powerLattice z (d+k) := by
  induction d with
  | zero => simp [powerLattice]
  | succ d ih =>
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := AddSubgroup.mem_sup.mp hx
    obtain ⟨e,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
    have inc : powerLattice z (d+k) ≤ powerLattice z (d+1+k) := by
      rw [show d+1+k=(d+k)+1 by omega]; exact le_sup_left
    rw [mul_add,show z^k*(e • z^d) = e • z^(k+d) by simp only [zsmul_eq_mul,pow_add]; ring]
    exact add_mem (inc (ih _ ha)) (zsmul_mem (power_lattice_contains z (by omega : k+d<d+1+k)) _)
def latticeEnlargement {K : Type*} [Field K] (L : AddSubgroup K) (x : K) :=
  L ⊔ L.map (AddMonoidHom.mulLeft x)
theorem lattice_enlargement_index {K : Type*} [Field K] (z : K) (Q : Polynomial ℤ)
    (hQ : Q ≠ 0) (root : Q.eval₂ (Int.castRingHom K) z = 0) (L : AddSubgroup K)
    (hL : L ≤ powerLattice z Q.natDegree) (hi : L.relIndex (powerLattice z Q.natDegree) ≠ 0)
    (k : ℕ) :
    L.relIndex (latticeEnlargement L (z^k)) ≤ L.relIndex (powerLattice z
        Q.natDegree)*Q.leadingCoeff.natAbs^k := by
  let A := powerLattice z Q.natDegree
  let B := powerLattice z (Q.natDegree+k)
  have ab : A≤B := by
    dsimp [A,B]; induction k with
    | zero => simp
    | succ k ih => exact ih.trans le_sup_left
  have contain : latticeEnlargement L (z^k) ≤ B := by
    refine sup_le (hL.trans ab) ?_
    rintro _ ⟨a,ha,rfl⟩
    exact shifted_mem_power_lattice z k _ a (hL ha)
  have dv := power_lattice_index z Q root k
  have pos : 0<Q.leadingCoeff.natAbs^k := pow_pos (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr
      hQ)) _
  have nz : A.relIndex B≠0 := fun zero => pos.ne' (zero_dvd_iff.mp (zero ▸ dv))
  have eqn := relIndex_mul_relIndex L A B hL ab
  have total := (mul_ne_zero hi nz : L.relIndex A*A.relIndex B≠0)
  rw [eqn] at total
  exact (relIndex_le_of_le_right contain total).trans (eqn ▸ Nat.mul_le_mul_left _
      (Nat.le_of_dvd pos dv))
theorem finite_height_of_lattice_indices {K : Type*} [Field K] (z : K) (Q : Polynomial ℤ)
    (hQ : Q ≠ 0) (root : Q.eval₂ (Int.castRingHom K) z = 0) (L : AddSubgroup K)
    (hL : L ≤ powerLattice z Q.natDegree) (hi : L.relIndex (powerLattice z Q.natDegree) ≠ 0)
    (v : ℝ) (hpow : ∀ k : ℕ, v^k ≤ L.relIndex (latticeEnlargement L (z^k))) :
    v ≤ Q.leadingCoeff.natAbs := by
  by_contra! hv
  have cpos : (0:ℝ)<Q.leadingCoeff.natAbs := by
    exact_mod_cast Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hQ)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (L.relIndex (powerLattice z Q.natDegree):ℝ)
      ((one_lt_div cpos).mpr hv)
  rw [div_pow,lt_div_iff₀ (pow_pos cpos k)] at hk
  have up := lattice_enlargement_index z Q hQ root L hL hi k
  exact hk.not_ge ((hpow k).trans (by exact_mod_cast up))
end GammaMeasure
end
section
namespace GammaMeasure
open NumberField Finset AddSubgroup
variable {K : Type*} [Field K] [NumberField K]
def integralLattice (K : Type*) [Field K] [NumberField K] : AddSubgroup K :=
  (algebraMap (𝓞 K) K).toAddMonoidHom.range
def finiteHeight (x : K) : ℝ := ∏ᶠ v : FinitePlace K, max 1 (v x)
private theorem finite_support (x : K) :
    Function.HasFiniteMulSupport (fun v : FinitePlace K => max 1 (v x)) := by
  by_cases hx : x=0
  · simp [hx,Function.hasFiniteMulSupport_one]
  apply (FinitePlace.hasFiniteMulSupport hx).subset
  intro v hv
  simp only [Function.mem_mulSupport] at hv ⊢
  exact fun h => hv (by rw [h,max_self])
theorem finiteHeight_pow (x : K) (k : ℕ) : finiteHeight (x^k) = finiteHeight x ^ k := by
  unfold finiteHeight
  rw [finprod_pow (finite_support x)]
  apply finprod_congr
  intro v
  rw [map_pow]
  rcases le_total (v x) 1 with h|h
  · rw [max_eq_left h,one_pow,max_eq_left (pow_le_one₀ (show 0 ≤ v x from apply_nonneg v.val _) h)]
  · rw [max_eq_right h,max_eq_right (one_le_pow₀ h)]
private theorem cleared_finite_height (x : K) (m : ℕ) (hm : 0 < m)
    (a : 𝓞 K) (ha : (m : K) * x = a) :
    let J := Ideal.span ({(m:𝓞 K)} : Set (𝓞 K))
    let I := Ideal.span ({(m:𝓞 K),a} : Set (𝓞 K))
    I.absNorm*finiteHeight x=(J.absNorm:ℝ) := by
  intro J I
  let pair : Fin 2 → 𝓞 K := ![m,a]
  have pairnz : pair≠0 := by
    intro eq; have h := congrFun eq 0; exact (Nat.cast_ne_zero.mpr hm.ne' : (m:𝓞 K)≠0) h
  have eqp := NumberField.absNorm_mul_finprod_finitePlace_eq_one pairnz
  have pp : Set.range pair = {(m:𝓞 K),a} := by ext z; simp [pair,eq_comm,or_comm]
  rw [pp] at eqp
  have loc (v : FinitePlace K) : (⨆ i, v ((pair i:𝓞 K):K)) = v (m:K)*max 1 (v x) := by
    have H : (⨆ i, v ((pair i:𝓞 K):K)) = max (v (m:K)) (v (a:K)) := by
      apply le_antisymm
      · apply ciSup_le; intro i; fin_cases i <;> simp [pair]
      · apply max_le
        · exact Finite.le_ciSup_of_le (f:=fun i => v ((pair i:𝓞 K):K)) 0 (by simp [pair])
        · exact Finite.le_ciSup_of_le (f:=fun i => v ((pair i:𝓞 K):K)) 1 (by simp [pair])
    rw [H,← ha,map_mul,mul_max_of_nonneg _ _ (show 0 ≤ v (m:K) from apply_nonneg v.val _),mul_one]
  have mf := FinitePlace.hasFiniteMulSupport (Nat.cast_ne_zero.mpr hm.ne' : (m:K)≠0)
  simp_rw [loc] at eqp
  rw [finprod_mul_distrib mf (finite_support x)] at eqp
  let one : Unit → 𝓞 K := fun _ => m
  have onenz : one≠0 := by intro eq; exact (Nat.cast_ne_zero.mpr hm.ne' : (m:𝓞 K)≠0) (congrFun
      eq ())
  have eq1 := NumberField.absNorm_mul_finprod_finitePlace_eq_one onenz
  have op : Set.range one = {(m:𝓞 K)} := Set.range_const
  rw [op] at eq1
  have loc1 (v : FinitePlace K) : (⨆ i, v ((one i:𝓞 K):K)) = v (m:K) := by simp [one]
  simp_rw [loc1] at eq1
  change (I.absNorm:ℝ)*((∏ᶠ v : FinitePlace K, v (m:K))*finiteHeight x)=1 at eqp
  change (J.absNorm:ℝ)*(∏ᶠ v : FinitePlace K, v (m:K))=1 at eq1
  have nz : (∏ᶠ v : FinitePlace K, v (m:K)) ≠ 0 := fun h => by simp [h] at eq1
  exact mul_right_cancel₀ nz (by linear_combination eqp-eq1)
theorem finiteHeight_eq_relIndex (x : K) :
    finiteHeight x = ((integralLattice K).relIndex (latticeEnlargement (integralLattice K) x):ℝ)
        := by
  obtain ⟨m, hm, a, ha, hN⟩ :=
    NumberField.exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow x
  let J := Ideal.span ({(m:𝓞 K)} : Set (𝓞 K))
  let I := Ideal.span ({(m:𝓞 K),a} : Set (𝓞 K))
  let O := integralLattice K
  let T := latticeEnlargement O x
  let f : 𝓞 K →+ K := (AddMonoidHom.mulLeft (m:K)⁻¹).comp (algebraMap (𝓞 K) K).toAddMonoidHom
  have mn : (m:K)≠0 := Nat.cast_ne_zero.mpr hm
  have app (e : 𝓞 K) : f e = (m:K)⁻¹*(e:K) := rfl
  have inj : Function.Injective f := by
    intro a b eq; apply Subtype.ext; exact mul_left_cancel₀ (inv_ne_zero mn) eq
  have mapJ : J.toAddSubgroup.map f = O := by
    ext y; constructor
    · rintro ⟨e,he,rfl⟩
      obtain ⟨s,rfl⟩ := Ideal.mem_span_singleton'.mp (show e ∈ J from he)
      refine ⟨s,?_⟩
      rw [app]; change (s:K)=_; push_cast; field_simp
    · rintro ⟨s,rfl⟩
      refine ⟨s*m,Ideal.mem_span_singleton'.mpr ⟨s,rfl⟩,?_⟩
      rw [app]; change _=(s:K); push_cast; field_simp
  have ha' : (m:K)*x=(a:K) := ha
  have mapI : I.toAddSubgroup.map f = T := by
    ext y; constructor
    · rintro ⟨e,he,rfl⟩
      obtain ⟨s,t,rfl⟩ := Ideal.mem_span_pair.mp (show e ∈ I from he)
      refine AddSubgroup.mem_sup.mpr ⟨(s:K),⟨s,rfl⟩,x*(t:K),⟨(t:K),⟨t,rfl⟩,rfl⟩,?_⟩
      rw [app]; push_cast; field_simp; linear_combination (t:K) * ha'
    · intro hy
      obtain ⟨_,⟨s,rfl⟩,_,⟨_,⟨t,rfl⟩,rfl⟩,rfl⟩ := AddSubgroup.mem_sup.mp (show y ∈ O ⊔ _ from hy)
      refine ⟨s*m+t*a,Ideal.mem_span_pair.mpr ⟨s,t,rfl⟩,?_⟩
      rw [app]; change _=(s:K)+x*(t:K); push_cast; field_simp; linear_combination -(t:K) * ha'
  have ij : J ≤ I := Ideal.span_mono (by simp)
  have idx := AddSubgroup.relIndex_mul_index (show J.toAddSubgroup ≤ I.toAddSubgroup from ij)
  rw [← Ideal.absNorm_eq_index,← Ideal.absNorm_eq_index] at idx
  have eqn := cleared_finite_height x m (Nat.pos_of_ne_zero hm) a ha
  change (I.absNorm:ℝ)*finiteHeight x = (J.absNorm:ℝ) at eqn
  have hI : (I.absNorm:ℝ) ≠ 0 := by
    change (↑((Ideal.span {(m:𝓞 K),a}).absNorm):ℝ)≠0
    rw [hN]; positivity
  have rel : O.relIndex T=J.toAddSubgroup.relIndex I.toAddSubgroup := by
    rw [← mapJ,← mapI,relIndex_map_map_of_injective _ _ inj]
  change finiteHeight x = (O.relIndex T:ℝ)
  rw [rel]; apply mul_left_cancel₀ hI
  rw [eqn,mul_comm,← Nat.cast_mul,idx]
end GammaMeasure
end
section
namespace GammaMeasure
open Module Finset Polynomial NumberField AddSubgroup
def basisLattice {K ι : Type*} [Field K] [Algebra ℚ K] (b : Basis ι ℚ K) : AddSubgroup K :=
  (Submodule.span ℤ (Set.range b)).toAddSubgroup
theorem basis_lattice_clear {K ι κ : Type*} [Field K] [Algebra ℚ K] [Finite ι] [Finite κ]
    (b : Basis ι ℚ K) (c : Basis κ ℚ K) :
    ∃ n : ℕ, n ≠ 0 ∧ (basisLattice b).map (nsmulAddMonoidHom n) ≤ basisLattice c := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  classical
  let coeff (ij : ι × κ) := c.repr (b ij.1) ij.2
  let n := ∏ ij, (coeff ij).den
  refine ⟨n, Finset.prod_ne_zero_iff.mpr (fun ij _ => (coeff ij).den_ne_zero), ?_⟩
  have gen (i : ι) : n • b i ∈ basisLattice c := by
    have hx : n • b i = ∑ j, (n • (coeff (i,j))) • c j := by
           conv_lhs => rw [← c.sum_repr (b i)]
           simp only [Finset.smul_sum, smul_assoc, coeff]
    rw [hx]
    apply AddSubgroup.sum_mem
    intro j _
    let a := coeff (i,j)
    obtain ⟨k, hk⟩ : a.den ∣ n := Finset.dvd_prod_of_mem _ (Finset.mem_univ (i,j))
    have eqn : n • a = ((k:ℤ)*a.num:ℤ) := by
      change (n:ℚ)*a = _
      have iden := (div_eq_iff (Nat.cast_ne_zero.mpr a.den_ne_zero : (a.den:ℚ) ≠ 0)).mp
          a.num_div_den
      rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, iden]
      ring
    change (n • a) • c j ∈ _
    rw [eqn,Int.cast_smul_eq_zsmul ℚ]
    exact (basisLattice c).zsmul_mem (Submodule.subset_span (Set.mem_range_self j)) _
  rintro _ ⟨x,hx,rfl⟩
  let I := Submodule.span ℤ (Set.range b)
  have xb : (x:K) = ∑ i, ((b.restrictScalars ℤ).repr (⟨x,hx⟩:I) i) • b i := by
    simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Basis.restrictScalars_apply] using
      (congrArg Subtype.val ((b.restrictScalars ℤ).sum_repr (⟨x,hx⟩:I))).symm
  change n • x ∈ _
  nth_rw 1 [xb]
  rw [Finset.smul_sum]
  exact (basisLattice c).sum_mem (fun i _ => by
    rw [smul_comm]; exact (basisLattice c).zsmul_mem (gen i) _)
theorem basis_lattice_comparison {K ι κ : Type*} [Field K] [Algebra ℚ K] [Finite ι] [Finite κ]
    (b : Basis ι ℚ K) (c : Basis κ ℚ K) :
    ∃ n : ℕ, n ≠ 0 ∧ (basisLattice b).map (nsmulAddMonoidHom n) ≤ basisLattice c ∧
      ((basisLattice b).map (nsmulAddMonoidHom n)).relIndex (basisLattice c) ≠ 0 := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  obtain ⟨n,hn,inc⟩ := basis_lattice_clear b c
  obtain ⟨m,hm,rev⟩ := basis_lattice_clear c b
  refine ⟨n,hn,inc,?_⟩
  have sub : (basisLattice c).map (nsmulAddMonoidHom (n*m)) ≤
      (basisLattice b).map (nsmulAddMonoidHom n) := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨m • x, rev ⟨x,hx,rfl⟩,?_⟩
    exact (mul_smul n m x).symm
  let S := Submodule.span ℤ (Set.range c)
  let : Module.Free ℤ S := Module.Free.of_basis (c.restrictScalars ℤ)
  let : Module.Finite ℤ S := Module.Finite.of_basis (c.restrictScalars ℤ)
  let : Module.Free ℤ (basisLattice c).toIntSubmodule := ‹Module.Free ℤ S›
  let : Module.Finite ℤ (basisLattice c).toIntSubmodule := ‹Module.Finite ℤ S›
  have dv := AddSubgroup.relIndex_dvd_of_le_left (basisLattice c) sub
  rw [AddSubgroup.relIndex_map_nsmul] at dv
  intro zero
  rw [zero,zero_dvd_iff] at dv
  exact (pow_ne_zero _ (mul_ne_zero hn hm)) dv
theorem integral_basis_lattice (K : Type*) [Field K] [NumberField K] :
    basisLattice (integralBasis K) = integralLattice K := by
  ext x
  exact mem_span_integralBasis K
theorem basis_lattice_powers {K : Type*} [Field K] [Algebra ℚ K] (pb : PowerBasis ℚ K) :
    basisLattice pb.basis = powerLattice pb.gen pb.dim := by
  apply le_antisymm
  · change (Submodule.span ℤ (Set.range pb.basis)).toAddSubgroup ≤ _
    apply (show Submodule.span ℤ (Set.range pb.basis) ≤ (powerLattice pb.gen
        pb.dim).toIntSubmodule from ?_)
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [pb.basis_eq_pow]
    exact power_lattice_contains pb.gen i.isLt
  · suffices ∀ k ≤ pb.dim, powerLattice pb.gen k ≤ basisLattice pb.basis from this _ le_rfl
    intro k
    induction k with
    | zero => simp [powerLattice]
    | succ k ih =>
      intro hk
      apply sup_le (ih (by omega))
      exact zmultiples_le.mpr (by
        rw [← pb.basis_eq_pow ⟨k,by omega⟩]
        exact Submodule.subset_span (Set.mem_range_self _))
theorem finiteHeight_le_leadingCoeff_of_powerBasis {K : Type*} [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) (Q : Polynomial ℤ) (hQ : Q ≠ 0)
    (hd : pb.dim = Q.natDegree) (root : Q.eval₂ (Int.castRingHom K) pb.gen = 0) :
    finiteHeight pb.gen ≤ Q.leadingCoeff.natAbs := by
  obtain ⟨n,hn,inc,idx⟩ := basis_lattice_comparison (integralBasis K) pb.basis
  rw [integral_basis_lattice,basis_lattice_powers,hd] at inc idx
  apply finite_height_of_lattice_indices pb.gen Q hQ root _ inc idx
  intro k
  rw [← finiteHeight_pow, finiteHeight_eq_relIndex]
  let f := nsmulAddMonoidHom (α := K) n
  let O := integralLattice K
  let x := pb.gen ^ k
  have comm : (latticeEnlargement O x).map f = latticeEnlargement (O.map f) x := by
    unfold latticeEnlargement
    rw [AddSubgroup.map_sup,AddSubgroup.map_map,AddSubgroup.map_map]
    congr 2
    ext t
    exact map_nsmul (AddMonoidHom.mulLeft x) n t |>.symm
  have inj := AddSubgroup.nsmulAddMonoidHom_injective_of_isTorsionFree (M := K) hn
  exact le_of_eq (by
    change (O.relIndex (latticeEnlargement O x):ℝ) = ((O.map f).relIndex (latticeEnlargement
        (O.map f) x):ℝ)
    rw [← comm,relIndex_map_map_of_injective _ _ inj])
end GammaMeasure
end
section
namespace GammaMeasure
open NumberField Finset Polynomial Module
open scoped IntermediateField
private theorem arch_factor {K : Type*} [Field K] [NumberField K] (pb : PowerBasis ℚ K) :
    ∏ w : InfinitePlace K, (max 1 (w pb.gen)) ^ w.mult =
      ((minpoly ℚ pb.gen).map (algebraMap ℚ ℂ)).mahlerMeasure := by
  classical
  let x := pb.gen
  have emb : ∏ w : InfinitePlace K, (max 1 (w x)) ^ w.mult =
      ∏ φ : K →ₐ[ℚ] ℂ, max 1 ‖φ x‖ := by
    rw [← Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun f => max 1 ‖f x‖)
      (fun φ => max 1 ‖φ x‖) fun _ => by simp [RingHom.equivRatAlgHom_apply]]
    rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => max 1 ‖φ x‖)]
    have h (w : InfinitePlace K) (φ) (hφ : φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset _)) :
        max 1 ‖φ x‖ = max 1 (w x) := by rw [← (Finset.mem_filter.mp hφ).2, InfinitePlace.apply]
    simp_rw [Finset.prod_congr rfl (h _), Finset.prod_const, InfinitePlace.card_filter_mk_eq]
  rw [emb,mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
  rw [((minpoly.monic pb.isIntegral_gen).map _).leadingCoeff, norm_one, one_mul]
  rw [Fintype.prod_equiv pb.liftEquiv' (fun σ : K →ₐ[ℚ] ℂ => max 1 ‖σ x‖)
      (fun y => max 1 ‖(y:ℂ)‖) (fun _ => rfl)]
  rw [Finset.prod_mem_multiset, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr]
  · exact nodup_roots (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable ℚ pb.gen))
  · intro _; rfl
private theorem scalar_affine_height {K : Type*} [Field K] [NumberField K] (x : K) :
    mulAffHeight (fun _ : Unit => x) =
      (∏ w : InfinitePlace K, (max 1 (w x)) ^ w.mult) * finiteHeight x := by
  classical
  have hi (v : AbsoluteValue K ℝ) :
      (⨆ i, v (affineLift (fun _ : Unit => x) i)) = max 1 (v x) := by
    apply le_antisymm
    · apply ciSup_le
      intro i
      cases i <;> simp [affineLift]
    · exact max_le (one_le_iSup_affineLift v _) (apply_le_iSup_affineLift v (fun _ : Unit => x) ())
  rw [mulAffHeight, NumberField.mulHeight_eq (affineLift_ne_zero _)]
  change _ = _ * (∏ᶠ v : FinitePlace K, max 1 (v x))
  congr 1
  · apply Finset.prod_congr rfl
    intro w _
    rw [show (⨆ i, w (affineLift (fun _ : Unit => x) i)) = max 1 (w x) from hi w.val]
  · apply finprod_congr
    intro v
    exact hi v.val
theorem root_height_comparison : RootHeightComparison := by
  intro Q z hQ hd root
  have comp (F : Type) [Field F] [Algebra ℚ F] :
      (algebraMap ℚ F).comp (Int.castRingHom ℚ) = Int.castRingHom F := Subsingleton.elim _ _
  let R := Q.map (Int.castRingHom ℚ)
  have hir : Irreducible R := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      (hQ.isPrimitive hd.ne')).mp hQ
  have rz : aeval z R = 0 := by
    change Q.eval₂ _ z = 0 at root
    rw [aeval_def, show R = Q.map (Int.castRingHom ℚ) from rfl, eval₂_map, comp ℂ]
    exact root
  have hz : IsIntegral ℚ z := (isAlgebraic_iff_isIntegral.mp ⟨R,hir.ne_zero,rz⟩)
  let F := ℚ⟮z⟯
  let pb : PowerBasis ℚ F := IntermediateField.adjoin.powerBasis hz
  let : FiniteDimensional ℚ F := pb.finite
  let : NumberField F := NumberField.of_module_finite ℚ F
  have vz : (pb.gen:ℂ) = z := rfl
  have ru : R.aeval pb.gen = 0 := by
    apply (algebraMap F ℂ).injective
    simpa [← aeval_algebraMap_apply, vz] using rz
  have fac := minpoly.Irreducible.eq_minpoly hir ru
  have dr : R.natDegree = Q.natDegree := Q.natDegree_map_eq_of_injective (Int.cast_injective (α
      := ℚ))
  have dc : pb.dim = Q.natDegree := by
    rw [← dr]
    conv_rhs => rw [fac,natDegree_C_mul (leadingCoeff_ne_zero.mpr hir.ne_zero)]
    exact pb.natDegree_minpoly.symm
  refine ⟨F,inferInstance,pb.gen,vz,(pb.finrank.trans dc).le,?_⟩
  rw [← dc,← pb.finrank,← relAffLogHeight_eq_finrank_mul_abs,relAffLogHeight_eq_log_mulAffHeight]
  apply Real.log_le_log (mulAffHeight_pos _)
  have qr : Q.eval₂ (Int.castRingHom F) pb.gen = 0 := by
    rw [aeval_def, show R = Q.map (Int.castRingHom ℚ) from rfl, eval₂_map, comp F] at ru
    exact ru
  have up := finiteHeight_le_leadingCoeff_of_powerBasis pb Q hQ.ne_zero dc qr
  rw [scalar_affine_height, arch_factor pb]
  have cfac := congrArg (Polynomial.map (algebraMap ℚ ℂ)) fac
  have cf : Q.map (Int.castRingHom ℂ) = C (Q.leadingCoeff:ℂ) * (minpoly ℚ pb.gen).map
      (algebraMap ℚ ℂ) := by
    change (Q.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) =
      (C (Q.map (Int.castRingHom ℚ)).leadingCoeff * minpoly ℚ pb.gen).map (algebraMap ℚ ℂ) at cfac
    rw [Polynomial.map_map, comp ℂ, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.leadingCoeff_map_of_injective (Int.cast_injective (α := ℚ))] at cfac
    simpa only [Int.coe_castRingHom,map_intCast] using cfac
  rw [cf,mahlerMeasure_mul,mahlerMeasure_const,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (mahlerMeasure_nonneg _)
  simpa [Complex.norm_intCast,Int.natCast_natAbs] using up
end GammaMeasure
end
open GammaMeasure
theorem conversion : (let y := Real.Gamma (1 / 4)
  let x : ℂ := ↑(Real.sqrt (2*Real.pi) / y)
  ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (a : Fin 2 → F) (d : ℕ) (H : ℝ),
    Module.finrank ℚ F ≤ d → d ≤ 1000000000000 → 1000000 ≤ H →
    Height.logHeight (Option.elim' (1 : F) a) / (Module.finrank ℚ F : ℝ) ≤ H →
    Real.exp (-(65000455000*d*H)) ≤ max ‖(a 0 : ℂ) - x^3*y‖ ‖(a 1 : ℂ) - 2*x^4‖) → (∀ (p : ℤ) (q : ℕ), 0 < q →
    let h := Real.log (max |(p:ℝ)| (q:ℝ))
    1000000 ≤ h → Real.exp (-(2665019655000000000000001:ℝ)*h) < |(p:ℝ)/q - Real.Gamma (1/4)|) := by
  intro pair p q pos hgt high
  have sep : PeriodPairSeparation 1000000000000 true quarterXi (Real.Gamma (1/4)) 65000455000 := pair
  have h := separation_from_period_pair_all 1000000000000 true quarterXi (Real.Gamma (1/4))
    10000000000000 65000455000 (by norm_num) root_height_comparison sep
  apply concrete_conversion 1000000000000 65000455000 65001455000 4 10000000000000 _ _ _ _ _ true
    (by decide) (by norm_num) (by norm_num) high (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) quarter_inputs.1.1 quarter_inputs.1.2
    quarter_inputs.2.le (diazAt_all quarterXi) (h p q pos high)

theorem OMA.solution : OMA.R_Constant7b_c7b_upper_bound_R2.H4 := conversion
