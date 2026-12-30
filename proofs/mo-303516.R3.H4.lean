import OMAReductions.R_mo_303516_R3
/- 
SPDX-License-Identifier: Apache-2.0
Left to Solve (https://lefttosolve.com)
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
原 Lean 证明作者 @XZZXUX，低比值引理来自 @Topgrace（PR 273799）。
移位与筛法参考 @zhoubobby 和 @brennanmceachran 的讨论。
https://www.apache.org/licenses/LICENSE-2.0
本文件改编自 XZZXUX 的 SunProof（含 Topgrace 的低比值部分）和该项目移植的
Miyamoto-Renya/ABC-RESEARCH。原始证明、作者说明及许可证见
https://github.com/XZZXUX/open-math-agents/tree/760de54ac53da71765d6819c3d6e90b3cf158e86/research/mo-303516
此版本按素数范围提取依赖，以实对数与二进对数的共同逼近取代格基证书。
-/ 

/- FourierBasic -/
section
noncomputable section
namespace Sun303516.Analytic
open Finset Real
open scoped ComplexConjugate
def phase (t : ℝ) : ℂ := Complex.exp ((↑(2*π*t) : ℂ)*Complex.I)
def F (A : Finset ℕ) (t : ℝ) : ℂ := ∑ n ∈ A, (phase t)^n
theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem cast_sq (x : ℂ) : (↑(‖x‖^2) : ℂ) = x*conj x := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
theorem phase_conj (t : ℝ) : phase t * conj (phase t) = 1 := by
  rw [← cast_sq,norm_phase]; norm_num
theorem phase_zero : phase 0 = 1 := by simp [phase]
theorem phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
theorem phase_sub (s t : ℝ) : phase (s-t) = phase s * conj (phase t) := by
  calc
    _ = phase (s-t) * (phase t * conj (phase t)) := by rw [phase_conj,mul_one]
    _ = _ := by rw [← mul_assoc,← phase_add,sub_add_cancel]
theorem phase_nat (s : ℝ) (n : ℕ) : phase ((n:ℝ)*s) = phase s ^ n := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast; ring
theorem phase_natCast (n : ℕ) : phase n = 1 := by
  have h : phase 1 = 1 := by
    unfold phase
    rw [mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat,Complex.exp_two_pi_mul_I]
  simpa [h] using phase_nat 1 n
theorem phase_period (s : ℝ) (n : ℕ) : phase (s + n) = phase s := by
  rw [phase_add,phase_natCast,mul_one]
theorem phase_period_F (A : Finset ℕ) (s : ℝ) (n : ℕ) : F A (s + n) = F A s := by
  simp only [F,phase_period]
theorem phase_one_iff (s : ℝ) : phase s = 1 ↔ ∃ n : ℤ, s = n := by
  rw [phase,Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n,he⟩
    refine ⟨n,?_⟩
    have hπ : (2:ℂ)*π*Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    apply Complex.ofReal_injective
    rw [Complex.ofReal_intCast]
    exact mul_right_cancel₀ hπ ((by push_cast; ring : (s:ℂ)*(2*π*Complex.I) =
      (↑(2*π*s) : ℂ)*Complex.I).trans he)
  · rintro ⟨n,rfl⟩
    exact ⟨n,by push_cast; ring⟩
def geom (N : ℕ) (z : ℂ) := ∑ n ∈ range N, z^n
theorem norm_geom_one (N : ℕ) : ‖geom N 1‖ = (N:ℝ) := by simp [geom]
theorem norm_geom_neg (N : ℕ) (x y : ℝ) :
    ‖geom N (phase (x-y))‖ = ‖geom N (phase (y-x))‖ := by
  rw [← Complex.norm_conj (geom N (phase (y-x)))]
  unfold geom
  simp only [map_sum,map_pow,phase_sub,map_mul,starRingEnd_apply,star_star]
  simp only [← starRingEnd_apply, mul_comm (conj (phase y))]
theorem norm_geom_le (N : ℕ) (x : ℝ) (h : phase x ≠ 1) :
    ‖geom N (phase x)‖ ≤ 2 / ‖phase x-1‖ := by
  unfold geom
  rw [geom_sum_eq h,norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  exact (norm_sub_le _ _).trans (by rw [norm_pow,norm_phase,norm_one]; norm_num)
theorem chord_sq (t : ℝ) : ‖phase t-1‖ ^ 2 = 4 * sin (π*t)^2 := by
  rw [Complex.sq_norm,Complex.normSq_sub, Complex.normSq_eq_norm_sq,norm_phase,
      Complex.normSq_one, map_one,mul_one]
  have he : (phase t).re = cos (2*(π*t)) := by
    rw [phase,Complex.exp_mul_I,Complex.add_re,Complex.mul_I_re,Complex.cos_ofReal_re,
      Complex.sin_ofReal_im,mul_assoc]
    ring
  rw [he, cos_two_mul]
  linarith [sin_sq_add_cos_sq (π*t)]
theorem chord_lo (t : ℝ) (ht : 0 ≤ t) (hh : t ≤ 1/2) : 4*t ≤ ‖phase t-1‖ := by
  have hπ := Real.pi_pos
  have hs := Real.mul_le_sin (x:=π*t) (by positivity) (by nlinarith)
  have he : 2/π * (π*t) = 2*t := by field_simp
  rw [he] at hs
  nlinarith only [ht,hs,chord_sq t,norm_nonneg (phase t-1)]
theorem chord_pos (t : ℝ) (ht : 0 ≤ t) (he : t ≤ 1) :
    4 * min t (1-t) ≤ ‖phase t - 1‖ := by
  rcases le_total t (1-t) with h|h
  · rw [min_eq_left h]
    exact chord_lo t ht (by linarith)
  · rw [min_eq_right h]
    have hs : sin (π*(1-t)) = sin (π*t) := by rw [mul_sub,mul_one,sin_pi_sub]
    have hq := chord_sq (1-t)
    rw [hs,← chord_sq] at hq
    rw [← (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hq]
    exact chord_lo _ (by linarith) (by linarith)
theorem chord_abs (t : ℝ) (he : |t| ≤ 1) :
    4*min |t| (1-|t|) ≤ ‖phase t-1‖ := by
  have hq := chord_sq |t|
  have hs : sin (π*|t|)^2 = sin (π*t)^2 := by
    rcases le_or_gt 0 t with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h,mul_neg,Real.sin_neg,neg_sq]
  rw [hs,← chord_sq] at hq
  rw [← (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hq]
  exact chord_pos _ (abs_nonneg _) he
theorem complex_cauchy {ι : Type*} (s : Finset ι) (a b : ι → ℂ) :
    ‖∑ i ∈ s, a i * b i‖^2 ≤ (∑ i ∈ s, ‖a i‖^2) * (∑ i ∈ s, ‖b i‖^2) := by
  have hi := norm_sum_le s (fun i => a i * b i)
  simp only [norm_mul] at hi
  exact (pow_le_pow_left₀ (norm_nonneg _) hi 2).trans
    (sum_mul_sq_le_sq_mul_sq s (fun i => ‖a i‖) (fun i => ‖b i‖))
theorem complex_card {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    ‖∑ i ∈ s, a i‖^2 ≤ (s.card:ℝ) * ∑ i ∈ s, ‖a i‖^2 := by
  simpa using complex_cauchy s (fun _ => 1) a
end Sun303516.Analytic
end
end

/- Harmonic -/
section
noncomputable section
namespace Sun303516.Analytic
open Finset Real
def Primes (S : Finset ℕ) := ∀ p ∈ S, Nat.Prime p
def D (S : Finset ℕ) : ℝ := ∏ p ∈ S, (p:ℝ) / (p-1:ℝ)
def moment (S : Finset ℕ) : ℝ := ∑ p ∈ S, log p / (p-1:ℝ)
def smooth (S : Finset ℕ) (N : ℕ) :=
  (Icc 1 N).filter (fun n => n.primeFactors ⊆ S)
def W (S : Finset ℕ) (N : ℕ) (t : ℝ) := ∑ n ∈ smooth S N, (t-log n)/(n:ℝ)
variable {P S : Finset ℕ} {p q N M : ℕ} {t : ℝ}
theorem prime_one (hp : Nat.Prime p) : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
theorem Primes.sub (h : Primes S) (hs : P ⊆ S) : Primes P := fun p he => h p (hs he)
theorem D_pos (h : Primes S) : 0 < D S := by
  apply Finset.prod_pos
  intro p hp
  have := prime_one (h p hp)
  exact div_pos (by linarith) (by linarith)
theorem D_one (h : Primes S) : 1 ≤ D S := by
  apply Finset.one_le_prod
  intro p hp
  have := prime_one (h p hp)
  exact (one_le_div (by linarith : 0 < (p:ℝ)-1)).mpr (by linarith)
theorem D_mono (h : Primes S) (hs : P ⊆ S) : D P ≤ D S := by
  have hd := D_one (h.sub (sdiff_subset : S \ P ⊆ S))
  have hpos := D_pos (h.sub hs)
  have hh : D (S \ P) * D P = D S := Finset.prod_sdiff hs
  simpa only [one_mul,hh] using mul_le_mul_of_nonneg_right hd hpos.le
theorem moment_nonneg (h : Primes S) : 0 ≤ moment S := by
  apply Finset.sum_nonneg
  intro p hp
  have := prime_one (h p hp)
  exact div_nonneg (Real.log_nonneg this.le) (by linarith)
theorem mem_smooth {n : ℕ} : n ∈ smooth S N ↔ 1 ≤ n ∧ n ≤ N ∧ n.primeFactors ⊆ S := by
  simp [smooth, and_assoc]
theorem W_split (hp : Nat.Prime p) (hn : p ∉ S) (N : ℕ) (t : ℝ) :
    W (insert p S) N t = W S N t + W (insert p S) (N/p) (t-log p) / p := by
  have hd : ∀ n ∈ smooth (insert p S) N, (p ∉ n.primeFactors ↔ n.primeFactors ⊆ S) := by
    intro n h
    obtain ⟨_,_,hinc⟩ := mem_smooth.mp h
    exact ⟨fun h' q hq => (mem_insert.mp (hinc hq)).resolve_left (by
      rintro rfl; contradiction), fun h' h'' => hn (h' h'')⟩
  have hT : (smooth (insert p S) N).filter (fun n => ¬ p ∣ n) = smooth S N := by
    ext n
    rw [mem_filter]
    constructor
    · rintro ⟨hh,hp'⟩
      exact mem_smooth.mpr ⟨(mem_smooth.mp hh).1,(mem_smooth.mp hh).2.1,
        (hd n hh).mp (fun e => hp' (Nat.dvd_of_mem_primeFactors e))⟩
    · intro h
      obtain ⟨h1,h2,h3⟩ := mem_smooth.mp h
      exact ⟨mem_smooth.mpr ⟨h1,h2,fun a ha => mem_insert_of_mem (h3 ha)⟩,
        fun he => hn (h3 (Nat.mem_primeFactors.mpr ⟨hp,he,by omega⟩))⟩
  unfold W
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun n => p ∣ n), hT, add_comm]
  congr 1
  rw [Finset.sum_div]
  symm
  apply Finset.sum_bij (fun n _ => p*n)
  · intro n hn'
    obtain ⟨h1,h2,h3⟩ := mem_smooth.mp hn'
    refine mem_filter.mpr ⟨mem_smooth.mpr ⟨Nat.mul_pos hp.pos h1,
      by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).mp h2, ?_⟩,dvd_mul_right _ _⟩
    rw [Nat.primeFactors_mul hp.ne_zero (by omega), hp.primeFactors]
    exact union_subset (singleton_subset_iff.mpr (mem_insert_self ..)) h3
  · intro a _ b _ he
    exact Nat.eq_of_mul_eq_mul_left hp.pos he
  · intro b hb
    obtain ⟨hm,hb⟩ := mem_filter.mp hb
    obtain ⟨h1,h2,h3⟩ := mem_smooth.mp hm
    obtain ⟨a,rfl⟩ := hb
    have ha := Nat.pos_of_mul_pos_left h1
    refine ⟨a,mem_smooth.mpr ⟨ha,(Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [mul_comm]),?_⟩,rfl⟩
    rw [Nat.primeFactors_mul hp.ne_zero ha.ne'] at h3
    exact (union_subset_iff.mp h3).2
  · intro a ha
    have ha' := (mem_smooth.mp ha).1
    have hp' := hp.pos
    rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]
    ring
theorem W_zero (S : Finset ℕ) (t : ℝ) : W S 0 t = 0 := by simp [W,smooth]
theorem W_empty (hN : 0 < N) (t : ℝ) : W ∅ N t = t := by
  have h1 : smooth ∅ N = {1} := by
    ext n
    rw [mem_smooth, mem_singleton]
    constructor
    · rintro ⟨hn,_,h⟩
      by_contra ne
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd ne
      exact notMem_empty p (h (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩))
    · rintro rfl
      simp; omega
  simp [W,h1]
theorem W_lower (hp : Primes S) (hN : t ≤ log ((N:ℝ)+1)) :
    D S * (t - moment S) ≤ W S N t := by
  induction N using Nat.strong_induction_on generalizing S t with
  | h N ih =>
    by_cases he : N = 0
    · subst N
      simp at hN
      rw [W_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (D_pos hp).le (sub_nonpos.mpr (hN.trans (moment_nonneg hp)))
    induction S using Finset.induction_on with
    | empty => simp [W_empty (Nat.pos_of_ne_zero he), D, moment]
    | @insert p S hn ihS =>
      have pr := hp p (mem_insert_self ..)
      have h1 := pr.one_lt
      have hp1 := prime_one pr
      have hP := hp.sub (subset_insert p S)
      have hlt : N/p < N := Nat.div_lt_self (by omega) h1
      have hmul : N+1 ≤ (N/p+1)*p := by
        have h := Nat.mod_add_div N p
        have h' := Nat.mod_lt N pr.pos
        rw [add_mul,one_mul,mul_comm]
        omega
      have haux : t-log p ≤ log ((↑(N/p):ℝ)+1) := by
        have h' : (N:ℝ)+1 ≤ ((↑(N/p):ℝ)+1)*p := by exact_mod_cast hmul
        have l := hN.trans (log_le_log (by positivity) h')
        rw [log_mul (by positivity) (by linarith)] at l
        linarith
      have hstep := ih (N/p) hlt hp haux
      rw [W_split pr hn]
      apply le_trans _ (add_le_add (ihS hP) (div_le_div_of_nonneg_right hstep (by linarith)))
      unfold D moment
      rw [prod_insert hn,sum_insert hn]
      have hp0 : (p:ℝ) ≠ 0 := by linarith
      have hm : (p:ℝ) - 1 ≠ 0 := by linarith
      apply le_of_eq
      field_simp
      ring
theorem smooth_mono (h : M ≤ N) : smooth S M ⊆ smooth S N := by
  intro i hi
  obtain ⟨h1,h2,h3⟩ := mem_smooth.mp hi
  exact mem_smooth.mpr ⟨h1,h2.trans h,h3⟩
theorem W_mono (hN : log N ≤ t) (h : M ≤ N) {u : ℝ} (hu : u ≤ t) :
    W S M u ≤ W S N t := by
  apply le_trans (b := W S M t)
  · exact sum_le_sum fun n _ => div_le_div_of_nonneg_right (by linarith) (by positivity)
  · refine sum_le_sum_of_subset_of_nonneg (smooth_mono h) ?_
    intro i hi _
    obtain ⟨h1,h2,_⟩ := mem_smooth.mp hi
    have hl : log i ≤ log N := log_le_log (by positivity) (by exact_mod_cast h2)
    exact div_nonneg (by linarith) (by positivity)
theorem W_ratio_insert (hp : Nat.Prime p) (hn : p ∉ S) (ht : log N ≤ t) :
    W (insert p S) N t ≤ (p:ℝ) / (p-1:ℝ) * W S N t := by
  have hi := W_mono (S:=insert p S) ht (Nat.div_le_self N p)
    (sub_le_self t (log_nonneg (prime_one hp).le))
  have he := W_split hp hn N t
  have h1 := prime_one hp
  have hpos : 0 < (p:ℝ) := by linarith
  have he' : (p:ℝ)*(W (insert p S) N t - W S N t) = W (insert p S) (N/p) (t-log p) := by
    conv_lhs => rw [he,add_sub_cancel_left]
    field_simp
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < (p:ℝ)-1)]
  linarith
theorem W_ratio {P S : Finset ℕ} (h : Primes S) (hs : P ⊆ S) (ht : log N ≤ t) :
    W S N t * D P ≤ W P N t * D S := by
  by_cases he : S = P
  · subst S; exact le_rfl
  have hex : ∃ p ∈ S, p ∉ P := by
    by_contra! hle
    exact he (Finset.Subset.antisymm (fun p h' => hle p h') hs)
  obtain ⟨p,hp,hp'⟩ := hex
  have hh : P ⊆ S.erase p := by
    intro a ha
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,hs ha⟩
  have ih := W_ratio (h.sub (erase_subset p S)) hh ht
  suffices step : ∀ U : Finset ℕ, P ⊆ U → p ∉ U → Primes (insert p U) →
      W U N t * D P ≤ W P N t * D U →
      W (insert p U) N t * D P ≤ W P N t * D (insert p U) by
    simpa only [insert_erase hp] using step (S.erase p) hh (notMem_erase _ _)
      (by rwa [insert_erase hp]) ih
  intro S hPS hn h ih
  ·
    have hp := h p (mem_insert_self ..)
    have hh := h.sub (subset_insert p S)
    have h1 := prime_one hp
    have hp0 : 0 ≤ (p:ℝ)/(p-1:ℝ) := div_nonneg (by linarith) (by linarith)
    have hD : D (insert p S) = p/(p-1:ℝ) * D S := Finset.prod_insert hn
    apply le_trans (mul_le_mul_of_nonneg_right (W_ratio_insert hp hn ht)
      (D_pos (hh.sub hPS)).le)
    rw [mul_assoc, hD, mul_left_comm (W P N t)]
    exact mul_le_mul_of_nonneg_left ih hp0
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem hp
theorem smooth_all (h : N ≤ M) : smooth (Nat.primesLE M) N = Icc 1 N := by
  apply Finset.filter_true_of_mem
  intro n hn p hp
  obtain ⟨h1,h2⟩ := mem_Icc.mp hn
  exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd h1 (Nat.dvd_of_mem_primeFactors hp)).trans
    (h2.trans h),Nat.prime_of_mem_primeFactors hp⟩
theorem discrete_upper (N : ℕ) (t : ℝ) (hn : 0 < N) (ht : log N ≤ t) :
    ∑ n ∈ Icc 1 N, (t-log n)/(n:ℝ) ≤ t + t^2/2 - (t-log N)^2/2 := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases he : n = 0
    · subst n
      simp
    have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero he
    have hq : 0 < (↑(n+1:ℕ):ℝ) := by positivity
    have hlo : log n ≤ log (n+1:ℕ) := log_le_log hn' (by simp)
    have haux := ih (by omega) (hlo.trans ht)
    have hlog : 1 / (↑(n+1:ℕ):ℝ) ≤ log (n+1:ℕ) - log n := by
      rw [← log_div hq.ne' hn'.ne']
      apply le_trans _ (one_sub_inv_le_log_of_pos (div_pos hq hn'))
      rw [inv_div]
      push_cast
      field_simp
      linarith
    rw [sum_Icc_succ_top (by omega)]
    have hh := mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr ht)
    rw [← mul_div_assoc,mul_one] at hh
    nlinarith only [haux,hh,sq_nonneg (log (n+1:ℕ)-log n)]
theorem discrete_lower (N : ℕ) (t : ℝ) (ht : log N ≤ t) :
    t^2/2 - (t-log (N+1:ℕ))^2/2 ≤ ∑ n ∈ Icc 1 N, (t-log n)/(n:ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have ht' : log n ≤ t := by
      by_cases he : n = 0
      · subst n; simpa using ht
      · exact (log_le_log (by positivity : 0 < (n:ℝ)) (by simp : (n:ℝ) ≤ (↑(n+1:ℕ):ℝ))).trans ht
    have haux := ih ht'
    have hq : 0 < (↑(n+1:ℕ):ℝ) := by positivity
    have hr : 0 < (↑(n+1+1:ℕ):ℝ) := by positivity
    have hd : log (n+1+1:ℕ) - log (n+1:ℕ) ≤ 1 / (↑(n+1:ℕ):ℝ) := by
      rw [← log_div hr.ne' hq.ne']
      apply le_trans (log_le_sub_one_of_pos (div_pos hr hq)) _
      push_cast
      field_simp
      linarith
    rw [sum_Icc_succ_top (by omega)]
    have hh := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr ht)
    rw [← mul_div_assoc,mul_one] at hh
    nlinarith only [haux,hh,sq_nonneg (log (n+1+1:ℕ) - log (n+1:ℕ))]
theorem W_all_lower (h : N ≤ M) :
    (log N)^2/2 ≤ W (Nat.primesLE M) N (log N) := by
  rw [W,smooth_all h]
  by_cases he : N = 0
  · simp [he]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
  have hlog : log n ≤ log (n+1:ℕ) := by
    by_cases hz : n=0
    · simp [hz]
    exact log_le_log (by positivity) (by simp)
  have hh := discrete_lower n (log (n+1:ℕ)) hlog
  rw [sum_Icc_succ_top (by omega)]
  simpa using hh
end Sun303516.Analytic
end
end

/- Mertens -/
section
noncomputable section
namespace Sun303516.Analytic
open Finset Real
variable {S : Finset ℕ} {N p : ℕ}
theorem all_prime (N : ℕ) : Primes (Nat.primesLE N) :=
  fun _ hp => (Nat.mem_primesLE.mp hp).2
theorem D_moment (h : Primes S) : D S ≤ 2 * (moment S + 1) := by
  let t := 2 * (moment S + 1)
  have hm := moment_nonneg h
  have ht : 0 < t := by unfold t; linarith
  let n := ⌊exp t⌋₊
  have hn : 1 ≤ n := (Nat.le_floor_iff (exp_pos t).le).mpr (by
    rw [Nat.cast_one]; exact Real.one_le_exp_iff.mpr ht.le)
  have hl : log n ≤ t := (Real.log_le_iff_le_exp (by positivity : (0:ℝ) < n)).mpr
    (Nat.floor_le (exp_pos t).le)
  have hhi : t ≤ log ((n:ℝ)+1) := by
    rw [← Real.exp_le_exp, Real.exp_log (by positivity)]
    exact (Nat.lt_floor_add_one _).le
  have haux : W S n t ≤ ∑ i ∈ Icc 1 n, (t-log i)/(i:ℝ) := by
    refine sum_le_sum_of_subset_of_nonneg (filter_subset ..) ?_
    intro i hi _
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    have hlog : log i ≤ log n := log_le_log (by positivity) (by exact_mod_cast h2)
    exact div_nonneg (by linarith) (by positivity)
  have hfull := ((W_lower h hhi).trans haux).trans (discrete_upper n t hn hl)
  have hsq := sq_nonneg (t-log n)
  apply le_of_mul_le_mul_right _ (by linarith : 0 < moment S+2)
  dsimp only [t] at hfull hsq
  nlinarith only [hfull,hsq]
theorem factorial_floor {p N : ℕ} (hp : Nat.Prime p) :
    N/p ≤ N.factorial.factorization p := by
  have hd := Nat.factorial_dvd_factorial (Nat.mul_div_le N p)
  have hh := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr hd
  have hh' := hh p
  rw [Nat.factorization_factorial_mul hp] at hh'
  omega
theorem factorial_log (N : ℕ) :
    log N.factorial = ∑ p ∈ Nat.primesLE N, (N.factorial.factorization p : ℝ)*log p := by
  rw [Real.log_nat_eq_sum_factorization]
  refine Finsupp.sum_of_support_subset _ ?_ _ (by simp)
  rw [Nat.support_factorization]
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  exact Nat.mem_primesLE.mpr ⟨h.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp),h⟩
theorem prime_log_sum (hN : 0 < N) :
    ∑ p ∈ Nat.primesLE N, log p/(p:ℝ) ≤ log N + log 4 := by
  have hpos : (0:ℝ) < N := by positivity
  apply le_of_mul_le_mul_left _ hpos
  rw [mul_add, mul_sum]
  have hlog : log N.factorial ≤ N*log N := by
    have ht : (N.factorial:ℝ) ≤ (N:ℝ)^N := by exact_mod_cast Nat.factorial_le_pow N
    have hf := Nat.factorial_pos N
    simpa only [Real.log_pow] using log_le_log (by positivity) ht
  have hθ : (∑ p ∈ Nat.primesLE N, log p) ≤ N * log 4 := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log,mul_comm]
    exact Chebyshev.theta_le_log4_mul_x hpos.le
  apply le_trans _ (add_le_add hlog hθ)
  rw [factorial_log,← Finset.sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have hpr := (Nat.mem_primesLE.mp hp).2
  have hp1 := prime_one hpr
  have hp0 : 0 < (p:ℝ) := by linarith
  have hn : (N:ℝ) ≤ ((N.factorial.factorization p : ℝ)+1)*p := by
    have hf := factorial_floor (N:=N) hpr
    have := Nat.lt_div_mul_add (a:=N) hpr.pos
    exact_mod_cast (show N ≤ (N.factorial.factorization p+1)*p by
      rw [add_mul,one_mul]
      exact this.le.trans (Nat.add_le_add_right (Nat.mul_le_mul_right p hf) p))
  rw [← mul_div_assoc,div_le_iff₀ hp0]
  nlinarith only [mul_le_mul_of_nonneg_right hn (log_nonneg hp1.le)]
theorem log_root (x : ℝ) (hx : 0 < x) : log x ≤ (4/5) * √x := by
  have hr := sqrt_pos_of_pos hx
  have hz := Real.log_le_sub_one_of_pos (show 0 < √x/(5/2) by positivity)
  have hk : log (5/2) ≤ 1 := (log_le_iff_le_exp (by norm_num : (0:ℝ)<5/2)).mpr
    (by linarith [Real.exp_one_gt_d9])
  rw [log_div hr.ne' (by norm_num),Real.log_sqrt hx.le] at hz
  linarith
theorem log_tail_step {x : ℝ} (hx : 2 ≤ x) :
    log x / (x*(x-1)) ≤ 2 * (1/√(x-1)-1/√x) := by
  have h : 0 < x := by linarith
  have ht : 0 < x-1 := by linarith
  have hu := sqrt_pos_of_pos h
  have hv := sqrt_pos_of_pos ht
  have hsq := sq_sqrt h.le
  have hsq' := sq_sqrt ht.le
  have hr : √x ≤ (3/2) * √(x-1) := by nlinarith
  have hm : log x * (√x + √(x-1)) ≤ 2 * (√x*√(x-1)) := by
    have hl := mul_le_mul_of_nonneg_right (log_root x h) (add_pos hu hv).le
    nlinarith only [hl, mul_le_mul_of_nonneg_left hr hu.le]
  have he : √x - √(x-1) = 1/(√x+√(x-1)) := by
    rw [eq_div_iff (by positivity)]
    nlinarith
  rw [one_div,one_div,inv_sub_inv hv.ne' hu.ne',he]
  rw [show x*(x-1) = (√x * √(x-1))^2 by rw [mul_pow,hsq,hsq']]
  have ho := le_div_iff₀ (show 0 < √x + √(x-1) by positivity) |>.mpr hm
  apply le_trans (div_le_div_of_nonneg_right ho (by positivity))
  apply le_of_eq
  field_simp
theorem log_tail (hN : 1 ≤ N) :
    ∑ n ∈ Icc 2 N, log n / ((n:ℝ)*(n-1:ℝ)) ≤ 2*(1-1/√(N:ℝ)) := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases he : n = 0
    · simp [he]
    rw [sum_Icc_succ_top (by omega)]
    have hh := log_tail_step (x:=↑(n+1:ℕ)) (by exact_mod_cast (by omega : 2 ≤ n+1))
    rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hh ⊢
    linarith only [ih (by omega),hh]
theorem moment_all (hN : 0 < N) : moment (Nat.primesLE N) ≤ log N + 4 := by
  have ht : (∑ p ∈ Nat.primesLE N, log p / ((p:ℝ)*(p-1:ℝ))) ≤
      ∑ n ∈ Icc 2 N, log n / ((n:ℝ)*(n-1:ℝ)) := by
    refine sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro p hp
      obtain ⟨h,hp⟩ := Nat.mem_primesLE.mp hp
      exact mem_Icc.mpr ⟨hp.two_le,h⟩
    · intro n hn _
      have hn' : (2:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
      exact div_nonneg (log_nonneg (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have he : moment (Nat.primesLE N) = (∑ p ∈ Nat.primesLE N, log p/(p:ℝ)) +
      (∑ p ∈ Nat.primesLE N, log p / ((p:ℝ)*(p-1:ℝ))) := by
    rw [moment, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have h := prime_one (all_prime N p hp)
    have h1 : (p:ℝ) ≠ 0 := by linarith
    have h2 : (p:ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  have h4 : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num; linarith [Real.log_two_lt_d9]
  have hr : 0 ≤ 1 / √(N:ℝ) := by positivity
  rw [he]
  linarith only [ht,log_tail hN,prime_log_sum hN,h4,hr]
theorem product_all (hN : 0 < N) : D (Nat.primesLE N) ≤ 2*(log N + 5) := by
  linarith [D_moment (all_prime N), moment_all hN]
end Sun303516.Analytic
end
end

/- Weights -/
section
noncomputable section
namespace Sun303516.Analytic
open Finset Real
variable {N z : ℕ} {P S U Q : Finset ℕ}
theorem reciprocal_smooth (h : Primes S) (N : ℕ) :
    ∑ n ∈ smooth S N, 1/(n:ℝ) ≤ D S := by
  by_cases hn : N = 0
  · simpa [hn,smooth] using (D_pos h).le
  let a := ∑ n ∈ smooth S N, 1/(n:ℝ)
  let b := ∑ n ∈ smooth S N, log n/(n:ℝ)
  have hmain (t : ℝ) (ht : log N ≤ t) : t * (a - D S) ≤ b := by
    have hw := W_ratio (P:=∅) h (empty_subset S) ht
    rw [W_empty (Nat.pos_of_ne_zero hn), show D ∅ = 1 by simp [D],mul_one] at hw
    have hE : W S N t = t*a-b := by
      unfold W a b
      rw [mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro n _
      ring
    rw [hE] at hw
    linarith
  change a ≤ D S
  by_contra! he
  have he' := sub_pos.mpr he
  have hh := hmain (max (log N) ((b+1)/(a-D S))) (le_max_left ..)
  have ha := (div_le_iff₀ he').mp (le_max_right (log N) ((b+1)/(a-D S)))
  linarith
theorem log_harmonic (N : ℕ) : log (N+1:ℕ) ≤ ∑ n ∈ Icc 1 N, 1/(n:ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hq : 0 < (↑(n+1:ℕ):ℝ) := by positivity
    have hr : 0 < (↑(n+1+1:ℕ):ℝ) := by positivity
    have hd : log (n+1+1:ℕ) - log (n+1:ℕ) ≤ 1 / (↑(n+1:ℕ):ℝ) := by
      rw [← log_div hr.ne' hq.ne']
      apply le_trans (log_le_sub_one_of_pos (div_pos hr hq)) _
      push_cast
      field_simp
      linarith
    exact (sub_le_iff_le_add'.mp hd).trans (add_le_add_left ih _)
abbrev Pair := (_ : ℕ) × ℕ
def pairs (S : Finset ℕ) (z : ℕ) : Finset Pair :=
  (smooth S z).sigma (fun b => Icc 1 (z/b))
theorem mem_pairs {a : Pair} :
    a ∈ pairs S z ↔ 0 < a.1 ∧ 0 < a.2 ∧ a.2*a.1 ≤ z ∧ a.1.primeFactors ⊆ S := by
  rw [pairs,mem_sigma,mem_smooth,mem_Icc]
  constructor
  · rintro ⟨⟨h1,_,h3⟩,h2,h4⟩
    exact ⟨h1,h2,(Nat.le_div_iff_mul_le h1).mp h4,h3⟩
  · rintro ⟨h1,h2,h3,h4⟩
    exact ⟨⟨h1,(Nat.le_mul_of_pos_left _ h2).trans h3,h4⟩,h2,(Nat.le_div_iff_mul_le h1).mpr h3⟩
def pairWt (a : Pair) : ℝ := 1/(↑a.2*(a.1:ℝ))
theorem W_pairs (S : Finset ℕ) (z : ℕ) :
    W S z (log z) ≤ ∑ a ∈ pairs S z, pairWt a := by
  rw [W,pairs,sum_sigma]
  apply sum_le_sum
  intro b hb
  obtain ⟨h1,h2,_⟩ := mem_smooth.mp hb
  have hbp : (0:ℝ) < b := by positivity
  have hz : (0:ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  have hle : (z:ℝ) / b ≤ ↑(z/b+1:ℕ) := by
    rw [div_le_iff₀ hbp]
    exact_mod_cast (show z ≤ (z/b+1)*b by
      rw [add_mul,one_mul]
      exact (Nat.lt_div_mul_add (a:=z) h1).le)
  have hlog := (log_le_log (div_pos hz hbp) hle).trans (log_harmonic (z/b))
  rw [log_div hz.ne' hbp.ne'] at hlog
  apply le_trans (div_le_div_of_nonneg_right hlog hbp.le)
  rw [Finset.sum_div]
  exact le_of_eq (sum_congr rfl (fun i _ => by simp only [pairWt]; ring))
def base (U : Finset ℕ) := ∏ p ∈ U, p
def supports (z : ℕ) := (Nat.primesLE z).powerset.filter (fun U => base U ≤ z)
theorem Primes.base_pos (h : Primes U) : 0 < base U :=
  Finset.prod_pos fun p hp => (h p hp).pos
theorem support_iff : U ∈ supports z ↔ Primes U ∧ base U ≤ z := by
  rw [supports, mem_filter,mem_powerset]
  exact ⟨fun hh => ⟨(all_prime z).sub hh.1,hh.2⟩,fun ⟨h,hb⟩ =>
    ⟨fun p hp => Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_dvd h.base_pos (Finset.dvd_prod_of_mem (fun t => t) hp)).trans hb,h p hp⟩,hb⟩⟩
def radPair (a : Pair) := (a.2*a.1).primeFactors
theorem pair_support (S : Finset ℕ) (z : ℕ) : ∀ a ∈ pairs S z, radPair a ∈ supports z := by
  intro a ha
  obtain ⟨h1,h2,h3,_⟩ := mem_pairs.mp ha
  rw [support_iff]
  exact ⟨fun _ hp => Nat.prime_of_mem_primeFactors hp,
    (Nat.le_of_dvd (Nat.mul_pos h2 h1) (Nat.prod_primeFactors_dvd _)).trans h3⟩
theorem pair_subsupport (S U : Finset ℕ) (z : ℕ) :
    ∀ a ∈ (pairs S z).filter (fun a => radPair a = U), a.1.primeFactors ∈ (U ∩ S).powerset := by
  intro a ha
  obtain ⟨ha,h⟩ := mem_filter.mp ha
  obtain ⟨h1,h2,_,h3⟩ := mem_pairs.mp ha
  rw [mem_powerset,subset_inter_iff,← h,radPair,Nat.primeFactors_mul h2.ne' h1.ne']
  exact ⟨subset_union_right, h3⟩
def liftPair (U Q : Finset ℕ) (a : Pair) : ℕ × ℕ :=
  (a.2/base (U \ Q), a.1/base Q)
def depairs (S U Q : Finset ℕ) (z : ℕ) :=
  ((pairs S z).filter (fun a => radPair a = U)).filter (fun a => a.1.primeFactors = Q)
theorem quotient_smooth {a b : ℕ} (ha : 0 < a) (hz : a ≤ z) (hd : b ∣ a)
    (hs : a.primeFactors ⊆ S) : a/b ∈ smooth S z := by
  have hb := Nat.pos_of_dvd_of_pos hd ha
  exact mem_smooth.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha hd) hb,(Nat.div_le_self _ _).trans hz,
    (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) ha.ne').trans hs⟩
theorem liftPair_spec {a : Pair} (ha : a ∈ depairs S U Q z) :
    liftPair U Q a ∈ smooth U z ×ˢ smooth Q z ∧
    base (U \ Q)*(liftPair U Q a).1 = a.2 ∧ base Q*(liftPair U Q a).2 = a.1 := by
  obtain ⟨ha,hq⟩ := mem_filter.mp ha
  obtain ⟨ha,hu⟩ := mem_filter.mp ha
  obtain ⟨h1,h2,h3,_⟩ := mem_pairs.mp ha
  subst U Q
  rw [radPair,Nat.primeFactors_mul h2.ne' h1.ne']
  have hsub : (a.2.primeFactors ∪ a.1.primeFactors) \ a.1.primeFactors ⊆ a.2.primeFactors := by
    intro t ht
    exact (mem_union.mp (mem_sdiff.mp ht).1).resolve_right (mem_sdiff.mp ht).2
  have hd := (Finset.prod_dvd_prod_of_subset _ _ (fun i => i) hsub).trans
    (Nat.prod_primeFactors_dvd a.2)
  have he := Nat.prod_primeFactors_dvd a.1
  exact ⟨mem_product.mpr ⟨quotient_smooth h2 ((Nat.le_mul_of_pos_right _ h1).trans h3) hd
    subset_union_left, quotient_smooth h1 ((Nat.le_mul_of_pos_left _ h2).trans h3) he (Subset.refl _)⟩,
    Nat.mul_div_cancel' hd,Nat.mul_div_cancel' he⟩
theorem group_bound (h : Primes U) (hq : Q ⊆ U) (S : Finset ℕ) (z : ℕ) :
    (∑ a ∈ depairs S U Q z, pairWt a) ≤ D U * D Q / (base U:ℝ) := by
  let f : ℕ × ℕ → ℝ := fun v => (1/(v.1:ℝ)) * (1/(v.2:ℝ)) / (base U:ℝ)
  have hv : Set.InjOn (liftPair U Q) (depairs S U Q z) := by
    intro a ha b hb he
    obtain ⟨_,ha1,ha2⟩ := liftPair_spec ha
    obtain ⟨_,hb1,hb2⟩ := liftPair_spec hb
    rw [he] at ha1 ha2
    exact Sigma.ext (ha2.symm.trans hb2) (heq_of_eq (ha1.symm.trans hb1))
  have hw (a : Pair) (ha : a ∈ depairs S U Q z) : pairWt a = f (liftPair U Q a) := by
    obtain ⟨_,ha1,ha2⟩ := liftPair_spec ha
    have he : a.2*a.1 = (liftPair U Q a).1 * (liftPair U Q a).2 * base U := by
      calc
        _ = (base (U \ Q)*(liftPair U Q a).1) * (base Q*(liftPair U Q a).2) :=
          congrArg₂ Nat.mul ha1.symm ha2.symm
        _ = _ := by rw [mul_mul_mul_comm,show base (U \ Q) * base Q = base U from prod_sdiff hq,mul_comm]
    rw [pairWt,← Nat.cast_mul,he]
    dsimp only [f]
    push_cast
    ring
  have hsub : (depairs S U Q z).image (liftPair U Q) ⊆ smooth U z ×ˢ smooth Q z := by
    intro x h'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h'
    exact (liftPair_spec ha).1
  calc
    _ = ∑ v ∈ (depairs S U Q z).image (liftPair U Q), f v := by
      rw [sum_image hv]; exact sum_congr rfl hw
    _ ≤ ∑ v ∈ smooth U z ×ˢ smooth Q z, f v := by
      exact sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by dsimp only [f]; positivity)
    _ = (∑ i ∈ smooth U z, 1/(i:ℝ)) * (∑ i ∈ smooth Q z, 1/(i:ℝ)) / (base U:ℝ) := by
      rw [sum_product,sum_mul,sum_div]
      exact sum_congr rfl fun i _ => by rw [mul_sum,sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul (reciprocal_smooth h z)
        (reciprocal_smooth (h.sub hq) z) (sum_nonneg fun _ _ => by positivity) (D_pos h).le)
        (by positivity)
def factor (S : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ S then 2/((p:ℝ)-2) else 1/((p:ℝ)-1)
def weight (S U : Finset ℕ) := ∏ p ∈ U, factor S p
def G (S : Finset ℕ) (z : ℕ) := ∑ U ∈ supports z, weight S U
theorem factor_pos (h : 2 ∉ S) {p : ℕ} (hp : Nat.Prime p) : 0 < factor S p := by
  unfold factor
  split
  next he =>
    have hgt : (2:ℝ) < p := by
      have := hp.two_le
      exact_mod_cast (show 2 < p from lt_of_le_of_ne this (fun e => h (e.symm ▸ he)))
    exact div_pos (by norm_num) (by linarith)
  next =>
    have := prime_one hp
    exact div_pos (by norm_num) (by linarith)
theorem weight_bound (h : Primes U) (h2 : 2 ∉ S) :
    ∑ Q ∈ (U ∩ S).powerset, D U * D Q / (base U:ℝ) ≤ weight S U := by
  have hsum : (∑ Q ∈ (U ∩ S).powerset, D Q) = ∏ p ∈ U,
        (if p ∈ S then 1+(p:ℝ)/(p-1:ℝ) else 1) := by
    rw [← Finset.prod_filter,show U.filter (· ∈ S) = U ∩ S by ext; simp,Finset.prod_one_add]
    rfl
  rw [← sum_div,← mul_sum,hsum,weight,D,base,Nat.cast_prod,← Finset.prod_mul_distrib,
    ← Finset.prod_div_distrib]
  have hn (p : ℕ) (hp : p ∈ U) : 0 < (p:ℝ)-1 := sub_pos.mpr (prime_one (h p hp))
  apply prod_le_prod
  · intro p hp
    have := hn p hp
    split <;> positivity
  · intro p hp
    have hlo := prime_one (h p hp)
    have hpos : (0:ℝ) < p := by linarith
    have h1 := hn p hp
    unfold factor
    split
    next hs =>
      have hn' : p ≠ 2 := fun he => h2 (he ▸ hs)
      have hg : (2:ℝ) < p := by
        have := (h p hp).two_le
        exact_mod_cast (show 2 < p by omega)
      have h3 : 0 < (p:ℝ)-2 := by linarith
      field_simp
      nlinarith
    · field_simp
      exact le_rfl
theorem W_le_G (h2 : 2 ∉ S) (z : ℕ) : W S z (log z) ≤ G S z := by
  apply le_trans (W_pairs S z)
  rw [G,← sum_fiberwise_of_maps_to (g:=radPair) (pair_support S z)]
  apply sum_le_sum
  intro U hU
  have h := (support_iff.mp hU).1
  rw [← sum_fiberwise_of_maps_to (g:=fun a : Pair => a.1.primeFactors) (pair_subsupport S U z)]
  apply le_trans _ (weight_bound h h2)
  apply sum_le_sum
  intro Q hQ
  exact group_bound h ((mem_powerset.mp hQ).trans inter_subset_left) S z
theorem G_lower (hs : S ⊆ Nat.primesLE N) (h2 : 2 ∉ S) (hz : z ≤ N) (hN : 0 < N) :
    (log z)^2 * D S ≤ 4 * (log N + 5) * G S z := by
  have hp := all_prime N
  have hD := D_pos (hp.sub hs)
  have hD' := D_pos hp
  have h0 := W_all_lower hz
  have h1 := W_ratio (N:=z) hp hs le_rfl
  have hw := W_le_G h2 z
  have h' := (mul_le_mul_of_nonneg_right h0 hD.le).trans (h1.trans
    (mul_le_mul_of_nonneg_right hw hD'.le))
  have hg : 0 ≤ G S z := nonneg_of_mul_nonneg_left
    (le_trans (by positivity) h') hD'
  linarith only [h',mul_le_mul_of_nonneg_left (product_all hN) hg]
end Sun303516.Analytic
end
end

/- LocalSieve -/
section
noncomputable section
namespace Sun303516.Analytic
open Finset Real
open scoped ComplexConjugate
variable {A S : Finset ℕ} {p n : ℕ}
def unitsPrime (p : ℕ) := (range p).erase 0
theorem frac_mod (n p : ℕ) (hp : 0 < p) :
    (n:ℝ)/p = (↑(n%p):ℝ)/p + (↑(n/p):ℝ) := by
  have hh : (n:ℝ) = ↑(n%p) + p * (↑(n/p):ℝ) := by exact_mod_cast (Nat.mod_add_div n p).symm
  have hp' : 0 < (p:ℝ) := by positivity
  field_simp
  linarith
theorem phase_frac_ne (hp : 0 < p) (h : ¬ p ∣ n) : phase ((n:ℝ)/p) ≠ 1 := by
  rw [frac_mod n p hp,phase_period,ne_eq,phase_one_iff]
  have hm : 0 < n%p := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero h)
  have hp' : 0 < (p:ℝ) := by positivity
  rintro ⟨u,he⟩
  have he1 : (0:ℝ) < u := by rw [← he]; positivity
  have he2 : (u:ℝ) < 1 := by
    rw [← he,div_lt_one hp']; exact_mod_cast Nat.mod_lt n hp
  have : (0:ℤ) < u := by exact_mod_cast he1
  have : u < (1:ℤ) := by exact_mod_cast he2
  omega
theorem frac_zero (hp : 0 < p) (h : ¬ p ∣ n) :
    ∑ b ∈ range p, phase ((n:ℝ)*b/p) = 0 := by
  have hp' : 0 < (p:ℝ) := by positivity
  have he (b : ℕ) : phase ((n:ℝ)*b/p) = phase ((n:ℝ)/p)^b := by
    rw [← phase_nat]; congr 1; ring
  simp_rw [he]
  rw [geom_sum_eq (phase_frac_ne hp h),← phase_nat, mul_div_cancel₀ _ hp'.ne',
    phase_natCast,sub_self,zero_div]
theorem F_avoid (t : ℝ) (hp : 0 < p) (r : ℕ)
    (ha : ∀ n ∈ A, r ≤ n ∧ ¬ p ∣ n-r) :
    ∑ b ∈ range p, F A (t+(b:ℝ)/p) * conj (phase ((r:ℝ)*b/p)) = 0 := by
  simp only [F,sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun n hn => ?_
  obtain ⟨hne,hnd⟩ := ha n hn
  have he (b : ℕ) :
      phase (t+(b:ℝ)/p)^n * conj (phase ((r:ℝ)*b/p)) =
      phase t ^n * phase ((↑(n-r):ℝ)*b/p) := by
    rw [← phase_nat,← phase_sub,← phase_nat,← phase_add,Nat.cast_sub hne]
    congr 1
    ring
  simp_rw [he]
  rw [← mul_sum,frac_zero hp hnd,mul_zero]
theorem F_avoid_zero (t : ℝ) (hp : 0 < p) (ha : ∀ n ∈ A, ¬ p ∣ n) :
    (∑ b ∈ unitsPrime p, F A (t+(b:ℝ)/p)) = - F A t := by
  have he := F_avoid (A:=A) t hp 0 (fun n hn => ⟨Nat.zero_le _,by simpa using ha n hn⟩)
  rw [← sum_erase_add _ _ (mem_range.mpr hp)] at he
  simp only [Nat.cast_zero,zero_mul,zero_div,phase_zero,map_one,mul_one,add_zero] at he
  exact eq_neg_of_add_eq_zero_left he
theorem F_avoid_one (t : ℝ) (hp : 0 < p) (ha : ∀ n ∈ A, 1 ≤ n ∧ ¬ p ∣ n-1) :
    (∑ b ∈ unitsPrime p, F A (t+(b:ℝ)/p) * conj (phase ((b:ℝ)/p))) = - F A t := by
  have he := F_avoid t hp 1 ha
  rw [← sum_erase_add _ _ (mem_range.mpr hp)] at he
  simp only [Nat.cast_one,one_mul,Nat.cast_zero,zero_div,phase_zero,map_one,mul_one,add_zero] at he
  exact eq_neg_of_add_eq_zero_left he
theorem mass (hp : Nat.Prime p) :
    (∑ b ∈ unitsPrime p, ‖1+conj (phase ((b:ℝ)/p))‖^2) = 2*((p:ℝ)-2) := by
  have he := frac_zero hp.pos (show ¬ p ∣ 1 from hp.not_dvd_one)
  simp only [Nat.cast_one,one_mul] at he
  have hre := congrArg Complex.re he
  rw [Complex.re_sum,Complex.zero_re] at hre
  have ha (b : ℕ) : ‖1+conj (phase ((b:ℝ)/p))‖^2 = 2+2*(phase ((b:ℝ)/p)).re := by
    rw [Complex.sq_norm,Complex.normSq_add,Complex.normSq_one,
      Complex.normSq_eq_norm_sq,Complex.norm_conj,norm_phase,one_mul]
    simp only [starRingEnd_apply,star_star]
    ring
  have hb : (∑ b ∈ range p, ‖1+conj (phase ((b:ℝ)/p))‖^2) = 2*(p:ℝ) := by
    simp_rw [ha]
    rw [sum_add_distrib,← mul_sum,hre,sum_const,card_range,nsmul_eq_mul]
    ring
  rw [← sum_erase_add _ _ (mem_range.mpr hp.pos),ha] at hb
  simp only [Nat.cast_zero,zero_div,phase_zero,Complex.one_re] at hb
  unfold unitsPrime
  linarith
theorem local_sieve (t : ℝ) (hp : Nat.Prime p) (h2 : 2 ∉ S)
    (ha : ∀ n ∈ A, ¬ p ∣ n)
    (hb : p ∈ S → ∀ n ∈ A, 1 ≤ n ∧ ¬ p ∣ n-1) :
    factor S p * ‖F A t‖^2 ≤ ∑ b ∈ unitsPrime p, ‖F A (t+(b:ℝ)/p)‖^2 := by
  have hz := F_avoid_zero t hp.pos ha
  rw [factor]
  split_ifs with hs
  · have hp2 : (2:ℝ) < p := by
      exact_mod_cast (lt_of_le_of_ne hp.two_le (by rintro rfl; contradiction))
    have h := complex_cauchy (unitsPrime p) (fun b => F A (t+(b:ℝ)/p))
      (fun b => 1+conj (phase ((b:ℝ)/p)))
    simp only [mass hp,mul_add,mul_one,sum_add_distrib,hz,F_avoid_one t hp.pos (hb hs)] at h
    rw [← neg_add,← two_mul,norm_neg,norm_mul,Complex.norm_ofNat] at h
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
    linarith
  · have h := complex_card (unitsPrime p) (fun b => F A (t+(b:ℝ)/p))
    rw [hz,norm_neg,unitsPrime,card_erase_of_mem (mem_range.mpr hp.pos),card_range,
      Nat.cast_sub hp.one_le,Nat.cast_one] at h
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (sub_pos.mpr (prime_one hp)),mul_comm]
    exact h
end Sun303516.Analytic
end
end

/- GlobalSieve -/
section
noncomputable section
namespace Sun303516.Analytic
open Finset Real
variable {A S U : Finset ℕ} {p d z a b : ℕ}
def reduced (d : ℕ) := (range d).filter (fun a => a.Coprime d)
theorem reduced_iff : a ∈ reduced d ↔ a < d ∧ a.Coprime d := by
  simp [reduced]
theorem reduced_one : reduced 1 = {0} := by
  ext a
  simp [reduced_iff]
def liftFrac (p d : ℕ) (u : ℕ × ℕ) := (u.1*p + u.2*d)%(p*d)
theorem units_iff : b ∈ unitsPrime p ↔ b ≠ 0 ∧ b < p := by
  simp [unitsPrime]
theorem liftFrac_mem (hp : Nat.Prime p) (hd : 0 < d) (hpd : p.Coprime d)
    {u : ℕ × ℕ} (hu : u ∈ reduced d ×ˢ unitsPrime p) :
    liftFrac p d u ∈ reduced (p*d) := by
  obtain ⟨ha,hb⟩ := mem_product.mp hu
  obtain ⟨ha,hca⟩ := reduced_iff.mp ha
  obtain ⟨hb0,hb⟩ := units_iff.mp hb
  have hcb : u.2.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hb0) hb)).symm
  have h : (u.1*p+u.2*d).Coprime (p*d) := by
    rw [Nat.coprime_mul_iff_right]
    constructor
    · rw [add_comm,Nat.coprime_add_mul_right_left,Nat.coprime_mul_iff_left]
      exact ⟨hcb,hpd.symm⟩
    · rw [Nat.coprime_add_mul_right_left,Nat.coprime_mul_iff_left]
      exact ⟨hca,hpd⟩
  rw [← Nat.mod_add_div (u.1*p+u.2*d) (p*d),Nat.coprime_add_mul_left_left] at h
  exact reduced_iff.mpr ⟨Nat.mod_lt _ (Nat.mul_pos hp.pos hd),h⟩
theorem liftFrac_inj (hpd : p.Coprime d) :
    Set.InjOn (liftFrac p d) ↑(reduced d ×ˢ unitsPrime p) := by
  intro u hu v hv he
  have heq : u.1*p + u.2*d ≡ v.1*p + v.2*d [MOD p*d] := he
  have hd := heq.of_dvd (dvd_mul_left d p)
  have hp := heq.of_dvd (dvd_mul_right p d)
  simp only [Nat.ModEq,Nat.add_mul_mod_self_right] at hd
  rw [add_comm (u.1*p),add_comm (v.1*p)] at hp
  simp only [Nat.ModEq,Nat.add_mul_mod_self_right] at hp
  obtain ⟨ha,hb⟩ := mem_product.mp hu
  obtain ⟨hc,hf⟩ := mem_product.mp hv
  exact Prod.ext
    ((Nat.ModEq.cancel_right_of_coprime (a:=u.1) (b:=v.1) hpd.symm hd).eq_of_lt_of_lt
      (reduced_iff.mp ha).1 (reduced_iff.mp hc).1)
    ((Nat.ModEq.cancel_right_of_coprime (a:=u.2) (b:=v.2) hpd hp).eq_of_lt_of_lt
      (units_iff.mp hb).2 (units_iff.mp hf).2)
theorem liftFrac_F (hp : 0 < p) (hd : 0 < d) (A : Finset ℕ) (u : ℕ × ℕ) :
    F A ((u.1:ℝ)/d+(u.2:ℝ)/p) = F A ((↑(liftFrac p d u):ℝ)/(↑(p*d):ℝ)) := by
  have he : (u.1:ℝ)/d+(u.2:ℝ)/p = (↑(u.1*p+u.2*d):ℝ)/(↑(p*d):ℝ) := by
    push_cast; field_simp
  rw [he,frac_mod _ _ (Nat.mul_pos hp hd),phase_period_F]
  rfl
def misses (A S : Finset ℕ) (p : ℕ) :=
  (∀ n ∈ A, ¬ p ∣ n) ∧ (p ∈ S → ∀ n ∈ A, 1 ≤ n ∧ ¬ p ∣ n-1)
theorem local_step (hp : Nat.Prime p) (hd : 0 < d) (hpd : p.Coprime d)
    (h2 : 2 ∉ S) (h : misses A S p) :
    factor S p * (∑ a ∈ reduced d, ‖F A ((a:ℝ)/d)‖^2) ≤
    ∑ a ∈ reduced (p*d), ‖F A ((a:ℝ)/(↑(p*d):ℝ))‖^2 := by
  have hsub : ((reduced d ×ˢ unitsPrime p).image (liftFrac p d)) ⊆ reduced (p*d) :=
    image_subset_iff.mpr fun _ hu => liftFrac_mem hp hd hpd hu
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _)
  rw [sum_image (liftFrac_inj hpd),mul_sum,sum_product]
  refine sum_le_sum fun a ha => ?_
  exact (local_sieve ((a:ℝ)/d) hp h2 h.1 h.2).trans (sum_le_sum fun b hb => by
    rw [← liftFrac_F hp.pos hd])
theorem many_steps (h : Primes U) (h2 : 2 ∉ S) (hm : ∀ p ∈ U, misses A S p) :
    weight S U * (A.card:ℝ)^2 ≤ ∑ a ∈ reduced (base U), ‖F A ((a:ℝ)/(base U:ℝ))‖^2 := by
  induction U using Finset.induction_on with
  | empty =>
    simp [weight,base,reduced_one,F,phase_zero]
  | @insert p U he ih =>
    have hp := h p (mem_insert_self p U)
    have hu : Primes U := h.sub (subset_insert _ _)
    have hpd : p.Coprime (base U) := Nat.coprime_prod_right_iff.mpr (fun q hq =>
      (Nat.coprime_primes hp (hu q hq)).mpr (by rintro rfl; contradiction))
    have hs := ih hu (fun q hq => hm q (mem_insert_of_mem hq))
    rw [show weight S (insert p U) = factor S p * weight S U by rw [weight,prod_insert he,weight],
        show base (insert p U) = p * base U by rw [base,prod_insert he,base],mul_assoc]
    exact (mul_le_mul_of_nonneg_left hs (factor_pos h2 hp).le).trans
      (local_step hp hu.base_pos hpd h2 (hm p (mem_insert_self p U)))
abbrev Index := (_ : Finset ℕ) × ℕ
def indices (z : ℕ) : Finset Index := (supports z).sigma fun U => reduced (base U)
def freq (i : Index) : ℝ := (i.2:ℝ) / (base i.1:ℝ)
theorem index_iff {i : Index} :
    i ∈ indices z ↔ (Primes i.1 ∧ base i.1 ≤ z) ∧ i.2 < base i.1 ∧ i.2.Coprime (base i.1) := by
  rw [indices,mem_sigma,support_iff,reduced_iff]
theorem sieve_lower (h2 : 2 ∉ S) (hm : ∀ p ∈ Nat.primesLE z, misses A S p) :
    G S z * (A.card:ℝ)^2 ≤ ∑ i ∈ indices z, ‖F A (freq i)‖^2 := by
  rw [G,sum_mul,indices,sum_sigma]
  refine sum_le_sum fun U hu => many_steps (support_iff.mp hu).1 h2 ?_
  exact fun p hp => hm p (mem_powerset.mp (mem_filter.mp hu).1 hp)
end Sun303516.Analytic
end
end

/- Spacing -/
section
noncomputable section
namespace Sun303516.Analytic
open Finset Real
theorem recip_sq_sum (N : ℕ) :
    (∑ i ∈ Icc 1 N, 1/(i:ℝ)^2) ≤ 2-2/((N:ℝ)+1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega),Nat.cast_succ]
    have h := Nat.cast_nonneg (α:=ℝ) n
    have hl : 1/((n:ℝ)+1)^2 ≤ 2/((n:ℝ)+1) - 2/(n+1+1:ℝ) := by
      field_simp
      nlinarith
    linarith
variable {ι : Type*} [DecidableEq ι] {I : Finset ι} {L : ℕ}
theorem spacing_sum (hL : 0 < L) (y : ι → ℝ)
    (lo : ∀ i ∈ I, 1 ≤ (L:ℝ) * y i)
    (hi : ∀ i ∈ I, y i ≤ 1)
    (dist : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 1 ≤ (L:ℝ) * |y i - y j|) :
    (∑ i ∈ I, 1 / (y i)^2) ≤ 2*(L:ℝ)^2 := by
  let f (i : ι) := ⌊(L:ℝ)*y i⌋₊
  have hpos : (0:ℝ) < L := by positivity
  have yl (i : ι) (h : i ∈ I) : 0 ≤ (L:ℝ)*y i := le_trans zero_le_one (lo i h)
  have hinj : Set.InjOn f I := by
    intro i hi j hj heq
    by_contra hne
    have hge := dist i hi j hj hne
    rw [← abs_of_pos hpos,← abs_mul,mul_sub] at hge
    have ha : (f i:ℝ) ≤ (L:ℝ) * y i := Nat.floor_le (yl i hi)
    have hb : (L:ℝ) * y i < (f i:ℝ) + 1 := Nat.lt_floor_add_one _
    have hc : (f j:ℝ) ≤ (L:ℝ) * y j := Nat.floor_le (yl j hj)
    have hd : (L:ℝ) * y j < (f j:ℝ) + 1 := Nat.lt_floor_add_one _
    rw [heq] at ha hb
    exact (not_lt_of_ge hge) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hsub : I.image f ⊆ Icc 1 L := by
    intro a ha
    obtain ⟨i,h,rfl⟩ := mem_image.mp ha
    have hlo : (1:ℝ) ≤ (L:ℝ)*y i := lo i h
    have hu : (f i:ℝ) ≤ (L:ℝ) := (Nat.floor_le (yl i h)).trans
      (by simpa using mul_le_mul_of_nonneg_left (hi i h) hpos.le)
    exact mem_Icc.mpr ⟨(Nat.le_floor_iff (yl i h)).mpr (by simpa using hlo),by exact_mod_cast hu⟩
  calc
    _ ≤ (L:ℝ)^2 * ∑ i ∈ I, 1/(f i:ℝ)^2 := by
      rw [mul_sum]
      apply sum_le_sum
      intro i h
      have hlo := (mem_Icc.mp (hsub (mem_image_of_mem f h))).1
      have hfi : 0 < (f i:ℝ) := by positivity
      have ht : (f i:ℝ) ≤ L*y i := Nat.floor_le (yl i h)
      have hy : 0 < y i := pos_of_mul_pos_right (hfi.trans_le ht) hpos.le
      have hh := pow_le_pow_left₀ hfi.le ht 2
      rw [mul_pow] at hh
      rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact hh
    _ = (L:ℝ)^2 * ∑ n ∈ I.image f, 1/(n:ℝ)^2 := by rw [sum_image hinj]
    _ ≤ (L:ℝ)^2 * 2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
      exact (recip_sq_sum L).trans (sub_le_self _ (by positivity))
    _ = _ := mul_comm _ _
theorem spacing_both (hL : 0 < L) (x : ι → ℝ) (c : ℝ)
    (lo : ∀ i ∈ I, 1 ≤ (L:ℝ) * |x i-c|)
    (hi : ∀ i ∈ I, |x i-c| ≤ 1)
    (dist : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 1 ≤ (L:ℝ) * |x i-x j|) :
    (∑ i ∈ I, 1/|x i-c|^2) ≤ 4*(L:ℝ)^2 := by
  rw [← sum_filter_add_sum_filter_not _ (fun i => c ≤ x i)]
  rw [show 4*(L:ℝ)^2 = 2*(L:ℝ)^2 + 2*(L:ℝ)^2 by ring]
  refine add_le_add (spacing_sum hL (fun i => |x i-c|) (fun i h => lo i (mem_filter.mp h).1)
      (fun i h => hi i (mem_filter.mp h).1) ?_)
    (spacing_sum hL (fun i => |x i-c|) (fun i h => lo i (mem_filter.mp h).1)
      (fun i h => hi i (mem_filter.mp h).1) ?_)
  · intro i hi j hj hne
    obtain ⟨hi,h1⟩ := mem_filter.mp hi
    obtain ⟨hj,h2⟩ := mem_filter.mp hj
    rw [abs_of_nonneg (sub_nonneg.mpr h1),abs_of_nonneg (sub_nonneg.mpr h2),sub_sub_sub_cancel_right]
    exact dist i hi j hj hne
  · intro i hi j hj hne
    obtain ⟨hi,h1⟩ := mem_filter.mp hi
    obtain ⟨hj,h2⟩ := mem_filter.mp hj
    rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h1)),abs_of_neg (sub_neg.mpr (lt_of_not_ge h2)),
      neg_sub_neg,sub_sub_sub_cancel_right]
    exact dist j hj i hi hne.symm
end Sun303516.Analytic
end
end

/- SieveRow -/
section
noncomputable section
namespace Sun303516.Analytic
open Finset Real
open scoped ComplexConjugate
variable {ι : Type*} [DecidableEq ι] {I : Finset ι} {z : ℕ} {x : ι → ℝ}
structure Spaced (I : Finset ι) (x : ι → ℝ) (z : ℕ) : Prop where
  zpos : 0 < z
  card_le : I.card ≤ z^2
  lo : ∀ i ∈ I, 0 ≤ x i
  hi : ∀ i ∈ I, x i ≤ 1 - 1/(z:ℝ)
  sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 1 ≤ ((z^2:ℕ):ℝ) * |x i - x j|
def kernelAbs (M H : ℕ) (s t : ℝ) :=
  ‖geom M (phase (s-t))‖ * ‖geom H (phase (t-s))‖
theorem kernelAbs_symm (M H : ℕ) (s t : ℝ) : kernelAbs M H s t = kernelAbs M H t s := by
  rw [kernelAbs,kernelAbs,norm_geom_neg M s t,norm_geom_neg H t s]
theorem kernelAbs_diag (M H : ℕ) (s : ℝ) :
    kernelAbs M H s s = (M:ℝ)*H := by simp [kernelAbs, phase_zero,norm_geom_one]
theorem kernelAbs_off (M H : ℕ) (s t : ℝ) (hz : 0 < z)
    (he : 0 < |s-t|) (hb : |s-t| ≤ 1 - 1/(z:ℝ)) :
    kernelAbs M H s t ≤ (1/|s-t|^2 + (z:ℝ)^2)/4 := by
  have hz' : 0 < (z:ℝ) := by exact_mod_cast hz
  have hp : 0 < 1/(z:ℝ) := by positivity
  let d := min |s-t| (1-|s-t|)
  have hd : 0 < d := lt_min he (by linarith)
  have hl : 4*d ≤ ‖phase (s-t)-1‖ := chord_abs _ (by linarith)
  have hn : phase (s-t) ≠ 1 := by
    intro hh
    rw [hh,sub_self,norm_zero] at hl
    linarith
  have hrec : 1/d^2 ≤ 1/|s-t|^2 + (z:ℝ)^2 := by
    rcases le_total |s-t| (1-|s-t|) with h|h
    · rw [show d = |s-t| from min_eq_left h]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · have hv : 1/(z:ℝ) ≤ d := by rw [show d = 1-|s-t| from min_eq_right h]; linarith
      apply le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hp.le hv 2))
      rw [one_div, ← inv_pow, one_div, inv_inv]
      exact le_add_of_nonneg_left (by positivity)
  rw [kernelAbs,norm_geom_neg H t s]
  have hn' (J : ℕ) : ‖geom J (phase (s-t))‖ ≤ 2 / (4*d) :=
    (norm_geom_le J _ hn).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hl)
  calc
    _ ≤ 2/(4*d)*(2/(4*d)) := mul_le_mul (hn' M) (hn' H) (norm_nonneg _) (by positivity)
    _ = (1/d^2)/4 := by field_simp; ring
    _ ≤ _ := by gcongr
omit [DecidableEq ι] in
theorem Spaced.diff (h : Spaced I x z) {i j : ι} (hi : i ∈ I) (hj : j ∈ I) :
    |x i-x j| ≤ 1 - 1/(z:ℝ) := by
  rw [abs_le]
  constructor <;> linarith [h.lo i hi,h.lo j hj,h.hi i hi,h.hi j hj]
theorem Spaced.row (h : Spaced I x z) (N : ℕ) {i : ι} (hi : i ∈ I) :
    (∑ j ∈ I, kernelAbs (N+z^2) (z^2) (x i) (x j)) ≤
    ((z^2:ℕ):ℝ) * (N+3*((z^2:ℕ):ℝ)) := by
  have hz := h.zpos
  have hv (j) (hj : j ∈ I.erase i) : 1 ≤ ((z^2:ℕ):ℝ) * |x j - x i| :=
    h.sep j (mem_erase.mp hj).2 i hi (mem_erase.mp hj).1
  have hu (j) (hj : j ∈ I.erase i) := h.diff (mem_erase.mp hj).2 hi
  have hw (j) (hj : j ∈ I.erase i) : 0 < |x j - x i| := by
    apply lt_of_le_of_ne (abs_nonneg _)
    intro he
    have hv' := hv j hj
    rw [← he,mul_zero] at hv'
    norm_num at hv'
  have ha := spacing_both (I:=I.erase i) (L:=z^2) (by positivity) x (x i) hv
      (fun j hj => (hu j hj).trans (sub_le_self _ (by positivity)))
      (fun j hj k hk => h.sep j (mem_erase.mp hj).2 k (mem_erase.mp hk).2)
  have hc : ((I.erase i).card:ℝ) ≤ (z:ℝ)^2 := by
    exact_mod_cast (card_le_card (erase_subset i I)).trans h.card_le
  rw [← sum_erase_add _ _ hi,kernelAbs_diag]
  refine le_trans (add_le_add_left (sum_le_sum (s:=I.erase i)
    (fun j hj => (kernelAbs_symm _ _ _ _).le.trans
      (kernelAbs_off _ _ _ _ hz (hw j hj) (hu j hj)))) _) ?_
  rw [← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul]
  push_cast at ha ⊢
  nlinarith only [ha,mul_le_mul_of_nonneg_right hc (sq_nonneg (z:ℝ)),sq_nonneg ((z:ℝ)^2)]
end Sun303516.Analytic
end
end

/- LargeSieve -/
section
noncomputable section
namespace Sun303516.Analytic
open Finset Real
open scoped ComplexConjugate
variable {ι : Type*} {I : Finset ι} {z N : ℕ} {x : ι → ℝ}
def wave (I : Finset ι) (x : ι → ℝ) (w : ι → ℂ) (k r : ℕ) :=
  ∑ i ∈ I, w i * (phase (x i))^k * conj (phase (x i))^r
theorem wave_expand (I : Finset ι) (x : ι → ℝ) (w : ι → ℂ) (k r : ℕ) :
    (↑(‖wave I x w k r‖^2) : ℂ) =
      ∑ i ∈ I, ∑ j ∈ I, w i * conj (w j) * phase (x i-x j)^k * phase (x j-x i)^r := by
  rw [cast_sq,wave,map_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [map_mul,map_pow,starRingEnd_apply,star_star,phase_sub,mul_pow]
  ring
theorem wave_sum (I : Finset ι) (x : ι → ℝ) (w : ι → ℂ) (M H : ℕ) :
    (↑(∑ r ∈ range H, ∑ k ∈ range M, ‖wave I x w k r‖^2) : ℂ) =
    ∑ i ∈ I, ∑ j ∈ I, w i * conj (w j) *
      geom M (phase (x i-x j)) * geom H (phase (x j-x i)) := by
  simp only [Complex.ofReal_sum,wave_expand]
  have ht (r : ℕ) :
      (∑ k ∈ range M, ∑ i ∈ I, ∑ j ∈ I, w i * conj (w j) *
        phase (x i-x j)^k * phase (x j-x i)^r) =
      ∑ i ∈ I, ∑ j ∈ I, w i * conj (w j) * geom M (phase (x i-x j)) *
        phase (x j-x i)^r := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [geom,mul_sum,sum_mul]
  simp_rw [ht]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum]
  rfl
theorem wave_bound (I : Finset ι) (x : ι → ℝ) (w : ι → ℂ) (M H : ℕ) :
    (∑ r ∈ range H, ∑ k ∈ range M, ‖wave I x w k r‖^2) ≤
    ∑ i ∈ I, ∑ j ∈ I, ‖w i‖ * ‖w j‖ * kernelAbs M H (x i) (x j) := by
  rw [← abs_of_nonneg (show 0 ≤ ∑ r ∈ range H, ∑ k ∈ range M, ‖wave I x w k r‖^2 by positivity),
    ← Real.norm_eq_abs,← Complex.norm_real,wave_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => (norm_sum_le _ _).trans
    (sum_le_sum fun j hj => ?_))
  simp only [norm_mul,Complex.norm_conj,kernelAbs,mul_assoc,le_refl]
theorem wave_diag (I : Finset ι) (x : ι → ℝ) (w : ι → ℂ) (M H : ℕ) :
    (∑ i ∈ I, ∑ j ∈ I, ‖w i‖ * ‖w j‖ * kernelAbs M H (x i) (x j)) ≤
    ∑ i ∈ I, ‖w i‖^2 * (∑ j ∈ I, kernelAbs M H (x i) (x j)) := by
  have hswap : (∑ i ∈ I, ∑ j ∈ I, ‖w j‖^2 * kernelAbs M H (x i) (x j)) =
      ∑ i ∈ I, ‖w i‖^2 * (∑ j ∈ I, kernelAbs M H (x i) (x j)) := by
    rw [sum_comm]
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [kernelAbs_symm]
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, (‖w i‖^2 * kernelAbs M H (x i) (x j) +
          ‖w j‖^2 * kernelAbs M H (x i) (x j))/2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have hk : 0 ≤ kernelAbs M H (x i) (x j) := by unfold kernelAbs; positivity
      nlinarith only [mul_nonneg (sq_nonneg (‖w i‖-‖w j‖)) hk]
    _ = _ := by
      simp only [← sum_div, sum_add_distrib]
      rw [hswap]
      simp only [mul_sum]
      ring
theorem Spaced.wave_upper [DecidableEq ι] (h : Spaced I x z) (w : ι → ℂ) (N : ℕ) :
    (∑ r ∈ range (z^2), ∑ k ∈ range (N+z^2), ‖wave I x w k r‖^2) ≤
    (∑ i ∈ I, ‖w i‖^2) * (((z^2:ℕ):ℝ) * (N+3*((z^2:ℕ):ℝ))) := by
  apply (wave_bound ..).trans
  apply (wave_diag ..).trans
  rw [sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h.row N hi) (sq_nonneg _)
def wt (A : Finset ℕ) (x : ι → ℝ) (i : ι) := conj (F A (x i))
theorem wave_total (I : Finset ι) (x : ι → ℝ) (A : Finset ℕ) (r : ℕ) :
    (∑ n ∈ A, wave I x (wt A x) (n+r) r) =
    (↑(∑ i ∈ I, ‖F A (x i)‖^2) : ℂ) := by
  simp only [wave,wt,Complex.ofReal_sum,cast_sq]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  conv => rhs; lhs; unfold F
  rw [sum_mul]
  refine sum_congr rfl fun n hn => ?_
  rw [pow_add,mul_assoc, mul_assoc,← mul_pow,phase_conj,one_pow,mul_one,mul_comm]
theorem wave_lower (I : Finset ι) (x : ι → ℝ) {A : Finset ℕ} (hA : A ⊆ Icc 1 N)
    {H r : ℕ} (hr : r ∈ range H) :
    (∑ i ∈ I, ‖F A (x i)‖^2)^2 ≤
    (A.card:ℝ) * ∑ k ∈ range (N+H), ‖wave I x (wt A x) k r‖^2 := by
  have hs := complex_card A (fun n => wave I x (wt A x) (n+r) r)
  rw [wave_total,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hs
  apply hs.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hsub : A.image (fun n => n+r) ⊆ range (N+H) := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (Nat.add_lt_add_of_le_of_lt (mem_Icc.mp (hA hm)).2 (mem_range.mp hr))
  have hq := sum_le_sum_of_subset_of_nonneg (f:=fun k => ‖wave I x (wt A x) k r‖^2)
    hsub (fun k _ _ => sq_nonneg _)
  rw [sum_image (fun n hn m hm he => Nat.add_right_cancel he)] at hq
  exact hq
theorem Spaced.large_sieve [DecidableEq ι] (h : Spaced I x z) {A : Finset ℕ} (hA : A ⊆ Icc 1 N) :
    (∑ i ∈ I, ‖F A (x i)‖^2) ≤ (A.card:ℝ) * ((N:ℝ)+3*(z:ℝ)^2) := by
  let T := ∑ i ∈ I, ‖F A (x i)‖^2
  rcases le_or_gt T 0 with hzero|hp
  · exact hzero.trans (by positivity)
  have hz := h.zpos
  have h1 := sum_le_sum (s:=range (z^2)) fun r hr => wave_lower I x hA hr
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (h.wave_upper (wt A x) N) (by positivity))
  simp only [wt,Complex.norm_conj,Nat.cast_pow] at h2
  apply le_of_mul_le_mul_left _ (show 0 < (z:ℝ)^2 * T by positivity)
  change (z:ℝ)^2 * T * T ≤ _
  calc
    _ = (z:ℝ)^2 * T^2 := by ring
    _ ≤ (A.card:ℝ) * (T * ((z:ℝ)^2 * (N+3*(z:ℝ)^2))) := h2
    _ = _ := by ring
end Sun303516.Analytic
end
end

/- Count -/
section
noncomputable section
namespace Sun303516.Analytic
open Finset Real
variable {z N : ℕ} {A S : Finset ℕ} {i j : Index}
theorem same_base (hi : i ∈ indices z) (hj : j ∈ indices z)
    (hd : base i.1 = base j.1) (he : i.2 = j.2) : i = j := by
  have hh : i.1 = j.1 := by
    rw [← Nat.primeFactors_prod (index_iff.mp hi).1.1,
        ← Nat.primeFactors_prod (index_iff.mp hj).1.1]
    exact congrArg Nat.primeFactors hd
  exact Sigma.ext hh (heq_of_eq he)
theorem cross_ne (hi : i ∈ indices z) (hj : j ∈ indices z) (h : i ≠ j) :
    i.2*base j.1 ≠ j.2*base i.1 := by
  intro he
  have hd1 : base i.1 ∣ base j.1 := (index_iff.mp hi).2.2.symm.dvd_of_dvd_mul_left
    (he.symm ▸ dvd_mul_left _ j.2 : base i.1 ∣ i.2*base j.1)
  have hd2 : base j.1 ∣ base i.1 := (index_iff.mp hj).2.2.symm.dvd_of_dvd_mul_left
    (he ▸ dvd_mul_left _ i.2 : base j.1 ∣ j.2*base i.1)
  have hd := Nat.dvd_antisymm hd1 hd2
  rw [hd] at he
  exact h (same_base hi hj hd (Nat.eq_of_mul_eq_mul_right (index_iff.mp hj).1.1.base_pos he))
theorem sep_lt (hi : i ∈ indices z) (hj : j ∈ indices z)
    (h : i.2*base j.1 < j.2*base i.1) :
    1 ≤ ((z^2:ℕ):ℝ) * |freq i-freq j| := by
  obtain ⟨⟨hpi,hdi⟩,_⟩ := index_iff.mp hi
  obtain ⟨⟨hpj,hdj⟩,_⟩ := index_iff.mp hj
  have hi' := hpi.base_pos
  have hj' := hpj.base_pos
  have h' : (i.2:ℝ)*base j.1 + 1 ≤ (j.2:ℝ)*base i.1 := by
    exact_mod_cast Nat.succ_le_of_lt h
  have hd : (base i.1:ℝ)*base j.1 ≤ ((z^2:ℕ):ℝ) := by
    exact_mod_cast (show base i.1*base j.1 ≤ z^2 by rw [sq]; exact Nat.mul_le_mul hdi hdj)
  calc
    _ ≤ (base i.1:ℝ)*base j.1 * (freq j-freq i) := by
      unfold freq
      field_simp
      linarith
    _ ≤ _ := mul_le_mul hd (by rw [abs_sub_comm]; exact le_abs_self _)
      (by unfold freq; rw [sub_nonneg,div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
      (by positivity)
theorem frac_spacing (hz : 0 < z) : Spaced (indices z) freq z := by
  constructor
  · exact hz
  · have hc : (indices z).card ≤ (Icc 1 z ×ˢ range z).card := by
      apply card_le_card_of_injOn (fun i => (base i.1,i.2))
      · intro i hi
        obtain ⟨⟨hp,hd⟩,ha,_⟩ := index_iff.mp hi
        exact mem_product.mpr ⟨mem_Icc.mpr ⟨hp.base_pos,hd⟩,mem_range.mpr (ha.trans_le hd)⟩
      · intro i hi j hj he
        exact same_base hi hj (Prod.mk.inj he).1 (Prod.mk.inj he).2
    simpa [card_product,Nat.card_Icc,sq] using hc
  · intro i hi
    unfold freq
    positivity
  · intro i hi
    obtain ⟨⟨hp,hd⟩,ha,_⟩ := index_iff.mp hi
    have hd' : (0:ℝ) < base i.1 := by exact_mod_cast hp.base_pos
    have h : 1/(z:ℝ) ≤ 1/(base i.1:ℝ) :=
      one_div_le_one_div_of_le hd' (by exact_mod_cast hd)
    have ha' : (i.2:ℝ)+1 ≤ base i.1 := by exact_mod_cast ha
    rw [freq]
    apply le_trans _ (sub_le_sub_left h 1)
    field_simp
    linarith
  · intro i hi j hj hne
    rcases lt_or_gt_of_ne (cross_ne hi hj hne) with h|h
    · exact sep_lt hi hj h
    · rw [abs_sub_comm]
      exact sep_lt hj hi h
theorem sifted (hz : 0 < z) (hA : A ⊆ Icc 1 N) (h2 : 2 ∉ S)
    (hm : ∀ p ∈ Nat.primesLE z, misses A S p) :
    (A.card:ℝ) * G S z ≤ (N:ℝ)+3*(z:ℝ)^2 := by
  have h := (sieve_lower h2 hm).trans ((frac_spacing hz).large_sieve hA)
  by_cases h0 : A.card = 0
  · rw [h0,Nat.cast_zero,zero_mul]; positivity
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < A.card by exact_mod_cast Nat.pos_of_ne_zero h0)
  convert h using 1
  ring
structure CyclicSet (S : Finset ℕ) : Prop where
  primes : Primes S
  odd : 2 ∉ S
  avoids : ∀ p ∈ S, ∀ q ∈ S, ¬ p ∣ q-1
theorem CyclicSet.sub (h : CyclicSet S) (ha : A ⊆ S) : CyclicSet A :=
  ⟨h.primes.sub ha,fun e => h.odd (ha e),fun p hp q hq => h.avoids p (ha hp) q (ha hq)⟩
theorem CyclicSet.sift (h : CyclicSet S) (hs : S ⊆ Nat.primesLE N) (hz : 0 < z) :
    ((S.filter (fun n => z < n)).card:ℝ) * G S z ≤ (N:ℝ)+3*(z:ℝ)^2 := by
  apply sifted hz _ h.odd
  · intro p hp
    obtain ⟨hple,hpr⟩ := Nat.mem_primesLE.mp hp
    constructor
    · intro n hn
      obtain ⟨hn,hle⟩ := mem_filter.mp hn
      intro hd
      have he : p = n := ((h.primes n hn).eq_one_or_self_of_dvd _ hd).resolve_left hpr.ne_one
      omega
    · intro hps n hn
      have hn' := (mem_filter.mp hn).1
      exact ⟨(h.primes n hn').one_le,h.avoids p hps n hn'⟩
  · intro n hn
    have he := Nat.mem_primesLE.mp (hs (mem_filter.mp hn).1)
    exact mem_Icc.mpr ⟨he.2.one_le,he.1⟩
end Sun303516.Analytic
end
end

/- ExpCount -/
section
noncomputable section
namespace Sun303516.Analytic
open Finset Real
variable {S : Finset ℕ} {N z : ℕ} {t : ℝ}
theorem exp_nat_lower (n : ℕ) : (27/10:ℝ)^n ≤ exp n := by
  rw [← mul_one (n:ℝ),exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
theorem exp_nat_upper (n : ℕ) : exp n ≤ (11/4:ℝ)^n := by
  rw [← mul_one (n:ℝ),exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
theorem CyclicSet.D_le (h : CyclicSet S) (hs : S ⊆ Nat.primesLE N) (hN : 0 < N) :
    D S ≤ log N + 5 := by
  by_cases he : N < 2
  · have he' : S = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
      exact (not_le.mpr he) ((h.primes p hp).two_le.trans (Nat.mem_primesLE.mp (hs hp)).1)
    rw [he',show N = 1 by omega]
    norm_num [D]
  have hsub : insert 2 S ⊆ Nat.primesLE N :=
    insert_subset (Nat.mem_primesLE.mpr ⟨le_of_not_gt he,Nat.prime_two⟩) hs
  have hd := (D_mono (all_prime N) hsub).trans (product_all hN)
  rw [show D (insert 2 S) = 2*D S by rw [D,prod_insert h.odd,D]; norm_num] at hd
  linarith
theorem CyclicSet.core_count (h : CyclicSet S) (hs : S ⊆ Nat.primesLE N)
    (hz : 0 < z) (hzN : z ≤ N) :
    ((S.filter (fun n => z < n)).card:ℝ) * D S * (log z)^2 ≤
    4 * (log N + 5) * ((N:ℝ)+3*(z:ℝ)^2) := by
  have hN := hz.trans_le hzN
  have hl : 0 ≤ log N := log_nonneg (by exact_mod_cast hN)
  calc
    _ = ((S.filter (fun n => z < n)).card:ℝ) * ((log z)^2 * D S) := by ring
    _ ≤ ((S.filter (fun n => z < n)).card:ℝ) * (4*(log N + 5)*G S z) := by
      exact mul_le_mul_of_nonneg_left (G_lower hs h.odd hzN hN) (by positivity)
    _ = 4*(log N+5)*(((S.filter (fun n => z < n)).card:ℝ)*G S z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.sift hs hz) (by positivity)
def cutoff (t : ℝ) := ⌊exp t⌋₊
theorem cutoff_pos (ht : 0 ≤ t) : 0 < cutoff t :=
  (Nat.le_floor_iff (exp_pos t).le).mpr (by rw [Nat.cast_one]; exact one_le_exp_iff.mpr ht)
theorem bounded_iff (h : Primes S) : S ⊆ Nat.primesLE (cutoff t) ↔ ∀ p ∈ S, log p ≤ t := by
  constructor
  · intro hs p hp
    exact (Real.log_le_iff_le_exp (by exact_mod_cast (h p hp).pos : (0:ℝ) < p)).mpr
      ((Nat.le_floor_iff (exp_pos t).le).mp (Nat.mem_primesLE.mp (hs hp)).1)
  · intro hs p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (exp_pos t).le).mpr
      ((Real.log_le_iff_le_exp (by exact_mod_cast (h p hp).pos : (0:ℝ) < p)).mp (hs p hp)),h p hp⟩
theorem log_cutoff (ht : 0 ≤ t) : log (cutoff t) ≤ t := by
  have hn := cutoff_pos ht
  exact (Real.log_le_iff_le_exp (by positivity : (0:ℝ) < cutoff t)).mpr (Nat.floor_le (exp_pos t).le)
theorem half_lb (ht : 20 ≤ t) : 10000 ≤ exp (t/2) := by
  apply le_trans _ (exp_le_exp.mpr (show (↑(10:ℕ):ℝ) ≤ t/2 by norm_num; linarith))
  exact le_trans (by norm_num) (exp_nat_lower 10)
theorem half_bound (ht : 20 ≤ t) : (t-5)^2 ≤ exp (t/2) := by
  have hh : (10000:ℝ) ≤ exp 10 := by
    convert half_lb (t:=20) (by norm_num) using 2; norm_num
  have hh' : (100:ℝ) ≤ exp 5 := by
    have he : exp 10 = exp 5 * exp 5 := by rw [← exp_add]; norm_num
    nlinarith [exp_pos 5]
  have hq := mul_le_mul hh' (Real.add_one_le_exp (t/4-5)) (by linarith) (exp_pos 5).le
  rw [← exp_add,show 5 + (t/4-5) = t/4 by ring] at hq
  have hq' : t-5 ≤ exp (t/4) := by linarith
  apply (pow_le_pow_left₀ (by linarith) hq' 2).trans
  rw [sq,← exp_add,show t/4+t/4=t/2 by ring]
theorem choose_z (ht : 20 ≤ t) : ∃ z : ℕ, 0 < z ∧ z ≤ cutoff t ∧
    (t-5)/2 ≤ log z ∧ (z:ℝ) ≤ exp (t/2)/10 := by
  let z := cutoff ((t-5)/2) + 1
  have hl : exp ((t-5)/2) ≤ (z:ℝ) := by
    unfold z cutoff
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hh : 11 ≤ exp (5/2) := by
    have h5 : (121:ℝ) ≤ exp (↑(5:ℕ)) := (by norm_num : (121:ℝ) ≤ (27/10:ℝ)^5).trans (exp_nat_lower 5)
    have he : exp (↑(5:ℕ)) = exp (5/2) * exp (5/2) := by rw [← exp_add]; norm_num
    apply le_of_sq_le_sq _ (exp_pos _).le
    rw [he] at h5
    rw [sq (exp _)]
    norm_num; exact h5
  have hu : (z:ℝ) ≤ exp (t/2)/10 := by
    have he : exp ((t-5)/2)*11 ≤ exp (t/2) := by
      refine (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans ?_
      rw [← exp_add, show (t-5)/2+5/2=t/2 by ring]
    have hc : (z:ℝ) ≤ exp ((t-5)/2)+1 := by
      unfold z cutoff
      rw [Nat.cast_add,Nat.cast_one]
      exact add_le_add_left (Nat.floor_le (exp_pos _).le) _
    linarith [half_lb ht]
  have hpos : 0 < z := Nat.succ_pos _
  refine ⟨z,hpos,(Nat.le_floor_iff (exp_pos t).le).mpr ?_,?_,hu⟩
  · linarith [exp_le_exp.mpr (show t/2 ≤ t by linarith),exp_pos t]
  · rw [← exp_le_exp,exp_log (by positivity)]; exact hl
theorem CyclicSet.count_bound (h : CyclicSet S) (ht : 20 ≤ t)
    (hs : ∀ p ∈ S, log p ≤ t) :
    (S.card:ℝ)*D S*(t-5)^2 ≤ 17*(t+5)*exp t := by
  have ht0 : 0 ≤ t := by linarith
  obtain ⟨z,hz,hzN,hz1,hz2⟩ := choose_z ht
  have hn := cutoff_pos ht0
  have he : (cutoff t:ℝ) ≤ exp t := Nat.floor_le (exp_pos t).le
  have hE : exp (t/2) * exp (t/2) = exp t := by rw [← exp_add,add_halves]
  have hl := log_cutoff ht0
  have hd := D_pos h.primes
  have hs' := (bounded_iff h.primes).mpr hs
  have hD := (h.D_le hs' hn).trans (add_le_add_left hl 5)
  let B := S.filter fun n => z < n
  let C := S.filter fun n => ¬ z < n
  have hb : ((B.card:ℝ)*D S*((t-5)/2)^2) ≤ 4*(t+5)*(103/100*exp t) := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hz1 2)
      (by positivity)) ?_
    have hc := h.core_count hs' hz hzN
    refine hc.trans (mul_le_mul (by linarith) ?_ (by positivity) (by positivity))
    nlinarith only [he, hE, pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) z) hz2 2]
  have hC : C.card ≤ z := by
    have hsub : C ⊆ Icc 1 z := by
      intro p hp
      obtain ⟨hp,hq⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(h.primes p hp).one_le,le_of_not_gt hq⟩
    simpa [Nat.card_Icc] using card_le_card hsub
  have hc : (C.card:ℝ)*D S*(t-5)^2 ≤ (t+5)*exp t/10 := by
    have hc' : (C.card:ℝ) ≤ exp (t/2)/10 :=
      le_trans (by exact_mod_cast hC : (C.card:ℝ) ≤ z) hz2
    calc
      _ ≤ (exp (t/2)/10)*(t+5)*exp (t/2) :=
        mul_le_mul (mul_le_mul hc' hD hd.le (by positivity)) (half_bound ht)
          (sq_nonneg _) (by positivity)
      _ = (t+5)*(exp (t/2)*exp (t/2))/10 := by ring
      _ = _ := by rw [hE]
  have hsplit : S.card = B.card + C.card := (card_filter_add_card_filter_not (fun n => z < n)).symm
  rw [hsplit,Nat.cast_add]
  linarith only [hb,hc,show 0 ≤ (t+5)*exp t by positivity]
theorem CyclicSet.count_neg_exp (h : CyclicSet S) (ht : 20 ≤ t)
    (hs : ∀ p ∈ S, log p ≤ t) :
    (S.card:ℝ) * D S * exp (-t) ≤ 17*(t+5)/(t-5)^2 := by
  have h5 : 0 < t-5 := by linarith
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by positivity)]
  exact h.count_bound ht hs
end Sun303516.Analytic
end
end

/- HeightReal -/
section
noncomputable section
namespace Sun303516.Height
open Real Finset Analytic
def guard (L : ℝ) := 33*L + L^2/50
def d (L : ℝ) := 7 + L/150
def α (L : ℝ) := 2 + L/1000
def β (L u : ℝ) := 9 + L/150 + u/L/40
def rate (L u : ℝ) := (54+24*L)*(7/10) + d L + L*α L + (5+L)*β L u
variable {L u y : ℝ}
theorem log_small {x : ℝ} {n : ℕ} (hx : 0 < x) (hn : x ≤ (27/10:ℝ)^n) :
    log x ≤ n := (log_le_iff_le_exp hx).mpr (hn.trans (exp_nat_lower n))
theorem log_slope {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    log x ≤ log a + x/a - 1 := by
  have h := log_le_sub_one_of_pos (div_pos hx ha)
  rw [log_div hx.ne' ha.ne'] at h
  linarith
theorem log_base (hl : 28 ≤ L) : log L ≤ 5 + L/150 := by
  have h := log_small (x:=150) (n:=6) (by norm_num) (by norm_num)
  norm_num at h
  linarith [log_slope (by linarith : 0 < L) (by norm_num : (0:ℝ)<150)]
theorem log_index (hl : 28 ≤ L) (hy : 0 < y) (hq : y ≤ 12*L+2) : log y ≤ d L := by
  have h : 0 < L := by linarith
  have hy' : y ≤ 1950 * (L/150) := by linarith
  have ha := log_small (x:=1950) (n:=8) (by norm_num) (by norm_num)
  norm_num at ha
  refine (log_le_log hy hy').trans ?_
  rw [log_mul (by norm_num) (by positivity)]
  unfold d
  linarith [log_le_sub_one_of_pos (by positivity : 0 < L/150)]
theorem d_exp (hl : 28 ≤ L) : d L ≤ exp (α L) := by
  have h : 0 < d L := by unfold d; linarith
  have ha := log_small (x:=7) (n:=2) (by norm_num) (by norm_num)
  norm_num at ha
  apply (log_le_iff_le_exp h).mp
  have hh := log_slope h (by norm_num : (0:ℝ) < 7)
  unfold α d at *
  linarith
theorem index_exp (hl : 28 ≤ L) (hy : 0 < y) (hq : y ≤ 12*L+2) : y ≤ exp (d L) :=
  (log_le_iff_le_exp hy).mp (log_index hl hy hq)
theorem guard_pos (hl : 28 ≤ L) : 0 < guard L := by
  unfold guard
  nlinarith
theorem log_height (hl : 28 ≤ L) (hu : guard L ≤ u) : log (2*u) ≤ β L u := by
  have hp : 0 < L := by linarith
  have hq := (guard_pos hl).trans_le hu
  have h0 := log_small (x:=80) (n:=5) (by norm_num) (by norm_num)
  norm_num at h0
  have ha : 2*u = 80 * (u/L/40) * L := by field_simp; ring
  rw [ha,log_mul (by positivity) hp.ne',log_mul (by norm_num) (by positivity)]
  unfold β
  linarith [log_le_sub_one_of_pos (by positivity : 0 < u/L/40),log_base hl]
theorem β_mul (hl : 28 ≤ L) (u : ℝ) :
    L * β L u = 9*L + L^2/150 + u/40 := by
  have hp : 0 < L := by linarith
  unfold β
  field_simp
theorem weight1 (hl : 28 ≤ L) (hu : guard L ≤ u) :
    u + L*α L + 2*d L + 8 ≤ 11/10*u := by
  unfold guard at hu
  unfold α d
  nlinarith
theorem weight2 (hl : 28 ≤ L) (hu : guard L ≤ u) :
    11/10*u + L * (β L u + (5 + L/150)) ≤ 2*u := by
  rw [mul_add L,β_mul hl]
  unfold guard at hu
  nlinarith
theorem weight_star (hl : 28 ≤ L) (hu : guard L ≤ u)
    {m w : ℝ} (hm : 0 ≤ m) (hm' : m ≤ L)
    (hw : 0 ≤ w) (hw' : w ≤ u+L*α L+2*d L+8) :
    w + m * log (m*w+2) ≤ 2*u := by
  have h1 := hw'.trans (weight1 hl hu)
  have hp : 0 < L := by linarith
  have hq : 1 ≤ u := by unfold guard at hu; nlinarith
  have hq' : 0 < u := by linarith
  have hp' : 0 ≤ log (m*w+2) := log_nonneg (by nlinarith)
  have hq'' : m*w+2 ≤ 2*u*L := by
    nlinarith only [mul_le_mul hm' h1 hw hp.le,mul_le_mul hl hq (by norm_num) hp.le]
  have h2 : log (m*w+2) ≤ β L u + (5 + L/150) := by
    apply (log_le_log (by positivity) hq'').trans
    rw [log_mul (by positivity) hp.ne']
    exact add_le_add (log_height hl hu) (log_base hl)
  exact (add_le_add h1 (mul_le_mul hm' h2 hp' hp.le)).trans (weight2 hl hu)
theorem rate_pos (hl : 28 ≤ L) (hu : guard L ≤ u) : 0 ≤ rate L u := by
  have hp : 0 < L := by linarith
  have hq := (guard_pos hl).trans_le hu
  unfold rate d α β
  positivity
theorem rate_close (hl : 28 ≤ L) (hu : guard L ≤ u) :
    4 + d L + α L + rate L u < u := by
  have hp : 0 < L := by linarith
  have hq := (guard_pos hl).trans_le hu
  have he : u/L ≤ u/28 := div_le_div_of_nonneg_left hq.le (by norm_num) hl
  rw [rate,add_mul 5 L,β_mul hl]
  unfold β α d
  unfold guard at hu
  nlinarith
end Sun303516.Height
end
end

/- HeightFactors -/
section
noncomputable section
namespace Sun303516.Height
open Finset Real Analytic
def Estimate : Prop := ∀ {L u : ℝ} {n p B : ℕ} {q a b : Fin n → ℕ},
  28 ≤ L → guard L ≤ u → 2 ≤ n → (n:ℝ) ≤ L →
  p.Prime → (p:ℝ) ≤ 12*L → Function.Injective q → (∀ i, (q i).Prime) →
  (∀ i, (q i:ℝ) ≤ 12*L) → (∀ i, ¬ p ∣ q i) → 2 ≤ B → (B:ℝ) ≤ exp u →
  (∀ i, a i ≤ B) → (∀ i, b i ≤ B) → (∏ i, q i ^ a i) ≠ (∏ i, q i ^ b i) →
  (padicValInt p ((∏ i, (q i:ℤ) ^ a i) - ∏ i, (q i:ℤ) ^ b i):ℝ) ≤ exp (rate L u)
variable {x y p C : ℕ} {L u : ℝ} {S : Finset ℕ}
theorem factorization_eq (hx : 0 < x) :
    x = ∏ p ∈ x.primeFactors, p ^ x.factorization p := by
  rw [← prod_attach]
  exact Nat.prod_primeFactors_coe_pow_factorization hx.ne'
theorem product_on (hx : 0 < x) (hs : x.primeFactors ⊆ S) :
    (∏ p ∈ S, p ^ x.factorization p) = x := by
  apply Eq.trans _ (factorization_eq hx).symm
  symm
  refine prod_subset hs ?_
  intro p _ he
  rw [show x.factorization p = 0 by
    by_cases hp : p.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd (fun hd => he (Nat.mem_primeFactors.mpr ⟨hp,hd,hx.ne'⟩))
    · exact Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero]
theorem exponent_le (hp : p.Prime) (hx : 0 < x) (hc : x ≤ 12*C) :
    (x.factorization p:ℝ) ≤ 2*log (12*(C:ℝ)) := by
  have he : 2^x.factorization p ≤ 12*C :=
    (Nat.pow_le_pow_left hp.two_le _).trans ((Nat.le_of_dvd hx (Nat.ordProj_dvd x p)).trans hc)
  have hh := log_le_log (by positivity : (0:ℝ) < 2^x.factorization p) (by exact_mod_cast he :
    (2:ℝ)^x.factorization p ≤ 12*C)
  rw [log_pow] at hh
  have hk : 1/2 ≤ log 2 := by linarith [log_two_gt_d9]
  linarith only [hh,mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α:=ℝ) (x.factorization p))]
def bound (C : ℕ) := log (2*log (12*(C:ℝ)))
theorem two_height (hc : 0 < C) : 2 ≤ 2*log (12*(C:ℝ)) := by
  have hc' : (1:ℝ) ≤ C := by exact_mod_cast hc
  have hh : 1 ≤ log (12*(C:ℝ)) := (le_log_iff_exp_le (by positivity)).mpr
    (by linarith [exp_one_lt_d9])
  linarith
theorem exp_bound (hc : 0 < C) : exp (bound C) = 2*log (12*(C:ℝ)) :=
  exp_log (by linarith [two_height hc])
theorem factor_sum (hc : 0 < C) :
    log (C:ℝ) = ∑ p ∈ C.primeFactors, (C.factorization p:ℝ) * log (p:ℝ) := by
  have he : (C:ℝ) = ∏ p ∈ C.primeFactors, (p:ℝ)^C.factorization p := by
    exact_mod_cast factorization_eq hc
  rw [he,log_prod]
  · simp only [log_pow]
  · intro p hp
    have hh := (Nat.prime_of_mem_primeFactors hp).pos
    positivity
theorem fin_product (hx : 0 < x) (hs : x.primeFactors ⊆ S) :
    (∏ i : Fin S.card, ((S.equivFin.symm i).val)^x.factorization ((S.equivFin.symm i).val)) = x := by
  refine Eq.trans ?_ (product_on hx hs)
  rw [← prod_attach S]
  exact Fintype.prod_equiv S.equivFin.symm _ (fun p : S => p.val ^ x.factorization p.val)
    (fun _ => rfl)
theorem factor_bound (est : Estimate)
    (hl : 28 ≤ L) (hu : guard L ≤ bound C)
    (hc : 0 < C) (hp : p.Prime) (hp' : (p:ℝ) ≤ 12*L)
    (hx : 0 < x) (hy : 0 < y) (hxy : x-y = C) (hx' : x ≤ 12*C) (hy' : y ≤ 12*C)
    (hs : Primes S) (hS : ∀ q ∈ S, (q:ℝ) ≤ 12*L) (hpS : p ∉ S)
    (hcard : 2 ≤ S.card) (hcard' : (S.card:ℝ) ≤ L)
    (hxS : x.primeFactors ⊆ S) (hyS : y.primeFactors ⊆ S) :
    (C.factorization p:ℝ) ≤ exp (rate L (bound C)) := by
  let q : Fin S.card → ℕ := fun i => (S.equivFin.symm i).val
  let a := fun i => x.factorization (q i)
  let b := fun i => y.factorization (q i)
  have hqi : Function.Injective q := Subtype.val_injective.comp S.equivFin.symm.injective
  have hmem (i) : q i ∈ S := (S.equivFin.symm i).property
  have hq (i) := hs _ (hmem i)
  have hne (i) : ¬p ∣ q i := by
    intro hd
    have he := ((hq i).eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one
    exact hpS (he.symm ▸ hmem i)
  let B := ⌊2*log (12*(C:ℝ))⌋₊
  have hB : 2 ≤ B := Nat.le_floor (by push_cast; exact two_height hc)
  have hB' : (B:ℝ) ≤ exp (bound C) := by
    rw [exp_bound hc]
    exact Nat.floor_le (by linarith [two_height hc])
  have ha (i) : a i ≤ B := Nat.le_floor (exponent_le (hq i) hx hx')
  have hb (i) : b i ≤ B := Nat.le_floor (exponent_le (hq i) hy hy')
  have h1 : (∏ i, q i ^ a i) = x := fin_product hx hxS
  have h2 : (∏ i, q i ^ b i) = y := fin_product hy hyS
  have h3 := est hl hu hcard hcard' hp hp' hqi hq (fun i => hS _ (hmem i)) hne hB hB' ha hb
    (by rw [h1,h2]; omega)
  have h4 : ((∏ i, (q i:ℤ)^a i) - ∏ i, (q i:ℤ)^b i) = (C:ℤ) := by
    have he : (∏ i, q i ^ a i) - (∏ i, q i ^ b i) = C := by rw [h1,h2,hxy]
    have hle : (∏ i, q i ^ b i) ≤ (∏ i, q i ^ a i) := by rw [h1,h2]; omega
    exact_mod_cast (by rw [← Int.natCast_sub hle,he] :
      ((∏ i, q i ^ a i : ℕ):ℤ) - ((∏ i, q i ^ b i : ℕ):ℤ) = (C:ℤ))
  rw [h4,padicValInt.of_nat,← Nat.factorization_def C hp] at h3
  exact h3
end Sun303516.Height
end
end

/- HeightCap -/
section
noncomputable section
namespace Sun303516.Height
open Real Finset Analytic
variable {L u p b Ω : ℝ} {n : ℕ}
theorem exp_budget (hl : 28 ≤ L) (hn : (n:ℝ) ≤ L) {q : Fin n → ℕ}
    (hq : ∀ i, Nat.Prime (q i)) (hle : ∀ i, (q i:ℝ) ≤ 12*L) :
    0 ≤ (∏ i, log (q i:ℝ)) ∧ (∏ i, log (q i:ℝ)) ≤ exp (L * α L) := by
  have h0 (i : Fin n) : 0 ≤ log (q i:ℝ) := log_nonneg (prime_one (hq i)).le
  have hL : 0 < L := by linarith
  refine ⟨prod_nonneg (fun i _ => h0 i),?_⟩
  calc
    _ ≤ ∏ _ : Fin n, exp (α L) := prod_le_prod (fun i _ => h0 i) fun i _ =>
      (log_index hl (by exact_mod_cast (hq i).pos : (0:ℝ) < q i) (by linarith [hle i])).trans (d_exp hl)
    _ = exp (n * α L) := by rw [prod_const,card_univ,Fintype.card_fin,exp_nat_mul]
    _ ≤ _ := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn (by unfold α; positivity))
theorem cap_weights (hl : 28 ≤ L) (hu : guard L ≤ u) (hn : (n:ℝ) ≤ L)
    (hp : 0 ≤ p) (hp' : p ≤ 12*L) (hb : 0 ≤ b) (hb' : b ≤ exp u)
    (hΩ : 0 ≤ Ω) (hΩ' : Ω ≤ exp (L*α L)) :
    let w := log (2*b+2)+log (Ω+2)+log (p+2)+log ((n:ℝ)+2)+4
    0 ≤ w + n*log ((n:ℝ)*w+2) ∧ w + n*log ((n:ℝ)*w+2) ≤ 2*u := by
  intro w
  have hL : 0 < L := by linarith
  have hu' := (guard_pos hl).trans_le hu
  have hn0 : 0 ≤ (n:ℝ) := by positivity
  have hw : 0 ≤ w := by
    unfold w
    linarith only [log_nonneg (by linarith : 1 ≤ 2*b+2),log_nonneg (by linarith : 1 ≤ Ω+2),
      log_nonneg (by linarith : 1 ≤ p+2),log_nonneg (by linarith : 1 ≤ (n:ℝ)+2)]
  have he : (4:ℝ) ≤ exp 2 := by
    have hh := exp_nat_lower 2
    norm_num at hh
    linarith
  have hb1 : log (2*b+2) ≤ u+2 := by
    apply (log_le_iff_le_exp (by positivity)).mpr
    rw [exp_add]
    have hx : 1 ≤ exp u := one_le_exp_iff.mpr hu'.le
    nlinarith only [hx,hb',he,mul_le_mul_of_nonneg_left he (exp_pos u).le]
  have hΩ1 : log (Ω+2) ≤ L*α L+2 := by
    apply (log_le_iff_le_exp (by positivity)).mpr
    rw [exp_add]
    have hx : 1 ≤ exp (L*α L) := one_le_exp_iff.mpr (by unfold α; positivity)
    nlinarith only [hx,hΩ',mul_le_mul_of_nonneg_left he (exp_pos (L*α L)).le]
  have hp1 := log_index hl (by positivity : 0 < p+2) (by linarith)
  have hn1 := log_index hl (by positivity : 0 < (n:ℝ)+2) (by linarith)
  have hlog := log_nonneg (by nlinarith : 1 ≤ (n:ℝ)*w+2)
  refine ⟨by positivity,weight_star hl hu hn0 hn hw ?_⟩
  unfold w
  linarith
theorem power_cap (hl : 28 ≤ L) (hu : guard L ≤ u) (hn : (n:ℝ) ≤ L)
    (hp : 0 ≤ p) (hp' : p ≤ 12*L) (hΩ : 0 ≤ Ω) (hΩ' : Ω ≤ exp (L*α L))
    {W : ℝ} (hw : 0 ≤ W) (hw' : W ≤ 2*u) :
    (2:ℝ)^(54+24*n) * p * Ω * W^(5+n) ≤ exp (rate L u) := by
  have hu' := (guard_pos hl).trans_le hu
  have hL : 0 < L := by linarith
  have h1 : (2:ℝ)^(54+24*n) ≤ exp ((54+24*L)*(7/10)) := by
    rw [← log_le_iff_le_exp (by positivity),log_pow]
    push_cast
    exact mul_le_mul (by linarith) (by linarith [log_two_lt_d9]) (log_nonneg (by norm_num)) (by positivity)
  have h2 : p ≤ exp (d L) := by
    rcases hp.eq_or_lt with he|he
    · rw [← he]; positivity
    exact index_exp hl he (by linarith)
  have h3 : W^(5+n) ≤ exp ((5+L)*β L u) := by
    apply (pow_le_pow_left₀ hw hw' (5+n)).trans
    rw [← log_le_iff_le_exp (by positivity),log_pow]
    push_cast
    have hh : 1 ≤ 2*u := by unfold guard at hu; nlinarith
    exact mul_le_mul (by linarith) (log_height hl hu) (log_nonneg hh) (by positivity)
  rw [rate,exp_add,exp_add,exp_add]
  exact mul_le_mul (mul_le_mul (mul_le_mul h1 h2 hp (by positivity)) hΩ' hΩ (by positivity))
    h3 (by positivity) (by positivity)
theorem full_cap (hl : 28 ≤ L) (hu : guard L ≤ u) (hn : (n:ℝ) ≤ L)
    (hp : 0 ≤ p) (hp' : p ≤ 12*L) (hb : 0 ≤ b) (hb' : b ≤ exp u)
    (hΩ : 0 ≤ Ω) (hΩ' : Ω ≤ exp (L*α L)) :
    let w := log (2*b+2)+log (Ω+2)+log (p+2)+log ((n:ℝ)+2)+4
    (2:ℝ)^(54+24*n) * p * Ω * (w + n*log ((n:ℝ)*w+2))^(5+n) ≤ exp (rate L u) := by
  obtain ⟨h1,h2⟩ := cap_weights hl hu hn hp hp' hb hb' hΩ hΩ'
  exact power_cap hl hu hn hp hp' hΩ hΩ' h1 h2
theorem total_contra (hl : 28 ≤ L) (hu : guard L ≤ u) :
    2*(log 12 + 12*L * (exp (rate L u) * d L)) < exp u := by
  have hL : 0 < L := by linarith
  have hQ : 12*L ≤ exp (d L) := index_exp hl (by positivity) (by linarith)
  have hd : 0 < d L := by unfold d; positivity
  have he : 1 ≤ exp (rate L u) := one_le_exp_iff.mpr (rate_pos hl hu)
  have h1 : 1 ≤ exp (α L) := one_le_exp_iff.mpr (by unfold α; positivity)
  have h2 : 1 ≤ exp (d L) := one_le_exp_iff.mpr hd.le
  have hp := mul_le_mul hQ (mul_le_mul_of_nonneg_left (d_exp hl) (exp_pos (rate L u)).le)
    (by positivity) (exp_pos (d L)).le
  have h3 : 1 ≤ exp (d L) * (exp (rate L u) * exp (α L)) :=
    one_le_mul_of_one_le_of_one_le h2 (one_le_mul_of_one_le_of_one_le he h1)
  have h4 : 24 ≤ exp 4 := by
    have hx := exp_nat_lower 4
    norm_num at hx
    linarith
  apply lt_of_le_of_lt _ (exp_lt_exp.mpr (rate_close hl hu))
  rw [show 4 + d L + α L + rate L u = 4 + (d L + (rate L u + α L)) by ring,
    exp_add,exp_add (d L),exp_add (rate L u)]
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<12),hp,h3,
    mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ exp (d L) * (exp (rate L u) * exp (α L)))]
end Sun303516.Height
end
end

/- HeightSum -/
section
noncomputable section
namespace Sun303516.Height
open Finset Real Analytic
variable {x y C p N : ℕ} {L u : ℝ}
theorem erase_ok (hxy : x-y = C) (hc : 0 < C) (hq : x.Coprime y)
    (hp : p ∈ C.primeFactors) : p ∉ x.primeFactors ∧ p ∉ y.primeFactors := by
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have he : C+y = x := by omega
  have hh : C.Coprime y := by rw [← Nat.coprime_add_self_left,he]; exact hq
  have he' := hp.coprime_iff_not_dvd.mp (hh.of_dvd_left hd)
  constructor
  · intro hh
    have hd' := Nat.dvd_of_mem_primeFactors hh
    rw [← he] at hd'
    exact he' ((Nat.dvd_add_iff_right hd).mpr hd')
  · exact fun hh => he' (Nat.dvd_of_mem_primeFactors hh)
theorem three_primes (hn : 5 ≤ N) : 3 ≤ (Nat.primesLE N).card := by
  have he : Nat.primesLE 5 ⊆ Nat.primesLE N := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hn,(Nat.mem_primesLE.mp hp).2⟩
  exact le_trans (by decide +kernel : 3 ≤ (Nat.primesLE 5).card) (card_le_card he)
theorem prime_card (hc : ∀ p ∈ C.primeFactors, (p:ℝ) ≤ 12*L) :
    (C.primeFactors.card:ℝ) ≤ 12*L ∨ C.primeFactors = ∅ := by
  rcases C.primeFactors.eq_empty_or_nonempty with he|he
  · exact .inr he
  left
  let m := C.primeFactors.max' he
  have hs : C.primeFactors ⊆ Icc 1 m := fun p hp =>
    mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_le,le_max' _ _ hp⟩
  have he' : C.primeFactors.card ≤ m := by simpa [Nat.card_Icc] using card_le_card hs
  exact le_trans (by exact_mod_cast he' : (C.primeFactors.card:ℝ) ≤ m) (hc m (max'_mem ..))
theorem sum_upper (hc : 0 < C) (hl : 28 ≤ L) (_hu : guard L ≤ u)
    (hp : ∀ p ∈ C.primeFactors, (p:ℝ) ≤ 12*L)
    (he : ∀ p ∈ C.primeFactors, (C.factorization p:ℝ) ≤ exp (rate L u)) :
    log (C:ℝ) ≤ 12*L*(exp (rate L u)*d L) := by
  have h1 : (C.primeFactors.card:ℝ) ≤ 12*L := by
    rcases prime_card hp with h|h
    · exact h
    rw [h]; simp; linarith
  have h2 : 0 < d L := by unfold d; linarith
  rw [factor_sum hc]
  calc
    _ ≤ ∑ _ ∈ C.primeFactors, exp (rate L u)*d L := by
      refine sum_le_sum fun p hh => ?_
      have hp' := prime_one (Nat.prime_of_mem_primeFactors hh)
      exact mul_le_mul (he p hh) (log_index hl (by linarith) (by linarith [hp p hh]))
        (log_nonneg hp'.le) (exp_pos _).le
    _ = (C.primeFactors.card:ℝ) * (exp (rate L u)*d L) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
theorem primitive_difference (est : Estimate) (hl : 28 ≤ L) (hN : 5 ≤ N)
    (hS : ((Nat.primesLE N).card:ℝ) ≤ L) (hN' : (N:ℝ) ≤ 12*L)
    (hx : 0 < x) (hy : 0 < y) (hc : 0 < C) (hxy : x-y = C) (hq : x.Coprime y)
    (hx' : x ≤ 12*C) (hy' : y ≤ 12*C)
    (hxs : x.primeFactors ⊆ Nat.primesLE N) (hys : y.primeFactors ⊆ Nat.primesLE N)
    (hcs : ∀ p ∈ C.primeFactors, (p:ℝ) ≤ 12*L) :
    bound C < guard L := by
  by_contra! hu
  have he (p) (hp : p ∈ C.primeFactors) : (C.factorization p:ℝ) ≤ exp (rate L (bound C)) := by
    have hh := erase_ok hxy hc hq hp
    let S := (Nat.primesLE N).erase p
    have hs : S ⊆ Nat.primesLE N := erase_subset _ _
    have ht : 2 ≤ S.card := by
      by_cases h : p ∈ Nat.primesLE N
      · unfold S; rw [card_erase_of_mem h]
        have := three_primes hN
        omega
      · unfold S; rw [erase_eq_of_notMem h]
        exact le_trans (by decide) (three_primes hN)
    apply factor_bound est hl hu hc (Nat.prime_of_mem_primeFactors hp) (hcs p hp)
      hx hy hxy hx' hy' ((all_prime N).sub hs) _ (notMem_erase _ _) ht
      ((Nat.cast_le.mpr (card_le_card hs)).trans hS)
    · exact fun q hh' => mem_erase.mpr ⟨fun eq => hh.1 (eq ▸ hh'),hxs hh'⟩
    · exact fun q hh' => mem_erase.mpr ⟨fun eq => hh.2 (eq ▸ hh'),hys hh'⟩
    · intro q hh'
      exact (Nat.cast_le.mpr (Nat.mem_primesLE.mp (hs hh')).1).trans hN'
  have hh := sum_upper hc hl hu hcs he
  have hm := total_contra hl hu
  rw [exp_bound hc,log_mul (by norm_num) (by positivity)] at hm
  linarith
end Sun303516.Height
end
end

/- Core -/
section
namespace Sun303516
open Nat
def Good (m : ℕ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ n < m*m ∧ (m+n) ∣ m.totient * n.totient
theorem trial {m c : ℕ} (hm : 0 < m) (hpos : m < c)
    (hs : c ≤ m*m) (hd : c ∣ m.totient * (c-m).totient) : Good m := by
  refine ⟨c-m, by omega, by omega, ?_⟩
  rwa [Nat.add_sub_of_le hpos.le]
theorem parity_trial (m : ℕ) (hm : 42 < m) (h : m+2 < 2*m.totient) :
    Good m := by
  have hs : 2*m.totient ≤ m*m :=
    Nat.mul_le_mul (by omega) (Nat.totient_le _)
  apply trial (c := 2*m.totient) (by omega) (by omega) hs
  conv_lhs => rw [Nat.mul_comm]
  exact Nat.mul_dvd_mul_left _ (Nat.totient_even (by omega)).two_dvd
theorem common_trial {m g : ℕ} (hm : 0 < m)
    (hgm : g ∣ m) (hgf : g ∣ m.totient)
    (h : m < g.totient*m.totient) : Good m := by
  have hg : g.totient ≤ m := le_trans (Nat.totient_le _) (Nat.le_of_dvd hm hgm)
  apply trial hm h (Nat.mul_le_mul hg (Nat.totient_le _))
  conv_lhs => rw [Nat.mul_comm]
  exact Nat.mul_dvd_mul_left _
    (Nat.totient_dvd_of_dvd (Nat.dvd_sub (dvd_mul_of_dvd_right hgf _) hgm))
theorem four_trial {m : ℕ} (hm : 42 < m)
    (h : m < 4*m.totient) (hd : 4 ∣ (4*m.totient-m).totient) : Good m := by
  apply trial (by omega) h (Nat.mul_le_mul (by omega) (Nat.totient_le _))
  conv_lhs => rw [Nat.mul_comm]
  exact Nat.mul_dvd_mul_left _ hd
theorem size_shift {m T d g q w : ℕ}
    (hm : 42 < m) (hd : 0 < d) (hg : 0 < g)
    (hT : T ≤ m) (hs : g = 1 → 2*T ≤ m+2)
    (he : d*w = (q-1)*T) (hdiv : g*q ∣ d*m+T) :
    w ≤ m*m := by
  have hql : g*q ≤ d*m+T := Nat.le_of_dvd (by have := Nat.le_mul_of_pos_left m hd; omega) hdiv
  have h : (m+T)*T ≤ g*(m*m) := by
    by_cases heq : g = 1
    · have h5 : 5*T ≤ 3*m := by have := hs heq; omega
      have h8 : 5*(m+T) ≤ 8*m := by omega
      have hq := Nat.mul_le_mul h8 h5
      rw [heq, one_mul]
      nlinarith only [hq, Nat.zero_le (m*m)]
    · have hg2 : 2 ≤ g := by omega
      calc
        _ ≤ (2*m)*m := Nat.mul_le_mul (by omega) hT
        _ = 2*(m*m) := Nat.mul_assoc _ _ _
        _ ≤ _ := Nat.mul_le_mul_right _ hg2
  have hqT : g*(d*w) ≤ d*(g*(m*m)) := by
    rw [he, ← Nat.mul_assoc]
    calc
      _ ≤ (d*(m+T))*T := by
        apply Nat.mul_le_mul_right
        apply le_trans (Nat.mul_le_mul_left _ (Nat.sub_le q 1))
        apply le_trans hql
        rw [Nat.mul_add]
        have := Nat.le_mul_of_pos_left T hd
        omega
      _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h
  rw [Nat.mul_left_comm d g] at hqT
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left hqT hg) hd
theorem shift_trial {m d g q w : ℕ}
    (hm : 42 < m) (hh : 2*m.totient ≤ m+2)
    (hd : 0 < d) (hg : 0 < g) (hgm : g ∣ m) (hgf : g ∣ m.totient)
    (hsmall : g.totient*m.totient ≤ m)
    (hp : q.Prime) (hc : g.Coprime q) (hgd : g.Coprime d) (hqd : q.Coprime d)
    (hdiv : q ∣ d*m+g.totient*m.totient)
    (he : d*w = (q-1)*(g.totient*m.totient)) (hw : m < w) : Good m := by
  let T := g.totient*m.totient
  have hgt : g ∣ T := dvd_mul_of_dvd_right hgf _
  have hgq : g*q ∣ d*m+T := hc.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_add (dvd_mul_of_dvd_right hgm _) hgt) hdiv
  have hw2 : w ≤ m*m := size_shift hm hd hg hsmall (by
    intro heq; simpa [heq] using hh) he hgq
  apply trial (by omega) hw hw2
  have hgn : g ∣ w-m := by
    apply Nat.dvd_sub _ hgm
    apply hgd.dvd_of_dvd_mul_left
    rw [he]
    exact dvd_mul_of_dvd_right hgt _
  have hqn : q ∣ w-m := by
    apply hqd.dvd_of_dvd_mul_left
    apply (Nat.dvd_add_iff_left hdiv).mpr
    have hei : d*(w-m)+(d*m+T) = q*T := by
      rw [← Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel hw.le, he]
      change (q-1)*T+T = q*T
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_le]
    rw [hei]
    exact Nat.dvd_mul_right _ _
  have hphi := Nat.totient_dvd_of_dvd (hc.mul_dvd_of_dvd_of_dvd hgn hqn)
  rw [Nat.totient_mul hc, Nat.totient_prime hp] at hphi
  apply dvd_trans _ (Nat.mul_dvd_mul_left m.totient hphi)
  have hwdiv : w ∣ d*w := Nat.dvd_mul_left _ _
  rw [he] at hwdiv
  rw [show m.totient * (g.totient * (q - 1)) = (q-1)*(g.totient*m.totient) by ring]
  exact hwdiv
structure Obstruction (m : ℕ) : Prop where
  large : 42 < m
  sqfree : Squarefree m
  parity : 2*m.totient ≤ m+2
  four : m < 4*m.totient → ¬4 ∣ (4*m.totient-m).totient
  common : ∀ g : ℕ, g ∣ m → g ∣ m.totient → g.totient*m.totient ≤ m
  shifts : ∀ g d q : ℕ, g ∣ m → g ∣ m.totient → 0 < d → q.Prime →
      g.Coprime q → g.Coprime d → q.Coprime d →
      q ∣ d*m+g.totient*m.totient → d ∣ (q-1)*(g.totient*m.totient) →
      (q-1)*(g.totient*m.totient) ≤ d*m
theorem obstruction_of_failure {m : ℕ} (hm : 42 < m) (hs : Squarefree m)
    (bad : ¬ Good m) : Obstruction m := by
  have hh : 2*m.totient ≤ m+2 := le_of_not_gt fun h => bad (parity_trial m hm h)
  have hcommon : ∀ g : ℕ, g ∣ m → g ∣ m.totient → g.totient*m.totient ≤ m :=
    fun _ hgm hgf => le_of_not_gt fun h => bad (common_trial (by omega) hgm hgf h)
  refine ⟨hm, hs, hh, fun h hd => bad (four_trial hm h hd), hcommon, ?_⟩
  intro g d q hgm hgf hd hp hc hgd hqd hdiv hdvd
  obtain ⟨w, hw⟩ := hdvd
  by_contra! h
  rw [hw] at h
  have hg : 0 < g := Nat.pos_of_dvd_of_pos hgm (by omega)
  exact bad (shift_trial hm hh hd hg hgm hgf (hcommon g hgm hgf) hp hc hgd hqd
    hdiv hw.symm (Nat.lt_of_mul_lt_mul_left h))
end Sun303516
end

/- ShiftCount -/
section
namespace Sun303516
open Nat Finset
theorem power_gap {N L : ℕ} (hN : 0 < N) (hL : 0 < L) (h : ¬ N ∣ L) :
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ ∃ j : ℕ, p^j ∣ N ∧ ¬ p^j ∣ L := by
  rw [← Nat.factorization_prime_le_iff_dvd hN.ne' hL.ne'] at h
  push Not at h
  obtain ⟨p,hp,hbad⟩ := h
  refine ⟨p,hp,(hp.dvd_iff_one_le_factorization hN.ne').mpr (by omega),
    N.factorization p, (hp.pow_dvd_iff_le_factorization hN.ne').mpr le_rfl, ?_⟩
  exact fun hf => not_le.mpr hbad ((hp.pow_dvd_iff_le_factorization hL.ne').mp hf)
private theorem power_separates {x y d e p L : ℕ} (hc : x.Coprime y)
    (hL : d-e ∣ L) (hpd : p ∣ d*x+y)
    (hd : ∃ i : ℕ, p^i ∣ d*x+y ∧ ¬ p^i ∣ L)
    (he : ∃ j : ℕ, p^j ∣ e*x+y ∧ ¬ p^j ∣ L) : False := by
  have hpc : p.Coprime x := Nat.Coprime.of_dvd_left hpd
    ((Nat.coprime_mul_right_add_left y x d).mpr hc.symm)
  obtain ⟨i,hi,hiL⟩ := hd
  obtain ⟨j,hj,hjL⟩ := he
  have hm : p^(min i j) ∣ (d-e)*x := by
    rw [Nat.sub_mul, ← Nat.add_sub_add_right (d*x) y (e*x)]
    exact Nat.dvd_sub (dvd_trans (Nat.pow_dvd_pow _ (min_le_left _ _)) hi)
      (dvd_trans (Nat.pow_dvd_pow _ (min_le_right _ _)) hj)
  have hb := dvd_trans ((hpc.pow_left _).dvd_of_dvd_mul_right hm) hL
  rcases le_total i j with hle|hge
  · rw [min_eq_left hle] at hb
    exact hiL hb
  · rw [min_eq_right hge] at hb
    exact hjL hb
theorem distinct_shift_primes {x y L : ℕ} (hc : x.Coprime y) (hp : 0 < L)
    (S : Finset ℕ) (hg : ∀ d ∈ S, L < d*x+y)
    (hgap : ∀ d ∈ S, ∀ e ∈ S, e < d → d-e ∣ L) :
    ∃ f : ℕ → ℕ, Set.InjOn f S ∧ ∀ d ∈ S, (f d).Prime ∧ f d ∣ d*x+y := by
  have hS : ∀ d : ℕ, ∃ p : ℕ, d ∈ S →
      p.Prime ∧ p ∣ d*x+y ∧ ∃ j : ℕ, p^j ∣ d*x+y ∧ ¬ p^j ∣ L := by
    intro d
    by_cases hd : d ∈ S
    · have hx := hg d hd
      obtain ⟨p,h1,h2,h3⟩ := power_gap (lt_trans hp hx) hp
        (fun h => not_le.mpr hx (Nat.le_of_dvd hp h))
      exact ⟨p,fun _ => ⟨h1,h2,h3⟩⟩
    · exact ⟨0,fun h => False.elim (hd h)⟩
  choose f hf using hS
  refine ⟨f, ?_, fun d hd => ⟨(hf d hd).1,(hf d hd).2.1⟩⟩
  intro d hd e he heq
  have hd' := hf d hd
  have he' := hf e he
  rw [heq] at hd'
  rcases lt_trichotomy d e with h|h|h
  · exact False.elim (power_separates hc (hgap e he d hd h) he'.2.1 he'.2.2 hd'.2.2)
  · exact h
  · exact False.elim (power_separates hc (hgap d hd e he h) hd'.2.1 hd'.2.2 he'.2.2)
def shortDivisors (F T : ℕ) := F.divisors.filter (· ≤ T)
theorem Obstruction.prime_bound {m : ℕ} (h : Obstruction m)
    {d q : ℕ} (hd : 0 < d) (hdF : d ∣ m.totient)
    (hp : q.Prime) (hq : q ∣ d*m+m.totient) :
    (q-1)*m.totient ≤ d*m := by
  by_cases hdiv : q ∣ d
  · have hle : q-1 ≤ d := le_trans (Nat.sub_le _ _) (Nat.le_of_dvd hd hdiv)
    exact Nat.mul_le_mul hle (Nat.totient_le m)
  · have hq1 : q ∣ d*m+(1:ℕ).totient*m.totient := by simpa using hq
    have hd1 : d ∣ (q-1)*((1:ℕ).totient*m.totient) := by
      simpa using (dvd_mul_of_dvd_right hdF (q-1))
    simpa using h.shifts 1 d q (one_dvd _) (one_dvd _) hd hp
      (Nat.coprime_one_left _) (Nat.coprime_one_left _)
      (hp.coprime_iff_not_dvd.mpr hdiv) hq1 hd1
theorem Obstruction.count {m T : ℕ} (h : Obstruction m)
    (hs : T.factorial ≤ m / Nat.gcd m m.totient) :
    (shortDivisors m.totient T).card ≤ (T*m/m.totient+1).primeCounting := by
  let g := m.gcd m.totient
  let x := m/g
  let y := m.totient/g
  have hm : 0 < m := lt_trans (by decide : 0 < 42) h.large
  have hF := Nat.totient_pos.mpr hm
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have hx : g*x = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hy : g*y = m.totient := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hypos : 0 < y := Nat.pos_of_dvd_of_pos (dvd_mul_left _ _ |>.trans (dvd_of_eq hy)) hF
  have hc : x.Coprime y := Nat.coprime_div_gcd_div_gcd hg
  let S := shortDivisors m.totient T
  have hmemb : ∀ d ∈ S, 0 < d ∧ d ∣ m.totient ∧ d ≤ T := by
    intro d hd
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hd
    have h3 := (Nat.mem_divisors.mp h1).1
    exact ⟨Nat.pos_of_dvd_of_pos h3 hF,h3,h2⟩
  have hb : ∀ d ∈ S, T.factorial < d*x+y := by
    intro d hd
    have hxle : T.factorial ≤ x := hs
    have := Nat.le_mul_of_pos_left x (hmemb d hd).1
    omega
  have hgap : ∀ d ∈ S, ∀ e ∈ S, e < d → d-e ∣ T.factorial := by
    intro d hd e _ he
    exact Nat.dvd_factorial (Nat.sub_pos_of_lt he)
      (le_trans (Nat.sub_le _ _) (hmemb d hd).2.2)
  obtain ⟨f,hfi,hfd⟩ := distinct_shift_primes hc (Nat.factorial_pos T) S hb hgap
  rw [← Nat.primesLE_card_eq_primeCounting]
  refine Finset.card_le_card_of_injOn f ?_ hfi
  intro d hd
  obtain ⟨hp,hq⟩ := hfd d hd
  obtain ⟨hpos,hdiv,hle⟩ := hmemb d hd
  have hf : f d ∣ d*m+m.totient := by
    have hgm : g*(d*x+y) = d*m+m.totient := by
      rw [Nat.mul_add, Nat.mul_left_comm, hx, hy]
    rw [← hgm]
    exact dvd_mul_of_dvd_right hq _
  have hu : (f d-1)*m.totient ≤ T*m := le_trans
    (h.prime_bound hpos hdiv hp hf) (Nat.mul_le_mul_right _ hle)
  have := (Nat.le_div_iff_mul_le hF).mpr hu
  exact Nat.mem_primesLE.mpr ⟨by omega,hp⟩
end Sun303516
end

/- Ratio -/
section
namespace Sun303516
open Finset Nat
theorem two_power {m k : ℕ} (ho : Odd m) (hk : k ≤ m.primeFactors.card) :
    2^k ∣ m.totient := by
  have each (p : ℕ) (hp : p ∈ m.primeFactors) : 2 ∣ p-1 := by
    have prime := Nat.prime_of_mem_primeFactors hp
    have ne : p ≠ 2 := by
      intro e
      exact ho.not_two_dvd_nat (e ▸ Nat.dvd_of_mem_primeFactors hp)
    rw [← Nat.totient_prime prime]
    exact (Nat.totient_even (by have := prime.two_le; omega : 2 < p)).two_dvd
  have dv := Finset.prod_dvd_prod_of_dvd (fun _ : ℕ => 2) (fun p => p-1) each
  rw [Finset.prod_const] at dv
  rw [Nat.totient_eq_div_primeFactors_mul]
  exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow 2 hk) dv) _
def prefixNum (p : ℕ → ℕ) (k : ℕ) := ∏ i ∈ range k, p i
def prefixDen (p : ℕ → ℕ) (k : ℕ) := ∏ i ∈ range k, (p i - 1)
theorem rank_compare (P : ℕ → Prop) [DecidablePred P] (p : ℕ → ℕ) (K : ℕ)
    (hlo : ∀ i : Fin K, 2 ≤ p i.val)
    (rank : ∀ i : Fin K, ((range (p i.val)).filter P).card ≤ i.val)
    (S : Finset ℕ) (pr : ∀ q ∈ S, P q) (few : S.card ≤ K) :
    prefixDen p S.card * (∏ q ∈ S,q) ≤ prefixNum p S.card * (∏ q ∈ S,(q-1)) := by
  induction S using Finset.induction_on_max with
  | empty => simp [prefixNum,prefixDen]
  | insert q S top ih =>
    have nq : q ∉ S := fun h => (top q h).false
    rw [Finset.card_insert_of_notMem nq] at few ⊢
    have hq := pr q (Finset.mem_insert_self ..)
    have sub (r : ℕ) (hr : r ∈ S) := pr r (Finset.mem_insert_of_mem hr)
    have le : p S.card ≤ q := by
      by_contra! lt
      have hs : insert q S ⊆ (range (p S.card)).filter P := by
        intro x hx
        refine mem_filter.mpr ⟨mem_range.mpr ?_,pr x hx⟩
        rcases mem_insert.mp hx with rfl|h
        · exact lt
        · exact lt_trans (top x h) lt
      have hb := (card_le_card hs).trans (rank ⟨S.card,few⟩)
      rw [card_insert_of_notMem nq] at hb
      exact Nat.not_succ_le_self _ hb
    have lo : 2 ≤ p S.card := hlo ⟨S.card,few⟩
    have step : (p S.card-1)*q ≤ p S.card*(q-1) := by
      rw [Nat.sub_mul,Nat.mul_sub,one_mul,mul_one]
      omega
    have data := Nat.mul_le_mul (ih sub (by omega)) step
    rw [mul_mul_mul_comm (prefixDen p S.card),mul_mul_mul_comm (prefixNum p S.card)] at data
    rw [show prefixNum p (S.card+1)=prefixNum p S.card*p S.card by unfold prefixNum; rw [Finset.prod_range_succ],
        show prefixDen p (S.card+1)=prefixDen p S.card*(p S.card-1) by unfold prefixDen; rw [Finset.prod_range_succ],
        Finset.prod_insert nq, Finset.prod_insert nq, mul_comm q, mul_comm (q-1)]
    exact data
theorem ratio_compare (P : ℕ → Prop) [DecidablePred P] (p : ℕ → ℕ) (K a b : ℕ)
    (hlo : ∀ i : Fin K, 2 ≤ p i.val)
    (rank : ∀ i : Fin K, ((range (p i.val)).filter P).card ≤ i.val)
    (hstrict : ∀ i : Fin (K+1), a*prefixNum p i.val < b*prefixDen p i.val)
    {m : ℕ} (hm : 0 < m) (pr : ∀ q ∈ m.primeFactors, P q) (few : m.primeFactors.card ≤ K) :
    a*m < b*m.totient := by
  have ratio := rank_compare P p K hlo rank m.primeFactors pr few
  have strict : a*prefixNum p m.primeFactors.card < b*prefixDen p m.primeFactors.card :=
    hstrict ⟨_,Nat.lt_succ_of_le few⟩
  have pos := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd m) hm
  have scaled := Nat.mul_le_mul_left m ratio
  rw [← mul_assoc,mul_comm m (prefixDen _ _),mul_assoc,← mul_assoc m,mul_comm m (prefixNum _ _),
      mul_assoc,← Nat.totient_mul_prod_primeFactors] at scaled
  have rel := Nat.le_of_mul_le_mul_right (by simpa only [mul_assoc] using scaled :
      prefixDen p m.primeFactors.card * m * (∏ t ∈ m.primeFactors,t) ≤
      prefixNum p m.primeFactors.card * m.totient * (∏ t ∈ m.primeFactors,t)) pos
  have t := Nat.mul_lt_mul_of_pos_right strict (Nat.totient_pos.mpr hm)
  have ha := Nat.mul_le_mul_left a rel
  rw [← mul_assoc a (prefixNum ..)] at ha
  have h := lt_of_le_of_lt ha t
  rw [Nat.mul_left_comm a, mul_assoc, Nat.mul_left_comm b] at h
  exact Nat.lt_of_mul_lt_mul_left h
theorem oddFactor {m q : ℕ} (ho : Odd m) (hq : q ∈ m.primeFactors) :
    q.Prime ∧ q≠2 :=
  ⟨Nat.prime_of_mem_primeFactors hq,
    fun e => ho.not_two_dvd_nat (e ▸ Nat.dvd_of_mem_primeFactors hq)⟩
set_option maxRecDepth 16384 in
theorem ratio_seven {m : ℕ} (ho : Odd m)
    (few : m.primeFactors.card ≤ 7) : 2*m < 6*m.totient := by
  apply ratio_compare (fun q => (q.Prime ∧ q≠2))
    (fun i => #[3,5,7,11,13,17,19][i]!) 7 2 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ho.pos _ few
  exact fun q hq => oddFactor ho hq
set_option maxRecDepth 16384 in
theorem ratio_twelve {m : ℕ} (ho : Odd m)
    (few : m.primeFactors.card ≤ 12) : 2*m < 7*m.totient := by
  apply ratio_compare (fun q => (q.Prime ∧ q≠2))
    (fun i => #[3,5,7,11,13,17,19,23,29,31,37,41][i]!) 12 2 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ho.pos _ few
  exact fun q hq => oddFactor ho hq
set_option maxRecDepth 16384 in
theorem ratio_noThree {m : ℕ} (ho : Odd m)
    (hr : ∀ q ∈ m.primeFactors, q≠3)
    (few : m.primeFactors.card ≤ 6) : 1*m < 2*m.totient := by
  apply ratio_compare (fun q => (q.Prime ∧ q≠2) ∧ q≠3)
    (fun i => #[5,7,11,13,17,19][i]!) 6 1 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ho.pos _ few
  exact fun q hq => ⟨oddFactor ho hq,hr q hq⟩
set_option maxRecDepth 16384 in
theorem ratio_noThreeFive {m : ℕ} (ho : Odd m)
    (hr : ∀ q ∈ m.primeFactors, q≠3 ∧ q≠5)
    (few : m.primeFactors.card ≤ 7) : 1*m < 2*m.totient := by
  apply ratio_compare (fun q => (q.Prime ∧ q≠2) ∧ q≠3 ∧ q≠5)
    (fun i => #[7,11,13,17,19,23,29][i]!) 7 1 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ho.pos _ few
  exact fun q hq => ⟨oddFactor ho hq,hr q hq⟩
set_option maxRecDepth 16384 in
theorem ratio_noFive {m : ℕ} (ho : Odd m)
    (hr : ∀ q ∈ m.primeFactors, q≠5)
    (few : m.primeFactors.card ≤ 7) : 2*m < 5*m.totient := by
  apply ratio_compare (fun q => (q.Prime ∧ q≠2) ∧ q≠5)
    (fun i => #[3,7,11,13,17,19,23][i]!) 7 2 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ho.pos _ few
  exact fun q hq => ⟨oddFactor ho hq,hr q hq⟩
set_option maxRecDepth 16384 in
theorem ratio_noFiveThree {m : ℕ} (ho : Odd m)
    (hr : ∀ q ∈ m.primeFactors, q≠5)
    (few : m.primeFactors.card ≤ 3) : 1*m < 2*m.totient := by
  apply ratio_compare (fun q => (q.Prime ∧ q≠2) ∧ q≠5)
    (fun i => #[3,7,11][i]!) 3 1 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ho.pos _ few
  exact fun q hq => ⟨oddFactor ho hq,hr q hq⟩
set_option maxRecDepth 16384 in
theorem ratio_noFiveMod {m : ℕ} (ho : Odd m)
    (hr : ∀ q ∈ m.primeFactors, q≠5 ∧ ¬3 ∣ q-1)
    (few : m.primeFactors.card ≤ 7) : 1*m < 2*m.totient := by
  apply ratio_compare (fun q => (q.Prime ∧ q≠2) ∧ q≠5 ∧ ¬3 ∣ q-1)
    (fun i => #[3,11,17,23,29,41,47][i]!) 7 1 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ho.pos _ few
  exact fun q hq => ⟨oddFactor ho hq,hr q hq⟩
set_option maxRecDepth 16384 in
theorem ratio_noMod {m : ℕ} (ho : Odd m)
    (hr : ∀ q ∈ m.primeFactors, q≠3 ∧ ¬3 ∣ q-1)
    (few : m.primeFactors.card ≤ 6) : 3*m < 5*m.totient := by
  apply ratio_compare (fun q => (q.Prime ∧ q≠2) ∧ q≠3 ∧ ¬3 ∣ q-1)
    (fun i => #[5,11,17,23,29,41][i]!) 6 3 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ho.pos _ few
  exact fun q hq => ⟨oddFactor ho hq,hr q hq⟩
set_option maxRecDepth 16384 in
theorem ratio_one {m : ℕ} (ho : Odd m)
    (few : m.primeFactors.card ≤ 1) : 1*m < 2*m.totient := by
  apply ratio_compare (fun q => (q.Prime ∧ q≠2))
    (fun i => #[3][i]!) 1 1 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ho.pos _ few
  exact fun q hq => oddFactor ho hq
end Sun303516
end

/- EvenSmall -/
section
namespace SunEven
open Finset
open Sun303516
private theorem two_power {m k : ℕ} (ho : Odd m) (hk : k ≤ m.primeFactors.card) :
    2^k ∣ m.totient := by
  have each (p : ℕ) (hp : p ∈ m.primeFactors) : 2 ∣ p-1 := by
    have prime := Nat.prime_of_mem_primeFactors hp
    have ne : p ≠ 2 := by
      intro e
      exact ho.not_two_dvd_nat (e ▸ Nat.dvd_of_mem_primeFactors hp)
    rw [← Nat.totient_prime prime]
    exact (Nat.totient_even (by have := prime.two_le; omega : 2 < p)).two_dvd
  have dv := Finset.prod_dvd_prod_of_dvd (fun _ : ℕ => 2) (fun p => p-1) each
  rw [Finset.prod_const] at dv
  rw [Nat.totient_eq_div_primeFactors_mul]
  exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow 2 hk) dv) _
private theorem residue (x e : ℕ) (hx : x%2 = 1) :
    (x^e)%8 = if e%2 = 0 then 1 else x%8 := by
  have sq : x*x%8 = 1 := by
    rw [Nat.mul_mod]
    have : x%8 = 1 ∨ x%8 = 3 ∨ x%8 = 5 ∨ x%8 = 7 := by omega
    rcases this with h | h | h | h <;> rw [h]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases he : e%2 = 0
    · rw [if_pos he, if_neg (by omega : (e+1)%2 ≠ 0), one_mul, Nat.mod_mod]
    · rw [if_neg he, if_pos (by omega : (e+1)%2 = 0), ← Nat.mul_mod, sq]
private theorem smooth (A B w : ℕ) (positive : 0 < w)
    (factors : ∀ p : ℕ, p.Prime → p ∣ w → p = A ∨ p = B) :
    ∃ b c : ℕ, w = A^b*B^c := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    by_cases one : w = 1
    · exact ⟨0, 0, by simpa⟩
    obtain ⟨p, hp, dvd⟩ := Nat.exists_prime_and_dvd one
    have dich := factors p hp dvd
    obtain ⟨t, rfl⟩ := dvd
    have pos : 0 < t := Nat.pos_of_mul_pos_left positive
    have lt : t < p*t := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt pos
    obtain ⟨b, c, he⟩ := ih t lt pos (fun q hq d => factors q hq (dvd_mul_of_dvd_right d _))
    rcases dich with e | e
    · exact ⟨b+1, c, by rw [he, e, pow_succ]; ring⟩
    · exact ⟨b, c+1, by rw [he, e, pow_succ]; ring⟩
private theorem period {M k : ℕ} (t n : ℕ) (h : t^k ≡ 1 [MOD M]) :
    t^(n%k) ≡ t^n [MOD M] := by
  have r := ((h.pow (n/k)).symm).mul_left (t^(n%k))
  rw [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at r
  exact r
private def M : Nat := 32*13*31*41*61
private def possible (X Y k t m : Nat) : Prop :=
  ∃ r : Fin k, (X+6*t^r.val)%m = 3*Y%m
private instance (X Y k t m : Nat) : Decidable (possible X Y k t m) := by
  unfold possible
  infer_instance
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem sieveFour :
    ∀ a b : Fin 60,
      let X := 9^a.val
      let Y := 5*25^b.val
      X%13 ≠ 2*Y%13 →
      (X%7 = 3*Y%7 ∨ X%11 = 3*Y%11) →
      possible X Y 4 121 32 →
      possible X Y 30 49 403 →
      possible X Y 60 49 533 →
      possible X Y 30 49 61 →
      ∀ u v : Fin 60, (X+6*49^u.val*121^v.val)%M ≠ (3*Y)%M := by
  decide +kernel
private def N : Nat := 16*13*19*37
set_option maxHeartbeats 0 in
private theorem sieveTwo :
    ∀ a b u : Fin 18,
      let X := 3*9^a.val
      let Y := 20*25^b.val
      X%13 ≠ 2*Y%13 → (X+33*121^u.val)%N ≠ (3*Y)%N := by
  decide +kernel
private theorem sieve2 (a b u s : ℕ) (no13 : ¬ 13 ∣ s)
    (eq : 3*9^a+33*121^u = 3*(20*25^b)) (sum : s+3*9^a = 2*(20*25^b)) :
    False := by
  have x := (period (M := N) (k := 18) 9 a (by decide)).mul_left 3
  have y := (period (M := N) (k := 18) 25 b (by decide)).mul_left 20
  have z := (period (M := N) (k := 18) 121 u (by decide)).mul_left 33
  have n13 : 13 ∣ N := by decide
  have ne : 3*9^(a%18)%13 ≠ (2*(20*25^(b%18)))%13 := by
    intro con
    have h := ((x.of_dvd n13).symm.trans con).trans ((y.mul_left 2).of_dvd n13)
    rw [← sum] at h
    unfold Nat.ModEq at h
    omega
  have e := x.add z
  rw [eq] at e
  exact sieveTwo ⟨a%18,by omega⟩ ⟨b%18,by omega⟩ ⟨u%18,by omega⟩ ne
    (e.trans (y.mul_left 3).symm)
private theorem sieve4 (a b u v s : ℕ) (no13 : ¬ 13 ∣ s)
    (eq : 9^a+6*49^u*121^v = 3*(5*25^b)) (sum : s+9^a = 2*(5*25^b))
    (large : 1 < 49^u*121^v) : False := by
  have x := period (M := 77*M) (k := 60) 9 a (by decide)
  have y := (period (M := 77*M) (k := 60) 25 b (by decide)).mul_left 5
  let X := 9^(a%60)
  let Y := 5*25^(b%60)
  have ne : X%13 ≠ (2*Y)%13 := by
    intro con
    have h := ((x.of_dvd (show 13 ∣ 77*M by decide)).symm.trans con).trans
      ((y.mul_left 2).of_dvd (show 13 ∣ 77*M by decide))
    rw [← sum] at h
    unfold Nat.ModEq at h
    omega
  have match_p (p : ℕ) (dv : p ∣ 77*M) (use : p ∣ 6*49^u*121^v) : X%p = 3*Y%p := by
    have z := Nat.modEq_zero_iff_dvd.mpr use
    have t := (x.of_dvd dv).add z.symm
    rw [add_zero, eq] at t
    exact t.trans ((y.mul_left 3).of_dvd dv).symm
  have flag : X%7 = 3*Y%7 ∨ X%11 = 3*Y%11 := by
    by_cases h : u = 0
    · have hv : v ≠ 0 := by intro e; rw [e,h] at large; norm_num at large
      exact Or.inr (match_p 11 (by decide) (dvd_mul_of_dvd_right
        (dvd_pow (by decide : 11 ∣ 121) hv) _))
    · exact Or.inl (match_p 7 (by decide) (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow (by decide : 7 ∣ 49) h) _) _))
  have test (k t m : ℕ) (pos : 0 < k) (dv : m ∣ 77*M) (per : t^k ≡ 1 [MOD m])
      (i j : ℕ) (hi : t^i ≡ 49 [MOD m]) (hj : t^j ≡ 121 [MOD m]) : possible X Y k t m := by
    refine ⟨⟨(i*u+j*v)%k, Nat.mod_lt _ pos⟩, ?_⟩
    have term := (hi.pow u).mul (hj.pow v)
    rw [← pow_mul, ← pow_mul, ← pow_add] at term
    have z := ((period t _ per).trans term).mul_left 6
    rw [← mul_assoc 6 (49^u)] at z
    have e := (x.of_dvd dv).add z
    rw [eq] at e
    exact e.trans ((y.mul_left 3).of_dvd dv).symm
  have dm : M ∣ 77*M := dvd_mul_left _ _
  have zz := ((period (M := M) (k := 60) 49 u (by decide)).mul_left 6).mul
    (period (M := M) (k := 60) 121 v (by decide))
  have endEq := (x.of_dvd dm).add zz
  rw [eq] at endEq
  exact sieveFour ⟨a%60,by omega⟩ ⟨b%60,by omega⟩ ne flag
    (test 4 121 32 (by decide) (by decide) (by decide) 2 1 (by decide) (by decide))
    (test 30 49 403 (by decide) (by decide) (by decide) 1 11 (by decide) (by decide))
    (test 60 49 533 (by decide) (by decide) (by decide) 1 17 (by decide) (by decide))
    (test 30 49 61 (by decide) (by decide) (by decide) 1 15 (by decide) (by decide))
    ⟨u%60,by omega⟩ ⟨v%60,by omega⟩ (endEq.trans ((y.mul_left 3).of_dvd dm).symm)
private theorem parity3 (p i : ℕ) (hp : p%3 = 2) :
    p^i%3 = if i%2 = 0 then 1 else 2 := by
  have sq : p^2 ≡ 1 [MOD 3] := by
    rw [pow_two]
    change p*p%3 = 1%3
    rw [Nat.mul_mod,hp]
  have h := period p i sq
  unfold Nat.ModEq at h
  rw [← h]
  by_cases even : i%2 = 0
  · simp [even]
  · rw [if_neg even, show i%2 = 1 by omega, pow_one,hp]
private theorem rem3_one (p i : ℕ) (hp : p%3 = 1) : p^i%3 = 1 := by
  have h : p ≡ 1 [MOD 3] := hp
  have q := h.pow i
  rw [one_pow] at q
  exact q
private theorem odd_part (s E a b c : ℕ)
    (no13 : ¬ 13 ∣ s) (big : 3 ≤ a) (ao : a%2 = 1)
    (eq : 3^a+E = 3*(2^b*5^c)) (sum : s+3^a = 2*(2^b*5^c))
    (rem : (2^b*5^c)%3 = 2) (odd : E%2 = 1)
    (small : ∀ p : ℕ, p.Prime → p ∣ E → p ≤ 12) : False := by
  have dv9 : 9 ∣ 3^a := pow_dvd_pow 3 (by omega : 2 ≤ a)
  let T := E/3
  have et : E = 3*T := by dsimp [T]; omega
  have remT : T%3 = 2 := by omega
  have par : (b%2 = 0 ∧ c%2 = 1) ∨ (b%2 = 1 ∧ c%2 = 0) := by
    rw [Nat.mul_mod, parity3 2 b (by decide), parity3 5 c (by decide)] at rem
    split_ifs at rem <;> norm_num at rem <;> omega
  have red (p : ℕ) (pr : p.Prime) (d : p ∣ T) :
      (p = 7 ∧ b%2 = 1) ∨ (p = 11 ∧ b%2 = 0) := by
    have de : p ∣ E := by rw [et]; exact dvd_mul_of_dvd_right d _
    have hi := small p pr de
    have no2 : p ≠ 2 := by rintro rfl; omega
    have no3 : p ≠ 3 := by rintro rfl; omega
    have test : ∀ q : Fin 13, q.val.Prime → q.val ≠ 2 → q.val ≠ 3 →
        ∀ i j : Fin q.val, i.val ≠ 0 →
        (i.val^2%q.val = (5*j.val^2)%q.val → q.val = 11) ∧
        (i.val^2%q.val = (2*j.val^2)%q.val → q.val = 7) := by decide +kernel
    let X := 3^(a/2)
    let Y := 2^(b/2)*5^(c/2)
    have nx : X%p ≠ 0 := by
      intro h
      exact no3 ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 3)).mp
        (pr.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h)))
    have rule := test ⟨p,by omega⟩ pr no2 no3 ⟨X%p,Nat.mod_lt _ pr.pos⟩
      ⟨Y%p,Nat.mod_lt _ pr.pos⟩ nx
    have ee : 3^a = 3*X^2 := by
      dsimp [X]
      rw [← pow_mul, ← pow_succ', show a/2*2+1 = a by omega]
    have sumT : X^2+T = 2^b*5^c := by omega
    have con : X^2 ≡ 2^b*5^c [MOD p] := by
      have e := (Nat.ModEq.refl (X^2)).add (Nat.modEq_zero_iff_dvd.mpr d)
      rw [sumT,add_zero] at e
      exact e.symm
    have lift (k : ℕ) (h : 2^b*5^c = k*Y^2) :
        (X%p)^2%p = (k*(Y%p)^2)%p := by
      rw [h] at con
      exact ((Nat.mod_modEq X p).pow 2).trans
        (con.trans (((Nat.mod_modEq Y p).pow 2).mul_left k).symm)
    rcases par with l | r
    · refine Or.inr ⟨rule.1 (lift 5 ?_),l.1⟩
      dsimp [Y]
      rw [mul_pow, ← pow_mul, ← pow_mul, show b/2*2 = b by omega,
        show 5^c = 5*5^(c/2*2) by rw [← pow_succ',show c/2*2+1=c by omega]]
      ring
    · refine Or.inl ⟨rule.2 (lift 2 ?_),r.1⟩
      dsimp [Y]
      rw [mul_pow, ← pow_mul, ← pow_mul, show c/2*2 = c by omega,
        show 2^b = 2*2^(b/2*2) by rw [← pow_succ',show b/2*2+1=b by omega]]
      ring
  have t : T = 11^T.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro p pr d
    rcases red p pr d with h | h
    · have seven : T = 7^T.primeFactorsList.length := by
        apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
        intro q pq dq
        rcases red q pq dq with l | r <;> omega
      have h7 := rem3_one 7 T.primeFactorsList.length (by decide)
      rw [← seven] at h7
      omega
    · exact h.1
  let j := T.primeFactorsList.length
  have t' : T = 11^j := t
  have jo : j%2 = 1 := by
    have r := parity3 11 j (by decide)
    rw [← t'] at r
    split at r <;> omega
  have evenb : b%2 = 0 := by
    have l := red 11 (by decide) (by rw [t']; exact dvd_pow_self _ (by omega))
    omega
  have e8 := residue 11 j (by decide)
  have a8 := residue 3 a (by decide)
  rw [← t'] at e8
  rw [if_neg (by omega : j%2 ≠ 0)] at e8
  rw [if_neg (by omega : a%2 ≠ 0)] at a8
  have eqb : b = 2 := by
    by_cases g : 3 ≤ b
    · have h8 : 8 ∣ 2^b*5^c := dvd_mul_of_dvd_left (pow_dvd_pow 2 g) _
      omega
    have h5 := residue 5 c (by decide)
    by_cases z : b = 0
    · rw [z,pow_zero,one_mul] at eq
      split at h5 <;> omega
    omega
  have hx : 3^a = 3*9^(a/2) := by
    rw [show 9 = (3:ℕ)^2 by decide, ← pow_mul, ← pow_succ', show 2*(a/2)+1 = a by omega]
  have hy : 2^b*5^c = 20*25^(c/2) := by
    rw [eqb, show 25 = (5:ℕ)^2 by decide, ← pow_mul,
      show 5^c = 5*5^(2*(c/2)) by rw [← pow_succ',show 2*(c/2)+1=c by omega]]
    ring
  have ht : E = 33*121^(j/2) := by
    rw [et,t', show 121 = (11:ℕ)^2 by decide, ← pow_mul,
      show 11^j = 11*11^(2*(j/2)) by rw [← pow_succ',show 2*(j/2)+1=j by omega]]
    ring
  exact sieve2 (a/2) (c/2) (j/2) s no13 (by omega) (by omega)
private theorem even_part (s E a c : ℕ)
    (no13 : ¬ 13 ∣ s) (big : 2 ≤ a) (ae : a%2 = 0) (co : c%2 = 1)
    (eq : 3^a+E = 3*5^c) (sum : s+3^a = 2*5^c)
    (large : 6 < E) (small : ∀ p : ℕ, p.Prime → p ∣ E → p ≤ 12) : False := by
  have a8 := residue 3 a (by decide)
  have c8 := residue 5 c (by decide)
  rw [if_pos ae] at a8
  rw [if_neg (by omega : c%2 ≠ 0)] at c8
  have dv9 : 9 ∣ 3^a := pow_dvd_pow 3 big
  have c3 := parity3 5 c (by decide)
  rw [if_neg (by omega : c%2 ≠ 0)] at c3
  let T := E/6
  have factor : E = 6*T := by dsimp [T]; omega
  have t3 : T%3 = 1 := by omega
  have t4 : T%4 = 1 := by omega
  have facts (p : ℕ) (pr : p.Prime) (dp : p ∣ T) : p = 7 ∨ p = 11 := by
    have de : p ∣ E := by rw [factor]; exact dvd_mul_of_dvd_right dp _
    have hi := small p pr de
    have n2 : p ≠ 2 := by rintro rfl; omega
    have n3 : p ≠ 3 := by rintro rfl; omega
    have n5 : p ≠ 5 := by
      rintro rfl
      have dy : 5 ∣ 5^c := dvd_pow_self 5 (by omega)
      have dx : 5 ∣ 3^a := by omega
      exact (by decide : ¬ 5 ∣ 3) (pr.dvd_of_dvd_pow dx)
    exact (by decide : ∀ r : Fin 13, r.val.Prime → r.val ≠ 2 → r.val ≠ 3 → r.val ≠ 5 →
      r.val = 7 ∨ r.val = 11) ⟨p,by omega⟩ pr n2 n3 n5
  obtain ⟨u,v,ht⟩ := smooth 7 11 T (by omega) facts
  have ve : v%2 = 0 := by
    rw [ht,Nat.mul_mod,rem3_one 7 u (by decide),parity3 11 v (by decide)] at t3
    split at t3 <;> omega
  have ue : u%2 = 0 := by
    have t8 : T%8 = 1 ∨ T%8 = 5 := by omega
    rw [ht, Nat.mul_mod, residue 7 u (by decide), residue 11 v (by decide), if_pos ve] at t8
    split at t8 <;> omega
  have hx : 3^a = 9^(a/2) := by
    rw [show 9 = (3:ℕ)^2 by decide, ← pow_mul, show 2*(a/2)=a by omega]
  have hy : 5^c = 5*25^(c/2) := by
    rw [show 25 = (5:ℕ)^2 by decide, ← pow_mul, ← pow_succ', show 2*(c/2)+1=c by omega]
  have hT : T = 49^(u/2)*121^(v/2) := by
    rw [ht, show 49 = (7:ℕ)^2 by decide, show 121 = (11:ℕ)^2 by decide, ← pow_mul, ← pow_mul,
      show 2*(u/2) = u by omega,show 2*(v/2) = v by omega]
  apply sieve4 (a/2) (c/2) (u/2) (v/2) s no13
  · rw [mul_assoc 6, ← hT]
    omega
  · omega
  · rw [← hT]
    omega
private structure Bad (m : ℕ) : Prop where
  high : 42 < m
  lt : m < 4*m.totient
  first : ∀ p ∈ (m+m.totient).primeFactors, (p-1)*m.totient ≤ m
  second : ∀ k : ℕ, (2*k+1).Prime → 2*k+1 ∣ 2*m+m.totient → k*m.totient ≤ m
  obs : Obstruction m
private theorem Bad.four {m : ℕ} (h : Bad m) : ¬ 4 ∣ (4*m.totient-m).totient :=
  h.obs.four h.lt
private theorem Bad.big_prime {m p : ℕ} (h : Bad m) (lt : m < 3*m.totient)
    (four : 4 ∣ m.totient) (pr : p.Prime) (dv : p ∣ m+m.totient/4) : p ≤ 12 := by
  by_contra! big
  have dv' : p ∣ 4*m+m.totient := by
    have h4 : p ∣ 4*(m+m.totient/4) := dvd_mul_of_dvd_right dv 4
    rwa [Nat.mul_add,Nat.mul_div_cancel' four] at h4
  have upper := h.obs.prime_bound (by decide) four pr dv'
  have lower := Nat.mul_le_mul_right m.totient (by omega : 12 ≤ p-1)
  omega
private theorem Bad.smooth_first {m p : ℕ} (h : Bad m) (pr : p.Prime)
    (dp : p ∣ m+m.totient) : p = 2 ∨ p = 3 := by
  have high := h.high
  have bound := h.first p (pr.mem_primeFactors dp (by omega))
  have lt := h.lt
  have lo := pr.two_le
  have sm : p-1 < 4 := by
    by_contra! ge
    exact lt.not_ge ((Nat.mul_le_mul_right _ ge).trans bound)
  have ne : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ pr)
  omega
private theorem Bad.smooth_second {m p : ℕ} (h : Bad m) (pr : p.Prime)
    (dp : p ∣ 2*m+m.totient) : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∧ 3*m.totient ≤ m := by
  by_cases eq : p = 2
  · exact Or.inl eq
  have odd := pr.odd_of_ne_two eq
  have hp : 2*(p/2)+1 = p := by have := Nat.odd_iff.mp odd; omega
  have bound := h.second (p/2) (by rwa [hp]) (by rwa [hp])
  have sm : p/2 < 4 := by
    by_contra! ge
    exact h.lt.not_ge ((Nat.mul_le_mul_right _ ge).trans bound)
  have lo := pr.two_le
  by_cases e : p = 7
  · subst p; exact Or.inr (Or.inr (Or.inr ⟨rfl,bound⟩))
  omega
private theorem Bad.squarefree {m s : ℕ} (h : Bad m) (_ho : Odd s) (ds : s ∣ m) :
    Squarefree s := h.obs.sqfree.squarefree_of_dvd ds
private theorem as_prime {s : ℕ} (hs : 1 < s) (sf : Squarefree s)
    (card : s.primeFactors.card ≤ 1) : s.Prime := by
  have prod := Nat.prod_primeFactors_of_squarefree sf
  by_cases hz : s.primeFactors.card = 0
  · rw [Finset.card_eq_zero.mp hz, Finset.prod_empty] at prod
    omega
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : s.primeFactors.card = 1)
  have pr := Nat.prime_of_mem_primeFactors (show p ∈ s.primeFactors by simp [hp])
  rw [hp, Finset.prod_singleton] at prod
  exact prod ▸ pr
private theorem exact_two {s : ℕ} (hs : 1 < s) (ho : Odd s) (sf : Squarefree s)
    (four : 4 ∣ s.totient) (n8 : ¬ 8 ∣ s.totient) :
    s%4 = 1 ∧ (s.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s=p*q ∧ s.totient=(p-1)*(q-1)) := by
  by_cases low : s.primeFactors.card ≤ 1
  · have pr := as_prime hs sf low
    rw [Nat.totient_prime pr] at four
    exact ⟨by omega,Or.inl pr⟩
  have few : s.primeFactors.card ≤ 2 := by
    by_contra! many
    exact n8 (two_power ho (by omega : 3 ≤ s.primeFactors.card))
  obtain ⟨p,q,ne,e⟩ := Finset.card_eq_two.mp (by omega : s.primeFactors.card = 2)
  have hp := Nat.prime_of_mem_primeFactors (show p ∈ s.primeFactors by simp [e])
  have hq := Nat.prime_of_mem_primeFactors (show q ∈ s.primeFactors by simp [e])
  have prod := Nat.prod_primeFactors_of_squarefree sf
  rw [e, Finset.prod_pair ne] at prod
  have phi : s.totient = (p-1)*(q-1) := by
    rw [← prod,Nat.totient_mul ((Nat.coprime_primes hp hq).mpr ne),
        Nat.totient_prime hp,Nat.totient_prime hq]
  have np : ¬ 2 ∣ p := fun h => ho.not_two_dvd_nat (prod ▸ dvd_mul_of_dvd_left h q)
  have nq : ¬ 2 ∣ q := fun h => ho.not_two_dvd_nat (prod ▸ dvd_mul_of_dvd_right h p)
  have n4p : ¬ 4 ∣ p-1 := fun h => n8 (phi.symm ▸ Nat.mul_dvd_mul h (by omega : 2 ∣ q-1))
  have n4q : ¬ 4 ∣ q-1 := fun h => n8 (phi.symm ▸ Nat.mul_dvd_mul (by omega : 2 ∣ p-1) h)
  refine ⟨?_,Or.inr ⟨p,q,hp,hq,prod.symm,phi⟩⟩
  rw [← prod,Nat.mul_mod,show p%4=3 by omega,show q%4=3 by omega]
private theorem prime_from_sum {s m : ℕ} (h : Bad m) (ho : Odd s)
    (four : 4 ∣ s.totient) (dvd : s+s.totient/2 ∣ m+m.totient) :
    ∃ a : ℕ, s+s.totient/2 = 3^a := by
  have n2 := ho.not_two_dvd_nat
  refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
  intro p pr dp
  rcases h.smooth_first pr (dp.trans dvd) with rfl | e
  · omega
  · exact e
private theorem two_not_one {s m : ℕ} (h : Bad m) (hs : 10 < s)
    (ho : Odd s) (ds : s ∣ m) (sum : s+s.totient/2 ∣ m+m.totient)
    (one : 2*s.totient-s = 1) : False := by
  have sf := h.squarefree ho ds
  by_cases four : 4 ∣ s.totient
  · obtain ⟨a,ha⟩ := prime_from_sum h ho four sum
    by_cases eight : 8 ∣ s.totient
    · have p := period (M:=5) (k:=4) 3 a (by decide)
      unfold Nat.ModEq at p
      have even : a%2 = 0 := by
        by_contra no
        rcases (show a%4=1 ∨ a%4=3 by omega) with t | t <;> rw [t] at p <;> norm_num at p <;> omega
      have r := residue 3 a (by decide)
      rw [if_pos even] at r
      omega
    · have e := (exact_two (by omega) ho sf four eight).1
      omega
  · have card : s.primeFactors.card ≤ 1 := by
      by_contra! many
      exact four (two_power ho (by omega : 2 ≤ s.primeFactors.card))
    have pr := as_prime (by omega) sf card
    rw [Nat.totient_prime pr] at one
    omega
private theorem multiple_four {m : ℕ} (h : Bad m) (dv : 4 ∣ m) : False := by
  obtain ⟨s,rfl⟩ := dv
  have high := h.high
  have four := h.four
  have lt := h.lt
  have ev := (Nat.totient_even (by omega : 2 < 4*s)).two_dvd
  rcases Nat.even_or_odd s with he | ho
  · have e := he.two_dvd
    have d8 : 8 ∣ 4*(4*s).totient-4*s := by omega
    have raw := Nat.totient_dvd_of_dvd d8
    rw [show Nat.totient 8 = 4 by decide] at raw
    exact four raw
  · have phi : (4*s).totient = 2*s.totient := by
      rw [show 4*s=2*(2*s) by omega,Nat.totient_two_mul_of_even (by exact even_two_mul _),
        Nat.totient_two_mul_of_odd ho]
    have ge := (Nat.totient_even (by omega : 2 < s)).two_dvd
    let t := 2*s.totient-s
    have notone : t ≠ 1 := by
      apply two_not_one h (by omega) ho (dvd_mul_left _ _)
      exact ⟨4,by omega⟩
    have ot : Odd t := by
      apply Nat.odd_iff.mpr
      have := ho.not_two_dvd_nat
      dsimp [t]
      omega
    have tp : 2 < t := by have := ot.not_two_dvd_nat; omega
    have ee := (Nat.totient_even tp).two_dvd
    rw [show 4*(4*s).totient-4*s = 2*(2*t) by dsimp [t]; omega,
        Nat.totient_two_mul_of_even (even_two_mul t),Nat.totient_two_mul_of_odd ot] at four
    omega
private theorem three_case {s : ℕ} (h : Bad (2*s)) (ho : Odd s)
    (four : 4 ∣ s.totient) (d3 : 3 ∣ s)
    (a : ℕ) (big : 3 ≤ a) (ha : s+s.totient/2=3^a) : False := by
  have high := h.high
  have lt := h.lt
  have phi := Nat.totient_two_mul_of_odd ho
  have sf := h.squarefree ho (dvd_mul_left s 2)
  have no9 := Nat.squarefree_iff_prime_squarefree.mp sf 3 (by decide)
  have d9 : 9 ∣ 3^a := pow_dvd_pow 3 (by omega : 2 ≤ a)
  let t := 2*s.totient-s
  have dt : 3 ∣ t := by dsimp [t]; omega
  have n9 : ¬ 9 ∣ t := by dsimp [t]; omega
  have ht : 0 < t := by dsimp [t]; omega
  have tor : Odd t := by
    apply Nat.odd_iff.mpr
    have := ho.not_two_dvd_nat
    dsimp [t]
    omega
  have no4 : ¬ 4 ∣ t.totient := by
    have nd := h.four
    rw [show 4*(2*s).totient-2*s=2*t by dsimp [t]; omega, Nat.totient_two_mul_of_odd tor] at nd
    exact nd
  have eq : t = 3 := by
    obtain ⟨v,ev⟩ := dt
    by_contra ne
    have not3 : ¬ 3 ∣ v := by omega
    have vodd : ¬ 2 ∣ v := by have := tor.not_two_dvd_nat; omega
    have vbig : 2 < v := by omega
    rw [ev,Nat.totient_mul ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr not3),
        show Nat.totient 3=2 by decide] at no4
    have := (Nat.totient_even vbig).two_dvd
    omega
  have eq3 : 2*s.totient-s=3 := eq
  have n8 : ¬ 8 ∣ s.totient := by
    intro d8
    have r := residue 3 a (by decide)
    have even : a%2=0 := by rw [← ha] at r; split at r <;> omega
    have t5 : 3^a%5 = 1 ∨ 3^a%5 = 4 := by
      have e := period (M:=5) (k:=4) 3 a (by decide)
      unfold Nat.ModEq at e
      rw [← e]
      rcases (show a%4=0 ∨ a%4=2 by omega) with t | t <;> rw [t] <;> decide
    omega
  rcases (exact_two (by omega) ho sf four n8).2 with hs | ⟨p,q,hp,hq,prod,g⟩
  · rw [Nat.totient_prime hs] at eq3
    omega
  · rw [prod] at d3
    rcases (by decide : Nat.Prime 3).dvd_mul.mp d3 with d | d
    · have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp d
      subst p; omega
    · have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq).mp d
      subst q; omega
private theorem prime_case {s : ℕ} (h : Bad (2*s)) (ho : Odd s) (pr : s.Prime) : False := by
  have high := h.high
  have phi : (2*s).totient = s-1 := by
    rw [Nat.totient_two_mul_of_odd ho,Nat.totient_prime pr]
  let t := 2*s+(2*s).totient
  have ts : t+1=3*s := by dsimp [t]; omega
  obtain ⟨a,ha⟩ : ∃ a : ℕ, t = 2^a := by
    refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
    intro p hp d
    rcases h.smooth_first hp d with e | rfl
    · exact e
    · omega
  have ge : 3 ≤ a := by by_contra! ne; interval_cases a <;> norm_num at ha <;> omega
  have e8 : 8 ∣ t := by rw [ha]; exact pow_dvd_pow 2 ge
  let u := 2*(2*s)+(2*s).totient
  have us : u+1=5*s := by dsimp [u]; omega
  have r : u%8=6 := by omega
  obtain ⟨b,hb⟩ : ∃ b : ℕ, u/2 = 3^b := by
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
    intro p hp d
    have du : p ∣ u := by rw [show u=2*(u/2) by omega]; exact dvd_mul_of_dvd_right d _
    rcases h.smooth_second hp du with rfl | ok | rfl | ⟨_,bad⟩
    · omega
    · exact ok
    · omega
    · omega
  have eq : 3^(b+1) = 5*2^(a-1)+1 := by
    have h2 : 2^a=2^(a-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    rw [pow_succ]
    omega
  have four : (b+1)%4 = 0 := by
    have e := period (M:=5) (k:=4) 3 (b+1) (by decide)
    unfold Nat.ModEq at e
    have bound := Nat.mod_lt (b+1) (by decide : 0 < 4)
    interval_cases h' : (b+1)%4 <;> norm_num at e <;> omega
  let z := 3^((b+1)/2)
  have sq : z*z = 3^(b+1) := by
    dsimp [z]
    rw [← pow_add, show (b+1)/2+(b+1)/2=b+1 by omega]
  have rz : z%8=1 := by
    dsimp [z]
    rw [residue 3 _ (by decide), if_pos (by omega : ((b+1)/2)%2=0)]
  have d : z+1 ∣ 5*2^(a-1) := by
    refine ⟨z-1,?_⟩
    rw [Nat.mul_sub,add_mul,one_mul,mul_one]
    omega
  let v := (z+1)/2
  have odd : Odd v := by apply Nat.odd_iff.mpr; dsimp [v]; omega
  have dv : v ∣ z+1 := ⟨2,by dsimp [v]; omega⟩
  have d5 : v ∣ 5 := (odd.coprime_two_right.pow_right (a-1)).dvd_of_dvd_mul_right (dv.trans d)
  have vl := Nat.le_of_dvd (by decide : 0 < 5) d5
  have zl : z ≤ 9 := by dsimp [v] at vl; omega
  have bound := Nat.mul_le_mul zl zl
  rw [pow_succ] at sq
  omega
private theorem no_four {u : ℕ} (hu : 1 < u) (odd : u%2 = 1) (no : ¬ 4 ∣ u.totient) :
    ∃ r j : ℕ, r.Prime ∧ r%4 = 3 ∧ u = r^j := by
  obtain ⟨r, pr, dr⟩ := Nat.exists_prime_and_dvd (by omega : u ≠ 1)
  have low := pr.two_le
  have oddr : ¬ 2 ∣ r := fun h => (by omega : ¬ 2 ∣ u) (h.trans dr)
  have dv := Nat.totient_dvd_of_dvd dr
  rw [Nat.totient_prime pr] at dv
  have rem : ¬ 4 ∣ r-1 := fun h => no (h.trans dv)
  have card : u.primeFactors.card ≤ 1 := by
    by_contra! many
    exact no (two_power (Nat.odd_iff.mpr odd) (by omega : 2 ≤ u.primeFactors.card))
  refine ⟨r, _, pr, by omega, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
  intro p hp dp
  exact Finset.card_le_one_iff.mp card (hp.mem_primeFactors dp (by omega))
    (pr.mem_primeFactors dr (by omega))
private theorem square_mod_five {t : ℕ} (ht : 0 < t)
    (ht4 : t%4=1) (no : ¬ 4 ∣ t.totient) : t%5 ≠ 2 ∧ t%5 ≠ 3 := by
  by_cases eq : t=1
  · rw [eq]; decide
  obtain ⟨p,j,_,rem,e⟩ := no_four (by omega : 1 < t) (by omega) no
  have res := residue p j (by omega)
  rw [← e] at res
  have even : j%2=0 := by split at res <;> omega
  have sq : t=p^(j/2)*p^(j/2) := by rw [← pow_add, show j/2+j/2=j by omega,e]
  rw [sq, Nat.mul_mod]
  have h := Nat.mod_lt (p^(j/2)) (by decide : 0<5)
  interval_cases hv : p^(j/2)%5 <;> decide
set_option maxHeartbeats 900000 in
private theorem parity_a {s : ℕ} (h : Bad (2*s)) (ho : Odd s)
    (eight : 8 ∣ s.totient) (a : ℕ) (ha : s+s.totient/2 = 3^a) :
    a%2=0 := by
  have lt := h.lt
  have phi := Nat.totient_two_mul_of_odd ho
  have ra := residue 3 a (by decide)
  by_contra no
  rw [if_neg no] at ra
  let t := 2*s.totient-s
  have ht : 0 < t := by dsimp [t]; omega
  have ht4 : t%4=1 := by dsimp [t]; omega
  have htodd : Odd t := Nat.odd_iff.mpr (by omega)
  have n4 := h.four
  rw [show 4*(2*s).totient-2*s = 2*t by dsimp [t]; omega,Nat.totient_two_mul_of_odd htodd] at n4
  have sq := square_mod_five ht ht4 n4
  have e : 5 ∣ t+3^a := by dsimp [t]; omega
  have h5 := period (M:=5) (k:=4) 3 a (by decide)
  unfold Nat.ModEq at h5
  rcases (show a%4=1 ∨ a%4=3 by omega) with hc|hc <;> rw [hc] at h5 <;> norm_num at h5 <;> omega
set_option maxHeartbeats 1500000 in
private theorem parity_of_eight {s : ℕ} (h : Bad (2*s)) (ho : Odd s)
    (eight : 8 ∣ s.totient) (a : ℕ) (ha : s+s.totient/2 = 3^a)
    (rB : (s+s.totient/4)%3=2) :
    a%2=0 ∧ ¬ 5 ∣ s ∧ ¬ 32 ∣ s.totient := by
  let B := s+s.totient/4
  have r : B%3=2 := rB
  have high := h.high
  have lt := h.lt
  have n2 := ho.not_two_dvd_nat
  have phi := Nat.totient_two_mul_of_odd ho
  have sum : 2*(2*s)+(2*s).totient = 4*B := by dsimp [B]; omega
  have odd : ¬ 2 ∣ B := by dsimp [B]; omega
  obtain ⟨c,d,pow⟩ : ∃ c d : ℕ, B=5^c*7^d := by
    refine smooth 5 7 B (by omega) ?_
    intro p hp dp
    have dv : p ∣ 2*(2*s)+(2*s).totient := by rw [sum]; exact dvd_mul_of_dvd_right dp _
    rcases h.smooth_second hp dv with rfl | rfl | e | ⟨e,_⟩
    · omega
    · omega
    · exact Or.inl e
    · exact Or.inr e
  have co : c%2=1 := by
    rw [pow,Nat.mul_mod,parity3 5 c (by decide),rem3_one 7 d (by decide)] at r
    split at r <;> omega
  have d5 : 5 ∣ B := by
    rw [pow]; exact dvd_mul_of_dvd_left (dvd_pow_self 5 (by omega)) _
  have ae := parity_a h ho eight a ha
  have ra := residue 3 a (by decide)
  refine ⟨ae,?_,?_⟩
  · intro d
    have dv : 5 ∣ 3^a := by dsimp [B] at d5; omega
    exact (by decide : ¬ 5 ∣ 3) ((by decide : Nat.Prime 5).dvd_of_dvd_pow dv)
  intro d32
  rw [if_pos ae] at ra
  have rem : B%8=1 := by dsimp [B]; omega
  rw [pow,Nat.mul_mod,residue 5 c (by decide),residue 7 d (by decide),if_neg (by omega : c%2≠0)] at rem
  split at rem <;> norm_num at rem
private theorem no_five {s : ℕ} (hs : 21 < s)
    (sf : Squarefree s) (n8 : ¬ 8 ∣ s.totient) : ¬ 5 ∣ s := by
  rintro ⟨w,rfl⟩
  have n5 : ¬ 5 ∣ w := by
    intro d
    exact Nat.squarefree_iff_prime_squarefree.mp sf 5 (by decide) (Nat.mul_dvd_mul_left 5 d)
  have cop := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr n5
  have ev := (Nat.totient_even (by omega : 2 < w)).two_dvd
  rw [Nat.totient_mul cop,show Nat.totient 5 = 4 by decide] at n8
  omega
set_option maxHeartbeats 600000 in
private theorem ratio {s : ℕ} (hs : 21 < s) (ho : Odd s) (sf : Squarefree s)
    (n3 : ¬ 3 ∣ s) (nf : ¬ 3 ∣ s.totient) (n5 : ¬ 5 ∣ s)
    (n32 : ¬ 32 ∣ s.totient) : 2*s < 3*s.totient := by
  have card : s.primeFactors.card ≤ 4 := by
    by_contra! ge
    exact n32 (two_power ho (by omega : 5 ≤ s.primeFactors.card))
  have low (p : ℕ) (hp : p ∈ s.primeFactors) : 11 ≤ p := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have dp := Nat.dvd_of_mem_primeFactors hp
    have dv := Nat.totient_dvd_of_dvd dp
    rw [Nat.totient_prime pr] at dv
    have a : ¬ 2 ∣ p := fun d => ho.not_two_dvd_nat (d.trans dp)
    have b : ¬ 3 ∣ p := fun d => n3 (d.trans dp)
    have c : ¬ 5 ∣ p := fun d => n5 (d.trans dp)
    have d : ¬ 3 ∣ p-1 := fun d => nf (d.trans dv)
    by_contra! small
    exact (by decide : ∀ r : Fin 11, r.val.Prime → ¬ 2 ∣ r.val → ¬ 3 ∣ r.val →
      ¬ 5 ∣ r.val → ¬ 3 ∣ r.val-1 → False) ⟨p,small⟩ pr a b c d
  have compare : (∏ p ∈ s.primeFactors, 10*p) ≤ ∏ p ∈ s.primeFactors, 11*(p-1) :=
    Finset.prod_le_prod (by intros; omega) (by intro p hp; have := low p hp; omega)
  have prod := Nat.prod_primeFactors_of_squarefree sf
  have phi : s.totient = ∏ p ∈ s.primeFactors, (p-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul,prod,Nat.div_self (by omega),one_mul]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_const,
    prod,← phi] at compare
  interval_cases e : s.primeFactors.card <;> norm_num at compare <;> omega
private theorem phi_mod_three {s : ℕ} (hs : 21 < s) (sf : Squarefree s)
    (n3 : ¬ 3 ∣ s) (nf : ¬ 3 ∣ s.totient) : s.totient%3 = 1 := by
  have each (p : ℕ) (hp : p ∈ s.primeFactors) : (p-1)%3=1 := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have dp := Nat.dvd_of_mem_primeFactors hp
    have dv := Nat.totient_dvd_of_dvd dp
    rw [Nat.totient_prime pr] at dv
    have a : ¬ 3 ∣ p := fun d => n3 (d.trans dp)
    have b : ¬ 3 ∣ p-1 := fun d => nf (d.trans dv)
    have lo := pr.two_le
    omega
  have aux (S : Finset ℕ) (h : ∀ p ∈ S, (p-1)%3=1) : (∏ p ∈ S, (p-1))%3=1 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hp ih =>
      rw [Finset.prod_insert hp,Nat.mul_mod,h p (Finset.mem_insert_self p S),
          ih (fun z hz => h z (Finset.mem_insert_of_mem hz))]
  rw [Nat.totient_eq_div_primeFactors_mul,Nat.prod_primeFactors_of_squarefree sf,
      Nat.div_self (by omega),one_mul]
  exact aux _ each
set_option maxHeartbeats 2500000 in
private theorem regular {s : ℕ} (h : Bad (2*s)) (ho : Odd s)
    (sf : Squarefree s) (four : 4 ∣ s.totient) (n3 : ¬ 3 ∣ s)
    (a : ℕ) (big : 3 ≤ a) (ha : s+s.totient/2=3^a) : False := by
  have high := h.high
  have hs : 21 < s := by omega
  have d3 : 3 ∣ 3^a := dvd_pow_self _ (by omega)
  have nf : ¬ 3 ∣ s.totient := by omega
  have no13 : ¬ 13 ∣ s := by
    intro d
    have t := Nat.totient_dvd_of_dvd d
    rw [Nat.totient_prime (by decide : Nat.Prime 13)] at t
    omega
  have rG := phi_mod_three hs sf n3 nf
  let B := s+s.totient/4
  have rB : B%3=2 := by dsimp [B]; omega
  have eight := fun e => parity_of_eight h ho e a ha rB
  have limits : (¬ 5 ∣ s) ∧ ¬ 32 ∣ s.totient := by
    by_cases e : 8 ∣ s.totient
    · exact (eight e).2
    · exact ⟨no_five hs sf e,by omega⟩
  have lt := ratio hs ho sf n3 nf limits.1 limits.2
  have phi := Nat.totient_two_mul_of_odd ho
  have lt3 : 2*s < 3*(2*s).totient := by omega
  let E := 2*s+(2*s).totient/4
  have small (p : ℕ) (hp : p.Prime) (dp : p ∣ E) : p ≤ 12 :=
    h.big_prime lt3 (by omega) hp dp
  have support (p : ℕ) (hp : p.Prime) (dp : p ∣ B) : p=2 ∨ p=5 := by
    have dv : p ∣ 2*(2*s)+(2*s).totient := by
      rw [show 2*(2*s)+(2*s).totient=4*B by dsimp [B]; omega]
      exact dvd_mul_of_dvd_right dp _
    rcases h.smooth_second hp dv with e | rfl | e | ⟨_,bad⟩
    · exact Or.inl e
    · omega
    · exact Or.inr e
    · omega
  have eq : 3^a+E=3*B := by dsimp [B,E]; omega
  have sum : s+3^a=2*B := by dsimp [B]; omega
  have n2 := ho.not_two_dvd_nat
  by_cases e : 8 ∣ s.totient
  · have ae := (eight e).1
    obtain ⟨c,pow⟩ : ∃ c : ℕ, B=5^c := by
      refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
      intro p hp dp
      rcases support p hp dp with rfl | r
      · dsimp [B] at dp; omega
      · exact r
    have co : c%2=1 := by
      rw [pow,parity3 5 c (by decide)] at rB
      split at rB <;> omega
    exact even_part s E a c no13 (by omega) ae co (by omega) (by omega) (by omega) small
  · have rem := (exact_two (by omega) ho sf four e).1
    have ao : a%2=1 := by
      have remA := residue 3 a (by decide)
      split at remA <;> omega
    obtain ⟨b,c,pow⟩ := smooth 2 5 B (by omega) support
    have odd : E%2=1 := by dsimp [E]; omega
    exact odd_part s E a b c no13 big ao (by omega) (by omega) (by omega) odd small
theorem close {m : ℕ} (ho' : Obstruction m) (he : Even m) (lt : m < 4*m.totient) :
    False := by
  have hm := ho'.large
  have h : Bad m := by
    refine ⟨hm,lt,?_,?_,ho'⟩
    · intro p hp
      simpa using ho'.prime_bound (d:=1) (by decide) (one_dvd _) (Nat.prime_of_mem_primeFactors hp)
        (by simpa using Nat.dvd_of_mem_primeFactors hp)
    · intro k hp hd
      have hq := ho'.prime_bound (d:=2) (by decide) (Nat.totient_even (by omega)).two_dvd hp hd
      rw [Nat.add_sub_cancel,Nat.mul_assoc] at hq
      omega
  by_cases d4 : 4 ∣ m
  · exact multiple_four h d4
  obtain ⟨s,rfl⟩ := he.two_dvd
  have ho : Odd s := Nat.odd_iff.mpr (by omega)
  have sf := h.squarefree ho (dvd_mul_left s 2)
  by_cases pr : s.Prime
  · exact prime_case h ho pr
  have card : 2 ≤ s.primeFactors.card := by
    by_contra! few
    exact pr (as_prime (by omega) sf (by omega))
  have four : 4 ∣ s.totient := two_power ho card
  have phi := Nat.totient_two_mul_of_odd ho
  obtain ⟨a,ha⟩ := prime_from_sum h ho four ⟨2,by omega⟩
  have big : 3 ≤ a := by by_contra! sm; interval_cases a <;> norm_num at ha <;> omega
  by_cases d3 : 3 ∣ s
  · exact three_case h ho four d3 a big ha
  · exact regular h ho sf four d3 a big ha
end SunEven
end

/- LowBase -/
section
namespace Sun303516
open Nat Finset
theorem Obstruction.first {m p : ℕ} (h : Obstruction m) (hp : p.Prime)
    (hd : p ∣ m+m.totient) : (p-1)*m.totient ≤ m := by
  simpa using h.prime_bound (d := 1) (by decide) (one_dvd _) hp (by simpa using hd)
theorem Obstruction.second {m p : ℕ} (h : Obstruction m) (hp : p.Prime)
    (hd : p ∣ 2*m+m.totient) : (p-1)*m.totient ≤ 2*m := by
  have hm := h.large
  exact h.prime_bound (by decide) (Nat.totient_even (by omega)).two_dvd hp hd
theorem Obstruction.prime_of_double {m p : ℕ} (h : Obstruction m) (lo : m < 8*m.totient)
    (hm : 3 ∣ m) (hf : 3 ∣ m.totient) (hp : p.Prime) (ne : p ≠ 2)
    (hd : p ∣ m+2*m.totient) : p = 3 := by
  by_contra ne3
  have hc : Coprime 3 p := prime_three.coprime_iff_not_dvd.mpr (by
    intro h3
    rcases (Nat.dvd_prime hp).mp h3 with h|h <;> omega)
  have h3 : (3:ℕ).totient = 2 := by decide
  have lt := h.shifts 3 1 p hm hf (by decide) hp hc (coprime_one_right _)
    (coprime_one_right _) (by simpa [h3] using hd) (one_dvd _)
  simp only [h3,one_mul] at lt
  have h4 : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp)
  have := hp.two_le
  have hh := Nat.mul_le_mul_right (2*m.totient) (show 4 ≤ p-1 by omega)
  omega
theorem factor_not_one {u : ℕ} (hf : ¬3 ∣ u.totient) {q : ℕ}
    (hq : q ∈ u.primeFactors) : ¬3 ∣ q-1 := by
  have t := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)
  rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors hq)] at t
  exact fun h => hf (h.trans t)
theorem ext_excl {u p : ℕ} (h : ¬p ∣ u) {q : ℕ}
    (hq : q ∈ u.primeFactors) : q ≠ p :=
  fun e => h (e ▸ Nat.dvd_of_mem_primeFactors hq)
theorem power_not_between {a b : ℕ} (h : 3^a < 3^b) : 3*3^a ≤ 3^b := by
  have he : a < b := lt_of_not_ge fun h' => h.not_ge (Nat.pow_le_pow_right (by decide) h')
  rw [mul_comm,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) he
theorem Obstruction.oddSmall {m : ℕ} (h : Obstruction m) (ho : Odd m)
    (few : m.primeFactors.card ≤ 6) : False := by
  have hm := h.large
  have hF := Nat.totient_pos.mpr (by omega : 0 < m)
  have he := (Nat.totient_even (by omega : 2 < m)).two_dvd
  have hm2 := ho.not_two_dvd_nat
  have lt : m < 4*m.totient := by have := ratio_seven ho (by omega); omega
  obtain ⟨a,ha⟩ : ∃ a : ℕ, m+m.totient = 3^a := by
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
    intro p hp hd
    have upper := h.first hp hd
    have lo := hp.two_le
    have ne : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp)
    have small : p-1 < 4 := by
      by_contra! hge
      exact lt.not_ge ((Nat.mul_le_mul_right _ hge).trans upper)
    have ne2 : p ≠ 2 := by rintro rfl; omega
    omega
  have ha3 : 3 ∣ 3^a := dvd_pow_self _ (by rintro rfl; simp at ha; omega)
  by_cases h3 : 3 ∣ m
  · have hf : 3 ∣ m.totient := by omega
    obtain ⟨b,hb⟩ : ∃ b : ℕ, m+2*m.totient = 3^b := by
      refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
      intro p hp hd
      exact h.prime_of_double (by omega) h3 hf hp (by rintro rfl; omega) hd
    have := power_not_between (a:=a) (b:=b) (by omega)
    omega
  · have hf : ¬3 ∣ m.totient := by omega
    have rat := ratio_noMod ho (fun q hq => ⟨ext_excl h3 hq, factor_not_one hf hq⟩) few
    have := h.parity
    omega
theorem extra_five {u : ℕ} (ho : Odd u) (hs : Squarefree u)
    (h5 : 5 ∣ u) (few : ¬256 ∣ u.totient) : u.primeFactors.card ≤ 6 := by
  obtain ⟨v,rfl⟩ := h5
  have hv : Odd v := ho.of_dvd_nat (dvd_mul_left _ _)
  have hc := Nat.coprime_of_squarefree_mul hs
  rw [Nat.totient_mul hc, show (5:ℕ).totient = 4 by decide] at few
  have hu : v.primeFactors.card ≤ 5 := by
    by_contra! hs'
    have h6 := two_power hv hs'
    norm_num at h6
    omega
  rw [Nat.primeFactors_mul (by decide) hv.pos.ne']
  have h := Finset.card_union_le (5:ℕ).primeFactors v.primeFactors
  have ht : (5:ℕ).primeFactors.card = 1 := by decide +kernel
  omega
theorem Obstruction.has_three {u : ℕ} (h : Obstruction (2*u)) (hu : Odd u)
    (few : ¬256 ∣ u.totient) :
    3 ∣ u ∧ 4*u.totient ≤ 2*u ∧ 2*u < 6*u.totient ∧ u.primeFactors.card ≤ 7 := by
  have hle : 4*(2*u).totient ≤ 2*u := le_of_not_gt (SunEven.close h (by simp))
  rw [Nat.totient_two_mul_of_odd hu] at hle
  have hs := h.sqfree.squarefree_of_dvd (dvd_mul_left u 2)
  have card : u.primeFactors.card ≤ 7 := by
    by_contra! hf
    exact few (two_power hu hf)
  refine ⟨?_,hle,ratio_seven hu card,card⟩
  by_contra h3
  by_cases h5 : 5 ∣ u
  · have := ratio_noThree hu (fun _ => ext_excl h3) (extra_five hu hs h5 few)
    omega
  · have := ratio_noThreeFive hu (fun q hq => ⟨ext_excl h3 hq,ext_excl h5 hq⟩) card
    omega
end Sun303516
end

/- LowEven -/
section
namespace Sun303516
open Nat Finset
theorem Obstruction.five_shift {m p : ℕ} (h : Obstruction m) (lo : m < 8*m.totient)
    (hm : 5 ∣ m) (hf : 5 ∣ m.totient) (hp : p.Prime) (ne : p ≠ 2)
    (hd : p ∣ m+4*m.totient) : p = 5 := by
  by_contra ne5
  have hc : Coprime 5 p := (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr (by
    intro h5
    rcases (Nat.dvd_prime hp).mp h5 with h|h <;> omega)
  have h5 : (5:ℕ).totient = 4 := by decide
  have lt := h.shifts 5 1 p hm hf (by decide) hp hc (coprime_one_right _)
    (coprime_one_right _) (by simpa [h5] using hd) (one_dvd _)
  simp only [h5,one_mul] at lt
  have := hp.two_le
  have hh := Nat.mul_le_mul_right (4*m.totient) (show 2 ≤ p-1 by omega)
  omega
variable {u v : ℕ}
theorem smoothA (h : Obstruction (2*u)) (ho : Odd u) (hv : (2*u).totient = 2*v)
    (he : 2 ∣ v) (lt : u < 6*v) {p : ℕ} (hp : p.Prime) (hd : p ∣ u+v) :
    p = 3 ∨ p = 5 := by
  have hh : p ∣ 2*u+(2*u).totient := by rw [hv, ← mul_add]; exact dvd_mul_of_dvd_right hd _
  have b := h.first hp hh
  rw [hv] at b
  have small : p-1 < 6 := by
    by_contra! hge
    have := Nat.mul_le_mul_right (2*v) hge
    omega
  have ne2 : p ≠ 2 := by have := ho.not_two_dvd_nat; rintro rfl; omega
  have h4 : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp)
  have h6 : p ≠ 6 := fun e => (by decide : ¬ Nat.Prime 6) (e ▸ hp)
  have := hp.two_le
  omega
theorem must_share_three (h : Obstruction (2*u)) (ho : Odd u)
    (hv : (2*u).totient = 2*v) (he : 2 ∣ v) (lt : u < 6*v)
    (lo : 4*v ≤ u) (h3 : 3 ∣ u) (few : u.primeFactors.card ≤ 7) : 3 ∣ v := by
  have hm := h.large
  have phi := Nat.totient_two_mul_of_odd ho
  by_contra hf
  obtain ⟨a,ha⟩ : ∃ a : ℕ, u+v = 5^a := by
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
    intro p hp hd
    rcases smoothA h ho hv he lt hp hd with rfl|e
    · omega
    · exact e
  have h5 : ¬5 ∣ u := by
    intro hd
    have hv5 : 5 ∣ v := by
      have : 5 ∣ 5^a := dvd_pow_self _ (by rintro rfl; simp at ha; omega)
      omega
    obtain ⟨b,hb⟩ : ∃ b : ℕ, u+4*v = 5^b := by
      refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
      intro p hp dd
      have hh : p ∣ 2*u+4*(2*u).totient := by
        rw [show 2*u+4*(2*u).totient = 2*(u+4*v) by omega]
        exact dvd_mul_of_dvd_right dd _
      have ne2 : p ≠ 2 := by have := ho.not_two_dvd_nat; rintro rfl; omega
      exact h.five_shift (by omega) (by omega) (by omega) hp ne2 hh
    have hlt : a < b := lt_of_not_ge fun he' => (show 5^a < 5^b by omega).not_ge
      (Nat.pow_le_pow_right (by decide) he')
    have hh := Nat.pow_le_pow_right (show 0 < 5 by decide) hlt
    rw [pow_succ] at hh
    omega
  have h3' : ¬3 ∣ u.totient := by omega
  have := ratio_noFiveMod ho (fun q hq => ⟨ext_excl h5 hq, factor_not_one h3' hq⟩) few
  omega
theorem mod_3powers (c : ℕ) : (3:ℕ)^c % 8 = 1 ∨ 3^c % 8 = 3 := by
  induction c with
  | zero => decide
  | succ c ih => rw [pow_succ, Nat.mul_mod]; rcases ih with h|h <;> rw [h] <;> decide
theorem mod_5powers (j : ℕ) : ((5:ℕ)^j % 8 = 1 ∧ 5^j % 3 = 1) ∨
    (5^j % 8 = 5 ∧ 5^j % 3 = 2) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ,Nat.mul_mod _ _ 8,Nat.mul_mod _ _ 3]
    rcases ih with ⟨h,k⟩|⟨h,k⟩ <;> rw [h,k] <;> decide
theorem only_seven {b : ℕ} (hb : 0 < b) (h7 : ∀ p : ℕ, p.Prime → p ∣ b → p=7) :
    b%3 = 1 := by
  rw [Nat.eq_prime_pow_of_unique_prime_dvd hb.ne' (fun {p} => h7 p)]
  generalize b.primeFactorsList.length = k
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ,Nat.mul_mod, ih]
theorem ac_powers (h : Obstruction (2*u)) (ho : Odd u) (hv : (2*u).totient = 2*v)
    (he : 2 ∣ v) (lt : u < 6*v) (h3 : 3 ∣ u) (hf : 3 ∣ v) :
    ∃ c j : ℕ, 27 ∣ 3^c ∧ u+2*v = 3^c ∧ u+v = 3*5^j ∧ 5 ∣ 5^j ∧ ¬5 ∣ u+2*v := by
  have hm := h.large
  have hu := ho.not_two_dvd_nat
  obtain ⟨c,hc⟩ : ∃ c : ℕ, u+2*v = 3^c := by
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
    intro p hp dd
    have hh : p ∣ 2*u+2*(2*u).totient := by
      rw [show 2*u+2*(2*u).totient = 2*(u+2*v) by omega]
      exact dvd_mul_of_dvd_right dd _
    exact h.prime_of_double (by omega) (by omega) (by omega) hp (by rintro rfl; omega) hh
  have hb : 3 ≤ c := by by_contra! he'; interval_cases c <;> norm_num at hc <;> omega
  have h27 : 27 ∣ 3^c := Nat.pow_dvd_pow 3 hb
  have h9 : ¬9 ∣ u := fun hd => Nat.squarefree_iff_prime_squarefree.mp
    (h.sqfree.squarefree_of_dvd (dvd_mul_left u 2)) 3 prime_three hd
  have hd : 3 ∣ u+v := by omega
  obtain ⟨w,hw⟩ := hd
  obtain ⟨j,hj⟩ : ∃ j : ℕ, w = 5^j := by
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
    intro p hp dd
    have hh : p ∣ u+v := by rw [hw]; exact dvd_mul_of_dvd_right dd _
    rcases smoothA h ho hv he lt hp hh with rfl|hh'
    · omega
    · exact hh'
  rw [hj] at hw
  refine ⟨c,j,h27,hc,hw,dvd_pow_self _ ?_,?_⟩
  · rintro rfl; simp at hw; omega
  · rw [hc]; intro hd5
    have := (by decide : Nat.Prime 5).dvd_of_dvd_pow hd5
    omega
theorem residue_five {c j : ℕ} (h : 3^c % 8 = (3*5^j) % 8) : 5^j % 3 = 1 := by
  rw [Nat.mul_mod] at h
  rcases mod_5powers j with ⟨_,r⟩ | ⟨r,_⟩
  · exact r
  rw [r] at h
  have := mod_3powers c
  omega
theorem low_b {c j : ℕ} (hc : u+2*v = 3^c) (hj : u+v = 3*5^j)
    (h27 : 27 ∣ 3^c) (h8 : 8 ∣ v) : ∃ b, u+v/2 = 9*b ∧ b%3=2 := by
  have h : 3^c % 8 = (3*5^j) % 8 := by rw [← hc,← hj]; omega
  have hr := residue_five h
  obtain ⟨l,hl⟩ := h27
  have hs : 5^j = 3*(5^j/3)+1 := by omega
  have hv : 2*(u+v/2) = 9*5^j - 3^c := by omega
  have ht : 9 ∣ u+v/2 := by omega
  obtain ⟨b,hb⟩ := ht
  refine ⟨b,hb,?_⟩
  have h2 : 2*b+3*l = 5^j := by omega
  clear hl hc hj h hs hv hb h8
  omega
theorem check_seven {b : ℕ} (h : Obstruction (2*u)) (ho : Odd u)
    (hv : (2*u).totient = 2*v) (h4 : 4 ∣ v) (hb : u+v/2 = 9*b)
    (hb3 : b%3 = 2) (h5 : 5 ∣ u+v) (hn : ¬5 ∣ u+2*v)
    (hr : 2*u < 5*(2*u).totient) : False := by
  have hp' (p : ℕ) (hp : p.Prime) (dp : p ∣ b) : p < 11 := by
    have hdiv : p ∣ 2*(2*u)+(2*u).totient := by
      rw [show 2*(2*u)+(2*u).totient = 36*b by omega]
      exact dvd_mul_of_dvd_right dp _
    have hu := h.second hp hdiv
    by_contra! ge
    have := Nat.mul_le_mul_right (2*u).totient (show 10 ≤ p-1 by omega)
    omega
  have h2 := ho.not_two_dvd_nat
  have bn2 : ¬2 ∣ b := by omega
  have bn3 : ¬3 ∣ b := by omega
  have bn5 : ¬5 ∣ b := by omega
  have b7 : ∀ p : ℕ, p.Prime → p ∣ b → p = 7 := by
    intro p hp dp
    have np : p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 := ⟨fun e => bn2 (e ▸ dp),fun e => bn3 (e ▸ dp),
      fun e => bn5 (e ▸ dp)⟩
    exact (by decide +kernel : ∀ t : Fin 11, t.val.Prime → t.val ≠ 2 ∧ t.val ≠ 3 ∧ t.val ≠ 5 →
      t.val = 7) ⟨p,hp' p hp dp⟩ hp np
  have := only_seven (by omega : 0 < b) b7
  omega
set_option maxHeartbeats 450000 in
theorem obstruction_even_low {u : ℕ} (h : Obstruction (2*u)) (ho : Odd u)
    (few : ¬256 ∣ u.totient) : False := by
  have phi := Nat.totient_two_mul_of_odd ho
  obtain ⟨h3,hlo,hhi,card⟩ := h.has_three ho few
  have hk : 2 ≤ u.primeFactors.card := by
    by_contra! sm
    have := ratio_one ho (by omega)
    omega
  have h4 : 4 ∣ u.totient := two_power ho hk
  obtain ⟨v,hv⟩ : 2 ∣ (2*u).totient := by omega
  have he : 2 ∣ v := by omega
  have hf := must_share_three h ho hv he (by omega) (by omega) h3 card
  obtain ⟨c,j,h27,hc,hj,hd,h5⟩ := ac_powers h ho hv he (by omega) h3 hf
  have hnu : ¬ 5 ∣ u := by omega
  have hup := ratio_noFive ho (fun _ => ext_excl hnu) card
  have hk4 : 4 ≤ u.primeFactors.card := by
    by_contra! sm
    have := ratio_noFiveThree ho (fun _ => ext_excl hnu) (by omega)
    omega
  have h16 : 16 ∣ u.totient := two_power ho hk4
  have h8 : 8 ∣ v := by omega
  obtain ⟨b,hb,b3⟩ := low_b hc hj h27 h8
  exact check_seven h ho hv (dvd_trans (by decide : 4 ∣ 8) h8) hb b3
    (by rw [hj]; exact dvd_mul_of_dvd_right hd _) h5 (by rwa [phi])
end Sun303516
end

/- Window -/
section
namespace Sun303516
open Nat Finset
structure Chain (B w J x y : ℕ) : Prop where
  pos : 0 < y
  odd : Odd x
  cop : x.Coprime y
  high : 2^w ∣ y
  bounds : ∀ i ≤ J, ∀ q : ℕ, q.Prime → q ∣ x+y/2^i → q ≤ B * 2^i
def NoChain (B w J : ℕ) := ∀ x y : ℕ, ¬ Chain B w J x y
theorem Obstruction.normalize {m : ℕ} (h : Obstruction m) :
    ∃ δ u v : ℕ, 0 < δ ∧ Odd u ∧ m = δ*u ∧ m.totient = δ*v ∧
      128 ∣ v ∧ (7*m.totient ≤ m → 4096 ∣ v) := by
  have hm := h.large
  rcases Nat.even_or_odd m with he|ho
  · obtain ⟨u,rfl⟩ := he.two_dvd
    have ho := Nat.coprime_two_left.mp (Nat.coprime_of_squarefree_mul h.sqfree)
    have hu : 256 ∣ u.totient := Classical.byContradiction fun hn => obstruction_even_low h ho hn
    have phi := Nat.totient_two_mul_of_odd ho
    obtain ⟨v,hv⟩ : 2 ∣ (2*u).totient := by omega
    refine ⟨2,u,v,by decide,ho,rfl,hv,by omega,?_⟩
    intro h7
    have hk : 13 ≤ u.primeFactors.card := by
      by_contra! hf
      have := ratio_twelve ho (by omega)
      omega
    have hh : 8192 ∣ u.totient := two_power ho hk
    omega
  · have hk : 7 ≤ m.primeFactors.card := by
      by_contra! hf
      exact h.oddSmall ho (by omega)
    refine ⟨1,m,m.totient,by decide,ho,by simp,by simp,two_power ho hk,?_⟩
    intro h7
    apply two_power (k:=12) ho
    by_contra! hf
    have := ratio_twelve ho (by omega)
    omega
theorem Obstruction.scaled {m a w : ℕ} (h : Obstruction m) (ha : 0 < a)
    (hw : w ≤ 7 ∨ (7*m.totient ≤ m ∧ w ≤ 12)) :
    ∃ g x y : ℕ, 0 < g ∧ m = g*x ∧ a*m.totient = g*y ∧
      0 < y ∧ Odd x ∧ x.Coprime y ∧ 2^w ∣ y := by
  obtain ⟨δ,u,v,hδ,ho,hm,hv,h7,h12⟩ := h.normalize
  obtain ⟨x,y,hc,hx,hy⟩ := Nat.exists_coprime u (a*v)
  have hg := Nat.gcd_pos_of_pos_left (a*v) ho.pos
  have hf : 0 < m.totient := Nat.totient_pos.mpr (lt_trans (by decide : 0 < 42) h.large)
  have hp : 0 < a*v := Nat.mul_pos ha (Nat.pos_of_dvd_of_pos
    (dvd_trans (dvd_mul_left v δ) (dvd_of_eq hv.symm)) hf)
  have hdv : 2^w ∣ v := by
    rcases hw with e | ⟨e,e'⟩
    · exact (Nat.pow_dvd_pow 2 e).trans h7
    · exact (Nat.pow_dvd_pow 2 e').trans (h12 e)
  refine ⟨δ*u.gcd (a*v),x,y,Nat.mul_pos hδ hg,?_,?_,?_,ho.of_dvd_nat ⟨_,hx⟩,hc,?_⟩
  · rw [hm,Nat.mul_assoc, Nat.mul_comm (u.gcd _) x, ← hx]
  · rw [hv,Nat.mul_left_comm, Nat.mul_assoc δ, Nat.mul_comm (u.gcd _) y, ← hy]
  · rw [hy] at hp
    exact Nat.pos_of_mul_pos_right hp
  · have cp := (ho.coprime_two_left.of_dvd_right (Nat.gcd_dvd_left u (a*v))).pow_left w
    exact cp.dvd_of_dvd_mul_right (hy ▸ dvd_mul_of_dvd_right hdv a)
theorem Obstruction.chain {m B w J : ℕ} (h : Obstruction m)
    (lt : m < B*m.totient) (hw : w ≤ 7 ∨ (7*m.totient ≤ m ∧ w ≤ 12)) (hj : J < w) :
    ∃ x y, Chain B w J x y := by
  obtain ⟨g,x,y,hg,hm,hf,hp,ho,hc,hd⟩ := h.scaled (by decide : 0 < 1) hw
  rw [one_mul] at hf
  refine ⟨x,y,hp,ho,hc,hd,?_⟩
  intro i hi q hq hdiv
  have hiw : i ≤ w := by omega
  have hdy := dvd_trans (Nat.pow_dvd_pow 2 hiw) hd
  have hdf : 2^i ∣ m.totient := by rw [hf]; exact dvd_mul_of_dvd_right hdy _
  have hdm : q ∣ 2^i*m+m.totient := by
    have he : 2^i*m+m.totient = g*(2^i*(x+y/2^i)) := by
      rw [Nat.mul_add (2^i) x,Nat.mul_div_cancel' hdy,hf,hm,Nat.mul_add g,Nat.mul_left_comm]
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hdiv _) _
  have hlt := Nat.mul_lt_mul_of_pos_left lt (show 0 < 2^i by positivity)
  rw [← Nat.mul_assoc, Nat.mul_comm (2^i) B] at hlt
  have hb := h.prime_bound (by positivity) hdf hq hdm
  have := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hb hlt)
  omega
theorem Obstruction.eight {m : ℕ} (h : Obstruction m)
    (c₇ : NoChain 7 7 5) (c₈ : NoChain 8 9 6) : 8*m.totient ≤ m := by
  by_contra! lt
  by_cases he : m < 7*m.totient
  · obtain ⟨x,y,c⟩ := h.chain he (Or.inl le_rfl) (by decide : 5 < 7)
    exact c₇ x y c
  · obtain ⟨x,y,c⟩ := h.chain lt (.inr ⟨le_of_not_gt he,by decide⟩) (by decide : 6 < 9)
    exact c₈ x y c
end Sun303516
end

/- SquareFinal -/
section
namespace Sun303516
theorem small_orders (q : ℕ) (hp : q.Prime) (hodd : Odd q) (hlim : q ≤ 8) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ 4 ∧ q ∣ 2^i-1 ∧ ¬ q^2 ∣ 2^i-1 := by
  have h : q = 3 ∨ q = 5 ∨ q = 7 := by
    have := hp.two_le
    obtain ⟨t, ht⟩ := hodd
    omega
  rcases h with rfl|rfl|rfl
  · exact ⟨2, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨3, by decide⟩
private theorem square_dvd {q n : ℕ} (hp : q.Prime)
    (hd : q ∣ n) (hs : ∃ t : ℕ, n = t^2) : q^2 ∣ n := by
  obtain ⟨t,rfl⟩ := hs
  exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) _
theorem all_squares_impossible {x y : ℕ} (hc : x.Coprime y)
    (Z : ℕ → ℕ) (h0 : 1 < Z 0) (ho : Odd (Z 0))
    (hs : ∀ q : ℕ, q.Prime → q ∣ Z 0 → q ≤ 8)
    (he : ∀ i : ℕ, i ≤ 4 → 2^i*Z i = 2^i*x+y)
    (hsq : ∀ i : ℕ, i ≤ 4 → ∃ t : ℕ, Z i = t^2) : False := by
  let q := (Z 0).minFac
  have hp : q.Prime := Nat.minFac_prime (by omega)
  have hd : q ∣ Z 0 := Nat.minFac_dvd _
  have hq : Odd q := Nat.coprime_two_right.mp
    (Nat.Coprime.of_dvd_left hd (Nat.coprime_two_right.mpr ho))
  have hx : q.Coprime x := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hv
    have hz : Z 0 = x+y := by simpa using he 0 (by decide)
    rw [hz] at hd
    have hy : q ∣ y := (Nat.dvd_add_iff_right hv).mpr hd
    have hd1 := Nat.dvd_gcd hv hy
    rw [hc.gcd_eq_one] at hd1
    exact hp.not_dvd_one hd1
  obtain ⟨i,_,hi,hi1,hi2⟩ := small_orders q hp hq (hs q hp hd)
  have hz : Z 0 = x+y := by simpa using he 0 (by decide)
  have hpow : 1 ≤ 2^i := Nat.one_le_pow i 2 (by decide)
  have hrel : 2^i*Z i = (2^i-1)*x + Z 0 := by
    rw [he i hi, hz, Nat.sub_mul, one_mul]
    have : x ≤ 2^i*x := Nat.le_mul_of_pos_left x hpow
    omega
  have hdi : q ∣ Z i := by
    apply ((Nat.coprime_two_right.mpr hq).pow_right i).dvd_of_dvd_mul_left
    rw [hrel]
    exact Nat.dvd_add (dvd_mul_of_dvd_left hi1 _) hd
  have both := dvd_mul_of_dvd_right (square_dvd hp hdi (hsq i hi)) (2^i)
  rw [hrel] at both
  exact hi2 ((hx.pow_left 2).dvd_of_dvd_mul_right
    ((Nat.dvd_add_iff_left (square_dvd hp hd (hsq 0 (by decide)))).mpr both))
end Sun303516
end

/- Patterns -/
section
namespace Sun303516.Sieve
open Nat
def row (s : ℕ → ℕ) (n : ℕ) := (List.range n).map s
@[simp] theorem row_len (s : ℕ → ℕ) (n : ℕ) : (row s n).length = n := by
  simp [row]
theorem row_step (s : ℕ → ℕ) (n : ℕ) : row s (n+1) = row s n ++ [s n] := by
  simp [row,List.range_succ]
theorem row_get (s : ℕ → ℕ) {i n : ℕ} (hi : i < n) :
    (row s n)[i]?.getD 0 = s i := by
  rw [row,List.getElem?_map,List.getElem?_range hi]; rfl
structure Parts (B w J x y : ℕ) (s : ℕ → ℕ) : Prop where
  chain : Chain B w J x y
  size : J < w
  fact : ∀ i ≤ J, Squarefree (s i) ∧ ∃ z : ℕ, z^2*s i = x+y/2^i
variable {B w J x y p t i j k n : ℕ} {s : ℕ → ℕ}
theorem split (h : Chain B w J x y) (hj : J < w) : ∃ s, Parts B w J x y s := by
  choose s z hz using fun i : ℕ => Nat.sq_mul_squarefree (x+y/2^i)
  exact ⟨s,h,hj,fun i _ => ⟨(hz i).2,z i,(hz i).1⟩⟩
theorem Parts.dvd (h : Parts B w J x y s) (hi : i ≤ J) : 2^i ∣ y :=
  dvd_trans (Nat.pow_dvd_pow 2 (le_trans hi h.size.le)) h.chain.high
theorem Parts.val_dvd (h : Parts B w J x y s) (hi : i ≤ J) : 2^(w-i) ∣ y/2^i := by
  apply Nat.dvd_of_mul_dvd_mul_left (show 0 < 2^i by positivity)
  rw [← pow_add, Nat.add_sub_of_le (le_trans hi h.size.le), Nat.mul_div_cancel' (h.dvd hi)]
  exact h.chain.high
theorem Parts.odd (h : Parts B w J x y s) (hi : i ≤ J) : Odd (x+y/2^i) := by
  have hj := h.size
  exact h.chain.odd.add_even (even_iff_two_dvd.mpr ((dvd_pow_self 2
    (by omega : w-i ≠ 0)).trans (h.val_dvd hi)))
theorem Parts.divisor (h : Parts B w J x y s) (hi : i ≤ J) : s i ∣ x+y/2^i := by
  obtain ⟨z,hz⟩ := (h.fact i hi).2
  rw [← hz]; exact dvd_mul_left _ _
theorem Parts.eqn (h : Parts B w J x y s) (hi : i ≤ J) :
    2^i*(x+y/2^i) = 2^i*x+y := by rw [Nat.mul_add,Nat.mul_div_cancel' (h.dvd hi)]
theorem Parts.residue (h : Parts B w J x y s) (hi : i ≤ J) :
    s i ≡ x [MOD 2^min 3 (w-i)] := by
  obtain ⟨z,hz⟩ := (h.fact i hi).2
  have ho := h.odd hi
  rw [← hz] at ho
  have hodd : Odd z := ho.of_dvd_nat ((dvd_pow_self z (by decide : 2 ≠ 0)).trans (dvd_mul_right _ _))
  have hs : z^2 ≡ 1 [MOD 8] := by
    have h₁ := Nat.odd_iff.mp hodd
    change z^2 % 8 = 1
    rw [pow_two,Nat.mul_mod]
    rcases (show z%8=1 ∨ z%8=3 ∨ z%8=5 ∨ z%8=7 by omega) with e|e|e|e <;> rw [e]
  have ht := (hs.mul_right (s i)).of_dvd
    (show 2^min 3 (w-i) ∣ 8 from Nat.pow_dvd_pow 2 (min_le_left ..))
  rw [one_mul,hz] at ht
  apply ht.symm.trans
  have hd := (Nat.pow_dvd_pow 2 (min_le_right 3 (w-i))).trans (h.val_dvd hi)
  exact (Nat.modEq_iff_dvd' (Nat.le_add_right x (y/2^i))).mpr
    (by rwa [Nat.add_sub_cancel_left]) |>.symm
def phase (p t i : ℕ) : ℕ := if t = p then 1 else (2^i + t) % p
def atPrime (B p t c i a : ℕ) : Bool :=
  let v := phase p t i
  if v = 0 then decide (p ≤ B*2^i)
  else ((2^i*a*v % p)^(p/2))%p == c
def testSign (B p t c : ℕ) (r : List ℕ) : Bool :=
  (List.range r.length).all fun i => atPrime B p t c i (r[i]?.getD 0)
def testParam (B p t : ℕ) (r : List ℕ) : Bool :=
  testSign B p t 1 r || testSign B p t (p-1) r
def forced (B p j : ℕ) (r : List ℕ) : Bool :=
  testParam B p ((p-2^j%p)%p) r
def localOK (B p : ℕ) (r : List ℕ) : Bool :=
  (List.range (p+1)).any (fun t => testParam B p t r)
private theorem digit_good (h : Parts B w J x y s) (hi : i ≤ J) (hp : p.Prime)
    (hn : p ≠ 2) (a : ZMod p) (ha : a ≠ 0)
    (he : (↑(2^i*x + y) : ZMod p) = (phase p t i : ZMod p) * a) :
    atPrime B p t (a^(p/2)).val i (s i) = true := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  have hk : 2*(p/2) = p-1 := by have := Nat.odd_iff.mp (hp.odd_of_ne_two hn); omega
  rw [← h.eqn hi,Nat.cast_mul] at he
  unfold atPrime
  dsimp only
  split
  next hz =>
    rw [hz,Nat.cast_zero,zero_mul] at he
    have h2 : (↑((2:ℕ)^i) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun hd => hn (((Nat.dvd_prime prime_two).mp (hp.dvd_of_dvd_pow hd)).resolve_left hp.ne_one)
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp he).resolve_left h2)
    exact decide_eq_true (h.chain.bounds i hi p hp hd)
  next hv =>
    have hv' : (↑(phase p t i) : ZMod p) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      have hl : phase p t i < p := by
        unfold phase
        split
        · exact hp.one_lt
        · exact Nat.mod_lt _ hp.pos
      exact fun hd => hl.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hv) hd)
    obtain ⟨z,hz⟩ := (h.fact i hi).2
    rw [← hz,Nat.cast_mul,Nat.cast_pow z] at he
    have hz' : (z : ZMod p) ≠ 0 := by
      intro heq
      apply mul_ne_zero hv' ha
      rw [← he,heq]; ring
    have key : (↑(2^i*s i*phase p t i % p) : ZMod p) * (↑z)^2 =
        (↑(phase p t i))^2 * a := by
      rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_mul]
      calc
        _ = (↑(phase p t i)) * ((↑((2:ℕ)^i)) * ((↑z)^2 * (↑(s i))) : ZMod p) := by ring
        _ = _ := by rw [he]; ring
    have hpow := congrArg (fun u : ZMod p => u^(p/2)) key
    rw [mul_pow,← pow_mul,hk,ZMod.pow_card_sub_one_eq_one hz',mul_one,
      mul_pow,← pow_mul,hk,ZMod.pow_card_sub_one_eq_one hv',one_mul] at hpow
    rw [beq_iff_eq,← ZMod.val_natCast p,Nat.cast_pow, hpow]
private theorem param_good (h : Parts B w J x y s) (hk : k ≤ J+1) (hp : p.Prime)
    (hn : p ≠ 2) (a : ZMod p) (ha : a ≠ 0)
    (he : ∀ i : ℕ, (↑(2^i*x + y) : ZMod p) = (phase p t i : ZMod p) * a) :
    testParam B p t (row s k) = true := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  have ht : testSign B p t (a^(p/2)).val (row s k) = true := by
    rw [testSign,List.all_eq_true]
    intro i hi
    rw [List.mem_range,row_len] at hi
    rw [row_get s hi]
    exact digit_good h (by omega) hp hn a ha (he i)
  have hs : (a^(p/2))^2 = 1 := by
    rw [← pow_mul,show p/2*2 = p-1 by have := Nat.odd_iff.mp (hp.odd_of_ne_two hn); omega]
    exact ZMod.pow_card_sub_one_eq_one ha
  have hv : (a^(p/2)).val = 1 ∨ (a^(p/2)).val = p-1 := by
    rcases sq_eq_one_iff.mp hs with e|e
    · exact .inl (by rw [e,ZMod.val_one])
    · right
      rw [e]
      cases p with
      | zero => exact False.elim (hp.ne_zero rfl)
      | succ p => exact ZMod.val_neg_one p
  rw [testParam,Bool.or_eq_true]
  rcases hv with hv|hv
  · left; rwa [hv] at ht
  · right; rwa [hv] at ht
theorem Parts.local_test (h : Parts B w J x y s) (hk : k ≤ J+1)
    (hp : p.Prime) (hn : p ≠ 2) : localOK B p (row s k) = true := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  rw [localOK,List.any_eq_true]
  by_cases hx : (x : ZMod p) = 0
  · have hy : (y : ZMod p) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      intro hd
      exact hp.not_dvd_one (h.chain.cop.gcd_eq_one ▸
        Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp hx) hd)
    refine ⟨p,List.mem_range.mpr (Nat.lt_succ_self _),param_good h hk hp hn y hy ?_⟩
    intro i
    simp [phase,hx]
  · let t := ((y : ZMod p) / x).val
    have ht : t < p := ZMod.val_lt _
    refine ⟨t,List.mem_range.mpr (by omega),param_good h hk hp hn x hx ?_⟩
    intro i
    unfold phase
    rw [if_neg ht.ne,ZMod.natCast_mod,Nat.cast_add,Nat.cast_add,Nat.cast_mul,
      show (t : ZMod p) = (y : ZMod p)/x from ZMod.natCast_zmod_val _,
      add_mul,div_mul_cancel₀ _ hx]
theorem Parts.forced (h : Parts B w J x y s) (hk : k ≤ J+1)
    (hp : p.Prime) (hn : p ≠ 2) (hj : j ≤ J) (hd : p ∣ x+y/2^j) :
    Sieve.forced B p j (row s k) = true := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  have he : (↑((2:ℕ)^j) : ZMod p) * (↑x) + ↑y = 0 := by
    rw [← Nat.cast_mul, ← Nat.cast_add, ← h.eqn hj, ZMod.natCast_eq_zero_iff]
    exact dvd_mul_of_dvd_right hd _
  have hx : (x : ZMod p) ≠ 0 := by
    intro hx'
    rw [hx',mul_zero,zero_add] at he
    have ht := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp hx')
      ((ZMod.natCast_eq_zero_iff _ _).mp he)
    rw [h.chain.cop.gcd_eq_one] at ht
    exact hp.not_dvd_one ht
  apply param_good h hk hp hn x hx
  intro i
  unfold phase
  rw [if_neg (Nat.mod_lt _ hp.pos).ne,ZMod.natCast_mod,Nat.cast_add,Nat.cast_add,
      ZMod.natCast_mod,Nat.cast_sub (Nat.mod_lt _ hp.pos).le,ZMod.natCast_self,
      ZMod.natCast_mod,Nat.cast_mul,add_mul]
  have hy : (y : ZMod p) = -((↑((2:ℕ)^j) : ZMod p)* ↑x) := eq_neg_of_add_eq_zero_left
    (by rw [add_comm]; exact he)
  rw [hy,zero_sub,neg_mul]
end Sun303516.Sieve
end

/- Enumerate -/
section
namespace Sun303516.Sieve
open Nat Finset
def products : List ℕ → List ℕ
  | [] => [1]
  | p :: ps =>
    let rest := products ps
    rest ++ rest.map (fun z => p*z)
theorem products_complete (qs : List ℕ) (S : Finset ℕ) (hs : ∀ p ∈ S, p ∈ qs) :
    (∏ p ∈ S, p) ∈ products qs := by
  induction qs generalizing S with
  | nil =>
    have he : S = ∅ := Finset.eq_empty_of_forall_notMem (fun p h => by simpa using hs p h)
    simp [he,products]
  | cons q qs ih =>
    rw [products,List.mem_append]
    by_cases hq : q ∈ S
    · right
      refine List.mem_map.mpr ⟨∏ p ∈ S.erase q, p, ih _ ?_, ?_⟩
      · intro p hp
        obtain ⟨hne,hp⟩ := Finset.mem_erase.mp hp
        exact (List.mem_cons.mp (hs p hp)).resolve_left hne
      · exact Finset.mul_prod_erase S (fun t : ℕ => t) hq
    · left
      refine ih S ?_
      intro p hp
      exact (List.mem_cons.mp (hs p hp)).resolve_left (fun he => hq (he ▸ hp))
def primes (b : ℕ) : List ℕ :=
  (List.range (b+1)).filter (fun p => decide (p.Prime ∧ p ≠ 2))
def same (w i : ℕ) (r : List ℕ) (a : ℕ) : Bool :=
  if i = 0 then true
  else (a % 2^min 3 (w-i)) == ((r[0]?.getD 0) % 2^min 3 (w-i))
def options (B w i : ℕ) (ps r : List ℕ) :=
  (products (ps.filter fun p => forced B p i r)).filter (same w i r)
variable {B w J x y i j n p : ℕ} {s : ℕ → ℕ}
theorem Parts.options (h : Parts B w J x y s) (hi : i ≤ J) (ps : List ℕ)
    (hps : ps = primes (B*2^i)) : s i ∈ Sieve.options B w i ps (row s i) := by
  rw [Sieve.options,List.mem_filter]
  constructor
  · have he := Nat.prod_primeFactors_of_squarefree (h.fact i hi).1
    rw [← he]
    refine products_complete _ _ ?_
    intro p hp
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have hd' := hd.trans (h.divisor hi)
    have hn : p ≠ 2 := by rintro rfl; exact (h.odd hi).not_two_dvd_nat hd'
    have hb := h.chain.bounds i hi p hpr hd'
    rw [List.mem_filter,hps,primes,List.mem_filter,List.mem_range]
    exact ⟨⟨by omega,decide_eq_true ⟨hpr, hn⟩⟩,h.forced (by omega) hpr hn hi hd'⟩
  · by_cases he : i = 0
    · simp [same,he]
    rw [same,if_neg he,beq_iff_eq,row_get _ (Nat.pos_of_ne_zero he)]
    have h₀ := h.residue (i:=0) (by omega)
    rw [Nat.sub_zero] at h₀
    have hle : min 3 (w-i) ≤ min 3 w := min_le_min le_rfl (Nat.sub_le _ _)
    exact (h.residue hi).trans (h₀.of_dvd (Nat.pow_dvd_pow 2 hle)).symm
def reject (B code : ℕ) (r : List ℕ) : Bool :=
  let p := code / 16
  let j := code % 16
  if p ≤ 2 then false
  else if ¬ p.Prime then false
  else if j = 15 then !(localOK B p r)
  else if j < r.length ∧ (r[j]?.getD 0) % p = 0 then !(forced B p j r)
  else false
theorem Parts.accepted (h : Parts B w J x y s) (hn : n ≤ J+1)
    (code : ℕ) : reject B code (row s n) = false := by
  unfold reject
  dsimp only
  generalize hp : code / 16 = p
  generalize hj : code % 16 = j
  split
  · rfl
  next hge =>
    split
    · rfl
    next hpr =>
      have hp' := not_not.mp hpr
      have h2 : p ≠ 2 := by omega
      split
      · rw [h.local_test hn hp' h2]; rfl
      · split
        next hj' =>
          rw [row_len] at hj'
          have hd := hj'.2
          rw [row_get s hj'.1] at hd
          have hdiv := dvd_trans (Nat.dvd_of_mod_eq_zero hd) (h.divisor (i:=j) (by omega))
          rw [h.forced hn hp' h2 (by omega : j ≤ J) hdiv]; rfl
        · rfl
def validate (B : ℕ) (r kept : List ℕ) : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: others, code :: tail =>
    (if code = 0 then kept.contains a else reject B code (r ++ [a])) &&
      validate B r kept others tail
theorem validate_sound {r keep as hints : List ℕ} {a : ℕ}
    (hv : validate B r keep as hints = true)
    (ha : a ∈ as)
    (safe : ∀ code : ℕ, reject B code (r ++ [a]) = false) : a ∈ keep := by
  induction as generalizing hints with
  | nil => simp at ha
  | cons t ts ih =>
    cases hints with
    | nil => simp [validate] at hv
    | cons c cs =>
      rw [validate,Bool.and_eq_true] at hv
      rcases List.mem_cons.mp ha with h|h
      · subst t
        have hhead := hv.1
        split at hhead
        · exact List.contains_iff_mem.mp hhead
        · rw [safe] at hhead; contradiction
      · exact ih hv.2 h
structure Line where
  prefixRow : List ℕ
  kept : List ℕ
  hints : List ℕ
def inputs (lines : List Line) := lines.map Line.prefixRow
def outputs (lines : List Line) :=
  lines.flatMap fun L => L.kept.map fun a => L.prefixRow ++ [a]
def valid (B w i : ℕ) (ps : List ℕ) (lines : List Line) :=
  lines.all fun L => validate B L.prefixRow L.kept (options B w i ps L.prefixRow) L.hints
theorem advance {ps : List ℕ} {lines : List Line}
    (hp : ps = primes (B*2^i)) (hv : valid B w i ps lines = true)
    (h : Parts B w J x y s) (hi : i ≤ J)
    (hr : row s i ∈ inputs lines) : row s (i+1) ∈ outputs lines := by
  obtain ⟨L,hL,hrow⟩ := List.mem_map.mp hr
  have ht := List.all_eq_true.mp hv L hL
  rw [hrow] at ht
  have ha := validate_sound ht (h.options hi ps hp) (by
    intro c
    rw [← row_step]
    exact h.accepted (by omega) c)
  exact List.mem_flatMap.mpr ⟨L,hL,List.mem_map.mpr ⟨s i,ha,by rw [hrow,row_step]⟩⟩
theorem final_row (h : Parts B w J x y s) (hb : B ≤ 8) (hj : 4 ≤ J)
    (he : row s (J+1) = List.replicate (J+1) 1) : False := by
  have hy := h.chain.pos
  have hx := h.chain.odd.pos
  apply all_squares_impossible h.chain.cop (fun i => x+y/2^i) (by simp; omega)
    (h.odd (by omega)) (fun p hp hd => (h.chain.bounds _ (by omega) p hp hd).trans (by simpa))
    (fun i hi => h.eqn (by omega))
  intro i hi
  have hsi := row_get s (i:=i) (n:=J+1) (by omega)
  rw [he,List.getElem?_replicate] at hsi
  simp [show i < J+1 by omega] at hsi
  obtain ⟨z,hz⟩ := (h.fact i (by omega)).2
  rw [← hsi,mul_one] at hz
  exact ⟨z,hz.symm⟩
end Sun303516.Sieve
end

/- Chain7 -/
section
namespace Sun303516.Sieve.B7
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def ps0 : List ℕ := [3,5,7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def step0 : List Line := [
  ⟨[],[1,7,5,35,3,21,15,105],[0,0,0,0,0,0,0,0]⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem primes0 : ps0 = primes (7*2^0) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check0 : valid 7 7 0 ps0 step0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def ps1 : List ℕ := [3,5,7,11,13]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def step1 : List Line := [
  ⟨[1],[1,1001,65,385,33,273,2145,105],[0,0,0,0,0,0,0,0]⟩,
  ⟨[7],[143,55,39,15],[0,0,0,0]⟩,
  ⟨[5],[13,77,429,21],[0,0,0,0]⟩,
  ⟨[35],[11,3],[0,0]⟩,
  ⟨[3],[11,91,715,35],[0,0,0,0]⟩,
  ⟨[21],[13,5],[0,0]⟩,
  ⟨[15],[143,7],[0,0]⟩,
  ⟨[105],[1],[0]⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem primes1 : ps1 = primes (7*2^1) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check1 : valid 7 7 1 ps1 step1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem glue1 : outputs step0 = inputs step1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def ps2 : List ℕ := [3,5,7,11,13,17,19,23]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def step2 : List Line := [
  ⟨[1,1],[1,3289,897,33],[0,0,0,0]⟩,
  ⟨[1,1001],[],[209,177]⟩,
  ⟨[1,65],[57],[209,209,0,81]⟩,
  ⟨[1,385],[],[113,177]⟩,
  ⟨[1,33],[1],[0,49]⟩,
  ⟨[1,273],[],[209]⟩,
  ⟨[1,2145],[2737],[209,209,177,0]⟩,
  ⟨[1,105],[96577],[113,49,113,0]⟩,
  ⟨[7,143],[],[177,209]⟩,
  ⟨[7,55],[],[]⟩,
  ⟨[7,39],[55],[0]⟩,
  ⟨[7,15],[391],[112,0,112,49]⟩,
  ⟨[5,13],[],[]⟩,
  ⟨[5,77],[],[]⟩,
  ⟨[5,429],[],[]⟩,
  ⟨[5,21],[221],[80,49,80,0]⟩,
  ⟨[35,11],[],[80,112]⟩,
  ⟨[35,3],[323],[112,0,112,49]⟩,
  ⟨[3,11],[3,1995],[177,177,0,0]⟩,
  ⟨[3,91],[11],[0,209]⟩,
  ⟨[3,715],[8211],[209,209,177,0]⟩,
  ⟨[3,35],[51,289731],[113,81,113,81,113,0,113,0]⟩,
  ⟨[21,13],[165],[112,0]⟩,
  ⟨[21,5],[1173,12597],[112,81,112,81,112,0,112,0]⟩,
  ⟨[15,143],[23],[0,80,209,80]⟩,
  ⟨[15,7],[22287,663],[113,80,113,80,80,0,80,0]⟩,
  ⟨[105,1],[969,15249],[112,80,112,80,112,0,112,0]⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem primes2 : ps2 = primes (7*2^2) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check2 : valid 7 7 2 ps2 step2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem glue2 : outputs step1 = inputs step2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def ps3 : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def step3 : List Line := [
  ⟨[1,1,1],[1,5217],[0,0]⟩,
  ⟨[1,1,3289],[],[370,370]⟩,
  ⟨[1,1,897],[],[370,370,370,370]⟩,
  ⟨[1,1,33],[1,11137],[0,0,50,50]⟩,
  ⟨[1,65,57],[],[81,209]⟩,
  ⟨[1,33,1],[57,111777,1113,777],[177,177,177,177,0,0,0,0]⟩,
  ⟨[1,2145,2737],[],[177,81,81,177]⟩,
  ⟨[1,105,96577],[],[81,113,113,306]⟩,
  ⟨[7,39,55],[7],[209,209,0,178]⟩,
  ⟨[7,15,391],[399],[274,81,81,0]⟩,
  ⟨[5,21,221],[],[113]⟩,
  ⟨[35,3,323],[274659],[306,274,80,80,80,80,306,0]⟩,
  ⟨[3,11,3],[37259,371],[48,0,0,48]⟩,
  ⟨[3,11,1995],[],[48,177,306,48]⟩,
  ⟨[3,91,11],[],[113,113]⟩,
  ⟨[3,715,8211],[],[81,177]⟩,
  ⟨[3,35,51],[],[48,113,113,48]⟩,
  ⟨[3,35,289731],[],[113,48]⟩,
  ⟨[21,13,165],[],[]⟩,
  ⟨[21,5,1173],[],[48,48]⟩,
  ⟨[21,5,12597],[6293],[81,0]⟩,
  ⟨[15,143,23],[],[48,80]⟩,
  ⟨[15,7,22287],[],[113]⟩,
  ⟨[15,7,663],[],[113]⟩,
  ⟨[105,1,969],[],[80,80,306,48]⟩,
  ⟨[105,1,15249],[],[80,80]⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem primes3 : ps3 = primes (7*2^3) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check3 : valid 7 7 3 ps3 step3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem glue3 : outputs step2 = inputs step3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def ps4 : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def step4 : List Line := [
  ⟨[1,1,1,1],[1],[0,95]⟩,
  ⟨[1,1,1,5217],[23305],[755,51,51,755,755,287,0,755]⟩,
  ⟨[1,1,33,1],[],[178,95]⟩,
  ⟨[1,1,33,11137],[6969],[178,691,691,178,0,178,178,95]⟩,
  ⟨[1,33,1,57],[],[177,177]⟩,
  ⟨[1,33,1,111777],[],[177,49]⟩,
  ⟨[1,33,1,1113],[252601],[177,177,49,0]⟩,
  ⟨[1,33,1,777],[],[177]⟩,
  ⟨[7,39,55,7],[],[112]⟩,
  ⟨[7,15,391,399],[3320503,54223],[81,112,112,81,81,112,112,81,112,370,49,112,112,49,0,112,112,49,370,112,112,0,49,112,81,112,112,81,81,112,112,81]⟩,
  ⟨[35,3,323,274659],[7811,42357704051,13362629195,618995],[112,49,112,659,0,112,49,112,112,49,112,306,306,112,49,112,306,112,49,112,112,49,112,306,659,112,49,112,112,49,112,467,467,112,49,112,112,49,112,659,306,112,49,112,112,49,112,306,112,49,112,306,306,112,49,112,112,49,112,0,659,112,49,112,49,112,659,112,112,467,112,49,49,112,306,112,112,306,112,49,112,306,112,49,49,112,306,112,112,659,112,49,49,112,0,112,112,0,112,49,49,112,659,112,112,306,112,49,49,112,306,112,49,112,306,112,112,306,112,49,49,112,467,112,112,659,112,49]⟩,
  ⟨[3,11,3,37259],[],[177,595]⟩,
  ⟨[3,11,3,371],[757803],[115,115,177,177,177,177,287,0]⟩,
  ⟨[21,5,12597,6293],[],[274,112]⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem primes4 : ps4 = primes (7*2^4) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check4 : valid 7 7 4 ps4 step4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem glue4 : outputs step3 = inputs step4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def ps5 : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def step5 : List Line := [
  ⟨[1,1,1,1,1],[1],[0,191]⟩,
  ⟨[1,1,1,5217,23305],[],[755,595,755,1268]⟩,
  ⟨[1,1,33,11137,6969],[],[178,178]⟩,
  ⟨[1,33,1,1113,252601],[],[177]⟩,
  ⟨[7,15,391,399,3320503],[],[370,112,112,370,370,112,112,370]⟩,
  ⟨[7,15,391,399,54223],[],[370,112,112,370,370,112,112,370]⟩,
  ⟨[35,3,323,274659,7811],[],[112,112,112,112,112,112,112,112]⟩,
  ⟨[35,3,323,274659,42357704051],[],[112,112,112,112,467,80,659,80,112,112,112,112,80,1716,80,659]⟩,
  ⟨[35,3,323,274659,13362629195],[],[112,112,112,112,467,659,306,306,112,112,112,112,80,80,80,80]⟩,
  ⟨[35,3,323,274659,618995],[],[112,112,112,112,112,112,112,112]⟩,
  ⟨[3,11,3,371,757803],[],[]⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem primes5 : ps5 = primes (7*2^5) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check5 : valid 7 7 5 ps5 step5 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem glue5 : outputs step4 = inputs step5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem last : outputs step5 = [List.replicate (5+1) 1] := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem exclusion : NoChain 7 7 5 := by
  intro x y H
  obtain ⟨s,h⟩ := Sieve.split H (by decide)
  have h0 : row s 0 ∈ inputs step0 := by simp [row,inputs,step0]
  have h1 := advance primes0 check0 h (by decide) h0
  rw [glue1] at h1
  have h2 := advance primes1 check1 h (by decide) h1
  rw [glue2] at h2
  have h3 := advance primes2 check2 h (by decide) h2
  rw [glue3] at h3
  have h4 := advance primes3 check3 h (by decide) h3
  rw [glue4] at h4
  have h5 := advance primes4 check4 h (by decide) h4
  rw [glue5] at h5
  have h6 := advance primes5 check5 h (by decide) h5
  rw [last,List.mem_singleton] at h6
  exact final_row h (by decide) (by decide) h6
end Sun303516.Sieve.B7
end

/- Chain8 -/
section
namespace Sun303516.Sieve.B8
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def ps0 : List ℕ := [3,5,7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def step0 : List Line := [
  ⟨[],[1,7,5,35,3,21,15,105],[0,0,0,0,0,0,0,0]⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem primes0 : ps0 = primes (8*2^0) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check0 : valid 8 9 0 ps0 step0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def ps1 : List ℕ := [3,5,7,11,13]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def step1 : List Line := [
  ⟨[1],[1,1001,65,385,33,273,2145,105],[0,0,0,0,0,0,0,0]⟩,
  ⟨[7],[143,55,39,15],[0,0,0,0]⟩,
  ⟨[5],[13,77,429,21],[0,0,0,0]⟩,
  ⟨[35],[11,3],[0,0]⟩,
  ⟨[3],[11,91,715,35],[0,0,0,0]⟩,
  ⟨[21],[13,5],[0,0]⟩,
  ⟨[15],[143,7],[0,0]⟩,
  ⟨[105],[1],[0]⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem primes1 : ps1 = primes (8*2^1) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check1 : valid 8 9 1 ps1 step1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem glue1 : outputs step0 = inputs step1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def ps2 : List ℕ := [3,5,7,11,13,17,19,23,29,31]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def step2 : List Line := [
  ⟨[1,1],[1,3289,897,33],[0,0,0,0]⟩,
  ⟨[1,1001],[12673],[209,0,209,177]⟩,
  ⟨[1,65],[57],[209,209,0,81]⟩,
  ⟨[1,385],[],[113,177,177,81]⟩,
  ⟨[1,33],[1],[0,49]⟩,
  ⟨[1,273],[145],[209,0]⟩,
  ⟨[1,2145],[2737],[209,49,209,177,209,177,209,0]⟩,
  ⟨[1,105],[12673,290377,7657,96577],[113,49,113,0,49,113,0,113,49,113,0,113,113,49,113,0]⟩,
  ⟨[7,143],[],[177,112,112,209]⟩,
  ⟨[7,55],[],[112,81,112,177]⟩,
  ⟨[7,39],[55],[112,0]⟩,
  ⟨[7,15],[31,391,8671,198679],[0,112,49,112,112,0,112,49,112,0,112,49,0,112,49,112]⟩,
  ⟨[5,13],[10013],[80,0,209,80]⟩,
  ⟨[5,77],[93],[80,113,0,80]⟩,
  ⟨[5,429],[],[]⟩,
  ⟨[5,21],[29,351509,9269,221],[0,80,49,80,80,0,80,49,80,0,80,49,0,80,49,80]⟩,
  ⟨[35,11],[899],[0,112,80,112]⟩,
  ⟨[35,3],[13547,323,7163,86822723],[112,49,112,0,49,112,0,112,49,112,0,112,112,49,112,0]⟩,
  ⟨[3,11],[3,1995],[177,177,0,0]⟩,
  ⟨[3,91],[11,435],[0,209,209,0]⟩,
  ⟨[3,715],[2139,8211],[209,0,209,177,209,177,209,0]⟩,
  ⟨[3,35],[2139,38019,51,871131,1131,22971,13708851,289731],[113,81,113,81,81,113,81,113,81,113,81,113,113,81,113,81,113,0,113,0,0,113,0,113,0,113,0,113,113,0,113,0]⟩,
  ⟨[21,13],[29,165],[0,112,112,0]⟩,
  ⟨[21,5],[93,1653,1173,20036013,26013,528333,596037,12597],[81,112,81,112,112,81,112,81,112,81,112,81,81,112,81,112,0,112,0,112,112,0,112,0,112,0,112,0,0,112,0,112]⟩,
  ⟨[15,143],[23,84847],[80,0,209,80,209,80,80,0]⟩,
  ⟨[15,7],[87,1767,1054527,22287,27807,494247,663,11324703],[80,113,80,113,113,80,113,80,113,80,113,80,80,113,80,113,0,80,0,80,80,0,80,0,80,0,80,0,0,80,0,80]⟩,
  ⟨[105,1],[2001,40641,45849,969,1209,21489,15249,260468169],[112,80,112,80,80,112,80,112,80,112,80,112,112,80,112,80,112,0,112,0,0,112,0,112,0,112,0,112,112,0,112,0]⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem primes2 : ps2 = primes (8*2^2) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check2 : valid 8 9 2 ps2 step2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem glue2 : outputs step1 = inputs step2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def ps3 : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def step3 : List Line := [
  ⟨[1,1,1],[1,102601,177,5217],[0,0,0,0]⟩,
  ⟨[1,1,3289],[],[370,370]⟩,
  ⟨[1,1,897],[102601,469345],[370,50,0,370,50,370,370,0]⟩,
  ⟨[1,1,33],[1,11137],[0,0,50,50]⟩,
  ⟨[1,1001,12673],[],[177]⟩,
  ⟨[1,65,57],[],[81,209]⟩,
  ⟨[1,33,1],[57,111777,1113,777],[177,177,177,177,0,0,0,0]⟩,
  ⟨[1,273,145],[1,4209],[0,0]⟩,
  ⟨[1,2145,2737],[],[177,209,209,81,81,209,209,177]⟩,
  ⟨[1,105,12673],[],[81]⟩,
  ⟨[1,105,290377],[],[81,113,113,466]⟩,
  ⟨[1,105,7657],[],[81,113,498,113]⟩,
  ⟨[1,105,96577],[],[81,113,113,81,370,113,113,306]⟩,
  ⟨[7,39,55],[7],[209,209,0,178]⟩,
  ⟨[7,15,31],[231,9471],[81,81,0,0]⟩,
  ⟨[7,15,391],[39711,399],[274,274,81,81,81,81,0,0]⟩,
  ⟨[7,15,8671],[399,231],[466,370,210,466,210,466,466,370,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,466,370,0,466,0,466,466,370]⟩,
  ⟨[7,15,198679],[],[81,498]⟩,
  ⟨[5,13,10013],[],[80,209]⟩,
  ⟨[5,77,93],[31349],[113,177,0,177]⟩,
  ⟨[5,21,29],[10797,82533],[80,80,80,80,0,113,113,0]⟩,
  ⟨[5,21,351509],[],[]⟩,
  ⟨[5,21,9269],[],[]⟩,
  ⟨[5,21,221],[],[80,113]⟩,
  ⟨[35,11,899],[],[177,498,80,80,498,177,80,80]⟩,
  ⟨[35,3,13547],[35931],[370,306,80,80,80,80,370,0]⟩,
  ⟨[35,3,323],[35931,274659],[274,306,306,274,80,80,80,80,80,80,80,80,0,306,306,0]⟩,
  ⟨[35,3,7163],[],[80,306]⟩,
  ⟨[35,3,86822723],[],[498,498,80,80,80,80,498,498]⟩,
  ⟨[3,11,3],[37259,371],[48,0,0,48]⟩,
  ⟨[3,11,1995],[1403],[0,48,177,48,306,48,177,48]⟩,
  ⟨[3,91,11],[],[113,48,48,113]⟩,
  ⟨[3,91,435],[],[48]⟩,
  ⟨[3,715,2139],[],[48]⟩,
  ⟨[3,715,8211],[],[81,209,209,177]⟩,
  ⟨[3,35,2139],[],[498]⟩,
  ⟨[3,35,38019],[],[]⟩,
  ⟨[3,35,51],[59,505571],[0,48,48,113,113,48,48,0]⟩,
  ⟨[3,35,871131],[],[113,48]⟩,
  ⟨[3,35,1131],[],[48,48]⟩,
  ⟨[3,35,22971],[],[498,48]⟩,
  ⟨[3,35,13708851],[],[113,48]⟩,
  ⟨[3,35,289731],[],[370,48,113,48]⟩,
  ⟨[21,13,29],[301],[48,209,0,48]⟩,
  ⟨[21,13,165],[],[]⟩,
  ⟨[21,5,93],[77],[0,48]⟩,
  ⟨[21,5,1653],[77],[466,48,0,48]⟩,
  ⟨[21,5,1173],[],[48,48,48,48]⟩,
  ⟨[21,5,20036013],[],[48,498]⟩,
  ⟨[21,5,26013],[77],[48,81,81,48,48,81,81,48,466,48,48,466,0,48,48,370]⟩,
  ⟨[21,5,528333],[77],[48,81,81,48,0,48,48,370]⟩,
  ⟨[21,5,596037],[],[498]⟩,
  ⟨[21,5,12597],[6293],[81,0]⟩,
  ⟨[15,143,23],[],[48,80,80,48]⟩,
  ⟨[15,143,84847],[],[80,48]⟩,
  ⟨[15,7,87],[27511],[48,113,48,0]⟩,
  ⟨[15,7,1767],[],[48,498,498,48]⟩,
  ⟨[15,7,1054527],[],[]⟩,
  ⟨[15,7,22287],[],[113]⟩,
  ⟨[15,7,27807],[],[]⟩,
  ⟨[15,7,494247],[],[]⟩,
  ⟨[15,7,663],[],[113]⟩,
  ⟨[15,7,11324703],[],[48]⟩,
  ⟨[105,1,2001],[217],[80,0]⟩,
  ⟨[105,1,40641],[11977],[80,80,48,0]⟩,
  ⟨[105,1,45849],[],[80,80,80,80]⟩,
  ⟨[105,1,969],[11977],[80,80,80,80,0,48,306,48]⟩,
  ⟨[105,1,1209],[],[80,80]⟩,
  ⟨[105,1,21489],[],[80,306]⟩,
  ⟨[105,1,15249],[192577],[80,80,80,80,48,370,48,0]⟩,
  ⟨[105,1,260468169],[],[80,80,48,498]⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem primes3 : ps3 = primes (8*2^3) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check3 : valid 8 9 3 ps3 step3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem glue3 : outputs step2 = inputs step3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def ps4 : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def step4 : List Line := [
  ⟨[1,1,1,1],[1],[0,95]⟩,
  ⟨[1,1,1,102601],[],[755,595,947,947]⟩,
  ⟨[1,1,1,177],[1],[0,51]⟩,
  ⟨[1,1,1,5217],[23305],[755,51,51,755,755,287,0,755]⟩,
  ⟨[1,1,897,102601],[],[370,370]⟩,
  ⟨[1,1,897,469345],[],[370,370]⟩,
  ⟨[1,1,33,1],[],[178,178,95,287]⟩,
  ⟨[1,1,33,11137],[6969],[178,178,691,115,691,115,178,178,0,691,178,178,178,178,95,691]⟩,
  ⟨[1,33,1,57],[],[177,177]⟩,
  ⟨[1,33,1,111777],[],[177,49]⟩,
  ⟨[1,33,1,1113],[252601],[177,177,49,0]⟩,
  ⟨[1,33,1,777],[],[177]⟩,
  ⟨[1,273,145,1],[1],[0]⟩,
  ⟨[1,273,145,4209],[1],[0]⟩,
  ⟨[7,39,55,7],[],[112]⟩,
  ⟨[7,15,31,231],[4183,111343],[112,49,112,0,49,112,0,112]⟩,
  ⟨[7,15,31,9471],[16315303],[112,81,81,112,112,49,659,112,49,112,112,0,81,112,112,81]⟩,
  ⟨[7,15,391,39711],[4687],[112,370,0,112,979,112,112,370,81,112,112,81,112,81,81,112]⟩,
  ⟨[7,15,391,399],[3320503,54223],[81,112,112,81,81,112,112,81,112,370,49,112,112,49,0,112,112,49,370,112,112,0,49,112,81,112,112,81,81,112,112,81]⟩,
  ⟨[7,15,8671,399],[],[466,81,81,466,112,112,112,112,112,112,112,112,81,49,49,81,112,112,112,112,49,81,81,49,81,466,466,81,112,112,112,112]⟩,
  ⟨[7,15,8671,231],[],[81,112,112,49,112,370,81,112,112,466,81,112,81,112,112,49]⟩,
  ⟨[5,77,93,31349],[],[177,177,498,498,177,177,287,467]⟩,
  ⟨[5,21,29,10797],[8549],[0,49,979,49,383,49,979,49]⟩,
  ⟨[5,21,29,82533],[334589,259541,474112613,367769597,413,3667853,585221,5197347701,739565,6568076765,88205,783348605,29358511805,22773425045,3501473885,2716096565],[49,49,49,49,979,979,0,0,49,49,49,49,659,659,979,979,49,49,49,49,979,979,0,0,49,49,49,49,659,659,979,979,979,979,0,0,49,49,49,49,659,659,979,979,49,49,49,49,979,979,0,0,49,49,49,49,659,659,979,979,49,49,49,49,659,659,979,979,49,49,49,49,979,979,0,0,49,49,49,49,659,659,979,979,49,49,49,49,979,979,0,0,49,49,49,49,49,49,49,49,659,659,979,979,49,49,49,49,979,979,0,0,49,49,49,49,659,659,979,979,49,49,49,49,979,979,0,0]⟩,
  ⟨[35,3,13547,35931],[635],[112,112,370,49,49,370,112,112,0,49,112,112,112,112,49,947]⟩,
  ⟨[35,3,323,35931],[260147,24760067,395,37595],[112,112,306,49,49,306,112,112,49,306,112,112,112,112,306,49,49,947,112,112,112,112,0,49,112,112,0,49,49,947,112,112,112,112,49,947,0,49,112,112,0,49,112,112,112,112,49,947,306,49,112,112,112,112,49,306,112,112,49,306,306,49,112,112]⟩,
  ⟨[35,3,323,274659],[7811,42357704051,13362629195,618995],[112,49,112,659,0,112,49,112,112,49,112,306,306,112,49,112,306,112,49,112,112,49,112,306,659,112,49,112,112,49,112,467,467,112,49,112,112,49,112,659,306,112,49,112,112,49,112,306,112,49,112,306,306,112,49,112,112,49,112,0,659,112,49,112,49,112,659,112,112,467,112,49,49,112,306,112,112,306,112,49,112,306,112,49,49,112,306,112,112,659,112,49,49,112,0,112,112,0,112,49,49,112,659,112,112,306,112,49,49,112,306,112,49,112,306,112,112,306,112,49,49,112,467,112,112,659,112,49]⟩,
  ⟨[3,11,3,37259],[],[177,595]⟩,
  ⟨[3,11,3,371],[757803],[115,115,177,177,177,177,287,0]⟩,
  ⟨[3,11,1995,1403],[123],[979,306,177,177,177,177,0,306]⟩,
  ⟨[3,35,51,59],[107,1172827,29267,25123,24747,21243,6069147,66523920267],[0,81,81,0,81,191,191,81,81,0,0,81,191,81,81,191,191,81,81,191,81,0,0,81,81,191,191,81,0,81,81,0]⟩,
  ⟨[3,35,51,505571],[107],[0,81,659,81]⟩,
  ⟨[21,13,29,301],[],[112,112]⟩,
  ⟨[21,5,93,77],[27501,12549,69,334029],[112,0,112,0,0,112,0,112]⟩,
  ⟨[21,5,1653,77],[],[112,81]⟩,
  ⟨[21,5,26013,77],[15573309],[466,112,112,81,112,81,370,112,112,81,466,112,210,112,112,81,81,112,112,466,112,370,81,112,112,466,81,112,81,112,112,0]⟩,
  ⟨[21,5,528333,77],[6901],[0,112,112,370,112,81,81,112]⟩,
  ⟨[21,5,12597,6293],[],[274,112,274,112]⟩,
  ⟨[15,7,87,27511],[327,2904087,1003767,778623,39,346359,1422337839,1103308791,1239,11003559,12980919,10069311,1755663,15592043103,1548183,1200927,2218695,19704230295,1956495,1517655,264615,2350045815,2772353415,2150517135,2415,21447615,88075535415,68320275135,3422055,30391270455,10504421655,8148289695],[466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,0,0,979,979,979,979,0,0,979,979,659,659,659,659,979,979,0,0,979,979,979,979,0,0,979,979,659,659,659,659,979,979,979,979,0,0,0,0,979,979,659,659,979,979,979,979,659,659,979,979,0,0,0,0,979,979,659,659,979,979,979,979,659,659,659,659,979,979,979,979,659,659,979,979,0,0,0,0,979,979,659,659,979,979,979,979,659,659,979,979,0,0,0,0,979,979,979,979,659,659,659,659,979,979,0,0,979,979,979,979,0,0,979,979,659,659,659,659,979,979,0,0,979,979,979,979,0,0]⟩,
  ⟨[105,1,2001,217],[113,74835041,16535177,1589568401,53449,35396974393,4229929,406633777,505,32785,73896145,696385,238865,15507305,18903665,178145,249,23937,5289,3502677273,117777,11322201,1353,896033721,14209185,133905,301816785,19594184745,6720944505,63337065,77208945,5012465865],[466,0,466,0,112,112,112,112,112,112,112,112,466,0,466,0,112,112,112,112,466,0,466,0,466,0,466,0,112,112,112,112,0,466,0,466,112,112,112,112,112,112,112,112,0,466,0,466,112,112,112,112,0,466,0,466,0,466,0,466,112,112,112,112,0,466,0,466,112,112,112,112,112,112,112,112,0,466,0,466,112,112,112,112,0,466,0,466,0,466,0,466,112,112,112,112,466,0,466,0,112,112,112,112,112,112,112,112,466,0,466,0,112,112,112,112,466,0,466,0,466,0,466,0,112,112,112,112]⟩,
  ⟨[105,1,40641,11977],[14673,1905],[370,306,112,112,112,112,306,370,112,112,306,370,370,306,112,112,112,112,370,947,0,370,112,112,0,370,112,112,112,112,370,947]⟩,
  ⟨[105,1,969,11977],[189564393,10613765577,780441,74280201,1185,112785,394038345,22062321705],[274,306,112,112,112,112,306,274,112,112,306,274,274,306,112,112,112,112,274,306,306,274,112,112,306,274,112,112,112,112,274,306,274,306,112,112,112,112,306,274,112,112,306,274,274,306,112,112,112,112,274,306,306,274,112,112,306,274,112,112,112,112,274,306,112,112,306,0,947,306,112,112,947,306,112,112,112,112,306,0,306,947,112,112,112,112,0,306,112,112,0,306,306,947,112,112,112,112,306,947,0,306,112,112,0,306,112,112,112,112,306,947,306,0,112,112,112,112,947,306,112,112,947,306,306,0,112,112]⟩,
  ⟨[105,1,15249,192577],[10033,37682297],[370,979,0,370,112,112,112,112,112,112,112,112,0,370,370,979,112,112,112,112,659,370,370,979,370,979,659,370,112,112,112,112,112,112,112,112,370,274,274,370,274,370,370,274,112,112,112,112,274,370,370,274,112,112,112,112,112,112,112,112,370,274,274,370]⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem primes4 : ps4 = primes (8*2^4) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check4 : valid 8 9 4 ps4 step4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem glue4 : outputs step3 = inputs step4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def ps5 : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def step5 : List Line := [
  ⟨[1,1,1,1,1],[1],[0,95]⟩,
  ⟨[1,1,1,177,1],[],[947]⟩,
  ⟨[1,1,1,5217,23305],[],[755,755]⟩,
  ⟨[1,1,33,11137,6969],[],[178]⟩,
  ⟨[1,33,1,1113,252601],[],[177,851]⟩,
  ⟨[1,273,145,1,1],[33],[209,113,0,209]⟩,
  ⟨[1,273,145,4209,1],[],[209,466,209,191]⟩,
  ⟨[7,15,31,231,4183],[623752692855,15785535,2941935,75749474055,4526535,28789602855,9945122655,48355529440335],[112,498,112,498,112,498,112,498,498,112,498,112,498,112,498,112,498,112,498,112,498,112,498,112,112,498,112,498,112,498,112,498,112,498,112,498,112,498,112,498,498,112,498,112,498,112,498,112,498,112,498,112,498,112,498,112,112,498,112,498,112,498,112,498,112,179,112,179,112,179,112,179,179,112,179,112,179,112,179,112,179,112,179,112,179,112,179,112,112,179,112,179,112,179,112,179,112,179,112,179,112,179,112,179,179,112,179,112,179,112,179,112,179,112,179,112,179,112,179,112,112,179,112,179,112,179,112,179,112,498,112,498,112,498,112,498,498,112,498,112,498,112,498,112,498,112,498,112,498,112,498,112,112,498,112,498,112,498,112,498,112,498,112,498,112,498,112,498,498,112,498,112,498,112,498,112,498,112,498,112,498,112,498,112,112,498,112,498,112,498,112,498,112,319,112,1428,112,1428,112,0,1428,112,0,112,319,112,1428,112,1428,112,319,112,0,112,1428,112,112,0,112,1428,112,1428,112,319,112,0,112,1428,112,1428,112,319,1428,112,319,112,0,112,1428,112,1428,112,0,112,319,112,1428,112,112,319,112,1428,112,1428,112,0]⟩,
  ⟨[7,15,31,231,111343],[],[498,112,112,498,112,498,498,112,112,498,498,112,498,112,112,498,112,498,498,112,498,112,112,498,498,112,112,498,112,498,498,112,498,112,112,498,112,498,498,112,112,498,498,112,498,112,112,498,112,498,498,112,498,112,112,498,498,112,112,498,112,498,498,112,179,112,112,179,112,179,179,112,112,179,179,112,179,112,112,179,112,179,179,112,179,112,112,179,179,112,112,179,112,179,179,112,179,112,112,179,112,179,179,112,112,179,179,112,179,112,112,179,112,179,179,112,179,112,112,179,179,112,112,179,112,179,179,112,112,498,498,112,498,112,112,498,498,112,112,498,112,498,498,112,498,112,112,498,112,498,498,112,112,498,498,112,498,112,112,498,112,498,498,112,498,112,112,498,498,112,112,498,112,498,498,112,498,112,112,498,112,498,498,112,112,498,498,112,498,112,112,498,112,756,1652,112,1652,112,112,319,223,112,112,1652,112,1652,756,112,479,112,112,1652,112,1652,756,112,112,756,1652,112,1652,112,112,223,112,1652,756,112,319,112,112,1652,1652,112,112,223,112,756,1652,112,1652,112,112,479,112,756,1652,112,112,1652,756,112,223,112,112,1652]⟩,
  ⟨[7,15,31,9471,16315303],[],[498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,1652,659,659,1652,659,1652,1652,659,659,1652,1652,659,1652,659,659,1652,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,1652,659,659,1652,659,1652,1652,659,659,1652,1652,659,1652,659,659,1652,1652,659,659,1652,659,1652,1652,659,659,1652,1652,659,1652,659,659,1652,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,1652,659,659,1652,659,1652,1652,659,659,1652,1652,659,1652,659,659,1652,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,659,1652,1652,659,1652,659,659,1652,1652,659,659,1652,659,1652,1652,659,659,1652,1652,659,1652,659,659,1652,1652,659,659,1652,659,1652,1652,659,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,659,1652,1652,659,1652,659,659,1652,1652,659,659,1652,659,1652,1652,659,659,1652,1652,659,1652,659,659,1652,1652,659,659,1652,659,1652,1652,659,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112]⟩,
  ⟨[7,15,391,39711,4687],[],[370,370,112,112]⟩,
  ⟨[7,15,391,399,3320503],[],[370,112,112,370]⟩,
  ⟨[7,15,391,399,54223],[],[370,112,112,370]⟩,
  ⟨[5,21,29,10797,8549],[],[]⟩,
  ⟨[5,21,29,82533,334589],[],[80,659]⟩,
  ⟨[5,21,29,82533,259541],[],[979,80,979,80,80,659,80,659]⟩,
  ⟨[5,21,29,82533,474112613],[],[80]⟩,
  ⟨[5,21,29,82533,367769597],[],[979,80]⟩,
  ⟨[5,21,29,82533,413],[],[]⟩,
  ⟨[5,21,29,82533,3667853],[],[979,113,979,113]⟩,
  ⟨[5,21,29,82533,585221],[],[80,80,659,113,80,80,113,979]⟩,
  ⟨[5,21,29,82533,5197347701],[],[979,113,80,80,113,659,80,80,80,80,659,113,80,80,113,979]⟩,
  ⟨[5,21,29,82533,739565],[],[80,659]⟩,
  ⟨[5,21,29,82533,6568076765],[],[979,80,80,659]⟩,
  ⟨[5,21,29,82533,88205],[],[80]⟩,
  ⟨[5,21,29,82533,783348605],[],[979,979,80,80]⟩,
  ⟨[5,21,29,82533,29358511805],[],[]⟩,
  ⟨[5,21,29,82533,22773425045],[],[979,113]⟩,
  ⟨[5,21,29,82533,3501473885],[],[80,80,659,113,80,80,113,979]⟩,
  ⟨[5,21,29,82533,2716096565],[],[979,113,80,80,979,113,80,80,113,659,80,80,113,659,80,80,80,80,659,113,80,80,659,113,80,80,113,979,80,80,113,979]⟩,
  ⟨[35,3,13547,35931,635],[],[112,112]⟩,
  ⟨[35,3,323,35931,260147],[],[306,80,467,80,467,80,306,80,112,112,112,112,112,112,112,112]⟩,
  ⟨[35,3,323,35931,24760067],[],[112,80]⟩,
  ⟨[35,3,323,35931,395],[],[80,80,112,112]⟩,
  ⟨[35,3,323,35931,37595],[],[80,947,306,80,112,112,112,112,467,80,80,306,112,112,112,112,112,112,112,112,80,1652,306,80,112,112,112,112,947,80,80,306]⟩,
  ⟨[35,3,323,274659,7811],[],[112,112,112,112]⟩,
  ⟨[35,3,323,274659,42357704051],[],[112,112,467,80,112,112,80,659]⟩,
  ⟨[35,3,323,274659,13362629195],[],[112,112,467,306,112,112,80,80]⟩,
  ⟨[35,3,323,274659,618995],[],[112,112,112,112]⟩,
  ⟨[3,11,3,371,757803],[],[]⟩,
  ⟨[3,11,1995,1403,123],[],[306,48,48,306,48,177,177,48]⟩,
  ⟨[3,35,51,59,107],[],[]⟩,
  ⟨[3,35,51,59,1172827],[],[113,48]⟩,
  ⟨[3,35,51,59,29267],[],[113]⟩,
  ⟨[3,35,51,59,25123],[],[]⟩,
  ⟨[3,35,51,59,24747],[],[]⟩,
  ⟨[3,35,51,59,21243],[],[113,48]⟩,
  ⟨[3,35,51,59,6069147],[],[113,113,48,48]⟩,
  ⟨[3,35,51,59,66523920267],[],[]⟩,
  ⟨[3,35,51,505571,107],[],[947,48]⟩,
  ⟨[21,5,93,77,27501],[],[498,112,48,112,112,48,112,498,498,112,48,112,112,48,112,498,112,48,112,498,498,112,48,112,112,48,112,498,498,112,48,112,112,223,112,48,48,112,479,112,112,1652,112,48,48,112,1652,112,48,112,479,112,112,223,112,48,48,112,1652,112,112,1652,112,48]⟩,
  ⟨[21,5,93,77,12549],[207917564285,980645,9596534285,16118509813445],[112,498,112,48,112,48,112,498,498,112,48,112,48,112,498,112,48,112,498,112,498,112,48,112,112,48,112,498,112,498,112,48,112,48,112,498,112,498,112,48,48,112,498,112,498,112,48,112,498,112,48,112,48,112,498,112,112,498,112,48,112,48,112,498,112,319,112,48,112,48,112,0,1428,112,48,112,48,112,1428,112,48,112,319,112,0,112,48,112,112,48,112,1428,112,1428,112,48,112,48,112,1428,112,1428,112,48,48,112,319,112,0,112,48,112,1428,112,48,112,48,112,1428,112,112,319,112,48,112,48,112,0]⟩,
  ⟨[21,5,93,77,69],[],[112,48,498,112,112,48,498,112,112,287,48,112,112,287,48,112]⟩,
  ⟨[21,5,93,77,334029],[],[112,498,498,112,48,112,112,48,498,112,112,498,112,48,48,112,498,112,112,498,112,48,48,112,112,498,498,112,48,112,112,48,112,498,498,112,48,112,112,48,498,112,112,498,112,48,48,112,498,112,112,498,112,48,48,112,112,498,498,112,48,112,112,48,112,756,1652,112,48,112,112,48,223,112,112,1652,112,48,48,112,479,112,112,1652,112,48,48,112,112,756,1652,112,48,112,112,48,112,1652,756,112,48,112,112,48,1652,112,112,223,112,48,48,112,1652,112,112,479,112,48,48,112,112,1652,756,112,48,112,112,48]⟩,
  ⟨[21,5,26013,77,15573309],[],[112,112,112,112]⟩,
  ⟨[21,5,528333,77,6901],[],[498,48,112,112]⟩,
  ⟨[15,7,87,27511,327],[],[]⟩,
  ⟨[15,7,87,27511,2904087],[],[]⟩,
  ⟨[15,7,87,27511,1003767],[],[80,659]⟩,
  ⟨[15,7,87,27511,778623],[],[80,659,80,48]⟩,
  ⟨[15,7,87,27511,39],[],[80,80,659,113,80,80,48,48]⟩,
  ⟨[15,7,87,27511,346359],[],[80,80,659,113,80,80,48,48,80,80,48,48,80,80,113,979]⟩,
  ⟨[15,7,87,27511,1422337839],[],[80]⟩,
  ⟨[15,7,87,27511,1103308791],[],[80]⟩,
  ⟨[15,7,87,27511,1239],[],[]⟩,
  ⟨[15,7,87,27511,11003559],[],[]⟩,
  ⟨[15,7,87,27511,12980919],[],[80,659]⟩,
  ⟨[15,7,87,27511,10069311],[],[80,659]⟩,
  ⟨[15,7,87,27511,1755663],[],[80,80,659,113,80,80,48,48]⟩,
  ⟨[15,7,87,27511,15592043103],[],[80,80,659,113,80,80,48,48]⟩,
  ⟨[15,7,87,27511,1548183],[],[80]⟩,
  ⟨[15,7,87,27511,1200927],[],[80,80]⟩,
  ⟨[15,7,87,27511,2218695],[],[80,659]⟩,
  ⟨[15,7,87,27511,19704230295],[],[80,659]⟩,
  ⟨[15,7,87,27511,1956495],[],[]⟩,
  ⟨[15,7,87,27511,1517655],[],[]⟩,
  ⟨[15,7,87,27511,264615],[],[80]⟩,
  ⟨[15,7,87,27511,2350045815],[],[80,80]⟩,
  ⟨[15,7,87,27511,2772353415],[],[80,80,659,113,80,80,48,48]⟩,
  ⟨[15,7,87,27511,2150517135],[],[80,80,659,113,80,80,48,48]⟩,
  ⟨[15,7,87,27511,2415],[],[80,659]⟩,
  ⟨[15,7,87,27511,21447615],[],[80,659,80,48]⟩,
  ⟨[15,7,87,27511,88075535415],[],[]⟩,
  ⟨[15,7,87,27511,68320275135],[],[]⟩,
  ⟨[15,7,87,27511,3422055],[],[80]⟩,
  ⟨[15,7,87,27511,30391270455],[],[80]⟩,
  ⟨[15,7,87,27511,10504421655],[],[80,80,659,113,80,80,48,48]⟩,
  ⟨[15,7,87,27511,8148289695],[],[80,80,659,113,80,80,48,48,80,80,48,48,80,80,113,979]⟩,
  ⟨[105,1,2001,217,113],[],[112,466]⟩,
  ⟨[105,1,2001,217,74835041],[],[112]⟩,
  ⟨[105,1,2001,217,16535177],[],[112,48]⟩,
  ⟨[105,1,2001,217,1589568401],[],[112,466,48,112]⟩,
  ⟨[105,1,2001,217,53449],[],[112,466,112,223]⟩,
  ⟨[105,1,2001,217,35396974393],[],[112,112]⟩,
  ⟨[105,1,2001,217,4229929],[],[112]⟩,
  ⟨[105,1,2001,217,406633777],[],[112,466]⟩,
  ⟨[105,1,2001,217,505],[],[112,48]⟩,
  ⟨[105,1,2001,217,32785],[],[112,466,48,112]⟩,
  ⟨[105,1,2001,217,73896145],[],[112,466]⟩,
  ⟨[105,1,2001,217,696385],[],[112]⟩,
  ⟨[105,1,2001,217,238865],[],[112]⟩,
  ⟨[105,1,2001,217,15507305],[],[112,466]⟩,
  ⟨[105,1,2001,217,18903665],[],[112,466,112,1332]⟩,
  ⟨[105,1,2001,217,178145],[],[112,112]⟩,
  ⟨[105,1,2001,217,249],[],[112,466]⟩,
  ⟨[105,1,2001,217,23937],[],[112]⟩,
  ⟨[105,1,2001,217,5289],[],[112]⟩,
  ⟨[105,1,2001,217,3502677273],[],[112,466]⟩,
  ⟨[105,1,2001,217,117777],[],[112,466,48,112]⟩,
  ⟨[105,1,2001,217,11322201],[],[112,48]⟩,
  ⟨[105,1,2001,217,1353],[],[112,48,48,112]⟩,
  ⟨[105,1,2001,217,896033721],[],[112,466,48,112,48,112,112,1332]⟩,
  ⟨[105,1,2001,217,14209185],[],[112]⟩,
  ⟨[105,1,2001,217,133905],[],[112,466]⟩,
  ⟨[105,1,2001,217,301816785],[],[112,466]⟩,
  ⟨[105,1,2001,217,19594184745],[],[112]⟩,
  ⟨[105,1,2001,217,6720944505],[],[112,48,48,112]⟩,
  ⟨[105,1,2001,217,63337065],[],[112,466,48,112,48,112,112,287]⟩,
  ⟨[105,1,2001,217,77208945],[],[112,466,48,112]⟩,
  ⟨[105,1,2001,217,5012465865],[],[112,48]⟩,
  ⟨[105,1,40641,11977,14673],[],[112,112]⟩,
  ⟨[105,1,40641,11977,1905],[],[112,112]⟩,
  ⟨[105,1,969,11977,189564393],[],[112]⟩,
  ⟨[105,1,969,11977,10613765577],[],[112,112,80,48,112,112,947,80,112,112,80,48,112,112,306,80,112,112,306,80,112,112,80,48,112,112,947,80,112,112,80,48]⟩,
  ⟨[105,1,969,11977,780441],[],[112,112,112,112,112,112,112,112]⟩,
  ⟨[105,1,969,11977,74280201],[],[112,80]⟩,
  ⟨[105,1,969,11977,1185],[],[112,112]⟩,
  ⟨[105,1,969,11977,112785],[],[112,112,112,112,80,48,306,80,112,112,112,112,947,80,80,48]⟩,
  ⟨[105,1,969,11977,394038345],[],[112,112,112,112]⟩,
  ⟨[105,1,969,11977,22062321705],[],[112,80,112,80]⟩,
  ⟨[105,1,15249,192577,10033],[],[112,112]⟩,
  ⟨[105,1,15249,192577,37682297],[],[112,112]⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem primes5 : ps5 = primes (8*2^5) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check5 : valid 8 9 5 ps5 step5 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem glue5 : outputs step4 = inputs step5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def ps6 : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def step6 : List Line := [
  ⟨[1,1,1,1,1,1],[1],[0,191,95,95]⟩,
  ⟨[1,273,145,1,1,33],[],[383,209]⟩,
  ⟨[7,15,31,231,4183,623752692855],[],[81]⟩,
  ⟨[7,15,31,231,4183,15785535],[],[49,81,81,498,81,49,498,81,81,49,498,81,49,81,81,498,81,1428,49,81,1428,81,81,49,1428,81,81,49,81,1428,49,81]⟩,
  ⟨[7,15,31,231,4183,2941935],[],[498,81,81,498,81,1428,1428,81]⟩,
  ⟨[7,15,31,231,4183,75749474055],[],[81,49,498,81,81,49,498,81,81,1428,49,81,81,1428,49,81]⟩,
  ⟨[7,15,31,231,4183,4526535],[],[81,498,81,1428]⟩,
  ⟨[7,15,31,231,4183,28789602855],[],[49,81,81,498,81,49,1428,81]⟩,
  ⟨[7,15,31,231,4183,9945122655],[],[498,81,81,498,81,1428,1428,81]⟩,
  ⟨[7,15,31,231,4183,48355529440335],[],[81,49,49,81,498,81,81,498,81,1428,1428,81,49,81,81,49]⟩,
  ⟨[21,5,93,77,12549,207917564285],[],[81,81]⟩,
  ⟨[21,5,93,77,12549,980645],[],[81,1428,1428,81,498,81,81,498,498,81,81,498,81,1428,1428,81]⟩,
  ⟨[21,5,93,77,12549,9596534285],[],[81,1428,498,81,498,81,81,1428,1428,81,81,498,81,498,1428,81]⟩,
  ⟨[21,5,93,77,12549,16118509813445],[],[81,498,498,81,1428,81,81,1428,81,498,498,81,1428,81,81,1428,81,1428,1428,81,498,81,81,498,81,1428,1428,81,498,81,81,498]⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem primes6 : ps6 = primes (8*2^6) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check6 : valid 8 9 6 ps6 step6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem glue6 : outputs step5 = inputs step6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem last : outputs step6 = [List.replicate (6+1) 1] := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem exclusion : NoChain 8 9 6 := by
  intro x y H
  obtain ⟨s,h⟩ := Sieve.split H (by decide)
  have h0 : row s 0 ∈ inputs step0 := by simp [row,inputs,step0]
  have h1 := advance primes0 check0 h (by decide) h0
  rw [glue1] at h1
  have h2 := advance primes1 check1 h (by decide) h1
  rw [glue2] at h2
  have h3 := advance primes2 check2 h (by decide) h2
  rw [glue3] at h3
  have h4 := advance primes3 check3 h (by decide) h3
  rw [glue4] at h4
  have h5 := advance primes4 check4 h (by decide) h4
  rw [glue5] at h5
  have h6 := advance primes5 check5 h (by decide) h5
  rw [glue6] at h6
  have h7 := advance primes6 check6 h (by decide) h6
  rw [last,List.mem_singleton] at h7
  exact final_row h (by decide) (by decide) h7
end Sun303516.Sieve.B8
end

/- BelowEight -/
section
namespace Sun303516
open Nat
theorem Obstruction.ratio_eight {m : ℕ} (h : Obstruction m) : 8*m.totient ≤ m :=
  h.eight Sieve.B7.exclusion Sieve.B8.exclusion
end Sun303516
end

/- Amplify -/
section
noncomputable section
namespace Sun303516
open Finset Nat Analytic
theorem ratio_identity {x : ℕ} (_hx : 0 < x) :
    D x.primeFactors * (x.totient:ℝ) = x := by
  have hrel := Nat.totient_mul_prod_primeFactors x
  have hrel' : (x.totient:ℝ) * (∏ p ∈ x.primeFactors, (p:ℝ)) =
      x * ∏ p ∈ x.primeFactors, ((p:ℝ)-1) := by
    have hh := congrArg (fun n : ℕ => (n:ℝ)) hrel
    simp only [Nat.cast_mul,Nat.cast_prod] at hh
    refine hh.trans ?_
    congr 1
    apply prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le,Nat.cast_one]
  have hd : 0 < ∏ p ∈ x.primeFactors, ((p:ℝ)-1) :=
    prod_pos (fun p hp => sub_pos.mpr (prime_one (Nat.prime_of_mem_primeFactors hp)))
  rw [D,prod_div_distrib,div_mul_eq_mul_div,div_eq_iff hd.ne',mul_comm _ (x.totient:ℝ)]
  exact hrel'
theorem odd_totient_sq {g : ℕ} (ho : Odd g) (hs : Squarefree g) : g ≤ g.totient^2 := by
  have he : g.totient = ∏ p ∈ g.primeFactors, (p-1) := by
    have := Nat.totient_mul_prod_primeFactors g
    rw [prod_primeFactors_of_squarefree hs,mul_comm g.totient] at this
    exact Nat.eq_of_mul_eq_mul_left ho.pos this
  rw [he,← prod_pow]
  calc
    _ = ∏ p ∈ g.primeFactors, p := (prod_primeFactors_of_squarefree hs).symm
    _ ≤ _ := by
      refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
      intro p hp
      obtain ⟨hp',hne⟩ := oddFactor ho hp
      have hh : 2 ≤ p-1 := by have := hp'.two_le; omega
      rw [sq]
      exact le_trans (by omega : p ≤ (p-1)*2) (Nat.mul_le_mul_left _ hh)
theorem common_totient_sq {g p : ℕ} (ho : Odd g) (hs : Squarefree g)
    (hp : p.Prime) (hd : p ∣ g) :
    g*(p-1)^2 ≤ p*g.totient^2 := by
  obtain ⟨a,rfl⟩ := hd
  have h1 := odd_totient_sq (ho.of_dvd_nat (dvd_mul_left a p))
    (hs.squarefree_of_dvd (dvd_mul_left a p))
  rw [Nat.totient_mul (Nat.coprime_of_squarefree_mul hs),Nat.totient_prime hp,mul_pow,
    Nat.mul_assoc,Nat.mul_comm a]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
structure Setup (m g x y : ℕ) : Prop where
  obs : Obstruction m
  go : Odd g
  gm : g ∣ m
  gf : g ∣ m.totient
  xo : Odd x
  cyc : CyclicSet x.primeFactors
  rel : ∃ h : ℕ, 0 < h ∧ m = h*x ∧ g.totient*m.totient = h*y
  py : 0 < y
  cop : x.Coprime y
  twelve : 2^12 ∣ y
  many : 2^x.primeFactors.card ∣ 2*y
  upper : (x:ℝ) * (g.totient:ℝ)^2 ≤ 2*(g:ℝ)*y * D x.primeFactors
theorem Obstruction.normal_odd {m : ℕ} (h : Obstruction m) :
    ∃ δ u v : ℕ, (δ = 1 ∨ δ = 2) ∧ Odd u ∧ m = δ*u ∧
    m.totient = u.totient ∧ m.totient = δ*v ∧ 2^12 ∣ v := by
  have hm := h.large
  have hr := h.ratio_eight
  rcases Nat.even_or_odd m with he|ho
  · obtain ⟨u,rfl⟩ := he.two_dvd
    have ho := Nat.coprime_two_left.mp (Nat.coprime_of_squarefree_mul h.sqfree)
    have phi := Nat.totient_two_mul_of_odd ho
    have hk : 13 ≤ u.primeFactors.card := by
      by_contra! hf
      have := ratio_twelve ho (by omega)
      omega
    obtain ⟨v,hv⟩ : 2 ∣ (2*u).totient := (Nat.totient_even (by omega)).two_dvd
    have hh : 8192 ∣ u.totient := two_power ho hk
    exact ⟨2,u,v,.inr rfl,ho,rfl,phi,hv,by norm_num; omega⟩
  · refine ⟨1,m,m.totient,.inl rfl,ho,by simp,rfl,by simp,two_power ho ?_⟩
    by_contra! hf
    have := ratio_twelve ho (by omega)
    omega
theorem cyclic_remaining {x : ℕ} (ho : Odd x) (hc : x.Coprime x.totient) :
    CyclicSet x.primeFactors := by
  have hp : Primes x.primeFactors := fun _ he => Nat.prime_of_mem_primeFactors he
  refine ⟨hp,fun e => ho.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors e),?_⟩
  intro p h1 q h2 hd
  rw [← Nat.totient_prime (hp q h2)] at hd
  exact (hp p h1).coprime_iff_not_dvd.mp (hc.of_dvd_left (Nat.dvd_of_mem_primeFactors h1))
    (hd.trans (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors h2)))
theorem upper_calc {g x y δ : ℕ} (hδ : δ ≤ 2) (hx : 0 < x)
    (he : g.totient^2*x.totient = δ*g*y) :
    (x:ℝ) * (g.totient:ℝ)^2 ≤ 2*(g:ℝ)*y * D x.primeFactors := by
  have hh : (g.totient:ℝ)^2 * x.totient ≤ 2*(g:ℝ)*y := by
    exact_mod_cast (he.le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hδ)))
  have hpos : 0 < D x.primeFactors := D_pos fun _ hp => Nat.prime_of_mem_primeFactors hp
  calc
    _ = (g.totient:ℝ)^2 * x.totient * D x.primeFactors := by
      rw [mul_assoc,mul_comm (x.totient:ℝ),ratio_identity hx,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right hh hpos.le
theorem Obstruction.amplify {m : ℕ} (h : Obstruction m) : ∃ g x y, Setup m g x y := by
  obtain ⟨δ,u,v,hδ,ho,hm,hphi,hf,h12⟩ := h.normal_odd
  obtain ⟨x,w,hxw,hux,hvw⟩ := Nat.exists_coprime u v
  let g := u.gcd v
  change u = x*g at hux
  change v = w*g at hvw
  have hδp : 0 < δ := by omega
  have hδc : δ ∣ 2 := by rcases hδ with rfl|rfl <;> simp
  have hg : g ∣ u := Nat.gcd_dvd_left u v
  have hx : x ∣ u := ⟨g,hux⟩
  have go := ho.of_dvd_nat hg
  have xo := ho.of_dvd_nat hx
  have hum : u ∣ m := by rw [hm]; exact dvd_mul_left _ _
  have hgu : g ∣ m.totient := (show g ∣ v from Nat.gcd_dvd_right _ _).trans (by rw [hf]; exact dvd_mul_left _ _)
  have hsq := h.sqfree.squarefree_of_dvd hum
  have hcg : x.Coprime g := Nat.coprime_of_squarefree_mul (hux ▸ hsq)
  have hcf : x.Coprime m.totient := by
    rw [hf,hvw]
    exact (xo.coprime_two_right.of_dvd_right hδc).mul_right (hxw.mul_right hcg)
  have hp := Nat.totient_pos.mpr (show 0 < m by have := h.large; omega)
  have hw : 0 < w := by rw [hf,hvw] at hp; exact Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left hp)
  have hg' := Nat.totient_pos.mpr go.pos
  have hcg' := hcf.of_dvd_right (Nat.totient_dvd_of_dvd (hg.trans hum))
  have hcp := hcf.of_dvd_right (Nat.totient_dvd_of_dvd (hx.trans hum))
  have he : g.totient^2 * x.totient = δ*g*(g.totient*w) := by
    have ht : g.totient*x.totient = δ*(w*g) := by
      rw [← Nat.totient_mul hcg.symm,Nat.mul_comm g,← hux,← hphi,hf,hvw]
    rw [sq,mul_assoc,ht]
    ring
  refine ⟨g,x,g.totient*w,h,go,hg.trans hum,hgu,xo,cyclic_remaining xo hcp,
    ⟨δ*g, Nat.mul_pos hδp go.pos,?_,?_⟩,Nat.mul_pos hg' hw,hcg'.mul_right hxw,?_,?_,
    upper_calc (by omega : δ ≤ 2) xo.pos he⟩
  · rw [hm,hux]; ring
  · rw [hf,hvw]; ring
  · have hd : 2^12 ∣ w*g := hvw ▸ h12
    exact dvd_mul_of_dvd_right ((go.coprime_two_left.pow_left 12).dvd_of_dvd_mul_right hd) _
  · have hd := (two_power xo le_rfl).trans (Nat.totient_dvd_of_dvd (hx.trans hum))
    rw [hf,hvw,← mul_assoc] at hd
    have hδw := (go.coprime_two_left.pow_left _).dvd_of_dvd_mul_right hd
    exact hδw.trans (Nat.mul_dvd_mul hδc (dvd_mul_left _ _))
end Sun303516
end
end

/- Reduce -/
section
noncomputable section
namespace Sun303516
open Finset Nat Analytic
namespace Setup
variable {m g x y B w J p : ℕ} (h : Setup m g x y)
include h
theorem y_le : y ≤ x := by
  obtain ⟨d,hd,hm,hf⟩ := h.rel
  have hh := h.obs.common g h.gm h.gf
  rw [hf,hm] at hh
  exact Nat.le_of_mul_le_mul_left hh hd
theorem bound_ratio :
    (x:ℝ) ≤ 2 * D x.primeFactors * y := by
  have hs := h.obs.sqfree.squarefree_of_dvd h.gm
  have h1 : (g:ℝ) ≤ (g.totient:ℝ)^2 := by exact_mod_cast odd_totient_sq h.go hs
  have hg : 0 < (g:ℝ) := by exact_mod_cast h.go.pos
  apply le_of_mul_le_mul_right _ hg
  calc
    _ ≤ (x:ℝ) * (g.totient:ℝ)^2 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ _ := h.upper.trans (by apply le_of_eq; ring)
theorem exception (hp : p.Prime) (hd : p ∣ g) :
    (p:ℝ) < 2*D x.primeFactors + 2 := by
  have hs := h.obs.sqfree.squarefree_of_dvd h.gm
  have h1 : (g:ℝ) * ((p:ℝ)-1)^2 ≤ p * (g.totient:ℝ)^2 := by
    have hc := common_totient_sq h.go hs hp hd
    have hc' := (Nat.cast_le (α:=ℝ)).mpr hc
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hp.one_le,Nat.cast_one,Nat.cast_mul,Nat.cast_pow] at hc'
    exact hc'
  have h2 : (y:ℝ) ≤ x := by exact_mod_cast h.y_le
  have hg : 0 < (g:ℝ) := by exact_mod_cast h.go.pos
  have hy : 0 < (y:ℝ) := by exact_mod_cast h.py
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have h3 : ((p:ℝ)-1)^2 ≤ 2*D x.primeFactors * p := by
    apply le_of_mul_le_mul_left _ (mul_pos hy hg)
    calc
      _ = (y:ℝ)*(g*((p:ℝ)-1)^2) := mul_assoc _ _ _
      _ ≤ (x:ℝ)*(p*(g.totient:ℝ)^2) := mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = (x:ℝ)*(g.totient:ℝ)^2*p := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right h.upper hp0.le).trans (by apply le_of_eq; ring)
  apply lt_of_mul_lt_mul_right _ hp0.le
  nlinarith only [h3]
theorem high (hw : w ≤ 12 ∨ w+1 ≤ x.primeFactors.card) : 2^w ∣ y := by
  rcases hw with hw|hw
  · exact (Nat.pow_dvd_pow 2 hw).trans h.twelve
  · have hd := (Nat.pow_dvd_pow 2 hw).trans h.many
    rw [pow_succ',Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at hd
    exact hd
theorem to_chain (hb : 2*D x.primeFactors < B)
    (hex : ∀ p : ℕ, p.Prime → (p:ℝ) < 2*D x.primeFactors + 2 → p ≤ B)
    (hw : w ≤ 12 ∨ w+1 ≤ x.primeFactors.card) (hj : J < w) :
    Chain B w J x y := by
  have hy := h.high hw
  refine ⟨h.py,h.xo,h.cop,hy,?_⟩
  intro i hi q hq hd
  by_cases hqg : q ∣ g
  · exact (hex q hq (h.exception hq hqg)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hiy : 2^(i+1) ∣ y := (Nat.pow_dvd_pow 2 (by omega : i+1 ≤ w)).trans hy
  have hdy := (Nat.pow_dvd_pow 2 (by omega : i ≤ w)).trans hy
  have hodd : Odd q := by
    have he : 2 ∣ y/2^i := by
      obtain ⟨u,hu⟩ := hiy
      rw [hu,pow_succ,mul_assoc,Nat.mul_div_cancel_left _ (by positivity)]
      exact dvd_mul_right _ _
    exact (h.xo.add_even (even_iff_two_dvd.mpr he)).of_dvd_nat hd
  obtain ⟨d,hd0,hm,hf⟩ := h.rel
  have hv : q ∣ 2^i*m+g.totient*m.totient := by
    have he : 2^i*m+g.totient*m.totient = d*(2^i*(x+y/2^i)) := by
      rw [Nat.mul_add (2^i) x,Nat.mul_div_cancel' hdy,hf,hm,Nat.mul_add d,Nat.mul_left_comm]
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _
  have hdd : 2^i ∣ (q-1)*(g.totient*m.totient) := by
    rw [hf]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hdy _) _
  have hs := h.obs.shifts g (2^i) q h.gm h.gf (by positivity) hq
    (hq.coprime_iff_not_dvd.mpr hqg).symm (h.go.coprime_two_right.pow_right i)
    (hodd.coprime_two_right.pow_right i) hv hdd
  rw [hf,hm,mul_left_comm (q-1),mul_left_comm (2^i)] at hs
  have hs' := Nat.le_of_mul_le_mul_left hs hd0
  have hv' : x < B*y := by
    have hy' : 0 < (y:ℝ) := by exact_mod_cast h.py
    exact_mod_cast h.bound_ratio.trans_lt (mul_lt_mul_of_pos_right hb hy')
  have hl := hs'.trans_lt (Nat.mul_lt_mul_of_pos_left hv' (by positivity))
  rw [← mul_assoc,mul_comm (2^i)] at hl
  have := Nat.lt_of_mul_lt_mul_right hl
  omega
theorem normal_chain (hb : 2*D x.primeFactors + 2 ≤ B)
    (hw : w ≤ 12 ∨ w+1 ≤ x.primeFactors.card) (hj : J < w) : Chain B w J x y :=
  h.to_chain (by linarith) (fun p _ hp => by exact_mod_cast (hp.le.trans hb)) hw hj
theorem four_le : 4 ≤ D x.primeFactors := by
  by_contra! hn
  apply Sieve.B8.exclusion x y
  apply h.to_chain (by norm_num; linarith) _ (.inl (by decide)) (by decide)
  intro p hp he
  have hp9 : p < 10 := by exact_mod_cast (by linarith : (p:ℝ) < 10)
  have : p ≠ 9 := by rintro rfl; exact (by decide : ¬ Nat.Prime 9) hp
  omega
end Setup
end Sun303516
end
end

/- Triple -/
section
noncomputable section
namespace Sun303516
open Finset Real Analytic Height
variable {B w J m g x y : ℕ} {L : ℝ}
theorem adjacent_coprime (hc : x.Coprime y) (hy : 2 ∣ y) :
    (x+y/2).Coprime (x+y) := by
  have hf : x.Coprime (y/2) := hc.of_dvd_right (Nat.div_dvd_of_dvd hy)
  have ht : y = y/2+y/2 := by omega
  have hu : x+y = y/2+(x+y/2) := by omega
  rw [hu,Nat.coprime_add_self_right,Nat.coprime_add_self_left]
  exact hf
theorem common_adjacent (hc : x.Coprime y) (hy : 2 ∣ y) :
    (3*(x+y/2)).gcd (x+y) ∣ 3 := by
  have hp := (adjacent_coprime hc hy).symm.of_dvd_left (Nat.gcd_dvd_right (3*(x+y/2)) (x+y))
  exact hp.dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _)
theorem odd_smooth_frame (c : Chain B 12 2 x y) (hb : 3 ≤ B) (hv : y ≤ x) :
    ∃ a b C : ℕ, 0 < a ∧ 0 < b ∧ 0 < C ∧ a-b = C ∧ a.Coprime b ∧
      a ≤ 12*C ∧ b ≤ 12*C ∧ x+y ≤ 12*C ∧
      a.primeFactors ⊆ Nat.primesLE (2*B) ∧ b.primeFactors ⊆ Nat.primesLE (2*B) ∧
      ∀ p ∈ C.primeFactors, p ≤ 4*B := by
  have hd : 4 ∣ y := (by decide : 4 ∣ 2^12).trans c.high
  have hy := c.pos
  have hx := c.odd.pos
  let d := (3*(x+y/2)).gcd (x+y)
  have hd3 : d ∣ 3 := common_adjacent c.cop (by omega)
  have hdp := Nat.pos_of_dvd_of_pos hd3 (by decide : 0 < 3)
  have hdl := Nat.le_of_dvd (by decide : 0 < 3) hd3
  obtain ⟨a,b,hcop,ha,hb'⟩ := Nat.exists_coprime (3*(x+y/2)) (x+y)
  change 3*(x+y/2) = a*d at ha
  change x+y = b*d at hb'
  have hne : b < a := Nat.lt_of_mul_lt_mul_right (show b*d < a*d by omega)
  have hb0 : 0 < b := Nat.pos_of_mul_pos_right (show 0 < b*d by omega)
  have ha0 := hb0.trans hne
  let C := a-b
  have hc0 : 0 < C := Nat.sub_pos_of_lt hne
  have he : 2*(x+y/4) = C*d := by
    unfold C
    rw [Nat.sub_mul]
    omega
  have h1 : 2*(x+y/4) ≤ C*3 := he.le.trans (Nat.mul_le_mul_left _ hdl)
  have h2 : a ≤ 3*(x+y/2) := by rw [ha]; exact Nat.le_mul_of_pos_right _ hdp
  have h3 : b ≤ x+y := by rw [hb']; exact Nat.le_mul_of_pos_right _ hdp
  refine ⟨a,b,C,ha0,hb0,hc0,rfl,hcop,by omega,by omega,by omega,?_,?_,?_⟩
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hp0 := (Nat.dvd_of_mem_primeFactors hp).trans (show a ∣ 3*(x+y/2) from ⟨_,ha⟩)
    refine Nat.mem_primesLE.mpr ⟨?_,hp'⟩
    rcases hp'.dvd_mul.mp hp0 with hh|hh
    · exact (Nat.le_of_dvd (by decide : 0 < 3) hh).trans (by omega)
    · have ht := c.bounds 1 (by decide) p hp' (by simpa using hh)
      simp only [pow_one] at ht
      omega
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hp0 := (Nat.dvd_of_mem_primeFactors hp).trans (show b ∣ x+y from ⟨_,hb'⟩)
    have ht := c.bounds 0 (by decide) p hp' (by simpa using hp0)
    simp only [pow_zero,mul_one] at ht
    exact Nat.mem_primesLE.mpr ⟨by omega,hp'⟩
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hp0 := (Nat.dvd_of_mem_primeFactors hp).trans (show C ∣ 2*(x+y/4) from ⟨_,he⟩)
    rcases hp'.dvd_mul.mp hp0 with hh|hh
    · exact (Nat.le_of_dvd (by decide : 0 < 2) hh).trans (by omega)
    · have ht := c.bounds 2 (by decide) p hp' (by norm_num; exact hh)
      norm_num at ht
      omega
theorem Setup.height (h : Setup m g x y) (est : Estimate)
    (hb : 3 ≤ B) (hl : 28 ≤ L) (hB : 2*D x.primeFactors+2 ≤ B)
    (hp : ((Nat.primesLE (2*B)).card:ℝ) ≤ L) (hn : (4:ℝ)*B ≤ 12*L) :
    ∃ C : ℕ, 0 < C ∧ x+y ≤ 12*C ∧ Height.bound C < Height.guard L := by
  have c := h.normal_chain hB (Or.inl le_rfl) (by decide : 2 < 12)
  obtain ⟨a,b,C,ha,hb',hc,he,hcop,ha',hb'',hx,hA,hB',hC⟩ :=
    odd_smooth_frame c hb h.y_le
  refine ⟨C,hc,hx,primitive_difference est hl (by omega) hp
    (by push_cast; linarith) ha hb' hc he hcop ha' hb'' hA hB' ?_⟩
  intro p hp'
  exact le_trans (by exact_mod_cast hC p hp' : (p:ℝ) ≤ 4*B) hn
theorem height_card {C : ℕ} (hc : 0 < C) (hx : 0 < x) (hxy : x+y ≤ 12*C) :
    (x.primeFactors.card:ℝ) ≤ exp (Height.bound C) := by
  have hh : 2^x.primeFactors.card ≤ x := by
    have h1 : (∏ _p ∈ x.primeFactors, 2) ≤ ∏ p ∈ x.primeFactors, p :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le
    rw [prod_const] at h1
    exact h1.trans (Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd x))
  have he : (2:ℝ)^x.primeFactors.card ≤ 12*(C:ℝ) := by
    exact_mod_cast (show 2^x.primeFactors.card ≤ 12*C by omega)
  have ht := log_le_log (by positivity) he
  rw [exp_bound hc]
  rw [log_pow] at ht
  have hi : 1/2 ≤ log 2 := by linarith [log_two_gt_d9]
  linarith only [ht,mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) x.primeFactors.card)]
end Sun303516
end
end

/- Box -/
section
noncomputable section
namespace Sun303516
open Finset Real Analytic Height
def Boxed (P E x : ℕ) : Prop :=
  Odd x ∧ ∀ p ∈ x.primeFactors, p ≤ P ∧ x.factorization p ≤ 2^E
def Separated (P b E : ℕ) : Prop :=
  ∀ x y : ℕ, Boxed P E x → Boxed P E y → x ≡ y [MOD 2^(b+2)] → 1025*y ≤ 1024*x → x ≤ 2*y → False
variable {B b P E m g x y C : ℕ} {L : ℝ}
theorem shift_box (h : Chain B 12 2 x y)
    (hc : 0 < C) (hd : x+y ≤ 12*C) (he : Height.bound C < Height.guard L)
    (hle : Height.guard L ≤ E*log 2) {i : ℕ} (hi : i ≤ 1) :
    Boxed (2*B) E (x+y/2^i) := by
  have hhi : 2^(i+1) ∣ y := (Nat.pow_dvd_pow 2 (by omega : i+1 ≤ 12)).trans h.high
  have ho : Odd (x+y/2^i) := by
    obtain ⟨a,ha⟩ := hhi
    rw [ha,pow_succ,Nat.mul_assoc,Nat.mul_div_cancel_left _ (by positivity)]
    exact h.odd.add_even (even_iff_two_dvd.mpr (dvd_mul_right _ _))
  refine ⟨ho,?_⟩
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hd' := Nat.dvd_of_mem_primeFactors hp
  have hle1 := h.bounds i (by omega) p hp' hd'
  have hl : x+y/2^i ≤ 12*C := by have := Nat.div_le_self y (2^i); omega
  have he' := (exponent_le hp' ho.pos hl)
  rw [← exp_bound hc] at he'
  have he'' := he'.trans (exp_le_exp.mpr (he.le.trans hle))
  rw [exp_nat_mul, exp_log (by norm_num : (0:ℝ)<2)] at he''
  refine ⟨hle1.trans ?_,by exact_mod_cast he''⟩
  rw [mul_comm 2]
  exact Nat.mul_le_mul_left _ (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hi)
theorem gap_contra (h : Setup m g x y) (hb : x ≤ 282*y) (hs : Separated P b E)
    (hz : Boxed P E (x+y)) (hz' : Boxed P E (x+y/2)) :
    x.primeFactors.card < b+4 := by
  by_contra! hk
  have hd := h.high (w:=b+3) (Or.inr hk)
  have hh := (Nat.pow_dvd_pow 2 (by omega : b+2 ≤ b+3)).trans hd
  have hh' : 2^(b+2) ∣ y/2 := by
    obtain ⟨a,ha⟩ := hd
    rw [ha,show b+3=b+2+1 by omega,pow_succ' 2 (b+2),Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact dvd_mul_right _ _
  have he : x+y ≡ x+y/2 [MOD 2^(b+2)] := Nat.ModEq.add_left x
    ((Nat.modEq_zero_iff_dvd.mpr hh).trans (Nat.modEq_zero_iff_dvd.mpr hh').symm)
  exact hs _ _ hz hz' he (by omega) (by have := h.y_le; omega)
theorem Setup.limit (h : Setup m g x y) (est : Estimate) (hsmall : B ≤ 282)
    (hb : 3 ≤ B) (hl : 28 ≤ L) (hB : 2*D x.primeFactors+2 ≤ B)
    (hp : ((Nat.primesLE (2*B)).card:ℝ) ≤ L) (hn : (4:ℝ)*B ≤ 12*L)
    (he : Height.guard L ≤ E*log 2) (hs : Separated (2*B) b E) :
    x.primeFactors.card < b+4 := by
  obtain ⟨C,hc,hd,hu⟩ := h.height est hb hl hB hp hn
  have ch := h.normal_chain hB (Or.inl le_rfl) (by decide : 2 < 12)
  have hu' : 2*D x.primeFactors ≤ 282 := by
    have hv : (B:ℝ) ≤ 282 := by exact_mod_cast hsmall
    linarith
  have hxy : x ≤ 282*y := by
    exact_mod_cast h.bound_ratio.trans (mul_le_mul_of_nonneg_right hu' (Nat.cast_nonneg y))
  apply gap_contra h hxy hs
  · simpa using shift_box ch hc hd hu he (by decide : 0 ≤ 1)
  · simpa using shift_box ch hc hd hu he (by decide : 1 ≤ 1)
end Sun303516
end
end

/- Abel -/
section
noncomputable section
namespace Sun303516.Analytic
open Finset Real
variable {S : Finset ℕ} {L T t : ℝ}
def budget (t : ℝ) := 25 + 17 * (log (t-5) - log 15 + 10/15 - 10/(t-5))
def damped (S : Finset ℕ) (t : ℝ) := D S - (S.card:ℝ) * D S * exp (-t)
theorem budget_deriv (ht : 20 ≤ t) : HasDerivAt budget (17*(t+5)/(t-5)^2) t := by
  have ht5 : t-5 ≠ 0 := by linarith
  have hh : HasDerivAt (fun u : ℝ => u-5) 1 t := (hasDerivAt_id' _).sub_const _
  have h1 := (hh.log ht5).sub_const (log 15)
  have h2 := (hasDerivAt_const t (10:ℝ)).div hh ht5
  convert (((h1.add_const (10/15)).sub h2).const_mul (17:ℝ)).const_add (25:ℝ) using 1
  all_goals first | rfl | (field_simp; ring)
theorem damped_deriv (S : Finset ℕ) (t : ℝ) :
    HasDerivAt (damped S) ((S.card:ℝ)*D S*exp (-t)) t := by
  have hh : HasDerivAt (fun u : ℝ => -u) (-1) t := (hasDerivAt_id' _).neg
  convert ((hh.exp.const_mul ((S.card:ℝ)*D S)).const_sub (D S)) using 1
  all_goals first | rfl | simp | ring
theorem CyclicSet.interpolate (h : CyclicSet S) (hL : 20 ≤ L) (hT : L ≤ T)
    (hs : ∀ p ∈ S, log p ≤ L) (hb : damped S L ≤ budget L) :
    damped S T ≤ budget T := by
  let f := fun u => budget u - damped S u
  let g := fun u => 17*(u+5)/(u-5)^2 - (S.card:ℝ)*D S*exp (-u)
  have hd (u : ℝ) (hu : u ∈ Set.Ici L) : HasDerivAt f (g u) u :=
    (budget_deriv (hL.trans hu)).sub (damped_deriv S u)
  have hm : MonotoneOn f (Set.Ici L) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=g) (convex_Ici L)
    · exact fun u hu => (hd u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hd u (interior_subset hu)).hasDerivWithinAt
    · intro u hu
      have hlu : L ≤ u := interior_subset hu
      exact sub_nonneg.mpr (h.count_neg_exp (hL.trans hlu) (fun p hp => (hs p hp).trans hlu))
  have ht := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hT) hT
  exact sub_nonneg.mp ((sub_nonneg.mpr hb).trans ht)
theorem no_up_jump (h : Primes S) {p : ℕ} (hp : Nat.Prime p) (hn : p ∉ S) :
    damped (insert p S) (log p) ≤ damped S (log p) := by
  have he : D (insert p S) = (p:ℝ)/(p-1:ℝ)*D S := by rw [D,prod_insert hn,D]
  have hpp := prime_one hp
  have hp0 : (0:ℝ) < p := by linarith
  have hp1 : (0:ℝ) < p-1 := by linarith
  have hd := D_pos h
  rw [damped,damped,he,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,exp_neg,exp_log hp0]
  field_simp
  nlinarith only [show 0 ≤ (S.card:ℝ)*D S by positivity]
theorem CyclicSet.at_twenty (h : CyclicSet S) (hs : ∀ p ∈ S, log p ≤ 20) :
    damped S 20 ≤ budget 20 := by
  have hn : 0 ≤ (20:ℝ) := by norm_num
  have h1 := h.D_le ((bounded_iff h.primes).mpr hs) (cutoff_pos hn)
  have h2 := log_cutoff hn
  have h3 : budget 20 = 25 := by norm_num [budget]
  rw [h3,damped]
  have hd := D_pos h.primes
  exact (sub_le_self _ (by positivity)).trans (by linarith)
theorem CyclicSet.damped_le (h : CyclicSet S) (ht : 20 ≤ t)
    (hs : ∀ p ∈ S, log p ≤ t) : damped S t ≤ budget t := by
  induction S using Finset.induction_on_max generalizing t with
  | empty =>
    have hu : ∀ p ∈ (∅:Finset ℕ), log p ≤ 20 := by simp
    exact h.interpolate le_rfl ht hu (h.at_twenty hu)
  | insert p S hm ih =>
    have hn : p ∉ S := fun he => lt_irrefl _ (hm p he)
    have h0 := h.primes p (mem_insert_self ..)
    have h1 := h.sub (subset_insert p S)
    have hb : ∀ q ∈ S, log q ≤ log p := by
      intro q hq
      exact log_le_log (by exact_mod_cast (h1.primes q hq).pos) (by exact_mod_cast (hm q hq).le)
    have hmax : ∀ q ∈ insert p S, log q ≤ log p := by
      intro q hq
      rcases mem_insert.mp hq with rfl|he
      · exact le_rfl
      · exact hb q he
    rcases le_total (log p) 20 with hp|hp
    · have hv := fun q hq => (hmax q hq).trans hp
      exact h.interpolate le_rfl ht hv (h.at_twenty hv)
    · exact h.interpolate hp (hs p (mem_insert_self ..)) hmax
        ((no_up_jump h1.primes h0 hn).trans (ih h1 hp hb))
theorem CyclicSet.product_le (h : CyclicSet S) (ht : 20 ≤ t)
    (hs : ∀ p ∈ S, log p ≤ t) : D S ≤ 37 + 17 * log (t/15) := by
  have hn : 0 < t-5 := by linarith
  have hd := h.damped_le ht hs
  have hc := h.count_neg_exp ht hs
  have hlog : log (t-5) ≤ log t := log_le_log hn (by linarith)
  have hr : 17*(t+5)/(t-5)^2 ≤ 17*(10/(t-5)) := by
    field_simp
    linarith
  rw [log_div (by linarith : t ≠ 0) (by norm_num)]
  unfold damped budget at hd
  linarith
end Sun303516.Analytic
end
end

/- Tail -/
section
noncomputable section
namespace Sun303516.Analytic
open Finset Real
variable {P S : Finset ℕ} {T : ℝ}
theorem D_step (_h : Primes S) {p : ℕ} (hp : Nat.Prime p) (hn : p ∉ S) :
    D (insert p S) - D S = D (insert p S) / p := by
  have hp' := prime_one hp
  have hp0 : (0:ℝ) < p := by linarith
  have h1 : (0:ℝ) < p-1 := by linarith
  rw [show D (insert p S) = (p:ℝ)/(p-1:ℝ)*D S by rw [D,prod_insert hn,D]]
  field_simp
  ring
theorem D_tail (h : Primes S) (hs : P ⊆ S) :
    D S - D P ≤ D S * ∑ p ∈ S \ P, 1/(p:ℝ) := by
  induction S using Finset.induction_on generalizing P with
  | empty =>
    have : P = ∅ := subset_empty.mp hs
    simp [this]
  | @insert p S hn ih =>
    have hp := h p (mem_insert_self ..)
    have ho := h.sub (subset_insert p S)
    have hd := D_mono h (subset_insert p S)
    by_cases he : p ∈ P
    · let Q := P.erase p
      have hq : Q ⊆ S := by
        intro q hh
        exact (mem_insert.mp (hs (mem_erase.mp hh).2)).resolve_left (mem_erase.mp hh).1
      have hx : P = insert p Q := (insert_erase he).symm
      have heq : insert p S \ P = S \ Q := by
        ext a
        by_cases ha : a = p
        · simp [ha,hn,he]
        · simp [ha,Q]
      have hf := mul_le_mul_of_nonneg_left (ih ho hq)
        (by have := prime_one hp; have : 0 < (p:ℝ)-1 := by linarith
            positivity : 0 ≤ (p:ℝ)/(p-1:ℝ))
      rw [heq,hx,show D (insert p S) = (p:ℝ)/(p-1:ℝ)*D S by rw [D,prod_insert hn,D],
        show D (insert p Q) = (p:ℝ)/(p-1:ℝ)*D Q by rw [D,prod_insert (notMem_erase _ _),D]]
      linarith only [hf]
    · have hq : P ⊆ S := by
        intro q hh
        exact (mem_insert.mp (hs hh)).resolve_left fun eq => he (eq ▸ hh)
      have heq : insert p S \ P = insert p (S \ P) := by
        ext a
        by_cases ha : a = p <;> simp [ha,he]
      have hf := (ih ho hq).trans (mul_le_mul_of_nonneg_right hd (by positivity))
      rw [heq,sum_insert (by simp [hn]),mul_add,mul_one_div]
      linarith only [hf,D_step ho hp hn]
theorem D_filter (h : Primes S) (f : ℕ → Prop) [DecidablePred f] (hT : 0 ≤ T)
    (hf : ∀ p ∈ S, ¬ f p → 1/(p:ℝ) ≤ T) :
    D S * (1 - (S.card:ℝ)*T) ≤ D (S.filter f) := by
  have ha : S \ S.filter f ⊆ S := sdiff_subset
  have hh : (∑ p ∈ S \ S.filter f, 1/(p:ℝ)) ≤ (S.card:ℝ)*T := by
    refine (sum_le_sum (fun p hp => hf p (ha hp) (by
      intro he; exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨ha hp,he⟩)))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card ha) hT
  have hd := (D_tail h (filter_subset f S)).trans (mul_le_mul_of_nonneg_left hh (D_pos h).le)
  linarith
theorem CyclicSet.with_tail (h : CyclicSet S) (ht : 20 ≤ T)
    (hk : (S.card:ℝ) ≤ exp (T-10)) : 999/1000 * D S ≤ 37+17*log (T/15) := by
  let f := fun p : ℕ => log p ≤ T
  have hb := (h.sub (filter_subset f S)).product_le ht (fun p hp => (mem_filter.mp hp).2)
  have hf : ∀ p ∈ S, ¬ f p → 1/(p:ℝ) ≤ exp (-T) := by
    intro p hp hh
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast (h.primes p hp).pos
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (exp_pos _) ((le_log_iff_exp_le hp0).mp (le_of_not_ge hh))
  have hd := (D_filter h.primes f (exp_pos (-T)).le hf).trans hb
  have hh : (S.card:ℝ) * exp (-T) ≤ 1/1000 := by
    apply le_trans (mul_le_mul_of_nonneg_right hk (exp_pos _).le)
    rw [← exp_add,show T-10 + -T = -10 by ring,exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have hx := exp_nat_lower 10
    norm_num at hx
    linarith
  rw [mul_comm (999/1000:ℝ)]
  exact (mul_le_mul_of_nonneg_left (show (999:ℝ)/1000 ≤ 1 - S.card * exp (-T) by linarith) (D_pos h.primes).le).trans hd
theorem CyclicSet.large_tail (h : CyclicSet S) (hu : 140 ≤ D S) :
    exp (3*(D S)^2/10-10) < (S.card:ℝ) := by
  let t := 3*(D S)^2/10
  have ht : 20 ≤ t := by unfold t; nlinarith
  by_contra! hs
  have hh := h.with_tail ht hs
  have hp := D_pos h.primes
  have hq : log (t/15) = log 392 + 2*log (D S/140) := by
    rw [show t/15 = 392 * (D S/140)^2 by unfold t; ring,
      log_mul (by norm_num) (by positivity),log_pow]
    norm_num
  have hlog : log 392 ≤ 6 := by
    apply (log_le_iff_le_exp (by norm_num)).mpr
    have hx := Real.exp_one_gt_d9
    have he : (271/100:ℝ)^6 ≤ exp (↑(6:ℕ)) := by
      rw [← mul_one (↑(6:ℕ):ℝ),exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith) _
    norm_num at he
    linarith
  rw [hq] at hh
  linarith [log_le_sub_one_of_pos (by positivity : 0 < D S/140)]
end Sun303516.Analytic
end
end

/- Wheel -/
section
noncomputable section
namespace Sun303516.Height
open Finset Real Analytic
theorem wheel_test : ∀ a b : Fin 30,
    a.val % 2 ≠ 0 → a.val % 3 ≠ 0 → a.val % 5 ≠ 0 →
    b.val % 2 ≠ 0 → b.val % 3 ≠ 0 → b.val % 5 ≠ 0 →
    4*a.val/15 = 4*b.val/15 → a = b := by decide +kernel
theorem residues {p : ℕ} (hp : p.Prime) (h : 5 < p) :
    (p%30)%2 ≠ 0 ∧ (p%30)%3 ≠ 0 ∧ (p%30)%5 ≠ 0 := by
  have hnd (d : ℕ) (hd : 1 < d) (he : d ≤ 5) (hd' : d ∣ 30) : (p%30)%d ≠ 0 := by
    rw [Nat.mod_mod_of_dvd _ hd']
    intro hh
    have := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hh)
    omega
  exact ⟨hnd 2 (by decide) (by decide) (by decide),
    hnd 3 (by decide) (by decide) (by decide),hnd 5 (by decide) (by decide) (by decide)⟩
def code (p : ℕ) := if p ≤ 5 then p else 6+4*p/15
theorem code_formula (p : ℕ) : 4*p/15 = 4*(p%30)/15 + 8*(p/30) := by
  have he : 4*p = 4*(p%30) + 15*(8*(p/30)) := by omega
  rw [he,Nat.add_mul_div_left _ _ (by decide : 0 < 15)]
theorem code_inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (he : code p = code q) : p = q := by
  unfold code at he
  split_ifs at he with h k k <;> try omega
  obtain ⟨hp2,hp3,hp5⟩ := residues hp (by omega)
  obtain ⟨hq2,hq3,hq5⟩ := residues hq (by omega)
  have hr : 4*(p%30)/15 = 4*(q%30)/15 := by
    have hm := congrArg (fun n : ℕ => n%8) (Nat.add_left_cancel he)
    rw [code_formula p,code_formula q,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega : 4*(p%30)/15 < 8),Nat.mod_eq_of_lt (by omega : 4*(q%30)/15 < 8)] at hm
    exact hm
  have hq' := wheel_test ⟨p%30,by omega⟩ ⟨q%30,by omega⟩ hp2 hp3 hp5 hq2 hq3 hq5 hr
  have hr' : p%30 = q%30 := congrArg Fin.val hq'
  omega
theorem primes_bound (N : ℕ) :
    ((Nat.primesLE N).card:ℝ) ≤ 4*(N:ℝ)/15+7 := by
  have h : (Nat.primesLE N).card ≤ (range (7+4*N/15)).card := by
    refine card_le_card_of_injOn code ?_ ?_
    · intro p hp
      have := (Nat.mem_primesLE.mp hp).1
      apply mem_range.mpr
      unfold code
      split_ifs <;> omega
    · intro p hp q hq he
      exact code_inj (Nat.mem_primesLE.mp hp).2 (Nat.mem_primesLE.mp hq).2 he
  rw [card_range] at h
  have he : 15*(Nat.primesLE N).card ≤ 4*N+105 := by omega
  have hr : 15*((Nat.primesLE N).card:ℝ) ≤ 4*(N:ℝ)+105 := by exact_mod_cast he
  linarith
end Sun303516.Height
end
end

/- High -/
section
noncomputable section
namespace Sun303516
open Finset Real Analytic Height
variable {m g x y : ℕ} {S : Finset ℕ}
theorem Setup.product_lt (h : Setup m g x y) (est : Estimate) :
    D x.primeFactors < 140 := by
  by_contra! hu
  let r := D x.primeFactors
  change 140 ≤ r at hu
  let B := ⌊2*r⌋₊ + 3
  let L := 8*r/7
  have hl : 28 ≤ L := by unfold L; linarith
  have hb : 3 ≤ B := by unfold B; omega
  have hb' : 2*r+2 ≤ (B:ℝ) := by
    unfold B
    push_cast
    linarith [Nat.lt_floor_add_one (2*r)]
  have hbu : (B:ℝ) ≤ 2*r+3 := by
    unfold B
    push_cast
    linarith [Nat.floor_le (by linarith : 0 ≤ 2*r)]
  have hn : 4*(B:ℝ) ≤ 12*L := by unfold L; linarith
  have hp : ((Nat.primesLE (2*B)).card:ℝ) ≤ L := by
    apply (primes_bound _).trans
    push_cast
    unfold L
    linarith
  obtain ⟨C,hc,hx,he⟩ := h.height est hb hl hb' hp hn
  have hgd : Height.guard L ≤ 3*r^2/10-10 := by
    unfold Height.guard L
    nlinarith
  have hfar : exp (3*r^2/10-10) < (x.primeFactors.card:ℝ) := h.cyc.large_tail hu
  exact (not_le.mpr hfar) ((height_card hc h.xo.pos hx).trans (exp_le_exp.mpr (he.le.trans hgd)))
theorem CyclicSmall (h : CyclicSet S) (hk : S.card < 655360+4) :
    D S < 23 := by
  have ht : 0 ≤ (16:ℝ) := by norm_num
  have hsmall : (S.card:ℝ) ≤ 655364 := by exact_mod_cast hk.le
  have he : 8000000 ≤ exp 16 := by
    have hh : (271/100:ℝ)^16 ≤ exp (↑(16:ℕ)) := by
      rw [← mul_one (↑(16:ℕ):ℝ), exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
    norm_num at hh
    linarith
  let f := fun p : ℕ => log p ≤ 16
  have ha : ∀ p ∈ S, ¬ f p → 1/(p:ℝ) ≤ 1/8000000 := by
    intro p hp hq
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast (h.primes p hp).pos
    exact one_div_le_one_div_of_le (by norm_num) (he.trans
      ((le_log_iff_exp_le hp0).mp (le_of_not_ge hq)))
  have hd := D_filter h.primes f (by norm_num : (0:ℝ) ≤ 1/8000000) ha
  have hw := h.sub (filter_subset f S)
  have hs : S.filter f ⊆ Nat.primesLE (cutoff 16) :=
    (bounded_iff hw.primes).mpr fun p hp => (mem_filter.mp hp).2
  have hu := (hw.D_le hs (cutoff_pos ht)).trans (add_le_add_left (log_cutoff ht) 5)
  linarith only [hd,hu,mul_le_mul_of_nonneg_right hsmall (D_pos h.primes).le]
theorem Setup.wide (h : Setup m g x y) (est : Estimate) (hs : Separated 564 655360 5240) :
    x.primeFactors.card < 655360+4 := by
  have hr := h.product_lt est
  have hp : (Nat.primesLE 564).card ≤ 103 := by decide +kernel
  exact h.limit est (B:=282) (by decide) (by decide) (L:=103) (by norm_num)
    (by push_cast; linarith) (by exact_mod_cast hp) (by norm_num)
    (E:=5240) (by unfold Height.guard; norm_num; linarith [log_two_gt_d9]) hs
theorem Setup.middle (h : Setup m g x y) (est : Estimate) (hs : Separated 564 655360 5240)
    (hs' : Separated 96 36864 1365) : x.primeFactors.card < 36864+4 := by
  have hr := CyclicSmall h.cyc (h.wide est hs)
  have hp : (Nat.primesLE 96).card ≤ 28 := by decide +kernel
  exact h.limit est (B:=48) (by decide) (by decide) (L:=28) (by norm_num)
    (by push_cast; linarith) (by exact_mod_cast hp) (by norm_num)
    (E:=1365) (by unfold Height.guard; norm_num; linarith [log_two_gt_d9]) hs'
end Sun303516
end
end

/- MaskCore -/
section
namespace Sun303516.Mask
def encode (f : ℕ → Bool) : ℕ :=
  (if f 3 then 1 else 0) + (if f 5 then 2 else 0) +
  (if f 7 then 4 else 0) + (if f 11 then 8 else 0) +
  (if f 13 then 16 else 0) + (if f 17 then 32 else 0) +
  (if f 19 then 64 else 0) + (if f 23 then 128 else 0)
def tag (q : ℕ) := encode fun p => ((q-1)%p == 0)
def flag (q : ℕ) := encode fun p => (p == q)
def size : ℕ := 262144
def scale : ℕ := 67108864
def radix : ℕ := 281474976710656
def fee (q : ℕ) := if q = 3 then 30000000 else scale/(q-1)-256
def low : ℕ := 223092870
def high : ℕ := 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230
theorem low_dvd : low ∣ Nat.factorial 23 := by decide +kernel
theorem high_dvd : high ∣ Nat.factorial 256 := by decide +kernel
def tax (q : ℕ) :=
  if 23 < q then
    if q%2 = 0 then 0 else if q%3 = 0 then 0 else
    if Nat.gcd q (if q ≤ 256 then low else high) = 1 then fee q else 0
  else 0
def leaf (q : ℕ) := if tax q = 0 then 0 else tax q <<< (48 * tag q)
def block : ℕ → ℕ → ℕ
  | 0, j => leaf j
  | i+1, j => block i j + block i (j+2^i)
def slot (H i : ℕ) := (H >>> (48*i)) % radix
def fastSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => fastSum f n + f n
def small (m q : ℕ) := if m &&& flag q = 0 then 0 else
  if m &&& tag q = 0 then fee q else 0
def cost (H m : ℕ) := fastSum (small m) 24 +
    fastSum (fun i => if m &&& i = 0 then slot H i else 0) 256 + 36868*257
def Valid (H : ℕ) : Prop := ∀ m : Fin 256, 100*cost H m ≤ 138*scale
end Sun303516.Mask
end

/- MaskPart0 -/
section
namespace Sun303516.Mask
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem block0 : block 14 0 = 0x1cfe000000002ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016f10000000015590000000051cd0000000092fc0000000028e7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c39000000003b5e0000000023870000000221f50000000000000000000000000000000017ab00000000000000000000218900000000669d000000009b4c0000000150fb000000004f6900000000506900000001d06e000000010d1a00000002a3ae00000003369f0000000f2b5100000019b9340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012520000000038f800000000000000000000000000000000637100000001ad270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024e70000000033100000000000000000000118fa0000000020e1000000000000000000000000000000001cdd000000005897000000003cb600000000000000000000163a00000002bb820000000014e6000000001b2800000000ef7600000000bc8c000000036d6f00000008127b00000009ce33000000060a6e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b3e00000000142e000000000000000000003a4f00000000d42b00000002501600000000000000000000000000000000000000000000311000000000000000000000ad3a000000013bc500000000544d0000000071430000000087ae00000001f96100000006589300000003483e00000001b79f000000155e690000000c3ecc000000000000000000000000000000002aa500000000a1ac000000001d8d000000008dfb00000001c9b8000000006212000000008d0900000001453b00000003a6ea00000001332a0000000328b40000000c4d800000001d63560000001c0bbe00000000d948000000006a6c0000000346c00000000285cf000000082a0800000002b27800000020a75e00000019f84f0000000d2cc200000019928600000037a87000000048a2eb00000064a0d40000004fa1b9000000c7aecc000000d0142c := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem block1 : block 14 16384 = 0x7d20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008160000000000000000000000000000000000000000000000000000000009b6000000000000000000000aff000000000a1b000000000ec9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000be4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f4f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000096f0000000007f2000000000000000000000000000000000b2d0000000015ab00000000000000000000000000000000000000000000000000000000000000000000095c000000001c16000000000ba20000000009da000000000aa1000000002acb0000000010f7000000004643000000003d8d00000000980500000000a8fb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b4b000000000000000000000000000000000000000000000000000000000d7e000000000c86000000000925000000000e0700000000086f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0f000000000000000000000e2900000000130e0000000000000000000007d8000000000000000000000c9b000000001df7000000000000000000000000000000000000000000000bcc000000000000000000000000000000001c5200000000074000000000000000000000000000000000393e000000003426000000003fed00000000435000000000e4ac00000000baed0000000000000000000000000000000000000000000000000000000000000000000000000000000007fc00000000000000000000000000000000077900000000086a000000000000000000000c2e000000000dd30000000022d1000000000844000000000000000000000000000000000a200000000000000000000021990000000014c6000000000000000000002318000000000daf0000000024b40000000035570000000030e200000000428a0000000058fd00000000e87700000000e198000000000000000000000c1800000000000000000000000000000000092f000000000000000000001e96000000002a190000000014ab0000000012cf0000000027490000000027da000000006bb0000000005d8d000000014492000000016de0000000001d9b0000000008ba000000004f080000000040d0000000008b19000000008faf000000018d42000000019eb500000000f7e600000000f03900000002c42900000002bc9100000004a97200000004a7610000000dfc660000000dc1a4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem block2 : block 14 32768 = 0x62400000000000000000000000000000000067f00000000053f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004fc000000000000000000000000000000000b8d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d800000000000000000000055a000000001060000000000000000000000000000000000000000000000000000000000aa9000000000000000000000ac4000000000a430000000006c000000000049d000000000fb3000000001ad200000000111d000000002062000000004c1d00000000457200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066000000000000000000000000000000000000000000000000000000000057000000000000000000000000000000000000000000000000000000000050e0000000000000000000000000000000000000000000005e400000000000000000000000000000000045c00000000000000000000000000000000000000000000000000000000046a0000000000000000000005a200000000102b0000000000000000000004f9000000000000000000000000000000000499000000000000000000000545000000000eae000000000c9b00000000105600000000055b000000001528000000000c00000000001ed80000000015760000000076970000000089590000000000000000000000000000000000000000000000000000000000000000000000000000000004fd0000000000000000000004a60000000000000000000000000000000000000000000006e8000000000ae8000000000ffc0000000014d8000000000000000000000000000000000000000000000b090000000000000000000009fa000000000a4d0000000006e000000000051e000000000be3000000002040000000001c750000000020d9000000001a870000000084b4000000006bf0000000000000000000000000000000000ff6000000000000000000000ae600000000060c0000000004e00000000011f60000000006620000000000000000000024f600000000320f00000000344f0000000032df00000000b74800000000a01200000000069000000000108a0000000020a80000000027c10000000037870000000051ad00000000bf9a00000000dd390000000082a200000000a37d000000016b9c000000016b20000000027ad3000000025b23000000073526000000073146 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem block3 : block 14 49152 = 0x32a00000000031b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003db00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032c0000000000000000000000000000000003d10000000000000000000000000000000004090000000006270000000000000000000000000000000000000000000000000000000000000000000003b50000000003aa00000000039500000000000000000000041600000000076c00000000070e00000000163900000000168300000000480b00000000457800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030e00000000033a0000000003f200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040d00000000000000000000000000000000000000000000036c00000000033e000000000a560000000007a70000000000000000000000000000000000000000000003120000000006d30000000003530000000003dc00000000075a00000000031b000000000eda00000000153f000000000a370000000018dc000000000e330000000041d00000000047de000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000364000000000317000000000a240000000000000000000000000000000004010000000003c40000000000000000000003ac00000000000000000000127c000000000abe0000000003e50000000003af000000000e14000000001879000000001636000000002c550000000052c20000000054c200000000000000000000043c0000000000000000000000000000000004170000000006a200000000118a000000001013000000000a5f0000000003b800000000151b00000000115600000000214b000000002420000000007155000000007292000000000b6c000000000000000000001a8a000000001a01000000002e5f00000000280d00000000753300000000921a0000000047a1000000003df200000000dd85000000010939000000019a90000000017ab40000000485c70000000464ab := by decide +kernel
end Sun303516.Mask
end

/- MaskPart1 -/
section
namespace Sun303516.Mask
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem block4 : block 14 65536 = 0x2680000000000000000000000000000000002920000000000000000000002ff0000000000000000000004ab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002620000000000000000000000000000000000000000000000000000000000000000000002b900000000000000000000029a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e90000000002a70000000002cf0000000000000000000000000000000000000000000002b30000000002860000000000000000000002d600000000000000000000056d00000000028c000000000000000000000000000000000000000000000aa4000000001245000000000d52000000002bfe00000000283e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025a00000000000000000000000000000000000000000000029f0000000002610000000000000000000002a70000000002d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002890000000000000000000000000000000007aa00000000000000000000000000000000000000000000000000000000000000000000000000000000083500000000053e0000000004ee0000000004a0000000000d1d000000000a030000000007f1000000000e8e000000002b9c000000002d8700000000000000000000000000000000000000000000000000000000029800000000000000000000000000000000000000000000000000000000026300000000028700000000000000000000053f0000000000000000000000000000000005250000000002560000000000000000000002b50000000000000000000000000000000002c900000000057a000000000a690000000000000000000000000000000007f9000000000f1d000000001181000000000cdb000000003f360000000044580000000000000000000000000000000007f50000000000000000000000000000000002e60000000005a30000000007b70000000007510000000002f200000000072c00000000112800000000113e0000000024720000000059c400000000465e0000000002700000000005c80000000017480000000017e0000000002030000000001608000000004d1700000000606e000000003ef600000000457800000000a74c00000000936300000001069600000001308000000003607a00000003530b := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem block5 : block 14 81920 = 0x1db0000000000000000000000000000000000000000000000000000000000000000000000000000000003a90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d100000000000000000000000000000000021a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ec0000000002050000000005e70000000001ca0000000000000000000000000000000002150000000000000000000001e00000000000000000000005e80000000006090000000001b60000000002120000000009a30000000007c8000000000f4c0000000005db000000001c3900000000250300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021200000000000000000000000000000000000000000000000000000000000000000000020100000000000000000000000000000000038a0000000000000000000000000000000000000000000000000000000000000000000000000000000001ae0000000000000000000000000000000000000000000000000000000001ea0000000001b80000000000000000000003a90000000005d40000000000000000000000000000000000000000000002330000000000000000000003e80000000001e70000000003d70000000002200000000002140000000005e20000000005a7000000000f20000000000961000000002be600000000224c0000000000000000000000000000000000000000000000000000000000000000000001b20000000001fe0000000000000000000001d30000000000000000000000000000000000000000000000000000000000000000000003a80000000003c90000000000000000000001dc0000000001c80000000002210000000001bf0000000000000000000001b700000000057b0000000000000000000000000000000007af000000000b7b000000001312000000000d6800000000268b000000002b890000000000000000000000000000000001ba0000000001ac0000000000000000000003c500000000078d0000000007c70000000002180000000003e10000000007680000000014f80000000016b10000000015e80000000035370000000031b50000000003890000000005e5000000000de1000000000d4500000000178f0000000016aa00000000454d000000003d77000000002d3d0000000028220000000084580000000082da00000000e76c00000000d1ae000000025ff00000000264d3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem block6 : block 14 98304 = 0x14e00000000019000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019b00000000000000000000016b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001640000000001a900000000000000000000000000000000000000000000030600000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018100000000015100000000000000000000016f0000000000000000000002df00000000019800000000017700000000000000000000000000000000000000000000014d00000000016800000000048300000000017100000000015c00000000014b00000000071e0000000001990000000007600000000008f400000000179700000000190b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017500000000000000000000000000000000000000000000000000000000015100000000016a00000000000000000000000000000000000000000000014a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a700000000016c00000000044500000000000000000000000000000000017d00000000016b00000000000000000000015d00000000018c0000000002b40000000001580000000003150000000006340000000005d6000000000e5a00000000073600000000190d0000000021dd00000000000000000000000000000000019100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014a00000000015300000000015f0000000002e900000000015100000000000000000000000000000000000000000000017100000000019800000000016a0000000006390000000002db0000000003110000000000000000000002fa0000000008be000000000a39000000000d0a000000001ff000000000245b00000000000000000000000000000000016c00000000000000000000017100000000019400000000048a00000000045c0000000002af00000000033600000000071900000000045300000000090100000000121800000000246a0000000029010000000005e0000000000324000000000a91000000000e9700000000145b000000001345000000003ae900000000365a000000001ecb00000000220f0000000068f6000000005e190000000091e2000000009c8f00000001ee6200000001e4e6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem block7 : block 14 114688 = 0x14100000000013800000000000000000000000000000000012800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013c00000000000000000000000000000000035300000000010c00000000000000000000000000000000000000000000000000000000012800000000014000000000024a0000000004920000000001020000000000000000000002460000000002350000000006a90000000006d900000000101e0000000018ab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012200000000026500000000025700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013100000000000000000000000000000000011b00000000000000000000000000000000000000000000037300000000000000000000000000000000013d00000000000000000000000000000000013300000000022500000000025500000000010a00000000023d000000000108000000000816000000000476000000000684000000000acb00000000148100000000175600000000000000000000000000000000000000000000000000000000000000000000000000000000013f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025400000000037300000000013900000000000000000000000000000000000000000000000000000000011700000000023e00000000024400000000022300000000023d000000000358000000000109000000000c6c0000000009030000000016660000000018f500000000012e0000000000000000000001140000000000000000000001430000000002440000000005b300000000038700000000020b0000000004940000000005750000000007b40000000009e8000000000b800000000028c80000000025f000000000021600000000023000000000080b000000000803000000000d6900000000111d0000000029650000000031880000000015570000000020990000000055f1000000004f5f0000000086100000000075680000000174470000000176f2 := by decide +kernel
end Sun303516.Mask
end

/- MaskPart2 -/
section
namespace Sun303516.Mask
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem block8 : block 14 131072 = 0xf50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f20000000000000000000000000000000000000000000000000000000000000000000000000000000000c90000000000000000000000ff0000000000000000000000e20000000000e90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e70000000000000000000000000000000000000000000000000000000000dc0000000000cf0000000001c10000000000000000000000000000000000000000000000e50000000000000000000000000000000000fe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f90000000000ea0000000000000000000000000000000000000000000000000000000000eb0000000000000000000000000000000000000000000001cf0000000002ae0000000001c10000000001c50000000000d80000000006b7000000000f2e0000000011f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ee00000000000000000000000000000000000000000000000000000000000000000000027a0000000000000000000000000000000000000000000000000000000000000000000000000000000000ed0000000000c90000000000000000000000000000000000000000000000ce0000000000000000000000000000000000d40000000002c30000000001d70000000000fd0000000000000000000000dd0000000000000000000000e60000000000000000000000ef0000000002740000000001b30000000000e90000000001ca0000000002a10000000006000000000007f5000000001107000000000ac90000000000000000000000000000000000000000000000000000000000cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d30000000000dd0000000000000000000000000000000000000000000000f60000000000c90000000000000000000000eb0000000003630000000002900000000000000000000001d90000000004810000000002c400000000047000000000060a0000000014580000000014e40000000000000000000000de0000000000000000000000000000000000000000000000000000000001c600000000046800000000029200000000029300000000048000000000038a000000000aa1000000000ba9000000001ece000000001ef70000000001c10000000000e60000000008a3000000000848000000000e0b0000000008dc00000000228800000000227300000000162c00000000152a0000000030ec0000000043b40000000060b0000000006228000000012ac500000001285f := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem block9 : block 14 147456 = 0x9a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa00000000000000000000016a00000000015f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c60000000000a60000000000000000000000000000000000000000000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bd0000000000b100000000009f0000000000000000000000a40000000002000000000000000000000000000000000000000000000000ae00000000000000000000009e0000000000b50000000000a20000000000c000000000009c0000000003410000000001810000000004370000000002b7000000000b95000000000adc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b40000000000000000000000000000000001610000000000bf00000000000000000000000000000000000000000000000000000000009b00000000000000000000000000000000000000000000000000000000000000000000000000000000009c0000000000c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001690000000000b500000000000000000000016d00000000036c0000000002ae000000000377000000000766000000000d6e000000000c2d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c300000000015b0000000000000000000000000000000002110000000000c60000000000ab0000000000000000000000000000000000000000000001570000000000000000000001f50000000002c90000000001560000000000ae0000000003fb0000000000bc00000000062f000000000561000000000dac0000000011cd0000000000be0000000000000000000000ad0000000000000000000000a60000000001620000000002c400000000037600000000014700000000017000000000041d00000000036600000000062f0000000008f60000000011c10000000013330000000000b800000000021b0000000004360000000004270000000009aa00000000083f000000001ca20000000015da000000001270000000000d82000000002b55000000003138000000004f9b0000000049d900000000ecce00000000ec66 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem block10 : block 14 163840 = 0x8300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f00000000007c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000880000000000000000000000900000000000000000000000740000000000000000000000000000000001a900000000011900000000000000000000007a00000000000000000000000000000000008000000000008b0000000001a000000000007400000000000000000000000000000000018100000000017a0000000003a500000000041c0000000007b80000000009fb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009200000000007f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007900000000000000000000011600000000022e00000000007e00000000000000000000009200000000010200000000000000000000000000000000018d0000000001960000000000fc00000000000000000000020b0000000001930000000003060000000003a0000000000b4b000000000bf500000000000000000000008a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009100000000007500000000000000000000000000000000008200000000018000000000000000000000000000000000000000000000000000000000000000000000007d00000000000000000000020e0000000000f600000000018e0000000002ab0000000003d30000000003af0000000003ba000000000c22000000000a1f00000000007400000000000000000000000000000000000000000000010e00000000000000000000011a00000000029c0000000001060000000000f60000000003ad0000000004350000000003b300000000049f0000000011c6000000000cf400000000012600000000019a0000000005130000000003d90000000007530000000006df0000000013eb0000000012b7000000000af90000000008ec000000002438000000002252000000003e5100000000423200000000b08300000000b1bc := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem block11 : block 14 180224 = 0xc600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e0000000000000000000000000000000000000000000000000000000000bd00000000011a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f00000000000000000000000000000000000000000000005c00000000000000000000000000000000006b00000000006d00000000000000000000000000000000000000000000006500000000000000000000000000000000000000000000005a00000000005b0000000000d70000000001970000000000ce0000000003210000000001db0000000005c700000000055900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007300000000000000000000000000000000006c0000000000000000000001220000000000bf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006700000000005a00000000000000000000013000000000006100000000006800000000000000000000000000000000006c0000000000560000000000590000000000000000000000dc00000000012f0000000000bc0000000000630000000001800000000001300000000001e30000000002c600000000089900000000088100000000000000000000000000000000000000000000000000000000000000000000000000000000006100000000000000000000006900000000000000000000005800000000000000000000005d0000000000000000000001940000000000d900000000000000000000000000000000000000000000006900000000006a00000000005c00000000012d0000000000b600000000005c0000000000bb00000000019100000000013e00000000026c0000000002ba000000000a2900000000076d0000000000000000000000000000000000c500000000006400000000005b0000000001220000000000ca0000000000b300000000005500000000006700000000025d0000000001810000000005730000000004dc000000000c29000000000e780000000000c800000000013400000000032d00000000020500000000057e00000000058d000000001110000000000f9700000000083a000000000783000000001df0000000001bce00000000298a000000002a3100000000871200000000830b := by decide +kernel
end Sun303516.Mask
end

/- MaskPart3 -/
section
namespace Sun303516.Mask
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem block12 : block 14 196608 = 0x4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004600000000007e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004500000000000000000000000000000000000000000000000000000000000000000000005000000000000000000000004c00000000009000000000000000000000000000000000000000000000000000000000005400000000000000000000000000000000000000000000000000000000000000000000004d00000000000000000000000000000000000000000000003d00000000004400000000003b0000000000000000000000000000000000000000000000470000000000000000000000930000000000970000000000520000000000d00000000001ae0000000000c10000000000840000000001310000000004460000000004de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000960000000000d600000000000000000000000000000000000000000000000000000000000000000000000000000000003c0000000000000000000000430000000000000000000000000000000000480000000000000000000000000000000000920000000000d300000000000000000000004700000000000000000000000000000000004400000000000000000000009a00000000012100000000005000000000003b00000000008d0000000001710000000002ea0000000001ee00000000047800000000049e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000000000000000000000000000000000000000000000005200000000008d00000000000000000000009900000000008000000000000000000000004000000000000000000000000000000000004c00000000009b0000000000900000000000850000000000d10000000000000000000002840000000001950000000003230000000002860000000004ab00000000062700000000000000000000004f0000000000000000000000000000000000000000000000000000000000cb0000000001200000000000930000000000d20000000001a80000000000da0000000002250000000002c60000000008890000000009f900000000009e00000000009e0000000001d300000000024b00000000042500000000038600000000092f0000000008530000000006350000000005f70000000012a1000000001518000000001f6200000000209200000000622100000000629b := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem block13 : block 14 212992 = 0x3000000000002800000000000000000000000000000000005d00000000002500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f00000000005800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b00000000002f0000000000300000000000590000000000000000000000000000000000000000000000000000000000000000000000000000000000280000000000c700000000005b00000000003700000000007b0000000000a60000000000b700000000014700000000039a0000000002de00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a00000000000000000000000000000000002700000000000000000000000000000000003500000000000000000000000000000000000000000000002f00000000003900000000000000000000000000000000000000000000000000000000000000000000003400000000000000000000000000000000000000000000002a00000000000000000000000000000000003800000000000000000000006500000000008400000000003100000000000000000000000000000000003a00000000002900000000000000000000006100000000009300000000008a00000000003500000000017e0000000000800000000000cb00000000014c00000000039f00000000043700000000000000000000000000000000000000000000000000000000003200000000000000000000000000000000003900000000000000000000000000000000002d00000000000000000000000000000000002c00000000000000000000008a00000000000000000000000000000000000000000000002a00000000002b00000000000000000000002900000000009400000000008d00000000006b00000000008900000000015000000000014600000000012e00000000048f0000000003c10000000000000000000000000000000000360000000000000000000000270000000000290000000000f00000000000de00000000007f0000000000860000000001210000000001870000000002490000000001a00000000006a80000000005f500000000008b0000000000c00000000001d50000000001cf0000000002460000000002490000000006cf00000000074400000000035600000000051a000000000ba0000000000bdd00000000155a0000000014ee000000003e1d000000003e4c := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem block14 : block 14 229376 = 0x1900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200000000000000000000000000000000001c00000000002100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e00000000000000000000004800000000001300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000000001f00000000001800000000002400000000001200000000000000000000000000000000001200000000000000000000000000000000002b00000000001600000000001f00000000003c00000000000000000000002700000000006c00000000009c0000000000320000000001dd0000000001dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e00000000000000000000000000000000000000000000000000000000000000000000000000000000001800000000000000000000004c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f00000000000000000000000000000000000000000000001100000000002400000000000000000000001500000000004600000000000000000000000000000000000000000000001700000000001900000000001400000000001600000000004e00000000001300000000002000000000006700000000005500000000006c0000000000d700000000029d00000000019200000000000000000000000000000000000000000000000000000000000000000000001400000000000000000000000000000000002100000000000000000000001600000000000000000000001900000000003e00000000004f00000000001100000000001c00000000000000000000000000000000000000000000000000000000000000000000003a00000000005600000000000000000000005900000000006e0000000000850000000000d10000000000fa0000000002aa00000000028000000000000000000000000000000000000000000000003100000000003d00000000000000000000008e0000000000210000000000310000000000200000000000bd00000000009f00000000011100000000009700000000038f00000000030f00000000004800000000005e0000000000eb0000000000eb00000000018e0000000001a00000000003b600000000034900000000021b00000000020200000000075e000000000726000000000be5000000000b810000000022410000000023c7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem block15 : block 14 245760 = 0x500000000000000000000000000000000000000000000001000000000001600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000001000000000002200000000000000000000000000000000000000000000000a00000000000000000000000000000000000800000000002700000000000600000000000200000000001b00000000001900000000003d00000000003c00000000006900000000008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a00000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d00000000000000000000000000000000000f00000000000c00000000001100000000000000000000000000000000000700000000000400000000000000000000000000000000001a00000000002600000000001500000000000000000000001900000000003400000000003b0000000000390000000000cc00000000008500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000001d00000000001400000000000000000000000000000000000200000000000000000000000000000000000700000000000d00000000001500000000001100000000000800000000003900000000004200000000003f00000000004b0000000000a70000000000c300000000000000000000000000000000001a00000000000000000000001100000000001500000000000f00000000000d00000000000e00000000001d00000000003300000000003d00000000004200000000002c0000000000df0000000000e100000000000e00000000001100000000004e00000000001300000000005100000000006700000000014a00000000012e0000000000cc0000000000da00000000020300000000022200000000038e000000000382000000000a8c000000000a67 := by decide +kernel
end Sun303516.Mask
end

/- MaskTest -/
section
namespace Sun303516.Mask
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def total : ℕ := 0x9a0000000000000000000000000000000000000000000000000000000000000000000000000000000000f50000000007d200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001900000000000000000000000000000000014e0000000001d80000000000000000000000000000000000000000000000000000000000f20000000000000000000000000000000008990000000002680000000001db0000000000120000000009b4000000000b1f0000000005fc00000000307e000000004bb7000000001b1f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015800000000000000000000000000000000000000000000000000000000000000000000004a000000000126000000000be40000000000000000000000000000000000000000000000000000000000040000000000380000000006bb0000000000e70000000000100000000001c200000000026f000000001e6400000000195c00000000529c00000000afd1000000004c6b0000000000000000000000000000000000e50000000000000000000000540000000000fe0000000000000000000000e700000000032c000000000211000000000bca00000000117d0000000027fc00000000407d0000000048820000000257d60000000001b200000000032d000000001c5800000000011d00000000350f0000000077aa00000000db20000000017c210000000067f0000000006c44000000022fe4000000015da5000000034eca00000003e05600000010f9d20000001ba25900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037500000000000a0000000000000000000002770000000001980000000000000000000000000000000000000000000000000000000001af000000000660000000000d810000000002810000000000ee0000000001c40000000019610000000049c9000000001154000000000d6d00000000816400000001cab20000000000000000000000000000000000000000000005e400000000009b00000000012100000000070f000000000c5f000000000450000000000e5300000000156b000000002c8a00000000442e000000000c9a000000014df0000000005e5d0000000006a500000000018400000000203c0000000071590000000046810000000010160000000058ff00000002eba0000000003767000000003d77000000017fb0000000012b6b0000000423bb00000008bd6f0000000c2e2f0000000855f000000000000000000000008a0000000001910000000000000000000003960000000001c600000000109700000000008d0000000007030000000009dc00000000281e00000000179a000000001e0f0000000058bd00000001200a000000027f3200000000045600000000061d000000001359000000004107000000002ad400000000d3aa000000016fbb00000000a7a700000000914000000000c3cd00000002837200000006eeff000000041342000000029ea000000017ff470000000ed3af00000000026000000000118100000000488c00000000a3ed000000003af100000000a7ee000000021eeb00000000d2ee00000000c71d0000000171540000000435c600000001e07300000004448d0000000d7d41000000210ecf0000001fb4ba000000011cb4000000009c4d0000000422b9000000035b8500000009a15a00000004325200000024d9420000001e7ac70000000fd7810000001c55780000003f66500000005074d300000071c1f20000005c8ffd000000eea565000000f69818
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem checked : Valid total := by
  unfold Valid
  decide +kernel
end Sun303516.Mask
end

/- MaskTags -/
section
namespace Sun303516.Mask
open Finset Analytic
def idx (i : ℕ) := match i with
  | 0 => 3 | 1 => 5 | 2 => 7 | 3 => 11
  | 4 => 13 | 5 => 17 | 6 => 19 | _ => 23
def mask (S : Finset ℕ) := encode (fun p => decide (p ∈ S))
theorem enc_bound (f : ℕ → Bool) : encode f < 256 := by
  have h (p a : ℕ) : (if f p then a else 0) ≤ a := by split <;> omega
  unfold encode
  have := h 3 1
  have := h 5 2
  have := h 7 4
  have := h 11 8
  have := h 13 16
  have := h 17 32
  have := h 19 64
  have := h 23 128
  omega
theorem bit_table : ∀ a b c d e f g h : Bool, ∀ i : Fin 8,
  Nat.testBit ((if a then 1 else 0)+(if b then 2 else 0)+(if c then 4 else 0)+
    (if d then 8 else 0)+(if e then 16 else 0)+(if f then 32 else 0)+
    (if g then 64 else 0)+(if h then 128 else 0)) i.val =
    match i.val with
    | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g | _ => h := by
  decide +kernel
theorem enc_bit (f : ℕ → Bool) {i : ℕ} (hi : i < 8) :
    (encode f).testBit i = f (idx i) := by
  have h := bit_table (f 3) (f 5) (f 7) (f 11) (f 13) (f 17) (f 19) (f 23) ⟨i,hi⟩
  interval_cases i <;> exact h
theorem small_odd : ∀ p : Fin 24, p.val.Prime → p.val ≠ 2 → ∃ i : Fin 8, idx i = p.val := by
  decide +kernel
variable {S : Finset ℕ} {p q : ℕ}
theorem mark_small (h : CyclicSet S) (hp : p ∈ S) (hp' : p ≤ 23) :
    mask S &&& flag p ≠ 0 := by
  have hp2 : p ≠ 2 := fun he => h.odd (he ▸ hp)
  obtain ⟨i,hi⟩ := small_odd ⟨p,by omega⟩ (h.primes p hp) hp2
  intro he
  have hh := congrArg (fun n => Nat.testBit n i.val) he
  simp only [Nat.testBit_and, mask,flag,enc_bit _ i.isLt,hi,hp,decide_true,beq_self_eq_true,
    Bool.true_and] at hh
  have hz : (0:ℕ).testBit i.val = false := Nat.testBit_lt_two_pow (by positivity)
  simp_all
theorem no_clash (h : CyclicSet S) (hq : q ∈ S) : mask S &&& tag q = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_lt_two_pow (x:=0) (by positivity)]
  by_cases hi : i < 8
  · rw [mask,tag,enc_bit _ hi,enc_bit _ hi]
    by_cases he : idx i ∈ S
    · have hh : (q-1) % idx i ≠ 0 :=
        fun hm => h.avoids _ he q hq (Nat.dvd_of_mod_eq_zero hm)
      simp [he,hh]
    · simp [he]
  · have hl : mask S < 2^i := (enc_bound _).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi))
    rw [Nat.testBit_lt_two_pow hl,Bool.false_and]
theorem tax_prime (hp : p.Prime) (hp' : 23 < p) : tax p = fee p := by
  have h2 : p%2 ≠ 0 := fun he => by
    have := hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero he)
    omega
  have h3 : p%3 ≠ 0 := fun he => by
    have := hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero he)
    omega
  have hc : p.Coprime (if p ≤ 256 then low else high) := by
    split_ifs with h
    · exact (hp.coprime_factorial_of_lt hp').of_dvd_right low_dvd
    · exact (hp.coprime_factorial_of_lt (lt_of_not_ge h)).of_dvd_right high_dvd
  rw [tax,if_pos hp',if_neg h2,if_neg h3,if_pos hc.gcd_eq_one]
end Sun303516.Mask
end

/- Histogram -/
section
namespace Sun303516.Mask
open Finset
theorem block_sum (n j : ℕ) : block n j = ∑ i ∈ range (2^n), leaf (j+i) := by
  induction n generalizing j with
  | zero => simp [block]
  | succ n ih =>
    rw [block,pow_succ,mul_two,sum_range_add,ih,ih]
    simp only [Nat.add_assoc]
theorem leaf_eq (q : ℕ) : leaf q = tax q * radix^(tag q) := by
  rw [leaf,Nat.shiftLeft_eq,pow_mul,show 2^48 = radix by decide]
  split_ifs with h
  · rw [h,zero_mul]
  · rfl
theorem max_tax (q : ℕ) : tax q ≤ scale := by
  have hh := Nat.div_le_self scale (q-1)
  unfold tax fee
  have : 30000000 ≤ scale := by decide
  split_ifs <;> omega
theorem no_carry : ∑ i ∈ range size, tax i < radix := by
  have h := sum_le_sum (s:=range size) (fun i _ => max_tax i)
  rw [sum_const,card_range,smul_eq_mul] at h
  exact h.trans_lt (by decide : size*scale < radix)
theorem pack_term (i j : ℕ) :
    tax i * radix^(tag i) =
    (if tag i < j then tax i * radix^(tag i) else 0) +
    radix^j * ((if tag i = j then tax i else 0) +
      radix * (if j < tag i then tax i * radix^(tag i-j-1) else 0)) := by
  rcases lt_trichotomy (tag i) j with h|h|h
  · simp [h,h.ne,not_lt.mpr h.le]
  · simp [h,Nat.mul_comm]
  · rw [if_neg (not_lt.mpr h.le),if_neg h.ne',if_pos h,zero_add,zero_add]
    have he : j+(1+(tag i-j-1)) = tag i := by omega
    calc
      _ = tax i * radix^(j+(1+(tag i-j-1))) := by rw [he]
      _ = _ := by rw [pow_add,pow_add,pow_one]; ring
theorem lower_slots (j : ℕ) :
    (∑ i ∈ range size, if tag i < j then tax i * radix^(tag i) else 0) < radix^j := by
  cases j with
  | zero => simp
  | succ j =>
    rw [pow_succ']
    refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right no_carry
      (Nat.pow_pos (by decide : 0 < radix)))
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    split_ifs with h
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    · exact Nat.zero_le _
theorem slot_sum (j : ℕ) :
    slot (block 18 0) j = ∑ i ∈ range size, if tag i = j then tax i else 0 := by
  have hpos : 0 < radix := by decide
  have h0 : block 18 0 = ∑ i ∈ range size, tax i * radix^(tag i) := by
    rw [block_sum,show 2^18=size by decide]
    simp only [zero_add,leaf_eq]
  have he := sum_congr (s₁:=range size) rfl (fun i _ => pack_term i j)
  simp only [sum_add_distrib,← mul_sum] at he
  have hu : (∑ i ∈ range size, if tag i = j then tax i else 0) < radix := by
    apply lt_of_le_of_lt _ no_carry
    refine sum_le_sum fun i _ => ?_
    split_ifs <;> omega
  rw [slot,Nat.shiftRight_eq_div_pow,pow_mul,show 2^48 = radix by decide,h0,he,
    Nat.add_mul_div_left _ _ (Nat.pow_pos hpos),Nat.div_eq_of_lt (lower_slots j),zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hu]
theorem fastSum_eq (f : ℕ → ℕ) (n : ℕ) : fastSum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [fastSum]
  | succ n ih => rw [fastSum,ih,sum_range_succ]
end Sun303516.Mask
end

/- MaskBound -/
section
noncomputable section
namespace Sun303516.Mask
open Finset Analytic Real
variable {S : Finset ℕ} {q : ℕ}
theorem collect (m : ℕ) :
    fastSum (fun i => if m &&& i = 0 then slot (block 18 0) i else 0) 256 =
      ∑ q ∈ range size, if m &&& tag q = 0 then tax q else 0 := by
  rw [fastSum_eq]
  have he (i : ℕ) : (if m &&& i = 0 then slot (block 18 0) i else 0) =
      ∑ q ∈ range size, if tag q = i then (if m &&& i = 0 then tax q else 0) else 0 := by
    by_cases h : m &&& i = 0
    · simp only [h,ite_true,slot_sum]
    · simp [h]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  rw [sum_ite_eq,if_pos (mem_range.mpr (show tag q < 256 from enc_bound _))]
theorem fee_zero (hq : size ≤ q) : fee q = 0 := by
  have hf : scale/(q-1) < 257 := by
    have hq' : 262144 ≤ q := hq
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    unfold scale
    omega
  have : 262144 ≤ q := hq
  unfold fee
  rw [if_neg (by omega)]
  omega
theorem fee_bound (h : CyclicSet S) :
    (∑ q ∈ S, fee q) + 36868*257 ≤ cost (block 18 0) (mask S) := by
  rw [cost,collect,fastSum_eq]
  apply Nat.add_le_add_right
  have hu : (∑ q ∈ S, fee q) = ∑ q ∈ S.filter (fun q => q < size), fee q := by
    symm
    exact sum_subset (filter_subset ..) (fun q hq he =>
      fee_zero (le_of_not_gt fun hh => he (mem_filter.mpr ⟨hq,hh⟩)))
  rw [hu,← sum_filter_add_sum_filter_not _ (fun q => q ≤ 23)]
  apply Nat.add_le_add
  · have hs : (S.filter (fun q => q < size)).filter (fun q => q ≤ 23) ⊆ range 24 := by
      intro p hp
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
    refine le_trans ?_ (sum_le_sum_of_subset hs)
    refine sum_le_sum fun p hp => ?_
    obtain ⟨he,hp'⟩ := mem_filter.mp hp
    have hm := (mem_filter.mp he).1
    rw [small,if_neg (mark_small h hm hp'),if_pos (no_clash h hm)]
  · have hs : (S.filter (fun q => q < size)).filter (fun q => ¬ q ≤ 23) ⊆ range size := by
      intro p hp
      exact mem_range.mpr (mem_filter.mp (mem_filter.mp hp).1).2
    refine le_trans ?_ (sum_le_sum_of_subset hs)
    refine sum_le_sum fun p hp => ?_
    obtain ⟨he,hp'⟩ := mem_filter.mp hp
    have hm := (mem_filter.mp he).1
    rw [if_pos (no_clash h hm),tax_prime (h.primes p hm) (lt_of_not_ge hp')]
theorem log_three : log ((3:ℝ)/(3-1)) ≤ 7/16 := by
  have h : log 3 ≤ 1+1/9 := by
    apply (log_le_iff_le_exp (by norm_num)).mpr
    rw [exp_add]
    have hh : 27/10 < exp 1 := by linarith [exp_one_gt_d9]
    nlinarith only [mul_le_mul hh.le (add_one_le_exp (1/9)) (by norm_num) (exp_pos _).le]
  rw [show (3:ℝ)-1 = 2 by norm_num,log_div (by norm_num) (by norm_num)]
  linarith [log_two_gt_d9]
theorem log_fee (hp : q.Prime) :
    (scale:ℝ) * log ((q:ℝ)/(q-1:ℝ)) ≤ (fee q:ℝ)+257 := by
  by_cases he : q = 3
  · subst q
    norm_num [fee,scale]
    have h := log_three
    norm_num at h
    linarith
  have hq := prime_one hp
  have hq1 : 0 < (q:ℝ)-1 := by linarith
  have hlog : log ((q:ℝ)/(q-1:ℝ)) ≤ 1/((q:ℝ)-1) := by
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    field_simp
    linarith
  apply (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)).trans
  rw [mul_one_div,div_le_iff₀ hq1,fee,if_neg he]
  have hd : scale ≤ (scale/(q-1)-256+257)*(q-1) := by
    have hd := Nat.lt_div_mul_add (a:=scale) (show 0 < q-1 by have := hp.two_le; omega)
    have hl : scale/(q-1)+1 ≤ scale/(q-1)-256+257 := by omega
    apply le_trans _ (Nat.mul_le_mul_right _ hl)
    rw [add_mul,one_mul]
    exact hd.le
  have ht := Nat.cast_le (α:=ℝ) |>.mpr hd
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hp.one_le,Nat.cast_one] at ht
  exact_mod_cast ht
theorem small_product (checked : Valid (block 18 0))
    (h : CyclicSet S) (hk : S.card < 36864+4) : D S < 4 := by
  have h0 := checked ⟨mask S,enc_bound _⟩
  change 100*cost (block 18 0) (mask S) ≤ 138*scale at h0
  have hs := fee_bound h
  have hn : 100*((∑ q ∈ S, fee q)+S.card*257) ≤ 138*scale := by omega
  have hr : (100:ℝ)*((∑ q ∈ S, (fee q:ℝ))+(S.card:ℝ)*257) ≤ 138*scale := by exact_mod_cast hn
  have hf : (scale:ℝ)*log (D S) ≤ (∑ q ∈ S, (fee q:ℝ))+(S.card:ℝ)*257 := by
    rw [D,log_prod,mul_sum]
    · have he := sum_le_sum (fun q hq => log_fee (h.primes q hq))
      rw [sum_add_distrib,sum_const,nsmul_eq_mul] at he
      exact he
    · intro p hp
      have h1 := prime_one (h.primes p hp)
      exact ne_of_gt (div_pos (by linarith) (by linarith))
  apply (log_lt_log_iff (D_pos h.primes) (by norm_num : (0:ℝ)<4)).mp
  rw [show (4:ℝ)=2^2 by norm_num,log_pow]
  norm_num [scale] at hr hf ⊢
  linarith only [hr,hf,log_two_gt_d9]
end Sun303516.Mask
end
end

/- MaskReady -/
section
namespace Sun303516.Mask
theorem glue {i j a b : ℕ} (h : block i j = a) (h' : block i (j+2^i) = b) :
    block (i+1) j = a+b := by rw [block,h,h']
theorem table_checked : Valid (block 18 0) := by
  have he := (glue (glue (glue (glue block0 block1) (glue block2 block3)) (glue (glue block4 block5) (glue block6 block7))) (glue (glue (glue block8 block9) (glue block10 block11)) (glue (glue block12 block13) (glue block14 block15))))
  have hh : block 18 0 = total := he.trans (by decide +kernel)
  rw [hh]
  exact checked
theorem finite_product {S : Finset ℕ} (h : Analytic.CyclicSet S) (hk : S.card < 36864+4) :
    Analytic.D S < 4 := small_product table_checked h hk
end Sun303516.Mask
end

open Sun303516 Sun303516.Height
theorem OMA.solution : OMA.R_mo_303516_R3.H4 := by
  intro hb hs m hm hf
  have est : Estimate := by
    intro L u n p B q a b hl hu hn hn' hp hp' hi hq hq' hno hB hB' ha hb' he
    have hv := hb hn hp hi hq hno hB ha hb' he
    obtain ⟨h1,h2⟩ := exp_budget hl hn' hq hq'
    exact hv.trans (full_cap hl hu hn' (Nat.cast_nonneg p) hp' (Nat.cast_nonneg B) hB' h1 h2)
  change Good m
  by_contra bad
  obtain ⟨g,x,y,h⟩ := (obstruction_of_failure hm hf bad).amplify
  have hk := h.middle est (hs _ _ _ (.inl ⟨rfl,rfl,rfl⟩)) (hs _ _ _ (.inr ⟨rfl,rfl,rfl⟩))
  exact (not_lt.mpr h.four_le) (Mask.finite_product h.cyc hk)
