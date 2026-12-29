import OMAReductions.R_Green23_green_23_R2_H1_R1

/-!
# Green 23. Box uniformity of aperiodic completely multiplicative functions

Proof for @mjkang-estrella with OpenAI Codex (gpt-6.3-astra).
Original Lean formalization under Apache-2.0.
https://www.apache.org/licenses/LICENSE-2.0

This proves H1 of the reduction by Qwert-ly
(https://github.com/lefttosolve2/open-math-agents/pull/284404)
on the ratio path R2 by max-otc
(https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Green23.green_23.R2.lean).
The Pythagorean-pair theorem is due to N. Frantzikinakis, O. Klurman and J. Moreira
(https://arxiv.org/abs/2309.10636). The reduction points to the general
uniformity results of N. Frantzikinakis and B. Host, Theorem 2.5 and
Proposition A.5 of https://arxiv.org/abs/1403.0945.

Here we give a direct finite argument at order three. The ingredients are
Kátai's orthogonality criterion, the Balog–Szemerédi–Gowers argument
by counting paths, and the Plünnecke–Ruzsa inequality from Mathlib.
We prove the versions of the first two ingredients that we use.

* Use Kátai's criterion on linear phases. Large correlation forces a
  bounded step on which the phase changes very slowly. Summation by
  parts then contradicts cancellation in arithmetic progressions.
* On a prime cyclic group, select a frequency ξ(h) for each large first
  difference. Align the coefficients in the sum of modulated translates
  of F. Cauchy–Schwarz and orthogonality give many additive quadruples
  in the graph of ξ. Restrict to a large subset with few differences.
* Reapply Kátai's criterion to the sum of translates on this subset.
  A large correlation between dilations p and q forces many triples
  with p·Δ₁ = q·Δ₂, where the increments are taken at pt and qt.
  The vertical coordinate v = q·Δ₁ − p·Δ₂ has boundedly many choices
  by Plünnecke–Ruzsa. As q·v = (q² − p²)·Δ₁, one frequency must
  occur on a positive fraction of the shifts. Fourier convolution
  contradicts the linear estimate on this fiber.
* Freeze three coordinates of the box. The same convolution estimate
  applied to each first difference controls the box by the mean of
  the maximal Fourier coefficients. A prime chosen by Bertrand's
  postulate keeps all the sampled integers inside the chosen interval.

Fourier transforms and intermediate sums are unnormalized throughout.
-/

open Finset Filter
open scoped BigOperators ComplexConjugate Topology Pointwise
noncomputable section
namespace G23Cube

/- Finite Fourier estimates used for the linear and cubic arguments. -/
section Base

variable {α β : Type} {M : ℕ} [NeZero M]

lemma abs_sum_le (s : Finset α) (g : α → ℂ) (b : ℝ) (h : ∀ a ∈ s, ‖g a‖ ≤ b) :
    ‖∑ a ∈ s, g a‖ ≤ #s * b := by
  refine (norm_sum_le _ _).trans ?_
  simpa using (sum_le_sum h)

lemma sq_sum_le (s : Finset α) (g : α → ℂ) :
    ‖∑ a ∈ s, g a‖ ^ 2 ≤ #s * ∑ a ∈ s, ‖g a‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa using (sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun x => ‖g x‖))

lemma sum_conj_sq (s : Finset α) (f : α → ℂ) :
    (∑ i ∈ s, ‖f i‖ ^ 2 : ℝ) = ‖∑ i ∈ s, f i * conj (f i)‖ := by
  simp_rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.norm_real]
  rw [Real.norm_of_nonneg (by positivity)]

lemma weighted_sq_le (s : Finset α) (u f : α → ℂ) (hu : ∀ i ∈ s, ‖u i‖ ≤ 1) :
    ‖∑ i ∈ s, u i * f i‖ ^ 2 ≤ #s * ‖∑ i ∈ s, f i * conj (f i)‖ := by
  rw [← sum_conj_sq]
  refine (sq_sum_le s _).trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity))
  intro i hi
  exact pow_le_pow_left₀ (norm_nonneg _) (by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hu _ hi)) _

def e (x : ZMod M) := ZMod.stdAddChar x

@[simp] lemma e_zero : e (0 : ZMod M) = 1 :=
  ZMod.stdAddChar.map_zero_eq_one

lemma e_add (x y : ZMod M) : e (x+y) = e x * e y :=
  ZMod.stdAddChar.map_add_eq_mul _ _

@[simp] lemma norm_e (x : ZMod M) : ‖e x‖ = 1 := by
  exact Circle.norm_coe (ZMod.toCircle x)

@[simp] lemma conj_e (x : ZMod M) : conj (e x) = e (-x) :=
  (AddChar.map_neg_eq_conj (ZMod.stdAddChar (N := M)) x).symm

lemma e_pow (x : ZMod M) (n : ℕ) : e x ^ n = e ((n:ZMod M)*x) := by
  simpa only [e, nsmul_eq_mul] using (ZMod.stdAddChar.map_nsmul_eq_pow n x).symm

lemma orth (a : ZMod M) :
    (∑ x : ZMod M, e (a*x)) = if a = 0 then (M : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  have hne : e a ≠ 1 := by
    rw [← e_zero (M := M)]
    exact fun he => h (ZMod.injective_stdAddChar he)
  have hs := Equiv.sum_comp (Equiv.addRight (1 : ZMod M)) (fun x => e (a*x))
  simp only [Equiv.coe_addRight, mul_add, mul_one, e_add, ← sum_mul] at hs
  exact (mul_eq_zero.mp (show (∑ x, e (a*x)) * (e a - 1) = 0 by
    rw [mul_sub, mul_one, hs, sub_self])).resolve_right (sub_ne_zero.mpr hne)

def ft (f : ZMod M → ℂ) (r : ZMod M) := ∑ x, f x * e (x*r)

lemma orth_sub (x y : ZMod M) :
    (∑ r, e (x*r) * conj (e (y*r))) = if x=y then (M:ℂ) else 0 := by
  simp_rw [conj_e, ← e_add, ← sub_eq_add_neg, ← sub_mul]
  simp only [orth, sub_eq_zero]

lemma inv_ft (f : ZMod M → ℂ) (x : ZMod M) :
    (∑ r, ft f r * e (x*(-r))) = M * f x := by
  simp only [ft, sum_mul, mul_assoc, mul_neg, ← conj_e]
  rw [sum_comm]
  simp_rw [← mul_sum, orth_sub]
  simp [mul_comm]

lemma parseval (f : ZMod M → ℂ) :
    (∑ r, ‖ft f r‖ ^ 2) = (M:ℝ) * ∑ x, ‖f x‖ ^ 2 := by
  suffices h : (∑ r, ft f r * conj (ft f r)) =
      (M:ℂ) * ∑ x, f x * conj (f x) by
    simp_rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul] at h
    exact Complex.ofReal_injective h
  conv_lhs => enter [2, r, 2]; unfold ft
  simp only [map_sum, map_mul, mul_sum, conj_e]
  rw [sum_comm]
  have term (x : ZMod M) : (∑ r, ft f r * (conj (f x) * e (-(x*r)))) =
      M * (f x * conj (f x)) := by
    simp_rw [mul_left_comm (ft f _) (conj (f x)), ← mul_sum, ← mul_neg]
    rw [inv_ft]
    ring
  simp only [term]

end Base

/- Transfer of the convolution estimate to injective parametrizations and intervals. -/
section Fourier

variable {M : ℕ} [NeZero M]

lemma ft_sum_sq (f : ZMod M → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    (∑ r, ‖ft f r‖ ^ 2) ≤ (M:ℝ)^2 := by
  rw [parseval, sq]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ _x : ZMod M, (1:ℝ) := sum_le_sum fun x _ => by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hf x) 2
    _ = _ := by simp [ZMod.card]

lemma conv_eq (f u v : ZMod M → ℂ) :
    (M:ℂ) * (∑ x, ∑ y, f (x+y) * u x * v y) =
    ∑ r, ft f r * ft u (-r) * ft v (-r) := by
  simp only [mul_sum]
  calc
    _ = ∑ x, ∑ y, ∑ r, ft f r * (u x * e (x*(-r))) * (v y * e (y*(-r))) := by
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      rw [← mul_assoc, ← mul_assoc, ← inv_ft, sum_mul, sum_mul]
      exact sum_congr rfl fun r _ => by rw [add_mul, e_add]; ring
    _ = _ := by
      have swap {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (g : α → β → γ → ℂ) :
          (∑ a, ∑ b, ∑ c, g a b c) = ∑ c, ∑ a, ∑ b, g a b c := by
        conv_rhs => rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      rw [swap]
      refine sum_congr rfl fun r _ => ?_
      simp only [ft, mul_sum, sum_mul]
      rw [sum_comm]

lemma conv_bound (f u v : ZMod M → ℂ) (hu : ∀ x, ‖u x‖ ≤ 1) (hv : ∀ x, ‖v x‖ ≤ 1)
    {B : ℝ} (hB : ∀ r, ‖ft f r‖ ≤ B) :
    ‖∑ x, ∑ y, f (x+y) * u x * v y‖ ≤ M * B := by
  have hm : (0:ℝ) < M := by exact_mod_cast NeZero.pos M
  have hb := (norm_nonneg _).trans (hB 0)
  have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod M))
    (fun r => ‖ft u r‖) (fun r => ‖ft v r‖)
  have hsq : (∑ r, ‖ft u r‖ * ‖ft v r‖) ≤ (M:ℝ) ^ 2 := by
    have t := cs.trans (mul_le_mul (ft_sum_sq u hu) (ft_sum_sq v hv)
      (by positivity) (by positivity))
    rw [← sq] at t
    exact le_of_sq_le_sq t (by positivity)
  apply le_of_mul_le_mul_left _ hm
  rw [← Complex.norm_natCast (n := M), ← norm_mul, conv_eq, Complex.norm_natCast]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ r, B * (‖ft u (-r)‖ * ‖ft v (-r)‖) := by
      refine sum_le_sum fun r _ => ?_
      rw [norm_mul, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hB r) (by positivity)
    _ = B * ∑ r, ‖ft u r‖ * ‖ft v r‖ := by
      rw [← mul_sum]
      exact congrArg _ (Equiv.sum_comp (Equiv.neg (ZMod M)) (fun r => ‖ft u r‖ * ‖ft v r‖))
    _ ≤ B * (M:ℝ)^2 := mul_le_mul_of_nonneg_left hsq hb
    _ = _ := by ring

variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [NeZero M] in
lemma ext_bound {x : ι → ZMod M} (hx : Function.Injective x) {u : ι → ℂ}
    (hu : ∀ i, ‖u i‖ ≤ 1) (a : ZMod M) :
    ‖Function.extend x u (fun _ => 0) a‖ ≤ 1 := by
  by_cases ha : ∃ i, x i = a
  · obtain ⟨i, rfl⟩ := ha
    rw [hx.extend_apply]
    exact hu _
  rw [Function.extend_apply' _ _ _ ha]
  simp

lemma sum_ext {x : ι → ZMod M} (hx : Function.Injective x) (u : ι → ℂ)
    (g : ZMod M → ℂ → ℂ) (hg : ∀ a, g a 0 = 0) :
    (∑ a, g a (Function.extend x u (fun _ => 0) a)) = ∑ i, g (x i) (u i) := by
  rw [← sum_subset (subset_univ (univ.image x)) ?_, sum_image hx.injOn]
  · simp only [hx.extend_apply]
  intro a _ ha
  simp only [mem_image, mem_univ, true_and] at ha
  rw [Function.extend_apply' _ _ _ ha, hg]

lemma conv_inj (f : ZMod M → ℂ) {x : ι → ZMod M} {y : κ → ZMod M}
    (hx : Function.Injective x) (hy : Function.Injective y)
    (u : ι → ℂ) (v : κ → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1)
    {B : ℝ} (hB : ∀ r, ‖ft f r‖ ≤ B) :
    ‖∑ i, ∑ j, f (x i + y j) * u i * v j‖ ≤ M * B := by
  have h := conv_bound f _ _ (ext_bound hx hu) (ext_bound hy hv) hB
  rw [sum_ext hx u (fun a z => ∑ b, f (a+b) * z * Function.extend y v (fun _ => 0) b)
    (by simp)] at h
  refine le_trans (le_of_eq (congrArg (fun z : ℂ => ‖z‖) (sum_congr rfl fun i _ => ?_))) h
  exact (sum_ext hy v (fun b z => f (x i+b) * u i * z) (by simp)).symm

omit [NeZero M] in
lemma inj_nat {K : ℕ} (hK : K ≤ M) :
    Function.Injective (fun i : Fin K => (i.val : ZMod M)) := by
  intro i j hij
  apply Fin.ext
  simpa only [ZMod.val_natCast_of_lt (i.isLt.trans_le hK),
    ZMod.val_natCast_of_lt (j.isLt.trans_le hK)] using congrArg ZMod.val hij

lemma shift_cost (f : ℕ → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (K t : ℕ) :
    ‖(∑ n ∈ range K, f n) - ∑ n ∈ range K, f (t+n)‖ ≤ 2*(t:ℝ) := by
  have h := sum_range_add f K t
  rw [add_comm K, sum_range_add] at h
  rw [show (∑ n ∈ range K, f n) - ∑ n ∈ range K, f (t+n) =
    (∑ n ∈ range t, f n) - ∑ n ∈ range t, f (K+n) by
      linear_combination -h]
  exact (norm_sub_le _ _).trans (by
    simpa [two_mul] using add_le_add (abs_sum_le (range t) f 1 (fun n _ => hf n))
      (abs_sum_le (range t) (fun n => f (K+n)) 1 (fun _ _ => hf _)))

lemma interval_ft (f : ZMod M → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) {K : ℕ} (hK : K ≤ M)
    {δ : ℝ} (hd : 0 < δ) (h : δ * M ≤ ‖∑ n ∈ range K, f n‖) :
    ∃ r, δ^2 / 8 * M ≤ ‖ft f r‖ := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  let L := ⌈δ * M / 4⌉₊
  have hdM : δ * M ≤ (M : ℝ) := h.trans (by
    simpa using (abs_sum_le (range K) (fun n : ℕ => f n) 1 (fun _ _ => hf _)).trans
      (show (#(range K):ℝ) * 1 ≤ M by simpa))
  have hL : L ≤ M := Nat.ceil_le.mpr (by linarith)
  obtain ⟨r, -, hr⟩ := exists_max_image univ (fun r => ‖ft f r‖) univ_nonempty
  have hc := conv_inj f (inj_nat hL) (inj_nat hK) (fun _ => 1) (fun _ => 1)
    (by simp) (by simp) (fun s => hr s (mem_univ s))
  have hs : ‖∑ t ∈ range L, ∑ n ∈ range K, f ((t+n:ℕ) : ZMod M)‖ ≤ M * ‖ft f r‖ := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [← Fin.sum_univ_eq_sum_range (fun n : ℕ => f (((_:ℕ)+n:ℕ):ZMod M)) K]
    simpa only [Nat.cast_add, mul_one] using hc
  let S := ∑ n ∈ range K, f n
  let T := fun t : ℕ => ∑ n ∈ range K, f ((t+n:ℕ):ZMod M)
  have hcost : ‖(L:ℂ) * S - ∑ t ∈ range L, T t‖ ≤ L * (δ * M / 2) := by
    have h' := abs_sum_le (range L) (fun t => S - T t) (δ * M / 2) (fun t ht =>
      (shift_cost (fun n : ℕ => f n) (fun n => hf n) K t).trans (by
        have ht' : (t:ℝ) < δ*M/4 := Nat.lt_ceil.mp (mem_range.mp ht)
        linarith))
    simpa [sum_sub_distrib] using h'
  have hsum := (norm_le_norm_sub_add ((L:ℂ)*S) (∑ t ∈ range L, T t)).trans
    (add_le_add hcost hs)
  rw [norm_mul, Complex.norm_natCast] at hsum
  have hlow := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) L)
  have hl : δ*M/4 ≤ (L:ℝ) := Nat.le_ceil _
  refine ⟨r, le_of_mul_le_mul_left ?_ hm⟩
  change δ * M ≤ ‖S‖ at h
  change (L:ℝ) * (δ * M) ≤ L * ‖S‖ at hlow
  linarith only [hsum, hlow, mul_le_mul_of_nonneg_right hl (show 0 ≤ δ*M by positivity)]

end Fourier

/- Divisibility estimates for a finite version of Kátai's argument.
All integer intervals here include zero. -/
section Primes

structure Mult (f : ℕ → ℂ) : Prop where
  bd : ∀ n, ‖f n‖ ≤ 1
  mul : ∀ m n, f (m*n) = f m * f n

def mass (S : Finset ℕ) : ℝ := ∑ p ∈ S, 1 / (p : ℝ)

lemma mass_large (L : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧ L < mass S := by
  by_contra! h
  apply Nat.Primes.not_summable_one_div
  refine summable_of_sum_le (c := L) (fun p => by simp) fun s => ?_
  have hs := h (s.image (fun p : Nat.Primes => (p : ℕ))) (by
    intro p hp
    obtain ⟨q, _, rfl⟩ := mem_image.mp hp
    exact q.property)
  rw [mass, sum_image (s := s) (g := fun p : Nat.Primes => (p : ℕ))] at hs
  · exact hs
  · intro x _ y _ hxy
    exact Subtype.ext hxy

def ndiv (M p : ℕ) : ℕ := (M-1)/p + 1

variable {M p q : ℕ}

lemma ndiv_le (hm : 0 < M) (p : ℕ) : ndiv M p ≤ M := by
  unfold ndiv
  have := Nat.div_le_self (M-1) p
  omega

lemma lt_ndiv_iff (hm : 0 < M) (hp : 0 < p) (m : ℕ) :
    m < ndiv M p ↔ p*m < M := by
  rw [ndiv, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hp, mul_comm]
  omega

lemma ndiv_bounds (hm : 0 < M) (hp : 0 < p) :
    M * (1 / (p:ℝ)) ≤ ndiv M p ∧ (ndiv M p : ℝ) ≤ M * (1 / (p:ℝ)) + 1 := by
  rw [← mul_div_assoc, mul_one]
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  constructor
  · apply (div_le_iff₀ hp').mpr
    have h : M ≤ ndiv M p * p := by
      rw [mul_comm]
      have := Nat.lt_mul_div_succ (M-1) hp
      unfold ndiv
      omega
    exact_mod_cast h
  · rw [← sub_le_iff_le_add, le_div_iff₀ hp']
    simp only [ndiv, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact_mod_cast (Nat.div_mul_le_self (M-1) p).trans (Nat.sub_le _ _)

lemma sum_dvd {R : Type} [AddCommMonoid R] (g : ℕ → R)
    (hm : 0 < M) (hp : 0 < p) :
    (∑ n ∈ range M, if p ∣ n then g n else 0) = ∑ m ∈ range (ndiv M p), g (p*m) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun m _ => p*m) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm'
    exact mem_filter.mpr ⟨mem_range.mpr ((lt_ndiv_iff hm hp m).mp (mem_range.mp hm')),
      dvd_mul_right p m⟩
  · intro i _ j _ hij
    exact Nat.eq_of_mul_eq_mul_left hp hij
  · intro n hn
    obtain ⟨hn', m, rfl⟩ := mem_filter.mp hn
    exact ⟨m, mem_range.mpr ((lt_ndiv_iff hm hp m).mpr (mem_range.mp hn')), rfl⟩

lemma sum_cut {R : Type} [AddCommMonoid R] (g : ℕ → R)
    (hm : 0 < M) (hp : 0 < p) :
    (∑ m ∈ range M, if p*m < M then g m else 0) = ∑ m ∈ range (ndiv M p), g m := by
  rw [← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext m
  simp only [mem_filter, mem_range, ← lt_ndiv_iff hm hp]
  exact and_iff_right_of_imp fun h => h.trans_le (ndiv_le hm p)

def hit (p n : ℕ) : ℝ := if p ∣ n then 1 else 0
def wt (S : Finset ℕ) (n : ℕ) := ∑ p ∈ S, hit p n

lemma hit_sum (hm : 0 < M) (hp : 0 < p) :
    (∑ n ∈ range M, hit p n) = ndiv M p := by
  simpa only [hit, sum_const, card_range, nsmul_eq_mul, mul_one] using
    sum_dvd (fun _ => (1:ℝ)) hm hp

lemma hit_prod (hm : 0 < M) (hp : Nat.Prime p) (hq : Nat.Prime q) :
    (∑ n ∈ range M, hit p n * hit q n) ≤
    M * (1 / (p:ℝ)) * (1 / (q:ℝ)) + 1 + if p=q then M * (1 / (p:ℝ)) else 0 := by
  by_cases he : p=q
  · subst q
    have hh (n : ℕ) : hit p n * hit p n = hit p n := by unfold hit; split <;> simp
    simp only [hh, hit_sum hm hp.pos, if_true]
    linarith [(ndiv_bounds hm hp.pos).2, show 0 ≤ M*(1/(p:ℝ))*(1/p) by positivity]
  have hcop := (Nat.coprime_primes hp hq).mpr he
  have hh (n : ℕ) : hit p n * hit q n = hit (p*q) n := by
    have hi : p*q ∣ n ↔ p ∣ n ∧ q ∣ n :=
      ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
       fun h => hcop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    unfold hit
    simp only [hi]
    split_ifs <;> simp_all only [and_self, not_true_eq_false, false_and, and_false,
      mul_one, mul_zero, not_false_eq_true]
  simp only [hh, hit_sum hm (mul_pos hp.pos hq.pos), if_neg he, add_zero]
  simpa only [Nat.cast_mul, one_div, mul_inv, mul_assoc] using (ndiv_bounds hm
    (mul_pos hp.pos hq.pos)).2

lemma wt_lower {S : Finset ℕ} (hm : 0 < M) (hS : ∀ p ∈ S, Nat.Prime p) :
    M * mass S ≤ ∑ n ∈ range M, wt S n := by
  unfold wt mass
  rw [mul_sum, sum_comm]
  exact sum_le_sum fun p hp => by
    rw [hit_sum hm (hS p hp).pos]
    exact (ndiv_bounds hm (hS p hp).pos).1

lemma wt_sq {S : Finset ℕ} (hm : 0 < M) (hS : ∀ p ∈ S, Nat.Prime p) :
    (∑ n ∈ range M, (wt S n)^2) ≤ M * (mass S)^2 + (#S:ℝ)^2 + M * mass S := by
  calc
    _ = ∑ p ∈ S, ∑ q ∈ S, ∑ n ∈ range M, hit p n * hit q n := by
      simp only [wt, sq, sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ p ∈ S, ∑ q ∈ S, (M * (1 / (p:ℝ)) * (1 / (q:ℝ)) + 1 +
          if p=q then M * (1 / (p:ℝ)) else 0) :=
      sum_le_sum fun p hp => sum_le_sum fun q hq => hit_prod hm (hS p hp) (hS q hq)
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, sum_ite_eq, sum_const, nsmul_eq_mul, mul_one]
      rw [show (∑ p ∈ S, if p ∈ S then (M:ℝ) * (1 / (p:ℝ)) else 0) = M * mass S by
        rw [mass, mul_sum]; exact sum_congr rfl fun p hp => if_pos hp]
      simp only [← sum_mul, ← mul_sum, mass]
      ring

lemma variance {S : Finset ℕ} (hm : 0 < M) (hS : ∀ p ∈ S, Nat.Prime p) :
    (∑ n ∈ range M, (mass S - wt S n)^2) ≤ M * mass S + (#S:ℝ)^2 := by
  have h := mul_le_mul_of_nonneg_left (wt_lower hm hS) (show 0 ≤ mass S by
    unfold mass; positivity)
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, card_range,
    ← mul_sum]
  linarith [wt_sq hm hS]

end Primes

/- A finite form of Kátai's orthogonality criterion, proved by two
Cauchy-Schwarz estimates and the preceding elementary variance bound. -/
section Katai

def part (M : ℕ) (D : ℕ → ℂ) (p m : ℕ) := if p*m < M then D (p*m) else 0

def pair (M : ℕ) (D : ℕ → ℂ) (p q : ℕ) :=
  ∑ m ∈ range M, part M D p m * conj (part M D q m)

def corr (M : ℕ) (S : Finset ℕ) (f D : ℕ → ℂ) :=
  ∑ n ∈ range M, (wt S n : ℂ) * (f n * D n)

variable {M p q : ℕ} {S : Finset ℕ} {f D : ℕ → ℂ}

lemma pair_eq (hm : 0 < M) (hp : 0 < p) (hpq : q ≤ p) (D : ℕ → ℂ) :
    pair M D p q = ∑ m ∈ range (ndiv M p), D (p*m) * conj (D (q*m)) := by
  rw [pair, ← sum_cut (fun m => D (p*m) * conj (D (q*m))) hm hp]
  refine sum_congr rfl fun m _ => ?_
  by_cases h : p*m < M
  · have h' := (Nat.mul_le_mul_right m hpq).trans_lt h
    simp [part, h, h']
  simp [part, h]

lemma pair_swap (M p q : ℕ) (D : ℕ → ℂ) : ‖pair M D q p‖ = ‖pair M D p q‖ := by
  rw [← Complex.norm_conj (pair M D p q)]
  simp [pair, mul_comm]

lemma corr_est (hm : 0 < M) (hS : ∀ p ∈ S, Nat.Prime p)
    (hf : Mult f) (hD : ∀ n, ‖D n‖ ≤ 1) :
    ‖(mass S : ℂ) * (∑ n ∈ range M, f n * D n) - corr M S f D‖ ^ 2 ≤
      M * (M * mass S + (#S:ℝ)^2) := by
  simp only [corr, mul_sum, ← sum_sub_distrib, ← sub_mul, ← Complex.ofReal_sub]
  refine (sq_sum_le _ _).trans ?_
  rw [card_range]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum ?_).trans (variance hm hS)) (by positivity)
  intro n _
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (by positivity)
    (mul_le_one₀ (hf.bd _) (norm_nonneg _) (hD _)))

lemma corr_eq (hm : 0 < M) (hS : ∀ p ∈ S, Nat.Prime p)
    (hf : Mult f) (D : ℕ → ℂ) :
    corr M S f D = ∑ m ∈ range M, f m * ∑ p ∈ S, f p * part M D p m := by
  simp only [corr, wt, Complex.ofReal_sum, sum_mul, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  have hp' := (hS p hp).pos
  calc
    _ = ∑ n ∈ range M, if p ∣ n then f n * D n else 0 := by
      refine sum_congr rfl fun n _ => ?_
      unfold hit
      split <;> simp
    _ = ∑ m ∈ range M, if p*m < M then f (p*m) * D (p*m) else 0 := by
      rw [sum_dvd (fun n => f n * D n) hm hp',
        sum_cut (fun m => f (p*m) * D (p*m)) hm hp']
    _ = _ := by
      refine sum_congr rfl fun m _ => ?_
      unfold part
      split <;> simp [hf.mul]
      ring

lemma corr_sq (hm : 0 < M) (hS : ∀ p ∈ S, Nat.Prime p)
    (hf : Mult f) (D : ℕ → ℂ) :
    ‖corr M S f D‖ ^ 2 ≤ M * ∑ p ∈ S, ∑ q ∈ S, ‖pair M D p q‖ := by
  rw [corr_eq hm hS hf]
  refine (weighted_sq_le _ _ _ (fun _ _ => hf.bd _)).trans ?_
  rw [card_range]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simp only [map_sum, map_mul, sum_mul_sum]
  rw [sum_comm]
  refine norm_sum_le_of_le _ fun p _ => ?_
  rw [sum_comm]
  refine norm_sum_le_of_le _ fun q _ => ?_
  have h : (∑ m ∈ range M, f p * part M D p m * (conj (f q) * conj (part M D q m))) =
      f p * conj (f q) * pair M D p q := by
    rw [pair, mul_sum]
    exact sum_congr rfl fun m _ => by ring
  rw [h, norm_mul, norm_mul, Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (hf.bd _) (norm_nonneg _) (hf.bd _))

lemma pairs_small (hm : 0 < M) (hS : ∀ p ∈ S, Nat.Prime p)
    (hD : ∀ n, ‖D n‖ ≤ 1) {δ : ℝ} (hd : 0 < δ)
    (h : ∀ p ∈ S, ∀ q ∈ S, q < p → ‖pair M D p q‖ ≤ δ*M) :
    (∑ p ∈ S, ∑ q ∈ S, ‖pair M D p q‖) ≤ (#S:ℝ)^2 * (δ*M) + M * mass S + #S := by
  have h' (p) (hp : p ∈ S) (q) (hq : q ∈ S) :
      ‖pair M D p q‖ ≤ δ*M + if p=q then M*(1/(p:ℝ)) + 1 else 0 := by
    rcases lt_trichotomy q p with he|he|he
    · simpa [he.ne'] using h p hp q hq he
    · subst q
      have hp' := (hS p hp).pos
      rw [pair_eq hm hp' le_rfl, if_pos rfl]
      refine (abs_sum_le _ _ 1 (fun n _ => ?_)).trans ?_
      · rw [norm_mul, Complex.norm_conj]
        exact mul_le_one₀ (hD _) (norm_nonneg _) (hD _)
      rw [card_range, mul_one]
      exact (ndiv_bounds hm hp').2.trans (le_add_of_nonneg_left (by positivity))
    simpa only [pair_swap M p q D, if_neg he.ne, add_zero] using h q hq p hp he
  calc
    _ ≤ ∑ p ∈ S, ∑ q ∈ S, (δ*M + if p=q then M*(1/(p:ℝ)) + 1 else 0) :=
      sum_le_sum fun p hp => sum_le_sum (h' p hp)
    _ = _ := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq]
      rw [show (∑ p ∈ S, if p ∈ S then (M:ℝ)*(1/(p:ℝ)) + 1 else 0) =
          ∑ p ∈ S, ((M:ℝ)*(1/(p:ℝ)) + 1) by
        exact sum_congr rfl fun p hp => if_pos hp]
      simp only [sum_add_distrib, ← mul_sum, mass, sum_const, nsmul_eq_mul, mul_one]
      ring

lemma large_sq {a b : ℂ} : ‖a‖^2 ≤ 2 * (‖a-b‖^2 + ‖b‖^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add a b) 2
  nlinarith [sq_nonneg (‖a-b‖-‖b‖)]

lemma kat_arith {ε L H T δ : ℝ} {A B : ℂ} (ht : 0 < T) (he : 0 < ε) (hl : 1 < L)
    (hl' : 10 / ε^2 < L) (hh : (H+1)^2 ≤ T) (hh' : 0 ≤ H) (hd : H^2*δ ≤ 1)
    (hA : ε*T ≤ ‖A‖)
    (h1 : ‖(L:ℂ)*A - B‖^2 ≤ T*(T*L + H^2))
    (h2 : ‖B‖^2 ≤ T*(H^2*(δ*T) + T*L + H)) : False := by
  have hl0 := zero_lt_one.trans hl
  have h3 : H^2*(δ*T) ≤ T := by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left ht.le hd
  have h4 : T ≤ T*L := le_mul_of_one_le_right ht.le hl.le
  have h5 := large_sq (a := (L:ℂ)*A) (b := B)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl0.le] at h5
  have h6 := pow_le_pow_left₀ (show 0 ≤ L*(ε*T) by positivity)
    (mul_le_mul_of_nonneg_left hA hl0.le) 2
  have h7 := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp hl'
  have h8 : H^2 + H ≤ T := by nlinarith
  have h9 : T*L + H^2 + (H^2*(δ*T) + T*L + H) ≤ 5*T*L := by linarith
  linarith only [h1, h2, h5, h6, mul_le_mul_of_nonneg_left h9 ht.le,
    mul_lt_mul_of_pos_right h7 (show 0 < L*T^2 by positivity)]

/-- Large correlation against a multiplicative sequence forces a large
correlation between two fixed-size prime dilates of the test sequence.
We retain only positivity and the strict ordering of these two dilations. -/
lemma katai {ε : ℝ} (he : 0 < ε) :
    ∃ (B : ℕ) (δ : ℝ), 0 < δ ∧ ∀ᶠ M : ℕ in atTop, ∀ f D : ℕ → ℂ,
      Mult f → (∀ n, ‖D n‖ ≤ 1) → ε*M ≤ ‖∑ n ∈ range M, f n * D n‖ →
      ∃ p q : ℕ, 0 < q ∧ q < p ∧ p ≤ B ∧
        δ*M ≤ ‖∑ m ∈ range (ndiv M p), D (p*m) * conj (D (q*m))‖ := by
  obtain ⟨S, hS, hL⟩ := mass_large (max 1 (10 / ε^2))
  let H : ℝ := #S
  have hH : 0 ≤ H := by unfold H; positivity
  let δ : ℝ := 1/(H+1)^2
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : H^2 * δ ≤ 1 := by
    unfold δ
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨S.sup id, δ, hd, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    tendsto_atTop.mp tendsto_natCast_atTop_atTop ((H+1)^2)] with M hm hM
  intro f D hf hD h
  by_contra! hbad
  have hsmall (p : ℕ) (hp : p ∈ S) (q : ℕ) (hq : q ∈ S) (hlt : q < p) :
      ‖pair M D p q‖ ≤ δ*M := by
    rw [pair_eq hm (hS p hp).pos hlt.le]
    exact (hbad p q (hS q hq).pos hlt (le_sup (f := id) hp)).le
  exact kat_arith (by exact_mod_cast (show 0 < M from hm)) he (lt_of_le_of_lt
    (le_max_left _ _) hL) (lt_of_le_of_lt (le_max_right _ _) hL) hM hH hd' h
    (corr_est hm hS hf hD) ((corr_sq hm hS hf D).trans
      (mul_le_mul_of_nonneg_left (pairs_small hm hS hD hd hsmall) (by positivity)))

end Katai

/- From average cancellation in progressions to uniform bounds for
linear exponential sums. Along a progression the summation-by-parts
step uses the small denominator forced by Kátai's criterion. -/
section Abel

def AP (f : ℕ → ℂ) : Prop := ∀ d : ℕ, 0 < d → ∀ b : ℕ, Tendsto
  (fun N : ℕ => 𝔼 i : Fin (N+1), f (d * (i.val+1) + b)) atTop (𝓝 0)

def ps (f : ℕ → ℂ) (d n : ℕ) := ∑ j ∈ range (n/d+1), f (d*j+n%d)

variable {f : ℕ → ℂ} {M d : ℕ} {η : ℝ}

lemma AP.bound (hf : Mult f) (ha : AP f) (hd : 0 < d) (he : 0 < η) (b : ℕ) :
    ∀ᶠ M : ℕ in atTop, ∀ k < M, ‖∑ j ∈ range (k+1), f (d*j+b)‖ ≤ η*M := by
  have ha' := Metric.tendsto_nhds.mp (ha d hd b) (η/2) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ha'
  filter_upwards [tendsto_atTop.mp tendsto_natCast_atTop_atTop ((N+2:ℝ)/(η/2))] with M hm
  have hM : (N:ℝ)+2 ≤ M*(η/2) := (div_le_iff₀ (by positivity)).mp hm
  intro k hk
  by_cases h : k ≤ N
  · refine (abs_sum_le _ _ 1 (fun _ _ => hf.bd _)).trans ?_
    rw [card_range, Nat.cast_add, Nat.cast_one, mul_one]
    have : (k:ℝ) ≤ N := by exact_mod_cast h
    linarith [show 0 ≤ (N:ℝ) by positivity]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hn := hN n (by omega)
  rw [dist_zero_right, Fintype.expect_eq_sum_div_card, Fintype.card_fin, norm_div,
    Complex.norm_natCast, div_lt_iff₀ (by positivity)] at hn
  rw [Fin.sum_univ_eq_sum_range (fun i => f (d*(i+1)+b)) (n+1)] at hn
  rw [sum_range_succ']
  refine (norm_add_le _ _).trans ?_
  have hnm : (↑(n+1:ℕ):ℝ) ≤ M := by exact_mod_cast hk.le
  linarith [mul_le_mul_of_nonneg_left hnm (by positivity : 0 ≤ η/2), hf.bd (d*0+b),
    show 0 ≤ (N:ℝ) by positivity]

lemma AP.ps_bound (hf : Mult f) (ha : AP f) (hd : 0 < d) (he : 0 < η) :
    ∀ᶠ M : ℕ in atTop, ∀ n < M, ‖ps f d n‖ ≤ η*M := by
  have h : ∀ᶠ M : ℕ in atTop, ∀ b ∈ range d, ∀ k < M,
      ‖∑ j ∈ range (k+1), f (d*j+b)‖ ≤ η*M :=
    (eventually_all_finset _).2 fun b _ => ha.bound hf hd he b
  filter_upwards [h] with M hM
  exact fun n hn => hM _ (mem_range.mpr (Nat.mod_lt n hd)) _ ((Nat.div_le_self n d).trans_lt hn)

lemma ps_lt (f : ℕ → ℂ) {n : ℕ} (hn : n < d) : ps f d n = f n := by
  simp [ps, Nat.div_eq_of_lt hn, Nat.mod_eq_of_lt hn]

lemma ps_step (f : ℕ → ℂ) (hd : 0 < d) (n : ℕ) :
    ps f d (d+n) - f (d+n) = ps f d n := by
  rw [add_comm d n]
  unfold ps
  rw [sum_range_succ, Nat.div_add_mod, add_sub_cancel_right, Nat.add_div_right _ hd,
    Nat.add_mod_right]

lemma abel_eq (f : ℕ → ℂ) (hd : 0 < d) (k : ℕ) (z : ℂ) :
    (∑ n ∈ range (d+k), f n * z^n) =
      (1-z^d) * (∑ n ∈ range k, ps f d n * z^n) +
        ∑ j ∈ range d, ps f d (k+j) * z^(k+j) := by
  have h : (∑ n ∈ range (d+k), (ps f d n - f n)*z^n) =
      z^d * (∑ n ∈ range k, ps f d n * z^n) := by
    rw [sum_range_add]
    have hz : (∑ n ∈ range d, (ps f d n - f n)*z^n) = 0 :=
      sum_eq_zero fun n hn => by rw [ps_lt f (mem_range.mp hn), sub_self, zero_mul]
    rw [hz, zero_add, mul_sum]
    exact sum_congr rfl fun n _ => by rw [ps_step f hd, pow_add]; ring
  simp only [sub_mul, sum_sub_distrib] at h
  have h' := sum_range_add (fun n => ps f d n * z^n) k d
  rw [add_comm k] at h'
  rw [h'] at h
  linear_combination -h

lemma abel (hd : 0 < d) (hdm : d ≤ M) (he : 0 < η) (z : ℂ) (hz : ‖z‖ = 1)
    (h : ∀ n < M, ‖ps f d n‖ ≤ η*M) :
    ‖∑ n ∈ range M, f n * z^n‖ ≤ (‖z^d-1‖ * M + d) * (η*M) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hdm
  have h' (n : ℕ) (hn : n < d+k) : ‖ps f d n * z^n‖ ≤ η*(d+k:ℕ) := by
    rw [norm_mul, norm_pow, hz, one_pow, mul_one]
    exact h n hn
  rw [abel_eq f hd]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_sub_rev, add_mul, mul_assoc]
  apply add_le_add
  · refine mul_le_mul_of_nonneg_left ((abs_sum_le _ _ (η*(d+k:ℕ)) ?_).trans ?_) (norm_nonneg _)
    · exact fun n hn => h' n (by have := mem_range.mp hn; omega)
    rw [card_range]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left k d) (by positivity)
  simpa only [card_range] using abs_sum_le (range d) (fun j => ps f d (k+j) * z^(k+j))
    (η*(d+k:ℕ)) (fun j hj => h' _ (by have := mem_range.mp hj; omega))

lemma ratio_close {p q K : ℕ} (hpq : q < p) {δ : ℝ} (hd : 0 < δ)
    {z : ℂ} (hz : ‖z‖ = 1)
    (h : δ*M ≤ ‖∑ m ∈ range K, z^(p*m) * conj (z^(q*m))‖) :
    ‖z^(p-q)-1‖ * M ≤ 2/δ := by
  have hrew (m : ℕ) : z^(p*m) * conj (z^(q*m)) = (z^(p-q))^m := by
    rw [show p*m = (p-q)*m + q*m by rw [← add_mul, Nat.sub_add_cancel hpq.le],
      pow_add, mul_assoc, Complex.mul_conj', norm_pow, hz, one_pow, Complex.ofReal_one,
      one_pow, mul_one, pow_mul]
  simp only [hrew] at h
  rw [le_div_iff₀ hd]
  have h' := mul_le_mul_of_nonneg_right h (norm_nonneg (z^(p-q)-1))
  rw [← norm_mul, geom_sum_mul] at h'
  have ht := h'.trans (norm_sub_le _ _)
  simp only [norm_pow, hz, one_pow, norm_one] at ht
  linarith

lemma linear_decay (hf : Mult f) (ha : AP f) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ z : ℂ, ‖z‖ = 1 →
      ‖∑ n ∈ range M, f n * z^n‖ < ε*M := by
  obtain ⟨B, δ, hd, hk⟩ := katai he
  let η := ε / (2/δ + B + 1)
  have hη : 0 < η := by unfold η; positivity
  have hu : ∀ᶠ M : ℕ in atTop, ∀ d ∈ range (B+1), 0 < d →
      ∀ n < M, ‖ps f d n‖ ≤ η*M := by
    apply (eventually_all_finset _).2
    intro d _
    by_cases hd' : 0 < d
    · exact (ha.ps_bound hf hd' hη).mono (fun _ h _ => h)
    exact Eventually.of_forall fun _ h => False.elim (hd' h)
  filter_upwards [hk, hu, eventually_ge_atTop B, eventually_ge_atTop 1] with M hk' hu' hm hm'
  intro z hz
  by_contra! h
  obtain ⟨p, q, _, hpq, hpb, hp⟩ := hk' f (fun n => z^n) hf (by simp [norm_pow, hz]) h
  have hratio := ratio_close hpq hd hz hp
  have hdB : p-q ≤ B := by omega
  have hab := abel (by omega : 0 < p-q) (hdB.trans hm) hη z hz
    (hu' (p-q) (mem_range.mpr (by omega)) (by omega))
  have hcoeff : ‖z^(p-q)-1‖ * M + (↑(p-q:ℕ):ℝ) < 2/δ + B + 1 := by
    have : (↑(p-q:ℕ):ℝ) ≤ B := by exact_mod_cast hdB
    linarith
  have hm0 : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M from hm')
  have hlt := (h.trans hab).trans_lt
    (mul_lt_mul_of_pos_right hcoeff (by positivity : 0 < η*M))
  have hc : (2/δ + B + 1)*η = ε := mul_div_cancel₀ _ (by positivity)
  rw [← mul_assoc, hc] at hlt
  exact lt_irrefl _ hlt

end Abel

/- A quantitative additive-energy extraction argument. First isolate
popular differences, then select a neighborhood with few poorly
connected pairs. All constants are independent of the group. -/
section Energy

variable {α β : Type}

lemma rcard {s : Finset α} {P : α → Prop} [DecidablePred P] :
    (#(s.filter P) : ℝ) = ∑ x ∈ s, if P x then (1:ℝ) else 0 := (sum_boole P s).symm

lemma fibers_le [DecidableEq β] (s : Finset α) (t : Finset β) (f : α → β) :
    (∑ y ∈ t, (#(s.filter fun x => f x = y):ℝ)) ≤ #s := by
  rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
  exact_mod_cast card_filter_le _ _

lemma rcard_inj {s : Finset α} {t : Finset β} (f : α → β)
    (h : ∀ x ∈ s, f x ∈ t) (hi : Set.InjOn f ↑s) : (#s:ℝ) ≤ #t := by
  exact_mod_cast card_le_card_of_injOn (s := s) (t := t) f (fun x hx => h x hx) hi

lemma absorb {u v X : ℝ} (hX : 0 < X) (hu : u ≤ X) (hu0 : 0 ≤ u)
    (h : v*X^2 ≤ u^2) : v*X ≤ u := by
  apply le_of_mul_le_mul_right _ hX
  rw [mul_assoc, ← sq]
  exact h.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left hu hu0)

variable {G : Type} [DecidableEq G] [AddCommGroup G]

def diff (x : G × G) := x.1 - x.2
def reps (A : Finset G) (d : G) := ((A ×ˢ A).filter fun x => diff x = d)
def quads (A : Finset G) := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
  (fun x => diff x.1 = diff x.2)
def popular (A : Finset G) (r : ℝ) := (A-A).filter (fun d => r ≤ (#(reps A d):ℝ))
def nbr (A S : Finset G) (y : G) := A.filter (fun x => x-y ∈ S)

variable {A S : Finset G} {X r : ℝ}

lemma reps_le (A : Finset G) (d : G) : (#(reps A d):ℝ) ≤ #A := by
  refine rcard_inj Prod.fst (fun p hp =>
    (mem_product.mp (mem_filter.mp hp).1).1) ?_
  rintro ⟨x,y⟩ h ⟨x',y'⟩ h' hxx
  change x=x' at hxx
  subst x'
  have hh : x-y = x-y' := (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm
  rw [sub_right_inj.mp hh]

lemma quads_eq (A : Finset G) :
    (#(quads A):ℝ) = ∑ p ∈ A ×ˢ A, (#(reps A (diff p)):ℝ) := by
  simp only [quads, reps, rcard, sum_product]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> grind

lemma popular_le (hA : (#A:ℝ) ≤ X) :
    (#(popular A (r*X)):ℝ) * (r*X) ≤ X^2 := by
  calc
    _ = ∑ _ ∈ popular A (r*X), r*X := by simp
    _ ≤ ∑ d ∈ popular A (r*X), (#(reps A d):ℝ) :=
      sum_le_sum fun _ h => (mem_filter.mp h).2
    _ ≤ (#(A ×ˢ A):ℝ) := fibers_le _ _ diff
    _ ≤ _ := by
      rw [card_product, Nat.cast_mul, ← sq]
      exact pow_le_pow_left₀ (by positivity) hA _

lemma many_nbr (hX : 0 < X) (hA : (#A:ℝ) ≤ X) (hr : 0 < r)
    (hE : 2*r*X^3 ≤ (#(quads A):ℝ)) :
    r*X^2 ≤ ∑ y ∈ A, (#(nbr A (popular A (r*X)) y):ℝ) := by
  let S := popular A (r*X)
  have hp (p : G × G) (h : p ∈ A ×ˢ A) :
      (#(reps A (diff p)):ℝ) ≤ r*X + X*(if diff p ∈ S then (1:ℝ) else 0) := by
    by_cases hd : diff p ∈ S
    · rw [if_pos hd, mul_one]
      exact ((reps_le A _).trans hA).trans (le_add_of_nonneg_left (by positivity))
    have hm : diff p ∈ A-A := mem_sub.mpr ⟨_, (mem_product.mp h).1,
      _, (mem_product.mp h).2, rfl⟩
    have hn : ¬ r*X ≤ (#(reps A (diff p)):ℝ) := fun he => hd (mem_filter.mpr ⟨hm, he⟩)
    rw [if_neg hd, mul_zero, add_zero]
    exact (lt_of_not_ge hn).le
  have he := sum_le_sum hp
  rw [← quads_eq, sum_add_distrib, sum_const, nsmul_eq_mul, card_product,
    Nat.cast_mul, ← sq, ← mul_sum] at he
  have hs : (∑ p ∈ A ×ˢ A, if diff p ∈ S then (1:ℝ) else 0) =
      ∑ y ∈ A, (#(nbr A S y):ℝ) := by
    simp only [sum_product, nbr, rcard, diff]
    rw [sum_comm]
    rfl
  rw [hs] at he
  apply le_of_mul_le_mul_left _ hX
  change X*(r*X^2) ≤ X*∑ y ∈ A, (#(nbr A S y):ℝ)
  linarith only [he, hE, mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hA 2) (show 0 ≤ r*X by positivity)]

end Energy

/- Dependent random choice and trimming. The two copies of the
neighborhood graph need no symmetry hypothesis. -/
section DRC

variable {G : Type} [DecidableEq G] [AddCommGroup G]
variable {A S W : Finset G} {r X b : ℝ}

def common (A S : Finset G) (x z : G) := A.filter (fun y => x-y ∈ S ∧ z-y ∈ S)

def poor (A S : Finset G) (b : ℝ) (W : Finset G) (x : G) :=
  W.filter (fun z => (#(common A S x z):ℝ) < b)

def bad (A S : Finset G) (b : ℝ) (W : Finset G) : ℝ :=
  ∑ x ∈ W, (#(poor A S b W x):ℝ)

lemma bad_sum (A S : Finset G) (hb : 0 < b) :
    (∑ y ∈ A, bad A S b (nbr A S y)) ≤ (#A:ℝ)^2*b := by
  let F (x z y : G) := if (#(common A S x z):ℝ) < b then
    (if x-y ∈ S ∧ z-y ∈ S then (1:ℝ) else 0) else 0
  have hy (y : G) : bad A S b (nbr A S y) = ∑ x ∈ A, ∑ z ∈ A, F x z y := by
    simp only [bad, poor, nbr, rcard, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : x-y ∈ S
    · rw [if_pos h]
      refine sum_congr rfl fun z _ => ?_
      unfold F
      split_ifs <;> grind
    rw [if_neg h]
    simp [F, h]
  have hx (x z : G) : (∑ y ∈ A, F x z y) ≤ b := by
    unfold F
    rw [sum_ite_irrel, sum_const_zero]
    split
    · rename_i h
      simpa only [common, rcard] using h.le
    exact hb.le
  simp_rw [hy]
  rw [sum_comm]
  calc
    _ ≤ ∑ _x ∈ A, ∑ _z ∈ A, b := by
      refine sum_le_sum fun x _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun z _ => hx x z
    _ = _ := by simp [sq, mul_assoc]

lemma nbr_sq (hX : 0 < X) (hA : (#A:ℝ) ≤ X) (hr : 0 < r)
    (hN : r*X^2 ≤ ∑ y ∈ A, (#(nbr A S y):ℝ)) :
    r^2*X^3 ≤ ∑ y ∈ A, (#(nbr A S y):ℝ)^2 := by
  have hcs := sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) (fun y => (#(nbr A S y):ℝ))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  apply le_of_mul_le_mul_left _ hX
  calc
    _ = (r*X^2)^2 := by ring
    _ ≤ _ := ((pow_le_pow_left₀ (by positivity) hN 2).trans hcs).trans
      (mul_le_mul_of_nonneg_right hA (by positivity))

lemma drc (hX : 0 < X) (hA : (#A:ℝ) ≤ X) (hr : 0 < r)
    (hN : r*X^2 ≤ ∑ y ∈ A, (#(nbr A S y):ℝ)) :
    ∃ W ⊆ A, r^2/2*X ≤ (#W:ℝ) ∧ 16 * bad A S (r^2/64*X) W ≤ (#W:ℝ)^2 := by
  let b := r^2/64*X
  let score (y : G) := (#(nbr A S y):ℝ)^2 - 16*bad A S b (nbr A S y)
  have h : (∑ _y ∈ A, r^2/2*X^2) < ∑ y ∈ A, score y := by
    simp only [score, sum_const, nsmul_eq_mul, sum_sub_distrib, ← mul_sum]
    have hb : 0 < b := by unfold b; positivity
    have hbad := (bad_sum A S hb).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hA 2) hb.le)
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hA (by positivity)) ?_
    unfold b at *
    linarith only [hbad, nbr_sq hX hA hr hN, show 0 < r^2*X^3 by positivity]
  obtain ⟨y, _, hy⟩ := exists_lt_of_sum_lt h
  let W := nbr A S y
  have hw : W ⊆ A := filter_subset _ _
  change r^2/2*X^2 < (#W:ℝ)^2 - 16*bad A S b W at hy
  have hb' : 0 ≤ bad A S b W := by unfold bad; positivity
  exact ⟨W, hw, absorb hX ((show (#W:ℝ) ≤ #A by exact_mod_cast card_le_card hw).trans hA)
    (by positivity) (by linarith), by
      change 16 * bad A S b W ≤ _
      linarith [show 0 < r^2/2*X^2 by positivity]⟩

def core (A S : Finset G) (b : ℝ) (W : Finset G) := W.filter
  (fun x => (#(poor A S b W x):ℝ) ≤ (#W:ℝ)/4)

def paths (A S : Finset G) (b : ℝ) (W : Finset G) (x y : G) := W.filter
  (fun z => b ≤ (#(common A S x z):ℝ) ∧ b ≤ (#(common A S y z):ℝ))

lemma core_large (h : 16 * bad A S b W ≤ (#W:ℝ)^2) (hw : 0 < (#W:ℝ)) :
    (#W:ℝ)/2 ≤ #(core A S b W) := by
  have hh : (∑ _x ∈ W, (#W:ℝ)/4) ≤ bad A S b W + (#(core A S b W):ℝ) * (#W:ℝ)/4 := by
    rw [core, rcard, bad, mul_div_assoc, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    split
    · rw [one_mul]
      exact le_add_of_nonneg_left (by positivity)
    · rw [zero_mul, add_zero]
      exact le_of_not_ge (by assumption)
  rw [sum_const, nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_right _ hw
  linarith [sq_nonneg (#W:ℝ)]

lemma paths_large {x y : G} (hx : x ∈ core A S b W) (hy : y ∈ core A S b W) :
    (#W:ℝ)/2 ≤ #(paths A S b W x y) := by
  have h : (∑ _z ∈ W, (1:ℝ)) ≤ (#(paths A S b W x y):ℝ) +
      #(poor A S b W x) + #(poor A S b W y) := by
    simp only [paths, poor, rcard, ← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    split_ifs <;> norm_num
    grind
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  linarith only [h, (mem_filter.mp hx).2, (mem_filter.mp hy).2]

end DRC

/- Counting paths of length four gives the required small difference set. -/
section BSG

variable {G : Type} [DecidableEq G] [AddCommGroup G]

def four (S : Finset G) := (S ×ˢ S) ×ˢ (S ×ˢ S)
def gap (t : (G × G) × (G × G)) := diff t.1 - diff t.2
def routed (S : Finset G) (d : G) := (four S).filter fun t => gap t = d

variable {A S W : Finset G} {r X b : ℝ}

lemma path_inj (A S : Finset G) (x y z : G) :
    (#(common A S x z):ℝ) * #(common A S y z) ≤
      #((routed S (x-y)).filter fun t => x - diff t.1 = z) := by
  rw [← Nat.cast_mul, ← card_product]
  refine rcard_inj (fun p => ((x-p.1,z-p.1),(y-p.2,z-p.2))) ?_ ?_
  · rintro ⟨u,v⟩ h
    obtain ⟨hu,hv⟩ := mem_product.mp h
    obtain ⟨hu₁, hu₂⟩ := (mem_filter.mp hu).2
    obtain ⟨hv₁, hv₂⟩ := (mem_filter.mp hv).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hu₁,hu₂⟩,
      mem_product.mpr ⟨hv₁,hv₂⟩⟩, by simp only [gap, diff]; abel⟩, by
        simp only [diff]; abel⟩
  rintro ⟨u,v⟩ _ ⟨u',v'⟩ _ he
  simp only [Prod.mk.injEq, sub_right_inj] at he
  exact Prod.ext he.1.1 he.2.1

lemma many_routes (hb : 0 < b) {d : G} (h : d ∈ core A S b W - core A S b W) :
    (#W:ℝ)/2 * b^2 ≤ #(routed S d) := by
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp h
  let Z := paths A S b W x y
  calc
    _ ≤ (#Z:ℝ) * b^2 := mul_le_mul_of_nonneg_right (paths_large hx hy) (sq_nonneg _)
    _ = ∑ _ ∈ Z, b^2 := by simp
    _ ≤ ∑ z ∈ Z, (#((routed S (x-y)).filter fun t => x - diff t.1 = z):ℝ) := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨h₁,h₂⟩ := (mem_filter.mp hz).2
      rw [sq]
      exact (mul_le_mul h₁ h₂ hb.le (by positivity)).trans (path_inj A S x y z)
    _ ≤ _ := fibers_le (routed S (x-y)) Z (fun t => x - diff t.1)

lemma core_small_sub (hb : 0 < b) :
    (#(core A S b W - core A S b W):ℝ) * ((#W:ℝ)/2*b^2) ≤ (#S:ℝ)^4 := by
  calc
    _ = ∑ _ ∈ core A S b W - core A S b W, (#W:ℝ)/2*b^2 := by simp
    _ ≤ ∑ d ∈ core A S b W - core A S b W, (#(routed S d):ℝ) :=
      sum_le_sum fun _ hd => many_routes hb hd
    _ ≤ (#(four S):ℝ) := fibers_le _ _ gap
    _ = _ := by simp only [four, card_product, Nat.cast_mul]; ring

def bsgSize (r : ℝ) := r^2/4
def bsgBound (r : ℝ) := (1/r)^4 / (bsgSize r * (r^2/64)^2)

lemma bsg_arith {s w D : ℝ} (hX : 0 < X) (hr : 0 < r)
    (hs : s*(r*X) ≤ X^2) (hs' : 0 ≤ s) (hw : r^2/2*X ≤ w)
    (hD : D*(w/2*(r^2/64*X)^2) ≤ s^4) (hD' : 0 ≤ D) : D ≤ bsgBound r * X := by
  have hs'' : s ≤ 1/r*X := by
    apply le_of_mul_le_mul_right _ (mul_pos hr hX)
    refine hs.trans (le_of_eq ?_)
    field_simp
  have hl : 0 < bsgSize r * (r^2/64)^2 := by unfold bsgSize; positivity
  apply le_of_mul_le_mul_right _ (show 0 < bsgSize r * (r^2/64)^2 * X^3 by positivity)
  calc
    _ = D*(bsgSize r * X * (r^2/64*X)^2) := by ring
    _ ≤ D*(w/2*(r^2/64*X)^2) := by
      gcongr
      unfold bsgSize
      linarith
    _ ≤ _ := hD.trans (pow_le_pow_left₀ hs' hs'' 4)
    _ = _ := by unfold bsgBound bsgSize; field_simp

/-- Balog-Szemerédi-Gowers in a form convenient for subsets of graphs.
The scale X need only be an upper bound on the cardinality. -/
lemma bsg (hX : 0 < X) (hA : (#A:ℝ) ≤ X) (hr : 0 < r)
    (hE : 2*r*X^3 ≤ (#(quads A):ℝ)) :
    ∃ U ⊆ A, bsgSize r*X ≤ (#U:ℝ) ∧ (#(U-U):ℝ) ≤ bsgBound r * X := by
  let S := popular A (r*X)
  let b := r^2/64*X
  obtain ⟨W, hw, hw', hb⟩ := drc hX hA hr (many_nbr hX hA hr hE)
  have hw0 := lt_of_lt_of_le (by positivity) hw'
  refine ⟨core A S b W, (filter_subset _ _).trans hw, ?_, ?_⟩
  · refine le_trans ?_ (core_large hb hw0)
    unfold bsgSize
    linarith
  · exact bsg_arith hX hr (popular_le hA) (by positivity) hw'
      (core_small_sub (by positivity)) (by positivity)

end BSG

/- A graph with small doubling has few values on the vertical axis
even in its higher difference sets. -/
section Graph

variable {G : Type} [DecidableEq G] [AddCommGroup G]

def graph (H : Finset G) (ξ : G → G) := H.image (fun x => (x, ξ x))

omit [AddCommGroup G] in
lemma graphed {H : Finset G} (ξ : G → G) {h : G} (hh : h ∈ H) :
    (h, ξ h) ∈ graph H ξ := mem_image.mpr ⟨h, hh, rfl⟩

omit [AddCommGroup G] in
@[simp] lemma card_graph (H : Finset G) (ξ : G → G) : #(graph H ξ) = #H :=
  card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)

omit [AddCommGroup G] in
lemma graph_preimage {H : Finset G} {ξ : G → G} {A : Finset (G × G)}
    (ha : A ⊆ graph H ξ) : ∃ U ⊆ H, graph U ξ = A := by
  refine ⟨H.filter fun x => (x,ξ x) ∈ A, filter_subset _ _, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha', rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp ha').2
  intro hx
  obtain ⟨a, ha', rfl⟩ := mem_image.mp (ha hx)
  exact graphed _ (mem_filter.mpr ⟨ha', hx⟩)

def ratio (r : ℝ) := 1 + bsgBound r / bsgSize r

lemma ratio_ge {r : ℝ} (hr : 0 < r) : 1 ≤ ratio r := by
  unfold ratio bsgBound bsgSize
  exact le_add_of_nonneg_right (by positivity)

lemma bsg_graph {H : Finset G} {ξ : G → G} {X r : ℝ} (hX : 0 < X)
    (hh : (#H:ℝ) ≤ X) (hr : 0 < r)
    (hE : 2*r*X^3 ≤ (#(quads (graph H ξ)):ℝ)) :
    ∃ U ⊆ H, bsgSize r*X ≤ (#U:ℝ) ∧
      (#(graph U ξ - graph U ξ):ℝ) ≤ ratio r * #U := by
  obtain ⟨A, ha, hsize, hd⟩ := bsg hX (by simpa only [card_graph] using hh) hr hE
  obtain ⟨U, hu, rfl⟩ := graph_preimage ha
  rw [card_graph] at hsize
  refine ⟨U, hu, hsize, hd.trans ?_⟩
  have hs : 0 < bsgSize r := by unfold bsgSize; positivity
  have hb : 0 ≤ bsgBound r := by unfold bsgBound; positivity
  calc
    _ = bsgBound r / bsgSize r * (bsgSize r * X) := by field_simp
    _ ≤ bsgBound r / bsgSize r * #U :=
      mul_le_mul_of_nonneg_left hsize (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

variable [Fintype G]

def vertical (A : Finset (G × G)) (k : ℕ) :=
  univ.filter (fun v : G => (0,v) ∈ k • A - k • A)

lemma vert_count (H : Finset G) (ξ : G → G) (k : ℕ) :
    #(vertical (graph H ξ) k) * #H ≤ #((k+1) • graph H ξ - k • graph H ξ) := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun t : G × G => (0,t.1)+(t.2,ξ t.2)) ?_ ?_
  · rintro ⟨v,h⟩ hv
    obtain ⟨hv',hh⟩ := mem_product.mp hv
    obtain ⟨u, hu, w, hw, he⟩ := mem_sub.mp (mem_filter.mp hv').2
    rw [succ_nsmul]
    refine mem_sub.mpr ⟨u+(h,ξ h), mem_add.mpr ⟨_, hu, _, graphed _ hh, rfl⟩,
      w, hw, ?_⟩
    change u+(h,ξ h)-w = (0,v)+(h,ξ h)
    rw [← he]
    abel
  rintro ⟨v,h⟩ _ ⟨v',h'⟩ _ he
  simp only [Prod.mk_add_mk, zero_add, Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  rw [add_right_cancel he]

lemma vertical_le {H : Finset G} {ξ : G → G} {C : ℝ}
    (hh : 0 < (#H:ℝ)) (hd : (#(graph H ξ - graph H ξ):ℝ) ≤ C * #H) (k : ℕ) :
    (#(vertical (graph H ξ) k):ℝ) ≤ C^(k+1+k) := by
  have hA : (graph H ξ).Nonempty := card_pos.mp (by
    rw [card_graph]; exact_mod_cast hh)
  have hp := (NNRat.cast_le (K := ℝ)).mpr
    (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hA (graph H ξ) (k+1) k)
  simp only [NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div, NNRat.cast_natCast,
    card_graph] at hp
  apply le_of_mul_le_mul_right _ hh
  have hv : (#(vertical (graph H ξ) k):ℝ) * #H ≤ #((k+1) • graph H ξ - k • graph H ξ) :=
    by exact_mod_cast vert_count H ξ k
  exact (hv.trans hp).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hh).mpr hd) _) hh.le)

end Graph

/- The combinatorial constraints from orthogonality at two dilations.
The equal-dilation case counts graph energy. For unequal dilations,
a vertical coordinate in a bounded-size difference set determines
one of the two frequency increments. -/
section Triples

variable {K : Type} [CommRing K] [DecidableEq K]

def inc (ξ : K → K) (x t : K) := ξ (x+t) - ξ x

abbrev good (H : Finset K) (ξ : K → K) (p q x y t : K) : Prop :=
  x ∈ H ∧ x+p*t ∈ H ∧ y ∈ H ∧ y+q*t ∈ H ∧ p*inc ξ x (p*t) = q*inc ξ y (q*t)

variable [Fintype K]

def triples (H : Finset K) (ξ : K → K) (p q : K) :=
  univ.filter (fun z : K × K × K => good H ξ p q z.1 z.2.1 z.2.2)

lemma triples_quads (H : Finset K) (ξ : K → K) :
    #(triples H ξ 1 1) ≤ #(quads (graph H ξ)) := by
  let a := fun x => (x, ξ x)
  refine card_le_card_of_injOn (fun s : K × K × K =>
    ((a (s.1+s.2.2), a s.1), (a (s.2.1+s.2.2), a s.2.1))) ?_ ?_
  · rintro ⟨x,y,t⟩ hs
    have h := (mem_filter.mp hs).2
    simp only [good, one_mul] at h
    obtain ⟨hx,hxt,hy,hyt,he⟩ := h
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨graphed ξ hxt, graphed ξ hx⟩,
      mem_product.mpr ⟨graphed ξ hyt, graphed ξ hy⟩⟩, ?_⟩
    exact Prod.ext (show x+t-x = y+t-y by abel) he
  rintro ⟨x,y,t⟩ _ ⟨x',y',t'⟩ _ he
  simp only [a, Prod.mk.injEq] at he
  have hx := he.1.2.1
  have hy := he.2.2.1
  obtain rfl := hx
  obtain rfl := hy
  rw [add_left_cancel he.1.1.1]

def vcoord (ξ : K → K) (p q x y t : K) := q*inc ξ x (p*t) - p*inc ξ y (q*t)

lemma vcoord_mem {p q : ℕ} {H : Finset K} {ξ : K → K} {x y t : K}
    (h : good H ξ p q x y t) :
    vcoord ξ p q x y t ∈ vertical (graph H ξ) (p+q) := by
  obtain ⟨hx,hxt,hy,hyt,_⟩ := h
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [add_nsmul]
  refine mem_sub.mpr ⟨p • (y,ξ y) + q • (x+(p:K)*t,ξ (x+(p:K)*t)),
    mem_add.mpr ⟨_, nsmul_mem_nsmul (graphed ξ hy), _, nsmul_mem_nsmul (graphed ξ hxt), rfl⟩,
    p • (y+(q:K)*t,ξ (y+(q:K)*t)) + q • (x,ξ x),
    mem_add.mpr ⟨_, nsmul_mem_nsmul (graphed ξ hyt), _, nsmul_mem_nsmul (graphed ξ hx), rfl⟩, ?_⟩
  ext <;> simp [vcoord, inc, nsmul_eq_mul] <;> ring

def fiber (H : Finset K) (ξ : K → K) (a : K) := H.filter (fun x => ξ x = a)

section Field
variable {L : Type} [Field L] [DecidableEq L] [Fintype L]
variable {p q : L} {H : Finset L} {ξ : L → L}

def key (ξ : L → L) (p q : L) (s : L × L × L) :=
  (s.1, s.2.1, vcoord ξ p q s.1 s.2.1 s.2.2)

omit [DecidableEq L] [Fintype L] in
lemma recovery {x y t : L} (h : good H ξ p q x y t) (hneq : q^2-p^2 ≠ 0) :
    ξ (x+p*t) = ξ x + q*vcoord ξ p q x y t / (q^2-p^2) := by
  have he := h.2.2.2.2
  rw [add_comm (ξ x), ← sub_eq_iff_eq_add, eq_div_iff hneq]
  change inc ξ x (p*t)*(q^2-p^2) = _
  unfold vcoord
  linear_combination -p * he

lemma key_fiber (hp : p ≠ 0) (hneq : q^2-p^2 ≠ 0) (w : L × L × L) :
    #((triples H ξ p q).filter (fun s => key ξ p q s = w)) ≤
      #(fiber H ξ (ξ w.1 + q*w.2.2/(q^2-p^2))) := by
  refine card_le_card_of_injOn (fun s => s.1+p*s.2.2) ?_ ?_
  · intro s hs
    obtain ⟨hs', rfl⟩ := mem_filter.mp hs
    have h := (mem_filter.mp hs').2
    exact mem_filter.mpr ⟨h.2.1, recovery h hneq⟩
  rintro ⟨x,y,t⟩ hs ⟨x',y',t'⟩ hs' he
  have h := (mem_filter.mp hs).2.trans (mem_filter.mp hs').2.symm
  simp only [key, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, _⟩ := h
  exact Prod.ext rfl (Prod.ext rfl (mul_left_cancel₀ hp (add_left_cancel he)))

lemma count_by_fiber (H : Finset L) (ξ : L → L) {p q : ℕ}
    (hp : (p:L) ≠ 0) (hneq : (q:L)^2-(p:L)^2 ≠ 0) :
    ∃ a, #(triples H ξ p q) ≤ #(fiber H ξ a) *
      (Fintype.card L * (Fintype.card L * #(vertical (graph H ξ) (p+q)))) := by
  obtain ⟨a, _, ha⟩ := exists_max_image univ (fun a => #(fiber H ξ a)) univ_nonempty
  refine ⟨a, ?_⟩
  have him : (triples H ξ p q).image (key ξ p q) ⊆
      univ ×ˢ (univ ×ˢ vertical (graph H ξ) (p+q)) := by
    intro w hw
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hw
    exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,
      vcoord_mem (p := p) (q := q) (mem_filter.mp hs).2⟩⟩
  have hc := card_le_card him
  rw [card_product, card_product, card_univ] at hc
  exact (card_le_mul_card_image (f := key ξ p q) _ _ (fun w _ =>
    (key_fiber hp hneq w).trans (ha _ (mem_univ _)))).trans (Nat.mul_le_mul_left _ hc)

end Field

lemma cast_ne {M p : ℕ} [NeZero M] (h : 0 < p) (hlt : p < M) :
    (p : ZMod M) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt h hlt

lemma cast_neq_sq {M p q : ℕ} [Fact M.Prime] (h : q < p) (hlt : p+q < M) :
    (q:ZMod M)^2 - (p:ZMod M)^2 ≠ 0 := by
  rw [sq_sub_sq, ← neg_sub (p:ZMod M) (q:ZMod M)]
  have hneg : (p:ZMod M) - q ≠ 0 := by
    rw [← Nat.cast_sub h.le]
    exact cast_ne (by omega) (by omega)
  have hpos : (q:ZMod M) + p ≠ 0 := by
    rw [← Nat.cast_add]
    exact cast_ne (by omega) (by omega)
  exact mul_ne_zero hpos (neg_ne_zero.mpr hneg)

end Triples

/- The shift operator and the change of variables in its dilated
correlations. No division by a dilation is needed here. -/
section Weights

variable {M : ℕ} [NeZero M]

def shift (ξ : ZMod M → ZMod M) (c F : ZMod M → ℂ) (n : ZMod M) :=
  ∑ h, c h * e (n*ξ h) * F (n+h)

def phased (ξ : ZMod M → ZMod M) (c : ZMod M → ℂ) (p q θ h k n : ZMod M) :=
  c h * conj (c k) * e ((p*ξ h - q*ξ k + θ) * n)

def weight (ξ : ZMod M → ZMod M) (c : ZMod M → ℂ) (p q θ : ZMod M) (a : ZMod M × (ZMod M)) (n : ZMod M) :=
  phased ξ c p q θ (a.1 - p*n) (a.2 - q*n) n

def cross (p q : ZMod M) (D : ZMod M → ℂ) (n : ZMod M) := D (p*n) * conj (D (q*n))

def slide (p q x y t n : ZMod M) := (x+p*(n+t), y+q*(n+t))

lemma shift_sum (ξ : ZMod M → ZMod M) (c F : ZMod M → ℂ) (n : ZMod M) :
    shift ξ c F n = ∑ x, c (x-n) * e (n*ξ (x-n)) * F x := by
  refine Fintype.sum_equiv (Equiv.addRight n) _ _ fun h => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, add_comm n h]

lemma cross_ft_eq (ξ : ZMod M → ZMod M) (c F : ZMod M → ℂ) (p q θ : ZMod M) :
    ft (cross p q (shift ξ c F)) θ = ∑ a : ZMod M × (ZMod M),
      (F a.1 * conj (F a.2)) * ∑ n, weight ξ c p q θ a n := by
  simp only [ft, cross, shift_sum, map_sum, sum_mul_sum]
  simp only [sum_mul]
  conv_rhs =>
    simp only [mul_sum]
    rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [weight, phased, map_mul, conj_e]
  rw [show (p*ξ (x-p*n) - q*ξ (y-q*n) + θ)*n =
    p*n*ξ (x-p*n) + -(q*n*ξ (y-q*n)) + n*θ by ring, e_add, e_add]
  ring

lemma slide_eq (p q : ZMod M) (w : ZMod M × (ZMod M) → ZMod M → ℂ) :
    (∑ a, (∑ n, w a n) * conj (∑ n, w a n)) =
      ∑ s : ZMod M × (ZMod M) × (ZMod M), ∑ n,
        w (slide p q s.1 s.2.1 s.2.2 n) n *
        conj (w (slide p q s.1 s.2.1 s.2.2 n) (n+s.2.2)) := by
  simp only [map_sum, sum_mul_sum]
  have h (a : ZMod M × (ZMod M)) (n : ZMod M) : (∑ m, w a n * conj (w a m)) =
      ∑ t, w a n * conj (w a (n+t)) := by
    exact (Equiv.sum_comp (Equiv.addLeft n) (fun m => w a n * conj (w a m))).symm
  simp_rw [h]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm]
  calc
    _ = ∑ t, ∑ a : ZMod M × (ZMod M), w (slide p q a.1 a.2 t n) n *
          conj (w (slide p q a.1 a.2 t n) (n+t)) := by
      refine sum_congr rfl fun t _ => ?_
      exact (Equiv.sum_comp (Equiv.addRight (p*(n+t),q*(n+t)))
        (fun a => w a n * conj (w a (n+t)))).symm
    _ = _ := by
      rw [sum_comm]
      simp only [Fintype.sum_prod_type]

lemma phase_slide (ξ : ZMod M → ZMod M) (c : ZMod M → ℂ) (p q θ x y t n : ZMod M) :
    weight ξ c p q θ (slide p q x y t n) n *
        conj (weight ξ c p q θ (slide p q x y t n) (n+t)) =
      phased ξ c p q θ (x+p*t) (y+q*t) n * conj (phased ξ c p q θ x y (n+t)) := by
  simp only [weight, slide, add_sub_cancel_right,
    show x+p*(n+t)-p*n = x+p*t by ring, show y+q*(n+t)-q*n = y+q*t by ring]

end Weights

/- Orthogonality after Cauchy-Schwarz on the two translated inputs. -/
section Shift

variable {M : ℕ} [NeZero M]

lemma orth_shift (a b : ℂ) (A B t : ZMod M) :
    (∑ n : ZMod M, a*e (A*n) * conj (b*e (B*(n+t)))) =
      a * conj b * conj (e (B*t)) * (if A=B then (M:ℂ) else 0) := by
  rw [← orth_sub, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_add, e_add, map_mul, map_mul]
  ring

structure Supported (H : Finset (ZMod M)) (c : ZMod M → ℂ) : Prop where
  bd : ∀ h, ‖c h‖ ≤ 1
  outside : ∀ h, h ∉ H → c h = 0

variable {H : Finset (ZMod M)} {c F : ZMod M → ℂ}

lemma one_prod {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a*b‖ ≤ 1 := by
  rw [norm_mul]
  exact mul_le_one₀ ha (norm_nonneg _) hb

lemma one_conj {a : ℂ} (ha : ‖a‖ ≤ 1) : ‖conj a‖ ≤ 1 := by
  rwa [Complex.norm_conj]

lemma phase_bd (ξ : ZMod M → ZMod M) (hc : Supported H c) (p q θ x y n : ZMod M) :
    ‖phased ξ c p q θ x y n‖ ≤ 1 :=
  one_prod (one_prod (hc.bd _) (one_conj (hc.bd _))) (norm_e _).le

lemma phase_sum (ξ : ZMod M → ZMod M) (hc : Supported H c) (p q θ x y t : ZMod M) :
    ‖∑ n, phased ξ c p q θ (x+p*t) (y+q*t) n * conj (phased ξ c p q θ x y (n+t))‖ ≤
      (if good H ξ p q x y t then (1:ℝ) else 0) * M := by
  split
  · rw [one_mul]
    refine (abs_sum_le _ _ 1 (fun _ _ => one_prod (phase_bd _ hc _ _ _ _ _ _)
      (one_conj (phase_bd _ hc _ _ _ _ _ _)))).trans ?_
    simp [ZMod.card]
  rename_i h
  unfold phased
  rw [orth_shift, zero_mul]
  by_cases hx : x ∈ H
  · by_cases hxt : x+p*t ∈ H
    · by_cases hy : y ∈ H
      · by_cases hyt : y+q*t ∈ H
        · have he : p*ξ (x+p*t) - q*ξ (y+q*t) + θ ≠ p*ξ x - q*ξ y + θ := by
            intro ha
            apply h
            refine ⟨hx, hxt, hy, hyt, ?_⟩
            unfold inc
            linear_combination ha
          rw [if_neg he, mul_zero, norm_zero]
        simp [hc.outside _ hyt]
      simp [hc.outside _ hy]
    simp [hc.outside _ hxt]
  simp [hc.outside _ hx]

lemma weight_bound (ξ : ZMod M → ZMod M) (hc : Supported H c) (p q θ : ZMod M) :
    ‖∑ a, (∑ n, weight ξ c p q θ a n) * conj (∑ n, weight ξ c p q θ a n)‖ ≤
      (#(triples H ξ p q):ℝ)*M := by
  rw [slide_eq p q, triples, rcard, sum_mul]
  refine norm_sum_le_of_le _ fun s _ => ?_
  simp_rw [phase_slide]
  exact phase_sum ξ hc p q θ _ _ _

lemma shift_ineq (ξ : ZMod M → ZMod M) (hc : Supported H c) (hF : ∀ x, ‖F x‖ ≤ 1)
    (p q θ : ZMod M) :
    ‖ft (cross p q (shift ξ c F)) θ‖^2 ≤ (M:ℝ)^3 * #(triples H ξ p q) := by
  rw [cross_ft_eq]
  refine (weighted_sq_le _ _ _ (fun _ _ => one_prod (hF _) (one_conj (hF _)))).trans ?_
  rw [card_univ, Fintype.card_prod, ZMod.card, Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left (weight_bound ξ hc p q θ) (by positivity :
    (0:ℝ) ≤ M*M)).trans (by exact le_of_eq (by ring))

lemma shift_triples (ξ : ZMod M → ZMod M) (hc : Supported H c) (hF : ∀ x, ‖F x‖ ≤ 1)
    (p q θ : ZMod M) {u : ℝ} (hu : 0 < u)
    (h : u*(M:ℝ)^3 ≤ ‖ft (cross p q (shift ξ c F)) θ‖) :
    u^2*(M:ℝ)^3 ≤ (#(triples H ξ p q):ℝ) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (M:ℝ)^3)
  rw [show (M:ℝ)^3 * (u^2*(M:ℝ)^3) = (u*(M:ℝ)^3)^2 by ring]
  exact (pow_le_pow_left₀ (by positivity) h 2).trans (shift_ineq ξ hc hF p q θ)

lemma shift_energy (ξ : ZMod M → ZMod M) (hc : Supported H c) (hF : ∀ x, ‖F x‖ ≤ 1)
    {u : ℝ} (hu : 0 < u)
    (h : u*(M:ℝ)^2 ≤ ‖∑ n, conj (F n) * shift ξ c F n‖) :
    (u^2)^2 * (M:ℝ)^3 ≤ (#(quads (graph H ξ)):ℝ) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  refine le_trans (shift_triples ξ hc hF 1 1 0 (sq_pos_of_pos hu) ?_)
    (by exact_mod_cast triples_quads H ξ)
  simp only [ft, cross, one_mul, mul_zero, e_zero, mul_one]
  have hw := weighted_sq_le univ (fun n => conj (F n)) (shift ξ c F)
    (fun n _ => one_conj (hF n))
  rw [card_univ, ZMod.card] at hw
  apply le_of_mul_le_mul_left _ hm
  rw [show (M:ℝ)*(u^2*M^3) = (u*(M:ℝ)^2)^2 by ring]
  exact (pow_le_pow_left₀ (by positivity) h 2).trans hw

end Shift

/- Select a large Fourier coefficient for each first difference and
align the phases on an arbitrary subset of shifts. -/
section Align

def align (z : ℂ) := conj z / (‖z‖:ℂ)

lemma align_bd (z : ℂ) : ‖align z‖ ≤ 1 := by
  rw [align, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  by_cases h : z = 0
  · simp [h]
  rw [div_self (norm_ne_zero_iff.mpr h)]

lemma align_eq (z : ℂ) : align z * z = (‖z‖ : ℂ) := by
  rw [align, div_mul_eq_mul_div, mul_comm, Complex.mul_conj']
  by_cases h : z = 0
  · simp [h]
  have h' : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  rw [sq, mul_div_cancel_right₀ _ h']

variable {M : ℕ} [NeZero M] {H : Finset (ZMod M)} {F c : ZMod M → ℂ}

def deriv (F : ZMod M → ℂ) (h n : ZMod M) := F (n+h) * conj (F n)

def pick (F : ZMod M → ℂ) (h : ZMod M) : ZMod M :=
  (exists_max_image univ (fun r => ‖ft (deriv F h) r‖) univ_nonempty).choose

def peak (F : ZMod M → ℂ) (h : ZMod M) : ℝ := ‖ft (deriv F h) (pick F h)‖

lemma le_peak (F : ZMod M → ℂ) (h r : ZMod M) : ‖ft (deriv F h) r‖ ≤ peak F h :=
  (exists_max_image univ (fun r => ‖ft (deriv F h) r‖) univ_nonempty).choose_spec.2 r
    (mem_univ r)

lemma peak_le (hF : ∀ x, ‖F x‖ ≤ 1) (h : ZMod M) : peak F h ≤ M := by
  refine (abs_sum_le _ _ 1 ?_).trans ?_
  · exact fun _ _ => one_prod (one_prod (hF _) (one_conj (hF _))) (norm_e _).le
  simp [ZMod.card]

def coef (F : ZMod M → ℂ) (H : Finset (ZMod M)) (h : ZMod M) :=
  if h ∈ H then align (ft (deriv F h) (pick F h)) else 0

lemma coef_supported (F : ZMod M → ℂ) (H : Finset (ZMod M)) : Supported H (coef F H) where
  bd h := by unfold coef; split; exact align_bd _; simp
  outside h hh := by simp [coef, hh]

lemma shift_norm (ξ : ZMod M → ZMod M) (hc : Supported H c) (hF : ∀ x, ‖F x‖ ≤ 1) (n : ZMod M) :
    ‖shift ξ c F n‖ ≤ M := by
  refine (abs_sum_le _ _ 1 ?_).trans ?_
  · exact fun _ _ => one_prod (one_prod (hc.bd _) (norm_e _).le) (hF _)
  simp [ZMod.card]

lemma aligned (F : ZMod M → ℂ) (H : Finset (ZMod M)) :
    ‖∑ n, conj (F n) * shift (pick F) (coef F H) F n‖ = ∑ h ∈ H, peak F h := by
  have eq : (∑ n, conj (F n) * shift (pick F) (coef F H) F n) =
      ∑ h ∈ H, (peak F h:ℂ) := by
    simp only [shift, mul_sum]
    rw [sum_comm]
    have eq' : H = univ.filter (fun h => h ∈ H) := by ext; simp
    conv_rhs => rw [eq', sum_filter]
    refine sum_congr rfl fun h _ => ?_
    calc
      _ = coef F H h * ft (deriv F h) (pick F h) := by
        rw [ft, mul_sum]
        exact sum_congr rfl fun n _ => by unfold deriv; ring
      _ = _ := by
        unfold coef peak
        split
        · exact align_eq _
        · rw [zero_mul]
  rw [eq, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg]
  exact sum_nonneg fun _ _ => norm_nonneg _

lemma aligned_large {ε d : ℝ} (he : 0 < ε)
    (hh : d*M ≤ (#H:ℝ)) (h : ∀ h ∈ H, ε*M ≤ peak F h) :
    d*ε*(M:ℝ)^2 ≤ ‖∑ n, conj (F n) * shift (pick F) (coef F H) F n‖ := by
  rw [aligned]
  calc
    _ = d*M*(ε*M) := by ring
    _ ≤ (#H:ℝ)*(ε*M) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = ∑ _ ∈ H, ε*M := by simp
    _ ≤ _ := sum_le_sum h

lemma rich_shifts (hF : ∀ x, ‖F x‖ ≤ 1) {ε : ℝ} (he : 0 < ε)
    (h : 2*ε*(M:ℝ)^2 ≤ ∑ x, peak F x) :
    ∃ H : Finset (ZMod M), ε*M ≤ (#H:ℝ) ∧ ∀ x ∈ H, ε*M ≤ peak F x := by
  let H := univ.filter fun x => ε*M ≤ peak F x
  refine ⟨H, ?_, fun _ hx => (mem_filter.mp hx).2⟩
  have hh (x : ZMod M) (_ : x ∈ (univ : Finset (ZMod M))) :
      peak F x ≤ ε*M + (if ε*M ≤ peak F x then (1:ℝ) else 0)*M := by
    split
    · rw [one_mul]
      exact (peak_le hF x).trans (le_add_of_nonneg_left (by positivity))
    · rw [zero_mul, add_zero]
      exact le_of_not_ge (by assumption)
  have hu := h.trans (sum_le_sum hh)
  rw [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, ← sum_mul, sum_boole] at hu
  apply le_of_mul_le_mul_right _ (show 0 < (M:ℝ) by exact_mod_cast NeZero.pos M)
  unfold H
  linarith

lemma single_freq (hF : ∀ x, ‖F x‖ ≤ 1) {a : ZMod M} (ha : ∀ h ∈ H, pick F h = a)
    {B : ℝ} (hB : ∀ r, ‖ft F r‖ ≤ B) :
    (∑ h ∈ H, peak F h) ≤ M * B := by
  rw [← aligned]
  have he : (∑ n, conj (F n) * shift (pick F) (coef F H) F n) =
      ∑ n, ∑ h, F (n+h) * (conj (F n) * e (n*a)) * coef F H h := by
    simp only [shift, mul_sum]
    refine sum_congr rfl fun n _ => sum_congr rfl fun h _ => ?_
    by_cases hh : h ∈ H
    · rw [ha _ hh]
      ring
    rw [(coef_supported F H).outside h hh]
    ring
  rw [he]
  exact conv_bound F _ _ (fun n => one_prod (one_conj (hF n)) (norm_e _).le)
    (coef_supported F H).bd hB

def energyScale (ε : ℝ) := ((ε*ε)^2)^2 / 2

lemma energyScale_pos {ε : ℝ} (he : 0 < ε) : 0 < energyScale ε := by
  unfold energyScale
  positivity

lemma extract (hF : ∀ x, ‖F x‖ ≤ 1) {ε : ℝ} (he : 0 < ε)
    (h : 2*ε*(M:ℝ)^2 ≤ ∑ x, peak F x) :
    ∃ U : Finset (ZMod M), bsgSize (energyScale ε)*M ≤ (#U:ℝ) ∧
      (#(graph U (pick F) - graph U (pick F)):ℝ) ≤ ratio (energyScale ε) * #U ∧
      ∀ x ∈ U, ε*M ≤ peak F x := by
  obtain ⟨A,ha,ha'⟩ := rich_shifts hF he h
  have hE := shift_energy (pick F) (coef_supported F A) hF (mul_pos he he)
    (aligned_large he ha ha')
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have hsize : (#A:ℝ) ≤ M := by
    exact_mod_cast (card_le_univ A).trans (ZMod.card M).le
  have he' := energyScale_pos he
  obtain ⟨U, hu, hs, hd⟩ := bsg_graph hm hsize he' (ξ := pick F)
    (by unfold energyScale; linarith only [hE])
  exact ⟨U, hs, hd, fun x hx => ha' x (hu hx)⟩

end Align

/- Transfer between the integer and cyclic-group versions of the sums. -/
section Modular

variable {M : ℕ} [NeZero M] {f : ℕ → ℂ} {D : ZMod M → ℂ}

def onMod (f : ℕ → ℂ) (x : ZMod M) := f x.val

lemma sum_mod (f : ℕ → ℂ) (D : ZMod M → ℂ) :
    (∑ n : ZMod M, onMod f n * D n) = ∑ n ∈ range M, f n * D (n:ZMod M) := by
  refine sum_bij (fun n _ => n.val) ?_ ?_ ?_ ?_
  · exact fun n _ => mem_range.mpr n.val_lt
  · exact fun _ _ _ _ h => ZMod.val_injective M h
  · exact fun n hn => ⟨(n:ZMod M), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hn)⟩
  · intro n _
    rw [ZMod.natCast_zmod_val, onMod]

lemma ft_mod (f : ℕ → ℂ) (r : ZMod M) :
    ft (onMod f) r = ∑ n ∈ range M, f n * e r ^ n := by
  simp_rw [e_pow]
  exact sum_mod f (fun n : ZMod M => e (n*r))

lemma mult_conj (hf : Mult f) : Mult (fun n => conj (f n)) where
  bd n := one_conj (hf.bd _)
  mul m n := by rw [hf.mul, map_mul]

def scaleD (D : ZMod M → ℂ) (n : ZMod M) := D n / (M:ℂ)

lemma scale_bd (hD : ∀ n, ‖D n‖ ≤ M) (n : ZMod M) : ‖scaleD D n‖ ≤ 1 := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  rw [scaleD, norm_div, Complex.norm_natCast, div_le_iff₀ hm, one_mul]
  exact hD n

lemma scale_large {ε : ℝ}
    (h : ε*(M:ℝ)^2 ≤ ‖∑ n : ZMod M, conj (onMod f n) * D n‖) :
    ε*M ≤ ‖∑ n ∈ range M, conj (f n) * scaleD D (n:ZMod M)‖ := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  rw [← sum_mod (fun n => conj (f n)) (scaleD D)]
  simp only [onMod, scaleD, ← mul_div_assoc, ← sum_div, norm_div, Complex.norm_natCast]
  rw [le_div_iff₀ hm, mul_assoc, ← sq]
  exact h

lemma cross_scale (D : ZMod M → ℂ) (p q r : ZMod M) :
    ft (cross p q (scaleD D)) r = ft (cross p q D) r / (M:ℂ)^2 := by
  rw [ft, ft, sum_div]
  refine sum_congr rfl fun n _ => ?_
  simp only [cross, scaleD, map_div₀, map_natCast, sq]
  rw [div_mul_div_comm, div_mul_eq_mul_div]

lemma cross_large {δ : ℝ} (hd : 0 < δ) {p q : ℕ}
    (hD : ∀ n, ‖D n‖ ≤ M)
    (h : δ*M ≤ ‖∑ m ∈ range (ndiv M p),
      scaleD D ↑(p*m) * conj (scaleD D ↑(q*m))‖) :
    ∃ r, δ^2 / 8 * (M:ℝ)^3 ≤ ‖ft (cross (p:ZMod M) (q:ZMod M) D) r‖ := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have h' : δ*M ≤ ‖∑ m ∈ range (ndiv M p), cross (p:ZMod M) (q:ZMod M) (scaleD D) m‖ := by
    simpa only [cross, Nat.cast_mul] using h
  obtain ⟨r, hr⟩ := interval_ft (cross (p:ZMod M) (q:ZMod M) (scaleD D))
    (fun n => one_prod (scale_bd hD _) (one_conj (scale_bd hD _)))
    (ndiv_le (NeZero.pos M) p) hd h'
  rw [cross_scale, norm_div, norm_pow, Complex.norm_natCast, le_div_iff₀ (by positivity)] at hr
  refine ⟨r, ?_⟩
  rw [mul_assoc, show (M:ℝ)*M^2 = (M:ℝ)^3 by ring] at hr
  exact hr

end Modular

/- Aperiodicity makes the mean of the largest Fourier coefficients of
the first differences small. The two applications of Kátai's argument
are at different scales. Both scales are fixed before the modulus. -/
section Cubic

abbrev KataiAt (M B : ℕ) (ε δ : ℝ) : Prop :=
  ∀ f D : ℕ → ℂ, Mult f → (∀ n, ‖D n‖ ≤ 1) →
    ε*M ≤ ‖∑ n ∈ range M, f n * D n‖ →
    ∃ p q : ℕ, 0 < q ∧ q < p ∧ p ≤ B ∧
      δ*M ≤ ‖∑ m ∈ range (ndiv M p), D (p*m) * conj (D (q*m))‖

variable {f : ℕ → ℂ} {B M : ℕ} {ε d δ : ℝ}

section Cyclic
variable [NeZero M] {U : Finset (ZMod M)}

omit [NeZero M] in
lemma mod_bd (hf : Mult f) (x : ZMod M) : ‖onMod f x‖ ≤ 1 := hf.bd _

lemma prime_triples (hf : Mult f) (he : 0 < ε) (hd : 0 < δ)
    (hk : KataiAt M B (d*ε) δ) (hu : d*M ≤ (#U:ℝ))
    (h : ∀ x ∈ U, ε*M ≤ peak (onMod f) x) :
    ∃ p q : ℕ, 0 < q ∧ q < p ∧ p ≤ B ∧
      (δ^2/8)^2*(M:ℝ)^3 ≤ (#(triples U (pick (onMod f)) p q):ℝ) := by
  let F : ZMod M → ℂ := onMod f
  let D := shift (pick F) (coef F U) F
  have hF : ∀ n, ‖F n‖ ≤ 1 := mod_bd hf
  have hD : ∀ n, ‖D n‖ ≤ M := shift_norm _ (coef_supported F U) hF
  have h' : d*ε*(M:ℝ)^2 ≤ ‖∑ n : ZMod M, conj (onMod f n) * D n‖ :=
    aligned_large he hu h
  obtain ⟨p, q, hq, hpq, hpb, hp⟩ := hk (fun n => conj (f n))
    (fun n => scaleD D (n:ZMod M)) (mult_conj hf) (fun n => scale_bd hD _) (scale_large h')
  obtain ⟨r, hr⟩ := cross_large (p := p) (q := q) hd hD hp
  exact ⟨p, q, hq, hpq, hpb, shift_triples (pick F) (coef_supported F U) hF
    p q r (by positivity) hr⟩

lemma fiber_conflict (hf : Mult f) (he : 0 < ε) (hd : 0 < d)
    (hl : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ n ∈ range M, f n*z^n‖ < d*ε/2*M)
    (hu : d*M ≤ (#U:ℝ)) (h : ∀ x ∈ U, ε*M ≤ peak (onMod f) x)
    {a : ZMod M} (ha : ∀ x ∈ U, pick (onMod f) x = a) : False := by
  have hhi := aligned_large he hu h
  rw [aligned] at hhi
  have hB (r : ZMod M) : ‖ft (onMod f) r‖ ≤ d*ε/2*M := by
    rw [ft_mod]
    exact (hl _ (norm_e _)).le
  have ht := hhi.trans (single_freq (mod_bd hf) ha hB)
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  linarith only [ht, show 0 < d*ε*(M:ℝ)^2 by positivity]

end Cyclic

section Prime
variable [Fact M.Prime] {U : Finset (ZMod M)}

lemma repeated {ξ : ZMod M → ZMod M} {C t : ℝ} {p q : ℕ} (hpq : q < p) (hpb : p ≤ B)
    (hm : 2*B < M) (hc : 1 ≤ C) (hu : 0 < (#U:ℝ))
    (hD : (#(graph U ξ - graph U ξ):ℝ) ≤ C * #U)
    (ht : t*(M:ℝ)^3 ≤ (#(triples U ξ p q):ℝ)) :
    ∃ a, t/C^(4*B+1)*M ≤ (#(fiber U ξ a):ℝ) := by
  have hv := (vertical_le hu hD (p+q)).trans
    (pow_le_pow_right₀ hc (by omega : p+q+1+(p+q) ≤ 4*B+1))
  obtain ⟨a, ha⟩ := count_by_fiber U ξ (p := p) (q := q)
    (cast_ne (by omega) (by omega)) (cast_neq_sq hpq (by omega))
  rw [ZMod.card] at ha
  have htr : (#(triples U ξ p q):ℝ) ≤
      (#(fiber U ξ a):ℝ) * (M * (M * (#(vertical (graph U ξ) (p+q)):ℝ))) := by
    exact_mod_cast ha
  have htr' : t*(M:ℝ)^3 ≤ (#(fiber U ξ a):ℝ) * (M * (M * C^(4*B+1))) := by
    refine (ht.trans htr).trans ?_
    gcongr
  have hm' : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have hc' := zero_lt_one.trans_le hc
  refine ⟨a, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (M:ℝ)^2 by positivity)
  linarith only [htr']

end Prime

lemma cubic_decay (hf : Mult f) (ha : AP f) (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ [Fact M.Prime],
      (∑ x : ZMod M, peak (onMod f) x) < 2*ε*(M:ℝ)^2 := by
  let r := energyScale ε
  have hr := energyScale_pos he
  have hs : 0 < bsgSize r := by unfold bsgSize r; positivity
  obtain ⟨B, δ, hδ, hk⟩ := katai (mul_pos hs he)
  have hratio : 1 ≤ ratio r := ratio_ge hr
  have hratio' := zero_lt_one.trans_le hratio
  let t := (δ^2/8)^2 / (ratio r)^(4*B+1)
  have ht : 0 < t := by unfold t; positivity
  have hη : 0 < t*ε/2 := by positivity
  filter_upwards [hk, linear_decay hf ha hη, eventually_ge_atTop (2*B+1)]
    with M hk' hl hm
  intro hM
  by_contra! hbig
  obtain ⟨U, hu, hD, h⟩ := extract (mod_bd hf) he hbig
  have hm' : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  obtain ⟨p, q, _, hpq, hpb, htr⟩ := prime_triples hf he hδ hk' hu h
  have hu' : 0 < (#U:ℝ) := (mul_pos hs hm').trans_le hu
  obtain ⟨a, ha'⟩ := repeated hpq hpb (by omega) hratio hu' hD htr
  exact fiber_conflict hf he ht hl ha' (fun x hx => h x (mem_filter.mp hx).1)
    (a := a) (fun _ hx => (mem_filter.mp hx).2)

end Cubic

/- A sixfold box sum on three injectively parametrized intervals.
For each pair of third coordinates, freeze the second copy of each
other coordinate, then apply the Fourier convolution estimate. -/
section Box

def edge {X Y W : Type} (F : X → Y → W → ℂ) (y : Y) (z : W) (p : X × X) :=
  F p.1 y z * star (F p.2 y z)

variable {I : Type} [Fintype I] {M : ℕ} [NeZero M] {F : ZMod M → ℂ}

def box (F : I → I → I → ℂ) := 𝔼 x, 𝔼 y, 𝔼 z, edge (edge (edge F)) x y z

def boxSum (F : I → I → I → ℂ) := ∑ x, ∑ y, ∑ z, edge (edge (edge F)) x y z

lemma box_eq (F : I → I → I → ℂ) :
    box F = boxSum F / (Fintype.card I:ℂ)^6 := by
  simp only [box, Fintype.expect_eq_sum_div_card, ← sum_div, Fintype.card_prod,
    Nat.cast_mul, boxSum]
  simp only [div_eq_mul_inv, mul_inv]
  ring

def sample (F : ZMod M → ℂ) (X Y L : I → ZMod M) (i j l : I) := F (X i + Y j + L l)

def slice (F : ZMod M → ℂ) (X Y L : I → ZMod M) (l k i j : I) :=
  deriv F (L l-L k) ((X i+L k)+Y j)

omit [Fintype I] [NeZero M] in
lemma slice_eq (F : ZMod M → ℂ) (X Y L : I → ZMod M) (l k i j : I) :
    slice F X Y L l k i j = sample F X Y L i j l * conj (sample F X Y L i j k) := by
  unfold slice deriv sample
  rw [show X i + L k + Y j + (L l - L k) = X i + Y j + L l by abel,
      add_right_comm (X i) (L k) (Y j)]

omit [Fintype I] [NeZero M] in
lemma slice_bd (hF : ∀ x, ‖F x‖ ≤ 1) (X Y L : I → ZMod M) (l k i j : I) :
    ‖slice F X Y L l k i j‖ ≤ 1 := one_prod (hF _) (one_conj (hF _))

omit [Fintype I] [NeZero M] in
lemma expand_box (F : ZMod M → ℂ) (X Y L : I → ZMod M) (l k i j i' j' : I) :
    edge (edge (edge (sample F X Y L))) (i,i') (j,j') (l,k) =
      slice F X Y L l k i j * conj (slice F X Y L l k i j') *
        (conj (slice F X Y L l k i' j) * slice F X Y L l k i' j') := by
  have hs (z : ℂ) : star z = conj z := rfl
  simp only [edge, slice_eq, hs, map_mul, starRingEnd_self_apply]
  ring

lemma freeze_pair (hF : ∀ x, ‖F x‖ ≤ 1) {X Y : I → ZMod M}
    (hx : Function.Injective X) (hy : Function.Injective Y) (L : I → ZMod M) (l k i' j' : I) :
    ‖∑ i, ∑ j, edge (edge (edge (sample F X Y L))) (i,i') (j,j') (l,k)‖ ≤
      M * peak F (L l - L k) := by
  have hx' : Function.Injective (fun i => X i + L k) :=
    fun _ _ h => hx (add_right_cancel h)
  simp_rw [expand_box]
  exact conv_inj (deriv F (L l-L k)) hx' hy
    (fun i => conj (slice F X Y L l k i j'))
    (fun j => conj (slice F X Y L l k i' j) * slice F X Y L l k i' j')
    (fun _ => one_conj (slice_bd hF _ _ _ _ _ _ _))
    (fun _ => one_prod (one_conj (slice_bd hF _ _ _ _ _ _ _)) (slice_bd hF _ _ _ _ _ _ _))
    (le_peak F _)

lemma reorder (g : I × I → I × I → ℂ) :
    (∑ y, ∑ z, g y z) = ∑ j', ∑ i', ∑ i, ∑ j, g (j,j') (i,i') := by
  simp only [Fintype.sum_prod_type_right]
  refine sum_congr rfl fun j' _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i' _ => sum_comm

lemma box_inner (hF : ∀ x, ‖F x‖ ≤ 1) {X Y : I → ZMod M}
    (hx : Function.Injective X) (hy : Function.Injective Y) (L : I → ZMod M) (l k : I) :
    ‖∑ y, ∑ z, edge (edge (edge (sample F X Y L))) z y (l,k)‖ ≤
      (Fintype.card I:ℝ)^2 * M * peak F (L l - L k) := by
  rw [reorder]
  refine (abs_sum_le _ _ ((Fintype.card I:ℝ) * (M * peak F (L l-L k))) ?_).trans ?_
  · intro j' _
    simpa only [card_univ] using abs_sum_le univ _ _ (fun i' _ =>
      freeze_pair hF hx hy L l k i' j')
  rw [card_univ]
  exact le_of_eq (by ring)

lemma peak_sum_le (F : ZMod M → ℂ) {L : I → ZMod M} (hl : Function.Injective L) (k : I) :
    (∑ l, peak F (L l-L k)) ≤ ∑ h, peak F h := by
  have hh : Function.Injective (fun l => L l-L k) :=
    fun _ _ h => hl (sub_left_inj.mp h)
  rw [← sum_image (f := peak F) hh.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => norm_nonneg _

lemma rotate_box (F : I → I → I → ℂ) :
    boxSum F = ∑ z, ∑ y, ∑ x, edge (edge (edge F)) x y z := by
  rw [boxSum, sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma box_bound (hF : ∀ x, ‖F x‖ ≤ 1) {X Y L : I → ZMod M}
    (hx : Function.Injective X) (hy : Function.Injective Y) (hl : Function.Injective L) :
    ‖boxSum (sample F X Y L)‖ ≤ (Fintype.card I:ℝ)^3 * M * ∑ h, peak F h := by
  rw [rotate_box, Fintype.sum_prod_type_right]
  refine (abs_sum_le _ _ ((Fintype.card I:ℝ)^2 * M * ∑ h, peak F h) ?_).trans ?_
  · intro k _
    refine (norm_sum_le _ _).trans ((sum_le_sum fun l _ => box_inner hF hx hy L l k).trans ?_)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (peak_sum_le F hl k) (by positivity)
  rw [card_univ]
  exact le_of_eq (by ring)

end Box

/- Sample the desired integer box inside a prime cyclic group.
Bertrand's postulate keeps the volume loss bounded independently of N. -/
section Grid

def indexAt (Q a K : ℕ) (i j l : Fin K) :=
  Q * (a*K + i.val + j.val + 2*l.val + 1) + 1

def grid (f : ℕ → ℂ) (Q a K : ℕ) (i j l : Fin K) := f (indexAt Q a K i j l)

variable {M K Q a : ℕ} {f : ℕ → ℂ}

lemma index_le (hq : 0 < Q) (i j l : Fin K) :
    indexAt Q a K i j l ≤ Q*(a+6)*K := by
  have h : a*K + i.val + j.val + 2*l.val + 1 + 1 ≤ (a+6)*K := by
    rw [add_mul]
    omega
  unfold indexAt
  rw [mul_assoc]
  refine le_trans ?_ (Nat.mul_le_mul_left Q h)
  conv_rhs => rw [mul_add, mul_one]
  omega

section Cyclic
variable [NeZero M] {F : ZMod M → ℂ}

lemma box_small {X Y L : Fin K → ZMod M} (hx : Function.Injective X)
    (hy : Function.Injective Y) (hl : Function.Injective L)
    (hF : ∀ x, ‖F x‖ ≤ 1) (hk : 0 < K) {B ε : ℝ} (he : 0 < ε)
    (hm : (M:ℝ) ≤ B*K) (h : (∑ x, peak F x) < 2*ε*(M:ℝ)^2) :
    ‖box (sample F X Y L)‖ < 2*ε*B^3 := by
  have hm' : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  rw [box_eq, norm_div, norm_pow, Complex.norm_natCast, Fintype.card_fin,
    div_lt_iff₀ (by positivity)]
  have hb := box_bound hF hx hy hl
  rw [Fintype.card_fin] at hb
  calc
    _ ≤ _ := hb
    _ < (K:ℝ)^3 * M * (2*ε*(M:ℝ)^2) := mul_lt_mul_of_pos_left h (by positivity)
    _ = (2*ε*K^3)*(M:ℝ)^3 := by ring
    _ ≤ (2*ε*K^3)*(B*K)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm'.le hm 3) (by positivity)
    _ = _ := by ring

omit [NeZero M] in
lemma grid_eq (f : ℕ → ℂ) (hq : 0 < Q) (hm : Q*(a+6)*K < M) :
    grid f Q a K = sample (M := M) (onMod f)
      (fun i => (Q:ZMod M)*(i.val:ZMod M) + (↑(Q*(a*K+1)+1:ℕ):ZMod M))
      (fun j => (Q:ZMod M)*(j.val:ZMod M)) (fun l => (↑(2*Q:ℕ):ZMod M)*(l.val:ZMod M)) := by
  funext i j l
  rw [grid, sample]
  have he : (Q:ZMod M)*(i.val:ZMod M) + (↑(Q*(a*K+1)+1:ℕ):ZMod M) + (Q:ZMod M)*(j.val:ZMod M) + (↑(2*Q:ℕ):ZMod M)*(l.val:ZMod M) =
      ↑(indexAt Q a K i j l) := by
    unfold indexAt
    push_cast
    ring
  rw [he, onMod, ZMod.val_natCast_of_lt ((index_le hq i j l).trans_lt hm)]

end Cyclic

lemma grid_small [Fact M.Prime] (hf : Mult f) (hq : 0 < Q) (hk : 0 < K)
    (hm : Q*(a+6)*K < M) (hm' : M ≤ 2*(Q*(a+6)*K))
    {ε : ℝ} (he : 0 < ε)
    (h : (∑ x : ZMod M, peak (onMod f) x) < 2*ε*(M:ℝ)^2) :
    ‖box (grid f Q a K)‖ < 2*ε*(↑(2*(Q*(a+6)):ℕ):ℝ)^3 := by
  have hk' : K ≤ M := (Nat.le_mul_of_pos_left K (by positivity : 0 < Q*(a+6))).trans hm.le
  have h2 : 2*Q < M := by
    apply lt_of_le_of_lt _ hm
    rw [mul_comm 2 Q]
    exact (Nat.mul_le_mul_left Q (by omega : 2 ≤ a+6)).trans (Nat.le_mul_of_pos_right _ hk)
  have hq' : (Q:ZMod M) ≠ 0 := cast_ne hq (by omega)
  have h2' : (↑(2*Q:ℕ):ZMod M) ≠ 0 := cast_ne (by positivity) h2
  rw [grid_eq f hq hm]
  refine box_small ?_ ?_ ?_ (mod_bd hf) hk he ?_ h
  · intro i j hij
    exact inj_nat hk' (mul_left_cancel₀ hq' (add_right_cancel hij))
  · exact fun _ _ h => inj_nat hk' (mul_left_cancel₀ hq' h)
  · exact fun _ _ h => inj_nat hk' (mul_left_cancel₀ h2' h)
  · rw [← Nat.cast_mul, mul_assoc 2]
    exact_mod_cast hm'

lemma grid_limit (hf : Mult f) (ha : AP f) (hq : 0 < Q) (a : ℕ) :
    Tendsto (fun N : ℕ => box (grid f Q a (N+1))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let B : ℝ := (2*(Q*(a+6)):ℕ)
  have hb : 0 < B := by unfold B; positivity
  let η := ε/(2*B^3)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨N₀, hmain⟩ := eventually_atTop.mp (cubic_decay hf ha hη)
  filter_upwards [eventually_ge_atTop N₀] with N hn
  obtain ⟨M, hp, hM, hM'⟩ := Nat.exists_prime_lt_and_le_two_mul
    (Q*(a+6)*(N+1)) (by positivity)
  let _ : Fact M.Prime := ⟨hp⟩
  have hm : N₀ ≤ M := le_trans (by omega : N₀ ≤ N+1)
    ((Nat.le_mul_of_pos_left (N+1) (by positivity : 0 < Q*(a+6))).trans hM.le)
  have ht := grid_small hf hq (Nat.succ_pos N) hM hM' hη (hmain M hm)
  rw [dist_zero_right]
  exact ht.trans_eq (show 2*η*B^3 = ε by unfold η; field_simp)

end Grid

/- The hypotheses only constrain positive arguments. We set the value at
zero to zero before passing to intervals that start at zero. -/
section Finish

def cut (f : ℕ → ℂ) (n : ℕ) := if n = 0 then 0 else f n

lemma cut_mult {f : ℕ → ℂ} (h : ∀ n, 0 < n → ‖f n‖ = 1)
    (hm : ∀ m n, 0 < m → 0 < n → f (m*n) = f m * f n) : Mult (cut f) where
  bd n := by
    by_cases hn : n = 0
    · simp [cut, hn]
    simp [cut, hn, h n (Nat.pos_of_ne_zero hn)]
  mul m n := by
    by_cases h₁ : m = 0
    · simp [cut, h₁]
    by_cases h₂ : n = 0
    · simp [cut, h₂]
    simp [cut, h₁, h₂, hm _ _ (Nat.pos_of_ne_zero h₁) (Nat.pos_of_ne_zero h₂)]

lemma cut_ap {f : ℕ → ℂ} (h : AP f) : AP (cut f) := by
  intro d hd b
  have he (i : ℕ) : cut f (d*(i+1)+b) = f (d*(i+1)+b) :=
    if_neg (by positivity)
  simp only [he]
  exact h d hd b

lemma cut_grid (f : ℕ → ℂ) (Q a K : ℕ) : grid (cut f) Q a K = grid f Q a K := by
  funext i j l
  simp [grid, cut, indexAt]

end Finish

end G23Cube
end


open G23Cube in
theorem OMA.solution : OMA.R_Green23_green_23_R2_H1_R1.H1 := by
  intro f hf hm ha Q hQ a
  have h := grid_limit (cut_mult hf hm) (cut_ap ha) hQ a
  simp only [cut_grid] at h
  exact h
