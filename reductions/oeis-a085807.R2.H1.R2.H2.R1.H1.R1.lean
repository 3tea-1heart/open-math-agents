import OMAReductions.R_oeis_a085807_R2_H1_R2_H2_R1

/-!
-- Credit: @qtyan0721, assisted by OpenAI Codex (GPT-6).
The owner chose A085807. Codex developed and formalized the argument.
Separate the change of scale from the change of the cubic moment.
The discrete potential charges the former to one-sided slopes in the
natural order. The second hypothesis has no scaling products and is
needed only below an explicit displacement threshold.
-/
namespace OMA.R_oeis_a085807_R2_H1_R2_H2_R1_H1_R1
open Finset OMA.S_oeis_a085807
variable {n : ℕ}

/-- One matrix per order. The slope is weighted by its own cubic moment. -/
def H1 : Prop :=
  ∀ (n : ℕ), 6 < n → ∀ x : Fin n → ℝ, (∀ i, 0 < x i) →
    let X := fun i j => x i * x j * (toeplitzMatrix n id i j : ℝ) - 1
    let m := -(∑ i, ∑ j, X i j ^ 3)
    let A := fun d : ℕ => ∑ i : Fin n, ∑ j : Fin n,
      if Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) = d then x i * x j else 0
    let k := if n ≤ 19 then (0.545 : ℝ) else ((n:ℝ)+2)/40
    (∀ i, ∑ j, X i j = 0) → (∀ j, ∑ i, X i j = 0) →
    0 ≤ m ∧ (n ≤ 8 → m ≤ 0.097*(n:ℝ)^2) ∧
    ∀ d : ℕ, 1 ≤ d → d + 1 < n → m*(A d - A (d+1)) ≤ 2*k*n

/-- A comparison of degree six in the factors, independent of the order. -/
def H2 : Prop :=
  ∀ (n : ℕ) (f : ℕ → ℕ), 6 < n → f 0 = 0 → Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
    let S := ∑ d ∈ Ico 1 n, ((f d : ℝ) - d)^2
    S / (n : ℝ)^2 ≤ 2 →
    3*((n:ℝ)-1)*(n-2:ℝ)*S < 5*n*((n:ℝ)^2+S) →
    ∀ x y : Fin n → ℝ, (∀ i, 0 < x i) → (∀ i, 0 < y i) →
    let X := fun i j => x i * x j * (toeplitzMatrix n id i j : ℝ) - 1
    let Y := fun i j => y i * y j * (toeplitzMatrix n f i j : ℝ) - 1
    (∀ i, ∑ j, X i j = 0) → (∀ j, ∑ i, X i j = 0) →
    (∀ i, ∑ j, Y i j = 0) → (∀ j, ∑ i, Y i j = 0) →
    (∑ i, ∑ j, X i j ^ 3) - (∑ i, ∑ j, Y i j ^ 3) ≤ (↑(if n ≤ 19 then n - 8 else n - 6) : ℝ)/8 * S

lemma rows_total (A : Fin n → Fin n → ℝ) (r : ∀ i, ∑ j, A i j = (n:ℝ)) :
    ∑ i, ∑ j, A i j = (n:ℝ)^2 := by simp [r,pow_two]

set_option maxHeartbeats 950000 in
lemma line (B : Fin n → Fin n → ℝ) (hnn : ∀ i j, 0 ≤ B i j)
    (x v : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hv : ∀ i, 0 < v i)
    (r : ∀ i, ∑ j, x i * x j * B i j = (n:ℝ))
    (c : ∀ j, ∑ i, x i * x j * B i j = (n:ℝ)) :
    (n:ℝ)^2 - n * Real.log ((∏ i, x i)^2 / (∏ i, v i)^2) ≤
      ∑ i, ∑ j, v i * v j * B i j := by
  let S := fun i j => x i * x j * B i j
  let a := fun i => Real.log (v i) - Real.log (x i)
  have h (i j) : S i j + a i * S i j + a j * S i j ≤ v i * v j * B i j := by
    have p := Real.log_le_sub_one_of_pos (div_pos (mul_pos (hv i) (hv j)) (mul_pos (hx i) (hx j)))
    rw [Real.log_div (mul_pos (hv i) (hv j)).ne' (mul_pos (hx i) (hx j)).ne',
      Real.log_mul (hv i).ne' (hv j).ne', Real.log_mul (hx i).ne' (hx j).ne'] at p
    have l : 1 + a i + a j ≤ v i * v j / (x i * x j) := by dsimp [a]; linarith
    have m := mul_le_mul_of_nonneg_right ((le_div_iff₀ (mul_pos (hx i) (hx j))).mp l)
      (hnn i j)
    dsimp only [S]
    linarith only [m]
  have m1 : ∑ i, ∑ j, a i * S i j = (∑ i, a i)*n := by
    simp_rw [← mul_sum]
    rw [sum_mul]
    exact sum_congr rfl fun i _ => congrArg (a i * ·) (r i)
  have m2 : ∑ i, ∑ j, a j * S i j = (∑ j, a j)*n := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    rw [sum_mul]
    exact sum_congr rfl fun j _ => congrArg (a j * ·) (c j)
  have total := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => h i j))
  simp only [sum_add_distrib] at total
  rw [m1,m2,rows_total S r] at total
  have px : 0 < ∏ i, x i := prod_pos fun i _ => hx i
  have pv : 0 < ∏ i, v i := prod_pos fun i _ => hv i
  rw [Real.log_div (pow_pos px 2).ne' (pow_pos pv 2).ne',Real.log_pow,Real.log_pow,
    Real.log_prod (fun i _ => (hx i).ne'),Real.log_prod (fun i _ => (hv i).ne')]
  simp only [a,sum_sub_distrib] at total
  push_cast
  linarith

lemma layers (x : Fin n → ℝ) (g : ℕ → ℕ) (hg : g 0 = 0) :
    (∑ i, ∑ j, x i * x j * (toeplitzMatrix n g i j : ℝ)) =
      ∑ d ∈ Ico 1 n, (∑ i : Fin n, ∑ j : Fin n,
        if Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) = d then x i * x j else 0) * (g d : ℝ) := by
  have shift (B : ℕ → Fin n → Fin n → ℝ) :
      (∑ d ∈ Ico 1 n, ∑ i, ∑ j, B d i j) = ∑ i, ∑ j, ∑ d ∈ Ico 1 n, B d i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  simp only [sum_mul, ite_mul, zero_mul]
  rw [shift]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  let a := Int.natAbs ((i.val : ℤ) - (j.val : ℤ))
  simp only [toeplitzMatrix, Int.cast_natCast]
  change x i * x j * (g a : ℝ) =
    ∑ d ∈ Ico 1 n, if a = d then x i * x j * (g d : ℝ) else 0
  by_cases h : a = 0
  · have ne (d : ℕ) (hd : d ∈ Ico 1 n) : a ≠ d := by
      have := mem_Ico.mp hd
      omega
    rw [sum_eq_zero (fun d hd => if_neg (ne d hd))]
    simp [h,hg]
  · have ha : a ∈ Ico 1 n := mem_Ico.mpr (by dsimp [a] at *; omega)
    rw [sum_eq_single_of_mem a ha (fun d _ hd => if_neg (Ne.symm hd)), if_pos rfl]

set_option maxHeartbeats 850000 in
lemma slope (A : ℕ → ℝ) (m k : ℝ)
    (h : ∀ d : ℕ, 1 ≤ d → d + 1 < n → m*(A d - A (d+1)) ≤ 2*k*n)
    (f : ℕ → ℕ) (hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n)) :
    m * ((∑ d ∈ Ico 1 n, A d * (f d : ℝ)) - ∑ d ∈ Ico 1 n, A d * (d : ℝ)) ≤
      k * n * ∑ d ∈ Ico 1 n, ((f d : ℝ) - d)^2 := by
  let P (j : ℕ) := ∑ a ∈ range j, (m*A a - k*n)
  have sub (a b : ℕ) (ha : 1 ≤ a) (e : a ≤ b) (hb : b < n) :
      m*(A a - A b) ≤ 2*k*n*((b:ℝ)-a) := by
    induction b,e using Nat.le_induction with
    | base => simp
    | succ b ab ih =>
      push_cast
      linarith only [ih (by omega),h b (by omega) hb]
  have dual (i j : ℕ) (hi : 1 ≤ i ∧ i < n) (hj : 1 ≤ j ∧ j < n) :
      m*(A i*(j:ℝ)) - m*(A i*(i:ℝ)) ≤ P j - P i + k*n*((j:ℝ)-i)^2 := by
    let R (t : ℕ) := P t - m*A i*t + k*n*((t:ℝ)-i)^2
    have e (t : ℕ) : R (t+1)-R t = m*(A t-A i) + 2*k*n*((t:ℝ)-i) := by
      dsimp only [R,P]
      rw [sum_range_succ]
      push_cast
      ring
    have down (a b : ℕ) (ha : 1 ≤ a) (ab : a ≤ b) (ib : b ≤ i) : R b ≤ R a := by
      induction b,ab using Nat.le_induction with
      | base => exact le_rfl
      | succ b ab ih =>
        have t : b ≤ i := by omega
        linarith only [e b,ih t,sub b i (by omega) t hi.2]
    have u : R i ≤ R j := by
      rcases le_total j i with l|l
      · exact down j i hj.1 l le_rfl
      · induction j,l using Nat.le_induction with
        | base => exact le_rfl
        | succ j a ih =>
          linarith only [e j,ih (by omega),sub i j hi.1 a (by omega)]
    dsimp only [R] at u
    linarith only [u]
  have p : (∑ d ∈ Ico 1 n, P (f d)) = ∑ d ∈ Ico 1 n, P d := by
    apply sum_nbij f
    · exact fun i hi => mem_Ico.mpr (hf.mapsTo (mem_Ico.mp hi))
    · simpa only [coe_Ico] using hf.injOn
    · simpa only [coe_Ico] using hf.surjOn
    · intros; rfl
  have q := sum_le_sum (s := Ico 1 n) fun i hi =>
    dual i (f i) (mem_Ico.mp hi) (hf.mapsTo (mem_Ico.mp hi))
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,p,sub_self,zero_add] at q
  simp only [← mul_sum, ← mul_sub] at q
  exact q

lemma lower (Y : Fin n → Fin n → ℝ) (h : ∀ i j, 0 ≤ Y i j + 1)
    (r : ∀ i, ∑ j, Y i j = 0) :
    -(∑ i, ∑ j, Y i j ^ 3) ≤ (n:ℝ)^2/4 := by
  have s (i j) : 3*Y i j - 1 ≤ 4*Y i j ^ 3 := by
    linarith only [mul_nonneg (h i j) (sq_nonneg (2*Y i j - 1))]
  have t := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => s i j))
  simp only [sum_sub_distrib, ← mul_sum, r, mul_zero, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at t
  linarith only [t]

set_option maxHeartbeats 850000 in
lemma scalar (hn : 6 < n) (S m M t : ℝ) (hs : 0 ≤ S) (ht : 0 ≤ t) (hm : 0 ≤ m)
    (hu : n ≤ 8 → m ≤ 0.097*(n:ℝ)^2) (hl : -M ≤ (n:ℝ)^2/4)
    (he : m*(1-t) ≤ (if n ≤ 19 then (0.545:ℝ) else ((n:ℝ)+2)/40)*S)
    (hd : 3*((n:ℝ)-1)*(n-2:ℝ)*S < 5*n*((n:ℝ)^2+S) → -m-M ≤ (↑(if n ≤ 19 then n - 8 else n - 6) : ℝ)/8*S) :
    (t*(-m)-M)*((n:ℝ)^2+S) ≤ 3/20 * ((n:ℝ)*(n-1:ℝ)*(n-2:ℝ))*S := by
  have u : t*(-m)-M ≤ (n:ℝ)^2/4 := by linarith only [hl,mul_nonneg ht hm]
  have nn : 0 ≤ (n:ℝ) := by positivity
  rcases lt_or_ge (3*((n:ℝ)-1)*(n-2:ℝ)*S) (5*n*((n:ℝ)^2+S)) with d|d
  · have b := hd d
    by_cases small : n ≤ 19
    · rw [if_pos small] at he b
      by_cases tiny : n ≤ 8
      · have v := hu tiny
        rw [Nat.sub_eq_zero_of_le tiny, Nat.cast_zero] at b
        interval_cases n <;> norm_num at v ⊢ <;>
          linarith only [he,b,hs,mul_le_mul_of_nonneg_right
            (show t*(-m)-M ≤ m from by linarith only [b,mul_nonneg ht hm]) hs,
            mul_le_mul_of_nonneg_right v hs]
      · by_cases mid : n = 9
        · subst n
          norm_num at b u ⊢
          linarith only [he,b,hs,mul_le_mul_of_nonneg_right u hs]
        · rw [Nat.cast_sub (by omega : 8 ≤ n),Nat.cast_ofNat] at b
          have an : (10:ℝ) ≤ n := by exact_mod_cast (show 10 ≤ n by omega)
          have v : t*(-m)-M ≤ (((n:ℝ)+12)/40 + ((n:ℝ)-8)/8)*S := by
            linarith only [he,b,mul_le_mul_of_nonneg_right an hs,hs]
          linarith only [mul_le_mul_of_nonneg_right v (sq_nonneg (n:ℝ)),
            mul_le_mul_of_nonneg_right u hs,mul_nonneg nn hs]
    · rw [if_neg small] at he b
      rw [Nat.cast_sub (by omega : 6 ≤ n),Nat.cast_ofNat] at b
      have v : t*(-m)-M ≤ (((n:ℝ)+2)/40 + ((n:ℝ)-6)/8)*S := by
        linarith only [he,b]
      linarith only [mul_le_mul_of_nonneg_right v (sq_nonneg (n:ℝ)),
        mul_le_mul_of_nonneg_right u hs,mul_nonneg nn hs]
  · linarith only [mul_le_mul_of_nonneg_left d nn,
      mul_le_mul_of_nonneg_right u (add_nonneg (sq_nonneg (n:ℝ)) hs)]

set_option maxHeartbeats 850000 in
lemma close {N a b F S X Y : ℝ} (hn : 7 ≤ N) (ha : 0 < a)
    (hf : 0 ≤ F) (hs : 0 ≤ S)
    (g : (b/a*X-Y)*(N^2+S) ≤ 3/20 * (N*(N-1)*(N-2))*S) :
    b * (2*F*X / (3*(N*(N-1)*(N-2)))) ≤
    a * (2*F*Y / (3*(N*(N-1)*(N-2))) + F * (1/5*(S/N^2/(2+2*(S/N^2))))) := by
  have np : 0 < N := by linarith
  have p : 0 < N - 1 := by linarith
  have q : 0 < N - 2 := by linarith
  have sp : 0 < N^2+S := by positivity
  have k : S/N^2/(2+2*(S/N^2)) = S/(2*(N^2+S)) := by
    have j : 0 < 2+2*(S/N^2) := by positivity
    field_simp
  rw [k]
  field_simp at g
  field_simp
  linarith only [mul_le_mul_of_nonneg_left g hf]

set_option maxHeartbeats 1250000 in
theorem main : H1 → H2 → OMA.R_oeis_a085807_R2_H1_R2_H2_R1.H1 := by
  intro h1 h2 n f hn h0 hf hq x y hx hy X Y C q xr xc yr yc
  let S := ∑ d ∈ Ico 1 n, ((f d : ℝ) - d)^2
  let A := fun d : ℕ => ∑ i : Fin n, ∑ j : Fin n,
    if Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) = d then x i * x j else 0
  let k := if n ≤ 19 then (0.545:ℝ) else ((n:ℝ)+2)/40
  let m := -(∑ i, ∑ j, X i j ^ 3)
  let M := ∑ i, ∑ j, Y i j ^ 3
  let t := (∏ i, y i)^2 / (∏ i, x i)^2
  have px : 0 < ∏ i, x i := prod_pos fun i _ => hx i
  have py : 0 < ∏ i, y i := prod_pos fun i _ => hy i
  have ht : 0 < t := div_pos (pow_pos py 2) (pow_pos px 2)
  have hs : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hm,hu,hd⟩ := h1 n hn x hx xr xc
  have he : m*(1-t) ≤ k*S := by
    let B := fun i j => (toeplitzMatrix n f i j : ℝ)
    have hB (i j) : 0 ≤ B i j := by
      simp only [B,toeplitzMatrix,Int.cast_natCast]
      positivity
    have u : (n:ℝ)^2 - n * Real.log t ≤ ∑ d ∈ Ico 1 n, A d * (f d : ℝ) := by
      have fr : ∀ i, ∑ j, y i * y j * B i j = (n:ℝ) := by
        simpa only [Y,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
          nsmul_eq_mul,mul_one,sub_eq_zero] using yr
      have fc : ∀ j, ∑ i, y i * y j * B i j = (n:ℝ) := by
        simpa only [Y,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
          nsmul_eq_mul,mul_one,sub_eq_zero] using yc
      exact (line B hB y x hy hx fr fc).trans_eq (layers x f h0)
    have v : (∑ d ∈ Ico 1 n, A d * (d:ℝ)) = (n:ℝ)^2 := by
      have fr : ∀ i, ∑ j, x i * x j * (toeplitzMatrix n id i j : ℝ) = (n:ℝ) := by
        simpa only [X,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
          nsmul_eq_mul,mul_one,sub_eq_zero] using xr
      exact (layers x id rfl).symm.trans (rows_total _ fr)
    have z : (n:ℝ)*(1-t) ≤
        (∑ d ∈ Ico 1 n, A d * (f d:ℝ)) - ∑ d ∈ Ico 1 n, A d * (d:ℝ) := by
      rw [v]
      linarith only [u,mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ht) np.le]
    have w : m*((n:ℝ)*(1-t)) ≤ k*n*S :=
      (mul_le_mul_of_nonneg_left z hm).trans (slope A m k hd f hf)
    apply le_of_mul_le_mul_left _ np
    linarith only [w]
  have hl : -M ≤ (n:ℝ)^2/4 := by
    apply lower Y _ yr
    intro i j
    simp only [Y,sub_add_cancel,toeplitzMatrix,Int.cast_natCast]
    exact mul_nonneg (mul_pos (hy i) (hy j)).le (Nat.cast_nonneg _)
  have d : 3*((n:ℝ)-1)*(n-2:ℝ)*S < 5*n*((n:ℝ)^2+S) → -m-M ≤ (↑(if n ≤ 19 then n - 8 else n - 6) : ℝ)/8*S := by
    intro e
    dsimp only [m]
    rw [neg_neg]
    exact h2 n f hn h0 hf hq e x y hx hy xr xc yr yc
  have g := scalar hn S m M t hs ht.le hm hu hl he d
  dsimp only [m] at g
  rw [neg_neg] at g
  exact close (by exact_mod_cast (show 7 ≤ n by omega)) (pow_pos px 2)
    (Nat.cast_nonneg n.factorial) hs g

end OMA.R_oeis_a085807_R2_H1_R2_H2_R1_H1_R1
