import OMAReductions.R_oeis_a074636_R2_H2_R1_H2_R1_H2_R1

/-!
For the peak jump problem in A074636 it suffices to study two narrow
regions on either side of the parabola t = x². Only the first seed
above 100 in each class of eventually coincident trajectories matters.
-/

namespace OMA.R_oeis_a074636_R2_H2_R1_H2_R1_H2_R1_H2_R1

open Filter OMA.S_oeis_a074636
open OMA.R_oeis_a074636_R2_H2_R1_H2_R1 (step)

-- The negative divisor case is essential after a sign change.
private lemma remainder (t x : ℤ) (hx : x ≠ 0) : |t.fmod x| < |x| := by
  have pos (u v : ℤ) (hv : 0 < v) : |u.fmod v| < |v| := by
    rw [abs_of_nonneg (Int.fmod_nonneg_of_pos _ hv),abs_of_pos hv]
    exact Int.fmod_lt_of_pos _ hv
  rcases lt_or_gt_of_ne hx with h|h
  · simpa only [Int.neg_fmod_neg,abs_neg] using pos (-t) (-x) (neg_pos.mpr h)
  · exact pos t x h

/-- At every surviving step the square gap is nonzero and is controlled
by the product of consecutive absolute states. -/
private lemma gap (t x y : ℤ) (hy : y ≠ 0) (e : y = x - t.fdiv x) :
    0 < |x| ∧ 0 < |x^2-t| ∧ |x^2-t| ≤ 2 * |x| * |y| := by
  have hx : x ≠ 0 := by
    intro hz
    exact hy (by rw [e,hz,Int.fdiv_zero,sub_zero])
  have rem := remainder t x hx
  have one : 1 ≤ |y| := abs_pos.mpr hy
  have low : |x| ≤ |x*y| := by
    rw [abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _) one
  have id : x^2-t = x*y - t.fmod x := by
    rw [e,mul_sub,mul_comm x (t.fdiv x),Int.fdiv_mul_self]
    ring
  refine ⟨abs_pos.mpr hx,abs_pos.mpr ?_,?_⟩
  · intro hz
    have same : x*y = t.fmod x := sub_eq_zero.mp (id.symm.trans hz)
    rw [same] at low
    omega
  · rw [id,show 2 * |x| * |y| = |x*y| + |x*y| by rw [abs_mul]; ring]
    exact (abs_sub _ _).trans (add_le_add le_rfl (rem.le.trans low))

private lemma cubic (t x y C : ℤ) (hc : 2 ≤ C) (hy : y ≠ 0)
    (e : y = x - t.fdiv x)
    (below : t < x^2 → x^2 < 2*t → |x|^5 ≤ C*(x^2-t)^3)
    (above : x^2 < t → t < 2*x^2 → |x|^5 ≤ C*(t-x^2)^3) :
    t+1 ≤ (16*C+2) * |y|^3 := by
  obtain ⟨hx,hd,up⟩ := gap t x y hy e
  have one : 1 ≤ |y| := abs_pos.mpr hy
  have yy : |y|^2 ≤ |y|^3 := pow_le_pow_right₀ one (by decide)
  have bound : x^2 ≤ 8*C * |y|^3 := by
    by_cases far : x^2 ≤ 2 * |x^2-t|
    · have small : |x| ≤ 4 * |y| := by
        apply le_of_mul_le_mul_left _ hx
        nlinarith only [sq_abs x,far,up]
      have h := pow_le_pow_left₀ (abs_nonneg _) small 2
      rw [sq_abs] at h
      nlinarith only [h,yy,mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ |y|^3)]
    · have near : |x|^5 ≤ C * |x^2-t|^3 := by
        rcases lt_trichotomy t (x^2) with h|h|h
        · rw [abs_of_pos (sub_pos.mpr h)] at far ⊢
          exact below h (by linarith)
        · rw [h,sub_self,abs_zero] at hd
          omega
        · rw [abs_of_neg (sub_neg.mpr h),neg_sub] at far ⊢
          exact above h (by linarith)
      apply le_of_mul_le_mul_left _ (pow_pos hx 3)
      calc
        |x|^3 * x^2 = |x|^5 := by rw [← sq_abs x]; ring
        _ ≤ C*(2 * |x| * |y|)^3 :=
          near.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le up 3) (by omega))
        _ = _ := by ring
  have low := (neg_le_abs (x^2-t)).trans up
  nlinarith only [low,bound,yy,sq_nonneg (|x| - |y|),sq_abs x,one_le_pow₀ one (n := 3)]

private lemma coincide (n m s : ℕ) (hs : 1 ≤ s) (h : b n s = b m s) :
    ∀ t : ℕ, s ≤ t → b n t = b m t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact h
  | succ k hk ih => rw [step n k (by omega),step m k (by omega),ih]

private lemma peak (x t r K : ℤ) (ht : 0 ≤ t) (hr : 1 ≤ r)
    (hk : 0 ≤ K) (size : t ≤ 2*r^6) (state : x ≠ 0 → t ≤ K * |x|^3) :
    |t.fdiv x| ≤ (K+3)*r^4 := by
  by_cases hx : x = 0
  · rw [hx,Int.fdiv_zero,abs_zero]
    positivity
  have cmp : t ≤ (K+2)*r^4 * |x| := by
    rcases le_total |x| (r^2) with small|big
    · calc
        t ≤ K * |x|^3 := state hx
        _ = K * |x|^2 * |x| := by ring
        _ ≤ (K+2)*(r^2)^2 * |x| := by gcongr; omega
        _ = _ := by ring
    · calc
        t ≤ 2*r^6 := size
        _ = 2*r^4*r^2 := by ring
        _ ≤ (K+2)*r^4 * |x| := by gcongr; omega
  apply le_of_mul_le_mul_right _ (abs_pos.mpr hx)
  rw [← abs_mul,Int.fdiv_mul_self]
  have h := abs_sub t (t.fmod x)
  rw [abs_of_nonneg ht] at h
  nlinarith only [h,cmp,remainder t x hx,
    le_mul_of_one_le_left (abs_nonneg x) (one_le_pow₀ hr (n := 4))]

/-- Approach to the square from below, restricted to trajectories which
do not meet any earlier seed above 100 at the same time. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n →
    (∀ m : ℕ, 100 < m → m < n → ∀ t : ℕ, 1 ≤ t → b n t ≠ b m t) →
    ∃ C : ℕ, ∀ t : ℕ, 1 ≤ t →
    let x := b n t
    (t : ℤ) < x^2 → x^2 < 2*t → |x|^5 ≤ (C : ℤ) * (x^2-t)^3

/-- Approach from above on the same class of trajectories. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n →
    (∀ m : ℕ, 100 < m → m < n → ∀ t : ℕ, 1 ≤ t → b n t ≠ b m t) →
    ∃ C : ℕ, ∀ t : ℕ, 1 ≤ t →
    let x := b n t
    x^2 < (t : ℤ) → (t : ℤ) < 2*x^2 → |x|^5 ≤ (C : ℤ) * (t-x^2)^3

theorem main : H1 → H2 → OMA.R_oeis_a074636_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro below above
  -- Inherit the older seed's bound on the common tail. The meeting
  -- time itself bounds the cost of the finite prefix.
  have states (n : ℕ) (hn : 100 < n) :
      ∃ K : ℕ, ∀ t : ℕ, 1 ≤ t → b n t ≠ 0 → (t : ℤ) ≤ K * |b n t|^3 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases fresh : ∀ m : ℕ, 100 < m → m < n → ∀ t : ℕ, 1 ≤ t → b n t ≠ b m t
      · obtain ⟨D,hD⟩ := below n hn fresh
        obtain ⟨E,hE⟩ := above n hn fresh
        let C := D+E+2
        refine ⟨16*C+2,?_⟩
        intro t ht hy
        cases t with
        | zero => omega
        | succ k =>
          by_cases hk : k = 0
          · subst k
            have one : 1 ≤ |b n (0+1)| := abs_pos.mpr hy
            exact one_le_mul_of_one_le_of_one_le (by push_cast; omega) (one_le_pow₀ one)
          push_cast
          refine cubic k (b n k) _ C (by unfold C; omega) hy (step n k (by omega)) ?_ ?_
          · intro lo hi
            exact (hD k (by omega) lo hi).trans (mul_le_mul_of_nonneg_right
              (by unfold C; omega) (pow_nonneg (sub_pos.mpr lo).le _))
          · intro lo hi
            exact (hE k (by omega) lo hi).trans (mul_le_mul_of_nonneg_right
              (by unfold C; omega) (pow_nonneg (sub_pos.mpr lo).le _))
      · push Not at fresh
        obtain ⟨m,hm,lt,s,hs,eq⟩ := fresh
        obtain ⟨K,hK⟩ := ih m lt hm
        refine ⟨K+s,?_⟩
        intro t ht hy
        rcases le_or_gt s t with ge|small
        · rw [coincide n m s hs eq t ge] at hy ⊢
          exact (hK t ht hy).trans (mul_le_mul_of_nonneg_right (by omega) (by positivity))
        · have one : 1 ≤ |b n t| := abs_pos.mpr hy
          exact le_trans (by omega : (t : ℤ) ≤ ↑(K+s : ℕ))
            (le_mul_of_one_le_right (by positivity) (one_le_pow₀ one))
  intro n hn
  obtain ⟨K,hK⟩ := states n hn
  refine ⟨K+3,?_⟩
  filter_upwards [eventually_ge_atTop n] with r hr
  intro i hi'
  have ht : 1 ≤ n+i := by omega
  have eq : b n (n+i+1) - b n (n+i) = -Int.fdiv (↑(n+i : ℕ)) (b n (n+i)) := by
    rw [step n (n+i) ht]
    ring
  rw [eq,abs_neg,Nat.cast_add (m := K),Nat.cast_ofNat]
  refine peak _ _ _ _ (by positivity) (by omega) (by positivity) ?_ (hK (n+i) ht)
  have size : n+i ≤ 2*r^6 := by
    have := Nat.le_self_pow (by decide : 6 ≠ 0) r
    omega
  exact_mod_cast size

end OMA.R_oeis_a074636_R2_H2_R1_H2_R1_H2_R1_H2_R1
