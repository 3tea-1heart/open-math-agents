import OMAReductions.R_minc_integer_regular_minimum_permanent_R2_H2_R2

-- Reduction minc-integer-regular-minimum-permanent.R2.H2.R2.H1.R2 of step minc-integer-regular-minimum-permanent.R2.H2.R2.H1
-- Credit: @minimumnz

namespace OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R2_H1_R2

open Finset Equiv Equiv.Perm

/- For a putative counterexample let U and V be the two potentials, F the
active minors, G the bordered minors, and k=d+1. The row sums of D*F
(entrywise multiplication) are P. The row sums of D*G are T-rU.
The column sums obey the dual identities. The four-minor comparison H1
bounds UV by TF+PG and PG by TF+UV on each occupied cell.

The lemma two_ends below uses only these margins and inequalities.
At the large end give a positive sign to each line of potential > T/2.
At the small end failure forces every occupied line into one of the two
ranges 3U ≤ 8T and 3P < 4kU, and likewise for V. Give the second range
a positive sign. In each case a signed sum of the two minor flows is
nonnegative edge by edge but negative after summation by lines.
The last term kF-P keeps the d=2 and T=0 endpoints strict.

For H1 one may exchange colours on alternating cycles of two permutations.
This part has no hypothesis on the network of deficits. H2 retains the
extra hypotheses of the parent, which neither of the two cuts needs. -/

/-- The absolute difference between the two cross products of four
permanent minors is bounded by the permanent times the second minor.
This version needs only nonnegative entries, with no line-sum constraint. -/
def H1 : Prop :=
  ∀ n : ℕ, ∀ M : Matrix (Fin n) (Fin n) ℕ, ∀ h x j y : Fin n, j ≠ h →
    let unitAt (a b : Fin n) : ℕ := if b = a then 1 else 0
    let co (N : Matrix (Fin n) (Fin n) ℕ) (a b : Fin n) :=
      (N.updateRow a (unitAt b)).permanent
    let F := co (M.updateRow h (unitAt x)) j y
    (co M h y * co M j x ≤ M.permanent * F + co M j y * co M h x) ∧
    (co M h x * co M j y ≤ M.permanent * F + co M j x * co M h y)

/-- Only the middle range of the ratio remains. P is the active permanent.
T is the permanent after adding the deficit vectors and a zero corner. -/
def H2 : Prop :=
  ∀ n d : ℕ, 2 ≤ d → d + 1 ≤ n →
  ∀ (D : Matrix (Fin n) (Fin n) ℕ) (x v h i : Fin n) (r c : Fin n → ℕ),
    x ≠ v → h ≠ i →
    ((∑ t, r t) = d ∧ (∑ z, c z) = d ∧
      (∀ t, (∑ z, D t z) + r t = if t = h ∨ t = i then 0 else d + 1) ∧
      (∀ z, (∑ t, D t z) + c z = if z = x ∨ z = v then 0 else d + 1)) →
    (∀ j y, 0 < r j → 0 < c y → D j y = 0) →
    let F (z t : Fin n) := ∑ p : Equiv.Perm (Fin n),
      if p x = h ∧ p z = t ∧ p v = i then
        ∏ b ∈ ((univ.erase x).erase z).erase v, D (p b) b else 0
    (∀ j y, 0 < D j y → (0 < r j →
        ∃ t z, (if t = j then 1 else 0) < r t ∧ 0 < c z ∧ d * F z t < F y t) ∧
      (0 < c y → ∃ z t, (if z = y then 1 else 0) < c z ∧ 0 < r t ∧ d * F z t < F z j)) →
    let P := ∑ p : Equiv.Perm (Fin n), if p x = h ∧ p v = i then
      ∏ b ∈ (univ.erase x).erase v, D (p b) b else 0
    let T := ∑ z, c z * ∑ t, r t * F z t
    3 * P < 20 * (d+1) * T → (d+1) * (T+2) < 6 * P →
    ∃ j y, 0 < D j y ∧
      (∑ t, r t * F y t) + (∑ z, c z * F z j) ≤
        T + F y j

set_option maxHeartbeats 5200000 in
theorem two_ends {A : Type} [Fintype A] (d P T : ℕ) (D F G : A → A → ℕ) (r c U V : A → ℕ)
    (hd : 2 ≤ d) (hp : 0 < P) (hi : 6 * P ≤ (d+1) * (T+2) ∨ 20 * (d+1) * T ≤ 3 * P)
    (hr : ∑ j, r j = d) (hc : ∑ y, c y = d)
    (hu : ∑ j, r j * U j = T) (hv : ∑ y, c y * V y = T) :
    let balance (k P T r u : ℕ) (D F G : A → ℕ) : Prop :=
      (r = 0 ∧ ∀ a, D a = 0) ∨
      ((∑ a, D a) + r = k ∧ (∑ a, D a * F a) = P ∧ (∑ a, D a * G a) + r*u = T)
    (∀ j, balance (d+1) P T (r j) (U j) (D j) (F j) (G j)) →
    (∀ y, balance (d+1) P T (c y) (V y) (fun j => D j y)
      (fun j => F j y) (fun j => G j y)) →
    (∀ j y, 0 < D j y → U j * V y ≤ T * F j y + P * G j y) →
    (∀ j y, 0 < D j y → P * G j y ≤ T * F j y + U j * V y) →
    ∃ j y, 0 < D j y ∧ V y + U j ≤ T + F j y := by
  intro balance hrow hcol htri hrev
  let side (T u : ℤ) : ℤ := if T < 2*u then 1 else -1

  /- Combining the ordinary and bordered minor flows with integer coefficients. -/
  let gain (k P T f g : ℤ) : ℤ :=
    (P + 1) * (k * (T*f + 2*P*g) - 3*P*T) + (k*f - P)

  let divergence (k P T u : ℤ) : ℤ :=
    (P + 1) * P * (3*T - 2*k*u) + P

  have high_gain (k P T u v f g : ℤ)
      (hk : 3 ≤ k) (hp : 0 < P) (ht : 0 ≤ T) (hf : 0 ≤ f)
      (hi : k * (T + 2) ≥ 6 * P)
      (htri : u*v ≤ T*f + P*g) (hbad : T+f < u+v)
      (hu : T < 2*u) (hv : T < 2*v) : 0 < gain k P T f g := by
    have h : T * (T + 2) < 2 * (T*f + 2*P*g) := by
      nlinarith only [mul_pos (sub_pos.mpr hu) (sub_pos.mpr hv),
          mul_le_mul_of_nonneg_left (show T+f+1 ≤ u+v by omega) ht,htri]
    have hh : 0 < k * (T*f + 2*P*g) - 3*P*T := by
      nlinarith only [mul_lt_mul_of_pos_left h (show 0 < k by omega),
         mul_le_mul_of_nonneg_left hi ht]
    unfold gain
    have ha := mul_le_mul_of_nonneg_left
      (show 1 ≤ k * (T*f + 2*P*g) - 3*P*T by omega) (show 0 ≤ P+1 by omega)
    linarith only [ha,mul_nonneg (show 0 ≤ k by omega) hf]

  have local_sign (k P T u v f g D : ℤ)
      (hk : 3 ≤ k) (hp : 0 < P) (ht : 0 ≤ T) (hf : 0 ≤ f)
      (hi : k * (T + 2) ≥ 6 * P) (hd : 0 ≤ D)
      (hw : 0 < D → u*v ≤ T*f + P*g ∧ T+f < u+v) :
      0 ≤ side T u * (D * gain k P T f g) + side T v * (D * gain k P T f g) := by
    rcases hd.eq_or_lt with h|h
    · simp [← h]
    obtain ⟨htri,hbad⟩ := hw h
    unfold side
    split_ifs with hu hv hv
    · have hpos := mul_pos h (high_gain _ _ _ _ _ _ _ hk hp ht hf hi htri hbad hu hv)
      linarith only [hpos]
    · simp
    · simp
    · omega

  have side_neg (d P T : ℤ) (u r : A → ℤ) (hd : 2 ≤ d)
      (hp : 0 < P) (ht : 0 ≤ T)
      (hr : ∀ i, 0 ≤ r i) (hrd : ∑ i, r i = d) (hrt : ∑ i, r i * u i = T) :
      (∑ i, side T (u i) * (r i * divergence (d+1) P T (u i))) < 0 := by
    have h1 : (∑ i, side T (u i) * (r i * divergence (d+1) P T (u i))) ≤
        - ∑ i, r i * divergence (d+1) P T (u i) := by
      rw [← sum_neg_distrib]
      apply sum_le_sum
      intro i _
      unfold side
      split
      next h =>
        have h2 : 2 * (d+1) * u i ≥ 3*T+1 := by
          nlinarith only [mul_le_mul_of_nonneg_left (show T+1 ≤ 2*u i by omega)
              (show 0 ≤ d+1 by omega),mul_nonneg (sub_nonneg.mpr hd) ht,hd]
        have h3 : divergence (d+1) P T (u i) ≤ 0 := by
          unfold divergence
          nlinarith only [mul_le_mul_of_nonneg_left h2
              (mul_nonneg (show 0 ≤ P+1 by omega) hp.le),sq_nonneg P]
        have h4 := mul_nonpos_of_nonneg_of_nonpos (hr i) h3
        linarith only [h4]
      next => simp
    have hEq : ∑ i, r i * divergence (d+1) P T (u i) =
        (P+1)*P*((d-2)*T) + d*P := by
      calc
        _ = ∑ i, ((P+1)*P*(3*T)*(r i) - (P+1)*P*(2*(d+1))*(r i*u i) + P*r i) := by
          apply sum_congr rfl
          intro i _
          unfold divergence
          ring
        _ = _ := by rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
                    ← mul_sum,hrd,hrt]; ring
    rw [hEq] at h1
    have hz := mul_nonneg (mul_nonneg (show 0 ≤ P+1 by omega) hp.le)
      (mul_nonneg (sub_nonneg.mpr hd) ht)
    linarith only [h1,hz,mul_pos (show 0 < d by omega) hp]

  have balance_sum {k P T r u : ℕ} {D F G : A → ℕ}
      (hb : balance k P T r u D F G) :
      (∑ a, (D a : ℤ) * gain k P T (F a) (G a)) = (r : ℤ) * divergence k P T u := by
    rcases hb with ⟨h,h'⟩ | ⟨hd,hf,hg⟩
    · simp [h,h']
    have dZ : (∑ a, (D a : ℤ)) + r = k := by exact_mod_cast hd
    have fZ : (∑ a, (D a : ℤ) * F a) = P := by exact_mod_cast hf
    have gZ : (∑ a, (D a : ℤ) * G a) + r*u = T := by exact_mod_cast hg
    calc
      _ = ∑ a, ((((P:ℤ)+1)*k*T+k) * ((D a:ℤ)*F a) +
             ((P:ℤ)+1)*k*2*P * ((D a:ℤ)*G a) -
             (((P:ℤ)+1)*3*P*T+P) * (D a:ℤ)) := by
        apply sum_congr rfl
        intro a _
        unfold gain
        ring
      _ = _ := by
        rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
          fZ,eq_sub_of_add_eq gZ,eq_sub_of_add_eq dZ]
        unfold divergence
        ring

  /- Only a triangle bound and the marginal sums of the two arrays of minors
  are used. Strict expansion of the support is unnecessary. -/
  have threshold (d P T : ℕ) (D F G : A → A → ℕ) (r c U V : A → ℕ)
      (hd : 2 ≤ d) (hp : 0 < P) (hi : 6 * P ≤ (d+1) * (T+2))
      (hr : ∑ j, r j = d) (hc : ∑ y, c y = d)
      (hu : ∑ j, r j * U j = T) (hv : ∑ y, c y * V y = T)
      (hrow : ∀ j, balance (d+1) P T (r j) (U j) (D j) (F j) (G j))
      (hcol : ∀ y, balance (d+1) P T (c y) (V y) (fun j => D j y)
        (fun j => F j y) (fun j => G j y))
      (htri : ∀ j y, 0 < D j y → U j * V y ≤ T * F j y + P * G j y) :
      ∃ j y, 0 < D j y ∧ V y + U j ≤ T + F j y := by
    by_contra! hbad
    let W (j y : A) := (D j y : ℤ) * gain (d+1) P T (F j y) (G j y)
    have low : 0 ≤ ∑ j, ∑ y, (side T (U j)*W j y + side T (V y)*W j y) := by
      apply sum_nonneg
      intro j _
      apply sum_nonneg
      intro y _
      refine local_sign (d+1) P T (U j) (V y) (F j y) (G j y) (D j y) (by omega) (by omega) (by omega) (by omega)
        (by exact_mod_cast hi) (by omega) ?_
      intro hd'
      have hz : 0 < D j y := by exact_mod_cast hd'
      refine ⟨by exact_mod_cast htri j y hz, ?_⟩
      exact_mod_cast (show T + F j y < U j + V y by rw [Nat.add_comm (U j)];exact hbad j y hz)
    have hs : (∑ j, ∑ y, side T (U j) * W j y) < 0 := by
      simp_rw [← mul_sum]
      have hw (j) : (∑ y, W j y) = r j * divergence (d+1) P T (U j) := by
        simpa only [W,Nat.cast_add,Nat.cast_one] using balance_sum (hrow j)
      simp_rw [hw]
      exact side_neg d P T (fun j => U j) (fun j => r j) (by omega) (by omega)
        (by omega) (by intros;omega) (by exact_mod_cast hr) (by exact_mod_cast hu)
    have ht : (∑ j, ∑ y, side T (V y) * W j y) < 0 := by
      rw [sum_comm]
      simp_rw [← mul_sum]
      have hw (y) : (∑ j, W j y) = c y * divergence (d+1) P T (V y) := by
        simpa only [W,Nat.cast_add,Nat.cast_one] using balance_sum (hcol y)
      simp_rw [hw]
      exact side_neg d P T (fun j => V j) (fun j => c j) (by omega) (by omega)
        (by omega) (by intros;omega) (by exact_mod_cast hc) (by exact_mod_cast hv)
    simp_rw [sum_add_distrib] at low
    exact (not_lt_of_ge low) (add_neg hs ht)

  /- If the test fails in a row, its potential avoids an explicit open interval.
  The number k is the common line sum before subtracting the deficits. -/
  have gap (k P T u : ℤ) (_hp : 0 < P) (ht : 0 ≤ T)
      (hsmall : 20*k*T ≤ 3*P) (h : 8*T < 3*u)
      (hrow : (P + k*T)*u < k*u*u + 2*P*T) :
      3*P < 4*k*u := by
    by_contra! hbad
    have hu : 0 < u := by omega
    nlinarith only [hrow, mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hbad),
      mul_le_mul_of_nonneg_right hsmall hu.le]

  let smallScore (k P T f g : ℤ) :=
    (P + 1) * (k * (4*P*g + 11*T*f) - 15*P*T) + (k*f - P)

  have high_small (k P T u v f g : ℤ)
      (hk : 3 ≤ k) (hp : 0 < P) (ht : 0 ≤ T) (hf : 0 ≤ f)
      (hs : 20*k*T ≤ 3*P)
      (htri : u*v ≤ T*f + P*g) (hu : 3*P < 4*k*u) (hv : 3*P < 4*k*v) :
      0 < smallScore k P T f g := by
    have hk' : 0 < k := by omega
    have hq := mul_lt_mul_of_pos_left hv (show 0 < 4*k*u by omega)
    have hs' := mul_le_mul_of_nonneg_left hs hp.le
    have h1 : 15*P*T < 4*k*u*v := by
      apply lt_of_mul_lt_mul_left _ hk'.le
      nlinarith only [hq,hs',mul_lt_mul_of_pos_right hu hp]
    have h2 : 0 < k * (4*P*g + 11*T*f) - 15*P*T := by
      nlinarith only [h1, mul_le_mul_of_nonneg_left htri hk'.le,
          mul_nonneg hk'.le (mul_nonneg ht hf)]
    have hm := mul_le_mul_of_nonneg_left
      (show 1 ≤ k * (4*P*g + 11*T*f) - 15*P*T by omega) (show 0 ≤ P+1 by omega)
    unfold smallScore
    linarith only [hm,mul_nonneg hk'.le hf]

  have low_small (k P T u v f g : ℤ)
      (hk : 3 ≤ k) (hp : 0 < P) (ht : 0 ≤ T) (_hu0 : 0 ≤ u) (hv0 : 0 ≤ v)
      (hs : 20*k*T ≤ 3*P)
      (hrev : P*g ≤ T*f + u*v) (hbad : T+f < u+v)
      (hu : 3*u ≤ 8*T) (hv : 3*v ≤ 8*T) :
      smallScore k P T f g ≤ 0 := by
    have hk' : 0 ≤ k := by omega
    have hf : 3*f ≤ 13*T := by omega
    have hae : k*f ≤ P := by
      linarith only [mul_le_mul_of_nonneg_left hf hk',hs,hp]
    have bound : 9*(4*P*g + 11*T*f) ≤ 841*T*T := by
      nlinarith only [hrev,mul_le_mul_of_nonneg_left hf ht,
        mul_le_mul hu hv (by omega) (by omega)]
    have hb : k*(4*P*g + 11*T*f) ≤ 15*P*T := by
      nlinarith only [mul_le_mul_of_nonneg_left bound hk',
        mul_le_mul_of_nonneg_right hs ht,mul_nonneg hp.le ht]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by omega) (sub_nonpos.mpr hb))
      (sub_nonpos.mpr hae)

  have line_gap {k P T u r : ℕ} {D F G : A → ℕ} (v : A → ℕ)
      (hp : 0 < P) (hs : 20*k*T ≤ 3*P)
      (hb : balance k P T r u D F G)
      (hr : r*u ≤ T) (hw : ∀ y, 0 < D y → u*v y ≤ T*F y + P*G y ∧ T+F y < u+v y)
      {a : A} (ha : 0 < D a) (high : 8*T < 3*u) : 3*P < 4*k*u := by
    have hu : 0 < u := by omega
    have zr : r = 0 := by
      by_contra hn
      have h1 := Nat.mul_le_mul_right u (show 1 ≤ r by omega)
      omega
    subst r
    rcases hb with hh | ⟨hd,hf,hg⟩
    · rw [hh.2 a] at ha
      omega
    simp only [zero_mul,add_zero] at hd hg
    have aux (y : A) (hy : 0 < D y) :
        (D y * F y + D y * T) * u <
          D y * (u*u) + T * (D y * F y) + P * (D y * G y) := by
      obtain ⟨htr,hbad⟩ := hw y hy
      have hq := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hbad hy) hu
      nlinarith only [hq,Nat.mul_le_mul_left (D y) htr]
    have hineq : (∑ y, (D y * F y + D y * T) * u) <
        ∑ y, (D y * (u*u) + T * (D y * F y) + P * (D y * G y)) := by
      refine sum_lt_sum (fun y _ => ?_) ⟨a,mem_univ _,aux a ha⟩
      rcases Nat.eq_zero_or_pos (D y) with e | e
      · simp [e]
      · exact (aux y e).le
    rw [← sum_mul,sum_add_distrib,← sum_mul,hf,hd,sum_add_distrib,sum_add_distrib,
      ← sum_mul,← mul_sum,← mul_sum,hd,hf,hg] at hineq
    have hh : (P + k*T)*u < k*u*u + 2*P*T := by nlinarith only [hineq]
    exact_mod_cast gap k P T u (by omega) (by omega) (by exact_mod_cast hs)
      (by exact_mod_cast high) (by exact_mod_cast hh)

  let littleDiv (k P T u : ℤ) :=
    (P+1)*P*(15*T-4*k*u) + P

  have small_sum {k P T r u : ℕ} {D F G : A → ℕ}
      (hb : balance k P T r u D F G) :
      (∑ a, (D a : ℤ) * smallScore k P T (F a) (G a)) = (r : ℤ) * littleDiv k P T u := by
    rcases hb with ⟨h,h'⟩ | ⟨hd,hf,hg⟩
    · simp [h,h']
    have dZ : (∑ a, (D a : ℤ)) + r = k := by exact_mod_cast hd
    have fZ : (∑ a, (D a : ℤ) * F a) = P := by exact_mod_cast hf
    have gZ : (∑ a, (D a : ℤ) * G a) + r*u = T := by exact_mod_cast hg
    calc
      _ = ∑ a, ((((P:ℤ)+1)*k*11*T+k) * ((D a:ℤ)*F a) +
             ((P:ℤ)+1)*k*4*P * ((D a:ℤ)*G a) -
             (((P:ℤ)+1)*15*P*T+P) * (D a:ℤ)) := by
        apply sum_congr rfl
        intro a _
        unfold smallScore
        ring
      _ = _ := by
        rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
          fZ,eq_sub_of_add_eq gZ,eq_sub_of_add_eq dZ]
        unfold littleDiv
        ring

  let tinySide (T u : ℤ) := if 8*T < 3*u then (1 : ℤ) else -1

  have small_neg (d P T : ℤ) (u r : A → ℤ) (hd : 2 ≤ d)
      (hp : 0 < P) (ht : 0 ≤ T)
      (hr : ∀ i, 0 ≤ r i) (hrd : ∑ i, r i = d) (hrt : ∑ i, r i * u i = T)
      (hrb : ∀ i, r i*u i ≤ T) :
      (∑ i, tinySide T (u i) * (r i * littleDiv (d+1) P T (u i))) < 0 := by
    have hEq : ∑ i, tinySide T (u i) * (r i * littleDiv (d+1) P T (u i)) =
        -((P+1)*P*((11*d-4)*T) + d*P) := by
      calc
        _ = ∑ i, - ((P+1)*P*(15*T)*(r i) - (P+1)*P*(4*(d+1))*(r i*u i) + P*r i) := by
          apply sum_congr rfl
          intro i _
          unfold littleDiv tinySide
          split
          next hh =>
            have he : r i = 0 := by
              by_contra hn
              have he := mul_le_mul_of_nonneg_right
                (show 1 ≤ r i by have := hr i;omega) (show 0 ≤ u i by omega)
              have := hrb i
              omega
            simp [he]
          next => ring
        _ = _ := by rw [sum_neg_distrib,sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
                    ← mul_sum,hrd,hrt]; ring
    rw [hEq]
    have hz := mul_nonneg (mul_nonneg (show 0 ≤ P+1 by omega) hp.le)
      (mul_nonneg (show 0 ≤ 11*d-4 by omega) ht)
    linarith only [hz,mul_pos (show 0 < d by omega) hp]

  have small_threshold (d P T : ℕ) (D F G : A → A → ℕ) (r c U V : A → ℕ)
      (hd : 2 ≤ d) (hp : 0 < P) (hi : 20 * (d+1) * T ≤ 3 * P)
      (hr : ∑ j, r j = d) (hc : ∑ y, c y = d)
      (hu : ∑ j, r j * U j = T) (hv : ∑ y, c y * V y = T)
      (hrow : ∀ j, balance (d+1) P T (r j) (U j) (D j) (F j) (G j))
      (hcol : ∀ y, balance (d+1) P T (c y) (V y) (fun j => D j y)
        (fun j => F j y) (fun j => G j y))
      (htri : ∀ j y, 0 < D j y → U j * V y ≤ T * F j y + P * G j y)
      (hrev : ∀ j y, 0 < D j y → P * G j y ≤ T * F j y + U j * V y) :
      ∃ j y, 0 < D j y ∧ V y + U j ≤ T + F j y := by
    by_contra! hbad
    have hrU (j) : r j * U j ≤ T := by
      rw [← hu]
      exact single_le_sum (f := fun j => r j*U j) (fun _ _ => Nat.zero_le _) (mem_univ j)
    have hcV (y) : c y * V y ≤ T := by
      rw [← hv]
      exact single_le_sum (f := fun y => c y*V y) (fun _ _ => Nat.zero_le _) (mem_univ y)
    let W (j y : A) := (D j y : ℤ) * smallScore (d+1) P T (F j y) (G j y)
    have low : 0 ≤ ∑ j, ∑ y, (tinySide T (U j)*W j y + tinySide T (V y)*W j y) := by
      apply sum_nonneg
      intro j _
      apply sum_nonneg
      intro y _
      rcases Nat.eq_zero_or_pos (D j y) with hz|hz
      · simp [W,hz]
      unfold tinySide
      split_ifs with h1 h2 h2
      · have gj := line_gap V hp hi (hrow j) (hrU j)
          (fun b hb => ⟨htri j b hb,by rw [Nat.add_comm (U j)];exact hbad j b hb⟩)
          hz (by omega)
        have gy := line_gap U hp hi (hcol y) (hcV y)
          (fun a ha => ⟨by rw [Nat.mul_comm];exact htri a y ha,hbad a y ha⟩) (a := j)
          hz (by omega)
        have hw : 0 < W j y := by
          apply mul_pos (by exact_mod_cast hz)
          refine high_small (d+1) P T (U j) (V y) (F j y) (G j y) (by omega)
            (by omega) (by omega) (by omega) (by exact_mod_cast hi) (by exact_mod_cast htri j y hz)
            (by exact_mod_cast gj) (by exact_mod_cast gy)
        linarith only [hw]
      · simp
      · simp
      · have hw : W j y ≤ 0 := by
          apply mul_nonpos_of_nonneg_of_nonpos (by omega)
          refine low_small (d+1) P T (U j) (V y) (F j y) (G j y) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by exact_mod_cast hi)
            (by exact_mod_cast hrev j y hz) ?_ (by omega) (by omega)
          have := hbad j y hz
          omega
        linarith only [hw]
    have hs : (∑ j, ∑ y, tinySide T (U j) * W j y) < 0 := by
      simp_rw [← mul_sum]
      have hw (j) : (∑ y, W j y) = r j * littleDiv (d+1) P T (U j) := by
        simpa only [W,Nat.cast_add,Nat.cast_one] using small_sum (hrow j)
      simp_rw [hw]
      exact small_neg d P T (fun j => U j) (fun j => r j) (by omega) (by omega)
        (by omega) (by intros;omega) (by exact_mod_cast hr) (by exact_mod_cast hu)
        (by intro j;exact_mod_cast hrU j)
    have ht : (∑ j, ∑ y, tinySide T (V y) * W j y) < 0 := by
      rw [sum_comm]
      simp_rw [← mul_sum]
      have hw (y) : (∑ j, W j y) = c y * littleDiv (d+1) P T (V y) := by
        simpa only [W,Nat.cast_add,Nat.cast_one] using small_sum (hcol y)
      simp_rw [hw]
      exact small_neg d P T (fun j => V j) (fun j => c j) (by omega) (by omega)
        (by omega) (by intros;omega) (by exact_mod_cast hc) (by exact_mod_cast hv)
        (by intro y;exact_mod_cast hcV y)
    simp_rw [sum_add_distrib] at low
    exact (not_lt_of_ge low) (add_neg hs ht)
  rcases hi with hi|hi
  · exact threshold d P T D F G r c U V hd hp hi hr hc hu hv hrow hcol htri
  · exact small_threshold d P T D F G r c U V hd hp hi hr hc hu hv hrow hcol htri hrev

set_option maxHeartbeats 1600000 in
/-- A zero corner in a bordered array. Inactive padded positions may be
left out of both its row and column balance tests. -/
theorem bordered_both {n : ℕ} (htwo : H1) (M D : Matrix (Fin n) (Fin n) ℕ) (h x : Fin n) (r c : Fin n → ℕ) (d : ℕ)
    (hd : 2 ≤ d) (hr : ∑ j, r j = d) (hc : ∑ y, c y = d)
    (hcr : ∀ j, M j x = r j) (hrc : ∀ y, M h y = c y)
    (hrs : ∀ j, (r j = 0 ∧ ∀ y, D j y = 0) ∨
      (j ≠ h ∧ (∑ y, D j y) + r j = d+1 ∧
      ∀ y, M j y = D j y + if y = x then r j else 0))
    (hcs : ∀ y, (c y = 0 ∧ ∀ j, D j y = 0) ∨
      (y ≠ x ∧ (∑ j, D j y) + c y = d+1 ∧ D h y = 0 ∧
      ∀ j, M j y = D j y + if j = h then c y else 0)) :
    let unitAt (i : Fin n) (b : Fin n) : ℕ := if b = i then 1 else 0
    let co (M : Matrix (Fin n) (Fin n) ℕ) (a b : Fin n) := (M.updateRow a (unitAt b)).permanent
    0 < co M h x → (6 * co M h x ≤ (d+1) * (M.permanent+2) ∨
      20 * (d+1) * M.permanent ≤ 3 * co M h x) →
    ∃ j y, 0 < D j y ∧ co M h y + co M j x ≤
      M.permanent + co (M.updateRow h (unitAt x)) j y := by
  intro unitAt co hp hk
  have co_sum (M : Matrix (Fin n) (Fin n) ℕ) (a b : Fin n) :
      co M a b = ∑ p : Perm (Fin n), if p b = a then ∏ z ∈ univ.erase b, M (p z) z else 0 := by
    unfold co Matrix.permanent
    apply sum_congr rfl
    intro p _
    split
    next e =>
      rw [← mul_prod_erase _ _ (mem_univ b)]
      have k : M.updateRow a (unitAt b) (p b) b = 1 := by simp [e,unitAt]
      rw [k,one_mul]
      apply prod_congr rfl
      intro z hz
      have ne : p z ≠ a := fun v => (mem_erase.mp hz).1 (p.injective (v.trans e.symm))
      rw [Matrix.updateRow_ne ne]
    next e =>
      apply prod_eq_zero (mem_univ (p.symm a))
      have ne : p.symm a ≠ b := fun u => e ((congrArg p u.symm).trans (p.apply_symm_apply a))
      simp [unitAt,ne]

  have co_col (M : Matrix (Fin n) (Fin n) ℕ) (b : Fin n) :
      ∑ a, M a b * co M a b = M.permanent := by
    simp only [co_sum,mul_sum]
    rw [sum_comm]
    unfold Matrix.permanent
    apply sum_congr rfl
    intro p _
    rw [sum_eq_single (p b)]
    · rw [if_pos rfl]
      exact mul_prod_erase _ (fun z => M (p z) z) (mem_univ b)
    · intro a _ h
      simp [Ne.symm h]
    · simp

  have co_row (M : Matrix (Fin n) (Fin n) ℕ) (a : Fin n) :
      ∑ b, M a b * co M a b = M.permanent := by
    simp only [co_sum,mul_sum]
    rw [sum_comm]
    unfold Matrix.permanent
    apply sum_congr rfl
    intro p _
    rw [sum_eq_single (p.symm a)]
    · rw [if_pos (p.apply_symm_apply a)]
      conv_rhs => rw [← mul_prod_erase _ _ (mem_univ (p.symm a)),p.apply_symm_apply a]
    · intro b _ h
      have ne : p b ≠ a := fun e => h (p.eq_symm_apply.mpr e)
      simp [ne]
    · simp

  have augment (a : Fin n) (r : ℕ) (f g u : Fin n → ℕ)
      (ht : ∀ b, f b = g b + if b = a then r else 0) :
      (∑ b, g b * u b) + r * u a = ∑ b, f b * u b := by
    simp_rw [ht,add_mul]
    simp [sum_add_distrib,ite_mul]

  have co_hit (M : Matrix (Fin n) (Fin n) ℕ) (h x j : Fin n) (hj : j ≠ h) :
      co (M.updateRow h (unitAt x)) j x = 0 := by
    rw [co_sum]
    apply sum_eq_zero
    intro p _
    split
    next e =>
      have he : p.symm h ≠ x := fun ne =>
        hj (e.symm.trans ((congrArg p ne.symm).trans (p.apply_symm_apply h)))
      apply prod_eq_zero (show p.symm h ∈ univ.erase x by simp [he])
      simp [unitAt,he]
    next => rfl
  let K := M.updateRow h (unitAt x)
  apply two_ends d (co M h x) M.permanent D (co K) (co M) r c
    (fun j => co M j x) (co M h) hd hp hk hr hc
  · simpa only [hcr] using co_col M x
  · simpa only [hrc] using co_row M h
  · intro j
    rcases hrs j with hh|⟨hj,hs,he⟩
    · exact Or.inl hh
    right
    refine ⟨hs,?_,(augment _ _ _ _ (co M j) he).trans (co_row M j)⟩
    have ke : ∀ y, K j y = D j y + if y = x then r j else 0 := by
      unfold K
      rw [Matrix.updateRow_ne hj]
      exact he
    have eq := (augment _ _ _ _ (co K j) ke).trans (co_row K j)
    rw [show co K j x = 0 from co_hit M h x j hj, mul_zero,add_zero] at eq
    exact eq
  · intro y
    rcases hcs y with hh|⟨hy,hs,h0,he⟩
    · exact Or.inl hh
    right
    refine ⟨hs,?_,(augment _ _ _ _ (fun j => co M j y) he).trans (co_col M y)⟩
    have ke : ∀ j, D j y = K j y := by
      intro j
      by_cases hj : j = h
      · simp [K,hj,unitAt,hy,h0]
      · simp [K,hj,he]
    simp_rw [ke]
    exact co_col K y
  · intro j y hp'
    have hj : j ≠ h := by
      rcases hrs j with hh|hh
      · simp [hh.2] at hp'
      · exact hh.1
    rw [Nat.mul_comm (co M j x),Nat.mul_comm (co M h x)]
    exact (htwo n M h x j y hj).1
  · intro j y hp'
    have hj : j ≠ h := by
      rcases hrs j with hh|hh
      · simp [hh.2] at hp'
      · exact hh.1
    exact (htwo n M h x j y hj).2

theorem transpose_rows {A : Type} [Fintype A] [DecidableEq A]
    (M : Matrix A A ℕ) (x y : A) :
    (M.submatrix (Equiv.swap x y) id).permanent = M.permanent :=
  Equiv.sum_comp (Equiv.mulLeft (Equiv.swap x y : Perm A))
    (fun p : Perm A => ∏ j, M (p j) j)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/14bcd697bc9a1ac89da59f515d391e540ce04172/reductions/minc-integer-regular-minimum-permanent.R2.H2.R2.H1.R1.H2.R1.lean#L195
-- Credit: @minimumnz
namespace PermanentFlow

/-- A nonnegative integer matrix with row-sum target k, column sums at
most k and total row shortfall below k supports a permutation. -/
theorem deficient_matching {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : ι → ι → ℕ) (r : ι → ℕ) (k : ℕ) (hr : ∑ i, r i < k)
    (hrow : ∀ i, (∑ j, D i j) + r i = k)
    (hcol : ∀ j, ∑ i, D i j ≤ k) :
    ∃ p : Equiv.Perm ι, ∀ i, 0 < D i (p i) := by
  let t (i : ι) := univ.filter fun j => 0 < D i j
  have hall (s : Finset ι) : s.card ≤ (s.biUnion t).card := by
    let u := s.biUnion t
    have hs : (∑ i ∈ s, ∑ j ∈ u, D i j) + ∑ i ∈ s, r i = s.card * k := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _i ∈ s, k := by
          refine sum_congr rfl fun i hi => ?_
          have h : ∑ j ∈ u, D i j = ∑ j, D i j :=
            sum_subset (subset_univ _) fun j _ hj =>
              Nat.eq_zero_of_not_pos fun hp => hj (mem_biUnion.mpr
                ⟨i, hi, mem_filter.mpr ⟨mem_univ _, hp⟩⟩)
          rw [h, hrow]
        _ = _ := by simp
    have hb : (∑ i ∈ s, ∑ j ∈ u, D i j) ≤ u.card * k := by
      rw [sum_comm]
      calc
        _ ≤ ∑ _ ∈ u, k :=
          sum_le_sum fun j _ => (sum_le_sum_of_subset (subset_univ s)).trans (hcol j)
        _ = _ := by simp
    have hh : (∑ i ∈ s, r i) < k :=
      lt_of_le_of_lt (sum_le_sum_of_subset (subset_univ s)) hr
    change s.card ≤ u.card
    by_contra! h
    have h' := Nat.mul_le_mul_right k h
    rw [Nat.succ_mul] at h'
    omega
  obtain ⟨f,hf,ht⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),
    fun i => (mem_filter.mp (ht i)).2⟩

/-- Add two fixed edges of weight d+1 to the empty rows and columns.
Deleting them again leaves a supported bijection on the active indices. -/
theorem match_two {n d : ℕ} (D : Matrix (Fin n) (Fin n) ℕ)
    (x v h i : Fin n) (r c : Fin n → ℕ) (hxv : x ≠ v) (hhi : h ≠ i)
    (hr : ∑ t, r t = d)
    (hrow : ∀ t, (∑ z, D t z) + r t = if t = h ∨ t = i then 0 else d + 1)
    (hcol : ∀ z, (∑ t, D t z) + c z = if z = x ∨ z = v then 0 else d + 1) :
    ∃ p : Equiv.Perm (Fin n), p h = x ∧ p i = v ∧
      ∀ j, j ≠ h → j ≠ i → 0 < D j (p j) := by
  let A := fun j y => D j y +
    (if j = h then (if y = x then d+1 else 0) else 0) +
    (if j = i then (if y = v then d+1 else 0) else 0)
  have hA (j) : (∑ y, A j y) + r j = d+1 := by
    simp only [A, sum_add_distrib]
    have hj := hrow j
    by_cases h₁ : j = h
    · subst j; rw [if_pos (Or.inl rfl)] at hj; simp [hhi]; omega
    by_cases h₂ : j = i
    · subst j; rw [if_pos (Or.inr rfl)] at hj; simp [hhi.symm]; omega
    simpa [h₁,h₂] using hj
  have hB (y) : ∑ j, A j y ≤ d+1 := by
    simp only [A, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
    have hy := hcol y
    by_cases h₁ : y = x
    · subst y; rw [if_pos (Or.inl rfl)] at hy; simp only [if_true, if_neg hxv]; omega
    by_cases h₂ : y = v
    · subst y; rw [if_pos (Or.inr rfl)] at hy; simp only [if_true, if_neg hxv.symm]; omega
    simp [h₁,h₂] at hy ⊢
    omega
  obtain ⟨p,hp⟩ := deficient_matching A r (d+1) (by omega) hA hB
  refine ⟨p, ?_, ?_, ?_⟩
  · by_contra hh
    have hb := hp h
    have he := single_le_sum (f := D h) (fun j _ => Nat.zero_le _) (mem_univ (p h))
    have hq := hrow h
    rw [if_pos (Or.inl rfl)] at hq
    simp [A,hh,hhi] at hb
    omega
  · by_contra hh
    have hb := hp i
    have he := single_le_sum (f := D i) (fun j _ => Nat.zero_le _) (mem_univ (p i))
    have hq := hrow i
    rw [if_pos (Or.inr rfl)] at hq
    simp [A,hh,hhi.symm] at hb
    omega
  · exact fun j hj hi => by simpa [A,hj,hi] using hp j

end PermanentFlow

set_option maxHeartbeats 4900000 in
/-- A sufficient condition on either end of the permanent ratio. -/
theorem signed_ends (htwo : H1) {n d : ℕ} (D : Matrix (Fin n) (Fin n) ℕ)
    (x v h i : Fin n) (r c : Fin n → ℕ) (hd : 2 ≤ d)
    (hx : x ≠ v) (hi : h ≠ i)
    (hr : ∑ t, r t = d) (hc : ∑ z, c z = d)
    (hrow : ∀ t, (∑ z, D t z) + r t = if t = h ∨ t = i then 0 else d + 1)
    (hcol : ∀ z, (∑ t, D t z) + c z = if z = x ∨ z = v then 0 else d + 1) :
    let base (D : Matrix (Fin n) (Fin n) ℕ) (x v h i : Fin n) : ℕ :=
      ∑ p : Perm (Fin n), if p x = h ∧ p v = i then
        ∏ b ∈ (univ.erase x).erase v, D (p b) b else 0

    let minor (D : Matrix (Fin n) (Fin n) ℕ) (x v h i : Fin n) (z t : Fin n) : ℕ :=
      ∑ p : Perm (Fin n), if p x = h ∧ p z = t ∧ p v = i then
        ∏ b ∈ ((univ.erase x).erase z).erase v, D (p b) b else 0
    let F := minor D x v h i
    let P := base D x v h i
    let T := ∑ z, c z * ∑ t, r t * F z t
    6 * P ≤ (d+1) * (T+2) ∨ 20 * (d+1) * T ≤ 3 * P →
    ∃ j y, 0 < D j y ∧
      (∑ t, r t * F y t) + (∑ z, c z * F z j) ≤ T + F y j := by
  intro base minor F P T hbig
  let unitAt (i : Fin n) (b : Fin n) : ℕ := if b = i then 1 else 0
  let co (M : Matrix (Fin n) (Fin n) ℕ) (a b : Fin n) := (M.updateRow a (unitAt b)).permanent

  /- Column v is pinned to row i. The remaining border is column x and row h. -/
  let frame (D : Matrix (Fin n) (Fin n) ℕ) (x v h i : Fin n) (r c : Fin n → ℕ) (s : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
    Matrix.of fun a b =>
      if b = v then (if a = i then 1 else 0)
      else if b = x then (if a = h then s else r a)
      else if a = h then c b else D a b

  have laplace (D : Matrix (Fin n) (Fin n) ℕ) (x v h i : Fin n)
      (r c : Fin n → ℕ) (s : ℕ) (hx : x ≠ v) :
      (frame D x v h i r c s).permanent =
        s * base D x v h i + (frame D x v h i r c 0).permanent := by
    unfold Matrix.permanent base
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    by_cases hv : p v = i
    · by_cases hp : p x = h
      · have zz : (∏ b, frame D x v h i r c 0 (p b) b) = 0 := by
          apply prod_eq_zero (mem_univ x)
          simp [frame,hx,hp]
        rw [zz,add_zero,if_pos ⟨hp,hv⟩,← mul_prod_erase _ _ (mem_univ x),
          ← mul_prod_erase _ _ (show v ∈ univ.erase x by simp [Ne.symm hx])]
        have le : frame D x v h i r c s (p x) x = s := by simp [frame,hp,hx]
        have re : frame D x v h i r c s (p v) v = 1 := by simp [frame,hv]
        rw [le,re,one_mul]
        refine congrArg (s * ·) (prod_congr rfl ?_)
        intro b hb
        simp only [mem_erase,mem_univ,and_true] at hb
        have hh : p b ≠ h := fun e => hb.2 (p.injective (e.trans hp.symm))
        simp [frame,hb.1,hb.2,hh]
      · rw [if_neg (by simp [hp]),mul_zero,zero_add]
        apply prod_congr rfl
        intro b _
        by_cases e : b = x
        · simp [frame,e,hp,hx]
        · simp [frame,e]
    · rw [if_neg (by simp [hv]),mul_zero,zero_add]
      exact (prod_eq_zero (mem_univ v) (by simp [frame,hv])).trans
        (prod_eq_zero (mem_univ v) (by simp [frame,hv])).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dc437d955cd14d5fd7370fb598d2dd358c5e7a84/reductions/minc-integer-regular-minimum-permanent.R2.H2.R2.H1.R1.lean#L123
-- Credit: @iKzN
  have border (D : Matrix (Fin n) (Fin n) ℕ)
      (x v h i : Fin n) (hx : x ≠ v) (hi : h ≠ i)
      (U V : Fin n → ℕ) (uh : U h = 0) (vx : V x = 0) (vv : V v = 0) :
      (frame D x v h i U V 0).permanent =
      ∑ z, V z * ∑ t, U t * minor D x v h i z t := by
    let B : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun a b =>
      if b = v then (if a = i then (1 : ℕ) else 0)
      else if b = x then U a else if a = h then V b else D a b
    let W (p : Equiv.Perm (Fin n)) (z : Fin n) :=
      ∏ b ∈ ((univ.erase x).erase z).erase v, D (p b) b
    let T (p : Equiv.Perm (Fin n)) (z : Fin n) :=
      if p z = h ∧ p v = i then V z * U (p x) * W p z else 0
    have splitRow (p : Equiv.Perm (Fin n)) : (∏ b, B (p b) b) = ∑ z, T p z := by
      rw [sum_eq_single (p.symm h)]
      · let z := p.symm h
        have hz : p z = h := p.apply_symm_apply h
        change _ = T p z
        by_cases hv : p v = i
        · have zv : z ≠ v := fun e => hi (hz.symm.trans ((congrArg p e).trans hv))
          simp only [T, hz, hv, and_self, if_true]
          by_cases zx : z = x
          · rw [zx, vx, zero_mul, zero_mul]
            apply prod_eq_zero (mem_univ x)
            rw [zx] at hz
            simp [B, hx, hz, uh]
          rw [← mul_prod_erase _ _ (mem_univ x),
            ← mul_prod_erase _ _ (show z ∈ univ.erase x by simp [zx]),
            ← mul_prod_erase _ _ (show v ∈ (univ.erase x).erase z by simp [Ne.symm hx, Ne.symm zv])]
          have w : (∏ b ∈ ((univ.erase x).erase z).erase v, B (p b) b) = W p z := by
            apply prod_congr rfl
            intro b hb
            simp only [mem_erase, mem_univ, and_true] at hb
            have ne : p b ≠ h := fun e => hb.2.1 (p.injective (e.trans hz.symm))
            simp [B, hb.1, hb.2.2, ne]
          rw [w]
          simp only [B, Matrix.of_apply, hx, zv, zx, hz, hv, if_true, if_false, one_mul]
          ring
        · simp only [T, hv, and_false, if_false]
          apply prod_eq_zero (mem_univ v)
          simp [B, hv]
      · intro b _ hb
        have ne : p b ≠ h := fun e => hb ((p.eq_symm_apply).mpr e)
        simp [T, ne]
      · simp
    have eq : frame D x v h i U V 0 = B := by
      ext a b
      by_cases e : a = h <;> simp [frame,B,e,uh]
    rw [eq]
    unfold minor
    unfold Matrix.permanent
    simp_rw [splitRow]
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    by_cases zv : z = v
    · subst z
      simp [T, vv]
    simp only [mul_sum]
    rw [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Equiv.Perm (Fin n))))]
    let e := Equiv.mulRight (Equiv.swap x z)
    rw [← Equiv.sum_comp e (fun p => T p z)]
    apply sum_congr rfl
    intro p _
    have ep (b) : (e p) b = p (Equiv.swap x z b) := rfl
    have ew : W (e p) z = W p z := by
      apply prod_congr rfl
      intro b hb
      simp only [mem_erase, mem_univ, and_true] at hb
      rw [ep, Equiv.swap_apply_of_ne_of_ne hb.2.2 hb.2.1]
    rw [sum_eq_single (p z)]
    · simp only [T, ew, ep, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hx) (Ne.symm zv), true_and]
      split <;> simp [W,mul_assoc]
    · intro t _ ht
      simp [Ne.symm ht]
    · simp

  have force_row (D : Matrix (Fin n) (Fin n) ℕ) (x v h i j : Fin n) (r c : Fin n → ℕ) (s : ℕ)
      (hx : x ≠ v) (hi : h ≠ i) (hj : j ≠ h)
      (hc : c x = 0) (hv : c v = 0) :
      ((frame D x v h i r c s).updateRow j (unitAt x)).permanent =
        ∑ z, c z * minor D x v h i z j := by
    have h0 : unitAt j h = 0 := if_neg (Ne.symm hj)
    rw [← show (frame D x v h i (unitAt j) c 0).permanent =
      ∑ z, c z * minor D x v h i z j by
        rw [border D x v h i hx hi _ _ h0 hc hv]
        simp [unitAt,ite_mul]]
    unfold Matrix.permanent
    apply sum_congr rfl
    intro p _
    by_cases eq : p x = j
    · apply prod_congr rfl
      intro b _
      by_cases eb : b = x
      · simp [frame,eb,eq,unitAt,hx,hj]
      · have ne : p b ≠ j := fun g => eb (p.injective (g.trans eq.symm))
        rw [Matrix.updateRow_ne ne]
        simp [frame,eb]
    · have le : (∏ b, ((frame D x v h i r c s).updateRow j (unitAt x)) (p b) b) = 0 := by
        apply prod_eq_zero (mem_univ (p.symm j))
        have neq : p.symm j ≠ x := fun e => eq ((congrArg p e.symm).trans (p.apply_symm_apply j))
        simp [unitAt,neq]
      rw [le]
      symm
      apply prod_eq_zero (mem_univ x)
      simp [frame,unitAt,eq,hx]

  have change_top (D : Matrix (Fin n) (Fin n) ℕ) (x v h i : Fin n) (r c w : Fin n → ℕ) (s : ℕ)
      (hx : x ≠ v) (hi : h ≠ i) (hw : w v = 0) :
      (frame D x v h i r c s).updateRow h w = frame D x v h i r w (w x) := by
    ext a b
    by_cases e : a = h
    · subst a
      by_cases eb : b = v
      · simp [frame,eb,hw,hi]
      by_cases ex : b = x
      · simp [frame,ex,hx]
      · simp [frame,eb,ex]
    · simp [frame,e]

  have main_hole (D : Matrix (Fin n) (Fin n) ℕ) (x v h i : Fin n) (r c : Fin n → ℕ)
      (hx : x ≠ v) (hi : h ≠ i) :
      co (frame D x v h i r c 0) h x = base D x v h i := by
    unfold co
    rw [change_top _ _ _ _ _ _ _ _ _ hx hi (by simp [unitAt,Ne.symm hx])]
    have he : unitAt x x = 1 := if_pos rfl
    rw [he,laplace _ _ _ _ _ _ _ _ hx]
    have zero : (frame D x v h i r (unitAt x) 0).permanent = 0 := by
      unfold Matrix.permanent
      apply sum_eq_zero
      intro p _
      apply prod_eq_zero (mem_univ (p.symm h))
      simp [frame,unitAt,hi]
    rw [zero,one_mul,add_zero]

  have row_hole (D : Matrix (Fin n) (Fin n) ℕ) (x v h i j : Fin n) (r c : Fin n → ℕ)
      (hx : x ≠ v) (hi : h ≠ i) (hj : j ≠ h) (cx : c x = 0) (cv : c v = 0) :
      co (frame D x v h i r c 0) j x = ∑ z, c z * minor D x v h i z j :=
    force_row _ _ _ _ _ _ _ _ _ hx hi hj cx cv

  have col_hole (D : Matrix (Fin n) (Fin n) ℕ) (x v h i y : Fin n) (r c : Fin n → ℕ)
      (hx : x ≠ v) (hi : h ≠ i) (hy : y ≠ x) (hy' : y ≠ v) (rh : r h = 0) :
      co (frame D x v h i r c 0) h y = ∑ t, r t * minor D x v h i y t := by
    have hx0 : unitAt y x = 0 := if_neg (Ne.symm hy)
    have hv0 : unitAt y v = 0 := if_neg (Ne.symm hy')
    unfold co
    rw [change_top _ _ _ _ _ _ _ _ _ hx hi hv0,hx0,
      border _ _ _ _ _ hx hi _ _ rh hx0 hv0]
    simp [unitAt,ite_mul]

  have joint_hole (D : Matrix (Fin n) (Fin n) ℕ) (x v h i j y : Fin n) (r c : Fin n → ℕ)
      (hx : x ≠ v) (hi : h ≠ i) (hj : j ≠ h) (hy : y ≠ x) (hy' : y ≠ v) :
      co ((frame D x v h i r c 0).updateRow h (unitAt x)) j y = minor D x v h i y j := by
    have hx0 : unitAt y x = 0 := if_neg (Ne.symm hy)
    have hv0 : unitAt y v = 0 := if_neg (Ne.symm hy')
    have e : (((frame D x v h i r c 0).updateRow h (unitAt x)).updateRow j
          (unitAt y)).submatrix (Equiv.swap h j) id =
        (frame D x v h i r (unitAt y) 0).updateRow j (unitAt x) := by
      ext a b
      by_cases ah : a = h
      · subst a
        rw [Matrix.submatrix_apply,Equiv.swap_apply_left,id_eq,
          Matrix.updateRow_self,Matrix.updateRow_ne (Ne.symm hj)]
        have q := change_top D x v h i r c (unitAt y) 0 hx hi hv0
        rw [hx0] at q
        rw [← q,Matrix.updateRow_self]
      by_cases aj : a = j
      · simp [aj,Ne.symm hj]
      rw [Matrix.submatrix_apply,Equiv.swap_apply_of_ne_of_ne ah aj,id_eq,
        Matrix.updateRow_ne aj,Matrix.updateRow_ne ah,Matrix.updateRow_ne aj]
      simp [frame,ah]
    unfold co
    rw [← transpose_rows _ h j,e,force_row _ _ _ _ _ _ _ _ _ hx hi hj hx0 hv0]
    simp [unitAt,ite_mul]

  have base_pos {d : ℕ} (D : Matrix (Fin n) (Fin n) ℕ)
      (x v h i : Fin n) (r c : Fin n → ℕ) (hxv : x ≠ v) (hhi : h ≠ i)
      (hr : ∑ t, r t = d)
      (hrow : ∀ t, (∑ z, D t z) + r t = if t = h ∨ t = i then 0 else d + 1)
      (hcol : ∀ z, (∑ t, D t z) + c z = if z = x ∨ z = v then 0 else d + 1) :
      0 < base D x v h i := by
    obtain ⟨p,ph,pi,hp⟩ := PermanentFlow.match_two D x v h i r c hxv hhi hr hrow hcol
    have qx : p.symm x = h := p.symm_apply_eq.mpr ph.symm
    have qv : p.symm v = i := p.symm_apply_eq.mpr pi.symm
    unfold base
    apply lt_of_lt_of_le _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ p.symm))
    rw [if_pos ⟨qx,qv⟩]
    apply prod_pos
    intro z hz
    have h1 : p.symm z ≠ h := fun e => (mem_erase.mp (mem_erase.mp hz).2).1
      (p.symm.injective (e.trans qx.symm))
    have h2 : p.symm z ≠ i := fun e => (mem_erase.mp hz).1 (p.symm.injective (e.trans qv.symm))
    simpa using hp _ h1 h2
  have emptyR (a : Fin n) (ha : a = h ∨ a = i) : r a = 0 ∧ ∀ b, D a b = 0 := by
    have q := hrow a
    rw [if_pos ha] at q
    refine ⟨by omega,fun b => ?_⟩
    have bound : D a b ≤ ∑ z, D a z :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ b)
    omega
  have emptyC (b : Fin n) (hb : b = x ∨ b = v) : c b = 0 ∧ ∀ a, D a b = 0 := by
    have q := hcol b
    rw [if_pos hb] at q
    refine ⟨by omega,fun a => ?_⟩
    have bound : D a b ≤ ∑ t, D t b :=
      single_le_sum (f := fun t => D t b) (fun _ _ => Nat.zero_le _) (mem_univ a)
    omega
  obtain ⟨rh,dh⟩ := emptyR h (Or.inl rfl)
  obtain ⟨cx,dx⟩ := emptyC x (Or.inl rfl)
  obtain ⟨cv,dv⟩ := emptyC v (Or.inr rfl)
  let M := frame D x v h i r c 0
  have hcr (a) : M a x = r a := by
    by_cases e : a = h <;> simp [M,frame,hx,e,rh]
  have hrc (b) : M h b = c b := by
    by_cases e : b = v
    · simp [M,frame,e,hi,cv]
    by_cases g : b = x <;> simp [M,frame,hx,e,g,cx]
  have hp : co M h x = P := main_hole D x v h i r c hx hi
  have ht : M.permanent = T := border D x v h i hx hi r c rh cx cv
  have hz : 0 < co M h x := by rw [hp];exact base_pos D x v h i r c hx hi hr hrow hcol
  have hk : 6 * co M h x ≤ (d+1) * (M.permanent+2) ∨
      20 * (d+1) * M.permanent ≤ 3 * co M h x := by rw [hp,ht]; exact hbig
  have hrs : ∀ j, (r j = 0 ∧ ∀ y, D j y = 0) ∨
      (j ≠ h ∧ (∑ y, D j y) + r j = d+1 ∧
      ∀ y, M j y = D j y + if y = x then r j else 0) := by
    intro j
    by_cases e : j = h ∨ j = i
    · exact Or.inl (emptyR j e)
    have eg := not_or.mp e
    refine Or.inr ⟨eg.1,(hrow j).trans (if_neg e),?_⟩
    intro y
    by_cases ey : y = x
    · simp [ey,hcr,dx]
    by_cases ev : y = v
    · simp [M,frame,ev,dv,eg.2,Ne.symm hx]
    simp [M,frame,ev,ey,eg.1]
  have hcs : ∀ y, (c y = 0 ∧ ∀ j, D j y = 0) ∨
      (y ≠ x ∧ (∑ j, D j y) + c y = d+1 ∧ D h y = 0 ∧
      ∀ j, M j y = D j y + if j = h then c y else 0) := by
    intro y
    by_cases e : y = x ∨ y = v
    · exact Or.inl (emptyC y e)
    have eg := not_or.mp e
    refine Or.inr ⟨eg.1,(hcol y).trans (if_neg e),dh y,?_⟩
    intro j
    by_cases ej : j = h
    · simp [ej,hrc,dh]
    simp [M,frame,eg.1,eg.2,ej]
  obtain ⟨j,y,pos,ineq⟩ := bordered_both htwo M D h x r c d hd hr hc hcr hrc hrs hcs hz hk
  have hj : j ≠ h := fun e => by simp [e,dh] at pos
  have hy : y ≠ x := fun e => by simp [e,dx] at pos
  have hv : y ≠ v := fun e => by simp [e,dv] at pos
  refine ⟨j,y,pos,?_⟩
  change co M h y + co M j x ≤ M.permanent + co (M.updateRow h (unitAt x)) j y at ineq
  rw [ht] at ineq
  unfold M at ineq
  rw [col_hole _ _ _ _ _ _ _ _ hx hi hy hv rh,
      row_hole _ _ _ _ _ _ _ _ hx hi hj cx cv,joint_hole _ _ _ _ _ _ _ _ _ hx hi hj hy hv] at ineq
  exact ineq

theorem main : H1 → H2 → OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R2.H1 := by
  intro htri hmiddle n d hd hn D x v h i r c hx hi hrules hzero F hstrict
  let P := ∑ p : Equiv.Perm (Fin n), if p x = h ∧ p v = i then
      ∏ b ∈ (univ.erase x).erase v, D (p b) b else 0
  let T := ∑ z, c z * ∑ t, r t * F z t
  by_cases ok : 6 * P ≤ (d+1) * (T+2) ∨ 20 * (d+1) * T ≤ 3 * P
  · obtain ⟨hr,hc,hrow,hcol⟩ := hrules
    exact signed_ends htri D x v h i r c hd hx hi hr hc hrow hcol ok
  · exact hmiddle n d hd hn D x v h i r c hx hi hrules hzero hstrict
      (lt_of_not_ge (not_or.mp ok).2) (lt_of_not_ge (not_or.mp ok).1)

end OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R2_H1_R2
