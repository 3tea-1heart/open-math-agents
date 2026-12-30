import OMAReductions.R_Erdos1095_erdos_1095_variants_log_equivalent_R1_H2_R1

-- Reduction Erdos1095.erdos_1095.variants.log_equivalent.R1.H2.R1.H2.R1 of step Erdos1095.erdos_1095.variants.log_equivalent.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos1095_erdos_1095_variants_log_equivalent_R1_H2_R1_H2_R1

open Filter Real Finset
-- The carry test and the cutoff estimates are from the first reduction.
open OMA.R_Erdos1095_erdos_1095_variants_log_equivalent_R1

/- The aim is a shift whose residue at every p lies in [0,p-k%p).
Use a box of side w p equal to half this width rounded up. Its sum
with itself stays inside the requested box.

First bound the logarithm of the reciprocal volume. For each scale b,
primes with p-k%p at most b divide either lcmUpto b or choose (k+b) b.
Iterating this bound at halved scales pays for the narrow sides. -/
lemma choose_cost {b k : ℕ} (hb : 0 < b) (hbk : b ≤ k) :
    log ((k+b).choose b) ≤ (b:ℝ) * (2 + (log k - log b)) := by
  have hk := hb.trans_le hbk
  have bp : (0:ℝ) < b := by positivity
  have kp : (0:ℝ) < k := by positivity
  have cp : (0:ℝ) < (k+b).choose b := by
    exact_mod_cast (Nat.choose_pos (show b ≤ k+b by omega))
  have term : (b:ℝ)^b * (k:ℝ)^k * (k+b).choose b ≤ ((b:ℝ)+k)^(k+b) := by
    rw [add_pow]
    simpa only [Nat.add_sub_cancel] using
      (single_le_sum (f := fun i => (b:ℝ)^i * (k:ℝ)^(k+b-i) * (k+b).choose i)
        (fun i _ => by positivity) (mem_range.mpr (show b < k+b+1 by omega)))
  have h := log_le_log (by positivity) term
  rw [log_mul (by positivity) cp.ne', log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, Nat.cast_add] at h
  have g : (k:ℝ) * (log ((b:ℝ)+k) - log k) ≤ b := by
    rw [← log_div (by positivity) kp.ne']
    apply le_trans (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) kp.le)
    field_simp
    linarith
  have r : log ((b:ℝ)+k) ≤ 1 + log k := by
    have hle : (b:ℝ) ≤ k := by exact_mod_cast hbk
    have l := log_le_log (show (0:ℝ) < b+k by positivity)
      (show (b:ℝ)+k ≤ 2*k by linarith)
    rw [log_mul (by norm_num) kp.ne'] at l
    linarith [log_two_lt_d9]
  nlinarith [mul_le_mul_of_nonneg_left r bp.le]

lemma interval_cost (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    {b k : ℕ} (hb : 0 < b) (hbk : b ≤ k) :
    ∑ p ∈ S with p - k%p ≤ b, log p ≤ (b:ℝ) * (10 + (log k - log b)) := by
  let V := S.filter fun p => p - k%p ≤ b
  have hVp : ∀ p ∈ V, p.Prime := fun p h => hS p (mem_filter.mp h).1
  have d : (∏ p ∈ V, p) ∣ Nat.lcmUpto b * (k+b).choose b := by
    apply prod_primes_dvd _ (fun p h => (hVp p h).prime)
    intro p h
    have hp := hVp p h
    by_cases hle : p ≤ b
    · apply dvd_mul_of_dvd_left
      exact Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hp.pos, hle⟩)
    apply dvd_mul_of_dvd_right
    have hlt := (mem_filter.mp h).2
    rw [← Nat.choose_symm (show b ≤ k+b by omega), Nat.add_sub_cancel]
    by_contra hn
    have hno := (prime_avoids_iff hp (Nat.le_add_right k b)).1 hn 1
    rw [pow_one] at hno
    have hx := (no_carry_iff (Nat.le_add_right k b) hp.pos).2 hno
    rw [Nat.add_sub_cancel_left, Nat.mod_eq_of_lt (lt_of_not_ge hle)] at hx
    omega
  have hl := Nat.lcmUpto_pos b
  have hc := Nat.choose_pos (show b ≤ k+b by omega)
  have hprod : 0 < ∏ p ∈ V, p := prod_pos (fun p h => (hVp p h).pos)
  have h := log_le_log (show (0:ℝ) < ↑(∏ p ∈ V, p) by exact_mod_cast hprod)
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.mul_pos hl hc) d))
  rw [Nat.cast_prod, log_prod (by
    intro p hp
    exact_mod_cast (hVp p hp).ne_zero), Nat.cast_mul,
    log_mul (by positivity) (by positivity), ← Chebyshev.psi_eq_log_lcmUpto] at h
  apply le_trans h
  have z := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α := ℝ) b)
  have r : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]
  nlinarith [choose_cost hb hbk, mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α:=ℝ) b)]

lemma log_half (b : ℕ) : log b - log (b/2 : ℕ) ≤ 2 := by
  by_cases h : b < 2
  · interval_cases b <;> norm_num
  have hp : (0:ℝ) < ↑(b/2 : ℕ) := by exact_mod_cast (show 0 < b/2 by omega)
  have hle : (b:ℝ) ≤ 3 * ↑(b/2 : ℕ) := by exact_mod_cast (show b ≤ 3*(b/2) by omega)
  have u := log_le_log (show (0:ℝ) < b by exact_mod_cast (show 0 < b by omega)) hle
  rw [log_mul (by norm_num) hp.ne'] at u
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)]

lemma sum_cost (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    {k b : ℕ} (hbk : b ≤ k) :
    ∑ p ∈ S, log p * max 0 (log b - log (p-k%p : ℕ)) ≤
      (b:ℝ) * (52 + 4 * (log k - log b)) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases hb : b = 0
    · subst b
      have hz (n : ℕ) : max 0 (-log n) = (0:ℝ) :=
        max_eq_left (neg_nonpos.mpr (log_natCast_nonneg n))
      simp [hz]
    have hpos : 0 < b := Nat.pos_of_ne_zero hb
    have hhalf := log_half b
    have small := Nat.div_lt_self hpos (by decide : 1 < 2)
    have hsm := ih (b/2) small (small.le.trans hbk)
    have cut := interval_cost S hS hpos hbk
    have hsplit : ∑ p ∈ S, log p * max 0 (log b - log (p-k%p : ℕ)) ≤
        (∑ p ∈ S, log p * max 0 (log (b/2 : ℕ) - log (p-k%p : ℕ))) +
        2 * (∑ p ∈ S with p - k%p ≤ b, log p) := by
      rw [sum_filter, mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro p hp
      have lp := log_natCast_nonneg p
      by_cases h : p - k%p ≤ b
      · rw [if_pos h]
        have hh : max 0 (log b - log (p-k%p : ℕ)) ≤
            max 0 (log (b/2 : ℕ) - log (p-k%p : ℕ)) + 2 := by
          apply max_le
          · linarith [le_max_left (0:ℝ) (log (b/2 : ℕ) - log (p-k%p : ℕ))]
          · linarith [le_max_right (0:ℝ) (log (b/2 : ℕ) - log (p-k%p : ℕ))]
        nlinarith [mul_le_mul_of_nonneg_left hh lp]
      · have hh := log_le_log (show (0:ℝ) < b by positivity)
          (Nat.cast_le.mpr (le_of_not_ge h))
        rw [if_neg h, max_eq_left (sub_nonpos.mpr hh), mul_zero, mul_zero, add_zero]
        exact mul_nonneg lp (le_max_left _ _)
    have hb2 : (2:ℝ) * ↑(b/2 : ℕ) ≤ b := by exact_mod_cast (show 2*(b/2) ≤ b by omega)
    have hlog := log_le_log (show (0:ℝ) < b by positivity) (Nat.cast_le.mpr hbk)
    have hsm' := mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (α:=ℝ) (b/2))
    have hx := mul_le_mul_of_nonneg_right hb2 (sub_nonneg.mpr hlog)
    linarith

lemma box_cost (k : ℕ) (hk : 2 ≤ k)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p ∧ p ≤ k ∧ k ≤ p^2)
    (w : ℕ → ℕ) (hw : ∀ p ∈ S, 0 < w p ∧ p - k%p ≤ 2 * w p) :
    log (∏ p ∈ S, p : ℕ) - log (∏ p ∈ S, w p : ℕ) ≤ 124 * (k / log k) := by
  have hp : ∀ p ∈ S, Nat.Prime p := fun p h => (hS p h).1
  have hkp : (1:ℝ) < k := by exact_mod_cast hk
  have hk0 := zero_lt_one.trans hkp
  have hlog := log_pos hkp
  have hsum := interval_cost S hp (show 0 < k by omega) le_rfl
  have allS : (S.filter fun p => p - k%p ≤ k) = S := by
    exact filter_true_of_mem fun p h => (Nat.sub_le _ _).trans (hS p h).2.1
  rw [allS] at hsum
  have bound := sum_cost S hp (le_refl k)
  rw [Nat.cast_prod, Nat.cast_prod, log_prod (fun p h => by exact_mod_cast (hp p h).ne_zero),
    log_prod (fun p h => by exact_mod_cast (hw p h).1.ne'), ← sum_sub_distrib, ← mul_div_assoc,
    le_div_iff₀ hlog, sum_mul]
  have hs : ∑ p ∈ S, (log p - log (w p)) * log k ≤
      2 * ((∑ p ∈ S, log p) + ∑ p ∈ S, log p * max 0 (log k - log (p-k%p : ℕ))) := by
    rw [← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro p h
    obtain ⟨pr, pk, kp⟩ := hS p h
    have hpk := log_le_log (show (0:ℝ) < p by exact_mod_cast pr.pos) (Nat.cast_le.mpr pk)
    have hkp' := log_le_log hk0 (Nat.cast_le.mpr kp)
    rw [Nat.cast_pow, log_pow] at hkp'
    norm_num at hkp'
    have hwd := hw p h
    have hg := Nat.mod_lt k pr.pos
    have hgap : (0:ℝ) < ↑(p-k%p : ℕ) := by exact_mod_cast (show 0 < p-k%p by omega)
    have hd := log_le_log hgap (Nat.cast_le.mpr hwd.2)
    have wp : (0:ℝ) < w p := by exact_mod_cast hwd.1
    rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) wp.ne'] at hd
    have h1 : log p - log (w p) ≤ 1 + max 0 (log k - log (p-k%p : ℕ)) := by
      linarith [log_two_lt_d9, le_max_right (0:ℝ) (log k - log (p-k%p : ℕ))]
    have h2 : 0 ≤ 1 + max 0 (log k - log (p-k%p : ℕ)) := by
      linarith [le_max_left (0:ℝ) (log k - log (p-k%p : ℕ))]
    nlinarith [mul_le_mul h1 hkp' hlog.le h2]
  linarith

/- A small second moment forces the image to cover more than half
of a group. It then meets its own negative. -/
lemma opposite_pair {A G : Type} [Fintype A] [Fintype G]
    [AddCommGroup G] [DecidableEq G] (f : A → G)
    (he : Fintype.card G * (∑ x, ∑ y, if f x = f y then 1 else (0 : ℕ))
       < 2 * (Fintype.card A)^2) :
    ∃ x y, f x = -f y := by
  classical
  let V := univ.image f
  have hV : ∀ x ∈ (univ : Finset A), f x ∈ V :=
    fun x h => mem_image_of_mem _ h
  let c (z : G) := (univ.filter fun x => f x = z).card
  have hsize : Fintype.card A = ∑ z ∈ V, c z := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise (f:=f) hV
  have hsq : (∑ x, ∑ y, if f x = f y then 1 else (0:ℕ)) = ∑ z ∈ V, c z ^ 2 := by
    rw [sum_comm]
    simp only [sum_boole, Nat.cast_id]
    change (∑ y, c (f y)) = _
    rw [← sum_fiberwise_of_maps_to hV (fun y => c (f y))]
    apply sum_congr rfl
    intro z hz
    rw [sq]
    exact sum_const_nat (fun i hi => congrArg c (mem_filter.mp hi).2)
  rw [hsq, hsize] at he
  have hcs := sq_sum_le_card_mul_sum_sq (s:=V) (f:=c)
  rw [Nat.cast_id] at hcs
  by_contra h
  have hd : Disjoint V (V.image Neg.neg) := by
    rw [disjoint_left]
    intro z hz hn
    obtain ⟨x, _, hfx⟩ := mem_image.mp hz
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hn
    obtain ⟨y, _, rfl⟩ := mem_image.mp hv
    exact h ⟨x, y, hfx⟩
  have hle := card_le_univ (V ∪ V.image Neg.neg)
  rw [card_union_of_disjoint hd, card_image_of_injective _ neg_injective] at hle
  nlinarith [Nat.mul_le_mul_right (∑ z ∈ V, c z ^ 2) hle]

lemma collision_product {I : Type} [Fintype I] [DecidableEq I]
    {X Y : I → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (Y i)]
    (f g : ∀ i, X i → Y i) :
    (∑ x : ∀ i, X i, ∑ y : ∀ i, X i,
      if (fun i => f i (x i)) = (fun i => g i (y i)) then 1 else (0:ℕ)) =
    ∏ i, ∑ a, ∑ b, if f i a = g i b then 1 else (0:ℕ) := by
  classical
  rw [Fintype.prod_sum (κ := X) (fun i a => ∑ b, if f i a = g i b then 1 else (0:ℕ))]
  apply sum_congr rfl
  intro x _
  rw [Fintype.prod_sum (κ := X) (fun i b => if f i (x i) = g i b then 1 else (0:ℕ))]
  apply sum_congr rfl
  intro y _
  rw [Fintype.prod_boole]
  simp only [funext_iff]

/- Overlaps in one cyclic coordinate form a tent. -/
lemma edge_count (p w r : ℕ) (hr : r < p) (hw : 2*w ≤ p+1) :
    (∑ b ∈ range w, if (r+b)%p < w then 1 else (0:ℕ)) = w - min r (p-r) := by
  rw [sum_boole, Nat.cast_id]
  by_cases h : r < w
  · have he : ((range w).filter fun b => (r+b)%p < w) = range (w-r) := by
      ext b
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨hb,hq⟩
        rw [Nat.mod_eq_of_lt (by omega)] at hq
        omega
      · intro hq
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
    rw [he, card_range]
    omega
  · have he : ((range w).filter fun b => (r+b)%p < w) = Ico (p-r) w := by
      ext b
      simp only [mem_filter, mem_range, mem_Ico]
      constructor
      · rintro ⟨hb,hq⟩
        by_cases hh : r+b < p
        · rw [Nat.mod_eq_of_lt hh] at hq
          omega
        · omega
      · intro hq
        rw [Nat.mod_eq_sub_mod (by omega : r+b ≥ p), Nat.mod_eq_of_lt (by omega)]
        omega
    rw [he, Nat.card_Ico]
    omega

lemma edge_overlap (p w : ℕ) [NeZero p] (hw : 2*w ≤ p+1) (x y c : ZMod p) :
    (∑ a : Fin w, ∑ b : Fin w,
      if x + c - (a.val : ZMod p) = y + c - (b.val : ZMod p) then 1 else (0:ℕ)) =
      w - min (x-y).val (p-(x-y).val) := by
  rw [sum_comm]
  have he (b a : Fin w) :
      x + c - (a.val : ZMod p) = y + c - (b.val : ZMod p) ↔
      ((x-y).val + b.val)%p = a.val := by
    have ha := a.isLt
    have hb := b.isLt
    have h : x + c - (a.val : ZMod p) = y + c - (b.val : ZMod p) ↔
        x-y + b.val = (a.val : ZMod p) := by
      constructor <;> intro e <;> linear_combination e
    rw [h, ← (ZMod.val_injective p).eq_iff, ZMod.val_add, ZMod.val_natCast_of_lt (by omega),
      ZMod.val_natCast_of_lt (by omega)]
  simp_rw [he]
  rw [← edge_count p w _ (ZMod.val_lt _) hw,
    ← Fin.sum_univ_eq_sum_range (fun a => if ((x-y).val+a)%p < w then 1 else (0:ℕ)) w]
  apply sum_congr rfl
  intro b _
  rw [Fin.sum_univ_eq_sum_range (fun a => if ((x-y).val+b.val)%p = a then 1 else (0:ℕ)) w,
    sum_ite_eq]
  simp only [mem_range]

/- Translate the negative of the half-width box by each of L,...,TL.
A matching pair supplies a positive sum of two times in [2,2T]. -/
set_option maxHeartbeats 1000000 in
lemma box_hit (k L T : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p)
    (w : ℕ → ℕ) (hw : ∀ p ∈ S, 2*w p ≤ p-k%p+1)
    (D : ℕ → ℕ → ℕ → ℕ)
    (hD : ∀ a b p, D a b p =
      let r := ((↑a * ↑L : ZMod p) - ↑b * ↑L).val
      min r (p-r))
    (he : (∏ p ∈ S, p) *
        (∑ a : Fin T, ∑ b : Fin T, ∏ p ∈ S, (w p - D a b p)) <
      2 * (T * ∏ p ∈ S, w p)^2) :
    ∃ t ∈ Icc 2 (2*T), ∀ p ∈ S, k%p ≤ (k+t*L)%p := by
  classical
  let _ : ∀ p : ↥S, NeZero p.val := fun p => ⟨(hS p p.property).ne'⟩
  let X : ↥S → Type := fun p => Fin (w p)
  let G := ∀ p : ↥S, ZMod p.val
  let F (t : Fin T) (p : ↥S) (a : X p) : ZMod p.val :=
    ↑t.val * ↑L + ↑L - ↑a.val
  let f : (Fin T × (∀ p : ↥S, X p)) → G := fun v p => F v.1 p (v.2 p)
  have hcard : Fintype.card G = ∏ p ∈ S, p := by
    unfold G
    rw [Fintype.card_pi, prod_subtype S (p:=fun p => p ∈ S) (F:=inferInstance) (fun p => Iff.rfl)]
    simp only [ZMod.card]
  have ha : Fintype.card (Fin T × (∀ p : ↥S, X p)) = T * ∏ p ∈ S, w p := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi,
      prod_subtype S (p:=fun p => p ∈ S) (F:=inferInstance) (fun p => Iff.rfl)]
    simp only [X, Fintype.card_fin]
  have hm : (∑ x, ∑ y, if f x = f y then 1 else (0:ℕ)) =
      ∑ a : Fin T, ∑ b : Fin T, ∏ p ∈ S, (w p - D a b p) := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    simp only [Fintype.sum_prod_type]
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    change (∑ x : ∀ p, X p, ∑ y : ∀ p, X p, if
      (fun p => F a p (x p)) = (fun p => F b p (y p)) then 1 else (0:ℕ)) = _
    rw [collision_product (F a) (F b),
      prod_subtype S (p:=fun p => p ∈ S) (F:=inferInstance) (fun p => Iff.rfl)]
    apply prod_congr rfl
    intro p _
    rw [hD]
    have hs := hw p p.property
    exact edge_overlap p (w p) (by omega) (↑a.val * ↑L) (↑b.val * ↑L) (↑L)
  rw [← hcard, ← ha, ← hm] at he
  obtain ⟨⟨a,x⟩, ⟨b,y⟩, h⟩ := opposite_pair f he
  refine ⟨a.val + b.val + 2, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  intro p hp
  let i : ↥S := ⟨p,hp⟩
  have hx : (x i).val < w p := (x i).isLt
  have hy : (y i).val < w p := (y i).isLt
  have hs := hw p hp
  have hr := Nat.mod_lt k (hS p hp)
  have hg : (x i).val + (y i).val < p - k%p := by omega
  have hxy : (↑((a.val+b.val+2)*L) : ZMod p) = ↑((x i).val + (y i).val) := by
    have eq := congrFun h i
    change ↑a.val * (↑L : ZMod p) + ↑L - ↑(x i).val =
      -(↑b.val * ↑L + ↑L - ↑(y i).val) at eq
    push_cast
    linear_combination eq
  have heq := (ZMod.natCast_eq_natCast_iff _ _ _).mp hxy
  change ((a.val+b.val+2)*L)%p = ((x i).val+(y i).val)%p at heq
  rw [Nat.mod_eq_of_lt (show (x i).val+(y i).val < p by omega)] at heq
  rw [Nat.add_mod k _ p, heq, Nat.mod_eq_of_lt (show k%p + ((x i).val+(y i).val) < p by omega)]
  omega

/- The local overlap w-D counts the radii j < w for which D ≤ j. -/
lemma shell_sum (w : ℕ) : (∑ j ∈ range w, (2*j+1)) = w^2 := by
  induction w with
  | zero => simp
  | succ w ih => rw [sum_range_succ, ih]; ring

lemma layer_bound {A : Type} (C : Finset A) (m b w : ℕ) (D V : A → ℕ)
    (h : ∀ j < w,
      m*(2*w-1) * (∑ i ∈ C with D i ≤ j, V i) ≤
      (m*(2*j+1)+b*w) * (∑ i ∈ C, V i)) :
    m*(2*w-1) * (∑ i ∈ C, (w-D i)*V i) ≤ (m+b)*w^2 * (∑ i ∈ C, V i) := by
  have ht : (∑ j ∈ range w, ∑ i ∈ C with D i ≤ j, V i) =
      ∑ i ∈ C, (w-D i)*V i := by
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    have hh : ((range w).filter fun j => D i ≤ j) = Ico (D i) w := by
      ext j
      simp only [mem_filter, mem_range, mem_Ico, and_comm]
    rw [← sum_filter, hh, sum_const, Nat.card_Ico, smul_eq_mul]
  have hz := sum_le_sum (s:=range w) (fun j hj => h j (mem_range.mp hj))
  rw [← mul_sum, ht, ← sum_mul, sum_add_distrib, ← mul_sum, shell_sum, sum_const,
    card_range, smul_eq_mul] at hz
  apply hz.trans
  exact le_of_eq (by ring)

/- Insert the prime weights in increasing order. The remaining allowance
3*n minus the accumulated errors absorbs all the multiplicative losses. -/
lemma endpoint_chain {A : Type} (C : Finset A) (n : ℕ) (hn0 : 0 < n)
    (r w b : ℕ → ℕ) (W : A → ℕ → ℕ) (S : Finset ℕ) (hn : ∑ p ∈ S, b p ≤ n)
    (hb : ∀ p ∈ S,
      3*n*r p * (∑ i ∈ C, W i p * ∏ q ∈ S with q < p, W i q) ≤
      (3*n+b p)*w p^2 * (∑ i ∈ C, ∏ q ∈ S with q < p, W i q)) :
    (3*n-∑ p ∈ S, b p) * (∏ p ∈ S, r p) * (∑ i ∈ C, ∏ p ∈ S, W i p) ≤
      3*n*(∏ p ∈ S, w p)^2 * C.card := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert p S hi ih =>
    have hp : p ∉ S := fun h => (lt_irrefl p) (hi p h)
    rw [sum_insert hp] at hn
    have hh := hb p (mem_insert_self _ _)
    have hf : ((insert p S).filter fun q => q < p) = S := by
      rw [filter_insert, if_neg (lt_irrefl p)]
      exact filter_true_of_mem hi
    rw [hf] at hh
    have prev := ih (by omega) (by
      intro q hq
      have h := hb q (mem_insert_of_mem hq)
      rw [filter_insert, if_neg (not_lt.mpr (hi q hq).le)] at h
      exact h)
    rw [sum_insert hp, prod_insert hp, prod_insert hp]
    simp only [prod_insert hp]
    let d := 3*n-(b p + ∑ q ∈ S, b q)
    have hd : d+b p = 3*n-∑ q ∈ S, b q := by dsimp [d]; omega
    rw [← hd] at prev
    have hk : d*(3*n+b p) ≤ 3*n*(d+b p) := by
      have : d ≤ 3*n := Nat.sub_le _ _
      nlinarith [Nat.mul_le_mul_right (b p) this]
    let R := ∏ q ∈ S, r q
    let E := ∑ i ∈ C, ∏ q ∈ S, W i q
    let F := ∑ i ∈ C, W i p * ∏ q ∈ S, W i q
    change d * (r p * R) * F ≤ _
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*n by omega)
    calc
      _ = d * R * (3*n*r p * F) := by ring
      _ ≤ d * R * ((3*n+b p)*w p^2 * E) := Nat.mul_le_mul_left _ hh
      _ = d*(3*n+b p) * (R * w p^2 * E) := by ring
      _ ≤ 3*n*(d+b p) * (R * w p^2 * E) := Nat.mul_le_mul_right _ hk
      _ = (3*n*w p^2) * ((d+b p) * R * E) := by ring
      _ ≤ (3*n*w p^2) * (3*n*(∏ q ∈ S, w q)^2 * C.card) := Nat.mul_le_mul_left _ prev
      _ = _ := by ring

lemma energy_limits (P B R T E M n s : ℕ) (hB : 0 < B) (hR : 0 < R)
    (hT : 0 < T) (hn : 0 < n) (hs : s ≤ n)
    (hcount : 4*P*M ≤ 5*T^2*R)
    (hweight : (3*n-s)*R*E ≤ 3*n*B^2*M) :
    P * E < 2 * (T * B)^2 := by
  apply Nat.lt_of_mul_lt_mul_left (a:=8*n*R)
  calc
    _ = 4*P * ((2*n)*R*E) := by ring
    _ ≤ 4*P * ((3*n-s)*R*E) := by
      have h : 2*n ≤ 3*n-s := by omega
      gcongr
    _ ≤ 4*P * (3*n*B^2*M) := Nat.mul_le_mul_left _ hweight
    _ = 3*n*B^2 * (4*P*M) := by ring
    _ ≤ 3*n*B^2 * (5*T^2*R) := Nat.mul_le_mul_left _ hcount
    _ = 15*(n*R*T^2*B^2) := by ring
    _ < 16*(n*R*T^2*B^2) := by gcongr; norm_num
    _ = _ := by ring

lemma clock_bound (P B : ℕ) (s : ℝ) (hs : 1 ≤ s)
    (hb : 0 < B) (hbp : B ≤ P) (hcost : log P - log B ≤ 124*s) :
    log (↑(2 * (128 * (P/B+1))) : ℝ) ≤ 640*s := by
  have hp := hb.trans_le hbp
  have bp : (0:ℝ) < B := by positivity
  have pp : (0:ℝ) < P := by positivity
  have hp1 : 1 ≤ (P:ℝ) / B := (one_le_div bp).mpr (by exact_mod_cast hbp)
  have hq : (↑(P/B):ℝ) + 1 ≤ 2*((P:ℝ)/B) := by
    linarith [Nat.cast_div_le (m:=P) (n:=B) (α:=ℝ)]
  have hle : (↑(2 * (128 * (P/B+1))) : ℝ) ≤ 512 * ((P:ℝ)/B) := by
    push_cast
    linarith
  have h := log_le_log (by positivity) hle
  rw [log_mul (by norm_num) (by positivity), log_div pp.ne' bp.ne'] at h
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < 512 by norm_num)]

/-- Count time pairs with a symmetric return at each prime.
The comparison uses the density of the product of centered intervals. -/
def H1 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    let z := ⌈2 * ((k:ℝ)/log k)⌉₊
    let S := (Ioc z k).filter Nat.Prime
    let L := Nat.lcmUpto z ^ 4
    let w := fun p : ℕ => (p-k%p+1)/2
    let P := ∏ p ∈ S, p
    let B := ∏ p ∈ S, w p
    let T := 128 * (P/B+1)
    let D := fun a b p : ℕ =>
      let r := ((↑a * ↑L : ZMod p) - ↑b * ↑L).val
      min r (p-r)
    let C := (univ : Finset (Fin T × Fin T)).filter fun i =>
      ∀ p ∈ S, D i.1 i.2 p < w p
    4*P*C.card ≤ 5*T^2*(∏ p ∈ S, (2*w p-1))

/-- In the population of symmetric returns, weight only earlier primes.
Bound the excess in centered intervals of one more prime. The allowed
errors can be concentrated at exceptional primes. -/
def H2 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    let z := ⌈2 * ((k:ℝ)/log k)⌉₊
    let S := (Ioc z k).filter Nat.Prime
    let L := Nat.lcmUpto z ^ 4
    let w := fun p : ℕ => (p-k%p+1)/2
    let P := ∏ p ∈ S, p
    let B := ∏ p ∈ S, w p
    let T := 128 * (P/B+1)
    let D := fun a b p : ℕ =>
      let r := ((↑a * ↑L : ZMod p) - ↑b * ↑L).val
      min r (p-r)
    let C := (univ : Finset (Fin T × Fin T)).filter fun i =>
      ∀ p ∈ S, D i.1 i.2 p < w p
    let V := fun (p : ℕ) (i : Fin T × Fin T) =>
      ∏ q ∈ S with q < p, (w q - D i.1 i.2 q)
    ∃ b : ℕ → ℕ, (∑ p ∈ S, b p) ≤ k^2 ∧
      ∀ p ∈ S, ∀ j < w p,
        3*k^2*(2*w p-1) * (∑ i ∈ C with D i.1 i.2 p ≤ j, V p i) ≤
        (3*k^2*(2*j+1)+b p*w p) * (∑ i ∈ C, V p i)

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1095_erdos_1095_variants_log_equivalent_R1_H2_R1.H2 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_Erdos1095_erdos_1095_variants_log_equivalent_R1_H2_R1.H2
  refine ⟨640, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 2, h1, h2] with k hk hcount htilt
  let z := ⌈2 * ((k:ℝ)/log k)⌉₊
  let S := (Ioc z k).filter Nat.Prime
  let L := Nat.lcmUpto z ^ 4
  let w := fun p : ℕ => (p-k%p+1)/2
  let P := ∏ p ∈ S, p
  let B := ∏ p ∈ S, w p
  let T := 128 * (P/B+1)
  let D := fun a b p : ℕ =>
    let r := ((↑a * ↑L : ZMod p) - ↑b * ↑L).val
    min r (p-r)
  let C := (univ : Finset (Fin T × Fin T)).filter fun i =>
    ∀ p ∈ S, D i.1 i.2 p < w p
  let W := fun (i : Fin T × Fin T) (p : ℕ) => w p - D i.1 i.2 p
  let r := fun p => 2*w p-1
  let R := ∏ p ∈ S, r p
  obtain ⟨hs,hz,_⟩ := cutoff_estimates hk
  have hS (p) (hp : p ∈ S) : Nat.Prime p ∧ p ≤ k ∧ k ≤ p^2 := by
    obtain ⟨hi,pr⟩ := mem_filter.mp hp
    obtain ⟨h1',h2'⟩ := mem_Ioc.mp hi
    exact ⟨pr,h2',hz.trans (Nat.pow_le_pow_left h1'.le 2)⟩
  have hp0 : ∀ p ∈ S, 0 < p := fun p hp => (hS p hp).1.pos
  have hw (p) (hp : p ∈ S) :
      0 < w p ∧ p-k%p ≤ 2*w p ∧ 2*w p ≤ p-k%p+1 ∧ w p ≤ p := by
    have := Nat.mod_lt k (hp0 p hp)
    dsimp [w]
    omega
  have hB : 0 < B := prod_pos (fun p hp => (hw p hp).1)
  have hBP : B ≤ P := prod_le_prod' (fun p hp => (hw p hp).2.2.2)
  have hR : 0 < R := by
    apply prod_pos
    intro p hp
    have := (hw p hp).1
    dsimp [r]
    omega
  have hT : 0 < T := by dsimp [T]; positivity
  have hn : 0 < k^2 := by have : 0 < k := by omega
                          positivity
  have hprice := box_cost k hk S hS w (fun p hp => ⟨(hw p hp).1, (hw p hp).2.1⟩)
  change 4*P*C.card ≤ 5*T^2*R at hcount
  obtain ⟨b,hb,hstep⟩ := htilt
  have chain := endpoint_chain C (k^2) hn r w b W S hb (fun p hp =>
    layer_bound C (3*k^2) (b p) (w p) (fun i => D i.1 i.2 p)
      (fun i => ∏ q ∈ S with q < p, W i q) (hstep p hp))
  have bound := energy_limits P B R T _ C.card (k^2) _ hB hR hT hn hb hcount chain
  have hsupp : (∑ i ∈ C, ∏ p ∈ S, W i p) =
      ∑ a : Fin T, ∑ b : Fin T, ∏ p ∈ S, (w p - D a b p) := by
    rw [← Fintype.sum_prod_type (fun i : Fin T × Fin T => ∏ p ∈ S, W i p)]
    apply sum_subset (filter_subset _ _)
    intro i _ hi
    have hbad : ¬ ∀ p ∈ S, D i.1 i.2 p < w p :=
      fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    push Not at hbad
    obtain ⟨p,hp,hle⟩ := hbad
    exact prod_eq_zero hp (Nat.sub_eq_zero_of_le hle)
  rw [hsupp] at bound
  obtain ⟨t,ht,hres⟩ := box_hit k L T S hp0 w (fun p hp => (hw p hp).2.2.1)
    D (fun _ _ _ => rfl) bound
  exact ⟨2*T, clock_bound P B _ hs hB hBP hprice, t, mem_filter.mpr ⟨ht,hres⟩⟩

end OMA.R_Erdos1095_erdos_1095_variants_log_equivalent_R1_H2_R1_H2_R1
