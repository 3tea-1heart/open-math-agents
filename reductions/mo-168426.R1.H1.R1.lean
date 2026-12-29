import OMAReductions.R_mo_168426_R1

namespace OMA.R_mo_168426_R1_H1_R1
open Finset

/-- A median for the uniform finite measure. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∀ f : ZMod p → ℝ, ∃ m : ℝ,
    2 * (univ.filter fun x => m < f x).card ≤ p ∧
    2 * (univ.filter fun x => f x < m).card ≤ p

/-- Only binary cuts invariant under reflection need to be tested. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], p % 3 = 2 →
    ∀ b : ZMod p → ℝ, (∀ x, b (-x) = b x) → (∀ x, b x = 0 ∨ b x = 1) →
      2 * (univ.filter fun x => 0 < b x).card ≤ p →
      (∑ x, b x) ≤ C * ∑ x, (|b (x+1) - b x| + |b (x^3) - b x|)

lemma layers {p : ℕ} [Fact p.Prime] {C : ℝ}
    (cut : ∀ b : ZMod p → ℝ, (∀ x, b (-x) = b x) → (∀ x, b x = 0 ∨ b x = 1) →
      2 * (univ.filter fun x => 0 < b x).card ≤ p → (∑ x, b x) ≤ C * (∑ x, (|b (x+1) - b x| + |b (x^3) - b x|)))
    (n : ℕ) (h : ZMod p → ℝ) (sym : ∀ x, h (-x) = h x) (pos : ∀ x, 0 ≤ h x)
    (small : 2 * (univ.filter fun x => 0 < h x).card ≤ p)
    (bound : (univ.filter fun x => 0 < h x).card ≤ n) :
    (∑ x, h x) ≤ C * (∑ x, (|h (x+1) - h x| + |h (x^3) - h x|)) := by
  induction n using Nat.strong_induction_on generalizing h with
  | h n ih =>
    let S := univ.filter fun x => 0 < h x
    by_cases ne : S.Nonempty
    · obtain ⟨z,hz,least⟩ := exists_min_image S h ne
      let m := h z
      have hm : 0 < m := (mem_filter.mp hz).2
      let b := fun x => if 0 < h x then (1:ℝ) else 0
      let r := fun x => h x - m * b x
      have bs : ∀ x, b (-x) = b x := by intro x; simp only [b,sym]
      have hs : (univ.filter fun x => 0 < b x) = S := by
        ext x
        by_cases hx : 0 < h x <;> simp [S,b,hx]
      have hb := cut b bs (fun x => by unfold b; split <;> simp) (by rw [hs]; exact small)
      have rp : ∀ x, 0 ≤ r x := by
        intro x
        by_cases hx : 0 < h x
        · simpa [r,b,hx,m] using sub_nonneg.mpr (least x (mem_filter.mpr ⟨mem_univ _,hx⟩))
        · simpa [r,b,hx] using pos x
      have rs : ∀ x, r (-x) = r x := by intro x; simp only [r,sym,bs]
      have sub : (univ.filter fun x => 0 < r x) ⊆ S := by
        intro x hx
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        by_contra no
        exact no (by simpa [r,b,no] using (mem_filter.mp hx).2)
      have lt : (univ.filter fun x => 0 < r x).card < S.card := by
        apply card_lt_card
        apply (ssubset_iff_of_subset sub).mpr
        refine ⟨z,hz,?_⟩
        have hz' : 0 < h z := hm
        simp [r,b,hz',m]
      have hr := ih _ (lt.trans_le bound) r rs rp
        ((Nat.mul_le_mul_left 2 (card_le_card sub)).trans small) le_rfl
      have diff (x y : ZMod p) :
          |h x - h y| = |r x - r y| + m * |b x - b y| := by
        by_cases hx : 0 < h x <;> by_cases hy : 0 < h y
        · simp [r,b,hx,hy]
        · have zy := le_antisymm (le_of_not_gt hy) (pos y)
          have bx : b x = 1 := if_pos hx
          have by' : b y = 0 := if_neg hy
          have ry : r y = 0 := by simp [r,zy,by']
          rw [zy,ry,sub_zero,sub_zero,abs_of_pos hx,abs_of_nonneg (rp x),bx,by']
          simp [r,bx]
        · have zx := le_antisymm (le_of_not_gt hx) (pos x)
          have bx : b x = 0 := if_neg hx
          have by' : b y = 1 := if_pos hy
          have rx : r x = 0 := by simp [r,zx,bx]
          rw [abs_sub_comm,abs_sub_comm (r x),abs_sub_comm (b x),zx,rx,sub_zero,sub_zero,
            abs_of_pos hy,abs_of_nonneg (rp y),bx,by']
          simp [r,by']
        · simp [r,b,hx,hy]
      have splitTv : (∑ x, (|h (x+1) - h x| + |h (x^3) - h x|)) = (∑ x, (|r (x+1) - r x| + |r (x^3) - r x|)) + m * (∑ x, (|b (x+1) - b x| + |b (x^3) - b x|)) := by
        rw [mul_sum,← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        rw [diff (x+1) x,diff (x^3) x]
        ring
      have splitSum : (∑ x, r x) = (∑ x, h x) - m * ∑ x, b x := by
        simp only [r,sum_sub_distrib,mul_sum]
      rw [splitTv]
      linarith only [splitSum,hr,mul_le_mul_of_nonneg_left hb hm.le]
    · have zero (x) : h x = 0 := le_antisymm
        (le_of_not_gt (fun hx => ne ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩)) (pos x)
      simp [zero]

lemma young (x y C : ℝ) :
    C * |x^2-y^2| ≤ 4*C^2*(x-y)^2 + (x^2+y^2)/8 := by
  rcases le_total (x^2) (y^2) with le|le
  · rw [abs_of_nonpos (sub_nonpos.mpr le)]
    linarith only [sq_nonneg (8*C*(x-y)+(x+y)), sq_nonneg (x-y)]
  · rw [abs_of_nonneg (sub_nonneg.mpr le)]
    linarith only [sq_nonneg (8*C*(x-y)-(x+y)), sq_nonneg (x-y)]

lemma along {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) (C : ℝ)
    (T : ZMod p → ZMod p) (bij : Function.Bijective T) :
    C * (∑ x, |g (T x)^2-g x^2|) ≤
    4*C^2 * (∑ x, (g (T x)-g x)^2) + (∑ x, g x^2)/4 := by
  have re : (∑ x, g (T x)^2) = ∑ x, g x^2 :=
    Equiv.sum_comp (Equiv.ofBijective T bij) (fun x => g x^2)
  have h := sum_le_sum (s := univ) fun x _ => young (g (T x)) (g x) C
  rw [sum_add_distrib,← sum_div, sum_add_distrib, re,← mul_sum,← mul_sum] at h
  linarith only [h]

lemma clip (x y m : ℝ) :
    (max (x-m) 0 - max (y-m) 0)^2 + (max (m-x) 0 - max (m-y) 0)^2 ≤ (x-y)^2 := by
  rcases le_total x m with hx|hx <;> rcases le_total y m with hy|hy
  · rw [max_eq_right (sub_nonpos.mpr hx),max_eq_right (sub_nonpos.mpr hy),
      max_eq_left (sub_nonneg.mpr hx),max_eq_left (sub_nonneg.mpr hy)]
    exact le_of_eq (by ring)
  · rw [max_eq_right (sub_nonpos.mpr hx),max_eq_left (sub_nonneg.mpr hy),
      max_eq_left (sub_nonneg.mpr hx),max_eq_right (sub_nonpos.mpr hy)]
    linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  · rw [max_eq_left (sub_nonneg.mpr hx),max_eq_right (sub_nonpos.mpr hy),
      max_eq_right (sub_nonpos.mpr hx),max_eq_left (sub_nonneg.mpr hy)]
    linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  · rw [max_eq_left (sub_nonneg.mpr hx),max_eq_left (sub_nonneg.mpr hy),
      max_eq_right (sub_nonpos.mpr hx),max_eq_right (sub_nonpos.mpr hy)]
    exact le_of_eq (by ring)

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → OMA.R_mo_168426_R1.H1 := by
  rintro med ⟨C,hC,cut⟩
  refine ⟨8*C^2,by positivity,?_⟩
  intro p inst hp f sym zero
  let en := fun f : ZMod p → ℝ => ∑ x, ((f (x+1) - f x)^2 + (f (x^3) - f x)^2)
  obtain ⟨m,lo,hi⟩ := med p f
  have oneSide (g : ZMod p → ℝ) (gs : ∀ x, g (-x) = g x)
      (small : 2 * (univ.filter fun x => 0 < g x ^ 2).card ≤ p) :
      (∑ x, g x ^ 2) ≤ 8*C^2 * en g := by
    have h := layers (cut p hp) _ (fun x => g x ^ 2)
      (fun x => by rw [gs]) (fun x => sq_nonneg _) small le_rfl
    have t := along g C (fun x => x+1) (Equiv.addRight (1:ZMod p)).bijective
    have c := along g C (fun x => x^3) (OMA.R_mo_168426_R1.cubePerm hp)
    simp only [sum_add_distrib] at h
    unfold en
    rw [sum_add_distrib]
    linarith only [h,t,c]
  let a := fun x => max (f x - m) 0
  let b := fun x => max (m - f x) 0
  have ha := oneSide a (fun x => by simp only [a,sym]) (by
    refine le_trans (Nat.mul_le_mul_left 2 (card_le_card ?_)) lo
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra no
    simpa [a,max_eq_right (sub_nonpos.mpr (le_of_not_gt no))] using (mem_filter.mp hx).2)
  have hb := oneSide b (fun x => by simp only [b,sym]) (by
    refine le_trans (Nat.mul_le_mul_left 2 (card_le_card ?_)) hi
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra no
    simpa [b,max_eq_right (sub_nonpos.mpr (le_of_not_gt no))] using (mem_filter.mp hx).2)
  have bound : en a + en b ≤ en f := by
    unfold en
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x _
    dsimp only [a,b]
    linarith only [clip (f (x+1)) (f x) m,clip (f (x^3)) (f x) m]
  have mass : (∑ x, f x ^ 2) ≤ (∑ x, a x ^ 2) + (∑ x, b x ^ 2) := by
    have aux (x) : f x ^ 2 ≤ a x ^ 2 + b x ^ 2 + (2*m) * f x := by
      unfold a b
      rcases le_total (f x) m with le|le
      · rw [max_eq_right (sub_nonpos.mpr le),max_eq_left (sub_nonneg.mpr le)]
        linarith only [sq_nonneg m]
      · rw [max_eq_left (sub_nonneg.mpr le),max_eq_right (sub_nonpos.mpr le)]
        linarith only [sq_nonneg m]
    have k := sum_le_sum (s := univ) fun x _ => aux x
    simpa only [sum_add_distrib,← mul_sum,zero,mul_zero,add_zero] using k
  change _ ≤ 8*C^2 * en f
  linarith only [mass,ha,hb,mul_le_mul_of_nonneg_left bound (show 0 ≤ 8*C^2 by positivity)]

end OMA.R_mo_168426_R1_H1_R1
