import OMAReductions.R_oeis_a399492_R2_H1_R1_H1_R1_H2_R1

-- Credit: @inho6019-star
/-! Spatial-only reduction for the A399492 gap-pair histogram. Each square-sized
block needs one rich probe; the summed oscillation controls all but sqrt-many
other labels. No first-response time, no proven growth bound, no assumption
that every label occurs. -/
open Finset OMA.S_oeis_a399492
namespace OMA.R_oeis_a399492_R2_H1_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  let g (i : ℕ) := a (i+1)-a i
  let D (N y : ℕ) := ((range N).filter fun i => g i + g (i+1) = y).card
  ∃ A : ℕ, 0 < A ∧ ∀ j : ℕ, ∃ (N : ℕ) (r : ℕ → ℕ),
    let h := 2^j; let R := h*h
    ∀ b < 3*h, r b < h ∧ R ≤ A * (1 + D N (R + b*h + r b))

def H2 : Prop :=
  let g (i : ℕ) := a (i+1)-a i
  let D (N y : ℕ) := ((range N).filter fun i => g i + g (i+1) = y).card
  ∃ C : ℕ, ∀ (j N : ℕ) (r l : ℕ → ℕ),
    let h := 2^j; let R := h*h
    (∀ b < 3*h, r b < h ∧ l b < h) →
      (∑ b ∈ range (3*h), (D N (R+b*h+r b) - D N (R+b*h+l b))) ≤ C*R

section Counting

private lemma shell (D : ℕ → ℕ) (h A C : ℕ) (hp : 0<h) (r : ℕ → ℕ)
    (anchor : ∀ b < 3*h, r b < h ∧ h*h ≤ A * (1+D (h*h+b*h+r b)))
    (osc : ∀ l : ℕ → ℕ, (∀ b < 3*h, l b < h) →
      (∑ b ∈ range (3*h), (D (h*h+b*h+r b)-D (h*h+b*h+l b))) ≤ C*(h*h)) :
    ∃ E : Finset ℕ, E.card ≤ (2*A*C)*h ∧
      ∀ y : ℕ, h*h ≤ y → y < 4*(h*h) → y ∉ E → y ≤ 8*A*(1+D y) := by
  classical
  let R := h*h
  let bad (b : ℕ) := ∃ d<h, 2*A*(1+D (R+b*h+d)) < R
  let B := (range (3*h)).filter bad
  let l (b : ℕ) := if hx : bad b then Classical.choose hx else 0
  have lh (b : ℕ) : l b<h := by
    by_cases hx : bad b
    · simp only [l, dif_pos hx]; exact (Classical.choose_spec hx).1
    · simpa [l,hx] using hp
  let L (b : ℕ) := D (R+b*h+r b)-D (R+b*h+l b)
  have cost (b : ℕ) (hb : b∈B) : R ≤ 2*A*L b := by
    obtain ⟨hb',hx⟩ := mem_filter.mp hb
    have hx' := (Classical.choose_spec hx).2
    change 2*A*(1+D (R+b*h+Classical.choose hx))<R at hx'
    have hh : l b=Classical.choose hx := dif_pos hx
    rw [← hh] at hx'
    have wz := (anchor b (mem_range.mp hb')).2
    change R ≤ A*(1+D (R+b*h+r b)) at wz
    have dd : D (R+b*h+r b) ≤ D (R+b*h+l b)+L b := by dsimp [L]; omega
    have hz := Nat.mul_le_mul_left A (show 1+D (R+b*h+r b) ≤ 1+D (R+b*h+l b)+L b by omega)
    nlinarith
  have sumle : ∑ b ∈ B, L b ≤ C*R :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by simp)).trans (osc l (fun b _ => lh b))
  have cb : B.card ≤ 2*A*C := by
    have h0 : B.card*R ≤ (2*A)*(C*R) := calc
      _ = ∑ _b ∈ B, R := by simp
      _ ≤ ∑ b ∈ B, 2*A*L b := sum_le_sum cost
      _ = (2*A)*(∑ b ∈ B, L b) := by rw [Finset.mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left _ sumle
    have htrans : (2*A)*(C*R)=(2*A*C)*R := (mul_assoc ..).symm
    rw [htrans] at h0
    exact Nat.le_of_mul_le_mul_right h0 (Nat.mul_pos hp hp)
  let E := (B ×ˢ range h).image (fun z => R+z.1*h+z.2)
  refine ⟨E,?_,?_⟩
  · exact (card_image_le.trans (by simpa only [card_product,card_range] using Nat.mul_le_mul_right h cb))
  · intro y lo hi he
    let b := (y-R)/h; let d := (y-R)%h
    have eq : R+b*h+d = y := by
      have m := Nat.mod_add_div (y-R) h
      dsimp [b,d]; rw [Nat.mul_comm] at m; change R+ (y-R)/h*h+(y-R)%h=y
      change R≤y at lo
      omega
    have hb : b<3*h := (Nat.div_lt_iff_lt_mul hp).2 (by change R≤y at lo; change y<4*R at hi; dsimp [R] at *; nlinarith [Nat.sub_add_cancel lo])
    have hd : d<h := Nat.mod_lt _ hp
    by_contra! hy
    have small : 2*A*(1+D y)<R := by change y<4*R at hi; nlinarith
    have bbad : bad b := ⟨d,hd,by rwa [eq]⟩
    exact he (mem_image.mpr ⟨(b,d),mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hb,bbad⟩,mem_range.mpr hd⟩,eq⟩)

private lemma across (D : ℕ → ℕ → ℕ) (A C : ℕ)
    (hs : ∀ j : ℕ, ∃ E : Finset ℕ, E.card ≤ C*2^j ∧ ∀ y : ℕ,
      4^j ≤ y → y < 4^(j+1) → y ∉ E → ∃ N, y ≤ A*(1+D N y)) :
    ∀ j : ℕ, ∃ F : Finset ℕ, F.card+C ≤ C*2^j ∧ ∀ y : ℕ,
      y < 4^j → y ∉ F → ∃ N, y ≤ A*(1+D N y) := by
  intro j
  induction j with
  | zero =>
    refine ⟨∅,by simp,?_⟩
    intro y hy _
    have h0 : y=0 := by simpa using hy
    subst y; exact ⟨0,Nat.zero_le _⟩
  | succ j ih =>
    obtain ⟨F,hf,good⟩ := ih
    obtain ⟨E,he,newgood⟩ := hs j
    refine ⟨F∪E,?_,?_⟩
    · have := card_union_le F E
      rw [pow_succ]; nlinarith
    · intro y hy out
      by_cases hlt : y<4^j
      · exact good y hlt (fun h => out (mem_union_left _ h))
      · exact newgood y (by omega) hy (fun h => out (mem_union_right _ h))

end Counting

theorem main : H1 → H2 → OMA.R_oeis_a399492_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2
  let g (i : ℕ) := a (i+1)-a i
  let D (N y : ℕ) := ((range N).filter fun i => g i+g (i+1)=y).card
  obtain ⟨A,_ha,anchors⟩ := h1
  obtain ⟨C,variation⟩ := h2
  let K := 2*A*C
  have sq (j : ℕ) : (2^j)*(2^j) = (4:ℕ)^j := by rw [← mul_pow]; norm_num
  have hs (j : ℕ) : ∃ E : Finset ℕ, E.card ≤ K*2^j ∧ ∀ y : ℕ,
      4^j ≤ y → y < 4^(j+1) → y ∉ E → ∃ N, y ≤ 8*A*(1+D N y) := by
    obtain ⟨N,r,hr⟩ := anchors j
    obtain ⟨E,he,good⟩ := shell (D N) (2^j) A C (by positivity) r hr
      (fun l hl => variation j N r l (fun b hb => ⟨(hr b hb).1,hl b hb⟩))
    refine ⟨E,he,?_⟩
    intro y low high out
    exact ⟨N,good y (by simpa only [sq] using low) (by simpa only [sq,pow_succ,mul_comm] using high) out⟩
  refine ⟨8*A,2*K,?_⟩
  intro Y
  by_cases hY : Y=0
  · refine ⟨∅,by simp,?_⟩; intro i hi _
    exact ⟨0,by omega⟩
  let j := Nat.log 4 Y
  obtain ⟨F,hf,good⟩ := across D (8*A) K hs (j+1)
  refine ⟨F,?_,?_⟩
  · have hsqrt : 2^j ≤ Y.sqrt := Nat.le_sqrt.mpr (by rw [sq]; exact Nat.pow_log_le_self 4 hY)
    rw [pow_succ] at hf
    nlinarith [Nat.mul_le_mul_left K hsqrt]
  · intro i hi out
    exact good _ (hi.trans_lt (Nat.lt_pow_succ_log_self (by decide : 1<4) Y)) out
end OMA.R_oeis_a399492_R2_H1_R1_H1_R1_H2_R1_H1_R1
