import OMAReductions.R_arxiv_1801_04770_R2_H1_R3_H3_R1_H2_R1
import Mathlib

/-!
# A single diagonalizable quartic at discriminant -127

The parent proves the prime witness from the quartic equation without
using either open hypothesis. We use this direction only. A short
lattice vector gives an elementary square extraction for every primitive
element of square norm. Two applications and the sign modulo four
give a single integral form. The reverse polynomial identity is included.

H1 is a finite denominator check by unimodular transformations.
H2 asks for a quantitative approximation bound at four fixed roots
above the same cutoff. The factor in front of the distance is twice
the absolute derivative.
-/

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386648
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382749 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383020
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382899
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/88216 (by @lettucrisp)

namespace OMA.R_arxiv_1801_04770_R2_H1_R3_H3_R1_H2_R1_H2_R1
open QuadraticAlgebra

def H1 : Prop :=
  ∀ u v : ℤ, u^4-252*u^3*v-570*u^2*v^2+7684*u*v^3+4961*v^4=1 →
    |v| ≤ 10^500 → v=0

def H2 : Prop :=
  ∀ r : ℝ, r^4-252*r^3-570*r^2+7684*r+4961=0 →
    ∀ u v : ℤ, 10^500 < |v| →
      3 < 2 * |4*r^3-756*r^2-1140*r+7684| * |(u:ℝ)-r*v| * |(v:ℝ)|^3

section Geometry

lemma rectangle (X s : ℕ) (hs : 0 < s) :
    X < (Nat.sqrt (s*X)+1)*(Nat.sqrt (X/s)+1) := by
  have h₁ : s*X < (Nat.sqrt (s*X)+1)^2 := Nat.lt_succ_sqrt' _
  have h₂ : X/s < (Nat.sqrt (X/s)+1)^2 := Nat.lt_succ_sqrt' _
  have h₃ := (Nat.div_lt_iff_lt_mul hs).mp h₂
  have hh := Nat.mul_lt_mul_of_lt_of_lt h₁ h₃
  by_contra! h
  have hpow := Nat.mul_le_mul_left s (Nat.pow_le_pow_left h 2)
  nlinarith only [hh,hpow]

lemma line_point (X s : ℕ) (hX : 0 < X) (hs : 0 < s) (a b : ℤ) :
    ∃ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧
      u^2 ≤ (s:ℤ)*X ∧ v^2*s ≤ (X:ℤ) ∧ (X:ℤ) ∣ v*a-b*u := by
  let : NeZero X := ⟨hX.ne'⟩
  let U := Nat.sqrt (s*X)
  let V := Nat.sqrt (X/s)
  let L := fun w : Fin (U+1) × Fin (V+1) =>
    (((w.2.val:ℤ)*a-b*(w.1.val:ℤ) : ℤ) : ZMod X)
  have hc : Fintype.card (ZMod X) < Fintype.card (Fin (U+1) × Fin (V+1)) := by
    rw [ZMod.card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact rectangle X s hs
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt L hc
  let u : ℤ := (i.1.val:ℤ)-j.1.val
  let v : ℤ := (i.2.val:ℤ)-j.2.val
  refine ⟨u,v,?_,?_,?_,?_⟩
  · dsimp only [u,v]
    by_contra! h
    exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · have hu : u.natAbs ≤ U := by unfold u;omega
    have h := (Nat.pow_le_pow_left hu 2).trans (Nat.sqrt_le' (s*X))
    zify at h
    rw [sq_abs] at h
    exact h
  · have hv : v.natAbs ≤ V := by unfold v;omega
    have h := (Nat.pow_le_pow_left hv 2).trans (Nat.sqrt_le' (X/s))
    have h' := (Nat.le_div_iff_mul_le hs).mp h
    zify at h'
    rw [sq_abs] at h'
    exact h'
  · have hv := sub_eq_zero.mpr he
    dsimp only [L] at hv
    rw [← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd] at hv
    dsimp only [u,v]
    convert hv using 1
    ring


lemma norm_bounds (K : ℕ) (hK : 1 ≤ K)
    (X u v : ℤ) (hne : u ≠ 0 ∨ v ≠ 0)
    (hu : u^2 ≤ (Nat.sqrt K:ℤ)*X) (hv : v^2*Nat.sqrt K ≤ X) :
    0 < u^2+u*v+(K:ℤ)*v^2 ∧
      u^2+u*v+(K:ℤ)*v^2 ≤ (2*(Nat.sqrt K:ℤ)+3)*X := by
  let s : ℤ := Nat.sqrt K
  have hp : 0 < s := by
    have hh := Nat.sqrt_le_add K
    change 0 < (Nat.sqrt K:ℤ)
    by_contra! h
    rw [show Nat.sqrt K = 0 by omega] at hh
    omega
  have hs : (K:ℤ) ≤ s*s+s+s := by unfold s; exact_mod_cast Nat.sqrt_le_add K
  have hk : (1:ℤ) ≤ K := by exact_mod_cast hK
  change u^2 ≤ s*X at hu
  change v^2*s ≤ X at hv
  have huu : 0 < u^2 + v^2 := by
    rcases hne with h|h <;> positivity
  have huv : u*v ≤ X := by
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [hu,mul_le_mul_of_nonneg_left hv hp.le,sq_nonneg (u-s*v)]
  constructor
  · nlinarith only [huu,sq_nonneg (u+v),mul_le_mul_of_nonneg_right hk (sq_nonneg v)]
  change u^2+u*v+(K:ℤ)*v^2 ≤ (2*s+3)*X
  nlinarith only [hu,hv,huv,mul_le_mul_of_nonneg_left hv hp.le,
    mul_le_mul_of_nonneg_right hs (sq_nonneg v)]

end Geometry

section Algebra

lemma clear_power {R : Type} [CommRing R] {p : ℕ} (hp : 0 < p)
    (a b x η : R) (hc : IsCoprime a b)
    (hn : x^p ∣ a*b) (he : x ∣ η*b) : x^p ∣ η^p*b := by
  have h₁ : x^p ∣ a*(η^p*b) := by
    rw [show a*(η^p*b) = η^p*(a*b) by ring]
    exact dvd_mul_of_dvd_right hn _
  have h₂ : x^p ∣ b^(p-1)*(η^p*b) := by
    have h := pow_dvd_pow_of_dvd he p
    rw [mul_pow] at h
    rw [show b^(p-1)*(η^p*b) = η^p*b^p by
      calc
        _ = η^p*(b^(p-1)*b) := by ring
        _ = _ := by rw [← pow_succ,Nat.sub_add_cancel hp]]
    exact h
  obtain ⟨m,n,h⟩ := (show IsCoprime a (b^(p-1)) from hc.pow_right)
  rw [← one_mul (η^p*b),← h,add_mul,mul_assoc,mul_assoc]
  exact dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _)


lemma scalar_cancel {D n : ℤ} {β γ : QuadraticAlgebra ℤ D 1} (hn : n ≠ 0)
    (h : algebraMap ℤ _ n * β = algebraMap ℤ _ n * γ) : β = γ := by
  ext
  · apply mul_left_cancel₀ hn
    simpa only [re_mul,algebraMap_re,algebraMap_im,mul_zero,zero_mul,add_zero] using
      congrArg QuadraticAlgebra.re h
  · apply mul_left_cancel₀ hn
    simpa only [im_mul,algebraMap_re,algebraMap_im,mul_zero,zero_mul,add_zero] using
      congrArg QuadraticAlgebra.im h

end Algebra

lemma drop_coprime {R : Type} [CommRing R] {a b t z : R} (h : IsCoprime a b)
    (ha : t ∣ a*z) (hb : t ∣ b*z) : t ∣ z := by
  obtain ⟨u,v,hu⟩ := h
  rw [← one_mul z,← hu,add_mul,mul_assoc,mul_assoc]
  exact dvd_add (dvd_mul_of_dvd_right ha u) (dvd_mul_of_dvd_right hb v)

lemma flip_dvd {x : ℤ} {a : (QuadraticAlgebra ℤ (-32) 1)} (h : algebraMap ℤ _ x ∣ a) :
    algebraMap ℤ _ x ∣ star a := by
  obtain ⟨hr,hi⟩ := algebraMap_dvd_iff.mp h
  rw [algebraMap_dvd_iff,re_star,im_star]
  simpa using And.intro (dvd_add hr hi) hi

/-- A single linear congruence suffices even without trace one.
Both uses of coprimality are essential at the second extraction. -/
lemma product_coords (α : (QuadraticAlgebra ℤ (-32) 1)) (ha : IsCoprime α (star α))
    (X u v : ℤ) (hn : X ∣ α.norm) (hl : X ∣ v*α.re-α.im*u) :
    let η : (QuadraticAlgebra ℤ (-32) 1) := ⟨u,v⟩
    algebraMap ℤ _ X ∣ η*star α ∧ X ∣ η.norm := by
  let η : (QuadraticAlgebra ℤ (-32) 1) := ⟨u,v⟩
  let z := η*star α
  let C := algebraMap ℤ (QuadraticAlgebra ℤ (-32) 1)
  have hi : X ∣ z.im := by
    rw [show z.im=v*α.re-α.im*u by simp only [z,η,im_mul,re_star,im_star];ring]
    exact hl
  have h₁ : C X ∣ α*z := by
    rw [show α*z=η*C α.norm by unfold C z;rw [algebraMap_norm_eq_mul_star];ring]
    exact dvd_mul_of_dvd_right (map_dvd C hn) _
  have h₂ : C X ∣ z-C z.re := by
    rw [algebraMap_dvd_iff]
    simp [C,hi]
  have h₃ : C X ∣ α*C z.re := by
    have h := dvd_sub h₁ (dvd_mul_of_dvd_right h₂ α)
    rwa [mul_sub,sub_sub_cancel] at h
  have h₄ := flip_dvd h₃
  rw [star_mul,show star (C z.re) = C z.re by ext <;> simp [C],mul_comm] at h₄
  have hd : C X ∣ z := (sub_add_cancel z (C z.re)) ▸
    dvd_add h₂ (drop_coprime ha h₃ h₄)
  refine ⟨hd,?_⟩
  apply (algebraMap_dvd_iff_dvd (a:=(-32:ℤ)) (b:=(1:ℤ))).mp
  change C X ∣ C η.norm
  have hb : C X ∣ (star α)*C η.norm := by
    rw [show (star α)*C η.norm=star η*z by unfold C z;rw [algebraMap_norm_eq_mul_star];ring]
    exact dvd_mul_of_dvd_right hd _
  have hh := flip_dvd hb
  rw [star_mul,star_star,show star (C η.norm)=C η.norm by ext <;> simp [C],mul_comm] at hh
  exact drop_coprime ha hh hb

/-- At all primes at most 13 the algebra modulo p is reduced. -/
lemma prime_square {p : ℕ} (hp : p.Prime) (hle : p ≤ 13) (z : (QuadraticAlgebra ℤ (-32) 1))
    (hd : algebraMap ℤ _ (p:ℤ) ∣ z^2) : algebraMap ℤ _ (p:ℤ) ∣ z := by
  have hpi := Nat.prime_iff_prime_int.mp hp
  have hs : ¬(p:ℤ) ∣ (127:ℤ) := by
    intro hd'
    have hh := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 127)).mp
      (by exact_mod_cast hd')
    omega
  have hn : (p:ℤ) ∣ z.norm := by
    obtain ⟨a,ha⟩ := hd
    have h := congrArg QuadraticAlgebra.norm ha
    rw [map_pow,map_mul,QuadraticAlgebra.norm_algebraMap] at h
    exact (Int.pow_dvd_pow_iff two_ne_zero).mp ⟨_,h⟩
  obtain ⟨hr,hi⟩ := algebraMap_dvd_iff.mp hd
  have ht : (p:ℤ) ∣ 2*z.re+z.im := by
    apply hpi.dvd_of_dvd_pow (n:=2)
    rw [show (2*z.re+z.im)^2=(2*(z^2).re+(z^2).im)+2*z.norm by
      simp [sq,norm_def];ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hr _) hi) (dvd_mul_of_dvd_right hn _)
  have hb : (p:ℤ) ∣ z.im := by
    have hh : (p:ℤ) ∣ 127*z.im^2 := by
      rw [show 127*z.im^2=4*z.norm-(2*z.re+z.im)^2 by rw [norm_def];ring]
      exact dvd_sub (dvd_mul_of_dvd_right hn _) (dvd_pow ht (by decide : (2:ℕ)≠0))
    exact hpi.dvd_of_dvd_pow ((hpi.dvd_or_dvd hh).resolve_left hs)
  have ha : (p:ℤ) ∣ z.re := by
    apply hpi.dvd_of_dvd_pow (n:=2)
    rw [show z.re^2=z.norm-z.im*(z.re+32*z.im) by rw [norm_def];ring]
    exact dvd_sub hn (dvd_mul_of_dvd_left hb _)
  exact algebraMap_dvd_iff.mpr ⟨ha,hb⟩


/-- Remove a rational factor at most 13 from a square of a primitive element. -/
lemma remove_scalar (α : (QuadraticAlgebra ℤ (-32) 1)) (ha : IsCoprime α (star α)) (c : ℕ)
    (hc : 0 < c) (hle : c ≤ 13) (z : (QuadraticAlgebra ℤ (-32) 1))
    (he : z^2=α*algebraMap ℤ _ (c:ℤ)) : ∃ w : (QuadraticAlgebra ℤ (-32) 1), α=w^2 := by
  induction c using Nat.strong_induction_on generalizing z with
  | h c ih =>
    by_cases hc1 : c=1
    · exact ⟨z,by simpa [hc1] using he.symm⟩
    obtain ⟨p,hp,hpc⟩ := Nat.exists_prime_and_dvd hc1
    let C := algebraMap ℤ (QuadraticAlgebra ℤ (-32) 1)
    have hd : C (p:ℤ) ∣ z^2 := by
      rw [he]
      exact dvd_mul_of_dvd_right (map_dvd C (show (p:ℤ) ∣ c by exact_mod_cast hpc)) _
    obtain ⟨v,hv⟩ := prime_square hp ((Nat.le_of_dvd hc hpc).trans hle) z hd
    rw [hv,mul_pow,← map_pow] at he
    have h₁ : C ((p:ℤ)^2) ∣ α*C (c:ℤ) := ⟨_,he.symm⟩
    have h₂ := flip_dvd h₁
    rw [star_mul,show star (C (c:ℤ))=C (c:ℤ) by ext <;> simp [C],mul_comm] at h₂
    have h₃ : (p:ℤ)^2 ∣ (c:ℤ) := algebraMap_dvd_iff_dvd.mp (drop_coprime ha h₁ h₂)
    obtain ⟨d,hd⟩ : p^2 ∣ c := by exact_mod_cast h₃
    have hpos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hd;omega)
    have hlt : d < c := by
      rw [hd]
      exact lt_mul_of_one_lt_left hpos (by nlinarith [hp.two_le])
    rw [hd,Nat.cast_mul,Nat.cast_pow,map_mul,mul_left_comm α] at he
    exact ih d hlt hpos (by omega) v (scalar_cancel
      (pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)) he)

lemma small_residual (δ : (QuadraticAlgebra ℤ (-32) 1)) (c : ℤ) (hc : 1 ≤ c) (hle : c ≤ 13)
    (hd : δ.norm=c^2) : (δ.re=c ∨ δ.re= -c) ∧ δ.im=0 := by
  have ht : (2*δ.re+δ.im)^2+127*δ.im^2=4*c^2 := by rw [← hd,norm_def];ring
  have hhi : -2 ≤ δ.im ∧ δ.im ≤ 2 := by
    constructor <;> by_contra! h <;> nlinarith [sq_nonneg (2*δ.re+δ.im)]
  have hr : -14 ≤ δ.re ∧ δ.re ≤ 14 := by
    have h₁ : -26 ≤ 2*δ.re+δ.im ∧ 2*δ.re+δ.im ≤ 26 := by
      constructor <;> by_contra! h <;> nlinarith [sq_nonneg δ.im]
    omega
  have chk : ∀ i : Fin 13, ∀ j : Fin 5, ∀ k : Fin 29,
      let a := (i.val:ℤ)+1
      let b := (j.val:ℤ)-2
      let t := (k.val:ℤ)-14
      (2*t+b)^2+127*b^2=4*a^2 → b=0 := by decide +kernel
  have hh := chk ⟨(c-1).toNat,by omega⟩ ⟨(δ.im+2).toNat,by omega⟩
    ⟨(δ.re+14).toNat,by omega⟩
  dsimp only at hh
  rw [show (((c-1).toNat:ℕ):ℤ)+1=c by omega,
      show (((δ.im+2).toNat:ℕ):ℤ)-2=δ.im by omega,
      show (((δ.re+14).toNat:ℕ):ℤ)-14=δ.re by omega] at hh
  have h := hh ht
  rw [norm_def,h] at hd
  have hs : δ.re^2=c^2 := by simpa [sq] using hd
  exact ⟨sq_eq_sq_iff_eq_or_eq_neg.mp hs,h⟩

lemma extract_sign (α : (QuadraticAlgebra ℤ (-32) 1)) (ha : IsCoprime α (star α)) {X : ℕ} (hx : 0 < X)
    (hn : α.norm=(X:ℤ)^2) : ∃ w : (QuadraticAlgebra ℤ (-32) 1), α=w^2 ∨ α= -(w^2) := by
  obtain ⟨u,v,hne,hu,hv,hl⟩ := line_point X (Nat.sqrt 32) hx (by decide +kernel) α.re α.im
  let η : (QuadraticAlgebra ℤ (-32) 1) := ⟨u,v⟩
  have hn' : (X:ℤ) ∣ α.norm := by rw [hn];exact dvd_pow_self _ two_ne_zero
  obtain ⟨hprod,c,hc⟩ := product_coords α ha X u v hn' hl
  have hη : η.norm=c*X := hc.trans (mul_comm _ _)
  have hb := norm_bounds 32 (by decide) X u v hne hu hv
  have hz : u^2+u*v+((32:ℕ):ℤ)*v^2=c*X := by
    rw [← hη]
    dsimp only [η,norm_def]
    ring
  rw [hz] at hb
  have hx' : (0:ℤ) < X := by exact_mod_cast hx
  have hpos := pos_of_mul_pos_left hb.1 hx'.le
  have hle := le_of_mul_le_mul_right hb.2 hx'
  rw [show Nat.sqrt 32=5 by decide +kernel] at hle
  norm_num at hle
  let C := algebraMap ℤ (QuadraticAlgebra ℤ (-32) 1)
  have hnorm : α*star α=C (X:ℤ)^2 := by
    unfold C
    rw [← algebraMap_norm_eq_mul_star,hn,map_pow]
  obtain ⟨δ,hδ⟩ := clear_power (by decide : (0:ℕ)<2) α (star α) (C X) η ha
    (by rw [hnorm]) hprod
  have hmul : η^2=α*δ := by
    apply scalar_cancel (pow_ne_zero 2 hx'.ne')
    rw [map_pow]
    change C (X:ℤ)^2*η^2=C (X:ℤ)^2*(α*δ)
    linear_combination α*hδ - η^2*hnorm
  have h := congrArg QuadraticAlgebra.norm hmul
  rw [map_pow,map_mul,hn,hη,mul_pow] at h
  have hd : δ.norm=c^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hx'.ne')
    rw [← h,mul_comm]
  obtain ⟨hs,hi⟩ := small_residual δ c (by omega) hle hd
  have her : δ=C δ.re := by ext <;> simp [C,hi]
  rw [her] at hmul
  rcases hs with hs|hs
  · rw [hs] at hmul
    obtain ⟨w,hw⟩ := remove_scalar α ha c.toNat (by omega) (by omega) η
      (by rw [Int.toNat_of_nonneg hpos.le];exact hmul)
    exact ⟨w,.inl hw⟩
  rw [hs,map_neg,mul_neg,← neg_mul] at hmul
  have ha' : IsCoprime (-α) (star (-α)) := by rw [star_neg];exact ha.neg_left.neg_right
  obtain ⟨w,hw⟩ := remove_scalar (-α) ha' c.toNat (by omega) (by omega) η
    (by rw [Int.toNat_of_nonneg hpos.le];exact hmul)
  exact ⟨w,.inr (by rw [← hw,neg_neg])⟩

/-- The sign of y can be chosen so that y=1+64h. -/
lemma orientation {T y : ℤ} (he : 128*T - 127*y^2 = 1) :
    ∃ h : ℤ, T = 1 + 127*h + 4064*h^2 := by
  have hodd : ¬ (2:ℤ) ∣ y := by
    intro hy
    have := dvd_pow hy (by decide : (2:ℕ) ≠ 0)
    omega
  obtain ⟨Y,hY,j,hj⟩ : ∃ Y : ℤ, Y^2 = y^2 ∧ (4:ℤ) ∣ Y-1 := by
    by_cases h : (4:ℤ) ∣ y-1
    · exact ⟨y,rfl,h⟩
    exact ⟨-y,by ring,by omega⟩
  have hy : Y = 4*j+1 := by omega
  have hd : (64:ℤ) ∣ (Y-1)*(2*j+1) := by
    refine ⟨Y^2-T,?_⟩
    rw [← hY] at he
    rw [hy] at he ⊢
    linarith only [he]
  have hc : IsCoprime (2:ℤ) (2*j+1) := ⟨-j,1,by ring⟩
  have hc' : IsCoprime ((2:ℤ)^6) (2*j+1) := hc.pow_left
  norm_num at hc'
  obtain ⟨h,hh⟩ := hc'.dvd_of_dvd_mul_right hd
  have hY' : Y = 64*h+1 := by omega
  rw [← hY,hY'] at he
  refine ⟨h,?_⟩
  linarith only [he]

set_option maxHeartbeats 1300000 in
lemma trace_form (z : (QuadraticAlgebra ℤ (-32) 1)) :
    (z^4).re-63*(z^4).im=z.re^4-252*z.re^3*z.im-570*z.re^2*z.im^2+
      7684*z.re*z.im^3+4961*z.im^4 := by
  simp only [pow_succ,pow_zero,re_one,im_one,re_mul,im_mul]
  ring

lemma fourth {X : ℕ} (hx : 0 < X) (α : (QuadraticAlgebra ℤ (-32) 1))
    (ha : α.re-63*α.im=1) (hn : α.norm=(X:ℤ)^4) :
    ∃ z : (QuadraticAlgebra ℤ (-32) 1), z.norm=(X:ℤ) ∧ (z^4).re-63*(z^4).im=1 := by
  have hc : IsCoprime α (star α) := by
    refine ⟨⟨0,1⟩,⟨1,-1⟩,?_⟩
    ext <;> simp;linarith
  have he : α.norm=((X^2:ℕ):ℤ)^2 := by rw [hn,Nat.cast_pow];ring
  obtain ⟨β,hβ⟩ := extract_sign α hc (by positivity : 0 < X^2) he
  have hb : IsCoprime β (star β) := by
    have h₁ : β ∣ α := by
      rcases hβ with h|h <;> rw [h] <;> simp [sq]
    obtain ⟨v,hv⟩ := h₁
    exact hc.mono ⟨_,hv⟩ ⟨star v,by rw [hv,star_mul,mul_comm]⟩
  have pos (z : (QuadraticAlgebra ℤ (-32) 1)) : 0 ≤ z.norm := by
    rw [norm_def]
    nlinarith [sq_nonneg (2*z.re+z.im),sq_nonneg z.im]
  have hb' : β.norm=(X:ℤ)^2 := by
    have hh : β.norm^2=((X:ℤ)^2)^2 := by
      rw [Nat.cast_pow] at he
      rcases hβ with h|h
      · rwa [h,map_pow] at he
      rwa [h,QuadraticAlgebra.norm_neg,map_pow] at he
    nlinarith only [hh,pos β,sq_nonneg (X:ℤ)]
  obtain ⟨z,hz⟩ := extract_sign β hb hx hb'
  have heq : z.norm^2=(X:ℤ)^2 := by
    rcases hz with h|h
    · rwa [h,map_pow] at hb'
    rwa [h,QuadraticAlgebra.norm_neg,map_pow] at hb'
  refine ⟨z,by nlinarith only [heq,pos z,(Nat.cast_nonneg X : (0:ℤ) ≤ X)],?_⟩
  have h4 : β^2=z^4 := by rcases hz with h|h <;> rw [h] <;> ring
  rw [h4] at hβ
  rcases hβ with h|h
  · rwa [h] at ha
  rw [h,re_neg,im_neg] at ha
  have hneg : z.re^4-252*z.re^3*z.im-570*z.re^2*z.im^2+
      7684*z.re*z.im^3+4961*z.im^4 = -1 := by
    rw [← trace_form z]
    linarith only [ha]
  have hmod : (4:ℤ) ∣ (z.re^2+z.im^2)^2+1 := by
    refine ⟨63*z.re^3*z.im+143*z.re^2*z.im^2-1921*z.re*z.im^3-1240*z.im^4,?_⟩
    linear_combination hneg
  have bad : ∀ x : ℤ, ¬ (4:ℤ) ∣ x^2+1 := by
    intro x hd
    have ht := Int.mod_modEq x 4
    have he' := ((ht.pow 2).add (Int.ModEq.refl 1)).trans (Int.modEq_zero_iff_dvd.mpr hd)
    have : 0 ≤ x%4 := by omega
    have : x%4 < 4 := by omega
    interval_cases x%4 <;> norm_num [Int.ModEq] at he'
  exact (bad _ hmod).elim

theorem quartic_form {x y : ℕ} (hx : 1 < x) (h : 127*y^2+1=128*x^4) :
    ∃ u v : ℤ, u^4-252*u^3*v-570*u^2*v^2+7684*u*v^3+4961*v^4=1 ∧
      (x:ℤ)=u^2+u*v+32*v^2 := by
  have he : 128*(x:ℤ)^4-127*(y:ℤ)^2=1 := by
    have hh : 127*(y:ℤ)^2+1=128*(x:ℤ)^4 := by exact_mod_cast h
    linarith
  obtain ⟨k,hk⟩ := orientation he
  let α : (QuadraticAlgebra ℤ (-32) 1) := ⟨1+63*k,k⟩
  have ht : α.re-63*α.im=1 := by simp [α]
  have hn : α.norm=(x:ℤ)^4 := by
    dsimp only [α,norm_def]
    linear_combination -hk
  obtain ⟨z,hnz,hz⟩ := fourth (by omega : 0 < x) α ht hn
  exact ⟨z.re,z.im,by rw [← trace_form z];exact hz,by rw [← hnz,norm_def];ring⟩

/-- Reconstruct the full integral equation from the binary form. -/
theorem restore (u v : ℤ)
    (h : u^4-252*u^3*v-570*u^2*v^2+7684*u*v^3+4961*v^4=1) :
    let z : (QuadraticAlgebra ℤ (-32) 1) := ⟨u,v⟩
    128*(u^2+u*v+32*v^2)^4-127*(1+64*(z^4).im)^2=1 := by
  let z : (QuadraticAlgebra ℤ (-32) 1) := ⟨u,v⟩
  have ht : (z^4).re-63*(z^4).im=1 := (trace_form z).trans h
  have hn : u^2+u*v+32*v^2=z.norm := by simp [z,norm_def];ring
  change 128*(u^2+u*v+32*v^2)^4-127*(1+64*(z^4).im)^2=1
  rw [hn,← map_pow,norm_def,show (z^4).re = 1+63*(z^4).im by linarith only [ht]]
  ring

section RealRoots

variable (f : ℝ → ℝ)
variable (hf : ∀ t, f t=t^4-252*t^3-570*t^2+7684*t+4961)
include hf

lemma roots :
    ∃ a b c d : ℝ, -7 < a ∧ a < -6 ∧ -1 < b ∧ b < 0 ∧
      4 < c ∧ c < 5 ∧ 254 < d ∧ d < 255 ∧
      f a=0 ∧ f b=0 ∧ f c=0 ∧ f d=0 := by
  have hcont : Continuous f := by
    rw [show f=(fun t : ℝ => t^4-252*t^3-570*t^2+7684*t+4961) from funext hf]
    fun_prop
  obtain ⟨a,⟨ha,ha'⟩,ha₀⟩ := intermediate_value_Icc' (show (-7:ℝ) ≤ -6 by norm_num)
    hcont.continuousOn (show (0:ℝ) ∈ Set.Icc (f (-6)) (f (-7)) by norm_num [hf,Set.mem_Icc])
  obtain ⟨b,⟨hb,hb'⟩,hb₀⟩ := intermediate_value_Icc (show (-1:ℝ) ≤ 0 by norm_num)
    hcont.continuousOn (show (0:ℝ) ∈ Set.Icc (f (-1)) (f 0) by norm_num [hf,Set.mem_Icc])
  obtain ⟨c,⟨hc,hc'⟩,hc₀⟩ := intermediate_value_Icc' (show (4:ℝ) ≤ 5 by norm_num)
    hcont.continuousOn (show (0:ℝ) ∈ Set.Icc (f 5) (f 4) by norm_num [hf,Set.mem_Icc])
  obtain ⟨d,⟨hd,hd'⟩,hd₀⟩ := intermediate_value_Icc (show (254:ℝ) ≤ 255 by norm_num)
    hcont.continuousOn (show (0:ℝ) ∈ Set.Icc (f 254) (f 255) by norm_num [hf,Set.mem_Icc])
  refine ⟨a,b,c,d,ha.lt_of_ne ?_,ha'.lt_of_ne ?_,hb.lt_of_ne ?_,hb'.lt_of_ne ?_,
    hc.lt_of_ne ?_,hc'.lt_of_ne ?_,hd.lt_of_ne ?_,hd'.lt_of_ne ?_,ha₀,hb₀,hc₀,hd₀⟩ <;> intro e <;> subst_vars
  · norm_num [hf] at ha₀
  · norm_num [hf] at ha₀
  · norm_num [hf] at hb₀
  · norm_num [hf] at hb₀
  · norm_num [hf] at hc₀
  · norm_num [hf] at hc₀
  · norm_num [hf] at hd₀
  · norm_num [hf] at hd₀

set_option maxHeartbeats 1100000 in
lemma factor (a b c d : ℝ) (ha : f a=0) (hb : f b=0) (hc : f c=0) (hd : f d=0)
    (hab : b ≠ a) (hac : c ≠ a) (had : d ≠ a) (hbc : c ≠ b)
    (hbd : d ≠ b) (hcd : d ≠ c) :
    (∀ u v : ℝ, u^4-252*u^3*v-570*u^2*v^2+7684*u*v^3+4961*v^4 =
      (u-a*v)*(u-b*v)*(u-c*v)*(u-d*v)) ∧
    4*a^3-756*a^2-1140*a+7684=(a-b)*(a-c)*(a-d) := by
  let g := fun x : ℝ => x^3+x^2*a+x*a^2+a^3-252*(x^2+x*a+a^2)-570*(x+a)+7684
  let h := fun x : ℝ => x^2+(a+b-252)*x+a^2+a*b+b^2-252*(a+b)-570
  have h₁ (x : ℝ) : f x=(x-a)*g x := by
    unfold g
    rw [hf]
    rw [hf] at ha
    linear_combination ha
  have gb : g b=0 := (mul_eq_zero.mp ((h₁ b).symm.trans hb)).resolve_left (sub_ne_zero.mpr hab)
  have h₂ (x : ℝ) : g x=(x-b)*h x := by
    unfold g at gb ⊢
    unfold h
    linear_combination gb
  have hh (x : ℝ) (hx : f x=0) (hxa : x ≠ a) (hxb : x ≠ b) : h x=0 := by
    rw [h₁,h₂] at hx
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr hxa))).resolve_left
      (sub_ne_zero.mpr hxb)
  have hc' := hh c hc hac hbc
  have hd' := hh d hd had hbd
  have h₃ (x : ℝ) : h x=(x-c)*(x+a+b+c-252) := by
    unfold h at hc' ⊢
    linear_combination hc'
  rw [h₃] at hd'
  have hs := (mul_eq_zero.mp hd').resolve_left (sub_ne_zero.mpr hcd)
  have h₄ (x : ℝ) : g x=(x-b)*(x-c)*(x-d) := by
    rw [h₂,h₃,show x+a+b+c-252=x-d by linarith only [hs],mul_assoc]
  constructor
  · intro u v
    by_cases hv : v=0
    · rw [hv];ring
    have he := h₁ (u/v)
    rw [hf,h₄] at he
    field_simp at he
    linear_combination he
  have he := h₄ a
  unfold g at he
  linear_combination he

end RealRoots

lemma comparison (r s u v : ℝ) (h : 1 ≤ |r-s|) (hv : 11 ≤ |v|) (hx : |u-r*v| ≤ 1) :
    |r-s| * |v| ≤ (11/10)*|u-s*v| ∧ |u-s*v| ≤ (11/10)* (|r-s| * |v|) := by
  have hp : 11 ≤ |r-s| * |v| :=
    (by simpa using mul_le_mul h hv (by norm_num) (abs_nonneg _))
  have ht := abs_sub_abs_le_abs_sub (u-s*v) ((r-s)*v)
  rw [show u-s*v-(r-s)*v=u-r*v by ring,abs_mul] at ht
  have ht' := abs_sub_abs_le_abs_sub ((r-s)*v) (u-s*v)
  rw [abs_sub_comm ((r-s)*v) (u-s*v),show u-s*v-(r-s)*v=u-r*v by ring,abs_mul] at ht'
  constructor <;> linarith

lemma multiply_three {a b c d e f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h₁ : a ≤ 11/10*d) (h₂ : b ≤ 11/10*e) (h₃ : c ≤ 11/10*f) :
    a*b*c ≤ (11/10)^3*(d*e*f) := by
  have hd := ha.trans h₁
  have he := hb.trans h₂
  exact (mul_le_mul (mul_le_mul h₁ h₂ hb hd) h₃ hc (mul_nonneg hd he)).trans_eq (by ring)

lemma gap (a b c d u v : ℝ) (h₁ : 1 ≤ |a-b|) (h₂ : 1 ≤ |a-c|) (h₃ : 1 ≤ |a-d|)
    (hv : 11 ≤ |v|) (hx : |u-a*v| ≤ 1) :
    (|(a-b)*(a-c)*(a-d)| * |u-a*v| * |v|^3) ≤
      (11/10)^3 * |(u-a*v)*(u-b*v)*(u-c*v)*(u-d*v)| ∧
    |(u-a*v)*(u-b*v)*(u-c*v)*(u-d*v)| ≤
      (11/10)^3 * (|(a-b)*(a-c)*(a-d)| * |u-a*v| * |v|^3) := by
  obtain ⟨hb,hb'⟩ := comparison a b u v h₁ hv hx
  obtain ⟨hc,hc'⟩ := comparison a c u v h₂ hv hx
  obtain ⟨hd,hd'⟩ := comparison a d u v h₃ hv hx
  simp only [abs_mul]
  constructor
  · have h := multiply_three (by positivity) (by positivity) (by positivity) hb hc hd
    linear_combination |u-a*v| * h
  have h := multiply_three (by positivity) (by positivity) (by positivity) hb' hc' hd'
  linear_combination |u-a*v| * h

set_option maxHeartbeats 1200000 in
lemma large_denominator (H : H2) (u v : ℤ)
    (he : u^4-252*u^3*v-570*u^2*v^2+7684*u*v^3+4961*v^4=1) : |v| ≤ 10^500 := by
  by_contra! hv
  have hv' : 11 ≤ |(v:ℝ)| := by
    have hh : (11:ℤ) ≤ |v| := (by decide +kernel : (11:ℤ) ≤ 10^500).trans hv.le
    exact_mod_cast hh
  let f : ℝ → ℝ := fun t => t^4-252*t^3-570*t^2+7684*t+4961
  have hf : ∀ t, f t=t^4-252*t^3-570*t^2+7684*t+4961 := fun _ => rfl
  obtain ⟨a,b,c,d,ha,ha',hb,hb',hc,hc',hd,hd',h₁,h₂,h₃,h₄⟩ := roots f hf
  have he' : (u:ℝ)^4-252*(u:ℝ)^3*v-570*(u:ℝ)^2*(v:ℝ)^2+
      7684*(u:ℝ)*(v:ℝ)^3+4961*(v:ℝ)^4=1 := by exact_mod_cast he
  have far (r s t w : ℝ) (hr : f r=0) (hs : f s=0) (ht : f t=0) (hw : f w=0)
      (h₁ : 1 ≤ |r-s|) (h₂ : 1 ≤ |r-t|) (h₃ : 1 ≤ |r-w|)
      (hst : t ≠ s) (hsw : w ≠ s) (htw : w ≠ t) : 1 < |(u:ℝ)-r*v| := by
    obtain ⟨hp,hder⟩ := factor f hf r s t w hr hs ht hw
      (by rintro rfl;norm_num at h₁) (by rintro rfl;norm_num at h₂)
      (by rintro rfl;norm_num at h₃) hst hsw htw
    by_contra! h
    have g := (gap r s t w (u:ℝ) (v:ℝ) h₁ h₂ h₃ hv' h).1
    rw [← hp,he',abs_one] at g
    have hh := H r hr u v hv
    rw [hder] at hh
    linarith only [hh,g]
  have hab : 1 ≤ |a-b| := (by linarith : 1 ≤ -(a-b)).trans (neg_le_abs _)
  have hac : 1 ≤ |a-c| := (by linarith : 1 ≤ -(a-c)).trans (neg_le_abs _)
  have had : 1 ≤ |a-d| := (by linarith : 1 ≤ -(a-d)).trans (neg_le_abs _)
  have hbc : 1 ≤ |b-c| := (by linarith : 1 ≤ -(b-c)).trans (neg_le_abs _)
  have hbd : 1 ≤ |b-d| := (by linarith : 1 ≤ -(b-d)).trans (neg_le_abs _)
  have hcd : 1 ≤ |c-d| := (by linarith : 1 ≤ -(c-d)).trans (neg_le_abs _)
  have ha₁ := far a b c d h₁ h₂ h₃ h₄ hab hac had (by linarith) (by linarith) (by linarith)
  have hb₁ := far b a c d h₂ h₁ h₃ h₄ (by rwa [abs_sub_comm]) hbc hbd
    (by linarith) (by linarith) (by linarith)
  have hc₁ := far c a b d h₃ h₁ h₂ h₄ (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm]) hcd
    (by linarith) (by linarith) (by linarith)
  have hd₁ := far d a b c h₄ h₁ h₂ h₃ (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])
    (by rwa [abs_sub_comm]) (by linarith) (by linarith) (by linarith)
  have ht := one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le
    (one_lt_mul_of_lt_of_le ha₁ hb₁.le) hc₁.le) hd₁.le
  have hh := (factor f hf a b c d h₁ h₂ h₃ h₄ (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)).1
  rw [← abs_mul,← abs_mul,← abs_mul,← hh,he',abs_one] at ht
  exact lt_irrefl _ ht

lemma small_mod (u v : ℤ) :
    let f := u^4-252*u^3*v-570*u^2*v^2+7684*u*v^3+4961*v^4
    f ≠ -1 ∧ (f=0 → (3:ℤ) ∣ u ∧ (3:ℤ) ∣ v) := by
  have test : ∀ i j : Fin 12,
      let x := (i.val:ℤ)
      let y := (j.val:ℤ)
      let z := x^4-252*x^3*y-570*x^2*y^2+7684*x*y^3+4961*y^4
      z%12 ≠ 11 ∧ (z%12=0 → (3:ℤ) ∣ x ∧ (3:ℤ) ∣ y) := by decide +kernel
  let i : Fin 12 := ⟨(u%12).toNat,by omega⟩
  let j : Fin 12 := ⟨(v%12).toNat,by omega⟩
  have hi : (i.val:ℤ) ≡ u [ZMOD 12] := by
    rw [show (i.val:ℤ)=u%12 by dsimp [i];omega]
    exact Int.mod_modEq _ _
  have hj : (j.val:ℤ) ≡ v [ZMOD 12] := by
    rw [show (j.val:ℤ)=v%12 by dsimp [j];omega]
    exact Int.mod_modEq _ _
  have hm := (((((hi.pow 4).sub (((hi.pow 3).mul_left 252).mul hj)).sub
    (((hi.pow 2).mul_left 570).mul (hj.pow 2))).add
    ((hi.mul_left 7684).mul (hj.pow 3))).add ((hj.pow 4).mul_left 4961))
  obtain ⟨hx,hy⟩ := test i j
  dsimp only
  constructor
  · intro h
    rw [h] at hm
    exact hx hm
  intro h
  rw [h] at hm
  obtain ⟨h₁,h₂⟩ := hy hm
  exact ⟨Int.modEq_zero_iff_dvd.mp ((hi.symm.of_dvd (by decide : (3:ℤ) ∣ 12)).trans
      (Int.modEq_zero_iff_dvd.mpr h₁)),
    Int.modEq_zero_iff_dvd.mp ((hj.symm.of_dvd (by decide : (3:ℤ) ∣ 12)).trans
      (Int.modEq_zero_iff_dvd.mpr h₂))⟩

lemma integral_gap (h : OMA.R_arxiv_1801_04770_R2_H1_R3_H3_R1.H2)
    (u v : ℤ) (hv : v ≠ 0) :
    2 ≤ |u^4-252*u^3*v-570*u^2*v^2+7684*u*v^3+4961*v^4| := by
  by_contra! ha
  obtain ⟨hl,hu⟩ := abs_lt.mp ha
  obtain ⟨hn,hz⟩ := small_mod u v
  rcases (by omega :
      u^4-252*u^3*v-570*u^2*v^2+7684*u*v^3+4961*v^4=0 ∨
      u^4-252*u^3*v-570*u^2*v^2+7684*u*v^3+4961*v^4=1) with he|he
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hz he
    rw [ha,hb] at he
    have hh := integral_gap h a b (by omega)
    rw [show a^4-252*a^3*b-570*a^2*b^2+7684*a*b^3+4961*b^4=0 by
      linarith only [he]] at hh
    norm_num at hh
  let X := u^2+u*v+32*v^2
  let z : (QuadraticAlgebra ℤ (-32) 1) := ⟨u,v⟩
  let Y := 1+64*(z^4).im
  have hs : 1 ≤ v^2 := by have := sq_pos_of_ne_zero hv;omega
  have hx : 1 < X := by unfold X;nlinarith only [hs,sq_nonneg (2*u+v)]
  have ht : 128*X^4-127*Y^2=1 := restore u v he
  apply h X.toNat Y.natAbs (by omega)
  zify
  rw [sq_abs,Int.toNat_of_nonneg (by omega : 0 ≤ X)]
  linarith only [ht]
termination_by v.natAbs
decreasing_by omega

set_option maxHeartbeats 2000000 in
/-- The small and large conditions are necessary as well. -/
theorem converse (h : OMA.R_arxiv_1801_04770_R2_H1_R3_H3_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro u v he _
    by_contra hv
    have ht := integral_gap h u v hv
    rw [he,abs_one] at ht
    omega
  intro r hr u v hv
  have hv' : 11 ≤ |(v:ℝ)| := by
    have hh : (11:ℤ) ≤ |v| := (by decide +kernel : (11:ℤ) ≤ 10^500).trans hv.le
    exact_mod_cast hh
  let f : ℝ → ℝ := fun t => t^4-252*t^3-570*t^2+7684*t+4961
  have hf : ∀ t, f t=t^4-252*t^3-570*t^2+7684*t+4961 := fun _ => rfl
  obtain ⟨a,b,c,d,ha,ha',hb,hb',hc,hc',hd,hd',h₁,h₂,h₃,h₄⟩ := roots f hf
  have hbnd : (2:ℝ) ≤ |(u:ℝ)^4-252*(u:ℝ)^3*v-570*(u:ℝ)^2*(v:ℝ)^2+
      7684*(u:ℝ)*(v:ℝ)^3+4961*(v:ℝ)^4| := by
    have hv0 : v ≠ 0 := by rintro rfl;norm_num at hv'
    exact_mod_cast integral_gap h u v hv0
  have far (s t w : ℝ) (hs : f s=0) (ht : f t=0) (hw : f w=0)
      (h₁ : 1 ≤ |r-s|) (h₂ : 1 ≤ |r-t|) (h₃ : 1 ≤ |r-w|)
      (hst : t ≠ s) (hsw : w ≠ s) (htw : w ≠ t) :
      3 < 2 * |4*r^3-756*r^2-1140*r+7684| * |(u:ℝ)-r*v| * |(v:ℝ)|^3 := by
    obtain ⟨hp,hder⟩ := factor f hf r s t w hr hs ht hw
      (by rintro rfl;norm_num at h₁) (by rintro rfl;norm_num at h₂)
      (by rintro rfl;norm_num at h₃) hst hsw htw
    rw [hder]
    by_contra! hn
    have hx : |(u:ℝ)-r*v| ≤ 1 := by
      have hD : 1 ≤ |(r-s)*(r-t)*(r-w)| := by
        rw [abs_mul,abs_mul]
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₁ h₂) h₃
      have hv3 : 2 ≤ |(v:ℝ)|^3 := by
        have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 11) hv' 3
        linarith only [hb]
      by_contra! hu
      have hh := mul_le_mul (mul_le_mul_of_nonneg_left hD (by norm_num : (0:ℝ) ≤ 2))
        hu.le (by norm_num) (by positivity)
      have hm := mul_le_mul hh hv3 (by norm_num) (by positivity)
      linarith only [hn,hm]
    have hg := (gap r s t w (u:ℝ) (v:ℝ) h₁ h₂ h₃ hv' hx).2
    rw [← hp] at hg
    linarith only [hg,hbnd,hn]
  have hfac := (factor f hf a b c d h₁ h₂ h₃ h₄ (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)).1 r 1
  norm_num at hfac
  rw [hr] at hfac
  have hor : r=a ∨ r=b ∨ r=c ∨ r=d := by
    have := hfac.symm
    simp only [mul_eq_zero,sub_eq_zero] at this
    tauto
  rcases hor with hr'|hr'|hr'|hr' <;> subst r
  · apply far b c d h₂ h₃ h₄ <;> first | linarith | exact le_trans (by linarith) (neg_le_abs _)
  · apply far a c d h₁ h₃ h₄ <;> first | linarith | exact le_trans (by linarith) (le_abs_self _) | exact le_trans (by linarith) (neg_le_abs _)
  · apply far a b d h₁ h₂ h₄ <;> first | linarith | exact le_trans (by linarith) (le_abs_self _) | exact le_trans (by linarith) (neg_le_abs _)
  apply far a b c h₁ h₂ h₃ <;> first | linarith | exact le_trans (by linarith) (le_abs_self _)


theorem main : H1 → H2 → OMA.R_arxiv_1801_04770_R2_H1_R3_H3_R1_H2_R1.H2 := by
  intro small height
  apply OMA.R_arxiv_1801_04770_R2_H1_R3_H3_R1_H2_R1.converse
  intro x y hx he
  obtain ⟨u,v,hu,hx'⟩ := quartic_form hx he
  have hv := small u v hu (large_denominator height u v hu)
  subst v
  simp at hu hx'
  have : 1 < (x:ℤ) := by exact_mod_cast hx
  have hh : (u^2)^2=1 := by rw [← pow_mul];exact hu
  nlinarith only [hh,this,hx']

end OMA.R_arxiv_1801_04770_R2_H1_R3_H3_R1_H2_R1_H2_R1
