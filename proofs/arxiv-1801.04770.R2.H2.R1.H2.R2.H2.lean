import OMAReductions.R_arxiv_1801_04770_R2_H2_R1_H2_R2
import Mathlib

/-!
# One binary cubic at discriminant -255

The initial lattice estimate yields up to 19 possible positive
multipliers. An exact enumeration, followed by a denominator lemma
in the quadratic order, leaves just one binary cubic with right side
one. We prove that the integral point can also be recovered.

Separate finite denominators from an effective approximation
question at three real algebraic numbers. The two cutoffs coincide.
Lower and upper bounds on the divided differences give constants
for which the converse holds too. Every failure makes an integer
nonzero with absolute value below two. Its sign can be reversed.
-/

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/385668
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383020 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382749
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382899
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/88216 (by @lettucrisp)

namespace OMA.R_arxiv_1801_04770_R2_H2_R1_H2_R2_H2_R1
open QuadraticAlgebra OMA.R_arxiv_1801_04770_R2_H2_R1_H2_R2

/-- A finite Thue equation check. Unimodular changes of coordinates
allow whole intervals to be excluded by signs of four coefficients. -/
def H1 : Prop :=
  ∀ u v : ℤ, u^3+96*u^2*v+12*u*v^2-127*v^3=1 → |v| ≤ 10^500 → v=0

/-- An explicit lower bound on the distance to any of three roots. -/
def H2 : Prop :=
  ∀ r : ℝ, r^3+96*r^2+12*r-127=0 →
    ∀ u v : ℤ, 10^500 < |v| → 1 < (if r < -90 then (8000:ℝ) else 160)*|r-(u:ℝ)/(v:ℝ)| * |(v:ℝ)|^3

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


variable {K : ℕ}

lemma trace_norm (α : QuadraticAlgebra ℤ (-(K:ℤ)) 1) :
    (2*α.re+α.im)^2+(4*(K:ℤ)-1)*α.im^2 = 4*α.norm := by
  rw [norm_def];ring

lemma conjugate_data (α : QuadraticAlgebra ℤ (-(K:ℤ)) 1)
    (ha : 2*α.re+α.im=1) : IsCoprime α (star α) := by
  refine ⟨1,1,?_⟩
  ext <;> simp;linarith

/-- Both coordinates of the product vanish modulo X as soon as
the second does, under the trace and norm assumptions. -/
lemma product_coords (α : QuadraticAlgebra ℤ (-(K:ℤ)) 1)
    (ha : 2*α.re+α.im=1) (X u v : ℤ) (hn : X ∣ α.norm)
    (hl : X ∣ v*α.re-α.im*u) :
    let η : QuadraticAlgebra ℤ (-(K:ℤ)) 1 := ⟨u,v⟩
    algebraMap ℤ _ X ∣ η*star α ∧ X ∣ η.norm := by
  let η : QuadraticAlgebra ℤ (-(K:ℤ)) 1 := ⟨u,v⟩
  have him : (η*star α).im = v*α.re-α.im*u := by
    simp only [η,im_mul,re_star,im_star];ring
  have hre : (η*star α).re = (2*u+v)*α.norm +
      (2*(K:ℤ)*α.im-α.re-α.im)*(v*α.re-α.im*u) := by
    simp only [η,re_mul,re_star,im_star,norm_def]
    linear_combination -(u*(α.re+α.im)+(K:ℤ)*v*α.im)*ha
  have hr : X ∣ (η*star α).re := by
    rw [hre]
    exact dvd_add (dvd_mul_of_dvd_right hn _) (dvd_mul_of_dvd_right hl _)
  have hi : X ∣ (η*star α).im := him.symm ▸ hl
  refine ⟨algebraMap_dvd_iff.mpr ⟨hr,hi⟩,?_⟩
  have hη : η.norm = (2*u+v)*(η*star α).re + (u+2*(K:ℤ)*v)*(η*star α).im := by
    simp only [η,norm_def,re_mul,im_mul,re_star,im_star]
    linear_combination -(u^2+u*v+(K:ℤ)*v^2)*ha
  change X ∣ η.norm
  rw [hη]
  exact dvd_add (dvd_mul_of_dvd_right hr _) (dvd_mul_of_dvd_right hi _)

lemma residual {X c M : ℤ} {p : ℕ}
    (hX : 0 < X) (hp : 0 < p) (hM : 0 < M)
    (α η : QuadraticAlgebra ℤ (-(K:ℤ)) 1) (ha : 2*α.re+α.im=1)
    (hn : α.norm=M*X^p) (hη : η.norm=c*X)
    (hl : algebraMap ℤ _ X ∣ η*star α) :
    ∃ δ : QuadraticAlgebra ℤ (-(K:ℤ)) 1, δ.norm=M*c^p ∧
      η^p*star δ = algebraMap ℤ _ (c^p)*α := by
  let C := algebraMap ℤ (QuadraticAlgebra ℤ (-(K:ℤ)) 1)
  have he : α*star α = C M * (C X)^p := by
    unfold C
    rw [← algebraMap_norm_eq_mul_star,hn,map_mul,map_pow]
  obtain ⟨δ,hδ⟩ := clear_power hp α (star α) (C X) η (conjugate_data α ha)
    (by rw [he];exact dvd_mul_left _ _) hl
  have hδ' : η^p*star α = algebraMap ℤ _ (X^p)*δ := by rw [map_pow]; exact hδ
  have hprod : α*δ = C M * η^p := by
    apply scalar_cancel (pow_ne_zero p hX.ne')
    rw [map_pow]
    change (C X)^p*(α*δ) = (C X)^p*(C M*η^p)
    linear_combination -(α)*hδ + η^p*he
  have h := congrArg QuadraticAlgebra.norm hδ'
  rw [map_mul,map_pow,QuadraticAlgebra.norm_star,hn,hη,mul_pow,map_mul,
    QuadraticAlgebra.norm_algebraMap] at h
  have hv : δ.norm=M*c^p := by
    apply mul_left_cancel₀ (show (X^p)^2 ≠ 0 by positivity)
    linarith only [h]
  refine ⟨δ,hv,?_⟩
  apply scalar_cancel hM.ne'
  unfold C at hprod
  rw [← mul_assoc,← hprod,mul_assoc,← algebraMap_norm_eq_mul_star,hv,map_mul,mul_comm α,mul_assoc]


end Algebra

/-- Removing one prime from a putative denominator. This includes
the primes 3, 5 and 17 that ramify in the discriminant. -/
lemma prime_scale {p : ℕ} (hp : p.Prime) (z : (QuadraticAlgebra ℤ (-((64:ℕ):ℤ)) 1))
    (hd : algebraMap ℤ _ ((p:ℤ)^3) ∣ z^3) :
    algebraMap ℤ _ (p:ℤ) ∣ z := by
  have hpi := Nat.prime_iff_prime_int.mp hp
  have hns : ¬(p:ℤ)^2 ∣ (255:ℤ) := by
    intro h
    have hs : Squarefree (255:ℕ) := by decide +kernel
    rw [sq] at h
    exact Nat.squarefree_iff_prime_squarefree.mp hs p hp (by exact_mod_cast h)
  have hn : (p:ℤ)^2 ∣ z.norm := by
    obtain ⟨a,ha⟩ := hd
    have h := congrArg QuadraticAlgebra.norm ha
    rw [map_pow,map_mul,QuadraticAlgebra.norm_algebraMap] at h
    rw [show ((p:ℤ)^3)^2=((p:ℤ)^2)^3 by ring] at h
    exact (Int.pow_dvd_pow_iff (by decide : (3:ℕ)≠0)).mp ⟨_,h⟩
  have hn1 := dvd_trans (dvd_pow_self (p:ℤ) (by decide : (2:ℕ)≠0)) hn
  have hp3 := dvd_pow_self (p:ℤ) (by decide : (3:ℕ)≠0)
  obtain ⟨hr,hi⟩ := algebraMap_dvd_iff.mp hd
  have ht : (p:ℤ) ∣ 2*z.re+z.im := by
    apply hpi.dvd_of_dvd_pow (n:=3)
    have he : (2*z.re+z.im)^3 =
        (2*(z^3).re+(z^3).im)+3*(2*z.re+z.im)*z.norm := by
      simp [pow_succ,norm_def]
      ring
    rw [he]
    exact dvd_add (dvd_trans hp3 (dvd_add (dvd_mul_of_dvd_right hr 2) hi))
      (dvd_mul_of_dvd_right hn1 _)
  have hb : (p:ℤ) ∣ z.im := by
    have he : z.im^2*255^1=4*z.norm-(2*z.re+z.im)^2 := by rw [norm_def];norm_num;ring
    apply hpi.dvd_of_pow_dvd_pow_mul_pow_of_square_not_dvd (n:=1) _ hns
    rw [he]
    exact dvd_sub (dvd_mul_of_dvd_right hn _) (pow_dvd_pow_of_dvd ht 2)
  have ha : (p:ℤ) ∣ z.re := by
    apply hpi.dvd_of_dvd_pow (n:=2)
    rw [show z.re^2=z.norm-z.im*(z.re+64*z.im) by rw [norm_def];norm_num;ring]
    exact dvd_sub hn1 (dvd_mul_of_dvd_left hb _)
  exact algebraMap_dvd_iff.mpr ⟨ha,hb⟩

/-- An integral cube in the fraction field has an integral cube root
when the root already belongs to that field. -/
lemma scale_nat (n : ℕ) (hn : 0 < n) (z a : (QuadraticAlgebra ℤ (-((64:ℕ):ℤ)) 1))
    (he : z^3=algebraMap ℤ _ ((n:ℤ)^3)*a) : ∃ w : (QuadraticAlgebra ℤ (-((64:ℕ):ℤ)) 1), w^3=a := by
  induction n using Nat.strong_induction_on generalizing z with
  | h n ih =>
    by_cases h : n=1
    · exact ⟨z,by simpa [h] using he⟩
    obtain ⟨p,hp,m,hm⟩ := Nat.exists_prime_and_dvd h
    have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm;omega)
    have hm1 : m < n := by rw [hm];exact lt_mul_of_one_lt_left hm0 hp.one_lt
    rw [hm,Nat.cast_mul,mul_pow,map_mul,mul_assoc] at he
    obtain ⟨w,hw⟩ := prime_scale hp z ⟨_,he⟩
    rw [hw,mul_pow,← map_pow] at he
    exact ih m hm1 hm0 w (scalar_cancel (pow_ne_zero 3 (by exact_mod_cast hp.ne_zero)) he)

lemma scale {c : ℤ} (hc : 1 ≤ c) (z a : (QuadraticAlgebra ℤ (-((64:ℕ):ℤ)) 1))
    (he : z^3=algebraMap ℤ _ (c^3)*a) : ∃ w : (QuadraticAlgebra ℤ (-((64:ℕ):ℤ)) 1), w^3=a :=
  scale_nat c.toNat (by omega) z a (by rw [Int.toNat_of_nonneg (by omega : 0≤c)];exact he)

/- The norm form gives |Im δ| ≤ 10 in the basis (1,ω).
The trace up to sign is then a prescribed square root. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma residual_table :
    ∀ i : Fin 19, ∀ k : Fin 21, ∀ j : Bool,
      let c := (i.val:ℤ)+1
      let y := (k.val:ℤ)-10
      let w := Int.sqrt (4*c^3-255*y^2)
      let x := ((if j then w else -w)-y)/2
      x^2+x*y+64*y^2=c^3 →
      x = 1 ∧ y = 0 ∨
      x = -1 ∧ y = 0 ∨
      x = 8 ∧ y = 0 ∨
      x = -8 ∧ y = 0 ∨
      x = 27 ∧ y = 0 ∨
      x = -27 ∧ y = 0 ∨
      x = 64 ∧ y = 0 ∨
      x = -64 ∧ y = 0 ∨
      x = 0 ∧ y = 1 ∨
      x = 1 ∧ y = -1 ∨
      x = 0 ∧ y = -1 ∨
      x = -1 ∧ y = 1 ∨
      x = 63 ∧ y = 1 ∨
      x = 64 ∧ y = -1 ∨
      x = -63 ∧ y = -1 ∨
      x = -64 ∧ y = 1 ∨
      x = 0 ∧ y = 8 ∨
      x = 8 ∧ y = -8 ∨
      x = 0 ∧ y = -8 ∨
      x = -8 ∧ y = 8 ∨
      x = 17 ∧ y = 10 ∨
      x = 27 ∧ y = -10 ∨
      x = -17 ∧ y = -10 ∨
      x = -27 ∧ y = 10 := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma twist {c : ℤ} (hc : 1 ≤ c) (hle : c ≤ 19)
    (δ : (QuadraticAlgebra ℤ (-((64:ℕ):ℤ)) 1)) (hn : δ.norm=c^3) :
    ∃ γ : (QuadraticAlgebra ℤ (-((64:ℕ):ℤ)) 1), γ^3 = star δ ∨ γ^3 = star δ * ⟨0,1⟩ ∨ γ^3 = star δ * ⟨1,-1⟩ := by
  obtain ⟨x,y⟩ := δ
  have he : x^2+x*y+64*y^2=c^3 := by
    rw [← hn,norm_def]
    norm_num
    ring
  have hu := pow_le_pow_left₀ (by omega : 0 ≤ c) hle 3
  have ht : (2*x+y)^2+255*y^2 ≤ 4*19^3 := by nlinarith only [he,hu]
  have hy : -10 ≤ y ∧ y ≤ 10 := by
    constructor <;> by_contra! hh <;> nlinarith [sq_nonneg (2*x+y)]
  let j := decide (0 ≤ 2*x+y)
  have hx : ((if j then Int.sqrt (4*c^3-255*y^2) else -Int.sqrt (4*c^3-255*y^2))-y)/2=x := by
    rw [show 4*c^3-255*y^2 = (2*x+y)*(2*x+y) by linear_combination -4*he, Int.sqrt_eq]
    simp only [j,decide_eq_true_eq]
    split <;> omega
  have hs := residual_table ⟨(c-1).toNat,by omega⟩ ⟨(y+10).toNat,by omega⟩ j
  dsimp only at hs
  rw [show (((c-1).toNat:ℕ):ℤ)+1=c by omega,
      show (((y+10).toNat:ℕ):ℤ)-10=y by omega,hx] at hs
  rcases hs he with ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩
  · refine ⟨⟨1,0⟩,.inl ?_⟩
    ext <;> norm_num [pow_succ]
  · refine ⟨⟨-1,0⟩,.inl ?_⟩
    ext <;> norm_num [pow_succ]
  · refine ⟨⟨2,0⟩,.inl ?_⟩
    ext <;> norm_num [pow_succ]
  · refine ⟨⟨-2,0⟩,.inl ?_⟩
    ext <;> norm_num [pow_succ]
  · refine ⟨⟨3,0⟩,.inl ?_⟩
    ext <;> norm_num [pow_succ]
  · refine ⟨⟨-3,0⟩,.inl ?_⟩
    ext <;> norm_num [pow_succ]
  · refine ⟨⟨4,0⟩,.inl ?_⟩
    ext <;> norm_num [pow_succ]
  · refine ⟨⟨-4,0⟩,.inl ?_⟩
    ext <;> norm_num [pow_succ]
  · refine ⟨⟨4,0⟩,.inr (.inl ?_)⟩
    ext <;> norm_num [pow_succ]
  · refine ⟨⟨4,0⟩,.inr (.inr ?_)⟩
    ext <;> norm_num [pow_succ]
  · refine ⟨⟨-4,0⟩,.inr (.inl ?_)⟩
    ext <;> norm_num [pow_succ]
  · refine ⟨⟨-4,0⟩,.inr (.inr ?_)⟩
    ext <;> norm_num [pow_succ]
  · refine ⟨⟨0,-1⟩,.inr (.inl ?_)⟩
    ext <;> norm_num [pow_succ]
  · refine ⟨⟨-1,1⟩,.inr (.inr ?_)⟩
    ext <;> norm_num [pow_succ]
  · refine ⟨⟨0,1⟩,.inr (.inl ?_)⟩
    ext <;> norm_num [pow_succ]
  · refine ⟨⟨1,-1⟩,.inr (.inr ?_)⟩
    ext <;> norm_num [pow_succ]
  · refine ⟨⟨8,0⟩,.inr (.inl ?_)⟩
    ext <;> norm_num [pow_succ]
  · refine ⟨⟨8,0⟩,.inr (.inr ?_)⟩
    ext <;> norm_num [pow_succ]
  · refine ⟨⟨-8,0⟩,.inr (.inl ?_)⟩
    ext <;> norm_num [pow_succ]
  · refine ⟨⟨-8,0⟩,.inr (.inr ?_)⟩
    ext <;> norm_num [pow_succ]
  · refine ⟨⟨3,1⟩,.inr (.inr ?_)⟩
    ext <;> norm_num [pow_succ]
  · refine ⟨⟨4,-1⟩,.inr (.inl ?_)⟩
    ext <;> norm_num [pow_succ]
  · refine ⟨⟨-3,-1⟩,.inr (.inr ?_)⟩
    ext <;> norm_num [pow_succ]
  · refine ⟨⟨-4,1⟩,.inr (.inl ?_)⟩
    ext <;> norm_num [pow_succ]


section Descent

lemma reduce_norm {X : ℕ} (hX : 0 < X) (α : (QuadraticAlgebra ℤ (-((64:ℕ):ℤ)) 1))
    (ha : 2*α.re+α.im=1) (hn : α.norm=(X:ℤ)^3) :
    ∃ c : ℤ, 1 ≤ c ∧ c ≤ 19 ∧ ∃ η δ : (QuadraticAlgebra ℤ (-((64:ℕ):ℤ)) 1), δ.norm=c^3 ∧
      η^3*star δ=algebraMap ℤ _ (c^3)*α := by
  obtain ⟨u,v,hne,hu,hv,hl⟩ := line_point X (Nat.sqrt 64) hX (by decide +kernel) α.re α.im
  let η : (QuadraticAlgebra ℤ (-((64:ℕ):ℤ)) 1) := ⟨u,v⟩
  have hn' : (X:ℤ) ∣ α.norm := by rw [hn];exact dvd_pow_self _ (by decide : (3:ℕ) ≠ 0)
  obtain ⟨hprod,c,hc⟩ := product_coords (K:=64) α ha X u v hn' hl
  have hη : η.norm=c*X := hc.trans (mul_comm _ _)
  have hb := norm_bounds 64 (by decide) X u v hne hu hv
  have hz : u^2+u*v+((64:ℕ):ℤ)*v^2=c*X := by
    rw [← hη]
    dsimp only [η,norm_def]
    ring
  rw [hz] at hb
  have hx : (0:ℤ) < X := by exact_mod_cast hX
  have hpos := pos_of_mul_pos_left hb.1 hx.le
  have hle := le_of_mul_le_mul_right hb.2 hx
  obtain ⟨δ,hδ,he⟩ := residual (K:=64) hx (by decide : 0 < (3:ℕ)) (by decide : (0:ℤ) < 1)
    α η ha (by simpa using hn) hη hprod
  exact ⟨c,by omega,by rw [show Nat.sqrt 64 = 8 by decide +kernel] at hle;norm_num at hle;exact hle,
    η,δ,by simpa using hδ,he⟩

lemma orient {X : ℕ} (hX : 0 < X) (α : (QuadraticAlgebra ℤ (-((64:ℕ):ℤ)) 1))
    (ha : 2*α.re+α.im=1) (hn : α.norm=(X:ℤ)^3) :
    ∃ β z : (QuadraticAlgebra ℤ (-((64:ℕ):ℤ)) 1), 2*β.re+β.im=1 ∧ β.norm=(X:ℤ)^3 ∧ z^3=β*⟨0,1⟩ := by
  obtain ⟨c,hc,hle,η,δ,hδ,he⟩ := reduce_norm hX α ha hn
  obtain ⟨γ,hg⟩ := twist hc hle δ hδ
  have aux (ε : (QuadraticAlgebra ℤ (-((64:ℕ):ℤ)) 1)) (h : γ^3=star δ*ε) : ∃ z : (QuadraticAlgebra ℤ (-((64:ℕ):ℤ)) 1), z^3=α*ε :=
    scale hc (η*γ) (α*ε) (by rw [mul_pow,h,← mul_assoc,he,mul_assoc])
  rcases hg with hg|hg|hg
  · obtain ⟨z,hz⟩ := aux 1 (by rwa [mul_one])
    rw [mul_one] at hz
    exact (trace_not_cube (K:=64) (by decide) ha z (Associated.of_eq hz)).elim
  · obtain ⟨z,hz⟩ := aux _ hg
    exact ⟨α,z,ha,hn,hz⟩
  obtain ⟨z,hz⟩ := aux _ hg
  refine ⟨star α,star z,?_,by rw [QuadraticAlgebra.norm_star,hn],?_⟩
  · rw [re_star,im_star];linarith
  rw [← star_pow,hz,star_mul,show star (⟨1,-1⟩ : (QuadraticAlgebra ℤ (-((64:ℕ):ℤ)) 1)) = ⟨0,1⟩ by ext <;> norm_num,mul_comm]

lemma extract (β z : (QuadraticAlgebra ℤ (-((64:ℕ):ℤ)) 1)) (ht : 2*β.re+β.im=1)
    {X : ℕ} (hn : β.norm=(X:ℤ)^3) (hz : z^3=β*⟨0,1⟩) :
    ∃ u v : ℤ, u^3+96*u^2*v+12*u*v^2-127*v^3=1 ∧ (X:ℤ)=4*u^2+u*v+16*v^2 := by
  have h₁ := congrArg QuadraticAlgebra.re hz
  have h₂ := congrArg QuadraticAlgebra.im hz
  simp [pow_succ] at h₁ h₂
  have hd : (4:ℤ) ∣ z.re := by
    apply (Int.pow_dvd_pow_iff (by decide : (3:ℕ)≠0)).mp
    refine ⟨3*z.re*z.im^2+z.im^3-β.im,?_⟩
    linear_combination h₁
  obtain ⟨u,hu⟩ := hd
  refine ⟨u,z.im,?_,?_⟩
  · rw [hu] at h₁ h₂
    apply mul_left_cancel₀ (show (64:ℤ) ≠ 0 by decide)
    linear_combination h₁+128*h₂+64*ht
  have he := congrArg QuadraticAlgebra.norm hz
  rw [map_pow,map_mul,hn,show z.norm = 4*(4*u^2+u*z.im+16*z.im^2) by
    rw [norm_def,hu];norm_num;ring,
    show (⟨0,1⟩ : (QuadraticAlgebra ℤ (-((64:ℕ):ℤ)) 1)).norm=64 by norm_num [norm_def],mul_pow] at he
  apply (show Odd (3:ℕ) by decide).pow_injective
  linarith only [he]

end Descent

/-- Separate the three roots by intervals on which the divided
difference has absolute value at least 8000 or 160. -/
lemma nearby (t : ℝ) (h : |t^3+96*t^2+12*t-127| ≤ 1) :
    ∃ r : ℝ, r^3+96*r^2+12*r-127=0 ∧
      (if r < -90 then (8000:ℝ) else 160)*|r-t| ≤ |t^3+96*t^2+12*t-127| := by
  let f := fun r : ℝ => r^3+96*r^2+12*r-127
  have hf : Continuous f := by unfold f;fun_prop
  have use_root (r : ℝ) (hr : f r=0)
      (hd : (if r < -90 then (8000:ℝ) else 160) ≤ |t^2+t*r+r^2+96*(t+r)+12|) :
      (if r < -90 then (8000:ℝ) else 160)*|r-t| ≤ |t^3+96*t^2+12*t-127| := by
    have he : t^3+96*t^2+12*t-127=(t^2+t*r+r^2+96*(t+r)+12)*(t-r) := by
      unfold f at hr
      linear_combination hr
    rw [he,abs_mul,abs_sub_comm r t]
    exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have ht : -96 ≤ t := by
    by_contra! he
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (by linarith : t+96 ≤ 0)]
  by_cases h₁ : t ≤ -95
  · obtain ⟨r,⟨hr,hr'⟩,he⟩ := intermediate_value_Icc (show (-96:ℝ) ≤ -95 by norm_num)
      hf.continuousOn (show (0:ℝ) ∈ Set.Icc (f (-96)) (f (-95)) by norm_num [f,Set.mem_Icc])
    refine ⟨r,he,use_root r he (le_trans ?_ (le_abs_self _))⟩
    rw [if_pos (by linarith : r < -90)]
    nlinarith [sq_nonneg (t-r),sq_nonneg (t+95),sq_nonneg (r+95),
      mul_nonneg_of_nonpos_of_nonpos (by linarith : t+95≤0) (by linarith : r+95≤0)]
  have h₂ : -2 ≤ t := by
    by_contra! hm
    by_cases hs : t ≤ -40
    · nlinarith [mul_nonneg (sq_nonneg t) (by linarith : 0 ≤ t+95),sq_nonneg (t+40)]
    nlinarith [mul_nonneg (sq_nonneg t) (by linarith : 0 ≤ t+40),sq_nonneg (t+2)]
  by_cases h₃ : t ≤ -1
  · obtain ⟨r,⟨hr,hr'⟩,he⟩ := intermediate_value_Icc' (show (-2:ℝ) ≤ -1 by norm_num)
      hf.continuousOn (show (0:ℝ) ∈ Set.Icc (f (-1)) (f (-2)) by norm_num [f,Set.mem_Icc])
    refine ⟨r,he,use_root r he (le_trans ?_ (neg_le_abs _))⟩
    rw [if_neg (by linarith : ¬r < -90)]
    nlinarith [sq_nonneg (t-r),mul_nonpos_of_nonneg_of_nonpos
      (by linarith : 0 ≤ t+2) (by linarith : t+1 ≤ 0),
      mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ r+2) (by linarith : r+1 ≤ 0)]
  have h₄ : 1 ≤ t := by
    by_contra! hh
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (by linarith : t-1 ≤ 0),
      mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ t+1) (by linarith : t-1 ≤ 0)]
  have h₅ : t ≤ 2 := by
    by_contra! hh
    nlinarith [mul_nonneg (sq_nonneg t) (by linarith : 0 ≤ t-2),sq_nonneg (t-2)]
  obtain ⟨r,⟨hr,_⟩,he⟩ := intermediate_value_Icc (show (1:ℝ) ≤ 2 by norm_num)
    hf.continuousOn (show (0:ℝ) ∈ Set.Icc (f 1) (f 2) by norm_num [f,Set.mem_Icc])
  refine ⟨r,he,use_root r he (le_trans ?_ (le_abs_self _))⟩
  rw [if_neg (by linarith : ¬r < -90)]
  nlinarith [sq_nonneg (t+r),sq_nonneg t,sq_nonneg r]

lemma bounded (H : H2) (u v : ℤ) (he : u^3+96*u^2*v+12*u*v^2-127*v^3=1) :
    |v| ≤ 10^500 := by
  by_contra! hv
  have hv0 : v ≠ 0 := fun h => by rw [h,abs_zero] at hv; exact (by positivity : (0:ℤ) ≤ 10^500).not_gt hv
  have hz : (v:ℝ) ≠ 0 := by exact_mod_cast hv0
  let t := (u:ℝ)/v
  have ht : t^3+96*t^2+12*t-127 = 1/(v:ℝ)^3 := by
    unfold t
    have he' : (u:ℝ)^3+96*(u:ℝ)^2*v+12*(u:ℝ)*v^2-127*(v:ℝ)^3=1 := by exact_mod_cast he
    field_simp
    linear_combination he'
  have hsize : (1:ℝ) ≤ |(v:ℝ)| := by
    have hh : (1:ℤ) ≤ |v| := by have := abs_pos.mpr hv0;omega
    exact_mod_cast hh
  have hc := one_le_pow₀ hsize (n:=3)
  have heq : |t^3+96*t^2+12*t-127| * |(v:ℝ)|^3=1 := by
    rw [ht,abs_div,abs_one,abs_pow,div_mul_cancel₀ _ (by positivity)]
  obtain ⟨r,hr,hd⟩ := nearby t (by
    nlinarith only [heq,mul_le_mul_of_nonneg_left hc (abs_nonneg (t^3+96*t^2+12*t-127))])
  have hu := H r hr u v hv
  exact hu.not_ge ((mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ |(v:ℝ)|^3)).trans heq.le)

lemma nonsplit (u v : ℤ) (hv : v ≠ 0) : u^3+96*u^2*v+12*u*v^2-127*v^3 ≠ 0 := by
  intro he
  have table : ∀ i j : Fin 7,
      let x := (i.val:ℤ)
      let y := (j.val:ℤ)
      (x^3+96*x^2*y+12*x*y^2-127*y^3)%7=0 → x=0 ∧ y=0 := by decide
  let i : Fin 7 := ⟨(u%7).toNat,by omega⟩
  let j : Fin 7 := ⟨(v%7).toNat,by omega⟩
  have hi : (i.val:ℤ) ≡ u [ZMOD 7] := by
    rw [show (i.val:ℤ)=u%7 by dsimp [i];omega]
    exact Int.mod_modEq _ _
  have hj : (j.val:ℤ) ≡ v [ZMOD 7] := by
    rw [show (j.val:ℤ)=v%7 by dsimp [j];omega]
    exact Int.mod_modEq _ _
  have hm := ((((hi.pow 3).add (((hi.pow 2).mul_left 96).mul hj)).add
    ((hi.mul_left 12).mul (hj.pow 2))).sub ((hj.pow 3).mul_left 127))
  rw [he] at hm
  obtain ⟨h₁,h₂⟩ := table i j hm
  rw [h₁] at hi
  rw [h₂] at hj
  obtain ⟨a,ha⟩ := Int.modEq_zero_iff_dvd.mp hi.symm
  obtain ⟨b,hb⟩ := Int.modEq_zero_iff_dvd.mp hj.symm
  rw [ha,hb] at he
  exact nonsplit a b (by omega) (by linarith only [he])
termination_by v.natAbs
decreasing_by omega

lemma upper_slope (r t : ℝ) (hr : r^3+96*r^2+12*r-127=0)
    (h : |r-t| ≤ 1/100) :
    |t^2+t*r+r^2+96*(t+r)+12| < 2*(if r < -90 then (8000:ℝ) else 160) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  split_ifs with hx
  · have h₃ : -96 ≤ r := by
      by_contra! he
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) (by linarith : r+96 ≤ 0)]
    have ht : -97 ≤ t ∧ t ≤ -89 := by constructor <;> linarith
    have ht' : t^2 ≤ 97^2 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ t+97) (by linarith : t-97 ≤ 0)]
    have hr' : r^2 ≤ 97^2 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ r+97) (by linarith : r-97 ≤ 0)]
    rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg (t-r),sq_nonneg (r+90),sq_nonneg (t+90),
      mul_nonneg_of_nonpos_of_nonpos (by linarith : t≤0) (by linarith : r≤0)]
  have hr' : -3/2 ≤ r ∧ r ≤ 3/2 := by
    constructor
    · by_contra! he
      by_cases hh : r ≤ -6
      · nlinarith [mul_nonneg (sq_nonneg r) (by linarith : 0 ≤ r+90),sq_nonneg (r+6)]
      nlinarith [mul_nonneg (sq_nonneg r) (by linarith : 0 ≤ r+6),sq_nonneg (r+3/2)]
    by_contra! he
    nlinarith [mul_nonneg (sq_nonneg r) (by linarith : 0 ≤ r-1),sq_nonneg (r-3/2)]
  have hrr : r^2 ≤ 4 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ r+2) (by linarith : r-2 ≤ 0)]
  have htt : t^2 ≤ 4 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ t+2) (by linarith : t-2 ≤ 0)]
  rw [abs_lt]
  constructor <;> nlinarith [sq_nonneg (t-r),sq_nonneg (t+r)]

/-- With these constants every violation gives a Thue solution,
because the nonzero integer value has absolute value less than two. -/
lemma analytic_converse
    (h : ∀ u v : ℤ, u^3+96*u^2*v+12*u*v^2-127*v^3=1 → v=0) : H2 := by
  intro r hr u v hv
  by_contra! hbad
  have hv0 : v ≠ 0 := fun h0 => by
    rw [h0,abs_zero] at hv
    exact (by positivity : (0:ℤ) ≤ 10^500).not_gt hv
  have hz : (v:ℝ) ≠ 0 := by exact_mod_cast hv0
  let t := (u:ℝ)/v
  let C : ℝ := if r < -90 then 8000 else 160
  have hc : 100 ≤ C := by unfold C;split <;> norm_num
  have hsize : (1:ℝ) ≤ |(v:ℝ)| := by
    have hh : (1:ℤ) ≤ |v| := by have := abs_pos.mpr hv0;omega
    exact_mod_cast hh
  have hp := one_le_pow₀ hsize (n:=3)
  change C*|r-t| * |(v:ℝ)|^3 ≤ 1 at hbad
  have hnear : |r-t| ≤ 1/100 := by
    have h₁ := mul_le_mul_of_nonneg_right hc (abs_nonneg (r-t))
    have h₂ := mul_le_mul_of_nonneg_left hp
      (show 0 ≤ C*|r-t| from mul_nonneg (by linarith) (abs_nonneg _))
    linarith only [h₁,h₂,hbad]
  let f := u^3+96*u^2*v+12*u*v^2-127*v^3
  have he : (f:ℝ) = (t^2+t*r+r^2+96*(t+r)+12)*(t-r)*(v:ℝ)^3 := by
    unfold f t
    push_cast
    field_simp
    linear_combination (v:ℝ)^3*hr
  have hdist : 0 < |t-r| := abs_pos.mpr (by
    intro heq
    have he0 : (f:ℝ)=0 := by rw [he,heq];ring
    exact nonsplit u v hv0 (by exact_mod_cast he0))
  have hf : |(f:ℝ)| < 2 := by
    rw [he,abs_mul,abs_mul,abs_pow]
    have hs : |t^2+t*r+r^2+96*(t+r)+12| < 2*C := upper_slope r t hr hnear
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right hs hdist) (by positivity : 0 < |(v:ℝ)|^3))
    rw [abs_sub_comm t r]
    linarith only [hbad]
  have hi : |f| < 2 := by exact_mod_cast hf
  have hn : f ≠ 0 := nonsplit u v hv0
  have hlo := abs_lt.mp hi
  rcases (by omega : f=1 ∨ f= -1) with h₁|h₁
  · exact hv0 (h u v h₁)
  have ht := h (-u) (-v) (by unfold f at h₁;linear_combination -h₁)
  omega

/-- Each solution of the cubic form gives back the original integral
point. The recovery is by a polynomial identity over the integers. -/
lemma recover_point (u v : ℤ) (he : u^3+96*u^2*v+12*u*v^2-127*v^3=1) :
    255*(-u^3+12*u*v^2+v^3)^2+1=4*(4*u^2+u*v+16*v^2)^3 := by
  linear_combination -(u^3+96*u^2*v+12*u*v^2-127*v^3+1)*he

/-- The original assertion implies the full binary cubic statement,
including both signs of the denominator and with no cutoff. -/
theorem converse : OMA.R_arxiv_1801_04770_R2_H2_R1_H2_R2.H2 →
    ∀ u v : ℤ, u^3+96*u^2*v+12*u*v^2-127*v^3=1 → v=0 := by
  intro h u v he
  by_contra hv
  let X := 4*u^2+u*v+16*v^2
  let y := -u^3+12*u*v^2+v^3
  have hX : 4 < X := by
    have hs : 1 ≤ v^2 := by have := sq_pos_of_ne_zero hv;omega
    unfold X
    nlinarith only [hs,sq_nonneg (8*u+v)]
  have ht : 255*y^2+1=4*X^3 := recover_point u v he
  have hc := h X.toNat y.natAbs (by omega) (by
    zify
    rw [sq_abs,Int.toNat_of_nonneg (by omega : 0 ≤ X)]
    exact ht)
  omega

theorem both (h : OMA.R_arxiv_1801_04770_R2_H2_R1_H2_R2.H2) : H1 ∧ H2 :=
  ⟨fun u v he _ => converse h u v he,analytic_converse (converse h)⟩

theorem main : H1 → H2 → OMA.R_arxiv_1801_04770_R2_H2_R1_H2_R2.H2 := by
  intro small height X u hX hu
  have ho : u%2=1 := by
    by_contra h
    obtain ⟨m,hm⟩ : 2 ∣ u := by omega
    rw [hm,mul_pow] at hu
    omega
  let α : (QuadraticAlgebra ℤ (-((64:ℕ):ℤ)) 1) := ⟨-((u/2:ℕ):ℤ),u⟩
  have ht : 2*α.re+α.im=1 := by dsimp only [α];omega
  have hn : α.norm=(X:ℤ)^3 := by
    have he := tr_norm (K:=64) α
    rw [ht,show α.im=(u:ℤ) from rfl] at he
    have hh : 255*(u:ℤ)^2+1=4*(X:ℤ)^3 := by exact_mod_cast hu
    norm_num at he
    linarith only [he,hh]
  obtain ⟨β,z,hβ,hβn,hz⟩ := orient (by omega : 0 < X) α ht hn
  obtain ⟨s,t,hst,hx⟩ := extract β z hβ hβn hz
  have h0 := small s t hst (bounded height s t hst)
  subst t
  have hs : s^3=1 := by simpa using hst
  have hs' : s=1 := (show Odd (3:ℕ) by decide).pow_injective (by simpa using hs)
  rw [hs'] at hx
  norm_num at hx
  omega

end OMA.R_arxiv_1801_04770_R2_H2_R1_H2_R2_H2_R1

namespace Child0

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386823 (via LTS Wiki)

/-!
# Certifying a denominator bound for integral binary cubics

For the cone generated by two neighbouring rational endpoints, x and
y are positive integer coefficients. One step discards x ≤ k*y by a
coefficientwise polynomial inequality. The remaining coordinates are
(y,x-k*y). The certificate consists only of the sequence of k's.
-/

namespace CubicCones

def form (a b c d x y : ℤ) := a*x^3+b*x^2*y+c*x*y^2+d*y^3

def clear (a b c d : ℤ) : Bool :=
  decide ((2 ≤ a ∧ 6 ≤ b ∧ 6 ≤ c ∧ 2 ≤ d) ∨
          (a ≤ -2 ∧ b ≤ -6 ∧ c ≤ -6 ∧ d ≤ -2))

lemma large {a b c d x y : ℤ} (ha : 2 ≤ a) (hb : 6 ≤ b)
    (hc : 6 ≤ c) (hd : 2 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2*(x+y)^3 ≤ form a b c d x y := by
  have h₁ := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ x^3)
  have h₂ := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ x^2*y)
  have h₃ := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ x*y^2)
  have h₄ := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ y^3)
  unfold form
  linear_combination h₁+h₂+h₃+h₄

lemma clear_sound {a b c d x y : ℤ} (h : clear a b c d = true)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 2*(x+y)^3 ≤ |form a b c d x y| := by
  simp only [clear,decide_eq_true_eq] at h
  rcases h with ⟨h₁,h₂,h₃,h₄⟩|⟨h₁,h₂,h₃,h₄⟩
  · exact (large h₁ h₂ h₃ h₄ hx hy).trans (le_abs_self _)
  have hh := large (a:= -a) (b:= -b) (c:= -c) (d:= -d)
    (by omega) (by omega) (by omega) (by omega) hx hy
  rw [show form (-a) (-b) (-c) (-d) x y = -form a b c d x y by unfold form;ring] at hh
  exact hh.trans (neg_le_abs _)

lemma cut {a b c d k x y : ℤ}
    (hok : clear (form a b c d k 1) (b*k^2+2*c*k+3*d) (c*k+3*d) d = true)
    (hx : 0 < x) (hy : 0 < y) (he : |form a b c d x y| = 1) :
    k*y < x := by
  by_contra! h
  have hk : 0 < k := pos_of_mul_pos_left (hx.trans_le h) hy.le
  have h₁ := clear_sound hok hx.le (sub_nonneg.mpr h)
  have hid : form (form a b c d k 1) (b*k^2+2*c*k+3*d) (c*k+3*d) d x (k*y-x) =
      k^3*form a b c d x y := by unfold form;ring
  rw [hid,abs_mul,he,mul_one,abs_of_pos (by positivity : 0 < k^3),
      show x+(k*y-x)=k*y by ring,mul_pow] at h₁
  have h₂ := one_le_pow₀ (by omega : 1 ≤ y) (n:=3)
  nlinarith only [h₁,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ k^3),
    show 0 < k^3 by positivity]

/-- The last two arguments are the weights in the denominator. -/
def check (N : ℤ) : List ℕ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool
  | [],_,_,_,_,r,s => decide (N < r+s)
  | k::ks,a,b,c,d,r,s =>
    let q := (k:ℤ)
    let A := form a b c d q 1
    clear A (b*q^2+2*c*q+3*d) (c*q+3*d) d &&
      check N ks A (3*a*q^2+2*b*q+c) (3*a*q+b) a (r*q+s) r

lemma check_sound {N a b c d r s x y : ℤ} {ks : List ℕ}
    (h : check N ks a b c d r s = true) (hr : 0 < r) (hs : 0 < s)
    (hx : 0 < x) (hy : 0 < y) (he : |form a b c d x y| = 1) :
    N < r*x+s*y := by
  induction ks generalizing a b c d r s x y with
  | nil =>
    simp only [check,decide_eq_true_eq] at h
    have h₁ := mul_le_mul_of_nonneg_left (by omega : 1 ≤ x) hr.le
    have h₂ := mul_le_mul_of_nonneg_left (by omega : 1 ≤ y) hs.le
    linarith only [h,h₁,h₂]
  | cons k ks ih =>
    simp only [check,Bool.and_eq_true] at h
    have hz := sub_pos.mpr (cut h.1 hx hy he)
    have h₁ := ih h.2 (by positivity) hr hy hz (by
      rw [show form (form a b c d k 1) (3*a*(k:ℤ)^2+2*b*k+c) (3*a*k+b) a
        y (x-(k:ℤ)*y) = form a b c d x y by unfold form;ring]
      exact he)
    linarith only [h₁]


def left : List ℕ := [
    6,5,6,1,1,1,5,1,6,2,1,3,1,8,3,1,7,5,1,2,1,1,3,1,5,5,1,1,1,1,3,2,27,
    4,13,4,5,2,4,1,1,50,1,1,3,8,2,1,3,1,1,2,4,1,2,1,1,1,20,4,3,4,3,14,1,1,
    17,4,5,1,4,3,6,2,2,1,3,1,1,1,1,1,1,1,1,3,3,12,2,1,1,8,11,2,12,1,15,1,1,
    4,2,3,3,54,1,68,1,6,1,2,2,3,6,2,47,2,1,1,3,1,16,1,10,1,41,1,755,3,1,2,1,3,
    1,1,1,2,2,1,8370,15,1,3,1,3,1,1,21,1,1,2,3,7,1,1,1,1,2,2,1,2,1,1,1,2,136,
    15,3,29,2,1,1,1,2,1,7,5,5,1,2,7,1,8,3,5,1,23,1,2,2,48,1,1,2,2,1,2,1,1,
    1,3,5,2,5,1,1,2,5,2,1,1,2,108,1,9706,2,1,2,2,56,7,1,60,2,31,1,30,2,3,1,1,2,
    5,5,32,26,5,35,2,1,19,5,3,1,1,230,3,33,1,1,1,1,1,3,125,1,2,19,1,1,1,2,110,1,9,
    1,1,1,30,1,2,4,2,3,1,22,6,3,1,6,1,6,1,15,1,1,1,2,1,2,7,1,2,2,1,3,1,4,
    1,2,1,1,3,3,1,1,2,1,3,34,1,1,4,1,3,2,15,1,9,2,2,9,1,4,22,8,1,10,1,9,5,
    2,7,2,2,1,6,16,29,1,3,36,4,1,1,182,4,2,22,8,7,1,1,3,1,51,6,9,5,3,4,3,1,4,
    190,1,3,1,54,37,1,2,1,1,1,2,1,11,1,1,4,2,1,120,1,31,1,4,2,3,3,4,1,1,4,3,2,
    11,1,17,2,1,3,1,2,6,1,1,38,1,70,13,22,1,1,5,1,2,1,1,1,2,1,1,1,2,19,4,1,10,
    2,25,2,1,3,1,2,1,1,4,182,1,7,1,1,1,5,1,3,1,7,1,1,2,1,3,1,7,4,1,1,2,1,
    2,5,1,1,2,5,4,2,3,2,1,1,6,3,4,1,1,4,16,2,17,1,1,1,1,1,4,1,2,3,1,4,2,
    2,2,1,1,2,3,1,7444,2,2,4,2,1,13,671,2,16,2,4,2,4,2,7,2,4,1,1,39,1,2,6,1,7,
    3,1,1,1,8,1,8,1,2,1,1,3,43,9,2,7,19,10,1,2,15,1,1,11,10,1,1,2,3,2,22,5,13,
    1,1,1,516,3,1,2,2,2,12,3,3,136,8,1,13,4,1,9,1,2,1,3,68,5,1,1,1,1,1,1,6,2,
    2,1,1,2,2,3,2,5,3,1,3,1,4,2,1,3,2,6,1,1,3,10,7,1,4,1,2,2,24,10,2,83,1,
    3,4,2,2,5,4,1,32,23,1,1,1,8,2,4,12,1,12,1,14,1,28,2,1,2,12,26,6,12,2,13,3,1,
    3,6,7,1,24,1,3,1,3,1,5,2,2,5,3,3,1,2,26,5,3,1,10,2,1,3,2,1,1,2,2,1,2,
    1,4,4,12,1,7,1,173,1,1,5,3,1,1,3,1,2,48,1,7,1,4,1,3,1,10,4,1,3,3,4,1,1,
    1,1,2,24,2,2,7,2,2,8,2,1,3,1,1,1,3,1,3,1,1,5,2,2,3,1,5,3,1,4,2,33,3,
    2,1,4,2,6,11,1,1,1,4,5,21,1,1,2,1,48,1,1,1,24,260,5,3,41,1,1,11,35,24,21,1,2,
    1,1,1,1,1,1,12,9,1,33,3,36,2,2,1,3,3,1,1,2,2,9,4,3,2,34,3,4,4,1,10,1,6,
    1,2,1,1,9,1,27,8,1,10,1,16,1,1,2,4,2,7,2,3,21,7,1,3,29,3,1,236,1,3,6,1,2,
    2,1,3,1,5,2,16,2,6,4,3,1,1,5,4,4,1,1,4,1,3,4,1,2,1,6,3,35,4,1,1,7,2,
    4,1,1,1,1,1,2,4,1,1,1,1,30,1,158,1,14,3,1,1,1,120,2,1,2,17,1]

set_option maxRecDepth 28000 in
set_option maxHeartbeats 12000000 in
lemma left_path : check (10^500) left (-1279) 5391 14427 7758 1 1 = true := by decide +kernel

def middle : List ℕ := [
    0,3,2,31,4,3,2,1,1,2,1,5,1,8,3,3,1,2,1,1,6,4,1,3,1,2,15,2,1,1,1,1,1,
    1,2,3,1,1,1,17,3,28,1,1,6,1,17,112,1,8,1,1,1,1,24,16,1,6,1,1,2,1,1,7,6,1,
    46,1,4,1,1,1,2,1,11,1,3,4,1,1,2,1,1,6,1,16,1,5,1,2,2,2,3,2,2,2,6,6,7,
    11,1,1,8,1,493,2,3,1,3,1,39,12,7,5,1,4,2,5,8,3,1,1,1,1,2,2,5,1,1,3,1,17,
    1,1,2,3,7,1,3,2,2,1,4,4,1,1,2,7,2,8,4,1,3,2,2,10,1,2,6,2,3,3,2,1,2,
    1,16,2,4,5,20,3,17,1,1,11,3,1,1,1,1,1,7,1,1,6,1,1,10,1,2,1,2,79,12,9,1,5,
    1,1,1,3,2,1,1,3,2,1,2,3,4,1,8,1,3,11,1,9,2,15,1,1,7,1,1,6,2,2,1,1,6,
    1,21,1,1,3,2,2,1,2,2,1,11,14,2,1,3,1,8,5,1,3,4,1,1,1,7,2,2,1,4,1,1,1,
    2,21,1,6,1,12,10,13,7,1,3,1,21,2,1,1,2,21,2,3,7,3,2,5,5,1,2,3,9,8,3,4,1,
    1,1,21,8,1,3,1,1,1,1,1,1,1,2,1,1,65,1,1,2,9,2,2,1,1,3,1,19,1,2,2,1,1,
    1,1,1,2,1,1,5,3,2,4,1,33,12,61,1,5,9,6,1,2,1,1,18,2,1,2,1,8,23,11,2,9,1,
    1,2,1,1,42,1,1,4,1,1,8,1,5,1,1,83,10,1,1,1,18,5,4,20,1,6,12,3,1,2,26,2,1,
    4,1,5,10,1,3,1,2,5,10,1,2,14,1,4,1,4,1,3,5,5,1,1,2,5,3,1,1,2,1,1,13,1,
    36,6,15,38,1,9,27,1,3,2,5,1,1,2,1,2,2,1,5,1,185,1,2,2,39,2,2,1,2,7,2,1,1,
    2,1,17,1,8,1,9,33,8,1,1,73,14,1,4,1,2,4,3,2,2,6,1,4,3,1,2,1,1,2,1,3,9,
    12,3,13,1,2,10,1,1,3,3,35,8,3,8,1,1,9,1,3,3,3,1,3,3,3,2,1,1,3,31,1,12,2,
    1,10,5,1,7,3,9,1,3,125,1,10,2,2,1,7,2,54,2,1,3,2,1,7,3,5,2,1,6,4,1,36,2,
    1,1,1,1,2,5,1,3,4,1,1,5,3,10,3,1,2,52,1,2,1,4,1,1,1,14,1,1,1,2,4,1,1,
    7,58,1,1,1,49,278,1,586,1,5,2,1,586,37,11,1,2,4,3,1,2,1,2,3,1,1,2,1,1,5,1,16,
    1,1,32,1,5,1,6,1,5,2,5,2,3,14,6,1,1,7,1,2,1,1,4,1,3,1,1,1,1,2,2,29,4,
    2,1,3,4,6,2,3,1,1,1,1,2,1,2,1,1,34,1,19,4,13,1,2,1,2,1,6,1,21,1,3,14,2,
    1,4,2,1,7,4,2,2,2,1,1,11,1,1,1,2,1,7,2,2,1,10,2,1,1,14,2,4,1,1,10,1,54,
    1,20,3,1,2,1,1,2,1,1,3,1,2,1,1,1,1,1,4,1,1,1,5,9,7,1,28,32,47,11,50,1,1,
    1,1,15,1,4,1,1,2,1,1,4,3,66,2,1,6,2,1,1,11,1,6,2,2,2,2,5,4,1,2,3,3,1,
    2,1,1,3,4,2,1,2,4,4,7,1,2,1,25,1,1,2,2,2,1,1,1,1,6,1,2,1,4,1,1,5,1,
    40,1,2,5,3,1,6,3,1,3,2,3,9,1,8,1,2,1,1,1,1,1,1,2,1,1,3,13,1,1,8,4,2,
    29,7,1,4,1,8,4,10,1,1,7,1,26,29,2,3,2,7,1,1,2,4,1,8,2,7,4,1,1,6,263,1,5,
    1,7,2,3,1,5,1,1,1,10,1,5,1,1,2,1,6,3,6,4,1,1,1,1,15,1,9,4,8,1,1,3,1,
    1,3,7,1,2,6,10,2,18,3,6,1,33,136,4,15,1,1,2,2,2,9,1,1,7,2,1,1,6,1,18,1,9,
    1,1,3,1,20,1,2,10,1,26,1,2,2,3,2,2,7,2,4,1,4,1,1,28,1,4,2,1,2,2,4,16,1,
    76]

set_option maxRecDepth 28000 in
set_option maxHeartbeats 12000000 in
lemma middle_path : check (10^500) middle 225 315 45 (-44) 1 1 = true := by decide +kernel

def right : List ℕ := [
    10,1,24,6,2,17,1,1,1,1,2,3,3,3,1,3,1,5,6,1,3,1,1,1,1,3,2,1,4,3,13,22,3,
    3,1,1,7,31,514,1,1,3,1,3,9,1,3,2,3,6,3,26,2,3,1,2,3,77,1,1,6,5,6,1,877,1,
    1,1,49,2,1,2,1,2,1,1,2,166,3,2,1,4,14,2,1,1,1,1,10,1,11,1,1,1,23,6,3,1,30,
    25,1,3,2,3,1,55,6,1,1,1,980,1,4,4,1,1,1,1,12,3,12,2,1,8,6,4,20,1,9,13,1,2,
    9,1,4,2,1,12,5,10,1,60,1,1,5,1,2,1,2,1,47,1,4,5,5,248,1,7,2,2,1,3,1,4,2,
    2,3,2,5,2,7,2,2,1,2,1,7,1,16,1,2,1,1,448,79,3,1,29,2,19,1,10,1,12,12,6,3,1,
    1,1,2,195,2,2,3,8,27,1,10,1,2,3,10,1,4,39,3,1,4,8,1,63,1,6,19,1,1,2,1,206,2,
    3,23,1,2,2,2,5,1,2,2,1,1,1,1,1,8,1,2,4,3,1,2,1,1,1,20,1,1,5,2,1,1,4,
    2,18,1,15,1,1,3,6,1,3,66,6,1,2,3,1,1,1,1,2,3,3,1,21,2,1,12,1,36,1,2,1,155,
    3,4,1,1,3,2,30,1,1,1,1,12,1,3,3,8,4,1,4,1,1,1,7,1,1,4,4,26,2,10,3,2,1,
    4,1,1,23,1,1,1,3,4,4,1,3,1,4,1,3,13,12,2,1,4,39,1,1,2,4,4,1,1,2,1,1,4,
    2,2,16,1,3,3,1,1,12,1,1,1,1,1,2,1,2,18,1,2,1,1,2,1,1,4,1,19,1,1,1,30,1,
    1,1,31,1,36,1,6,1,5,1,1,1,18,5,11,1,2,1,1,2,1,4,2,1,1,1,3,5,1,715,1,1,1,
    1,6,1,1,1,1,1,5,4,1,10,1,3,1,3,1,1,7,6,2,2,1,1,4,10,7,2,186,1,17,1,3,3,
    8,16,1,1,1,3,1,17,1,3,5,1,2,1,13,3,1,5,1,1,3,34,1,1,1,3,1,44,1,12,2,1,2,
    3,1,34,1,5,2,1,1,1,6,3,1,1,1,1,3,16,2,1,1,2,19,1,11,9,1,4,1,476,1,270,1,2,
    454,1,1,21,2,3,1,1,1,1,8,1,39,1,2,2,4,6,1,4,45,1,1,4,3,13,1,34,3,17,1,2,4,
    1,2,5,3,2,169,1,6,1,5,6,1,6,5,1,1,1,11,2,2,1,12,1,4,2,1,2,16,1,1,1,4,1,
    2,2,2,3,1,1,1,2,4,20,8,1,18,3,27,1,3,1,8,1,1,1,2,1,7,8,5,1,1,1,1,3,6,
    1,5,3,1,1,19,2,2,1,4,2,5,1,2,3,8,1,8,3,1,1,1,4,3,16,3,1,48,2,1,1,1,1,
    19,2,1,2,1,1,1,1,1,1,27,1,23,1,2,2,1,3,1,5,2,1,16,85,1,6,3,18,1,3,3,1,1,
    13,1,3,2,20,1,1,2,1,2,13,1,20,3,7,1,8,1,1,2,1,1,5,2,2,3,1,5,6,1,2,2,2,
    2,5,1,9,5,3,6,1,1,5,87,1,1,41,2,1,3,1,28,1,1,2,10,1,7,24,3,1,4,2,1,1,2,
    2,42,2,1,1,2,1,2,1,4,1,1,1,4,1,3,20,1,1,1,1,1,1168,4,2,1,246,1,3,3,13,1,1,
    1,1,1,8,1,2,10,1,2,8,5,18,1,5,1,2,4,1,21,5,2,7,2,3,3,1,3,2,7,2,10,13,9,
    487,24,3,1,1,3,2,3,1,1,1,2,1,2,1,1,5,1,1,5,7,3,2,32,1,4,4,9,1,1,3,6,9,
    3,2,2,1,1,4,156,2,1,2,1,1,2,1,11,8,2,6,1,2,4,2,2,6,4,1,1,1,4,1,13,1,2,
    10,6,4,1,5,20,2,1,16,1,5,1,7,2,1,1,1,1,2,2,10,1,1,1,1,53,1,1,5,2,1,1,7,
    1,1,12,2,3,15,12,2,1,25,1,1,1,2,3,1,3,8,3,1,1,1,2,4,1,8,1,7]

set_option maxRecDepth 28000 in
set_option maxHeartbeats 12000000 in
lemma right_path : check (10^500) right (-18) 153 459 289 1 1 = true := by decide +kernel

lemma locate (t : ℝ) (h : |t^3+96*t^2+12*t-127| ≤ 1) :
    (-96 < t ∧ t < -95) ∨ (-2 < t ∧ t < -1) ∨ (1 < t ∧ t < 2) := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have ht : -96 < t := by
    by_contra! he
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (by linarith : t+96 ≤ 0)]
  by_cases h₁ : t < -95
  · exact .inl ⟨ht,h₁⟩
  have h₂ : -2 < t := by
    by_contra! hm
    by_cases hs : t ≤ -40
    · nlinarith [mul_nonneg (sq_nonneg t) (by linarith : 0 ≤ t+95),sq_nonneg (t+40)]
    nlinarith [mul_nonneg (sq_nonneg t) (by linarith : 0 ≤ t+40),sq_nonneg (t+2)]
  by_cases h₃ : t < -1
  · exact .inr (.inl ⟨h₂,h₃⟩)
  have h₄ : 1 < t := by
    by_contra! hh
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (by linarith : t-1 ≤ 0),
      mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ t+1) (by linarith : t-1 ≤ 0)]
  have h₅ : t < 2 := by
    by_contra! hh
    nlinarith [mul_nonneg (sq_nonneg t) (by linarith : 0 ≤ t-2),sq_nonneg (t-2)]
  exact .inr (.inr ⟨h₄,h₅⟩)

lemma interval {u v : ℤ} (hv : 0 < v)
    (he : |form 1 96 12 (-127) u v|=1) :
    (-96*v < u ∧ u < -95*v) ∨ (-2*v < u ∧ u < -v) ∨ (v < u ∧ u < 2*v) := by
  let t := (u:ℝ)/v
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  have hn : 1 ≤ (v:ℝ) := by exact_mod_cast (show 1 ≤ v by omega)
  have he' : |(u:ℝ)^3+96*(u:ℝ)^2*v+12*(u:ℝ)*v^2-127*(v:ℝ)^3|=1 := by
    simp only [form,one_mul,neg_mul,← sub_eq_add_neg] at he
    exact_mod_cast he
  have ht : (t^3+96*t^2+12*t-127)*(v:ℝ)^3 =
      (u:ℝ)^3+96*(u:ℝ)^2*v+12*(u:ℝ)*v^2-127*(v:ℝ)^3 := by
    unfold t
    field_simp
  rw [← ht,abs_mul,abs_of_pos (by positivity : 0 < (v:ℝ)^3)] at he'
  have hs := locate t (by
    nlinarith only [he',mul_le_mul_of_nonneg_left (one_le_pow₀ hn (n:=3))
      (abs_nonneg (t^3+96*t^2+12*t-127))])
  unfold t at hs
  simp only [lt_div_iff₀ hv',div_lt_iff₀ hv',neg_one_mul,one_mul] at hs
  exact_mod_cast hs

theorem positive_denominator {u v : ℤ} (hv : 0 < v)
    (he : |form 1 96 12 (-127) u v|=1) : 10^500 < v := by
  rcases interval hv he with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · have h := check_sound left_path (by decide) (by decide)
      (show 0 < -95*v-u by omega) (show 0 < u+96*v by omega)
      (by rw [show form (-1279) 5391 14427 7758 (-95*v-u) (u+96*v) =
        form 1 96 12 (-127) u v by unfold form;ring];exact he)
    rwa [show 1*(-95*v-u)+1*(u+96*v)=v by ring] at h
  · have h := check_sound middle_path (by decide) (by decide)
      (show 0 < -v-u by omega) (show 0 < u+2*v by omega)
      (by rw [show form 225 315 45 (-44) (-v-u) (u+2*v) =
        form 1 96 12 (-127) u v by unfold form;ring];exact he)
    rwa [show 1*(-v-u)+1*(u+2*v)=v by ring] at h
  have h := check_sound right_path (by decide) (by decide)
    (show 0 < 2*v-u by omega) (show 0 < u-v by omega)
    (by rw [show form (-18) 153 459 289 (2*v-u) (u-v) =
      form 1 96 12 (-127) u v by unfold form;ring];exact he)
  rwa [show 1*(2*v-u)+1*(u-v)=v by ring] at h

theorem denominator (u v : ℤ) (he : u^3+96*u^2*v+12*u*v^2-127*v^3=1)
    (hb : |v| ≤ 10^500) : v=0 := by
  rcases lt_trichotomy 0 v with h|h|h
  · rw [abs_of_pos h] at hb
    exact (hb.not_gt (positive_denominator (u:=u) h (by
      simp only [form,one_mul,neg_mul,← sub_eq_add_neg,he,abs_one]))).elim
  · exact h.symm
  rw [abs_of_neg h] at hb
  apply False.elim
  apply hb.not_gt
  apply positive_denominator (u:= -u) (by omega)
  rw [show form 1 96 12 (-127) (-u) (-v) = -1 by unfold form;linear_combination -he]
  norm_num

end CubicCones

theorem result : OMA.R_arxiv_1801_04770_R2_H2_R1_H2_R2_H2_R1.H1 :=
  CubicCones.denominator

end Child0

namespace Child1

/-!
# An effective approximation bound at all three real roots

The formalization is self-contained apart from Mathlib and the parent.
The first part proves a weak explicit lower bound for two logarithms
by integer pigeonholing, interpolation and weighted Rolle operators.
The cutoff here leaves ample room for this weaker estimate. No explicit
lower bound for logarithms is assumed.

For a point on the binary cubic at unit value, set s=(r²+64r+4)/255
at a root r. The two units s and 14−49s+4s² suffice. Simultaneous
approximation and integral traces prove a bounded linear relation.
The identity f'(r)=765s reduces the root difference term to the
same two logarithms. All three final pairs of integer rows are checked
against fixed-point logarithm intervals inside the kernel.

Entry points: TwoLogs.unit_log_bound, TwoLogs.Boxes.log_ok,
TwoLogs.force_relation, TwoLogs.Cubic.triple and TwoLogs.Cubic.no_point.
The last proof uses the parent's upper slope and descent at seven.
-/

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386823 (via LTS Wiki)
-- Source: https://math.deweger.net/papers/%5B6%5DTzdW-Thue-JNumTh%5B1989%5D.pdf (general unit method)
-- Source: https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/LIL.pdf (auxiliary functions and interpolation)
-- PARI/GP was used to find a candidate unit. All unit identities, root
-- isolations and approximation certificates are proved below.


/-!
# Weighted Rolle operators for an auxiliary exponential polynomial

A jet is a sequence of functions. The differential operators below are
linear even on arbitrary sequences. The analytic premise enters only
when Rolle's theorem is applied to an actual tower of derivatives.
-/
noncomputable section
namespace TwoLogs
open Set Real

abbrev Jet := ℕ → ℝ → ℝ

def Smooth (f : Jet) : Prop := ∀ i x, HasDerivAt (f i) (f (i+1) x) x

def op (a : ℝ) : Jet →ₗ[ℝ] Jet where
  toFun f i x := f (i+1) x - a*f i x
  map_add' f g := by ext i x;simp;ring
  map_smul' c f := by ext i x;simp;ring

lemma op_apply (a : ℝ) (f : Jet) (i : ℕ) (x : ℝ) :
    op a f i x=f (i+1) x-a*f i x := rfl

def chain : List ℝ → Jet →ₗ[ℝ] Jet
  | [] => LinearMap.id
  | a::l => (op a).comp (chain l)

lemma chain_nil (f : Jet) : chain [] f=f := rfl

lemma chain_cons (a : ℝ) (l : List ℝ) (f : Jet) :
    chain (a::l) f=op a (chain l f) := rfl

lemma chain_add (l m : List ℝ) (f : Jet) :
    chain (l++m) f=chain l (chain m f) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.cons_append,chain_cons,ih,chain_cons]

lemma op_comm (a b : ℝ) (f : Jet) : op a (op b f)=op b (op a f) := by
  ext i x
  simp only [op_apply]
  ring

lemma op_chain (a : ℝ) (l : List ℝ) (f : Jet) :
    op a (chain l f)=chain l (op a f) := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [chain_cons,op_comm,ih,chain_cons]

lemma chain_perm {l m : List ℝ} (h : l.Perm m) (f : Jet) :
    chain l f=chain m f := by
  induction h with
  | nil => rfl
  | cons a h ih => rw [chain_cons,chain_cons,ih]
  | swap a b l => rw [chain_cons,chain_cons,chain_cons,chain_cons,op_comm]
  | trans h₁ h₂ h₃ h₄ => exact h₃.trans h₄

lemma smooth_zero : Smooth 0 := fun _ _ => hasDerivAt_const _ 0

lemma Smooth.add {f g : Jet} (hf : Smooth f) (hg : Smooth g) : Smooth (f+g) :=
  fun i x => (hf i x).add (hg i x)

lemma Smooth.sub {f g : Jet} (hf : Smooth f) (hg : Smooth g) : Smooth (f-g) :=
  fun i x => (hf i x).sub (hg i x)

lemma Smooth.smul {f : Jet} (hf : Smooth f) (a : ℝ) : Smooth (a • f) :=
  fun i x => (hf i x).const_mul a

lemma smooth_sum {ι : Type} (s : Finset ι) (f : ι → Jet) (hf : ∀ i ∈ s, Smooth (f i)) :
    Smooth (∑ i ∈ s, f i) := by
  intro n x
  simp only [Finset.sum_apply]
  exact HasDerivAt.sum (fun i hi => hf i hi n x)

lemma Smooth.op {f : Jet} (hf : Smooth f) (a : ℝ) : Smooth (TwoLogs.op a f) :=
  fun i x => (hf (i+1) x).sub ((hf i x).const_mul a)

lemma Smooth.chain {f : Jet} (hf : Smooth f) (l : List ℝ) : Smooth (TwoLogs.chain l f) := by
  induction l with
  | nil => exact hf
  | cons a l ih => rw [chain_cons];exact ih.op a

def Zeros (m : ℕ) (f : Jet) : Prop :=
  ∃ u : Fin m → ℝ, StrictMono u ∧ ∀ i, u i ∈ Icc (0:ℝ) 1 ∧ f 0 (u i)=0

lemma zeros_finset {f : Jet} {s : Finset ℝ} {m : ℕ} (hs : s.card=m)
    (h : ∀ x ∈ s, x ∈ Icc (0:ℝ) 1 ∧ f 0 x=0) : Zeros m f :=
  ⟨s.orderEmbOfFin hs,(s.orderEmbOfFin hs).strictMono,
    fun i => h _ (s.orderEmbOfFin_mem hs i)⟩

lemma rolle {f : Jet} (hf : Smooth f) (a : ℝ) {u v : ℝ} (huv : u < v)
    (hu : f 0 u=0) (hv : f 0 v=0) :
    ∃ c ∈ Ioo u v, op a f 0 c=0 := by
  let g : ℝ → ℝ := fun t => f 0 t*exp (-a*t)
  have h (t : ℝ) : HasDerivAt g (op a f 0 t*exp (-a*t)) t := by
    have he := (hf 0 t).mul (((hasDerivAt_id' t).const_mul (-a)).exp)
    rw [op_apply,show (f (0+1) t-a*f 0 t)*exp (-a*t) =
        f (0+1) t * exp (-a*t) + f 0 t * (exp (-a*t) * (-a*1)) by ring]
    exact he
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_zero (f:=g) (f':=fun t => op a f 0 t*exp (-a*t))
    huv (fun t _ => (h t).continuousAt.continuousWithinAt)
    (by simp [g,hu,hv]) (fun t _ => h t)
  exact ⟨c,hc,(mul_eq_zero.mp he).resolve_right (Real.exp_ne_zero _)⟩

lemma Zeros.step {f : Jet} {m : ℕ} (hz : Zeros (m+1) f) (hf : Smooth f) (a : ℝ) :
    Zeros m (op a f) := by
  obtain ⟨u,hs,hu⟩ := hz
  have hh (i : Fin m) := rolle hf a (hs (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
    (hu i.castSucc).2 (hu i.succ).2
  choose v hv h using hh
  refine ⟨v,?_,?_⟩
  · intro i j hij
    have hle : i.succ ≤ j.castSucc := hij
    exact (hv i).2.trans_le ((hs.monotone hle).trans (hv j).1.le)
  intro i
  exact ⟨⟨(hu i.castSucc).1.1.trans (hv i).1.le,(hv i).2.le.trans (hu i.succ).1.2⟩,h i⟩

lemma Zeros.chain {f : Jet} (hf : Smooth f) (l : List ℝ) (m : ℕ)
    (hz : Zeros (m+l.length) f) : Zeros m (TwoLogs.chain l f) := by
  induction l generalizing m with
  | nil => exact hz
  | cons a l ih =>
    rw [chain_cons]
    apply Zeros.step _ (hf.chain l)
    exact ih (m+1) (by rwa [show m+1+l.length=m+(a::l).length by simp;omega])

lemma chain_zero {f : Jet} (hf : Smooth f) (l : List ℝ) (hz : Zeros (l.length+1) f) :
    ∃ x ∈ Icc (0:ℝ) 1, chain l f 0 x=0 := by
  obtain ⟨u,_,hu⟩ := Zeros.chain hf l 1 (by rwa [Nat.add_comm])
  exact ⟨u 0,(hu 0).1,(hu 0).2⟩

lemma chain_bound {B H : ℝ} (hb : 0 ≤ B) (l : List ℝ) (f : Jet)
    (i : ℕ) (x : ℝ) (hl : ∀ a ∈ l, |a| ≤ B)
    (hf : ∀ k, i ≤ k → k ≤ i+l.length → |f k x| ≤ H) :
    |chain l f i x| ≤ (1+B)^l.length * H := by
  induction l generalizing i with
  | nil => simpa [chain_nil] using hf i le_rfl (by simp)
  | cons a l ih =>
    have h₀ := hl a (List.mem_cons_self ..)
    have h₁ (b : ℝ) (h : b ∈ l) := hl b (List.mem_cons_of_mem a h)
    simp only [List.length_cons] at hf ⊢
    have ht := ih i h₁ (fun k h h' => hf k h (by omega))
    have hs := ih (i+1) h₁ (fun k h h' => hf k (by omega) (by omega))
    rw [chain_cons,op_apply,pow_succ]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact (add_le_add hs (mul_le_mul h₀ ht (abs_nonneg _) hb)).trans_eq (by ring)

/-! ## Polynomial times exponential -/

def sequence (a : ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0,k,x => x^k * exp (a*x)
  | i+1,0,x => a * sequence a i 0 x
  | i+1,k+1,x => ((k:ℝ)+1)*sequence a i k x + a*sequence a i (k+1) x

def atom (a : ℝ) (k : ℕ) : Jet := fun i x => sequence a i k x

lemma atom_zero (a : ℝ) (k : ℕ) (x : ℝ) : atom a k 0 x=x^k*exp (a*x) := by
  simp only [atom,sequence]

lemma atom_low (a : ℝ) (i : ℕ) (x : ℝ) : atom a 0 (i+1) x=a*atom a 0 i x := by
  simp only [atom,sequence]

lemma atom_step (a : ℝ) (k i : ℕ) (x : ℝ) :
    atom a (k+1) (i+1) x = ((k:ℝ)+1)*atom a k i x+a*atom a (k+1) i x := by
  simp only [atom,sequence]

lemma smooth_atom (a : ℝ) (k : ℕ) : Smooth (atom a k) := by
  intro i x
  induction i generalizing k with
  | zero =>
    have he := ((hasDerivAt_id' x).const_mul a).exp
    cases k with
    | zero =>
      rw [atom_low]
      simp only [show atom a 0 0=(fun z : ℝ => exp (a*z)) by ext;simp [atom_zero]]
      convert! he using 1;ring
    | succ k =>
      rw [atom_step,atom_zero,atom_zero]
      rw [show atom a (k+1) 0=(fun z : ℝ => z^(k+1)*exp (a*z)) from funext (atom_zero a (k+1))]
      convert! (hasDerivAt_pow (k+1) x).mul he using 1
      push_cast
      ring
  | succ i ih =>
    cases k with
    | zero =>
      rw [atom_low,show atom a 0 (i+1)=(fun y => a*atom a 0 i y) from funext (atom_low a i)]
      exact (ih 0).const_mul a
    | succ k =>
      rw [atom_step]
      rw [show atom a (k+1) (i+1)=(fun y => ((k:ℝ)+1)*atom a k i y+
        a*atom a (k+1) i y) from funext (atom_step a k i)]
      exact ((ih k).const_mul _).add ((ih (k+1)).const_mul _)

lemma op_low (a b : ℝ) : op b (atom a 0)=(a-b) • atom a 0 := by
  ext i x
  simp only [op_apply,atom_low,Pi.smul_apply,smul_eq_mul]
  ring

lemma op_step (a : ℝ) (k : ℕ) : op a (atom a (k+1))=((k:ℝ)+1) • atom a k := by
  ext i x
  simp only [op_apply,atom_step,Pi.smul_apply,smul_eq_mul]
  ring

lemma top_atom (a : ℝ) (k : ℕ) :
    chain (List.replicate k a) (atom a k)=(k.factorial:ℝ) • atom a 0 := by
  induction k with
  | zero => simp [chain_nil]
  | succ k ih =>
    rw [List.replicate_succ,chain_cons,op_chain,op_step,map_smul,ih,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_smul]

lemma kill_atom (a : ℝ) (k m : ℕ) (h : k < m) : chain (List.replicate m a) (atom a k)=0 := by
  rw [show m=m-(k+1)+(k+1) by omega,List.replicate_add,chain_add,
    List.replicate_succ,chain_cons,top_atom,map_smul,op_low,sub_self,zero_smul,smul_zero,map_zero]

lemma eigen (l : List ℝ) (a : ℝ) :
    chain l (atom a 0)=(l.map (fun t => a-t)).prod • atom a 0 := by
  induction l with
  | nil => simp [chain_nil]
  | cons b l ih =>
    rw [chain_cons,ih,map_smul,op_low,List.map_cons,List.prod_cons,smul_smul,mul_comm]

lemma atom_bound (a x : ℝ) (k i : ℕ) (hx : x ∈ Icc (0:ℝ) 1) :
    |atom a k i x| ≤ ((k:ℝ)+|a|)^i*exp |a| := by
  induction i generalizing k with
  | zero =>
    rw [atom_zero,pow_zero,one_mul,abs_mul,abs_pow,abs_of_nonneg hx.1,abs_of_pos (exp_pos _)]
    have hh : a*x ≤ |a| := (mul_le_mul_of_nonneg_right (le_abs_self a) hx.1).trans
      (mul_le_of_le_one_right (abs_nonneg _) hx.2)
    exact (mul_le_of_le_one_left (exp_pos _).le (pow_le_one₀ hx.1 hx.2)).trans (exp_le_exp.mpr hh)
  | succ i ih =>
    cases k with
    | zero =>
      rw [atom_low,abs_mul,Nat.cast_zero,zero_add,pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa using ih 0) (abs_nonneg _)
    | succ k =>
      rw [atom_step,Nat.cast_succ]
      have hh : |atom a k i x| ≤ ((k:ℝ)+1+|a|)^i*exp |a| := by
        apply (ih k).trans
        gcongr
        linarith
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < (k:ℝ)+1)]
      have hh' := ih (k+1)
      rw [Nat.cast_succ] at hh'
      exact (add_le_add (mul_le_mul_of_nonneg_left hh (by positivity))
        (mul_le_mul_of_nonneg_left hh' (abs_nonneg _))).trans_eq (by ring)


/-! ## Real interpolation with controlled derivatives -/

def raise (a : ℝ) (f : Jet) : Jet := fun n x =>
  (x-a)*f n x+(n:ℝ)*f (n-1) x

lemma Smooth.raise {f : Jet} (hf : Smooth f) (a : ℝ) : Smooth (TwoLogs.raise a f) := by
  intro i x
  have h := (hasDerivAt_id' x).sub_const a
  cases i with
  | zero =>
    convert! (h.mul (hf 0 x)).add ((hf (0-1) x).const_mul (0:ℝ)) using 1
    all_goals (try funext y); simp [TwoLogs.raise] <;> ring
  | succ i =>
    convert! (h.mul (hf (i+1) x)).add ((hf i x).const_mul ((i:ℝ)+1)) using 1
    all_goals (try funext y); simp [TwoLogs.raise] <;> ring

def nodes : List ℝ → Jet
  | [] => atom 0 0
  | a::l => raise a (nodes l)

lemma smooth_nodes (l : List ℝ) : Smooth (nodes l) := by
  induction l with
  | nil => exact smooth_atom 0 0
  | cons a l ih => exact ih.raise a

lemma nodes_eval (l : List ℝ) (x : ℝ) :
    nodes l 0 x=(l.map (fun a => x-a)).prod := by
  induction l with
  | nil => simp [nodes,atom_zero]
  | cons a l ih => simp [nodes,raise,ih]

lemma nodes_list (s : Finset ℝ) (x : ℝ) : nodes s.toList 0 x=∏ a ∈ s, (x-a) := by
  rw [nodes_eval,Finset.prod_map_toList]

lemma nodes_zero (l : List ℝ) (k : ℕ) (x : ℝ) (hk : l.length < k) :
    nodes l k x=0 := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => simp at hk
    | succ k => simp [nodes,atom_low]
  | cons a l ih =>
    simp only [List.length_cons] at hk
    rw [nodes]
    simp only [raise,ih k (by omega),ih (k-1) (by omega),mul_zero,add_zero]

lemma nodes_top (l : List ℝ) (x : ℝ) :
    nodes l l.length x=(l.length.factorial:ℝ) := by
  induction l with
  | nil => simp [nodes,atom_zero]
  | cons a l ih =>
    simp only [List.length_cons,nodes,raise,Nat.add_sub_cancel,
      nodes_zero l (l.length+1) x (by omega),ih,mul_zero,zero_add,Nat.factorial_succ,Nat.cast_mul]

lemma nodes_bound (l : List ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hl : ∀ a ∈ l, a ∈ Icc (0:ℝ) 1) (M k : ℕ) (hk : k ≤ M) :
    |nodes l k x| ≤ (1+(M:ℝ))^l.length := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => simp [nodes,atom_zero]
    | succ k => simp [nodes,atom_low]
  | cons a l ih =>
    have ha := hl a (List.mem_cons_self ..)
    have hr : |x-a| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1,ha.2],by linarith [hx.2,ha.1]⟩
    have ht (b : ℝ) (hb : b ∈ l) := hl b (List.mem_cons_of_mem a hb)
    rw [nodes,List.length_cons,pow_succ',add_mul]
    unfold raise
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    exact add_le_add (mul_le_mul hr (ih ht k hk) (abs_nonneg _) (by norm_num))
      (mul_le_mul (by exact_mod_cast hk) (ih ht (k-1) (by omega)) (abs_nonneg _) (by positivity))

lemma nodes_ne {s : Finset ℝ} {x : ℝ} (hx : x ∉ s) : nodes s.toList 0 x ≠ 0 := by
  rw [nodes_list]
  exact Finset.prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr (by rintro rfl;exact hx ha)

lemma nodes_mem {s : Finset ℝ} {x : ℝ} (hx : x ∈ s) : nodes s.toList 0 x = 0 := by
  rw [nodes_list]
  exact Finset.prod_eq_zero hx (sub_self x)

lemma lagrange {s : Finset ℝ} {f : Jet} {D E : ℝ}
    (hs : ∀ x ∈ s, x ∈ Icc (0:ℝ) 1)
    (hd : 1 ≤ D) (hsep : ∀ x ∈ s, ∀ y ∈ s, x≠y → 1 ≤ D*|x-y|)
    (hz : 0 ≤ E) (he : ∀ x ∈ s, |f 0 x| ≤ E) (M : ℕ) :
    ∃ P : Jet, Smooth P ∧ (∀ x ∈ s, P 0 x=f 0 x) ∧
      ∀ x ∈ Icc (0:ℝ) 1, ∀ k ≤ M,
        |P k x| ≤ (s.card:ℝ)*(E*D^s.card*(1+(M:ℝ))^s.card) := by
  classical
  let H := fun a : ℝ => nodes (s.erase a).toList
  let c := fun a => f 0 a/H a 0 a
  have hn (a : ℝ) : H a 0 a ≠ 0 := nodes_ne (Finset.notMem_erase a s)
  have hp : 0 ≤ D := by linarith
  have hc (a : ℝ) (ha : a ∈ s) : |c a| ≤ E*D^s.card := by
    have hl : 1 ≤ ∏ b ∈ s.erase a, (D*|a-b|) := Finset.one_le_prod fun b hb =>
      hsep a ha b (Finset.mem_of_mem_erase hb) (Ne.symm (Finset.mem_erase.mp hb).1)
    rw [Finset.prod_mul_distrib,Finset.prod_const,← Finset.abs_prod,← nodes_list] at hl
    have hh : 1 ≤ D^s.card*|H a 0 a| := hl.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hd Finset.card_erase_le) (abs_nonneg _))
    unfold c
    rw [abs_div]
    apply (div_le_iff₀ (abs_pos.mpr (hn a))).mpr
    rw [mul_assoc]
    exact (he a ha).trans (le_mul_of_one_le_right hz hh)
  refine ⟨∑ a ∈ s, c a • H a,smooth_sum _ _ (fun a _ => (smooth_nodes _).smul _),?_,?_⟩
  · intro x hx
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem x hx]
    · exact div_mul_cancel₀ _ (hn x)
    intro a ha hne
    rw [show H a 0 x=0 from nodes_mem (Finset.mem_erase.mpr ⟨Ne.symm hne,hx⟩),mul_zero]
  intro x hx k hk
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro a ha
  have hl (b : ℝ) (hb : b ∈ (s.erase a).toList) := hs b
    (Finset.mem_of_mem_erase (Finset.mem_toList.mp hb))
  rw [abs_mul]
  have hh := nodes_bound _ hx hl M k hk
  rw [Finset.length_toList] at hh
  exact mul_le_mul (hc a ha) (hh.trans (pow_le_pow_right₀ (by simp) Finset.card_erase_le))
    (abs_nonneg _) (by positivity)


lemma shift (m i : ℕ) (f : Jet) (x : ℝ) :
    chain (List.replicate m 0) f i x = f (i+m) x := by
  induction m generalizing i with
  | zero => simp [chain_nil]
  | succ m ih =>
    rw [List.replicate_succ,chain_cons,op_apply,zero_mul,sub_zero,ih]
    rw [show i+1+m=i+(m+1) by omega]

lemma ordinary_rolle {f : Jet} (hf : Smooth f) {m : ℕ} (hz : Zeros (m+1) f) :
    ∃ x ∈ Icc (0:ℝ) 1, f m x=0 := by
  obtain ⟨x,hx,h⟩ := chain_zero hf (List.replicate m 0) (by simpa using hz)
  rw [shift,zero_add] at h
  exact ⟨x,hx,h⟩

lemma nodes_unit (s : Finset ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hs : ∀ a ∈ s, a ∈ Icc (0:ℝ) 1) : |nodes s.toList 0 x| ≤ 1 := by
  have hl : ∀ a ∈ s.toList, a ∈ Icc (0:ℝ) 1 := by simpa using hs
  simpa using nodes_bound s.toList hx hl 0 0 le_rfl

/-- Interpolation remainder in absolute value, with no lower bound
on the separation of the additional point z from the original nodes. -/
lemma remainder {s : Finset ℝ} {f : Jet} (hf : Smooth f)
    (hs : ∀ x ∈ s, x ∈ Icc (0:ℝ) 1)
    (hz : ∀ x ∈ s, f 0 x=0) (z : ℝ) (h : z ∈ Icc (0:ℝ) 1) :
    ∃ x ∈ Icc (0:ℝ) 1, |f 0 z| * s.card.factorial ≤ |f s.card x| := by
  classical
  by_cases ht : z ∈ s
  · exact ⟨z,h,by simp [hz z ht]⟩
  let c := f 0 z / nodes s.toList 0 z
  have hc : c*nodes s.toList 0 z=f 0 z := div_mul_cancel₀ _ (nodes_ne ht)
  have he : Zeros (s.card+1) (f-c • nodes s.toList) := by
    apply zeros_finset (Finset.card_insert_of_notMem ht)
    intro a ha
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact ⟨h,sub_eq_zero.mpr hc.symm⟩
    exact ⟨hs a ha,by rw [hz a ha,nodes_mem ha];ring⟩
  obtain ⟨x,hx,heq⟩ := ordinary_rolle (hf.sub ((smooth_nodes s.toList).smul c)) he
  have htop := nodes_top s.toList x
  rw [Finset.length_toList] at htop
  change f s.card x-c*nodes s.toList s.card x=0 at heq
  rw [htop] at heq
  refine ⟨x,hx,?_⟩
  rw [sub_eq_zero.mp heq,abs_mul,abs_of_nonneg (Nat.cast_nonneg s.card.factorial : (0:ℝ) ≤ s.card.factorial),← hc,abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (nodes_unit s h hs))
    (Nat.cast_nonneg _)

/-- Derivative bound plus the expense of correcting small, nonzero samples. -/
lemma extrapolate {s : Finset ℝ} {f : Jet} {D E H : ℝ} (hf : Smooth f)
    (hs : ∀ x ∈ s, x ∈ Icc (0:ℝ) 1)
    (hd : 1 ≤ D) (hsep : ∀ x ∈ s, ∀ y ∈ s, x≠y → 1 ≤ D*|x-y|)
    (hz : 0 ≤ E) (he : ∀ x ∈ s, |f 0 x| ≤ E)
    (hh : ∀ x ∈ Icc (0:ℝ) 1, |f s.card x| ≤ H*(s.card.factorial:ℝ))
    (z : ℝ) (h : z ∈ Icc (0:ℝ) 1) :
    |f 0 z| ≤ H+2*((s.card:ℝ)*(E*D^s.card*(1+(s.card:ℝ))^s.card)) := by
  obtain ⟨P,hp,heq,hb⟩ := lagrange hs hd hsep hz he s.card
  let C := (s.card:ℝ)*(E*D^s.card*(1+(s.card:ℝ))^s.card)
  obtain ⟨x,hx,hr⟩ := remainder (hf.sub hp) hs
    (fun x hx => sub_eq_zero.mpr (heq x hx).symm) z h
  simp only [Pi.sub_apply] at hr
  have h₁ : |P s.card x| ≤ C := hb x hx _ le_rfl
  have h₂ : |P 0 z| ≤ C := hb z h _ (Nat.zero_le _)
  have ht := hr.trans ((abs_sub _ _).trans (add_le_add (hh x hx) h₁))
  have hfac : (1:ℝ) ≤ s.card.factorial := by exact_mod_cast Nat.factorial_pos _
  have hc : 0 ≤ C := (abs_nonneg _).trans h₂
  have h₃ : |f 0 z-P 0 z| ≤ H+C := by
    apply le_of_mul_le_mul_right _ (by linarith only [hfac] : (0:ℝ) < s.card.factorial)
    rw [add_mul]
    exact ht.trans (add_le_add_right (le_mul_of_one_le_right hc hfac) _)
  have h₄ := abs_add_le (f 0 z-P 0 z) (P 0 z)
  rw [sub_add_cancel] at h₄
  change |f 0 z| ≤ H+2*C
  linarith only [h₄,h₂,h₃]


/-! ## Isolating one nonzero coefficient -/

def blocks {ι : Type} (b : ι → ℝ) (k : ℕ) (l : List ι) :=
  l.flatMap (fun i => List.replicate k (b i))

lemma block_cons {ι : Type} (b : ι → ℝ) (k : ℕ) (i : ι) (l : List ι) :
    blocks b k (i::l)=List.replicate k (b i) ++ blocks b k l := by simp [blocks]

lemma block_length {ι : Type} (b : ι → ℝ) (k : ℕ) (l : List ι) :
    (blocks b k l).length=l.length*k := by
  induction l with
  | nil => simp [blocks]
  | cons i l ih => rw [block_cons,List.length_append,List.length_replicate,ih,List.length_cons];ring

lemma block_property {ι : Type} {b : ι → ℝ} {k : ℕ} {l : List ι} {P : ℝ → Prop}
    (h : ∀ i ∈ l, P (b i)) : ∀ x ∈ blocks b k l, P x := by
  intro x hx
  obtain ⟨i,hi,hh⟩ := List.mem_flatMap.mp hx
  rw [(List.mem_replicate.mp hh).2]
  exact h i hi

lemma chain_comm (l m : List ℝ) (f : Jet) : chain l (chain m f)=chain m (chain l f) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [chain_cons,ih,op_chain,chain_cons]

lemma block_kill {ι : Type} (b : ι → ℝ) {k n : ℕ} {l : List ι} (i : ι) (hi : i ∈ l)
    (hn : n < k) : chain (blocks b k l) (atom (b i) n)=0 := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [block_cons,chain_add]
    rcases List.mem_cons.mp hi with h|h
    · subst j
      rw [chain_comm,kill_atom _ _ _ hn,map_zero]
    rw [ih h,map_zero]

def poly {ι : Type} [Fintype ι] {K : ℕ} (b : ι → ℝ) (c : ι → Fin K → ℝ) : Jet :=
  ∑ i, ∑ k, c i k • atom (b i) k.val

lemma smooth_poly {ι : Type} [Fintype ι] {K : ℕ} (b : ι → ℝ) (c : ι → Fin K → ℝ) :
    Smooth (poly b c) :=
  smooth_sum _ _ fun i _ => smooth_sum _ _ fun k _ => (smooth_atom _ _).smul (c i k)

lemma isolate {ι : Type} [Fintype ι] {K : ℕ} (b : ι → ℝ) (c : ι → Fin K → ℝ)
    (i : ι) (k : Fin K) (hk : ∀ j, k < j → c i j=0)
    (l : List ι) (hl : ∀ j, j ≠ i → j ∈ l) :
    let d := blocks b K l
    chain (d ++ List.replicate k.val (b i)) (poly b c) =
      (c i k * (k.val.factorial:ℝ) * (d.map fun a => b i-a).prod) • atom (b i) 0 := by
  classical
  dsimp only
  rw [chain_add,chain_comm]
  simp only [poly,map_sum,map_smul]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single k]
    · rw [chain_comm,top_atom,map_smul,eigen]
      simp only [smul_smul,mul_assoc]
    · intro j _ hne
      rcases hne.lt_or_gt with hj|hj
      · rw [chain_comm,kill_atom _ _ _ (show j.val < k.val from hj),map_zero,smul_zero]
      rw [hk _ hj,zero_smul]
    simp
  · intro j _ hne
    apply Finset.sum_eq_zero
    intro t _
    rw [block_kill b j (hl j hne) t.isLt,map_zero,smul_zero]
  simp

lemma product_lower {d : ℝ} (hd : 0 ≤ d) (a : ℝ) {l : List ℝ}
    (h : ∀ x ∈ l, d ≤ |a-x|) :
    d^l.length ≤ |(l.map fun x => a-x).prod| := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.length_cons,pow_succ',List.map_cons,List.prod_cons,abs_mul]
    exact mul_le_mul (h b (List.mem_cons_self ..))
      (ih fun x hx => h _ (List.mem_cons_of_mem _ hx)) (by positivity) (abs_nonneg _)

lemma Zeros.mono {f : Jet} {m n : ℕ} (hz : Zeros m f) (hn : n ≤ m) : Zeros n f := by
  obtain ⟨u,hu,h⟩ := hz
  exact ⟨fun i => u (Fin.castLE hn i),fun _ _ hij => hu hij,fun _ => h _⟩

lemma leading {ι : Type} {K : ℕ} {c : ι → Fin K → ℝ}
    (h : ∃ i k, c i k ≠ 0) :
    ∃ i k, c i k ≠ 0 ∧ ∀ j, k < j → c i j=0 := by
  classical
  obtain ⟨i,k,hk⟩ := h
  let s := Finset.univ.filter (fun j => c i j ≠ 0)
  have hs : s.Nonempty := ⟨k,by simp [s,hk]⟩
  refine ⟨i,s.max' hs,(Finset.mem_filter.mp (Finset.max'_mem s hs)).2,?_⟩
  intro j hj
  by_contra hne
  exact hj.not_ge (Finset.le_max' s j (by simp [s,hne]))


/-! ## Separation on a real grid -/

/-- A nonzero exponential polynomial with separated nonnegative
frequencies and nonzero coefficients of size at least one cannot
have very small values on an entire separated grid. -/
theorem separation {ι : Type} [Fintype ι] {K : ℕ}
    (b : ι → ℝ) (c : ι → Fin K → ℝ) (grid : Finset ℝ)
    {B d D E : ℝ} (hb : 0 ≤ B) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hfreq : ∀ i, 0 ≤ b i ∧ b i ≤ B)
    (hgap : ∀ i j, i ≠ j → d ≤ |b i-b j|)
    (hc : ∀ i j, c i j ≠ 0 → 1 ≤ |c i j|)
    (hne : ∃ i j, c i j ≠ 0)
    (hcard : grid.card = Fintype.card ι * K)
    (hs : ∀ x ∈ grid, x ∈ Icc (0:ℝ) 1) (hD : 1 ≤ D)
    (hsep : ∀ x ∈ grid, ∀ y ∈ grid, x≠y → 1 ≤ D*|x-y|)
    (hz : 0 ≤ E) (he : ∀ x ∈ grid, |poly b c 0 x| ≤ E) :
    d^grid.card ≤
      (1+B)^grid.card * ((grid.card:ℝ)*(E*D^grid.card*(1+(grid.card:ℝ))^grid.card)) := by
  classical
  obtain ⟨P,hp,hP,hbound⟩ := lagrange hs hD hsep hz he grid.card
  obtain ⟨i,k,hk,hle⟩ := leading hne
  let l := (Finset.univ.erase i).toList
  have hm (j : ι) (hj : j ≠ i) : j ∈ l := by simp [l,hj]
  let A := blocks b K l
  let U := A++List.replicate k.val (b i)
  have hA : A.length+K=grid.card := by
    have hl : l.length+1=Fintype.card ι := by
      simpa [l] using Finset.card_erase_add_one (Finset.mem_univ i)
    unfold A
    rw [block_length,hcard,← hl,add_mul,one_mul]
  have hU : U.length+1 ≤ grid.card := by
    rw [show U.length=A.length+k.val by simp [U]]
    omega
  have hZ : Zeros grid.card (poly b c-P) := by
    apply zeros_finset (s:=grid) rfl
    intro x hx
    exact ⟨hs x hx,sub_eq_zero.mpr (hP x hx).symm⟩
  obtain ⟨x,hx,heq⟩ := chain_zero ((smooth_poly b c).sub hp) U (hZ.mono hU)
  rw [map_sub] at heq
  have hu : chain U (poly b c) 0 x=chain U P 0 x := sub_eq_zero.mp heq
  have hlow : d^grid.card ≤ |chain U (poly b c) 0 x| := by
    have hg : ∀ a ∈ A, d ≤ |b i-a| := by
      apply block_property
      intro j hj
      exact hgap i j (Ne.symm (Finset.mem_erase.mp (Finset.mem_toList.mp hj)).1)
    have h₁ := product_lower hd (b i) hg
    have h₂ : 1 ≤ |c i k * (k.val.factorial:ℝ)| := by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg k.val.factorial : (0:ℝ) ≤ k.val.factorial)]
      exact one_le_mul_of_one_le_of_one_le (hc i k hk) (by exact_mod_cast Nat.factorial_pos _)
    have h₃ : 1 ≤ |atom (b i) 0 0 x| := by
      rw [atom_zero,pow_zero,one_mul,abs_of_pos (exp_pos _),one_le_exp_iff]
      exact mul_nonneg (hfreq i).1 hx.1
    have hid : chain U (poly b c) =
        (c i k * (k.val.factorial:ℝ) * (A.map fun a => b i-a).prod) • atom (b i) 0 :=
      isolate b c i k hle l hm
    rw [hid,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,abs_mul,abs_mul]
    exact le_trans (pow_le_pow_of_le_one hd hd' (by omega : A.length ≤ grid.card))
      ((h₁.trans (le_mul_of_one_le_left (abs_nonneg _) h₂)).trans
        (le_mul_of_one_le_right (by positivity) h₃))
  rw [hu] at hlow
  have hl : ∀ a ∈ U, |a| ≤ B := by
    have h₁ (j : ι) : |b j| ≤ B := (abs_of_nonneg (hfreq j).1).le.trans (hfreq j).2
    intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact block_property (b:=b) (P:=fun t => |t| ≤ B) (fun j _ => h₁ j) a h
    rw [(List.mem_replicate.mp h).2]
    exact h₁ i
  have hhi := chain_bound hb U P 0 x hl (fun n _ hn => hbound x hx n (by omega))
  exact (hlow.trans hhi).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith : 1 ≤ 1+B) (by omega : U.length ≤ grid.card)) (by positivity))


/-! ## Integer linear relations on the small grid

A subring of real tuples is used only through a lower bound on the
product of the coordinates of each nonzero element. -/

section Box

variable {I J U : Type} [Fintype I] [Fintype J] [Fintype U]

def DiscreteNorm (S : Subring (I → ℝ)) : Prop :=
  ∀ a ∈ S, a ≠ 0 → 1 ≤ ∏ i, |a i|

lemma force_zero {S : Subring (I → ℝ)} (hs : DiscreteNorm S)
    {a : I → ℝ} (ha : a ∈ S) (i : I) {B : ℝ} (hb : 1 ≤ B)
    (h : ∀ j, |a j| ≤ B) (hsmall : |a i| * B^(Fintype.card I) < 1) : a=0 := by
  classical
  by_contra hn
  have hl := hs a ha hn
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at hl
  have hu : ∏ j ∈ Finset.univ.erase i, |a j| ≤ B^(Fintype.card I) := by
    apply le_trans (Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => h j))
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ hb Finset.card_erase_le
  exact hsmall.not_ge (hl.trans (mul_le_mul_of_nonneg_left hu (abs_nonneg _)))

lemma box_exists (V : J → U → I → ℝ) {S : Subring (I → ℝ)} (hs : DiscreteNorm S)
    (hn : Nonempty I) (hv : ∀ j u, V j u ∈ S)
    (H L : ℕ)
    (hcard : (2*L+1)^(Fintype.card J*Fintype.card I) < (H+1)^(Fintype.card U))
    (hsize : ∀ (c : U → Fin (H+1)) (j : J) (i : I),
      |∑ u, ((c u).val:ℝ)*V j u i| ≤ L) :
    ∃ c : U → ℤ, (∃ u, c u ≠ 0) ∧ (∀ u, |c u| ≤ H) ∧
      ∀ j i, ∑ u, (c u:ℝ)*V j u i=0 := by
  classical
  let Y := fun (c : U → Fin (H+1)) (j : J) (i : I) =>
    (∑ u, ((c u).val:ℝ)*V j u i)+(L:ℝ)
  have hY (c : U → Fin (H+1)) (j : J) (i : I) : 0 ≤ Y c j i ∧ Y c j i ≤ 2*L := by
    have hh := abs_le.mp (hsize c j i)
    unfold Y
    constructor <;> linarith
  let box := fun (c : U → Fin (H+1)) (ji : J × I) =>
    (⟨⌊Y c ji.1 ji.2⌋₊,by
      apply (Nat.floor_lt (hY c _ _).1).mpr
      push_cast
      linarith [(hY c ji.1 ji.2).2]⟩ : Fin (2*L+1))
  have hlt : Fintype.card (J × I → Fin (2*L+1)) <
      Fintype.card (U → Fin (H+1)) := by
    simpa only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin] using hcard
  obtain ⟨c,d,hcd,hbox⟩ := Fintype.exists_ne_map_eq_of_card_lt box hlt
  let e : U → ℤ := fun u => ((c u).val:ℤ)-(d u).val
  refine ⟨e,?_,?_,?_⟩
  · by_contra! h
    apply hcd
    ext u
    have hu := h u
    unfold e at hu
    omega
  · intro u
    unfold e
    rw [abs_le]
    constructor <;> omega
  intro j
  let v : I → ℝ := ∑ u, (e u:I → ℝ)*V j u
  have hm : v ∈ S := S.sum_mem (fun u _ => S.mul_mem (intCast_mem S _) (hv j u))
  have he (i : I) : v i = Y c j i-Y d j i := by
    unfold v
    rw [Finset.sum_apply]
    simp only [Pi.mul_apply,Pi.intCast_apply]
    simp only [e,Int.cast_sub,
      Int.cast_natCast,sub_mul,Finset.sum_sub_distrib,Y]
    ring
  have hclose (i : I) : |v i| < 1 := by
    have ht : ⌊Y c j i⌋₊=⌊Y d j i⌋₊ :=
      congrArg Fin.val (congrFun hbox (j,i))
    have h₁ := Nat.floor_le (hY c j i).1
    have h₂ := Nat.lt_floor_add_one (Y c j i)
    rw [ht] at h₁ h₂
    rw [he]
    exact abs_lt.mpr (by
      constructor <;> linarith [Nat.floor_le (hY d j i).1,Nat.lt_floor_add_one (Y d j i)])
  obtain ⟨i⟩ := hn
  have hv0 := force_zero hs hm i (B:=1) le_rfl (fun j => (hclose j).le) (by simpa using hclose i)
  intro j'
  simpa only [v,Finset.sum_apply,Pi.mul_apply,Pi.intCast_apply,Pi.zero_apply] using
    congrFun hv0 j'

end Box


/-! ## Propagation of small values -/

lemma poly_bound {ι : Type} [Fintype ι] {K : ℕ} (b : ι → ℝ) (c : ι → Fin K → ℝ)
    {B C : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hb' : ∀ i, |b i| ≤ B) (hc' : ∀ i j, |c i j| ≤ C)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (s : ℕ) :
    |poly b c s x| ≤ ((Fintype.card ι:ℝ) * K)*(C*exp B)*((K:ℝ)+B)^s := by
  have h (i : ι) (j : Fin K) :
      |c i j * atom (b i) j.val s x| ≤ C*(((K:ℝ)+B)^s*exp B) := by
    rw [abs_mul]
    apply mul_le_mul (hc' i j) _ (abs_nonneg _) hc
    apply (atom_bound (b i) x j.val s hx).trans
    have hh : (j.val:ℝ) ≤ K := by exact_mod_cast j.isLt.le
    have hh' := hb' i
    gcongr
  simp only [poly,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h i j)).trans_eq ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

/-- On the larger grid the exponential polynomial is either tiny or
at least A in absolute value. It cannot be tiny on all of the
smaller grid if its high derivative and nonzero coefficients obey
the displayed bounds. -/
theorem propagation {ι : Type} [Fintype ι] {K : ℕ}
    (b : ι → ℝ) (c : ι → Fin K → ℝ) (s g : Finset ℝ)
    {B d D E H A : ℝ} (hb : 0 ≤ B) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hfreq : ∀ i, 0 ≤ b i ∧ b i ≤ B)
    (hgap : ∀ i j, i ≠ j → d ≤ |b i-b j|)
    (hc : ∀ i j, c i j ≠ 0 → 1 ≤ |c i j|)
    (hne : ∃ i j, c i j ≠ 0)
    (hcard : g.card = Fintype.card ι * K) (hsg : s ⊆ g)
    (hg : ∀ x ∈ g, x ∈ Icc (0:ℝ) 1) (hD : 1 ≤ D)
    (hsep : ∀ x ∈ g, ∀ y ∈ g, x≠y → 1 ≤ D*|x-y|)
    (hz : 0 ≤ E) (he : ∀ x ∈ s, |poly b c 0 x| ≤ E)
    (hh : ∀ x ∈ Icc (0:ℝ) 1, |poly b c s.card x| ≤ H*(s.card.factorial:ℝ))
    (ha : ∀ x ∈ g, |poly b c 0 x| ≤ E ∨ A ≤ |poly b c 0 x|)
    (hr : H+2*((s.card:ℝ)*(E*D^s.card*(1+(s.card:ℝ))^s.card)) < A) :
    d^g.card ≤ (1+B)^g.card * ((g.card:ℝ)*(E*D^g.card*(1+(g.card:ℝ))^g.card)) := by
  apply separation b c g hb hd hd' hfreq hgap hc hne hcard hg hD hsep hz
  intro x hx
  refine (ha x hx).resolve_right (not_le.mpr ?_)
  exact (extrapolate (smooth_poly b c) (fun y hy => hg _ (hsg hy)) hD
    (fun y hy z hz => hsep _ (hsg hy) _ (hsg hz)) hz he hh x (hg x hx)).trans_lt hr

lemma factorial_bound {m : ℕ} {R : ℝ} (hr : 0 ≤ R)
    (h : R*exp 9 ≤ m) : R^m ≤ exp (-8*m)*(m.factorial:ℝ) := by
  have ht := pow_le_pow_left₀ (by positivity : 0 ≤ R*exp 9) h m
  rw [mul_pow,← exp_nat_mul] at ht
  have hs := Real.pow_div_factorial_le_exp (x:=(m:ℝ)) (by positivity) m
  have hh := (div_le_iff₀ (by positivity : (0:ℝ) < m.factorial)).mp hs
  apply le_of_mul_le_mul_right _ (exp_pos ((m:ℝ)*9))
  apply (ht.trans hh).trans_eq
  rw [mul_right_comm,← exp_add,show -8*(m:ℝ)+m*9=m by ring]


/-! ## Explicit estimates for real exponentials -/

lemma exp_distance {x y A : ℝ} (hx : x ≤ A) (hy : y ≤ A) :
    |exp x - exp y| ≤ exp A * |x-y| := by
  have hh (s t : ℝ) (hs : s ≤ A) (hst : t ≤ s) :
      exp s-exp t ≤ exp A * (s-t) := by
    have he := Real.add_one_le_exp (t-s)
    rw [exp_sub] at he
    have hl := (le_div_iff₀ (exp_pos s)).mp he
    exact le_trans (b:=exp s*(s-t)) (by linarith only [hl])
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hs) (sub_nonneg.mpr hst))
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact hh x y hx h
  rw [abs_sub_comm (exp x) (exp y),abs_sub_comm x y,
    abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h)),abs_of_nonneg (sub_nonneg.mpr h)]
  exact hh y x hy h

lemma geometric_bound {a A : ℝ} (h : |a| ≤ exp A) (n : ℕ) :
    |a^n| ≤ exp ((n:ℝ)*A) := by
  rw [abs_pow,exp_nat_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) h n

lemma sum_size {ι : Type} (s : Finset ι) (f : ι → ℝ) (C : ℝ)
    (h : ∀ i ∈ s, |f i| ≤ C) : |∑ i ∈ s, f i| ≤ (s.card:ℝ)*C := by
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans_eq
    (by rw [Finset.sum_const,nsmul_eq_mul]))

lemma mesh_error {m n i j : ℕ} (hn : 0 < n)
    (a b : ℝ) (l : ℕ) :
    (l:ℝ)*(i*a+j*b) - ((l:ℝ)*a/n)*(i*(n:ℝ)+j*m) =
      -((l:ℝ)*j/n)*(m*a-n*b) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

lemma scale_exp {x y a b : ℝ} {i j l : ℕ} (ha : x=exp a) (hb : y=exp b) :
    (x^i*y^j)^l = exp ((l:ℝ)*(i*a+j*b)) := by
  rw [ha,hb,exp_nat_mul,exp_add,exp_nat_mul,exp_nat_mul]

lemma mesh_separated {m n : ℕ} (hc : Nat.Coprime m n)
    {i i' j j' : ℕ} (hj : j < n) (hj' : j' < n)
    (h : i*n+j*m=i'*n+j'*m) : i=i' ∧ j=j' := by
  have hh : j*m ≡ j'*m [MOD n] := by
    have h₁ : i*n+j*m ≡ j*m [MOD n] := by
      simp
    have h₂ : i'*n+j'*m ≡ j'*m [MOD n] := by
      simp
    rw [h] at h₁
    exact h₁.symm.trans h₂
  have hjj := Nat.ModEq.cancel_right_of_coprime hc.symm hh
  have hje : j=j' := by
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hj'] using hjj
  rw [hje] at h
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) (Nat.add_right_cancel h),hje⟩


/-! ## The two nested grids -/

abbrev Pad (R : ℕ) := Fin R × Fin R

def weight (m n : ℕ) {R : ℕ} (w : Pad R) : ℕ := w.1.val*n+w.2.val*m

def sample (m n : ℕ) (D : ℝ) {R : ℕ} (w : Pad R) : ℝ :=
  (weight m n w:ℝ)/D

def grid (m n R : ℕ) (D : ℝ) : Finset ℝ :=
  Finset.univ.image (fun w : Pad R => sample m n D w)

lemma weight_inj {m n R : ℕ} (hc : Nat.Coprime m n) (hr : R ≤ n) :
    Function.Injective (weight m n (R:=R)) := by
  intro a b h
  have hh := mesh_separated hc (a.2.isLt.trans_le hr) (b.2.isLt.trans_le hr) h
  exact Prod.ext (Fin.ext hh.1) (Fin.ext hh.2)

lemma sample_inj {m n R : ℕ} (hc : Nat.Coprime m n) (hr : R ≤ n)
    {D : ℝ} (hd : 0 < D) : Function.Injective (sample m n D (R:=R)) := by
  intro a b h
  unfold sample at h
  have he := (div_left_inj' hd.ne').mp h
  exact weight_inj hc hr (by exact_mod_cast he)

lemma grid_card {m n R : ℕ} (hc : Nat.Coprime m n) (hr : R ≤ n)
    {D : ℝ} (hd : 0 < D) : (grid m n R D).card=R^2 := by
  unfold grid
  rw [Finset.card_image_of_injective _ (sample_inj hc hr hd)]
  simp [Pad,sq]

lemma grid_subset {m n R S : ℕ} (hrs : R ≤ S) (D : ℝ) :
    grid m n R D ⊆ grid m n S D := by
  intro t ht
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp ht
  exact Finset.mem_image.mpr ⟨(Fin.castLE hrs w.1,Fin.castLE hrs w.2),Finset.mem_univ _,rfl⟩

lemma weight_le {m n R : ℕ} (hm : m ≤ n) (w : Pad R) :
    weight m n w ≤ 2*R*n := by
  unfold weight
  have h := Nat.mul_le_mul w.1.isLt.le (le_refl n)
  have h' := Nat.mul_le_mul w.2.isLt.le hm
  nlinarith only [h,h']

lemma in_grid {m n R : ℕ} (hm : m ≤ n) {D : ℝ} (hd : 0 < D)
    (h : 2*(R:ℝ)*n ≤ D) : ∀ x ∈ grid m n R D, x ∈ Icc (0:ℝ) 1 := by
  intro x hx
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hx
  unfold sample
  exact ⟨by positivity,(div_le_iff₀ hd).mpr (by
    rw [one_mul]
    exact le_trans (by exact_mod_cast weight_le hm w) h)⟩

lemma separated_grid (m n R : ℕ) {D : ℝ} (hd : 0 < D) :
    ∀ x ∈ grid m n R D, ∀ y ∈ grid m n R D, x≠y → 1 ≤ D*|x-y| := by
  intro x hx y hy hxy
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
  have h : weight m n a ≠ weight m n b := by
    intro he
    exact hxy (by unfold sample;rw [he])
  have ht : (1:ℤ) ≤ |(weight m n a:ℤ)-weight m n b| := by
    have := abs_pos.mpr (show (weight m n a:ℤ)-weight m n b ≠ 0 by omega)
    omega
  unfold sample
  rw [← sub_div,abs_div,abs_of_pos hd,mul_div_cancel₀ _ hd.ne']
  exact_mod_cast ht


/-! ## Evaluation of the coefficient box at a grid point -/

section Entries

variable {I : Type} {P K R : ℕ}

def entry (a b : I → ℝ) (m n : ℕ) (w : Pad R) (q : Fin P × Fin K) (i : I) :=
  (weight m n w:ℝ)^q.2.val * ((a i)^w.1.val*(b i)^w.2.val)^q.1.val

def evaluate (a b : I → ℝ) (m n : ℕ) (c : Fin P × Fin K → ℤ) (w : Pad R) : I → ℝ :=
  ∑ q, (c q:I → ℝ) * entry a b m n w q

lemma entry_mem {S : Subring (I → ℝ)} {a b : I → ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (m n : ℕ) (w : Pad R) (q : Fin P × Fin K) : entry a b m n w q ∈ S := by
  have h := S.mul_mem (S.pow_mem (natCast_mem S (weight m n w)) q.2.val)
    (S.pow_mem (S.mul_mem (S.pow_mem ha w.1.val) (S.pow_mem hb w.2.val)) q.1.val)
  exact h

lemma evaluate_mem {S : Subring (I → ℝ)} {a b : I → ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (m n : ℕ) (c : Fin P × Fin K → ℤ) (w : Pad R) : evaluate a b m n c w ∈ S :=
  S.sum_mem (fun q _ => S.mul_mem (intCast_mem S _) (entry_mem ha hb m n w q))

lemma evaluate_apply (a b : I → ℝ) (m n : ℕ) (c : Fin P × Fin K → ℤ)
    (w : Pad R) (i : I) : evaluate a b m n c w i =
      ∑ q, (c q:ℝ)*entry a b m n w q i := by
  simp only [evaluate,Finset.sum_apply,Pi.mul_apply,Pi.intCast_apply]

lemma power_bound {a b : ℝ} (ha : |a| ≤ exp 50) (hb : |b| ≤ exp 50)
    (w : Pad R) (q : Fin P) {B : ℝ} (h : 100*(R:ℝ)*P ≤ B) :
    |(a^w.1.val*b^w.2.val)^q.val| ≤ exp B := by
  have h₁ := geometric_bound ha w.1.val
  have h₂ := geometric_bound hb w.2.val
  have hh := mul_le_mul h₁ h₂ (abs_nonneg _) (exp_pos _).le
  rw [← abs_mul,← exp_add] at hh
  have hr : (w.1.val:ℝ)*50+(w.2.val:ℝ)*50 ≤ 100*(R:ℝ) := by
    have hu : (w.1.val:ℝ) ≤ R := by exact_mod_cast w.1.isLt.le
    have hv : (w.2.val:ℝ) ≤ R := by exact_mod_cast w.2.isLt.le
    linarith
  refine (geometric_bound hh q.val).trans (exp_le_exp.mpr (le_trans ?_ h))
  rw [mul_comm (100*(R:ℝ))]
  exact mul_le_mul (by exact_mod_cast q.isLt.le) hr (by positivity) (by positivity)

lemma weight_bound {m n : ℕ} (hm : m ≤ n) (w : Pad R) {D : ℝ}
    (hd : 1 ≤ D) (hs : 2*(R:ℝ)*n ≤ D) (j : Fin K) :
    (weight m n w:ℝ)^j.val ≤ D^K := by
  have hle : (weight m n w:ℝ) ≤ D := (by exact_mod_cast weight_le hm w :
      (weight m n w:ℝ) ≤ 2*(R:ℝ)*n).trans hs
  exact (pow_le_pow_left₀ (by positivity) hle _).trans (pow_le_pow_right₀ hd j.isLt.le)

lemma entry_bound {a b : I → ℝ} {m n : ℕ} (hm : m ≤ n) (w : Pad R)
    {D B : ℝ} (hd : 1 ≤ D) (hs : 2*(R:ℝ)*n ≤ D) (hB : 100*(R:ℝ)*P ≤ B)
    (q : Fin P × Fin K) (i : I) (ha : |a i| ≤ exp 50) (hb : |b i| ≤ exp 50) :
    |entry a b m n w q i| ≤ D^K * exp B := by
  unfold entry
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (weight m n w:ℝ)^q.2.val)]
  exact mul_le_mul (weight_bound hm w hd hs _) (power_bound ha hb w _ hB)
    (abs_nonneg _) (by positivity)

lemma table_bound {a b : I → ℝ} {m n : ℕ} (hm : m ≤ n) (w : Pad R)
    {D B H : ℝ} (hd : 1 ≤ D) (hs : 2*(R:ℝ)*n ≤ D) (hB : 100*(R:ℝ)*P ≤ B)
    (i : I) (ha : |a i| ≤ exp 50) (hb : |b i| ≤ exp 50)
    (c : Fin P × Fin K → ℝ) (hc : ∀ q, |c q| ≤ H) :
    |∑ q, c q*entry a b m n w q i| ≤ (P:ℝ)*K*(H*D^K*exp B) := by
  have h (q : Fin P × Fin K) (_ : q ∈ Finset.univ) :
      |c q*entry a b m n w q i| ≤ H*D^K*exp B := by
    rw [abs_mul,mul_assoc H]
    exact mul_le_mul (hc q) (entry_bound hm w hd hs hB q i ha hb)
      (abs_nonneg _) ((abs_nonneg _).trans (hc q))
  simpa using sum_size Finset.univ (fun q => c q*entry a b m n w q i) _ h

end Entries


section Evaluation

variable {I : Type} [Fintype I] {P K R : ℕ}

def scaled (D : ℝ) (c : Fin P × Fin K → ℤ) (l : Fin P) (k : Fin K) :=
  (c (l,k):ℝ)*D^k.val

def freq (a D : ℝ) (n : ℕ) (l : Fin P) := (l.val:ℝ)*a/n*D

lemma scaled_gt {c : Fin P × Fin K → ℤ} {D : ℝ} (hd : 1 ≤ D)
    (i : Fin P) (j : Fin K) (h : scaled D c i j ≠ 0) : 1 ≤ |scaled D c i j| := by
  have h₁ : c (i,j) ≠ 0 := by intro hc;simp [scaled,hc] at h
  have h₂ : (1:ℤ) ≤ |c (i,j)| := by have := abs_pos.mpr h₁;omega
  rw [scaled,abs_mul,abs_of_nonneg (by positivity : 0 ≤ D^j.val)]
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast h₂) (one_le_pow₀ hd)

lemma scaled_ne {c : Fin P × Fin K → ℤ} {D : ℝ} (hd : 1 ≤ D)
    (hne : ∃ j, c j ≠ 0) : ∃ i j, scaled D c i j ≠ 0 := by
  obtain ⟨⟨i,j⟩,h⟩ := hne
  exact ⟨i,j,mul_ne_zero (by exact_mod_cast h) (pow_ne_zero _ (by linarith : D ≠ 0))⟩

lemma scaled_le {c : Fin P × Fin K → ℤ} {D : ℝ} (hd : 1 ≤ D)
    {H : ℕ} (h : ∀ q, |c q| ≤ H) (l : Fin P) (j : Fin K) :
    |scaled D c l j| ≤ H*D^K := by
  rw [scaled,abs_mul,abs_of_nonneg (by positivity : 0 ≤ D^j.val)]
  exact mul_le_mul (by exact_mod_cast h (l,j)) (pow_le_pow_right₀ hd j.isLt.le)
    (by positivity) (by positivity)

lemma small_relations (S : Subring (I → ℝ)) (hs : DiscreteNorm S)
    (a b : I → ℝ) (ha : a ∈ S) (hb : b ∈ S) (hα : ∀ i, |a i| ≤ exp 50)
    (hβ : ∀ i, |b i| ≤ exp 50) (hi : Nonempty I)
    {m n : ℕ} (hm : m ≤ n) {D B : ℝ} (hd : 1 ≤ D)
    (hw : 2*(R:ℝ)*n ≤ D) (hB : 100*(R:ℝ)*P ≤ B) (H L : ℕ)
    (hsize : (P:ℝ)*K*((H:ℝ)*D^K*exp B) ≤ L)
    (hcard : (2*L+1)^(R^2*Fintype.card I)<(H+1)^(P*K)) :
    ∃ c : Fin P × Fin K → ℤ, (∃ u, c u ≠ 0) ∧ (∀ u, |c u| ≤ H) ∧
      ∀ w : Pad R, ∀ i, evaluate a b m n c w i=0 := by
  have hcount : (2*L+1)^(Fintype.card (Pad R)*Fintype.card I) <
      (H+1)^Fintype.card (Fin P × Fin K) := by simpa [Pad,sq] using hcard
  obtain ⟨c,hne,hh,hv⟩ := box_exists
    (fun (w : Pad R) (q : Fin P × Fin K) => entry a b m n w q) hs hi
    (fun w q => entry_mem ha hb m n w q) H L hcount (by
      intro c w i
      refine (table_bound hm w hd hw hB i (hα i) (hβ i) (fun u => ((c u).val:ℝ)) ?_).trans hsize
      intro u
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (Nat.le_of_lt_succ (c u).isLt))
  exact ⟨c,hne,hh,fun w i => by rw [evaluate_apply];exact hv w i⟩

lemma poly_eval (a D : ℝ) (m n : ℕ) (hd : 1 ≤ D)
    (c : Fin P × Fin K → ℤ) (w : Pad R) :
    poly (freq a D n) (scaled D c) 0 (sample m n D w) =
      ∑ q : Fin P × Fin K, (c q:ℝ)*(weight m n w:ℝ)^q.2.val *
        exp (((q.1.val:ℝ)*a/n)*(weight m n w:ℝ)) := by
  have hz : D ≠ 0 := by linarith
  simp only [poly,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,atom_zero]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  unfold scaled freq sample
  rw [mul_assoc _ D, mul_div_cancel₀ _ hz]
  rw [← mul_assoc, mul_assoc _ (D^_),← mul_pow,mul_div_cancel₀ _ hz]

omit [Fintype I] in
lemma distance_at (a b : I → ℝ) (z : I) {α β D B L : ℝ}
    (ha : a z=exp α) (hb : b z=exp β)
    {m n H : ℕ} (hm : m ≤ n) (hn : 0 < n) (hr : R ≤ n)
    (hd : 1 ≤ D) (hs : 2*(R:ℝ)*n ≤ D)
    (hδ : |m*α-n*β| ≤ exp (-L)) (c : Fin P × Fin K → ℤ) (hc : ∀ q, |c q| ≤ H)
    (w : Pad R)
    (hleft : ∀ l : Fin P, (l.val:ℝ)*(w.1.val*α+w.2.val*β) ≤ B)
    (hright : ∀ l : Fin P, (l.val:ℝ)*α/n*(weight m n w:ℝ) ≤ B) :
    |evaluate a b m n c w z - poly (freq α D n) (scaled D c) 0 (sample m n D w)| ≤
      ((P:ℝ)*K*(H*D^K*exp B))*P*exp (-L) := by
  rw [evaluate_apply,poly_eval _ _ _ _ hd,← Finset.sum_sub_distrib]
  let V := (H:ℝ)*D^K*(exp B*(P*exp (-L)))
  have h (q : Fin P × Fin K) :
      |(c q:ℝ)*entry a b m n w q z - (c q:ℝ)*(weight m n w:ℝ)^q.2.val *
        exp (((q.1.val:ℝ)*α/n)*(weight m n w:ℝ))| ≤ V := by
    have hmul : (q.1.val:ℝ)*w.2.val/n ≤ P := by
      apply (div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr
      exact mul_le_mul (by exact_mod_cast q.1.isLt.le)
        (by exact_mod_cast w.2.isLt.le.trans hr) (by positivity) (by positivity)
    have hdiff := exp_distance (hleft q.1) (hright q.1)
    have he : (q.1.val:ℝ)*(w.1.val*α+w.2.val*β) - (q.1.val:ℝ)*α/n*(weight m n w:ℝ) =
        -((q.1.val:ℝ)*w.2.val/n)*(m*α-n*β) := by
      simpa only [weight,Nat.cast_add,Nat.cast_mul] using
        mesh_error (m:=m) (i:=w.1.val) (j:=w.2.val) hn α β q.1.val
    rw [he,abs_mul,abs_neg,abs_of_nonneg (by positivity :
      0 ≤ (q.1.val:ℝ)*w.2.val/n)] at hdiff
    have hdist := hdiff.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hmul hδ (abs_nonneg _) (by positivity)) (exp_pos _).le)
    rw [entry,scale_exp ha hb,← mul_assoc,← mul_sub,abs_mul,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (weight m n w:ℝ)^q.2.val)]
    exact mul_le_mul (mul_le_mul (by exact_mod_cast hc q) (weight_bound hm w hd hs _)
      (by positivity) (by positivity)) hdist (abs_nonneg _) (by positivity)
  apply le_trans (sum_size _ _ V (fun q _ => h q))
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,V]
  apply le_of_eq
  ring

end Evaluation


/-! ## Quantitative criterion with separate scalar hypotheses -/

structure Layout where
  R : ℕ
  T : ℕ
  P : ℕ
  K : ℕ
  H : ℕ
  Z : ℕ
  m : ℕ
  n : ℕ
  L : ℝ
  D : ℝ
  B : ℝ
  d : ℝ
  V : ℝ
  E : ℝ
  A : ℝ
  J : ℝ
  npos : 0 < n
  index : m ≤ n
  coprime : Nat.Coprime m n
  left : R ≤ T
  right : T ≤ n
  count : T^2=P*K
  Ddef : D=2*(T:ℝ)*n
  Dmin : 1 ≤ D
  Bdef : B=100*(T:ℝ)*P
  dpos : 0 ≤ d
  dmax : d ≤ 1
  Epos : 0 ≤ E
  Vmin : 1 ≤ V
  Vmax : V ≤ Z
  boxes : (2*Z+1)^(R^2*24)<(H+1)^(P*K)
  amplitudes : (P:ℝ)*K*((H:ℝ)*D^K*exp B) ≤ V
  accuracy : V*P*exp (-L) ≤ E
  exactness : (A+E)*V^24 < 1
  threshold : 0 ≤ A
  derivative : ((K:ℝ)+B)*exp 9 ≤ ((R^2:ℕ):ℝ)
  decay : V*exp (-8*((R^2:ℕ):ℝ)) ≤ J
  extend : J+2*(((R^2:ℕ):ℝ)*(E*D^(R^2)*(1+((R^2:ℕ):ℝ))^(R^2))) < A
  independent : (1+B)^(T^2) * (((T^2:ℕ):ℝ)*(E*D^(T^2)*(1+((T^2:ℕ):ℝ))^(T^2))) < d^(T^2)

namespace Layout

variable (p : Layout)

lemma Bpos : 0 ≤ p.B := by rw [p.Bdef];positivity

lemma mesh (r : ℕ) (h : r ≤ p.T) : 2*(r:ℝ)*p.n ≤ p.D := by
  rw [p.Ddef];gcongr

lemma frequencies {α : ℝ} (hα : p.d ≤ α) (hu : α ≤ 50) (i : Fin p.P) :
    0 ≤ freq α p.D p.n i ∧ freq α p.D p.n i ≤ p.B := by
  have ha := p.dpos.trans hα
  have hn := p.npos
  have hi : (i.val:ℝ) ≤ p.P := by exact_mod_cast i.isLt.le
  rw [freq,p.Ddef,p.Bdef]
  refine ⟨by positivity,?_⟩
  rw [show (i.val:ℝ)*α/p.n*(2*p.T*p.n) = 2*p.T*(i.val:ℝ)*α by
    have hh : (p.n:ℝ) ≠ 0 := by positivity
    field_simp]
  have hh := mul_le_mul hi hu ha (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg p.T : (0:ℝ) ≤ p.T)]

lemma distances {α : ℝ} (hα : p.d ≤ α) (i j : Fin p.P) (hij : i≠j) :
    p.d ≤ |freq α p.D p.n i-freq α p.D p.n j| := by
  have hp := p.dpos.trans hα
  have hn : (p.n:ℝ) ≠ 0 := by exact_mod_cast p.npos.ne'
  have ht : 0 < p.T := by
    by_contra! h
    have hd := p.Dmin
    rw [p.Ddef,show p.T=0 by omega] at hd
    norm_num at hd
  have hi : (1:ℤ) ≤ |(i.val:ℤ)-j.val| := by
    have := abs_pos.mpr (show (i.val:ℤ)-j.val ≠ 0 by omega)
    omega
  have hr : (1:ℝ) ≤ |(i.val:ℝ)-j.val| := by exact_mod_cast hi
  have he : freq α p.D p.n i-freq α p.D p.n j =
      (((i.val:ℝ)-j.val)*(2*p.T))*α := by
    rw [freq,freq,p.Ddef];field_simp
  rw [he,abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*p.T)]
  have ht' : (1:ℝ) ≤ 2*p.T := by exact_mod_cast (show 1 ≤ 2*p.T by omega)
  exact hα.trans (le_mul_of_one_le_left hp (one_le_mul_of_one_le_of_one_le hr ht'))

lemma approximate {I : Type} (a b : I → ℝ) (z : I)
    {α β : ℝ} (ha : a z=exp α) (hb : b z=exp β)
    (hα : p.d ≤ α) (hα' : α ≤ 50) (hβ : β ≤ 50)
    (hδ : |p.m*α-p.n*β| ≤ exp (-p.L))
    (c : Fin p.P × Fin p.K → ℤ) (hc : ∀ q, |c q| ≤ p.H)
    {r : ℕ} (hr : r ≤ p.T) (w : Pad r) :
    |evaluate a b p.m p.n c w z - poly (freq α p.D p.n) (scaled p.D c)
      0 (sample p.m p.n p.D w)| ≤ p.E := by
  have h₁ (l : Fin p.P) : (l.val:ℝ)*(w.1.val*α+w.2.val*β) ≤ p.B := by
    have ha : (w.1.val:ℝ) ≤ p.T := by exact_mod_cast w.1.isLt.le.trans hr
    have hb : (w.2.val:ℝ) ≤ p.T := by exact_mod_cast w.2.isLt.le.trans hr
    have hl : (l.val:ℝ) ≤ p.P := by exact_mod_cast l.isLt.le
    have h : (w.1.val:ℝ)*α+w.2.val*β ≤ 100*p.T := by
      linarith only [ha,hb,mul_le_mul_of_nonneg_left hα' (Nat.cast_nonneg w.1.val),
        mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg w.2.val)]
    rw [p.Bdef,mul_comm (100*(p.T:ℝ))]
    exact (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ l.val)).trans
      (mul_le_mul_of_nonneg_right hl (by positivity))
  have h₂ (l : Fin p.P) : (l.val:ℝ)*α/p.n*(weight p.m p.n w:ℝ) ≤ p.B := by
    have hh : (weight p.m p.n w:ℝ) ≤ p.D :=
      le_trans (by exact_mod_cast weight_le p.index w) (p.mesh r hr)
    have hp := p.dpos.trans hα
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans (p.frequencies hα hα' l).2
  refine (distance_at a b z ha hb p.index p.npos (hr.trans p.right) p.Dmin
    (p.mesh _ hr) hδ c hc w h₁ h₂).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right p.amplitudes
    (Nat.cast_nonneg _)) (exp_pos _).le).trans p.accuracy


set_option maxHeartbeats 1400000 in
theorem lower {I : Type} [Fintype I] (S : Subring (I → ℝ)) (hs : DiscreteNorm S)
    (deg : Fintype.card I ≤ 24)
    (a b : I → ℝ) (ha : a ∈ S) (hb : b ∈ S)
    (hua : ∀ i, |a i| ≤ exp 50) (hub : ∀ i, |b i| ≤ exp 50)
    (z : I) (α β : ℝ) (hea : a z=exp α) (heb : b z=exp β)
    (hα : p.d ≤ α) (hα' : α ≤ 50) (hβ : β ≤ 50) :
    exp (-p.L) < |p.m*α-p.n*β| := by
  by_contra! hδ
  have hd := p.Dmin
  have hd' : 0 < p.D := by linarith
  have hb0 := p.Bpos
  have hB (r : ℕ) (hr : r ≤ p.T) : 100*(r:ℝ)*p.P ≤ p.B := by rw [p.Bdef];gcongr
  have hcard : (2*p.Z+1)^(p.R^2*Fintype.card I)<(p.H+1)^(p.P*p.K) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ deg)) p.boxes
  obtain ⟨c,hc₀,hc,he⟩ := small_relations (K:=p.K) S hs a b ha hb hua hub ⟨z⟩ p.index
    p.Dmin (p.mesh p.R p.left) (hB p.R p.left) p.H p.Z (p.amplitudes.trans p.Vmax) hcard
  let s := grid p.m p.n p.R p.D
  let g := grid p.m p.n p.T p.D
  let y := poly (freq α p.D p.n) (scaled p.D c)
  have hdist {r : ℕ} (hr : r ≤ p.T) (w : Pad r) := p.approximate a b z hea heb hα hα' hβ hδ c hc hr w
  have hsmall : ∀ x ∈ s, |y 0 x| ≤ p.E := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hx
    simpa only [he w z,zero_sub,abs_neg] using hdist p.left w
  have hall : ∀ x ∈ g, |y 0 x| ≤ p.E ∨ p.A ≤ |y 0 x| := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hx
    have h := hdist (le_refl p.T) w
    let f := evaluate a b p.m p.n c w
    have hu (i : I) : |f i| ≤ p.V := by
      unfold f
      rw [evaluate_apply]
      exact (table_bound p.index w hd (p.mesh p.T le_rfl) (hB _ le_rfl) i (hua i) (hub i)
        (fun q => (c q:ℝ)) (H:=(p.H:ℝ)) (fun q => by exact_mod_cast hc q)).trans p.amplitudes
    apply Or.symm
    by_cases hh : p.A ≤ |y 0 (sample p.m p.n p.D w)|
    · exact .inl hh
    right
    have ht : |f z| ≤ p.A+p.E := by
      have hv := abs_sub_abs_le_abs_sub (f z) (y 0 (sample p.m p.n p.D w))
      have he' := hv.trans h
      linarith only [hh,he']
    have hf : f=0 := force_zero hs (evaluate_mem ha hb _ _ _ _) z p.Vmin hu
      (lt_of_le_of_lt (mul_le_mul ht (pow_le_pow_right₀ p.Vmin deg) (pow_nonneg (le_trans zero_le_one p.Vmin) _)
        (by exact add_nonneg p.threshold p.Epos)) p.exactness)
    change |f z-y 0 (sample p.m p.n p.D w)| ≤ p.E at h
    simpa only [hf,Pi.zero_apply,zero_sub,abs_neg] using h
  have hg : g.card=p.T^2 := grid_card p.coprime p.right hd'
  have hsc : s.card=p.R^2 := grid_card p.coprime (p.left.trans p.right) hd'
  have hh : ∀ x ∈ Icc (0:ℝ) 1, |y s.card x| ≤ p.J*(s.card.factorial:ℝ) := by
    intro x hx
    have hf (i : Fin p.P) : |freq α p.D p.n i| ≤ p.B := by
      have h := p.frequencies hα hα' i
      rw [abs_of_nonneg h.1];exact h.2
    have ht := poly_bound _ _ hb0 (by positivity : 0 ≤ (p.H:ℝ)*p.D^p.K) hf
      (scaled_le hd hc) x hx s.card
    rw [Fintype.card_fin] at ht
    refine ht.trans ?_
    have hd1 := factorial_bound (by positivity : 0 ≤ (p.K:ℝ)+p.B) p.derivative
    rw [hsc]
    exact (mul_le_mul p.amplitudes hd1 (by positivity) (le_trans zero_le_one p.Vmin)).trans
      ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right p.decay (Nat.cast_nonneg _)))
  have hc' := propagation (freq α p.D p.n) (scaled p.D c) s g hb0 p.dpos p.dmax
    (p.frequencies hα hα') (p.distances hα) (scaled_gt hd) (scaled_ne hd hc₀)
    (by rw [hg,Fintype.card_fin,p.count]) (grid_subset p.left _)
    (in_grid p.index hd' (p.mesh p.T le_rfl)) hd (separated_grid _ _ _ hd') p.Epos
    hsmall hh hall (by rw [hsc];exact p.extend)
  rw [hg] at hc'
  exact p.independent.not_ge hc'

end Layout


/-! ## A choice of parameters for degree at most 24 -/

lemma nine_exp : exp 9 ≤ 10000 := by
  have h : exp 1 ≤ 11/4 := by linarith [Real.exp_one_lt_d9]
  have hh := pow_le_pow_left₀ (exp_pos _).le h 9
  rw [← exp_nat_mul] at hh
  norm_num at hh
  linarith only [hh]

lemma exp_hundred : (10:ℝ)^29 ≤ exp 100 := by
  have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 100
  rw [← exp_nat_mul] at h
  norm_num at h
  linarith only [h]

def side (t : ℕ) := 10^13*t
def levels (t : ℕ) := 10^6*t
def powers (t : ℕ) := 64*10^20*t

lemma count_eq (t : ℕ) : (8*side t)^2=levels t * powers t := by
  unfold side levels powers
  ring

lemma side_large {t : ℕ} (ht : 100 ≤ t) :
    10^6 ≤ ((side t^2:ℕ):ℝ) := by
  have hh : (10:ℕ)^6 ≤ side t^2 := by
    have hx : 10^3 ≤ side t := by unfold side;omega
    exact (show (10:ℕ)^6=(10^3)^2 by norm_num).le.trans (Nat.pow_le_pow_left hx 2)
  exact_mod_cast hh

lemma card_upper {t : ℕ} (ht : 100 ≤ t) :
    1+(((8*side t)^2:ℕ):ℝ) ≤ exp (2*t) := by
  have h₁ := Real.pow_div_factorial_le_exp (x:=(t:ℝ)) (Nat.cast_nonneg t : (0:ℝ) ≤ t) 2
  have h₂ : (10:ℝ)^29 ≤ exp t :=
    exp_hundred.trans (Real.exp_le_exp.mpr (by exact_mod_cast ht))
  have h₃ := mul_le_mul h₂ h₁ (by positivity) (exp_pos _).le
  rw [← exp_add,← two_mul] at h₃
  norm_num [Nat.factorial] at h₃
  unfold side
  push_cast
  have hh : (100:ℝ) ≤ t := by exact_mod_cast ht
  nlinarith only [h₃,pow_le_pow_left₀ (by norm_num) hh 2]


lemma width_upper {t n : ℕ} (ht : 100 ≤ t) (hn : (n:ℝ) ≤ exp t) :
    2*((8*side t:ℕ):ℝ)*n ≤ exp (2*t) := by
  have ha : (50:ℝ) ≤ t/2 := by linarith [show (100:ℝ) ≤ t by exact_mod_cast ht]
  have hb := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 50
  rw [← exp_nat_mul] at hb
  norm_num at hb
  have hc := hb.trans (exp_le_exp.mpr ha)
  have hd : (t:ℝ)/2 ≤ exp (t/2) := by linarith [Real.add_one_le_exp ((t:ℝ)/2)]
  have h := mul_le_mul hc hd (by positivity) (exp_pos _).le
  rw [← exp_add,add_halves] at h
  have he : 2*((8*side t:ℕ):ℝ) ≤ exp t := by
    unfold side
    push_cast
    linarith only [h,(Nat.cast_nonneg t : (0:ℝ) ≤ t)]
  rw [two_mul (t:ℝ),exp_add]
  exact mul_le_mul he hn (by positivity) (exp_pos _).le

lemma count_box (M N : ℕ) (hm : 10^6 ≤ (M:ℝ)) (hn : N=64*M) :
    (2*⌈exp ((M:ℝ)/700)⌉₊+1)^(M*24)<(⌊exp ((M:ℝ)/1000)⌋₊+1)^N := by
  let z := ⌈exp ((M:ℝ)/700)⌉₊
  let h := ⌊exp ((M:ℝ)/1000)⌋₊
  have hz : (z:ℝ) < exp ((M:ℝ)/700)+1 := Nat.ceil_lt_add_one (exp_pos _).le
  have hh : exp ((M:ℝ)/1000)<(h:ℝ)+1 := Nat.lt_floor_add_one _
  have h₀ : (2:ℝ)*z+1 ≤ exp ((M:ℝ)/500) := by
    have h₁ : 5 ≤ exp ((M:ℝ)/500-M/700) :=
      le_trans (by linarith) (Real.add_one_le_exp _)
    have h₂ : 1 ≤ exp ((M:ℝ)/700) := one_le_exp (by positivity)
    have h₃ := mul_le_mul_of_nonneg_right h₁ (exp_pos ((M:ℝ)/700)).le
    rw [← exp_add,sub_add_cancel] at h₃
    linarith
  have ht := pow_le_pow_left₀ (by positivity) h₀ (M*24)
  have hu := pow_le_pow_left₀ (exp_pos _).le hh.le N
  rw [← exp_nat_mul] at ht hu
  have h : ((M*24:ℕ):ℝ)*((M:ℝ)/500) < (N:ℝ)*((M:ℝ)/1000) := by
    rw [hn]
    push_cast
    nlinarith
  exact_mod_cast lt_of_le_of_lt ht (lt_of_lt_of_le (exp_lt_exp.mpr h) hu)


lemma amplitude_bound {M P K : ℕ} {t D B : ℝ}
    (hM : 10^6*t ≤ M) (hK : t*K=64*(M:ℝ)/10^6)
    (hB : B=(M:ℝ)/12500) (hN : (P:ℝ)*K ≤ exp (2*t))
    (hD : D ≤ exp (2*t)) (hd : 0 ≤ D) :
    (P:ℝ)*K*((⌊exp ((M:ℝ)/1000)⌋₊:ℝ)*D^K*exp B) ≤ exp ((M:ℝ)/700) := by
  calc
    _ ≤ exp (2*t)*(exp ((M:ℝ)/1000)*(exp (2*t))^K*exp B) := by
      gcongr
      exact Nat.floor_le (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_nat_mul,← exp_add,← exp_add,← exp_add,exp_le_exp]
      linarith only [hM,hK,hB,(Nat.cast_nonneg M : (0:ℝ) ≤ M)]

lemma correction {j N : ℕ} {t L D : ℝ}
    (ht : 0 ≤ t) (hj : j ≤ N) (hn : 1 ≤ (N:ℝ)) (hN : 1+(N:ℝ) ≤ exp (2*t))
    (hD : D ≤ exp (2*t)) (hd : 0 ≤ D) :
    (j:ℝ)*(exp (-L/2)*D^j*(1+(j:ℝ))^j) ≤ exp (6*t*N-L/2) := by
  have hh : 1+(j:ℝ) ≤ exp (2*t) :=
    (add_le_add_right (by exact_mod_cast hj : (j:ℝ) ≤ N) 1).trans hN
  have hh' : (j:ℝ) ≤ exp (2*t) := by linarith only [hh]
  have he : 1 ≤ exp (2*t) := one_le_exp (by positivity)
  calc
    _ ≤ exp (2*t)*(exp (-L/2)*exp (2*t)^N*exp (2*t)^N) := by
      have h₁ := (pow_le_pow_left₀ hd hD j).trans (pow_le_pow_right₀ he hj)
      have h₂ := (pow_le_pow_left₀ (by positivity) hh j).trans (pow_le_pow_right₀ he hj)
      gcongr
    _ ≤ _ := by
      simp only [← exp_nat_mul,← exp_add,exp_le_exp]
      nlinarith only [mul_le_mul_of_nonneg_left hn ht]

lemma exact_norm {M : ℕ} (hM : (2:ℝ) ≤ M) {L : ℝ} (hL : 2*(M:ℝ) ≤ L) :
    (exp (-(M:ℝ))+exp (-L/2))*exp ((M:ℝ)/700)^24 < 1 := by
  rw [← exp_nat_mul]
  have hh : exp (-L/2) ≤ exp (-(M:ℝ)) := exp_le_exp.mpr (by linarith only [hL])
  calc
    _ ≤ (exp 1*exp (-(M:ℝ)))*exp ((24:ℕ)*((M:ℝ)/700)) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      exact le_trans (by linarith only [hh] : _ ≤ 2*exp (-(M:ℝ)))
        (mul_le_mul_of_nonneg_right exp_one_gt_two.le (exp_pos _).le)
    _ < _ := by
      rw [← exp_add,← exp_add,exp_lt_one_iff]
      push_cast
      linarith only [hM,hL]

lemma derivative_budget {M K : ℕ} {B t : ℝ} (ht : 100 ≤ t)
    (hK : t*K=64*(M:ℝ)/10^6) (hB : B=(M:ℝ)/12500) :
    ((K:ℝ)+B)*exp 9 ≤ M := by
  have hb : 0 ≤ B := by rw [hB];positivity
  have hk := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg K)
  exact (mul_le_mul_of_nonneg_left nine_exp (by positivity : (0:ℝ) ≤ K+B)).trans
    (by linarith only [hk,hK,hB,(Nat.cast_nonneg M : (0:ℝ) ≤ M)])

lemma two_errors {t L D : ℝ} {M N : ℕ}
    (ht : 100 ≤ t) (hm : 10^6*t ≤ M) (hn : N=64*M)
    (he : 1+(N:ℝ) ≤ exp (2*t)) (hd : 0 ≤ D) (hD : D ≤ exp (2*t))
    (hL : (2000+20*t)*N ≤ L/10) :
    exp (-7*(M:ℝ)) + 2*((M:ℝ)*(exp (-L/2)*D^M*(1+(M:ℝ))^M)) < exp (-(M:ℝ)) ∧
    ∀ B : ℝ, 0 ≤ B → B ≤ N →
      (1+B)^N*((N:ℝ)*(exp (-L/2)*D^N*(1+(N:ℝ))^N)) < exp (-1200)^N := by
  have ht0 : 0 ≤ t := by linarith
  have hm1 : 1 ≤ (M:ℝ) := by linarith
  have hmn : M ≤ N := by omega
  have hn1 : 1 ≤ (N:ℝ) := hm1.trans (by exact_mod_cast hmn)
  have hnm : (N:ℝ)=64*M := by exact_mod_cast hn
  have htn := mul_le_mul_of_nonneg_left hn1 ht0
  have hc {j : ℕ} (hj : j ≤ N) := correction (L:=L) ht0 hj hn1 he hD hd
  constructor
  · have hu := (hc hmn).trans (exp_le_exp.mpr
      (by linarith only [hL,htn,ht,hm1,hnm] : 6*t*N-L/2 ≤ -7*(M:ℝ)))
    have hh : 3 < exp (6*(M:ℝ)) := by linarith [Real.add_one_le_exp (6*(M:ℝ))]
    have hh' := mul_lt_mul_of_pos_right hh (exp_pos (-7*(M:ℝ)))
    rw [← exp_add,show 6*(M:ℝ)+ -7*M= -(M:ℝ) by ring] at hh'
    linarith only [hu,hh']
  intro B hb hB
  have hh : 1+B ≤ exp (2*t) := le_trans (by linarith) he
  have hu := mul_le_mul (pow_le_pow_left₀ (by positivity) hh N) (hc (le_refl N))
    (by positivity) (by positivity)
  apply lt_of_le_of_lt hu
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,exp_lt_exp]
  linarith only [hL,htn,ht,hn1]

def scalars (t m n : ℕ) (L : ℝ) (ht : 100 ≤ t) (hmn : m ≤ n) (hcop : m.Coprime n)
    (hr : 8*side t ≤ n) (hn : (n:ℝ) ≤ exp t)
    (hL : (2000+20*(t:ℝ))*(((8*side t)^2:ℕ):ℝ) ≤ L/10) : Layout := by
  let R := side t
  let T := 8*R
  let P := levels t
  let K := powers t
  let M := R^2
  let N := T^2
  let D := 2*(T:ℝ)*n
  let B := 100*(T:ℝ)*P
  have ht' : (100:ℝ) ≤ t := by exact_mod_cast ht
  have hr0 : 0 < R := by unfold R side;omega
  have hn0 : 0 < n := by unfold R at hr0;omega
  have hcnt : N=P*K := count_eq t
  have hnm : N=64*M := by unfold N T M;ring
  have hnm' : (N:ℝ)=64*M := by exact_mod_cast hnm
  have hm : 10^6*(t:ℝ) ≤ M := by
    unfold M R side
    push_cast
    nlinarith [sq_nonneg ((t:ℝ)-100)]
  have hm1 : (2:ℝ) ≤ M := by linarith only [hm,ht']
  have htK : (t:ℝ)*K=64*(M:ℝ)/10^6 := by
    unfold M K R side powers
    push_cast
    ring
  have hB : B=(M:ℝ)/12500 := by
    unfold B T M P R levels side
    push_cast
    ring
  have hN : 1+(N:ℝ) ≤ exp (2*(t:ℝ)) := card_upper ht
  have hT : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by unfold T;omega)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn0
  have hd : 1 ≤ D := by unfold D;nlinarith
  have hD : D ≤ exp (2*(t:ℝ)) := width_upper ht hn
  have hsum : (P:ℝ)*K ≤ exp (2*(t:ℝ)) := by
    rw [← Nat.cast_mul,← hcnt];linarith
  have hbig : (2000+20*(t:ℝ))*(N:ℝ) ≤ L/10 := hL
  have hpair := two_errors ht' hm hnm hN (by linarith : 0 ≤ D) hD hbig
  have hL' : 2*(M:ℝ) ≤ L := by
    have hh : 0 ≤ (t:ℝ)*N := by positivity
    linarith only [hbig,hnm',hm1,hh]
  refine {
    R:=R,T:=T,P:=P,K:=K,H:=⌊exp ((M:ℝ)/1000)⌋₊,Z:=⌈exp ((M:ℝ)/700)⌉₊,
    m:=m,n:=n,L:=L,D:=D,B:=B,d:=exp (-1200),V:=exp ((M:ℝ)/700),
    E:=exp (-L/2),A:=exp (-(M:ℝ)),J:=exp (-7*(M:ℝ)),
    npos:=hn0,index:=hmn,coprime:=hcop,left:=(by unfold T;omega),
    right:=hr,count:=hcnt,Ddef:=rfl,Dmin:=hd,Bdef:=rfl,
    dpos:=(exp_pos _).le,dmax:=exp_le_one_iff.mpr (by norm_num),Epos:=(exp_pos _).le,
    Vmin:=one_le_exp (by positivity),Vmax:=Nat.le_ceil _,
    boxes:=count_box M (P*K) (side_large ht) (hcnt ▸ hnm),
    amplitudes:=amplitude_bound hm htK hB hsum hD (by linarith),accuracy:=?_,
    exactness:=exact_norm hm1 hL',threshold:=(exp_pos _).le,
    derivative:=derivative_budget ht' htK hB,decay:=?_,extend:=hpair.1,
    independent:=hpair.2 B (by rw [hB];positivity) (by linarith only [hB,hnm',hm1]) }
  · have hp : (P:ℝ) ≤ exp (2*(t:ℝ)) := by
      have hk : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by unfold K powers;omega)
      exact (le_mul_of_one_le_right (by positivity) hk).trans hsum
    have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp
      (exp_pos ((M:ℝ)/700)).le) (exp_pos (-L)).le
    exact hx.trans (by
      rw [← exp_add,← exp_add,exp_le_exp]
      linarith only [hL',hm,ht'])
  rw [← exp_add,exp_le_exp]
  linarith only [hm1]

lemma exp_three : (10:ℝ) ≤ exp 3 := by
  have ht : (5:ℝ)/2 ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/2) ht 3
  rw [← exp_nat_mul] at hh
  norm_num at hh
  linarith only [hh]

lemma log_large {L : ℝ} (hl : 10^44 ≤ L) : 80 ≤ log L := by
  have h := pow_le_pow_left₀ (exp_pos _).le Real.exp_one_lt_three.le 80
  rw [← exp_nat_mul] at h
  norm_num at h
  apply (Real.le_log_iff_exp_le (by linarith : 0 < L)).mpr
  linarith only [h,hl]

lemma threshold {L : ℝ} (hl : 10^44 ≤ L) :
    ∃ t : ℕ, 100 ≤ t ∧ 10^31*L ≤ exp t ∧
      (2000+20*(t:ℝ))*(((8*side t)^2:ℕ):ℝ) ≤ L/10 := by
  let z := log L
  let t := 100 + ⌈z⌉₊
  have hz : 80 ≤ z := log_large hl
  have ht : 100 ≤ t := by unfold t;omega
  have ht' : (100:ℝ) ≤ t := by exact_mod_cast ht
  have hpos : 0 < L := by linarith
  have h₀ : exp z=L := Real.exp_log hpos
  have ht4 : (t:ℝ) ≤ 4*z := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ z by linarith)
    unfold t
    push_cast
    linarith only [hh,hz]
  refine ⟨t,ht,?_,?_⟩
  · have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) exp_three 31
    rw [← exp_nat_mul] at h₁
    have h₂ := mul_le_mul_of_nonneg_right h₁ hpos.le
    conv_rhs at h₂ => rw [← h₀,← exp_add]
    refine h₂.trans (exp_le_exp.mpr ?_)
    unfold t
    push_cast
    linarith [Nat.le_ceil z]
  let x := exp (z/8)
  have hx : 0 < x := exp_pos _
  have hx8 : x^8=L := by
    unfold x
    rw [← exp_nat_mul,show ((8:ℕ):ℝ)*(z/8)=z by push_cast;ring,h₀]
  have hx0 : 200000 ≤ x := by
    by_contra! h
    have h' := pow_le_pow_left₀ hx.le h.le 8
    linarith only [h',hx8,hl]
  have hx7 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 200000) hx0 7
  have hzx : z^3 ≤ 3072*x := by
    have hh := Real.pow_div_factorial_le_exp (x:=z/8) (by linarith) 3
    norm_num [Nat.factorial] at hh
    unfold x
    linarith only [hh]
  have ht3 : (t:ℝ)^3 ≤ 64*3072*x := by
    have hh := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ t) ht4 3
    linarith only [hh,hzx]
  have hcard : (((8*side t)^2:ℕ):ℝ) = 64*10^26*(t:ℝ)^2 := by
    unfold side
    push_cast
    ring
  rw [hcard]
  have hxL := mul_le_mul_of_nonneg_right hx7 hx.le
  have h2 := mul_le_mul_of_nonneg_right ht' (sq_nonneg (t:ℝ))
  linarith only [hxL,hx8,hx,ht3,h2]


section UnitBound
variable {I : Type} [Fintype I] {S : Subring (I → ℝ)}

/-- The distinguished coordinate accounts for one of the degree slots. -/
lemma lower_coordinate (hs : DiscreteNorm S) (deg : Fintype.card I ≤ 24)
    {a : I → ℝ} (ha : a ∈ S) (z : I) (hn : a z ≠ 0) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ i, |a i| ≤ exp B) : 1 ≤ |a z| * exp (23*B) := by
  classical
  have h₁ := hs a ha (by intro hh;apply hn;rw [hh];rfl)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ z)] at h₁
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  refine le_trans (Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => h i)) ?_
  rw [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ z),Finset.card_univ,← exp_nat_mul]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show Fintype.card I-1 ≤ 23 by omega)) hb)

lemma unit_gap (hs : DiscreteNorm S) (deg : Fintype.card I ≤ 24)
    {a : I → ℝ} (ha : a ∈ S) (z : I) (h : ∀ i, |a i| ≤ exp 50)
    {α : ℝ} (hα : 0 < α) (he : a z=exp α) : exp (-1200) ≤ α := by
  by_contra! hsmall
  have h1 : α ≤ 1 := hsmall.le.trans (exp_le_one_iff.mpr (by norm_num))
  have hne : (a-1) z≠0 := by
    change a z - 1 ≠ 0
    rw [he]
    exact sub_ne_zero.mpr (one_lt_exp_iff.mpr hα).ne'
  have hb (i : I) : |(a-1) i| ≤ exp 51 := by
    change |a i-1| ≤ exp 51
    have hh := mul_le_mul_of_nonneg_left exp_one_gt_two.le (exp_pos 50).le
    rw [← exp_add,show (50:ℝ)+1=51 by norm_num] at hh
    linarith only [hh,abs_sub (a i) 1,h i,(show |(1:ℝ)|=1 from abs_one),one_le_exp (by norm_num : (0:ℝ) ≤ 50)]
  have hnorm := lower_coordinate hs deg (S.sub_mem ha S.one_mem) z hne (by norm_num) hb
  change 1 ≤ |a z-1| * exp (23*51) at hnorm
  have hd := exp_distance h1 (by norm_num : (0:ℝ) ≤ 1)
  rw [exp_zero,sub_zero,abs_of_pos hα] at hd
  rw [he] at hnorm
  have ht := hnorm.trans (mul_le_mul_of_nonneg_right
    (hd.trans (mul_le_mul_of_nonneg_left hsmall.le (exp_pos _).le)) (exp_pos _).le)
  rw [← exp_add,← exp_add,one_le_exp_iff] at ht
  norm_num at ht


lemma tiny_index (hs : DiscreteNorm S) (deg : Fintype.card I ≤ 24)
    {a b : I → ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (hua : ∀ i, |a i| ≤ exp 50) (hub : ∀ i, |b i| ≤ exp 50)
    (z : I) {α β : ℝ} (hea : a z=exp α) (heb : b z=exp β)
    (hα : α ≤ 50) (hβ : β ≤ 50) {m n : ℕ} (hm : m ≤ n)
    {L : ℝ} (hl : 2000*((n:ℝ)+1) ≤ L)
    (hne : (m:ℝ)*α - n*β ≠ 0) : exp (-L) < |m*α-n*β| := by
  have ht : (m:ℝ) ≤ n := by exact_mod_cast hm
  have h (i : I) : |(a^m-b^n) i| ≤ exp ((n:ℝ)*50+1) := by
    simp only [Pi.sub_apply,Pi.pow_apply]
    have h₁ := (geometric_bound (hua i) m).trans
      (exp_le_exp.mpr (by linarith only [ht] : (m:ℝ)*50 ≤ n*50))
    have h₂ := geometric_bound (hub i) n
    rw [exp_add]
    apply (abs_sub _ _).trans
    have hh := mul_le_mul_of_nonneg_left exp_one_gt_two.le (exp_pos ((n:ℝ)*50)).le
    linarith only [hh,h₁,h₂]
  have he : (a^m-b^n) z=exp ((m:ℝ)*α)-exp ((n:ℝ)*β) := by
    rw [Pi.sub_apply,Pi.pow_apply,Pi.pow_apply,hea,heb,exp_nat_mul,exp_nat_mul]
  have hne' : (a^m-b^n) z ≠ 0 := by
    rw [he,ne_eq,sub_eq_zero,exp_eq_exp]
    exact sub_ne_zero.mp hne
  have hnorm := lower_coordinate hs deg (S.sub_mem (S.pow_mem ha m) (S.pow_mem hb n))
    z hne' (by positivity) h
  have hx : (m:ℝ)*α ≤ n*50 :=
    (mul_le_mul_of_nonneg_left hα (by positivity)).trans (by linarith)
  have hy : (n:ℝ)*β ≤ n*50 := mul_le_mul_of_nonneg_left hβ (by positivity)
  rw [he] at hnorm
  by_contra! hδ
  have hh := hnorm.trans (mul_le_mul_of_nonneg_right
    ((exp_distance hx hy).trans (mul_le_mul_of_nonneg_left hδ (exp_pos _).le))
    (exp_pos _).le)
  rw [← exp_add,← exp_add,one_le_exp_iff] at hh
  linarith only [hl,hh,(Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem primitive (hs : DiscreteNorm S) (deg : Fintype.card I ≤ 24)
    {a b : I → ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (hua : ∀ i, |a i| ≤ exp 50) (hub : ∀ i, |b i| ≤ exp 50)
    (z : I) {α β : ℝ} (hea : a z=exp α) (heb : b z=exp β)
    (hα : 0 < α) (hα' : α ≤ 50) (hβ : β ≤ 50)
    {m n : ℕ} (hm : m ≤ n) (hc : m.Coprime n)
    {L : ℝ} (hl : 10^44 ≤ L) (hn : (n:ℝ) ≤ 10^31*L)
    (hne : (m:ℝ)*α - n*β ≠ 0) : exp (-L) < |m*α-n*β| := by
  obtain ⟨t,ht,hN,hbig⟩ := threshold hl
  by_cases hr : 8*side t ≤ n
  · let p := scalars t m n L ht hm hc hr (hn.trans hN) hbig
    exact p.lower S hs deg a b ha hb hua hub z α β hea heb
      (unit_gap hs deg ha z hua hα hea) hα' hβ
  have hsn : (n:ℝ)+1 ≤ ((8*side t:ℕ):ℝ) := by exact_mod_cast (show n+1 ≤ 8*side t by omega)
  have hsq : (n:ℝ)+1 ≤ (((8*side t)^2:ℕ):ℝ) := by
    push_cast at hsn ⊢
    nlinarith only [hsn,sq_nonneg ((n:ℝ)+1),sq_nonneg ((8:ℝ)*side t-1),
      (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hs' := mul_nonneg (Nat.cast_nonneg t : (0:ℝ) ≤ t)
    (Nat.cast_nonneg ((8*side t)^2) : (0:ℝ) ≤ ((8*side t)^2:ℕ))
  exact tiny_index hs deg ha hb hua hub z hea heb hα' hβ hm
    (by linarith only [hs',hbig,hsq,hl]) hne

end UnitBound


/-! ## Removing coprimality, order and sign restrictions -/

section Coefficients

variable {I : Type} {S : Subring (I → ℝ)} {z : I}

/-- Realize both signs of the logarithm by integral elements whose
conjugates satisfy the uniform size bound. -/
def Admissible (S : Subring (I → ℝ)) (z : I) (α : ℝ) : Prop :=
  ∀ γ : ℝ, γ=α ∨ γ= -α → ∃ a ∈ S, (∀ i, |a i| ≤ exp 50) ∧ a z=exp γ

lemma Admissible.neg {α : ℝ} (h : Admissible S z α) : Admissible S z (-α) := by
  intro γ hγ
  rw [neg_neg] at hγ
  exact h γ hγ.symm

lemma Admissible.upper {α : ℝ} (h : Admissible S z α) : α ≤ 50 := by
  obtain ⟨a,_,ha,he⟩ := h α (.inl rfl)
  exact exp_le_exp.mp (he ▸ ((le_abs_self _).trans (ha z)))

variable [Fintype I]

lemma Admissible.gap {α : ℝ} (h : Admissible S z α)
    (hs : DiscreteNorm S) (deg : Fintype.card I ≤ 24) (hne : α ≠ 0) :
    exp (-1200) ≤ |α| := by
  obtain ⟨a,ha,hu,he⟩ := h |α| (abs_choice α)
  exact unit_gap hs deg ha z hu (abs_pos.mpr hne) he

lemma ordered_positive (hs : DiscreteNorm S) (deg : Fintype.card I ≤ 24)
    {α β : ℝ} (ha : Admissible S z α) (hb : Admissible S z β)
    (hpos : 0 < α) {m n : ℕ} (hm : m ≤ n)
    {L : ℝ} (hl : 10^44 ≤ L) (hn : (n:ℝ) ≤ 10^31*L)
    (hne : (m:ℝ)*α - n*β ≠ 0) : exp (-L) < |m*α-n*β| := by
  have hn0 : 0 < n := by
    by_contra! ht
    have hm0 : m=0 := by omega
    simp [hm0,show n=0 by omega] at hne
  let g := m.gcd n
  let i := m/g
  let j := n/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hn0
  have h₁ : g*i=m := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have h₂ : g*j=n := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hij : i ≤ j := Nat.div_le_div_right hm
  have hc : i.Coprime j := Nat.coprime_div_gcd_div_gcd hg
  have ht : (m:ℝ)*α-n*β=(g:ℝ)*((i:ℝ)*α-j*β) := by
    rw [mul_sub,← mul_assoc,← mul_assoc,← Nat.cast_mul,← Nat.cast_mul,h₁,h₂]
  rw [ht] at hne ⊢
  obtain ⟨a,ha',hu,he⟩ := ha _ (.inl rfl)
  obtain ⟨b,hb',hv,hf⟩ := hb _ (.inl rfl)
  have hsmall : (j:ℝ) ≤ 10^31*L := le_trans
    (by exact_mod_cast (show j ≤ n from Nat.div_le_self n g)) hn
  have hlb := primitive hs deg ha' hb' hu hv z he hf hpos ha.upper hb.upper
    hij hc hl hsmall (right_ne_zero_of_mul hne)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg g : (0:ℝ) ≤ g)]
  exact hlb.trans_le (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hg))

lemma ordered (hs : DiscreteNorm S) (deg : Fintype.card I ≤ 24)
    {α β : ℝ} (ha : Admissible S z α) (hb : Admissible S z β)
    {m n : ℕ} (hm : m ≤ n) {L : ℝ} (hl : 10^44 ≤ L) (hn : (n:ℝ) ≤ 10^31*L)
    (hne : (m:ℝ)*α - n*β ≠ 0) : exp (-L) < |m*α-n*β| := by
  rcases lt_trichotomy 0 α with h|h|h
  · exact ordered_positive hs deg ha hb h hm hl hn hne
  · subst α
    rw [mul_zero,zero_sub] at hne ⊢
    have hn0 : (n:ℝ) ≠ 0 := left_ne_zero_of_mul (neg_ne_zero.mp hne)
    have hβ : β ≠ 0 := right_ne_zero_of_mul (neg_ne_zero.mp hne)
    rw [abs_neg,abs_mul,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have hh : 1 ≤ (n:ℝ) := by
      have : n ≠ 0 := by exact_mod_cast hn0
      exact_mod_cast (show 1 ≤ n by omega)
    exact (exp_lt_exp.mpr (by linarith : -L < -1200)).trans_le
      ((hb.gap hs deg hβ).trans (le_mul_of_one_le_left (abs_nonneg _) hh))
  · have ht := ordered_positive hs deg ha.neg hb.neg (neg_pos.mpr h) hm hl hn
      (by rw [show (m:ℝ)*(-α)-n*(-β)= -(m*α-n*β) by ring];exact neg_ne_zero.mpr hne)
    rwa [show (m:ℝ)*(-α)-n*(-β)= -(m*α-n*β) by ring,abs_neg] at ht

omit [Fintype I] in
lemma sign_change {α : ℝ} (ha : Admissible S z α) (m : ℤ) :
    ∃ a : ℝ, Admissible S z a ∧ (m:ℝ)*α=(m.natAbs:ℝ)*a := by
  by_cases h : 0 ≤ m
  · exact ⟨α,ha,by rw [Nat.cast_natAbs,Int.cast_abs,abs_of_nonneg (by exact_mod_cast h : (0:ℝ) ≤ m)]⟩
  exact ⟨-α,ha.neg,by rw [Nat.cast_natAbs,Int.cast_abs,abs_of_neg (by exact_mod_cast not_le.mp h : (m:ℝ) < 0)];ring⟩

theorem two_logs (hs : DiscreteNorm S) (deg : Fintype.card I ≤ 24)
    {α β : ℝ} (ha : Admissible S z α) (hb : Admissible S z β)
    {L : ℝ} (hl : 10^44 ≤ L) (m n : ℤ)
    (hm : |(m:ℝ)| ≤ 10^31*L) (hn : |(n:ℝ)| ≤ 10^31*L)
    (hne : (m:ℝ)*α+n*β ≠ 0) : exp (-L) < |m*α+n*β| := by
  obtain ⟨a,h₁,he⟩ := sign_change ha m
  obtain ⟨b,h₂,hf⟩ := sign_change hb n
  rw [he,hf,← sub_neg_eq_add,← mul_neg] at hne ⊢
  rcases le_total m.natAbs n.natAbs with h|h
  · exact ordered hs deg h₁ h₂.neg h hl (by simpa using hn) hne
  rw [abs_sub_comm]
  exact ordered hs deg h₂.neg h₁ h hl (by simpa using hm)
    (sub_ne_zero.mpr (sub_ne_zero.mp hne).symm)

end Coefficients


/-! ## Specialization to algebraic integers

Only elements all of whose images are real are needed. The norm
argument itself is in the full complex embedding set.
-/
section NumberFields

variable (K : Type) [Field K] [CharZero K]

abbrev Emb (K : Type) [Field K] [CharZero K] := K →ₐ[ℚ] ℂ

def images : Subring (Emb K → ℝ) where
  carrier := {v | ∃ x : K, IsIntegral ℤ x ∧ ∀ σ : Emb K, σ x=(v σ:ℂ)}
  zero_mem' := ⟨0,isIntegral_zero,by simp⟩
  one_mem' := ⟨1,isIntegral_one,by simp⟩
  add_mem' := by
    rintro a b ⟨x,hx,he⟩ ⟨y,hy,hf⟩
    exact ⟨x+y,hx.add hy,fun σ => by simp [he,hf]⟩
  mul_mem' := by
    rintro a b ⟨x,hx,he⟩ ⟨y,hy,hf⟩
    exact ⟨x*y,hx.mul hy,fun σ => by simp [he,hf]⟩
  neg_mem' := by
    rintro a ⟨x,hx,he⟩
    exact ⟨-x,hx.neg,fun σ => by simp [he]⟩

variable [FiniteDimensional ℚ K]
open scoped Classical

lemma images_discrete : DiscreteNorm (images K) := by
  rintro a ⟨x,hx,he⟩ ha
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply ha
    ext σ
    simpa using (he σ).symm
  have hint : IsIntegral ℤ (Algebra.norm ℚ x) := Algebra.isIntegral_norm ℚ hx
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [map_zero] at hz
    exact Algebra.norm_ne_zero_iff.mpr hx0 hz.symm
  have hprod : (z:ℂ) = ∏ σ : Emb K, (a σ:ℂ) := by
    have hh := Algebra.norm_eq_prod_embeddings ℚ ℂ x
    rw [← hz,← IsScalarTower.algebraMap_apply] at hh
    simpa [he] using hh
  have hn := congrArg (fun u : ℂ => ‖u‖) hprod
  simp only [Complex.norm_intCast,norm_prod,Complex.norm_real,Real.norm_eq_abs] at hn
  have h : (1:ℤ) ≤ |z| := by have := abs_pos.mpr hz0;omega
  rw [← hn]
  exact_mod_cast h

omit [FiniteDimensional ℚ K] in
lemma image_ratio (x y : K) (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y⁻¹)
    (A B : Emb K → ℝ) (ha : ∀ σ, σ x=(A σ:ℂ)) (hb : ∀ σ, σ y=(B σ:ℂ))
    (hA : ∀ σ, |A σ| ≤ exp 25) (hB : ∀ σ, exp (-25) ≤ |B σ|)
    (s : Emb K) (ha0 : A s ≠ 0) :
    ∃ a ∈ images K, (∀ i, |a i| ≤ exp 50) ∧
      a s=exp (log |A s|-log |B s|) := by
  let v := fun i => A i/B i
  have hv : v ∈ images K := by
    refine ⟨x*y⁻¹,hx.mul hy,fun i => ?_⟩
    simp [ha,hb,v,div_eq_mul_inv]
  have hu (i : Emb K) : |v i| ≤ exp 50 := by
    rw [show v i=A i/B i from rfl,abs_div]
    have hp := (exp_pos _).trans_le (hB i)
    rw [div_le_iff₀ hp]
    exact (hA i).trans (le_trans
      (show exp 25 ≤ exp 50*exp (-25) by rw [← exp_add];norm_num)
      (mul_le_mul_of_nonneg_left (hB i) (exp_pos _).le))
  have he : exp (log |A s|-log |B s|)=|v s| := by
    rw [exp_sub,exp_log (abs_pos.mpr ha0),exp_log ((exp_pos _).trans_le (hB s))]
    exact (abs_div _ _).symm
  rcases abs_choice (v s) with hl|hl
  · exact ⟨v,hv,hu,(he.trans hl).symm⟩
  refine ⟨-v,(images K).neg_mem hv,?_,(he.trans hl).symm⟩
  intro i
  simpa using hu i

omit [FiniteDimensional ℚ K] in
lemma ratios (x y : K)
    (hx : IsIntegral ℤ x) (hx' : IsIntegral ℤ x⁻¹)
    (hy : IsIntegral ℤ y) (hy' : IsIntegral ℤ y⁻¹)
    (A B : Emb K → ℝ) (ha : ∀ σ, σ x=(A σ:ℂ)) (hb : ∀ σ, σ y=(B σ:ℂ))
    (hA : ∀ σ, exp (-25) ≤ |A σ| ∧ |A σ| ≤ exp 25)
    (hB : ∀ σ, exp (-25) ≤ |B σ| ∧ |B σ| ≤ exp 25) (s : Emb K) :
    Admissible (images K) s (log |A s|-log |B s|) := by
  rintro γ (rfl|rfl)
  · exact image_ratio K x y hx hy' A B ha hb (fun i => (hA i).2) (fun i => (hB i).1) s
      (abs_pos.mp ((exp_pos _).trans_le (hA s).1))
  rw [neg_sub]
  exact image_ratio K y x hy hx' B A hb ha (fun i => (hB i).2) (fun i => (hA i).1) s
    (abs_pos.mp ((exp_pos _).trans_le (hB s).1))

end NumberFields


section Statement
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyReal K]

lemma real_member (u : K) (hu : IsIntegral ℤ u) :
    (fun σ : Emb K => (σ u).re) ∈ images K := by
  refine ⟨u,hu,?_⟩
  intro σ
  have h := NumberField.IsTotallyReal.complexEmbedding_isReal σ.toRingHom
  exact (h.coe_embedding_apply u).symm

lemma norm_real (σ : Emb K) (u : K) : ‖σ u‖ = |(σ u).re| := by
  have h := NumberField.IsTotallyReal.complexEmbedding_isReal σ.toRingHom
  have he : σ u=(((σ u).re:ℝ):ℂ) := (h.coe_embedding_apply u).symm
  conv_lhs => rw [he]
  exact Complex.norm_real _

lemma signed_image (σ : Emb K) (u : K) (hu : IsIntegral ℤ u)
    (hs : ∀ τ : Emb K, ‖τ u‖ ≤ exp 50) :
    ∃ a ∈ images K, (∀ i, |a i| ≤ exp 50) ∧ a σ=‖σ u‖ := by
  let a := fun τ : Emb K => (τ u).re
  have hh (τ : Emb K) : |a τ| ≤ exp 50 := (norm_real τ u).symm.le.trans (hs τ)
  have ha : a ∈ images K := real_member u hu
  rw [norm_real]
  rcases abs_choice (a σ) with h|h
  · exact ⟨a,ha,hh,h.symm⟩
  exact ⟨-a,(images K).neg_mem ha,fun i => by simpa using hh i,h.symm⟩

lemma unit_admissible (σ : Emb K) (u : K) (hu : IsIntegral ℤ u) (hui : IsIntegral ℤ u⁻¹)
    (hs : ∀ τ : Emb K, exp (-50) ≤ ‖τ u‖ ∧ ‖τ u‖ ≤ exp 50) :
    Admissible (images K) σ (log ‖σ u‖) := by
  have hp : 0 < ‖σ u‖ := (exp_pos _).trans_le (hs σ).1
  rintro γ (rfl|rfl)
  · rw [exp_log hp]
    exact signed_image σ u hu (fun τ => (hs τ).2)
  rw [exp_neg,exp_log hp,← norm_inv,← map_inv₀]
  apply signed_image σ u⁻¹ hui
  intro τ
  rw [map_inv₀,norm_inv]
  have ht := (hs τ).1
  rw [exp_neg] at ht
  simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (by positivity) ht

/-- A fully explicit bound for a nonzero linear form in two logarithms.
The hypotheses on u and v say they are algebraic integer units whose
conjugates and inverses have absolute value at most exp(50). -/
theorem unit_log_bound (hK : Module.finrank ℚ K ≤ 24)
    (σ : K →ₐ[ℚ] ℂ) (u v : K)
    (hu : IsIntegral ℤ u) (hui : IsIntegral ℤ u⁻¹)
    (hv : IsIntegral ℤ v) (hvi : IsIntegral ℤ v⁻¹)
    (hs : ∀ τ : K →ₐ[ℚ] ℂ, exp (-50) ≤ ‖τ u‖ ∧ ‖τ u‖ ≤ exp 50)
    (ht : ∀ τ : K →ₐ[ℚ] ℂ, exp (-50) ≤ ‖τ v‖ ∧ ‖τ v‖ ≤ exp 50)
    (L : ℝ) (hL : 10^44 ≤ L) (m n : ℤ)
    (hm : |(m:ℝ)| ≤ 10^31*L) (hn : |(n:ℝ)| ≤ 10^31*L)
    (hne : (m:ℝ)*log ‖σ u‖+(n:ℝ)*log ‖σ v‖ ≠ 0) :
    exp (-L) < |(m:ℝ)*log ‖σ u‖+(n:ℝ)*log ‖σ v‖| := by
  have hcard : Fintype.card (Emb K) ≤ 24 := by
    rw [← Nat.card_eq_fintype_card]
    exact (card_algHom_le_finrank ℚ K ℂ).trans hK
  exact two_logs (images_discrete K) hcard (unit_admissible σ u hu hui hs)
    (unit_admissible σ v hv hvi ht) hL m n hm hn hne

end Statement


/-! ## Working in the field generated by two real roots -/

section Pair
open IntermediateField
open scoped Classical

abbrev PairField (x y : ℝ) := IntermediateField.adjoin ℚ ({x,y} : Set ℝ)

def chosen (x y : ℝ) : Emb (PairField x y) :=
  Complex.ofRealHom.toRatAlgHom.comp (PairField x y).val

lemma chosen_val (x y : ℝ) (z : PairField x y) : chosen x y z = ((z:ℝ):ℂ) := rfl

lemma pair_card (x y : ℝ) [FiniteDimensional ℚ (PairField x y)]
    (s : Finset ℂ) (hs : s.card ≤ 4)
    (h₁ : ∀ τ : Emb (PairField x y), τ (AdjoinPair.gen₁ ℚ x y) ∈ s)
    (h₂ : ∀ τ : Emb (PairField x y), τ (AdjoinPair.gen₂ ℚ x y) ∈ s) :
    Fintype.card (Emb (PairField x y)) ≤ 24 := by
  let f : Emb (PairField x y) → s × s := fun τ =>
    (⟨_,h₁ τ⟩,⟨_,h₂ τ⟩)
  have hf : Function.Injective f := by
    intro σ τ he
    have ha : σ (AdjoinPair.gen₁ ℚ x y)=τ (AdjoinPair.gen₁ ℚ x y) :=
      congrArg (fun t : s × s => t.1.val) he
    have hb : σ (AdjoinPair.gen₂ ℚ x y)=τ (AdjoinPair.gen₂ ℚ x y) :=
      congrArg (fun t : s × s => t.2.val) he
    apply IntermediateField.adjoin_algHom_ext ℚ
    intro z hz
    rcases Set.mem_insert_iff.mp hz with h|h
    · subst z
      exact ha
    have h' := Set.mem_singleton_iff.mp h
    subst z
    exact hb
  refine (Fintype.card_le_of_injective f hf).trans ?_
  rw [Fintype.card_prod,Fintype.card_coe]
  nlinarith

open Polynomial

lemma cubic_integer {R : Type} [CommRing R] [Algebra ℤ R] (x : R)
    (a b c : ℤ) (h : x^3+a*x^2+b*x+c=0) : IsIntegral ℤ x := by
  refine ⟨X^3+C a*X^2+C b*X+C c,by monicity <;> decide,?_⟩
  simp only [eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C]
  simpa using h

lemma quartic_integer {R : Type} [CommRing R] [Algebra ℤ R] (x : R)
    (a b c d : ℤ) (h : x^4+a*x^3+b*x^2+c*x+d=0) : IsIntegral ℤ x := by
  refine ⟨X^4+C a*X^3+C b*X^2+C c*X+C d,by monicity <;> decide,?_⟩
  simp only [eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C]
  simpa using h

end Pair


/-! ## Certified fixed-point intervals with integer endpoints -/
namespace Boxes

def scale : ℤ := 10^240

lemma scale_pos : 0 < (scale:ℝ) := by
  have h : 0 < scale := by unfold scale;positivity
  exact_mod_cast h

structure Box where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq

def Holds (p : Box) (x : ℝ) : Prop :=
  (p.lo:ℝ) ≤ scale*x ∧ (scale:ℝ)*x ≤ p.hi

def cint (a : ℤ) : Box := ⟨a*scale,a*scale⟩
def plus (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
def minus (a b : Box) : Box := ⟨a.lo-b.hi,a.hi-b.lo⟩
def opp (a : Box) : Box := ⟨-a.hi,-a.lo⟩
def quot (a : Box) (n : ℤ) : Box := ⟨a.lo/n,-((-a.hi)/n)⟩
def magnitude (a : Box) : Box := if 0 ≤ a.lo then a else opp a

def bounds (a b : Box) : Box :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩

def times (a b : Box) := quot (bounds a b) scale

lemma rounded (a b : ℤ) (hb : 0 < b) :
    ((a/b:ℤ):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b < ((a/b:ℤ):ℝ)+1 := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  constructor
  · apply (le_div_iff₀ hp).mpr
    exact_mod_cast Int.ediv_mul_le a hb.ne'
  apply (div_lt_iff₀ hp).mpr
  have h : a < (a/b+1)*b := by
    rw [add_mul,one_mul]
    have he := Int.emod_add_ediv_mul a b
    have hm := Int.emod_lt_of_pos a hb
    omega
  exact_mod_cast h

lemma divide_box {a : Box} {x : ℝ} (h : (a.lo:ℝ) ≤ x ∧ x ≤ a.hi) {b : ℤ} (hb : 0 < b) :
    ((quot a b).lo:ℝ) ≤ x/b ∧ x/b ≤ (quot a b).hi := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  refine ⟨(rounded a.lo b hb).1.trans (div_le_div_of_nonneg_right h.1 hb'.le),?_⟩
  apply (div_le_div_of_nonneg_right h.2 hb'.le).trans
  have hh := (rounded (-a.hi) b hb).1
  rw [Int.cast_neg,neg_div] at hh
  exact (le_neg.mpr hh : (a.hi:ℝ)/b ≤ -(((-a.hi/b:ℤ)):ℝ)).trans_eq (by simp [quot])

lemma const_ok (n : ℤ) : Holds (cint n) (n:ℝ) := by
  simp [Holds,cint,mul_comm]

lemma add {a b : Box} {x y : ℝ} (ha : Holds a x) (hb : Holds b y) :
    Holds (plus a b) (x+y) := by
  unfold Holds plus
  simp only [Int.cast_add,mul_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

lemma sub {a b : Box} {x y : ℝ} (ha : Holds a x) (hb : Holds b y) :
    Holds (minus a b) (x-y) := by
  unfold Holds minus
  simp only [Int.cast_sub,mul_sub]
  exact ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩

lemma neg {a : Box} {x : ℝ} (ha : Holds a x) : Holds (opp a) (-x) := by
  simp only [Holds,opp,Int.cast_neg,mul_neg,neg_le_neg_iff]
  exact ⟨ha.2,ha.1⟩

lemma abs_box {a : Box} {x : ℝ} (ha : Holds a x) (hs : 0 ≤ a.lo ∨ a.hi ≤ 0) :
    Holds (magnitude a) |x| := by
  unfold magnitude
  split_ifs with h
  · have hp := (by exact_mod_cast h : (0:ℝ) ≤ a.lo).trans ha.1
    rwa [abs_of_nonneg (nonneg_of_mul_nonneg_right hp scale_pos)]
  have h' : a.hi ≤ 0 := hs.resolve_left h
  have hp := ha.2.trans (by exact_mod_cast h' : (a.hi:ℝ) ≤ 0)
  rw [abs_of_nonpos (nonpos_of_mul_nonpos_right hp scale_pos)]
  exact neg ha

lemma div {a : Box} {x : ℝ} (ha : Holds a x) {n : ℤ} (hn : 0 < n) :
    Holds (quot a n) (x/n) := by
  unfold Holds
  rw [← mul_div_assoc]
  exact divide_box ha hn

lemma corners {l u a b c d x y : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (hc : c ≤ y) (hd : y ≤ d)
    (hl : l ≤ a*c ∧ l ≤ a*d ∧ l ≤ b*c ∧ l ≤ b*d)
    (hu : a*c ≤ u ∧ a*d ≤ u ∧ b*c ≤ u ∧ b*d ≤ u) :
    l ≤ x*y ∧ x*y ≤ u := by
  have line (v : ℝ) (h₁ : l ≤ v*c) (h₂ : l ≤ v*d) (h₃ : v*c ≤ u) (h₄ : v*d ≤ u) :
      l ≤ v*y ∧ v*y ≤ u := by
    rcases le_total 0 v with h|h
    · exact ⟨h₁.trans (mul_le_mul_of_nonneg_left hc h),(mul_le_mul_of_nonneg_left hd h).trans h₄⟩
    exact ⟨h₂.trans (mul_le_mul_of_nonpos_left hd h),(mul_le_mul_of_nonpos_left hc h).trans h₃⟩
  have h₁ := line a hl.1 hl.2.1 hu.1 hu.2.1
  have h₂ := line b hl.2.2.1 hl.2.2.2 hu.2.2.1 hu.2.2.2
  rcases le_total 0 y with h|h
  · exact ⟨h₁.1.trans (mul_le_mul_of_nonneg_right ha h),
      (mul_le_mul_of_nonneg_right hb h).trans h₂.2⟩
  exact ⟨h₂.1.trans (mul_le_mul_of_nonpos_right hb h),
    (mul_le_mul_of_nonpos_right ha h).trans h₁.2⟩

lemma mul {a b : Box} {x y : ℝ} (ha : Holds a x) (hb : Holds b y) :
    Holds (times a b) (x*y) := by
  have h : ((bounds a b).lo:ℝ) ≤ scale*x*(scale*y) ∧
      (scale:ℝ)*x*(scale*y) ≤ (bounds a b).hi := by
    apply corners ha.1 ha.2 hb.1 hb.2
    · norm_cast
      simp [bounds]
    norm_cast
    simp [bounds]
  have hd := divide_box h (by exact_mod_cast scale_pos : 0 < scale)
  rw [show (scale:ℝ)*x*(scale*y)/scale = scale*(x*y) by
    have := scale_pos
    field_simp] at hd
  exact hd


/-! ## The odd logarithm series with downward rounding -/

def series (A B : ℤ) : ℕ → ℤ × ℤ
  | 0 => (scale*A/B,0)
  | k+1 => let x := series A B k
           (x.1*A^2/B^2,x.2+x.1/(2*(k:ℤ)+1))

def partialSum (x : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, x^(2*i+1)/(2*(i:ℝ)+1)

lemma series_ok {A B : ℤ} (hb : 0 < B) (x : ℝ) (he : x=(A:ℝ)/B)
    (hx : 0 ≤ x) (hx' : x ≤ 1/3) (n : ℕ) :
    let p := series A B n
    (p.1:ℝ) ≤ scale*x^(2*n+1) ∧ scale*x^(2*n+1) ≤ (p.1:ℝ)+2 ∧
    (p.2:ℝ) ≤ scale*partialSum x n ∧ scale*partialSum x n ≤ (p.2:ℝ)+3*n := by
  have hx2 : x^2 ≤ 1/9 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ x+1/3) (by linarith : x-1/3 ≤ 0)]
  induction n with
  | zero =>
    have h := rounded (scale*A) B hb
    rw [Int.cast_mul,mul_div_assoc,← he] at h
    simp only [series,partialSum,Finset.range_zero,Finset.sum_empty,Int.cast_zero,
      Nat.cast_zero,mul_zero,zero_add,pow_one,le_refl,and_true]
    exact ⟨h.1,by linarith only [h.2]⟩
  | succ n ih =>
    let a := (series A B n).1
    let b := (series A B n).2
    have h₁ := rounded (a*A^2) (B^2) (by positivity)
    rw [Int.cast_mul,Int.cast_pow,Int.cast_pow,mul_div_assoc,← div_pow,← he] at h₁
    have h₂ := rounded a (2*(n:ℤ)+1) (by omega)
    rw [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_one] at h₂
    have h₃ : (a:ℝ)*x^2 ≤ scale*x^(2*n+1)*x^2 :=
      mul_le_mul_of_nonneg_right ih.1 (sq_nonneg x)
    have h₄ : (scale:ℝ)*x^(2*n+1)*x^2 ≤ ((a:ℝ)+2)*x^2 :=
      mul_le_mul_of_nonneg_right ih.2.1 (sq_nonneg x)
    have hd : 0 < 2*(n:ℝ)+1 := by positivity
    have h₅ := div_le_div_of_nonneg_right ih.1 hd.le
    have h₆ := div_le_div_of_nonneg_right ih.2.1 hd.le
    rw [add_div] at h₆
    have h₇ : (2:ℝ)/(2*n+1) ≤ 2 := (div_le_iff₀ hd).mpr (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
    have hs : partialSum x (n+1) = partialSum x n + x^(2*n+1)/(2*(n:ℝ)+1) :=
      Finset.sum_range_succ _ _
    have hh : series A B (n+1)=(a*A^2/B^2,b+a/(2*(n:ℤ)+1)) := by rw [series]
    dsimp only
    rw [hh,show 2*(n+1)+1=2*n+1+2 by omega,pow_add,← mul_assoc,hs,mul_add,← mul_div_assoc,
      Nat.cast_succ]
    simp only [Int.cast_add]
    refine ⟨h₁.1.trans h₃,?_,?_,?_⟩
    · linarith only [h₁.2,h₄,hx2]
    · exact add_le_add ih.2.2.1 (h₂.1.trans h₅)
    · have hh' : (scale:ℝ)*partialSum x n ≤ (b:ℝ)+3*n := ih.2.2.2
      linarith only [hh',h₂.2,h₆,h₇]

def nearLog (a b : ℤ) : Box :=
  let z := 2*(series (a-b) (a+b) 270).2
  ⟨z,z+1622⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma tail {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ 1/3) :
    (scale:ℝ)*(x^541/(1-x^2)) ≤ 1 := by
  have h₂ : x^2 ≤ 1/9 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ x+1/3) (by linarith : x-1/3 ≤ 0)]
  have h₃ : (2:ℝ)*scale ≤ 3^541 := by
    rw [show (541:ℕ)=200+200+141 by decide,pow_add,pow_add]
    norm_num [scale]
  have h₄ := pow_le_pow_left₀ hx ht 541
  rw [div_pow,one_pow] at h₄
  have hh : 2*(scale:ℝ)*x^541 ≤ 1 := by
    apply le_trans (mul_le_mul h₃ h₄ (pow_nonneg hx _) (pow_nonneg (by norm_num : (0:ℝ) ≤ 3) _))
    rw [mul_one_div,div_self (pow_ne_zero 541 (by norm_num : (3:ℝ) ≠ 0))]
  rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < 1-x^2)]
  linarith only [hh,h₂]

set_option maxHeartbeats 1000000 in
lemma near_ok (a b : ℤ) (hb : 0 < b) (ha : b ≤ a) (hu : a ≤ 2*b) :
    Holds (nearLog a b) (log ((a:ℝ)/b)) := by
  let x := ((a-b:ℤ):ℝ)/((a+b:ℤ):ℝ)
  have ha' : (b:ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hu' : (a:ℝ) ≤ 2*b := by exact_mod_cast hu
  have hpos : 0 < (a:ℝ)+b := by linarith
  have he : x=((a:ℝ)-b)/(a+b) := by simp [x]
  have hx : 0 ≤ x := by rw [he];exact div_nonneg (sub_nonneg.mpr ha') hpos.le
  have ht : x ≤ 1/3 := by rw [he,div_le_iff₀ hpos];linarith
  have ratio : (1+x)/(1-x)=(a:ℝ)/b := by
    rw [he]
    have hne : 1-((a:ℝ)-b)/(a+b) ≠ 0 := by rw [← he];linarith
    apply (div_eq_div_iff hne hb'.ne').mpr
    field_simp
    ring
  have h := series_ok (A:=a-b) (B:=a+b) (by omega) x rfl hx ht 270
  have h₁ := Real.sum_range_le_log_div hx (show x<1 by linarith) 270
  have h₂ := Real.log_div_le_sum_range_add hx (show x<1 by linarith) 270
  rw [ratio] at h₁ h₂
  change partialSum x 270 ≤ _ at h₁
  change _ ≤ partialSum x 270 + x^541/(1-x^2) at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₁ scale_pos.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ scale_pos.le
  simp only [nearLog,Holds,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  have hs := h.2.2.2
  norm_num only [Nat.cast_ofNat] at hs
  constructor
  · linarith only [h.2.2.1,h₃]
  · linarith only [hs,h₄,tail hx ht]


/-! ## Integer power-of-two range reduction -/

def ready (a : Box) (p q : ℕ) : Bool :=
  decide (0 < a.lo ∧ a.lo ≤ a.hi ∧
    scale*2^p ≤ a.lo*2^q ∧ a.hi*2^q ≤ 2*(scale*2^p))

def logBox (a : Box) (p q : ℕ) : Box :=
  let l := nearLog (a.lo*2^q) (scale*2^p)
  let u := nearLog (a.hi*2^q) (scale*2^p)
  plus ⟨l.lo,u.hi⟩ (times (cint ((p:ℤ)-q)) (nearLog 2 1))

lemma log_two : Holds (nearLog 2 1) (log 2) := by
  simpa only [Int.cast_ofNat,Int.cast_one,div_one] using near_ok 2 1 (by decide) (by decide) (by decide)

lemma log_ok {a : Box} {x : ℝ} {p q : ℕ} (h : Holds a x) (hc : ready a p q=true) :
    0 < x ∧ Holds (logBox a p q) (log x) := by
  simp only [ready,decide_eq_true_eq] at hc
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hc
  have hscale := scale_pos
  have hs : 0 < scale := by exact_mod_cast hscale
  have hx : 0 < x := pos_of_mul_pos_right
    ((by exact_mod_cast h₀ : (0:ℝ) < a.lo).trans_le h.1) hscale.le
  have h₄ := mul_le_mul_of_nonneg_right h₁ (by positivity : (0:ℤ) ≤ 2^q)
  have hp : 0 < scale*2^p := by positivity
  have hl := near_ok _ _ hp h₂ (h₄.trans h₃)
  have hu := near_ok _ _ hp (h₂.trans h₄) h₃
  let y := x*2^q/2^p
  have hlow : (((a.lo*2^q:ℤ):ℝ)/((scale*2^p:ℤ):ℝ)) ≤ y := by
    unfold y
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    convert! mul_le_mul_of_nonneg_right h.1 (by positivity : (0:ℝ) ≤ 2^q*2^p) using 1 <;> ring
  have hhigh : y ≤ (((a.hi*2^q:ℤ):ℝ)/((scale*2^p:ℤ):ℝ)) := by
    unfold y
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    convert! mul_le_mul_of_nonneg_right h.2 (by positivity : (0:ℝ) ≤ 2^q*2^p) using 1 <;> ring
  have hp' : 0 < (((a.lo*2^q:ℤ):ℝ)/((scale*2^p:ℤ):ℝ)) := by positivity
  have hn : Holds ⟨(nearLog (a.lo*2^q) (scale*2^p)).lo,
      (nearLog (a.hi*2^q) (scale*2^p)).hi⟩ (log y) :=
    ⟨hl.1.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hp' hlow) hscale.le),
     (mul_le_mul_of_nonneg_left (Real.log_le_log (hp'.trans_le hlow) hhigh) hscale.le).trans hu.2⟩
  have hs' : log x=log y+(((p:ℤ)-q:ℤ):ℝ)*log 2 := by
    unfold y
    rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow]
    push_cast
    ring
  refine ⟨hx,?_⟩
  rw [hs']
  exact add hn (mul (const_ok _) log_two)

lemma interval {a : Box} {x : ℝ} {l u : ℤ} (h : Holds a x)
    (hl : l*scale ≤ a.lo) (hu : a.hi ≤ u*scale) : (l:ℝ) ≤ x ∧ x ≤ (u:ℝ) := by
  have ht : (l:ℝ)*scale ≤ a.lo := by exact_mod_cast hl
  have hb : (a.hi:ℝ) ≤ (u:ℝ)*scale := by exact_mod_cast hu
  constructor
  · apply le_of_mul_le_mul_left _ scale_pos
    rw [mul_comm _ (l:ℝ)]
    exact ht.trans h.1
  apply le_of_mul_le_mul_left _ scale_pos
  rw [mul_comm _ (u:ℝ)]
  exact h.2.trans hb


def small (a : Box) (w : ℤ) : Bool :=
  decide (-scale ≤ a.lo*w ∧ a.hi*w ≤ scale)

def away (a : Box) (w : ℤ) : Bool :=
  decide (scale ≤ a.lo*w ∨ a.hi*w ≤ -scale)

lemma small_ok {a : Box} {x : ℝ} (h : Holds a x) {w : ℤ} (hw : 0 < w)
    (hs : small a w=true) : |x| ≤ 1/(w:ℝ) := by
  simp only [small,decide_eq_true_eq] at hs
  have h₁ : -(scale:ℝ) ≤ (a.lo:ℝ)*w := by exact_mod_cast hs.1
  have h₂ : (a.hi:ℝ)*w ≤ scale := by exact_mod_cast hs.2
  have hp : (0:ℝ) < w := by exact_mod_cast hw
  have ha := mul_le_mul_of_nonneg_right h.1 hp.le
  have hb := mul_le_mul_of_nonneg_right h.2 hp.le
  rw [abs_le,← neg_div]
  constructor
  · apply (div_le_iff₀ hp).mpr
    apply le_of_mul_le_mul_left _ scale_pos
    linarith only [h₁,ha]
  apply (le_div_iff₀ hp).mpr
  apply le_of_mul_le_mul_left _ scale_pos
  linarith only [h₂,hb]

lemma away_ok {a : Box} {x : ℝ} (h : Holds a x) {w : ℤ} (hw : 0 < w)
    (hs : away a w=true) : 1/(w:ℝ) ≤ |x| := by
  simp only [away,decide_eq_true_eq] at hs
  have hp : (0:ℝ) < w := by exact_mod_cast hw
  rcases hs with hs|hs
  · have ht : (scale:ℝ) ≤ (a.lo:ℝ)*w := by exact_mod_cast hs
    apply le_trans _ (le_abs_self _)
    apply (div_le_iff₀ hp).mpr
    apply le_of_mul_le_mul_left _ scale_pos
    linarith only [ht,mul_le_mul_of_nonneg_right h.1 hp.le]
  have ht : (a.hi:ℝ)*w ≤ -(scale:ℝ) := by exact_mod_cast hs
  apply le_trans _ (neg_le_abs _)
  apply (div_le_iff₀ hp).mpr
  apply le_of_mul_le_mul_left _ scale_pos
  linarith only [ht,mul_le_mul_of_nonneg_right h.2 hp.le]

def logAbs (a : Box) (e : ℕ × ℕ) := logBox (magnitude a) e.1 e.2
def valid (a : Box) (e : ℕ × ℕ) : Bool :=
  decide (0 ≤ a.lo ∨ a.hi ≤ 0) && ready (magnitude a) e.1 e.2 &&
  decide (-25*scale ≤ (logAbs a e).lo ∧ (logAbs a e).hi ≤ 25*scale)

lemma valid_ok {a : Box} {x : ℝ} {e : ℕ × ℕ} (h : Holds a x) (hv : valid a e=true) :
    Holds (logAbs a e) (log |x|) ∧
    -25 ≤ log |x| ∧ log |x| ≤ 25 ∧ exp (-25) ≤ |x| ∧ |x| ≤ exp 25 := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hv
  obtain ⟨ha,hb,hc,hd⟩ := hv
  obtain ⟨hp,ht⟩ := log_ok (abs_box h ha) hb
  have hl : (-25:ℝ) ≤ log |x| ∧ log |x| ≤ 25 := by
    simpa only [Int.cast_ofNat,Int.cast_neg] using interval ht hc hd
  exact ⟨ht,hl.1,hl.2,(le_log_iff_exp_le hp).mp hl.1,(log_le_iff_le_exp hp).mp hl.2⟩

def goodRow (a b : Box) (p q : ℤ) : Bool :=
  decide (|p| ≤ 10^140) && small (minus (times (cint p) b) (times (cint q) a)) (10^79)

def goodMatrix (a b : Box) (p q r s : ℤ) : Bool :=
  decide (p*s-r*q ≠ 0) && away a 1000 && goodRow a b p q && goodRow a b r s

lemma row_zero {a b : Box} {x y : ℝ} (ha : Holds a x) (hb : Holds b y)
    {p q : ℤ} (hk : goodRow a b p q=true) (hx : 1/1000 ≤ |x|)
    (m n : ℤ) (hn : |(n:ℝ)| ≤ 10^75)
    (he : |(m:ℝ)*x+n*y| ≤ 1/10^200) : p*m+q*n=0 := by
  simp only [goodRow,Bool.and_eq_true,decide_eq_true_eq] at hk
  have hp : |(p:ℝ)| ≤ 10^140 := by exact_mod_cast hk.1
  have hd : |(p:ℝ)*y-q*x| ≤ 1/10^79 := by
    simpa only [Int.cast_pow,Int.cast_ofNat] using small_ok
      (sub (mul (const_ok p) hb) (mul (const_ok q) ha)) (by norm_num) hk.2
  by_contra h
  have hu : (1:ℤ) ≤ |p*m+q*n| := by have := abs_pos.mpr h;omega
  have ht : (1:ℝ) ≤ |(p:ℝ)*m+(q:ℝ)*n| := by exact_mod_cast hu
  have hlo := mul_le_mul ht hx (by norm_num) (abs_nonneg _)
  rw [← abs_mul,show ((p:ℝ)*m+(q:ℝ)*n)*x=p*((m:ℝ)*x+n*y)-n*((p:ℝ)*y-q*x) by ring] at hlo
  have hh := hlo.trans (abs_sub _ _)
  rw [abs_mul,abs_mul] at hh
  have h₁ := mul_le_mul hp he (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul hn hd (abs_nonneg _) (by positivity)
  linarith only [hh,h₁,h₂]

lemma matrix_zero {a b : Box} {x y : ℝ} (ha : Holds a x) (hb : Holds b y)
    {p q r s : ℤ} (hk : goodMatrix a b p q r s=true)
    (m n : ℤ) (hn : |(n:ℝ)| ≤ 10^75)
    (he : |(m:ℝ)*x+n*y| ≤ 1/10^200) : m=0 ∧ n=0 := by
  simp only [goodMatrix,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hk
  obtain ⟨hd,hx,h₁,h₂⟩ := hk
  have hx' : 1/1000 ≤ |x| := by simpa only [Int.cast_ofNat] using away_ok ha (by decide) hx
  have u := row_zero ha hb h₁ hx' m n hn he
  have v := row_zero ha hb h₂ hx' m n hn he
  constructor
  · apply (mul_eq_zero.mp (show (p*s-r*q)*m=0 by linear_combination s*u-q*v)).resolve_left hd
  exact (mul_eq_zero.mp (show (p*s-r*q)*n=0 by linear_combination p*v-r*u)).resolve_left hd


end Boxes

/-- Exactly the joint consequence used for an exceptional large
denominator. The certificate needs a bound on the second coefficient
only after the two-logarithm estimate. -/
def Separation (x y : ℝ) : Prop :=
  ∀ (Q : ℝ) (m n : ℤ), 10^500 < Q →
    |(m:ℝ)| ≤ 10^31*log Q → |(n:ℝ)| ≤ 10^31*log Q →
    |(m:ℝ)*x+n*y| * Q^3 ≤ 10^20 → (m:ℝ)*x+n*y=0

theorem finish {I : Type} [Fintype I] {S : Subring (I → ℝ)} {z : I}
    (hs : DiscreteNorm S) (hd : Fintype.card I ≤ 24)
    {x y : ℝ} (hx : Admissible S z x) (hy : Admissible S z y)
    {a b : Boxes.Box} (ha : Boxes.Holds a x) (hb : Boxes.Holds b y)
    {p q r s : ℤ} (hc : Boxes.goodMatrix a b p q r s=true) : Separation x y := by
  intro Q m n hQ hm hn hgap
  have hbig : (10:ℝ)^220 ≤ Q := by
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 220 ≤ 500)).trans hQ.le
  have hpos : 1 ≤ Q := by linarith only [hbig]
  have hq : 0 < Q := zero_lt_one.trans_le hpos
  have h2 : 10^20 < Q^2 := by nlinarith only [hbig,hpos,sq_nonneg (Q-1)]
  have hsmall : |(m:ℝ)*x+n*y| ≤ 1/10^200 := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 10^200)).mpr
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 10^20)
    have h₃ : 10^220 ≤ Q^3 := hbig.trans (by simpa using pow_le_pow_right₀ hpos (by decide : 1≤3))
    have ht := mul_le_mul_of_nonneg_left h₃ (abs_nonneg ((m:ℝ)*x+n*y))
    linarith only [ht,hgap]
  by_contra hne
  have hL : log Q < 10^44 := by
    by_contra! h
    have hh := two_logs hs hd hx hy h m n hm hn hne
    rw [exp_neg,exp_log hq] at hh
    have hu := mul_lt_mul_of_pos_right hh (by positivity : 0 < Q^3)
    rw [show Q⁻¹*Q^3=Q^2 by field_simp] at hu
    exact h2.not_ge (hu.le.trans hgap)
  have hcoeff : |(n:ℝ)| ≤ 10^75 := by
    linarith only [hn,mul_le_mul_of_nonneg_left hL.le (by positivity : (0:ℝ) ≤ 10^31)]
  obtain ⟨rfl,rfl⟩ := Boxes.matrix_zero ha hb hc m n hcoeff hsmall
  simp at hne

/-! ## Simultaneous approximation in at most three coordinates -/

section Approximation
variable {ι : Type} [Fintype ι]

lemma simultaneous (d : Fintype.card ι ≤ 3) (t : ι → ℝ) :
    ∃ h : ℕ, 0 < h ∧ h ≤ 10^12 ∧ ∃ c : ι → ℤ,
      ∀ i, |(h:ℝ)*t i-c i| ≤ 1/10000 := by
  classical
  let X := fun (a : Fin (10^12+1)) i => (a.val:ℝ)*t i
  let Y := fun a i => 10000*Int.fract (X a i)
  have ht (a i) : 0 ≤ Y a i ∧ Y a i < 10000 :=
    ⟨mul_nonneg (by norm_num) (Int.fract_nonneg _),by
      unfold Y
      linarith only [Int.fract_lt_one (X a i)]⟩
  let box := fun a i => (⟨⌊Y a i⌋₊,by
    apply (Nat.floor_lt (ht a i).1).mpr
    simpa using (ht a i).2⟩ : Fin 10000)
  have hcard : Fintype.card (ι → Fin 10000) < Fintype.card (Fin (10^12+1)) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) d) (by decide)
  have h : ∃ a b, b < a ∧ box a=box b := by
    obtain ⟨a,b,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
    rcases hne.lt_or_gt with h|h
    · exact ⟨b,a,h,he.symm⟩
    exact ⟨a,b,h,he⟩
  obtain ⟨a,b,hlt,he⟩ := h
  refine ⟨a.val-b.val,by omega,by omega,fun i => ⌊X a i⌋-⌊X b i⌋,?_⟩
  intro i
  have he' : ⌊Y a i⌋₊=⌊Y b i⌋₊ := congrArg Fin.val (congrFun he i)
  have h₁ := Nat.floor_le (ht a i).1
  have h₂ := Nat.lt_floor_add_one (Y a i)
  rw [he'] at h₁ h₂
  have h₃ := Nat.floor_le (ht b i).1
  have h₄ := Nat.lt_floor_add_one (Y b i)
  have hh : |Y a i-Y b i| ≤ 1 := abs_le.mpr ⟨by linarith only [h₁,h₄],
    by linarith only [h₂,h₃]⟩
  rw [Nat.cast_sub (show b.val ≤ a.val by omega),Int.cast_sub]
  unfold Y at hh
  rw [abs_le] at hh ⊢
  have ha := Int.floor_add_fract (X a i)
  have hb := Int.floor_add_fract (X b i)
  change (⌊X a i⌋:ℝ)+Int.fract (X a i)=(a.val:ℝ)*t i at ha
  change (⌊X b i⌋:ℝ)+Int.fract (X b i)=(b.val:ℝ)*t i at hb
  constructor <;> linarith only [ha,hb,hh.1,hh.2]

def IntegralTrace (S : Subring (ι → ℝ)) : Prop :=
  ∀ a ∈ S, ∃ n : ℤ, ∑ i, a i=(n:ℝ)

def UnitAt (S : Subring (ι → ℝ)) (a : ι → ℝ) : Prop :=
  a ∈ S ∧ a⁻¹ ∈ S ∧ ∀ i, a i ≠ 0

lemma close_one {x : ℝ} (hx : x ≠ 0) (h : |log x| ≤ 1/100) :
    (x^2-1)^2 ≤ 1/16 := by
  have ht : |2*log x| ≤ 2/100 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have hh := Real.abs_exp_sub_one_le (ht.trans (by norm_num))
  have hr : exp (2*log x)=x^2 := by
    rw [show 2*log x=log (x^2) by rw [Real.log_pow];norm_num,exp_log (sq_pos_of_ne_zero hx)]
  rw [hr] at hh
  have hd : |x^2-1| ≤ 1/4 := by linarith only [ht,hh]
  have he := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at he
  linarith only [he]

lemma rigid {S : Subring (ι → ℝ)} (d : Fintype.card ι ≤ 4)
    (hs : IntegralTrace S) (v : ι → ℝ) (hv : v ∈ S)
    (hp : ∀ i, v i ≠ 0) (hh : ∀ i, |log (v i)| ≤ 1/100) :
    ∀ i, log (v i)=0 := by
  obtain ⟨n,hn⟩ := hs _ (S.pow_mem (S.sub_mem (S.pow_mem hv 2) S.one_mem) 2)
  simp only [Pi.sub_apply,Pi.pow_apply,Pi.one_apply] at hn
  have hsum : ∑ i, (v i^2-1)^2 ≤ ∑ _i : ι, (1:ℝ)/16 :=
    Finset.sum_le_sum fun i _ => close_one (hp i) (hh i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hn] at hsum
  have hcard : (Fintype.card ι:ℝ) ≤ 4 := by exact_mod_cast d
  have hn' : (n:ℝ)<1 := (hsum.trans (mul_le_mul_of_nonneg_right hcard (by norm_num))).trans_lt (by norm_num)
  have hn0 : (n:ℝ) ≤ 0 := by
    have : n < 1 := by exact_mod_cast hn'
    exact_mod_cast (show n ≤ 0 by omega)
  intro i
  have hl : (v i^2-1)^2 ≤ ∑ j, (v j^2-1)^2 := Finset.single_le_sum
    (f:=fun j => (v j^2-1)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [hn] at hl
  have he : v i^2=1 := by nlinarith only [hl,hn0]
  have ht := Real.log_pow (v i) 2
  rw [he,Real.log_one] at ht
  norm_num only [Nat.cast_ofNat] at ht
  linarith only [ht]


variable {κ : Type} [Fintype κ]

omit [Fintype ι] in
lemma UnitAt.power {S : Subring (ι → ℝ)} {a : ι → ℝ} (h : UnitAt S a)
    (z : ℤ) : (fun i => a i^z) ∈ S := by
  cases z with
  | ofNat n =>
    exact S.pow_mem h.1 n
  | negSucc n =>
    convert! S.pow_mem h.2.1 (n+1) using 1
    ext i
    simp [zpow_negSucc,inv_pow]

lemma force_relation {S : Subring (ι → ℝ)} (hs : IntegralTrace S)
    (d : Fintype.card ι ≤ 4) (r : Fintype.card κ ≤ 3)
    (b : ι → ℝ) (w : κ → ι → ℝ) (hb : UnitAt S b) (hw : ∀ j, UnitAt S (w j))
    (hw' : ∀ j i, |log (w j i)| ≤ 25)
    (t : κ → ℝ) (ht : ∀ i, log (b i)=∑ j, t j*log (w j i)) :
    ∃ h : ℕ, 0 < h ∧ h ≤ 10^12 ∧ ∃ c : κ → ℤ,
      (∀ j, |(c j:ℝ)| ≤ 10^12*|t j|+1) ∧
      ∀ i, (h:ℝ)*log (b i)=∑ j, (c j:ℝ)*log (w j i) := by
  obtain ⟨h,hp,hh,c,hc⟩ := simultaneous r t
  let q : ι → ℝ := ∏ j, fun i => w j i^(-c j)
  let v := b^h*q
  have hv : v ∈ S := S.mul_mem (S.pow_mem hb.1 h)
    (S.prod_mem (fun j _ => (hw j).power (-c j)))
  have hq (i : ι) : q i≠0 := by
    simp only [q,Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ ((hw j).2.2 i)
  have hn (i : ι) : v i ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (hb.2.2 i)) (hq i)
  have he (i : ι) : log (v i)=(h:ℝ)*log (b i)-∑ j, (c j:ℝ)*log (w j i) := by
    change log ((b i)^h*q i)=_
    rw [Real.log_mul (pow_ne_zero _ (hb.2.2 i)) (hq i),Real.log_pow]
    simp only [q,Finset.prod_apply]
    rw [Real.log_prod (fun j _ => zpow_ne_zero _ ((hw j).2.2 i))]
    simp only [Real.log_zpow,Int.cast_neg,neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg]
  have hl (i : ι) : |log (v i)| ≤ 1/100 := by
    rw [he,ht,Finset.mul_sum,← Finset.sum_sub_distrib]
    have hs (j : κ) (_ : j ∈ Finset.univ) :
        |(h:ℝ)*(t j*log (w j i))-(c j:ℝ)*log (w j i)| ≤ 1/10000*25 := by
      rw [← mul_assoc,← sub_mul,abs_mul]
      exact mul_le_mul (hc j) (hw' j i) (abs_nonneg _) (by norm_num)
    apply le_trans (sum_size _ _ _ hs)
    rw [Finset.card_univ]
    have hcard : (Fintype.card κ:ℝ) ≤ 3 := by exact_mod_cast r
    exact (mul_le_mul_of_nonneg_right hcard (by norm_num : (0:ℝ) ≤ 1/10000*25)).trans (by norm_num)
  have hh' := rigid d hs v hv hn hl
  refine ⟨h,hp,hh,c,?_,fun i => sub_eq_zero.mp ((he i).symm.trans (hh' i))⟩
  intro j
  have he' := (abs_sub_abs_le_abs_sub ((c j:ℝ)) ((h:ℝ)*t j))
  rw [abs_sub_comm (c j:ℝ) ((h:ℝ)*t j),abs_mul,abs_of_nonneg (Nat.cast_nonneg h : (0:ℝ) ≤ h)] at he'
  have hh₁ := mul_le_mul_of_nonneg_right (by exact_mod_cast hh : (h:ℝ) ≤ 10^12) (abs_nonneg (t j))
  linarith only [hc j,he',hh₁]

end Approximation

/-! ## Logarithmic comparison at an isolated conjugate -/

lemma denom_large {Q : ℝ} (hQ : 10^500 < Q) : 1000 ≤ Q :=
  (show (1000:ℝ) ≤ 10^3 by norm_num).trans
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 3 ≤ 500)).trans hQ.le)

lemma log_large_denom {Q : ℝ} (hQ : 10^500 < Q) : 1 ≤ log Q := by
  have h := denom_large hQ
  exact (Real.le_log_iff_exp_le (by linarith only [h])).mpr (by linarith only [exp_one_lt_three,h])

lemma tiny_log {v δ s : ℝ} (hv : 1000 ≤ |v|) (hs : 1 ≤ |s|) (hd : |δ| * |v|^2 ≤ 8) :
    0 < 1+δ/(v*s) ∧ |log (1+δ/(v*s))| * |v|^3 ≤ 16 := by
  let t := δ/(v*s)
  have hv0 : 0 < |v| := by linarith only [hv]
  have hs0 : 0 < |s| := by linarith only [hs]
  have ht : |t| * |v|^3 ≤ 8 := by
    unfold t
    rw [abs_div,abs_mul,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have h₁ := mul_le_mul_of_nonneg_right hd hv0.le
    have h₂ := mul_le_mul_of_nonneg_left hs hv0.le
    linarith only [h₁,h₂]
  have hhalf : |t| ≤ 1/2 := by
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1000) hv 3) (abs_nonneg t)
    linarith only [h,ht]
  have h₁ := Real.abs_log_sub_add_sum_range_le
    (show |-t|<1 by rw [abs_neg];linarith only [hhalf]) 0
  simp only [Finset.range_zero,Finset.sum_empty,zero_add,sub_neg_eq_add,abs_neg,pow_one] at h₁
  have h₂ : |log (1+t)| ≤ 2*|t| := by
    apply h₁.trans
    rw [div_le_iff₀ (by linarith only [hhalf] : 0 < 1-|t|)]
    nlinarith only [mul_le_mul_of_nonneg_left hhalf (abs_nonneg t)]
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show (0:ℝ) ≤ |v|^3 by positivity)
  change 0 < 1+t ∧ |log (1+t)| * |v|^3 ≤ 16
  exact ⟨by linarith only [neg_le_abs t,hhalf],by linarith only [h₃,ht]⟩

lemma compare_log {u v x y z : ℝ} (hv : 1000 ≤ |v|)
    (hy : 1 ≤ |x-y|) (hz : 1 ≤ |x-z|) (hne : y≠z)
    (hδ : u-v*x ≠ 0) (he : |u-v*x| * |v|^2 ≤ 8) :
    let L := log (u-v*y)-log (u-v*z)-(log (x-y)-log (x-z))
    L ≠ 0 ∧ |L| * |v|^3 ≤ 32 := by
  let d := u-v*x
  let t (a : ℝ) := 1+d/(v*(x-a))
  have hv0 := abs_pos.mp (show 0 < |v| by linarith only [hv])
  have hy0 := abs_pos.mp (show 0 < |x-y| by linarith only [hy])
  have hz0 := abs_pos.mp (show 0 < |x-z| by linarith only [hz])
  have h₁ := tiny_log hv hy he
  have h₂ := tiny_log hv hz he
  have ht (a : ℝ) (ha : 0 < t a) (hd : x-a ≠ 0) :
      log (u-v*a)=log v+log (x-a)+log (t a) := by
    have h : u-v*a=v*(x-a)*t a := by
      unfold t d
      rw [mul_add,mul_div_cancel₀ _ (mul_ne_zero hv0 hd)]
      ring
    rw [h,Real.log_mul (mul_ne_zero hv0 hd) ha.ne',Real.log_mul hv0 hd]
  dsimp only
  rw [ht y h₁.1 hy0,ht z h₂.1 hz0,show log v+log (x-y)+log (t y)-
    (log v+log (x-z)+log (t z))-(log (x-y)-log (x-z))=log (t y)-log (t z) by ring]
  constructor
  · intro h
    have hh : t y=t z := Real.log_injOn_pos h₁.1 h₂.1 (sub_eq_zero.mp h)
    have heq : d/(v*(x-y))=d/(v*(x-z)) := add_left_cancel hh
    have he' := (div_eq_div_iff (mul_ne_zero hv0 hy0) (mul_ne_zero hv0 hz0)).mp heq
    have hg := mul_left_cancel₀ hv0 (mul_left_cancel₀ hδ he')
    exact hne (by linarith only [hg])
  have hh := mul_le_mul_of_nonneg_right (abs_sub (log (t y)) (log (t z)))
    (show (0:ℝ) ≤ |v|^3 by positivity)
  rw [add_mul] at hh
  exact hh.trans ((add_le_add h₁.2 h₂.2).trans_eq (by norm_num))


set_option maxHeartbeats 800000 in
lemma cannot_approximate {x y z u v A B : ℝ}
    (h : Separation A B) (hv : 10^500 < |v|) (hy : 1 ≤ |x-y|) (hz : 1 ≤ |x-z|)
    (hne : y ≠ z) (hδ : u-v*x ≠ 0) (he : |u-v*x| * |v|^2 ≤ 8)
    {k c : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 8) (hc : 0 < c) (hc' : c ≤ 10^12)
    (hA : A=(k:ℝ)*(log (x-y)-log (x-z)))
    (m n : ℤ) (hm : |(m:ℝ)| ≤ 10^28*log |v|) (hn : |(n:ℝ)| ≤ 10^28*log |v|)
    (hlin : (c:ℝ)*(log (u-v*y)-log (u-v*z))=(m:ℝ)*A+n*B) : False := by
  have ht := compare_log (denom_large hv) hy hz hne hδ he
  let L := log (u-v*y)-log (u-v*z)-(log (x-y)-log (x-z))
  have hL : L ≠ 0 := ht.1
  have hsmall : |L| * |v|^3 ≤ 32 := ht.2
  let a : ℤ := (k:ℤ)*m-c
  let b : ℤ := (k:ℤ)*n
  have hid : (a:ℝ)*A+b*B=(k:ℝ)*c*L := by
    unfold a b L
    push_cast
    linear_combination -(k:ℝ)*hlin-(c:ℝ)*hA
  have h₁ : (k:ℝ) ≤ 8 := by exact_mod_cast hk'
  have h₂ : (c:ℝ) ≤ 10^12 := by exact_mod_cast hc'
  have hl := log_large_denom hv
  have ha : |(a:ℝ)| ≤ 10^31*log |v| := by
    unfold a
    push_cast
    apply le_trans (abs_sub _ _)
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k),
      abs_of_nonneg (Nat.cast_nonneg c : (0:ℝ) ≤ c)]
    linarith only [h₂,hl,mul_le_mul h₁ hm (abs_nonneg _) (by norm_num)]
  have hb : |(b:ℝ)| ≤ 10^31*log |v| := by
    unfold b
    push_cast
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    linarith only [hl,mul_le_mul h₁ hn (abs_nonneg _) (by norm_num)]
  have hs : |(a:ℝ)*A+b*B| * |v|^3 ≤ 10^20 := by
    rw [hid,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (k:ℝ)*c),mul_assoc]
    have hkc := mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by norm_num)
    exact (mul_le_mul hkc hsmall (by positivity) (by positivity)).trans (by norm_num)
  have eq := h |v| a b hv ha hb hs
  rw [hid] at eq
  have hk0 : (k:ℝ) ≠ 0 := by positivity
  exact (mul_ne_zero (mul_ne_zero hk0 (by positivity)) hL) eq


namespace Cubic
open Boxes

def f (x : ℝ) := x^3+96*x^2+12*x-127
def U (x : ℝ) := (x^2+64*x+4)/255
def W (x : ℝ) := (1146-1044*x-11*x^2)/85

def UI (x : Box) : Box := quot (plus (plus (times x x) (times (cint 64) x)) (cint 4)) 255
def WI (x : Box) : Box := quot (minus (minus (cint 1146) (times (cint 1044) x))
    (times (cint 11) (times x x))) 85

lemma UI_ok {b : Box} {x : ℝ} (h : Holds b x) : Holds (UI b) (U x) := by
  have ht := Boxes.div (Boxes.add (Boxes.add (Boxes.mul h h)
    (Boxes.mul (const_ok 64) h)) (const_ok 4)) (by decide : (0:ℤ)<255)
  simpa only [U,UI,sq,Int.cast_ofNat] using ht

lemma WI_ok {b : Box} {x : ℝ} (h : Holds b x) : Holds (WI b) (W x) := by
  have ht := Boxes.div (Boxes.sub (Boxes.sub (const_ok 1146) (Boxes.mul (const_ok 1044) h))
    (Boxes.mul (const_ok 11) (Boxes.mul h h))) (by decide : (0:ℤ)<85)
  simpa only [W,WI,sq,Int.cast_ofNat] using ht

def num (m : ℤ) := m^3+96*m^2*scale+12*m*scale^2-127*scale^3

def contains (b : Box) : Bool :=
  decide (b.lo ≤ b.hi ∧
    ((num b.lo ≤ 0 ∧ 0 ≤ num b.hi) ∨ (num b.hi ≤ 0 ∧ 0 ≤ num b.lo)))

lemma locate (b : Box) (hb : contains b=true) : ∃ x : ℝ, f x=0 ∧ Holds b x := by
  simp only [contains,decide_eq_true_eq] at hb
  have hs := scale_pos
  have hm (m : ℤ) : f ((m:ℝ)/scale)=(num m:ℝ)/(scale:ℝ)^3 := by
    unfold f num
    push_cast
    field_simp
  have lo (m : ℤ) (h : num m ≤ 0) : f ((m:ℝ)/scale) ≤ 0 := by
    rw [hm]
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) (by positivity)
  have hi (m : ℤ) (h : 0 ≤ num m) : 0 ≤ f ((m:ℝ)/scale) := by
    rw [hm]
    exact div_nonneg (by exact_mod_cast h) (by positivity)
  have hf : Continuous f := by unfold f;fun_prop
  have hh : (b.lo:ℝ)/scale ≤ (b.hi:ℝ)/scale :=
    div_le_div_of_nonneg_right (by exact_mod_cast hb.1) hs.le
  have hI : (0:ℝ) ∈ f '' Icc ((b.lo:ℝ)/scale) ((b.hi:ℝ)/scale) := by
    rcases hb.2 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact intermediate_value_Icc hh hf.continuousOn ⟨lo _ h₁,hi _ h₂⟩
    exact intermediate_value_Icc' hh hf.continuousOn ⟨lo _ h₁,hi _ h₂⟩
  obtain ⟨x,⟨hl,hu⟩,hx⟩ := hI
  refine ⟨x,hx,?_⟩
  unfold Holds
  rw [mul_comm (scale:ℝ)]
  exact ⟨(div_le_iff₀ hs).mp hl,(le_div_iff₀ hs).mp hu⟩

def case_ok (b : Box) (i : ℤ) (p q : ℕ × ℕ) : Bool :=
  contains b && decide (i*scale ≤ b.lo ∧ b.hi ≤ (i+1)*scale) &&
    valid (UI b) p && valid (WI b) q

def logU (b : Box) (e : ℕ × ℕ) := logAbs (UI b) e
def logW (b : Box) (e : ℕ × ℕ) := logAbs (WI b) e

def detI (a b c d : Box) := minus (times a d) (times b c)

lemma det_ok {a b c d : Box} {x y z w : ℝ}
    (ha : Holds a x) (hb : Holds b y) (hc : Holds c z) (hd : Holds d w) :
    Holds (detI a b c d) (x*w-y*z) :=
  Boxes.sub (Boxes.mul ha hd) (Boxes.mul hb hc)

def b0 : Box := ⟨-95860998370910123236432018767163219148274946785851260293744846462281485096149205523740632767467259875957662898170743119070481960332212536623722461026780720408651112430914925391957950636985410575365542021920479421171472855239730240019094597524,
  -95860998370910123236432018767163219148274946785851260293744846462281485096149205523740632767467259875957662898170743119070481960332212536623722461026780720408651112430914925391957950636985410575365542021920479421171472855239730240019094597523⟩
def l0 := logU b0 (3,0)
def m0 := logW b0 (0,0)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma root0 : case_ok b0 (-96) (3,0) (0,0)=true := by decide +kernel

def b1 : Box := ⟨-1222611955311924271090409405354512110891712615570730683664052847026948932858638758493241878455890305060061962642790016698859247340709096054941954083182026166797229332710713430698082635948065838184740277045078328400515446402948939127371936713,
  -1222611955311924271090409405354512110891712615570730683664052847026948932858638758493241878455890305060061962642790016698859247340709096054941954083182026166797229332710713430698082635948065838184740277045078328400515446402948939127371936712⟩
def l1 := logU b1 (0,2)
def m1 := logW b1 (4,0)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma root1 : case_ok b1 (-2) (0,2) (4,0)=true := by decide +kernel

def b2 : Box := ⟨1083610326222047507522428172517731259166659401421990977408899309308434029007844282233874645923150181017724860813533135769341207672921632678664415109962746575448341763625638822656033272933476413550282298965557749571988301642679179146466534235,
  1083610326222047507522428172517731259166659401421990977408899309308434029007844282233874645923150181017724860813533135769341207672921632678664415109962746575448341763625638822656033272933476413550282298965557749571988301642679179146466534236⟩
def l2 := logU b2 (0,2)
def m2 := logW b2 (0,6)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma root2 : case_ok b2 1 (0,2) (0,6)=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma volume : away (detI l0 m0 l1 m1) 1=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma pair0 : goodMatrix (minus l1 l2) (minus m1 m2)
    2118664660198686950318517082316963541388067968019750134613277032812129052299112307
    (-633663662939558219154120267307099714757220648126994047259464250539719793241916679989)
    2137731802116882315789997400872136982460346654304039041895412000737651242303660884
    (-639366384666430754627798125371013291377139181977078956738618150777398268043248000711)=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma pair1 : goodMatrix (minus l2 l0) (minus m2 m0)
    124701207491056167574171730099436809655681338335087025631978190759678355711699035
    146803211383498142988623356705293301666652895832913596227980461878183615359889106
    222253387016361380009121284830667687797471349818210624434501588359372986893748011
    261645509384513657627109860911802424390591628405710961525330142327132298447133919=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma pair2 : goodMatrix (minus l0 l1) (minus m0 m1)
    178547422413979058613470141923081187143429411372192140571577270490880497707627818
    (-135070392652241211074337775829490910924177073947750120686253079296896451096651653)
    615356765277267028208700395541123255130326482006913971084610344192376044691057663
    (-465514868730505002130068736161025883958043621852742697748521876331341585484504841)=true := by decide +kernel


/-! ## Algebra of the cubic at discriminant −255 -/

lemma unit_equations {R : Type} [Field R] [CharZero R] (x s w : R)
    (hr : x^3+96*x^2+12*x-127=0)
    (hs : 255*s=x^2+64*x+4) (hw : 85*w=1146-1044*x-11*x^2) :
    s^3-12*s^2+1=0 ∧ x=4*s-s^2 ∧ w=14-49*s+4*s^2 ∧ w^3-30*w^2+48*w-1=0 := by
  have h₁ : (x+32)*(s-8)= -255 := by
    apply mul_left_cancel₀ (show (255:R) ≠ 0 by norm_num)
    linear_combination hr+(x+32)*hs
  have h₂ : (s+4)*(s-8)= -(x+32) := by
    apply mul_left_cancel₀ (show (255:R) ≠ 0 by norm_num)
    linear_combination (s-8)*hs+(x+32)*h₁
  have hx : x=4*s-s^2 := by linear_combination h₂
  have hc : s^3-12*s^2+1=0 := by linear_combination (s-8)*h₂-h₁
  have h : w=14-49*s+4*s^2 := by
    apply mul_left_cancel₀ (show (85:R) ≠ 0 by norm_num)
    linear_combination hw+11*hs-340*hx
  refine ⟨hc,hx,h,?_⟩
  have h₃ : s^3=12*s^2-1 := by linear_combination hc
  have h₄ : s^4=144*s^2-s-12 := by linear_combination (s+12)*h₃
  have h₅ : s^5=1727*s^2-12*s-144 := by linear_combination s*h₄+144*h₃
  have h₆ : s^6=20712*s^2-144*s-1727 := by linear_combination s*h₅+1727*h₃
  rw [h]
  ring_nf
  rw [h₆,h₅,h₄,h₃]
  ring

lemma unit_facts (x : ℝ) (h : f x=0) :
    U x^3-12*U x^2+1=0 ∧ x=4*U x-U x^2 ∧ W x=14-49*U x+4*U x^2 ∧
    W x^3-30*W x^2+48*W x-1=0 :=
  unit_equations x (U x) (W x) h (by unfold U;ring) (by unfold W;ring)

lemma u_inj {a b : ℝ} (ha : f a=0) (hb : f b=0) (hh : U a=U b) : a=b := by
  calc
    _ = 4*U a-U a^2 := (unit_facts _ ha).2.1
    _ = 4*U b-U b^2 := by rw [hh]
    _ = b := (unit_facts _ hb).2.1.symm

lemma vieta (a b c p q r : ℝ)
    (ha : a^3+p*a^2+q*a+r=0) (hb : b^3+p*b^2+q*b+r=0) (hc : c^3+p*c^2+q*c+r=0)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    a+b+c= -p ∧ a*b+a*c+b*c=q ∧ a*b*c= -r := by
  have h₁ : a^2+a*b+b^2+p*(a+b)+q=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hab)
    linear_combination ha-hb
  have h₂ : a^2+a*c+c^2+p*(a+c)+q=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hac)
    linear_combination ha-hc
  have h₃ : a+b+c= -p := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hbc)
    linear_combination h₁-h₂
  have h₄ : a*b+a*c+b*c=q := by linear_combination (a+b)*h₃-h₁
  refine ⟨h₃,h₄,?_⟩
  linear_combination ha-a^2*h₃+a*h₄

lemma roots_formula (a b c : ℝ) (ha : f a=0) (hb : f b=0) (hc : f c=0)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    a+b+c= -96 ∧ a*b+a*c+b*c=12 ∧ a*b*c=127 := by
  have go (z : ℝ) (h : f z=0) : z^3+96*z^2+12*z+(-127)=0 := by
    simpa only [f,sub_eq_add_neg] using h
  simpa only [neg_neg] using vieta a b c 96 12 (-127) (go a ha) (go b hb) (go c hc) hab hac hbc

lemma roots_factor (a b c u v : ℝ) (h : a+b+c= -96 ∧ a*b+a*c+b*c=12 ∧ a*b*c=127) :
    (u-v*a)*(u-v*b)*(u-v*c)=u^3+96*u^2*v+12*u*v^2-127*v^3 := by
  linear_combination -u^2*v*h.1 + u*v^2*h.2.1 - v^3*h.2.2

lemma derivative_ratio (a b c : ℝ) (h : a+b+c= -96 ∧ a*b+a*c+b*c=12 ∧ a*b*c=127) :
    765*U a=(a-b)*(a-c) := by
  unfold U
  linear_combination 2*a*h.1-h.2.1

lemma s_vieta (a b c : ℝ) (ha : f a=0) (hb : f b=0) (hc : f c=0)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    U a+U b+U c=12 ∧ U a*U b+U a*U c+U b*U c=0 ∧ U a*U b*U c= -1 := by
  have go (x : ℝ) (h : f x=0) : U x^3+(-12)*U x^2+0*U x+1=0 := by
    linear_combination (unit_facts x h).1
  simpa only [neg_neg] using vieta (U a) (U b) (U c) (-12) 0 1 (go a ha) (go b hb) (go c hc)
    (fun h => hab (u_inj ha hb h)) (fun h => hac (u_inj ha hc h)) (fun h => hbc (u_inj hb hc h))

set_option maxHeartbeats 1200000 in
lemma w_product (a b c : ℝ) (ha : f a=0) (hb : f b=0) (hc : f c=0)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) : W a*W b*W c=1 := by
  have h := s_vieta a b c ha hb hc hab hac hbc
  rw [(unit_facts a ha).2.2.1,(unit_facts b hb).2.2.1,(unit_facts c hc).2.2.1]
  have id (A B C x y z : ℝ) :
      (A+B*x+C*x^2)*(A+B*y+C*y^2)*(A+B*z+C*z^2)=
      let l := x+y+z
      let m := x*y+x*z+y*z
      let n := x*y*z
      A^3+A^2*B*l+A^2*C*(l^2-2*m)+A*B^2*m+A*B*C*(l*m-3*n)+A*C^2*(m^2-2*l*n)+
        B^3*n+B^2*C*l*n+B*C^2*m*n+C^3*n^2 := by dsimp only;ring
  have hh := id 14 (-49) 4 (U a) (U b) (U c)
  dsimp only at hh
  rw [h.1,h.2.1,h.2.2] at hh
  norm_num at hh
  linear_combination hh


/-! ## The order generated by the three conjugates of s -/

abbrev Vec := Fin 3 → ℝ
def svec (r : Vec) := fun i => U (r i)
def wvec (r : Vec) := fun i => W (r i)
def beta (r : Vec) (u v : ℤ) := fun i => (u:ℝ)-v*r i

def order (s : Vec) (hs : ∀ i, s i^3-12*s i^2+1=0) : Subring Vec where
  carrier := {z | ∃ a b c : ℤ, ∀ i, z i=(a:ℝ)+b*s i+c*(s i)^2}
  zero_mem' := ⟨0,0,0,by simp⟩
  one_mem' := ⟨1,0,0,by simp⟩
  add_mem' := by
    rintro f g ⟨a,b,c,h⟩ ⟨d,e,w,h'⟩
    refine ⟨a+d,b+e,c+w,fun i => ?_⟩
    simp only [Pi.add_apply,h,h',Int.cast_add];ring
  neg_mem' := by
    rintro f ⟨a,b,c,h⟩
    refine ⟨-a,-b,-c,fun i => ?_⟩
    simp only [Pi.neg_apply,h,Int.cast_neg];ring
  mul_mem' := by
    rintro f g ⟨a,b,c,h⟩ ⟨d,e,w,h'⟩
    refine ⟨a*d-(b*w+c*e)-12*c*w,a*e+b*d-c*w,
      a*w+b*e+c*d+12*(b*w+c*e)+144*c*w,fun i => ?_⟩
    rw [Pi.mul_apply,h,h']
    push_cast
    linear_combination ((b:ℝ)*w+c*(e:ℝ)+c*(w:ℝ)*(s i+12))*(hs i)

lemma trace_ok (s : Vec) (hs : ∀ i, s i^3-12*s i^2+1=0)
    (h₁ : s 0+s 1+s 2=12) (h₂ : s 0*s 1+s 0*s 2+s 1*s 2=0) :
    IntegralTrace (order s hs) := by
  rintro z ⟨a,b,c,h⟩
  refine ⟨3*a+12*b+144*c,?_⟩
  rw [Fin.sum_univ_three,h,h,h]
  push_cast
  linear_combination ((b:ℝ)+c*(s 0+s 1+s 2+12))*h₁-2*c*h₂

lemma of_inverse {S : Subring Vec} {x z : Vec} (hx : x ∈ S) (hz : z ∈ S)
    (he : ∀ i, x i*z i=1) : UnitAt S x := by
  have hh : x⁻¹=z := by
    ext i
    exact inv_eq_of_mul_eq_one_right (he i)
  exact ⟨hx,hh.symm ▸ hz,fun i => left_ne_zero_of_mul_eq_one (he i)⟩

section TripleOrder
variable (r : Vec) (hr : ∀ i, f (r i)=0)

lemma s_cubic (hr : ∀ i, f (r i)=0) (i : Fin 3) :
    svec r i^3-12*svec r i^2+1=0 := (unit_facts _ (hr i)).1

def cubicOrder (r : Vec) (hr : ∀ i, f (r i)=0) : Subring Vec :=
  order (svec r) (s_cubic r hr)

include hr
lemma unit_s : UnitAt (cubicOrder r hr) (svec r) := by
  have hm : svec r ∈ cubicOrder r hr := ⟨0,1,0,by simp⟩
  apply of_inverse hm (z:=fun i => 12*svec r i-svec r i^2)
  · exact ⟨0,12,-1,by intro i;push_cast;ring⟩
  intro i
  linear_combination -s_cubic r hr i

lemma unit_w : UnitAt (cubicOrder r hr) (wvec r) := by
  let S := cubicOrder r hr
  have hm : wvec r ∈ S := by
    refine ⟨14,-49,4,fun i => ?_⟩
    push_cast
    unfold wvec svec
    linear_combination (unit_facts _ (hr i)).2.2.1
  apply of_inverse hm (z:=(wvec r)^2-30*wvec r+48)
  · exact S.add_mem (S.sub_mem (S.pow_mem hm 2) (S.mul_mem (by exact_mod_cast natCast_mem S 30) hm))
      (by exact_mod_cast natCast_mem S 48)
  intro i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.ofNat_apply,wvec]
  linear_combination (unit_facts _ (hr i)).2.2.2

lemma unit_beta (u v : ℤ) (he : u^3+96*u^2*v+12*u*v^2-127*v^3=1) :
    UnitAt (cubicOrder r hr) (beta r u v) := by
  let S := cubicOrder r hr
  have hmem : r ∈ S := by
    refine ⟨0,4,-1,fun i => ?_⟩
    push_cast
    unfold svec
    linear_combination (unit_facts _ (hr i)).2.1
  have hm : beta r u v ∈ S := S.sub_mem (intCast_mem S u) (S.mul_mem (intCast_mem S v) hmem)
  let b := beta r u v
  let z : Vec := ((3*u^2+192*u*v+12*v^2:ℤ):Vec)-((3*u+96*v:ℤ):Vec)*b+b^2
  have hz : z ∈ S := S.add_mem (S.sub_mem (intCast_mem _ _) (S.mul_mem (intCast_mem _ _) hm))
    (S.pow_mem hm _)
  apply of_inverse hm hz
  intro i
  have hh : (u:ℝ)^3+96*(u:ℝ)^2*v+12*(u:ℝ)*v^2-127*(v:ℝ)^3=1 := by exact_mod_cast he
  have ht := hr i
  unfold f at ht
  simp only [z,b,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.intCast_apply,beta]
  push_cast
  linear_combination hh-(v:ℝ)^3*ht


end TripleOrder

/-! ## A bounded unit relation, without a fundamental-unit assumption -/

lemma log_sum (a : Vec) (hp : a 0*a 1*a 2=1 ∨ a 0*a 1*a 2= -1) :
    log (a 0)+log (a 1)+log (a 2)=0 := by
  have hn : a 0*a 1*a 2 ≠ 0 := by rcases hp with h|h <;> rw [h] <;> norm_num
  have h₁ := left_ne_zero_of_mul hn
  rw [← Real.log_mul (left_ne_zero_of_mul h₁) (right_ne_zero_of_mul h₁),
    ← Real.log_mul h₁ (right_ne_zero_of_mul hn)]
  rcases hp with h|h <;> rw [h] <;> norm_num

lemma det_size {a b c d L R : ℝ} (ha : |a| ≤ L) (hb : |b| ≤ R)
    (hc : |c| ≤ L) (hd : |d| ≤ R) :
    |a*b-c*d| ≤ 2*L*R := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hl := (abs_nonneg _).trans ha
  exact (add_le_add (mul_le_mul ha hb (abs_nonneg _) hl)
    (mul_le_mul hc hd (abs_nonneg _) hl)).trans_eq (by ring)

lemma grid_coordinates (x y b : Vec) (L : ℝ)
    (hx : x 0+x 1+x 2=0) (hy : y 0+y 1+y 2=0) (hb : b 0+b 1+b 2=0)
    (hu : ∀ i, |x i| ≤ 25) (hv : ∀ i, |y i| ≤ 25) (hw : ∀ i, |b i| ≤ 10*L)
    (hd : 1 ≤ |x 0*y 1-y 0*x 1|) :
    ∃ t : Fin 2 → ℝ, (∀ i, |t i| ≤ 500*L) ∧
      ∀ i, b i=∑ j : Fin 2, t j*(![x,y] j i) := by
  let D := x 0*y 1-y 0*x 1
  have hn : D ≠ 0 := abs_pos.mp (lt_of_lt_of_le zero_lt_one hd)
  let t := ![(b 0*y 1-b 1*y 0)/D,(b 1*x 0-b 0*x 1)/D]
  have hmag (p : ℝ) (h : |p| ≤ 2*(10*L)*25) : |p/D| ≤ 500*L := by
    rw [abs_div]
    exact le_trans (div_le_self (abs_nonneg p) hd) (by linarith only [h])
  have ha : b 0=t 0*x 0+t 1*y 0 := by
    simp only [t,Matrix.cons_val_zero,Matrix.cons_val_one]
    field_simp
    unfold D
    ring
  have ha' : b 1=t 0*x 1+t 1*y 1 := by
    simp only [t,Matrix.cons_val_zero,Matrix.cons_val_one]
    field_simp
    unfold D
    ring
  refine ⟨t,?_,?_⟩
  · intro i
    fin_cases i
    · exact hmag _ (det_size (hw 0) (hv 1) (hw 1) (hv 0))
    exact hmag _ (det_size (hw 1) (hu 0) (hw 0) (hu 1))
  intro i
  rw [Fin.sum_univ_two]
  change b i=t 0*x i+t 1*y i
  fin_cases i
  · exact ha
  · exact ha'
  change b 2=t 0*x 2+t 1*y 2
  linear_combination hb-ha-ha'-t 0*hx-t 1*hy

lemma bounded_relation (S : Subring Vec) (hs : IntegralTrace S)
    (X Y b : Vec) (hX : UnitAt S X) (hY : UnitAt S Y) (hb : UnitAt S b)
    (h₁ : X 0*X 1*X 2= -1) (h₂ : Y 0*Y 1*Y 2=1) (h₃ : b 0*b 1*b 2=1)
    (hx : ∀ i, |log (X i)| ≤ 25) (hy : ∀ i, |log (Y i)| ≤ 25)
    (hd : 1 ≤ |log (X 0)*log (Y 1)-log (Y 0)*log (X 1)|)
    (L : ℝ) (hl : 1 ≤ L) (hm : ∀ i, |log (b i)| ≤ 10*L) :
    ∃ h : ℕ, 0 < h ∧ h ≤ 10^12 ∧ ∃ m n : ℤ,
      |(m:ℝ)| ≤ 10^16*L ∧ |(n:ℝ)| ≤ 10^16*L ∧
      ∀ i, (h:ℝ)*log (b i)=(m:ℝ)*log (X i)+(n:ℝ)*log (Y i) := by
  obtain ⟨t,ht,he⟩ := grid_coordinates (fun i => log (X i)) (fun i => log (Y i))
    (fun i => log (b i)) L (log_sum X (.inr h₁)) (log_sum Y (.inl h₂))
    (log_sum b (.inl h₃)) hx hy hm hd
  let w := ![X,Y]
  have hw (j : Fin 2) : UnitAt S (w j) := by fin_cases j; exact hX;exact hY
  have hw' (j : Fin 2) (i : Fin 3) : |log (w j i)| ≤ 25 := by fin_cases j;exact hx i;exact hy i
  have h (i : Fin 3) : log (b i)=∑ j, t j*log (w j i) := by
    simpa [Fin.sum_univ_two,w] using he i
  obtain ⟨k,hk,hkl,c,hc,hh⟩ := force_relation hs (by decide) (by decide) b w hb hw hw' t h
  have hbound (i : Fin 2) : |(c i:ℝ)| ≤ 10^16*L := by
    linarith only [hc i,ht i,hl]
  refine ⟨k,hk,hkl,c 0,c 1,hbound 0,hbound 1,?_⟩
  intro i
  simpa [w,Fin.sum_univ_two] using hh i


/-- Information retained from the fixed-point logarithm calculations. -/
def Good (x : ℝ) :=
    |log (U x)| ≤ 25 ∧ |log (W x)| ≤ 25 ∧
    (exp (-25) ≤ |U x| ∧ |U x| ≤ exp 25) ∧
    (exp (-25) ≤ |W x| ∧ |W x| ≤ exp 25)

lemma read_box {b : Box} {i : ℤ} {p q : ℕ × ℕ} (h : case_ok b i p q=true) :
    ∃ x : ℝ, f x=0 ∧ i ≤ x ∧ x ≤ (i:ℝ)+1 ∧ Good x ∧
      Holds (logU b p) (log (U x)) ∧ Holds (logW b q) (log (W x)) := by
  simp only [case_ok,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
  obtain ⟨h₁,hl,hu,h₂,h₃⟩ := h
  obtain ⟨x,hx,hb⟩ := locate b h₁
  obtain ⟨h₄,h₅⟩ := interval hb hl hu
  rw [Int.cast_add,Int.cast_one] at h₅
  obtain ⟨hU,lU,uU,hU'⟩ := valid_ok (UI_ok hb) h₂
  obtain ⟨hW,lW,uW,hW'⟩ := valid_ok (WI_ok hb) h₃
  rw [Real.log_abs] at hU lU uU
  rw [Real.log_abs] at hW lW uW
  exact ⟨x,hx,h₄,h₅,⟨abs_le.mpr ⟨lU,uU⟩,abs_le.mpr ⟨lW,uW⟩,hU',hW'⟩,hU,hW⟩

lemma integer_U {R : Type} [Field R] [CharZero R] (s : R) (h : s^3-12*s^2+1=0) :
    IsIntegral ℤ s ∧ IsIntegral ℤ s⁻¹ := by
  have hs : IsIntegral ℤ s := cubic_integer s (-12) 0 1 (by push_cast;linear_combination h)
  have he : s⁻¹=12*s-s^2 := inv_eq_of_mul_eq_one_right (by linear_combination -h)
  rw [he]
  exact ⟨hs,((isIntegral_natCast 12 : IsIntegral ℤ (12:R)).mul hs).sub (hs.pow 2)⟩

lemma integer_W {R : Type} [Field R] [CharZero R] (w : R) (h : w^3-30*w^2+48*w-1=0) :
    IsIntegral ℤ w ∧ IsIntegral ℤ w⁻¹ := by
  have hw : IsIntegral ℤ w := cubic_integer w (-30) 48 (-1) (by push_cast;linear_combination h)
  have he : w⁻¹=w^2-30*w+48 := inv_eq_of_mul_eq_one_right (by linear_combination h)
  rw [he]
  exact ⟨hw,((hw.pow 2).sub ((isIntegral_natCast 30 : IsIntegral ℤ (30:R)).mul hw)).add (isIntegral_natCast 48)⟩


/-! ## A pair of conjugates in a common number field -/
open IntermediateField
open scoped Classical

def uMap {K : Type} [Field K] (x : K) := (x^2+64*x+4)/255
def wMap {K : Type} [Field K] (x : K) := (1146-1044*x-11*x^2)/85

lemma as_algebraic {x : ℝ} (hx : f x=0) : IsIntegral ℚ x := by
  have hi : IsIntegral ℤ x := cubic_integer x 96 12 (-127) (by
    unfold f at hx
    push_cast
    linear_combination hx)
  exact IsIntegral.tower_top (A:=ℚ) hi

lemma map_integral {K : Type} [Field K] [CharZero K] {x : K}
    (h : x^3+96*x^2+12*x-127=0) :
    (IsIntegral ℤ (uMap x) ∧ IsIntegral ℤ (uMap x)⁻¹) ∧
    (IsIntegral ℤ (wMap x) ∧ IsIntegral ℤ (wMap x)⁻¹) := by
  have hh := unit_equations x (uMap x) (wMap x) h
    (by rw [uMap,mul_div_cancel₀ _ (by norm_num : (255:K) ≠ 0)])
    (by rw [wMap,mul_div_cancel₀ _ (by norm_num : (85:K) ≠ 0)])
  exact ⟨integer_U _ hh.1,integer_W _ hh.2.2.2⟩

lemma conjugates (r : Vec)
    (hr : ∀ i, f (r i)=0) (h₁ : r 0≠r 1) (h₂ : r 0≠r 2) (h₃ : r 1≠r 2)
    (x : ℂ) (hx : x^3+96*x^2+12*x-127=0) :
    x ∈ ({(r 0:ℂ),(r 1:ℂ),(r 2:ℂ)} : Finset ℂ) := by
  have hv := roots_formula _ _ _ (hr 0) (hr 1) (hr 2) h₁ h₂ h₃
  have e₁ : (r 0:ℂ)+r 1+r 2= -96 := by exact_mod_cast hv.1
  have e₂ : (r 0:ℂ)*r 1+(r 0:ℂ)*r 2+(r 1:ℂ)*r 2=12 := by exact_mod_cast hv.2.1
  have e₃ : (r 0:ℂ)*r 1*r 2=127 := by exact_mod_cast hv.2.2
  have ht : (x-r 0)*(x-r 1)*(x-r 2)=0 := by
    linear_combination hx - x^2*e₁ + x*e₂-e₃
  simpa only [Finset.mem_insert,Finset.mem_singleton,mul_eq_zero,sub_eq_zero,or_assoc] using ht

lemma unit_images {K : Type} [Field K] [CharZero K] {x : K}
    (h : ∀ σ : Emb K, ∃ u : ℝ, σ x=(u:ℂ) ∧ Good u) :
    (∀ σ : Emb K, σ (uMap x)=(U (σ x).re:ℂ)) ∧
    (∀ σ : Emb K, σ (wMap x)=(W (σ x).re:ℂ)) ∧
    (∀ σ : Emb K, exp (-25) ≤ |U (σ x).re| ∧ |U (σ x).re| ≤ exp 25) ∧
    (∀ σ : Emb K, exp (-25) ≤ |W (σ x).re| ∧ |W (σ x).re| ≤ exp 25) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro σ
    obtain ⟨u,hu,_⟩ := h σ
    simp [uMap,U,hu,map_ofNat]
  · intro σ
    obtain ⟨u,hu,_⟩ := h σ
    simp [wMap,W,hu,map_ofNat]
  · intro σ
    obtain ⟨u,hu,hh⟩ := h σ
    rw [hu,Complex.ofReal_re]
    exact hh.2.2.1
  intro σ
  obtain ⟨u,hu,hh⟩ := h σ
  rw [hu,Complex.ofReal_re]
  exact hh.2.2.2


set_option maxHeartbeats 1300000 in
lemma certify_pair (r : Vec) (hr : ∀ i, f (r i)=0)
    (h₁ : r 0≠r 1) (h₂ : r 0≠r 2) (h₃ : r 1≠r 2) (hg : ∀ i, Good (r i))
    (x y : ℝ) (hx : f x=0) (hy : f y=0)
    {a b : Box} (ha : Holds a (log (U x)-log (U y)))
    (hb : Holds b (log (W x)-log (W y)))
    {p q m n : ℤ} (hc : goodMatrix a b p q m n=true) :
    Separation (log (U x)-log (U y)) (log (W x)-log (W y)) := by
  let K := PairField x y
  let : FiniteDimensional ℚ (PairField x y) :=
    IntermediateField.finiteDimensional_adjoin_pair (as_algebraic hx) (as_algebraic hy)
  let X : K := AdjoinPair.gen₁ ℚ x y
  let Y : K := AdjoinPair.gen₂ ℚ x y
  let z := chosen x y
  have hx' : z X=(x:ℂ) := rfl
  have hy' : z Y=(y:ℂ) := rfl
  have root (a : K) (u : ℝ) (hu : f u=0) (hv : z a=(u:ℂ)) :
      a^3+96*a^2+12*a-127=0 := by
    apply z.injective
    simp only [map_sub,map_add,map_pow,map_mul,map_ofNat,map_zero]
    change (z a)^3+96*(z a)^2+12*z a-127=0
    rw [hv]
    unfold f at hu
    exact_mod_cast hu
  have hX := root X x hx hx'
  have hY := root Y y hy hy'
  let s : Finset ℂ := {(r 0:ℂ),(r 1:ℂ),(r 2:ℂ)}
  have hs : s.card ≤ 4 := by
    have h := Finset.card_insert_le (r 0:ℂ) ({(r 1:ℂ),(r 2:ℂ)} : Finset ℂ)
    have h' := Finset.card_insert_le (r 1:ℂ) ({(r 2:ℂ)} : Finset ℂ)
    unfold s
    rw [Finset.card_singleton] at h'
    omega
  have hj (a : K) (ha' : a^3+96*a^2+12*a-127=0) (σ : Emb K) : σ a ∈ s := by
    apply conjugates r hr h₁ h₂ h₃
    simpa [map_ofNat] using congrArg σ ha'
  have ht (a : K) (ha' : a^3+96*a^2+12*a-127=0) (σ : Emb K) :
      ∃ u : ℝ, σ a=(u:ℂ) ∧ Good u := by
    have h := hj a ha' σ
    simp only [s,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with h|h|h
    · exact ⟨_,h,hg 0⟩
    · exact ⟨_,h,hg 1⟩
    exact ⟨_,h,hg 2⟩
  have hd := pair_card x y s hs (hj X hX) (hj Y hY)
  obtain ⟨⟨i₁,i₂⟩,⟨i₃,i₄⟩⟩ := map_integral hX
  obtain ⟨⟨j₁,j₂⟩,⟨j₃,j₄⟩⟩ := map_integral hY
  obtain ⟨α₁,β₁,γ₁,δ₁⟩ := unit_images (ht X hX)
  obtain ⟨α₂,β₂,γ₂,δ₂⟩ := unit_images (ht Y hY)
  have hU := ratios K (uMap X) (uMap Y) i₁ i₂ j₁ j₂
    (fun σ => U (σ X).re) (fun σ => U (σ Y).re) α₁ α₂ γ₁ γ₂ z
  have hW := ratios K (wMap X) (wMap Y) i₃ i₄ j₃ j₄
    (fun σ => W (σ X).re) (fun σ => W (σ Y).re) β₁ β₂ δ₁ δ₂ z
  simp only [hx',hy',Complex.ofReal_re,Real.log_abs] at hU hW
  exact finish (images_discrete K) hd hU hW ha hb hc

def diff (g : ℝ → ℝ) (a b : ℝ) := log (g a)-log (g b)
def cert (a b : ℝ) := Separation (diff U a b) (diff W a b)

structure Three (a b c : ℝ) : Prop where
  fa : f a=0
  fb : f b=0
  fc : f c=0
  ba : |a| ≤ 100
  bb : |b| ≤ 100
  bc : |c| ≤ 100
  ga : Good a
  gb : Good b
  gc : Good c
  ab : 2 ≤ |a-b|
  ac : 2 ≤ |a-c|
  gap : 2 ≤ |b-c|
  det : 1 ≤ |log (U a)*log (W b)-log (W a)*log (U b)|
  yz : cert b c
  zx : cert c a
  xy : cert a b

set_option maxHeartbeats 1400000 in
lemma triple : ∃ a b c : ℝ, Three a b c := by
  obtain ⟨a,fa,la,ua,ga,sa,wa⟩ := read_box root0
  obtain ⟨b,fb,lb,ub,gb,sb,wb⟩ := read_box root1
  obtain ⟨c,fc,lc,uc,gc,sc,wc⟩ := read_box root2
  norm_num at la ua lb ub lc uc
  let r : Vec := ![a,b,c]
  have hr (i : Fin 3) : f (r i)=0 := by fin_cases i;exact fa;exact fb;exact fc
  have hg (i : Fin 3) : Good (r i) := by fin_cases i;exact ga;exact gb;exact gc
  have hab : r 0 ≠ r 1 := by change a ≠ b;linarith only [ua,lb]
  have hac : r 0 ≠ r 2 := by change a ≠ c;linarith only [ua,lc]
  have hbc : r 1 ≠ r 2 := by change b ≠ c;linarith only [ub,lc]
  have hd := away_ok (det_ok sa wa sb wb) (by decide : (0:ℤ)<1) volume
  refine ⟨a,b,c,fa,fb,fc,?_,?_,?_,ga,gb,gc,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [abs_le];constructor <;> linarith only [la,ua]
  · rw [abs_le];constructor <;> linarith only [lb,ub]
  · rw [abs_le];constructor <;> linarith only [lc,uc]
  · exact (by linarith only [ua,lb] : 2 ≤ -(a-b)).trans (neg_le_abs _)
  · exact (by linarith only [ua,lc] : 2 ≤ -(a-c)).trans (neg_le_abs _)
  · exact (by linarith only [ub,lc] : 2 ≤ -(b-c)).trans (neg_le_abs _)
  · simpa only [Int.cast_one,div_one] using hd
  · exact certify_pair r hr hab hac hbc hg b c fb fc (Boxes.sub sb sc) (Boxes.sub wb wc) pair0
  · exact certify_pair r hr hab hac hbc hg c a fc fa (Boxes.sub sc sa) (Boxes.sub wc wa) pair1
  exact certify_pair r hr hab hac hbc hg a b fa fb (Boxes.sub sa sb) (Boxes.sub wa wb) pair2

lemma ne_of_sep {a b : ℝ} (h : 2 ≤ |a-b|) : a≠b := by
  rintro rfl
  norm_num at h

lemma Three.facts {a b c : ℝ} (h : Three a b c) :
    a+b+c= -96 ∧ a*b+a*c+b*c=12 ∧ a*b*c=127 :=
  roots_formula _ _ _ h.fa h.fb h.fc (ne_of_sep h.ab) (ne_of_sep h.ac) (ne_of_sep h.gap)

lemma perm {a b c : ℝ} (h : a+b+c= -96 ∧ a*b+a*c+b*c=12 ∧ a*b*c=127) :
    b+c+a= -96 ∧ b*c+b*a+c*a=12 ∧ b*c*a=127 := by
  exact ⟨by linear_combination h.1,by linear_combination h.2.1,by linear_combination h.2.2⟩


lemma small_gap {u v a b : ℝ} (hv : 1000 ≤ |v|)
    (ha : |u-v*a| ≤ 1) (hb : 2 ≤ |a-b|) : |v| ≤ |u-v*b| := by
  have h := abs_sub (u-v*b) (u-v*a)
  rw [show u-v*b-(u-v*a)=v*(a-b) by ring,abs_mul] at h
  have hh := mul_le_mul_of_nonneg_left hb (abs_nonneg v)
  linarith only [h,hh,ha,hv]

lemma beta_upper {u v a b : ℝ} (hv : 1000 ≤ |v|)
    (ha : |u-v*a| ≤ 1) (hla : |a| ≤ 100) (hlb : |b| ≤ 100) :
    |u-v*b| ≤ |v|^2 := by
  have h := abs_add_le (u-v*a) (v*(a-b))
  rw [show u-v*a+v*(a-b)=u-v*b by ring,abs_mul] at h
  have ht := (abs_sub a b).trans (add_le_add hla hlb)
  have hh := mul_le_mul_of_nonneg_left ht (abs_nonneg v)
  nlinarith only [ha,h,hh,hv,sq_nonneg (|v|-1000)]

lemma diff_root {a b c : ℝ} (h : a+b+c= -96 ∧ a*b+a*c+b*c=12 ∧ a*b*c=127)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    diff U b c=1*(log (a-b)-log (a-c)) := by
  have h₁ := derivative_ratio b c a (perm h)
  have h₂ := derivative_ratio c a b (perm (perm h))
  have hb : U b ≠ 0 := by
    intro hu
    rw [hu,mul_zero] at h₁
    exact (mul_ne_zero (sub_ne_zero.mpr hbc) (sub_ne_zero.mpr hab.symm)) h₁.symm
  have hc : U c ≠ 0 := by
    intro hu
    rw [hu,mul_zero] at h₂
    exact (mul_ne_zero (sub_ne_zero.mpr hac.symm) (sub_ne_zero.mpr hbc.symm)) h₂.symm
  have hx := congrArg Real.log h₁
  have hy := congrArg Real.log h₂
  rw [Real.log_mul (by norm_num) hb,
    Real.log_mul (sub_ne_zero.mpr hbc) (sub_ne_zero.mpr hab.symm),
    show b-a= -(a-b) by ring,Real.log_neg_eq_log] at hx
  rw [Real.log_mul (by norm_num) hc,
    Real.log_mul (sub_ne_zero.mpr hac.symm) (sub_ne_zero.mpr hbc.symm),
    show c-a= -(a-c) by ring,Real.log_neg_eq_log,
    show c-b= -(b-c) by ring,Real.log_neg_eq_log] at hy
  unfold diff
  linarith only [hx,hy]

lemma compare_point (u v : ℤ) (a b c : ℝ)
    (ha : |(u:ℝ)-v*a| ≤ 1) (hab : 2 ≤ |a-b|) (hac : 2 ≤ |a-c|) (hbc : b≠c)
    (hv : 10^500 < |(v:ℝ)|)
    (hf : a+b+c= -96 ∧ a*b+a*c+b*c=12 ∧ a*b*c=127)
    (he : ((u:ℝ)-v*a)*(u-v*b)*(u-v*c)=1) (hd : cert b c)
    {k : ℕ} (hk : 0 < k) (hl : k ≤ 10^12)
    (m n : ℤ) (hm : |(m:ℝ)| ≤ 10^16*log |(v:ℝ)|) (hn : |(n:ℝ)| ≤ 10^16*log |(v:ℝ)|)
    (h₁ : (k:ℝ)*log (u-v*b)=(m:ℝ)*log (U b)+n*log (W b))
    (h₂ : (k:ℝ)*log (u-v*c)=(m:ℝ)*log (U c)+n*log (W c)) : False := by
  have hh := denom_large hv
  have hbp := small_gap hh ha hab
  have hcp := small_gap hh ha hac
  have h₀ : |(u:ℝ)-v*a| * |(v:ℝ)|^2 ≤ 8 := by
    rw [sq]
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hbp hcp (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
    rw [← mul_assoc,← abs_mul,← abs_mul,he,abs_one]
    norm_num
  have hne := left_ne_zero_of_mul (left_ne_zero_of_mul (ne_zero_of_eq_one he))
  have hwide : 10^16*log |(v:ℝ)| ≤ 10^28*log |(v:ℝ)| := by
    have h := log_large_denom hv
    linarith only [h]
  apply cannot_approximate hd hv ((by norm_num : (1:ℝ) ≤ 2).trans hab)
    ((by norm_num : (1:ℝ) ≤ 2).trans hac) hbc hne h₀ (k:=1) le_rfl (by decide)
    hk hl (by simpa only [Nat.cast_one] using diff_root hf (ne_of_sep hab) (ne_of_sep hac) hbc)
    m n (hm.trans hwide) (hn.trans hwide)
  unfold diff
  linear_combination h₁-h₂

lemma close_factor {a b c : ℝ} (hp : a*b*c=1) :
    |a| ≤ 1 ∨ |b| ≤ 1 ∨ |c| ≤ 1 := by
  by_contra! h
  have hh := one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le h.1 h.2.1.le) h.2.2.le
  rw [← abs_mul,← abs_mul,hp,abs_one] at hh
  exact lt_irrefl _ hh

lemma sizes (x y z L : ℝ) (hx : x ≤ 2*L) (hy : y ≤ 2*L) (hz : z ≤ 2*L)
    (h : x+y+z=0) (hl : 1 ≤ L) :
    |x| ≤ 10*L ∧ |y| ≤ 10*L ∧ |z| ≤ 10*L := by
  simp only [abs_le]
  constructor
  · constructor <;> linarith
  constructor <;> constructor <;> linarith

set_option maxHeartbeats 1300000 in
theorem no_point (u v : ℤ) (hv : 10^500 < |v|)
    (hu : u^3+96*u^2*v+12*u*v^2-127*v^3=1) : False := by
  obtain ⟨a,b,c,h⟩ := triple
  let r : Vec := ![a,b,c]
  have hr (i : Fin 3) : f (r i)=0 := by fin_cases i;exact h.fa;exact h.fb;exact h.fc
  have hg (i : Fin 3) : Good (r i) := by fin_cases i;exact h.ga;exact h.gb;exact h.gc
  have hab := ne_of_sep h.ab
  have hac := ne_of_sep h.ac
  have hbc := ne_of_sep h.gap
  have hs := s_vieta a b c h.fa h.fb h.fc hab hac hbc
  have hw := w_product a b c h.fa h.fb h.fc hab hac hbc
  let S := cubicOrder r hr
  have hS : IntegralTrace S := trace_ok (svec r) (s_cubic r hr) hs.1 hs.2.1
  let V := beta r u v
  let Q := |(v:ℝ)|
  have hq : 10^500 < Q := by
    have h' : ((10^500:ℤ):ℝ) < ((|v|:ℤ):ℝ) := Int.cast_lt.mpr hv
    rw [Int.cast_pow,Int.cast_ofNat,Int.cast_abs] at h'
    exact h'
  have hl := log_large_denom hq
  have hq' := denom_large hq
  have hp : V 0*V 1*V 2=1 := by
    change ((u:ℝ)-v*a)*(u-v*b)*(u-v*c)=1
    rw [roots_factor a b c _ _ h.facts]
    exact_mod_cast hu
  have hh := close_factor hp
  obtain ⟨t,h₀,h₁⟩ : ∃ t : ℝ, |t| ≤ 100 ∧ |(u:ℝ)-v*t| ≤ 1 := by
    rcases hh with hh|hh|hh
    · exact ⟨a,h.ba,hh⟩
    · exact ⟨b,h.bb,hh⟩
    exact ⟨c,h.bc,hh⟩
  have hV := unit_beta r hr u v hu
  have hub (i : Fin 3) : log (V i) ≤ 2*log Q := by
    have hroot : |r i| ≤ 100 := by fin_cases i;exact h.ba;exact h.bb;exact h.bc
    have he : |V i| ≤ Q^2 := beta_upper hq' h₁ h₀ hroot
    have ht := Real.log_le_log (abs_pos.mpr (hV.2.2 i)) he
    rw [Real.log_abs,Real.log_pow] at ht
    norm_num only [Nat.cast_ofNat] at ht
    exact ht
  have hlogs := sizes _ _ _ _ (hub 0) (hub 1) (hub 2) (log_sum V (.inl hp)) hl
  have hb (i : Fin 3) : |log (V i)| ≤ 10*log Q := by
    fin_cases i;exact hlogs.1;exact hlogs.2.1;exact hlogs.2.2
  obtain ⟨k,hk,hk',m,n,hm,hn,he⟩ := bounded_relation S hS (svec r) (wvec r) V
    (unit_s r hr) (unit_w r hr) hV hs.2.2 hw hp
    (fun i => (hg i).1) (fun i => (hg i).2.1) h.det _ hl hb
  rcases hh with hh|hh|hh
  · exact compare_point u v a b c hh h.ab h.ac hbc hq h.facts hp h.yz hk hk' m n hm hn (he 1) (he 2)
  · have hp' : V 1*V 2*V 0=1 := by linear_combination hp
    have hba : 2 ≤ |b-a| := by rw [abs_sub_comm];exact h.ab
    exact compare_point u v b c a hh h.gap hba hac.symm hq (perm h.facts)
      hp' h.zx hk hk' m n hm hn (he 2) (he 0)
  have hp' : V 2*V 0*V 1=1 := by linear_combination hp
  have hca : 2 ≤ |c-a| := by rw [abs_sub_comm];exact h.ac
  have hcb : 2 ≤ |c-b| := by rw [abs_sub_comm];exact h.gap
  exact compare_point u v c a b hh hca hcb hab hq (perm (perm h.facts))
    hp' h.xy hk hk' m n hm hn (he 0) (he 1)

end Cubic

end TwoLogs
end

open OMA.R_arxiv_1801_04770_R2_H2_R1_H2_R2_H2_R1

set_option maxHeartbeats 900000 in
theorem result : OMA.R_arxiv_1801_04770_R2_H2_R1_H2_R2_H2_R1.H2 := by
  intro r hr u v hv
  by_contra! hbad
  have hv0 : v ≠ 0 := fun h0 => by
    rw [h0,abs_zero] at hv
    exact (by positivity : (0:ℤ) ≤ 10^500).not_gt hv
  have hz : (v:ℝ) ≠ 0 := by exact_mod_cast hv0
  let t := (u:ℝ)/v
  let C : ℝ := if r < -90 then 8000 else 160
  have hc : 100 ≤ C := by unfold C;split <;> norm_num
  have hsize : (1:ℝ) ≤ |(v:ℝ)| := by
    have hh : (1:ℤ) ≤ |v| := by have := abs_pos.mpr hv0;omega
    exact_mod_cast hh
  have hp := one_le_pow₀ hsize (n:=3)
  change C*|r-t| * |(v:ℝ)|^3 ≤ 1 at hbad
  have hnear : |r-t| ≤ 1/100 := by
    have h₁ := mul_le_mul_of_nonneg_right hc (abs_nonneg (r-t))
    have h₂ := mul_le_mul_of_nonneg_left hp
      (show 0 ≤ C*|r-t| from mul_nonneg (by linarith) (abs_nonneg _))
    linarith only [h₁,h₂,hbad]
  let f := u^3+96*u^2*v+12*u*v^2-127*v^3
  have he : (f:ℝ) = (t^2+t*r+r^2+96*(t+r)+12)*(t-r)*(v:ℝ)^3 := by
    unfold f t
    push_cast
    field_simp
    linear_combination (v:ℝ)^3*hr
  have hdist : 0 < |t-r| := abs_pos.mpr (by
    intro heq
    have he0 : (f:ℝ)=0 := by rw [he,heq];ring
    exact nonsplit u v hv0 (by exact_mod_cast he0))
  have hf : |(f:ℝ)| < 2 := by
    rw [he,abs_mul,abs_mul,abs_pow]
    have hs : |t^2+t*r+r^2+96*(t+r)+12| < 2*C := upper_slope r t hr hnear
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right hs hdist) (by positivity : 0 < |(v:ℝ)|^3))
    rw [abs_sub_comm t r]
    linarith only [hbad]
  have hi : |f| < 2 := by exact_mod_cast hf
  have hn : f ≠ 0 := nonsplit u v hv0
  have hlo := abs_lt.mp hi
  rcases (by omega : f=1 ∨ f= -1) with h₁|h₁
  · exact TwoLogs.Cubic.no_point u v hv h₁
  exact TwoLogs.Cubic.no_point (-u) (-v) (by rwa [abs_neg])
    (by unfold f at h₁;linear_combination -h₁)

end Child1

theorem OMA.solution : OMA.R_arxiv_1801_04770_R2_H2_R1_H2_R2.H2 :=
  OMA.R_arxiv_1801_04770_R2_H2_R1_H2_R2_H2_R1.main Child0.result Child1.result
