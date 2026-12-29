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
