import OMAReductions.R_arxiv_1801_04770_R2_H1_R3
import Mathlib

/-!
# Single-point exclusion at 8, 10 and 12 on odd twists up to 300

The point ideal has order exactly 2e. We reduce its inverse and
certify a principal power of each candidate, then test the remaining
representatives at both signs of the even power.
-/

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383779
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/384038
namespace OMA.SmallEvenOrder
open OMA.R_arxiv_1801_04770_R2_H1_R3

section Gauss

open Zsqrtd

abbrev Quad (d : ℕ) := Zsqrtd (-(2*(d:ℤ)))

def lattice (d c : ℕ) (b : ℤ) : Ideal (Quad d) :=
  Ideal.span {(c:Quad d),⟨b,1⟩}

def conjugate {d : ℕ} (J : Ideal (Quad d)) : Ideal (Quad d) :=
  Ideal.map (starRingEnd (Quad d)) J

def represents {d : ℕ} (I : Ideal (Quad d)) (c : ℕ) (b : ℤ) : Prop :=
  (∃ w : Quad d, w ≠ 0 ∧ I * lattice d c b = Ideal.span {w}) ∧
  lattice d c b * conjugate (lattice d c b) = Ideal.span {(c:Quad d)}

variable {d : ℕ}

lemma conj_mul (I J : Ideal (Quad d)) :
    conjugate (I*J) = conjugate I * conjugate J := Ideal.map_mul _ _ _

lemma conj_pow (I : Ideal (Quad d)) (m : ℕ) :
    conjugate (I^m) = conjugate I ^ m := by
  unfold conjugate
  rw [Ideal.map_pow]

lemma conj_one (x : Quad d) :
    conjugate (Ideal.span {x}) = Ideal.span {star x} := by
  unfold conjugate
  rw [Ideal.map_span,Set.image_singleton,starRingEnd_apply]

lemma conj_pair (c : ℕ) (x : Quad d) :
    conjugate (Ideal.span {(c:Quad d),x}) = Ideal.span {(c:Quad d),star x} := by
  unfold conjugate
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,map_natCast,starRingEnd_apply]

lemma conj_lattice (d c : ℕ) (b : ℤ) :
    conjugate (lattice d c b) = lattice d c (-b) := by
  unfold lattice
  rw [conj_pair,show star (⟨b,1⟩ : Quad d) = -(⟨-b,1⟩ : Quad d) by
    ext <;> simp,Ideal.span_pair_neg]

lemma nonzero_scalar {a : ℕ} (ha : 0 < a) : (a:Quad d) ≠ 0 := by
  intro h
  have hh := congrArg Zsqrtd.re h
  simp at hh
  omega

lemma nonzero_second (d : ℕ) (b : ℤ) : (⟨b,1⟩ : Quad d) ≠ 0 := by
  intro h
  have hh := congrArg Zsqrtd.im h
  norm_num at hh

lemma norm_pair {c k : ℕ} {b : ℤ} (hn : b^2+2*(d:ℤ)=(c:ℤ)*k) :
    (⟨b,1⟩ : Quad d) * ⟨-b,1⟩ = -((k:Quad d)*c) := by
  ext <;> simp
  linarith

lemma lattice_shift (d c : ℕ) (b t : ℤ) :
    lattice d c (b+c*t) = lattice d c b := by
  unfold lattice
  have h : (⟨b+(c:ℤ)*t,1⟩ : Quad d) = ⟨b,1⟩ + (c:Quad d)*(t:ℤ) := by
    ext <;> simp
  rw [h,Ideal.span_pair_add_left_mul]

lemma lattice_step {c k : ℕ} {b : ℤ} (hn : b^2+2*(d:ℤ)=(c:ℤ)*k) :
    Ideal.span {(⟨b,1⟩ : Quad d)} * lattice d k (-b) =
      Ideal.span {(k:Quad d)} * lattice d c b := by
  unfold lattice
  rw [Ideal.span_insert,Ideal.span_insert,Ideal.mul_sup,Ideal.mul_sup]
  simp only [Ideal.span_singleton_mul_span_singleton,norm_pair hn,Ideal.span_singleton_neg]
  rw [mul_comm (⟨b,1⟩ : Quad d) (k:Quad d),sup_comm]

lemma shift_rep {I : Ideal (Quad d)} {c : ℕ} {b : ℤ}
    (hi : represents I c b) (t : ℤ) : represents I c (b+c*t) := by
  unfold represents
  rw [lattice_shift]
  exact hi

lemma swap_rep [IsDomain (Quad d)] {I : Ideal (Quad d)} {c k : ℕ} {b : ℤ}
    (hi : represents I c b) (hk : 0 < k) (hn : b^2+2*(d:ℤ)=(c:ℤ)*k) :
    represents I k (-b) := by
  obtain ⟨⟨w,hw,hI⟩,hN⟩ := hi
  let q : Quad d := ⟨b,1⟩
  have hq : q ≠ 0 := nonzero_second d b
  have h₁ : Ideal.span {q} * lattice d k (-b) =
      Ideal.span {(k:Quad d)} * lattice d c b := lattice_step hn
  have h₂ : Ideal.span {star q} * conjugate (lattice d k (-b)) =
      Ideal.span {(k:Quad d)} * conjugate (lattice d c b) := by
    have h := congrArg conjugate h₁
    rwa [conj_mul,conj_mul,conj_one,conj_one,star_natCast] at h
  have hh : Ideal.span {q} * (I*lattice d k (-b)) = Ideal.span {(k:Quad d)*w} := by
    rw [mul_left_comm _ I,h₁,mul_left_comm I,hI,Ideal.span_singleton_mul_span_singleton]
  have hnz : (k:Quad d)*w ≠ 0 := mul_ne_zero (nonzero_scalar hk) hw
  obtain ⟨u,hu⟩ := principal_cancel hnz hh ⟨q,rfl⟩
  have hu' : u ≠ 0 := by
    rw [hu,Ideal.span_singleton_mul_span_singleton] at hh
    intro e
    rw [e,mul_zero,Ideal.span_singleton_eq_bot.mpr rfl] at hh
    exact hnz (Ideal.span_singleton_eq_bot.mp hh.symm)
  refine ⟨⟨u,hu',hu⟩,?_⟩
  have hz : q*star q ≠ 0 := mul_ne_zero hq (star_ne_zero.mpr hq)
  apply (Ideal.span_singleton_mul_right_inj hz).mp
  rw [← Ideal.span_singleton_mul_span_singleton,mul_mul_mul_comm,h₁,h₂,mul_mul_mul_comm,hN]
  have hqq : q*star q = (k:Quad d)*c := by
    rw [← Zsqrtd.norm_eq_mul_conj]
    have H : q.norm=(k:ℤ)*c := by dsimp [q,Zsqrtd.norm_def];linarith
    rw [H];push_cast;rfl
  rw [Ideal.span_singleton_mul_span_singleton q (star q),hqq,
      ← Ideal.span_singleton_mul_span_singleton]
  ac_rfl

lemma reduce_small [IsDomain (Quad d)] {I : Ideal (Quad d)} (hd : 0 < d) (hu : d ≤ 300)
    {a : ℕ} {b : ℤ} (ha : 0 < a) (h : represents I a b)
    (hn : (a:ℤ) ∣ b^2+2*(d:ℤ)) :
    ∃ (c : ℕ) (r : ℤ), 0 < c ∧ c ≤ 28 ∧ 2*r.natAbs ≤ c ∧
      (c:ℤ)^2 ≤ r^2+2*(d:ℤ) ∧ (c:ℤ) ∣ r^2+2*(d:ℤ) ∧ represents I c r := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    let r := b.bmod a
    have hr : r = b+(a:ℤ)*(-(b.bdiv a)) := by
      unfold r
      rw [Int.bmod_eq_self_sub_mul_bdiv]
      ring
    have hh : represents I a r := by rw [hr];exact shift_rep h _
    have h0 : 2*r.natAbs ≤ a := by
      have h1 := Int.le_bmod (x:=b) ha
      have h2 := Int.bmod_lt (x:=b) ha
      unfold r
      omega
    have hx : (a:ℤ) ∣ r^2 + 2*(d:ℤ) := by
      obtain ⟨q,hq⟩ := hn
      refine ⟨q-2*b*(b.bdiv a)+a*(b.bdiv a)^2,?_⟩
      rw [hr]
      linear_combination hq
    by_cases hl : (a:ℤ)^2 ≤ r^2+2*(d:ℤ)
    · have hk : (2*r)^2 ≤ (a:ℤ)^2 := by
        have h₁ : 0 ≤ (a:ℤ)-2*r := by omega
        have h₂ : 0 ≤ (a:ℤ)+2*r := by omega
        nlinarith only [mul_nonneg h₁ h₂]
      have hb : a ≤ 28 := by
        by_contra! hlarge
        have hg : (29:ℤ) ≤ a := by omega
        have hD : (d:ℤ) ≤ 300 := by omega
        nlinarith only [hl,hk,hD,hg]
      exact ⟨a,r,ha,hb,h0,hl,hx,hh⟩
    obtain ⟨q,hq⟩ := hx
    have hm : (0:ℤ) < a := by omega
    have hqpos : 0 < q := by
      by_contra! hq'
      have hD : (0:ℤ) < d := by omega
      nlinarith only [hq,sq_nonneg r,hD,mul_nonpos_of_nonneg_of_nonpos hm.le hq']
    have hqsmall : q < (a:ℤ) := by
      apply (mul_lt_mul_iff_right₀ hm).mp
      rw [← hq,← sq]
      exact lt_of_not_ge hl
    let k := q.toNat
    have hk : (k:ℤ) = q := by unfold k;omega
    have hstep : r^2+2*(d:ℤ)=(a:ℤ)*k := by rw [hk,hq]
    refine ih k (by omega) (by omega) (swap_rep hh (by omega : 0 < k) hstep) ?_
    exact ⟨a,by rw [neg_sq,hstep,mul_comm]⟩

lemma initial_rep {a u e : ℕ} (ha : Odd a) (he : 0 < e) (hs : d*u^2+2=a^e) :
    represents (Ideal.span {(a:Quad d),⟨2,(u:ℤ)⟩}) a ((d:ℤ)*u) ∧
      (a:ℤ) ∣ ((d:ℤ)*u)^2+2*(d:ℤ) := by
  let α : Quad d := ⟨2,u⟩
  let I : Ideal (Quad d) := Ideal.span {(a:Quad d),α}
  let r : Quad d := ⟨(d:ℤ)*u,1⟩
  have h : (d:ℤ)*u^2+2=(a:ℤ)^e := by exact_mod_cast hs
  have hco : IsCoprime (a:Quad d) 2 := by
    have hh := (ha.coprime_two_right.isCoprime).map (Int.castRingHom (Quad d))
    simpa using hh
  have ht : α + star α = 4 := by ext <;> norm_num [α]
  have hn : α * star α = 2*(a:Quad d)^e := by
    have hh : α.norm=2*(a:ℤ)^e := by dsimp [α,Zsqrtd.norm_def];linarith
    rw [← Zsqrtd.norm_eq_mul_conj,hh]
    push_cast
    rfl
  have hp : (a:Quad d) ∣ (a:Quad d)^e := dvd_pow_self _ he.ne'
  have hprod : I * conjugate I = Ideal.span {(a:Quad d)} := by
    change I * conjugate (Ideal.span {(a:Quad d),α}) = _
    rw [conj_pair]
    refine le_antisymm ?_ ?_
    · rw [Ideal.mul_le]
      intro x hx y hy
      obtain ⟨i,j,rfl⟩ := Ideal.mem_span_pair.mp hx
      obtain ⟨l,m,rfl⟩ := Ideal.mem_span_pair.mp hy
      apply Ideal.mem_span_singleton.mpr
      obtain ⟨v,hv⟩ := hp
      refine ⟨i*l*a+i*m*star α+j*l*α+2*j*m*v,?_⟩
      rw [hv] at hn
      linear_combination (j*m)*hn
    let J : Ideal (Quad d) := Ideal.span {(a:Quad d),star α}
    apply (Ideal.span_singleton_le_iff_mem (I*J)).mpr
    have hm : α*a ∈ I*J := Ideal.mul_mem_mul (mem_second _ _) (mem_first _ _)
    have hu : star α*a ∈ I*J := by
      rw [mul_comm (star α) (a:Quad d)]
      exact Ideal.mul_mem_mul (mem_first _ _) (mem_second _ _)
    have hf := (I*J).add_mem hm hu
    rw [← add_mul,ht] at hf
    have h4 : IsCoprime (a:Quad d) 4 := by
      convert (show IsCoprime (a:Quad d) ((2:Quad d)^2) from hco.pow_right) using 1
      norm_num
    exact combine h4 (Ideal.mul_mem_mul (mem_first _ _) (mem_first _ _)) hf
  have heq : lattice d a ((d:ℤ)*u) = conjugate I := by
    change Ideal.span {(a:Quad d),r} = conjugate (Ideal.span {(a:Quad d),α})
    rw [conj_pair]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro x (rfl|rfl)
      · exact mem_first _ _
      let J : Ideal (Quad d) := Ideal.span {(a:Quad d),star α}
      have hu : 2*r ∈ J := by
        rw [show 2*r=(⟨0,1⟩ : Quad d)*star α by ext <;> simp [r,α];ring]
        exact J.mul_mem_left _ (mem_second _ _)
      exact combine hco (J.mul_mem_right r (mem_first _ _)) hu
    · rintro x (rfl|rfl)
      · exact mem_first _ _
      let J : Ideal (Quad d) := Ideal.span {(a:Quad d),r}
      have hp' : (a:Quad d)^e ∈ J :=
        (Ideal.span_singleton_le_iff_mem J).mpr (mem_first _ _) (Ideal.mem_span_singleton.mpr hp)
      have hi : star α = (a:Quad d)^e - (u:Quad d)*r := by
        rw [show (a:Quad d)^e=(((a:ℤ)^e:ℤ):Quad d) by push_cast;rfl]
        ext
        · rw [re_sub,re_intCast]
          simp [α,r]
          linarith
        · rw [im_sub,im_intCast]
          simp [α,r]
      rw [hi]
      exact J.sub_mem hp' (J.mul_mem_left _ (mem_second _ _))
  constructor
  · unfold represents
    rw [heq]
    have heq' : conjugate (conjugate I) = I := by
      change conjugate (conjugate (Ideal.span {(a:Quad d),α})) = _
      rw [conj_pair,conj_pair,star_star]
    rw [heq',mul_comm (conjugate I) I]
    exact ⟨⟨_,nonzero_scalar ha.pos,hprod⟩,hprod⟩
  · have hh : (a:ℤ) ∣ (a:ℤ)^e := dvd_pow_self _ he.ne'
    rw [show ((d:ℤ)*u)^2+2*(d:ℤ)=(d:ℤ)*(a:ℤ)^e by rw [← h];ring]
    exact dvd_mul_of_dvd_right hh _

end Gauss

-- Credit: @kent234535
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/mo-69512.lean#L1265-L1301 (via LTS Wiki)
private lemma ideal_span_pair_pow_le {R : Type*} [CommRing R] (a b : R) (n : ℕ)
    (I : Ideal R) (h : ∀ i j : ℕ, i + j = n → a ^ i * b ^ j ∈ I) :
    Ideal.span ({a, b} : Set R) ^ n ≤ I := by
  induction n generalizing I with
  | zero =>
    rw [pow_zero]
    have h1 := h 0 0 rfl
    simp only [pow_zero, mul_one] at h1
    rw [Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
    exact h1
  | succ m ih =>
    rw [pow_succ, Ideal.mul_le]
    intro x hx y hy
    have hxa : x * a ∈ I := by
      have hle : Ideal.span ({a, b} : Set R) ^ m ≤ Submodule.colon I {a} := by
        apply ih
        intro i j hij
        rw [Submodule.mem_colon_singleton]
        have := h (i + 1) j (by omega)
        rw [pow_succ] at this
        simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using this
      simpa [smul_eq_mul, mul_comm] using Submodule.mem_colon_singleton.mp (hle hx)
    have hxb : x * b ∈ I := by
      have hle : Ideal.span ({a, b} : Set R) ^ m ≤ Submodule.colon I {b} := by
        apply ih
        intro i j hij
        rw [Submodule.mem_colon_singleton]
        have := h i (j + 1) (by omega)
        rw [pow_succ] at this
        simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using this
      simpa [smul_eq_mul, mul_comm] using Submodule.mem_colon_singleton.mp (hle hx)
    have hcolon : Ideal.span ({a, b} : Set R) ≤ Submodule.colon I {x} := by
      rw [Ideal.span_le]
      rintro z (rfl | rfl)
      · rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]; exact hxa
      · rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]; exact hxb
    simpa [smul_eq_mul, mul_comm] using Submodule.mem_colon_singleton.mp (hcolon hy)
section Certificate
open Zsqrtd

variable {d : ℕ}

lemma norm_sandwich [IsDomain (Quad d)] {J : Ideal (Quad d)} {x : Quad d}
    {n : Quad d} (hn : n ≠ 0) (hN : (x.norm : Quad d) = n)
    (hp : J * conjugate J = Ideal.span {n})
    (hc : Ideal.span {star x} * J ≤ Ideal.span {n}) :
    J = Ideal.span {x} := by
  have he : star x * x = n := by rw [mul_comm,← Zsqrtd.norm_eq_mul_conj,hN]
  have hz : star x ≠ 0 := fun h => hn (by rw [← he,h,zero_mul])
  have hle : J ≤ Ideal.span {x} := by
    apply (Ideal.span_singleton_mul_right_mono hz).mp
    rw [Ideal.span_singleton_mul_span_singleton,he]
    exact hc
  have hbar : conjugate J ≤ Ideal.span {star x} := by
    rw [← conj_one]
    exact Ideal.map_mono hle
  refine le_antisymm hle ((Ideal.span_singleton_mul_right_mono hz).mp ?_)
  rw [Ideal.span_singleton_mul_span_singleton,he,← hp,mul_comm J (conjugate J)]
  exact Ideal.mul_mono_left hbar

def chain (d c : ℕ) (b : ℤ) : ℕ → ℤ → ℤ → Bool
  | 0,_,_ => true
  | m+1,x,y =>
    let U := x*b - 2*(d:ℤ)*y
    let V := x + y*b
    (U % (c:ℤ) == 0) && (V % (c:ℤ) == 0) &&
      chain d c b m (U/(c:ℤ)) (V/(c:ℤ))

lemma chain_div {c n : ℕ} {b x y : ℤ} (h : chain d c b n x y = true)
    (j : ℕ) (hj : j ≤ n) :
    (c:Quad d)^j ∣ ⟨x,y⟩ * (⟨b,1⟩ : Quad d)^j := by
  induction n generalizing j x y with
  | zero =>
    have : j=0 := by omega
    simp [this]
  | succ n ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [chain,Bool.and_eq_true,beq_iff_eq] at h
      let U := x*b - 2*(d:ℤ)*y
      let V := x + y*b
      have hx : (c:ℤ) ∣ U := Int.dvd_of_emod_eq_zero h.1.1
      have hy : (c:ℤ) ∣ V := Int.dvd_of_emod_eq_zero h.1.2
      have he : (⟨x,y⟩ : Quad d) * ⟨b,1⟩ =
          (c:Quad d) * ⟨U/(c:ℤ),V/(c:ℤ)⟩ := by
        ext
        · simp only [re_mul,re_natCast,im_natCast,mul_zero,zero_mul,add_zero,Int.mul_ediv_cancel' hx]
          unfold U
          ring
        · simp only [im_mul,re_natCast,im_natCast,zero_mul,add_zero,Int.mul_ediv_cancel' hy]
          unfold V
          ring
      rw [pow_succ',pow_succ' (⟨b,1⟩ : Quad d),← mul_assoc,he,mul_assoc]
      exact mul_dvd_mul_left _ (ih h.2 j (by omega))

lemma chain_bound {c n : ℕ} {b x y : ℤ} (h : chain d c b n x (-y) = true) :
    Ideal.span {star (⟨x,y⟩ : Quad d)} * (lattice d c b)^n ≤
      Ideal.span {(c:Quad d)^n} := by
  let V : Ideal (Quad d) := Ideal.span {(c:Quad d)^n}
  let w := star (⟨x,y⟩ : Quad d)
  have hh : lattice d c b ^ n ≤ Submodule.colon V {w} := by
    unfold lattice
    apply ideal_span_pair_pow_le
    intro i j hij
    rw [Submodule.mem_colon_singleton,smul_eq_mul,mul_comm _ w,mul_left_comm]
    apply Ideal.mem_span_singleton.mpr
    rw [← hij,pow_add]
    exact mul_dvd_mul_left _ (chain_div h j (by omega))
  rw [Ideal.span_singleton_mul_le_iff]
  intro z hz
  simpa [w,smul_eq_mul,mul_comm] using Submodule.mem_colon_singleton.mp (hh hz)

lemma verify_power [IsDomain (Quad d)] {I : Ideal (Quad d)} {c n : ℕ} {b x y : ℤ}
    (hc : 0 < c) (hi : represents I c b)
    (hN : x*x + 2*(d:ℤ)*y*y = (c:ℤ)^n) (h : chain d c b n x (-y) = true) :
    ∃ w : Quad d, w ≠ 0 ∧ I^n = Ideal.span {w} := by
  let J := lattice d c b
  let z : Quad d := ⟨x,y⟩
  have hz : (z.norm:Quad d) = (c:Quad d)^n := by
    have h₁ : z.norm=(c:ℤ)^n := by dsimp [z,Zsqrtd.norm_def];linarith
    rw [h₁];push_cast;rfl
  have hJ : J ^ n = Ideal.span {z} := by
    apply norm_sandwich (pow_ne_zero n (nonzero_scalar hc)) hz _ (chain_bound h)
    rw [conj_pow,← mul_pow,show J * conjugate J = _ from hi.2,Ideal.span_singleton_pow]
  obtain ⟨η,hη,he⟩ := hi.1
  have hp : J^n * I^n = Ideal.span {η^n} := by
    rw [← mul_pow,mul_comm J I,show I*J = _ from he,Ideal.span_singleton_pow]
  obtain ⟨w,hw⟩ := principal_cancel (pow_ne_zero n hη) hp ⟨z,hJ⟩
  refine ⟨w,?_,hw⟩
  intro h0
  rw [hw,h0,Ideal.span_singleton_eq_bot.mpr rfl,Ideal.mul_bot] at hp
  exact (pow_ne_zero n hη) (Ideal.span_singleton_eq_bot.mp hp.symm)

end Certificate

section Ratio
open Zsqrtd
variable {d : ℕ}

def ram (d : ℕ) : Ideal (Quad d) := Ideal.span {(2:Quad d),⟨0,1⟩}
def lat (d c : ℕ) (b : ℤ) : Ideal (Quad d) := Ideal.span {(c:Quad d),⟨b,1⟩}

lemma ram_sq {d : ℕ} (ho : Odd d) : (ram d)^2 = Ideal.span {2} := by
  let z : Quad d := ⟨0,1⟩
  have hn : z*star z=2*(d:Quad d) := by ext <;> simp [z]
  have h : IsCoprime (d:Quad d) 2 := by
    have hv := (ho.coprime_two_right.isCoprime).map (Int.castRingHom (Quad d))
    simpa using hv
  have hn' : z*z= -(2*(d:Quad d)) := by
    rw [← hn]
    have hz : star z= -z := by ext <;> simp [z]
    rw [hz,mul_neg,neg_neg]
  have hc : IsCoprime (-(d:Quad d)) 2 := h.neg_left
  change (Ideal.span {(2:Quad d),z})^2 = _
  rw [sq]
  refine le_antisymm ?_ ?_
  · rw [Ideal.mul_le]
    intro x hx y hy
    obtain ⟨r,s,rfl⟩ := Ideal.mem_span_pair.mp hx
    obtain ⟨t,u,rfl⟩ := Ideal.mem_span_pair.mp hy
    apply Ideal.mem_span_singleton.mpr
    exact ⟨2*r*t+r*u*z+s*t*z-s*u*d,by linear_combination (s*u)*hn'⟩
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    have hh : (-(d:Quad d))*2 = z*z := by rw [hn'];ring
    apply combine hc
    · rw [hh]
      exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))

def evenChain (d c : ℕ) (b : ℤ) : ℕ → ℤ → ℤ → Bool
  | 0,x,_ => x%2 == 0
  | m+1,x,y =>
    let U := x*(b:ℤ) - 2*(d:ℤ)*y
    let V := x+y*(b:ℤ)
    (x%2 == 0) && (U%(c:ℤ) == 0) && (V%(c:ℤ) == 0) &&
      evenChain d c b m (U/(c:ℤ)) (V/(c:ℤ))

lemma even_chain {c n : ℕ} {b : ℤ} {x y : ℤ} (h : evenChain d c b n x y = true)
    (j : ℕ) (hj : j ≤ n) :
    ∃ w : Quad d, (2:ℤ) ∣ w.re ∧
      ⟨x,y⟩ * (⟨(b:ℤ),1⟩ : Quad d)^j = (c:Quad d)^j*w := by
  induction j generalizing x y n with
  | zero =>
    refine ⟨⟨x,y⟩,?_,by simp⟩
    apply Int.dvd_of_emod_eq_zero
    cases n with
    | zero => exact beq_iff_eq.mp h
    | succ n =>
      simp only [evenChain,Bool.and_eq_true,beq_iff_eq] at h
      exact h.1.1.1
  | succ j ih =>
    cases n with
    | zero => omega
    | succ m =>
      simp only [evenChain,Bool.and_eq_true,beq_iff_eq] at h
      let U := x*(b:ℤ) - 2*(d:ℤ)*y
      let V := x + y*(b:ℤ)
      have hx : (c:ℤ) ∣ U := Int.dvd_of_emod_eq_zero h.1.1.2
      have hy : (c:ℤ) ∣ V := Int.dvd_of_emod_eq_zero h.1.2
      have he : (⟨x,y⟩ : Quad d) * ⟨(b:ℤ),1⟩ = (c:Quad d) * ⟨U/(c:ℤ),V/(c:ℤ)⟩ := by
        ext
        · simp only [re_mul,re_natCast,im_natCast,mul_zero,zero_mul,add_zero,Int.mul_ediv_cancel' hx]
          unfold U
          ring
        · simp only [im_mul,re_natCast,im_natCast,zero_mul,add_zero,Int.mul_ediv_cancel' hy]
          unfold V
          ring
      obtain ⟨w,hw,h'⟩ := ih h.2 (by omega)
      refine ⟨w,hw,?_⟩
      rw [pow_succ',pow_succ',← mul_assoc,he,mul_assoc,mul_assoc (c:Quad d) ((c:Quad d)^j) w]
      exact congrArg ((c:Quad d)*·) h'

lemma even_member {w : Quad d} (h : (2:ℤ) ∣ w.re) (a : Quad d)
    (ha : a ∈ ram d) : (2:Quad d) ∣ w*a := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨r,s,rfl⟩ := Ideal.mem_span_pair.mp ha
  have he : w*(⟨0,1⟩ : Quad d) = (2:Quad d)*⟨-(d:ℤ)*w.im,k⟩ := by
    ext <;> simp [hk]
    ring
  refine ⟨w*r+s*⟨-(d:ℤ)*w.im,k⟩,?_⟩
  linear_combination s*he

lemma chain_contains {c p : ℕ} {b : ℤ} {x y : ℤ} (hc : evenChain d c b p x (-y) = true) :
    Ideal.span {star (⟨x,y⟩ : Quad d)} * (ram d * lat d c b^p) ≤
      Ideal.span {(2:Quad d)*(c:Quad d)^p} := by
  let V : Ideal (Quad d) := Ideal.span {(2:Quad d)*(c:Quad d)^p}
  let v := star (⟨x,y⟩ : Quad d)
  rw [← mul_assoc,Ideal.mul_le]
  intro u hu z hz
  obtain ⟨a,ha,rfl⟩ := Ideal.mem_span_singleton_mul.mp hu
  have h : lat d c b^p ≤ Submodule.colon V {v*a} := by
    unfold lat
    apply ideal_span_pair_pow_le
    intro i j hij
    rw [Submodule.mem_colon_singleton,smul_eq_mul]
    obtain ⟨w,he,hw⟩ := even_chain hc j (by omega)
    obtain ⟨s,hs⟩ := even_member he a ha
    apply Ideal.mem_span_singleton.mpr
    refine ⟨s,?_⟩
    change ((c:Quad d)^i * (⟨(b:ℤ),1⟩ : Quad d)^j) *
      ((⟨x,-y⟩ : Quad d)*a) = 2*(c:Quad d)^p*s
    rw [← hij,pow_add]
    calc
      _ = (c:Quad d)^i * ((⟨x,-y⟩ : Quad d)*(⟨(b:ℤ),1⟩ : Quad d)^j)*a := by ring
      _ = _ := by rw [hw];linear_combination (c:Quad d)^i*(c:Quad d)^j*hs
  simpa only [smul_eq_mul,mul_comm z (v*a)] using Submodule.mem_colon_singleton.mp (h hz)

lemma norm_generator [IsDomain (Quad d)] (hd : 0 < d)
    {M : Ideal (Quad d)} {n : ℕ} (hn : 0 < n) {δ : Quad d}
    (hN : M * conjugate M = Ideal.span {(n:Quad d)}) (h : M = Ideal.span {δ}) :
    δ.norm=(n:ℤ) := by
  rw [h,conj_one,Ideal.span_singleton_mul_span_singleton,← norm_eq_mul_conj] at hN
  have H := Zsqrtd.norm_eq_of_associated (by omega : -(2*(d:ℤ)) ≤ 0)
    (Ideal.span_singleton_eq_span_singleton.mp hN)
  rw [norm_intCast,norm_natCast] at H
  have he : δ.norm^2=(n:ℤ)^2 := by rw [sq,sq,H]
  have hx := Zsqrtd.norm_nonneg (by omega : -(2*(d:ℤ)) ≤ 0) δ
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with ht|ht <;> omega

lemma short_ratio [IsDomain (Quad d)] (hd : 0 < d)
    {M : Ideal (Quad d)} {n r : ℕ} (hn : 0 < n)
    (hN : M * conjugate M = Ideal.span {(n:Quad d)}) (hm : ∃ δ, M = Ideal.span {δ})
    {β : Quad d} (hβ : β.norm = (n:ℤ)*r)
    (hC : Ideal.span {star β} * M ≤ Ideal.span {(n:Quad d)})
    (hr : r < 2*d) :
    (Nat.sqrt r)^2 = r := by
  obtain ⟨δ,hδ⟩ := hm
  have he := norm_generator hd hn hN hδ
  rw [hδ,Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_le_iff_mem,
    Ideal.mem_span_singleton] at hC
  obtain ⟨w,hw⟩ := hC
  have h := congrArg Zsqrtd.norm hw
  rw [norm_mul,norm_mul,norm_conj,he,hβ,norm_natCast] at h
  have hw' : w.norm=(r:ℤ) := by
    apply mul_left_cancel₀ (show (n:ℤ)*n ≠ 0 by positivity)
    linear_combination -h
  rw [norm_def] at hw'
  have hi : w.im=0 := by
    by_contra hne
    have h1 : 1 ≤ w.im^2 := by have := sq_pos_of_ne_zero hne;omega
    have hl : (r:ℤ) < 2*(d:ℤ) := by omega
    nlinarith only [hl,hw',sq_nonneg w.re,mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg d)]
  have hs : r=w.re.natAbs^2 := by
    apply Int.ofNat_injective
    change (r:ℤ) = ((w.re.natAbs^2:ℕ):ℤ)
    rw [Nat.cast_pow,Int.natCast_natAbs,sq_abs]
    rw [hi] at hw'
    linarith
  rw [hs,Nat.sqrt_eq']

end Ratio

section Finite

abbrev Record := ℕ × ℕ × ℕ × ℤ × ℤ

def gate (d c b n : ℕ) : Bool := decide (
    (16 ∣ n → (d,c,b) ∈ [(127,3,1),(127,5,1),(127,6,2),(127,10,4),(223,3,1),(223,5,2),(223,6,2),(223,9,2),(223,10,2),(223,11,4),(223,13,3),(223,15,7),(223,17,8),(223,18,2),(223,21,4),(223,21,10)]) ∧
    (20 ∣ n → d=103 ∨ (d,c,b) ∈ [(199,3,1),(199,6,2),(199,11,3),(199,21,8)]) ∧
    (24 ∣ n → d=271))

def correct (d : ℕ) (r : Record) : Bool :=
  let (c,b,n,x,y) := r
  (x*x + 2*(d:ℤ)*y*y == (c:ℤ)^n) &&
    chain d c (b:ℤ) n x (-y) && chain d c (-(b:ℤ)) n x y && gate d c b n

def covers (d : ℕ) (t : List Record) : Bool :=
  t.all (correct d) &&
    (List.range 29).all fun c =>
      (List.range (c/2+1)).all fun b =>
        !(decide (0 < c ∧ c^2 ≤ b^2+2*d ∧ c ∣ b^2+2*d)) ||
          t.any fun r => (r.1 == c && r.2.1 == b)

def covered (d : ℕ) : Prop := ∃ t : List Record, covers d t = true

lemma read_table {d c : ℕ} {b : ℤ} (ht : covered d) (hc : 0 < c) (hu : c ≤ 28)
    (hb : 2*b.natAbs ≤ c) (hn : (c:ℤ)^2 ≤ b^2+2*(d:ℤ))
    (hm : (c:ℤ) ∣ b^2+2*(d:ℤ)) :
    ∃ (n : ℕ) (x y : ℤ), x*x + 2*(d:ℤ)*y*y = (c:ℤ)^n ∧
      chain d c b n x (-y) = true ∧ gate d c b.natAbs n = true := by
  obtain ⟨t,ht⟩ := ht
  unfold covers at ht
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range] at ht
  obtain ⟨hv,hw⟩ := ht
  have hi := hw c (by omega)
  have hj := hi b.natAbs (by omega)
  have hz : ((b.natAbs:ℕ):ℤ)^2 = b^2 := by rw [Int.natCast_natAbs,sq_abs]
  have hn' : c^2 ≤ b.natAbs^2+2*d := by
    have h : (c:ℤ)^2 ≤ (b.natAbs:ℤ)^2+2*(d:ℤ) := by rw [hz]; exact hn
    exact_mod_cast h
  have hm' : c ∣ b.natAbs^2+2*d := by
    have h : (c:ℤ) ∣ (b.natAbs:ℤ)^2+2*(d:ℤ) := by rw [hz]; exact hm
    exact_mod_cast h
  simp only [hc,hn',hm',and_self,decide_true,Bool.not_true,Bool.false_or] at hj
  rw [List.any_eq_true] at hj
  obtain ⟨⟨c',b',n,x,y⟩,hr,he⟩ := hj
  simp only [Bool.and_eq_true,beq_iff_eq] at he
  obtain ⟨rfl,rfl⟩ := he
  have hr' := hv _ hr
  simp only [correct,Bool.and_eq_true,beq_iff_eq] at hr'
  obtain ⟨⟨⟨hx,h₁⟩,h₂⟩,hg⟩ := hr'
  rcases le_or_gt 0 b with h|h
  · exact ⟨n,x,y,hx,by simpa only [Int.natCast_natAbs,abs_of_nonneg h] using h₁,hg⟩
  · refine ⟨n,x,-y,?_,?_,hg⟩
    · rw [show 2*(d:ℤ)*(-y)*(-y)=2*(d:ℤ)*y*y by ring,hx]
    · simpa only [Int.natCast_natAbs,abs_of_neg h,neg_neg] using h₂

end Finite

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_7 : covered 7 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,4,-5,-2)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_15 : covered 15 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,0,2,5,0)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_23 : covered 23 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,2,4,21,-2)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_31 : covered 31 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,8,-19,-10),
    (6,2,8,-304,160),
    (7,1,4,13,6)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_39 : covered 39 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (6,0,2,6,0)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_47 : covered 47 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,1,8,-531,34),
    (7,2,4,45,-2),
    (10,4,8,8496,544)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_55 : covered 55 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,6,-17,-2),
    (5,0,2,5,0),
    (6,2,6,136,-16),
    (7,3,6,-233,-24),
    (9,4,3,-17,-2),
    (10,0,2,10,0)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_71 : covered 71 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (11,1,4,21,10)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_79 : covered 79 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,8,-77,-2),
    (6,2,8,1232,-32),
    (9,2,4,77,-2)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_87 : covered 87 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,1,6,67,-8),
    (6,0,2,6,0),
    (7,1,3,13,-1),
    (10,4,6,-536,-64),
    (14,6,6,40,-208)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_95 : covered 95 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,0,2,5,0),
    (10,0,2,10,0)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_103 : covered 103 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,20,485,-4114),
    (5,2,20,-6443051,511302),
    (6,2,20,496640,4212736),
    (7,2,5,11,9),
    (9,1,10,485,-4114),
    (10,2,20,-6597684224,523573248),
    (11,5,4,85,6),
    (14,2,10,-530080,6336),
    (15,7,5,-857,-11)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_111 : covered 111 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (6,0,2,6,0),
    (7,3,3,11,-1),
    (11,3,6,1037,56),
    (13,5,6,1429,-112),
    (14,4,6,808,-176)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_119 : covered 119 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (7,0,2,7,0),
    (11,2,4,117,-2),
    (13,3,4,-69,-10),
    (14,0,2,14,0)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_127 : covered 127 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,16,5885,182),
    (5,1,16,-219229,20286),
    (6,2,16,1506560,-46592),
    (9,4,8,5885,182),
    (10,4,16,-56122624,-5193216),
    (15,1,4,29,14),
    (15,4,8,38179,2086)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_143 : covered 143 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,2,6,73,-6),
    (7,1,6,57,-20),
    (10,2,6,584,-48),
    (11,0,2,11,0),
    (13,0,2,13,0),
    (14,6,3,40,2)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_151 : covered 151 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,12,-427,-34),
    (6,2,12,-27328,2176),
    (9,2,6,-427,34),
    (13,6,4,133,-6),
    (17,2,3,9,-4)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_159 : covered 159 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (6,0,2,6,0),
    (7,2,3,5,-1),
    (11,1,6,-1319,-10),
    (14,2,6,2344,80),
    (19,9,6,6709,-80)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_167 : covered 167 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,1,12,-741,854),
    (7,3,3,3,1),
    (10,4,12,47424,54656),
    (13,2,4,165,-2),
    (14,4,6,2600,48)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_183 : covered 183 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,2,6,-119,-2),
    (6,0,2,6,0),
    (10,2,6,-952,-16),
    (15,3,3,9,3),
    (17,5,6,4237,130)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_191 : covered 191 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (11,5,8,-14259,-170),
    (17,3,4,-93,-14),
    (19,6,8,71757,5566)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_199 : covered 199 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,20,-39547,2198),
    (6,2,20,-40496128,-2250752),
    (7,1,5,115,3),
    (9,4,10,-39547,2198),
    (11,3,20,-14896038517,-1064335062),
    (14,6,10,308576,-22080),
    (18,4,5,-1256,28),
    (19,1,4,37,18),
    (21,8,20,-15457613642357,314157603482)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_215 : covered 215 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,0,2,5,0),
    (7,2,6,87,-16),
    (10,0,2,10,0),
    (13,5,6,2017,42),
    (14,2,3,32,2),
    (19,8,6,1569,322)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_223 : covered 223 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,32,42906845,164186),
    (5,2,32,-21397601821,7153851702),
    (6,2,32,2811942993920,-10760093696),
    (7,3,8,1955,66),
    (9,2,16,42906845,-164186),
    (10,2,32,-1402313232941056,468834825142272),
    (11,4,32,-41343647070312515,949487142025374),
    (13,3,32,358587913629959555,26541868607586894),
    (14,4,8,31280,-1056),
    (15,2,4,221,-2),
    (15,7,16,-2001295421,75809902),
    (17,8,16,-6856379965,60846894),
    (18,2,16,10984152320,-42031616),
    (21,4,32,1051838421514440215875,45912832026337202014),
    (21,10,32,1193886706037358274435,-37319410025903015186)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_231 : covered 231 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (6,0,2,6,0),
    (7,0,2,7,0),
    (11,0,2,11,0),
    (14,0,2,14,0),
    (21,0,2,21,0)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_239 : covered 239 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (13,4,8,-28083,-238),
    (17,7,4,-189,-10),
    (19,4,8,7821,5950)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_247 : covered 247 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,14,-1537,-70),
    (5,1,14,36743,-3102),
    (6,2,14,-196736,8960),
    (9,1,7,-1537,-70),
    (10,4,14,-4703104,-397056),
    (11,1,14,8291779,-793440),
    (13,0,2,13,0),
    (15,1,14,-163741151,2195764),
    (15,4,14,-50793169,7339784),
    (17,4,7,11637,746),
    (18,8,14,7453568,27543040),
    (19,0,2,19,0),
    (22,10,14,1061347712,101560320),
    (23,9,7,34509,2117)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_255 : covered 255 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,0,2,5,0),
    (6,0,2,6,0),
    (7,1,4,19,-2),
    (10,0,2,10,0),
    (13,6,4,-101,-6),
    (14,6,4,-76,-8),
    (15,0,2,15,0),
    (17,0,2,17,0),
    (21,6,4,-171,-18)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_263 : covered 263 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,2,12,10149,-518),
    (10,2,12,649536,-33152),
    (17,1,3,-53,-2),
    (19,5,4,-165,-14),
    (23,7,6,-7433,420)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_271 : covered 271 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,24,-504883,-7126),
    (6,2,24,-2068000768,29188096),
    (7,2,6,199,12),
    (9,4,12,-504883,-7126),
    (13,2,24,17259426914003,672211958334),
    (14,2,3,24,-2),
    (17,6,4,253,-6),
    (18,4,12,-32312512,-456064),
    (19,3,8,129779,-510),
    (21,2,24,-6914033270101037,-107850024995494),
    (21,5,8,-37843,8194)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_287 : covered 287 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,1,8,-51,-26),
    (7,0,2,7,0),
    (10,4,8,-816,416),
    (11,3,8,-13485,-238),
    (14,0,2,14,0),
    (17,2,4,285,-2),
    (22,8,8,-215760,3808),
    (23,1,4,45,22)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_295 : covered 295 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,10,-7,-10),
    (5,0,2,5,0),
    (6,2,10,-224,320),
    (9,2,5,-7,10),
    (10,0,2,10,0),
    (11,2,10,126949,4080),
    (15,5,5,625,-25),
    (18,2,10,1886432,4480),
    (22,2,10,4062368,130560),
    (23,10,10,4316407,196560)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma small_indices : ∀ n : Fin 301, 1 < n.val → n.val % 8 = 7 →
    ¬9 ∣ n.val → ¬25 ∣ n.val → ¬49 ∣ n.val → ¬121 ∣ n.val →
    ¬169 ∣ n.val → ¬289 ∣ n.val → n.val ∈ [7,15,23,31,39,47,55,71,79,87,95,103,111,119,127,143,151,159,167,183,191,199,215,223,231,239,247,255,263,271,287,295] := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma all_small {d : ℕ} (hd : 1 < d) (hu : d ≤ 300) (ho : d % 8 = 7)
    (hs : Squarefree d) : covered d := by
  have ns (a : ℕ) (ha : 1 < a) : ¬ a*a ∣ d := by
    intro h
    have := Nat.isUnit_iff.mp (hs a h)
    omega
  have ht : d ∈ [7,15,23,31,39,47,55,71,79,87,95,103,111,119,127,143,151,159,167,183,191,199,215,223,231,239,247,255,263,271,287,295] := small_indices ⟨d,by omega⟩ hd ho
    (ns 3 (by decide)) (ns 5 (by decide)) (ns 7 (by decide)) (ns 11 (by decide))
    (ns 13 (by decide)) (ns 17 (by decide))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact table_7
  · exact table_15
  · exact table_23
  · exact table_31
  · exact table_39
  · exact table_47
  · exact table_55
  · exact table_71
  · exact table_79
  · exact table_87
  · exact table_95
  · exact table_103
  · exact table_111
  · exact table_119
  · exact table_127
  · exact table_143
  · exact table_151
  · exact table_159
  · exact table_167
  · exact table_183
  · exact table_191
  · exact table_199
  · exact table_215
  · exact table_223
  · exact table_231
  · exact table_239
  · exact table_247
  · exact table_255
  · exact table_263
  · exact table_271
  · exact table_287
  · exact table_295

section Residues
open Zsqrtd

/-- Evaluate the two coordinates using any nonnegative representative
of the radicand. Both coordinates are reduced only at the end. -/
def natPair (k x y : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | p+1 =>
    let w := natPair k x y p
    (w.1*x+k*w.2*y,w.1*y+w.2*x)

lemma natPair_mod {d q k x y : ℕ} (η : Quad d)
    (hk : (k:ℤ) ≡ -(2*(d:ℤ)) [ZMOD (q:ℤ)])
    (hx : (x:ℤ) ≡ η.re [ZMOD (q:ℤ)]) (hy : (y:ℤ) ≡ η.im [ZMOD (q:ℤ)]) (p : ℕ) :
    ((natPair k x y p).1:ℤ) ≡ (η^p).re [ZMOD (q:ℤ)] ∧
    ((natPair k x y p).2:ℤ) ≡ (η^p).im [ZMOD (q:ℤ)] := by
  induction p with
  | zero => simp [natPair]
  | succ p ih =>
    simp only [natPair,pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul,Nat.cast_add,Nat.cast_mul]
    exact ⟨(ih.1.mul hx).add ((hk.mul ih.2).mul hy),
      (ih.1.mul hy).add (ih.2.mul hx)⟩

def res (q : ℕ) (x : ℤ) : ℕ := (x%(q:ℤ)).toNat

lemma residue {q : ℕ} (hq : 0 < q) (x : ℤ) :
    ((res q x:ℕ):ℤ) ≡ x [ZMOD (q:ℤ)] ∧ res q x < q := by
  have hpos : 0 < (q:ℤ) := by omega
  have hx := Int.emod_nonneg x hpos.ne'
  have hu := Int.emod_lt_of_pos x hpos
  unfold res
  rw [Int.toNat_of_nonneg hx]
  exact ⟨Int.mod_modEq _ _,by omega⟩

def avoid (d p q : ℕ) (A B L : ℤ) : Bool :=
  let K := res q (-(2*(d:ℤ)))
  let X := res q A
  let Y := res q (-(2*(d:ℤ))*(-B))
  let W := res q L
  (List.range q).all fun i => (List.range q).all fun j =>
    let z := natPair K i j p
    (X*z.1+Y*z.2)%q != W

lemma avoid_sound {d p q : ℕ} {A B L : ℤ} (hq : 0 < q) (h : avoid d p q A B L = true)
    (r s : ℤ) :
    (star (⟨A,B⟩ : Quad d) * (⟨r,s⟩ : Quad d)^p).re ≠ L := by
  let η : Quad d := ⟨r,s⟩
  let δ : Quad d := ⟨A,B⟩
  let K := res q (-(2*(d:ℤ)))
  let X := res q A
  let Y := res q (-(2*(d:ℤ))*(-B))
  let W := res q L
  let z := natPair K (res q r) (res q s) p
  obtain ⟨hr,hr'⟩ := residue hq r
  obtain ⟨hs,hs'⟩ := residue hq s
  have hp := natPair_mod η (residue hq (-(2*(d:ℤ)))).1 hr hs p
  have hc : (((X*z.1+Y*z.2:ℕ):ℤ)) ≡ (star δ * η^p).re [ZMOD (q:ℤ)] := by
    rw [Zsqrtd.re_mul,Zsqrtd.star_mk,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
    exact ((residue hq A).1.mul hp.1).add ((residue hq (-(2*(d:ℤ))*(-B))).1.mul hp.2)
  unfold avoid at h
  simp only [List.all_eq_true,List.mem_range,bne_iff_ne] at h
  intro he
  apply h (res q r) hr' (res q s) hs'
  change (X*z.1+Y*z.2)%q = W
  apply Int.natCast_inj.mp
  rw [Int.natCast_mod]
  have hW : (W:ℤ)=L%(q:ℤ) := by
    unfold W res
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (q:ℤ) ≠ 0))]
  rw [hW,← show (star δ * η^p).re=L from he]
  exact hc

end Residues

def blocks (d e c : ℕ) (b : ℤ) : Prop :=
  ∃ (C : ℕ) (B x y : ℤ) (n q l : ℕ),
    0 < C ∧ ((C=c ∧ B=b) ∨ (B= -b ∧ b^2+2*(d:ℤ)=(c:ℤ)*C)) ∧
    x*x+2*(d:ℤ)*y*y=(2*(C:ℤ)^e)*n ∧ evenChain d C B e x (-y)=true ∧
    ((n < 2*d ∧ (Nat.sqrt n)^2≠n) ∨
      (n=1 ∧ 0<q ∧ 0<l ∧ avoid d e q x y (2*(C:ℤ)^e)=true ∧
        avoid d e l x y (-(2*(C:ℤ)^e))=true))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_127_3_1_pos : blocks 127 8 3 (1) := by
  refine ⟨3,(1),-26,(7),1,16,16,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_127_3_1_neg : blocks 127 8 3 (-(1)) := by
  refine ⟨3,(-(1)),-26,(-(7)),1,16,16,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_127_5_1_pos : blocks 127 8 5 (1) := by
  refine ⟨51,(-1),132434,(-600257),1,25,16,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_127_5_1_neg : blocks 127 8 5 (-(1)) := by
  refine ⟨51,(-(-1)),132434,(-(-600257)),1,25,16,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_127_6_2_pos : blocks 127 8 6 (2) := by
  refine ⟨43,(-2),3364854,(-217847),1,16,16,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_127_6_2_neg : blocks 127 8 6 (-(2)) := by
  refine ⟨43,(-(-2)),3364854,(-(-217847)),1,16,16,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_127_10_4_pos : blocks 127 8 10 (4) := by
  refine ⟨27,(-4),476606,(36463),1,16,25,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_127_10_4_neg : blocks 127 8 10 (-(4)) := by
  refine ⟨27,(-(-4)),476606,(-(36463)),1,16,25,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_199_3_1_pos : blocks 199 10 3 (1) := by
  refine ⟨3,(1),-314,(7),1,16,31,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_199_3_1_neg : blocks 199 10 3 (-(1)) := by
  refine ⟨3,(-(1)),-314,(-(7)),1,16,31,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_199_6_2_pos : blocks 199 10 6 (2) := by
  refine ⟨67,(-2),-291279390,(-94587599),1,31,16,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_199_6_2_neg : blocks 199 10 6 (-(2)) := by
  refine ⟨67,(-(-2)),-291279390,(-(-94587599)),1,31,16,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_199_11_3_pos : blocks 199 10 11 (3) := by
  refine ⟨11,(3),105078,(-10129),1,16,25,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_199_11_3_neg : blocks 199 10 11 (-(3)) := by
  refine ⟨11,(-(3)),105078,(-(-10129)),1,16,25,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_199_21_8_pos : blocks 199 10 21 (8) := by
  refine ⟨21,(8),-1105562,(-284161),1,16,25,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_199_21_8_neg : blocks 199 10 21 (-(8)) := by
  refine ⟨21,(-(8)),-1105562,(-(-284161)),1,16,25,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_223_3_1_pos : blocks 223 8 3 (1) := by
  refine ⟨3,(1),-12,(-21),15,0,0,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_223_3_1_neg : blocks 223 8 3 (-(1)) := by
  refine ⟨3,(-(1)),-12,(-(-21)),15,0,0,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_223_5_2_pos : blocks 223 8 5 (2) := by
  refine ⟨5,(2),-1348,(-149),15,0,0,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_223_5_2_neg : blocks 223 8 5 (-(2)) := by
  refine ⟨5,(-(2)),-1348,(-(-149)),15,0,0,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_223_6_2_pos : blocks 223 8 6 (2) := by
  refine ⟨6,(2),-192,(336),15,0,0,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_223_6_2_neg : blocks 223 8 6 (-(2)) := by
  refine ⟨6,(-(2)),-192,(-(336)),15,0,0,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_223_9_2_pos : blocks 223 8 9 (2) := by
  refine ⟨9,(2),-374,(-439),1,16,16,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_223_9_2_neg : blocks 223 8 9 (-(2)) := by
  refine ⟨9,(-(2)),-374,(-(-439)),1,16,16,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_223_10_2_pos : blocks 223 8 10 (2) := by
  refine ⟨10,(2),-21568,(-2384),15,0,0,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_223_10_2_neg : blocks 223 8 10 (-(2)) := by
  refine ⟨10,(-(2)),-21568,(-(-2384)),15,0,0,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_223_11_4_pos : blocks 223 8 11 (4) := by
  refine ⟨11,(4),-60304,(-2503),15,0,0,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_223_11_4_neg : blocks 223 8 11 (-(4)) := by
  refine ⟨11,(-(4)),-60304,(-(-2503)),15,0,0,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_223_13_3_pos : blocks 223 8 13 (3) := by
  refine ⟨13,(3),130664,(-4073),15,0,0,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_223_13_3_neg : blocks 223 8 13 (-(3)) := by
  refine ⟨13,(-(3)),130664,(-(-4073)),15,0,0,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_223_15_7_pos : blocks 223 8 15 (7) := by
  refine ⟨33,(-7),1332766,(48209),1,16,25,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_223_15_7_neg : blocks 223 8 15 (-(7)) := by
  refine ⟨33,(-(-7)),1332766,(-(48209)),1,16,25,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_223_17_8_pos : blocks 223 8 17 (8) := by
  refine ⟨17,(8),-10926,(-5569),1,25,16,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_223_17_8_neg : blocks 223 8 17 (-(8)) := by
  refine ⟨17,(-(8)),-10926,(-(-5569)),1,25,16,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_223_18_2_pos : blocks 223 8 18 (2) := by
  refine ⟨25,(-2),-362202,(19751),1,16,16,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_223_18_2_neg : blocks 223 8 18 (-(2)) := by
  refine ⟨25,(-(-2)),-362202,(-(19751)),1,16,16,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_223_21_4_pos : blocks 223 8 21 (4) := by
  refine ⟨21,(4),-641616,(-40263),15,0,0,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_223_21_4_neg : blocks 223 8 21 (-(4)) := by
  refine ⟨21,(-(4)),-641616,(-(-40263)),15,0,0,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_223_21_10_pos : blocks 223 8 21 (10) := by
  refine ⟨21,(10),-594696,(41847),15,0,0,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma block_223_21_10_neg : blocks 223 8 21 (-(10)) := by
  refine ⟨21,(-(10)),-594696,(-(41847)),15,0,0,?_⟩
  decide +kernel

set_option maxHeartbeats 2000000 in
lemma blocks_8 {d c : ℕ} {b : ℤ} (h : (d,c,b.natAbs) ∈ [(127,3,1),(127,5,1),(127,6,2),(127,10,4),(223,3,1),(223,5,2),(223,6,2),(223,9,2),(223,10,2),(223,11,4),(223,13,3),(223,15,7),(223,17,8),(223,18,2),(223,21,4),(223,21,10)]) :
    blocks d 8 c b := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩
  · rcases (show b=1 ∨ b= -1 by omega) with rfl|rfl
    · exact block_127_3_1_pos
    · exact block_127_3_1_neg
  · rcases (show b=1 ∨ b= -1 by omega) with rfl|rfl
    · exact block_127_5_1_pos
    · exact block_127_5_1_neg
  · rcases (show b=2 ∨ b= -2 by omega) with rfl|rfl
    · exact block_127_6_2_pos
    · exact block_127_6_2_neg
  · rcases (show b=4 ∨ b= -4 by omega) with rfl|rfl
    · exact block_127_10_4_pos
    · exact block_127_10_4_neg
  · rcases (show b=1 ∨ b= -1 by omega) with rfl|rfl
    · exact block_223_3_1_pos
    · exact block_223_3_1_neg
  · rcases (show b=2 ∨ b= -2 by omega) with rfl|rfl
    · exact block_223_5_2_pos
    · exact block_223_5_2_neg
  · rcases (show b=2 ∨ b= -2 by omega) with rfl|rfl
    · exact block_223_6_2_pos
    · exact block_223_6_2_neg
  · rcases (show b=2 ∨ b= -2 by omega) with rfl|rfl
    · exact block_223_9_2_pos
    · exact block_223_9_2_neg
  · rcases (show b=2 ∨ b= -2 by omega) with rfl|rfl
    · exact block_223_10_2_pos
    · exact block_223_10_2_neg
  · rcases (show b=4 ∨ b= -4 by omega) with rfl|rfl
    · exact block_223_11_4_pos
    · exact block_223_11_4_neg
  · rcases (show b=3 ∨ b= -3 by omega) with rfl|rfl
    · exact block_223_13_3_pos
    · exact block_223_13_3_neg
  · rcases (show b=7 ∨ b= -7 by omega) with rfl|rfl
    · exact block_223_15_7_pos
    · exact block_223_15_7_neg
  · rcases (show b=8 ∨ b= -8 by omega) with rfl|rfl
    · exact block_223_17_8_pos
    · exact block_223_17_8_neg
  · rcases (show b=2 ∨ b= -2 by omega) with rfl|rfl
    · exact block_223_18_2_pos
    · exact block_223_18_2_neg
  · rcases (show b=4 ∨ b= -4 by omega) with rfl|rfl
    · exact block_223_21_4_pos
    · exact block_223_21_4_neg
  · rcases (show b=10 ∨ b= -10 by omega) with rfl|rfl
    · exact block_223_21_10_pos
    · exact block_223_21_10_neg

set_option maxHeartbeats 2000000 in
lemma blocks_10 {d c : ℕ} {b : ℤ} (h : (d,c,b.natAbs) ∈ [(199,3,1),(199,6,2),(199,11,3),(199,21,8)]) :
    blocks d 10 c b := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩
  · rcases (show b=1 ∨ b= -1 by omega) with rfl|rfl
    · exact block_199_3_1_pos
    · exact block_199_3_1_neg
  · rcases (show b=2 ∨ b= -2 by omega) with rfl|rfl
    · exact block_199_6_2_pos
    · exact block_199_6_2_neg
  · rcases (show b=3 ∨ b= -3 by omega) with rfl|rfl
    · exact block_199_11_3_pos
    · exact block_199_11_3_neg
  · rcases (show b=8 ∨ b= -8 by omega) with rfl|rfl
    · exact block_199_21_8_pos
    · exact block_199_21_8_neg


section Signed
open Zsqrtd

variable {d e c u : ℕ} {b : ℤ}

lemma ram_fixed (d : ℕ) : conjugate (ram d) = ram d := by
  unfold ram conjugate
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,map_ofNat,
    starRingEnd_apply,show star (⟨0,1⟩ : Quad d) = -(⟨0,1⟩ : Quad d) by
      ext <;> simp,Ideal.span_pair_neg]

lemma signed_trace [IsDomain (Quad d)] (hd : 0 < d)
    {δ w : Quad d}
    (hh : Ideal.span {(⟨2,(u:ℤ)⟩ : Quad d)} * Ideal.span {δ} = Ideal.span {2*w^e}) :
    (star δ * w^e).re=δ.norm ∨ (star δ * w^e).re= -δ.norm := by
  let α : Quad d := ⟨2,u⟩
  have hreal (t : Quad d) (h : 2*t=α*δ) : (star δ*t).re=δ.norm := by
    have h₁ : (2:Quad d)*(star δ*t)=α*(δ.norm:Quad d) := by
      rw [norm_eq_mul_conj,← mul_assoc α δ (star δ),← h]
      ring
    have h₂ := congrArg Zsqrtd.re h₁
    rw [re_mul,re_mul α,im_intCast,re_intCast,re_ofNat,im_ofNat,
      show α.re=2 from rfl] at h₂
    norm_num only [Nat.cast_ofNat,mul_zero,zero_mul,add_zero] at h₂
    linarith only [h₂]
  rw [Ideal.span_singleton_mul_span_singleton] at hh
  obtain ⟨v,hv⟩ := Ideal.span_singleton_eq_span_singleton.mp hh.symm
  rcases sign_unit (by omega : -(2*(d:ℤ)) ≤ -2) v with hv'|hv'
  · rw [hv',mul_one] at hv
    exact .inl (hreal _ hv)
  · rw [hv',mul_neg_one] at hv
    have h := hreal (-(w^e)) (by rw [mul_neg];exact hv)
    rw [mul_neg,re_neg] at h
    exact .inr (by omega)

set_option maxHeartbeats 800000 in
lemma eliminate [IsDomain (Quad d)] {I : Ideal (Quad d)}
    (hd : d%8=7) (hi : represents I c b)
    (hp : ram d * I^e = Ideal.span {⟨2,(u:ℤ)⟩})
    (ht : blocks d e c b) : False := by
  obtain ⟨C,B,x,y,n,q,l,hC,heq,hN,hcert,hrest⟩ := ht
  have h : represents I C B := by
    rcases heq with ⟨rfl,rfl⟩|⟨rfl,h⟩
    · exact hi
    exact swap_rep hi hC h
  obtain ⟨w,hw,hw'⟩ := h.1
  let α : Quad d := ⟨2,u⟩
  let J := lat d C B
  let M := ram d * J^e
  let N : ℕ := 2*C^e
  let δ : Quad d := ⟨x,y⟩
  have hP := ram_sq (Nat.odd_iff.mpr (by omega : d%2=1))
  have hM : Ideal.span {α} * M = Ideal.span {2*w^e} := by
    unfold M
    rw [← show ram d * I^e = Ideal.span {α} from hp,mul_mul_mul_comm,
      ← sq,← mul_pow,hP,show I*J = Ideal.span {w} from hw',Ideal.span_singleton_pow,
      Ideal.span_singleton_mul_span_singleton]
  have hpos : 0<N := by unfold N;positivity
  have hcast : (N:Quad d) = 2*(C:Quad d)^e := by unfold N;push_cast;rfl
  have hnorm : M * conjugate M = Ideal.span {(N:Quad d)} := by
    unfold M
    rw [conj_mul,ram_fixed,conj_pow,mul_mul_mul_comm,← sq,hP,← mul_pow,
      show J * conjugate J = Ideal.span {(C:Quad d)} from h.2,
      Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton,hcast]
  have hδ : δ.norm=(N:ℤ)*n := by
    unfold N
    push_cast
    dsimp only [δ,Zsqrtd.norm_def]
    linarith only [hN]
  have hbound : Ideal.span {star δ} * M ≤ Ideal.span {(N:Quad d)} := by
    rw [hcast]
    exact chain_contains hcert
  rcases hrest with hbad|⟨rfl,hq,hl,hq',hl'⟩
  · have hne : (2:Quad d)*w^e ≠ 0 := mul_ne_zero (by simp) (pow_ne_zero _ hw)
    have hgen := principal_cancel hne hM ⟨α,rfl⟩
    exact hbad.2 (short_ratio (by omega) hpos hnorm hgen hδ hbound hbad.1)
  rw [Nat.cast_one,mul_one] at hδ
  have hcast' : (δ.norm:Quad d)=(N:Quad d) := by rw [hδ,Int.cast_natCast]
  have hm := norm_sandwich (nonzero_scalar hpos) hcast' hnorm hbound
  rw [hm] at hM
  have hr : δ.norm=2*(C:ℤ)^e := by rw [hδ];unfold N;push_cast;rfl
  rcases signed_trace (by omega) (u:=u) hM with h|h
  · rw [hr] at h
    exact avoid_sound hq hq' w.re w.im h
  · rw [hr] at h
    exact avoid_sound hl hl' w.re w.im h

end Signed

lemma reject103 (a u : ℕ) (h : 103*u^2+2=a^10) : False := by
  have hh : (103:ZMod 31)*(u:ZMod 31)^2+2=(a:ZMod 31)^10 := by
    simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
      congrArg (fun x : ℕ => (x:ZMod 31)) h
  have ht : ∀ x y : ZMod 31, 103*y^2+2 ≠ x^10 := by decide +kernel
  exact ht a u hh

lemma reject271 (a u : ℕ) (h : 271*u^2+2=a^12) : False := by
  have hh : (a:ZMod 271)^12 = 2 := by
    have hz : (271 : ZMod 271) = 0 := by decide +kernel
    simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,hz,zero_mul,
      zero_add] using congrArg (fun x : ℕ => (x:ZMod 271)) h.symm
  have ht : ∀ x : ZMod 271, x^12 ≠ 2 := by decide +kernel
  exact ht a hh

set_option maxHeartbeats 1500000 in
theorem even_small : OMA.R_arxiv_1801_04770_R2_H1_R3.H1 := by
  intro d e a u hsf hd h300 he ha ho hs
  have : IsDomain (Quad d) := neg_domain (by omega)
  have h0 : 0 < d := by omega
  obtain ⟨h1,g,hg,hk⟩ := full_order hd ha ho he hs
  obtain ⟨hI,hn⟩ := initial_rep ho (by omega : 0 < e) hs
  obtain ⟨c,r,hc,hu,hr,hk',hm,hJ⟩ := reduce_small h0 h300 ho.pos hI hn
  obtain ⟨n,x,y,hN,hc',ht⟩ := read_table (all_small h1 h300 hd hsf) hc hu hr hk' hm
  have hdiv : 2*e ∣ n := by
    rw [← hg]
    exact (hk n).mpr (verify_power hc hJ hN hc')
  have hb : blocks d e c r := by
    unfold gate at ht
    obtain ⟨h8,h10,h12⟩ := of_decide_eq_true ht
    rcases he with rfl|rfl|rfl
    · exact blocks_8 (h8 hdiv)
    · rcases h10 hdiv with h|h
      · rw [h] at hs
        exact (reject103 a u hs).elim
      exact blocks_10 h
    · rw [h12 hdiv] at hs
      exact (reject271 a u hs).elim
  let α : Quad d := ⟨2,u⟩
  let I : Ideal (Quad d) := Ideal.span {(a:Quad d),α}
  have hco : IsCoprime (a:Quad d) 2 := by
    have hh := (ho.coprime_two_right.isCoprime).map (Int.castRingHom (Quad d))
    simpa using hh
  have hα : α.norm = 2*(a:ℤ)^e := by
    have h : (d:ℤ)*u^2+2=(a:ℤ)^e := by exact_mod_cast hs
    dsimp only [α,Zsqrtd.norm_def]
    linarith only [h]
  have htr : α + star α = 4 := by ext <;> norm_num [α]
  have hnorm : α * star α = 2*(a:Quad d)^e := by
    rw [← Zsqrtd.norm_eq_mul_conj,hα]
    push_cast
    rfl
  have heq : Ideal.span {(2:Quad d),α} = ram d := by
    obtain ⟨v,hv⟩ := (even_residues he hs).1
    have hh : α = (⟨0,1⟩ : Quad d) + 2*⟨1,(v:ℤ)⟩ := by
      ext <;> norm_num [α,hv]
      ring
    rw [hh,Ideal.span_pair_add_left_mul]
    rfl
  have hp : ram d * I^e = Ideal.span {α} := by
    unfold I
    rw [← heq,odd_part hco htr hnorm e (by omega) le_rfl]
    exact strand hco.pow_left hnorm
  exact eliminate hd hJ (u:=u) hp hb

end OMA.SmallEvenOrder

theorem OMA.solution : OMA.R_arxiv_1801_04770_R2_H1_R3.H1 := by
  exact OMA.SmallEvenOrder.even_small
