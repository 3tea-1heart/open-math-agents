import OMAReductions.R_arxiv_1801_04770_R2_H3_R1_H1_R2_H2_R1
import Mathlib

/-!
# Short norm certificates for nine discriminants

For M=P J^p set N=2c^p. Given a nonzero w with conjugate(w) M in (N),
if M is principal then norm(w)/N must be a norm in the same order.
A nonsquare strictly below 2d is impossible. At ratio one w is itself
a generator, so residue tests are enough except at the listed septics.

The tables certify all 110 representatives inside the kernel.
-/

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/384038
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383779
namespace OMA.LocalPrime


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
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383779
section Certificate

abbrev Quad (d : ℕ) := Zsqrtd (-(2*(d:ℤ)))

def conjugate {d : ℕ} (J : Ideal (Quad d)) : Ideal (Quad d) :=
  Ideal.map (starRingEnd (Quad d)) J

open Zsqrtd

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

def ram (d : ℕ) : Ideal (Quad d) := Ideal.span {(2:Quad d),⟨0,1⟩}
def lat (d c b : ℕ) : Ideal (Quad d) := Ideal.span {(c:Quad d),⟨b,1⟩}

lemma ram_conj (d : ℕ) : conjugate (ram d) = ram d :=
  OMA.R_arxiv_1801_04770_R2_H3_R1_H1_R2_H2_R1.conjugate_ramified _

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
    apply OMA.R_arxiv_1801_04770_R2_H3_R1_H1_R2.combine hc
    · rw [hh]
      exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))

def evenChain (d c b : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0,x,_ => x%2 == 0
  | m+1,x,y =>
    let U := x*(b:ℤ) - 2*(d:ℤ)*y
    let V := x+y*(b:ℤ)
    (x%2 == 0) && (U%(c:ℤ) == 0) && (V%(c:ℤ) == 0) &&
      evenChain d c b m (U/(c:ℤ)) (V/(c:ℤ))

lemma even_chain {c b n : ℕ} {x y : ℤ} (h : evenChain d c b n x y = true)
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

lemma chain_contains {c b p : ℕ} {x y : ℤ} (hc : evenChain d c b p x (-y) = true) :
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

end Certificate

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

def evaluateResidue (d p q : ℕ) (A B : ℤ) (i j : ℕ) : ℕ :=
  let K := res q (-(2*(d:ℤ)))
  let X := res q A
  let Y := res q (-(2*(d:ℤ))*(-B))
  let z := natPair K i j p
  (X*z.1+Y*z.2)%q

def localParameters (q p : ℕ) : ℕ × ℕ :=
  if q=p*p then (p,p-1) else (q,(q-1)/p)

/-- Scale one unit coordinate to 1. At each prime-power modulus
the exponent p*m makes every unit 1. A full range of representatives
checks this fact directly along with both projective charts. -/
def avoid (d p q : ℕ) (A B : ℤ) : Bool :=
  let T := (localParameters q p).1
  let m := (localParameters q p).2
  let N := A*A - (-(2*(d:ℤ)))*B*B
  let a := (res q N)^m % q
  decide (0<T ∧ T ∣ q ∧ ¬ (T:ℤ) ∣ N ∧ 0 < p*m) &&
    (List.range q).all fun i =>
      ((i%T == 0) || (i^(p*m)%q == 1)) &&
      (evaluateResidue d p q A B i 1 ^ m % q != a) &&
      (evaluateResidue d p q A B 1 i ^ m % q != a)

lemma eval_congr {d p q i j : ℕ} {A B : ℤ} (hq : 1 < q) (η : Quad d)
    (hi : (i:ℤ) ≡ η.re [ZMOD (q:ℤ)]) (hj : (j:ℤ) ≡ η.im [ZMOD (q:ℤ)]) :
    ((evaluateResidue d p q A B i j:ℕ):ℤ) ≡
      (star (⟨A,B⟩ : Quad d) * η^p).re [ZMOD (q:ℤ)] := by
  have hq' : 0 < q := by omega
  have hp := natPair_mod η (residue hq' (-(2*(d:ℤ)))).1 hi hj p
  unfold evaluateResidue
  dsimp only
  rw [Int.natCast_mod]
  refine (Int.mod_modEq _ _).trans ?_
  rw [Zsqrtd.re_mul,Zsqrtd.star_mk,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  exact ((residue hq' A).1.mul hp.1).add ((residue hq' (-(2*(d:ℤ))*(-B))).1.mul hp.2)

lemma inverse_residue {q T l : ℕ} (hq : 1 < q) (hl : 0 < l)
    (hT : T ∣ q) (hu : ∀ i < q, i%T = 0 ∨ i^l%q=1)
    (x : ℤ) (hx : ¬(T:ℤ) ∣ x) :
    ∃ t : ℤ, t*x ≡ 1 [ZMOD (q:ℤ)] ∧ t^l ≡ 1 [ZMOD (q:ℤ)] := by
  obtain ⟨he,hr⟩ := residue (by omega : 0 < q) x
  rcases hu _ hr with h|h
  · have h₁ : T ∣ res q x := Nat.dvd_of_mod_eq_zero h
    have h₂ : ((res q x:ℕ):ℤ) ≡ 0 [ZMOD (T:ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast h₁)
    exact (hx (Int.modEq_zero_iff_dvd.mp ((he.symm.of_dvd
      (show (T:ℤ) ∣ q by exact_mod_cast hT)).trans h₂))).elim
  have hc : x^l ≡ 1 [ZMOD (q:ℤ)] := by
    refine (he.symm.pow l).trans ?_
    change ((res q x:ℤ)^l)%(q:ℤ) = 1%(q:ℤ)
    rw [← Nat.cast_pow,← Int.natCast_mod,h,Nat.cast_one]
    exact (Int.emod_eq_of_lt (by decide) (by omega)).symm
  refine ⟨x^(l-1),?_,?_⟩
  · rw [← pow_succ,show l-1+1=l by omega]
    exact hc
  · rw [← pow_mul,Nat.mul_comm,pow_mul]
    simpa only [one_pow] using hc.pow (l-1)

lemma scale_trace {d q p m : ℕ} {δ η : Quad d} {t : ℤ}
    (h : (star δ * η^p).re ≡ δ.norm [ZMOD (q:ℤ)])
    (ht : t^(p*m) ≡ 1 [ZMOD (q:ℤ)]) :
    (star δ * ((t:Quad d)*η)^p).re^m ≡ δ.norm^m [ZMOD (q:ℤ)] := by
  rw [mul_pow,mul_left_comm (star δ),← Int.cast_pow,Zsqrtd.re_mul,
    Zsqrtd.re_intCast,Zsqrtd.im_intCast,mul_zero,zero_mul,add_zero,mul_pow,← pow_mul]
  simpa only [one_mul] using ht.mul (h.pow m)

lemma avoid_sound {d p q : ℕ} {A B : ℤ} (hq : 1 < q) (h : avoid d p q A B = true)
    (r s : ℤ) :
    let δ : Quad d := ⟨A,B⟩
    (star δ * (⟨r,s⟩ : Quad d)^p).re % (q:ℤ) ≠ δ.norm % (q:ℤ) := by
  let T := (localParameters q p).1
  let m := (localParameters q p).2
  let η : Quad d := ⟨r,s⟩
  let δ : Quad d := ⟨A,B⟩
  let W := res q δ.norm
  have hq' : 0 < q := by omega
  simp only [avoid,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq,
    Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at h
  have hl : 0 < p*m := h.1.2.2.2
  have ht : T ∣ q := h.1.2.1
  have hn : ¬ (T:ℤ) ∣ δ.norm := h.1.2.2.1
  have hu : ∀ i < q, i%T = 0 ∨ i^(p*m)%q=1 := fun i hi => (h.2 i hi).1.1
  have hres : (W:ℤ) ≡ δ.norm [ZMOD (q:ℤ)] := (residue hq' _).1
  have hbad (z : Quad d) (i j : ℕ) (hi : (i:ℤ) ≡ z.re [ZMOD (q:ℤ)])
      (hj : (j:ℤ) ≡ z.im [ZMOD (q:ℤ)])
      (ht' : (star δ * z^p).re^m ≡ δ.norm^m [ZMOD (q:ℤ)]) :
      evaluateResidue d p q A B i j ^ m % q = W^m % q := by
    have he := ((eval_congr (A:=A) (B:=B) (p:=p) hq z hi hj).pow m).trans
      (ht'.trans (hres.symm.pow m))
    apply Int.natCast_inj.mp
    rw [Int.natCast_mod,Int.natCast_mod,Nat.cast_pow,Nat.cast_pow]
    exact he
  dsimp only
  intro he
  have hη : (star δ*η^p).re ≡ δ.norm [ZMOD (q:ℤ)] := he
  have hscl (t : ℤ) : ((t:Quad d)*η).re=t*r ∧ ((t:Quad d)*η).im=t*s := by
    simp [η]
  by_cases hr : (T:ℤ) ∣ r
  · have hs : ¬ (T:ℤ) ∣ s := by
      intro hs
      apply hn
      have hp : 0 < p := by
        by_contra! hle
        rw [show p=0 by omega,zero_mul] at hl
        omega
      have hφ : (T:ℤ) ∣ (star δ*η^p).re := by
        rw [show p=p-1+1 by omega,pow_succ,← mul_assoc,Zsqrtd.re_mul]
        exact dvd_add (dvd_mul_of_dvd_right hr _) (dvd_mul_of_dvd_right hs _)
      exact Int.modEq_zero_iff_dvd.mp ((hη.symm.of_dvd
        (show (T:ℤ) ∣ q by exact_mod_cast ht)).trans (Int.modEq_zero_iff_dvd.mpr hφ))
    obtain ⟨t,ht₁,ht₂⟩ := inverse_residue hq hl ht hu s hs
    obtain ⟨hz,hz'⟩ := residue hq' (t*r)
    apply (h.2 _ hz').1.2
    refine hbad ((t:Quad d)*η) (res q (t*r)) 1 ?_ ?_ (scale_trace hη ht₂)
    · rw [(hscl t).1];exact hz
    · rw [(hscl t).2,Nat.cast_one];exact ht₁.symm
  · obtain ⟨t,ht₁,ht₂⟩ := inverse_residue hq hl ht hu r hr
    obtain ⟨hz,hz'⟩ := residue hq' (t*s)
    apply (h.2 _ hz').2
    refine hbad ((t:Quad d)*η) 1 (res q (t*s)) ?_ ?_ (scale_trace hη ht₂)
    · rw [(hscl t).1,Nat.cast_one];exact ht₁.symm
    · rw [(hscl t).2];exact hz

end Residues

section Data

abbrev Input := ℕ × ℕ × ℕ × ℤ × ℤ × ℕ

def acceptedTable : List (ℕ × ℕ × ℕ × ℤ × ℤ) := [
        (67,3,1,32,5),
        (67,5,1,-242,-27),
        (139,14,4,14320,-144),
        (139,18,8,-30544,1024),
        (187,13,4,10290,-229),
        (187,18,2,34640,256),
        (187,19,5,39492,781),
        (227,5,1,-282,13),
        (227,13,1,-6878,415),
        (251,11,2,2412,-257),
        (251,19,7,42280,17),
        (253,13,1,8640,-317),
        (265,18,8,26512,992),
        (265,22,8,-18576,-2960)]

def good (d p : ℕ) (a : Input) : Bool :=
  let (c,b,n,x,y,q) := a
  (x*x+2*(d:ℤ)*y*y == (2*(c:ℤ)^p)*n) &&
    evenChain d c b p x (-y) &&
    (if n==1 then
       (if q==0 then decide (p=7 ∧ ((d,c,b,x,y)=(265,2,0,16,0) ∨
          (d,c,b,x,y) ∈ acceptedTable))
        else (decide (1<q ∧ q≤169) && avoid d p q x y))
     else decide (n<2*d ∧ (Nat.sqrt n)^2≠n))

def need (d c b : ℕ) : Bool :=
  decide ((0<c ∧ c≤28 ∧ 2*b≤c ∧ c^2≤b^2+2*d ∧ c ∣ b^2+2*d ∧
        ¬(d=229 ∧ c=13 ∧ b=6)) ∨ (d=229 ∧ c=38 ∧ b=6))

def covers (d p : ℕ) (L : List Input) : Bool :=
  L.all (good d p) && (List.range 39).all fun c =>
    (List.range 15).all fun b => !(need d c b) ||
      L.any fun r => (r.1==c && r.2.1==b)

def complete (d p : ℕ) : Prop := ∃ L : List Input, covers d p L = true

lemma entry {d p c b : ℕ} (ht : complete d p) (hs : need d c b = true) :
    ∃ (n : ℕ) (x y : ℤ) (q : ℕ), good d p (c,b,n,x,y,q) = true := by
  have hd := of_decide_eq_true (show decide ((0<c ∧ c≤28 ∧ 2*b≤c ∧ c^2≤b^2+2*d ∧
    c ∣ b^2+2*d ∧ ¬(d=229 ∧ c=13 ∧ b=6)) ∨ (d=229 ∧ c=38 ∧ b=6)) = true from hs)
  obtain ⟨L,hL⟩ := ht
  simp only [covers,List.all_eq_true,List.mem_range,Bool.and_eq_true] at hL
  have h := hL.2 c (by omega) b (by omega)
  simp only [hs,Bool.not_true,Bool.false_or,List.any_eq_true] at h
  obtain ⟨⟨u,v,n,x,y,q⟩,hv,h⟩ := h
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨n,x,y,q,hL.1 _ hv⟩

end Data

set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
lemma data_67 : complete 67 7 := by
  refine ⟨[
    (1,0,2,2,0,0),
    (2,0,1,16,0,43),
    (3,1,1,32,5,0),
    (5,1,1,-242,-27,0),
    (6,2,2,512,-80,0),
    (9,1,2,2326,-320,0),
    (10,4,2,3872,-432,0),
    (11,3,1,-5384,-273,49)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
lemma data_139 : complete 139 7 := by
  refine ⟨[
    (1,0,2,2,0,0),
    (2,0,1,16,0,43),
    (3,1,1,64,1,49),
    (6,2,2,1024,-16,0),
    (7,3,2,1790,18,0),
    (9,1,2,3818,128,0),
    (14,4,1,14320,-144,0),
    (18,8,1,-30544,1024,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
lemma data_187 : complete 187 7 := by
  refine ⟨[
    (1,0,2,2,0,0),
    (2,0,1,16,0,43),
    (3,1,17,272,-1,0),
    (5,1,17,1326,-49,0),
    (6,2,11,176,-128,0),
    (7,2,11,-2530,177,0),
    (9,2,2,-4330,-32,0),
    (10,4,11,8624,-624,0),
    (11,0,17,0,1331,0),
    (13,4,1,10290,-229,0),
    (14,2,17,-48144,-1840,0),
    (15,1,2,-20138,862,0),
    (15,4,2,-22294,-706,0),
    (17,0,11,0,4913,0),
    (18,2,1,34640,256,0),
    (19,5,1,39492,781,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
lemma data_227 : complete 227 7 := by
  refine ⟨[
    (1,0,2,2,0,0),
    (2,0,1,16,0,113),
    (5,1,1,-282,13,0),
    (7,1,2,-1774,18,0),
    (10,4,2,-4512,-208,0),
    (13,1,1,-6878,415,0),
    (14,6,1,14192,144,71),
    (23,11,2,114082,-1154,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
lemma data_229 : complete 229 13 := by
  refine ⟨[
    (1,0,2,2,0,0),
    (2,0,1,128,0,79),
    (3,1,2,-10,-118,0),
    (6,2,1,640,-7552,169),
    (7,2,1,388854,9641,157),
    (9,1,2,3188546,-1180,0),
    (11,2,2,-1551006,-544294,0),
    (38,6,1,-16441984384,956085120,169),
    (14,2,2,49773312,1234048,0),
    (17,1,2,-164823186,5214112,0),
    (18,8,1,-204066944,-75520,79),
    (19,6,2,-256906006,14938830,0),
    (21,2,1,262463372,-22894181,157),
    (21,5,1,-258574832,-22990591,79)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
lemma data_247 : complete 247 7 := by
  refine ⟨[
    (1,0,2,2,0,0),
    (2,0,1,16,0,29),
    (3,1,19,-266,-5,0),
    (5,1,13,1222,-33,0),
    (6,2,13,-1040,-112,0),
    (9,1,2,-3074,-140,0),
    (10,4,19,10032,-752,0),
    (11,1,13,12064,855,0),
    (13,0,19,0,2197,0),
    (15,1,1,2668,823,29),
    (15,4,1,14888,-493,29),
    (17,4,2,23274,1492,0),
    (18,8,1,-24592,1120,29),
    (19,0,13,0,6859,0),
    (22,10,19,259920,7424,0),
    (23,9,2,-69018,-4234,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
lemma data_251 : complete 251 7 := by
  refine ⟨[
    (1,0,2,2,0,0),
    (2,0,1,16,0,29),
    (7,3,2,-1810,-6,0),
    (11,2,1,2412,-257,0),
    (14,4,1,14480,-48,29),
    (17,5,2,-11638,1732,0),
    (19,7,1,42280,17,0),
    (22,2,2,38592,-4112,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
lemma data_253 : complete 253 7 := by
  refine ⟨[
    (1,0,2,2,0,0),
    (2,0,1,16,0,29),
    (3,1,2,82,-2,0),
    (5,2,11,-1254,-17,0),
    (6,2,1,656,16,49),
    (9,4,2,2350,-164,0),
    (10,2,22,20064,272,0),
    (11,0,22,29282,0,0),
    (13,1,1,8640,-317,0),
    (15,2,11,-42812,-1951,0),
    (15,7,11,60016,-557,0),
    (17,2,22,132814,906,0),
    (18,4,1,18800,-1312,29),
    (19,8,22,-102630,7544,0),
    (22,0,11,234256,0,0),
    (25,12,2,-129662,-3876,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
lemma data_265 : complete 265 7 := by
  refine ⟨[
    (1,0,2,2,0,0),
    (2,0,1,16,0,0),
    (3,1,1,62,-1,71),
    (5,0,10,1250,0,0),
    (6,2,2,992,16,0),
    (7,3,5,-2390,69,0),
    (9,1,2,3314,-124,0),
    (10,0,5,10000,0,0),
    (11,3,2,-2322,370,0),
    (13,4,5,-24820,-147,0),
    (14,4,10,38240,1104,0),
    (15,5,5,38750,625,0),
    (18,8,1,26512,992,0),
    (21,4,10,184750,1888,0),
    (21,10,10,-111610,6668,0),
    (22,8,1,-18576,-2960,0)],?_⟩
  decide +kernel

open OMA.R_arxiv_1801_04770_R2_H3_R1_H1_R2
open Zsqrtd

theorem local_table : OMA.R_arxiv_1801_04770_R2_H3_R1_H1_R2_H2_R1.H1 := by
  intro d p c b hd hc
  dsimp only
  intro hb hg
  have h₀ : 0 < d := by omega
  have hodd : Odd d := Nat.odd_iff.mpr (by omega)
  have hC : 0 < c := by omega
  have : IsDomain (Quad d) := neg_domain (by omega)
  have hcov : complete d p := by
    rcases hd with ⟨rfl,h|h|h|h|h|h|h|h⟩ | ⟨rfl,h⟩ <;> subst d
    · exact data_67
    · exact data_139
    · exact data_187
    · exact data_227
    · exact data_247
    · exact data_251
    · exact data_253
    · exact data_265
    · exact data_229
  have hh : need d c b = true := by unfold need;exact decide_eq_true hc
  obtain ⟨n,x,y,q,ha⟩ := entry hcov hh
  simp only [good,Bool.and_eq_true,beq_iff_eq] at ha
  obtain ⟨⟨hN,ht⟩,hrest⟩ := ha
  let M := ram d * (lat d c b)^p
  let N : ℕ := 2*c^p
  let β : Quad d := ⟨x,y⟩
  have hNp : 0 < N := by unfold N; positivity
  have hcast : (N:Quad d) = 2*(c:Quad d)^p := by unfold N;push_cast;rfl
  have hM : M * conjugate M = Ideal.span {(N:Quad d)} := by
    unfold M
    rw [conj_mul,ram_conj,conj_pow,mul_mul_mul_comm,← sq,ram_sq hodd,← mul_pow,
      show lat d c b * conjugate (lat d c b) = _ from hb,Ideal.span_singleton_pow,
      Ideal.span_singleton_mul_span_singleton,hcast]
  have hβ : β.norm=(N:ℤ)*n := by
    unfold N
    push_cast
    dsimp only [β,Zsqrtd.norm_def]
    linarith only [hN]
  have hcont : Ideal.span {star β} * M ≤ Ideal.span {(N:Quad d)} := by
    rw [hcast]
    exact chain_contains ht
  have h₁ : n=1 := by
    by_contra hne
    simp only [if_neg hne,decide_eq_true_eq] at hrest
    exact hrest.2 (short_ratio h₀ hNp hM hg hβ hcont hrest.1)
  subst n
  rw [Nat.cast_one,mul_one] at hβ
  have hzero : (N:Quad d) ≠ 0 := by
    intro h
    have hn := congrArg Zsqrtd.re h
    simp at hn
    omega
  have hn : (β.norm:Quad d)=(N:Quad d) := by rw [hβ,Int.cast_natCast]
  have hM' : M=Ideal.span {β} := norm_sandwich hzero hn hM hcont
  refine ⟨x,y,hM',?_⟩
  simp only [if_true] at hrest
  by_cases hq : q=0
  · simp only [if_pos hq,decide_eq_true_eq] at hrest
    exact .inr hrest
  · simp only [if_neg hq,Bool.and_eq_true,decide_eq_true_eq] at hrest
    exact .inl ⟨q,hrest.1.1,hrest.1.2,avoid_sound hrest.1.1 hrest.2⟩

end OMA.LocalPrime

theorem OMA.solution : OMA.R_arxiv_1801_04770_R2_H3_R1_H1_R2_H2_R1.H1 := by
  exact OMA.LocalPrime.local_table
