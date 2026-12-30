import OMAReductions.R_oeis_a290472_R2
import Mathlib

/-!
# Nonzero middle coordinates for 2x² + 3y² + 5z² at 6n + 5

An auxiliary prime 79 modulo 120 yields theorems six and thirty by
trace reduction. The first settles the multiples of five. For the
second, a sign census at seven and a separate axis change of variables
give the other progressions. Together these cover 19 classes modulo 35.

After removing square factors and checking n below 2^18, the two cases
are distinguished by whether the binary axis represents the value.
Binary reduction also gives an exact test via a square root of -10
modulo the primitive part of the remainder, with a local condition at 5.
Theorem necessary proves that both residual assertions are necessary.

Source: https://oeis.org/A290472, second assertion.
-/

namespace OMA.R_oeis_a290472_R2_H3_R2
open scoped NumberTheorySymbols
open ZMod

/-- A representation with zero middle coordinate survives only when
neither of the indicated binary rotations can produce a nonzero one. -/
def H1 : Prop := ∀ n : ℕ, 262144 ≤ n → Squarefree (6*n+5) →
    n%5≠0 → n%7≠0 → n%7≠2 → n%7≠6 →
    (∃ x z : ℤ, x≠0 ∧ z%2=1 ∧ 6*(n:ℤ)+5=2*x^2+5*z^2 ∧
      (∀ d r : ℤ, 6<d → d∣x → ¬ d∣r^2+6) ∧
      (∀ d r : ℤ, 15<d → d∣z → ¬ d∣r^2+15)) →
    ∃ y f m r : ℤ, 0 < y ∧ 0 < f ∧ 0 < m ∧
      (m%5=2 ∨ m%5=3 ∨ m%25=5 ∨ m%25=20) ∧ m∣r^2+10 ∧
      6*(n:ℤ)+5=3*y^2+f^2*m

/-- With no binary-axis representation the companion form must occur.
Every representation by it avoids the transformations at 11 and 13. -/
def H2 : Prop := ∀ n : ℕ, 262144 ≤ n → Squarefree (6*n+5) →
    n%5≠0 → n%7≠0 → n%7≠2 → n%7≠6 →
    (¬ ∃ x z : ℤ, 6*(n:ℤ)+5=2*x^2+5*z^2) →
    (∃ x y z : ℤ, 6*(n:ℤ)+5=x^2+y^2+30*z^2) →
    (∀ x y z : ℤ, 6*(n:ℤ)+5=x^2+y^2+30*z^2 →
      (x+2*y-2*z)%11≠0 ∧ (x+4*y+7*z)%13≠0) →
    ∃ y f m r : ℤ, 0 < y ∧ 0 < f ∧ 0 < m ∧
      (m%5=2 ∨ m%5=3 ∨ m%25=5 ∨ m%25=20) ∧ m∣r^2+10 ∧
      6*(n:ℤ)+5=3*y^2+f^2*m

-- Inspired by the Jacobi-symbol step of ThreeSquares.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d15c0e31c36277801bb3b2f81789095bf05a198d/proofs/oeis-a003679.R2.H1.lean#L129-L178 (via LTS Wiki)
lemma auxPrime (Δ : ℤ) (hc : Δ=6 ∨ Δ=30) (M : ℕ) (hm : M%6=1 ∨ M%6=5) :
    ∃ p t v g : ℤ, 0 < p ∧ p%120 = 79 ∧ (M:ℤ)*t = p+1 ∧ p*g=t*v^2+Δ := by
  have hm' : 1 ≤ M := by omega
  let K := if M%6=1 then 80 else 40
  have h79 : (K*M-1)%120 = 79 := by dsimp only [K];split <;> omega
  have hK : 0<K*M := by dsimp only [K];split <;> omega
  have cop : Nat.Coprime (K*M-1) (120*M) := by
    apply Nat.Coprime.mul_right
    · show Nat.gcd _ _ = 1
      rw [Nat.gcd_comm, Nat.gcd_rec, h79]
      decide
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨-1, (K:ℤ), ?_⟩
    have e : ((K*M-1:ℕ):ℤ) = (K:ℤ)*M-1 := by rw [Nat.cast_sub hK];push_cast;ring
    rw [e]; ring
  obtain ⟨p,hp',hp,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 2 (by omega) cop
  have hp79 : p%120=79 := Eq.trans (hmod.of_dvd (dvd_mul_right _ _)) h79
  have hd : M ∣ p+1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply ((hmod.of_dvd (dvd_mul_left _ _)).add_right 1).trans
    apply Nat.modEq_zero_iff_dvd.mpr
    rw [Nat.sub_add_cancel (by omega)]
    exact dvd_mul_left _ _
  have hp4 : p%4=3 := by omega
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hmo : Odd M := Nat.odd_iff.mpr (by omega)
  have e : J((p:ℤ) | M) = J(-1 | M) := by
    apply jacobiSym.mod_left'
    exact Int.ModEq.eq ((Int.modEq_iff_dvd).mpr (by
      rw [show -1-(p:ℤ) = -((p+1:ℕ):ℤ) by omega]
      exact (dvd_neg).mpr (Int.natCast_dvd_natCast.mpr hd)))
  have hJ : J((M:ℤ) | p) = 1 := by
    have h := jacobiSym.quadratic_reciprocity_if (a:=M) (b:=p) (by omega) (by omega)
    rw [← h,e,jacobiSym.at_neg_one hmo]
    rcases (show M%4=1 ∨ M%4=3 by omega) with h4|h4
    · simp [h4,χ₄_nat_one_mod_four h4]
    · simp [h4,hp4,χ₄_nat_three_mod_four h4]
  have hΔ : J(-Δ | p) = 1 := by
    rw [jacobiSym.mod_right _ hpo,Int.natAbs_neg]
    rcases hc with rfl|rfl
    · rw [show p%(4*(6:ℤ).natAbs)=7 by norm_num;omega]
      decide +kernel
    · rw [show p%(4*(30:ℤ).natAbs)=79 by norm_num;omega]
      decide +kernel
  have hj : J(-(Δ*(M:ℤ)) | p) = 1 := by
    rw [← neg_mul,jacobiSym.mul_left,hΔ,hJ,one_mul]
  have := Fact.mk hp
  obtain ⟨r,hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one hj
  obtain ⟨v,rfl⟩ := ZMod.intCast_surjective r
  have hz : ((v^2+Δ*(M:ℤ):ℤ):ZMod p)=0 := by
    push_cast at hr ⊢
    rw [sq,← hr]; ring
  obtain ⟨s,hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
  obtain ⟨t,ht⟩ := hd
  have he : (M:ℤ)*t = (p:ℤ)+1 := by exact_mod_cast ht.symm
  refine ⟨p,t,v,(t:ℤ)*s-Δ,by omega,by omega,he,?_⟩
  linear_combination Δ*he - (t:ℤ)*hs

/-- A lattice of determinant Δ whose adjugate represents the auxiliary prime. -/
lemma existence (Δ : ℤ) (hc : Δ=6 ∨ Δ=30) (M : ℕ) (hm : M%6=1 ∨ M%6=5) :
    let m : ℤ := M
    let Q := fun a b c d e f x y z : ℤ =>
      a*x^2+b*y^2+c*z^2+2*(d*y*z+e*x*z+f*x*y)
    let dual := fun a b c d e f : ℤ =>
      Q (b*c-d^2) (a*c-e^2) (a*b-f^2) (e*f-a*d) (f*d-b*e) (d*e-c*f)
    let good := fun a b c d e f : ℤ =>
      (∀ x y z : ℤ, Q a b c d e f x y z ≤ 0 → x=0 ∧ y=0 ∧ z=0) ∧
      a*b*c+2*d*e*f-a*d^2-b*e^2-c*f^2=Δ ∧
      (∃ x y z : ℤ, Q a b c d e f x y z=m) ∧
      (∃ X Y Z : ℤ, dual a b c d e f X Y Z%120=79)
    ∃ a b c d e f, good a b c d e f := by
  intro m Q dual good
  obtain ⟨p,t,v,g,hp,hp79,ht,hg⟩ := auxPrime Δ hc M hm
  change m*t=p+1 at ht
  have hΔ : 0<Δ := by omega
  have hm' : 0 < m := by dsimp only [m]; omega
  refine ⟨m,t,g,0,-v,1,?_,?_,⟨1,0,0,?_⟩,0,0,1,?_⟩
  · intro X Y Z h
    have h0 := mul_nonpos_of_nonneg_of_nonpos (mul_pos hp hm').le h
    have H : p*m*Q m t g 0 (-v) 1 X Y Z =
        p*(m*X+Y-v*Z)^2+(p*Y+v*Z)^2+Δ*m*Z^2 := by
      dsimp only [Q]
      linear_combination (p*Y^2+v^2*Z^2)*ht + m*Z^2*hg
    rw [H] at h0
    have hZ : Z = 0 := by
      by_contra hz
      linarith only [h0, mul_pos (show 0 < Δ*m by positivity) (sq_pos_of_ne_zero hz),
        sq_nonneg (p*Y+v*Z),mul_nonneg hp.le (sq_nonneg (m*X+Y-v*Z))]
    subst Z
    simp only [mul_zero,add_zero,sub_zero,zero_pow (by decide : 2 ≠ 0)] at h0
    have hY : Y = 0 := by
      by_contra hy
      linarith only [h0,sq_pos_of_ne_zero (mul_ne_zero hp.ne' hy),
        mul_nonneg hp.le (sq_nonneg (m*X+Y))]
    subst Y
    refine ⟨?_,rfl,rfl⟩
    by_contra hx
    simp only [mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0)] at h0
    exact h0.not_gt (mul_pos hp (sq_pos_of_ne_zero (mul_ne_zero hm'.ne' hx)))
  · linear_combination g*ht + hg
  · simp [Q]
  · rw [← hp79]
    congr 1
    dsimp only [dual,Q]
    linear_combination ht

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d15c0e31c36277801bb3b2f81789095bf05a198d/proofs/arxiv-1906.02538.R1.H3.lean#L62-L217 (via LTS Wiki)
-- Credit to the cited source for Ternary.Form.bound (below),
-- and for the trace reduction argument. The latter is adapted here to six
-- explicit coefficients, determinants 6 and 30 and the single dual congruence.
-- The determinant estimate with doubled absolute off-diagonal entries.
set_option maxHeartbeats 600000 in
theorem bound {a b x y z : ℤ} (ha : 0 < a) (hab : a ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h₁ : x ≤ b) (h₂ : y ≤ a) (h₃ : z ≤ a) :
    a*x^2 + b*y^2 + b*z^2 - x*y*z ≤ 2*a*b^2 ∧
    (x+y+z ≤ a+b → a*x^2 + b*y^2 + b*z^2 + x*y*z ≤ 2*a*b^2) := by
  have hb := ha.trans_le hab
  have base := mul_nonneg (mul_nonneg ha.le hb.le) (sub_nonneg.mpr hab)
  constructor
  · have hx' : 0 ≤ a*b-y*z := sub_nonneg.mpr (mul_le_mul h₂ (h₃.trans hab) hz ha.le)
    linarith only [base, mul_nonneg hx' (sub_nonneg.mpr h₁),
      mul_nonneg (mul_nonneg ha.le hx) (sub_nonneg.mpr h₁),
      mul_nonneg (mul_nonneg hb.le hy) (sub_nonneg.mpr h₂),
      mul_nonneg (mul_nonneg hb.le hz) (sub_nonneg.mpr h₃),
      mul_nonneg hb.le (mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₃))]
  intro hs
  have aux (u : ℤ) (hu : 0 ≤ u) (hux : x ≤ b-u) (huy : y+z ≤ a+u)
      (huz : u ≤ a) (hprod : a*u ≤ y*z) :
      a*x^2 + b*y^2 + b*z^2 + x*y*z ≤ 2*a*b^2 := by
    linarith only [base, mul_nonneg (mul_nonneg hb.le hu) (sub_nonneg.mpr huz),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hux 2) ha.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg hy hz) huy 2) hb.le,
      mul_le_mul_of_nonneg_right hux (mul_nonneg hy hz),
      mul_le_mul_of_nonneg_left hprod (add_nonneg hb.le hu)]
  rcases le_total (y+z) a with h|h
  · exact aux 0 le_rfl (by omega) (by omega) ha.le (by simpa using mul_nonneg hy hz)
  exact aux (y+z-a) (by omega) (by omega) (by omega) (by omega)
    (by linarith only [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₃)])

set_option maxHeartbeats 2500000 in
lemma reduceLattice (Δ m : ℤ) :
    let Q := fun a b c d e f x y z : ℤ =>
      a*x^2+b*y^2+c*z^2+2*(d*y*z+e*x*z+f*x*y)
    let dual := fun a b c d e f : ℤ =>
      Q (b*c-d^2) (a*c-e^2) (a*b-f^2) (e*f-a*d) (f*d-b*e) (d*e-c*f)
    let good := fun a b c d e f : ℤ =>
      (∀ x y z : ℤ, Q a b c d e f x y z ≤ 0 → x=0 ∧ y=0 ∧ z=0) ∧
      a*b*c+2*d*e*f-a*d^2-b*e^2-c*f^2=Δ ∧
      (∃ x y z : ℤ, Q a b c d e f x y z=m) ∧
      (∃ X Y Z : ℤ, dual a b c d e f X Y Z%120=79)
    (∃ a b c d e f, good a b c d e f) →
    ∃ a b c d e f, good a b c d e f ∧ 0<a ∧ a≤b ∧ b≤c ∧
      2*|d|≤b ∧ 2*|e|≤a ∧ 2*|f|≤a ∧ a*b*c≤2*Δ := by
  intro Q dual good hfam
  have diag {a b c d e f : ℤ} (h : good a b c d e f) : 0<a ∧ 0<b ∧ 0<c := by
    have h₁ := h.1 1 0 0
    have h₂ := h.1 0 1 0
    have h₃ := h.1 0 0 1
    simp [Q] at h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  have xy {a b c d e f : ℤ} (h : good a b c d e f) : good b a c e d f := by
    obtain ⟨hp, hd, ⟨x,y,z,hq⟩, s,t,l,hs⟩ := h
    have eq (i j k) : Q b a c e d f i j k = Q a b c d e f j i k := by dsimp only [Q]; ring
    refine ⟨?_, ?_, ⟨y,x,z,by rw [eq,hq]⟩, t,s,l,?_⟩
    · intro i j k hk
      rw [eq] at hk
      obtain ⟨hj,hi,hl⟩ := hp _ _ _ hk
      exact ⟨hi,hj,hl⟩
    · rw [← hd]; ring
    · rw [← hs]; congr 1; dsimp only [dual,Q]; ring
  have yz {a b c d e f : ℤ} (h : good a b c d e f) : good a c b d f e := by
    obtain ⟨hp, hd, ⟨x,y,z,hq⟩, s,t,l,hs⟩ := h
    have eq (i j k) : Q a c b d f e i j k = Q a b c d e f i k j := by dsimp only [Q]; ring
    refine ⟨?_, ?_, ⟨x,z,y,by rw [eq,hq]⟩, s,l,t,?_⟩
    · intro i j k hk
      rw [eq] at hk
      obtain ⟨hi,hl,hj⟩ := hp _ _ _ hk
      exact ⟨hi,hj,hl⟩
    · rw [← hd]; ring
    · rw [← hs]; congr 1; dsimp only [dual,Q]; ring
  have shear {a b c d e f : ℤ} (h : good a b c d e f) (i j : ℤ) :
      good a b (Q a b c d e f i j 1) (d+f*i+b*j) (e+a*i+f*j) f := by
    obtain ⟨hp, hd, ⟨x,y,z,hq⟩, s,t,l,hs⟩ := h
    have eq (X Y Z) : Q a b (Q a b c d e f i j 1) (d+f*i+b*j) (e+a*i+f*j) f X Y Z =
        Q a b c d e f (X+i*Z) (Y+j*Z) Z := by dsimp only [Q]; ring
    refine ⟨?_, ?_, ⟨x-i*z,y-j*z,z,by simp only [eq,sub_add_cancel,hq]⟩, s,t,l+i*s+j*t,?_⟩
    · intro X Y Z hk
      rw [eq] at hk
      obtain ⟨hx,hy,hz⟩ := hp _ _ _ hk
      subst Z
      simpa using And.intro hx hy
    · rw [← hd]; dsimp only [Q]; ring
    · rw [← hs]; congr 1; dsimp only [dual,Q]; ring
  obtain ⟨a₀,b₀,c₀,d₀,e₀,f₀,h₀⟩ := hfam
  obtain ⟨s, ⟨u,v,w,D,E,F,hN,rfl⟩, hs⟩ := Int.exists_least_of_bdd
    (P := fun i => ∃ a b c d e f, good a b c d e f ∧ a+b+c=i)
    ⟨0,by rintro _ ⟨a,b,c,d,e,f,hh,rfl⟩; have := diag hh; omega⟩
    ⟨_,a₀,b₀,c₀,d₀,e₀,f₀,h₀,rfl⟩
  obtain ⟨a,b,c,d,e,f,h,hab,hbc,htr⟩ :
      ∃ a b c d e f, good a b c d e f ∧ a≤b ∧ b≤c ∧ a+b+c=u+v+w := by
    by_cases h₁ : u≤v
    · by_cases h₂ : v≤w
      · exact ⟨_,_,_,_,_,_,hN,h₁,h₂,rfl⟩
      by_cases h₃ : u≤w
      · exact ⟨_,_,_,_,_,_,yz hN,h₃,by omega,by omega⟩
      exact ⟨_,_,_,_,_,_,xy (yz hN),by omega,h₁,by omega⟩
    by_cases h₂ : u≤w
    · exact ⟨_,_,_,_,_,_,xy hN,by omega,h₂,by omega⟩
    by_cases h₃ : v≤w
    · exact ⟨_,_,_,_,_,_,yz (xy hN),h₃,by omega,by omega⟩
    exact ⟨_,_,_,_,_,_,xy (yz (xy hN)),by omega,by omega,by omega⟩
  obtain ⟨ha,hb,_⟩ := diag h
  refine ⟨a,b,c,d,e,f,h,ha,hab,hbc,?_⟩
  have H (i j : ℤ) : 0 ≤ a*i^2+b*j^2+2*(d*j+e*i+f*i*j) := by
    have H₀ := hs _ ⟨_,_,_,_,_,_,shear h i j,rfl⟩
    dsimp only [Q] at H₀
    linarith only [H₀,htr]
  have hd : 2*|d| ≤ b := by
    rcases abs_choice d with he|he <;> rw [he] <;> linarith only [H 0 1,H 0 (-1)]
  have he : 2*|e| ≤ a := by
    rcases abs_choice e with he|he <;> rw [he] <;> linarith only [H 1 0,H (-1) 0]
  have hf : 2*|f| ≤ a := by
    have h₁ := hs _ ⟨_,_,_,_,_,_,shear (yz h) 1 0,rfl⟩
    have h₂ := hs _ ⟨_,_,_,_,_,_,shear (yz h) (-1) 0,rfl⟩
    dsimp only [Q] at h₁ h₂
    rcases abs_choice f with h'|h' <;> rw [h'] <;> linarith only [h₁,h₂,htr]
  have ⟨B,C⟩ := bound ha hab (by positivity) (by positivity) (by positivity) hd he hf
  have slope : 0 ≤ (2*a*b-(2*|f|)^2)*(c-b) := by
    apply mul_nonneg _ (sub_nonneg.mpr hbc)
    nlinarith [pow_le_pow_left₀ (by positivity) hf 2]
  have key : a*(2*|d|)^2 + b*(2*|e|)^2 + b*(2*|f|)^2 -
      8*(d*e*f) ≤ 2*a*b^2 := by
    by_cases hp : 0 ≤ d*e*f
    · have hh := abs_of_nonneg hp
      rw [abs_mul,abs_mul] at hh
      rw [← hh]
      linarith only [B]
    have hh := abs_of_neg (lt_of_not_ge hp)
    rw [abs_mul,abs_mul] at hh
    have sum : 2*|d| + 2*|e| + 2*|f| ≤ a+b := by
      have h₁ := H 1 1
      have h₂ := H (-1) 1
      have h₃ := H 1 (-1)
      have h₄ := H (-1) (-1)
      rcases le_total 0 d with hd0|hd0 <;> rcases le_total 0 e with he0|he0 <;>
        rcases le_total 0 f with hf0|hf0 <;>
        simp only [abs_of_nonneg, abs_of_nonpos, hd0,he0,hf0] at hh ⊢ <;>
        linarith only [h₁,h₂,h₃,h₄,hh,hp]
    linarith only [C sum,hh]
  simp only [mul_pow,sq_abs] at key slope
  refine ⟨hd,he,hf,?_⟩
  linarith only [slope,key,h.2.1]

lemma cofactor {Δ p : ℤ} (hc : Δ=6 ∨ Δ=30) (hp : p%120=79) (h L k : ℤ)
    (he : h*p=L^2+Δ*k) : h%3≠2 ∧ (Δ=6 ∨ (h%5≠2 ∧ h%5≠3)) := by
  have h3 : h%3=(L%3)^2%3 := by
    apply Int.ModEq.eq
    calc
      h ≡ h*p [ZMOD 3] := by
        simpa using Int.ModEq.mul_left h (show 1 ≡ p [ZMOD 3] by unfold Int.ModEq; omega)
      _ ≡ L^2 [ZMOD 3] := by rw [he]; unfold Int.ModEq;rcases hc with rfl|rfl <;> omega
      _ ≡ (L%3)^2 [ZMOD 3] := ((Int.mod_modEq L _).pow _).symm
  constructor
  · have : 0 ≤ L%3 := by omega
    have : L%3 ≤ 2 := by omega
    interval_cases L%3 <;> norm_num at h3 <;> omega
  rcases hc with rfl|rfl
  · exact Or.inl rfl
  have h5 : (-h)%5=(L%5)^2%5 := by
    apply Int.ModEq.eq
    calc
      -h ≡ h*p [ZMOD 5] := by
        simpa using Int.ModEq.mul_left h (show -1 ≡ p [ZMOD 5] by unfold Int.ModEq; omega)
      _ ≡ L^2 [ZMOD 5] := by rw [he]; unfold Int.ModEq; omega
      _ ≡ (L%5)^2 [ZMOD 5] := ((Int.mod_modEq L _).pow _).symm
  have : 0 ≤ L%5 := by omega
  have : L%5 ≤ 4 := by omega
  interval_cases L%5 <;> norm_num at h5 <;> omega

-- Finite census of Gram matrices. The nested integer intervals follow the
-- implementation of Ternary.census.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d15c0e31c36277801bb3b2f81789095bf05a198d/proofs/arxiv-1906.02538.R1.H3.lean#L228-L252 (via LTS Wiki)
set_option maxHeartbeats 5500000 in
lemma census (Δ : ℤ) (hΔ : Δ=6 ∨ Δ=30) (a b c d e f x y z : ℤ)
    (ho : a%2=1 ∨ b%2=1 ∨ c%2=1) (ha : 0<a) (hab : a≤b) (hbc : b≤c)
    (hd : 2*|d|≤b) (he : 2*|e|≤a) (hf : 2*|f|≤a) (hB : a*b*c≤60)
    (hD : a*b*c+2*d*e*f-a*d^2-b*e^2-c*f^2=Δ)
    (hp : ((b*c-d^2)*x^2+(a*c-e^2)*y^2+(a*b-f^2)*z^2+
      2*((e*f-a*d)*y*z+(f*d-b*e)*x*z+(d*e-c*f)*x*y))%120=79) :
    d=0 ∧ e=0 ∧ f=0 ∧
      ((a=1 ∧ b=1 ∧ c=Δ) ∨ (Δ=30 ∧ a=2 ∧ b=3 ∧ c=5)) := by
  let ok := fun h : ℤ => decide (h%3≠2 ∧ (Δ=6 ∨ (h%5≠2 ∧ h%5≠3)))
  have h₁ : ok (b*c-d^2) = true := by
    apply decide_eq_true
    apply cofactor hΔ hp _ ((b*c-d^2)*x+(d*e-c*f)*y+(f*d-b*e)*z) (c*y^2-2*d*y*z+b*z^2)
    linear_combination (c*y^2-2*d*y*z+b*z^2)*hD
  have h₂ : ok (a*c-e^2) = true := by
    apply decide_eq_true
    apply cofactor hΔ hp _ ((a*c-e^2)*y+(e*f-a*d)*z+(d*e-c*f)*x) (a*z^2-2*e*z*x+c*x^2)
    linear_combination (a*z^2-2*e*z*x+c*x^2)*hD
  have h₃ : ok (a*b-f^2) = true := by
    apply decide_eq_true
    apply cofactor hΔ hp _ ((a*b-f^2)*z+(f*d-b*e)*x+(e*f-a*d)*y) (b*x^2-2*f*x*y+a*y^2)
    linear_combination (b*x^2-2*f*x*y+a*y^2)*hD
  let box := fun l u : ℤ => (List.range (u-l+1).toNat).map fun (i : ℕ) => l+(i:ℤ)
  have inside {l u x : ℤ} (h : l≤x) (h' : x≤u) : x ∈ box l u := by
    dsimp only [box]
    rw [List.mem_map]
    exact ⟨(x-l).toNat,by rw [List.mem_range]; omega,by omega⟩
  have hAll : ((box 1 3).all fun a => (box a 7).all fun b =>
      (box b (60/(a*b))).all fun c => (box (-(b/2)) (b/2)).all fun d =>
        (box (-(a/2)) (a/2)).all fun e => (box (-(a/2)) (a/2)).all fun f =>
          if (a%2=1 ∨ b%2=1 ∨ c%2=1) ∧ a*b*c+2*d*e*f-a*d^2-b*e^2-c*f^2=Δ ∧ ok (b*c-d^2) ∧
              ok (a*c-e^2) ∧ ok (a*b-f^2)
          then decide (d=0 ∧ e=0 ∧ f=0 ∧
            ((a=1 ∧ b=1 ∧ c=Δ) ∨ (Δ=30 ∧ a=2 ∧ b=3 ∧ c=5)))
          else true) = true := by
    dsimp only [box,ok]
    rcases hΔ with rfl|rfl <;> decide +kernel
  have hb := ha.trans_le hab
  have hc := hb.trans_le hbc
  have ha3 : a ≤ 3 := by
    by_contra! h
    have : (4:ℤ)*4*4 ≤ a*b*c := by gcongr <;> omega
    omega
  have hb7 : b ≤ 7 := by
    by_contra! h
    have : (1:ℤ)*8*8 ≤ a*b*c := by gcongr <;> omega
    omega
  have hc' : c ≤ 60/(a*b) := by
    rw [Int.le_ediv_iff_mul_le (by positivity),mul_comm]; exact hB
  have := abs_le.mp (show |d|≤b/2 by omega)
  have := abs_le.mp (show |e|≤a/2 by omega)
  have := abs_le.mp (show |f|≤a/2 by omega)
  simp only [List.all_eq_true] at hAll
  have h := hAll a (inside ha ha3) b (inside hab hb7) c (inside hbc hc')
    d (inside (by omega) (by omega)) e (inside (by omega) (by omega))
    f (inside (by omega) (by omega))
  rw [if_pos ⟨ho,hD,h₁,h₂,h₃⟩] at h
  exact of_decide_eq_true h

lemma classify (Δ : ℤ) (hc : Δ=6 ∨ Δ=30) (M : ℕ) (hm : M%6=1 ∨ M%6=5) :
    (∃ x y z : ℤ, (M:ℤ)=x^2+y^2+Δ*z^2) ∨
    (Δ=30 ∧ ∃ x y z : ℤ, (M:ℤ)=2*x^2+3*y^2+5*z^2) := by
  obtain ⟨a,b,c,d,e,f,⟨_,hD,⟨x,y,z,h⟩,X,Y,Z,hp⟩,ha,hab,hbc,hd,he,hf,hB⟩ :=
    reduceLattice Δ M (existence Δ hc M hm)
  have ho : a%2=1 ∨ b%2=1 ∨ c%2=1 := by
    by_contra hn
    obtain ⟨A,hA⟩ : ∃ A : ℤ, a=2*A := ⟨a/2,by omega⟩
    obtain ⟨B,hB'⟩ : ∃ B : ℤ, b=2*B := ⟨b/2,by omega⟩
    obtain ⟨C,hC⟩ : ∃ C : ℤ, c=2*C := ⟨c/2,by omega⟩
    have eq : (M:ℤ)=2*(A*x^2+B*y^2+C*z^2+d*y*z+e*x*z+f*x*y) := by
      rw [← h,hA,hB',hC]
      ring
    omega
  obtain ⟨rfl,rfl,rfl,⟨rfl,rfl,rfl⟩|⟨h30,rfl,rfl,rfl⟩⟩ :=
    census Δ hc a b c d e f X Y Z ho ha hab hbc hd he hf (by omega) hD hp
  · exact Or.inl ⟨x,y,z,by rw [← h]; ring⟩
  · exact Or.inr ⟨h30,x,y,z,by rw [← h]; ring⟩

theorem six (M : ℕ) (hm : M%6=1 ∨ M%6=5) :
    ∃ x y z : ℤ, (M:ℤ)=x^2+y^2+6*z^2 := by
  rcases classify 6 (Or.inl rfl) M hm with h|⟨h,_⟩
  · exact h
  · omega

theorem thirty (M : ℕ) (hm : M%6=1 ∨ M%6=5) :
    (∃ x y z : ℤ, (M:ℤ)=x^2+y^2+30*z^2) ∨
      ∃ x y z : ℤ, (M:ℤ)=2*x^2+3*y^2+5*z^2 := by
  exact (classify 30 (Or.inr rfl) M hm).imp_right And.right

/-- Positive middle coordinate for the multiples of 5. -/
lemma multipleFive (M : ℕ) (hm : M%6=5) (h5 : M%5=0) :
    ∃ x y z : ℤ, y≠0 ∧ (M:ℤ)=2*x^2+3*y^2+5*z^2 := by
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, M=5*m := ⟨M/5,by omega⟩
  obtain ⟨a,b,c,h⟩ := six m (Or.inl (by omega))
  push_cast
  by_cases h₁ : a-2*c=0
  · by_cases h₂ : a+2*c=0
    · have ha : a=0 := by omega
      have hc : c=0 := by omega
      subst a c
      have hb : b≠0 := by rintro rfl; norm_num at h; omega
      exact ⟨b,b,0,hb,by rw [h];ring⟩
    exact ⟨a-3*c,a+2*c,b,h₂,by rw [h];ring⟩
  exact ⟨a+3*c,a-2*c,b,h₁,by rw [h];ring⟩

/-- A denominator-7 transformation. If the middle coordinate always
vanishes, one linear equation follows for every available choice of signs. -/
lemma available (m x y z : ℤ)
    (no : ¬ ∃ X Y Z : ℤ, Y≠0 ∧ m=2*X^2+3*Y^2+5*Z^2)
    (h : m=x^2+y^2+30*z^2) (ok : (x+3*y+z)%7=0) : 3*x+2*y+10*z=0 := by
  obtain ⟨a,ha⟩ : ∃ a : ℤ, 7*a=x-4*y+15*z := ⟨(x-4*y+15*z)/7,by omega⟩
  obtain ⟨b,hb⟩ : ∃ b : ℤ, 7*b=3*x+2*y+10*z := ⟨(3*x+2*y+10*z)/7,by omega⟩
  obtain ⟨c,hc⟩ : ∃ c : ℤ, 7*c= -2*x+y+12*z := ⟨(-2*x+y+12*z)/7,by omega⟩
  by_contra hn
  refine no ⟨a,b,c,by omega,?_⟩
  linarith only [h,congrArg (fun q => q^2) ha,congrArg (fun q => q^2) hb,
    congrArg (fun q => q^2) hc]

set_option maxHeartbeats 4000000 in
lemma signsSeven (m x y z : ℤ) (h : m=x^2+y^2+30*z^2)
    (cls : m%7=3 ∨ m%7=5 ∨ m%7=6) :
    let p := fun i j k : ℤ => (i+3*j+k)%7=0
    (p x y z ∨ p x y (-z) ∨ p x (-y) z ∨ p x (-y) (-z)) ∨
    (p y x z ∧ (p y x (-z) ∨ p y (-x) z ∨ p y (-x) (-z))) ∨
    (p y x (-z) ∧ (p y (-x) z ∨ p y (-x) (-z))) ∨
    (p y (-x) z ∧ p y (-x) (-z)) := by
  intro p
  have small : ∀ a b c : Fin 7,
      let i : ℤ := a.val
      let j : ℤ := b.val
      let k : ℤ := c.val
      let r := (i^2+j^2+30*k^2)%7
      (r=3 ∨ r=5 ∨ r=6) →
      (p i j k ∨ p i j (-k) ∨ p i (-j) k ∨ p i (-j) (-k)) ∨
      (p j i k ∧ (p j i (-k) ∨ p j (-i) k ∨ p j (-i) (-k))) ∨
      (p j i (-k) ∧ (p j (-i) k ∨ p j (-i) (-k))) ∨
      (p j (-i) k ∧ p j (-i) (-k)) := by
    dsimp only [p]
    decide +kernel
  have fin (i : ℤ) : ∃ a : Fin 7, (a.val:ℤ)=i%7 :=
    ⟨⟨(i%7).toNat,by omega⟩,by simp;omega⟩
  obtain ⟨a,ha⟩ := fin x
  obtain ⟨b,hb⟩ := fin y
  obtain ⟨c,hc⟩ := fin z
  have g := small a b c
  dsimp only at g
  rw [ha,hb,hc] at g
  have eq := ((((Int.mod_modEq x 7).pow 2).add ((Int.mod_modEq y 7).pow 2)).add
    (((Int.mod_modEq z 7).pow 2).mul_left 30)).eq
  rw [eq,← h] at g
  have aux (u v w : ℤ) : p (u%7) (v%7) (w%7) ↔ p u v w := by
    dsimp only [p];omega
  have aux' (u v w : ℤ) : p (u%7) (v%7) (-(w%7)) ↔ p u v (-w) := by
    dsimp only [p];omega
  have aux'' (u v w : ℤ) : p (u%7) (-(v%7)) (w%7) ↔ p u (-v) w := by
    dsimp only [p];omega
  have aux''' (u v w : ℤ) : p (u%7) (-(v%7)) (-(w%7)) ↔ p u (-v) (-w) := by
    dsimp only [p];omega
  simpa only [aux,aux',aux'',aux'''] using g cls

lemma squareParity (x : ℤ) : x^2%4=x%2 ∧ (x%2=1 → x^2%8=1) := by
  have h := ((Int.mod_modEq x 8).pow 2).eq
  have : 0≤x%8 := by omega
  have : x%8≤7 := by omega
  generalize hx : x%8 = r at *
  interval_cases r <;> norm_num at h <;> omega

lemma squareThree (x : ℤ) : x^2%3=if x%3=0 then 0 else 1 := by
  have h := ((Int.mod_modEq x 3).pow 2).eq
  have : 0≤x%3 := by omega
  have : x%3≤2 := by omega
  interval_cases x%3 <;> norm_num at h ⊢ <;> omega


set_option maxHeartbeats 650000 in
lemma sevenOdd (m x y z : ℤ) (hm : m%6=5) (h : m=x^2+y^2+30*z^2)
    (cls : m%7=3 ∨ m%7=5 ∨ m%7=6) (hx : x%2=1) :
    ∃ X Y Z : ℤ, Y≠0 ∧ m=2*X^2+3*Y^2+5*Z^2 := by
  by_contra no
  have hx3 : x%3≠0 ∧ y%3≠0 := by
    have hu := squareThree x
    have hv := squareThree y
    split at hu <;> split at hv <;> omega
  have e1 := available m x y z no h
  have e2 := available m x y (-z) no (by rw [h];ring)
  have e3 := available m x (-y) z no (by rw [h];ring)
  have e4 := available m x (-y) (-z) no (by rw [h];ring)
  have f1 := available m y x z no (by rw [h];ring)
  have f2 := available m y x (-z) no (by rw [h];ring)
  have f3 := available m y (-x) z no (by rw [h];ring)
  have f4 := available m y (-x) (-z) no (by rw [h];ring)
  rcases signsSeven m x y z h cls with
    (a|a|a|a)|⟨a,b|b|b⟩|⟨a,b|b⟩|⟨a,b⟩
  · have := e1 a; omega
  · have := e2 a; omega
  · have := e3 a; omega
  · have := e4 a; omega
  · have := f1 a;have := f2 b;omega
  · have := f1 a;have := f3 b;omega
  · have := f1 a;have := f4 b;omega
  · have := f2 a;have := f3 b;omega
  · have := f2 a;have := f4 b;omega
  · have := f3 a;have := f4 b;omega

lemma seven (m x y z : ℤ) (hm : m%6=5) (h : m=x^2+y^2+30*z^2)
    (cls : m%7=3 ∨ m%7=5 ∨ m%7=6) :
    ∃ X Y Z : ℤ, Y≠0 ∧ m=2*X^2+3*Y^2+5*Z^2 := by
  by_cases hx : x%2=1
  · exact sevenOdd m x y z hm h cls hx
  have := (squareParity x).1
  have := (squareParity y).1
  exact sevenOdd m y x z hm (by rw [h];ring) cls (by omega)

lemma axisChoices (m x z : ℤ) (h : m=2*x^2+5*z^2)
    (cls : m%7=3 ∨ m%7=5 ∨ m%7=6) :
    x%7=0 ∨ (x+2*z)%7=0 ∨ (x-2*z)%7=0 := by
  have small : ∀ a c : Fin 7,
      let i : ℤ := a.val
      let k : ℤ := c.val
      let r := (2*i^2+5*k^2)%7
      (r=3 ∨ r=5 ∨ r=6) → i=0 ∨ (i+2*k)%7=0 ∨ (i-2*k)%7=0 := by
    decide +kernel
  have fin (i : ℤ) : ∃ a : Fin 7, (a.val:ℤ)=i%7 :=
    ⟨⟨(i%7).toNat,by omega⟩,by simp;omega⟩
  obtain ⟨a,ha⟩ := fin x
  obtain ⟨c,hc⟩ := fin z
  have g := small a c
  dsimp only at g
  rw [ha,hc] at g
  have eq := ((((Int.mod_modEq x 7).pow 2).mul_left 2).add
    (((Int.mod_modEq z 7).pow 2).mul_left 5)).eq
  rw [eq,← h] at g
  rcases g cls with e|e|e <;> omega

lemma axis (m x z : ℤ) (hm : m%6=5) (h : m=2*x^2+5*z^2)
    (cls : m%7=3 ∨ m%7=5 ∨ m%7=6) :
    ∃ X Y Z : ℤ, Y≠0 ∧ m=2*X^2+3*Y^2+5*Z^2 := by
  have rotate (t : ℤ) (et : m=2*x^2+5*t^2) (ok : (x+2*t)%7=0) :
      ∃ X Y Z : ℤ, Y≠0 ∧ m=2*X^2+3*Y^2+5*Z^2 := by
    obtain ⟨k,rfl⟩ : ∃ k : ℤ, x=7*k-2*t := ⟨(x+2*t)/7,by omega⟩
    exact seven m (2*k-2*t) (-8*k+3*t) k hm (by rw [et];ring) cls
  rcases axisChoices m x z h cls with e|e|e
  · obtain ⟨k,rfl⟩ : ∃ k : ℤ, x=7*k := ⟨x/7,by omega⟩
    by_cases hk : k=0
    · subst k
      have hz : z≠0 := by rintro rfl;norm_num at h;omega
      exact ⟨z,z,0,hz,by rw [h];ring⟩
    exact ⟨5*k,4*k,z,by omega,by rw [h];ring⟩
  · exact rotate z h e
  · exact rotate (-z) (by rw [h];ring) (by omega)

/-- A positive middle coordinate for 19 classes out of 35. -/
theorem progressions (n : ℕ) (h : n%5=0 ∨ n%7=2 ∨ n%7=0 ∨ n%7=6) :
    ∃ x y z : ℕ, 0 < y ∧ 2*x^2+3*y^2+5*z^2=6*n+5 := by
  let m : ℤ := 6*n+5
  have hm : m%6=5 := by dsimp only [m];omega
  obtain ⟨x,y,z,hy,he⟩ : ∃ x y z : ℤ, y≠0 ∧ m=2*x^2+3*y^2+5*z^2 := by
    by_cases h5 : n%5=0
    · have H := multipleFive (6*n+5) (by omega) (by omega)
      push_cast at H
      exact H
    have cls : m%7=3 ∨ m%7=5 ∨ m%7=6 := by dsimp only [m];omega
    have rep := thirty (6*n+5) (Or.inr (by omega))
    push_cast at rep
    rcases rep with ⟨x,y,z,he⟩|⟨x,y,z,he⟩
    · exact seven m x y z hm he cls
    by_cases hy : y=0
    · subst y
      exact axis m x z hm (by simpa [m] using he) cls
    exact ⟨x,y,z,hy,he⟩
  refine ⟨x.natAbs,y.natAbs,z.natAbs,Int.natAbs_pos.mpr hy,?_⟩
  have hs (t : ℤ) : ((t.natAbs:ℕ):ℤ)^2=t^2 := by simp
  dsimp only [m] at he
  rw [← hs x,← hs y,← hs z] at he
  exact_mod_cast he.symm

-- A kernel bitset table. Start with positive 3*y² terms, then translate
-- first by 2*x^2 and finally by 5*z^2. The geometric mask selects 6*n+5.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 5000000 in
lemma checked :
    let S := (List.range 730).foldr (fun i b => (1 <<< (3*(i+1)^2)) ||| b) (0:ℕ)
    let B := (List.range 890).foldr (fun i b => (S <<< (2*i^2)) ||| b) (0:ℕ)
    let H := (List.range 565).foldr (fun i b => (B <<< (5*i^2)) ||| b) (0:ℕ)
    let mask := (List.range 18).foldl (fun b i => b ||| (b <<< (6*2^i))) ((1:ℕ) <<< 5)
    H &&& mask = mask := by decide +kernel
lemma shifted (b i j : ℕ) :
    (b <<< i).testBit j = true ↔ ∃ k, k+i=j ∧ b.testBit k = true := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨h,g⟩
    exact ⟨j-i,by omega,g⟩
  · rintro ⟨k,rfl,h⟩
    exact ⟨by omega,by simpa using h⟩

lemma bitUnion (l : List ℕ) (f : ℕ → ℕ) (j : ℕ) :
    (l.foldr (fun i m => (1 <<< f i) ||| m) (0:ℕ)).testBit j = true ↔
      ∃ i ∈ l, f i = j := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,ih,shifted]
    simp [Nat.testBit_one_eq_true_iff_self_eq_zero]

lemma allNormBits (s r k n : ℕ) (le : n < 2^k) :
    ((List.range k).foldl (fun b i => b ||| (b <<< (s*2^i))) ((1:ℕ) <<< r)).testBit
      (s*n+r) = true := by
  induction k generalizing n with
  | zero =>
    have hn : n=0 := by simpa using le
    subst n
    simp [Nat.testBit_shiftLeft]
  | succ k ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
      Nat.testBit_or,Bool.or_eq_true]
    by_cases h : n < 2^k
    · exact Or.inl (ih n h)
    · rw [pow_succ] at le
      exact Or.inr ((shifted _ _ _).mpr ⟨s*(n-2^k)+r,by rw [add_right_comm,← mul_add,Nat.sub_add_cancel (by omega)],ih _ (by omega)⟩)


lemma unionShift (l : List ℕ) (f : ℕ → ℕ) (b n : ℕ) :
    (l.foldr (fun i m => (b <<< f i) ||| m) (0:ℕ)).testBit n = true ↔
      ∃ i ∈ l, ∃ k, k+f i=n ∧ b.testBit k=true := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,ih,shifted]
    simp

set_option maxRecDepth 6000 in
lemma initial (n : ℕ) (hn : n<262144) :
    ∃ x y z : ℕ, 0 < y ∧ 2*x^2+3*y^2+5*z^2=6*n+5 := by
  let S := (List.range 730).foldr (fun i b => (1 <<< (3*(i+1)^2)) ||| b) (0:ℕ)
  let B := (List.range 890).foldr (fun i b => (S <<< (2*i^2)) ||| b) (0:ℕ)
  let H := (List.range 565).foldr (fun i b => (B <<< (5*i^2)) ||| b) (0:ℕ)
  let mask := (List.range 18).foldl (fun b i => b ||| (b <<< (6*2^i))) ((1:ℕ) <<< 5)
  have hmask : H &&& mask = mask := checked
  have h := congrArg (fun b => Nat.testBit b (6*n+5)) hmask
  change (H &&& mask).testBit (6*n+5) = mask.testBit (6*n+5) at h
  have hbit : mask.testBit (6*n+5)=true := allNormBits 6 5 18 n (by norm_num;omega)
  rw [Nat.testBit_and,hbit,Bool.and_true] at h
  obtain ⟨z,_,t,ht,hB⟩ := (unionShift (List.range 565) (fun i => 5*i^2) B _).mp h
  obtain ⟨x,_,s,hs,hS⟩ := (unionShift (List.range 890) (fun i => 2*i^2) S _).mp hB
  obtain ⟨y,_,hy⟩ := (bitUnion (List.range 730) (fun i => 3*(i+1)^2) _).mp hS
  exact ⟨x,y+1,z,by omega,by omega⟩

/- Binary reduction with a primitive vector. The two even reduced forms
of determinant 15 do not represent odd arguments. -/
set_option maxHeartbeats 1200000 in
lemma binaryReduce (Δ m a b c s t u v : ℤ)
    (hΔ : Δ=6 ∨ Δ=10 ∨ (Δ=15 ∧ m%2=1))
    (ha : 0<a) (disc : a*c=b^2+Δ) (prim : s*v-t*u=1)
    (val : m=a*s^2+2*b*s*t+c*t^2) :
    ∃ A B x y U V : ℤ, 0<A ∧ A≤3 ∧ A≤B ∧ A*B=Δ ∧
      x*V-y*U=1 ∧ m=A*x^2+B*y^2 := by
  let k := (2*b+a)/(2*a)
  let r := b-a*k
  let d := c-2*b*k+a*k^2
  have hdiv : 2*b+a=(2*b+a)%(2*a)+2*a*k := (Int.emod_add_mul_ediv _ _).symm
  rw [mul_assoc] at hdiv
  have h0 := Int.emod_nonneg (2*b+a) (by omega : 2*a≠0)
  have h1 := Int.emod_lt_of_pos (2*b+a) (by omega : 0<2*a)
  have hr : -a≤2*r ∧ 2*r≤a := by dsimp only [r];omega
  have e : d*a=r^2+Δ := by dsimp only [r,d];linear_combination disc
  have dpos : 0<d := by nlinarith only [ha,e,sq_nonneg r,show 0<Δ by omega]
  have value : m=a*(s+k*t)^2+2*r*(s+k*t)*t+d*t^2 := by
    dsimp only [r,d];linear_combination val
  by_cases small : d<a
  · exact binaryReduce Δ m d r a t (s+k*t) (-v) (-u-k*v) hΔ dpos e
      (by linear_combination prim) (by linear_combination value)
  have al : a≤4 := by
    have := mul_nonneg (sub_nonneg.mpr hr.2) (show 0≤a+2*r by omega)
    by_contra! bad
    nlinarith only [this,e,bad,small,show Δ≤15 by omega]
  have red : (r=0 ∧ a≤3) ∨ (m%2=1 ∧ a%2=0 ∧ d%2=0) := by
    have lo : -2≤r := by omega
    have hi : r≤2 := by omega
    interval_cases r <;> interval_cases a <;> norm_num at e ⊢ <;> omega
  rcases red with ⟨hr',ha'⟩|⟨hm,ha',hd'⟩
  · refine ⟨a,d,s+k*t,t,u+k*v,v,ha,ha',by omega,?_,by linear_combination prim,?_⟩
    · rw [hr'] at e;linear_combination e
    · rw [hr'] at value;linear_combination value
  obtain ⟨A,hA⟩ : ∃ A : ℤ,a=2*A := ⟨a/2,by omega⟩
  obtain ⟨B,hB⟩ : ∃ B : ℤ,d=2*B := ⟨d/2,by omega⟩
  have he : m=2*(A*(s+k*t)^2+r*(s+k*t)*t+B*t^2) := by
    rw [value,hA,hB];ring
  omega
termination_by a.toNat
decreasing_by
  change d.toNat < a.toNat
  omega

lemma binaryRoot (Δ m r : ℤ) (hm : 0 < m) (hr : m∣r^2+Δ)
    (hΔ : Δ=6 ∨ Δ=10 ∨ (Δ=15 ∧ m%2=1)) :
    ∃ A B x y U V : ℤ, 0<A ∧ A≤3 ∧ A≤B ∧ A*B=Δ ∧
      x*V-y*U=1 ∧ m=A*x^2+B*y^2 := by
  obtain ⟨c,hc⟩ := hr
  exact binaryReduce Δ m m r c 1 0 0 1 hΔ hm hc.symm (by decide) (by ring)

lemma unitSquare (d : ℤ) (h : d∣1) : d^2=1 := by
  have hn := Int.natAbs_le_of_dvd_ne_zero h (by decide)
  have : d ≠ 0 := by rintro rfl;norm_num at h
  rcases (show d=1 ∨ d= -1 by omega) with rfl|rfl <;> norm_num

lemma rotate (Δ m r : ℤ) (hm : Δ < m) (hr : m∣r^2+Δ)
    (hΔ : Δ=6 ∨ (Δ=15 ∧ m%2=1)) :
    ∃ a b : ℤ, b≠0 ∧ m^2=a^2+Δ*b^2 := by
  obtain ⟨A,B,x,y,U,V,hA,hA',hle,hAB,hdet,h⟩ :=
    binaryRoot Δ m r (by omega) hr (by omega)
  have hx : x≠0 := by
    intro hx
    rw [hx,unitSquare y ⟨-U,by rw [hx] at hdet; linear_combination -hdet⟩] at h
    simp at h
    nlinarith only [hAB,hm,h,hA,hle]
  have hy : y≠0 := by
    intro hy
    rw [hy,unitSquare x ⟨V,by rw [hy] at hdet;linear_combination -hdet⟩] at h
    simp at h
    omega
  exact ⟨A*x^2-B*y^2,2*x*y,mul_ne_zero (mul_ne_zero (by decide) hx) hy,
    by rw [h,← hAB];ring⟩
lemma strip (X Z : ℤ) (ne : X ≠ 0 ∨ Z ≠ 0) :
    ∃ d x z u v : ℤ, 0<d ∧ X=d*x ∧ Z=d*z ∧ x*v-z*u=1 := by
  let d := (X.gcd Z : ℤ)
  obtain ⟨x,hx⟩ := Int.gcd_dvd_left X Z
  obtain ⟨z,hz⟩ := Int.gcd_dvd_right X Z
  change X=d*x at hx
  change Z=d*z at hz
  have nd : d ≠ 0 := by
    intro e
    rw [e,zero_mul] at hx hz
    omega
  refine ⟨d,x,z,-X.gcdB Z,X.gcdA Z,by dsimp only [d] at *;omega,hx,hz,?_⟩
  apply mul_left_cancel₀ nd
  have h : d=X*X.gcdA Z+Z*X.gcdB Z := Int.gcd_eq_gcd_ab X Z
  calc
    _ = X*X.gcdA Z+Z*X.gcdB Z := by rw [hx,hz]; ring
    _ = _ := by rw [← h,mul_one]

lemma unitFive (x : ℤ) (hx : x%5≠0) : x^2%5=1 ∨ x^2%5=4 := by
  have h := ((Int.mod_modEq x 5).pow 2).eq
  have : 0≤x%5 := by omega
  have : x%5≤4 := by omega
  generalize e : x%5=t at *
  interval_cases t <;> norm_num at h <;> omega


lemma noOther (m x y : ℤ) (hm : m=x^2+10*y^2)
    (h5 : m%5=2 ∨ m%5=3 ∨ m%25=5 ∨ m%25=20) : False := by
  by_cases hx : x%5=0
  · obtain ⟨k,rfl⟩ : ∃ k : ℤ, x=5*k := ⟨x/5,by omega⟩
    rw [mul_pow] at hm
    norm_num at hm
    by_cases hy : y%5=0
    · obtain ⟨l,rfl⟩ : ∃ l : ℤ, y=5*l := ⟨y/5,by omega⟩
      rw [mul_pow] at hm
      norm_num at hm
      omega
    have := unitFive y hy
    omega
  have := unitFive x hx
  omega

lemma rightClass (x y U V : ℤ) (hdet : x*V-y*U=1) :
    (2*x^2+5*y^2)%5=2 ∨ (2*x^2+5*y^2)%5=3 ∨
      (2*x^2+5*y^2)%25=5 ∨ (2*x^2+5*y^2)%25=20 := by
  by_cases hx : x%5=0
  · obtain ⟨k,rfl⟩ : ∃ k : ℤ,x=5*k := ⟨x/5,by omega⟩
    have hy : y%5≠0 := by
      intro h
      obtain ⟨l,rfl⟩ : ∃ l : ℤ,y=5*l := ⟨y/5,by omega⟩
      have : 5*(k*V-l*U)=1 := by linear_combination hdet
      omega
    have := unitFive y hy
    simp only [mul_pow]
    norm_num
    omega
  have := unitFive x hx
  omega

/-- A positive binary remainder belongs to 2x²+5z² exactly when its
primitive part admits the square root and lies in the required class at 5. -/
theorem binaryCriterion (N : ℤ) (hn : 0 < N) :
    (∃ x z : ℤ,N=2*x^2+5*z^2) ↔
    ∃ f m r : ℤ, 0 < f ∧ 0 < m ∧ (m%5=2 ∨ m%5=3 ∨ m%25=5 ∨ m%25=20) ∧
      m∣r^2+10 ∧ N=f^2*m := by
  constructor
  · rintro ⟨x,z,h⟩
    have ne : x≠0 ∨ z≠0 := by
      by_contra! hz
      rw [hz.1,hz.2] at h
      norm_num at h
      omega
    obtain ⟨d,X,Z,U,V,hd,rfl,rfl,hdet⟩ := strip x z ne
    refine ⟨d,2*X^2+5*Z^2,2*X*U+5*Z*V,hd,?_,rightClass _ _ _ _ hdet,
      ⟨2*U^2+5*V^2,?_⟩,by rw [h];ring⟩
    · by_cases hx : X=0
      · have hz : Z≠0 := by rintro rfl;simp [hx] at hdet
        positivity
      positivity
    · linear_combination -10*(X*V-Z*U+1)*hdet
  · rintro ⟨f,m,r,hf,hm,h5,hr,rfl⟩
    obtain ⟨A,B,X,Z,U,V,hA,hA',hle,hAB,_,h⟩ :=
      binaryRoot 10 m r hm hr (Or.inr (Or.inl rfl))
    rcases (show (A=1 ∧ B=10) ∨ (A=2 ∧ B=5) by
      interval_cases A <;> norm_num at hAB ⊢ <;> omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (noOther m X Z (by simpa using h) h5).elim
    exact ⟨f*X,f*Z,by rw [h];ring⟩

lemma noRotations (N x z : ℤ) (hx : x≠0) (hz : z%2=1)
    (h : N=2*x^2+5*z^2)
    (bad : ¬ ∃ X Y Z : ℤ, Y≠0 ∧ N=2*X^2+3*Y^2+5*Z^2) :
    (∀ d r : ℤ, 6<d → d∣x → ¬ d∣r^2+6) ∧
    (∀ d r : ℤ, 15<d → d∣z → ¬ d∣r^2+15) := by
  constructor
  · rintro d r hd ⟨t,rfl⟩ hr
    obtain ⟨a,b,hb,he⟩ := rotate 6 d r hd hr (Or.inl rfl)
    have ht : t≠0 := by rintro rfl;simp at hx
    refine bad ⟨a*t,2*b*t,z,mul_ne_zero (mul_ne_zero (by decide) hb) ht,?_⟩
    rw [h,mul_pow,he]
    ring
  · rintro d r hd ⟨t,rfl⟩ hr
    have hd2 : d%2=1 := by
      by_contra hn
      obtain ⟨s,rfl⟩ : ∃ s : ℤ,d=2*s := ⟨d/2,by omega⟩
      rw [mul_assoc] at hz
      omega
    obtain ⟨a,b,hb,he⟩ := rotate 15 d r hd hr (Or.inr ⟨rfl,hd2⟩)
    have ht : t≠0 := by rintro rfl;simp at hz
    refine bad ⟨x,5*b*t,a*t,mul_ne_zero (mul_ne_zero (by decide) hb) ht,?_⟩
    rw [h,mul_pow,he]
    ring

lemma avoid (N x y z : ℤ) (h : N=x^2+y^2+30*z^2)
    (bad : ¬ ∃ X Y Z : ℤ, N=2*X^2+3*Y^2+5*Z^2) :
    (x+2*y-2*z)%11≠0 ∧ (x+4*y+7*z)%13≠0 := by
  constructor
  · intro he
    obtain ⟨k,rfl⟩ : ∃ k : ℤ,x=11*k-2*y+2*z := ⟨(x+2*y-2*z)/11,by omega⟩
    exact bad ⟨2*k-y-z,-6*k+y-2*z,-k+2*z,by rw [h];ring⟩
  · intro he
    obtain ⟨k,rfl⟩ : ∃ k : ℤ,x=13*k-4*y-7*z := ⟨(x+4*y+7*z)/13,by omega⟩
    exact bad ⟨k-4*z,-7*k+2*y+3*z,-2*k+y+2*z,by rw [h];ring⟩

lemma naturalSpec (n : ℕ) :
    (∃ x y z : ℕ, 0 < y ∧ 2*x^2+3*y^2+5*z^2=6*n+5) ↔
    ∃ x y z : ℤ, y≠0 ∧ 6*(n:ℤ)+5=2*x^2+3*y^2+5*z^2 := by
  constructor
  · rintro ⟨x,y,z,hy,h⟩
    exact ⟨x,y,z,by omega,by exact_mod_cast h.symm⟩
  · rintro ⟨x,y,z,hy,h⟩
    refine ⟨x.natAbs,y.natAbs,z.natAbs,Int.natAbs_pos.mpr hy,?_⟩
    have hs (t : ℤ) : ((t.natAbs:ℕ):ℤ)^2=t^2 := by simp
    rw [← hs x,← hs y,← hs z] at h
    exact_mod_cast h.symm

theorem rootSpec (n : ℕ) :
    (∃ x y z : ℕ, 0 < y ∧ 2*x^2+3*y^2+5*z^2=6*n+5) ↔
    ∃ y f m r : ℤ, 0 < y ∧ 0 < f ∧ 0 < m ∧
      (m%5=2 ∨ m%5=3 ∨ m%25=5 ∨ m%25=20) ∧ m∣r^2+10 ∧
      6*(n:ℤ)+5=3*y^2+f^2*m := by
  constructor
  · rintro ⟨x,y,z,hy,h⟩
    have he : 2*(x:ℤ)^2+3*(y:ℤ)^2+5*(z:ℤ)^2=6*(n:ℤ)+5 := by exact_mod_cast h
    have pos : 0 < 2*(x:ℤ)^2+5*(z:ℤ)^2 := by
      have : 0 ≤ 2*(x:ℤ)^2+5*(z:ℤ)^2 := by positivity
      omega
    obtain ⟨f,m,r,hf,hm,h5,hr,eq⟩ := (binaryCriterion _ pos).mp ⟨x,z,rfl⟩
    exact ⟨y,f,m,r,by omega,hf,hm,h5,hr,by omega⟩
  · rintro ⟨y,f,m,r,hy,hf,hm,h5,hr,he⟩
    obtain ⟨x,z,h⟩ := (binaryCriterion (f^2*m) (by positivity)).mpr ⟨f,m,r,hf,hm,h5,hr,rfl⟩
    exact (naturalSpec n).mpr ⟨x,y,z,hy.ne',by omega⟩

theorem necessary (goal : ∀ n : ℕ, ∃ x y z : ℕ, 0 < y ∧ 2*x^2+3*y^2+5*z^2=6*n+5) :
    H1 ∧ H2 := by
  constructor
  · intro n _ _ _ _ _ _ _
    exact (rootSpec n).mp (goal n)
  · intro n _ _ _ _ _ _ _ _ _
    exact (rootSpec n).mp (goal n)

lemma squarefreeCase (h₁ : H1) (h₂ : H2) (n : ℕ) (hs : Squarefree (6*n+5)) :
    ∃ x y z : ℕ, 0 < y ∧ 2*x^2+3*y^2+5*z^2=6*n+5 := by
  by_cases small : n<262144
  · exact initial n small
  by_cases cls : n%5=0 ∨ n%7=2 ∨ n%7=0 ∨ n%7=6
  · exact progressions n cls
  by_contra hn
  have no := mt (naturalSpec n).mpr hn
  apply hn
  apply (rootSpec n).mpr
  by_cases ax : ∃ x z : ℤ, 6*(n:ℤ)+5=2*x^2+5*z^2
  · obtain ⟨x,z,h⟩ := ax
    have hx : x≠0 := by rintro rfl;norm_num at h;omega
    have hz : z%2=1 := by have := (squareParity z).1;omega
    obtain ⟨fx,fz⟩ := noRotations _ x z hx hz h no
    exact h₁ n (by omega) hs (by omega) (by omega) (by omega) (by omega) ⟨x,z,hx,hz,h,fx,fz⟩
  have bad : ¬ ∃ x y z : ℤ, 6*(n:ℤ)+5=2*x^2+3*y^2+5*z^2 := by
    rintro ⟨x,y,z,h⟩
    by_cases hy : y=0
    · exact ax ⟨x,z,by simpa [hy] using h⟩
    exact no ⟨x,y,z,hy,h⟩
  have rep := thirty (6*n+5) (Or.inr (by omega))
  push_cast at rep
  exact h₂ n (by omega) hs (by omega) (by omega) (by omega) (by omega) ax
    (rep.resolve_right bad) (fun x y z h => avoid _ x y z h bad)

theorem main : H1 → H2 → OMA.R_oeis_a290472_R2.H3 := by
  intro h₁ h₂ n
  obtain ⟨m,d,hm,hd,he,hs⟩ := Nat.sq_mul_squarefree_of_pos (show 0 < 6*n+5 by omega)
  have hc : m%6=5 := by
    have h : (d%6)^2%6*(m%6)%6=5 := by
      have h0 : (d^2*m)%6=5 := by omega
      rw [Nat.mul_mod,Nat.pow_mod] at h0
      exact h0
    have : d%6≤5 := by omega
    have : m%6≤5 := by omega
    generalize e : d%6=t at *
    interval_cases t <;> norm_num at h <;> omega
  obtain ⟨k,rfl⟩ : ∃ k : ℕ,m=6*k+5 := ⟨m/6,by omega⟩
  obtain ⟨x,y,z,hy,h⟩ := squarefreeCase h₁ h₂ k hs
  exact ⟨d*x,d*y,d*z,mul_pos hd hy,by rw [← he,← h];ring⟩
end OMA.R_oeis_a290472_R2_H3_R2
