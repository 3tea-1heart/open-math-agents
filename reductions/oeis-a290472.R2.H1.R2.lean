import OMAReductions.R_oeis_a290472_R2
import Mathlib

/-!
# Positive first coordinates for x² + 3y² + 7z² at 6n + 1

Theorem twoClasses constructs the genus representation using an auxiliary
prime and trace reduction at determinant 21. The positivity question is
unconditionally settled by progressions on 86 residue classes modulo 140 and by
initial on n below 2^18. In particular, the modulo 5 cases rely on descent
for 2u² + 3y² and a nonuniqueness argument for u² + 6t².

The remaining questions concern squarefree inputs in disjoint classes.
Theorem congruenceSpec tests the binary remainder by a single square root
modulo its primitive part, keeping the leading coordinate nonzero.
Theorem necessary472 proves the converse to the reduction.

Source: https://oeis.org/A290472, first assertion.
-/

namespace OMA.R_oeis_a290472_R2_H1_R2
open OMA.S_oeis_a290472
open scoped NumberTheorySymbols
open ZMod

/-- Zero-axis obstruction. Only inert or ramified primes can divide
the corresponding coordinate. Look for another slice 7*z^2 for which
the remaining primitive part admits a square root of -3. -/
def H1 : Prop := ∀ n : ℕ, 262144 ≤ n → Squarefree (6*n+1) → n%4=1 →
    n%5≠0 → n%5≠3 →
    (∃ y w : ℤ, y%2=1 ∧ w%2=1 ∧ w%3≠0 ∧ w%11≠0 ∧
      (y-w)%11≠0 ∧ (y+w)%11≠0 ∧
      (∀ p : ℕ, p.Prime → (p:ℤ)∣y → p%3≠1) ∧
      (∀ p : ℕ, p.Prime → (p:ℤ)∣w → p%7≠1 ∧ p%7≠2 ∧ p%7≠4) ∧
      6*(n:ℤ)+1=3*y^2+28*w^2) →
    ∃ z f m r : ℤ, 0 < f ∧ 0 < m ∧ m%4≠2 ∧ m≠3 ∧ m∣r^2+3 ∧
      6*(n:ℤ)+1=7*z^2+f^2*m

/-- Second-class obstruction after the transformations at 2, 5 and 7.
The mod-5 condition is imposed for all four independent choices of signs. -/
def H2 : Prop := ∀ n : ℕ, 262144 ≤ n → Squarefree (6*n+1) → n%2=0 → n%7≠1 →
    n%5≠0 → n%5≠3 →
    (∃ u v y : ℤ, (u+v)%2=1 ∧ y%2=1 ∧ u%3≠0 ∧ v%3≠0 ∧
      (∀ Y V : ℤ, Y^2=y^2 → V^2=v^2 → (4*u+3*Y-14*V)%5≠0) ∧
      6*(n:ℤ)+1=2*u^2+3*y^2+14*v^2) →
    ∃ z f m r : ℤ, 0 < f ∧ 0 < m ∧ m%4≠2 ∧ m≠3 ∧ m∣r^2+3 ∧
      6*(n:ℤ)+1=7*z^2+f^2*m

-- Inspired by the Jacobi-symbol step of ThreeSquares.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d15c0e31c36277801bb3b2f81789095bf05a198d/proofs/oeis-a003679.R2.H1.lean#L129-L178 (via LTS Wiki)
lemma auxPrime (M : ℕ) (hm : M % 6 = 1) :
    ∃ p t v g : ℤ, 0 < p ∧ p%84 = 55 ∧ (M:ℤ)*t = p+1 ∧ p*g=t*v^2+21 := by
  have hm' : 1 ≤ M := by omega
  have h55 : (56*M-1)%84 = 55 := by omega
  have cop : Nat.Coprime (56*M-1) (84*M) := by
    apply Nat.Coprime.mul_right
    · show Nat.gcd _ _ = 1
      rw [Nat.gcd_comm, Nat.gcd_rec, h55]
      decide
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨-1, 56, ?_⟩
    have e : ((56*M-1:ℕ):ℤ) = 56*M-1 := by omega
    rw [e]; ring
  obtain ⟨p,hp',hp,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 2 (by omega) cop
  have hp55 : p%84=55 := Eq.trans (hmod.of_dvd (dvd_mul_right _ _)) h55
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
  have h21 : J((21:ℤ) | p) = -1 := by
    have he : J((p:ℤ) | 21) = J(13 | 21) := jacobiSym.mod_left' (by omega)
    have he' := jacobiSym.quadratic_reciprocity_one_mod_four (a:=21) (by decide) hpo
    rw [he] at he'
    norm_num at he'
    exact he'.trans (by decide +kernel)
  have hj : J(-(21*(M:ℤ)) | p) = 1 := by
    rw [jacobiSym.neg _ hpo,χ₄_nat_three_mod_four hp4,jacobiSym.mul_left,h21,hJ]
    decide
  have := Fact.mk hp
  obtain ⟨r,hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one hj
  obtain ⟨v,rfl⟩ := ZMod.intCast_surjective r
  have hz : ((v^2+21*(M:ℤ):ℤ):ZMod p)=0 := by
    push_cast at hr ⊢
    rw [sq,← hr]; ring
  obtain ⟨s,hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
  obtain ⟨t,ht⟩ := hd
  have he : (M:ℤ)*t = (p:ℤ)+1 := by exact_mod_cast ht.symm
  refine ⟨p,t,v,(t:ℤ)*s-21,by omega,by omega,he,?_⟩
  linear_combination 21*he - (t:ℤ)*hs

/-- A lattice of determinant 21 whose adjugate represents the auxiliary prime. -/
lemma existence (M : ℕ) (hm : M % 6 = 1) :
    let m : ℤ := M
    let Q := fun a b c d e f x y z : ℤ =>
      a*x^2+b*y^2+c*z^2+2*(d*y*z+e*x*z+f*x*y)
    let dual := fun a b c d e f : ℤ =>
      Q (b*c-d^2) (a*c-e^2) (a*b-f^2) (e*f-a*d) (f*d-b*e) (d*e-c*f)
    let good := fun a b c d e f : ℤ =>
      (∀ x y z : ℤ, Q a b c d e f x y z ≤ 0 → x=0 ∧ y=0 ∧ z=0) ∧
      a*b*c+2*d*e*f-a*d^2-b*e^2-c*f^2=21 ∧
      (∃ x y z : ℤ, Q a b c d e f x y z=m) ∧
      (∃ X Y Z : ℤ, dual a b c d e f X Y Z%84=55)
    ∃ a b c d e f, good a b c d e f := by
  intro m Q dual good
  obtain ⟨p,t,v,g,hp,hp55,ht,hg⟩ := auxPrime M hm
  change m*t=p+1 at ht
  have hm' : 0 < m := by dsimp only [m]; omega
  refine ⟨m,t,g,0,-v,1,?_,?_,⟨1,0,0,?_⟩,0,0,1,?_⟩
  · intro X Y Z h
    have h0 := mul_nonpos_of_nonneg_of_nonpos (mul_pos hp hm').le h
    have H : p*m*Q m t g 0 (-v) 1 X Y Z =
        p*(m*X+Y-v*Z)^2+(p*Y+v*Z)^2+21*m*Z^2 := by
      dsimp only [Q]
      linear_combination (p*Y^2+v^2*Z^2)*ht + m*Z^2*hg
    rw [H] at h0
    have hZ : Z = 0 := by
      by_contra hz
      linarith only [h0, mul_pos (show 0 < 21*m by positivity) (sq_pos_of_ne_zero hz),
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
  · rw [← hp55]
    congr 1
    dsimp only [dual,Q]
    linear_combination ht

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d15c0e31c36277801bb3b2f81789095bf05a198d/proofs/arxiv-1906.02538.R1.H3.lean#L62-L217 (via LTS Wiki)
-- Credit to the cited source for Ternary.Form.bound (below),
-- and for the trace reduction argument. The latter is adapted here to six
-- explicit coefficients, determinant 21 and the single dual congruence.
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
lemma reduceLattice (m : ℤ) :
    let Q := fun a b c d e f x y z : ℤ =>
      a*x^2+b*y^2+c*z^2+2*(d*y*z+e*x*z+f*x*y)
    let dual := fun a b c d e f : ℤ =>
      Q (b*c-d^2) (a*c-e^2) (a*b-f^2) (e*f-a*d) (f*d-b*e) (d*e-c*f)
    let good := fun a b c d e f : ℤ =>
      (∀ x y z : ℤ, Q a b c d e f x y z ≤ 0 → x=0 ∧ y=0 ∧ z=0) ∧
      a*b*c+2*d*e*f-a*d^2-b*e^2-c*f^2=21 ∧
      (∃ x y z : ℤ, Q a b c d e f x y z=m) ∧
      (∃ X Y Z : ℤ, dual a b c d e f X Y Z%84=55)
    (∃ a b c d e f, good a b c d e f) →
    ∃ a b c d e f, good a b c d e f ∧ 0<a ∧ a≤b ∧ b≤c ∧
      2*|d|≤b ∧ 2*|e|≤a ∧ 2*|f|≤a ∧ a*b*c≤42 := by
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

/-- Restrict every diagonal entry of the adjugate at the two ramified odd primes. -/
lemma cofactor {p : ℤ} (hp : p%84=55) (h L k : ℤ)
    (he : h*p=L^2+21*k) : h%3 ≠ 2 ∧ h%7 ≠ 1 ∧ h%7 ≠ 2 ∧ h%7 ≠ 4 := by
  have h3 : h%3=(L%3)^2%3 := by
    apply Int.ModEq.eq
    calc
      h ≡ h*p [ZMOD 3] := by
        simpa using Int.ModEq.mul_left h (show 1 ≡ p [ZMOD 3] by unfold Int.ModEq; omega)
      _ ≡ L^2 [ZMOD 3] := by rw [he]; unfold Int.ModEq; omega
      _ ≡ (L%3)^2 [ZMOD 3] := ((Int.mod_modEq L _).pow _).symm
  have h7 : (-h)%7=(L%7)^2%7 := by
    apply Int.ModEq.eq
    calc
      -h ≡ h*p [ZMOD 7] := by
        simpa using Int.ModEq.mul_left h (show -1 ≡ p [ZMOD 7] by unfold Int.ModEq; omega)
      _ ≡ L^2 [ZMOD 7] := by rw [he]; unfold Int.ModEq; omega
      _ ≡ (L%7)^2 [ZMOD 7] := ((Int.mod_modEq L _).pow _).symm
  constructor
  · have : 0 ≤ L%3 := by omega
    have : L%3 ≤ 2 := by omega
    interval_cases L%3 <;> norm_num at h3 <;> omega
  have : 0 ≤ L%7 := by omega
  have : L%7 ≤ 6 := by omega
  interval_cases L%7 <;> norm_num at h7 <;> omega

-- Finite census of Gram matrices. The nested integer intervals follow the
-- implementation of Ternary.census.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d15c0e31c36277801bb3b2f81789095bf05a198d/proofs/arxiv-1906.02538.R1.H3.lean#L228-L252 (via LTS Wiki)
set_option maxHeartbeats 5500000 in
lemma census (a b c d e f x y z : ℤ)
    (ha : 0<a) (hab : a≤b) (hbc : b≤c)
    (hd : 2*|d|≤b) (he : 2*|e|≤a) (hf : 2*|f|≤a) (hB : a*b*c≤42)
    (hD : a*b*c+2*d*e*f-a*d^2-b*e^2-c*f^2=21)
    (hp : ((b*c-d^2)*x^2+(a*c-e^2)*y^2+(a*b-f^2)*z^2+
      2*((e*f-a*d)*y*z+(f*d-b*e)*x*z+(d*e-c*f)*x*y))%84=55) :
    b=3 ∧ d=0 ∧ f=0 ∧
      ((a=1 ∧ c=7 ∧ e=0) ∨ (a=2 ∧ c=4 ∧ (e=1 ∨ e= -1))) := by
  let ok := fun h : ℤ => decide (h%3 ≠ 2 ∧ h%7 ≠ 1 ∧ h%7 ≠ 2 ∧ h%7 ≠ 4)
  have h₁ : ok (b*c-d^2) = true := by
    apply decide_eq_true
    apply cofactor hp _ ((b*c-d^2)*x+(d*e-c*f)*y+(f*d-b*e)*z) (c*y^2-2*d*y*z+b*z^2)
    linear_combination (c*y^2-2*d*y*z+b*z^2)*hD
  have h₂ : ok (a*c-e^2) = true := by
    apply decide_eq_true
    apply cofactor hp _ ((a*c-e^2)*y+(e*f-a*d)*z+(d*e-c*f)*x) (a*z^2-2*e*z*x+c*x^2)
    linear_combination (a*z^2-2*e*z*x+c*x^2)*hD
  have h₃ : ok (a*b-f^2) = true := by
    apply decide_eq_true
    apply cofactor hp _ ((a*b-f^2)*z+(f*d-b*e)*x+(e*f-a*d)*y) (b*x^2-2*f*x*y+a*y^2)
    linear_combination (b*x^2-2*f*x*y+a*y^2)*hD
  let box := fun l u : ℤ => (List.range (u-l+1).toNat).map fun (i : ℕ) => l+(i:ℤ)
  have inside {l u x : ℤ} (h : l≤x) (h' : x≤u) : x ∈ box l u := by
    dsimp only [box]
    rw [List.mem_map]
    exact ⟨(x-l).toNat,by rw [List.mem_range]; omega,by omega⟩
  have hAll : ((box 1 3).all fun a => (box a 6).all fun b =>
      (box b (42/(a*b))).all fun c => (box (-(b/2)) (b/2)).all fun d =>
        (box (-(a/2)) (a/2)).all fun e => (box (-(a/2)) (a/2)).all fun f =>
          if a*b*c+2*d*e*f-a*d^2-b*e^2-c*f^2=21 ∧ ok (b*c-d^2) ∧
              ok (a*c-e^2) ∧ ok (a*b-f^2)
          then decide (b=3 ∧ d=0 ∧ f=0 ∧
            ((a=1 ∧ c=7 ∧ e=0) ∨ (a=2 ∧ c=4 ∧ (e=1 ∨ e= -1))))
          else true) = true := by
    dsimp only [box,ok]
    decide +kernel
  have hb := ha.trans_le hab
  have hc := hb.trans_le hbc
  have ha3 : a ≤ 3 := by
    by_contra! h
    have : (4:ℤ)*4*4 ≤ a*b*c := by gcongr <;> omega
    omega
  have hb6 : b ≤ 6 := by
    by_contra! h
    have : (1:ℤ)*7*7 ≤ a*b*c := by gcongr <;> omega
    omega
  have hc' : c ≤ 42/(a*b) := by
    rw [Int.le_ediv_iff_mul_le (by positivity),mul_comm]; exact hB
  have := abs_le.mp (show |d|≤b/2 by omega)
  have := abs_le.mp (show |e|≤a/2 by omega)
  have := abs_le.mp (show |f|≤a/2 by omega)
  simp only [List.all_eq_true] at hAll
  have h := hAll a (inside ha ha3) b (inside hab hb6) c (inside hbc hc')
    d (inside (by omega) (by omega)) e (inside (by omega) (by omega))
    f (inside (by omega) (by omega))
  rw [if_pos ⟨hD,h₁,h₂,h₃⟩] at h
  exact of_decide_eq_true h

/-- Every positive integer congruent to one modulo six lies in one of
the two classes. The first coordinate is still allowed to vanish here. -/
theorem twoClasses (M : ℕ) (hm : M%6=1) :
    (∃ x y z : ℤ, (M:ℤ) = x^2+3*y^2+7*z^2) ∨
    (∃ x y z : ℤ, (M:ℤ) = 2*x^2+3*y^2+4*z^2+2*x*z) := by
  obtain ⟨a,b,c,d,e,f,⟨_,hD,⟨x,y,z,h⟩,X,Y,Z,hp⟩,ha,hab,hbc,hd,he,hf,hB⟩ :=
    reduceLattice M (existence M hm)
  obtain ⟨rfl,rfl,rfl,⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl|rfl⟩⟩ :=
    census a b c d e f X Y Z ha hab hbc hd he hf hB hD hp
  · exact Or.inl ⟨x,y,z,by rw [← h]; ring⟩
  · exact Or.inr ⟨x,y,z,by rw [← h]; ring⟩
  · exact Or.inr ⟨x,y,-z,by rw [← h]; ring⟩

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

set_option maxHeartbeats 900000 in
lemma firstClass (m : ℤ) (hm : m%6=1)
    (no : ¬ ∃ X Y Z : ℤ, X≠0 ∧ m=X^2+3*Y^2+7*Z^2)
    (x y z : ℤ) (h : m=x^2+3*y^2+7*z^2) :
    m%8=7 ∧ m%7≠0 ∧
    ∃ Y w : ℤ, Y%2=1 ∧ w%2=1 ∧ Y%7≠0 ∧ w%3≠0 ∧
      w%11≠0 ∧ (Y-w)%11≠0 ∧ (Y+w)%11≠0 ∧ m=3*Y^2+28*w^2 := by
  have hx : x=0 := by
    by_contra hn
    exact no ⟨x,y,z,hn,h⟩
  subst x
  simp at h
  have hy : y%2=1 := by
    have : y≠0 := by
      rintro rfl
      have hz : z≠0 := by rintro rfl; simp at h; omega
      exact no ⟨2*z,z,0,by omega,by rw [h]; ring⟩
    by_contra hn
    obtain ⟨r,rfl⟩ : ∃ r : ℤ, y=2*r := ⟨y/2,by omega⟩
    exact no ⟨3*r,r,z,by omega,by rw [h]; ring⟩
  have hz := (squareParity z).1
  have hy4 := (squareParity y).1
  obtain ⟨w,rfl⟩ : ∃ w : ℤ, z=2*w := ⟨z/2,by omega⟩
  have h0 : m=3*y^2+28*w^2 := by rw [h]; ring
  have hw3 : w%3≠0 := by have := squareThree w; split at this <;> omega
  have hw : w%2=1 := by
    by_contra hn
    obtain ⟨r,rfl⟩ : ∃ r : ℤ, w=2*r := ⟨w/2,by omega⟩
    exact no ⟨7*r,y,3*r,by omega,by rw [h0]; ring⟩
  have hy7 : y%7≠0 := by
    intro he
    obtain ⟨r,rfl⟩ : ∃ r : ℤ, y=7*r := ⟨y/7,by omega⟩
    exact no ⟨6*r-4*w,-4*r-2*w,-3*r,by omega,by rw [h0]; ring⟩
  have hm7 : m%7≠0 := by
    intro he
    have : (7:ℤ) ∣ y^2 := by rw [Int.dvd_iff_emod_eq_zero]; omega
    exact hy7 (Int.dvd_iff_emod_eq_zero.mp
      ((show Prime (7:ℤ) by norm_num).dvd_of_dvd_pow this))
  have hm8 : m%8=7 := by
    have := (squareParity y).2 hy
    have := (squareParity w).2 hw
    omega
  have aux (W : ℤ) (he : m=3*y^2+28*W^2) : (y-W)%11≠0 := by
    intro hn
    obtain ⟨r,hr⟩ : ∃ r : ℤ, y=11*r+W := ⟨(y-W)/11,by omega⟩
    exact no ⟨6*r-2*W,-5*r-3*W,-6*r,by omega,by rw [he,hr]; ring⟩
  refine ⟨hm8,hm7,y,w,hy,hw,hy7,hw3,?_,aux w h0,?_,h0⟩
  · intro hw11
    obtain ⟨r,rfl⟩ : ∃ r : ℤ, w=11*r := ⟨w/11,by omega⟩
    exact no ⟨56*r,y,6*r,by omega,by rw [h0]; ring⟩
  · simpa using aux (-w) (by rw [h0]; ring)

/-- The second class when no transformation yields the first class with
nonzero leading coordinate. First try the two changes of denominator 2. -/
lemma toDiagonal (m : ℤ) (hm : m%6=1)
    (no : ¬ ∃ X Y Z : ℤ, X≠0 ∧ m=X^2+3*Y^2+7*Z^2)
    (x y z : ℤ) (h : m=2*x^2+3*y^2+4*z^2+2*x*z)
    (failure : ¬(m%8=7 ∧ m%7≠0 ∧
      ∃ Y w : ℤ, Y%2=1 ∧ w%2=1 ∧ Y%7≠0 ∧ w%3≠0 ∧
        w%11≠0 ∧ (Y-w)%11≠0 ∧ (Y+w)%11≠0 ∧ m=3*Y^2+28*w^2)) :
    ∃ u v : ℤ, (u+v)%2=1 ∧ m=2*u^2+3*y^2+14*v^2 := by
  have hx : x%2=1 := by
    by_contra hn
    obtain ⟨r,rfl⟩ : ∃ r : ℤ, x=2*r := ⟨x/2,by omega⟩
    exact failure (firstClass m hm no (r+2*z) y r (by rw [h]; ring))
  obtain ⟨v,rfl⟩ : ∃ v : ℤ, z=2*v := by
    by_cases hz : z%2=0
    · exact ⟨z/2,by omega⟩
    obtain ⟨r,hr⟩ : ∃ r : ℤ, x=2*r-z := ⟨(x+z)/2,by omega⟩
    exact (failure (firstClass m hm no (r-2*z) y r (by rw [h,hr]; ring))).elim
  exact ⟨x+v,v,by omega,by rw [h]; ring⟩

set_option maxHeartbeats 1000000 in
lemma secondClass (m : ℤ) (hm : m%6=1)
    (no : ¬ ∃ X Y Z : ℤ, X≠0 ∧ m=X^2+3*Y^2+7*Z^2)
    (u v y : ℤ) (ho : (u+v)%2=1) (h : m=2*u^2+3*y^2+14*v^2) :
    m%4=1 ∧ m%7≠0 ∧ y%2=1 ∧ u%3≠0 ∧ v%3≠0 ∧
      ∀ Y V : ℤ, Y^2=y^2 → V^2=v^2 → (4*u+3*Y-14*V)%5≠0 := by
  have pu := (squareParity u).1
  have pv := (squareParity v).1
  have py := (squareParity y).1
  have hm4 : m%4=1 := by omega
  have no1 (X Y Z : ℤ) (he : m=X^2+3*Y^2+7*Z^2) : False := by
    have := (firstClass m hm no X Y Z he).1
    omega
  have jump7 (Y : ℤ) (hY : Y^2=y^2) (hc : (Y+2*u)%7=0) : False := by
    obtain ⟨r,hr⟩ : ∃ r : ℤ, Y=7*r-2*u := ⟨(Y+2*u)/7,by omega⟩
    apply no1 (9*r-2*u-2*v) (r-u-v) (3*r-u+v)
    rw [h,← hY,hr]
    ring
  have h7 : m%7≠0 := by
    intro he
    have hD : (7:ℤ) ∣ (y+2*u)*(y-2*u) := by
      rw [show (y+2*u)*(y-2*u)=y^2-4*u^2 by ring,Int.dvd_iff_emod_eq_zero]
      omega
    rcases (show Prime (7:ℤ) by norm_num).dvd_or_dvd hD with h'|h'
    · exact jump7 y rfl (Int.dvd_iff_emod_eq_zero.mp h')
    · exact jump7 (-y) (by ring) (by rw [Int.dvd_iff_emod_eq_zero] at h'; omega)
  have tu := squareThree u
  have tv := squareThree v
  have t : u%3≠0 ∧ v%3≠0 := by split at tu <;> split at tv <;> omega
  refine ⟨hm4,h7,by omega,t.1,t.2,?_⟩
  intro Y V hY hV h5
  obtain ⟨r,hr⟩ : ∃ r : ℤ, u=5*r+3*Y+V := ⟨(u-3*Y-V)/5,by omega⟩
  apply no1 (4*r+3*Y-2*V) (-3*r-2*Y-2*V) (-r)
  rw [h,← hY,← hV,hr]
  ring

/-- A local obstruction to any failure of the positive-coordinate assertion. -/
theorem alternatives (M : ℕ) (hm : M%6=1)
    (no : ¬ ∃ X Y Z : ℤ, X≠0 ∧ (M:ℤ)=X^2+3*Y^2+7*Z^2) :
    let m : ℤ := M
    (m%8=7 ∧ m%7≠0 ∧
      ∃ Y w : ℤ, Y%2=1 ∧ w%2=1 ∧ Y%7≠0 ∧ w%3≠0 ∧
        w%11≠0 ∧ (Y-w)%11≠0 ∧ (Y+w)%11≠0 ∧ m=3*Y^2+28*w^2) ∨
    (m%4=1 ∧ m%7≠0 ∧
      ∃ u v y : ℤ, (u+v)%2=1 ∧ y%2=1 ∧ u%3≠0 ∧ v%3≠0 ∧
        (∀ Y V : ℤ, Y^2=y^2 → V^2=v^2 → (4*u+3*Y-14*V)%5≠0) ∧
        m=2*u^2+3*y^2+14*v^2) := by
  intro m
  have he : m%6=1 := by dsimp only [m]; omega
  rcases twoClasses M hm with ⟨x,y,z,h⟩|⟨x,y,z,h⟩
  · exact Or.inl (firstClass m he no x y z h)
  apply or_iff_not_imp_left.mpr
  intro fail
  obtain ⟨u,v,ho,hq⟩ := toDiagonal m he no x y z h fail
  obtain ⟨hm4,hm7,hy,hu,hv,h5⟩ := secondClass m he no u v y ho hq
  exact ⟨hm4,hm7,u,v,y,ho,hy,hu,hv,h5,hq⟩

/-- In particular this proves two infinite progressions unconditionally. -/
theorem positive (M : ℕ) (hm : M%6=1) (hs : M%8=3 ∨ M%7=0) :
    ∃ X Y Z : ℤ, X≠0 ∧ (M:ℤ)=X^2+3*Y^2+7*Z^2 := by
  by_contra he
  rcases alternatives M hm he with ⟨h,k,_⟩|⟨h,k,_⟩ <;> omega

-- A kernel bitset table. Start with positive squares only, then translate
-- first by 3*y^2 and finally by 7*z^2. The geometric mask selects 6*n+1.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 5000000 in
lemma checked :
    let S := (List.range 1260).foldr (fun i b => (1 <<< (i+1)^2) ||| b) (0:ℕ)
    let B := (List.range 730).foldr (fun i b => (S <<< (3*i^2)) ||| b) (0:ℕ)
    let H := (List.range 480).foldr (fun i b => (B <<< (7*i^2)) ||| b) (0:ℕ)
    let mask := (List.range 18).foldl (fun b i => b ||| (b <<< (6*2^i))) ((1:ℕ) <<< 1)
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
    ∃ X Y Z : ℤ, X≠0 ∧ 6*(n:ℤ)+1=X^2+3*Y^2+7*Z^2 := by
  let S := (List.range 1260).foldr (fun i b => (1 <<< (i+1)^2) ||| b) (0:ℕ)
  let B := (List.range 730).foldr (fun i b => (S <<< (3*i^2)) ||| b) (0:ℕ)
  let H := (List.range 480).foldr (fun i b => (B <<< (7*i^2)) ||| b) (0:ℕ)
  let mask := (List.range 18).foldl (fun b i => b ||| (b <<< (6*2^i))) ((1:ℕ) <<< 1)
  have hmask : H &&& mask = mask := checked
  have h := congrArg (fun b => Nat.testBit b (6*n+1)) hmask
  change (H &&& mask).testBit (6*n+1) = mask.testBit (6*n+1) at h
  have hbit : mask.testBit (6*n+1)=true := allNormBits 6 1 18 n (by norm_num;omega)
  rw [Nat.testBit_and,hbit,Bool.and_true] at h
  obtain ⟨z,_,t,ht,hB⟩ := (unionShift (List.range 480) (fun i => 7*i^2) B _).mp h
  obtain ⟨y,_,s,hs,hS⟩ := (unionShift (List.range 730) (fun i => 3*i^2) S _).mp hB
  obtain ⟨x,_,hx⟩ := (bitUnion (List.range 1260) (fun i => (i+1)^2) _).mp hS
  refine ⟨(x:ℤ)+1,y,z,by omega,?_⟩
  have h0 : 6*n+1=(x+1)^2+3*y^2+7*z^2 := by rw [hx,hs,ht]
  exact_mod_cast h0

-- For the remaining binary question use Gauss reduction, keeping the
-- primitive represented vector and the parity type. For determinant 3
-- or 7 only one reduced odd form occurs.
set_option maxHeartbeats 900000 in
lemma binaryReduction (D : ℤ) (hD : D=3 ∨ D=7) (a b c s t u v m : ℤ)
    (ha : 0<a) (disc : a*c=b^2+D) (par : a%2=1 ∨ c%2=1)
    (prim : s*v-t*u=1) (val : m=a*s^2+2*b*s*t+c*t^2) :
    ∃ X Y U V : ℤ, X*V-Y*U=1 ∧ m=X^2+D*Y^2 := by
  let k := (2*b+a)/(2*a)
  let r := b-a*k
  let d := c-2*b*k+a*k^2
  have hdiv : 2*b+a=(2*b+a)%(2*a)+2*a*k := (Int.emod_add_mul_ediv _ _).symm
  rw [mul_assoc] at hdiv
  have h0 := Int.emod_nonneg (2*b+a) (by omega : 2*a≠0)
  have h1 := Int.emod_lt_of_pos (2*b+a) (by omega : 0<2*a)
  have hr : -a≤2*r ∧ 2*r≤a := by dsimp only [r]; omega
  have e : d*a=r^2+D := by dsimp only [r,d];linear_combination disc
  have dpos : 0<d := by nlinarith only [ha,e,sq_nonneg r,show 0<D by omega]
  have value : m=a*(s+k*t)^2+2*r*(s+k*t)*t+d*t^2 := by
    dsimp only [r,d];linear_combination val
  have pd : d%2=1 ∨ a%2=1 := by
    by_cases hp : a%2=1
    · exact Or.inr hp
    obtain ⟨i,hi⟩ : ∃ i : ℤ, a=2*i := ⟨a/2,by omega⟩
    have eq : d=c+2*(i*k^2-b*k) := by dsimp only [d];rw [hi];ring
    omega
  by_cases small : d<a
  · exact binaryReduction D hD d r a t (s+k*t) (-v) (-u-k*v) m dpos e pd
      (by linear_combination prim) (by linear_combination value)
  have al : a≤3 := by
    have := mul_nonneg (sub_nonneg.mpr hr.2) (show 0≤a+2*r by omega)
    by_contra! bad
    nlinarith only [this,e,bad,small,show D≤7 by omega]
  have reduced : a=1 ∧ r=0 ∧ d=D := by
    have lo : -1≤r := by omega
    have hi : r≤1 := by omega
    rcases hD with rfl|rfl <;> interval_cases r <;> interval_cases a <;> norm_num at e ⊢ <;> omega
  obtain ⟨he,hr',hd⟩ := reduced
  refine ⟨s+k*t,t,u+k*v,v,by linear_combination prim,?_⟩
  rw [he,hr',hd] at value
  linear_combination value
termination_by a.toNat
decreasing_by
  change d.toNat < a.toNat
  omega

lemma fromRoot (m r : ℤ) (hm : 0 < m) (h4 : m%4≠2) (h3 : m≠3) (root : m∣r^2+3) :
    ∃ x y : ℤ, x≠0 ∧ m=x^2+3*y^2 := by
  obtain ⟨c,hc⟩ := root
  have hpar : m%2=1 ∨ c%2=1 := by
    by_contra h
    obtain ⟨s,hs⟩ : ∃ s : ℤ, m=4*s := ⟨m/4,by omega⟩
    obtain ⟨t,ht⟩ : ∃ t : ℤ, c=2*t := ⟨c/2,by omega⟩
    have he : r^2+3=8*(s*t) := by rw [hc,hs,ht];ring
    obtain ⟨h₁,h₂⟩ := squareParity r
    omega
  obtain ⟨x,y,u,v,hd,hxy⟩ := binaryReduction 3 (Or.inl rfl) m r c 1 0 0 1 m hm hc.symm hpar
    (by decide) (by ring)
  refine ⟨x,y,?_,hxy⟩
  rintro rfl
  have hy : y∣1 := ⟨-u,by linear_combination -hd⟩
  have hy1 := Int.natAbs_le_of_dvd_ne_zero hy (by decide)
  have : y ≠ 0 := by rintro rfl; norm_num at hy
  rcases (show y=1 ∨ y= -1 by omega) with rfl|rfl <;> norm_num at hxy <;> omega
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

/-- The congruence at 4 keeps the right parity type. Excluding m=3
is exact for a primitive vector with nonzero first coordinate. -/
theorem remainderCriterion (N : ℤ) :
    (∃ x y : ℤ, x≠0 ∧ N=x^2+3*y^2) ↔
    ∃ f m r : ℤ, 0 < f ∧ 0 < m ∧ m%4≠2 ∧ m≠3 ∧ m∣r^2+3 ∧ N=f^2*m := by
  constructor
  · rintro ⟨x,y,hx,h⟩
    obtain ⟨d,X,Y,U,V,hd,rfl,rfl,hdet⟩ := strip x y (Or.inl hx)
    have hn : X≠0 := by rintro rfl; simp at hx
    refine ⟨d,X^2+3*Y^2,X*U+3*Y*V,hd,by positivity,?_,?_,
      ⟨U^2+3*V^2,?_⟩,by rw [h];ring⟩
    · have := (squareParity X).1
      have := (squareParity Y).1
      rcases (show X%2=0 ∨ X%2=1 by omega) with tx|tx <;>
        rcases (show Y%2=0 ∨ Y%2=1 by omega) with ty|ty <;> omega
    · intro h3
      have : Y=0 := by
        by_contra hn'
        nlinarith only [sq_pos_of_ne_zero hn,sq_pos_of_ne_zero hn',h3]
      subst Y
      have := (squareParity X).1
      norm_num at h3
      omega
    · linear_combination -3*(X*V-Y*U+1)*hdet
  · rintro ⟨f,m,r,hf,hm,h4,h3,hr,rfl⟩
    obtain ⟨x,y,hx,h⟩ := fromRoot m r hm h4 h3 hr
    exact ⟨f*x,f*y,mul_ne_zero hf.ne' hx,by rw [h];ring⟩

/-- A split prime dividing either axis coordinate gives a nontrivial
rotation in the respective binary plane. -/
lemma splitPrime (D p : ℕ) (hp : p.Prime) (hp2 : p%2=1)
    (cls : (D=3 ∧ p%3=1) ∨ (D=7 ∧ (p%7=1 ∨ p%7=2 ∨ p%7=4))) :
    ∃ X Y : ℤ, X≠0 ∧ Y≠0 ∧ (p:ℤ)=X^2+D*Y^2 := by
  have hd4 : D%4=3 := by omega
  have hD : (D:ℤ)=3 ∨ (D:ℤ)=7 := by omega
  have hne : p≠D := by omega
  have hpo : Odd p := Nat.odd_iff.mpr hp2
  have hJ : J((p:ℤ) | D)=1 := by
    suffices J((p:ℤ) | D)=J(((p%D:ℕ):ℤ) | D) by
      rw [this]
      rcases cls with ⟨rfl,h3⟩|⟨rfl,h7|h7|h7⟩
      · rw [h3]; decide +kernel
      all_goals rw [h7]; decide +kernel
    exact jacobiSym.mod_left' (by rw [Int.natCast_emod];simp)
  have hj : J(-(D:ℤ) | p)=1 := by
    have h := jacobiSym.quadratic_reciprocity_if (a:=D) (b:=p) (by omega) (by omega)
    rw [jacobiSym.neg _ hpo,← h,hJ]
    rcases (show p%4=1 ∨ p%4=3 by omega) with h4|h4
    · simp [h4,χ₄_nat_one_mod_four h4]
    · simp [h4,hd4,χ₄_nat_three_mod_four h4]
  have := Fact.mk hp
  obtain ⟨r,hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one hj
  obtain ⟨v,rfl⟩ := ZMod.intCast_surjective r
  have hz : ((v^2+(D:ℤ):ℤ):ZMod p)=0 := by
    push_cast at hr ⊢
    rw [sq,← hr]; ring
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
  have hp1 := hp.one_lt
  obtain ⟨X,Y,U,V,hd,hxy⟩ := binaryReduction D hD p v c 1 0 0 1 p
    (by omega) hc.symm (Or.inl (by omega)) (by decide) (by ring)
  have unit (d : ℤ) (hu : d∣1) : d^2=1 := by
    have hn := Int.natAbs_le_of_dvd_ne_zero hu (by decide)
    have : d ≠ 0 := by rintro rfl; norm_num at hu
    rcases (show d=1 ∨ d= -1 by omega) with rfl|rfl <;> norm_num
  refine ⟨X,Y,?_,?_,hxy⟩
  · rintro rfl
    rw [unit Y ⟨-U,by linear_combination -hd⟩] at hxy
    simp at hxy
    omega
  · rintro rfl
    rw [unit X ⟨V,by linear_combination -hd⟩] at hxy
    simp at hxy
    omega

lemma noSplitAxis (m y w : ℤ) (hy : y%2=1) (hw : w%2=1)
    (h : m=3*y^2+28*w^2)
    (no : ¬ ∃ X Y Z : ℤ, X≠0 ∧ m=X^2+3*Y^2+7*Z^2) :
    (∀ p : ℕ, p.Prime → (p:ℤ)∣y → p%3≠1) ∧
    (∀ p : ℕ, p.Prime → (p:ℤ)∣w → p%7≠1 ∧ p%7≠2 ∧ p%7≠4) := by
  have odd (p : ℕ) (hp : p.Prime) (t : ℤ) (ht : ((p:ℤ)*t)%2=1) : p%2=1 := by
    rcases hp.eq_two_or_odd with rfl|ho
    · norm_num at ht
    · exact ho
  constructor
  · rintro p hp ⟨t,rfl⟩ cls
    obtain ⟨X,Y,hx,hY,hn⟩ := splitPrime 3 p hp (odd p hp t hy) (Or.inl ⟨rfl,cls⟩)
    have ht : t≠0 := by rintro rfl; simp at hy
    norm_num at hn
    exact no ⟨6*X*Y*t,(X^2-3*Y^2)*t,2*w,mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by decide) hx) hY) ht,by rw [h,hn];ring⟩
  · rintro p hp ⟨t,rfl⟩
    by_contra hn
    obtain ⟨X,Y,hx,hY,he⟩ := splitPrime 7 p hp (odd p hp t hw)
      (Or.inr ⟨rfl,by omega⟩)
    have ht : t≠0 := by rintro rfl; simp at hw
    norm_num at he
    exact no ⟨28*X*Y*t,y,2*(X^2-7*Y^2)*t,mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by decide) hx) hY) ht,by rw [h,he];ring⟩

/-- A binary 2,3 representation of a positive integer can be chosen
primitive at 5. If both coordinates vanish modulo 5, divide out 25 and
use the two transforms of multiplier 25 on the smaller integer. -/
lemma primitiveAtFive (N : ℤ) (hN : 0 < N)
    (rep : ∃ u y : ℤ, N=2*u^2+3*y^2)
    (bad : ∀ u y : ℤ, N=2*u^2+3*y^2 → u%5=0 ∧ y%5=0) : False := by
  obtain ⟨u,y,h⟩ := rep
  obtain ⟨hu,hy⟩ := bad u y h
  obtain ⟨a,rfl⟩ : ∃ a : ℤ, u=5*a := ⟨u/5,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b : ℤ, y=5*b := ⟨y/5,by omega⟩
  have he : N=25*(2*a^2+3*b^2) := by rw [h]; ring
  refine primitiveAtFive (2*a^2+3*b^2) (by omega) ⟨a,b,rfl⟩ ?_
  intro A B hab
  have h₁ := (bad (A+6*B) (4*A-B) (by rw [he,hab]; ring)).1
  have h₂ := (bad (A-6*B) (4*A+B) (by rw [he,hab]; ring)).1
  omega
termination_by N.toNat
decreasing_by
  omega

set_option maxHeartbeats 850000 in
lemma fiveTest (u y v : ℤ)
    (cls : (2*u^2+3*y^2+14*v^2)%5=1 ∨ (2*u^2+3*y^2+14*v^2)%5=4)
    (skip : ∀ Y V : ℤ, Y^2=y^2 → V^2=v^2 → (4*u+3*Y-14*V)%5≠0) :
    u%5=0 ∧ y%5=0 := by
  have small : ∀ a b c : Fin 5,
      let x : ℤ := a.val
      let t : ℤ := b.val
      let z : ℤ := c.val
      ((2*x^2+3*t^2+14*z^2)%5=1 ∨ (2*x^2+3*t^2+14*z^2)%5=4) →
      (4*x+3*t-14*z)%5≠0 → (4*x+3*t+14*z)%5≠0 →
      (4*x-3*t-14*z)%5≠0 → (4*x-3*t+14*z)%5≠0 → x=0 ∧ t=0 := by
    decide +kernel
  have H (a b c : ℤ) (ha : a=u%5) (hb : b=y%5) (hc : c=v%5) :
      a=0 ∧ b=0 := by
    obtain ⟨i,hi⟩ : ∃ i : Fin 5, (i.val:ℤ)=a := ⟨⟨a.toNat,by omega⟩,by simp;omega⟩
    obtain ⟨j,hj⟩ : ∃ j : Fin 5, (j.val:ℤ)=b := ⟨⟨b.toNat,by omega⟩,by simp;omega⟩
    obtain ⟨k,hk⟩ : ∃ k : Fin 5, (k.val:ℤ)=c := ⟨⟨c.toNat,by omega⟩,by simp;omega⟩
    have f := small i j k
    dsimp only at f
    rw [hi,hj,hk,ha,hb,hc] at f
    have eq := ((((Int.mod_modEq u 5).pow 2).mul_left 2).add
      (((Int.mod_modEq y 5).pow 2).mul_left 3) |>.add
      (((Int.mod_modEq v 5).pow 2).mul_left 14)).eq
    have p := skip y v rfl rfl
    have q := skip y (-v) rfl (by ring)
    have r := skip (-y) v (by ring) rfl
    have s := skip (-y) (-v) (by ring) (by ring)
    rw [ha,hb]
    apply f
    · rw [eq];exact cls
    all_goals omega
  exact H _ _ _ rfl rfl rfl

lemma fiveExclusion (m : ℤ) (hm : m%6=1) (hm4 : m%4=1)
    (no : ¬ ∃ X Y Z : ℤ, X≠0 ∧ m=X^2+3*Y^2+7*Z^2)
    (u v y : ℤ) (hy : y%2=1) (h : m=2*u^2+3*y^2+14*v^2) :
    m%5≠1 ∧ m%5≠4 := by
  by_contra h5
  apply primitiveAtFive (2*u^2+3*y^2) (by
    have h0 : y≠0 := by omega
    nlinarith only [sq_pos_of_ne_zero h0,sq_nonneg u]) ⟨u,y,rfl⟩
  intro U Y hN
  have hq : m=2*U^2+3*Y^2+14*v^2 := by rw [h,hN]
  have ho : (U+v)%2=1 := by
    have := (squareParity U).1
    have := (squareParity Y).1
    have := (squareParity v).1
    omega
  obtain ⟨_,_,_,_,_,skip⟩ := secondClass m hm no U v Y ho hq
  exact fiveTest U Y v (by rw [← hq];omega) skip

-- The axis problem at 5 uses a different binary form. The norm-25
-- transform takes (A,B) to (A+12B,2A-B), with square 25 times the
-- identity. It preserves distinctness of first squares for primitive lifts.
lemma liftDistinct (A B C D : ℤ) (h : A^2+6*B^2=C^2+6*D^2)
    (hu : (A+12*B)%5≠0) (hd : C^2≠A^2) : (C+12*D)^2≠(A+12*B)^2 := by
  intro he
  have he' : (2*C-D)^2=(2*A-B)^2 := by
    linarith only [h,he]
  rw [sq_eq_sq_iff_eq_or_eq_neg] at he he'
  apply hd
  rw [sq_eq_sq_iff_eq_or_eq_neg]
  rcases he with e|e <;> rcases he' with f|f <;> omega

lemma oddSix (N u t : ℤ) (h8 : N%8=7) (h : N=u^2+6*t^2) :
    u%2=1 ∧ t%2=1 := by
  obtain ⟨hu,hu'⟩ := squareParity u
  obtain ⟨ht,ht'⟩ := squareParity t
  omega

set_option maxHeartbeats 1100000 in
lemma nonuniqueFive (N u t : ℤ) (h8 : N%8=7) (h3 : N%3=1) (h5 : N%5=0)
    (h : N=u^2+6*t^2) (hu : u%5≠0) :
    ∃ a b : ℤ, N=a^2+6*b^2 ∧ a%5≠0 ∧ a^2≠u^2 := by
  have pd : (5:ℤ)∣(u+2*t)*(u-2*t) := by
    rw [Int.dvd_iff_emod_eq_zero,show (u+2*t)*(u-2*t)=N-10*t^2 by rw [h];ring]
    omega
  obtain ⟨T,hT,hc⟩ : ∃ T : ℤ, N=u^2+6*T^2 ∧ (u+2*T)%5=0 := by
    rcases (show Prime (5:ℤ) by norm_num).dvd_or_dvd pd with pd|pd
    · exact ⟨t,h,Int.dvd_iff_emod_eq_zero.mp pd⟩
    · exact ⟨-t,by rw [h];ring,by rw [Int.dvd_iff_emod_eq_zero] at pd;omega⟩
  obtain ⟨U,hU⟩ : ∃ U : ℤ, 5*U=u+12*T := ⟨(u+12*T)/5,by omega⟩
  obtain ⟨V,hV⟩ : ∃ V : ℤ, 5*V=2*u-T := ⟨(2*u-T)/5,by omega⟩
  have H : N=U^2+6*V^2 := by
    linarith only [hT,congrArg (fun x => x^2) hU,congrArg (fun x => x^2) hV]
  by_cases prim : U%5≠0
  · refine ⟨U,V,H,prim,?_⟩
    have ho := (oddSix N u T h8 hT).1
    have hs := squareThree u
    intro e
    rw [sq_eq_sq_iff_eq_or_eq_neg] at e
    split at hs <;> omega
  obtain ⟨A,rfl⟩ : ∃ A : ℤ, U=5*A := ⟨U/5,by omega⟩
  have hV5 : V%5=0 := by
    have he : (5:ℤ)∣V^2 := by
      rw [Int.dvd_iff_emod_eq_zero]
      rw [mul_pow] at H
      norm_num at H
      omega
    exact Int.dvd_iff_emod_eq_zero.mp ((show Prime (5:ℤ) by norm_num).dvd_of_dvd_pow he)
  obtain ⟨B,rfl⟩ : ∃ B : ℤ, V=5*B := ⟨V/5,by omega⟩
  have hu' : u=A+12*B := by omega
  have he : N=25*(A^2+6*B^2) := by rw [H]; ring
  have he8 : (A^2+6*B^2)%8=7 := by omega
  obtain ⟨hA,hB⟩ := oddSix _ _ _ he8 rfl
  by_cases prim' : (A-12*B)%5≠0
  · refine ⟨A-12*B,2*A+B,by rw [he];ring,prim',?_⟩
    rw [hu',ne_eq,sq_eq_sq_iff_eq_or_eq_neg]
    omega
  have ha5 : A%5≠0 := by omega
  have hsmall : (A^2+6*B^2)%5=0 := by
    obtain ⟨i,hi⟩ : ∃ i : ℤ, A=5*i+2*B := ⟨(A-2*B)/5,by omega⟩
    rw [show A^2+6*B^2=5*(5*i^2+4*i*B+2*B^2) by rw [hi];ring]
    omega
  obtain ⟨C,D,hCD,hC,hCA⟩ :=
    nonuniqueFive (A^2+6*B^2) A B he8 (by omega) hsmall rfl ha5
  obtain ⟨E,hCE,hE⟩ : ∃ E : ℤ, A^2+6*B^2=C^2+6*E^2 ∧ (C+12*E)%5≠0 := by
    by_cases h0 : (C+12*D)%5≠0
    · exact ⟨D,hCD,h0⟩
    · exact ⟨-D,by rw [hCD];ring,by omega⟩
  refine ⟨C+12*E,2*C-E,by rw [he,hCE];ring,hE,?_⟩
  rw [hu']
  exact liftDistinct A B C E hCE (by omega) hCA
termination_by N.toNat
decreasing_by
  have : 0 ≤ A^2+6*B^2 := by positivity
  omega

lemma unitFive (x : ℤ) (hx : x%5≠0) : x^2%5=1 ∨ x^2%5=4 := by
  have h := ((Int.mod_modEq x 5).pow 2).eq
  have : 0≤x%5 := by omega
  have : x%5≤4 := by omega
  generalize e : x%5=t at *
  interval_cases t <;> norm_num at h <;> omega

/-- With no positive leading coordinate, any available change of
denominator 5 places the binary pair on one particular affine line. -/
lemma forcedLine (m u t v : ℤ) (_hm : m%6=1)
    (no : ¬ ∃ X Y Z : ℤ, X≠0 ∧ m=X^2+3*Y^2+7*Z^2)
    (hu : u%2=1) (hv : v%2=1) (he : 2*m=u^2+6*t^2+7*v^2)
    (hc : (2*u+3*t-7*v)%5=0) : 2*u+3*t=7*v ∧ (u+v)%4=0 := by
  obtain ⟨X,hX⟩ : ∃ X : ℤ, 5*X=2*u+3*t-7*v := ⟨(2*u+3*t-7*v)/5,by omega⟩
  obtain ⟨Y,hY⟩ : ∃ Y : ℤ, 10*Y= -3*u-2*t-7*v := ⟨(-3*u-2*t-7*v)/10,by omega⟩
  obtain ⟨Z,hZ⟩ : ∃ Z : ℤ, 10*Z= -u+6*t+v := ⟨(-u+6*t+v)/10,by omega⟩
  have H : m=X^2+3*Y^2+7*Z^2 := by
    linarith only [he,congrArg (fun a => a^2) hX,
      congrArg (fun a => a^2) hY,congrArg (fun a => a^2) hZ]
  have h0 : X=0 := by by_contra h;exact no ⟨X,Y,Z,h,H⟩
  subst X
  have odd : Y%2=1 := by
    by_contra hn
    obtain ⟨k,rfl⟩ : ∃ k : ℤ,Y=2*k := ⟨Y/2,by omega⟩
    by_cases hk : k=0
    · subst k
      have hz : Z≠0 := by rintro rfl;norm_num at H;omega
      exact no ⟨2*Z,Z,0,by omega,by rw [H];ring⟩
    exact no ⟨3*k,k,Z,by omega,by rw [H];ring⟩
  omega

lemma chooseFive (m a b v : ℤ) (he : 2*m=a^2+6*b^2+7*v^2)
    (cls : m%5=1 ∨ m%5=4) (ha : a%5≠0) :
    ∃ A B : ℤ, A^2=a^2 ∧ B^2=b^2 ∧ (2*A+3*B-7*v)%5=0 := by
  have h : (2*a^2+3*(2*b)^2+14*v^2)%5=1 ∨ (2*a^2+3*(2*b)^2+14*v^2)%5=4 := by
    rw [show 2*a^2+3*(2*b)^2+14*v^2=4*m by linear_combination -2*he]
    omega
  by_contra h0
  apply ha
  apply (fiveTest a (2*b) v h ?_).1
  intro Y V hY hV hC
  rw [sq_eq_sq_iff_eq_or_eq_neg] at hY hV
  rcases hY with e|e <;> rcases hV with f|f
  · exact h0 ⟨a,b,rfl,rfl,by omega⟩
  · exact h0 ⟨-a,-b,by ring,by ring,by omega⟩
  · exact h0 ⟨a,-b,rfl,by ring,by omega⟩
  · exact h0 ⟨-a,b,by ring,rfl,by omega⟩

set_option maxHeartbeats 650000 in
lemma axisToLine (m y w : ℤ) (cls : m%5=1 ∨ m%5=4)
    (hy : y%2=1) (hw : w%2=1) (hw3 : w%3≠0) (h : m=3*y^2+28*w^2) :
    ∃ u t v : ℤ, u%2=1 ∧ t%2=1 ∧ v%2=1 ∧ u%3≠0 ∧
      2*m=u^2+6*t^2+7*v^2 ∧ 2*u+3*t=7*v := by
  have sy : y%5≠0 := by
    intro he
    obtain ⟨a,rfl⟩ : ∃ a : ℤ,y=5*a := ⟨y/5,by omega⟩
    rw [mul_pow] at h
    by_cases hw0 : w%5=0
    · obtain ⟨b,rfl⟩ : ∃ b : ℤ,w=5*b := ⟨w/5,by omega⟩
      rw [mul_pow] at h
      norm_num at h
      omega
    have := unitFive w hw0
    norm_num at h
    omega
  have sw : w%5≠0 := by
    intro he
    obtain ⟨b,rfl⟩ : ∃ b : ℤ,w=5*b := ⟨w/5,by omega⟩
    rw [mul_pow] at h
    norm_num at h
    have := unitFive y sy
    omega
  have hsq : (5:ℤ)∣(y+w)*(y-w) := by
    rw [Int.dvd_iff_emod_eq_zero,show (y+w)*(y-w)=y^2-w^2 by ring]
    have := unitFive y sy
    have := unitFive w sw
    omega
  obtain ⟨Y,hY,hYo,k,hk⟩ :
      ∃ Y : ℤ, m=3*Y^2+28*w^2 ∧ Y%2=1 ∧ ∃ k : ℤ, Y=5*k-w := by
    rcases (show Prime (5:ℤ) by norm_num).dvd_or_dvd hsq with ⟨k,hk⟩|⟨k,hk⟩
    · exact ⟨y,h,hy,k,by omega⟩
    · exact ⟨-y,by rw [h];ring,by omega,-k,by omega⟩
  let u := -9*k-w
  let t := -k+3*w
  let v := -3*k+w
  have he : 2*m=u^2+6*t^2+7*v^2 := by rw [hY,hk];dsimp only [u,t,v];ring
  have line : 2*u+3*t=7*v := by dsimp only [u,t,v];ring
  have hu : u%2=1 := by dsimp only [u];omega
  have ht : t%2=1 := by dsimp only [t];omega
  have hv : v%2=1 := by dsimp only [v];omega
  exact ⟨u,t,v,hu,ht,hv,by dsimp only [u];omega,he,line⟩

set_option maxHeartbeats 500000 in
lemma sumFive (u t v m : ℤ) (he : 2*m=u^2+6*t^2+7*v^2) (cls : m%5=1 ∨ m%5=4)
    (su : u%5≠0) (st : t%5≠0) (sv : v%5≠0) : (u^2+6*t^2)%5=0 := by
  have := unitFive u su
  have := unitFive t st
  have := unitFive v sv
  omega

lemma singleLine (u t v A B : ℤ)
    (line : 2*u+3*t=7*v) (line' : 2*A+3*B=7*v)
    (h4 : (u+v)%4=0) (h4' : (A+v)%4=0) (hv : v%2=1)
    (eq : u^2+6*t^2=A^2+6*B^2) : A=u := by
  have fact : (A-u)*(11*(A+u)-56*v)=0 := by
    have f1 : 3*t=7*v-2*u := by omega
    have f2 : 3*B=7*v-2*A := by omega
    linarith only [eq,congrArg (fun a => a^2) f1,congrArg (fun a => a^2) f2]
  rcases mul_eq_zero.mp fact with hs|hs <;> omega

set_option maxHeartbeats 750000 in
lemma axisFive (m y w : ℤ) (hm : m%6=1) (cls : m%5=1 ∨ m%5=4)
    (no : ¬ ∃ X Y Z : ℤ, X≠0 ∧ m=X^2+3*Y^2+7*Z^2)
    (hy : y%2=1) (hw : w%2=1) (hw3 : w%3≠0) (h : m=3*y^2+28*w^2) : False := by
  obtain ⟨u,t,v,hu,ht,hv,hu3,he,line⟩ := axisToLine m y w cls hy hw hw3 h
  have h4 := (forcedLine m u t v hm no hu hv he (by omega)).2
  have su : u%5≠0 := by
    intro h0
    have := (forcedLine m (-u) t v hm no (by omega) hv (by rw [he];ring) (by omega)).1
    omega
  have st : t%5≠0 := by
    intro h0
    have := (forcedLine m u (-t) v hm no hu hv (by rw [he];ring) (by omega)).1
    omega
  have sv : v%5≠0 := by
    intro h0
    have := (forcedLine m u t (-v) hm no hu (by omega) (by rw [he];ring) (by omega)).1
    omega
  have h5 := sumFive u t v m he cls su st sv
  have h8 : (u^2+6*t^2)%8=7 := by
    have := (squareParity u).2 hu
    have := (squareParity t).2 ht
    omega
  have h3 : (u^2+6*t^2)%3=1 := by
    have hs := squareThree u
    rw [if_neg hu3] at hs
    omega
  obtain ⟨a,b,hab,ha,hne⟩ := nonuniqueFive _ u t h8 h3 h5 rfl su
  have he' : 2*m=a^2+6*b^2+7*v^2 := by rw [he,hab]
  obtain ⟨A,B,hA,hB,hc⟩ := chooseFive m a b v he' cls ha
  have eq : u^2+6*t^2=A^2+6*B^2 := by rw [hA,hB,hab]
  have ha' := (oddSix _ A B h8 eq).1
  obtain ⟨line',h4'⟩ := forcedLine m A B v hm no ha' hv (by rw [he,eq]) hc
  exact hne (by rw [← hA,singleLine u t v A B line line' h4 h4' hv eq])

lemma countSpec (n : ℕ) :
    0 < a n ↔ ∃ X Y Z : ℤ, X≠0 ∧ 6*(n:ℤ)+1=X^2+3*Y^2+7*Z^2 := by
  unfold a
  rw [Finset.card_pos]
  constructor
  · rintro ⟨⟨x,y,z⟩,hm⟩
    obtain ⟨_,hx,h⟩ := Finset.mem_filter.mp hm
    change 0<x at hx
    change x^2+3*y^2+7*z^2=6*n+1 at h
    exact ⟨x,y,z,by omega,by exact_mod_cast h.symm⟩
  · rintro ⟨X,Y,Z,hx,h⟩
    have hs (t : ℤ) : ((t.natAbs:ℕ):ℤ)^2=t^2 := by simp
    have he : X.natAbs^2+3*Y.natAbs^2+7*Z.natAbs^2=6*n+1 := by
      rw [← hs X,← hs Y,← hs Z] at h
      exact_mod_cast h.symm
    refine ⟨(X.natAbs,Y.natAbs,Z.natAbs),Finset.mem_filter.mpr ⟨?_,?_,he⟩⟩
    · simp only [Finset.mem_product,Finset.mem_range]
      exact ⟨by nlinarith,by nlinarith,by nlinarith⟩
    · exact Int.natAbs_pos.mpr hx

theorem congruenceSpec (n : ℕ) :
    0 < a n ↔ ∃ z f m r : ℤ, 0 < f ∧ 0 < m ∧ m%4≠2 ∧ m≠3 ∧ m∣r^2+3 ∧
      6*(n:ℤ)+1=7*z^2+f^2*m := by
  rw [countSpec]
  constructor
  · rintro ⟨x,y,z,hx,h⟩
    obtain ⟨f,m,r,hf,hm,h4,h3,hr,he⟩ :=
      (remainderCriterion _).mp ⟨x,y,hx,rfl⟩
    exact ⟨z,f,m,r,hf,hm,h4,h3,hr,by omega⟩
  · rintro ⟨z,f,m,r,hf,hm,h4,h3,hr,he⟩
    obtain ⟨x,y,hx,h⟩ := (remainderCriterion _).mpr ⟨f,m,r,hf,hm,h4,h3,hr,rfl⟩
    exact ⟨x,y,z,hx,by omega⟩

/-- The two arithmetic questions are both necessary, so the reduction
does not introduce any strengthening of the conjecture. -/
theorem necessary472 (goal : ∀ n : ℕ, 286 < n → 0 < a n) : H1 ∧ H2 := by
  constructor
  · intro n hn _ _ _ _ _
    exact (congruenceSpec n).mp (goal n (by omega))
  · intro n hn _ _ _ _ _ _
    exact (congruenceSpec n).mp (goal n (by omega))

/-- This conclusion holds independently of either new subproblem. -/
theorem progressions (n : ℕ)
    (h : n%4=3 ∨ n%7=1 ∨ n%5=0 ∨ n%5=3) : 0 < a n := by
  apply (countSpec n).mpr
  by_contra no
  have no' : ¬ ∃ X Y Z : ℤ, X≠0 ∧ ((6*n+1:ℕ):ℤ)=X^2+3*Y^2+7*Z^2 := by
    push_cast
    exact no
  have alt := alternatives (6*n+1) (by omega) no'
  dsimp only at alt
  push_cast at alt
  rcases alt with ⟨h8,h7,y,w,hy,hw,_,hw3,_,_,_,he⟩|⟨h4,h7,u,v,y,_,hy,_,_,_,he⟩
  · exact axisFive _ y w (by omega) (by omega) no hy hw hw3 he
  have := fiveExclusion _ (by omega) h4 no u v y hy he
  omega

lemma squarefreeCase (h₁ : H1) (h₂ : H2) (n : ℕ) (hs : Squarefree (6*n+1)) :
    0 < a n := by
  by_cases hn : n < 262144
  · exact (countSpec n).mpr (initial n hn)
  by_contra hn'
  have no := mt (countSpec n).mpr hn'
  have no' : ¬ ∃ X Y Z : ℤ, X≠0 ∧ ((6*n+1:ℕ):ℤ)=X^2+3*Y^2+7*Z^2 := by
    push_cast
    exact no
  have h := alternatives (6*n+1) (by omega) no'
  dsimp only at h
  push_cast at h
  apply hn'
  apply (congruenceSpec n).mpr
  have miss : ¬ (n%4=3 ∨ n%7=1 ∨ n%5=0 ∨ n%5=3) := fun h => hn' (progressions n h)
  rcases h with ⟨h8,_,y,w,hy,hw,_,hw3,hw11,h11,h11',he⟩|⟨h4,h7,hv⟩
  · obtain ⟨t,s⟩ := noSplitAxis _ y w hy hw he no
    exact h₁ n (by omega) hs (by omega) (by omega) (by omega) ⟨y,w,hy,hw,hw3,hw11,h11,h11',t,s,he⟩
  · exact h₂ n (by omega) hs (by omega) (by omega) (by omega) (by omega) hv

lemma descent (h₁ : H1) (h₂ : H2) (n : ℕ) : 0 < a n := by
  obtain ⟨m,d,hm,hd,he,hs⟩ := Nat.sq_mul_squarefree_of_pos (show 0 < 6*n+1 by omega)
  have hc : m%6=1 := by
    have h : (d%6)^2%6*(m%6)%6=1 := by
      have h0 : (d^2*m)%6=1 := by omega
      rw [Nat.mul_mod,Nat.pow_mod] at h0
      exact h0
    have : d%6≤5 := by omega
    have : m%6≤5 := by omega
    generalize e : d%6=t at *
    interval_cases t <;> norm_num at h <;> omega
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, m=6*k+1 := ⟨m/6,by omega⟩
  obtain ⟨x,y,z,hx,h⟩ := (countSpec k).mp (squarefreeCase h₁ h₂ k hs)
  have he' : (d:ℤ)^2*(6*k+1)=6*(n:ℤ)+1 := by exact_mod_cast he
  apply (countSpec n).mpr
  refine ⟨d*x,d*y,d*z,mul_ne_zero (by omega) hx,?_⟩
  rw [← he',h]
  ring

theorem main : H1 → H2 → OMA.R_oeis_a290472_R2.H1 := by
  intro h₁ h₂ n _
  exact descent h₁ h₂ n
end OMA.R_oeis_a290472_R2_H1_R2
