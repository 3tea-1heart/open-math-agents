import OMAReductions.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.Pell
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

-- Reduction oeis-a318988.R2.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1 of step oeis-a318988.R2.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2
-- Credit: @AvPrince26

namespace OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

lemma squareSplit (n : ℕ) (hn : 0 < n) :
    ∃ f x : ℕ, n = f*x^2 ∧ f ∣ ∏ p ∈ n.primeFactors, p := by
  obtain ⟨f, x, _, _, h, hfree⟩ := Nat.sq_mul_squarefree_of_pos hn
  have eq : n = f*x^2 := h.symm.trans (Nat.mul_comm _ _)
  have hd : f ∣ n := ⟨x^2, eq⟩
  refine ⟨f, x, eq, ?_⟩
  calc
    f = ∏ p ∈ f.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hfree).symm
    _ ∣ ∏ p ∈ n.primeFactors, p :=
      Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hd hn.ne')

lemma stripSquare4 (a x : ℕ) (nz : a*x^2 % 4 ≠ 0) :
    a % 4 = a*x^2 % 4 := by
  have hs : x^2 % 4 = 0 ∨ x^2 % 4 = 1 := by
    rw [Nat.pow_succ x 1, Nat.pow_one, Nat.mul_mod]
    have hr : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases hr with h | h | h | h <;> rw [h] <;> decide
  rw [Nat.mul_mod a (x^2) 4] at nz ⊢
  rcases hs with h | h
  · rw [h, Nat.mul_zero] at nz
    exact False.elim (nz rfl)
  · rw [h, Nat.mul_one, Nat.mod_mod]

lemma parity4 (J Z f g X y : ℕ) (zf : Z=f*X^2) (jg : J=g*y^2)
    (layout : (3*Z=J+2 ∧ J%4=1) ∨ (J=3*Z+2 ∧ J%4=3)) :
    f%4=J%4 ∧ g%4=J%4 ∧ (3*f*g)%4=3 := by
  have hz : Z % 4 = J % 4 := by omega
  have hj : J % 4 = 1 ∨ J % 4 = 3 := by omega
  have hf : f % 4 = J % 4 := by
    rw [← hz, zf]
    exact stripSquare4 f X (by omega)
  have hg : g % 4 = J % 4 := by
    rw [jg]
    exact stripSquare4 g y (by omega)
  refine ⟨hf, hg, ?_⟩
  rw [Nat.mul_mod (3*f) g 4, Nat.mul_mod 3 f 4, hf, hg]
  rcases hj with h | h <;> rw [h]

theorem boundedSquare {m x a b k : ℕ} (hm : 0 < m)
    (eq : x^2 + a = b + m*k) :
    ∃ w : ℕ, w < m ∧ Nat.ModEq m (w^2 + a) b := by
  refine ⟨x % m, Nat.mod_lt _ hm, ?_⟩
  have hr : Nat.ModEq m (x % m) x := Nat.mod_mod _ _
  have hs : Nat.ModEq m ((x % m)^2) (x^2) := by
    rw [pow_two, pow_two]
    exact hr.mul hr
  refine (hs.add (show Nat.ModEq m a a from rfl)).trans ?_
  change (x^2 + a) % m = b % m
  rw [eq, Nat.add_mod, Nat.mod_eq_zero_of_dvd (show m ∣ m*k from ⟨k, rfl⟩),
    Nat.add_zero, Nat.mod_mod]

-- The two tests must use the same orientation of the linear equation.
theorem signedResidues {Z J f X g y : ℕ}
    (zf : Z = f*X^2) (jg : J = g*y^2)
    (h : 3*Z = J+2 ∨ J = 3*Z+2) :
    (3*Z = J+2 ∧
      (∀ q : ℕ, 0 < q → q ∣ Z → ∃ w : ℕ, w < q ∧ Nat.ModEq q (w^2 + 2*g) 0) ∧
      (∀ p : ℕ, 0 < p → p ∣ J → ∃ w : ℕ, w < p ∧ Nat.ModEq p (w^2) (6*f))) ∨
    (J = 3*Z+2 ∧
      (∀ q : ℕ, 0 < q → q ∣ Z → ∃ w : ℕ, w < q ∧ Nat.ModEq q (w^2) (2*g)) ∧
      (∀ p : ℕ, 0 < p → p ∣ J → ∃ w : ℕ, w < p ∧ Nat.ModEq p (w^2 + 6*f) 0)) := by
  rcases h with h | h
  · refine Or.inl ⟨h, ?_, ?_⟩
    · rintro q hq ⟨u, hu⟩
      refine boundedSquare (x := g*y) (k := 3*g*u) hq ?_
      calc
        _ = g*(J+2) := by rw [jg]; ring
        _ = _ := by rw [← h, hu]; ring
    · rintro p hp ⟨v, hv⟩
      have eq : (3*f*X)^2 + 0 = 6*f + p*(3*f*v) := by
        calc
          _ = 3*f*(3*Z) := by rw [zf]; ring
          _ = _ := by rw [h, hv]; ring
      simpa only [Nat.add_zero] using boundedSquare hp eq
  · refine Or.inr ⟨h, ?_, ?_⟩
    · rintro q hq ⟨u, hu⟩
      have eq : (g*y)^2 + 0 = 2*g + q*(3*g*u) := by
        calc
          _ = g*J := by rw [jg]; ring
          _ = _ := by rw [h, hu]; ring
      simpa only [Nat.add_zero] using boundedSquare hq eq
    · rintro p hp ⟨v, hv⟩
      refine boundedSquare (x := 3*f*X) (k := 3*f*v) hp ?_
      calc
        _ = 3*f*(3*Z+2) := by rw [zf]; ring
        _ = _ := by rw [← h, hv]; ring

theorem pellIdentity (J f g X y s : ℤ)
    (orient : 3*(f*X^2)=J+2*s) (shape : g*y^2=J) (sign : s*s=1) :
    (J+s)^2-3*f*g*(X*y)^2=1 := by
  calc
    _ = J^2+2*s*J+s*s-(3*(f*X^2))*(g*y^2) := by ring
    _ = 1 := by rw [orient, shape, sign]; ring

-- Write b = a^m and b.y = a.y*d. The shifts of the odd power a*b^2
-- are the shifts of a times squares with roots b.x + (a.x ± 1)*d.
theorem multipleY {H : ℤ} (a : Pell.Solution₁ H) (m : ℕ) :
    ∃ d : ℤ, (a^m).y = a.y*d := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨d,hd⟩ := ih
    refine ⟨(a^m).x + a.x*d, ?_⟩
    simp only [pow_succ, Pell.Solution₁.y_mul, hd]
    ring

lemma oddIdentity (H u v b d s : ℤ) (hs : s=1 ∨ s= -1)
    (hu : u^2 - H*v^2 = 1) (hb : b^2 - H*(v*d)^2 = 1) :
    u*(b^2+H*(v*d)^2)+2*H*v*b*(v*d)-s =
      (u-s)*(b+(u+s)*d)^2 := by
  have eq : H*v^2+1-u^2=0 := by omega
  calc
    _ = (u-s)*(b+(u+s)*d)^2 + s*(b^2-H*(v*d)^2-1) +
        (H*v^2+1-u^2)*(2*b*d+(u+s)*d^2) := by
          rcases hs with rfl | rfl <;> ring
    _ = _ := by rw [eq, hb]; ring

theorem oddSquares {H : ℤ} (a : Pell.Solution₁ H) (m : ℕ)
    (s : ℤ) (hs : s=1 ∨ s= -1) :
    ∃ d : ℤ, (a^m).y=a.y*d ∧
      (a^(2*m+1)).x-s=(a.x-s)*((a^m).x+(a.x+s)*d)^2 ∧
      (a^(2*m+1)).x+s=(a.x+s)*((a^m).x+(a.x-s)*d)^2 := by
  obtain ⟨d,hd⟩ := multipleY a m
  have hb := (a^m).prop
  rw [hd] at hb
  have ax : (a^(2*m+1)).x =
      a.x*((a^m).x^2+H*(a.y*d)^2)+2*H*a.y*(a^m).x*(a.y*d) := by
    rw [pow_succ, two_mul, pow_add]
    simp only [Pell.Solution₁.x_mul, Pell.Solution₁.y_mul, hd]
    ring
  refine ⟨d,hd,?_,?_⟩
  · rw [ax]
    exact oddIdentity _ _ _ _ _ s hs a.prop hb
  · rw [ax]
    simpa only [sub_neg_eq_add, ← sub_eq_add_neg a.x s] using
      oddIdentity _ _ _ _ _ (-s) (by omega) a.prop hb

theorem descend (H W J s : ℤ) (norm : (J+s)^2-H*W^2=1)
    (big : 1<J+s) (pos : 0≤W) (hs : s=1 ∨ s= -1) (even : (J+s)%2=0) :
    ∃ (a : Pell.Solution₁ H) (m : ℕ) (d : ℤ), Pell.IsFundamental a ∧
      a.x ≤ J+s ∧ (a^(2*m+1)).x=J+s ∧ (a^m).y=a.y*d ∧
      J=(a.x-s)*((a^m).x+(a.x+s)*d)^2 ∧
      J+2*s=(a.x+s)*((a^m).x+(a.x-s)*d)^2 := by
  let z : Pell.Solution₁ H := Pell.Solution₁.mk _ _ norm
  have hx : 1<z.x := big
  have hy : 0≤z.y := pos
  obtain ⟨a,ha⟩ := Pell.IsFundamental.exists_of_not_isSquare
    (Pell.Solution₁.d_pos_of_one_lt_x hx)
    (Pell.Solution₁.d_nonsquare_of_one_lt_x hx)
  obtain ⟨n,hn⟩ := ha.eq_pow_of_nonneg (zero_lt_one.trans hx) hy
  have h : (a^n).x=J+s := congrArg Pell.Solution₁.x hn.symm
  let m := n/2
  have odd : n=2*m+1 := by
    by_contra miss
    have e : n=2*m := by unfold m at miss ⊢; omega
    rw [e, two_mul, pow_add] at h
    have sq : (a^m*a^m).x = 1 + 2*(H*(a^m).y^2) := by
      calc
        _ = ((a^m).x^2-H*(a^m).y^2)+2*(H*(a^m).y^2) := by
          simp only [Pell.Solution₁.x_mul]
          ring
        _ = _ := by rw [(a^m).prop]
    omega
  rw [odd] at h
  obtain ⟨d,hd,hj,hz⟩ := oddSquares a m s hs
  rw [h] at hj hz
  exact ⟨a,m,d,ha,ha.x_le_x hx,h,hd,by omega,by omega⟩

theorem signedFilter {J Z f X g y : ℕ} (C S : Finset ℕ) (s : ℤ)
    (cj : C=J.primeFactors) (sz : S=Z.primeFactors)
    (zf : Z=f*X^2) (jg : J=g*y^2)
    (o : (3*Z=J+2 ∧ J%4=1 ∧ s=1) ∨ (J=3*Z+2 ∧ J%4=3 ∧ s= -1)) :
    ((s=1 ∧ f%4=1 ∧ g%4=1 ∧
        (∀ q ∈ S, ∃ w : ℕ, w<q ∧ Nat.ModEq q (w^2+2*g) 0) ∧
        (∀ p ∈ C, ∃ w : ℕ, w<p ∧ Nat.ModEq p (w^2) (6*f))) ∨
      (s= -1 ∧ f%4=3 ∧ g%4=3 ∧
        (∀ q ∈ S, ∃ w : ℕ, w<q ∧ Nat.ModEq q (w^2) (2*g)) ∧
        (∀ p ∈ C, ∃ w : ℕ, w<p ∧ Nat.ModEq p (w^2+6*f) 0))) := by
  subst C S
  have ⟨hf,hg,_⟩ := parity4 J Z f g X y zf jg (by omega)
  rcases signedResidues zf jg (by omega) with ⟨hz,t,q⟩ | ⟨hz,t,q⟩
  · exact Or.inl ⟨by omega,by omega,by omega,
      fun p hp => t p (Nat.prime_of_mem_primeFactors hp).pos (Nat.dvd_of_mem_primeFactors hp),
      fun p hp => q p (Nat.prime_of_mem_primeFactors hp).pos (Nat.dvd_of_mem_primeFactors hp)⟩
  · exact Or.inr ⟨by omega,by omega,by omega,
      fun p hp => t p (Nat.prime_of_mem_primeFactors hp).pos (Nat.dvd_of_mem_primeFactors hp),
      fun p hp => q p (Nat.prime_of_mem_primeFactors hp).pos (Nat.dvd_of_mem_primeFactors hp)⟩

lemma chooseOrientation (J Z k : ℕ) (big : 1268393623316648≤k) (div : k%4=0)
    (lay : (3*Z=k+3 ∧ J=k+1) ∨ (3*Z=k+1 ∧ J=k+3)) :
    0<J ∧ 0<Z ∧ ∃ s : ℤ,
      ((3*Z=J+2 ∧ J%4=1 ∧ s=1) ∨ (J=3*Z+2 ∧ J%4=3 ∧ s= -1)) ∧
      (s=1 ∨ s= -1) ∧ s*s=1 ∧ 3*(Z : ℤ)=(J : ℤ)+2*s ∧
      1<(J : ℤ)+s ∧ ((J : ℤ)+s)%2=0 ∧ ((3*Z=J+2 ∧ J%4=1) ∨ (J=3*Z+2 ∧ J%4=3)) := by
  refine ⟨by omega,by omega,?_⟩
  rcases lay with h|h
  · exact ⟨1,by omega,Or.inl rfl,by decide,by omega,by omega,by omega,by omega⟩
  · exact ⟨-1,by omega,Or.inr rfl,by decide,by omega,by omega,by omega,by omega⟩

lemma boundX (u s : ℤ) (J L : ℕ) (hs : s=1 ∨ s= -1)
    (h : u≤(J : ℤ)+s) (j : J<L) : u≤(L : ℤ) := by omega

-- The squarefree part of Z omits r. For nine primes in C this leaves
-- only coefficients formed from primes at most 239 (at most 113 if r is large).
-- Only the fundamental solution is tested. No totients or powers of it occur.
def H1 : Prop :=
  ∀ C : Finset ℕ, C.card=9 → (∀ p ∈ C, p.Prime ∧ 5≤p ∧ p≤239) →
    let B := ∏ p ∈ C,p
    let V := ∏ p ∈ C,(p-1)
    2*V<B →
  ∀ (S : Finset ℕ) (r : ℕ), S.card+C.card=22 → 3∈S → Disjoint C S →
    r∈S → (∀ q ∈ S, q.Prime ∧ 2<q) → (∀ q ∈ C ∪ S, q≤r) →
    (∀ q ∈ (C ∪ S).erase r, q≤239) →
    (4096≤r → ∀ q ∈ (C ∪ S).erase r, q≤113) →
    2*400000000000000*(∏ q ∈ S, (q-1)) ≤ 400000000000001*(∏ q ∈ S,q) →
  ∀ (f g : ℕ) (s : ℤ), f ∣ (∏ q ∈ S,q) → ¬r ∣ f → g ∣ B →
    (3*f*g)%4=3 →
    ((s=1 ∧ f%4=1 ∧ g%4=1 ∧
        (∀ q ∈ S, ∃ w : ℕ, w<q ∧ Nat.ModEq q (w^2+2*g) 0) ∧
        (∀ p ∈ C, ∃ w : ℕ, w<p ∧ Nat.ModEq p (w^2) (6*f))) ∨
      (s= -1 ∧ f%4=3 ∧ g%4=3 ∧
        (∀ q ∈ S, ∃ w : ℕ, w<q ∧ Nat.ModEq q (w^2) (2*g)) ∧
        (∀ p ∈ C, ∃ w : ℕ, w<p ∧ Nat.ModEq p (w^2+6*f) 0))) →
  ∀ a : Pell.Solution₁ (3*(f : ℤ)*g), Pell.IsFundamental a →
    a.x ≤ (↑(2 ^ ((12+8*Nat.log 2 B)*2^(V.factorization 2 - 2)) : ℕ) : ℤ) →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ a.x-s → p∈C) →
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ a.x+s → q∈S) → False

-- For every other case, the two quotients are explicit squares with
-- the same index and multiplier. Both congruence tests precede the orbit.
def H2 : Prop :=
  ∀ C : Finset ℕ, 8≤C.card → C.card≤21 → (∀ p ∈ C, p.Prime ∧ 5≤p ∧ p≤239) →
    let B := ∏ p ∈ C,p
    let V := ∏ p ∈ C,(p-1)
    2*V<B →
  ∀ (S : Finset ℕ) (r : ℕ), S.card+C.card=22 → 3∈S → Disjoint C S →
    r∈S → (∀ q ∈ S, q.Prime ∧ 2<q) → (∀ q ∈ C ∪ S, q≤r) →
    (∀ q ∈ (C ∪ S).erase r, q≤239) →
    (4096≤r → ∀ q ∈ (C ∪ S).erase r, q≤113) →
    2*400000000000000*(∏ q ∈ S, (q-1)) ≤ 400000000000001*(∏ q ∈ S,q) →
  ∀ e : ℕ → ℕ, (∀ p ∈ C, e p < 12) →
    let K := ∏ p ∈ C,p^(e p)
    (K%36=25 ∨ K%36=11) →
    (∀ q : ℕ, q.Prime → 5≤q → q≤239 →
      ∃ t : ℕ, t<q ∧
        let v := K*t^12
        ((K%36=25 ∧ (q∈S ↔ v+2 ≡ 0 [MOD q]) ∧
            (q<229 → ¬(v ≡ 1 [MOD q]) ∧ ¬(v+3 ≡ 0 [MOD q]))) ∨
         (K%36=11 ∧ (q∈S ↔ v ≡ 2 [MOD q]) ∧
            (q<229 → ¬(v+1 ≡ 0 [MOD q]) ∧ ¬(v ≡ 3 [MOD q]))))) →
  ∀ (f g : ℕ) (s : ℤ), f ∣ (∏ q ∈ S,q) → g ∣ B →
    (C.card=9 → r ∣ f) → (3*f*g)%4=3 →
    ((s=1 ∧ f%4=1 ∧ g%4=1 ∧
        (∀ q ∈ S, ∃ w : ℕ, w<q ∧ Nat.ModEq q (w^2+2*g) 0) ∧
        (∀ p ∈ C, ∃ w : ℕ, w<p ∧ Nat.ModEq p (w^2) (6*f))) ∨
      (s= -1 ∧ f%4=3 ∧ g%4=3 ∧
        (∀ q ∈ S, ∃ w : ℕ, w<q ∧ Nat.ModEq q (w^2) (2*g)) ∧
        (∀ p ∈ C, ∃ w : ℕ, w<p ∧ Nat.ModEq p (w^2+6*f) 0))) →
  ∀ a : Pell.Solution₁ (3*(f : ℤ)*g), Pell.IsFundamental a →
  ∀ U : ℕ, (∀ p : ℕ, p.Prime → p ∣ U → p ∈ C) →
    let J := K*U^12
    J < 2 ^ ((12+8*Nat.log 2 B)*2^(V.factorization 2 - 2)) →
    C=J.primeFactors →
  ∀ k E D Z : ℕ, S=Z.primeFactors → 1268393623316648≤k → k%4=0 →
    ((3*E=k ∧ D=k+4 ∧ 3*Z=k+3 ∧ J=k+1) ∨
     (3*E=k+4 ∧ D=k ∧ 3*Z=k+1 ∧ J=k+3)) →
    E.totient=Z.totient → D.totient=J.totient →
    (∀ p : ℕ, p.Prime → 2<p → ¬ p^2∣E*D) →
    (∀ p : ℕ, p.Prime → 2<p → p∣E*D → 229≤p) →
  ∀ X y : ℕ, Z=f*X^2 → J=g*y^2 →
  ∀ (m : ℕ) (d : ℤ), (a^(2*m+1)).x=(J : ℤ)+s → (a^m).y=a.y*d →
    (J : ℤ)=(a.x-s)*((a^m).x+(a.x+s)*d)^2 →
    3*(Z : ℤ)=(a.x+s)*((a^m).x+(a.x-s)*d)^2 → False

theorem main : H1 → H2 → OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro one two C lo hi cp B V ratio S r count three dis rz sp top small tight br
    e exp K k36 tests U good J height cj k E D Z sz big div lay et dt sq low
  obtain ⟨jp,zp,s,o,sign,unit,orient,jbig,even,shape⟩ :=
    chooseOrientation J Z k big div (lay.imp (fun h => h.2.2) (fun h => h.2.2))
  obtain ⟨f,X,zf,fd⟩ := squareSplit Z zp
  obtain ⟨g,y,jg,gd⟩ := squareSplit J jp
  rw [← cj] at gd
  rw [← sz] at fd
  have zf' : (Z : ℤ)=(f : ℤ)*(X : ℤ)^2 := by exact_mod_cast zf
  have jg' : (J : ℤ)=(g : ℤ)*(y : ℤ)^2 := by exact_mod_cast jg
  have norm := pellIdentity J f g X y s (by rw [← zf', orient]) jg'.symm unit
  obtain ⟨a,m,d,ha,ub,ax,dy,left,right⟩ :=
    descend _ _ _ _ norm jbig
      (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) sign even
  rw [← orient] at right
  have parity := (parity4 J Z f g X y zf jg shape).2.2
  have filter := signedFilter C S s cj sz zf jg o
  have keep : C.card=9 → r ∣ f := by
    intro nine
    by_contra miss
    refine one C nine cp ratio S r count three dis rz sp top small tight br
      f g s fd miss gd parity filter a ha ?_ ?_ ?_
    · exact boundX _ _ J _ sign ub height
    · intro p hp dp
      have dv : (p : ℤ) ∣ (J : ℤ) := dvd_trans dp ⟨_,left⟩
      have nat : p ∣ J := by exact_mod_cast dv
      rw [cj]
      exact Nat.mem_primeFactors.mpr ⟨hp,nat,jp.ne'⟩
    · intro q hq dq
      have dv : (q : ℤ) ∣ 3*(Z : ℤ) := dvd_trans dq ⟨_,right⟩
      have nat : q ∣ 3*Z := by exact_mod_cast dv
      rcases hq.dvd_mul.mp nat with hl | hr
      · have e3 := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp hl
        exact e3.symm ▸ three
      · rw [sz]
        exact Nat.mem_primeFactors.mpr ⟨hq,hr,zp.ne'⟩
  exact two C lo hi cp ratio S r count three dis rz sp top small tight br
    e exp k36 tests f g s fd gd keep parity filter a ha U good height cj k E D Z
    sz big div lay et dt sq low X y zf jg m d ax dy left right

end OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
