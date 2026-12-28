import OMAReductions.R_oeis_a072567_R1
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

-- Reduction oeis-a072567.R1.H2.R2 of step oeis-a072567.R1.H2
-- Credit: @samuelmichelich

-- Credit: @Qwert-ly
-- The earlier deletion estimates also build on desk work by @radiatus-generis.

/-!
# Symmetric seven-deletion extremizers

Alekseyev's symmetry question, OEIS A072567, with diagonal ones permitted.
The rank-three switch and coordinates give the odd-square case. We also
prove a one-mark floor in all prime-power orders. The matching upper bound
is Jason Davies's Theorem 1 (Hexagon 2612.04024v1), specialized here to
orders at least 7 and proved by the two integer tangents and a scaled square.
His unrestricted lower construction uses a Hall plane.
-/

-- Source: OEIS A072567, conjecture by Max Alekseyev. Formalization by @sturdy4days.
-- Extends the case analysis of @LDJAI. The elementary projective minors and
-- deletion count adapt @Qwert-ly, oeis-a072567.R1.H2.R1 and the R1.H1 proof.
-- Related work: Hughes planes, Caliskan and Moorhouse, Subplanes of order 3
-- in Hughes Planes, Theorem 2.2. Davies 2612.04024v1, Theorem 1 gives the
-- matching unrestricted upper bound. The proof of the construction is independent of it.
-- Agent: Codex. Model: GPT-6.

/- A rank-three switching principle for symmetric incidence matrices.
The switching may raise the rank. Only the input is assumed to have small rank.
The quadratic character enters solely via the balanced-products condition. -/

namespace RankThreeSwitch

variable {E : Type*} [Field E] {ι : Type*}

theorem balanced (σ : E ≃+* E) (a b c d : E)
    (h : (!![0,a,0,b; σ a,0,σ b,0; 0,c,d,0; σ c,0,0,σ d] : Matrix (Fin 4) (Fin 4) E).rank ≤ 3) :
    a * σ a * (d * σ d) = b * σ b * (c * σ c) := by
  have hdet : (!![0,a,0,b; σ a,0,σ b,0; 0,c,d,0; σ c,0,0,σ d] : Matrix (Fin 4) (Fin 4) E).det = 0 := by
    by_contra hh
    rw [Matrix.rank_of_det_ne_zero hh, Fintype.card_fin] at h
    exact absurd h (by decide)
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four] at hdet
  simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ, Fin.succAbove] at hdet
  exact sub_eq_zero.mp (by rw [← neg_eq_zero]; convert hdet using 1; ring)

theorem four_bound (D : ι → ι → E) (L V : ι → Fin 3 → E)
    (hD : ∀ x y, D x y = ∑ k, L x k * V y k) (r s : Fin 4 → ι) :
    (Matrix.of fun i j => D (r i) (s j)).rank ≤ 3 := by
  let A : Matrix (Fin 4) (Fin 3) E := Matrix.of fun i k => L (r i) k
  let B : Matrix (Fin 3) (Fin 4) E := Matrix.of fun k j => V (s j) k
  have h : (Matrix.of fun i j => D (r i) (s j)) = A * B := by
    ext i j
    exact hD (r i) (s j)
  rw [h]
  exact (Matrix.rank_mul_le_left A B).trans (by simpa using Matrix.rank_le_card_width A)

section
theorem mixed_balance
    (σ : E ≃+* E)
    (j : ι → ι)
    (hj : Function.Involutive j)
    (D : ι → ι → E)
    (hc : ∀ x y, D (j x) (j y) = σ (D x y))
    (h3 : ∀ r s : Fin 4 → ι, (Matrix.of fun i k => D (r i) (s k)).rank ≤ 3)
    (x z u v : ι) (hxu : D x u = 0) (hxv : D x v = 0) (hzu : D z u = 0) (hzv : D z (j v) = 0) :
    D x (j u) * σ (D x (j u)) * (D z v * σ (D z v)) =
    D x (j v) * σ (D x (j v)) * (D z (j u) * σ (D z (j u))) := by
  apply balanced
  have hcross (p q : ι) : D (j p) q = σ (D p (j q)) := by rw [← hc, hj]
  have e : (Matrix.of fun i k : Fin 4 => D (![x,j x,z,j z] i) (![u,j u,v,j v] k)) =
      !![0,D x (j u),0,D x (j v); σ (D x (j u)),0,σ (D x (j v)),0;
         0,D z (j u),D z v,0; σ (D z (j u)),0,0,σ (D z v)] := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [hc, hcross, hxu, hxv, hzu, hzv]
  rw [← e]
  apply h3

theorem impossible_mixed
    (σ : E ≃+* E)
    (j : ι → ι)
    (hj : Function.Involutive j)
    (D : ι → ι → E)
    (hc : ∀ x y, D (j x) (j y) = σ (D x y))
    (C : E → Prop)
    (hi : ∀ a, C (σ a) ↔ C a)
    (hr : ∀ x z u v, x ≠ z → D x u = 0 → D x v = 0 → D z u = 0 → D z v = 0 → u = v)
    (h3 : ∀ r s : Fin 4 → ι, (Matrix.of fun i k => D (r i) (s k)).rank ≤ 3)
    (hb : ∀ a b c d : E, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
      a * σ a * (d * σ d) = b * σ b * (c * σ c) → (C a ↔ C c) → (C b ↔ C d)) (x z u v : ι) (hxz : x ≠ z)
    (hxu : D x u = 0) (hxv : D x v = 0) (hzu : D z u = 0) (hzv : D z (j v) = 0)
    (hu : C (D x (j u)) ↔ C (D z (j u)))
    (hv : ¬ (C (D x (j v)) ↔ C (D z v))) : False := by
  have hcross (p q : ι) : D (j p) q = σ (D p (j q)) := by rw [← hc, hj]
  have hn : x ≠ j z := by
    rintro rfl
    exact hv (by rw [hc, hi])
  have huv : u ≠ v := by
    rintro rfl
    exact hv (by rwa [hzu, ← hzv])
  apply hv
  by_cases ha : D x (j u) = 0
  · have e := hr x (j z) (j u) v hn ha hxv (by rw [hc,hzu,map_zero]) (by rw [hcross,hzv,map_zero])
    rw [← e, hj, hxu, ← ha]
    exact hu
  by_cases hB : D x (j v) = 0
  · have e := hr x z u (j v) hxz hxu hB hzu hzv
    rw [e, hj] at hu
    rw [hB, ← hxv]
    exact hu
  by_cases hC : D z (j u) = 0
  · exact (huv (hr x (j z) u v hn hxu hxv (by rw [hcross,hC,map_zero])
        (by rw [hcross,hzv,map_zero]))).elim
  by_cases hd : D z v = 0
  · exact (huv (hr x z u v hxz hxu hxv hzu hd)).elim
  exact hb _ _ _ _ ha hB hC hd (mixed_balance σ j hj D hc h3 x z u v hxu hxv hzu hzv) hu

theorem unswitch
    (j : ι → ι)
    (hj : Function.Involutive j)
    (D : ι → ι → E)
    (C : E → Prop)
    (R : ι → ι → Prop)
    (hR : ∀ x y, R x y ↔ (D x y = 0 ∧ C (D x (j y))) ∨ (D x (j y) = 0 ∧ ¬ C (D x y))) (x : ι) : ∃ p : ι → ι, Function.Involutive p ∧
    (∀ y, R x y ↔ D x (p y) = 0) ∧
    ∀ z y, R x y → R z y →
      (D z (p y) = 0 ∧ (C (D x (j (p y))) ↔ C (D z (j (p y))))) ∨
      (D z (j (p y)) = 0 ∧ ¬ (C (D x (j (p y))) ↔ C (D z (p y)))) := by
  classical
  let p := fun y => if C (D x y + D x (j y)) then y else j y
  have hl (y : ι) (h : D x y = 0 ∧ C (D x (j y))) : p y = y := by
    simp [p, h.1, h.2]
  have ht (y : ι) (h : D x (j y) = 0 ∧ ¬ C (D x y)) : p y = j y := by
    simp [p, h.1, h.2]
  refine ⟨p, fun y => ?_, fun y => ?_, ?_⟩
  · by_cases hs : C (D x y + D x (j y))
    · simp [p, hs]
    · have ht' : ¬ C (D x (j y) + D x y) := by rwa [add_comm]
      simp [p, hs, hj y, ht']
  · rw [hR]
    constructor
    · rintro (a|a)
      · rw [hl y a, a.1]
      · rw [ht y a, a.1]
    · unfold p
      split
      · intro h
        exact Or.inl ⟨h, by simpa [h] using ‹C (D x y + D x (j y))›⟩
      · intro h
        exact Or.inr ⟨h, by simpa [h] using ‹¬ C (D x y + D x (j y))›⟩
  · intro z y hx hz
    rcases (hR _ _).mp hx with a|a
    · rw [hl y a]
      rcases (hR _ _).mp hz with b|b
      · exact Or.inl ⟨b.1, iff_of_true a.2 b.2⟩
      · exact Or.inr ⟨b.1, fun h => b.2 (h.mp a.2)⟩
    · rw [ht y a, hj]
      rcases (hR _ _).mp hz with b|b
      · exact Or.inr ⟨b.1, fun h => a.2 (h.mpr b.2)⟩
      · exact Or.inl ⟨b.1, iff_of_false a.2 b.2⟩

theorem rectangle_free
    (σ : E ≃+* E)
    (j : ι → ι)
    (hj : Function.Involutive j)
    (D : ι → ι → E)
    (hc : ∀ x y, D (j x) (j y) = σ (D x y))
    (C : E → Prop)
    (hi : ∀ a, C (σ a) ↔ C a)
    (hr : ∀ x z u v, x ≠ z → D x u = 0 → D x v = 0 → D z u = 0 → D z v = 0 → u = v)
    (h3 : ∀ r s : Fin 4 → ι, (Matrix.of fun i k => D (r i) (s k)).rank ≤ 3)
    (hb : ∀ a b c d : E, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
      a * σ a * (d * σ d) = b * σ b * (c * σ c) → (C a ↔ C c) → (C b ↔ C d))
    (R : ι → ι → Prop)
    (hR : ∀ x y, R x y ↔ (D x y = 0 ∧ C (D x (j y))) ∨ (D x (j y) = 0 ∧ ¬ C (D x y))) (x z y w : ι) (hxz : x ≠ z) (a : R x y) (b : R x w)
    (c : R z y) (d : R z w) : y = w := by
  obtain ⟨p,hp,hq,hs⟩ := unswitch j hj D C R hR x
  have hy := (hq y).mp a
  have hw := (hq w).mp b
  have h := impossible_mixed σ j hj D hc C hi hr h3 hb x z
  apply hp.injective
  rcases hs z y a c with u|u <;> rcases hs z w b d with v|v
  · exact hr x z _ _ hxz hy hw u.1 v.1
  · exact (h _ _ hxz hy hw u.1 v.1 u.2 v.2).elim
  · exact (h _ _ hxz hw hy v.1 u.1 v.2 u.2).elim
  · have hn : x ≠ j z := by
      rintro rfl
      exact u.2 (by rw [hc, hi])
    have hcross (q : ι) : D (j z) q = σ (D z (j q)) := by rw [← hc, hj]
    exact hr x (j z) _ _ hn hy hw (by rw [hcross,u.1,map_zero]) (by rw [hcross,v.1,map_zero])

theorem symmetric
    (σ : E ≃+* E)
    (j : ι → ι)
    (hj : Function.Involutive j)
    (D : ι → ι → E)
    (hc : ∀ x y, D (j x) (j y) = σ (D x y))
    (C : E → Prop)
    (hi : ∀ a, C (σ a) ↔ C a)
    (R : ι → ι → Prop)
    (hR : ∀ x y, R x y ↔ (D x y = 0 ∧ C (D x (j y))) ∨ (D x (j y) = 0 ∧ ¬ C (D x y))) (hs : ∀ x y, D x y = D y x) (x y : ι) : R x y → R y x := by
  rw [hR, hR, hs y x, hs y (j x)]
  have hcross : D (j x) y = σ (D x (j y)) := by rw [← hc, hj]
  rw [hcross, hi, map_eq_zero_iff σ σ.injective]
  exact id

end
end RankThreeSwitch

/- The three charts, minor criterion and elimination identities adapt the projective
board of @Qwert-ly (oeis-a072567.R1.H2.R1, credit also to the R1.H1 proof).
Here the entries can have arbitrary nonzero diagonal coefficients. -/

namespace RankThreeSwitch
section Charts
variable {K : Type*} [Field K]

theorem eq_of_charts
    (x y z : (K × K) ⊕ Option K → K)
    (h₀ : ∀ a b, x (.inl (a,b)) = 1 ∧ y (.inl (a,b)) = a ∧ z (.inl (a,b)) = b)
    (h₁ : ∀ a, x (.inr (some a)) = 0 ∧ y (.inr (some a)) = 1 ∧ z (.inr (some a)) = a)
    (h₂ : x (.inr none) = 0 ∧ y (.inr none) = 0 ∧ z (.inr none) = 1) (u v : (K × K) ⊕ Option K)
    (hxy : x u * y v - y u * x v = 0)
    (hxz : x u * z v - z u * x v = 0)
    (hyz : y u * z v - z u * y v = 0) : u = v := by
  rcases u with ⟨a,b⟩ | (_ | a)
  all_goals rcases v with ⟨c,d⟩ | (_ | c)
  all_goals simp [fun p q => (h₀ p q).1, fun p q => (h₀ p q).2.1, fun p q => (h₀ p q).2.2,
    fun p => (h₁ p).1, fun p => (h₁ p).2.1, fun p => (h₁ p).2.2,
    h₂.1,h₂.2.1,h₂.2.2] at hxy hxz hyz ⊢
  all_goals try constructor
  all_goals first | exact (sub_eq_zero.mp hxy).symm | exact (sub_eq_zero.mp hxz).symm |
    exact (sub_eq_zero.mp hyz).symm

theorem solve_last {a b c : K} (hc : c ≠ 0) : a + c * b = 0 ↔ b = -a / c := by
  rw [eq_div_iff hc, mul_comm b c]
  constructor
  · intro h
    linear_combination h
  · intro h
    rw [h, add_neg_cancel]

theorem row_card
    (x y z : (K × K) ⊕ Option K → K)
    (h₀ : ∀ a b, x (.inl (a,b)) = 1 ∧ y (.inl (a,b)) = a ∧ z (.inl (a,b)) = b)
    (h₁ : ∀ a, x (.inr (some a)) = 0 ∧ y (.inr (some a)) = 1 ∧ z (.inr (some a)) = a)
    (h₂ : x (.inr none) = 0 ∧ y (.inr none) = 0 ∧ z (.inr none) = 1) [Fintype K] [DecidableEq K] (A B C : K) (h : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) :
    (Finset.univ.filter fun v => A * x v + B * y v + C * z v = 0).card =
      Fintype.card K + 1 := by
  rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type]
  simp only [fun p q => (h₀ p q).1, fun p q => (h₀ p q).2.1, fun p q => (h₀ p q).2.2,
    fun p => (h₁ p).1, fun p => (h₁ p).2.1, fun p => (h₁ p).2.2,
    h₂.1,h₂.2.1,h₂.2.2, mul_one, mul_zero, zero_add, add_zero]
  by_cases hc : C = 0
  · subst C
    by_cases hb : B = 0
    · subst B
      simp only [ne_eq, not_true_eq_false, or_false] at h
      simp [h,add_comm]
    · simp [solve_last hb, hb]
  · simp [solve_last hc, hc]

theorem annihilate_minors {K : Type*} [Field K]
    (a b c d e f r s t R S T : K)
    (h1 : a*r+b*s+c*t = 0) (h2 : d*r+e*s+f*t = 0)
    (h3 : a*R+b*S+c*T = 0) (h4 : d*R+e*S+f*T = 0)
    (hD : a*e-b*d ≠ 0) :
    r*S-s*R = 0 ∧ r*T-t*R = 0 ∧ s*T-t*S = 0 := by
  have hRT : (a*e-b*d)*(r*T-t*R) = 0 := by
    linear_combination e*T*h1 - b*T*h2 - e*t*h3 + b*t*h4
  have hST : (a*e-b*d)*(s*T-t*S) = 0 := by
    linear_combination a*T*h2 - d*T*h1 - a*t*h4 + d*t*h3
  have hRS : (a*e-b*d)*(r*S-s*R) = 0 := by
    have H : (a*e-b*d)*(r*S-s*R) = (b*f-c*e)*(t*S-s*T) := by
      linear_combination e*S*h1 - b*S*h2 - e*s*h3 + b*s*h4
    have hs : s*T-t*S = 0 := (mul_eq_zero.mp hST).resolve_left hD
    have hrev : t*S-s*T = 0 := by linear_combination -hs
    rw [H, hrev, mul_zero]
  exact ⟨(mul_eq_zero.mp hRS).resolve_left hD,
    (mul_eq_zero.mp hRT).resolve_left hD, (mul_eq_zero.mp hST).resolve_left hD⟩

theorem plane_unique
    (x y z : (K × K) ⊕ Option K → K)
    (h₀ : ∀ a b, x (.inl (a,b)) = 1 ∧ y (.inl (a,b)) = a ∧ z (.inl (a,b)) = b)
    (h₁ : ∀ a, x (.inr (some a)) = 0 ∧ y (.inr (some a)) = 1 ∧ z (.inr (some a)) = a)
    (h₂ : x (.inr none) = 0 ∧ y (.inr none) = 0 ∧ z (.inr none) = 1) (A B C : K) (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (u v w t : (K × K) ⊕ Option K) (huv : u ≠ v)
    (h1 : A*x u*x w + B*y u*y w + C*z u*z w = 0)
    (h3 : A*x u*x t + B*y u*y t + C*z u*z t = 0)
    (h2 : A*x v*x w + B*y v*y w + C*z v*z w = 0)
    (h4 : A*x v*x t + B*y v*y t + C*z v*z t = 0) : w = t := by
  have liftPair (a b c d : K) {r s : K} (hr : r ≠ 0) (hs : s ≠ 0)
      (hn : a * d - b * c ≠ 0) : r*a*(s*d)-s*b*(r*c) ≠ 0 := by
    rw [show r*a*(s*d)-s*b*(r*c)=r*s*(a*d-b*c) by ring]
    exact mul_ne_zero (mul_ne_zero hr hs) hn
  have solve := eq_of_charts x y z h₀ h₁ h₂ w t
  exact (by
    by_cases hxy : x u * y v - y u * x v = 0
    · by_cases hxz : x u * z v - z u * x v = 0
      · have hyz : y u * z v - z u * y v ≠ 0 :=
          fun h => huv (eq_of_charts x y z h₀ h₁ h₂ u v hxy hxz h)
        have h := annihilate_minors _ _ (A*x u) _ _ (A*x v)
          (y w) (z w) (x w) (y t) (z t) (x t)
          (by linear_combination h1) (by linear_combination h2)
          (by linear_combination h3) (by linear_combination h4) (liftPair _ _ _ _ hb hc hyz)
        exact solve (by linear_combination -h.2.1) (by linear_combination -h.2.2) h.1
      · have h := annihilate_minors _ _ (B*y u) _ _ (B*y v)
          (x w) (z w) (y w) (x t) (z t) (y t)
          (by linear_combination h1) (by linear_combination h2)
          (by linear_combination h3) (by linear_combination h4) (liftPair _ _ _ _ ha hc hxz)
        exact solve h.2.1 h.1 (by linear_combination -h.2.2)
    · have h := annihilate_minors _ _ _ _ _ _
        (x w) (y w) (z w) (x t) (y t) (z t) h1 h2 h3 h4 (liftPair _ _ _ _ ha hb hxy)
      exact solve h.1 h.2.1 h.2.2)

end Charts
end RankThreeSwitch

namespace RankThreeSwitch

theorem chart_switch {K : Type*} [Field K] [Fintype K] (σ : K ≃+* K)
    (hi : Function.Involutive σ) (C : K → Prop) (hinv : ∀ a, C (σ a) ↔ C a)
    (hb : ∀ a b c d : K, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
      a * σ a * (d * σ d) = b * σ b * (c * σ c) → (C a ↔ C c) → (C b ↔ C d))
    (f g h : K) (hf : f ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0)
    (ef : σ f = f) (eg : σ g = g) (eh : σ h = h) :
    ∃ (x y z : (K × K) ⊕ Option K → K) (R : (K × K) ⊕ Option K → (K × K) ⊕ Option K → Prop),
      (∀ a b, x (.inl (a,b)) = 1 ∧ y (.inl (a,b)) = a ∧ z (.inl (a,b)) = b) ∧
      (∀ a, x (.inr (some a)) = 0 ∧ y (.inr (some a)) = 1 ∧ z (.inr (some a)) = a) ∧
      (x (.inr none) = 0 ∧ y (.inr none) = 0 ∧ z (.inr none) = 1) ∧
      (∀ u v, R u v → R v u) ∧
      (∀ u v w t, u ≠ v → R u w → R u t → R v w → R v t → w = t) ∧
      (∀ u, Nat.card {v // R u v} = Fintype.card K + 1) ∧
      (∀ u v,
        let a := f*x u*x v + g*y u*y v + h*z u*z v
        let b := f*x u*σ (x v) + g*y u*σ (y v) + h*z u*σ (z v)
        R u v ↔ (a = 0 ∧ C b) ∨ (b = 0 ∧ ¬ C a)) := by
  classical
  let P := (K × K) ⊕ Option K
  let x : P → K := Sum.elim (fun _ => 1) (fun _ => 0)
  let y : P → K := Sum.elim Prod.fst (fun t => t.elim 0 (fun _ => 1))
  let z : P → K := Sum.elim Prod.snd (fun t => t.getD 1)
  let j : P → P := Sum.map (Prod.map σ σ) (Option.map σ)
  have hj : Function.Involutive j := by
    have hi2 (a : K) : σ (σ a) = a := hi a
    rintro (⟨a,b⟩|(_|a)) <;> simp [j,hi2]
  have h₀ (a b : K) : x (.inl (a,b)) = 1 ∧ y (.inl (a,b)) = a ∧ z (.inl (a,b)) = b :=
    ⟨rfl,rfl,rfl⟩
  have h₁ (a : K) : x (.inr (some a)) = 0 ∧ y (.inr (some a)) = 1 ∧ z (.inr (some a)) = a :=
    ⟨rfl,rfl,rfl⟩
  have h₂ : x (.inr none) = 0 ∧ y (.inr none) = 0 ∧ z (.inr none) = 1 := ⟨rfl,rfl,rfl⟩
  have hjc (v : P) : x (j v) = σ (x v) ∧ y (j v) = σ (y v) ∧ z (j v) = σ (z v) := by
    rcases v with ⟨a,b⟩|(_|a) <;> simp [j,x,y,z]
  let D := fun u v => f*x u*x v + g*y u*y v + h*z u*z v
  have hc (u v : P) : D (j u) (j v) = σ (D u v) := by
    simp [D,(hjc u).1,(hjc u).2.1,(hjc u).2.2,(hjc v).1,(hjc v).2.1,(hjc v).2.2, ef,eg,eh]
  let R := fun u v => (D u v = 0 ∧ C (D u (j v))) ∨ (D u (j v) = 0 ∧ ¬ C (D u v))
  have h3 := four_bound D (fun u => ![f*x u,g*y u,h*z u]) (fun v => ![x v,y v,z v])
    (by intros; simp [Fin.sum_univ_three,D])
  refine ⟨x,y,z,R,h₀,h₁,h₂,?_,?_,?_,?_⟩
  · apply symmetric σ j hj D hc C hinv R (fun _ _ => Iff.rfl)
    intro u v
    unfold D
    ring
  · exact rectangle_free σ j hj D hc C hinv
      (plane_unique x y z h₀ h₁ h₂ f g h hf hg hh) h3 hb R (fun _ _ => Iff.rfl)
  · intro u
    obtain ⟨p,hp,he,_⟩ := unswitch j hj D C R (fun _ _ => Iff.rfl) u
    have ee : {v // R u v} ≃ {v // D u v = 0} :=
      Equiv.subtypeEquiv (hp.toPerm) (fun v => he v)
    rw [Nat.card_congr ee, Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply row_card x y z h₀ h₁ h₂
    rcases u with ⟨a,b⟩|(_|a)
    · exact Or.inl (by simpa [(h₀ a b).1] using hf)
    · exact Or.inr (Or.inr (by simpa [h₂.2.2] using hh))
    · exact Or.inr (Or.inl (by simpa [(h₁ a).2.1] using hg))
  · intro u v
    dsimp only [R,D]
    rw [(hjc v).1,(hjc v).2.1,(hjc v).2.2]

end RankThreeSwitch

namespace RankThreeSwitch

open Finset
variable {K : Type*} [Field K] [Fintype K]

theorem square_inputs (h2 : (2:K) ≠ 0) (d : K) (hd : d ≠ 0)
    [DecidablePred fun x : K => IsSquare (x^2-d)] :
    2 * (univ.filter fun x : K => IsSquare (x^2-d)).card ≤ Fintype.card K + 1 := by
  classical
  let P := univ.filter fun p : K × K => p.2^2 = p.1^2-d
  have pair (a b : K) (h : (a,b) ∈ P) : (a+b)*(a-b) = d := by
    change (a,b) ∈ univ.filter _ at h
    have he : b^2 = a^2-d := (mem_filter.mp h).2
    linear_combination -he
  have ne (a b : K) (h : (a,b) ∈ P) : a+b ≠ 0 := by
    intro e
    exact hd (by rw [← pair a b h,e,zero_mul])
  have pbound : P.card ≤ (univ.erase (0:K)).card := by
    apply card_le_card_of_injOn (fun p => p.1+p.2)
    · rintro ⟨a,b⟩ hab
      exact mem_erase.mpr ⟨ne a b hab,mem_univ _⟩
    · rintro ⟨a,b⟩ hab ⟨c,e⟩ hce (h : a + b = c + e)
      have l : a-b = c-e := by
        apply mul_left_cancel₀ (ne a b hab)
        rw [pair a b hab,h,pair c e hce]
      have r : a = c := by
        apply mul_left_cancel₀ h2
        linear_combination h+l
      exact Prod.ext r (by simpa [r] using h)
  rw [card_erase_of_mem (mem_univ _),card_univ] at pbound
  let Z := univ.filter fun x : K => x^2=d
  have zbound : Z.card ≤ 2 := by
    by_cases hx : ∃ x, x^2=d
    · obtain ⟨a,rfl⟩ := hx
      have hs : Z ⊆ {a,-a} := by
        intro b hb
        simpa only [mem_insert,mem_singleton] using
          (sq_eq_sq_iff_eq_or_eq_neg.mp (show b^2=a^2 from (mem_filter.mp hb).2))
      exact (card_le_card hs).trans (card_le_two)
    · have e : Z = ∅ := eq_empty_of_forall_notMem fun b hb => hx ⟨b,(mem_filter.mp hb).2⟩
      simp [e]
  have both : 2 * (univ.filter fun x : K => IsSquare (x^2-d)).card ≤ P.card + Z.card := by
    unfold P Z
    rw [card_filter,card_filter,card_filter,Fintype.sum_prod_type,
      mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    by_cases hs : IsSquare (x^2-d)
    · rw [if_pos hs,← card_filter, mul_one]
      obtain ⟨t,ht⟩ := hs
      have ht' : t^2=x^2-d := by rw [ht,pow_two]
      by_cases ht0 : t = 0
      · have he : x^2=d := sub_eq_zero.mp (by rw [ht,ht0,mul_zero])
        rw [if_pos he]
        have hm : 0 < (univ.filter fun b : K => b^2 = x^2-d).card :=
          card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,ht'⟩⟩
        exact Nat.succ_le_succ hm
      · have hne : t ≠ -t := by
          intro e
          exact (mul_ne_zero h2 ht0) (by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp e)
        have hsub : ({t,-t} : Finset K) ⊆ univ.filter fun b : K => b^2=x^2-d := by
          intro b hb
          simp only [mem_insert,mem_singleton] at hb
          rcases hb with rfl | rfl <;> simp [ht']
        have hn := card_le_card hsub
        rw [card_pair hne] at hn
        exact hn.trans (Nat.le_add_right _ _)
    · simp [hs]
  have : 0 < Fintype.card K := Fintype.card_pos
  omega

theorem skew_parameter (h2 : (2:K) ≠ 0) : ∃ b : K, ¬IsSquare (b^2+1) := by
  classical
  by_contra! h
  have hc := square_inputs h2 (-1) (neg_ne_zero.mpr one_ne_zero)
  have he : (univ.filter fun x : K => IsSquare (x^2- -1)) = univ := by
    ext x
    simp [h]
  rw [he,card_univ] at hc
  have : 1 < Fintype.card K := Fintype.one_lt_card
  omega

theorem twin_parameter (h2 : (2:K) ≠ 0) (hm : IsSquare (-1:K)) :
    ∃ b : K, ¬IsSquare (b^2-1) ∧ ¬IsSquare (b^2-2) := by
  classical
  let A := univ.filter fun t : K => IsSquare (t^2-1)
  let B := univ.filter fun t : K => IsSquare (t^2-2)
  have ha : 2 * A.card ≤ Fintype.card K + 1 := square_inputs h2 _ one_ne_zero
  have hb : 2 * B.card ≤ Fintype.card K + 1 := square_inputs h2 _ h2
  have hs : ({1,-1} : Finset K) ⊆ A ∩ B := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    have e : (1:K)-2 = -1 := by ring
    rcases ht with rfl|rfl <;> simp [A,B,e,hm]
  have hi := card_le_card hs
  have hne : (1:K) ≠ -1 := fun h => h2 (by
    have := eq_neg_iff_add_eq_zero.mp h
    simpa only [one_add_one_eq_two] using this)
  rw [card_pair hne] at hi
  have hc := card_union_add_card_inter A B
  by_contra! h
  have e : A ∪ B = univ := by
    ext t
    simp only [mem_union,A,B,mem_filter,mem_univ,true_and,iff_true]
    exact or_iff_not_imp_left.mpr (h t)
  rw [e,card_univ] at hc
  omega

end RankThreeSwitch

namespace RankThreeSwitch
open QuadraticAlgebra
variable {K : Type*} [Field K]

theorem fact_nonsquare {t : K} (h : ¬IsSquare t) : ∀ r : K, r^2 ≠ t + 0 * r := by
  intro r e
  exact h ⟨r,by simpa [pow_two] using e.symm⟩

variable [Fintype K]

theorem color_balance {a b c d : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (e : a*d = b*c) (he : IsSquare a ↔ IsSquare c) : IsSquare b ↔ IsSquare d := by
  classical
  have h : quadraticChar K a = quadraticChar K c := by
    by_cases hs : IsSquare a
    · rw [(quadraticChar_one_iff_isSquare ha).mpr hs,
        (quadraticChar_one_iff_isSquare hc).mpr (he.mp hs)]
    · rw [quadraticChar_neg_one_iff_not_isSquare.mpr hs,
        quadraticChar_neg_one_iff_not_isSquare.mpr (mt he.mpr hs)]
  have hh := congrArg (quadraticChar K) e
  rw [map_mul,map_mul,h,mul_comm (quadraticChar K b)] at hh
  have hn : quadraticChar K c ≠ 0 := mt quadraticChar_eq_zero_iff.mp hc
  rw [← quadraticChar_one_iff_isSquare hb, ← quadraticChar_one_iff_isSquare hd,
    mul_left_cancel₀ hn hh]

theorem norm_balance (t : K) [Fact (∀ r : K, r^2 ≠ t + 0 * r)]
    (a b c d : QuadraticAlgebra K t 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (e : a * starRingAut a * (d * starRingAut d) = b * starRingAut b * (c * starRingAut c)) :
    (IsSquare a.norm ↔ IsSquare c.norm) → (IsSquare b.norm ↔ IsSquare d.norm) := by
  apply color_balance (mt norm_eq_zero_iff_eq_zero.mp ha)
    (mt norm_eq_zero_iff_eq_zero.mp hb) (mt norm_eq_zero_iff_eq_zero.mp hc)
    (mt norm_eq_zero_iff_eq_zero.mp hd)
  apply (algebraMap K (QuadraticAlgebra K t 0)).injective
  rw [map_mul,map_mul,algebraMap_norm_eq_mul_star,algebraMap_norm_eq_mul_star,
    algebraMap_norm_eq_mul_star,algebraMap_norm_eq_mul_star]
  exact e

theorem square_times {a b : K} (ha : a ≠ 0) (hb : ¬IsSquare b) :
    ¬IsSquare (a^2*b) := by
  classical
  rw [← quadraticChar_neg_one_iff_not_isSquare,map_mul,
    quadraticChar_sq_one' ha,one_mul,quadraticChar_neg_one_iff_not_isSquare]
  exact hb

theorem nonsquare_times {a b : K} (ha : ¬IsSquare a) (hb : ¬IsSquare b) :
    IsSquare (a*b) := by
  classical
  have hn (t : K) (ht : ¬IsSquare t) : t ≠ 0 :=
    fun e => ht (e.symm ▸ IsSquare.zero)
  rw [← quadraticChar_one_iff_isSquare (mul_ne_zero (hn _ ha) (hn _ hb)),map_mul,
    quadraticChar_neg_one_iff_not_isSquare.mpr ha,quadraticChar_neg_one_iff_not_isSquare.mpr hb]
  simp

end RankThreeSwitch

namespace RankThreeSwitch

theorem loop_norm {K : Type*} [Field K] (b t : K) (h : t*(b^2-1) = 1) :
    (-t+1+b^2*t+(b-1)*(((b+1)*t)^2+t))^2 - t * (2*b+2*(b-1)*((b+1)*t))^2 =
      (2*t)^2 * (-(b^2-2)) := by
  have r : -t+1+b^2*t+(b-1)*(((b+1)*t)^2+t) = 2*t*(b^2+b-1) := by
    linear_combination ((b+1)*t-1)*h
  have i : 2*b+2*(b-1)*((b+1)*t) = 2*(b+1) := by
    linear_combination 2*h
  rw [r,i]
  linear_combination (4*t*(b+1)^2)*h

theorem side_norm {K : Type*} [Field K] (b t : K) (h : t*(b^2-1) = 1) :
    (-t-1-b^2*t)^2 - t*(2*b)^2 = (2*b*t)^2 := by
  linear_combination (t*(b^2-1)-1)*h

end RankThreeSwitch

/- Principal submatrix counting adapted to arbitrary incidence systems
from @Qwert-ly on oeis-a072567.R1.H2.R1. -/

namespace RankThreeSwitch
open Finset

theorem remove_rows {T : Type*} [Fintype T] [DecidableEq T] (f : T → T → ℕ)
    (hs : ∀ u v, f u v = f v u) (r : ℕ) (hreg : ∀ u, ∑ v, f u v = r)
    (S : Finset T) :
    (∑ u ∈ univ \ S, ∑ v ∈ univ \ S, f u v) + 2*S.card*r =
      Fintype.card T*r + ∑ u ∈ S, ∑ v ∈ S, f u v := by
  let U := univ \ S
  have split_sum (V : Finset T) :
      (∑ u ∈ V, ∑ v ∈ U, f u v) + (∑ u ∈ V, ∑ v ∈ S, f u v) = V.card * r := by
    rw [← sum_add_distrib]
    simp_rw [show ∀ i, (∑ j ∈ U, f i j) + (∑ j ∈ S, f i j) = r from
      fun i => (sum_sdiff (subset_univ S) (f := f i)).trans (hreg i)]
    simp
  have eqs : (∑ u ∈ U, ∑ v ∈ S, f u v) = ∑ u ∈ S, ∑ v ∈ U, f u v := by
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => hs u v
  have hc : (U.card + S.card)*r = Fintype.card T*r := by
    rw [show U.card + S.card = Fintype.card T from
      (card_sdiff_add_card_eq_card (subset_univ _)).trans card_univ]
  change (∑ u ∈ U, ∑ v ∈ U, f u v) + _ = _
  have h := split_sum U
  rw [eqs] at h
  rw [add_mul] at hc
  linarith only [h, split_sum S, hc]

set_option maxHeartbeats 500000 in
theorem marks_floor {T : Type*} [DecidableEq T] (f : T → T → ℕ)
    (hs : ∀ u v, f u v = f v u)
    (p a b c x y z : T) (hn : [p,a,b,c,x,y,z].Nodup)
    (pa : f p a = 1) (pb : f p b = 1) (pc : f p c = 1)
    (aa : f a a = 1) (bb : f b b = 1) (s : ℕ) (cc : s ≤ f c c)
    (ax : f a x = 1) (byy : f b y = 1) (cz : f c z = 1)
    (xy : f x y = 1) (xz : f x z = 1) (yz : f y z = 1) :
    20+s ≤ ∑ u ∈ [p,a,b,c,x,y,z].toFinset, ∑ v ∈ [p,a,b,c,x,y,z].toFinset, f u v := by
  simp only [List.sum_toFinset _ hn, List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  simp only [hs a p,hs b p,hs c p,hs x a,hs y b,hs z c,hs y x,hs z x,hs z y,
    pa,pb,pc,aa,bb,ax,byy,cz,xy,xz,yz]
  omega

theorem delete_floor {T : Type*} [Fintype T] (R : T → T → Prop) (Q n : ℕ)
    (hT : Fintype.card T = Q*Q+Q+1) (hn : n = Q*Q+Q+1-7)
    (hs : ∀ u v, R u v → R v u)
    (hr : ∀ u v w t, u ≠ v → R u w → R u t → R v w → R v t → w = t)
    (hd : ∀ u, Nat.card {v // R u v} = Q+1)
    (p a b c x y z : T) (hne : [p,a,b,c,x,y,z].Nodup)
    (pa : R p a) (pb : R p b) (pc : R p c) (aa : R a a) (bb : R b b) (s : ℕ) (cc : s = 0 ∨ s = 1 ∧ R c c)
    (ax : R a x) (byy : R b y) (cz : R c z) (xy : R x y) (xz : R x z) (yz : R y z) :
    ∃ M : Matrix (Fin n) (Fin n) Bool, M.IsSymm ∧
      (∀ i i' j j', i ≠ i' → j ≠ j' →
        ¬ (M i j = true ∧ M i j' = true ∧ M i' j = true ∧ M i' j' = true)) ∧
      (Q*Q+Q+1)*(Q+1)+(20+s) ≤
        (Finset.univ.filter fun p : Fin n × Fin n => M p.1 p.2 = true).card + 14*(Q+1) := by
  classical
  let f (u v : T) := if R u v then 1 else (0:ℕ)
  have eqs (u v : T) : f u v = f v u := by
    simp only [f,show R u v ↔ R v u from ⟨hs u v,hs v u⟩]
  have reg (u : T) : ∑ v, f u v = Q+1 := by
    simpa [f,Nat.card_eq_fintype_card,Fintype.card_subtype] using hd u
  have e (u v : T) (h : R u v) : f u v = 1 := if_pos h
  have low : s ≤ f c c := by
    rcases cc with h0|⟨h1,hcc⟩
    · rw [h0]; exact Nat.zero_le _
    · rw [h1,e _ _ hcc]
  have bound := marks_floor f eqs p a b c x y z hne (e _ _ pa) (e _ _ pb) (e _ _ pc)
    (e _ _ aa) (e _ _ bb) s low (e _ _ ax) (e _ _ byy) (e _ _ cz)
    (e _ _ xy) (e _ _ xz) (e _ _ yz)
  let S := [p,a,b,c,x,y,z].toFinset
  let U := univ \ S
  have hc : S.card = 7 := List.toFinset_card_of_nodup hne
  have hu : Fintype.card ↥U = n := by
    rw [Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ,hc,hT,hn]
  let e' : Fin n ≃ ↥U := (Fintype.equivFinOfCardEq hu).symm
  let g (i : Fin n) := (e' i).val
  let M : Matrix (Fin n) (Fin n) Bool := fun i j => decide (R (g i) (g j))
  have inj : Function.Injective g := fun _ _ h => e'.injective (Subtype.ext h)
  refine ⟨M,?_,?_,?_⟩
  · apply Matrix.IsSymm.ext
    intro i j
    change decide (R (g j) (g i)) = decide (R (g i) (g j))
    rw [show R (g j) (g i) ↔ R (g i) (g j) from ⟨hs _ _,hs _ _⟩]
  · rintro i i' j j' hi hj ⟨a₁,a₂,a₃,a₄⟩
    exact hj (inj (hr _ _ _ _ (inj.ne hi) (of_decide_eq_true a₁)
      (of_decide_eq_true a₂) (of_decide_eq_true a₃) (of_decide_eq_true a₄)))
  · have entry (i j : Fin n) : (if M i j = true then 1 else (0:ℕ)) = f (g i) (g j) := by
      simp [M,f]
    have move (l : T → ℕ) : ∑ i, l (g i) = ∑ t ∈ U, l t := by
      unfold g
      rw [Equiv.sum_comp e' (fun t : ↥U => l t.val),sum_coe_sort]
    rw [card_filter,Fintype.sum_prod_type]
    simp_rw [entry,fun i => move (f (g i)),move (fun t => ∑ v ∈ U, f t v)]
    have count := remove_rows f eqs _ reg S
    rw [hc,hT] at count
    rw [show 14 = 2*7 by decide, count]
    exact Nat.add_le_add_left bound _

end RankThreeSwitch

namespace RankThreeSwitch
open QuadraticAlgebra
variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 2000000 in
theorem skew_delete (h2 : (2:K) ≠ 0) (hm : ¬IsSquare (-1:K))
    (Q n : ℕ) (hQ : Q = Fintype.card K * Fintype.card K) (hn : n = Q*Q+Q+1-7) :
    ∃ M : Matrix (Fin n) (Fin n) Bool, M.IsSymm ∧
      (∀ i i' j j', i ≠ i' → j ≠ j' →
        ¬ (M i j = true ∧ M i j' = true ∧ M i' j = true ∧ M i' j' = true)) ∧
      (Q*Q+Q+1)*(Q+1)+21 ≤
        (Finset.univ.filter fun p : Fin n × Fin n => M p.1 p.2 = true).card + 14*(Q+1) := by
  classical
  obtain ⟨b,hb⟩ := skew_parameter h2
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hb (by simp)
  let t := (-1:K)
  have ht : ¬IsSquare t := hm
  let f := b^2+1
  let g := b^2+1
  let h := (-1:K)
  have hf : f ≠ 0 := fun e => hb (by change IsSquare f; rw [e]; exact IsSquare.zero)
  have hg : g ≠ 0 := hf
  have hh : h ≠ 0 := neg_ne_zero.mpr one_ne_zero
  let _ : Fact (∀ r : K, r^2 ≠ t + 0*r) := ⟨fact_nonsquare ht⟩
  let _ : Fintype (QuadraticAlgebra K t 0) := Fintype.ofEquiv (K × K) (equivProd t 0).symm
  have hE : Fintype.card (QuadraticAlgebra K t 0) = Q := by
    rw [Fintype.card_congr (equivProd t 0),Fintype.card_prod,hQ]
  have hT : Fintype.card (((QuadraticAlgebra K t 0) × (QuadraticAlgebra K t 0)) ⊕ Option (QuadraticAlgebra K t 0)) = Q*Q+Q+1 := by simp [hE,add_assoc]
  let F : (QuadraticAlgebra K t 0) := ⟨f,0⟩
  let G : (QuadraticAlgebra K t 0) := ⟨g,0⟩
  let H : (QuadraticAlgebra K t 0) := ⟨h,0⟩
  have nz (s : K) (ne : s ≠ 0) : (⟨s,0⟩ : (QuadraticAlgebra K t 0)) ≠ 0 := fun e => ne (congrArg re e)
  have st (s : K) : starRingAut (⟨s,0⟩ : (QuadraticAlgebra K t 0)) = ⟨s,0⟩ := by simp
  obtain ⟨x,y,z,R,h₀,h₁,h₂,hs,hr,hd,hR⟩ := chart_switch (K := (QuadraticAlgebra K t 0))
    starRingAut (fun a => star_star a) (fun a => IsSquare a.norm)
    (fun a => by rw [starRingAut_apply,norm_star]) (norm_balance t)
    F G H (nz _ hf) (nz _ hg) (nz _ hh) (st _) (st _) (st _)
  rw [hE] at hd
  let i : (QuadraticAlgebra K t 0) := ⟨0,1⟩
  let w : (QuadraticAlgebra K t 0) := ⟨-1,b⟩
  let v : (QuadraticAlgebra K t 0) := ⟨b,1⟩
  let P : (((QuadraticAlgebra K t 0) × (QuadraticAlgebra K t 0)) ⊕ Option (QuadraticAlgebra K t 0)) := .inl (i,w)
  let A : (((QuadraticAlgebra K t 0) × (QuadraticAlgebra K t 0)) ⊕ Option (QuadraticAlgebra K t 0)) := .inr (some v)
  let B : (((QuadraticAlgebra K t 0) × (QuadraticAlgebra K t 0)) ⊕ Option (QuadraticAlgebra K t 0)) := .inl (0,w)
  let C : (((QuadraticAlgebra K t 0) × (QuadraticAlgebra K t 0)) ⊕ Option (QuadraticAlgebra K t 0)) := .inl (i,0)
  let X : (((QuadraticAlgebra K t 0) × (QuadraticAlgebra K t 0)) ⊕ Option (QuadraticAlgebra K t 0)) := .inl (0,0)
  let Y : (((QuadraticAlgebra K t 0) × (QuadraticAlgebra K t 0)) ⊕ Option (QuadraticAlgebra K t 0)) := .inr (some 0)
  let Z : (((QuadraticAlgebra K t 0) × (QuadraticAlgebra K t 0)) ⊕ Option (QuadraticAlgebra K t 0)) := .inr none
  have hne : [P,A,B,C,X,Y,Z].Nodup := by
    have ni : i ≠ 0 := fun e => one_ne_zero (congrArg im e)
    have nw : w ≠ 0 := fun e => neg_ne_zero.mpr one_ne_zero (congrArg re e)
    have nv : v ≠ 0 := fun e => one_ne_zero (congrArg im e)
    simp [P,A,B,C,X,Y,Z,ni,nw,nv,Ne.symm ni]
  have neg₁ := square_times h2 hb
  have neg₂ := square_times (mul_ne_zero h2 hb0) hb
  refine delete_floor R Q n hT hn hs hr hd P A B C X Y Z hne ?_ ?_ ?_ ?_ ?_ 1 (Or.inr ⟨rfl,?_⟩) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    apply (hR _ _).mpr
    simp only [P,A,B,C,X,Y,Z,fun r s => (h₀ r s).1,fun r s => (h₀ r s).2.1,
      fun r s => (h₀ r s).2.2,fun r => (h₁ r).1,fun r => (h₁ r).2.1,fun r => (h₁ r).2.2,
      h₂.1,h₂.2.1,h₂.2.2,starRingAut_apply,star_zero,star_one,mul_zero,mul_one,
      zero_add,add_zero]
  · right
    constructor
    · ext <;> simp [v,i,w,G,H,t,g,h]
      ring
    · convert neg₁ using 2
      simp [norm_def,v,i,w,G,H,t,g,h]
      ring
  · right
    constructor
    · ext <;> simp [w,F,H,t,f,h]
      ring
    · convert neg₂ using 2
      simp [norm_def,w,F,H,t,f,h]
      ring
  · left
    constructor
    · ext <;> simp [i,F,G,t,f,g]
    · use 2*f
      simp [norm_def,i,F,G,t,f,g]
      ring
  · right
    constructor
    · ext <;> simp [v,G,H,t,g,h]
      ring
    · convert neg₁ using 2
      simp [norm_def,v,G,H,t,g,h]
      ring
  · right
    constructor
    · ext <;> simp [w,F,H,t,f,h]
      ring
    · convert neg₂ using 2
      simp [norm_def,w,F,H,t,f,h]
      ring
  · left
    constructor
    · ext <;> simp [i,F,G,t,f,g]
    · use 2*f
      simp [norm_def,i,F,G,t,f,g]
      ring
  all_goals exact Or.inl ⟨trivial, by simp⟩

end RankThreeSwitch

namespace RankThreeSwitch
open QuadraticAlgebra
variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 3000000 in
theorem twin_delete (h2 : (2:K) ≠ 0) (hm : IsSquare (-1:K))
    (Q n : ℕ) (hQ : Q = Fintype.card K * Fintype.card K) (hn : n = Q*Q+Q+1-7) :
    ∃ M : Matrix (Fin n) (Fin n) Bool, M.IsSymm ∧
      (∀ i i' j j', i ≠ i' → j ≠ j' →
        ¬ (M i j = true ∧ M i j' = true ∧ M i' j = true ∧ M i' j' = true)) ∧
      (Q*Q+Q+1)*(Q+1)+21 ≤
        (Finset.univ.filter fun p : Fin n × Fin n => M p.1 p.2 = true).card + 14*(Q+1) := by
  classical
  obtain ⟨b,hb,hb'⟩ := twin_parameter h2 hm
  have hne₁ : b^2-1 ≠ 0 := fun e => hb (by rw [e]; exact IsSquare.zero)
  obtain ⟨t,ht,htb⟩ : ∃ t : K, ¬IsSquare t ∧ t*(b^2-1) = 1 :=
    ⟨(b^2-1)⁻¹,mt isSquare_inv.mp hb,inv_mul_cancel₀ hne₁⟩
  have tn : t ≠ 0 := fun e => ht (by rw [e]; exact IsSquare.zero)
  let f := -t
  let g := (1:K)
  let h := b-1
  have hf : f ≠ 0 := neg_ne_zero.mpr tn
  have hg : g ≠ 0 := one_ne_zero
  have hh : h ≠ 0 := sub_ne_zero.mpr fun e => hne₁ (by simp [e])
  let _ : Fact (∀ r : K, r^2 ≠ t + 0*r) := ⟨fact_nonsquare ht⟩
  let _ : Fintype (QuadraticAlgebra K t 0) := Fintype.ofEquiv (K × K) (equivProd t 0).symm
  have hE : Fintype.card (QuadraticAlgebra K t 0) = Q := by
    rw [Fintype.card_congr (equivProd t 0),Fintype.card_prod,hQ]
  have hT : Fintype.card (((QuadraticAlgebra K t 0) × (QuadraticAlgebra K t 0)) ⊕ Option (QuadraticAlgebra K t 0)) = Q*Q+Q+1 := by simp [hE,add_assoc]
  let F : (QuadraticAlgebra K t 0) := ⟨f,0⟩
  let G : (QuadraticAlgebra K t 0) := ⟨g,0⟩
  let H : (QuadraticAlgebra K t 0) := ⟨h,0⟩
  have nz (s : K) (ne : s ≠ 0) : (⟨s,0⟩ : (QuadraticAlgebra K t 0)) ≠ 0 := fun e => ne (congrArg re e)
  have st (s : K) : starRingAut (⟨s,0⟩ : (QuadraticAlgebra K t 0)) = ⟨s,0⟩ := by simp
  obtain ⟨x,y,z,R,h₀,h₁,h₂,hs,hr,hd,hR⟩ := chart_switch (K := (QuadraticAlgebra K t 0))
    starRingAut (fun a => star_star a) (fun a => IsSquare a.norm)
    (fun a => by rw [starRingAut_apply,norm_star]) (norm_balance t)
    F G H (nz _ hf) (nz _ hg) (nz _ hh) (st _) (st _) (st _)
  rw [hE] at hd
  let i : (QuadraticAlgebra K t 0) := ⟨0,1⟩
  let r : (QuadraticAlgebra K t 0) := ⟨1,b⟩
  let s : (QuadraticAlgebra K t 0) := ⟨-1,b⟩
  let m : (QuadraticAlgebra K t 0) := ⟨(b+1)*t,-1⟩
  let l : (QuadraticAlgebra K t 0) := ⟨-((b+1)*t),-1⟩
  let P : (((QuadraticAlgebra K t 0) × (QuadraticAlgebra K t 0)) ⊕ Option (QuadraticAlgebra K t 0)) := .inl (i,i)
  let A : (((QuadraticAlgebra K t 0) × (QuadraticAlgebra K t 0)) ⊕ Option (QuadraticAlgebra K t 0)) := .inl (s,m)
  let B : (((QuadraticAlgebra K t 0) × (QuadraticAlgebra K t 0)) ⊕ Option (QuadraticAlgebra K t 0)) := .inl (r,l)
  let C : (((QuadraticAlgebra K t 0) × (QuadraticAlgebra K t 0)) ⊕ Option (QuadraticAlgebra K t 0)) := .inl (i,0)
  let X : (((QuadraticAlgebra K t 0) × (QuadraticAlgebra K t 0)) ⊕ Option (QuadraticAlgebra K t 0)) := .inl (r,0)
  let Y : (((QuadraticAlgebra K t 0) × (QuadraticAlgebra K t 0)) ⊕ Option (QuadraticAlgebra K t 0)) := .inl (s,0)
  let Z : (((QuadraticAlgebra K t 0) × (QuadraticAlgebra K t 0)) ⊕ Option (QuadraticAlgebra K t 0)) := .inr none
  have hne : [P,A,B,C,X,Y,Z].Nodup := by
    have ne : (1:K) ≠ -1 := fun e => h2 (by
      simpa only [one_add_one_eq_two] using eq_neg_iff_add_eq_zero.mp e)
    simp [P,A,B,C,X,Y,Z,i,r,s,m,l,QuadraticAlgebra.ext_iff,ne,Ne.symm ne]
  have hnq : ¬IsSquare (-(b^2-2)) := fun e => hb' (by simpa using hm.mul e)
  have neg := square_times (mul_ne_zero h2 tn) hnq
  refine delete_floor R Q n hT hn hs hr hd P A B C X Y Z hne ?_ ?_ ?_ ?_ ?_ 1 (Or.inr ⟨rfl,?_⟩) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    apply (hR _ _).mpr
    simp only [P,A,B,C,X,Y,Z,fun r s => (h₀ r s).1,fun r s => (h₀ r s).2.1,
      fun r s => (h₀ r s).2.2,
      h₂.1,h₂.2.1,h₂.2.2,starRingAut_apply,star_zero,star_one,mul_zero,mul_one,add_zero]
  · left
    constructor
    · ext <;> simp [i,F,G,H,f,g,h,s,m] <;> first | ring1 | linear_combination htb
    · use 2*t
      simp [norm_def,i,F,G,H,f,g,h,s,m]
      linear_combination (-t*(t*(b^2-1)-1))*htb
  · left
    constructor
    · ext <;> simp [i,F,G,H,f,g,h,r,l] <;> first | ring1 | linear_combination -htb
    · use 2*t
      simp [norm_def,i,F,G,H,f,g,h,r,l]
      linear_combination (-t*(t*(b^2-1)-1))*htb
  · left
    constructor
    · ext <;> simp [i,F,G,f,g]
    · use 2*t
      simp [norm_def,i,F,G,f,g]
      ring
  · right
    constructor
    · ext <;> simp [s,m,F,G,H,f,g,h] <;> first | ring1 | linear_combination ((b+1)*t-1)*htb
    · convert neg using 2
      simp [norm_def,s,m,F,G,H,f,g,h]
      linear_combination loop_norm b t htb
  · right
    constructor
    · ext <;> simp [r,l,F,G,H,f,g,h] <;> first | ring1 | linear_combination ((b+1)*t-1)*htb
    · convert neg using 2
      simp [norm_def,r,l,F,G,H,f,g,h]
      linear_combination loop_norm b t htb
  · left
    constructor
    · ext <;> simp [i,F,G,f,g]
    · use 2*t
      simp [norm_def,i,F,G,f,g]
      ring
  · left
    constructor
    · ext <;> simp [s,r,F,G,f,g]
      linear_combination htb
    · use 2*b*t
      simp [norm_def,s,r,F,G,f,g]
      linear_combination side_norm b t htb
  · left
    constructor
    · ext <;> simp [s,r,F,G,f,g]
      linear_combination htb
    · use 2*b*t
      simp [norm_def,s,r,F,G,f,g]
      linear_combination side_norm b t htb
  · exact Or.inl ⟨trivial, by simp⟩
  · left
    constructor
    · ext <;> simp [s,r,F,G,f,g]
      linear_combination htb
    · use 2*b*t
      simp [norm_def,s,r,F,G,f,g]
      linear_combination side_norm b t htb
  all_goals exact Or.inl ⟨trivial, by simp⟩

end RankThreeSwitch

namespace RankThreeSwitch

/-- A symmetric matrix meeting the seven-deletion bound at every odd square
prime-power plane order. The upper bound is a separate statement. -/
theorem odd_square_lower (p k : ℕ) (hp : p.Prime) (ho : 2 < p) (hk : 0 < k)
    (Q n : ℕ) (hQ : Q = p^k*p^k) (hn : n = Q*Q+Q+1-7) :
    ∃ M : Matrix (Fin n) (Fin n) Bool, M.IsSymm ∧
      (∀ i i' j j', i ≠ i' → j ≠ j' →
        ¬ (M i j = true ∧ M i j' = true ∧ M i' j = true ∧ M i' j' = true)) ∧
      (Q*Q+Q+1)*(Q+1)+21 ≤
        (Finset.univ.filter fun p : Fin n × Fin n => M p.1 p.2 = true).card + 14*(Q+1) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p k)
  have card : Fintype.card (GaloisField p k) = p^k := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p k hk.ne']
  have h2 : (2:GaloisField p k) ≠ 0 := by
    rw [← Nat.cast_two,ne_eq,CharP.cast_eq_zero_iff (GaloisField p k) p]
    exact fun h => ho.not_ge (Nat.le_of_dvd Nat.zero_lt_two h)
  rw [← card] at hQ
  by_cases hm : IsSquare (-1:GaloisField p k)
  · exact twin_delete h2 hm Q n hQ hn
  · exact skew_delete h2 hm Q n hQ hn

end RankThreeSwitch

/- Integer formulation of the selected-pair and local budgets used
in the heavy row method of Jason Davies, Hexagon 2612.04024v1. -/

namespace SevenBudget
open Finset

variable {T : Type*} [Fintype T]

theorem pair_one (f : T → T → ℤ) (h : ∀ i j, f i j = 0 ∨ f i j = 1)
    (hr : ∀ i k j l, i ≠ k → f i j = 1 → f i l = 1 → f k j = 1 → f k l = 1 → j = l)
    (i k : T) (hne : i ≠ k) : (∑ j, f i j * f k j) ≤ 1 := by
  by_cases hx : ∃ j, f i j = 1 ∧ f k j = 1
  · obtain ⟨j,hij,hkj⟩ := hx
    rw [sum_eq_single j]
    · simp [hij,hkj]
    · intro l _ hlj
      rcases h i l with hil|hil
      · rw [hil,zero_mul]
      rcases h k l with hkl|hkl
      · rw [hkl,mul_zero]
      exact (hlj (hr i k l j hne hil hij hkl hkj)).elim
    · intro hj
      exact (hj (mem_univ _)).elim
  · have ht (j : T) : f i j * f k j = 0 := by
      rcases h i j with h₁|h₁
      · rw [h₁,zero_mul]
      rcases h k j with h₂|h₂
      · rw [h₂,mul_zero]
      exact (hx ⟨j,h₁,h₂⟩).elim
    simp [ht]

theorem neighbors (f : T → T → ℤ) (h : ∀ i j, f i j = 0 ∨ f i j = 1)
    (hr : ∀ i k j l, i ≠ k → f i j = 1 → f i l = 1 → f k j = 1 → f k l = 1 → j = l)
    (S : Finset T) (i : T) (hi : i ∈ S) :
    (∑ j, f i j * ((∑ k ∈ S, f k j)-1)) ≤ (S.card : ℤ)-1 := by
  classical
  have one (j : T) : f i j * ((∑ k ∈ S, f k j)-1) =
      ∑ k ∈ S.erase i, f i j * f k j := by
    rw [← add_sum_erase S _ hi,← mul_sum]
    rcases h i j with e|e <;> rw [e] <;> ring
  simp_rw [one]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ S.erase i, (1:ℤ) :=
      sum_le_sum fun k hk => pair_one f h hr i k (mem_erase.mp hk).1.symm
    _ = _ := by
      rw [sum_const,card_erase_of_mem hi,nsmul_eq_mul,mul_one,Int.natCast_sub
        (show 1 ≤ S.card from card_pos.mpr ⟨i,hi⟩)]
      rfl

theorem selected (f : T → T → ℤ) (h : ∀ i j, f i j = 0 ∨ f i j = 1)
    (hr : ∀ i k j l, i ≠ k → f i j = 1 → f i l = 1 → f k j = 1 → f k l = 1 → j = l)
    (S U : Finset T) (hs : S ⊆ U) :
    (∑ j, (∑ i ∈ S, f i j) * ((∑ k ∈ U, f k j)-1)) ≤ (S.card : ℤ)*(U.card-1 : ℤ) := by
  simp_rw [sum_mul]
  rw [sum_comm]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := S) (fun i hi => neighbors f h hr U i (hs hi))

end SevenBudget

namespace SevenBudget

open Finset
variable {T : Type*}

theorem light_total [Fintype T] (q a : ℤ) (v : T → ℤ) (S : Finset T)
    (hs : ∀ i, i ∈ S ↔ q+1 ≤ v i)
    (he : q*Fintype.card T + a ≤ ∑ i, v i) :
    q*S.card + a ≤ ∑ i ∈ S, v i := by
  classical
  have h : ∑ i ∈ univ \ S, v i ≤ ∑ _ ∈ univ \ S, q := by
    apply sum_le_sum
    intro i hi
    have hh := mt (hs i).mpr (mem_sdiff.mp hi).2
    omega
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset (subset_univ _),card_univ,
      Int.natCast_sub (card_le_univ S)] at h
  rw [← sum_sdiff (subset_univ S)] at he
  linarith only [h,he]

theorem heavy_marks (q : ℤ) (v : T → ℤ) (S : Finset T)
    (hs : ∀ i, i ∈ S ↔ q+1 ≤ v i) :
    (q+1)*S.card ≤ ∑ i ∈ S, v i := by
  have h : ∑ _ ∈ S, (q+1) ≤ ∑ i ∈ S, v i :=
    sum_le_sum fun i hi => (hs i).mp hi
  rwa [sum_const,nsmul_eq_mul,mul_comm] at h

theorem overlap_side [Fintype T] (q a h : ℤ) (hq : 1 ≤ q) (x d : T → ℤ)
    (hx : ∀ j, 0 ≤ x j) (hxd : ∀ j, x j ≤ d j)
    (K : Finset T) (hk : ∀ j, j ∈ K ↔ q+1 ≤ d j)
    (he : q * Fintype.card T + a ≤ ∑ j, d j)
    (hm : (∑ j, x j * (d j-1)) ≤ h * (Fintype.card T-1 : ℤ)) :
    (q-1)*(∑ j, x j) + (∑ j ∈ K, x j) ≤
      h*(Fintype.card T-1 : ℤ) + (q-1)*((∑ j ∈ K, d j) - q*K.card - a) := by
  classical
  let L := univ \ K
  have low : ∑ j ∈ L, ((q-1)*x j - (q-1)*(q-d j)) ≤ ∑ j ∈ L, x j * (d j-1) := by
    apply sum_le_sum
    intro j hj
    have hh := mt (hk j).mpr (mem_sdiff.mp hj).2
    have h : d j ≤ q := by omega
    by_cases eq : d j = q
    · rw [eq]
      linarith
    · have ht : x j ≤ q-1 := by have := hxd j; omega
      linarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h)]
  have high : ∑ j ∈ K, ((q-1)*x j + x j) ≤ ∑ j ∈ K, x j * (d j-1) := by
    apply sum_le_sum
    intro j hj
    linarith only [mul_nonneg (hx j) (sub_nonneg.mpr ((hk j).mp hj))]
  rw [sum_sub_distrib,← mul_sum,← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul] at low
  rw [sum_add_distrib,← mul_sum] at high
  have hl : (L.card : ℤ) = Fintype.card T - (K.card : ℤ) := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Int.natCast_sub (card_le_univ K)]
  have e : q*(Fintype.card T : ℤ)+a ≤ (∑ j ∈ L, d j) + ∑ j ∈ K, d j :=
    by rw [show L = univ \ K from rfl, sum_sdiff (subset_univ K)]; exact he
  have v := mul_le_mul_of_nonneg_left e (sub_nonneg.mpr hq)
  rw [← sum_sdiff (subset_univ K) (f := x)]
  change (q-1)*((∑ j ∈ L, x j) + ∑ j ∈ K, x j) + _ ≤ _
  have c := (add_le_add low high).trans (show
      (∑ j ∈ L, x j * (d j-1)) + (∑ j ∈ K, x j * (d j-1)) ≤ h * (Fintype.card T-1 : ℤ)
      from by rw [show L = univ \ K from rfl, sum_sdiff (subset_univ K)]; exact hm)
  rw [hl] at c
  linarith only [c,v]

end SevenBudget

namespace SevenBudget

open Finset
variable {T : Type*}

theorem consecutive (r : ℤ) : 0 ≤ r*(r+1) := by
  rcases le_or_gt 0 r with h|h
  · exact mul_nonneg h (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem surplus [Fintype T] (x : T → ℤ) (h L : ℤ)
    (hp : ∑ i, x i*(x i-1) ≤ h*(h-1)) (K : Finset T) :
    2*L*(∑ i, x i) - Fintype.card T*L*(L+1) +
      ∑ i ∈ K, (L-x i)*(L-x i+1) ≤ h*(h-1) := by
  have le : ∑ i ∈ K, (L-x i)*(L-x i+1) ≤ ∑ i, (L-x i)*(L-x i+1) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros;apply consecutive)
  have eq : ∑ i, x i*(x i-1) = ∑ i, (2*L*x i - L*(L+1) + (L-x i)*(L-x i+1)) := by
    exact sum_congr rfl fun _ _ => by ring
  rw [eq,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at hp
  linarith only [hp,le]

theorem two_tangent [Fintype T] (x : T → ℤ) (h L : ℤ)
    (hp : ∑ i, x i*(x i-1) ≤ h*(h-1)) (K : Finset T) :
    2*L*(∑ i, x i) - Fintype.card T*L*(L+1) + (4*L-2)*K.card - 4*(∑ i ∈ K,x i)
     ≤ h*(h-1) := by
  have le : ∑ i ∈ K, ((4*L-2)-4*x i) ≤ ∑ i ∈ K, (L-x i)*(L-x i+1) := by
    apply sum_le_sum
    intro i _
    linarith only [consecutive (L-x i-2)]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at le
  linarith only [le,surplus x h L hp K]

theorem square_budget (K : Finset T) (r : T → ℤ) (h D : ℤ)
    (hh : 0 < h) (hk : (K.card : ℤ) ≤ h) (hd : 0 ≤ D) (hs : D ≤ ∑ i ∈ K, r i) :
    D^2+h*D ≤ h*(∑ i ∈ K, r i*(r i+1)) := by
  have le : ∑ i ∈ K, ((2*D+h)*h*r i - D^2) ≤ ∑ i ∈ K, h^2*(r i*(r i+1)) := by
    apply sum_le_sum
    intro i _
    linarith only [sq_nonneg (h*r i - D)]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,← mul_sum] at le
  have t := mul_le_mul_of_nonneg_left hs (mul_nonneg (show 0 ≤ 2*D+h by omega) hh.le)
  have u := mul_le_mul_of_nonneg_right hk (sq_nonneg D)
  apply le_of_mul_le_mul_left _ hh
  linarith only [le,t,u]

theorem cap_marks [Fintype T] (x : T → ℤ) (m j q : ℤ) (hj : 0 ≤ j)
    (hx : (q+1)*m ≤ ∑ i, x i) (hp : ∑ i, x i*(x i-1) ≤ m*(m-1)) :
    2*j*(q+1)*m-Fintype.card T*j*(j+1) ≤ m*(m-1) := by
  have hc := surplus x m j hp ∅
  rw [sum_empty] at hc
  linarith only [hc,mul_le_mul_of_nonneg_left hx hj]

end SevenBudget

/- The seven-deletion specialization of the counting method of J. Davies,
Hexagon 2612.04024v1, Sections 2 and 3. At q at least seven, the same
tangent offset 2 suffices in both high ranges. -/
namespace SevenBudget
open Finset

variable {T : Type*} [Fintype T]

theorem low_count (q h : ℤ) (hq : 7 ≤ q) (hn : (Fintype.card T : ℤ) = q^2+q-6)
    (hh : 0 < h) (x : T → ℤ) (K : Finset T) (hk : (K.card : ℤ) ≤ h)
    (hX : 2*(∑ i ∈ K, x i) ≤ (2*q-7)*(h+K.card) - 2*(q-1)*(q-3)^2)
    (hp : ∑ i, x i*(x i-1) ≤ h*(h-1))
    (hx : q*h+(q-3)^2 ≤ ∑ i, x i) :
    (q-3)^2 < h := by
  by_contra! hl
  let L := q-4
  let u := h-(q-3)^2
  let D := 2*h-(q-1)*u
  have hl0 : 0 ≤ L := by dsimp [L];omega
  have hu : u ≤ 0 := sub_nonpos.mpr hl
  have hd : 0 ≤ D := by
    unfold D
    linarith only [hh,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ q-1 by omega) hu]
  have hs : D ≤ ∑ i ∈ K, (L-x i) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    unfold D L u
    linarith only [hX,hk]
  have sq := square_budget K (fun i => L-x i) h D hh hk hd hs
  have base := surplus x h L hp K
  rw [hn] at base
  have bounds : h*(2*L*(q*h+(q-3)^2)-(q^2+q-6)*L*(L+1)) + (D^2+h*D) ≤ h*(h*(h-1)) := by
    have step := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*L by omega)
    linarith only [mul_le_mul_of_nonneg_left base hh.le,
      mul_le_mul_of_nonneg_left step hh.le,sq]
  have result : h*(6*(q-3)+(q+6)*(-u)) + ((q-1)^2-h)*u^2 ≤ 0 := by
    dsimp [D,L,u] at bounds ⊢
    linarith only [bounds]
  have pos : 0 < 6*(q-3)+(q+6)*(-u) := by
    linarith only [hq, mul_nonneg (show 0 ≤ q+6 by omega) (neg_nonneg.mpr hu)]
  have ne : 0 ≤ (q-1)^2-h := by linarith only [hq,hl]
  linarith only [result,mul_pos hh pos,mul_nonneg ne (sq_nonneg u)]

theorem high_count (q h : ℤ) (hq : 7 ≤ q) (hn : (Fintype.card T : ℤ) = q^2+q-6)
    (x : T → ℤ) (K : Finset T) (hk : (K.card : ℤ) ≤ h)
    (hX : 2*(∑ i ∈ K, x i) ≤ (2*q-7)*(h+K.card) - 2*(q-1)*(q-3)^2)
    (hp : ∑ i, x i*(x i-1) ≤ h*(h-1))
    (hx : (q+1)*h ≤ ∑ i, x i) (hl : (q-3)^2 < h) (hc : h < (q-3)^2+2*q-4) : False := by
  let u := h-(q-3)^2
  have hu : 0 < u := sub_pos.mpr hl
  have hv : u ≤ 2*q-5 := by dsimp [u];omega
  by_cases he : u ≤ q-3
  · have ht := two_tangent x h (q-4) hp K
    rw [hn] at ht
    have ht' := mul_le_mul_of_nonneg_left hx (show 0 ≤ q-4 by omega)
    have f : 6*(q-3)+(2*q-15)*u-u^2 ≤ 0 := by
      dsimp [u]
      linarith only [ht,ht',hX,hk]
    have extra : 0 ≤ (q-3-u)*(u+6) :=
      mul_nonneg (by omega) (by omega)
    linarith only [f,extra,mul_pos (show 0 < q-6 by omega) hu]
  · have ht := two_tangent x h (q-3) hp K
    rw [hn] at ht
    have ht' := mul_le_mul_of_nonneg_left hx (show 0 ≤ q-3 by omega)
    have f : (4*q-9)*u-u^2-2*q*(q-3) ≤ 0 := by
      dsimp [u]
      linarith only [ht,ht',hX]
    have extra := mul_nonneg (show 0 ≤ u-(q-2) by omega) (show 0 ≤ 2*q-5-u by omega)
    have bottom := mul_nonneg (show 0 ≤ q-2 by omega) (show 0 ≤ u-(q-2) by omega)
    linarith only [f,extra,bottom,mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ q-7 by omega)]

end SevenBudget

namespace SevenBudget
open Finset

variable {T : Type*}

theorem selected_count [Fintype T] (f : T → T → ℤ) (h : ∀ i j, f i j = 0 ∨ f i j = 1)
    (hr : ∀ i k j l, i ≠ k → f i j = 1 → f i l = 1 → f k j = 1 → f k l = 1 → j = l)
    (q a : ℤ) (hq : 1 ≤ q) (H K : Finset T)
    (hk : ∀ j, j ∈ K ↔ q+1 ≤ ∑ i, f i j)
    (he : q*Fintype.card T+a ≤ ∑ i, ∑ j, f i j) :
    (q-1)*(∑ i ∈ H, ∑ j, f i j) + (∑ i ∈ H, ∑ j ∈ K, f i j) ≤
      H.card*(Fintype.card T-1 : ℤ) + (q-1)*((∑ j ∈ K, ∑ i, f i j) - q*K.card - a) := by
  have hn (i j : T) : 0 ≤ f i j := by rcases h i j with h'|h' <;> omega
  rw [sum_comm (s := H) (t := univ),sum_comm (s := H) (t := K)]
  apply overlap_side q a H.card hq (fun j => ∑ i ∈ H, f i j) (fun j => ∑ i, f i j)
    (fun j => sum_nonneg fun i _ => hn i j) _ K hk
  · rwa [sum_comm]
  · simpa only [card_univ] using selected f h hr H univ (subset_univ H)
  · exact fun j => sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hn i j)

theorem transpose_rect (f : T → T → ℤ)
    (hr : ∀ i k j l, i ≠ k → f i j = 1 → f i l = 1 → f k j = 1 → f k l = 1 → j = l)
    (j l i k : T) (hne : j ≠ l) (a : f i j = 1) (b : f k j = 1) (c : f i l = 1)
    (d : f k l = 1) : i = k := by
  by_contra hi
  exact hne (hr i k j l hi a c b d)

theorem cap_heavy [Fintype T] (f : T → T → ℤ) (h : ∀ i j, f i j = 0 ∨ f i j = 1)
    (hr : ∀ i k j l, i ≠ k → f i j = 1 → f i l = 1 → f k j = 1 → f k l = 1 → j = l)
    (q : ℤ) (hq : 7 ≤ q) (hn : (Fintype.card T : ℤ) = q^2+q-6)
    (H : Finset T) (hh : ∀ i, i ∈ H ↔ q+1 ≤ ∑ j, f i j) :
    (H.card : ℤ) < (q-3)^2+2*q-4 := by
  let m := (q-3)^2+2*q-4
  have hm : 0 ≤ m := by dsimp [m]; linarith only [hq,sq_nonneg (q-3)]
  by_contra! ht
  obtain ⟨S,hs,hs'⟩ := exists_subset_card_eq (show m.toNat ≤ H.card by dsimp [m];omega)
  have hS : (S.card : ℤ) = m := by omega
  have hsum : (q+1)*S.card ≤ ∑ j, ∑ i ∈ S, f i j := by
    rw [sum_comm]
    have e : ∑ _ ∈ S, (q+1) ≤ ∑ i ∈ S, ∑ j, f i j :=
      sum_le_sum fun i hi => (hh i).mp (hs hi)
    rwa [sum_const,nsmul_eq_mul,mul_comm] at e
  have p := cap_marks (fun j => ∑ i ∈ S, f i j) S.card (q-3) q
    (by omega) hsum (selected f h hr S S (fun _ i => i))
  rw [hn,hS] at p
  dsimp [m] at p
  linarith only [p,hq]

end SevenBudget

namespace SevenBudget
open Finset

theorem oriented {T : Type*} [Fintype T] (f : T → T → ℤ)
    (h : ∀ i j, f i j = 0 ∨ f i j = 1)
    (hr : ∀ i k j l, i ≠ k → f i j = 1 → f i l = 1 → f k j = 1 → f k l = 1 → j = l)
    (q : ℤ) (hq : 7 ≤ q) (hn : (Fintype.card T : ℤ) = q^2+q-6)
    (H K : Finset T) (hh : ∀ i, i ∈ H ↔ q+1 ≤ ∑ j, f i j)
    (hk : ∀ j, j ∈ K ↔ q+1 ≤ ∑ i, f i j) (hle : K.card ≤ H.card)
    (he : q*Fintype.card T+(q-3)^2 ≤ ∑ i, ∑ j, f i j) : False := by
  let x (j : T) := ∑ i ∈ H, f i j
  let u := (H.card : ℤ)
  have hv : (K.card : ℤ) ≤ u := Int.ofNat_le.mpr hle
  have hp : ∑ j, x j*(x j-1) ≤ u*(u-1) := selected f h hr H H (fun _ i => i)
  have hs : q*u+(q-3)^2 ≤ ∑ j, x j := by
    unfold x
    rw [sum_comm]
    exact light_total q _ (fun i => ∑ j, f i j) H hh he
  have ht : (q+1)*u ≤ ∑ j, x j := by
    unfold x
    rw [sum_comm]
    exact heavy_marks q (fun i => ∑ j, f i j) H hh
  have ho : 2*(∑ j ∈ K, x j) ≤ (2*q-7)*(u+K.card)-2*(q-1)*(q-3)^2 := by
    have left := selected_count f h hr q _ (by omega) H K hk he
    have right := selected_count (fun i j => f j i) (fun i j => h j i)
      (transpose_rect f hr) q ((q-3)^2) (by omega) K H hh (by rwa [sum_comm])
    rw [sum_comm (s := H) (t := K)] at left
    rw [hn] at left right
    dsimp only [x,u]
    linarith only [left,right]
  have hu : 0 < u := by
    by_contra! hz
    have ca : H.card = 0 := by unfold u at hz;omega
    have e : H = ∅ := card_eq_zero.mp ca
    have hz' : (q-3)^2 ≤ 0 := by simpa [u,x,e] using hs
    linarith only [hz',mul_pos (show 0 < q-3 by omega) (show 0 < q-3 by omega)]
  exact high_count q u hq hn x K hv ho hp ht (low_count q u hq hn hu x K hv ho hp hs)
    (cap_heavy f h hr q hq hn H hh)

/-- Davies's upper inequality for deleting seven indices, specialized to Q ≥ 7. -/
theorem seven_upper (Q n : ℕ) (hq : 7 ≤ Q) (hn : n = Q*Q+Q+1-7)
    (A : Matrix (Fin n) (Fin n) Bool)
    (hr : ∀ i i' j j', i ≠ i' → j ≠ j' →
      ¬ (A i j = true ∧ A i j' = true ∧ A i' j = true ∧ A i' j' = true)) :
    (univ.filter fun p : Fin n × Fin n => A p.1 p.2 = true).card + 14*(Q+1) ≤
      (Q*Q+Q+1)*(Q+1)+21 := by
  classical
  let f (i j : Fin n) := if A i j then (1:ℤ) else 0
  have h (i j : Fin n) : f i j = 0 ∨ f i j = 1 := by
    unfold f
    split <;> simp
  have rect (i k j l : Fin n) (hi : i ≠ k)
      (a : f i j = 1) (b : f i l = 1) (c : f k j = 1) (d : f k l = 1) : j = l := by
    by_contra hj
    simp [f] at a b c d
    exact hr i k j l hi hj ⟨a,b,c,d⟩
  have mass : ((univ.filter fun p : Fin n × Fin n => A p.1 p.2 = true).card : ℤ) =
      ∑ i, ∑ j, f i j := by
    rw [card_filter,Fintype.sum_prod_type]
    simp [Nat.cast_sum,f]
  let q : ℤ := Q
  have hq' : 7 ≤ q := by unfold q;omega
  have side : (Fintype.card (Fin n) : ℤ) = q^2+q-6 := by
    rw [Fintype.card_fin,hn,Int.natCast_sub (by omega)]
    unfold q
    push_cast
    ring
  by_contra! bad
  have eb : q*Fintype.card (Fin n)+(q-3)^2 ≤ ∑ i, ∑ j, f i j := by
    have bi := Int.ofNat_lt.mpr bad
    push_cast at bi
    rw [← mass,side]
    unfold q
    linarith only [bi]
  let H := univ.filter (fun i => q+1 ≤ ∑ j, f i j)
  let K := univ.filter (fun j => q+1 ≤ ∑ i, f i j)
  have hh (i : Fin n) : i ∈ H ↔ q+1 ≤ ∑ j, f i j := by simp [H]
  have hk (j : Fin n) : j ∈ K ↔ q+1 ≤ ∑ i, f i j := by simp [K]
  rcases le_total K.card H.card with e|e
  · exact oriented f h rect q hq' side H K hh hk e eb
  · exact oriented (fun i j => f j i) (fun i j => h j i) (transpose_rect f rect)
      q hq' side K H hk hh e (by rwa [sum_comm])

end SevenBudget

namespace RankThreeSwitch

theorem ordinary_floor {K : Type*} [Field K] [Fintype K]
    (Q n s : ℕ) (hc : Q = Fintype.card K) (hn : n = Q*Q+Q+1-7)
    (hs : s = 0 ∨ s = 1 ∧ (2:K) = 0) :
    ∃ M : Matrix (Fin n) (Fin n) Bool, M.IsSymm ∧
      (∀ i i' j j', i ≠ i' → j ≠ j' →
        ¬ (M i j = true ∧ M i j' = true ∧ M i' j = true ∧ M i' j' = true)) ∧
      (Q*Q+Q+1)*(Q+1)+(20+s) ≤
        (Finset.univ.filter fun p : Fin n × Fin n => M p.1 p.2 = true).card + 14*(Q+1) := by
  classical
  obtain ⟨x,y,z,R,h₀,h₁,h₂,sym,hr,hd,hR⟩ := chart_switch (K := K)
    (RingEquiv.refl _) (fun _ => rfl) (fun _ => True)
    (fun _ => Iff.rfl) (by intros; exact Iff.rfl)
    (-1) (-1) 1 (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr one_ne_zero) one_ne_zero
    rfl rfl rfl
  have hT : Fintype.card ((K × K) ⊕ Option K) = Q*Q+Q+1 := by simp [hc,add_assoc]
  rw [← hc] at hd
  have edge (u v : (K × K) ⊕ Option K) :
      R u v ↔ -1*x u*x v + -1*y u*y v + 1*z u*z v = 0 := by
    simpa only [not_true_eq_false, and_false, or_false, and_true] using hR u v
  let P : (K × K) ⊕ Option K := .inl (1,1)
  let A : (K × K) ⊕ Option K := .inr (some 1)
  let B : (K × K) ⊕ Option K := .inl (0,1)
  let C : (K × K) ⊕ Option K := .inl (-1,0)
  let X : (K × K) ⊕ Option K := .inl (0,0)
  let Y : (K × K) ⊕ Option K := .inr (some 0)
  let Z : (K × K) ⊕ Option K := .inr none
  have hne : [P,A,B,C,X,Y,Z].Nodup := by simp [P,A,B,C,X,Y,Z]
  have cc : s = 0 ∨ s = 1 ∧ R C C := by
    rcases hs with h|⟨h,t⟩
    · exact Or.inl h
    · refine Or.inr ⟨h,?_⟩
      rw [edge]
      unfold C
      rw [(h₀ _ _).1,(h₀ _ _).2.1,(h₀ _ _).2.2]
      linear_combination -t
  refine delete_floor R Q n hT hn sym hr hd P A B C X Y Z hne ?_ ?_ ?_ ?_ ?_ s cc ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    rw [edge]
    simp [P,A,B,C,X,Y,Z,fun r t => (h₀ r t).1,fun r t => (h₀ r t).2.1,
      fun r t => (h₀ r t).2.2,fun r => (h₁ r).1,fun r => (h₁ r).2.1,fun r => (h₁ r).2.2,
      h₂.1,h₂.2.1,h₂.2.2]

end RankThreeSwitch

namespace SevenBudget
open RankThreeSwitch

theorem power_floor (p k Q n s : ℕ) (hp : p.Prime) (hk : 0 < k)
    (hQ : Q = p^k) (hn : n = Q*Q+Q+1-7) (hs : s = 0 ∨ s = 1 ∧ p = 2) :
    ∃ M : Matrix (Fin n) (Fin n) Bool, M.IsSymm ∧
      (∀ i i' j j', i ≠ i' → j ≠ j' →
        ¬ (M i j = true ∧ M i j' = true ∧ M i' j = true ∧ M i' j' = true)) ∧
      (Q*Q+Q+1)*(Q+1)+(20+s) ≤
        (Finset.univ.filter fun p : Fin n × Fin n => M p.1 p.2 = true).card + 14*(Q+1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p k)
  have hc : Q = Fintype.card (GaloisField p k) := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p k hk.ne',hQ]
  apply ordinary_floor Q n s hc hn
  rcases hs with hs|⟨hs,h⟩
  · exact Or.inl hs
  · refine Or.inr ⟨hs,?_⟩
    rw [← Nat.cast_two,CharP.cast_eq_zero_iff (GaloisField p k) p]
    exact dvd_of_eq h

/-- At seven deletions from an even or square prime-power order at least seven,
a symmetric matrix attains the absolute upper bound for all matrices. -/
theorem power_exact (p k Q n : ℕ) (hp : p.Prime) (hk : 0 < k)
    (hQ : Q = p^k) (hn : n = Q*Q+Q+1-7) (hq : 7 ≤ Q) (hs : p = 2 ∨ Even k) :
    ∃ M : Matrix (Fin n) (Fin n) Bool, M.IsSymm ∧
      (∀ i i' j j', i ≠ i' → j ≠ j' →
        ¬ (M i j = true ∧ M i j' = true ∧ M i' j = true ∧ M i' j' = true)) ∧
      (Finset.univ.filter fun p : Fin n × Fin n => M p.1 p.2 = true).card + 14*(Q+1)
        = (Q*Q+Q+1)*(Q+1)+21 ∧
      ∀ A : Matrix (Fin n) (Fin n) Bool,
        (∀ i i' j j', i ≠ i' → j ≠ j' →
          ¬ (A i j = true ∧ A i j' = true ∧ A i' j = true ∧ A i' j' = true)) →
        (Finset.univ.filter fun p : Fin n × Fin n => A p.1 p.2 = true).card ≤
          (Finset.univ.filter fun p : Fin n × Fin n => M p.1 p.2 = true).card := by
  have hl :
    ∃ M : Matrix (Fin n) (Fin n) Bool, M.IsSymm ∧
      (∀ i i' j j', i ≠ i' → j ≠ j' →
        ¬ (M i j = true ∧ M i j' = true ∧ M i' j = true ∧ M i' j' = true)) ∧
      (Q*Q+Q+1)*(Q+1)+21 ≤
        (Finset.univ.filter fun p : Fin n × Fin n => M p.1 p.2 = true).card + 14*(Q+1) := by
    by_cases ht : p = 2
    · exact power_floor p k Q n 1 hp hk hQ hn (Or.inr ⟨rfl,ht⟩)
    obtain ⟨e,he⟩ := hs.resolve_left ht
    have h2 := hp.two_le
    exact odd_square_lower p e hp (by omega) (by omega) Q n (by rw [hQ,he,pow_add]) hn
  obtain ⟨M,sm,rm,lb⟩ := hl
  refine ⟨M,sm,rm,le_antisymm (seven_upper Q n hq hn M rm) lb,?_⟩
  intro A ra
  have ou := seven_upper Q n hq hn A ra
  exact Nat.le_of_add_le_add_right (ou.trans lb)

end SevenBudget
namespace OMA.R_oeis_a072567_R1_H2_R2

open OMA.S_oeis_a072567

/-- Among odd nonsquare orders, transfer just the top weight, when attained. -/
def H1 : Prop :=
  ∀ p k : ℕ, p.Prime → 2 < p → Odd k → 7 ≤ p^k →
    let Q := p^k
    let n := Q*Q+Q+1-7
    (∃ A : Matrix (Fin n) (Fin n) Bool, rectangleFree A ∧
      numberOfOnes A + 14*(Q+1) = (Q*Q+Q+1)*(Q+1)+21) →
    ∃ B : Matrix (Fin n) (Fin n) Bool, B.IsSymm ∧ rectangleFree B ∧
      numberOfOnes B + 14*(Q+1) = (Q*Q+Q+1)*(Q+1)+21

/-- The remaining sizes outside the seven-deletion range of this argument. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n →
    (¬ ∃ p k h : ℕ, p.Prime ∧ 0 < k ∧ h ≤ 4 ∧ n = p^k*p^k+p^k+1-h) →
    (¬ ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ 7 ≤ p^k ∧ n = p^k*p^k+p^k+1-7) →
    ∃ B : Matrix (Fin n) (Fin n) Bool, B.IsSymm ∧ rectangleFree B ∧
      ∀ A : Matrix (Fin n) (Fin n) Bool, rectangleFree A → numberOfOnes A ≤ numberOfOnes B

theorem main : H1 → H2 → OMA.R_oeis_a072567_R1.H2 := by
  intro ht hu n hn he
  by_cases h : ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ 7 ≤ p^k ∧ n = p^k*p^k+p^k+1-7
  swap
  · exact hu n hn he h
  obtain ⟨p,k,hp,hk,hq,rfl⟩ := h
  let Q := p^k
  let m := Q*Q+Q+1-7
  let u := (Q*Q+Q+1)*(Q+1)
  have upper (A : Matrix (Fin m) (Fin m) Bool) (hr : rectangleFree A) :
      numberOfOnes A + 14*(Q+1) ≤ u + 21 :=
    SevenBudget.seven_upper Q m hq rfl A hr
  by_cases hs : p = 2 ∨ Even k
  · obtain ⟨B,s,r,_,a⟩ := SevenBudget.power_exact p k Q m hp hk rfl rfl hq hs
    exact ⟨B,s,r,a⟩
  by_cases hm : ∃ A : Matrix (Fin m) (Fin m) Bool, rectangleFree A ∧
      numberOfOnes A + 14*(Q+1) = u + 21
  · have hj : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm (fun e => hs (Or.inl e)))
    have ho : Odd k := Nat.not_even_iff_odd.mp (fun e => hs (Or.inr e))
    obtain ⟨B,s,r,b⟩ := ht p k hp hj ho hq hm
    refine ⟨B,s,r,fun A ra => ?_⟩
    exact Nat.le_of_add_le_add_right ((upper A ra).trans b.ge)
  obtain ⟨B,s,r,b⟩ := SevenBudget.power_floor p k Q m 0 hp hk rfl rfl (Or.inl rfl)
  refine ⟨B,s,r,fun A ra => ?_⟩
  have lt : numberOfOnes A + 14*(Q+1) < u + 21 :=
    lt_of_le_of_ne (upper A ra) (fun e => hm ⟨A,ra,e⟩)
  have lb : u+20 ≤ numberOfOnes B + 14*(Q+1) := b
  exact Nat.le_of_add_le_add_right ((Nat.le_of_lt_succ lt).trans lb)

end OMA.R_oeis_a072567_R1_H2_R2
