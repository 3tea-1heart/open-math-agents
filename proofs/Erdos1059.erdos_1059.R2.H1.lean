import OMAReductions.R_Erdos1059_erdos_1059_R2
import Mathlib
/-! Adapted from Johan Land, https://github.com/beetree/math_erdos_1059
   Prime avoidance for a sparse set of shifts (2026).
   Changes: specialized, pruned, combined and ported to Lean 4.33.1.
   Shortened local names for the single-file limit.

   先对原始 Dirichlet 特征的加权素数幂和使用 Vaughan 恒等式与大筛。
   wii 给出截至整数端点的均值界，wle 将它限制到 Q ≤ X^(1/50)。
   去掉高次素数幂并对区间两端作差后，wic 与 wib 分别给出以子类型和
   有限集为指标的同一个素数和估计。 -/
/- Primitive-character mean value. The Vaughan argument uses the BoundedGaps
   development of frenzymath/FormalPantheon, ffbb65c21afc8a36ace67720f1b0df1c63d26bd1
   (Apache 2.0), via the port bundled in Land's Analytic/VaughanSource.
   A. Akbary and K. Hambrook, Theorem 1.2, in the small-modulus range. -/

open Filter Asymptotics
open scoped Classical
-- Statement
section
namespace wa.wb
open scoped BigOperators
def wcn (q : ℕ) : Finset ℕ :=
  (Finset.range q).filter (Nat.Coprime · q)
theorem wdp {q : ℕ} (hq : 0 < q) :
    (wcn q).Nonempty := by
  by_cases hq1 : q = 1
  · subst q
    simp [wcn]
  · have hq0 : q ≠ 0 := Nat.ne_of_gt hq
    have h1q : 1 < q :=
      Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hq0, hq1⟩
    refine ⟨1, ?_⟩
    simp [wcn, h1q]
def whW (x q a : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter
    (fun n => n.Prime ∧ n % q = a % q)).card
def whV (x : ℕ) : ℕ :=
  Nat.primeCounting x
noncomputable def wio (x q a : ℕ) : ℝ :=
  |(whW x q a : ℝ) -
    (whV x : ℝ) / (Nat.totient q : ℝ)|
noncomputable def wga (x q : ℕ) : ℝ :=
  if hq : 0 < q then
    (wcn q).sup' (wdp hq)
      (wio x q)
  else 0
noncomputable def wgj (θ : ℝ) (x : ℕ) : ℕ :=
  ⌊Real.rpow (x : ℝ) θ⌋₊
def wfG (θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, 3 ≤ X₀ ∧
      ∀ x : ℕ, X₀ ≤ x →
        (∑ q ∈ Finset.Icc 1 (wgj θ x),
          wga x q) ≤
          C * (x : ℝ) / Real.rpow (Real.log (x : ℝ)) A
def wlk : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 / 2 → wfG θ
end wa.wb
end

-- WeightedStatement
section
namespace wa.wb
open scoped BigOperators ArithmeticFunction.vonMangoldt
noncomputable def weY (x q a : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 x with n % q = a % q,
    ArithmeticFunction.vonMangoldt n
noncomputable def wlh (x q a : ℕ) : ℝ :=
  |weY x q a -
    (x : ℝ) / (Nat.totient q : ℝ)|
noncomputable def wgb (x q : ℕ) : ℝ :=
  if hq : 0 < q then
    (wcn q).sup' (wdp hq)
      (wlh x q)
  else 0
theorem wcJ {x : ℕ} (hx : 2 ≤ x) :
    (Finset.Icc 2 x).Nonempty :=
  ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hx⟩⟩
noncomputable def wgc
    (x q : ℕ) : ℝ :=
  if hx : 2 ≤ x then
    (Finset.Icc 2 x).sup' (wcJ hx)
      (fun y => wgb y q)
  else 0
def wlp : Prop :=
  ∀ A : ℝ, 0 < A →
    ∃ B : ℕ, A + 4 < (B : ℝ) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧
      ∀ x : ℕ, X₀ ≤ x → ∀ Q : ℕ, 1 ≤ Q →
        (Q : ℝ) ≤ Real.sqrt (x : ℝ) /
          (Real.log (x : ℝ)) ^ B →
          (∑ q ∈ Finset.Icc 1 Q,
            wgc x q) ≤
            C * (x : ℝ) /
              Real.rpow (Real.log (x : ℝ)) A
end wa.wb
end

-- CharacterOrthogonality
section
namespace wa.wb
open scoped BigOperators ArithmeticFunction.vonMangoldt
noncomputable def wE
    (x q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 x,
    χ n * (ArithmeticFunction.vonMangoldt n : ℂ)
noncomputable def wll (q a n : ℕ) : ℂ :=
  ∑ χ : DirichletCharacter ℂ q,
    χ (a : ZMod q)⁻¹ * χ (n : ZMod q)
end wa.wb
end

-- SquarefreeReciprocalCoefficient
section
namespace wa.wb
open scoped BigOperators
noncomputable section
def wlA (Q : ℕ) : ℝ := by
  classical
  exact ∑ d ∈ Finset.Icc 1 Q,
    if Squarefree d then (1 : ℝ) / ((d : ℝ) * Nat.totient d) else 0
def wls (Q : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 Q) ×ˢ (Finset.Icc 1 Q)).filter
    (fun ab => ab.1 * ab.2 ≤ Q)
end
end wa.wb
end

-- ArithReciprocal
section
namespace wa.wb
open scoped BigOperators
noncomputable section
def wlB (K : ℕ) : Finset ℕ :=
  (Finset.Icc 1 K).filter Squarefree
def wlz (K : ℕ) : ℝ := by
  classical
  exact ∑ k ∈ Finset.Ioc 0 K, (Nat.totient k : ℝ)⁻¹
end
end wa.wb
end

-- PrimitiveCharacterReduction
section
namespace wa.wb
open scoped BigOperators ArithmeticFunction.vonMangoldt
noncomputable def wlo
    (x q r : ℕ) (χ : DirichletCharacter ℂ r) : ℂ :=
  ∑ n ∈ Finset.Icc 1 x with Nat.Coprime n q,
    χ n * (ArithmeticFunction.vonMangoldt n : ℂ)
end wa.wb
end

-- PrimePowerCorrection
section
namespace wa.wb
open scoped BigOperators ArithmeticFunction.vonMangoldt
noncomputable def wlv
    (x q r : ℕ) (χ : DirichletCharacter ℂ r) : ℂ :=
  ∑ n ∈ Finset.Icc 1 x with IsPrimePow n ∧ ¬Nat.Coprime n q,
    χ n * (Real.log (n.minFac : ℝ) : ℂ)
end wa.wb
end

-- PrimePowerCorrectionBound
section
namespace wa.wb
open scoped BigOperators
noncomputable def wlt (x q : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 x with IsPrimePow n ∧ ¬Nat.Coprime n q,
    Real.log (n.minFac : ℝ)
def wlu (x q : ℕ) : Finset (ℕ × ℕ) :=
  (q.primeFactors ×ˢ Finset.Icc 1 x).filter fun pk => pk.1 ^ pk.2 ≤ x
end wa.wb
end

-- CenteredCharacterReduction
section
namespace wa.wb
open scoped BigOperators ArithmeticFunction.vonMangoldt
noncomputable def weW
    (x q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  letI : DecidableEq (DirichletCharacter ℂ q) := Classical.decEq _
  wE x q χ -
    if χ = 1 then (Chebyshev.psi (x : ℝ) : ℂ) else 0
end wa.wb
end

-- PrimitiveConductorFibers
section
namespace wa.wb
open scoped BigOperators
noncomputable section
abbrev wc (d : ℕ) :=
  {ψ : DirichletCharacter ℂ d // ψ.IsPrimitive}
abbrev wcx (q d : ℕ) :=
  {χ : DirichletCharacter ℂ q // χ.conductor = d}
noncomputable instance wlx (d : ℕ) :
    Fintype (wc d) := Fintype.ofFinite _
noncomputable instance wlm (q d : ℕ) :
    Fintype (wcx q d) := Fintype.ofFinite _
theorem wcc
    {q : ℕ} (hq : 0 < q) :
    Fintype.card (wc q) ≤ q.totient := by
  let : NeZero q := ⟨hq.ne'⟩
  calc
    Fintype.card (wc q) ≤
        Fintype.card (DirichletCharacter ℂ q) :=
      Fintype.card_subtype_le _
    _ = Nat.card (DirichletCharacter ℂ q) :=
      Nat.card_eq_fintype_card.symm
    _ = q.totient :=
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
noncomputable def wlw
    {q d : ℕ} (hq : 0 < q) (hd : d ∣ q) :
    wc d ≃ wcx q d := by
  letI : NeZero q := ⟨by omega⟩
  let f : wc d → wcx q d := fun ψ ↦
    ⟨DirichletCharacter.changeLevel hd ψ.1, by
      rw [DirichletCharacter.conductor_changeLevel ψ.1 hd]
      exact (DirichletCharacter.isPrimitive_def ψ.1).mp ψ.2⟩
  have hf_injective : Function.Injective f := by
    intro ψ ψ' h
    apply Subtype.ext
    apply DirichletCharacter.changeLevel_injective hd
    exact congrArg Subtype.val h
  have hf_surjective : Function.Surjective f := by
    intro χ
    rcases χ with ⟨χ, hχ⟩
    subst d
    refine ⟨⟨χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive⟩, ?_⟩
    apply Subtype.ext
    exact χ.changeLevel_primitiveCharacter
  exact Equiv.ofBijective f ⟨hf_injective, hf_surjective⟩
noncomputable def wfa {q : ℕ} (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) : q.divisors :=
  ⟨χ.conductor, Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, by omega⟩⟩
noncomputable def wln {q : ℕ} (hq : 0 < q)
    (d : q.divisors) :
    {χ : DirichletCharacter ℂ q // wfa hq χ = d} ≃
      wcx q d.1 where
  toFun χ := ⟨χ.1, congrArg Subtype.val χ.2⟩
  invFun χ := ⟨χ.1, Subtype.ext χ.2⟩
  left_inv χ := by
    apply Subtype.ext
    rfl
  right_inv χ := by
    apply Subtype.ext
    rfl
end
end wa.wb
end

-- CenteredPrimitiveMaxima
section
namespace wa.wb
open scoped BigOperators ArithmeticFunction.vonMangoldt
noncomputable section
noncomputable def wie
    (x d : ℕ) (ψ : wc d) : ℝ :=
  if hx : 2 ≤ x then
    (Finset.Icc 2 x).sup' (wcJ hx)
      (fun y ↦ ‖weW y d ψ.1‖)
  else 0
noncomputable def wlq
    (x q : ℕ) (χ : DirichletCharacter ℂ q) : ℝ :=
  wie x χ.conductor
    ⟨χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive⟩
end
end wa.wb
end

-- PositiveDivisorPairReindex
section
namespace wa.wb
open scoped BigOperators
noncomputable section
def wbr (Q : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ioc 0 Q ×ˢ Finset.Ioc 0 Q).filter
    (fun p ↦ p.1 * p.2 ≤ Q)
theorem wdZ
    {Q : ℕ} {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → M) :
    (∑ q ∈ Finset.Ioc 0 Q,
      ∑ p ∈ q.divisorsAntidiagonal, f p.1 p.2) =
      ∑ p ∈ wbr Q, f p.1 p.2 := by
  let T : Finset ℕ := Finset.Ioc 0 Q
  let g : ℕ × ℕ → ℕ := fun p ↦ p.1 * p.2
  have hmaps : ∀ p ∈ wbr Q, g p ∈ T := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp, hprod⟩
    rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
    rw [Finset.mem_Ioc] at hp₁ hp₂
    exact Finset.mem_Ioc.mpr ⟨Nat.mul_pos hp₁.1 hp₂.1, hprod⟩
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := wbr Q) (t := T) hmaps
    (fun p ↦ f p.1 p.2)
  rw [← hfiber]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le (N := Q)]
  · apply Finset.sum_congr
    · ext p
      simp only [wbr, g, Finset.mem_filter]
      constructor
      · rintro ⟨hp, hprod⟩
        exact ⟨⟨hp, hprod.le.trans (Finset.mem_Ioc.mp hq).2⟩, hprod⟩
      · rintro ⟨⟨hp, _⟩, hprod⟩
        exact ⟨hp, hprod⟩
    · intro p _
      rfl
  · exact (Finset.mem_Ioc.mp hq).1.ne'
  · exact (Finset.mem_Ioc.mp hq).2
end
end wa.wb
end

-- WeightedConductorReindex
section
namespace wa.wb
open scoped BigOperators
noncomputable section
def wbQ (Q1 : ℝ) (q : ℕ) : Prop :=
  1 < q ∧ Q1 < (q.minFac : ℝ)
noncomputable local instance roughModulusAboveDecidable (Q1 : ℝ) :
    DecidablePred (wbQ Q1) :=
  Classical.decPred _
end
end wa.wb
end

-- ProductRoughnessRelaxation
section
namespace wa.wb
open scoped BigOperators
noncomputable section
noncomputable local instance roughModulusAboveDecidableForRelaxation
    (Q1 : ℝ) : DecidablePred (wbQ Q1) :=
  Classical.decPred _
end
end wa.wb
end

-- ReciprocalTotientComparison
section
namespace wa.wb
open scoped BigOperators
noncomputable section
noncomputable local instance roughModulusAboveDecidableForTotientComparison
    (Q1 : ℝ) : DecidablePred (wbQ Q1) :=
  Classical.decPred _
end
end wa.wb
end

-- ReciprocalTotientPrefix
section
noncomputable section
namespace wa.wb
open scoped BigOperators
noncomputable local instance roughModulusAboveDecidableForPrefixConsumer
    (Q1 : ℝ) : DecidablePred (wbQ Q1) :=
  Classical.decPred _
end wa.wb
end
end

-- SquareRootLogRange
section
noncomputable section
namespace wa.wb
open scoped BigOperators
noncomputable local instance roughModulusAboveDecidableForLogRange
    (Q1 : ℝ) : DecidablePred (wbQ Q1) :=
  Classical.decPred _
end wa.wb
end
end

-- RawPrimitiveMaxima
section
namespace wa.wb
open scoped BigOperators
noncomputable section
noncomputable local instance roughModulusAboveDecidableForRawMaxima
    (Q1 : ℝ) : DecidablePred (wbQ Q1) :=
  Classical.decPred _
noncomputable def wA
    (x d : ℕ) (ψ : wc d) : ℝ :=
  if hx : 2 ≤ x then
    (Finset.Icc 2 x).sup' (wcJ hx)
      (fun y ↦ ‖wE y d ψ.1‖)
  else 0
theorem wih
    (x d : ℕ) (ψ : wc d) :
    0 ≤ wA x d ψ := by
  unfold wA
  split_ifs with hx
  · exact (norm_nonneg _).trans (Finset.le_sup'
      (fun y ↦ ‖wE y d ψ.1‖)
      (wcJ hx).choose_spec)
  · rfl
theorem wjy (x d : ℕ) :
    0 ≤ ∑ ψ : wc d,
      wA x d ψ := by
  apply Finset.sum_nonneg
  intro ψ hψ
  exact wih x d ψ
end
end wa.wb
end

-- PrimeCharacterSums
section
open scoped BigOperators Nat.Prime
open Finset
namespace Erdos1059.Analytic
noncomputable def wbR (x q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ p ∈ Nat.primesLE x, χ (p : ZMod q) * (Real.log (p : ℝ) : ℂ)
theorem wkq (x q : ℕ) (χ : DirichletCharacter ℂ q) :
    wbR x q χ =
      ∑ n ∈ Finset.Icc 1 x, if n.Prime then χ (n : ZMod q) * (Real.log (n : ℝ) : ℂ) else 0 := by
  rw [wbR, Nat.primesLE_eq_filter_Icc_one, sum_filter]
theorem wdI (x q : ℕ) (χ : DirichletCharacter ℂ q) :
    ‖wa.wb.wE x q χ - wbR x q χ‖ ≤
      Chebyshev.psi (x : ℝ) - Chebyshev.theta (x : ℝ) := by
  have h_cheb : wa.wb.wE x q χ =
      ∑ n ∈ Finset.Icc 1 x, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) := rfl
  have h_prime := wkq x q χ
  have h_diff : wa.wb.wE x q χ - wbR x q χ =
      ∑ n ∈ Finset.Icc 1 x,
        (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) -
          if n.Prime then χ (n : ZMod q) * (Real.log (n : ℝ) : ℂ) else 0) := by
    rw [h_cheb, h_prime, ← sum_sub_distrib]
  rw [h_diff]
  refine (norm_sum_le _ _).trans ?_
  have h_term : ∀ n ∈ Finset.Icc 1 x,
      ‖χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) -
        if n.Prime then χ (n : ZMod q) * (Real.log (n : ℝ) : ℂ) else 0‖ ≤
      ArithmeticFunction.vonMangoldt n - if n.Prime then Real.log (n : ℝ) else 0 := by
    intro n _hn
    split_ifs with hp
    · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
      push_cast
      simp only [sub_self, norm_zero]
      exact le_rfl
    · simp only [sub_zero]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hchi := DirichletCharacter.norm_le_one χ (n : ZMod q)
      have h1 : ‖χ (n : ZMod q)‖ * ArithmeticFunction.vonMangoldt n ≤
          1 * ArithmeticFunction.vonMangoldt n :=
        mul_le_mul_of_nonneg_right hchi ArithmeticFunction.vonMangoldt_nonneg
      rw [one_mul] at h1
      exact h1
  have h_sum := sum_le_sum h_term
  refine h_sum.trans ?_
  rw [sum_sub_distrib]
  have h_psi : (∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.vonMangoldt n) = Chebyshev.psi (x : ℝ) := by
    rw [Chebyshev.psi, Nat.floor_natCast]
    rw [show Finset.Ioc 0 x = Finset.Icc 1 x by ext y; simp; omega]
  have h_theta : (∑ n ∈ Finset.Icc 1 x, if n.Prime then Real.log (n : ℝ) else 0) = Chebyshev.theta (x : ℝ) := by
    rw [← sum_filter, ← Nat.primesLE_eq_filter_Icc_one, Chebyshev.theta_eq_sum_primesLE_log x]
  rw [h_psi, h_theta]
theorem wid {A B : ℕ} (_hAB : A ≤ B) :
    Nat.primesLE B = Nat.primesLE A ∪ (Finset.Ioc A B).filter Nat.Prime := by
  rw [Nat.primesLE_eq_filter_Icc_one B, Nat.primesLE_eq_filter_Icc_one A]
  rw [← Finset.filter_union]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
  omega
theorem wfr (A B : ℕ) :
    Disjoint (Nat.primesLE A) ((Finset.Ioc A B).filter Nat.Prime) := by
  rw [Finset.disjoint_left]
  intro x hxA hxIoc
  rw [Nat.mem_primesLE] at hxA
  rw [Finset.mem_filter, Finset.mem_Ioc] at hxIoc
  omega
theorem wju {R : Type*} [AddCommGroup R]
    (f : ℕ → R) {A B : ℕ} (hAB : A ≤ B) :
    ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, f p =
      (∑ p ∈ Nat.primesLE B, f p) - ∑ p ∈ Nat.primesLE A, f p := by
  have h_union := wid hAB
  have h_disj := wfr A B
  have h_sum : ∑ p ∈ Nat.primesLE B, f p =
      (∑ p ∈ Nat.primesLE A, f p) + ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, f p := by
    rw [h_union, Finset.sum_union h_disj]
  rw [h_sum, add_sub_cancel_left]
noncomputable def wbk (X : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ p ∈ (Finset.Ioc ⌊2 * X⌋₊ ⌊3 * X⌋₊).filter Nat.Prime, χ (p : ZMod q) * (Real.log (p : ℝ) : ℂ)
theorem whY (X : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) (hX : 0 ≤ X) :
    wbk X q χ =
      wbR ⌊3 * X⌋₊ q χ - wbR ⌊2 * X⌋₊ q χ := by
  have h23 : 2 * X ≤ 3 * X := by linarith
  have h_floor : ⌊2 * X⌋₊ ≤ ⌊3 * X⌋₊ := Nat.floor_mono h23
  exact wju (fun p => χ (p : ZMod q) * (Real.log (p : ℝ) : ℂ)) h_floor
theorem whX (X : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) (hX : 0 ≤ X) :
    wbk X q χ =
      (wa.wb.wE ⌊3 * X⌋₊ q χ -
        wa.wb.wE ⌊2 * X⌋₊ q χ) -
      ((wa.wb.wE ⌊3 * X⌋₊ q χ - wbR ⌊3 * X⌋₊ q χ) -
        (wa.wb.wE ⌊2 * X⌋₊ q χ - wbR ⌊2 * X⌋₊ q χ)) := by
  rw [whY X q χ hX]
  ring
theorem wgW
    (X : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) (hX : 0 ≤ X) :
    ‖wbk X q χ‖ ≤
      ‖wa.wb.wE ⌊3 * X⌋₊ q χ‖ +
      ‖wa.wb.wE ⌊2 * X⌋₊ q χ‖ +
      (Chebyshev.psi (⌊3 * X⌋₊ : ℝ) - Chebyshev.theta (⌊3 * X⌋₊ : ℝ)) +
      (Chebyshev.psi (⌊2 * X⌋₊ : ℝ) - Chebyshev.theta (⌊2 * X⌋₊ : ℝ)) := by
  rw [whX X q χ hX]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans ?_
  have h3 := wdI ⌊3 * X⌋₊ q χ
  have h2 := wdI ⌊2 * X⌋₊ q χ
  linarith
theorem wgX
    (X : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) (hX : 1 ≤ X) :
    ‖wbk X q χ‖ ≤
      ‖wa.wb.wE ⌊3 * X⌋₊ q χ‖ +
      ‖wa.wb.wE ⌊2 * X⌋₊ q χ‖ +
      4 * Real.sqrt (3 * X) * Real.log (3 * X) := by
  have hX0 : 0 ≤ X := by linarith
  have h_err := wgW X q χ hX0
  refine h_err.trans ?_
  have h3X_ge1 : (1 : ℝ) ≤ (⌊3 * X⌋₊ : ℝ) := by
    have : (1 : ℝ) ≤ 3 * X := by linarith
    exact_mod_cast (Nat.one_le_floor_iff (3 * X)).mpr this
  have h2X_ge1 : (1 : ℝ) ≤ (⌊2 * X⌋₊ : ℝ) := by
    have : (1 : ℝ) ≤ 2 * X := by linarith
    exact_mod_cast (Nat.one_le_floor_iff (2 * X)).mpr this
  have h3_sub := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log h3X_ge1
  have h3_diff : Chebyshev.psi (⌊3 * X⌋₊ : ℝ) - Chebyshev.theta (⌊3 * X⌋₊ : ℝ) ≤
      2 * Real.sqrt (⌊3 * X⌋₊ : ℝ) * Real.log (⌊3 * X⌋₊ : ℝ) :=
    (le_abs_self _).trans h3_sub
  have h2_sub := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log h2X_ge1
  have h2_diff : Chebyshev.psi (⌊2 * X⌋₊ : ℝ) - Chebyshev.theta (⌊2 * X⌋₊ : ℝ) ≤
      2 * Real.sqrt (⌊2 * X⌋₊ : ℝ) * Real.log (⌊2 * X⌋₊ : ℝ) :=
    (le_abs_self _).trans h2_sub
  have h3_le_3X : (⌊3 * X⌋₊ : ℝ) ≤ 3 * X := Nat.floor_le (by linarith)
  have h2_le_3X : (⌊2 * X⌋₊ : ℝ) ≤ 3 * X := by
    have : (⌊2 * X⌋₊ : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
    linarith
  have h3_sqrt : Real.sqrt (⌊3 * X⌋₊ : ℝ) ≤ Real.sqrt (3 * X) :=
    Real.sqrt_le_sqrt h3_le_3X
  have h3_log : Real.log (⌊3 * X⌋₊ : ℝ) ≤ Real.log (3 * X) :=
    Real.log_le_log (by linarith) h3_le_3X
  have h3_term : 2 * Real.sqrt (⌊3 * X⌋₊ : ℝ) * Real.log (⌊3 * X⌋₊ : ℝ) ≤
      2 * Real.sqrt (3 * X) * Real.log (3 * X) := by
    have h_sq_nonneg : 0 ≤ Real.sqrt (⌊3 * X⌋₊ : ℝ) := Real.sqrt_nonneg _
    have h_log_nonneg : 0 ≤ Real.log (⌊3 * X⌋₊ : ℝ) := Real.log_nonneg h3X_ge1
    have h_log3X_nonneg : 0 ≤ Real.log (3 * X) := Real.log_nonneg (by linarith)
    nlinarith
  have h2_sqrt : Real.sqrt (⌊2 * X⌋₊ : ℝ) ≤ Real.sqrt (3 * X) :=
    Real.sqrt_le_sqrt h2_le_3X
  have h2_log : Real.log (⌊2 * X⌋₊ : ℝ) ≤ Real.log (3 * X) :=
    Real.log_le_log (by linarith) h2_le_3X
  have h2_term : 2 * Real.sqrt (⌊2 * X⌋₊ : ℝ) * Real.log (⌊2 * X⌋₊ : ℝ) ≤
      2 * Real.sqrt (3 * X) * Real.log (3 * X) := by
    have h_sq_nonneg : 0 ≤ Real.sqrt (⌊2 * X⌋₊ : ℝ) := Real.sqrt_nonneg _
    have h_log_nonneg : 0 ≤ Real.log (⌊2 * X⌋₊ : ℝ) := Real.log_nonneg h2X_ge1
    have h_log3X_nonneg : 0 ≤ Real.log (3 * X) := Real.log_nonneg (by linarith)
    nlinarith
  linarith
theorem wgY
    (X : ℝ) (hX : 2 ≤ X) {d : ℕ} (ψ : wa.wb.wc d) :
    ‖wbk X d ψ.1‖ ≤
      2 * wa.wb.wA ⌊3 * X⌋₊ d ψ +
        4 * Real.sqrt (3 * X) * Real.log (3 * X) := by
  have hX1 : 1 ≤ X := by linarith
  have h_bound := wgX X d ψ.1 hX1
  refine h_bound.trans ?_
  have h3X_ge2 : 2 ≤ ⌊3 * X⌋₊ := by
    have : (2 : ℝ) ≤ 3 * X := by linarith
    exact_mod_cast (Nat.le_floor_iff (by linarith)).mpr this
  have h2X_ge2 : 2 ≤ ⌊2 * X⌋₊ := by
    have : (2 : ℝ) ≤ 2 * X := by linarith
    exact_mod_cast (Nat.le_floor_iff (by linarith)).mpr this
  have h2X_le_3X : ⌊2 * X⌋₊ ≤ ⌊3 * X⌋₊ := Nat.floor_mono (by linarith)
  have h3_max : ‖wa.wb.wE ⌊3 * X⌋₊ d ψ.1‖ ≤
      wa.wb.wA ⌊3 * X⌋₊ d ψ := by
    unfold wa.wb.wA
    split_ifs
    have hmem : ⌊3 * X⌋₊ ∈ Finset.Icc 2 ⌊3 * X⌋₊ := by
      rw [Finset.mem_Icc]
      exact ⟨h3X_ge2, le_rfl⟩
    exact Finset.le_sup' (fun y ↦ ‖wa.wb.wE y d ψ.1‖) hmem
  have h2_max : ‖wa.wb.wE ⌊2 * X⌋₊ d ψ.1‖ ≤
      wa.wb.wA ⌊3 * X⌋₊ d ψ := by
    unfold wa.wb.wA
    split_ifs
    have hmem : ⌊2 * X⌋₊ ∈ Finset.Icc 2 ⌊3 * X⌋₊ := by
      rw [Finset.mem_Icc]
      exact ⟨h2X_ge2, h2X_le_3X⟩
    exact Finset.le_sup' (fun y ↦ ‖wa.wb.wE y d ψ.1‖) hmem
  linarith
end Erdos1059.Analytic
end

-- VaughanPrimitiveMeanPowers
section
namespace wa.wb
noncomputable section
noncomputable def wd (x : ℕ) : ℝ :=
  Real.rpow (x : ℝ) (1 / 3 : ℝ)
noncomputable def we (x : ℕ) : ℝ :=
  Real.rpow (x : ℝ) (1 / 6 : ℝ)
theorem wbZ (x : ℕ) :
    0 ≤ wd x := by
  exact Real.rpow_nonneg (Nat.cast_nonneg x) _
theorem wdd (x : ℕ) :
    0 ≤ we x := by
  exact Real.rpow_nonneg (Nat.cast_nonneg x) _
theorem wbw {x : ℕ} (hx : 1 ≤ x) :
    0 < wd x := by
  apply Real.rpow_pos_of_pos
  exact_mod_cast (Nat.zero_lt_of_lt hx)
theorem wkQ {x : ℕ} (hx : 1 ≤ x) :
    0 < we x := by
  apply Real.rpow_pos_of_pos
  exact_mod_cast (Nat.zero_lt_of_lt hx)
theorem wbI {x : ℕ} (hx : 1 ≤ x) :
    1 ≤ wd x := by
  unfold wd
  apply Real.one_le_rpow
  · exact_mod_cast hx
  · norm_num
theorem wcW {x : ℕ} (hx : 1 ≤ x) :
    1 ≤ we x := by
  unfold we
  apply Real.one_le_rpow
  · exact_mod_cast hx
  · norm_num
theorem wcu (x : ℕ) :
    we x ^ 2 = wd x := by
  unfold we wd
  calc
    Real.rpow (x : ℝ) (1 / 6 : ℝ) ^ 2 =
        Real.rpow (Real.rpow (x : ℝ) (1 / 6 : ℝ)) (2 : ℝ) :=
      (Real.rpow_natCast _ 2).symm
    _ = Real.rpow (x : ℝ) ((1 / 6 : ℝ) * 2) :=
      (Real.rpow_mul (Nat.cast_nonneg x) (1 / 6 : ℝ) 2).symm
    _ = Real.rpow (x : ℝ) (1 / 3 : ℝ) := by norm_num
theorem wcI (x : ℕ) :
    we x ^ 3 = Real.sqrt (x : ℝ) := by
  unfold we
  rw [Real.sqrt_eq_rpow]
  calc
    Real.rpow (x : ℝ) (1 / 6 : ℝ) ^ 3 =
        Real.rpow (Real.rpow (x : ℝ) (1 / 6 : ℝ)) (3 : ℝ) :=
      (Real.rpow_natCast _ 3).symm
    _ = Real.rpow (x : ℝ) ((1 / 6 : ℝ) * 3) :=
      (Real.rpow_mul (Nat.cast_nonneg x) (1 / 6 : ℝ) 3).symm
    _ = Real.rpow (x : ℝ) (1 / 2 : ℝ) := by norm_num
theorem wck (x : ℕ) :
    we x ^ 6 = (x : ℝ) := by
  unfold we
  calc
    Real.rpow (x : ℝ) (1 / 6 : ℝ) ^ 6 =
        Real.rpow (Real.rpow (x : ℝ) (1 / 6 : ℝ)) (6 : ℝ) :=
      (Real.rpow_natCast _ 6).symm
    _ = Real.rpow (x : ℝ) ((1 / 6 : ℝ) * 6) :=
      (Real.rpow_mul (Nat.cast_nonneg x) (1 / 6 : ℝ) 6).symm
    _ = (x : ℝ) := by norm_num [Real.rpow_one]
theorem wep (x : ℕ) :
    we x ^ 4 = wd x ^ 2 := by
  rw [show we x ^ 4 = (we x ^ 2) ^ 2 by ring,
    wcu]
theorem wde (x : ℕ) :
    we x ^ 5 =
      Real.sqrt (x : ℝ) * wd x := by
  rw [show we x ^ 5 =
      we x ^ 3 * we x ^ 2 by ring,
    wcI, wcu]
theorem wcH (x : ℕ) :
    wd x ^ 3 = (x : ℝ) := by
  rw [← wcu]
  calc
    (we x ^ 2) ^ 3 = we x ^ 6 := by ring
    _ = (x : ℝ) := wck x
theorem wix {x : ℕ} (hx : 1 ≤ x) :
    Real.sqrt (x : ℝ) ≤ wd x ^ 2 := by
  rw [← wcI, ← wep]
  have hr := wcW hx
  nlinarith [sq_nonneg (we x),
    sq_nonneg (we x - 1)]
theorem wcV
    {x : ℕ} {q : ℝ} (hx : 4 ≤ x)
    (hq : wd x ≤ q)
    (hqsqrt : q ≤ Real.sqrt (x : ℝ)) :
    1 ≤ wd x ^ 2 / q := by
  have hcpos : 0 < wd x := wbw (by omega)
  have hqpos : 0 < q := hcpos.trans_le hq
  rw [le_div_iff₀ hqpos, one_mul]
  exact hqsqrt.trans (wix (by omega))
noncomputable def wy
    (x : ℕ) (q : ℝ) : ℝ :=
  4 * (x : ℝ) + 2 * Real.sqrt (x : ℝ) * q ^ 2 +
    6 * wd x ^ 2 * (q * Real.sqrt q) +
    5 * (Real.sqrt (x : ℝ) * wd x) * q
theorem wda
    (x : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ wy x q := by
  have hc := wbZ x
  unfold wy
  positivity
noncomputable def wJ
    (x : ℕ) : ℝ :=
  Real.log (x : ℝ) ^ 3 * Real.sqrt (Real.log (x : ℝ))
theorem wen (x : ℕ) :
    0 ≤ wJ x := by
  unfold wJ
  positivity
theorem wcD {x : ℕ} (hx : 4 ≤ x) :
    1 ≤ Real.log (x : ℝ) := by
  have hlogTwo : (1 / 2 : ℝ) < Real.log 2 :=
    (by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans Real.log_two_gt_d9
  calc
    (1 : ℝ) ≤ 2 * Real.log 2 := by linarith
    _ = Real.log 4 := Real.log_four_eq.symm
    _ ≤ Real.log (x : ℝ) := by
      apply Real.log_le_log (by norm_num)
      exact_mod_cast hx
theorem whC
    {x : ℕ} (hx : 4 ≤ x) :
    1 ≤ wJ x := by
  have hlog := wcD hx
  unfold wJ
  have hsqrt : 1 ≤ Real.sqrt (Real.log (x : ℝ)) :=
    Real.one_le_sqrt.mpr hlog
  have hcube : 1 ≤ Real.log (x : ℝ) ^ 3 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hlog 3
  simpa only [one_mul] using
    mul_le_mul hcube hsqrt (by norm_num : (0 : ℝ) ≤ 1) (by linarith)
end
end wa.wb
end

-- RawPrimitiveMeanNormalization
section
namespace wa.wb
open scoped BigOperators
noncomputable section
noncomputable local instance roughModulusAboveDecidableForMeanNormalization
    (Q1 : ℝ) : DecidablePred (wbQ Q1) :=
  Classical.decPred _
noncomputable local instance realCutoffDecidableForMeanNormalization
    (Q1 : ℝ) : DecidablePred (fun q : ℕ ↦ Q1 < (q : ℝ)) :=
  Classical.decPred _
noncomputable def wbY (x q : ℕ) : ℝ :=
  ((q : ℝ) / (q.totient : ℝ)) *
    ∑ ψ : wc q,
      wA x q ψ
theorem wim (x : ℕ) :
    wbY x 0 = 0 := by
  simp [wbY]
end
end wa.wb
end

-- RawPrimitiveAbelSummation
section
namespace wa.wb
open scoped BigOperators
open MeasureTheory
noncomputable section
noncomputable local instance roughModulusAboveDecidableForAbel (Q1 : ℝ) :
    DecidablePred (wbQ Q1) :=
  Classical.decPred _
noncomputable def wbs (x : ℕ) (t : ℝ) : ℝ :=
  ∑ q ∈ Finset.Icc 0 ⌊t⌋₊, wbY x q
end
end wa.wb
end

-- VaughanConvolutionIdentity
section
namespace wa.wb
open scoped ArithmeticFunction ArithmeticFunction.Moebius
  ArithmeticFunction.zeta BigOperators
noncomputable section
noncomputable def wt
    (U : ℝ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if (n : ℝ) ≤ U then f n else 0, by simp⟩
noncomputable def wbA
    (U : ℝ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  f - wt U f
theorem wcM
    {U : ℝ} {f : ArithmeticFunction ℝ} {n : ℕ}
    (hn : (n : ℝ) ≤ U) :
    wt U f n = f n := by
  simp [wt, hn]
theorem wdk
    {U : ℝ} {f : ArithmeticFunction ℝ} {n : ℕ}
    (hn : U < (n : ℝ)) :
    wt U f n = 0 := by
  simp [wt, not_le_of_gt hn]
theorem weH
    {U : ℝ} {f : ArithmeticFunction ℝ} {n : ℕ}
    (hn : (n : ℝ) ≤ U) :
    wbA U f n = 0 := by
  change f n - wt U f n = 0
  rw [wcM hn]
  ring
theorem weI
    {U : ℝ} {f : ArithmeticFunction ℝ} {n : ℕ}
    (hn : U < (n : ℝ)) :
    wbA U f n = f n := by
  change f n - wt U f n = f n
  rw [wdk hn]
  ring
theorem weJ
    (V : ℝ) (f : ArithmeticFunction ℝ) (k : ℕ) :
    (wt V f *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k =
      ∑ d ∈ k.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ V), f d := by
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  simp only [wt, ArithmeticFunction.coe_mk,
    Finset.sum_filter]
theorem wgk
    {V : ℝ} {k : ℕ} (hk : (k : ℝ) ≤ V) :
    (wt V
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k =
      (1 : ArithmeticFunction ℝ) k := by
  by_cases hk0 : k = 0
  · subst k
    simp [wt]
  calc
    (wt V
        (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k =
        ∑ d ∈ k.divisors,
          wt V
            (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d :=
      ArithmeticFunction.coe_mul_zeta_apply
    _ = ∑ d ∈ k.divisors,
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d := by
      apply Finset.sum_congr rfl
      intro d hd
      apply wcM
      exact (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0)
        (Nat.mem_divisors.mp hd).1)).trans hk
    _ = ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k :=
      ArithmeticFunction.coe_mul_zeta_apply.symm
    _ = (1 : ArithmeticFunction ℝ) k := by
      rw [ArithmeticFunction.coe_moebius_mul_coe_zeta]
theorem wkx (U V : ℝ) :
    wt U ArithmeticFunction.vonMangoldt +
        wt V
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
            ArithmeticFunction.log -
        wt U ArithmeticFunction.vonMangoldt *
          wt V
            (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
              (ArithmeticFunction.zeta : ArithmeticFunction ℝ) +
      (wbA U ArithmeticFunction.vonMangoldt -
        wbA U ArithmeticFunction.vonMangoldt *
          wt V
            (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
              (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) =
      ArithmeticFunction.vonMangoldt := by
  rw [← ArithmeticFunction.vonMangoldt_mul_zeta]
  unfold wbA
  ring
end
end wa.wb
end

-- VaughanSourceReindex
section
namespace wa.wb
open scoped ArithmeticFunction ArithmeticFunction.Moebius
  ArithmeticFunction.zeta BigOperators
noncomputable section
theorem whF
    {V : ℝ} (hV : 1 ≤ V) (k : ℕ) :
    (((1 : ArithmeticFunction ℝ) -
        wt V
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k =
      if V < (k : ℝ) then
        -∑ d ∈ k.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ V),
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d
      else 0) := by
  change (1 : ArithmeticFunction ℝ) k -
      (wt V
        (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k = _
  by_cases hk : (k : ℝ) ≤ V
  · rw [wgk hk]
    simp [not_lt_of_ge hk]
  · have hk' : V < (k : ℝ) := lt_of_not_ge hk
    have hk1 : k ≠ 1 := by
      intro hk1
      subst k
      norm_num at hk'
      exact (not_lt_of_ge hV) hk'
    rw [ArithmeticFunction.one_apply_ne hk1,
      weJ, zero_sub, if_pos hk']
theorem wkB
    {U V : ℝ} (_hU : 1 ≤ U) (_hV : 1 ≤ V) (n : ℕ) :
    (-(wt U ArithmeticFunction.vonMangoldt *
        wt V
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ))) n =
      -∑ tr ∈ n.divisorsAntidiagonal,
        ∑ md ∈ tr.1.divisorsAntidiagonal.filter
          (fun md : ℕ × ℕ ↦
            (md.1 : ℝ) ≤ U ∧ (md.2 : ℝ) ≤ V),
          ArithmeticFunction.vonMangoldt md.1 *
            (ArithmeticFunction.moebius : ArithmeticFunction ℝ) md.2 := by
  rw [ArithmeticFunction.neg_apply, ArithmeticFunction.mul_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro tr htr
  have hmem := Nat.mem_divisorsAntidiagonal.mp htr
  have htr2 : tr.2 ≠ 0 := by
    apply right_ne_zero_of_mul
    rw [hmem.1]
    exact hmem.2
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
    if_neg htr2, Nat.cast_one, mul_one, ArithmeticFunction.mul_apply]
  simp only [Finset.sum_filter, wt,
    ArithmeticFunction.coe_mk]
  apply Finset.sum_congr rfl
  intro md _hmd
  by_cases hm : (md.1 : ℝ) ≤ U
  · by_cases hd : (md.2 : ℝ) ≤ V
    · simp [hm, hd]
    · simp [hm, hd]
  · simp [hm]
theorem wkA
    {U V : ℝ} (_hU : 1 ≤ U) (hV : 1 ≤ V) (n : ℕ) :
    (wbA U ArithmeticFunction.vonMangoldt -
        wbA U ArithmeticFunction.vonMangoldt *
          wt V
            (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n =
      -∑ mk ∈ n.divisorsAntidiagonal.filter
        (fun mk : ℕ × ℕ ↦
          U < (mk.1 : ℝ) ∧ V < (mk.2 : ℝ)),
        ArithmeticFunction.vonMangoldt mk.1 *
          ∑ d ∈ mk.2.divisors.filter
            (fun d : ℕ ↦ (d : ℝ) ≤ V),
            (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d := by
  let H := wbA U ArithmeticFunction.vonMangoldt
  let M := wt V
    (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
  let Z := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  have hrearrange : H - H * M * Z = H * (1 - M * Z) := by ring
  change (H - H * M * Z) n = _
  rw [hrearrange, ArithmeticFunction.mul_apply,
    ← Finset.sum_neg_distrib, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro mk _hmk
  change H mk.1 * ((1 : ArithmeticFunction ℝ) - M * Z) mk.2 = _
  rw [show ((1 : ArithmeticFunction ℝ) - M * Z) mk.2 =
      if V < (mk.2 : ℝ) then
        -∑ d ∈ mk.2.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ V),
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d
      else 0 by exact whF hV mk.2]
  by_cases hm : U < (mk.1 : ℝ)
  · change wbA U
        ArithmeticFunction.vonMangoldt mk.1 * _ = _
    rw [weI hm]
    by_cases hk : V < (mk.2 : ℝ)
    · simp [hm, hk]
    · simp [hm, hk]
  · have hmle : (mk.1 : ℝ) ≤ U := le_of_not_gt hm
    change wbA U
        ArithmeticFunction.vonMangoldt mk.1 * _ = _
    rw [weH hmle]
    simp [hm]
end
end wa.wb
end

-- VaughanTwistedDecomposition
section
namespace wa.wb
open scoped BigOperators ArithmeticFunction.vonMangoldt
noncomputable section
theorem wkC (V : ℝ) (n : ℕ) :
    (wt V
        (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
        ArithmeticFunction.log) n =
      ∑ hd ∈ n.divisorsAntidiagonal.filter
        (fun hd : ℕ × ℕ ↦ (hd.2 : ℝ) ≤ V),
        (ArithmeticFunction.moebius hd.2 : ℝ) * Real.log hd.1 := by
  rw [show wt V
        (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          ArithmeticFunction.log =
      ArithmeticFunction.log *
        wt V
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ) by
    rw [mul_comm], ArithmeticFunction.mul_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro hd _hhd
  by_cases hdV : (hd.2 : ℝ) ≤ V
  · simp [wt, hdV, mul_comm]
  · simp [wt, hdV]
noncomputable def wbl
    (U : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 y).filter (fun n : ℕ ↦ (n : ℝ) ≤ U),
    χ n * (ArithmeticFunction.vonMangoldt n : ℂ)
noncomputable def wC
    (V : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 y,
    χ n *
      ((∑ hd ∈ n.divisorsAntidiagonal.filter
          (fun hd : ℕ × ℕ ↦ (hd.2 : ℝ) ≤ V),
          (ArithmeticFunction.moebius hd.2 : ℝ) * Real.log hd.1 : ℝ) : ℂ)
noncomputable def wca
    (U V : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 y,
    χ n *
      ((-∑ tr ∈ n.divisorsAntidiagonal,
          ∑ md ∈ tr.1.divisorsAntidiagonal.filter
            (fun md : ℕ × ℕ ↦
              (md.1 : ℝ) ≤ U ∧ (md.2 : ℝ) ≤ V),
            ArithmeticFunction.vonMangoldt md.1 *
              (ArithmeticFunction.moebius : ArithmeticFunction ℝ) md.2 : ℝ) : ℂ)
noncomputable def wbi
    (U V : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 y,
    χ n *
      ((-∑ mk ∈ n.divisorsAntidiagonal.filter
          (fun mk : ℕ × ℕ ↦
            U < (mk.1 : ℝ) ∧ V < (mk.2 : ℝ)),
          ArithmeticFunction.vonMangoldt mk.1 *
            ∑ d ∈ mk.2.divisors.filter
              (fun d : ℕ ↦ (d : ℝ) ≤ V),
              (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d : ℝ) : ℂ)
theorem wkp
    {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    (y q : ℕ) (χ : DirichletCharacter ℂ q) :
    wE y q χ =
      wbl U y q χ +
      wC V y q χ +
      wca U V y q χ +
      wbi U V y q χ := by
  unfold wE wbl
    wC wca wbi
  rw [Finset.sum_filter]
  simp_rw [← wkC,
    ← wkB hU hV,
    ← wkA hU hV]
  have hS1 :
      (∑ n ∈ Finset.Icc 1 y,
        if (n : ℝ) ≤ U then
          χ n * (ArithmeticFunction.vonMangoldt n : ℂ)
        else 0) =
      ∑ n ∈ Finset.Icc 1 y,
        χ n *
          (wt U
            ArithmeticFunction.vonMangoldt n : ℂ) := by
    apply Finset.sum_congr rfl
    intro n _hn
    by_cases hnU : (n : ℝ) ≤ U
    · rw [if_pos hnU, wcM hnU]
    · rw [if_neg hnU,
        wdk (lt_of_not_ge hnU)]
      simp
  rw [hS1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _hn
  rw [← mul_add, ← mul_add, ← mul_add]
  congr 1
  rw [← Complex.ofReal_add, ← Complex.ofReal_add,
    ← Complex.ofReal_add]
  simpa only [sub_eq_add_neg, ArithmeticFunction.add_apply,
    ArithmeticFunction.neg_apply] using
    (congrArg (fun f : ArithmeticFunction ℝ ↦ (f n : ℂ))
      (wkx U V)).symm
end
end wa.wb
end

-- VaughanSecondTermReindex
section
namespace wa.wb
open scoped BigOperators
noncomputable section
def wx (V : ℝ) (y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 y).filter (fun d : ℕ ↦ (d : ℝ) ≤ V)
def wbS (y : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ioc 0 y ×ˢ Finset.Ioc 0 y).filter
    (fun p ↦ p.1 * p.2 ≤ y)
private theorem wiT
    {y : ℕ} {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) :
    (∑ n ∈ Finset.Ioc 0 y,
      ∑ p ∈ n.divisorsAntidiagonal, f p.1 p.2) =
      ∑ p ∈ wbS y, f p.1 p.2 := by
  let T : Finset ℕ := Finset.Ioc 0 y
  let g : ℕ × ℕ → ℕ := fun p ↦ p.1 * p.2
  have hmaps : ∀ p ∈ wbS y, g p ∈ T := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp, hprod⟩
    rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
    rw [Finset.mem_Ioc] at hp₁ hp₂
    exact Finset.mem_Ioc.mpr ⟨Nat.mul_pos hp₁.1 hp₂.1, hprod⟩
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := wbS y) (t := T) hmaps
    (fun p ↦ f p.1 p.2)
  rw [← hfiber]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le (N := y)]
  · apply Finset.sum_congr
    · ext p
      simp only [wbS, g, Finset.mem_filter]
      constructor
      · rintro ⟨hp, hprod⟩
        exact ⟨⟨hp, hprod.le.trans (Finset.mem_Ioc.mp hn).2⟩, hprod⟩
      · rintro ⟨⟨hp, _⟩, hprod⟩
        exact ⟨hp, hprod⟩
    · intro p _
      rfl
  · exact (Finset.mem_Ioc.mp hn).1.ne'
  · exact (Finset.mem_Ioc.mp hn).2
private theorem wgf
    {V : ℝ} {y : ℕ} (p : ℕ × ℕ) :
    p ∈ (wbS y).filter
        (fun p ↦ (p.2 : ℝ) ≤ V) ↔
      p.2 ∈ wx V y ∧
        p.1 ∈ Finset.Icc 1 (y / p.2) := by
  constructor
  · intro hp
    rcases Finset.mem_filter.mp hp with ⟨hp, hpV⟩
    rcases Finset.mem_filter.mp hp with ⟨hp, hprod⟩
    rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
    rw [Finset.mem_Ioc] at hp₁ hp₂
    exact ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp₂.1, hp₂.2⟩, hpV⟩,
      Finset.mem_Icc.mpr ⟨hp₁.1,
        (Nat.le_div_iff_mul_le hp₂.1).mpr hprod⟩⟩
  · rintro ⟨hd, hh⟩
    rcases Finset.mem_filter.mp hd with ⟨hd, hdV⟩
    rw [Finset.mem_Icc] at hd hh
    have hprod : p.1 * p.2 ≤ y :=
      (Nat.le_div_iff_mul_le hd.1).mp hh.2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Ioc.mpr
              ⟨hh.1, hh.2.trans (Nat.div_le_self y p.2)⟩,
            Finset.mem_Ioc.mpr hd⟩,
          hprod⟩,
        hdV⟩
theorem wdf
    (V : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) :
    wC V y q χ =
      ∑ d ∈ wx V y,
        ((ArithmeticFunction.moebius d : ℝ) : ℂ) * χ d *
          ∑ h ∈ Finset.Icc 1 (y / d),
            χ h * (Real.log h : ℂ) := by
  unfold wC
  rw [show Finset.Icc 1 y = Finset.Ioc 0 y by
    simpa using Finset.Icc_succ_left_eq_Ioc 0 y]
  simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  calc
    (∑ n ∈ Finset.Ioc 0 y,
        ∑ p ∈ n.divisorsAntidiagonal.filter
            (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ≤ V),
          χ n *
            (((ArithmeticFunction.moebius p.2 : ℝ) : ℂ) *
              (Real.log p.1 : ℂ))) =
        ∑ n ∈ Finset.Ioc 0 y,
          ∑ p ∈ n.divisorsAntidiagonal,
            if (p.2 : ℝ) ≤ V then
              χ (p.1 * p.2) *
                (((ArithmeticFunction.moebius p.2 : ℝ) : ℂ) *
                  (Real.log p.1 : ℂ))
            else 0 := by
      apply Finset.sum_congr rfl
      intro n _hn
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p hp
      rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1]
      simp only [Nat.cast_mul]
    _ = ∑ p ∈ wbS y,
          if (p.2 : ℝ) ≤ V then
            χ (p.1 * p.2) *
              (((ArithmeticFunction.moebius p.2 : ℝ) : ℂ) *
                (Real.log p.1 : ℂ))
          else 0 :=
      wiT
        (fun h d ↦ if (d : ℝ) ≤ V then
          χ (h * d) *
            (((ArithmeticFunction.moebius d : ℝ) : ℂ) *
              (Real.log h : ℂ))
          else 0)
    _ = ∑ p ∈ (wbS y).filter
            (fun p ↦ (p.2 : ℝ) ≤ V),
          ((ArithmeticFunction.moebius p.2 : ℝ) : ℂ) * χ p.2 *
            (χ p.1 * (Real.log p.1 : ℂ)) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _hp
      by_cases hpV : (p.2 : ℝ) ≤ V
      · rw [if_pos hpV, if_pos hpV, map_mul]
        ring
      · rw [if_neg hpV, if_neg hpV]
    _ = ∑ d ∈ wx V y,
          ∑ h ∈ Finset.Icc 1 (y / d),
            ((ArithmeticFunction.moebius d : ℝ) : ℂ) * χ d *
              (χ h * (Real.log h : ℂ)) := by
      exact Finset.sum_finset_product_right'
        ((wbS y).filter
          (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ≤ V))
        (wx V y)
        (fun d ↦ Finset.Icc 1 (y / d))
        wgf
        (f := fun h d ↦
          ((ArithmeticFunction.moebius d : ℝ) : ℂ) * χ d *
            (χ h * (Real.log h : ℂ)))
theorem weR
    {V : ℝ} (hV : 1 ≤ V) (y : ℕ) :
    ((wx V y).card : ℝ) ≤ V := by
  have hsubset : wx V y ⊆ Finset.Icc 1 ⌊V⌋₊ := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdy, hdV⟩
    exact Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hdy).1, Nat.le_floor hdV⟩
  have hcard := Finset.card_le_card hsubset
  calc
    ((wx V y).card : ℝ) ≤
        ((Finset.Icc 1 ⌊V⌋₊).card : ℝ) := by exact_mod_cast hcard
    _ = (⌊V⌋₊ : ℝ) := by simp [Nat.card_Icc]
    _ ≤ V := Nat.floor_le (zero_le_one.trans hV)
end
end wa.wb
end

-- VaughanSecondTermReduction
section
namespace wa.wb
open scoped BigOperators
noncomputable section
noncomputable def wm
    (a b q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ h ∈ Finset.Icc a b, χ h
noncomputable def wR
    (x b q : ℕ) (χ : DirichletCharacter ℂ q) : ℝ :=
  if hx : 1 ≤ x then
    (Finset.Icc 1 x).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hx⟩⟩
      (fun a ↦ ‖wm a b q χ‖)
  else 0
private theorem wed (H : ℕ) :
    (∑ a ∈ Finset.Icc 2 H,
      (Real.log a - Real.log ((a - 1 : ℕ) : ℝ))) = Real.log H := by
  induction H with
  | zero => simp
  | succ H ih =>
      by_cases hH : 2 ≤ H + 1
      · rw [Finset.sum_Icc_succ_top hH, ih]
        have hpred : H + 1 - 1 = H := by omega
        rw [hpred]
        ring
      · have hzero : H = 0 := by omega
        subst H
        simp
theorem wiO
    (H q : ℕ) (χ : DirichletCharacter ℂ q) :
    (∑ h ∈ Finset.Icc 1 H, χ h * (Real.log h : ℂ)) =
      ∑ a ∈ Finset.Icc 2 H,
        ((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          wm a H q χ := by
  have htail (a : ℕ) (ha : a ∈ Finset.Icc 2 H) :
      wm a H q χ =
        ∑ h ∈ Finset.Icc 1 H, if a ≤ h then χ h else 0 := by
    have hfinset :
        Finset.Icc a H =
          (Finset.Icc 1 H).filter (fun h : ℕ ↦ a ≤ h) := by
      have haBounds := Finset.mem_Icc.mp ha
      ext h
      simp only [Finset.mem_Icc, Finset.mem_filter]
      omega
    rw [wm, hfinset, Finset.sum_filter]
  symm
  calc
    (∑ a ∈ Finset.Icc 2 H,
        ((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          wm a H q χ) =
        ∑ a ∈ Finset.Icc 2 H,
          ((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            ∑ h ∈ Finset.Icc 1 H, if a ≤ h then χ h else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [htail a ha]
    _ = ∑ h ∈ Finset.Icc 1 H,
        ∑ a ∈ Finset.Icc 2 H,
          ((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            (if a ≤ h then χ h else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ h ∈ Finset.Icc 1 H, χ h * (Real.log h : ℂ) := by
      apply Finset.sum_congr rfl
      intro h hh
      have hfilter :
          (Finset.Icc 2 H).filter (fun a : ℕ ↦ a ≤ h) =
            Finset.Icc 2 h := by
        have hhBounds := Finset.mem_Icc.mp hh
        ext a
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      have hsumCast :
          (∑ a ∈ Finset.Icc 2 h,
            ((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ)) =
              (Real.log h : ℂ) :=
        by
          rw [← Complex.ofReal_sum]
          exact congrArg (fun r : ℝ ↦ (r : ℂ))
            (wed h)
      calc
        (∑ a ∈ Finset.Icc 2 H,
            ((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
              (if a ≤ h then χ h else 0)) =
            (∑ a ∈ Finset.Icc 2 H,
              if a ≤ h then
                ((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ)
              else 0) * χ h := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a _ha
          split_ifs <;> simp
        _ = (∑ a ∈ Finset.Icc 2 h,
              ((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ)) * χ h := by
          rw [← Finset.sum_filter, hfilter]
        _ = χ h * (Real.log h : ℂ) := by
          rw [hsumCast]
          exact mul_comm _ _
theorem wdF
    {a x b q : ℕ} (ha : a ∈ Finset.Icc 1 x)
    (χ : DirichletCharacter ℂ q) :
    ‖wm a b q χ‖ ≤
      wR x b q χ := by
  unfold wR
  split_ifs with hx
  · exact Finset.le_sup' (fun c ↦ ‖wm c b q χ‖) ha
  · exact False.elim
      (hx ((Finset.mem_Icc.mp ha).1.trans (Finset.mem_Icc.mp ha).2))
theorem whb
    {H x q : ℕ} (hH : H ≤ x) (hx : 1 ≤ x)
    (χ : DirichletCharacter ℂ q) :
    ‖∑ h ∈ Finset.Icc 1 H, χ h * (Real.log h : ℂ)‖ ≤
      Real.log x * wR x H q χ := by
  rw [wiO]
  have hmaxNonneg :
      0 ≤ wR x H q χ :=
    (norm_nonneg (wm 1 H q χ)).trans
      (wdF
        (Finset.mem_Icc.mpr ⟨le_rfl, hx⟩) χ)
  calc
    ‖∑ a ∈ Finset.Icc 2 H,
        ((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          wm a H q χ‖ ≤
        ∑ a ∈ Finset.Icc 2 H,
          ‖((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            wm a H q χ‖ :=
      norm_sum_le _ _
    _ ≤ ∑ a ∈ Finset.Icc 2 H,
        (Real.log a - Real.log ((a - 1 : ℕ) : ℝ)) *
          wR x H q χ := by
      apply Finset.sum_le_sum
      intro a ha
      have haBounds := Finset.mem_Icc.mp ha
      have hpredPos : 0 < ((a - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < a - 1 by omega)
      have hpredLe : ((a - 1 : ℕ) : ℝ) ≤ (a : ℝ) := by
        exact_mod_cast Nat.sub_le a 1
      have hdelta :
          0 ≤ Real.log a - Real.log ((a - 1 : ℕ) : ℝ) :=
        sub_nonneg.mpr (Real.log_le_log hpredPos hpredLe)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdelta]
      gcongr
      exact wdF
        (Finset.mem_Icc.mpr ⟨by omega, haBounds.2.trans hH⟩) χ
    _ = Real.log H * wR x H q χ := by
      rw [← Finset.sum_mul, wed]
    _ ≤ Real.log x * wR x H q χ := by
      by_cases hHzero : H = 0
      · subst H
        simp only [Nat.cast_zero, Real.log_zero, zero_mul]
        exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hx)) hmaxNonneg
      · apply mul_le_mul_of_nonneg_right _ hmaxNonneg
        exact Real.log_le_log
          (by exact_mod_cast (Nat.pos_of_ne_zero hHzero))
          (by exact_mod_cast hH)
theorem wdL
    {V : ℝ} {y q : ℕ} (hy : 1 ≤ y)
    (χ : DirichletCharacter ℂ q) :
    ‖wC V y q χ‖ ≤
      Real.log y *
        ∑ d ∈ wx V y,
          wR y (y / d) q χ := by
  rw [wdf]
  calc
    ‖∑ d ∈ wx V y,
        ((ArithmeticFunction.moebius d : ℝ) : ℂ) * χ d *
          ∑ h ∈ Finset.Icc 1 (y / d),
            χ h * (Real.log h : ℂ)‖ ≤
        ∑ d ∈ wx V y,
          ‖((ArithmeticFunction.moebius d : ℝ) : ℂ) * χ d *
            ∑ h ∈ Finset.Icc 1 (y / d),
              χ h * (Real.log h : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ d ∈ wx V y,
        Real.log y *
          wR y (y / d) q χ := by
      apply Finset.sum_le_sum
      intro d hd
      have hmuInt := ArithmeticFunction.abs_moebius_le_one (n := d)
      have hmu : ‖((ArithmeticFunction.moebius d : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact_mod_cast hmuInt
      have hinner :=
        whb
          (H := y / d) (x := y) (Nat.div_le_self y d) hy χ
      calc
        ‖((ArithmeticFunction.moebius d : ℝ) : ℂ) * χ d *
            ∑ h ∈ Finset.Icc 1 (y / d),
              χ h * (Real.log h : ℂ)‖ =
            ‖((ArithmeticFunction.moebius d : ℝ) : ℂ)‖ * ‖χ d‖ *
              ‖∑ h ∈ Finset.Icc 1 (y / d),
                χ h * (Real.log h : ℂ)‖ := by rw [norm_mul, norm_mul]
        _ ≤ 1 * 1 *
              ‖∑ h ∈ Finset.Icc 1 (y / d),
                χ h * (Real.log h : ℂ)‖ := by
            gcongr
            exact χ.norm_le_one d
        _ ≤ Real.log y *
              wR y (y / d) q χ := by
            simpa using hinner
    _ = Real.log y *
        ∑ d ∈ wx V y,
          wR y (y / d) q χ := by
      rw [Finset.mul_sum]
theorem whq
    {V C : ℝ} {y q : ℕ} (hy : 1 ≤ y)
    (χ : DirichletCharacter ℂ q)
    (hinterval :
      ∀ d ∈ wx V y,
        ∀ a ∈ Finset.Icc 1 y,
          ‖wm a (y / d) q χ‖ ≤ C) :
    ‖wC V y q χ‖ ≤
      Real.log y * ((wx V y).card : ℝ) * C := by
  have hlog : 0 ≤ Real.log y := Real.log_nonneg (by exact_mod_cast hy)
  have hmax (d : ℕ) (hd : d ∈ wx V y) :
      wR y (y / d) q χ ≤ C := by
    rw [wR, dif_pos hy]
    apply Finset.sup'_le
    intro a ha
    exact hinterval d hd a ha
  calc
    ‖wC V y q χ‖ ≤
        Real.log y *
          ∑ d ∈ wx V y,
            wR y (y / d) q χ :=
      wdL hy χ
    _ ≤ Real.log y *
        ∑ _d ∈ wx V y, C := by
      gcongr with d hd
      exact hmax d hd
    _ = Real.log y * ((wx V y).card : ℝ) * C := by
      simp [mul_assoc]
theorem whr
    {V C : ℝ} {y q : ℕ} (hV : 1 ≤ V) (hy : 1 ≤ y)
    (hC : 0 ≤ C) (χ : DirichletCharacter ℂ q)
    (hinterval :
      ∀ d ∈ wx V y,
        ∀ a ∈ Finset.Icc 1 y,
          ‖wm a (y / d) q χ‖ ≤ C) :
    ‖wC V y q χ‖ ≤ V * Real.log y * C := by
  have hcard := whq
    hy χ hinterval
  have hlog : 0 ≤ Real.log y := Real.log_nonneg (by exact_mod_cast hy)
  have hcardCut := weR hV y
  calc
    ‖wC V y q χ‖ ≤
        Real.log y * ((wx V y).card : ℝ) * C := hcard
    _ ≤ Real.log y * V * C := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcardCut hlog) hC
    _ = V * Real.log y * C := by ring
end
end wa.wb
end

-- VaughanSecondTermTrivial
section
namespace wa.wb
open scoped BigOperators
noncomputable section
theorem wec
    {V : ℝ} (hV : 1 ≤ V) (y : ℕ) :
    (∑ d ∈ wx V y, ((d : ℝ))⁻¹) ≤
      1 + Real.log V := by
  have hsubset :
      wx V y ⊆ Finset.Icc 1 ⌊V⌋₊ := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdy, hdV⟩
    exact Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hdy).1, Nat.le_floor hdV⟩
  calc
    (∑ d ∈ wx V y, ((d : ℝ))⁻¹) ≤
        ∑ d ∈ Finset.Icc 1 ⌊V⌋₊, ((d : ℝ))⁻¹ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
      intro d _hd _hnot
      positivity
    _ = ((harmonic ⌊V⌋₊ : ℚ) : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ 1 + Real.log V := harmonic_floor_le_one_add_log V hV
private theorem wgM
    {a b : ℕ} (ha : 1 ≤ a) (chi : DirichletCharacter ℂ 1) :
    ‖wm a b 1 chi‖ ≤ (b : ℝ) := by
  rw [wm]
  calc
    ‖∑ n ∈ Finset.Icc a b, chi n‖ ≤
        ∑ n ∈ Finset.Icc a b, ‖chi n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc a b, (1 : ℝ) := by
      gcongr with n _hn
      exact chi.norm_le_one n
    _ = ((Finset.Icc a b).card : ℝ) := by simp
    _ ≤ (b : ℝ) := by
      rw [Nat.card_Icc]
      exact_mod_cast (show b + 1 - a ≤ b by omega)
theorem whs
    {V : ℝ} {y : ℕ} (hV : 1 ≤ V) (hy : 1 ≤ y)
    (chi : DirichletCharacter ℂ 1) :
    ‖wC V y 1 chi‖ ≤
      (y : ℝ) * Real.log (y : ℝ) * (1 + Real.log V) := by
  have hlogy : 0 ≤ Real.log (y : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hy)
  have hsuffix (d : ℕ) (hd : d ∈ wx V y) :
      wR y (y / d) 1 chi ≤
        (y : ℝ) * ((d : ℝ))⁻¹ := by
    have hmax :
        wR y (y / d) 1 chi ≤
          ((y / d : ℕ) : ℝ) := by
      rw [wR, dif_pos hy]
      apply Finset.sup'_le
      intro a ha
      exact wgM
        (Finset.mem_Icc.mp ha).1 chi
    calc
      wR y (y / d) 1 chi ≤
          ((y / d : ℕ) : ℝ) := hmax
      _ ≤ (y : ℝ) / (d : ℝ) := Nat.cast_div_le
      _ = (y : ℝ) * ((d : ℝ))⁻¹ := by rw [div_eq_mul_inv]
  calc
    ‖wC V y 1 chi‖ ≤
        Real.log (y : ℝ) *
          ∑ d ∈ wx V y,
            wR y (y / d) 1 chi :=
      wdL hy chi
    _ ≤ Real.log (y : ℝ) *
        ∑ d ∈ wx V y,
          (y : ℝ) * ((d : ℝ))⁻¹ := by
      gcongr with d hd
      exact hsuffix d hd
    _ = (y : ℝ) * Real.log (y : ℝ) *
        ∑ d ∈ wx V y, ((d : ℝ))⁻¹ := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ (y : ℝ) * Real.log (y : ℝ) * (1 + Real.log V) := by
      gcongr
      exact wec hV y
theorem wht
    {V : ℝ} {x y : ℕ}
    (hx : 4 ≤ x) (hV : 1 ≤ V) (hyx : y ≤ x)
    (chi : DirichletCharacter ℂ 1) :
    ‖wC V y 1 chi‖ <
      (x : ℝ) * (Real.log ((x : ℝ) * V)) ^ 2 := by
  have hxpos : (0 : ℝ) < x := by
    exact_mod_cast (show 0 < x by omega)
  have hxone : (1 : ℝ) < x := by
    exact_mod_cast (show 1 < x by omega)
  have hVpos : (0 : ℝ) < V := zero_lt_one.trans_le hV
  have hlogV : 0 ≤ Real.log V := Real.log_nonneg hV
  have hlogTwo : (2 / 3 : ℝ) < Real.log 2 := by
    convert Real.lt_log_one_add_of_pos (x := (1 : ℝ)) (by norm_num) using 1 <;>
      norm_num
  have hlogFour : (4 / 3 : ℝ) < Real.log 4 := by
    calc
      (4 / 3 : ℝ) = 2 * (2 / 3) := by ring
      _ < 2 * Real.log 2 := by nlinarith
      _ = Real.log 4 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num,
          Real.log_mul (by norm_num) (by norm_num)]
        ring
  have hlogFourLe : Real.log (4 : ℝ) ≤ Real.log (x : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hx)
  have hlogx : 1 < Real.log (x : ℝ) := by linarith
  have hlogStrict :
      Real.log (x : ℝ) * (1 + Real.log V) <
        (Real.log ((x : ℝ) * V)) ^ 2 := by
    rw [Real.log_mul hxpos.ne' hVpos.ne']
    nlinarith [mul_pos (zero_lt_one.trans hlogx) (sub_pos.mpr hlogx),
      sq_nonneg (Real.log V)]
  by_cases hyzero : y = 0
  · subst y
    rw [wdf]
    simp [wx]
    have hxle : (x : ℝ) ≤ (x : ℝ) * V := by nlinarith
    exact mul_pos hxpos
      (sq_pos_of_pos (Real.log_pos (hxone.trans_le hxle)))
  · have hy : 1 ≤ y := Nat.one_le_iff_ne_zero.mpr hyzero
    have hyReal : (y : ℝ) ≤ x := by exact_mod_cast hyx
    have hypos : (0 : ℝ) < y := by
      exact_mod_cast (show 0 < y by omega)
    have hlogy : 0 ≤ Real.log (y : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hy)
    have hlogyx : Real.log (y : ℝ) ≤ Real.log (x : ℝ) :=
      Real.log_le_log hypos hyReal
    have hprefix :
        (y : ℝ) * Real.log (y : ℝ) * (1 + Real.log V) ≤
          (x : ℝ) * Real.log (x : ℝ) * (1 + Real.log V) := by
      have hylog :
          (y : ℝ) * Real.log (y : ℝ) ≤
            (x : ℝ) * Real.log (x : ℝ) :=
        mul_le_mul hyReal hlogyx hlogy (le_of_lt hxpos)
      exact mul_le_mul_of_nonneg_right hylog (by linarith)
    calc
      ‖wC V y 1 chi‖ ≤
          (y : ℝ) * Real.log (y : ℝ) * (1 + Real.log V) :=
        whs
          hV hy chi
      _ ≤ (x : ℝ) * Real.log (x : ℝ) * (1 + Real.log V) :=
        hprefix
      _ < (x : ℝ) * (Real.log ((x : ℝ) * V)) ^ 2 := by
        simpa only [mul_assoc] using mul_lt_mul_of_pos_left hlogStrict hxpos
end
end wa.wb
end

-- PrimitiveGaussSum
section
namespace wa.wb
open scoped BigOperators
open AddChar Finset
private theorem wjK {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    (∑ k : ZMod q, star (ZMod.dft f k) * ZMod.dft f k) =
      (q : ℂ) * ∑ j : ZMod q, star (f j) * f j := by
  classical
  have hstar (x : ZMod q) :
      star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
    simpa only [Complex.star_def] using
      (AddChar.map_neg_eq_conj ZMod.stdAddChar x).symm
  simp only [ZMod.dft_apply, smul_eq_mul, star_sum, star_mul]
  simp_rw [hstar]
  simp only [neg_neg]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  have hsummand (i k : ZMod q) :
      star (f j) * ZMod.stdAddChar (j * k) *
          (ZMod.stdAddChar (-(i * k)) * f i) =
        (star (f j) * f i) * ZMod.stdAddChar (k * (j - i)) := by
    calc
      _ = (star (f j) * f i) *
          (ZMod.stdAddChar (j * k) * ZMod.stdAddChar (-(i * k))) := by ring
      _ = (star (f j) * f i) *
          ZMod.stdAddChar (j * k + -(i * k)) := by rw [map_add_eq_mul]
      _ = _ := by
        rw [show j * k + -(i * k) = k * (j - i) by ring]
  simp_rw [hsummand, ← Finset.mul_sum]
  simp_rw [AddChar.sum_mulShift (ψ := ZMod.stdAddChar) _
    (ZMod.isPrimitive_stdAddChar q)]
  simp only [sub_eq_zero, ZMod.card, Nat.cast_ite, Nat.cast_zero,
    mul_ite, mul_zero]
  simp [eq_comm]
  ring
theorem wja {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    (∑ k : ZMod q, ‖ZMod.dft f k‖ ^ 2) =
      (q : ℝ) * ∑ j : ZMod q, ‖f j‖ ^ 2 := by
  have h := wjK f
  rw [Complex.star_def] at h
  simp_rw [← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h
theorem wef {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    (∑ j : ZMod q, ‖χ j‖ ^ 2) = (Nat.totient q : ℝ) := by
  classical
  calc
    (∑ j : ZMod q, ‖χ j‖ ^ 2) =
        ∑ j : ZMod q, if IsUnit j then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : IsUnit j
      · have hnorm : ‖χ j‖ = 1 := by
          rw [← hj.unit_spec]
          exact χ.unit_norm_eq_one hj.unit
        simp [hj, hnorm]
      · simp [hj, χ.map_nonunit hj]
    _ = (((Finset.univ : Finset (ZMod q)).filter IsUnit).card : ℝ) := by
      simp
    _ = ((Fintype.card (ZMod q)ˣ : ℕ) : ℝ) := by
      congr 1
      calc
        ((Finset.univ : Finset (ZMod q)).filter IsUnit).card =
            (Finset.univ.map ⟨((↑) : (ZMod q)ˣ → ZMod q),
              Units.val_injective⟩).card := by
          congr 1
          ext j
          simp [IsUnit]
        _ = Fintype.card (ZMod q)ˣ := by simp
    _ = (Nat.totient q : ℝ) := by rw [ZMod.card_units_eq_totient]
theorem wcT {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt q := by
  have hmassNeg :
      (∑ k : ZMod q, ‖χ⁻¹ (-k)‖ ^ 2) = (Nat.totient q : ℝ) := by
    calc
      _ = ∑ k : ZMod q, ‖χ⁻¹ k‖ ^ 2 :=
        Equiv.sum_comp (Equiv.neg (ZMod q)) (fun k ↦ ‖χ⁻¹ k‖ ^ 2)
      _ = (Nat.totient q : ℝ) := wef χ⁻¹
  have hparseval := wja (f := fun j ↦ χ j)
  simp_rw [hχ.fourierTransform_eq_inv_mul_gaussSum, norm_mul, mul_pow] at hparseval
  rw [← Finset.sum_mul, hmassNeg,
    wef χ] at hparseval
  have htotient : (Nat.totient q : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.totient_pos.mpr
      (Nat.pos_of_ne_zero (NeZero.ne q))))
  have hsquare : ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = (q : ℝ) := by
    apply mul_left_cancel₀ htotient
    calc
      (Nat.totient q : ℝ) * ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 =
          (q : ℝ) * Nat.totient q := hparseval
      _ = (Nat.totient q : ℝ) * q := by ring
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg q),
    norm_nonneg (gaussSum χ ZMod.stdAddChar), Real.sqrt_nonneg (q : ℝ)]
theorem wdU {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (n : ZMod q) :
    (∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar (a * n)) =
      χ n * gaussSum χ⁻¹ ZMod.stdAddChar := by
  have hχinv : χ⁻¹.IsPrimitive := by
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv]
    exact hχ
  have hfourier := hχinv.fourierTransform_eq_inv_mul_gaussSum (-n)
  simpa only [ZMod.dft_apply, smul_eq_mul, mul_neg, neg_neg, inv_inv,
    mul_comm] using hfourier
theorem win {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (n : ZMod q) :
    χ n = (∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar (a * n)) /
      gaussSum χ⁻¹ ZMod.stdAddChar := by
  have hχinv : χ⁻¹.IsPrimitive := by
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv]
    exact hχ
  have hnorm := wcT χ⁻¹ hχinv
  have hgauss : gaussSum χ⁻¹ ZMod.stdAddChar ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hnorm
    have hqpos : (0 : ℝ) < q := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    nlinarith [Real.sqrt_pos.2 hqpos]
  rw [wdU χ hχ n,
    mul_div_cancel_right₀ _ hgauss]
end wa.wb
end

-- StandardAddCharInterval
section
namespace wa.wb
open scoped BigOperators
open AddChar Finset
private theorem wiK
    {A : Type*} [AddCommMonoid A] (f : ℤ → A) (M : ℤ) (N : ℕ) :
    (∑ m ∈ Finset.Ioc M (M + (N : ℤ)), f m) =
      ∑ n ∈ Finset.range N, f (M + (n + 1 : ℕ)) := by
  rw [Int.Ioc_eq_finset_map, Finset.sum_map]
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply,
    addLeftEmbedding_apply]
  congr 1
  · simp
  · funext n
    congr 1
    push_cast
    ring
private theorem wiI {q : ℕ} [NeZero q]
    (a : ZMod q) (M : ℤ) (n : ℕ) :
    ZMod.stdAddChar (a * ((M + ((n + 1 : ℕ) : ℤ) : ℤ) : ZMod q)) =
      ZMod.stdAddChar (a * ((M + 1 : ℤ) : ZMod q)) *
        ZMod.stdAddChar a ^ n := by
  rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul]
  congr 1
  push_cast
  simp only [nsmul_eq_mul]
  ring
private theorem wiJ
    {q : ℕ} [NeZero q] {a : ZMod q} (ha : a ≠ 0) :
    ZMod.stdAddChar a ≠ 1 := by
  intro h
  apply ha
  apply ZMod.injective_stdAddChar
  simpa only [AddChar.map_zero_eq_one] using h
private theorem wha
    {q : ℕ} [NeZero q] (a : ZMod q) :
    ‖ZMod.stdAddChar a - 1‖ =
      2 * |Real.sin (Real.pi * (a.val : ℝ) / (q : ℝ))| := by
  rw [← ZMod.natCast_zmod_val a]
  rw [show (a.val : ZMod q) = ((a.val : ℤ) : ZMod q) by simp,
    ZMod.stdAddChar_coe]
  simp only [Int.cast_natCast]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (q : ℂ) =
      Complex.I * ((2 * Real.pi * (a.val : ℝ) / (q : ℝ) : ℝ) : ℂ) by
        push_cast
        ring]
  rw [Complex.norm_exp_I_mul_ofReal_sub_one]
  simp only [show (2 * Real.pi * (a.val : ℝ) / (q : ℝ)) / 2 =
    Real.pi * (a.val : ℝ) / (q : ℝ) by ring]
  rw [Real.norm_eq_abs, abs_mul]
  norm_num
theorem wjL
    {q : ℕ} [NeZero q] {a : ZMod q} (ha : a ≠ 0)
    (M : ℤ) (N : ℕ) :
    (∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
      ZMod.stdAddChar (a * (n : ZMod q))) =
      ZMod.stdAddChar (a * ((M + 1 : ℤ) : ZMod q)) *
        ((1 - ZMod.stdAddChar (a * (N : ZMod q))) /
          (1 - ZMod.stdAddChar a)) := by
  rw [wiK]
  simp_rw [wiI]
  rw [← Finset.mul_sum, geom_sum_eq (wiJ ha)]
  have hpow : ZMod.stdAddChar (a * (N : ZMod q)) =
      ZMod.stdAddChar a ^ N := by
    rw [show a * (N : ZMod q) = N • a by ring,
      AddChar.map_nsmul_eq_pow]
  rw [hpow]
  congr 1
  rw [div_eq_mul_inv, div_eq_mul_inv,
    show ZMod.stdAddChar a - 1 = -(1 - ZMod.stdAddChar a) by ring,
    inv_neg]
  ring
theorem whf
    {q : ℕ} [NeZero q] {a : ZMod q} (ha : a ≠ 0)
    (M : ℤ) (N : ℕ) :
    ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
      ZMod.stdAddChar (a * (n : ZMod q))‖ ≤
      (Real.sin (Real.pi * (a.val : ℝ) / (q : ℝ)))⁻¹ := by
  have hqpos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have havalpos : (0 : ℝ) < a.val := by
    exact_mod_cast Nat.pos_of_ne_zero ((ZMod.val_ne_zero a).mpr ha)
  have hanglepos : 0 < Real.pi * (a.val : ℝ) / (q : ℝ) :=
    div_pos (mul_pos Real.pi_pos havalpos) hqpos
  have hanglelt : Real.pi * (a.val : ℝ) / (q : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hqpos]
    have havallt : (a.val : ℝ) < q := by exact_mod_cast a.val_lt
    nlinarith [Real.pi_pos]
  have hsin : 0 < Real.sin (Real.pi * (a.val : ℝ) / (q : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi hanglepos hanglelt
  have hnum : ‖1 - ZMod.stdAddChar (a * (N : ZMod q))‖ ≤ 2 := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖ZMod.stdAddChar (a * (N : ZMod q))‖ :=
        norm_sub_le _ _
      _ = 2 := by rw [AddChar.norm_apply]; norm_num
  have hdenom : ‖1 - ZMod.stdAddChar a‖ =
      2 * Real.sin (Real.pi * (a.val : ℝ) / (q : ℝ)) := by
    rw [show (1 : ℂ) - ZMod.stdAddChar a =
      -(ZMod.stdAddChar a - 1) by ring, norm_neg,
      wha,
      abs_of_pos hsin]
  rw [wjL ha, norm_mul,
    AddChar.norm_apply, one_mul, norm_div, hdenom]
  calc
    ‖1 - ZMod.stdAddChar (a * (N : ZMod q))‖ /
        (2 * Real.sin (Real.pi * (a.val : ℝ) / (q : ℝ))) ≤
        2 / (2 * Real.sin (Real.pi * (a.val : ℝ) / (q : ℝ))) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = (Real.sin (Real.pi * (a.val : ℝ) / (q : ℝ)))⁻¹ := by
      field_simp
end wa.wb
end

-- PrimitiveCharacterInterval
section
namespace wa.wb
open scoped BigOperators
open AddChar Finset
private theorem wkk
    {q : ℕ} [NeZero q]
    {A : Type*} [AddCommMonoid A] (f : ZMod q → A) :
    (∑ a ∈ Finset.univ.erase (0 : ZMod q), f a) =
      ∑ a ∈ Finset.Ico 1 q, f (a : ZMod q) := by
  classical
  apply Finset.sum_nbij (fun a : ZMod q => a.val)
  · intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    exact Finset.mem_Ico.mpr ⟨ZMod.val_pos.mpr ha0, a.val_lt⟩
  · exact (ZMod.val_injective q).injOn
  · intro b hb
    have hbmem := Finset.mem_Ico.mp hb
    refine ⟨(b : ZMod q), ?_, ?_⟩
    · apply Finset.mem_erase.mpr
      refine ⟨?_, Finset.mem_univ _⟩
      apply (ZMod.val_ne_zero _).mp
      rw [ZMod.val_cast_of_lt hbmem.2]
      exact Nat.ne_of_gt hbmem.1
    · exact ZMod.val_cast_of_lt hbmem.2
  · intro a ha
    rw [ZMod.natCast_zmod_val]
theorem wiQ
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (hchi : chi.IsPrimitive) (M : ℤ) (N : ℕ) :
    (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)) =
      (∑ a : ZMod q, chi⁻¹ a *
        ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
          ZMod.stdAddChar (a * (n : ZMod q))) /
        gaussSum chi⁻¹ ZMod.stdAddChar := by
  classical
  have hpoint (n : ℤ) :
      chi (n : ZMod q) =
        (∑ a : ZMod q,
          chi⁻¹ a * ZMod.stdAddChar (a * (n : ZMod q))) /
          gaussSum chi⁻¹ ZMod.stdAddChar := by
    exact win chi hchi (n : ZMod q)
  calc
    (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)) =
        ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
          ((∑ a : ZMod q,
            chi⁻¹ a * ZMod.stdAddChar (a * (n : ZMod q))) /
            gaussSum chi⁻¹ ZMod.stdAddChar) := by
      apply Finset.sum_congr rfl
      intro n hn
      exact hpoint n
    _ = (∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
          ∑ a : ZMod q,
            chi⁻¹ a * ZMod.stdAddChar (a * (n : ZMod q))) /
          gaussSum chi⁻¹ ZMod.stdAddChar := by
      rw [Finset.sum_div]
    _ = (∑ a : ZMod q, ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
          chi⁻¹ a * ZMod.stdAddChar (a * (n : ZMod q))) /
          gaussSum chi⁻¹ ZMod.stdAddChar := by
      congr 1
      rw [Finset.sum_comm]
    _ = (∑ a : ZMod q, chi⁻¹ a *
          ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
            ZMod.stdAddChar (a * (n : ZMod q))) /
          gaussSum chi⁻¹ ZMod.stdAddChar := by
      congr 1
      apply Finset.sum_congr rfl
      intro a ha
      rw [← Finset.mul_sum]
theorem wiR
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (M : ℤ) (N : ℕ) :
    (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)) =
      (∑ a ∈ Finset.univ.erase (0 : ZMod q), chi⁻¹ a *
        ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
          ZMod.stdAddChar (a * (n : ZMod q))) /
        gaussSum chi⁻¹ ZMod.stdAddChar := by
  classical
  have hzero : chi⁻¹ (0 : ZMod q) = 0 :=
    DirichletCharacter.map_zero' chi⁻¹ (Nat.ne_of_gt hq)
  calc
    (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)) =
        (∑ a : ZMod q, chi⁻¹ a *
          ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
            ZMod.stdAddChar (a * (n : ZMod q))) /
          gaussSum chi⁻¹ ZMod.stdAddChar :=
      wiQ chi hchi M N
    _ = (∑ a ∈ Finset.univ.erase (0 : ZMod q), chi⁻¹ a *
          ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
            ZMod.stdAddChar (a * (n : ZMod q))) /
          gaussSum chi⁻¹ ZMod.stdAddChar := by
      congr 1
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod q))]
      simp [hzero]
theorem wiS
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (M : ℤ) (N : ℕ) :
    (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)) =
      (∑ a ∈ Finset.Ico 1 q, chi⁻¹ (a : ZMod q) *
        ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
          ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))) /
        gaussSum chi⁻¹ ZMod.stdAddChar := by
  classical
  calc
    (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)) =
        (∑ a ∈ Finset.univ.erase (0 : ZMod q), chi⁻¹ a *
          ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
            ZMod.stdAddChar (a * (n : ZMod q))) /
          gaussSum chi⁻¹ ZMod.stdAddChar :=
      wiR hq chi hchi M N
    _ = (∑ a ∈ Finset.Ico 1 q, chi⁻¹ (a : ZMod q) *
          ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
            ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))) /
          gaussSum chi⁻¹ ZMod.stdAddChar := by
      congr 1
      exact wkk
        (f := fun a : ZMod q => chi⁻¹ a *
          ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
            ZMod.stdAddChar (a * (n : ZMod q)))
theorem whc
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (M : ℤ) (N : ℕ) :
    ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)‖ ≤
      (∑ a ∈ Finset.Ico 1 q,
        (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹) /
        Real.sqrt q := by
  classical
  have hchiInv : chi⁻¹.IsPrimitive := by
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv]
    exact hchi
  have hgaussNorm : ‖gaussSum chi⁻¹ ZMod.stdAddChar‖ = Real.sqrt q :=
    wcT chi⁻¹ hchiInv
  have hnumerator :
      ‖∑ a ∈ Finset.Ico 1 q, chi⁻¹ (a : ZMod q) *
        ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
          ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))‖ ≤
        ∑ a ∈ Finset.Ico 1 q,
          (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹ := by
    calc
      _ ≤ ∑ a ∈ Finset.Ico 1 q,
          ‖chi⁻¹ (a : ZMod q) *
            ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
              ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ a ∈ Finset.Ico 1 q,
          (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹ := by
        apply Finset.sum_le_sum
        intro a ha
        have haIco := Finset.mem_Ico.mp ha
        have ha0 : (a : ZMod q) ≠ 0 := by
          apply (ZMod.val_ne_zero (a : ZMod q)).mp
          rw [ZMod.val_cast_of_lt haIco.2]
          exact Nat.ne_of_gt haIco.1
        have hinterval := whf
          (q := q) (a := (a : ZMod q)) ha0 M N
        rw [ZMod.val_cast_of_lt haIco.2] at hinterval
        calc
          ‖chi⁻¹ (a : ZMod q) *
              ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
                ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))‖ =
              ‖chi⁻¹ (a : ZMod q)‖ *
                ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
                  ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))‖ :=
            norm_mul _ _
          _ ≤ 1 * (Real.sin
                (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹ :=
            mul_le_mul (DirichletCharacter.norm_le_one chi⁻¹ (a : ZMod q))
              hinterval (norm_nonneg _) zero_le_one
          _ = (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹ := one_mul _
  rw [wiS hq chi hchi M N,
    norm_div, hgaussNorm]
  exact div_le_div_of_nonneg_right hnumerator (Real.sqrt_nonneg q)
end wa.wb
end

-- ReciprocalSineAggregate
section
namespace wa.wb
open scoped BigOperators
open Finset
private theorem wdt (n : ℕ) :
    (harmonic n : ℝ) ≤ Real.log (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [harmonic_succ]
      simp only [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_succ]
      have hden : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
      have hlog := Real.le_log_one_add_of_nonneg
        (show (0 : ℝ) ≤ 2 / (2 * (n : ℝ) + 1) by positivity)
      have hincrement :
          ((n : ℝ) + 1)⁻¹ ≤
            Real.log (2 * ((n : ℝ) + 1) + 1) -
              Real.log (2 * (n : ℝ) + 1) := by
        rw [← Real.log_div (by positivity) hden.ne']
        convert hlog using 1 <;> field_simp <;> ring_nf
      linarith
private theorem wfD {n : ℕ} (hn : 0 < n) :
    (harmonic n : ℝ) < Real.log (2 * (n : ℝ) + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [harmonic_succ]
  simp only [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_succ]
  have hbase := wdt n
  have hden : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hlog := Real.lt_log_one_add_of_pos
    (show (0 : ℝ) < 2 / (2 * (n : ℝ) + 1) by positivity)
  have hincrement :
      ((n : ℝ) + 1)⁻¹ <
        Real.log (2 * ((n : ℝ) + 1) + 1) -
          Real.log (2 * (n : ℝ) + 1) := by
    rw [← Real.log_div (by positivity) hden.ne']
    convert hlog using 1 <;> field_simp <;> ring_nf
  linarith
private theorem wfE
    {m : ℕ} (hm : 0 < m) :
    (harmonic (m - 1) : ℝ) + (((2 * m : ℕ) : ℝ))⁻¹ <
      Real.log (((2 * m : ℕ) : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  simp only [Nat.succ_sub_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_succ]
  have hbase := wdt m
  have hden : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have hx : (0 : ℝ) < (2 * (m : ℝ) + 1)⁻¹ := by positivity
  have hlog := Real.lt_log_one_add_of_pos hx
  have hincrement :
      (2 * ((m : ℝ) + 1))⁻¹ <
        Real.log (2 * ((m : ℝ) + 1)) -
          Real.log (2 * (m : ℝ) + 1) := by
    rw [← Real.log_div (by positivity) hden.ne']
    calc
      (2 * ((m : ℝ) + 1))⁻¹ <
          2 * (2 * (m : ℝ) + 1)⁻¹ /
            ((2 * (m : ℝ) + 1)⁻¹ + 2) := by
        field_simp
        linarith
      _ < Real.log (1 + (2 * (m : ℝ) + 1)⁻¹) := hlog
      _ = Real.log (2 * ((m : ℝ) + 1) / (2 * (m : ℝ) + 1)) := by
        congr 1
        field_simp
        ring
  linarith
noncomputable def wj (q a : ℕ) : ℝ :=
  (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹
private theorem wip {q a : ℕ} (hq : 0 < q)
    (ha : 0 < a) (haq : 2 * a ≤ q) :
    wj q a ≤ (q : ℝ) / (2 * (a : ℝ)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hangle0 : 0 ≤ Real.pi * (a : ℝ) / (q : ℝ) := by positivity
  have hanglehalf : Real.pi * (a : ℝ) / (q : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hqR zero_lt_two]
    have haqR : (2 : ℝ) * (a : ℝ) ≤ q := by exact_mod_cast haq
    nlinarith [Real.pi_pos]
  have hjordan := Real.mul_le_sin hangle0 hanglehalf
  have hbase : 0 < 2 / Real.pi *
      (Real.pi * (a : ℝ) / (q : ℝ)) := by positivity
  have hinv := inv_anti₀ hbase hjordan
  calc
    wj q a =
        (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹ := rfl
    _ ≤ (2 / Real.pi * (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹ := hinv
    _ = (q : ℝ) / (2 * (a : ℝ)) := by field_simp
private theorem wdV {q a : ℕ} (hq : 0 < q) (ha : a ≤ q) :
    wj q (q - a) = wj q a := by
  rw [wj, wj, Nat.cast_sub ha]
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  rw [show Real.pi * ((q : ℝ) - (a : ℝ)) / (q : ℝ) =
      Real.pi - Real.pi * (a : ℝ) / (q : ℝ) by field_simp,
    Real.sin_pi_sub]
private theorem wiq {m : ℕ} (hm : 0 < m) :
    wj (2 * m) m = 1 := by
  rw [wj]
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  rw [show Real.pi * (m : ℝ) / ((2 * m : ℕ) : ℝ) = Real.pi / 2 by
      push_cast
      field_simp,
    Real.sin_pi_div_two, inv_one]
private theorem weg
    {q m : ℕ} (hq : 0 < q) (hmq : 2 * m ≤ q) :
    (∑ a ∈ Finset.Ico 1 (m + 1), wj q a) ≤
      (q : ℝ) / 2 * (harmonic m : ℝ) := by
  calc
    (∑ a ∈ Finset.Ico 1 (m + 1), wj q a) ≤
        ∑ a ∈ Finset.Ico 1 (m + 1), (q : ℝ) / (2 * (a : ℝ)) := by
      apply Finset.sum_le_sum
      intro a ha
      exact wip hq (Finset.mem_Ico.mp ha).1
        ((Nat.mul_le_mul_left 2
          (Nat.le_of_lt_succ (Finset.mem_Ico.mp ha).2)).trans hmq)
    _ = (q : ℝ) / 2 *
        ∑ a ∈ Finset.Ico 1 (m + 1), ((a : ℝ))⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      field_simp
    _ = (q : ℝ) / 2 * (harmonic m : ℝ) := by
      rw [Finset.Ico_add_one_right_eq_Icc]
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
private theorem wjC (m : ℕ) :
    (∑ a ∈ Finset.Ico 1 (2 * m + 1), wj (2 * m + 1) a) =
      2 * ∑ a ∈ Finset.Ico 1 (m + 1), wj (2 * m + 1) a := by
  have hq : 0 < 2 * m + 1 := by omega
  have hreflect := Finset.sum_Ico_reflect
    (wj (2 * m + 1)) 1
    (m := m + 1) (n := 2 * m + 1) (by omega)
  have hb1 : 2 * m + 1 + 1 - (m + 1) = m + 1 := by omega
  have hb2 : 2 * m + 1 + 1 - 1 = 2 * m + 1 := by omega
  rw [hb1, hb2] at hreflect
  have hupper :
      (∑ a ∈ Finset.Ico (m + 1) (2 * m + 1),
        wj (2 * m + 1) a) =
        ∑ a ∈ Finset.Ico 1 (m + 1), wj (2 * m + 1) a := by
    rw [← hreflect]
    apply Finset.sum_congr rfl
    intro a ha
    apply wdV hq
    exact (Nat.le_of_lt_succ (Finset.mem_Ico.mp ha).2).trans (by omega)
  calc
    (∑ a ∈ Finset.Ico 1 (2 * m + 1), wj (2 * m + 1) a) =
        (∑ a ∈ Finset.Ico 1 (m + 1), wj (2 * m + 1) a) +
          ∑ a ∈ Finset.Ico (m + 1) (2 * m + 1),
            wj (2 * m + 1) a := by
      rw [Finset.sum_Ico_consecutive (wj (2 * m + 1))
        (by omega) (by omega)]
    _ = 2 * ∑ a ∈ Finset.Ico 1 (m + 1),
        wj (2 * m + 1) a := by rw [hupper]; ring
private theorem wjB
    {m : ℕ} (hm : 0 < m) :
    (∑ a ∈ Finset.Ico 1 (2 * m), wj (2 * m) a) =
      2 * (∑ a ∈ Finset.Ico 1 m, wj (2 * m) a) + 1 := by
  have hq : 0 < 2 * m := Nat.mul_pos two_pos hm
  have hreflect := Finset.sum_Ico_reflect
    (wj (2 * m)) 1
    (m := m) (n := 2 * m) (by omega)
  have hb1 : 2 * m + 1 - m = m + 1 := by omega
  have hb2 : 2 * m + 1 - 1 = 2 * m := by omega
  rw [hb1, hb2] at hreflect
  have hupper :
      (∑ a ∈ Finset.Ico (m + 1) (2 * m), wj (2 * m) a) =
        ∑ a ∈ Finset.Ico 1 m, wj (2 * m) a := by
    rw [← hreflect]
    apply Finset.sum_congr rfl
    intro a ha
    apply wdV hq
    exact (Nat.le_of_lt (Finset.mem_Ico.mp ha).2).trans (by omega)
  have hrest :
      (∑ a ∈ Finset.Ico m (2 * m), wj (2 * m) a) =
        wj (2 * m) m +
          ∑ a ∈ Finset.Ico (m + 1) (2 * m), wj (2 * m) a := by
    calc
      _ = (∑ a ∈ Finset.Ico m (m + 1), wj (2 * m) a) +
          ∑ a ∈ Finset.Ico (m + 1) (2 * m), wj (2 * m) a := by
        rw [Finset.sum_Ico_consecutive (wj (2 * m))
          (by omega) (by omega)]
      _ = _ := by simp
  calc
    (∑ a ∈ Finset.Ico 1 (2 * m), wj (2 * m) a) =
        (∑ a ∈ Finset.Ico 1 m, wj (2 * m) a) +
          ∑ a ∈ Finset.Ico m (2 * m), wj (2 * m) a := by
      rw [Finset.sum_Ico_consecutive (wj (2 * m))
        (by omega) (by omega)]
    _ = 2 * (∑ a ∈ Finset.Ico 1 m, wj (2 * m) a) + 1 := by
      rw [hrest, hupper, wiq hm]
      ring
theorem wjA {q : ℕ} (hq : 1 < q) :
    (∑ a ∈ Finset.Ico 1 q,
      (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹) <
      (q : ℝ) * Real.log (q : ℝ) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' q
  · have hm : 0 < m := by omega
    change (∑ a ∈ Finset.Ico 1 (2 * m), wj (2 * m) a) < _
    rw [wjB hm]
    have hhalf := weg
      (q := 2 * m) (m := m - 1) (by omega) (by omega)
    have htop : m - 1 + 1 = m := Nat.sub_add_cancel hm
    rw [htop] at hhalf
    have hlog := wfE hm
    calc
      2 * (∑ a ∈ Finset.Ico 1 m, wj (2 * m) a) + 1 ≤
          2 * (((2 * m : ℕ) : ℝ) / 2 * (harmonic (m - 1) : ℝ)) + 1 :=
        by
          simpa only [add_comm] using add_le_add_right
            (mul_le_mul_of_nonneg_left hhalf (show (0 : ℝ) ≤ 2 by norm_num)) 1
      _ = ((2 * m : ℕ) : ℝ) *
          ((harmonic (m - 1) : ℝ) + (((2 * m : ℕ) : ℝ))⁻¹) := by
        have htwoM : (((2 * m : ℕ) : ℝ)) ≠ 0 := by positivity
        field_simp
      _ < ((2 * m : ℕ) : ℝ) * Real.log (((2 * m : ℕ) : ℝ)) :=
        mul_lt_mul_of_pos_left hlog (by positivity)
  · have hm : 0 < m := by omega
    change (∑ a ∈ Finset.Ico 1 (2 * m + 1),
      wj (2 * m + 1) a) < _
    rw [wjC]
    have hhalf := weg
      (q := 2 * m + 1) (m := m) (by omega) (by omega)
    have hlog := wfD hm
    calc
      2 * (∑ a ∈ Finset.Ico 1 (m + 1), wj (2 * m + 1) a) ≤
          2 * (((2 * m + 1 : ℕ) : ℝ) / 2 * (harmonic m : ℝ)) :=
        mul_le_mul_of_nonneg_left hhalf (by norm_num)
      _ = ((2 * m + 1 : ℕ) : ℝ) * (harmonic m : ℝ) := by ring
      _ < ((2 * m + 1 : ℕ) : ℝ) * Real.log (((2 * m + 1 : ℕ) : ℝ)) := by
        apply mul_lt_mul_of_pos_left _ (by positivity)
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hlog
end wa.wb
end

-- PrimitivePolyaVinogradov
section
namespace wa.wb
open scoped BigOperators
theorem whd
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (M : ℤ) (N : ℕ) :
    ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)‖ <
      Real.sqrt (q : ℝ) * Real.log (q : ℝ) := by
  have hqpos : (0 : ℝ) < q := by
    exact_mod_cast Nat.zero_lt_of_lt hq
  have hsqrt : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.2 hqpos
  calc
    ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)‖ ≤
        (∑ a ∈ Finset.Ico 1 q,
          (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹) /
          Real.sqrt q :=
      whc hq chi hchi M N
    _ < ((q : ℝ) * Real.log (q : ℝ)) / Real.sqrt q :=
      div_lt_div_of_pos_right (wjA hq) hsqrt
    _ = Real.sqrt (q : ℝ) * Real.log (q : ℝ) := by
      apply (div_eq_iff hsqrt.ne').2
      calc
        (q : ℝ) * Real.log (q : ℝ) =
            (Real.sqrt (q : ℝ)) ^ 2 * Real.log (q : ℝ) := by
          rw [Real.sq_sqrt hqpos.le]
        _ = (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) *
            Real.sqrt (q : ℝ) := by ring
end wa.wb
end

-- VaughanSecondTermPolyaVinogradov
section
namespace wa.wb
open scoped BigOperators
theorem wdG
    {q : ℕ} (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (a b : ℕ) :
    ‖wm a b q chi‖ <
      Real.sqrt (q : ℝ) * Real.log (q : ℝ) := by
  let : NeZero q := ⟨Nat.ne_zero_of_lt hq⟩
  have hboundPos :
      0 < Real.sqrt (q : ℝ) * Real.log (q : ℝ) := by
    exact mul_pos (Real.sqrt_pos.2 (by exact_mod_cast Nat.zero_lt_of_lt hq))
      (Real.log_pos (by exact_mod_cast hq))
  by_cases hab : a ≤ b
  · have hendpoint :
        (a : ℤ) - 1 + (((b - a) + 1 : ℕ) : ℤ) = (b : ℤ) := by
      rw [Nat.cast_add, Nat.cast_sub hab]
      push_cast
      ring
    have hfinset :
        (Finset.Icc a b).map (Nat.castEmbedding : ℕ ↪ ℤ) =
          Finset.Ioc ((a : ℤ) - 1) (b : ℤ) := by
      ext n
      simp only [Finset.mem_map, Nat.castEmbedding_apply, Finset.mem_Icc,
        Finset.mem_Ioc]
      constructor
      · rintro ⟨m, hm, rfl⟩
        constructor <;> omega
      · intro hn
        have hnnonneg : 0 ≤ n := by
          have : (a : ℤ) ≤ n := by omega
          exact (Int.natCast_nonneg a).trans this
        lift n to ℕ using hnnonneg with m
        refine ⟨m, ?_, rfl⟩
        constructor <;> omega
    rw [wm]
    calc
      ‖∑ n ∈ Finset.Icc a b, chi n‖ =
          ‖∑ n ∈ Finset.Ioc ((a : ℤ) - 1) (b : ℤ),
            chi (n : ZMod q)‖ := by
        rw [← hfinset, Finset.sum_map]
        simp
      _ = ‖∑ n ∈ Finset.Ioc ((a : ℤ) - 1)
            ((a : ℤ) - 1 + (((b - a) + 1 : ℕ) : ℤ)),
            chi (n : ZMod q)‖ := by rw [hendpoint]
      _ < Real.sqrt (q : ℝ) * Real.log (q : ℝ) :=
        whd hq chi hchi
          ((a : ℤ) - 1) ((b - a) + 1)
  · rw [wm, Finset.Icc_eq_empty (by omega),
      Finset.sum_empty, norm_zero]
    exact hboundPos
theorem whu
    {Q V : ℝ} {x y q : ℕ}
    (hx : 4 ≤ x) (hV : 1 ≤ V) (hyx : y ≤ x)
    (hq : 1 < q) (hqQ : (q : ℝ) ≤ Q)
    (hQsqrt : Q ≤ Real.sqrt (x : ℝ))
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive) :
    ‖wC V y q chi‖ <
      Real.sqrt (q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
  let : NeZero q := ⟨Nat.ne_zero_of_lt hq⟩
  have hqpos : (0 : ℝ) < q := by
    exact_mod_cast Nat.zero_lt_of_lt hq
  have hsqrtq : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.2 hqpos
  have hlogq : 0 < Real.log (q : ℝ) :=
    Real.log_pos (by exact_mod_cast hq)
  have hC : 0 ≤ Real.sqrt (q : ℝ) * Real.log (q : ℝ) :=
    (mul_pos hsqrtq hlogq).le
  have hxReal : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hsqrtxlt : Real.sqrt (x : ℝ) < (x : ℝ) :=
    Real.sqrt_lt_self_iff.mpr hxReal
  have hxle : (x : ℝ) ≤ (x : ℝ) * V := by
    nlinarith [show (0 : ℝ) < x by positivity]
  have hq_lt_xV : (q : ℝ) < (x : ℝ) * V :=
    (hqQ.trans hQsqrt).trans_lt (hsqrtxlt.trans_le hxle)
  have hxVpos : 0 < (x : ℝ) * V := by positivity
  have hlogq_lt : Real.log (q : ℝ) < Real.log ((x : ℝ) * V) :=
    Real.strictMonoOn_log hqpos hxVpos hq_lt_xV
  have hlogxVpos : 0 < Real.log ((x : ℝ) * V) := by
    exact Real.log_pos (hxReal.trans_le hxle)
  by_cases hyzero : y = 0
  · subst y
    rw [wdf]
    simp [wx]
    positivity
  have hy : 1 ≤ y := Nat.one_le_iff_ne_zero.mpr hyzero
  have hbase := whr
    hV hy hC chi (fun _d _hd a _ha ↦
      (wdG
        hq chi hchi a (y / _d)).le)
  have hy_le_xV : (y : ℝ) ≤ (x : ℝ) * V := by
    exact (by exact_mod_cast hyx : (y : ℝ) ≤ x) |>.trans hxle
  have hlogy_le : Real.log (y : ℝ) ≤ Real.log ((x : ℝ) * V) :=
    Real.log_le_log (by exact_mod_cast (show 0 < y by omega)) hy_le_xV
  have hlogs :
      Real.log (y : ℝ) * Real.log (q : ℝ) <
        (Real.log ((x : ℝ) * V)) ^ 2 := by
    calc
      Real.log (y : ℝ) * Real.log (q : ℝ) ≤
          Real.log ((x : ℝ) * V) * Real.log (q : ℝ) := by
        exact mul_le_mul_of_nonneg_right hlogy_le hlogq.le
      _ < Real.log ((x : ℝ) * V) * Real.log ((x : ℝ) * V) := by
        exact mul_lt_mul_of_pos_left hlogq_lt hlogxVpos
      _ = (Real.log ((x : ℝ) * V)) ^ 2 := by ring
  calc
    ‖wC V y q chi‖ ≤
        V * Real.log (y : ℝ) *
          (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) := hbase
    _ = Real.sqrt (q : ℝ) * V *
        (Real.log (y : ℝ) * Real.log (q : ℝ)) := by ring
    _ < Real.sqrt (q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
      gcongr
end wa.wb
end

-- VaughanFirstTermBound
section
namespace wa.wb
open scoped BigOperators ArithmeticFunction.vonMangoldt
noncomputable section
theorem whk
    (U : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) :
    ‖wbl U y q χ‖ ≤
      ∑ n ∈ (Finset.Icc 1 y).filter (fun n : ℕ ↦ (n : ℝ) ≤ U),
        ArithmeticFunction.vonMangoldt n := by
  unfold wbl
  calc
    ‖∑ n ∈ (Finset.Icc 1 y).filter (fun n : ℕ ↦ (n : ℝ) ≤ U),
        χ n * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤
        ∑ n ∈ (Finset.Icc 1 y).filter (fun n : ℕ ↦ (n : ℝ) ≤ U),
          ‖χ n * (ArithmeticFunction.vonMangoldt n : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ n ∈ (Finset.Icc 1 y).filter (fun n : ℕ ↦ (n : ℝ) ≤ U),
        ArithmeticFunction.vonMangoldt n := by
      apply Finset.sum_le_sum
      intro n _hn
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
        (χ.norm_le_one n)
theorem wkX (U : ℝ) (y : ℕ) :
    (∑ n ∈ (Finset.Icc 1 y).filter (fun n : ℕ ↦ (n : ℝ) ≤ U),
      ArithmeticFunction.vonMangoldt n) ≤ Chebyshev.psi U := by
  rw [Chebyshev.psi]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hnBounds := Finset.mem_Icc.mp hn'.1
    exact Finset.mem_Ioc.mpr
      ⟨Nat.zero_lt_one.trans_le hnBounds.1, Nat.le_floor hn'.2⟩
  · intro n _hn _hnnot
    exact ArithmeticFunction.vonMangoldt_nonneg
theorem whl
    (U : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) :
    ‖wbl U y q χ‖ ≤ Chebyshev.psi U :=
  (whk U y q χ).trans
    (wkX U y)
noncomputable def wbt
    (U : ℝ) (x q : ℕ) (χ : DirichletCharacter ℂ q) : ℝ :=
  if hx : 1 ≤ x then
    (Finset.Icc 1 x).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hx⟩⟩
      (fun y ↦ ‖wbl U y q χ‖)
  else 0
theorem wkW
    (U : ℝ) (x q : ℕ) (χ : DirichletCharacter ℂ q) :
    wbt U x q χ ≤ Chebyshev.psi U := by
  unfold wbt
  split_ifs with hx
  · apply Finset.sup'_le
    intro y _hy
    exact whl U y q χ
  · exact Chebyshev.psi_nonneg U
theorem wjS
    {U B : ℝ} (hB : Chebyshev.psi U ≤ B) (x Q : ℕ) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ χ : wc q,
          wbt U x q χ.1) ≤
      B * (Q : ℝ) ^ 2 := by
  have hBnonneg : 0 ≤ B := (Chebyshev.psi_nonneg U).trans hB
  calc
    (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ χ : wc q,
            wbt U x q χ.1) ≤
        ∑ q ∈ Finset.Ioc 0 Q, (q : ℝ) * B := by
      apply Finset.sum_le_sum
      intro q hq
      have hqpos : 0 < q := (Finset.mem_Ioc.mp hq).1
      have hphi : 0 < (q.totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr hqpos
      have hmass :
          (∑ χ : wc q,
            wbt U x q χ.1) ≤
            (q.totient : ℝ) * B := by
        calc
          (∑ χ : wc q,
              wbt U x q χ.1) ≤
              ∑ _χ : wc q, B := by
            apply Finset.sum_le_sum
            intro χ _hχ
            exact (wkW
              U x q χ.1).trans hB
          _ = (Fintype.card (wc q) : ℝ) * B := by
            simp
          _ ≤ (q.totient : ℝ) * B := by
            gcongr
            exact_mod_cast wcc hqpos
      calc
        (q : ℝ) / (q.totient : ℝ) *
            (∑ χ : wc q,
              wbt U x q χ.1) ≤
            (q : ℝ) / (q.totient : ℝ) *
              ((q.totient : ℝ) * B) := by
          gcongr
        _ = (q : ℝ) * B := by field_simp
    _ ≤ ∑ _q ∈ Finset.Ioc 0 Q, (Q : ℝ) * B := by
      apply Finset.sum_le_sum
      intro q hq
      gcongr
      exact_mod_cast (Finset.mem_Ioc.mp hq).2
    _ = B * (Q : ℝ) ^ 2 := by
      simp [Nat.card_Ioc]
      ring
end
end wa.wb
end

-- VaughanSecondTermAggregate
section
namespace wa.wb
open scoped BigOperators
noncomputable section
noncomputable def wdS : wc 1 :=
  ⟨(1 : DirichletCharacter ℂ 1),
    DirichletCharacter.isPrimitive_one_level_one⟩
private noncomputable local instance primitiveCharactersOneUniqueSecond :
    Unique (wc 1) where
  default := wdS
  uniq chi := by
    apply Subtype.ext
    exact DirichletCharacter.level_one chi.1
noncomputable def wN
    (V : ℝ) (x q : ℕ) (chi : DirichletCharacter ℂ q) : ℝ :=
  if hx : 1 ≤ x then
    (Finset.Icc 1 x).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hx⟩⟩
      (fun y ↦ ‖wC V y q chi‖)
  else 0
theorem wlc
    {V : ℝ} {x : ℕ} (hx : 4 ≤ x) (hV : 1 ≤ V)
    (chi : DirichletCharacter ℂ 1) :
    wN V x 1 chi <
      (x : ℝ) * (Real.log ((x : ℝ) * V)) ^ 2 := by
  unfold wN
  rw [dif_pos (by omega)]
  apply (Finset.sup'_lt_iff _).2
  intro y hy
  exact wht
    hx hV (Finset.mem_Icc.mp hy).2 chi
theorem wld
    {Q V : ℝ} {x q : ℕ}
    (hx : 4 ≤ x) (hV : 1 ≤ V)
    (hq : 1 < q) (hqQ : (q : ℝ) ≤ Q)
    (hQsqrt : Q ≤ Real.sqrt (x : ℝ))
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive) :
    wN V x q chi <
      Real.sqrt (q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
  unfold wN
  rw [dif_pos (by omega)]
  apply (Finset.sup'_lt_iff _).2
  intro y hy
  exact whu
    hx hV (Finset.mem_Icc.mp hy).2 hq hqQ hQsqrt chi hchi
private theorem wlg
    {V : ℝ} {x Q q : ℕ}
    (hx : 4 ≤ x) (hV : 1 ≤ V)
    (hq : 1 < q) (hqQ : q ≤ Q)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : wc q,
          wN V x q chi.1 ≤
      (q : ℝ) * Real.sqrt (q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
  have hqpos : 0 < q := Nat.zero_lt_of_lt hq
  have hphi : 0 < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hqpos
  have hboundNonneg :
      0 ≤ Real.sqrt (q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
    positivity
  have hmass :
      (∑ chi : wc q,
          wN V x q chi.1) ≤
        (q.totient : ℝ) *
          (Real.sqrt (q : ℝ) * V *
            (Real.log ((x : ℝ) * V)) ^ 2) := by
    calc
      (∑ chi : wc q,
          wN V x q chi.1) ≤
          ∑ _chi : wc q,
            Real.sqrt (q : ℝ) * V *
              (Real.log ((x : ℝ) * V)) ^ 2 := by
        apply Finset.sum_le_sum
        intro chi _hchi
        exact (wld
          hx hV hq (by exact_mod_cast hqQ) hQsqrt chi.1 chi.2).le
      _ = (Fintype.card (wc q) : ℝ) *
          (Real.sqrt (q : ℝ) * V *
            (Real.log ((x : ℝ) * V)) ^ 2) := by
        simp
      _ ≤ (q.totient : ℝ) *
          (Real.sqrt (q : ℝ) * V *
            (Real.log ((x : ℝ) * V)) ^ 2) := by
        gcongr
        exact_mod_cast wcc hqpos
  calc
    (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : wc q,
          wN V x q chi.1 ≤
      (q : ℝ) / (q.totient : ℝ) *
        ((q.totient : ℝ) *
          (Real.sqrt (q : ℝ) * V *
            (Real.log ((x : ℝ) * V)) ^ 2)) := by
      gcongr
    _ = (q : ℝ) * Real.sqrt (q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
      field_simp
private theorem wjY
    {V : ℝ} {x Q : ℕ}
    (hx : 4 ≤ x) (hV : 1 ≤ V)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    (∑ q ∈ Finset.Ioc 1 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : wc q,
          wN V x q chi.1) ≤
      (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
  have hVsqrtNonneg :
      0 ≤ Real.sqrt (Q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
    positivity
  calc
    (∑ q ∈ Finset.Ioc 1 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : wc q,
            wN V x q chi.1) ≤
        ∑ q ∈ Finset.Ioc 1 Q,
          (q : ℝ) * Real.sqrt (q : ℝ) * V *
            (Real.log ((x : ℝ) * V)) ^ 2 := by
      apply Finset.sum_le_sum
      intro q hq
      exact wlg
        hx hV (Finset.mem_Ioc.mp hq).1 (Finset.mem_Ioc.mp hq).2 hQsqrt
    _ ≤ ∑ _q ∈ Finset.Ioc 1 Q,
        (Q : ℝ) * Real.sqrt (Q : ℝ) * V *
          (Real.log ((x : ℝ) * V)) ^ 2 := by
      apply Finset.sum_le_sum
      intro q hq
      have hqQ : (q : ℝ) ≤ Q := by
        exact_mod_cast (Finset.mem_Ioc.mp hq).2
      have hsqrt : Real.sqrt (q : ℝ) ≤ Real.sqrt (Q : ℝ) :=
        Real.sqrt_le_sqrt hqQ
      gcongr
    _ ≤ (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      calc
        (Finset.Ioc 1 Q).card *
            ((Q : ℝ) * Real.sqrt (Q : ℝ) * V *
              (Real.log ((x : ℝ) * V)) ^ 2) ≤
            (Q : ℝ) *
              ((Q : ℝ) * Real.sqrt (Q : ℝ) * V *
                (Real.log ((x : ℝ) * V)) ^ 2) := by
          gcongr
          exact_mod_cast (show (Finset.Ioc 1 Q).card ≤ Q by
            simp [Nat.card_Ioc])
        _ = (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * V *
            (Real.log ((x : ℝ) * V)) ^ 2 := by ring
theorem wjX
    {V : ℝ} {x Q : ℕ}
    (hx : 4 ≤ x) (hV : 1 ≤ V) (hQ : 2 ≤ Q)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : wc q,
          wN V x q chi.1) <
      ((x : ℝ) + (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * V) *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
  have hone : 1 ∈ Finset.Ioc 0 Q := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have honeValue :
      (1 : ℝ) / ((1 : ℕ).totient : ℝ) *
          ∑ chi : wc 1,
            wN V x 1 chi.1 <
        (x : ℝ) * (Real.log ((x : ℝ) * V)) ^ 2 := by
    simp only [Nat.totient_one, Nat.cast_one, div_one, one_mul]
    rw [Fintype.sum_unique]
    exact wlc
      hx hV wdS.1
  have hsplit : Finset.Ioc 0 Q \ {1} = Finset.Ioc 1 Q := by
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_Ioc, Finset.mem_singleton]
    omega
  calc
    (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : wc q,
            wN V x q chi.1) =
        (1 : ℝ) / ((1 : ℕ).totient : ℝ) *
            ∑ chi : wc 1,
              wN V x 1 chi.1 +
          ∑ q ∈ Finset.Ioc 1 Q,
            (q : ℝ) / (q.totient : ℝ) *
              ∑ chi : wc q,
                wN V x q chi.1 := by
      rw [← hsplit, Finset.sdiff_singleton_eq_erase]
      simpa only [Nat.cast_one] using
        (Finset.add_sum_erase (M := ℝ) (Finset.Ioc 0 Q)
        (fun q : ℕ ↦
          (q : ℝ) / (q.totient : ℝ) *
            ∑ chi : wc q,
              wN V x q chi.1) hone).symm
    _ < (x : ℝ) * (Real.log ((x : ℝ) * V)) ^ 2 +
        (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * V *
          (Real.log ((x : ℝ) * V)) ^ 2 :=
      add_lt_add_of_lt_of_le honeValue
        (wjY
          hx hV hQsqrt)
    _ = ((x : ℝ) + (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * V) *
        (Real.log ((x : ℝ) * V)) ^ 2 := by ring
end
end wa.wb
end

-- VaughanThirdCoefficient
section
namespace wa.wb
open scoped BigOperators ArithmeticFunction.vonMangoldt
noncomputable def wl
    (U V : ℝ) (t : ℕ) : ℝ :=
  ∑ md ∈ t.divisorsAntidiagonal.filter
      (fun md : ℕ × ℕ ↦
        (md.1 : ℝ) ≤ U ∧ (md.2 : ℝ) ≤ V),
    ArithmeticFunction.vonMangoldt md.1 *
      (ArithmeticFunction.moebius md.2 : ℝ)
theorem weE
    (U V : ℝ) (t : ℕ) :
    |wl U V t| ≤ Real.log t := by
  unfold wl
  calc
    |∑ md ∈ t.divisorsAntidiagonal.filter
        (fun md : ℕ × ℕ ↦ (md.1 : ℝ) ≤ U ∧ (md.2 : ℝ) ≤ V),
        ArithmeticFunction.vonMangoldt md.1 *
          (ArithmeticFunction.moebius md.2 : ℝ)| ≤
      ∑ md ∈ t.divisorsAntidiagonal.filter
        (fun md : ℕ × ℕ ↦ (md.1 : ℝ) ≤ U ∧ (md.2 : ℝ) ≤ V),
        |ArithmeticFunction.vonMangoldt md.1 *
          (ArithmeticFunction.moebius md.2 : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ md ∈ t.divisorsAntidiagonal.filter
        (fun md : ℕ × ℕ ↦ (md.1 : ℝ) ≤ U ∧ (md.2 : ℝ) ≤ V),
        ArithmeticFunction.vonMangoldt md.1 := by
      apply Finset.sum_le_sum
      intro md _hmd
      have hmuInt := ArithmeticFunction.abs_moebius_le_one (n := md.2)
      have hmu : |(ArithmeticFunction.moebius md.2 : ℝ)| ≤ 1 := by
        exact_mod_cast hmuInt
      rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      simpa using mul_le_mul_of_nonneg_left hmu
        ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ ∑ md ∈ t.divisorsAntidiagonal,
        ArithmeticFunction.vonMangoldt md.1 := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun md _hmd _hnot ↦ ArithmeticFunction.vonMangoldt_nonneg)
    _ = ∑ m ∈ t.divisors, ArithmeticFunction.vonMangoldt m := by
      exact Nat.sum_divisorsAntidiagonal
        (fun m _d ↦ ArithmeticFunction.vonMangoldt m)
    _ = Real.log t := ArithmeticFunction.vonMangoldt_sum
theorem wdJ
    (U V : ℝ) (t : ℕ) :
    ‖((wl U V t : ℝ) : ℂ)‖ ≤ Real.log t := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact weE U V t
theorem whh
    (U V : ℝ) (t q : ℕ) (χ : DirichletCharacter ℂ q) :
    ‖((wl U V t : ℝ) : ℂ) * χ t‖ ≤ Real.log t := by
  rw [norm_mul]
  calc
    ‖((wl U V t : ℝ) : ℂ)‖ * ‖χ t‖ ≤
        ‖((wl U V t : ℝ) : ℂ)‖ * 1 :=
      mul_le_mul_of_nonneg_left (χ.norm_le_one t) (norm_nonneg _)
    _ = ‖((wl U V t : ℝ) : ℂ)‖ := mul_one _
    _ ≤ Real.log t := wdJ U V t
theorem whi
    {U V : ℝ} {t q : ℕ} (χ : DirichletCharacter ℂ q)
    (ht : 0 < t) (htU : (t : ℝ) ≤ U) :
    ‖((wl U V t : ℝ) : ℂ) * χ t‖ ≤ Real.log U := by
  exact (whh U V t q χ).trans
    (Real.log_le_log (by exact_mod_cast ht) htU)
end wa.wb
end

-- VaughanThirdTermReindex
section
namespace wa.wb
open scoped BigOperators
noncomputable section
def wQ (U : ℝ) (y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 y).filter (fun t : ℕ ↦ (t : ℝ) ≤ U)
def wbe (U V : ℝ) (y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 y).filter
    (fun t : ℕ ↦ U < (t : ℝ) ∧ (t : ℝ) ≤ U * V)
noncomputable def wU
    (U V : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ t ∈ wQ U y,
    ((wl U V t : ℝ) : ℂ) * χ t *
      wm 1 (y / t) q χ
noncomputable def wbu
    (U V : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ t ∈ wbe U V y,
    ((wl U V t : ℝ) : ℂ) * χ t *
      wm 1 (y / t) q χ
private theorem wge
    {y : ℕ} (p : ℕ × ℕ) :
    p ∈ wbr y ↔
      p.1 ∈ Finset.Icc 1 y ∧ p.2 ∈ Finset.Icc 1 (y / p.1) := by
  constructor
  · intro hp
    rcases Finset.mem_filter.mp hp with ⟨hp, hprod⟩
    rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
    rw [Finset.mem_Ioc] at hp₁ hp₂
    exact ⟨Finset.mem_Icc.mpr ⟨hp₁.1, hp₁.2⟩,
      Finset.mem_Icc.mpr ⟨hp₂.1,
        (Nat.le_div_iff_mul_le hp₁.1).mpr (by simpa [Nat.mul_comm] using hprod)⟩⟩
  · rintro ⟨ht, hr⟩
    rw [Finset.mem_Icc] at ht hr
    have hprod : p.1 * p.2 ≤ y := by
      simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le ht.1).mp hr.2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Ioc.mpr ht,
          Finset.mem_Ioc.mpr
            ⟨hr.1, hr.2.trans (Nat.div_le_self y p.1)⟩⟩,
        hprod⟩
theorem wgG
    (U V : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) :
    -wca U V y q χ =
      ∑ t ∈ Finset.Icc 1 y,
        ((wl U V t : ℝ) : ℂ) * χ t *
          wm 1 (y / t) q χ := by
  unfold wca
  change -(∑ n ∈ Finset.Icc 1 y,
      χ n * ((-∑ tr ∈ n.divisorsAntidiagonal,
        wl U V tr.1 : ℝ) : ℂ)) = _
  rw [← Finset.sum_neg_distrib]
  calc
    (∑ n ∈ Finset.Icc 1 y,
        -(χ n * ((-∑ tr ∈ n.divisorsAntidiagonal,
          wl U V tr.1 : ℝ) : ℂ))) =
        ∑ n ∈ Finset.Icc 1 y,
          ∑ tr ∈ n.divisorsAntidiagonal,
            χ n * ((wl U V tr.1 : ℝ) : ℂ) := by
      apply Finset.sum_congr rfl
      intro n _hn
      rw [Complex.ofReal_neg, Complex.ofReal_sum]
      simp only [mul_neg, neg_neg]
      rw [Finset.mul_sum]
    _ = ∑ n ∈ Finset.Ioc 0 y,
        ∑ tr ∈ n.divisorsAntidiagonal,
          χ (tr.1 * tr.2) *
            ((wl U V tr.1 : ℝ) : ℂ) := by
      rw [show Finset.Icc 1 y = Finset.Ioc 0 y by
        simpa using Finset.Icc_succ_left_eq_Ioc 0 y]
      apply Finset.sum_congr rfl
      intro n _hn
      apply Finset.sum_congr rfl
      intro tr htr
      rw [← (Nat.mem_divisorsAntidiagonal.mp htr).1]
      simp only [Nat.cast_mul]
    _ = ∑ tr ∈ wbr y,
        χ (tr.1 * tr.2) *
          ((wl U V tr.1 : ℝ) : ℂ) :=
      wdZ
        (fun t r ↦
          χ (t * r) * ((wl U V t : ℝ) : ℂ))
    _ = ∑ t ∈ Finset.Icc 1 y,
        ∑ r ∈ Finset.Icc 1 (y / t),
          χ (t * r) *
            ((wl U V t : ℝ) : ℂ) := by
      exact Finset.sum_finset_product
        (wbr y) (Finset.Icc 1 y)
        (fun t ↦ Finset.Icc 1 (y / t)) wge
    _ = ∑ t ∈ Finset.Icc 1 y,
        ((wl U V t : ℝ) : ℂ) * χ t *
          wm 1 (y / t) q χ := by
      unfold wm
      apply Finset.sum_congr rfl
      intro t _ht
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _hr
      rw [map_mul]
      ring
theorem wkR
    {U V : ℝ} (hU : 0 ≤ U) (_hV : 0 ≤ V) {t : ℕ}
    (ht : U * V < (t : ℝ)) :
    wl U V t = 0 := by
  unfold wl
  apply Finset.sum_eq_zero
  intro md hmd
  rcases Finset.mem_filter.mp hmd with ⟨hmd, hcut⟩
  have hanti := Nat.mem_divisorsAntidiagonal.mp hmd
  have hle : (t : ℝ) ≤ U * V := by
    calc
      (t : ℝ) = (md.1 : ℝ) * (md.2 : ℝ) := by
        exact_mod_cast hanti.1.symm
      _ ≤ U * V := mul_le_mul hcut.1 hcut.2 (Nat.cast_nonneg _) hU
  exact False.elim ((not_le_of_gt ht) hle)
theorem wgH
    {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    (y q : ℕ) (χ : DirichletCharacter ℂ q) :
    -wca U V y q χ =
      ∑ t ∈ (Finset.Icc 1 y).filter
          (fun t : ℕ ↦ (t : ℝ) ≤ U * V),
        ((wl U V t : ℝ) : ℂ) * χ t *
          wm 1 (y / t) q χ := by
  rw [wgG]
  symm
  apply Finset.sum_filter_of_ne
  intro t _ht hterm
  by_contra htUV
  have hzero := wkR
    (zero_le_one.trans hU) (zero_le_one.trans hV) (lt_of_not_ge htUV)
  simp [hzero] at hterm
theorem wgI
    {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    (y q : ℕ) (χ : DirichletCharacter ℂ q) :
    -wca U V y q χ =
      wU U V y q χ +
        wbu U V y q χ := by
  let f : ℕ → ℂ := fun t ↦
    ((wl U V t : ℝ) : ℂ) * χ t *
      wm 1 (y / t) q χ
  have hUUV : U ≤ U * V := by
    calc
      U = U * 1 := (mul_one U).symm
      _ ≤ U * V := mul_le_mul_of_nonneg_left hV (zero_le_one.trans hU)
  have hunion :
      wQ U y ∪ wbe U V y =
        (Finset.Icc 1 y).filter (fun t : ℕ ↦ (t : ℝ) ≤ U * V) := by
    ext t
    simp only [wQ, wbe,
      Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨ht, htU⟩ | ⟨ht, _htU, htUV⟩)
      · exact ⟨ht, htU.trans hUUV⟩
      · exact ⟨ht, htUV⟩
    · rintro ⟨ht, htUV⟩
      by_cases htU : (t : ℝ) ≤ U
      · exact Or.inl ⟨ht, htU⟩
      · exact Or.inr ⟨ht, lt_of_not_ge htU, htUV⟩
  have hdisjoint :
      Disjoint (wQ U y)
        (wbe U V y) := by
    rw [Finset.disjoint_left]
    intro t htSmall htLarge
    exact (not_lt_of_ge (Finset.mem_filter.mp htSmall).2)
      (Finset.mem_filter.mp htLarge).2.1
  rw [wgH hU hV]
  change (∑ t ∈ (Finset.Icc 1 y).filter
      (fun t : ℕ ↦ (t : ℝ) ≤ U * V), f t) = _
  rw [← hunion, Finset.sum_union hdisjoint]
  rfl
theorem weT
    {U : ℝ} (hU : 1 ≤ U) (y : ℕ) :
    ((wQ U y).card : ℝ) ≤ U := by
  have hsubset :
      wQ U y ⊆ Finset.Icc 1 ⌊U⌋₊ := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨ht, htU⟩
    exact Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp ht).1, Nat.le_floor htU⟩
  have hcard := Finset.card_le_card hsubset
  calc
    ((wQ U y).card : ℝ) ≤
        ((Finset.Icc 1 ⌊U⌋₊).card : ℝ) := by exact_mod_cast hcard
    _ = (⌊U⌋₊ : ℝ) := by simp [Nat.card_Icc]
    _ ≤ U := Nat.floor_le (zero_le_one.trans hU)
end
end wa.wb
end

-- VaughanThirdTermSmall
section
namespace wa.wb
open scoped BigOperators
noncomputable section
theorem wdK
    {U V : ℝ} {y q : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖wU U V y q χ‖ ≤
      Real.log U *
        ∑ t ∈ wQ U y,
          ‖wm 1 (y / t) q χ‖ := by
  unfold wU
  calc
    ‖∑ t ∈ wQ U y,
        ((wl U V t : ℝ) : ℂ) * χ t *
          wm 1 (y / t) q χ‖ ≤
        ∑ t ∈ wQ U y,
          ‖((wl U V t : ℝ) : ℂ) * χ t *
            wm 1 (y / t) q χ‖ :=
      norm_sum_le _ _
    _ ≤ ∑ t ∈ wQ U y,
        Real.log U *
          ‖wm 1 (y / t) q χ‖ := by
      apply Finset.sum_le_sum
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨hty, htU⟩
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (whi χ
          (Finset.mem_Icc.mp hty).1 htU)
        (norm_nonneg _)
    _ = Real.log U *
        ∑ t ∈ wQ U y,
          ‖wm 1 (y / t) q χ‖ := by
      rw [Finset.mul_sum]
private theorem wgN
    {b q : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖wm 1 b q χ‖ ≤ (b : ℝ) := by
  rw [wm]
  calc
    ‖∑ n ∈ Finset.Icc 1 b, χ n‖ ≤
        ∑ n ∈ Finset.Icc 1 b, ‖χ n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 b, (1 : ℝ) := by
      gcongr with n _hn
      exact χ.norm_le_one n
    _ = ((Finset.Icc 1 b).card : ℝ) := by simp
    _ = (b : ℝ) := by simp [Nat.card_Icc]
theorem whn
    {U V : ℝ} {y : ℕ} (hU : 1 ≤ U)
    (χ : DirichletCharacter ℂ 1) :
    ‖wU U V y 1 χ‖ ≤
      (y : ℝ) * Real.log U * (1 + Real.log U) := by
  have hlogU : 0 ≤ Real.log U := Real.log_nonneg hU
  calc
    ‖wU U V y 1 χ‖ ≤
        Real.log U *
          ∑ t ∈ wQ U y,
            ‖wm 1 (y / t) 1 χ‖ :=
      wdK χ
    _ ≤ Real.log U *
        ∑ t ∈ wQ U y,
          (y : ℝ) * ((t : ℝ))⁻¹ := by
      gcongr with t _ht
      calc
        ‖wm 1 (y / t) 1 χ‖ ≤
            ((y / t : ℕ) : ℝ) :=
          wgN χ
        _ ≤ (y : ℝ) / (t : ℝ) := Nat.cast_div_le
        _ = (y : ℝ) * ((t : ℝ))⁻¹ := by rw [div_eq_mul_inv]
    _ = (y : ℝ) * Real.log U *
        ∑ t ∈ wQ U y, ((t : ℝ))⁻¹ := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ (y : ℝ) * Real.log U * (1 + Real.log U) := by
      gcongr
      simpa [wQ, wx] using
        wec hU y
theorem who
    {U V : ℝ} {x y : ℕ}
    (hx : 4 ≤ x) (hU : 1 ≤ U) (hyx : y ≤ x)
    (χ : DirichletCharacter ℂ 1) :
    ‖wU U V y 1 χ‖ <
      (x : ℝ) * (Real.log ((x : ℝ) * U)) ^ 2 := by
  have hxpos : (0 : ℝ) < x := by
    exact_mod_cast (show 0 < x by omega)
  have hxone : (1 : ℝ) < x := by
    exact_mod_cast (show 1 < x by omega)
  have hUpos : (0 : ℝ) < U := zero_lt_one.trans_le hU
  have hlogU : 0 ≤ Real.log U := Real.log_nonneg hU
  have hlogTwo : (2 / 3 : ℝ) < Real.log 2 := by
    convert Real.lt_log_one_add_of_pos (x := (1 : ℝ)) (by norm_num) using 1 <;>
      norm_num
  have hlogFour : (4 / 3 : ℝ) < Real.log 4 := by
    calc
      (4 / 3 : ℝ) = 2 * (2 / 3) := by ring
      _ < 2 * Real.log 2 := by nlinarith
      _ = Real.log 4 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num,
          Real.log_mul (by norm_num) (by norm_num)]
        ring
  have hlogFourLe : Real.log (4 : ℝ) ≤ Real.log (x : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hx)
  have hlogx : 1 < Real.log (x : ℝ) := by linarith
  have hlogStrict :
      Real.log U * (1 + Real.log U) <
        (Real.log ((x : ℝ) * U)) ^ 2 := by
    rw [Real.log_mul hxpos.ne' hUpos.ne']
    have hterm :
        0 ≤ Real.log U * (2 * Real.log (x : ℝ) - 1) :=
      mul_nonneg hlogU (by linarith)
    have hsquare : 0 < (Real.log (x : ℝ)) ^ 2 :=
      sq_pos_of_pos (zero_lt_one.trans hlogx)
    nlinarith
  have hfactor :
      0 ≤ Real.log U * (1 + Real.log U) := by positivity
  calc
    ‖wU U V y 1 χ‖ ≤
        (y : ℝ) * Real.log U * (1 + Real.log U) :=
      whn
        hU χ
    _ ≤ (x : ℝ) * (Real.log U * (1 + Real.log U)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hyx) hfactor
    _ < (x : ℝ) * (Real.log ((x : ℝ) * U)) ^ 2 :=
      mul_lt_mul_of_pos_left hlogStrict hxpos
theorem whp
    {Q U V : ℝ} {x y q : ℕ}
    (hx : 4 ≤ x) (hU : 1 ≤ U)
    (hq : 1 < q) (hqQ : (q : ℝ) ≤ Q)
    (hQsqrt : Q ≤ Real.sqrt (x : ℝ))
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    ‖wU U V y q χ‖ <
      Real.sqrt (q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
  have hqpos : (0 : ℝ) < q := by
    exact_mod_cast Nat.zero_lt_of_lt hq
  have hsqrtq : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.2 hqpos
  have hlogq : 0 < Real.log (q : ℝ) :=
    Real.log_pos (by exact_mod_cast hq)
  have hUpos : 0 < U := zero_lt_one.trans_le hU
  have hlogU : 0 ≤ Real.log U := Real.log_nonneg hU
  have hxone : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hsqrtxlt : Real.sqrt (x : ℝ) < (x : ℝ) :=
    Real.sqrt_lt_self_iff.mpr hxone
  have hxUpos : 0 < (x : ℝ) * U := by positivity
  have hU_lt_xU : U < (x : ℝ) * U := by nlinarith
  have hq_lt_xU : (q : ℝ) < (x : ℝ) * U :=
    (hqQ.trans hQsqrt).trans_lt (hsqrtxlt.trans_le (by nlinarith))
  have hlogU_lt : Real.log U < Real.log ((x : ℝ) * U) :=
    Real.strictMonoOn_log hUpos hxUpos hU_lt_xU
  have hlogq_lt : Real.log (q : ℝ) < Real.log ((x : ℝ) * U) :=
    Real.strictMonoOn_log hqpos hxUpos hq_lt_xU
  have hlogxUpos : 0 < Real.log ((x : ℝ) * U) :=
    Real.log_pos (hxone.trans_le (by nlinarith))
  have hlogs :
      Real.log U * Real.log (q : ℝ) <
        (Real.log ((x : ℝ) * U)) ^ 2 := by
    calc
      Real.log U * Real.log (q : ℝ) <
          Real.log ((x : ℝ) * U) * Real.log (q : ℝ) :=
        mul_lt_mul_of_pos_right hlogU_lt hlogq
      _ < Real.log ((x : ℝ) * U) * Real.log ((x : ℝ) * U) :=
        mul_lt_mul_of_pos_left hlogq_lt hlogxUpos
      _ = (Real.log ((x : ℝ) * U)) ^ 2 := by ring
  have hprefix (t : ℕ) (_ht : t ∈ wQ U y) :
      ‖wm 1 (y / t) q χ‖ ≤
        Real.sqrt (q : ℝ) * Real.log (q : ℝ) :=
    (wdG
      hq χ hχ 1 (y / t)).le
  calc
    ‖wU U V y q χ‖ ≤
        Real.log U *
          ∑ t ∈ wQ U y,
            ‖wm 1 (y / t) q χ‖ :=
      wdK χ
    _ ≤ Real.log U *
        ∑ _t ∈ wQ U y,
          Real.sqrt (q : ℝ) * Real.log (q : ℝ) := by
      gcongr with t ht
      exact hprefix t ht
    _ = Real.log U * ((wQ U y).card : ℝ) *
        (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) := by
      simp [mul_assoc]
    _ ≤ Real.log U * U *
        (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) := by
      gcongr
      exact weT hU y
    _ = Real.sqrt (q : ℝ) * U *
        (Real.log U * Real.log (q : ℝ)) := by ring
    _ < Real.sqrt (q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
      gcongr
end
end wa.wb
end

-- VaughanThirdTermSmallAggregate
section
namespace wa.wb
open scoped BigOperators
noncomputable section
noncomputable def wdR : wc 1 :=
  ⟨(1 : DirichletCharacter ℂ 1),
    DirichletCharacter.isPrimitive_one_level_one⟩
private noncomputable local instance primitiveCharactersOneUnique :
    Unique (wc 1) where
  default := wdR
  uniq χ := by
    apply Subtype.ext
    exact DirichletCharacter.level_one χ.1
noncomputable def wM
    (U V : ℝ) (x q : ℕ) (χ : DirichletCharacter ℂ q) : ℝ :=
  if hx : 1 ≤ x then
    (Finset.Icc 1 x).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hx⟩⟩
      (fun y ↦ ‖wU U V y q χ‖)
  else 0
theorem wla
    {U V : ℝ} {x : ℕ} (hx : 4 ≤ x) (hU : 1 ≤ U)
    (χ : DirichletCharacter ℂ 1) :
    wM U V x 1 χ <
      (x : ℝ) * (Real.log ((x : ℝ) * U)) ^ 2 := by
  unfold wM
  rw [dif_pos (by omega)]
  apply (Finset.sup'_lt_iff _).2
  intro y hy
  exact who
    hx hU (Finset.mem_Icc.mp hy).2 χ
theorem wlb
    {Q U V : ℝ} {x q : ℕ}
    (hx : 4 ≤ x) (hU : 1 ≤ U)
    (hq : 1 < q) (hqQ : (q : ℝ) ≤ Q)
    (hQsqrt : Q ≤ Real.sqrt (x : ℝ))
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    wM U V x q χ <
      Real.sqrt (q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
  unfold wM
  rw [dif_pos (by omega)]
  apply (Finset.sup'_lt_iff _).2
  intro y _hy
  exact whp
    hx hU hq hqQ hQsqrt χ hχ
private theorem wlf
    {U V : ℝ} {x Q q : ℕ}
    (hx : 4 ≤ x) (hU : 1 ≤ U)
    (hq : 1 < q) (hqQ : q ≤ Q)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    (q : ℝ) / (q.totient : ℝ) *
        ∑ χ : wc q,
          wM U V x q χ.1 ≤
      (q : ℝ) * Real.sqrt (q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
  have hqpos : 0 < q := Nat.zero_lt_of_lt hq
  have hphi : 0 < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hqpos
  have hboundNonneg :
      0 ≤ Real.sqrt (q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
    positivity
  have hmass :
      (∑ χ : wc q,
          wM U V x q χ.1) ≤
        (q.totient : ℝ) *
          (Real.sqrt (q : ℝ) * U *
            (Real.log ((x : ℝ) * U)) ^ 2) := by
    calc
      (∑ χ : wc q,
          wM U V x q χ.1) ≤
          ∑ _χ : wc q,
            Real.sqrt (q : ℝ) * U *
              (Real.log ((x : ℝ) * U)) ^ 2 := by
        apply Finset.sum_le_sum
        intro χ _hχ
        exact
          (wlb
            hx hU hq (by exact_mod_cast hqQ) hQsqrt χ.1 χ.2).le
      _ = (Fintype.card (wc q) : ℝ) *
          (Real.sqrt (q : ℝ) * U *
            (Real.log ((x : ℝ) * U)) ^ 2) := by
        simp
      _ ≤ (q.totient : ℝ) *
          (Real.sqrt (q : ℝ) * U *
            (Real.log ((x : ℝ) * U)) ^ 2) := by
        gcongr
        exact_mod_cast wcc hqpos
  calc
    (q : ℝ) / (q.totient : ℝ) *
        ∑ χ : wc q,
          wM U V x q χ.1 ≤
      (q : ℝ) / (q.totient : ℝ) *
        ((q.totient : ℝ) *
          (Real.sqrt (q : ℝ) * U *
            (Real.log ((x : ℝ) * U)) ^ 2)) := by
      gcongr
    _ = (q : ℝ) * Real.sqrt (q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
      field_simp
private theorem wjW
    {U V : ℝ} {x Q : ℕ}
    (hx : 4 ≤ x) (hU : 1 ≤ U)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    (∑ q ∈ Finset.Ioc 1 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ χ : wc q,
          wM U V x q χ.1) ≤
      (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
  have hUsqrtNonneg :
      0 ≤ Real.sqrt (Q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
    positivity
  calc
    (∑ q ∈ Finset.Ioc 1 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ χ : wc q,
            wM U V x q χ.1) ≤
        ∑ q ∈ Finset.Ioc 1 Q,
          (q : ℝ) * Real.sqrt (q : ℝ) * U *
            (Real.log ((x : ℝ) * U)) ^ 2 := by
      apply Finset.sum_le_sum
      intro q hq
      exact wlf
        hx hU (Finset.mem_Ioc.mp hq).1 (Finset.mem_Ioc.mp hq).2 hQsqrt
    _ ≤ ∑ _q ∈ Finset.Ioc 1 Q,
        (Q : ℝ) * Real.sqrt (Q : ℝ) * U *
          (Real.log ((x : ℝ) * U)) ^ 2 := by
      apply Finset.sum_le_sum
      intro q hq
      have hqQ : (q : ℝ) ≤ Q := by
        exact_mod_cast (Finset.mem_Ioc.mp hq).2
      have hsqrt : Real.sqrt (q : ℝ) ≤ Real.sqrt (Q : ℝ) :=
        Real.sqrt_le_sqrt hqQ
      gcongr
    _ ≤ (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      calc
        (Finset.Ioc 1 Q).card *
            ((Q : ℝ) * Real.sqrt (Q : ℝ) * U *
              (Real.log ((x : ℝ) * U)) ^ 2) ≤
            (Q : ℝ) *
              ((Q : ℝ) * Real.sqrt (Q : ℝ) * U *
                (Real.log ((x : ℝ) * U)) ^ 2) := by
          gcongr
          exact_mod_cast (show (Finset.Ioc 1 Q).card ≤ Q by
            simp [Nat.card_Ioc])
        _ = (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * U *
            (Real.log ((x : ℝ) * U)) ^ 2 := by ring
theorem wjV
    {U V : ℝ} {x Q : ℕ}
    (hx : 4 ≤ x) (hU : 1 ≤ U) (hQ : 2 ≤ Q)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ χ : wc q,
          wM U V x q χ.1) <
      ((x : ℝ) + (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * U) *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
  have hone : 1 ∈ Finset.Ioc 0 Q :=
    Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have honeValue :
      (1 : ℝ) / ((1 : ℕ).totient : ℝ) *
          ∑ χ : wc 1,
            wM U V x 1 χ.1 <
        (x : ℝ) * (Real.log ((x : ℝ) * U)) ^ 2 := by
    simp only [Nat.totient_one, Nat.cast_one, div_one, one_mul]
    rw [Fintype.sum_unique]
    exact
      wla
        hx hU wdR.1
  have hsplit : Finset.Ioc 0 Q \ {1} = Finset.Ioc 1 Q := by
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_Ioc, Finset.mem_singleton]
    omega
  calc
    (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ χ : wc q,
            wM U V x q χ.1) =
        (1 : ℝ) / ((1 : ℕ).totient : ℝ) *
            ∑ χ : wc 1,
              wM U V x 1 χ.1 +
          ∑ q ∈ Finset.Ioc 1 Q,
            (q : ℝ) / (q.totient : ℝ) *
              ∑ χ : wc q,
                wM U V x q χ.1 := by
      rw [← hsplit, Finset.sdiff_singleton_eq_erase]
      simpa only [Nat.cast_one] using
        (Finset.add_sum_erase (M := ℝ) (Finset.Ioc 0 Q)
        (fun q : ℕ ↦
          (q : ℝ) / (q.totient : ℝ) *
            ∑ χ : wc q,
              wM U V x q χ.1) hone).symm
    _ < (x : ℝ) * (Real.log ((x : ℝ) * U)) ^ 2 +
        (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * U *
          (Real.log ((x : ℝ) * U)) ^ 2 :=
      add_lt_add_of_lt_of_le honeValue
        (wjW
          hx hU hQsqrt)
    _ = ((x : ℝ) + (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * U) *
        (Real.log ((x : ℝ) * U)) ^ 2 := by ring
end
end wa.wb
end

-- Basic
section
open scoped ComplexConjugate
open Finset Matrix
noncomputable section
namespace wa.wb
noncomputable def wba
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ r, ∑ s ∈ Finset.univ.erase r,
    u r * star (u s) *
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ)
namespace wbg
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def wr (x : ι → ℝ) : Matrix ι ι ℂ := fun r s =>
  if r = s then 0
  else (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ)
def wbN (x : ι → ℝ) : Matrix ι ι ℂ :=
  Complex.I • wr x
def wW (x : ι → ℝ) (u : ι → ℂ) (s : ι) : ℂ :=
  ∑ r ∈ Finset.univ.erase s,
    u r * (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ)
omit [Fintype ι] in
lemma wfh (x : ι → ℝ) (r : ι) : wr x r r = 0 := by
  simp [wr]
omit [Fintype ι] in
lemma wdq (x : ι → ℝ) (r s : ι) :
    wr x s r = -wr x r s := by
  by_cases hrs : r = s
  · subst s
    simp [wr]
  · rw [wr, wr, if_neg hrs, if_neg (Ne.symm hrs)]
    rw [show x s - x r = -(x r - x s) by ring, mul_neg, Real.sin_neg, inv_neg]
    norm_cast
omit [Fintype ι] in
lemma wiF (x : ι → ℝ) (r s : ι) :
    star (wr x r s) = wr x r s := by
  by_cases hrs : r = s
  · subst s
    simp [wr]
  · rw [wr, if_neg hrs]
    exact Complex.conj_ofReal _
omit [Fintype ι] in
lemma wcA (x : ι → ℝ) :
    (wbN x).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro r s
  change star (Complex.I * (wr x) s r) =
    Complex.I * (wr x) r s
  calc
    star (Complex.I * (wr x) s r) =
        star Complex.I * star ((wr x) s r) := by rw [star_mul']
    _ = (-Complex.I) * (wr x) s r := by
      rw [show star Complex.I = -Complex.I by exact Complex.conj_I,
        wiF]
    _ = (-Complex.I) * (-(wr x) r s) := by
      rw [wdq]
    _ = Complex.I * (wr x) r s := by ring
lemma wdX (x : ι → ℝ) (u : ι → ℂ) (s : ι) :
    wW x u s = -(wr x *ᵥ u) s := by
  have hdiag : (wr x) s s * u s = 0 := by
    rw [wfh, zero_mul]
  have hsum :
      ∑ i ∈ Finset.univ.erase s, (wr x) s i * u i =
        ∑ i, (wr x) s i * u i :=
    Finset.sum_erase Finset.univ hdiag
  rw [wW, mulVec, dotProduct, ← hsum]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  have hrs : r ≠ s := Finset.ne_of_mem_erase hr
  rw [show (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) =
      (wr x) r s by simp [wr, hrs]]
  rw [wdq]
  ring
lemma wiu
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (hu : wbN x *ᵥ u = (μ : ℂ) • u) (s : ι) :
    wW x u s = Complex.I * μ * u s := by
  have hs := congr_fun hu s
  rw [wdX]
  have hs' : Complex.I * (wr x *ᵥ u) s = (μ : ℂ) * u s := by
    simpa only [wbN, smul_mulVec, Pi.smul_apply, smul_eq_mul]
      using hs
  calc
    -(wr x *ᵥ u) s =
        Complex.I * (Complex.I * (wr x *ᵥ u) s) := by
          rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
    _ = Complex.I * ((μ : ℂ) * u s) := by rw [hs']
    _ = Complex.I * μ * u s := by ring
lemma web (a : ι) (f : ι → ℂ) :
    ∑ b ∈ Finset.univ.erase a, f b = ∑ b, if b = a then 0 else f b := by
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, zero_add]
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, Finset.mem_univ]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₂, h₁⟩
lemma wff
    (x : ι → ℝ) (u : ι → ℂ) :
    wba x u = ∑ s, star (u s) * wW x u s := by
  simp_rw [wba, wW, Finset.mul_sum,
    web]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hrs : r = s
  · subst s
    simp
  · simp [hrs, Ne.symm hrs]
    ring
end wbg
end wa.wb
end
end

-- FiniteExpansion
section
open scoped ComplexConjugate
open Finset Matrix
noncomputable section
namespace wa.wb.wbg
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
section SourceCancellation
def wcl (x : ι → ℝ) (u : ι → ℂ) (r : ι) : ℂ :=
  ∑ s ∈ Finset.univ.erase r,
    star (u s) * (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ)
def wbC (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ r, ∑ s ∈ Finset.univ.erase r,
    star (u s) * u s *
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) ^ 2
def wce (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ r, ∑ s ∈ Finset.univ.erase r,
    ∑ t ∈ (Finset.univ.erase r).erase s,
      star (u s) * u t *
        (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
        (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ)
lemma weU (x : ι → ℝ) (u : ι → ℂ) :
    (∑ r, (Complex.normSq (wcl x u r) : ℂ)) =
      wbC x u + wce x u := by
  rw [wbC, wce, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← Finset.sum_add_distrib]
  rw [wcl, Complex.normSq_eq_conj_mul_self]
  rw [mul_comm]
  simp only [map_sum, map_mul, Complex.conj_ofReal]
  simp_rw [starRingEnd_apply, star_star]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mul_sum]
  have hsmem : s ∈ Finset.univ.erase r := hs
  rw [← Finset.sum_erase_add (Finset.univ.erase r)
    (fun t =>
      star (u s) *
        ↑(Real.sin (Real.pi * (x r - x s)))⁻¹ *
        (u t * ↑(Real.sin (Real.pi * (x r - x t)))⁻¹)) hsmem]
  ring_nf
lemma wcU (f : ι → ι → ℂ) :
    (∑ s, ∑ r ∈ Finset.univ.erase s, f r s) =
      ∑ r, ∑ s ∈ Finset.univ.erase r, f r s := by
  simp_rw [web]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro s hs
  by_cases h : r = s
  · subst s
    simp
  · simp [h, Ne.symm h]
omit [Fintype ι] in
private lemma wiU (S : Finset ι) (a : ι) (f : ι → ℂ) :
    ∑ b ∈ S.erase a, f b = ∑ b ∈ S, if b = a then 0 else f b := by
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, zero_add]
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_erase, ne_eq]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₂, h₁⟩
omit [Fintype ι] in
lemma whx (S : Finset ι) (f : ι → ι → ℂ) :
    (∑ s ∈ S, ∑ r ∈ S.erase s, f s r) =
      ∑ r ∈ S, ∑ s ∈ S.erase r, f s r := by
  simp_rw [wiU]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro s hs
  by_cases h : r = s
  · subst s
    simp
  · simp [h, Ne.symm h]
def wk (x : ι → ℝ) (r s : ι) : ℝ :=
  Real.cos (Real.pi * (x r - x s)) *
    (Real.sin (Real.pi * (x r - x s)))⁻¹
def wcb (x : ι → ℝ) : Prop :=
  ∀ r s t, r ≠ s → r ≠ t → s ≠ t →
    (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
        (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ) =
      (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
        ((wk x r s : ℂ) - (wk x r t : ℂ))
end SourceCancellation
end wa.wb.wbg
end
end

-- FiniteCancellation
section
open scoped ComplexConjugate
open Finset Matrix
noncomputable section
namespace wa.wb.wbg
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
section SourceCancellation
def wcq (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ r, ∑ s ∈ Finset.univ.erase r,
    ∑ t ∈ (Finset.univ.erase r).erase s,
      star (u s) * u t *
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
        (wk x r s : ℂ)
def wcd (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ r, ∑ s ∈ Finset.univ.erase r,
    ∑ t ∈ (Finset.univ.erase r).erase s,
      star (u s) * u t *
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
        (wk x r t : ℂ)
lemma wgn
    (x : ι → ℝ) (u : ι → ℂ) (htrig : wcb x) :
    wce x u =
      wcq x u - wcd x u := by
  rw [wce, wcq, wcd,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have hrs : r ≠ s := Ne.symm (Finset.ne_of_mem_erase hs)
  have htr : t ≠ r := by
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
  have hts : t ≠ s := Finset.ne_of_mem_erase ht
  have hi := htrig r s t hrs (Ne.symm htr) (Ne.symm hts)
  calc
    star (u s) * u t *
        (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
        (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ) =
      (star (u s) * u t) *
        ((((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
        (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ)) := by ring
    _ = (star (u s) * u t) *
        ((((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
        ((wk x r s : ℂ) - (wk x r t : ℂ))) := by rw [hi]
    _ = star (u s) * u t *
          (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
          (wk x r s : ℂ) -
        star (u s) * u t *
          (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
          (wk x r t : ℂ) := by ring
omit [Fintype ι] [DecidableEq ι] in
lemma wcO (x : ι → ℝ) (r s : ι) :
    wk x s r = -wk x r s := by
  rw [wk, wk]
  rw [show x s - x r = -(x r - x s) by ring, mul_neg, Real.cos_neg,
    Real.sin_neg, inv_neg]
  ring
lemma wdW (x : ι → ℝ) (u : ι → ℂ) (s : ι) :
    (∑ r ∈ Finset.univ.erase s,
      u r * (((Real.sin (Real.pi * (x s - x r)))⁻¹ : ℝ) : ℂ)) =
      -wW x u s := by
  rw [wW, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  rw [show x s - x r = -(x r - x s) by ring, mul_neg, Real.sin_neg, inv_neg]
  rw [Complex.ofReal_neg]
  ring
def wcf (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ s, ∑ r ∈ Finset.univ.erase s, ∑ t ∈ Finset.univ.erase s,
    star (u s) * u t *
      (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
      (wk x r s : ℂ)
def wcg (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ t, ∑ r ∈ Finset.univ.erase t, ∑ s ∈ Finset.univ.erase t,
    star (u s) * u t *
      (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
      (wk x r t : ℂ)
def wD (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ s, ∑ r ∈ Finset.univ.erase s,
    star (u s) * u r *
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
      (wk x r s : ℂ)
def wbB (x : ι → ℝ) : Matrix ι ι ℂ := fun s r =>
  if s = r then 0
  else (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
    (wk x r s : ℂ)
omit [Fintype ι] in
lemma wfm (x : ι → ℝ) :
    (wbB x).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro s r
  by_cases hsr : s = r
  · subst r
    simp [wbB]
  · rw [wbB, wbB, if_neg hsr,
      if_neg (Ne.symm hsr)]
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
    rw [show x s - x r = -(x r - x s) by ring, mul_neg, Real.sin_neg, inv_neg,
      wcO]
    push_cast
    ring
lemma wgw
    (x : ι → ℝ) (u : ι → ℂ) :
    wD x u = star u ⬝ᵥ (wbB x *ᵥ u) := by
  rw [wD, dotProduct]
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro s hs
  have hdiag : (wbB x) s s * u s = 0 := by
    simp [wbB]
  have hsum :
      ∑ r ∈ Finset.univ.erase s, (wbB x) s r * u r =
        ∑ r, (wbB x) s r * u r :=
    Finset.sum_erase Finset.univ hdiag
  rw [← hsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hrs : r ≠ s := Finset.ne_of_mem_erase hr
  rw [wbB, if_neg (Ne.symm hrs)]
  rw [Pi.star_apply]
  ring
lemma wgx (x : ι → ℝ) (u : ι → ℂ) :
    (wD x u).im = 0 := by
  rw [wgw]
  exact (wfm x).im_star_dotProduct_mulVec_self u
lemma wgz (x : ι → ℝ) (u : ι → ℂ) :
    wD x u =
      ∑ r, ∑ s ∈ Finset.univ.erase r,
        star (u s) * u r *
          (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
          (wk x r s : ℂ) := by
  rw [wD]
  exact wcU (fun r s =>
    star (u s) * u r *
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
      (wk x r s : ℂ))
lemma wgA (x : ι → ℝ) (u : ι → ℂ) :
    wD x u =
      ∑ r, ∑ t ∈ Finset.univ.erase r,
        star (u r) * u t *
          (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ) *
          (wk x r t : ℂ) := by
  rw [wD]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro t ht
  rw [show x t - x r = -(x r - x t) by ring, mul_neg, Real.sin_neg, inv_neg,
    Complex.ofReal_neg, wcO, Complex.ofReal_neg]
  ring
private lemma wgl (x : ι → ℝ) (u : ι → ℂ) :
    wcd x u =
      ∑ r, ∑ t ∈ Finset.univ.erase r,
        ∑ s ∈ (Finset.univ.erase r).erase t,
          star (u s) * u t *
            (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
            (wk x r t : ℂ) := by
  rw [wcd]
  apply Finset.sum_congr rfl
  intro r hr
  exact whx (Finset.univ.erase r)
    (fun s t =>
      star (u s) * u t *
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
        (wk x r t : ℂ))
lemma wgq (x : ι → ℝ) (u : ι → ℂ) :
    wcf x u =
      wcq x u - wD x u := by
  rw [wcf]
  calc
    (∑ s, ∑ r ∈ Finset.univ.erase s, ∑ t ∈ Finset.univ.erase s,
      star (u s) * u t *
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
        (wk x r s : ℂ)) =
      ∑ r, ∑ s ∈ Finset.univ.erase r, ∑ t ∈ Finset.univ.erase s,
        star (u s) * u t *
          (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
          (wk x r s : ℂ) :=
        wcU (fun r s =>
          ∑ t ∈ Finset.univ.erase s,
            star (u s) * u t *
              (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
              (wk x r s : ℂ))
    _ = wcq x u - wD x u := by
      rw [wcq, wgz,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro s hs
      have hsr : s ≠ r := Finset.ne_of_mem_erase hs
      have hrmem : r ∈ Finset.univ.erase s := by simp [Ne.symm hsr]
      rw [← Finset.sum_erase_add (Finset.univ.erase s)
        (fun t =>
          star (u s) * u t *
            (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
            (wk x r s : ℂ)) hrmem]
      rw [Finset.erase_right_comm]
      rw [show x s - x r = -(x r - x s) by ring, mul_neg, Real.sin_neg, inv_neg,
        Complex.ofReal_neg]
      ring
lemma wgt (x : ι → ℝ) (u : ι → ℂ) :
    wcg x u =
      wcd x u + wD x u := by
  rw [wcg]
  calc
    (∑ t, ∑ r ∈ Finset.univ.erase t, ∑ s ∈ Finset.univ.erase t,
      star (u s) * u t *
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
        (wk x r t : ℂ)) =
      ∑ r, ∑ t ∈ Finset.univ.erase r, ∑ s ∈ Finset.univ.erase t,
        star (u s) * u t *
          (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
          (wk x r t : ℂ) :=
        wcU (fun r t =>
          ∑ s ∈ Finset.univ.erase t,
            star (u s) * u t *
              (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
              (wk x r t : ℂ))
    _ = wcd x u + wD x u := by
      rw [wgl, wgA,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t ht
      have htr : t ≠ r := Finset.ne_of_mem_erase ht
      have hrmem : r ∈ Finset.univ.erase t := by simp [Ne.symm htr]
      rw [← Finset.sum_erase_add (Finset.univ.erase t)
        (fun s =>
          star (u s) * u t *
            (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
            (wk x r t : ℂ)) hrmem]
      rw [Finset.erase_right_comm]
lemma wgo
    (x : ι → ℝ) (u : ι → ℂ) (htrig : wcb x) :
    wce x u =
      wcf x u - wcg x u +
        2 * wD x u := by
  rw [wgn x u htrig]
  have h3 := wgq x u
  have h4 := wgt x u
  linear_combination -h3 + h4
lemma wgv (x : ι → ℝ) (u : ι → ℂ) :
    wD x u = ((wD x u).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [wgx]
def wcy (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ s, ∑ r ∈ Finset.univ.erase s,
    star (u s) * u s * (wk x r s : ℂ)
lemma wgs
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (hu : ∀ s, wW x u s = Complex.I * μ * u s) :
    wcf x u =
      (-Complex.I * μ) * wcy x u := by
  rw [wcf, wcy]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [show (∑ t ∈ Finset.univ.erase s,
      star (u s) * u t *
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
        (wk x r s : ℂ)) =
      star (u s) *
        (∑ t ∈ Finset.univ.erase s,
          u t * (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ)) *
        (wk x r s : ℂ) by
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro t ht
          ring]
  rw [wdW, hu]
  ring
lemma wgu
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (hu : ∀ s, wW x u s = Complex.I * μ * u s) :
    wcg x u =
      (-Complex.I * μ) * wcy x u := by
  rw [wcg, wcy]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hconj :
      (∑ s ∈ Finset.univ.erase t,
        star (u s) *
          (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ)) =
        -Complex.I * μ * star (u t) := by
    have hstar := congrArg star (hu t)
    rw [wW] at hstar
    simp only [map_sum, map_mul, Complex.conj_ofReal, Complex.star_def,
      Complex.conj_I] at hstar
    simpa only [Complex.star_def] using hstar
  rw [show (∑ s ∈ Finset.univ.erase t,
      star (u s) * u t *
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
        (wk x r t : ℂ)) =
      (∑ s ∈ Finset.univ.erase t,
        star (u s) *
          (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ)) *
        u t * (wk x r t : ℂ) by
          rw [Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro s hs
          ring]
  rw [hconj]
  ring
lemma wgr
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (hu : ∀ s, wW x u s = Complex.I * μ * u s) :
    wcf x u = wcg x u := by
  rw [wgs x u μ hu,
    wgu x u μ hu]
lemma wgp
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (htrig : wcb x)
    (hu : ∀ s, wW x u s = Complex.I * μ * u s) :
    wce x u =
      2 * ((wD x u).re : ℂ) := by
  rw [wgo x u htrig,
    wgr x u μ hu, sub_self, zero_add]
  exact congrArg (fun z : ℂ => 2 * z) (wgv x u)
end SourceCancellation
end wa.wb.wbg
end
end

-- Spectral
section
open scoped ComplexConjugate
open Finset Matrix
noncomputable section
namespace wa.wb.wbg
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
section EigenbasisBound
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
omit [DecidableEq ι] in
lemma wgP
    (T : E →ₗ[ℂ] E) (b : OrthonormalBasis ι ℂ E) (μ : ι → ℝ)
    (hT : ∀ i, T (b i) = (μ i : ℂ) • b i)
    {C : ℝ} (_hC : 0 ≤ C) (hμ : ∀ i, |μ i| ≤ C) (u : E) :
    ‖inner ℂ u (T u)‖ ≤ C * ‖u‖ ^ 2 := by
  let a : ι → ℂ := fun i => (b.repr u).ofLp i
  have hu : ∑ i, a i • b i = u := b.sum_repr u
  have hTu : T u = ∑ i, ((μ i : ℂ) * a i) • b i := by
    rw [← hu, map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul, hT]
    simp only [smul_smul]
    ring_nf
  have hinner :
      inner ℂ u (T u) = ∑ i, star (a i) * ((μ i : ℂ) * a i) := by
    calc
      inner ℂ u (T u) =
          inner ℂ (∑ i, a i • b i) (∑ i, ((μ i : ℂ) * a i) • b i) := by
            rw [hu, hTu]
      _ = ∑ i, star (a i) * ((μ i : ℂ) * a i) := by
        rw [sum_inner]
        apply Finset.sum_congr rfl
        intro i hi
        rw [inner_smul_left]
        rw [b.orthonormal.inner_right_fintype]
        rw [Complex.star_def]
  have hnorm : ∑ i, ‖a i‖ ^ 2 = ‖u‖ ^ 2 := by
    change (∑ i, ‖(b.repr u).ofLp i‖ ^ 2) = ‖u‖ ^ 2
    rw [← PiLp.norm_sq_eq_of_L2 (fun _ : ι => ℂ) (b.repr u)]
    rw [b.repr.norm_map]
  rw [hinner]
  calc
    ‖∑ i, star (a i) * ((μ i : ℂ) * a i)‖ ≤
        ∑ i, ‖star (a i) * ((μ i : ℂ) * a i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, C * ‖a i‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, norm_star, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have ha : 0 ≤ ‖a i‖ := norm_nonneg _
      nlinarith [hμ i]
    _ = C * ∑ i, ‖a i‖ ^ 2 := by rw [Finset.mul_sum]
    _ = C * ‖u‖ ^ 2 := by rw [hnorm]
lemma wgZ
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    {C : ℝ} (hC : 0 ≤ C) (hμ : ∀ i, |hA.eigenvalues i| ≤ C)
    (u : ι → ℂ) :
    ‖star u ⬝ᵥ (A *ᵥ u)‖ ≤ C * ∑ i, ‖u i‖ ^ 2 := by
  let U : EuclideanSpace ℂ ι := WithLp.toLp 2 u
  have hbound := wgP
    (ι := ι) (E := EuclideanSpace ℂ ι) ((Matrix.toLpLin 2 2) A)
    hA.eigenvectorBasis hA.eigenvalues
    (fun i => by
      rw [Matrix.toLpLin_apply, hA.mulVec_eigenvectorBasis]
      rw [WithLp.toLp_smul, WithLp.toLp_ofLp]
      exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _)
    hC hμ U
  rw [EuclideanSpace.inner_eq_star_dotProduct] at hbound
  change ‖star u ⬝ᵥ (A *ᵥ u)‖ ≤ C * ∑ i, ‖u i‖ ^ 2
  simpa only [U, WithLp.ofLp_toLp, Matrix.toLpLin_apply,
    PiLp.norm_sq_eq_of_L2, dotProduct_comm] using hbound
lemma wfe
    (x : ι → ℝ) (u : ι → ℂ) :
    wba x u =
      Complex.I * (star u ⬝ᵥ (wbN x *ᵥ u)) := by
  rw [wff, dotProduct]
  simp_rw [wdX]
  rw [wbN, smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  calc
    star (u s) * -(wr x *ᵥ u) s =
        -(star (u s) * (wr x *ᵥ u) s) := by ring
    _ = (Complex.I * Complex.I) *
        (star (u s) * (wr x *ᵥ u) s) := by
          rw [Complex.I_mul_I]
          ring
    _ = Complex.I *
        (star (u s) * (Complex.I * (wr x *ᵥ u) s)) := by ring
lemma wgJ
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (heigen : ∀ i,
      (wcA x).eigenvalues i ^ 2 ≤ δ⁻¹ ^ 2)
    (u : ι → ℂ) :
    ‖wba x u‖ ≤ δ⁻¹ * ∑ i, ‖u i‖ ^ 2 := by
  have hC : 0 ≤ δ⁻¹ := (inv_pos.mpr hδ).le
  have habs : ∀ i,
      |(wcA x).eigenvalues i| ≤ δ⁻¹ := by
    intro i
    rw [← (sq_le_sq₀ (abs_nonneg _) hC)]
    simpa only [sq_abs] using heigen i
  rw [wfe, norm_mul, Complex.norm_I,
    one_mul]
  exact wgZ
    (wbN x) (wcA x)
    hC habs u
lemma wgK
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hanalytic : ∀ (μ : ℝ) (v : ι → ℂ),
      (∀ s, wW x v s = Complex.I * μ * v s) →
      (∑ r, ‖v r‖ ^ 2) = 1 → μ ^ 2 ≤ δ⁻¹ ^ 2)
    (u : ι → ℂ) :
    ‖wba x u‖ ≤ δ⁻¹ * ∑ i, ‖u i‖ ^ 2 := by
  apply wgJ x hδ
  intro i
  let hH := wcA x
  let v : ι → ℂ := (hH.eigenvectorBasis i).ofLp
  have hv : wbN x *ᵥ v =
      (hH.eigenvalues i : ℂ) • v := by
    have heig := hH.mulVec_eigenvectorBasis i
    change wbN x *ᵥ (hH.eigenvectorBasis i).ofLp =
      (hH.eigenvalues i : ℂ) • (hH.eigenvectorBasis i).ofLp
    rw [heig]
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  apply hanalytic (hH.eigenvalues i) v
  · exact fun s => wiu x v (hH.eigenvalues i) hv s
  · have hvnorm : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
    have hsquare := PiLp.norm_sq_eq_of_L2 (fun _ : ι => ℂ) (hH.eigenvectorBasis i)
    simpa only [v, hvnorm, one_pow] using hsquare.symm
end EigenbasisBound
end wa.wb.wbg
end
end

-- EigenvectorCancellation
section
open scoped ComplexConjugate
open Finset
noncomputable section
namespace wa.wb.wbg
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma wfb
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (hu : ∀ s, wW x u s = Complex.I * μ * u s) (r : ι) :
    wcl x u r = Complex.I * μ * star (u r) := by
  have hstar := congrArg star (wdW x u r)
  simp only [map_sum, map_mul, Complex.conj_ofReal, map_neg, Complex.star_def] at hstar
  rw [hu] at hstar
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal] at hstar
  rw [wcl]
  change (∑ s ∈ Finset.univ.erase r,
    (starRingEnd ℂ) (u s) *
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ)) =
    Complex.I * μ * (starRingEnd ℂ) (u r)
  calc
    _ = -(-Complex.I * μ * (starRingEnd ℂ) (u r)) := hstar
    _ = Complex.I * μ * (starRingEnd ℂ) (u r) := by ring
lemma weV
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (hu : ∀ s, wW x u s = Complex.I * μ * u s)
    (hnorm : (∑ r, ‖u r‖ ^ 2) = 1) :
    (∑ r, (Complex.normSq (wcl x u r) : ℂ)) = (μ ^ 2 : ℂ) := by
  have hsquare (r : ι) :
      Complex.normSq (Complex.I * (μ : ℂ) * star (u r)) = μ ^ 2 * ‖u r‖ ^ 2 := by
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_I,
      Complex.normSq_ofReal]
    change 1 * (μ * μ) * Complex.normSq ((starRingEnd ℂ) (u r)) =
      μ ^ 2 * ‖u r‖ ^ 2
    rw [Complex.normSq_conj, Complex.normSq_eq_norm_sq]
    ring
  simp_rw [wfb x u μ hu, hsquare]
  have hnormC : (∑ r, (‖u r‖ : ℂ) ^ 2) = 1 := by
    exact_mod_cast hnorm
  push_cast
  rw [← Finset.mul_sum, hnormC]
  norm_num
lemma wfw
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (htrig : wcb x)
    (hu : ∀ s, wW x u s = Complex.I * μ * u s)
    (hnorm : (∑ r, ‖u r‖ ^ 2) = 1) :
    (μ ^ 2 : ℂ) = wbC x u +
      2 * ((wD x u).re : ℂ) := by
  rw [← weV x u μ hu hnorm,
    weU,
    wgp x u μ htrig hu]
lemma wfx
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (htrig : wcb x)
    (hu : ∀ s, wW x u s = Complex.I * μ * u s)
    (hnorm : (∑ r, ‖u r‖ ^ 2) = 1) :
    μ ^ 2 = (wbC x u).re +
      2 * (wD x u).re := by
  have h := congrArg Complex.re
    (wfw x u μ htrig hu hnorm)
  norm_num [pow_two, Complex.mul_re] at h
  simpa [pow_two] using h
end wa.wb.wbg
end
end

-- TrigonometricIdentity
section
open Metric
noncomputable section
namespace wa.wb.wbg
lemma wch (a : ℝ)
    (ha : (a : UnitAddCircle) ≠ 0) :
    Real.sin (Real.pi * a) ≠ 0 := by
  rw [Real.sin_ne_zero_iff]
  intro n hn
  apply ha
  rw [AddCircle.coe_eq_zero_iff]
  refine ⟨n, ?_⟩
  have hna : (n : ℝ) = a := by
    nlinarith [Real.pi_pos]
  simpa [zsmul_eq_mul] using hna
lemma wcF
    {ι : Type*} (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
    {r s : ι} (hrs : r ≠ s) :
    ((x r - x s : ℝ) : UnitAddCircle) ≠ 0 := by
  change (x r : UnitAddCircle) - (x s : UnitAddCircle) ≠ 0
  rw [sub_ne_zero]
  intro heq
  have hzero : dist (x r : UnitAddCircle) (x s : UnitAddCircle) = 0 := by
    rw [heq, dist_self]
  linarith [hsep r s hrs]
lemma wfg
    {ι : Type*} (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle)) :
    wcb x := by
  intro r s t hrs hrt hst
  have hrs0 := wch (x r - x s)
    (wcF x hδ hsep hrs)
  have hrt0 := wch (x r - x t)
    (wcF x hδ hsep hrt)
  have hst0 := wch (x s - x t)
    (wcF x hδ hsep hst)
  norm_cast
  dsimp [wk]
  field_simp
  rw [show Real.pi * (x s - x t) =
    Real.pi * (x r - x t) - Real.pi * (x r - x s) by ring, Real.sin_sub]
  ring
end wa.wb.wbg
end
end

-- CircleReciprocalSquarePacking
section
open scoped BigOperators
open Set Metric
noncomputable section
def wz (z : UnitAddCircle) : ℝ :=
  AddCircle.equivIco 1 (-(1 / 2 : ℝ)) z
private lemma wdm (z : UnitAddCircle) :
    wz z ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2) := by
  have hz := (AddCircle.equivIco 1 (-(1 / 2 : ℝ)) z).property
  constructor
  · exact hz.1
  · dsimp [wz]
    linarith [hz.2]
private lemma wcN (z : UnitAddCircle) :
    (wz z : UnitAddCircle) = z := by
  exact AddCircle.coe_equivIco
private lemma wes (z : UnitAddCircle) :
    |wz z| ≤ (1 / 2 : ℝ) := by
  rw [abs_le]
  exact ⟨(wdm z).1,
    (wdm z).2.le⟩
private lemma wgO (z : UnitAddCircle) :
    ‖z‖ = |wz z| := by
  calc
    ‖z‖ = ‖(wz z : UnitAddCircle)‖ := by
      rw [wcN]
    _ = |wz z| :=
      (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by
        simpa using wes z)
private lemma wfs (a b : UnitAddCircle) :
    dist a b = |wz (b - a)| := by
  rw [dist_comm, dist_eq_norm, wgO]
private lemma wft
    (a b base : UnitAddCircle) :
    dist a b ≤
      |wz (a - base) - wz (b - base)| := by
  rw [dist_eq_norm]
  have hcoe :
      ((wz (a - base) - wz (b - base) : ℝ) :
          UnitAddCircle) = a - b := by
    change (wz (a - base) : UnitAddCircle) -
      (wz (b - base) : UnitAddCircle) = a - b
    rw [wcN, wcN]
    abel
  calc
    ‖a - b‖ =
        ‖((wz (a - base) - wz (b - base) : ℝ) :
          UnitAddCircle)‖ := by rw [hcoe]
    _ ≤ |wz (a - base) - wz (b - base)| := by
      change ‖(QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
          (wz (a - base)) -
        (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
          (wz (b - base))‖ ≤
            |wz (a - base) - wz (b - base)|
      rw [← map_sub]
      exact QuotientAddGroup.norm_mk_le_norm
def wbv {ι : Type*} (y : ι → UnitAddCircle) (i j : ι) (δ : ℝ) : ℕ :=
  ⌊|wz (y j - y i)| / δ⌋₊
def wbJ {ι : Type*} (y : ι → UnitAddCircle) (i : ι) (δ : ℝ)
    (j : {j // j ≠ i}) : ℕ ⊕ ℕ :=
  if 0 ≤ wz (y j - y i) then
    Sum.inl (wbv y i j δ)
  else
    Sum.inr (wbv y i j δ)
private lemma whH {ι : Type*} [Fintype ι]
    (y : ι → UnitAddCircle) (i : ι) {δ : ℝ} (hδ : 0 < δ)
    (hsep : Pairwise fun j k => δ ≤ dist (y j) (y k)) :
    Function.Injective (wbJ y i δ) := by
  intro a b hab
  by_contra hab'
  have hab_val : (a : ι) ≠ b := fun h => hab' (Subtype.ext h)
  have hsep_ab : δ ≤ dist (y a) (y b) := hsep hab_val
  let ca := wz (y a - y i)
  let cb := wz (y b - y i)
  have hmetric : dist (y a) (y b) ≤ |ca - cb| := by
    simpa [ca, cb] using wft (y a) (y b) (y i)
  have hfloor_bounds (c : ℝ) :
      ((⌊|c| / δ⌋₊ : ℕ) : ℝ) * δ ≤ |c| ∧
        |c| < (((⌊|c| / δ⌋₊ : ℕ) : ℝ) + 1) * δ := by
    constructor
    · exact (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg (abs_nonneg c) hδ.le))
    · exact (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (|c| / δ))
  by_cases ha : 0 ≤ ca <;> by_cases hb : 0 ≤ cb
  · have hn : wbv y i a δ = wbv y i b δ := by
      simpa [wbJ, ca, cb, ha, hb] using hab
    have hba := hfloor_bounds ca
    have hbb := hfloor_bounds cb
    have hca : |ca| = ca := abs_of_nonneg ha
    have hcb : |cb| = cb := abs_of_nonneg hb
    rw [hca] at hba
    rw [hcb] at hbb
    have hbin : (⌊|ca| / δ⌋₊ : ℝ) = (⌊|cb| / δ⌋₊ : ℝ) := by
      exact_mod_cast (show ⌊|ca| / δ⌋₊ = ⌊|cb| / δ⌋₊ by
        simpa [wbv, ca, cb] using hn)
    rw [hca, hcb] at hbin
    rw [← hbin] at hbb
    have : |ca - cb| < δ := by rw [abs_lt]; constructor <;> nlinarith
    linarith
  · exfalso
    simp [wbJ, ca, cb, ha, hb] at hab
  · exfalso
    simp [wbJ, ca, cb, ha, hb] at hab
  · have hn : wbv y i a δ = wbv y i b δ := by
      simpa [wbJ, ca, cb, ha, hb] using hab
    have hba := hfloor_bounds ca
    have hbb := hfloor_bounds cb
    have hca : |ca| = -ca := abs_of_nonpos (le_of_not_ge ha)
    have hcb : |cb| = -cb := abs_of_nonpos (le_of_not_ge hb)
    rw [hca] at hba
    rw [hcb] at hbb
    have hbin : (⌊|ca| / δ⌋₊ : ℝ) = (⌊|cb| / δ⌋₊ : ℝ) := by
      exact_mod_cast (show ⌊|ca| / δ⌋₊ = ⌊|cb| / δ⌋₊ by
        simpa [wbv, ca, cb] using hn)
    rw [hca, hcb] at hbin
    rw [← hbin] at hbb
    have : |ca - cb| < δ := by rw [abs_lt]; constructor <;> nlinarith
    linarith
def wbO (δ : ℝ) : ℕ ⊕ ℕ → ℝ :=
  Sum.elim (fun n => (1 / (n : ℝ) ^ 2) / δ ^ 2)
    (fun n => (1 / (n : ℝ) ^ 2) / δ ^ 2)
private lemma whI (n : ℕ) (δ : ℝ) :
    (((n : ℝ) * δ) ^ 2)⁻¹ = (1 / (n : ℝ) ^ 2) / δ ^ 2 := by
  by_cases hn : (n : ℝ) = 0
  · simp [hn]
  by_cases hδ : δ = 0
  · simp [hδ]
  field_simp
private lemma wdu (δ : ℝ) :
    HasSum (wbO δ) (Real.pi ^ 2 / (3 * δ ^ 2)) := by
  have hnat : HasSum (fun n : ℕ => (1 / (n : ℝ) ^ 2) / δ ^ 2)
      ((Real.pi ^ 2 / 6) / δ ^ 2) := hasSum_zeta_two.div_const (δ ^ 2)
  have hsum : HasSum (wbO δ)
      ((Real.pi ^ 2 / 6) / δ ^ 2 + (Real.pi ^ 2 / 6) / δ ^ 2) := by
    apply HasSum.sum
    · change HasSum (fun n : ℕ => (1 / (n : ℝ) ^ 2) / δ ^ 2)
        ((Real.pi ^ 2 / 6) / δ ^ 2)
      exact hnat
    · change HasSum (fun n : ℕ => (1 / (n : ℝ) ^ 2) / δ ^ 2)
        ((Real.pi ^ 2 / 6) / δ ^ 2)
      exact hnat
  convert hsum using 1
  ring
private lemma whJ {ι : Type*} [Fintype ι]
    (y : ι → UnitAddCircle) (i : ι) {δ : ℝ} (hδ : 0 < δ)
    (hsep : Pairwise fun j k => δ ≤ dist (y j) (y k)) (j : {j // j ≠ i}) :
    (dist (y i) (y j) ^ 2)⁻¹ ≤ wbO δ (wbJ y i δ j) := by
  let c := wz (y j - y i)
  let n := wbv y i j δ
  have hsep_ij : δ ≤ dist (y i) (y j) := hsep (Ne.symm j.property)
  have hdist_pos : 0 < dist (y i) (y j) := hδ.trans_le hsep_ij
  have hdist : dist (y i) (y j) = |c| := by
    simpa [c] using wfs (y i) (y j)
  have hn_le : (n : ℝ) * δ ≤ dist (y i) (y j) := by
    rw [hdist]
    exact (le_div_iff₀ hδ).mp
      (Nat.floor_le (div_nonneg (abs_nonneg c) hδ.le) :
        (n : ℝ) ≤ |c| / δ)
  have hratio : 1 ≤ |c| / δ := by
    apply (le_div_iff₀ hδ).2
    simpa [← hdist] using hsep_ij
  have hn_pos : 0 < n := by
    exact Nat.floor_pos.mpr hratio
  have hnδ_pos : 0 < (n : ℝ) * δ := mul_pos (by exact_mod_cast hn_pos) hδ
  have hsquare : ((n : ℝ) * δ) ^ 2 ≤ dist (y i) (y j) ^ 2 :=
    (sq_le_sq₀ hnδ_pos.le (dist_nonneg : 0 ≤ dist (y i) (y j))).2 hn_le
  have hinv : (dist (y i) (y j) ^ 2)⁻¹ ≤ (((n : ℝ) * δ) ^ 2)⁻¹ :=
    inv_anti₀ (sq_pos_of_pos hnδ_pos) hsquare
  rw [whI] at hinv
  by_cases hc : 0 ≤ c
  · simpa [wbO, wbJ, wbv, c, n, hc] using hinv
  · simpa [wbO, wbJ, wbv, c, n, hc] using hinv
namespace wa.wb
theorem wiX {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → UnitAddCircle) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s → δ ≤ dist (y r) (y s)) (i : ι) :
    (∑ j ∈ Finset.univ.erase i, (dist (y i) (y j) ^ 2)⁻¹) <
      Real.pi ^ 2 / (3 * δ ^ 2) := by
  classical
  have hpair : Pairwise fun j k => δ ≤ dist (y j) (y k) := fun j k hjk => hsep j k hjk
  let J := {j // j ≠ i}
  let f : J → ℝ := fun j => (dist (y i) (y j) ^ 2)⁻¹
  let e : J → ℕ ⊕ ℕ := wbJ y i δ
  let g : ℕ ⊕ ℕ → ℝ := wbO δ
  let S : Finset (ℕ ⊕ ℕ) := Finset.univ.image e
  let project : ℕ ⊕ ℕ → ℕ := Sum.elim id id
  let T : Finset ℕ := insert 0 (S.image project)
  obtain ⟨m, hm⟩ := Finset.exists_notMem T
  have hm_zero : m ≠ 0 := by
    intro hm0
    apply hm
    simp [T, hm0]
  let missing : ℕ ⊕ ℕ := Sum.inl m
  have hmissing : missing ∉ S := by
    intro hmem
    apply hm
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    exact ⟨missing, hmem, by simp [project, missing]⟩
  have hmissing_pos : 0 < g missing := by
    have hm_pos : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm_zero
    simp only [g, missing, wbO, Sum.elim_inl]
    positivity
  have hsum_le : (∑ j : J, f j) ≤ ∑ j : J, g (e j) := by
    apply Finset.sum_le_sum
    intro j hj
    exact whJ y i hδ hpair j
  have hreindex : (∑ j : J, g (e j)) = ∑ k ∈ S, g k := by
    symm
    exact Finset.sum_image (whH y i hδ hpair).injOn
  have hfinite_lt : (∑ k ∈ S, g k) < ∑' k, g k := by
    have hproper : (∑ k ∈ S, g k) < ∑ k ∈ insert missing S, g k := by
      rw [Finset.sum_insert hmissing]
      linarith
    exact hproper.trans_le ((wdu δ).summable.sum_le_tsum
      (insert missing S) (by
        intro k hk
        cases k <;>
          simp only [g, wbO, Sum.elim_inl, Sum.elim_inr] <;> positivity))
  calc
    (∑ j ∈ Finset.univ.erase i, (dist (y i) (y j) ^ 2)⁻¹) = ∑ j : J, f j := by
      change (∑ j ∈ Finset.univ.erase i, (dist (y i) (y j) ^ 2)⁻¹) =
        ∑ j : {j // j ≠ i}, (dist (y i) (y j) ^ 2)⁻¹
      exact Finset.sum_subtype (p := fun j => j ≠ i)
        (Finset.univ.erase i) (fun j => by simp)
        (fun j => (dist (y i) (y j) ^ 2)⁻¹)
    _ ≤ ∑ j : J, g (e j) := hsum_le
    _ = ∑ k ∈ S, g k := hreindex
    _ < ∑' k, g k := hfinite_lt
    _ = Real.pi ^ 2 / (3 * δ ^ 2) := (wdu δ).tsum_eq
theorem wiW {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → UnitAddCircle) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s → δ ≤ dist (y r) (y s)) (i : ι) :
    (∑ j ∈ Finset.univ.erase i, (dist (y i) (y j) ^ 2)⁻¹) ≤
      Real.pi ^ 2 / (3 * δ ^ 2) :=
  (wiX y hδ hsep i).le
end wa.wb
end
end

-- CosecantPointwise
section
namespace wa.wb
noncomputable def wG (x : ℝ) : ℝ :=
  (Real.sin (Real.pi * x))⁻¹
private theorem wfd {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  let f : ℝ → ℝ := fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y
  have hderiv (y : ℝ) :
      deriv f y = Real.sin y - (y - y ^ 3 / 6) := by
    simp (disch := fun_prop) [f]
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro y hy
    rw [hderiv]
    exact sub_nonneg.mpr (Real.sin_ge_sub_cube (interior_subset hy))
  have h := hmono (by simp) ht ht
  norm_num [f] at h
  linarith
private theorem wkn {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ Real.pi / 2) :
    t ^ 2 * (1 + 2 * |Real.cos t|) ≤ 3 * Real.sin t ^ 2 := by
  have hcos0 : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [Real.pi_pos]) ht
  rw [abs_of_nonneg hcos0]
  have hcos := wfd ht0
  have hsin := Real.sin_ge_sub_cube ht0
  have hsin0 : 0 ≤ Real.sin t :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht0
      (ht.trans (by linarith [Real.pi_pos]))
  have ht_two : t ≤ 2 := by linarith [Real.pi_lt_four]
  have hpoly0 : 0 ≤ t - t ^ 3 / 6 := by
    nlinarith [sq_nonneg t, mul_self_le_mul_self ht0 ht_two]
  have hsq : (t - t ^ 3 / 6) ^ 2 ≤ Real.sin t ^ 2 := by
    nlinarith
  nlinarith [sq_nonneg t]
private theorem weB (x : ℝ) :
    |Real.sin (Real.pi * x)| =
      Real.sin (Real.pi * ‖(x : UnitAddCircle)‖) := by
  let z : ℝ := x - (round x : ℝ)
  have hzabs : |z| = ‖(x : UnitAddCircle)‖ := by
    simp only [z, UnitAddCircle.norm_eq]
  have hzle : |Real.pi * z| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have := abs_sub_round x
    nlinarith [Real.pi_pos]
  have hlocal : |Real.sin (Real.pi * z)| = Real.sin (Real.pi * |z|) := by
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi hzle]
    rw [abs_mul, abs_of_pos Real.pi_pos]
  have hshift := Real.sin_sub_int_mul_pi (Real.pi * x) (round x)
  have habs := congrArg abs hshift
  rw [show Real.pi * x - (round x : ℝ) * Real.pi = Real.pi * z by
    simp [z]
    ring] at habs
  have hsign : |((-1 : ℝ) ^ (round x))| = 1 := by
    rw [abs_zpow]
    simp
  rw [abs_mul, hsign, one_mul] at habs
  rw [← habs, hlocal, hzabs]
private theorem weu (x : ℝ) :
    |Real.cos (Real.pi * x)| =
      Real.cos (Real.pi * ‖(x : UnitAddCircle)‖) := by
  let z : ℝ := x - (round x : ℝ)
  have hzabs : |z| = ‖(x : UnitAddCircle)‖ := by
    simp only [z, UnitAddCircle.norm_eq]
  have htheta : Real.pi * |z| ≤ Real.pi / 2 := by
    have := abs_sub_round x
    dsimp [z]
    nlinarith [Real.pi_pos]
  have hcos0 : 0 ≤ Real.cos (Real.pi * |z|) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by
        have : 0 ≤ Real.pi * |z| := by positivity
        linarith [Real.pi_pos]) htheta
  have hlocal : |Real.cos (Real.pi * z)| = Real.cos (Real.pi * |z|) := by
    rw [← Real.cos_abs]
    rw [abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg hcos0]
  have hshift := Real.cos_sub_int_mul_pi (Real.pi * x) (round x)
  have habs := congrArg abs hshift
  rw [show Real.pi * x - (round x : ℝ) * Real.pi = Real.pi * z by
    simp [z]
    ring] at habs
  have hsign : |((-1 : ℝ) ^ (round x))| = 1 := by
    rw [abs_zpow]
    simp
  rw [abs_mul, hsign, one_mul] at habs
  rw [← habs, hlocal, hzabs]
private theorem wfj
    (x : ℝ) (hx : (x : UnitAddCircle) ≠ 0) :
    wG x ^ 2 * (1 + 2 * |Real.cos (Real.pi * x)|) ≤
      3 / (Real.pi ^ 2 * ‖(x : UnitAddCircle)‖ ^ 2) := by
  let d : ℝ := ‖(x : UnitAddCircle)‖
  let t : ℝ := Real.pi * d
  have hd0 : 0 < d := norm_pos_iff.mpr hx
  have hdhalf : d ≤ 1 / 2 := by
    simpa [d] using
      (AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero
        (x := (x : UnitAddCircle)))
  have ht0 : 0 ≤ t := by positivity
  have ht : t ≤ Real.pi / 2 := by
    dsimp [t]
    nlinarith [Real.pi_pos]
  have hsinpos : 0 < Real.sin t := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · linarith [Real.pi_pos]
  have htrig := wkn ht0 ht
  have hcost0 : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [Real.pi_pos]) ht
  rw [abs_of_nonneg hcost0] at htrig
  have hsinequal : |Real.sin (Real.pi * x)| = Real.sin t := by
    simpa [t, d] using weB x
  have hcosequal : |Real.cos (Real.pi * x)| = Real.cos t := by
    simpa [t, d] using weu x
  have hpi : 0 < Real.pi := Real.pi_pos
  change wG x ^ 2 * (1 + 2 * |Real.cos (Real.pi * x)|) ≤
    3 / (Real.pi ^ 2 * d ^ 2)
  rw [hcosequal]
  simp only [wG]
  rw [← sq_abs (Real.sin (Real.pi * x))⁻¹, abs_inv, hsinequal]
  rw [inv_pow, inv_mul_eq_div]
  rw [div_le_div_iff₀ (sq_pos_of_pos hsinpos)
    (mul_pos (sq_pos_of_pos hpi) (sq_pos_of_pos hd0))]
  dsimp [t] at htrig
  nlinarith
theorem wfk
    (x : ℝ) (hx : (x : UnitAddCircle) ≠ 0) :
    wG x ^ 2 +
        2 * |Real.cot (Real.pi * x) * wG x| ≤
      3 / (Real.pi ^ 2 * ‖(x : UnitAddCircle)‖ ^ 2) := by
  have hfactor := wfj x hx
  convert hfactor using 1
  rw [Real.cot_eq_cos_div_sin, div_eq_mul_inv]
  simp only [wG]
  rw [abs_mul, abs_mul]
  have habs :
      |(Real.sin (Real.pi * x))⁻¹| * |(Real.sin (Real.pi * x))⁻¹| =
        (Real.sin (Real.pi * x))⁻¹ ^ 2 := by
    rw [← sq, sq_abs]
  rw [mul_assoc, habs]
  ring
end wa.wb
end

-- AnalyticEstimate
section
open scoped ComplexConjugate
open Finset Metric
noncomputable section
namespace wa.wb.wbg
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private lemma wiV (a : ι) (f : ι → ℝ) :
    ∑ b ∈ Finset.univ.erase a, f b = ∑ b, if b = a then 0 else f b := by
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, zero_add]
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, Finset.mem_univ]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₂, h₁⟩
private lemma wdM (f : ι → ι → ℝ) :
    (∑ s, ∑ r ∈ Finset.univ.erase s, f r s) =
      ∑ r, ∑ s ∈ Finset.univ.erase r, f r s := by
  simp_rw [wiV]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro s hs
  by_cases h : r = s
  · subst s
    simp
  · simp [h, Ne.symm h]
omit [Fintype ι] [DecidableEq ι] in
private lemma wfl (x : ι → ℝ) (r s : ι) :
    wk x r s = Real.cot (Real.pi * (x r - x s)) := by
  rw [wk, Real.cot_eq_cos_div_sin, div_eq_mul_inv]
def ws (x : ι → ℝ) (r s : ι) : ℝ :=
  |wk x r s * wG (x r - x s)|
private lemma wfi (a : ℝ) :
    wG (-a) = -wG a := by
  rw [wG, wG, mul_neg, Real.sin_neg, inv_neg]
omit [Fintype ι] [DecidableEq ι] in
private lemma wfn (x : ι → ℝ) (r s : ι) :
    ws x r s = ws x s r := by
  rw [ws, ws, wcO,
    show x s - x r = -(x r - x s) by ring, wfi]
  congr 1
  ring
omit [Fintype ι] [DecidableEq ι] in
private lemma wfo
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
    {r s : ι} (hrs : r ≠ s) :
    wG (x r - x s) ^ 2 + 2 * ws x r s ≤
      3 / (Real.pi ^ 2 *
        dist (x r : UnitAddCircle) (x s : UnitAddCircle) ^ 2) := by
  have hpoint := wfk (x r - x s)
    (wcF x hδ hsep hrs)
  have hnorm : ‖((x r - x s : ℝ) : UnitAddCircle)‖ =
      dist (x r : UnitAddCircle) (x s : UnitAddCircle) := by
    change ‖(x r : UnitAddCircle) - (x s : UnitAddCircle)‖ = _
    rw [dist_eq_norm]
  rw [hnorm] at hpoint
  rw [ws, wfl]
  exact hpoint
private lemma wiP
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
    (s : ι) :
    (∑ r ∈ Finset.univ.erase s,
      (wG (x r - x s) ^ 2 + 2 * ws x r s)) ≤
      δ⁻¹ ^ 2 := by
  calc
    (∑ r ∈ Finset.univ.erase s,
      (wG (x r - x s) ^ 2 + 2 * ws x r s)) ≤
        ∑ r ∈ Finset.univ.erase s,
          3 / (Real.pi ^ 2 *
            dist (x r : UnitAddCircle) (x s : UnitAddCircle) ^ 2) := by
      apply Finset.sum_le_sum
      intro r hr
      exact wfo x hδ hsep (Finset.ne_of_mem_erase hr)
    _ = (3 / Real.pi ^ 2) *
        ∑ r ∈ Finset.univ.erase s,
          (dist (x s : UnitAddCircle) (x r : UnitAddCircle) ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      rw [dist_comm (x s : UnitAddCircle) (x r : UnitAddCircle)]
      simp only [div_eq_mul_inv, _root_.mul_inv_rev]
      ring
    _ ≤ (3 / Real.pi ^ 2) * (Real.pi ^ 2 / (3 * δ ^ 2)) := by
      apply mul_le_mul_of_nonneg_left
      · exact wiW
          (fun r => (x r : UnitAddCircle)) hδ hsep s
      · positivity
    _ = δ⁻¹ ^ 2 := by
      field_simp [ne_of_gt Real.pi_pos, hδ.ne']
private lemma wgm (x : ι → ℝ) (u : ι → ℂ) :
    (wbC x u).re =
      ∑ r, ∑ s ∈ Finset.univ.erase r,
        ‖u s‖ ^ 2 * wG (x r - x s) ^ 2 := by
  rw [wbC, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [show star (u s) * u s = (‖u s‖ ^ 2 : ℂ) by
    exact RCLike.conj_mul (u s)]
  rw [wG]
  norm_cast
private lemma wgy (x : ι → ℝ) (u : ι → ℂ) :
    (wD x u).re ≤
      ∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u s‖ * ‖u r‖ * ws x r s := by
  rw [wD, Complex.re_sum]
  apply Finset.sum_le_sum
  intro s hs
  rw [Complex.re_sum]
  apply Finset.sum_le_sum
  intro r hr
  apply (Complex.re_le_norm _).trans_eq
  simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
  rw [ws, wG, wk, abs_mul]
  simp only [abs_mul]
  ring
private lemma wks
    (x : ι → ℝ) (u : ι → ℂ) :
    2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
      ‖u s‖ * ‖u r‖ * ws x r s) ≤
      2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u s‖ ^ 2 * ws x r s) := by
  let D := ∑ s, ∑ r ∈ Finset.univ.erase s,
    ‖u s‖ ^ 2 * ws x r s
  have hyoung :
      2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u s‖ * ‖u r‖ * ws x r s) ≤
        ∑ s, ∑ r ∈ Finset.univ.erase s,
          (‖u s‖ ^ 2 + ‖u r‖ ^ 2) * ws x r s := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s hs
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r hr
    calc
      2 * (‖u s‖ * ‖u r‖ * ws x r s) =
          (2 * ‖u s‖ * ‖u r‖) * ws x r s := by ring
      _ ≤ (‖u s‖ ^ 2 + ‖u r‖ ^ 2) * ws x r s :=
        mul_le_mul_of_nonneg_right (two_mul_le_add_sq _ _) (abs_nonneg _)
  have hswap :
      (∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u r‖ ^ 2 * ws x r s) = D := by
    calc
      (∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u r‖ ^ 2 * ws x r s) =
          ∑ r, ∑ s ∈ Finset.univ.erase r,
            ‖u r‖ ^ 2 * ws x r s :=
        wdM
          (fun r s => ‖u r‖ ^ 2 * ws x r s)
      _ = D := by
        dsimp [D]
        apply Finset.sum_congr rfl
        intro r hr
        apply Finset.sum_congr rfl
        intro s hs
        rw [wfn]
  calc
    2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
      ‖u s‖ * ‖u r‖ * ws x r s) ≤
        ∑ s, ∑ r ∈ Finset.univ.erase s,
          (‖u s‖ ^ 2 + ‖u r‖ ^ 2) * ws x r s := hyoung
    _ = D + D := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      rw [hswap]
    _ = 2 * D := by ring
    _ = 2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u s‖ ^ 2 * ws x r s) := rfl
private lemma wgB
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
    (u : ι → ℂ) (hnorm : (∑ r, ‖u r‖ ^ 2) = 1) :
    (wbC x u).re + 2 * (wD x u).re ≤
      δ⁻¹ ^ 2 := by
  have hS1 : (wbC x u).re =
      ∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u s‖ ^ 2 * wG (x r - x s) ^ 2 := by
    rw [wgm]
    exact (wdM
      (fun r s => ‖u s‖ ^ 2 * wG (x r - x s) ^ 2)).symm
  have hS5 : 2 * (wD x u).re ≤
      2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u s‖ ^ 2 * ws x r s) := by
    calc
      2 * (wD x u).re ≤
          2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
            ‖u s‖ * ‖u r‖ * ws x r s) :=
        mul_le_mul_of_nonneg_left (wgy x u) (by norm_num)
      _ ≤ 2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
          ‖u s‖ ^ 2 * ws x r s) :=
        wks x u
  calc
    (wbC x u).re + 2 * (wD x u).re ≤
        (wbC x u).re +
          2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
            ‖u s‖ ^ 2 * ws x r s) :=
      add_le_add_right hS5 _
    _ = ∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u s‖ ^ 2 *
          (wG (x r - x s) ^ 2 + 2 * ws x r s) := by
      rw [hS1]
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      ring_nf
    _ ≤ ∑ s, ‖u s‖ ^ 2 * δ⁻¹ ^ 2 := by
      apply Finset.sum_le_sum
      intro s hs
      calc
        (∑ r ∈ Finset.univ.erase s,
          ‖u s‖ ^ 2 *
            (wG (x r - x s) ^ 2 + 2 * ws x r s)) =
            ‖u s‖ ^ 2 *
              ∑ r ∈ Finset.univ.erase s,
                (wG (x r - x s) ^ 2 +
                  2 * ws x r s) := by
          rw [Finset.mul_sum]
        _ ≤ ‖u s‖ ^ 2 * δ⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (wiP x hδ hsep s)
            (sq_nonneg ‖u s‖)
    _ = δ⁻¹ ^ 2 := by
      rw [← Finset.sum_mul, hnorm, one_mul]
lemma whv
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
    (u : ι → ℂ) (μ : ℝ)
    (hu : ∀ s, wW x u s = Complex.I * μ * u s)
    (hnorm : (∑ r, ‖u r‖ ^ 2) = 1) :
    μ ^ 2 ≤ δ⁻¹ ^ 2 := by
  rw [wfx x u μ
    (wfg x hδ hsep) hu hnorm]
  exact wgB x hδ hsep u hnorm
lemma wgL
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
    (u : ι → ℂ) :
    ‖wba x u‖ ≤ δ⁻¹ * ∑ i, ‖u i‖ ^ 2 := by
  apply wgK x hδ
  intro μ v hv hnorm
  exact whv x hδ hsep v μ hv hnorm
end wa.wb.wbg
end
end

-- wbg
section
open scoped BigOperators
open Metric
noncomputable section
namespace wa.wb
theorem wdE
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
    (u : ι → ℂ) :
    ‖wba x u‖ ≤ δ⁻¹ * ∑ r, ‖u r‖ ^ 2 :=
  wbg.wgL x hδ hsep u
end wa.wb
end
end

-- FiniteDuality
section
open scoped BigOperators ComplexConjugate
namespace wa.wb.AdditiveLargeSieve
private lemma whe (s : Finset ι) (a b : ι → ℂ) :
    ‖∑ i ∈ s, a i * b i‖ ^ 2 ≤
      (∑ i ∈ s, ‖a i‖ ^ 2) * ∑ i ∈ s, ‖b i‖ ^ 2 := by
  have hnorm :
      ‖∑ i ∈ s, a i * b i‖ ≤ ∑ i ∈ s, ‖a i‖ * ‖b i‖ := by
    calc
      _ ≤ ∑ i ∈ s, ‖a i * b i‖ := norm_sum_le _ _
      _ = ∑ i ∈ s, ‖a i‖ * ‖b i‖ := by simp_rw [Complex.norm_mul]
  calc
    ‖∑ i ∈ s, a i * b i‖ ^ 2 ≤
        (∑ i ∈ s, ‖a i‖ * ‖b i‖) ^ 2 := by
      exact (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (norm_nonneg (a i)) (norm_nonneg (b i)))).mpr hnorm
    _ ≤ (∑ i ∈ s, ‖a i‖ ^ 2) * ∑ i ∈ s, ‖b i‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖a i‖) (fun i => ‖b i‖)
private lemma weZ (z : ℂ) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  rfl
def wci
    (s : Finset ι) (C : ι → κ → ℂ) (v : ι → ℂ) (n : κ) : ℂ :=
  ∑ r ∈ s, C r n * v r
def wbp
    (t : Finset κ) (C : ι → κ → ℂ) (w : κ → ℂ) (r : ι) : ℂ :=
  ∑ n ∈ t, C r n * w n
private lemma wdr (s : Finset ι) (f : ι → ℂ) :
    0 ≤ ∑ i ∈ s, ‖f i‖ ^ 2 :=
  Finset.sum_nonneg fun i _ => sq_nonneg ‖f i‖
private lemma wfZ
    (s : Finset ι) (t : Finset κ) (C : ι → κ → ℂ) (w : κ → ℂ) :
    (((∑ r ∈ s, ‖wbp t C w r‖ ^ 2 : ℝ) : ℂ)) =
      ∑ n ∈ t, w n * ∑ r ∈ s, C r n * star (wbp t C w r) := by
  calc
    (((∑ r ∈ s, ‖wbp t C w r‖ ^ 2 : ℝ) : ℂ)) =
        ∑ r ∈ s, star (wbp t C w r) * wbp t C w r := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro r _
      exact weZ _
    _ = ∑ r ∈ s, ∑ n ∈ t,
          star (wbp t C w r) * (C r n * w n) := by
      simp_rw [wbp, Finset.mul_sum]
    _ = ∑ n ∈ t, ∑ r ∈ s,
          star (wbp t C w r) * (C r n * w n) := by
      rw [Finset.sum_comm]
    _ = ∑ n ∈ t, ∑ r ∈ s,
          w n * (C r n * star (wbp t C w r)) := by
      apply Finset.sum_congr rfl
      intro n _
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = ∑ n ∈ t, w n * ∑ r ∈ s,
          C r n * star (wbp t C w r) := by
      simp_rw [Finset.mul_sum]
theorem wfz
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (C : ι → κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hdual : ∀ v : ι → ℂ,
      (∑ n, ‖∑ r, C r n * v r‖ ^ 2) ≤
        A * ∑ r, ‖v r‖ ^ 2)
    (w : κ → ℂ) :
    (∑ r, ‖∑ n, C r n * w n‖ ^ 2) ≤
      A * ∑ n, ‖w n‖ ^ 2 := by
  let z : ι → ℂ := wbp Finset.univ C w
  let v : ι → ℂ := fun r => star (z r)
  let L : ℝ := ∑ r, ‖z r‖ ^ 2
  let W : ℝ := ∑ n, ‖w n‖ ^ 2
  let R : ℝ := ∑ n, ‖wci Finset.univ C v n‖ ^ 2
  have hL : 0 ≤ L := wdr Finset.univ z
  have hW : 0 ≤ W := wdr Finset.univ w
  have hpair : (L : ℂ) = ∑ n, w n * wci Finset.univ C v n := by
    dsimp only [L, v, z, wci]
    rw [wfZ]
  have hcs : L ^ 2 ≤ W * R := by
    calc
      L ^ 2 = ‖(L : ℂ)‖ ^ 2 := by rw [Complex.norm_of_nonneg hL]
      _ = ‖∑ n, w n * wci Finset.univ C v n‖ ^ 2 := by rw [hpair]
      _ ≤ W * R := whe Finset.univ w
        (wci Finset.univ C v)
  have hR : R ≤ A * L := by
    calc
      R ≤ A * ∑ r, ‖v r‖ ^ 2 := by
        dsimp only [R, wci]
        exact hdual v
      _ = A * L := by
        dsimp only [L, v]
        rw [Complex.star_def]
        simp only [Complex.norm_conj]
  have hsq : L ^ 2 ≤ (A * W) * L := by
    calc
      L ^ 2 ≤ W * R := hcs
      _ ≤ W * (A * L) := mul_le_mul_of_nonneg_left hR hW
      _ = (A * W) * L := by ring
  have hmain : L ≤ A * W := by
    rcases hL.eq_or_lt with hLzero | hLpos
    · rw [← hLzero]
      exact mul_nonneg hA hW
    · rw [← mul_le_mul_iff_right₀ hLpos]
      simpa only [pow_two, mul_assoc, mul_comm] using hsq
  simpa only [L, W, z, wbp] using hmain
end wa.wb.AdditiveLargeSieve
end

-- ReducedFractionFrequencies
section
namespace wa.wb
open scoped BigOperators
noncomputable section
abbrev wbD (Q : ℕ) :=
  {q : ℕ // q ∈ Finset.Icc 1 Q}
abbrev wbE (Q : ℕ) :=
  Σ q : wbD Q, (ZMod q.1)ˣ
instance wlr {Q : ℕ}
    (q : wbD Q) : NeZero q.1 := ⟨by
  have hq := q.2
  simp only [Finset.mem_Icc] at hq
  omega⟩
noncomputable def wq {Q : ℕ}
    (x : wbE Q) : UnitAddCircle :=
  ZMod.toAddCircle (x.2 : ZMod x.1.1)
noncomputable def wS : AddChar UnitAddCircle ℂ :=
  Circle.coeHom.compAddChar AddCircle.toCircle_addChar
theorem wku
    {Q : ℕ} (x : wbE Q) (n : ℕ) :
    wS (n • wq x) =
      ZMod.stdAddChar ((x.2 : ZMod x.1.1) * (n : ZMod x.1.1)) := by
  calc
    wS (n • wq x) =
        wS (wq x) ^ n :=
      AddChar.map_nsmul_eq_pow _ _ _
    _ = ZMod.stdAddChar (x.2 : ZMod x.1.1) ^ n := by
      rfl
    _ = ZMod.stdAddChar (n • (x.2 : ZMod x.1.1)) := by
      rw [AddChar.map_nsmul_eq_pow]
    _ = ZMod.stdAddChar
        ((x.2 : ZMod x.1.1) * (n : ZMod x.1.1)) := by
      congr 1
      simp [nsmul_eq_mul, mul_comm]
private theorem wdj {q : ℕ} [NeZero q]
    (u : (ZMod q)ˣ) :
    addOrderOf (u : ZMod q) = q := by
  rw [← ZMod.natCast_zmod_val (u : ZMod q)]
  rw [ZMod.addOrderOf_coe (u : ZMod q).val (NeZero.ne q)]
  have hu := ZMod.val_coe_unit_coprime u
  rw [Nat.gcd_comm, hu.gcd_eq_one, Nat.div_one]
theorem wcw {Q : ℕ}
    (x : wbE Q) :
    addOrderOf (wq x) = x.1.1 := by
  apply Nat.dvd_antisymm
  · rw [← wdj x.2]
    exact addOrderOf_map_dvd ZMod.toAddCircle (x.2 : ZMod x.1.1)
  · rw [← wdj x.2,
      addOrderOf_dvd_iff_nsmul_eq_zero]
    apply ZMod.toAddCircle_injective x.1.1
    rw [AddMonoidHom.map_nsmul, map_zero]
    rw [show ZMod.toAddCircle (x.2 : ZMod x.1.1) =
      wq x by rfl]
    rw [addOrderOf_nsmul_eq_zero]
theorem wir {Q : ℕ} :
    Function.Injective
      (wq : wbE Q → UnitAddCircle) := by
  intro x y hxy
  have hq : x.1.1 = y.1.1 := by
    rw [← wcw x,
      ← wcw y, hxy]
  rcases x with ⟨q, u⟩
  rcases y with ⟨r, v⟩
  have hqr : q = r := Subtype.ext hq
  subst r
  have huv : u = v := by
    apply Units.ext
    apply ZMod.toAddCircle_injective q.1
    exact hxy
  subst v
  exact Sigma.ext_iff.mpr ⟨rfl, HEq.rfl⟩
theorem why
    {Q : ℕ} {x y : wbE Q} (hxy : x ≠ y) :
    (1 : ℝ) / (Q : ℝ) ^ 2 ≤
      dist (wq x) (wq y) := by
  have hxq := x.1.2
  have hyq := y.1.2
  simp only [Finset.mem_Icc] at hxq hyq
  have hQ : 0 < Q := by omega
  have hxzero : x.1.1 • wq x = 0 := by
    rw [← wcw x, addOrderOf_nsmul_eq_zero]
  have hyzero : y.1.1 • wq y = 0 := by
    rw [← wcw y, addOrderOf_nsmul_eq_zero]
  have hproduct :
      (x.1.1 * y.1.1) •
          (wq x - wq y) = 0 := by
    rw [nsmul_sub]
    rw [mul_nsmul, hxzero, nsmul_zero]
    rw [mul_comm, mul_nsmul, hyzero, nsmul_zero, sub_zero]
  have hproduct_pos : 0 < x.1.1 * y.1.1 := Nat.mul_pos hxq.1 hyq.1
  have hfinite :
      IsOfFinAddOrder (wq x - wq y) :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨x.1.1 * y.1.1, hproduct_pos, hproduct⟩
  have hdiff : wq x - wq y ≠ 0 :=
    sub_ne_zero.mpr (wir.ne hxy)
  have horder :
      addOrderOf (wq x - wq y) ≤
        x.1.1 * y.1.1 :=
    addOrderOf_le_of_nsmul_eq_zero hproduct_pos hproduct
  have hunit :
      (1 : ℝ) ≤
        (addOrderOf
          (wq x - wq y) : ℝ) *
          ‖wq x - wq y‖ := by
    simpa [nsmul_eq_mul] using
      AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder hfinite hdiff
  rw [dist_eq_norm]
  rw [div_le_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hQ))]
  calc
    (1 : ℝ) ≤
        (addOrderOf
          (wq x - wq y) : ℝ) *
          ‖wq x - wq y‖ := hunit
    _ ≤ ((x.1.1 * y.1.1 : ℕ) : ℝ) *
          ‖wq x - wq y‖ := by
      gcongr
    _ ≤ (Q : ℝ) ^ 2 *
          ‖wq x - wq y‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      norm_cast
      nlinarith
    _ = ‖wq x - wq y‖ *
          (Q : ℝ) ^ 2 := by ring
end
end wa.wb
end

-- ConsecutiveIntervalKernel
section
open scoped BigOperators
noncomputable section
namespace wa.wb.AdditiveLargeSieve
noncomputable def phase (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)
private lemma wcX (x : ℝ) (n : ℕ) :
    phase ((n : ℝ) * x) = phase x ^ n := by
  rw [phase, phase, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring
private lemma wcE (x y : ℝ) :
    phase (x + y) = phase x * phase y := by
  rw [phase, phase, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring
private lemma wch (t : ℝ)
    (ht : (t : UnitAddCircle) ≠ 0) :
    Real.sin (Real.pi * t) ≠ 0 := by
  rw [Real.sin_ne_zero_iff]
  intro n hn
  apply ht
  rw [AddCircle.coe_eq_zero_iff]
  refine ⟨n, ?_⟩
  have hnt : (n : ℝ) = t := by
    nlinarith [Real.pi_pos]
  simpa [zsmul_eq_mul] using hnt
private lemma wdN (t : ℝ) :
    (1 - phase t) * Complex.I =
      2 * phase (t / 2) * (Real.sin (Real.pi * t) : ℂ) := by
  rw [show phase t = phase (t / 2 + t / 2) by congr 1; ring,
    wcE]
  simp only [phase]
  have hhalf : Complex.exp (2 * Real.pi * Complex.I * ((t / 2 : ℝ) : ℂ)) =
      Complex.exp (Real.pi * Complex.I * t) := by
    congr 1
    push_cast
    ring
  rw [hhalf]
  rw [Complex.ofReal_sin]
  rw [show ((Real.pi * t : ℝ) : ℂ) =
      (Real.pi : ℂ) * (t : ℂ) by push_cast; rfl]
  change (1 - Complex.exp (Real.pi * Complex.I * t) *
      Complex.exp (Real.pi * Complex.I * t)) * Complex.I =
    2 * Complex.exp (Real.pi * Complex.I * t) *
      (Complex.sin (Real.pi * t) : ℂ)
  rw [Complex.sin]
  have hcancel :
      Complex.exp (Real.pi * Complex.I * t) *
          Complex.exp (-(Real.pi * Complex.I * t)) = 1 := by
    rw [← Complex.exp_add]
    simp
  ring_nf
  rw [show Complex.I * Complex.exp (Real.pi * Complex.I * t) *
      Complex.exp (-(Real.pi * Complex.I * t)) = Complex.I by
        rw [mul_assoc, hcancel, mul_one]]
private lemma wkt (n : ℕ) (t : ℝ) :
    wa.wb.wS
        (n • (t : UnitAddCircle)) = phase ((n : ℝ) * t) := by
  rw [AddChar.map_nsmul_eq_pow, wcX]
  congr 1
  rw [wa.wb.wS]
  change ((AddCircle.toCircle (t : UnitAddCircle) : Circle) : ℂ) = phase t
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  simp only [phase]
  congr 1
  push_cast
  ring
private lemma wdO (t : ℝ)
    (ht : (t : UnitAddCircle) ≠ 0) : phase t ≠ 1 := by
  intro hphase
  have hzero : (1 - phase t) * Complex.I = 0 := by rw [hphase]; ring
  have hzero' :
      2 * phase (t / 2) * (Real.sin (Real.pi * t) : ℂ) = 0 := by
    rw [← wdN]
    exact hzero
  have hsinC : (Real.sin (Real.pi * t) : ℂ) = 0 :=
    (mul_eq_zero.mp hzero').resolve_left
      (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))
  exact wch t ht
    (Complex.ofReal_eq_zero.mp hsinC)
private lemma wiL
    {A : Type*} [AddCommMonoid A] (f : ℕ → A) (m0 N : ℕ) :
    (∑ n ∈ Finset.Ioc m0 (m0 + N), f n) =
      ∑ k ∈ Finset.range N, f (m0 + k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [show m0 + (N + 1) = (m0 + N) + 1 by omega,
        Finset.sum_Ioc_succ_top (by omega) f, ih, Finset.sum_range_succ]
private lemma wjl (t : ℝ) (ht : (t : UnitAddCircle) ≠ 0)
    (m0 N : ℕ) :
    (∑ n ∈ Finset.Ioc m0 (m0 + N),
      phase ((n : ℝ) * t)) =
      phase (((m0 : ℝ) + 1) * t) *
        ((1 - phase ((N : ℝ) * t)) / (1 - phase t)) := by
  rw [wiL]
  have hterm (k : ℕ) :
      phase (((m0 + k + 1 : ℕ) : ℝ) * t) =
        phase (((m0 : ℝ) + 1) * t) * phase t ^ k := by
    have harg : (((m0 + k + 1 : ℕ) : ℝ) * t) =
        (((m0 : ℝ) + 1) * t) + ((k : ℝ) * t) := by
      push_cast
      ring
    rw [harg, wcE, wcX]
  simp_rw [hterm]
  rw [← Finset.mul_sum, geom_sum_eq
    (wdO t ht)]
  rw [wcX]
  congr 1
  rw [show phase t - 1 = -(1 - phase t) by ring, div_neg]
  ring
private lemma wdP (a t : ℝ) :
    phase ((a + 1) * t) =
      phase ((a + 1 / 2) * t) * phase (t / 2) := by
  rw [show (a + 1) * t = (a + 1 / 2) * t + t / 2 by ring,
    wcE]
private lemma whP (a t : ℝ) (N : ℕ) :
    phase ((a + 1) * t) * phase ((N : ℝ) * t) =
      phase (((a + (N : ℝ)) + 1) * t) := by
  rw [← wcE]
  congr 1
  ring
private lemma wfC {H Z s : ℂ}
    (hden : (1 - Z) * Complex.I = 2 * H * s)
    (hZ : Z ≠ 1) (hs : s ≠ 0) :
    H * (1 - Z)⁻¹ = (Complex.I / 2) * s⁻¹ := by
  field_simp [sub_ne_zero.mpr hZ, hs]
  calc
    H * 2 * s = 2 * H * s := by ring
    _ = (1 - Z) * Complex.I := hden.symm
theorem wjM
    (t : ℝ) (ht : (t : UnitAddCircle) ≠ 0) (m0 N : ℕ) :
    (∑ n ∈ Finset.Ioc m0 (m0 + N),
      wa.wb.wS (n • (t : UnitAddCircle))) =
      Complex.I / 2 *
        (Complex.exp (2 * Real.pi * Complex.I *
          (((m0 : ℝ) + 1 / 2) * t)) -
         Complex.exp (2 * Real.pi * Complex.I *
          ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t))) *
        (((Real.sin (Real.pi * t))⁻¹ : ℝ) : ℂ) := by
  calc
    (∑ n ∈ Finset.Ioc m0 (m0 + N),
        wa.wb.wS
          (n • (t : UnitAddCircle))) =
        ∑ n ∈ Finset.Ioc m0 (m0 + N), phase ((n : ℝ) * t) := by
      apply Finset.sum_congr rfl
      intro n hn
      exact wkt n t
    _ = phase (((m0 : ℝ) + 1) * t) *
        ((1 - phase ((N : ℝ) * t)) / (1 - phase t)) :=
      wjl t ht m0 N
    _ = Complex.I / 2 *
        (Complex.exp (2 * Real.pi * Complex.I *
          (((m0 : ℝ) + 1 / 2) * t)) -
         Complex.exp (2 * Real.pi * Complex.I *
          ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t))) *
        (((Real.sin (Real.pi * t))⁻¹ : ℝ) : ℂ) := by
      let A : ℂ := phase (((m0 : ℝ) + 1 / 2) * t)
      let B : ℂ := phase ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t)
      let H : ℂ := phase (t / 2)
      let Z : ℂ := phase t
      let s : ℂ := (Real.sin (Real.pi * t) : ℂ)
      have hstart : phase (((m0 : ℝ) + 1) * t) = A * H := by
        dsimp [A, H]
        exact wdP (m0 : ℝ) t
      have hend : phase (((m0 : ℝ) + 1) * t) *
          phase ((N : ℝ) * t) = B * H := by
        have h₁ := whP (m0 : ℝ) t N
        have h₂ := wdP (((m0 + N : ℕ) : ℝ)) t
        dsimp [B, H]
        calc
          _ = phase (((m0 : ℝ) + (N : ℝ) + 1) * t) := h₁
          _ = phase ((((m0 + N : ℕ) : ℝ) + 1) * t) := by
            congr 1
            push_cast
            ring
          _ = _ := h₂
      have hnum : phase (((m0 : ℝ) + 1) * t) *
          (1 - phase ((N : ℝ) * t)) = (A - B) * H := by
        calc
          _ = phase (((m0 : ℝ) + 1) * t) -
              phase (((m0 : ℝ) + 1) * t) * phase ((N : ℝ) * t) := by ring
          _ = A * H - phase (((m0 : ℝ) + 1) * t) *
              phase ((N : ℝ) * t) := by rw [hstart]
          _ = A * H - B * H := by rw [hend]
          _ = (A - B) * H := by ring
      have hden : (1 - Z) * Complex.I = 2 * H * s := by
        dsimp [Z, H, s]
        exact wdN t
      have hratio : H * (1 - Z)⁻¹ = (Complex.I / 2) * s⁻¹ :=
        wfC hden
          (wdO t ht)
          (Complex.ofReal_ne_zero.mpr
            (wch t ht))
      dsimp [A, B, H, Z, s] at hnum hratio ⊢
      calc
        phase (((m0 : ℝ) + 1) * t) *
            ((1 - phase ((N : ℝ) * t)) / (1 - phase t)) =
            (phase (((m0 : ℝ) + 1) * t) *
              (1 - phase ((N : ℝ) * t))) * (1 - phase t)⁻¹ := by
                rw [div_eq_mul_inv]
                ring
        _ = ((phase (((m0 : ℝ) + 1 / 2) * t) -
              phase ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t)) *
              phase (t / 2)) * (1 - phase t)⁻¹ := by rw [hnum]
        _ = (Complex.I / 2) *
              (phase (((m0 : ℝ) + 1 / 2) * t) -
                phase ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t)) *
              (Real.sin (Real.pi * t) : ℂ)⁻¹ := by
                rw [show ((phase (((m0 : ℝ) + 1 / 2) * t) -
                    phase ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t)) *
                    phase (t / 2)) * (1 - phase t)⁻¹ =
                  (phase (((m0 : ℝ) + 1 / 2) * t) -
                    phase ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t)) *
                    (phase (t / 2) * (1 - phase t)⁻¹) by ring]
                rw [hratio]
                ring
        _ = _ := by
          simp only [phase]
          push_cast
          ring
end wa.wb.AdditiveLargeSieve
end
end

-- ConsecutiveInterval
section
open scoped BigOperators ComplexConjugate
open Metric
namespace wa.wb
noncomputable section
open AdditiveLargeSieve
noncomputable def wf (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
def lift (x : UnitAddCircle) : ℝ :=
  AddCircle.equivIco 1 (0 : ℝ) x
private lemma wdo (x : UnitAddCircle) : (lift x : UnitAddCircle) = x := by
  exact AddCircle.coe_equivIco
private lemma whQ (x : ℝ) : ‖wf x‖ = 1 := by
  rw [wf]
  exact Complex.norm_exp_ofReal_mul_I _
private lemma wdn (x : ℝ) (n : ℕ) :
    wS (n • (x : UnitAddCircle)) = wf ((n : ℝ) * x) := by
  unfold wS wf
  change Circle.coeHom (AddCircle.toCircle (n • (x : UnitAddCircle))) = _
  rw [AddCircle.toCircle_nsmul, map_pow, AddCircle.toCircle_apply_mk]
  rw [show Circle.coeHom (Circle.exp (2 * Real.pi / 1 * x)) =
      Complex.exp ((2 * Real.pi / 1 * x : ℝ) * Complex.I) by rfl]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring_nf
private lemma weX (x : UnitAddCircle) (n : ℕ) :
    wS (n • x) = wf ((n : ℝ) * lift x) := by
  calc
    wS (n • x) =
        wS (n • (lift x : UnitAddCircle)) := by
      rw [wdo]
    _ = wf ((n : ℝ) * lift x) := wdn (lift x) n
private lemma wcY (a x y : ℝ) :
    wf (a * (x - y)) = wf (a * x) * star (wf (a * y)) := by
  unfold wf
  simp only [Complex.star_def]
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  push_cast
  simp [Complex.conj_ofReal, Complex.conj_I]
  rw [show (starRingEnd ℂ) (2 : ℂ) = 2 by
    rw [map_ofNat]]
  ring_nf
private lemma wjq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ℕ) (y : ι → ℝ) (v : ι → ℂ) :
    (((∑ n ∈ S, ‖∑ r, wf ((n : ℝ) * y r) * v r‖ ^ 2 : ℝ) : ℂ)) =
      ∑ r, ∑ s,
        v r * star (v s) *
          ∑ n ∈ S, wf ((n : ℝ) * (y r - y s)) := by
  calc
    (((∑ n ∈ S, ‖∑ r, wf ((n : ℝ) * y r) * v r‖ ^ 2 : ℝ) : ℂ)) =
        ∑ n ∈ S,
          (∑ r, wf ((n : ℝ) * y r) * v r) *
            star (∑ s, wf ((n : ℝ) * y s) * v s) := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      rw [Complex.star_def]
      ring
    _ = ∑ n ∈ S, ∑ r, ∑ s,
          (wf ((n : ℝ) * y r) * v r) *
            star (wf ((n : ℝ) * y s) * v s) := by
      simp only [Complex.star_def, map_sum, star_mul]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      simp only [map_mul]
      ring
    _ = ∑ r, ∑ s,
          v r * star (v s) *
            ∑ n ∈ S, wf ((n : ℝ) * (y r - y s)) := by
      simp only [Complex.star_def]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      simp only [map_mul]
      have hphase := wcY (n : ℝ) (y r) (y s)
      simp only [Complex.star_def] at hphase
      calc
        wf ((n : ℝ) * y r) * v r *
            ((starRingEnd ℂ) (wf ((n : ℝ) * y s)) *
              (starRingEnd ℂ) (v s)) =
            (wf ((n : ℝ) * y r) *
              (starRingEnd ℂ) (wf ((n : ℝ) * y s))) *
              (v r * (starRingEnd ℂ) (v s)) := by ring
        _ = wf ((n : ℝ) * (y r - y s)) *
              (v r * (starRingEnd ℂ) (v s)) := by rw [← hphase]
        _ = v r * (starRingEnd ℂ) (v s) *
              wf ((n : ℝ) * (y r - y s)) := by ring
private lemma wjn (S : Finset ℕ) (y : ℝ) :
    ∑ n ∈ S, wf ((n : ℝ) * (y - y)) = (S.card : ℂ) := by
  simp [wf]
private lemma wjp
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ℕ) (y : ι → ℝ) (v : ι → ℂ) :
    (((∑ n ∈ S, ‖∑ r, wf ((n : ℝ) * y r) * v r‖ ^ 2 : ℝ) : ℂ)) =
      ((S.card : ℝ) * ∑ r, ‖v r‖ ^ 2 : ℝ) +
        ∑ r, ∑ s ∈ Finset.univ.erase r,
          v r * star (v s) *
            ∑ n ∈ S, wf ((n : ℝ) * (y r - y s)) := by
  rw [wjq S y v]
  calc
    (∑ r, ∑ s,
        v r * star (v s) *
          ∑ n ∈ S, wf ((n : ℝ) * (y r - y s))) =
        ∑ r, (v r * star (v r) *
            ∑ n ∈ S, wf ((n : ℝ) * (y r - y r)) +
          ∑ s ∈ Finset.univ.erase r,
            v r * star (v s) *
              ∑ n ∈ S, wf ((n : ℝ) * (y r - y s))) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [add_comm]
      exact (Finset.sum_erase_add Finset.univ
        (fun s => v r * star (v s) *
          ∑ n ∈ S, wf ((n : ℝ) * (y r - y s)))
        (Finset.mem_univ r)).symm
    _ = ∑ r, (((S.card : ℝ) * ‖v r‖ ^ 2 : ℝ) : ℂ) +
          ∑ r, ∑ s ∈ Finset.univ.erase r,
            v r * star (v s) *
              ∑ n ∈ S, wf ((n : ℝ) * (y r - y s)) := by
      rw [Finset.sum_add_distrib]
      apply congrArg (fun z : ℂ => z + _)
      apply Finset.sum_congr rfl
      intro r _
      rw [wjn]
      simp only [Complex.star_def, RCLike.mul_conj]
      push_cast
      exact mul_comm _ _
    _ = (((S.card : ℝ) * ∑ r, ‖v r‖ ^ 2 : ℝ) : ℂ) +
          ∑ r, ∑ s ∈ Finset.univ.erase r,
            v r * star (v s) *
              ∑ n ∈ S, wf ((n : ℝ) * (y r - y s)) := by
      congr 1
      push_cast
      rw [Finset.mul_sum]
private lemma wjm
    (t : ℝ) (ht : (t : UnitAddCircle) ≠ 0) (m0 N : ℕ) :
    (∑ n ∈ Finset.Ioc m0 (m0 + N), wf ((n : ℝ) * t)) =
      Complex.I / 2 *
        (wf (((m0 : ℝ) + 1 / 2) * t) -
          wf ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t)) *
        (((Real.sin (Real.pi * t))⁻¹ : ℝ) : ℂ) := by
  calc
    (∑ n ∈ Finset.Ioc m0 (m0 + N), wf ((n : ℝ) * t)) =
        ∑ n ∈ Finset.Ioc m0 (m0 + N),
          wS (n • (t : UnitAddCircle)) := by
      apply Finset.sum_congr rfl
      intro n _
      exact (wdn t n).symm
    _ = Complex.I / 2 *
        (Complex.exp (2 * Real.pi * Complex.I *
          (((m0 : ℝ) + 1 / 2) * t)) -
         Complex.exp (2 * Real.pi * Complex.I *
          ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t))) *
        (((Real.sin (Real.pi * t))⁻¹ : ℝ) : ℂ) :=
      wjM t ht m0 N
    _ = _ := by
      simp only [wf]
      congr 3 <;> push_cast <;> ring_nf
private lemma whw
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) (v : ι → ℂ)
    (hneq : ∀ r s, r ≠ s →
      ((y r - y s : ℝ) : UnitAddCircle) ≠ 0)
    (m0 N : ℕ) :
    (∑ r, ∑ s ∈ Finset.univ.erase r,
      v r * star (v s) *
        ∑ n ∈ Finset.Ioc m0 (m0 + N),
          wf ((n : ℝ) * (y r - y s))) =
      Complex.I / 2 *
        (wba y
            (fun r => v r * wf (((m0 : ℝ) + 1 / 2) * y r)) -
          wba y
            (fun r => v r *
              wf ((((m0 + N : ℕ) : ℝ) + 1 / 2) * y r))) := by
  rw [wba, wba]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hrs : r ≠ s := Ne.symm (Finset.ne_of_mem_erase hs)
  rw [wjm (y r - y s) (hneq r s hrs)]
  rw [wcY, wcY]
  simp only [star_mul']
  ring
private lemma wdQ
    {ι : Type*} [Fintype ι]
    (a : ℝ) (y : ι → ℝ) (v : ι → ℂ) :
    (∑ r, ‖v r * wf (a * y r)‖ ^ 2) = ∑ r, ‖v r‖ ^ 2 := by
  apply Finset.sum_congr rfl
  intro r _
  rw [Complex.norm_mul, whQ, mul_one]
private lemma wgV
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (y r : UnitAddCircle) (y s : UnitAddCircle))
    (v : ι → ℂ) (m0 N : ℕ) :
    ‖∑ r, ∑ s ∈ Finset.univ.erase r,
      v r * star (v s) *
        ∑ n ∈ Finset.Ioc m0 (m0 + N),
          wf ((n : ℝ) * (y r - y s))‖ ≤
      δ⁻¹ * ∑ r, ‖v r‖ ^ 2 := by
  have hneq : ∀ r s, r ≠ s →
      ((y r - y s : ℝ) : UnitAddCircle) ≠ 0 := by
    intro r s hrs
    change (y r : UnitAddCircle) - (y s : UnitAddCircle) ≠ 0
    exact sub_ne_zero.mpr (dist_pos.mp (hδ.trans_le (hsep r s hrs)))
  rw [whw y v hneq m0 N]
  let u₀ : ι → ℂ :=
    fun r => v r * wf (((m0 : ℝ) + 1 / 2) * y r)
  let u₁ : ι → ℂ :=
    fun r => v r * wf ((((m0 + N : ℕ) : ℝ) + 1 / 2) * y r)
  have h₀ := wdE y hδ hsep u₀
  have h₁ := wdE y hδ hsep u₁
  have he₀ : (∑ r, ‖u₀ r‖ ^ 2) = ∑ r, ‖v r‖ ^ 2 := by
    exact wdQ _ y v
  have he₁ : (∑ r, ‖u₁ r‖ ^ 2) = ∑ r, ‖v r‖ ^ 2 := by
    exact wdQ _ y v
  calc
    ‖Complex.I / 2 *
        (wba y u₀ - wba y u₁)‖ =
        (1 / 2 : ℝ) *
          ‖wba y u₀ - wba y u₁‖ := by
      rw [Complex.norm_mul, norm_div, Complex.norm_I]
      norm_num
    _ ≤ (1 / 2 : ℝ) *
        (‖wba y u₀‖ +
          ‖wba y u₁‖) := by
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) *
        (δ⁻¹ * ∑ r, ‖v r‖ ^ 2 + δ⁻¹ * ∑ r, ‖v r‖ ^ 2) := by
      gcongr
      · simpa only [he₀] using h₀
      · simpa only [he₁] using h₁
    _ = δ⁻¹ * ∑ r, ‖v r‖ ^ 2 := by ring
private lemma wjo
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (y r : UnitAddCircle) (y s : UnitAddCircle))
    (m0 N : ℕ) (v : ι → ℂ) :
    (∑ n ∈ Finset.Ioc m0 (m0 + N),
      ‖∑ r, wf ((n : ℝ) * y r) * v r‖ ^ 2) ≤
      ((N : ℝ) + δ⁻¹) * ∑ r, ‖v r‖ ^ 2 := by
  let S : Finset ℕ := Finset.Ioc m0 (m0 + N)
  let E : ℝ := ∑ r, ‖v r‖ ^ 2
  let O : ℂ := ∑ r, ∑ s ∈ Finset.univ.erase r,
    v r * star (v s) *
      ∑ n ∈ S, wf ((n : ℝ) * (y r - y s))
  have hexpand :
      (((∑ n ∈ S, ‖∑ r, wf ((n : ℝ) * y r) * v r‖ ^ 2 : ℝ) : ℂ)) =
        ((S.card : ℝ) * E : ℝ) + O := by
    exact wjp S y v
  have hre := congrArg Complex.re hexpand
  have hre' :
      (∑ n ∈ S, ‖∑ r, wf ((n : ℝ) * y r) * v r‖ ^ 2) =
        (S.card : ℝ) * E + O.re := by
    simpa only [Complex.add_re, Complex.ofReal_re] using hre
  have hcard : (S.card : ℝ) = N := by
    dsimp only [S]
    rw [Nat.card_Ioc]
    norm_num
  have hO : ‖O‖ ≤ δ⁻¹ * E := by
    exact wgV y hδ hsep v m0 N
  calc
    (∑ n ∈ Finset.Ioc m0 (m0 + N),
        ‖∑ r, wf ((n : ℝ) * y r) * v r‖ ^ 2) =
        (N : ℝ) * E + O.re := by rw [hre', hcard]
    _ ≤ (N : ℝ) * E + ‖O‖ :=
      add_le_add_right (Complex.re_le_norm O) _
    _ ≤ (N : ℝ) * E + δ⁻¹ * E :=
      add_le_add_right hO _
    _ = ((N : ℝ) + δ⁻¹) * ∑ r, ‖v r‖ ^ 2 := by
      dsimp only [E]
      ring
theorem wjf
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → UnitAddCircle) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s → δ ≤ dist (x r) (x s))
    (m0 N : ℕ) (c : ℕ → ℂ) :
    (∑ r, ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
      c n * wS (n • x r)‖ ^ 2) ≤
      ((N : ℝ) + δ⁻¹) *
        ∑ n ∈ Finset.Ioc m0 (m0 + N), ‖c n‖ ^ 2 := by
  classical
  let S : Finset ℕ := Finset.Ioc m0 (m0 + N)
  let y : ι → ℝ := fun r => lift (x r)
  let C : ι → {n : ℕ // n ∈ S} → ℂ :=
    fun r n => wS (n.1 • x r)
  let w : {n : ℕ // n ∈ S} → ℂ := fun n => c n.1
  have hsep' : ∀ r s, r ≠ s →
      δ ≤ dist (y r : UnitAddCircle) (y s : UnitAddCircle) := by
    intro r s hrs
    simpa only [y, wdo] using hsep r s hrs
  have hA : 0 ≤ (N : ℝ) + δ⁻¹ :=
    add_nonneg (Nat.cast_nonneg N) (inv_nonneg.mpr hδ.le)
  have hdual : ∀ v : ι → ℂ,
      (∑ n : {n : ℕ // n ∈ S}, ‖∑ r, C r n * v r‖ ^ 2) ≤
        ((N : ℝ) + δ⁻¹) * ∑ r, ‖v r‖ ^ 2 := by
    intro v
    dsimp only [C]
    rw [Finset.sum_coe_sort S
      (fun n : ℕ => ‖∑ r, wS (n • x r) * v r‖ ^ 2)]
    simpa only [S, y, weX] using
      wjo y hδ hsep' m0 N v
  have htranspose := wfz C hA hdual w
  dsimp only [C, w] at htranspose
  have hinner (r : ι) :
      (∑ n : {n : ℕ // n ∈ S},
        wS (n.1 • x r) * c n.1) =
        ∑ n ∈ S, wS (n • x r) * c n :=
    Finset.sum_coe_sort S
      (fun n : ℕ => wS (n • x r) * c n)
  simp_rw [hinner] at htranspose
  rw [Finset.sum_coe_sort S (fun n : ℕ => ‖c n‖ ^ 2)] at htranspose
  simpa only [S, mul_comm] using htranspose
end
end wa.wb
end

-- ReducedFractionLargeSieve
section
open scoped BigOperators
noncomputable section
namespace wa.wb
theorem wje
    (Q m0 N : ℕ) (c : ℕ → ℂ) :
    (∑ z : wbE Q,
      ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
        c n * ZMod.stdAddChar
          ((z.2 : ZMod z.1.1) * (n : ZMod z.1.1))‖ ^ 2) ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ n ∈ Finset.Ioc m0 (m0 + N), ‖c n‖ ^ 2 := by
  classical
  by_cases hQ : Q = 0
  · subst Q
    simp [wbE, wbD]
    positivity
  · have hQpos : (0 : ℝ) < Q := by
      exact_mod_cast Nat.pos_of_ne_zero hQ
    have hdelta : (0 : ℝ) < 1 / (Q : ℝ) ^ 2 :=
      div_pos zero_lt_one (sq_pos_of_pos hQpos)
    have hlarge := wjf
      (x := wq)
      (δ := (1 : ℝ) / (Q : ℝ) ^ 2) hdelta
      (fun r s hrs => why hrs)
      m0 N c
    simp_rw [wku] at hlarge
    simpa only [inv_div, div_one] using hlarge
end wa.wb
end
end

-- MultiplicativeCharacterParseval
section
namespace wa.wb
open scoped BigOperators
noncomputable section
noncomputable def wbh
    {q : ℕ} [NeZero q] (b : (ZMod q)ˣ → ℂ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ a : (ZMod q)ˣ, χ⁻¹ (a : ZMod q) * b a
private theorem wiH
    {q : ℕ} (χ : DirichletCharacter ℂ q) (a : (ZMod q)ˣ) :
    star (χ⁻¹ (a : ZMod q)) = χ (a : ZMod q) := by
  rw [MulChar.star_apply']
  simp
private theorem wfq
    {q : ℕ} (χ : DirichletCharacter ℂ q) (a : (ZMod q)ˣ) :
    χ ((a : ZMod q)⁻¹) = (χ (a : ZMod q))⁻¹ := by
  rw [show ((a : ZMod q)⁻¹) = (a⁻¹ : (ZMod q)ˣ) by
    exact ZMod.inv_coe_unit a]
  rw [← MulChar.coe_toUnitHom χ, ← MulChar.coe_toUnitHom χ]
  simp
private theorem wjJ
    {q : ℕ} [NeZero q] (a c : (ZMod q)ˣ) :
    (∑ χ : DirichletCharacter ℂ q,
      star (χ⁻¹ (a : ZMod q)) * χ⁻¹ (c : ZMod q)) =
      if a = c then (q.totient : ℂ) else 0 := by
  simp_rw [wiH]
  simp_rw [MulChar.inv_apply_eq_inv']
  calc
    (∑ χ : DirichletCharacter ℂ q,
        χ (a : ZMod q) * (χ (c : ZMod q))⁻¹) =
        ∑ χ : DirichletCharacter ℂ q,
          χ ((c : ZMod q)⁻¹) * χ (a : ZMod q) := by
      apply Finset.sum_congr rfl
      intro χ _hχ
      rw [wfq]
      ring
    _ = if (c : ZMod q) = (a : ZMod q) then (q.totient : ℂ) else 0 :=
      DirichletCharacter.sum_char_inv_mul_char_eq ℂ c.isUnit (a : ZMod q)
    _ = if a = c then (q.totient : ℂ) else 0 := by
      congr 1
      exact propext (by
        simpa [eq_comm] using (Units.val_inj : (a : ZMod q) = c ↔ a = c))
private theorem wiG
    {q : ℕ} [NeZero q] (b : (ZMod q)ˣ → ℂ)
    (χ : DirichletCharacter ℂ q) :
    star (wbh b χ) =
      ∑ a : (ZMod q)ˣ, star (b a) * star (χ⁻¹ (a : ZMod q)) := by
  unfold wbh
  calc
    star (∑ a : (ZMod q)ˣ, χ⁻¹ (a : ZMod q) * b a) =
        ∑ a : (ZMod q)ˣ, star (χ⁻¹ (a : ZMod q) * b a) := by
      exact map_sum (starRingEnd ℂ) _ Finset.univ
    _ = ∑ a : (ZMod q)ˣ,
        star (b a) * star (χ⁻¹ (a : ZMod q)) := by
      apply Finset.sum_congr rfl
      intro a _ha
      rw [star_mul]
theorem wjb
    {q : ℕ} [NeZero q] (b : (ZMod q)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q,
      ‖wbh b χ‖ ^ 2) =
      (q.totient : ℝ) * ∑ a : (ZMod q)ˣ, ‖b a‖ ^ 2 := by
  have hcomplex :
      (∑ χ : DirichletCharacter ℂ q,
        star (wbh b χ) *
          wbh b χ) =
        (q.totient : ℂ) * ∑ a : (ZMod q)ˣ, star (b a) * b a := by
    simp_rw [wiG]
    unfold wbh
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    calc
      (∑ χ : DirichletCharacter ℂ q,
          ∑ a : (ZMod q)ˣ,
            ∑ c : (ZMod q)ˣ,
              (star (b a) * star (χ⁻¹ (a : ZMod q))) *
                (χ⁻¹ (c : ZMod q) * b c)) =
          ∑ a : (ZMod q)ˣ,
            ∑ c : (ZMod q)ˣ,
              ∑ χ : DirichletCharacter ℂ q,
                (star (b a) * star (χ⁻¹ (a : ZMod q))) *
                  (χ⁻¹ (c : ZMod q) * b c) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _ha
        rw [Finset.sum_comm]
      _ = ∑ a : (ZMod q)ˣ,
          ∑ c : (ZMod q)ˣ,
            (star (b a) * b c) *
              ∑ χ : DirichletCharacter ℂ q,
                star (χ⁻¹ (a : ZMod q)) * χ⁻¹ (c : ZMod q) := by
        apply Finset.sum_congr rfl
        intro a _ha
        apply Finset.sum_congr rfl
        intro c _hc
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro χ _hχ
        ring
      _ = ∑ a : (ZMod q)ˣ,
          ∑ c : (ZMod q)ˣ,
            (star (b a) * b c) *
              (if a = c then (q.totient : ℂ) else 0) := by
        simp_rw [wjJ]
      _ = ∑ a : (ZMod q)ˣ,
          (q.totient : ℂ) * (star (b a) * b a) := by
        apply Finset.sum_congr rfl
        intro a _ha
        simp
        ring
  rw [Complex.star_def] at hcomplex
  simp_rw [← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq] at hcomplex
  exact_mod_cast hcomplex
private theorem wjd
    {q : ℕ} [NeZero q] (b : (ZMod q)ˣ → ℂ) :
    (∑ ψ : wc q,
      ‖wbh b ψ.1‖ ^ 2) ≤
      ∑ χ : DirichletCharacter ℂ q,
        ‖wbh b χ‖ ^ 2 := by
  classical
  rw [← Finset.sum_subtype
    (Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive))
    (by simp) (fun χ ↦ ‖wbh b χ‖ ^ 2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) (by intros; positivity)
theorem wjc
    {q : ℕ} [NeZero q] (b : (ZMod q)ˣ → ℂ) :
    (∑ ψ : wc q,
      ‖wbh b ψ.1‖ ^ 2) ≤
      (q.totient : ℝ) * ∑ a : (ZMod q)ˣ, ‖b a‖ ^ 2 := by
  rw [← wjb]
  exact wjd b
end
end wa.wb
end

-- PrimitiveCharacterAdditiveReduction
section
namespace wa.wb
open scoped BigOperators
noncomputable section
private theorem wjO
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ZMod q) :
    (∑ u : (ZMod q)ˣ,
      χ⁻¹ (u : ZMod q) * ZMod.stdAddChar ((u : ZMod q) * n)) =
      ∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar (a * n) := by
  classical
  let : Fintype (IsUnit.submonoid (ZMod q)) := Fintype.ofFinite _
  calc
    (∑ u : (ZMod q)ˣ,
        χ⁻¹ (u : ZMod q) * ZMod.stdAddChar ((u : ZMod q) * n)) =
        ∑ a : IsUnit.submonoid (ZMod q),
          χ⁻¹ (a : ZMod q) * ZMod.stdAddChar ((a : ZMod q) * n) := by
      apply Fintype.sum_equiv
        (Submonoid.unitsTypeEquivIsUnitSubmonoid (M := ZMod q)).toEquiv
      intro u
      rfl
    _ = ∑ a ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit,
        χ⁻¹ a * ZMod.stdAddChar (a * n) := by
      exact (Finset.sum_subtype
        (p := IsUnit) ((Finset.univ : Finset (ZMod q)).filter IsUnit)
        (by simp) (fun a ↦ χ⁻¹ a * ZMod.stdAddChar (a * n))).symm
    _ = ∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar (a * n) := by
      apply Finset.sum_filter_of_ne
      intro a _ha hterm
      by_contra ha
      simp [MulChar.map_nonunit χ⁻¹ ha] at hterm
theorem wfp
    {q : ℕ} [NeZero q] (s : Finset ℕ) (c : ℕ → ℂ)
    (ψ : wc q) :
    wbh
        (fun u ↦ ∑ n ∈ s,
          c n * ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q))) ψ.1 =
      gaussSum ψ.1⁻¹ ZMod.stdAddChar *
        ∑ n ∈ s, c n * ψ.1 n := by
  unfold wbh
  calc
    (∑ u : (ZMod q)ˣ,
        ψ.1⁻¹ (u : ZMod q) *
          ∑ n ∈ s,
            c n * ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q))) =
        ∑ u : (ZMod q)ˣ,
          ∑ n ∈ s,
            ψ.1⁻¹ (u : ZMod q) *
              (c n * ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q))) := by
      apply Finset.sum_congr rfl
      intro u _hu
      rw [Finset.mul_sum]
    _ = ∑ n ∈ s,
        ∑ u : (ZMod q)ˣ,
          ψ.1⁻¹ (u : ZMod q) *
            (c n * ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q))) := by
      rw [Finset.sum_comm]
    _ = ∑ n ∈ s, c n *
        ∑ u : (ZMod q)ˣ,
          ψ.1⁻¹ (u : ZMod q) *
            ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q)) := by
      apply Finset.sum_congr rfl
      intro n _hn
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _hu
      ring
    _ = ∑ n ∈ s, c n *
        (ψ.1 (n : ZMod q) * gaussSum ψ.1⁻¹ ZMod.stdAddChar) := by
      apply Finset.sum_congr rfl
      intro n _hn
      rw [wjO]
      rw [wdU (χ := ψ.1) ψ.2 (n : ZMod q)]
    _ = gaussSum ψ.1⁻¹ ZMod.stdAddChar *
        ∑ n ∈ s, c n * ψ.1 n := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _hn
      ring
theorem wli
    {q : ℕ} [NeZero q] (s : Finset ℕ) (c : ℕ → ℂ) :
    (q : ℝ) / (q.totient : ℝ) *
        ∑ ψ : wc q,
          ‖∑ n ∈ s, c n * ψ.1 n‖ ^ 2 ≤
      ∑ u : (ZMod q)ˣ,
        ‖∑ n ∈ s,
          c n * ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q))‖ ^ 2 := by
  let b : (ZMod q)ˣ → ℂ := fun u ↦
    ∑ n ∈ s, c n * ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q))
  have hphi : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr q.pos_of_neZero
  have htransform (ψ : wc q) :
      ‖wbh b ψ.1‖ ^ 2 =
        (q : ℝ) * ‖∑ n ∈ s, c n * ψ.1 n‖ ^ 2 := by
    have hψinv : ψ.1⁻¹.IsPrimitive := by
      rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv]
      exact ψ.2
    rw [wfp]
    rw [norm_mul, mul_pow,
      wcT ψ.1⁻¹ hψinv]
    rw [Real.sq_sqrt (Nat.cast_nonneg q)]
  have hsum :
      (∑ ψ : wc q,
        ‖wbh b ψ.1‖ ^ 2) =
        (q : ℝ) *
          ∑ ψ : wc q,
            ‖∑ n ∈ s, c n * ψ.1 n‖ ^ 2 := by
    simp_rw [htransform, Finset.mul_sum]
  have hparseval := wjc b
  rw [div_mul_eq_mul_div, div_le_iff₀ hphi]
  calc
    (q : ℝ) *
        ∑ ψ : wc q,
          ‖∑ n ∈ s, c n * ψ.1 n‖ ^ 2 =
        ∑ ψ : wc q,
          ‖wbh b ψ.1‖ ^ 2 := hsum.symm
    _ ≤ (q.totient : ℝ) * ∑ u : (ZMod q)ˣ, ‖b u‖ ^ 2 := hparseval
    _ = (∑ u : (ZMod q)ˣ, ‖b u‖ ^ 2) * (q.totient : ℝ) := by ring
end
end wa.wb
end

-- CharacterLargeSieve
section
open scoped BigOperators
noncomputable section
namespace wa.wb
private theorem wjr
    (Q : ℕ) (f : ℕ → ℝ) :
    (∑ q : wbD Q, f q.1) =
      ∑ q ∈ Finset.Ioc 0 Q, f q := by
  calc
    (∑ q : wbD Q, f q.1) =
        ∑ q ∈ Finset.Icc 1 Q, f q :=
      (Finset.sum_subtype (p := fun q => q ∈ Finset.Icc 1 Q)
        (Finset.Icc 1 Q) (by simp) f).symm
    _ = ∑ q ∈ Finset.Ioc 0 Q, f q := by
      simpa using congrArg (fun s : Finset ℕ => ∑ q ∈ s, f q)
        (Finset.Icc_succ_left_eq_Ioc 0 Q)
private theorem wjN
    (Q : ℕ) (f : wbE Q → ℝ) :
    (∑ q : wbD Q, ∑ u : (ZMod q.1)ˣ, f ⟨q, u⟩) =
      ∑ z : wbE Q, f z := by
  rw [← Finset.sum_sigma]
  apply Finset.sum_congr
  · ext z
    simp
  · intro z _hz
    rfl
theorem wkg
    (Q m0 N : ℕ) (c : ℕ → ℂ) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (Nat.totient q : ℝ) *
        ∑ psi : wc q,
          ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
            c n * psi.1 n‖ ^ 2) ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ n ∈ Finset.Ioc m0 (m0 + N), ‖c n‖ ^ 2 := by
  classical
  have hfixed :
      (∑ q : wbD Q,
        (q.1 : ℝ) / (Nat.totient q.1 : ℝ) *
          ∑ psi : wc q.1,
            ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
              c n * psi.1 n‖ ^ 2) ≤
        ∑ q : wbD Q,
          ∑ u : (ZMod q.1)ˣ,
            ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
              c n * ZMod.stdAddChar
                ((u : ZMod q.1) * (n : ZMod q.1))‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro q _hq
    exact wli
      (q := q.1) (Finset.Ioc m0 (m0 + N)) c
  calc
    (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (Nat.totient q : ℝ) *
          ∑ psi : wc q,
            ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
              c n * psi.1 n‖ ^ 2) =
        ∑ q : wbD Q,
          (q.1 : ℝ) / (Nat.totient q.1 : ℝ) *
            ∑ psi : wc q.1,
              ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
                c n * psi.1 n‖ ^ 2 :=
      (wjr Q fun q =>
        (q : ℝ) / (Nat.totient q : ℝ) *
          ∑ psi : wc q,
            ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
              c n * psi.1 n‖ ^ 2).symm
    _ ≤ ∑ q : wbD Q,
          ∑ u : (ZMod q.1)ˣ,
            ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
              c n * ZMod.stdAddChar
                ((u : ZMod q.1) * (n : ZMod q.1))‖ ^ 2 := hfixed
    _ = ∑ z : wbE Q,
          ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
            c n * ZMod.stdAddChar
              ((z.2 : ZMod z.1.1) * (n : ZMod z.1.1))‖ ^ 2 := by
      exact wjN Q fun z =>
        ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
          c n * ZMod.stdAddChar
            ((z.2 : ZMod z.1.1) * (n : ZMod z.1.1))‖ ^ 2
    _ ≤ ((N : ℝ) + (Q : ℝ) ^ 2) *
          ∑ n ∈ Finset.Ioc m0 (m0 + N), ‖c n‖ ^ 2 :=
      wje Q m0 N c
private theorem wkj
    (s t : Finset ℕ) (hst : s ⊆ t) (c f : ℕ → ℂ) :
    (∑ n ∈ t, (if n ∈ s then c n else 0) * f n) =
      ∑ n ∈ s, c n * f n := by
  calc
    (∑ n ∈ t, (if n ∈ s then c n else 0) * f n) =
        ∑ n ∈ s, (if n ∈ s then c n else 0) * f n := by
      symm
      apply Finset.sum_subset hst
      intro n _hnt hns
      simp [hns]
    _ = ∑ n ∈ s, c n * f n := by
      apply Finset.sum_congr rfl
      intro n hns
      simp [hns]
private theorem wjj
    (s t : Finset ℕ) (hst : s ⊆ t) (c : ℕ → ℂ) :
    (∑ n ∈ t, ‖if n ∈ s then c n else 0‖ ^ 2) =
      ∑ n ∈ s, ‖c n‖ ^ 2 := by
  calc
    (∑ n ∈ t, ‖if n ∈ s then c n else 0‖ ^ 2) =
        ∑ n ∈ s, ‖if n ∈ s then c n else 0‖ ^ 2 := by
      symm
      apply Finset.sum_subset hst
      intro n _hnt hns
      simp [hns]
    _ = ∑ n ∈ s, ‖c n‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro n hns
      simp [hns]
theorem wek
    (Q m0 N : ℕ) (s : Finset ℕ)
    (hs : s ⊆ Finset.Ioc m0 (m0 + N)) (c : ℕ → ℂ) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (Nat.totient q : ℝ) *
        ∑ psi : wc q,
          ‖∑ n ∈ s, c n * psi.1 n‖ ^ 2) ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ s, ‖c n‖ ^ 2 := by
  classical
  let d : ℕ → ℂ := fun n => if n ∈ s then c n else 0
  have htwist (q : ℕ) (psi : wc q) :
      (∑ n ∈ Finset.Ioc m0 (m0 + N), d n * psi.1 n) =
        ∑ n ∈ s, c n * psi.1 n := by
    simpa only [d] using wkj s
      (Finset.Ioc m0 (m0 + N)) hs c (fun n => psi.1 n)
  have henergy :
      (∑ n ∈ Finset.Ioc m0 (m0 + N), ‖d n‖ ^ 2) =
        ∑ n ∈ s, ‖c n‖ ^ 2 := by
    simpa only [d] using wjj s
      (Finset.Ioc m0 (m0 + N)) hs c
  have hlarge := wkg Q m0 N d
  simp_rw [htwist] at hlarge
  rw [henergy] at hlarge
  exact hlarge
end wa.wb
end
end

-- AdditiveLargeSieve
section

end

-- BilinearLargeSieve
section
namespace wa.wb
open scoped BigOperators
noncomputable section
private theorem wkf
    (Q : ℕ)
    (A B : (q : ℕ) → wc q → ℂ) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ psi : wc q, ‖A q psi * B q psi‖) ≤
      Real.sqrt
          (∑ q ∈ Finset.Ioc 0 Q,
            (q : ℝ) / (q.totient : ℝ) *
              ∑ psi : wc q, ‖A q psi‖ ^ 2) *
        Real.sqrt
          (∑ q ∈ Finset.Ioc 0 Q,
            (q : ℝ) / (q.totient : ℝ) *
              ∑ psi : wc q, ‖B q psi‖ ^ 2) := by
  classical
  let indices : Finset (Σ q : ℕ, wc q) :=
    (Finset.Ioc 0 Q).sigma fun q => (Finset.univ : Finset (wc q))
  let weight : ℕ → ℝ := fun q => (q : ℝ) / (q.totient : ℝ)
  let f : (Σ q : ℕ, wc q) → ℝ := fun z =>
    Real.sqrt (weight z.1) * ‖A z.1 z.2‖
  let g : (Σ q : ℕ, wc q) → ℝ := fun z =>
    Real.sqrt (weight z.1) * ‖B z.1 z.2‖
  have hweight (q : ℕ) (hq : q ∈ Finset.Ioc 0 Q) : 0 ≤ weight q := by
    have hqpos : 0 < q := (Finset.mem_Ioc.mp hq).1
    have hphi : 0 < (q.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hqpos
    exact div_nonneg (Nat.cast_nonneg q) hphi.le
  have hleft :
      (∑ z ∈ indices, f z ^ 2) =
        ∑ q ∈ Finset.Ioc 0 Q,
          weight q * ∑ psi : wc q, ‖A q psi‖ ^ 2 := by
    rw [show (∑ z ∈ indices, f z ^ 2) =
        ∑ q ∈ Finset.Ioc 0 Q,
          ∑ psi : wc q, f ⟨q, psi⟩ ^ 2 by
      simpa only [indices] using
        Finset.sum_sigma (Finset.Ioc 0 Q)
          (fun q => (Finset.univ : Finset (wc q)))
          (fun z => f z ^ 2)]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro psi _hpsi
    simp only [f, mul_pow, Real.sq_sqrt (hweight q hq)]
  have hright :
      (∑ z ∈ indices, g z ^ 2) =
        ∑ q ∈ Finset.Ioc 0 Q,
          weight q * ∑ psi : wc q, ‖B q psi‖ ^ 2 := by
    rw [show (∑ z ∈ indices, g z ^ 2) =
        ∑ q ∈ Finset.Ioc 0 Q,
          ∑ psi : wc q, g ⟨q, psi⟩ ^ 2 by
      simpa only [indices] using
        Finset.sum_sigma (Finset.Ioc 0 Q)
          (fun q => (Finset.univ : Finset (wc q)))
          (fun z => g z ^ 2)]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro psi _hpsi
    simp only [g, mul_pow, Real.sq_sqrt (hweight q hq)]
  calc
    (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ psi : wc q, ‖A q psi * B q psi‖) =
        ∑ z ∈ indices, f z * g z := by
      rw [show (∑ z ∈ indices, f z * g z) =
          ∑ q ∈ Finset.Ioc 0 Q,
            ∑ psi : wc q, f ⟨q, psi⟩ * g ⟨q, psi⟩ by
        simpa only [indices] using
          Finset.sum_sigma (Finset.Ioc 0 Q)
            (fun q => (Finset.univ : Finset (wc q)))
            (fun z => f z * g z)]
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro psi _hpsi
      rw [norm_mul]
      simp only [f, g]
      change weight q * (‖A q psi‖ * ‖B q psi‖) =
        (Real.sqrt (weight q) * ‖A q psi‖) *
          (Real.sqrt (weight q) * ‖B q psi‖)
      calc
        weight q * (‖A q psi‖ * ‖B q psi‖) =
            Real.sqrt (weight q) ^ 2 * (‖A q psi‖ * ‖B q psi‖) := by
          rw [Real.sq_sqrt (hweight q hq)]
        _ = (Real.sqrt (weight q) * ‖A q psi‖) *
            (Real.sqrt (weight q) * ‖B q psi‖) := by ring
    _ ≤ Real.sqrt (∑ z ∈ indices, f z ^ 2) *
        Real.sqrt (∑ z ∈ indices, g z ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt indices f g
    _ = Real.sqrt
          (∑ q ∈ Finset.Ioc 0 Q,
            (q : ℝ) / (q.totient : ℝ) *
              ∑ psi : wc q, ‖A q psi‖ ^ 2) *
        Real.sqrt
          (∑ q ∈ Finset.Ioc 0 Q,
            (q : ℝ) / (q.totient : ℝ) *
              ∑ psi : wc q, ‖B q psi‖ ^ 2) := by
      rw [hleft, hright]
private theorem weK
    (q : ℕ) (psi : wc q)
    (sm sn : Finset ℕ) (a b : ℕ → ℂ) :
    (∑ m ∈ sm, ∑ n ∈ sn, a m * b n * psi.1 (m * n)) =
      (∑ m ∈ sm, a m * psi.1 m) * (∑ n ∈ sn, b n * psi.1 n) := by
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro m _hm
  apply Finset.sum_congr rfl
  intro n _hn
  rw [map_mul]
  ring
theorem wke
    (Q m0 M n0 N : ℕ) (sm sn : Finset ℕ)
    (hm : sm ⊆ Finset.Ioc m0 (m0 + M))
    (hn : sn ⊆ Finset.Ioc n0 (n0 + N))
    (a b : ℕ → ℂ) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ psi : wc q,
          ‖∑ m ∈ sm, ∑ n ∈ sn,
            a m * b n * psi.1 (m * n)‖) ≤
      Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
        Real.sqrt ((N : ℝ) + (Q : ℝ) ^ 2) *
        Real.sqrt (∑ m ∈ sm, ‖a m‖ ^ 2) *
        Real.sqrt (∑ n ∈ sn, ‖b n‖ ^ 2) := by
  let A : (q : ℕ) → wc q → ℂ := fun q psi =>
    ∑ m ∈ sm, a m * psi.1 m
  let B : (q : ℕ) → wc q → ℂ := fun q psi =>
    ∑ n ∈ sn, b n * psi.1 n
  have hcauchy := wkf Q A B
  have hA := wek
    Q m0 M sm hm a
  have hB := wek
    Q n0 N sn hn b
  calc
    (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ psi : wc q,
            ‖∑ m ∈ sm, ∑ n ∈ sn,
              a m * b n * psi.1 (m * n)‖) =
        ∑ q ∈ Finset.Ioc 0 Q,
          (q : ℝ) / (q.totient : ℝ) *
            ∑ psi : wc q, ‖A q psi * B q psi‖ := by
      apply Finset.sum_congr rfl
      intro q _hq
      congr 1
      apply Finset.sum_congr rfl
      intro psi _hpsi
      rw [weK]
    _ ≤ Real.sqrt
          (∑ q ∈ Finset.Ioc 0 Q,
            (q : ℝ) / (q.totient : ℝ) *
              ∑ psi : wc q, ‖A q psi‖ ^ 2) *
        Real.sqrt
          (∑ q ∈ Finset.Ioc 0 Q,
            (q : ℝ) / (q.totient : ℝ) *
              ∑ psi : wc q, ‖B q psi‖ ^ 2) := hcauchy
    _ ≤ Real.sqrt
          (((M : ℝ) + (Q : ℝ) ^ 2) * ∑ m ∈ sm, ‖a m‖ ^ 2) *
        Real.sqrt
          (((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ sn, ‖b n‖ ^ 2) := by
      exact mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
        Real.sqrt ((N : ℝ) + (Q : ℝ) ^ 2) *
        Real.sqrt (∑ m ∈ sm, ‖a m‖ ^ 2) *
        Real.sqrt (∑ n ∈ sn, ‖b n‖ ^ 2) := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ (M : ℝ) + (Q : ℝ) ^ 2),
        Real.sqrt_mul (by positivity : 0 ≤ (N : ℝ) + (Q : ℝ) ^ 2)]
      ring
end
end wa.wb
end

-- DirichletSineRemainder
section
open MeasureTheory Set
open scoped Interval
namespace wa.wb
noncomputable section
def wbb (u t : ℝ) : ℝ :=
  Real.exp (-u * t) * Real.sin u
def wbo (X t : ℝ) : ℝ :=
  Real.exp (-X * t) * (Real.cos X + t * Real.sin X) / (1 + t ^ 2)
private lemma wet (X t : ℝ) :
    |Real.cos X + t * Real.sin X| ≤ Real.sqrt (1 + t ^ 2) := by
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (t * Real.cos X - Real.sin X), Real.cos_sq_add_sin_sq X]
private lemma wdH (X t : ℝ) :
    ‖wbo X t‖ ≤ Real.exp (-X * t) := by
  have hden : 0 < 1 + t ^ 2 := by positivity
  have hsqrt : Real.sqrt (1 + t ^ 2) ≤ 1 + t ^ 2 := by
    rw [Real.sqrt_le_left hden.le]
    nlinarith [sq_nonneg t]
  rw [wbo, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_pos hden]
  calc
    Real.exp (-X * t) * |Real.cos X + t * Real.sin X| / (1 + t ^ 2)
        ≤ Real.exp (-X * t) * Real.sqrt (1 + t ^ 2) / (1 + t ^ 2) := by
          gcongr
          exact wet X t
    _ ≤ Real.exp (-X * t) * (1 + t ^ 2) / (1 + t ^ 2) := by gcongr
    _ = Real.exp (-X * t) := by field_simp
private lemma wdw {X : ℝ} (hX : 0 < X) :
    IntegrableOn (wbo X) (Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (a := -X) (by linarith) 0).mono' ?_ ?_
  · unfold wbo
    exact ((by fun_prop : Continuous fun t : ℝ ↦
        Real.exp (-X * t) * (Real.cos X + t * Real.sin X)).div
      (by fun_prop : Continuous fun t : ℝ ↦ 1 + t ^ 2)
      (fun t ↦ by positivity)).aestronglyMeasurable
  filter_upwards with t
  exact wdH X t
private lemma wfJ {u : ℝ} (hu : 0 < u) :
    ∫ t in Ioi 0, wbb u t = Real.sinc u := by
  unfold wbb
  rw [integral_mul_const, integral_exp_mul_Ioi (a := -u) (by linarith)]
  rw [Real.sinc_of_ne_zero hu.ne']
  simp
  field_simp
private lemma wfK {u : ℝ} (hu : 0 < u) :
    ∫ t in Ioi 0, ‖wbb u t‖ ≤ 1 := by
  calc
    ∫ t in Ioi 0, ‖wbb u t‖ =
        (∫ t in Ioi 0, Real.exp (-u * t)) * |Real.sin u| := by
          unfold wbb
          simp_rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          rw [integral_mul_const]
    _ = |Real.sin u| / u := by
      rw [integral_exp_mul_Ioi (a := -u) (by linarith)]
      simp
      field_simp
    _ ≤ 1 := by
      rw [div_le_one hu]
      simpa [abs_of_pos hu] using (Real.abs_sin_le_abs : |Real.sin u| ≤ |u|)
private lemma wfI (X : ℝ) :
    Integrable (Function.uncurry wbb)
      ((volume.restrict (Ioc 0 X)).prod (volume.restrict (Ioi 0))) := by
  have hmeas : AEStronglyMeasurable (Function.uncurry wbb)
      ((volume.restrict (Ioc 0 X)).prod (volume.restrict (Ioi 0))) := by
    unfold wbb Function.uncurry
    fun_prop
  rw [integrable_prod_iff hmeas]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := hu.1
    simpa [wbb] using
      (integrableOn_exp_mul_Ioi (a := -u) (by linarith) 0).mul_const (Real.sin u)
  · refine (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mono'
      hmeas.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact wfK hu.1
private lemma wfF (t u : ℝ) :
    HasDerivAt
      (fun v : ℝ ↦
        -Real.exp (-v * t) * (Real.cos v + t * Real.sin v) / (1 + t ^ 2))
      (wbb u t) u := by
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  have hexp : HasDerivAt (fun v : ℝ ↦ Real.exp (-v * t))
      (-t * Real.exp (-u * t)) u := by
    simpa only [Pi.neg_apply, id_eq, mul_neg, neg_mul, one_mul, mul_one, mul_comm] using
      ((hasDerivAt_id u).neg.mul_const t).exp
  have htrig : HasDerivAt (fun v : ℝ ↦ Real.cos v + t * Real.sin v)
      (-Real.sin u + t * Real.cos u) u :=
    (Real.hasDerivAt_cos u).add ((Real.hasDerivAt_sin u).const_mul t)
  have hvalue :
      -((-t * Real.exp (-u * t)) * (Real.cos u + t * Real.sin u) +
          Real.exp (-u * t) * (-Real.sin u + t * Real.cos u)) / (1 + t ^ 2) =
        wbb u t := by
    unfold wbb
    field_simp [hden]
    ring_nf
  exact (by
    simpa only [Pi.mul_apply, Pi.neg_apply, Pi.div_apply, neg_mul] using
      ((hexp.mul htrig).neg.div_const (1 + t ^ 2)).congr_deriv hvalue)
private lemma wfO (X t : ℝ) :
    ∫ u in (0 : ℝ)..X, wbb u t =
      (1 - Real.exp (-X * t) * (Real.cos X + t * Real.sin X)) / (1 + t ^ 2) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ wfF t u)
    (Continuous.intervalIntegrable (by unfold wbb; fun_prop) 0 X)]
  simp only [Real.exp_zero, Real.cos_zero, Real.sin_zero, neg_zero, zero_mul]
  ring
private lemma wfM {X : ℝ} (hX : 0 < X) :
    ∫ u in (0 : ℝ)..X, Real.sinc u =
      Real.pi / 2 - ∫ t in Ioi 0, wbo X t := by
  have hprod := wfI X
  have hprod' : Integrable (Function.uncurry wbb)
      ((volume.restrict (uIoc 0 X)).prod (volume.restrict (Ioi 0))) := by
    simpa [uIoc_of_le hX.le] using hprod
  have hswap := MeasureTheory.intervalIntegral_integral_swap hprod'
  have hleft :
      (∫ u in (0 : ℝ)..X, ∫ t in Ioi 0, wbb u t) =
        ∫ u in (0 : ℝ)..X, Real.sinc u := by
    apply intervalIntegral.integral_congr_Ioo_of_le hX.le
    intro u hu
    exact wfJ hu.1
  have hright :
      (∫ t in Ioi 0, ∫ u in (0 : ℝ)..X, wbb u t) =
        Real.pi / 2 - ∫ t in Ioi 0, wbo X t := by
    simp_rw [wfO]
    have hbase : IntegrableOn (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) (Ioi 0) :=
      integrable_inv_one_add_sq.integrableOn
    have hrem := wdw hX
    rw [show (fun t : ℝ ↦
          (1 - Real.exp (-X * t) * (Real.cos X + t * Real.sin X)) / (1 + t ^ 2)) =
        (fun t ↦ (1 + t ^ 2)⁻¹ - wbo X t) by
          funext t
          rw [wbo]
          ring]
    rw [integral_sub hbase hrem, integral_Ioi_inv_one_add_sq]
    simp
  rw [← hleft, hswap, hright]
theorem wdg
    {X : ℝ} (hX : 0 < X) :
    |(∫ u in (0 : ℝ)..X, Real.sinc u) - Real.pi / 2| ≤ X ^ (-1 : ℤ) := by
  rw [wfM hX]
  have hrem := wdw hX
  calc
    |(Real.pi / 2 - ∫ t in Ioi 0, wbo X t) - Real.pi / 2| =
        |∫ t in Ioi 0, wbo X t| := by ring_nf; simp
    _ ≤ ∫ t in Ioi 0, ‖wbo X t‖ :=
      by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm
            (wbo X) (μ := volume.restrict (Ioi 0)))
    _ ≤ ∫ t in Ioi 0, Real.exp (-X * t) := by
      exact integral_mono_ae hrem.norm
        (integrableOn_exp_mul_Ioi (a := -X) (by linarith) 0)
        (ae_of_all _ fun t ↦ wdH X t)
    _ = X ^ (-1 : ℤ) := by
      rw [integral_exp_mul_Ioi (a := -X) (by linarith)]
      simp [zpow_neg]
theorem wew
    {X : ℝ} (hX : X ≠ 0) :
    |(∫ u in (0 : ℝ)..X, Real.sinc u) -
      Real.sign X * (Real.pi / 2)| ≤ |X| ^ (-1 : ℤ) := by
  rcases lt_or_gt_of_ne hX with hXneg | hXpos
  · have h := wdg (X := -X) (by linarith)
    have hneg : (∫ u in (0 : ℝ)..(-X), Real.sinc u) =
        -(∫ u in (0 : ℝ)..X, Real.sinc u) := by
      calc
        (∫ u in (0 : ℝ)..(-X), Real.sinc u) =
            ∫ u in (0 : ℝ)..(-X), Real.sinc (-u) := by
              apply intervalIntegral.integral_congr
              intro u _
              exact (Real.sinc_neg u).symm
        _ = ∫ u in X..(0 : ℝ), Real.sinc u := by
          simpa using (intervalIntegral.integral_comp_neg Real.sinc
            (a := (0 : ℝ)) (b := -X))
        _ = -(∫ u in (0 : ℝ)..X, Real.sinc u) :=
          intervalIntegral.integral_symm 0 X
    rw [hneg] at h
    have habs :
        |-(∫ u in (0 : ℝ)..X, Real.sinc u) - Real.pi / 2| =
          |(∫ u in (0 : ℝ)..X, Real.sinc u) + Real.pi / 2| := by
      rw [show -(∫ u in (0 : ℝ)..X, Real.sinc u) - Real.pi / 2 =
        -((∫ u in (0 : ℝ)..X, Real.sinc u) + Real.pi / 2) by ring, abs_neg]
    rw [habs] at h
    simpa [Real.sign_of_neg hXneg, abs_of_neg hXneg, zpow_neg] using h
  · simpa [Real.sign_of_pos hXpos, abs_of_pos hXpos] using
      wdg hXpos
theorem wcK
    {T Y : ℝ} (hT : 0 < T) (hY : Y ≠ 0) :
    |(∫ t in (0 : ℝ)..T, Y * Real.sinc (Y * t)) -
      Real.sign Y * (Real.pi / 2)| ≤ (T * |Y|) ^ (-1 : ℤ) := by
  have hTY : T * Y ≠ 0 := mul_ne_zero hT.ne' hY
  have h := wew hTY
  have hsign : Real.sign (T * Y) = Real.sign Y := by
    rcases lt_or_gt_of_ne hY with hYneg | hYpos
    · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hT hYneg), Real.sign_of_neg hYneg]
    · rw [Real.sign_of_pos (mul_pos hT hYpos), Real.sign_of_pos hYpos]
  have hsub : (∫ t in (0 : ℝ)..T, Y * Real.sinc (Y * t)) =
      ∫ u in (0 : ℝ)..(T * Y), Real.sinc u := by
    rw [intervalIntegral.integral_const_mul]
    have hchange := intervalIntegral.mul_integral_comp_mul_left (f := Real.sinc) Y
      (a := (0 : ℝ)) (b := T)
    simp only [mul_zero, mul_comm] at hchange
    exact hchange
  rw [← hsub] at h
  simpa [hsign, abs_mul, abs_of_pos hT, mul_assoc,
    mul_comm, mul_left_comm] using h
end
end wa.wb
end

-- TwoFrequencyPerronKernel
section
open MeasureTheory Set
open scoped Interval
namespace wa.wb
noncomputable section
noncomputable def ww (alpha beta t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((t * alpha : ℝ) : ℂ)) *
    ((beta * Real.sinc (beta * t) : ℝ) : ℂ)
def wbW (alpha beta t : ℝ) : ℝ :=
  (beta + alpha) * Real.sinc ((beta + alpha) * t) +
    (beta - alpha) * Real.sinc ((beta - alpha) * t)
private lemma wdC (x : ℝ) :
    -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by
  push_cast
  ring_nf
private lemma wgC (x t : ℝ) :
    x * Real.sinc (x * t) =
      if t = 0 then x else Real.sin (x * t) / t := by
  by_cases ht : t = 0
  · simp [ht]
  by_cases hx : x = 0
  · simp [hx, ht]
  rw [if_neg ht, Real.sinc_of_ne_zero (mul_ne_zero hx ht)]
  field_simp
private lemma wkl (alpha beta t : ℝ) :
    ww alpha beta t +
        ww alpha beta (-t) =
      (wbW alpha beta t : ℂ) := by
  rw [ww, ww,
    wbW]
  rw [wdC, wdC]
  simp only [neg_mul, mul_neg, neg_neg, Complex.exp_ofReal_mul_I, Real.cos_neg,
    Real.sin_neg, Real.sinc_neg]
  simp_rw [wgC]
  by_cases ht : t = 0
  · simp [ht]
  simp only [if_neg ht]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
      mul_one, add_zero]
    field_simp [ht]
    calc
      Real.cos (t * alpha) * Real.sin (t * beta) * (1 + 1) =
          2 * Real.sin (t * beta) * Real.cos (t * alpha) := by ring_nf
      _ = Real.sin (t * beta - t * alpha) +
          Real.sin (t * beta + t * alpha) :=
        Real.two_mul_sin_mul_cos _ _
      _ = Real.sin (t * (beta + alpha)) +
          Real.sin (t * (beta - alpha)) := by
        rw [add_comm]
        congr 1 <;> ring_nf
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      add_zero]
    ring_nf
private lemma wfc (alpha beta : ℝ) :
    Continuous (ww alpha beta) := by
  unfold ww
  fun_prop
private lemma wcB (alpha beta T : ℝ) :
    (∫ t in (0 : ℝ)..T, wbW alpha beta t) =
      (∫ t in (0 : ℝ)..T,
        (beta + alpha) * Real.sinc ((beta + alpha) * t)) +
      ∫ t in (0 : ℝ)..T,
        (beta - alpha) * Real.sinc ((beta - alpha) * t) := by
  unfold wbW
  rw [intervalIntegral.integral_add]
  · exact (by fun_prop : Continuous fun t : ℝ ↦
      (beta + alpha) * Real.sinc ((beta + alpha) * t)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun t : ℝ ↦
      (beta - alpha) * Real.sinc ((beta - alpha) * t)).intervalIntegrable _ _
theorem wfN (alpha beta T : ℝ) :
    (∫ t in -T..T, ww alpha beta t) =
      Complex.ofReal
        ((∫ t in 0..T,
            (beta + alpha) * Real.sinc ((beta + alpha) * t)) +
          ∫ t in 0..T,
            (beta - alpha) * Real.sinc ((beta - alpha) * t)) := by
  have hcontinuous := wfc alpha beta
  have hneg : IntervalIntegrable (ww alpha beta)
      volume (-T) 0 := hcontinuous.intervalIntegrable _ _
  have hpos : IntervalIntegrable (ww alpha beta)
      volume 0 T := hcontinuous.intervalIntegrable _ _
  have hcomp : IntervalIntegrable
      (fun t : ℝ ↦ ww alpha beta (-t)) volume 0 T :=
    (by fun_prop : Continuous fun t : ℝ ↦
      ww alpha beta (-t)).intervalIntegrable _ _
  calc
    (∫ t in -T..T, ww alpha beta t) =
        (∫ t in -T..(0 : ℝ), ww alpha beta t) +
          ∫ t in (0 : ℝ)..T, ww alpha beta t :=
      (intervalIntegral.integral_add_adjacent_intervals hneg hpos).symm
    _ = (∫ t in (0 : ℝ)..T, ww alpha beta (-t)) +
          ∫ t in (0 : ℝ)..T, ww alpha beta t := by
      rw [intervalIntegral.integral_comp_neg]
      simp
    _ = ∫ t in (0 : ℝ)..T,
          (ww alpha beta (-t) +
            ww alpha beta t) := by
      rw [intervalIntegral.integral_add hcomp hpos]
    _ = ∫ t in (0 : ℝ)..T,
          (ww alpha beta t +
            ww alpha beta (-t)) := by
      apply intervalIntegral.integral_congr
      intro t _
      exact add_comm _ _
    _ = ∫ t in (0 : ℝ)..T, (wbW alpha beta t : ℂ) := by
      apply intervalIntegral.integral_congr
      intro t _
      exact wkl alpha beta t
    _ = (∫ t in (0 : ℝ)..T, wbW alpha beta t : ℝ) :=
      intervalIntegral.integral_ofReal
    _ = Complex.ofReal
        ((∫ t in 0..T,
            (beta + alpha) * Real.sinc ((beta + alpha) * t)) +
          ∫ t in 0..T,
            (beta - alpha) * Real.sinc ((beta - alpha) * t)) := by
      exact congrArg Complex.ofReal
        (wcB alpha beta T)
private lemma wfP
    {alpha beta T : ℝ} (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
    (hT : 0 < T) (hne : alpha ≠ beta) :
    (T * |beta + alpha|) ^ (-1 : ℤ) ≤
      (T * |alpha - beta|) ^ (-1 : ℤ) := by
  have hsum : 0 < |beta + alpha| :=
    abs_pos.mpr (ne_of_gt (add_pos_of_pos_of_nonneg hbeta halpha))
  have hdiff : 0 < |alpha - beta| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  have habs : |alpha - beta| ≤ |beta + alpha| := by
    calc
      |alpha - beta| ≤ |alpha| + |beta| := abs_sub alpha beta
      _ = alpha + beta := by
        rw [abs_of_nonneg halpha, abs_of_pos hbeta]
      _ = |beta + alpha| := by
        rw [abs_of_pos (add_pos_of_pos_of_nonneg hbeta halpha)]
        ring_nf
  rw [zpow_neg_one, zpow_neg_one]
  exact (inv_le_inv₀ (mul_pos hT hsum) (mul_pos hT hdiff)).2
    (mul_le_mul_of_nonneg_left habs hT.le)
private lemma wev
    {alpha beta T : ℝ} (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
    (hT : 0 < T) (hne : alpha ≠ beta) :
    |(∫ t in (0 : ℝ)..T, wbW alpha beta t) -
        (if alpha < beta then Real.pi else 0)| ≤
      2 * (T * |alpha - beta|) ^ (-1 : ℤ) := by
  have hsum_ne : beta + alpha ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg hbeta halpha)
  have hsum := wcK hT hsum_ne
  have hcompare :=
    wfP halpha hbeta hT hne
  have hsame :
      (T * |beta - alpha|) ^ (-1 : ℤ) =
        (T * |alpha - beta|) ^ (-1 : ℤ) := by
    rw [abs_sub_comm]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdiff_ne : beta - alpha ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hdiff :=
      wcK hT hdiff_ne
    rw [Real.sign_of_pos (add_pos_of_pos_of_nonneg hbeta halpha)] at hsum
    rw [Real.sign_of_pos (sub_pos.mpr hlt)] at hdiff
    rw [if_pos hlt, wcB]
    calc
      |((∫ t in (0 : ℝ)..T,
            (beta + alpha) * Real.sinc ((beta + alpha) * t)) +
          ∫ t in (0 : ℝ)..T,
            (beta - alpha) * Real.sinc ((beta - alpha) * t)) - Real.pi| =
          |((∫ t in (0 : ℝ)..T,
              (beta + alpha) * Real.sinc ((beta + alpha) * t)) - Real.pi / 2) +
            ((∫ t in (0 : ℝ)..T,
              (beta - alpha) * Real.sinc ((beta - alpha) * t)) - Real.pi / 2)| := by
        ring_nf
      _ ≤ |(∫ t in (0 : ℝ)..T,
              (beta + alpha) * Real.sinc ((beta + alpha) * t)) - Real.pi / 2| +
            |(∫ t in (0 : ℝ)..T,
              (beta - alpha) * Real.sinc ((beta - alpha) * t)) - Real.pi / 2| :=
        abs_add_le _ _
      _ ≤ (T * |beta + alpha|) ^ (-1 : ℤ) +
            (T * |beta - alpha|) ^ (-1 : ℤ) :=
        add_le_add (by simpa only [one_mul] using hsum)
          (by simpa only [one_mul] using hdiff)
      _ ≤ (T * |alpha - beta|) ^ (-1 : ℤ) +
            (T * |alpha - beta|) ^ (-1 : ℤ) :=
        add_le_add hcompare hsame.le
      _ = 2 * (T * |alpha - beta|) ^ (-1 : ℤ) := by
        ring_nf
  · have hdiff_ne : beta - alpha ≠ 0 := sub_ne_zero.mpr hgt.ne
    have hdiff :=
      wcK hT hdiff_ne
    rw [Real.sign_of_pos (add_pos_of_pos_of_nonneg hbeta halpha)] at hsum
    rw [Real.sign_of_neg (sub_neg.mpr hgt)] at hdiff
    rw [if_neg (not_lt_of_ge hgt.le), wcB,
      sub_zero]
    calc
      |(∫ t in (0 : ℝ)..T,
            (beta + alpha) * Real.sinc ((beta + alpha) * t)) +
          ∫ t in (0 : ℝ)..T,
            (beta - alpha) * Real.sinc ((beta - alpha) * t)| =
          |((∫ t in (0 : ℝ)..T,
              (beta + alpha) * Real.sinc ((beta + alpha) * t)) - Real.pi / 2) +
            ((∫ t in (0 : ℝ)..T,
              (beta - alpha) * Real.sinc ((beta - alpha) * t)) + Real.pi / 2)| := by
        ring_nf
      _ ≤ |(∫ t in (0 : ℝ)..T,
              (beta + alpha) * Real.sinc ((beta + alpha) * t)) - Real.pi / 2| +
            |(∫ t in (0 : ℝ)..T,
              (beta - alpha) * Real.sinc ((beta - alpha) * t)) + Real.pi / 2| :=
        abs_add_le _ _
      _ ≤ (T * |beta + alpha|) ^ (-1 : ℤ) +
            (T * |beta - alpha|) ^ (-1 : ℤ) :=
        add_le_add (by simpa only [one_mul] using hsum)
          (by simpa only [neg_mul, one_mul, sub_neg_eq_add] using hdiff)
      _ ≤ (T * |alpha - beta|) ^ (-1 : ℤ) +
            (T * |alpha - beta|) ^ (-1 : ℤ) :=
        add_le_add hcompare hsame.le
      _ = 2 * (T * |alpha - beta|) ^ (-1 : ℤ) := by
        ring_nf
theorem wgU
    {alpha beta T : ℝ} (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
    (hT : 0 < T) (hne : alpha ≠ beta) :
    ‖(∫ t in -T..T, ww alpha beta t) -
      (if alpha < beta then (Real.pi : ℂ) else 0)‖ ≤
      2 / (T * |alpha - beta|) := by
  rw [wfN]
  rw [← wcB]
  have hstep : (if alpha < beta then (Real.pi : ℂ) else 0) =
      ((if alpha < beta then Real.pi else 0 : ℝ) : ℂ) := by
    by_cases h : alpha < beta <;> simp [h]
  rw [hstep, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  simpa [
    div_eq_mul_inv, zpow_neg_one] using
    wev halpha hbeta hT hne
end
end wa.wb
end

-- HalfIntegerPerronKernel
section
open MeasureTheory
open scoped Interval
namespace wa.wb
theorem wfU
    {r k : ℕ} {L : ℝ} (hr : 0 < r) (hk : 0 < k) (hL : 0 < L)
    (hrL : (r : ℝ) ≤ L) (hkL : (k : ℝ) ≤ L) :
    Real.log (4 / 3 : ℝ) / L ≤
      |Real.log ((r : ℝ) / ((k : ℝ) + 1 / 2))| := by
  let y : ℝ := (k : ℝ) + 1 / 2
  have hrR : 0 < (r : ℝ) := by positivity
  have hy : 0 < y := by
    dsimp [y]
    positivity
  have hrone : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hLone : (1 : ℝ) ≤ L := hrone.trans hrL
  have hlog_le : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
    norm_num at h ⊢
    exact h
  have hbase : Real.log (4 / 3 : ℝ) / L ≤ 1 / (2 * L + 1) := by
    calc
      Real.log (4 / 3 : ℝ) / L ≤ (1 / 3 : ℝ) / L :=
        div_le_div_of_nonneg_right hlog_le hL.le
      _ = 1 / (3 * L) := by
        field_simp [hL.ne']
      _ ≤ 1 / (2 * L + 1) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
  apply hbase.trans
  by_cases hrk : r ≤ k
  · have hrkR : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
    have hry : (r : ℝ) < y := by
      dsimp [y]
      nlinarith
    have hloglt : Real.log (r : ℝ) < Real.log y :=
      Real.log_lt_log hrR hry
    have hratio : 0 < y / (r : ℝ) := div_pos hy hrR
    have hloglower := Real.one_sub_inv_le_log_of_pos hratio
    rw [Real.log_div hy.ne' hrR.ne'] at hloglower
    have hgap : (1 / 2 : ℝ) ≤ y - (r : ℝ) := by
      dsimp [y]
      nlinarith
    have hyL : y ≤ L + 1 / 2 := by
      dsimp [y]
      nlinarith
    have hone : 1 / (2 * L + 1) ≤ (1 / 2 : ℝ) / y := by
      rw [div_le_div_iff₀ (by positivity) hy]
      nlinarith
    have hinv : 1 - (y / (r : ℝ))⁻¹ = (y - (r : ℝ)) / y := by
      field_simp [hy.ne', hrR.ne']
    rw [hinv] at hloglower
    have hhalf : (1 / 2 : ℝ) / y ≤ (y - (r : ℝ)) / y :=
      div_le_div_of_nonneg_right hgap hy.le
    rw [Real.log_div hrR.ne' hy.ne', abs_of_neg (sub_neg.mpr hloglt)]
    simpa only [neg_sub] using hone.trans (hhalf.trans hloglower)
  · have hkr : k < r := lt_of_not_ge hrk
    have hk1r : k + 1 ≤ r := Nat.succ_le_iff.mpr hkr
    have hk1rR : ((k + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hk1r
    have hyr : y < (r : ℝ) := by
      dsimp [y]
      norm_num at hk1rR ⊢
      nlinarith
    have hloglt : Real.log y < Real.log (r : ℝ) :=
      Real.log_lt_log hy hyr
    have hratio : 0 < (r : ℝ) / y := div_pos hrR hy
    have hloglower := Real.one_sub_inv_le_log_of_pos hratio
    rw [Real.log_div hrR.ne' hy.ne'] at hloglower
    have hgap : (1 / 2 : ℝ) ≤ (r : ℝ) - y := by
      dsimp [y]
      norm_num at hk1rR ⊢
      nlinarith
    have hone : 1 / (2 * L + 1) ≤ (1 / 2 : ℝ) / (r : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hrR]
      nlinarith
    have hinv : 1 - ((r : ℝ) / y)⁻¹ = ((r : ℝ) - y) / (r : ℝ) := by
      field_simp [hy.ne', hrR.ne']
    rw [hinv] at hloglower
    have hhalf : (1 / 2 : ℝ) / (r : ℝ) ≤
        ((r : ℝ) - y) / (r : ℝ) :=
      div_le_div_of_nonneg_right hgap hrR.le
    rw [Real.log_div hrR.ne' hy.ne', abs_of_pos (sub_pos.mpr hloglt)]
    exact hone.trans (hhalf.trans hloglower)
theorem wfV
    {k : ℕ} {L : ℝ} (hk : 0 < k) (hL : 0 < L)
    (hkL : (k : ℝ) ≤ L) :
    Real.log ((k : ℝ) + 1 / 2) ≤ Real.log (2 * L) := by
  have hkone : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hLone : (1 : ℝ) ≤ L := hkone.trans hkL
  apply Real.log_le_log (by positivity)
  nlinarith
theorem wgT
    {r k : ℕ} {T : ℝ} (hr : 0 < r) (hk : 0 < k) (hT : 0 < T) :
    ‖(∫ t in -T..T,
        ww (Real.log (r : ℝ))
          (Real.log ((k : ℝ) + 1 / 2)) t) -
      (if r ≤ k then (Real.pi : ℂ) else 0)‖ ≤
      2 / (T * |Real.log ((r : ℝ) / ((k : ℝ) + 1 / 2))|) := by
  let y : ℝ := (k : ℝ) + 1 / 2
  have hrR : 0 < (r : ℝ) := by positivity
  have hy : 0 < y := by
    dsimp [y]
    positivity
  have hkone : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hyone : 1 < y := by
    dsimp [y]
    nlinarith
  have halpha : 0 ≤ Real.log (r : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast hr
  have hbeta : 0 < Real.log y := Real.log_pos hyone
  have hcutoff : (r : ℝ) < y ↔ r ≤ k := by
    constructor
    · intro hry
      by_contra hrk
      have hk1r : k + 1 ≤ r := Nat.succ_le_iff.mpr (lt_of_not_ge hrk)
      have hk1rR : ((k + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hk1r
      dsimp [y] at hry
      norm_num at hk1rR
      nlinarith
    · intro hrk
      have hrkR : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
      dsimp [y]
      nlinarith
  have hlogcutoff : Real.log (r : ℝ) < Real.log y ↔ r ≤ k :=
    (Real.log_lt_log_iff hrR hy).trans hcutoff
  have hry_ne : (r : ℝ) ≠ y := by
    by_cases hrk : r ≤ k
    · exact ne_of_lt (hcutoff.mpr hrk)
    · have hk1r : k + 1 ≤ r := Nat.succ_le_iff.mpr (lt_of_not_ge hrk)
      have hk1rR : ((k + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hk1r
      dsimp [y]
      norm_num at hk1rR ⊢
      nlinarith
  have hlog_ne : Real.log (r : ℝ) ≠ Real.log y := by
    intro h
    apply hry_ne
    exact Real.log_injOn_pos (Set.mem_Ioi.2 hrR) (Set.mem_Ioi.2 hy) h
  have hkernel := wgU
    halpha hbeta hT hlog_ne
  rw [← Real.log_div hrR.ne' hy.ne'] at hkernel
  dsimp [y] at hlogcutoff hkernel ⊢
  simpa only [hlogcutoff] using hkernel
theorem wgS
    {r k : ℕ} {L T : ℝ}
    (hr : 0 < r) (hk : 0 < k) (hL : 0 < L)
    (hrL : (r : ℝ) ≤ L) (hkL : (k : ℝ) ≤ L) (hT : 0 < T) :
    ‖(∫ t in -T..T,
        ww (Real.log (r : ℝ))
          (Real.log ((k : ℝ) + 1 / 2)) t) -
      (if r ≤ k then (Real.pi : ℂ) else 0)‖ ≤
      2 * L / (T * Real.log (4 / 3 : ℝ)) := by
  have hexact :=
    wgT hr hk hT
  have hsep := wfU
    hr hk hL hrL hkL
  have hlog : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hsmall : 0 < Real.log (4 / 3 : ℝ) / L := div_pos hlog hL
  calc
    ‖(∫ t in -T..T,
        ww (Real.log (r : ℝ))
          (Real.log ((k : ℝ) + 1 / 2)) t) -
      (if r ≤ k then (Real.pi : ℂ) else 0)‖ ≤
        2 / (T * |Real.log ((r : ℝ) / ((k : ℝ) + 1 / 2))|) := hexact
    _ ≤ 2 / (T * (Real.log (4 / 3 : ℝ) / L)) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hT hsmall)
        (mul_le_mul_of_nonneg_left hsep hT.le)
    _ = 2 * L / (T * Real.log (4 / 3 : ℝ)) := by
      field_simp [hT.ne', hlog.ne', hL.ne']
end wa.wb
end

-- PerronEnvelope
section
open MeasureTheory
namespace wa.wb
noncomputable section
noncomputable def wh (B t : ℝ) : ℝ :=
  if B = 0 then 0 else (max |t| B⁻¹)⁻¹
theorem whO {B : ℝ} (hB : 0 ≤ B) :
    wh B 0 = B := by
  by_cases hB0 : B = 0
  · simp [wh, hB0]
  · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    rw [wh, if_neg hB0, abs_zero,
      max_eq_right (inv_nonneg.mpr hBpos.le), inv_inv]
theorem whN {B t : ℝ} (hB : 0 ≤ B) (ht : t ≠ 0) :
    wh B t = min |t|⁻¹ B := by
  by_cases hB0 : B = 0
  · simp [wh, hB0, inv_nonneg]
  have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
  rw [wh, if_neg hB0]
  rcases le_total |t| B⁻¹ with h | h
  · rw [max_eq_right h, inv_inv, min_eq_right]
    exact (le_inv_comm₀ hBpos (abs_pos.mpr ht)).2 h
  · rw [max_eq_left h, min_eq_left]
    exact (inv_le_comm₀ (abs_pos.mpr ht) hBpos).2 h
theorem wcm {B : ℝ} (hB : 0 ≤ B) :
    Continuous (wh B) := by
  by_cases hB0 : B = 0
  · subst B
    unfold wh
    simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
  change Continuous (fun t => if B = 0 then 0 else (max |t| B⁻¹)⁻¹)
  simp only [if_neg hB0]
  apply Continuous.inv₀ (continuous_abs.max continuous_const)
  intro t
  exact ne_of_gt ((inv_pos.mpr hBpos).trans_le (le_max_right _ _))
private theorem weA (beta t : ℝ) (hbeta : 0 ≤ beta) :
    |beta * Real.sinc (beta * t)| ≤ beta := by
  rw [abs_mul, abs_of_nonneg hbeta]
  exact mul_le_of_le_one_right hbeta (Real.abs_sinc_le_one _)
private theorem wey (beta t : ℝ) (ht : t ≠ 0) :
    |beta * Real.sinc (beta * t)| ≤ |t|⁻¹ := by
  by_cases hb : beta = 0
  · simp [hb, abs_nonneg]
  rw [Real.sinc_of_ne_zero (mul_ne_zero hb ht)]
  have hrewrite : beta * (Real.sin (beta * t) / (beta * t)) =
      Real.sin (beta * t) / t := by
    field_simp
  rw [hrewrite, abs_div, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (abs_nonneg t))
    (Real.abs_sin_le_one _)
theorem wez
    {beta B : ℝ} (hbeta : 0 ≤ beta) (hbetaB : beta ≤ B) (t : ℝ) :
    |beta * Real.sinc (beta * t)| ≤ wh B t := by
  have hB : 0 ≤ B := hbeta.trans hbetaB
  by_cases ht : t = 0
  · subst t
    rw [whO hB]
    simpa [abs_of_nonneg hbeta] using hbetaB
  rw [whN hB ht]
  exact le_min (wey beta t ht)
    ((weA beta t hbeta).trans hbetaB)
end
end wa.wb
end

-- FiniteBilinearPerron
section
open MeasureTheory
open scoped Interval BigOperators
namespace wa.wb
noncomputable section
theorem wgR
    {ι : Type*} (s : Finset ι) (r : ι → ℕ) (c : ι → ℂ)
    {k : ℕ} {L T : ℝ}
    (hr : ∀ i ∈ s, 0 < r i) (hk : 0 < k) (hL : 0 < L)
    (hrL : ∀ i ∈ s, (r i : ℝ) ≤ L) (hkL : (k : ℝ) ≤ L)
    (hT : 0 < T) :
    ‖(∫ t in -T..T, ∑ i ∈ s,
        c i * ww (Real.log (r i : ℝ))
          (Real.log ((k : ℝ) + 1 / 2)) t) -
      ∑ i ∈ s, c i * (if r i ≤ k then (Real.pi : ℂ) else 0)‖ ≤
      (2 * L / (T * Real.log (4 / 3 : ℝ))) *
        ∑ i ∈ s, ‖c i‖ := by
  have hint (i : ι) (hi : i ∈ s) :
      IntervalIntegrable
        (fun t : ℝ => c i *
          ww (Real.log (r i : ℝ))
            (Real.log ((k : ℝ) + 1 / 2)) t) volume (-T) T := by
    apply Continuous.intervalIntegrable
    unfold ww
    fun_prop
  rw [intervalIntegral.integral_finsetSum hint]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [← Finset.sum_sub_distrib]
  calc
    ‖∑ i ∈ s,
        (c i * (∫ t in -T..T,
          ww (Real.log (r i : ℝ))
            (Real.log ((k : ℝ) + 1 / 2)) t) -
          c i * (if r i ≤ k then (Real.pi : ℂ) else 0))‖ ≤
        ∑ i ∈ s,
          ‖c i‖ * (2 * L / (T * Real.log (4 / 3 : ℝ))) := by
      apply norm_sum_le_of_le
      intro i hi
      rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left
        (wgS
          (hr i hi) hk hL (hrL i hi) hkL hT)
        (norm_nonneg _)
    _ = (2 * L / (T * Real.log (4 / 3 : ℝ))) *
        ∑ i ∈ s, ‖c i‖ := by
      rw [← Finset.sum_mul]
      ring
noncomputable def wi (n : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((t * Real.log (n : ℝ) : ℝ) : ℂ))
theorem wgF {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t : ℝ) :
    wi (m * n) t = wi m t * wi n t := by
  unfold wi
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), mul_add]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
theorem wgQ
    (q : ℕ) (χ : DirichletCharacter ℂ q)
    (sm sn : Finset ℕ) (a b : ℕ → ℂ)
    {k : ℕ} {L T : ℝ}
    (hk : 0 < k) (hL : 0 < L) (hkL : (k : ℝ) ≤ L) (hT : 0 < T)
    (hmPos : ∀ m ∈ sm, 0 < m)
    (hnPos : ∀ n ∈ sn, 0 < n)
    (hprod : ∀ m ∈ sm, ∀ n ∈ sn, ((m * n : ℕ) : ℝ) ≤ L) :
    ‖(∫ t in -T..T,
        ((Real.log ((k : ℝ) + 1 / 2) *
          Real.sinc (Real.log ((k : ℝ) + 1 / 2) * t) : ℝ) : ℂ) *
          (∑ m ∈ sm, ∑ n ∈ sn,
            (a m * wi m t) * (b n * wi n t) * χ (m * n))) -
      (Real.pi : ℂ) *
        (∑ m ∈ sm, ∑ n ∈ sn.filter (fun n => m * n ≤ k),
          a m * b n * χ (m * n))‖ ≤
      2 * L / (T * Real.log (4 / 3 : ℝ)) *
        (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖) := by
  classical
  let s := sm ×ˢ sn
  let r : ℕ × ℕ → ℕ := fun x => x.1 * x.2
  let c : ℕ × ℕ → ℂ := fun x => a x.1 * b x.2 * χ (x.1 * x.2)
  have hr : ∀ x ∈ s, 0 < r x := by
    intro x hx
    rw [Finset.mem_product] at hx
    exact Nat.mul_pos (hmPos x.1 hx.1) (hnPos x.2 hx.2)
  have hrL : ∀ x ∈ s, (r x : ℝ) ≤ L := by
    intro x hx
    rw [Finset.mem_product] at hx
    exact hprod x.1 hx.1 x.2 hx.2
  have hagg := wgR
    s r c hr hk hL hrL hkL hT
  have hintegrand (t : ℝ) :
      (∑ x ∈ s, c x *
        ww (Real.log (r x : ℝ))
          (Real.log ((k : ℝ) + 1 / 2)) t) =
        ((Real.log ((k : ℝ) + 1 / 2) *
          Real.sinc (Real.log ((k : ℝ) + 1 / 2) * t) : ℝ) : ℂ) *
          (∑ m ∈ sm, ∑ n ∈ sn,
            (a m * wi m t) * (b n * wi n t) * χ (m * n)) := by
    rw [Finset.sum_product]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hmm
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hnn
    simp only [c, r, ww]
    change (a m * b n * χ (m * n)) *
        (wi (m * n) t *
          ((Real.log ((k : ℝ) + 1 / 2) *
            Real.sinc (Real.log ((k : ℝ) + 1 / 2) * t) : ℝ) : ℂ)) = _
    rw [wgF (hmPos m hmm) (hnPos n hnn)]
    ring
  have hcutoff :
      (∑ x ∈ s, c x * (if r x ≤ k then (Real.pi : ℂ) else 0)) =
        (Real.pi : ℂ) *
          (∑ m ∈ sm, ∑ n ∈ sn.filter (fun n => m * n ≤ k),
            a m * b n * χ (m * n)) := by
    rw [Finset.sum_product, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _hmm
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _hnn
    by_cases hmn : m * n ≤ k <;> simp [r, c, hmn]
    ring
  have hcoeff :
      (∑ x ∈ s, ‖c x‖) ≤
        (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖) := by
    rw [Finset.sum_product, Finset.sum_mul_sum]
    apply Finset.sum_le_sum
    intro m _hmm
    apply Finset.sum_le_sum
    intro n _hnn
    simp only [c, norm_mul]
    calc
      ‖a m‖ * ‖b n‖ * ‖χ (m * n)‖ ≤ ‖a m‖ * ‖b n‖ * 1 :=
        mul_le_mul_of_nonneg_left (χ.norm_le_one _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖a m‖ * ‖b n‖ := mul_one _
  have herror : 0 ≤ 2 * L / (T * Real.log (4 / 3 : ℝ)) := by positivity
  rw [intervalIntegral.integral_congr (fun t _ => hintegrand t), hcutoff] at hagg
  calc
    ‖(∫ t in -T..T,
        ((Real.log ((k : ℝ) + 1 / 2) *
          Real.sinc (Real.log ((k : ℝ) + 1 / 2) * t) : ℝ) : ℂ) *
          (∑ m ∈ sm, ∑ n ∈ sn,
            (a m * wi m t) * (b n * wi n t) * χ (m * n))) -
      (Real.pi : ℂ) *
        (∑ m ∈ sm, ∑ n ∈ sn.filter (fun n => m * n ≤ k),
          a m * b n * χ (m * n))‖ ≤
        2 * L / (T * Real.log (4 / 3 : ℝ)) * ∑ x ∈ s, ‖c x‖ := hagg
    _ ≤ 2 * L / (T * Real.log (4 / 3 : ℝ)) *
        ((∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖)) :=
      mul_le_mul_of_nonneg_left hcoeff herror
    _ = 2 * L / (T * Real.log (4 / 3 : ℝ)) *
        (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖) := by ring
theorem whS
    (q : ℕ) (χ : DirichletCharacter ℂ q)
    (sm sn : Finset ℕ) (a b : ℕ → ℂ)
    {k : ℕ} {L T : ℝ}
    (hk : 0 < k) (hL : 0 < L) (hkL : (k : ℝ) ≤ L) (hT : 0 < T)
    (hmPos : ∀ m ∈ sm, 0 < m)
    (hnPos : ∀ n ∈ sn, 0 < n)
    (hprod : ∀ m ∈ sm, ∀ n ∈ sn, ((m * n : ℕ) : ℝ) ≤ L) :
    Real.pi *
        ‖∑ m ∈ sm, ∑ n ∈ sn.filter (fun n => m * n ≤ k),
          a m * b n * χ (m * n)‖ ≤
      (∫ t in -T..T,
        wh (Real.log (2 * L)) t *
          ‖∑ m ∈ sm, ∑ n ∈ sn,
            (a m * wi m t) * (b n * wi n t) * χ (m * n)‖) +
      2 * L / (T * Real.log (4 / 3 : ℝ)) *
        (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖) := by
  classical
  let beta : ℝ := Real.log ((k : ℝ) + 1 / 2)
  let B : ℝ := Real.log (2 * L)
  let rect : ℝ → ℂ := fun t =>
    ∑ m ∈ sm, ∑ n ∈ sn,
      (a m * wi m t) * (b n * wi n t) * χ (m * n)
  let cutoff : ℂ :=
    ∑ m ∈ sm, ∑ n ∈ sn.filter (fun n => m * n ≤ k),
      a m * b n * χ (m * n)
  let error : ℝ := 2 * L / (T * Real.log (4 / 3 : ℝ)) *
    (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖)
  have hbeta : 0 < beta := by
    apply Real.log_pos
    have hkone : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hbetaB : beta ≤ B :=
    wfV hk hL hkL
  have hB : 0 ≤ B := hbeta.le.trans hbetaB
  have hraw :
      ‖(∫ t in -T..T,
          ((beta * Real.sinc (beta * t) : ℝ) : ℂ) * rect t) -
        (Real.pi : ℂ) * cutoff‖ ≤ error := by
    simpa only [beta, rect, cutoff, error] using
      wgQ
        q χ sm sn a b hk hL hkL hT hmPos hnPos hprod
  have hrect : Continuous rect := by
    dsimp only [rect, wi]
    fun_prop
  have hbound : IntervalIntegrable
      (fun t => wh B t * ‖rect t‖) volume (-T) T :=
    ((wcm hB).mul hrect.norm).intervalIntegrable _ _
  have hintegral :
      ‖∫ t in -T..T,
        ((beta * Real.sinc (beta * t) : ℝ) : ℂ) * rect t‖ ≤
        ∫ t in -T..T, wh B t * ‖rect t‖ := by
    apply intervalIntegral.norm_integral_le_of_norm_le (by linarith) _ hbound
    filter_upwards with t ht
    have hkernel := wez hbeta.le hbetaB t
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul] using
      mul_le_mul_of_nonneg_right hkernel (norm_nonneg (rect t))
  let I : ℂ := ∫ t in -T..T,
    ((beta * Real.sinc (beta * t) : ℝ) : ℂ) * rect t
  have htriangle : ‖(Real.pi : ℂ) * cutoff‖ ≤
      ‖I‖ + ‖I - (Real.pi : ℂ) * cutoff‖ := by
    simpa only [sub_sub_cancel] using
      norm_sub_le I (I - (Real.pi : ℂ) * cutoff)
  calc
    Real.pi * ‖∑ m ∈ sm, ∑ n ∈ sn.filter (fun n => m * n ≤ k),
        a m * b n * χ (m * n)‖ = ‖(Real.pi : ℂ) * cutoff‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    _ ≤ ‖I‖ + ‖I - (Real.pi : ℂ) * cutoff‖ := htriangle
    _ ≤ (∫ t in -T..T, wh B t * ‖rect t‖) + error :=
      add_le_add (by simpa only [I] using hintegral)
        (by simpa only [I] using hraw)
    _ = (∫ t in -T..T,
        wh (Real.log (2 * L)) t *
          ‖∑ m ∈ sm, ∑ n ∈ sn,
            (a m * wi m t) * (b n * wi n t) * χ (m * n)‖) +
        2 * L / (T * Real.log (4 / 3 : ℝ)) *
          (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖) := by
      rfl
end
end wa.wb
end

-- BilinearProductCutoffMaximum
section
open MeasureTheory
open scoped Interval BigOperators
namespace wa.wb
noncomputable section
def wbV
    (k q : ℕ) (χ : DirichletCharacter ℂ q)
    (sm sn : Finset ℕ) (a b : ℕ → ℂ) : ℂ :=
  ∑ m ∈ sm, ∑ n ∈ sn.filter (fun n => m * n ≤ k),
    a m * b n * χ (m * n)
noncomputable def wlj
    (y : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q)
    (sm sn : Finset ℕ) (a b : ℕ → ℂ) : ℂ :=
  ∑ m ∈ sm, ∑ n ∈ sn.filter (fun n => ((m * n : ℕ) : ℝ) ≤ y),
    a m * b n * χ (m * n)
noncomputable def wK
    (K q : ℕ) (χ : DirichletCharacter ℂ q)
    (sm sn : Finset ℕ) (a b : ℕ → ℂ) : ℝ :=
  if hK : 1 ≤ K then
    (Finset.Icc 1 K).sup' (Finset.nonempty_Icc.mpr hK)
      (fun k => ‖wbV k q χ sm sn a b‖)
  else 0
theorem wdD
    (K q : ℕ) (χ : DirichletCharacter ℂ q)
    (sm sn : Finset ℕ) (a b : ℕ → ℂ)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 K) :
    ‖wbV k q χ sm sn a b‖ ≤
      wK K q χ sm sn a b := by
  have hK : 1 ≤ K := (Finset.mem_Icc.mp hk).1.trans (Finset.mem_Icc.mp hk).2
  rw [wK, dif_pos hK]
  exact Finset.le_sup'
    (fun j => ‖wbV j q χ sm sn a b‖) hk
theorem whR
    {K q : ℕ} (hK : 0 < K) (χ : DirichletCharacter ℂ q)
    (sm sn : Finset ℕ) (a b : ℕ → ℂ) {T : ℝ} (hT : 0 < T)
    (hmPos : ∀ m ∈ sm, 0 < m)
    (hnPos : ∀ n ∈ sn, 0 < n)
    (hprod : ∀ m ∈ sm, ∀ n ∈ sn, m * n ≤ K) :
    Real.pi * wK K q χ sm sn a b ≤
      (∫ t in -T..T,
        wh (Real.log (2 * (K : ℝ))) t *
          ‖∑ m ∈ sm, ∑ n ∈ sn,
            (a m * wi m t) * (b n * wi n t) *
              χ (m * n)‖) +
      2 * (K : ℝ) / (T * Real.log (4 / 3 : ℝ)) *
        (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖) := by
  let s := Finset.Icc 1 K
  let f : ℕ → ℝ := fun k => ‖wbV k q χ sm sn a b‖
  have hKone : 1 ≤ K := hK
  have hs : s.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hKone⟩⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup' hs f
  have hkBounds := Finset.mem_Icc.mp hk
  have hkKReal : (k : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast hkBounds.2
  have hprodReal :
      ∀ m ∈ sm, ∀ n ∈ sn, ((m * n : ℕ) : ℝ) ≤ (K : ℝ) := by
    intro m hm n hn
    exact_mod_cast hprod m hm n hn
  have hfixed :=
    whS
      q χ sm sn a b hkBounds.1 (by positivity) hkKReal hT
        hmPos hnPos hprodReal
  rw [wK, dif_pos hKone]
  change Real.pi * s.sup' hs f ≤ _
  rw [hmax]
  simpa only [f, wbV] using hfixed
end
end wa.wb
end

-- BilinearPerronAggregate
section
open MeasureTheory
open scoped Interval BigOperators
namespace wa.wb
noncomputable section
theorem wkc (Q : ℕ) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        (Fintype.card (wc q) : ℝ)) ≤ (Q : ℝ) ^ 2 := by
  calc
    (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          (Fintype.card (wc q) : ℝ)) ≤
        ∑ q ∈ Finset.Ioc 0 Q, (q : ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      have hqpos : 0 < q := (Finset.mem_Ioc.mp hq).1
      have hphi : 0 < (q.totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr hqpos
      calc
        (q : ℝ) / (q.totient : ℝ) *
            (Fintype.card (wc q) : ℝ) ≤
            (q : ℝ) / (q.totient : ℝ) * (q.totient : ℝ) := by
          gcongr
          exact_mod_cast wcc hqpos
        _ = (q : ℝ) := by field_simp
    _ ≤ ∑ _q ∈ Finset.Ioc 0 Q, (Q : ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      exact_mod_cast (Finset.mem_Ioc.mp hq).2
    _ = (Q : ℝ) ^ 2 := by
      simp [Nat.card_Ioc]
      ring
theorem whT
    {K : ℕ} (hK : 0 < K) (Q : ℕ)
    (sm sn : Finset ℕ) (a b : ℕ → ℂ) {T : ℝ} (hT : 0 < T)
    (hmPos : ∀ m ∈ sm, 0 < m)
    (hnPos : ∀ n ∈ sn, 0 < n)
    (hprod : ∀ m ∈ sm, ∀ n ∈ sn, m * n ≤ K) :
    Real.pi *
        (∑ q ∈ Finset.Ioc 0 Q,
          (q : ℝ) / (q.totient : ℝ) *
            ∑ ψ : wc q,
              wK K q ψ.1 sm sn a b) ≤
      (∫ t in -T..T,
        wh (Real.log (2 * (K : ℝ))) t *
          ∑ q ∈ Finset.Ioc 0 Q,
            (q : ℝ) / (q.totient : ℝ) *
              ∑ ψ : wc q,
                ‖∑ m ∈ sm, ∑ n ∈ sn,
                  (a m * wi m t) *
                    (b n * wi n t) * ψ.1 (m * n)‖) +
      (2 * (K : ℝ) / (T * Real.log (4 / 3 : ℝ)) *
        (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖)) * (Q : ℝ) ^ 2 := by
  let weight : ℕ → ℝ := fun q => (q : ℝ) / (q.totient : ℝ)
  let rect : (q : ℕ) → wc q → ℝ → ℂ :=
    fun _q ψ t => ∑ m ∈ sm, ∑ n ∈ sn,
      (a m * wi m t) * (b n * wi n t) * ψ.1 (m * n)
  let envelope : ℝ → ℝ := wh (Real.log (2 * (K : ℝ)))
  let f : (q : ℕ) → wc q → ℝ → ℝ :=
    fun q ψ t => envelope t * ‖rect q ψ t‖
  let error : ℝ := 2 * (K : ℝ) / (T * Real.log (4 / 3 : ℝ)) *
    (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖)
  have hB : 0 ≤ Real.log (2 * (K : ℝ)) := by
    apply Real.log_nonneg
    have hKone : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    nlinarith
  have hrect (q : ℕ) (ψ : wc q) :
      Continuous (rect q ψ) := by
    dsimp only [rect, wi]
    fun_prop
  have hf (q : ℕ) (ψ : wc q) : Continuous (f q ψ) := by
    exact (wcm hB).mul (hrect q ψ).norm
  have hweight {q : ℕ} (hq : q ∈ Finset.Ioc 0 Q) : 0 ≤ weight q := by
    have hqpos : 0 < q := (Finset.mem_Ioc.mp hq).1
    have hphi : 0 < (q.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hqpos
    exact div_nonneg (Nat.cast_nonneg q) hphi.le
  have hfixed (q : ℕ) (_hq : q ∈ Finset.Ioc 0 Q)
      (ψ : wc q) :
      Real.pi * wK K q ψ.1 sm sn a b ≤
        (∫ t in -T..T, f q ψ t) + error := by
    simpa only [f, envelope, rect, error] using
      whR
        hK ψ.1 sm sn a b hT hmPos hnPos hprod
  have hsum :
      (∑ q ∈ Finset.Ioc 0 Q, weight q *
        ∑ ψ : wc q,
          Real.pi * wK K q ψ.1 sm sn a b) ≤
      ∑ q ∈ Finset.Ioc 0 Q, weight q *
        ∑ ψ : wc q,
          ((∫ t in -T..T, f q ψ t) + error) := by
    apply Finset.sum_le_sum
    intro q hq
    apply mul_le_mul_of_nonneg_left _ (hweight hq)
    apply Finset.sum_le_sum
    intro ψ _hψ
    exact hfixed q hq ψ
  have hinterchange :
      (∑ q ∈ Finset.Ioc 0 Q, weight q *
        ∑ ψ : wc q, ∫ t in -T..T, f q ψ t) =
      ∫ t in -T..T,
        ∑ q ∈ Finset.Ioc 0 Q, weight q *
          ∑ ψ : wc q, f q ψ t := by
    symm
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro q _hq
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum]
      intro ψ _hψ
      exact (hf q ψ).intervalIntegrable _ _
    · intro q _hq
      have hsumContinuous : Continuous (fun t =>
          ∑ ψ : wc q, f q ψ t) :=
        continuous_finsetSum Finset.univ (fun ψ _hψ => hf q ψ)
      exact (continuous_const.mul hsumContinuous).intervalIntegrable _ _
  have hmass :
      (∑ q ∈ Finset.Ioc 0 Q, weight q *
        (Fintype.card (wc q) : ℝ)) ≤ (Q : ℝ) ^ 2 := by
    simpa only [weight] using wkc Q
  have herror : 0 ≤ error := by
    dsimp only [error]
    positivity
  calc
    Real.pi *
        (∑ q ∈ Finset.Ioc 0 Q, weight q *
          ∑ ψ : wc q,
            wK K q ψ.1 sm sn a b) =
        ∑ q ∈ Finset.Ioc 0 Q, weight q *
          ∑ ψ : wc q,
            Real.pi * wK K q ψ.1 sm sn a b := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _hq
      calc
        Real.pi * (weight q *
            ∑ ψ : wc q,
              wK K q ψ.1 sm sn a b) =
            weight q * (Real.pi *
              ∑ ψ : wc q,
                wK K q ψ.1 sm sn a b) := by
          ring
        _ = weight q *
            ∑ ψ : wc q,
              Real.pi * wK K q ψ.1 sm sn a b := by
          rw [Finset.mul_sum]
    _ ≤ ∑ q ∈ Finset.Ioc 0 Q, weight q *
          ∑ ψ : wc q,
            ((∫ t in -T..T, f q ψ t) + error) := hsum
    _ = (∑ q ∈ Finset.Ioc 0 Q, weight q *
          ∑ ψ : wc q, ∫ t in -T..T, f q ψ t) +
        error * (∑ q ∈ Finset.Ioc 0 Q, weight q *
          (Fintype.card (wc q) : ℝ)) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, mul_add]
      rw [Finset.sum_add_distrib]
      congr 1
      calc
        (∑ q ∈ Finset.Ioc 0 Q,
            weight q * ((Fintype.card (wc q) : ℝ) * error)) =
            ∑ q ∈ Finset.Ioc 0 Q,
              (weight q * (Fintype.card (wc q) : ℝ)) * error := by
          apply Finset.sum_congr rfl
          intro q _hq
          ring
        _ = (∑ q ∈ Finset.Ioc 0 Q,
              weight q * (Fintype.card (wc q) : ℝ)) * error := by
          rw [Finset.sum_mul]
        _ = error * (∑ q ∈ Finset.Ioc 0 Q,
              weight q * (Fintype.card (wc q) : ℝ)) := by ring
    _ = (∫ t in -T..T,
          ∑ q ∈ Finset.Ioc 0 Q, weight q *
            ∑ ψ : wc q, f q ψ t) +
        error * (∑ q ∈ Finset.Ioc 0 Q, weight q *
          (Fintype.card (wc q) : ℝ)) := by
      rw [hinterchange]
    _ ≤ (∫ t in -T..T,
          ∑ q ∈ Finset.Ioc 0 Q, weight q *
            ∑ ψ : wc q, f q ψ t) +
        error * (Q : ℝ) ^ 2 := by gcongr
    _ = _ := by
      dsimp only [weight, error]
      congr 1
      apply intervalIntegral.integral_congr
      intro t _ht
      dsimp only [f, envelope, rect]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _hq
      apply Finset.sum_congr rfl
      intro ψ _hψ
      ring
theorem wjZ
    {K : ℕ} (hK : 0 < K) (Q : ℕ)
    (sm sn : Finset ℕ) (a b : ℕ → ℂ) {T : ℝ} (hT : 0 < T)
    (hmPos : ∀ m ∈ sm, 0 < m)
    (hnPos : ∀ n ∈ sn, 0 < n)
    (hprod : ∀ m ∈ sm, ∀ n ∈ sn, m * n ≤ K) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ ψ : wc q,
          wK K q ψ.1 sm sn a b) ≤
      1 / Real.pi *
        (∫ t in -T..T,
          wh (Real.log (2 * (K : ℝ))) t *
            ∑ q ∈ Finset.Ioc 0 Q,
              (q : ℝ) / (q.totient : ℝ) *
                ∑ ψ : wc q,
                  ‖∑ m ∈ sm, ∑ n ∈ sn,
                    (a m * wi m t) *
                      (b n * wi n t) * ψ.1 (m * n)‖) +
      2 * (K : ℝ) * (Q : ℝ) ^ 2 /
          (Real.pi * Real.log (4 / 3 : ℝ) * T) *
        (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖) := by
  let S : ℝ := ∑ q ∈ Finset.Ioc 0 Q,
    (q : ℝ) / (q.totient : ℝ) *
      ∑ ψ : wc q,
        wK K q ψ.1 sm sn a b
  let I : ℝ := ∫ t in -T..T,
    wh (Real.log (2 * (K : ℝ))) t *
      ∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ ψ : wc q,
            ‖∑ m ∈ sm, ∑ n ∈ sn,
              (a m * wi m t) *
                (b n * wi n t) * ψ.1 (m * n)‖
  let A : ℝ := ∑ m ∈ sm, ‖a m‖
  let B : ℝ := ∑ n ∈ sn, ‖b n‖
  have hraw : Real.pi * S ≤
      I + (2 * (K : ℝ) / (T * Real.log (4 / 3 : ℝ)) * A * B) *
        (Q : ℝ) ^ 2 := by
    simpa only [S, I, A, B] using
      whT
        hK Q sm sn a b hT hmPos hnPos hprod
  calc
    S ≤ (I + (2 * (K : ℝ) / (T * Real.log (4 / 3 : ℝ)) * A * B) *
        (Q : ℝ) ^ 2) / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]
      simpa only [mul_comm] using hraw
    _ = 1 / Real.pi * I +
        2 * (K : ℝ) * (Q : ℝ) ^ 2 /
            (Real.pi * Real.log (4 / 3 : ℝ) * T) * A * B := by
      have hlog : Real.log (4 / 3 : ℝ) ≠ 0 :=
        (Real.log_pos (by norm_num)).ne'
      field_simp [Real.pi_ne_zero, hT.ne', hlog]
    _ = _ := by rfl
theorem wka
    (Q m0 M n0 N : ℕ) (hM : 0 < M) (hN : 0 < N)
    (sm sn : Finset ℕ)
    (hsm : sm ⊆ Finset.Ioc m0 (m0 + M))
    (hsn : sn ⊆ Finset.Ioc n0 (n0 + N))
    (a b : ℕ → ℂ) {T : ℝ} (hT : 0 < T) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ ψ : wc q,
          wK
            ((m0 + M) * (n0 + N)) q ψ.1 sm sn a b) ≤
      1 / Real.pi *
        (∫ t in -T..T,
          wh
              (Real.log (2 * (((m0 + M) * (n0 + N) : ℕ) : ℝ))) t *
            ∑ q ∈ Finset.Ioc 0 Q,
              (q : ℝ) / (q.totient : ℝ) *
                ∑ ψ : wc q,
                  ‖∑ m ∈ sm, ∑ n ∈ sn,
                    (a m * wi m t) *
                      (b n * wi n t) * ψ.1 (m * n)‖) +
      2 * (((m0 + M) * (n0 + N) : ℕ) : ℝ) * (Q : ℝ) ^ 2 /
          (Real.pi * Real.log (4 / 3 : ℝ) * T) *
        (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖) := by
  have hmUpperPos : 0 < m0 + M := by omega
  have hnUpperPos : 0 < n0 + N := by omega
  have hK : 0 < (m0 + M) * (n0 + N) :=
    Nat.mul_pos hmUpperPos hnUpperPos
  have hmPos : ∀ m ∈ sm, 0 < m := by
    intro m hm
    have hmBounds := Finset.mem_Ioc.mp (hsm hm)
    omega
  have hnPos : ∀ n ∈ sn, 0 < n := by
    intro n hn
    have hnBounds := Finset.mem_Ioc.mp (hsn hn)
    omega
  have hprod :
      ∀ m ∈ sm, ∀ n ∈ sn, m * n ≤ (m0 + M) * (n0 + N) := by
    intro m hm n hn
    exact Nat.mul_le_mul
      (Finset.mem_Ioc.mp (hsm hm)).2
      (Finset.mem_Ioc.mp (hsn hn)).2
  exact wjZ
    hK Q sm sn a b hT hmPos hnPos hprod
end
end wa.wb
end

-- PerronEnvelopeIntegral
section
open MeasureTheory
open scoped Interval
namespace wa.wb
noncomputable section
theorem whM (B t : ℝ) :
    0 ≤ wh B t := by
  simp only [wh]
  split_ifs
  · positivity
  · exact inv_nonneg.mpr (le_max_of_le_left (abs_nonneg t))
theorem wfL
    {B T : ℝ} (hB : 0 < B) (hT : 0 < T) (hBT : 1 ≤ T * B) :
    (∫ t in -T..T, wh B t) =
      2 * Real.log (Real.exp 1 * T * B) := by
  have hinvT : B⁻¹ ≤ T := (inv_le_iff_one_le_mul₀ hB).2 hBT
  have hcont : Continuous (wh B) := wcm hB.le
  have hzeroInv : (∫ t in 0..B⁻¹, wh B t) = 1 := by
    rw [intervalIntegral.integral_congr (f := wh B)
      (g := fun _ ↦ B)]
    · simp [hB.ne']
    · intro t ht
      rw [Set.uIcc_of_le (inv_nonneg.mpr hB.le)] at ht
      rw [wh, if_neg hB.ne', abs_of_nonneg ht.1,
        max_eq_right ht.2, inv_inv]
  have hinvTop : (∫ t in B⁻¹..T, wh B t) =
      Real.log (T * B) := by
    rw [intervalIntegral.integral_congr (f := wh B)
      (g := fun t ↦ t⁻¹)]
    · rw [integral_inv_of_pos (inv_pos.mpr hB) hT]
      congr 1
      field_simp
    · intro t ht
      rw [Set.uIcc_of_le hinvT] at ht
      have ht0 : 0 ≤ t := (inv_pos.mpr hB).le.trans ht.1
      rw [wh, if_neg hB.ne', abs_of_nonneg ht0,
        max_eq_left ht.1]
  have hzeroTop : (∫ t in 0..T, wh B t) =
      1 + Real.log (T * B) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
      hzeroInv, hinvTop]
  have hneg : (∫ t in -T..0, wh B t) =
      ∫ t in 0..T, wh B t := by
    calc
      (∫ t in -T..0, wh B t) =
          ∫ t in 0..T, wh B (-t) := by
            symm
            have h := intervalIntegral.integral_comp_neg
              (a := 0) (b := T) (f := wh B)
            rw [neg_zero] at h
            exact h
      _ = ∫ t in 0..T, wh B t := by
        apply intervalIntegral.integral_congr
        intro t _ht
        simp [wh]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
    hneg, hzeroTop]
  have hTB : T * B ≠ 0 := mul_ne_zero hT.ne' hB.ne'
  rw [show Real.exp 1 * T * B = Real.exp 1 * (T * B) by ring,
    Real.log_mul (Real.exp_ne_zero 1) hTB, Real.log_exp]
  ring
end
end wa.wb
end

-- MaximalBilinearLargeSieve
section
open MeasureTheory
open scoped Interval BigOperators
namespace wa.wb
noncomputable section
theorem wkd
    (Q m0 M n0 N : ℕ) (sm sn : Finset ℕ)
    (hsm : sm ⊆ Finset.Ioc m0 (m0 + M))
    (hsn : sn ⊆ Finset.Ioc n0 (n0 + N))
    (a b : ℕ → ℂ) (t : ℝ) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ psi : wc q,
          ‖∑ m ∈ sm, ∑ n ∈ sn,
            (a m * wi m t) *
              (b n * wi n t) * psi.1 (m * n)‖) ≤
      Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
        Real.sqrt ((N : ℝ) + (Q : ℝ) ^ 2) *
        Real.sqrt (∑ m ∈ sm, ‖a m‖ ^ 2) *
        Real.sqrt (∑ n ∈ sn, ‖b n‖ ^ 2) := by
  have hnorm (n : ℕ) : ‖wi n t‖ = 1 := by
    unfold wi
    have hphase : -Complex.I * ((t * Real.log (n : ℝ) : ℝ) : ℂ) =
        ((-(t * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hphase, Complex.norm_exp_ofReal_mul_I]
  simpa only [norm_mul, hnorm, mul_one] using
    wke
      Q m0 M n0 N sm sn hsm hsn
        (fun m ↦ a m * wi m t)
        (fun n ↦ b n * wi n t)
private theorem wee
    {m0 M : ℕ} (s : Finset ℕ)
    (hs : s ⊆ Finset.Ioc m0 (m0 + M)) (a : ℕ → ℂ) :
    (∑ x ∈ s, ‖a x‖) ≤
      Real.sqrt (M : ℝ) * Real.sqrt (∑ x ∈ s, ‖a x‖ ^ 2) := by
  have hcardNat : s.card ≤ M := by
    have h := Finset.card_le_card hs
    simpa only [Nat.card_Ioc, Nat.add_sub_cancel_left] using h
  have hcardReal : (s.card : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hcardNat
  have hsum : (∑ x ∈ s, ‖a x‖) ≤
      Real.sqrt (s.card : ℝ) * Real.sqrt (∑ x ∈ s, ‖a x‖ ^ 2) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt s
      (fun x ↦ ‖a x‖) (fun _x ↦ (1 : ℝ))
    simpa only [mul_one, one_pow, Finset.sum_const_zero, Finset.sum_const,
      nsmul_eq_mul, mul_comm] using h
  exact hsum.trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hcardReal)
      (Real.sqrt_nonneg _))
private theorem wiv
    (M N Q : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N) (hQ : 0 ≤ Q) :
    Q ^ 2 ≤ Real.sqrt (M + Q ^ 2) * Real.sqrt (N + Q ^ 2) := by
  have hQM : Q ≤ Real.sqrt (M + Q ^ 2) := by
    rw [Real.le_sqrt hQ (by positivity)]
    linarith
  have hQN : Q ≤ Real.sqrt (N + Q ^ 2) := by
    rw [Real.le_sqrt hQ (by positivity)]
    linarith
  simpa only [pow_two] using
    mul_le_mul hQM hQN hQ (Real.sqrt_nonneg _)
private theorem wiz
    (m0 M n0 N : ℕ) :
    Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) ≤
      Real.sqrt (((m0 + M) * (n0 + N) : ℕ) : ℝ) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg M)]
  apply Real.sqrt_le_sqrt
  norm_cast
  exact Nat.mul_le_mul (by omega) (by omega)
noncomputable def wn : ℝ :=
  2 / Real.pi *
    (2 + Real.log (Real.log 2 / Real.log (4 / 3 : ℝ))) /
      Real.log 2
noncomputable def wV (P : ℝ) : ℝ :=
  P * Real.sqrt P / Real.log (4 / 3 : ℝ)
theorem wcL
    {P : ℝ} (hP : 1 ≤ P) :
    0 < wV P := by
  unfold wV
  positivity
theorem whz
    {P : ℝ} (hP : 1 ≤ P) :
    1 ≤ wV P * Real.log (2 * P) := by
  have hc : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hsqrt : 1 ≤ Real.sqrt P := Real.one_le_sqrt.mpr hP
  have hscale : 1 ≤ P * Real.sqrt P := by
    simpa using mul_le_mul hP hsqrt (by norm_num : (0 : ℝ) ≤ 1) (by linarith)
  have harg : (4 / 3 : ℝ) ≤ 2 * P := by nlinarith
  have hlog : Real.log (4 / 3 : ℝ) ≤ Real.log (2 * P) :=
    Real.log_le_log (by norm_num) harg
  have hratio : 1 ≤ Real.log (2 * P) / Real.log (4 / 3 : ℝ) :=
    (le_div_iff₀ hc).2 (by simpa using hlog)
  unfold wV
  calc
    P * Real.sqrt P / Real.log (4 / 3 : ℝ) * Real.log (2 * P) =
        (P * Real.sqrt P) *
          (Real.log (2 * P) / Real.log (4 / 3 : ℝ)) := by ring
    _ ≥ 1 * 1 := mul_le_mul hscale hratio (by norm_num) (by positivity)
    _ = 1 := one_mul 1
private theorem wfS
    {A l x : ℝ} (hl : 0 < l) (hlx : l ≤ x)
    (hA : 1 ≤ A + Real.log l) :
    (A + Real.log x) / x ≤ (A + Real.log l) / l := by
  have hx : 0 < x := hl.trans_le hlx
  have hlog : Real.log x - Real.log l ≤ x / l - 1 := by
    rw [← Real.log_div hx.ne' hl.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hx hl)
  have hlog' : l * (Real.log x - Real.log l) ≤ x - l := by
    calc
      l * (Real.log x - Real.log l) ≤ l * (x / l - 1) :=
        mul_le_mul_of_nonneg_left hlog hl.le
      _ = x - l := by field_simp
  have hdelta : 0 ≤ x - l := sub_nonneg.mpr hlx
  have hdelta' : x - l ≤ (x - l) * (A + Real.log l) :=
    le_mul_of_one_le_right hdelta hA
  rw [div_le_div_iff₀ hx hl]
  calc
    (A + Real.log x) * l =
        (A + Real.log l) * l + l * (Real.log x - Real.log l) := by ring
    _ ≤ (A + Real.log l) * l + (x - l) := by gcongr
    _ ≤ (A + Real.log l) * l + (x - l) * (A + Real.log l) := by gcongr
    _ = (A + Real.log l) * x := by ring
private theorem whG :
    1 ≤
      (2 - (3 / 2 : ℝ) * Real.log 2 - Real.log (Real.log (4 / 3 : ℝ))) +
        Real.log (Real.log 2) := by
  have hc : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htwoc : 2 * Real.log (4 / 3 : ℝ) ≤ Real.log 2 := by
    calc
      2 * Real.log (4 / 3 : ℝ) = Real.log ((4 / 3 : ℝ) ^ 2) := by
        rw [Real.log_pow]
        norm_num
      _ ≤ Real.log 2 := Real.log_le_log (by positivity) (by norm_num)
  have hratio : (2 : ℝ) ≤ Real.log 2 / Real.log (4 / 3 : ℝ) := by
    rw [le_div_iff₀ hc]
    exact htwoc
  have hlogratio : Real.log 2 ≤
      Real.log (Real.log 2 / Real.log (4 / 3 : ℝ)) :=
    Real.log_le_log (by norm_num) hratio
  have hl_one : Real.log 2 ≤ 1 := by
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    1 ≤ 2 - (3 / 2 : ℝ) * Real.log 2 + Real.log 2 := by linarith
    _ ≤ 2 - (3 / 2 : ℝ) * Real.log 2 +
        Real.log (Real.log 2 / Real.log (4 / 3 : ℝ)) := by linarith
    _ = (2 - (3 / 2 : ℝ) * Real.log 2 -
          Real.log (Real.log (4 / 3 : ℝ))) +
        Real.log (Real.log 2) := by
      rw [Real.log_div hl.ne' hc.ne']
      ring
theorem weG
    {P : ℝ} (hP : 1 ≤ P) :
    2 / Real.pi *
        (Real.log
            (Real.exp 1 * wV P *
              Real.log (2 * P)) +
          P * Real.sqrt P /
            (Real.log (4 / 3 : ℝ) * wV P)) /
        Real.log (2 * P) ≤
      wn := by
  let c : ℝ := Real.log (4 / 3 : ℝ)
  let l : ℝ := Real.log 2
  let x : ℝ := Real.log (2 * P)
  let A : ℝ := 2 - (3 / 2 : ℝ) * l - Real.log c
  have hPpos : 0 < P := zero_lt_one.trans_le hP
  have hsqrt : 0 < Real.sqrt P := Real.sqrt_pos.2 hPpos
  have hc : 0 < c := Real.log_pos (by norm_num)
  have hl : 0 < l := Real.log_pos (by norm_num)
  have htwoP : (2 : ℝ) ≤ 2 * P := by nlinarith
  have hx : 0 < x := Real.log_pos (by nlinarith)
  have hlx : l ≤ x := Real.log_le_log (by norm_num) htwoP
  have hlogP : x = l + Real.log P := by
    dsimp only [x, l]
    rw [Real.log_mul (by norm_num) hPpos.ne']
  have hsecond :
      P * Real.sqrt P /
          (c * wV P) = 1 := by
    dsimp only [wV, c]
    field_simp
  have hlogTime :
      Real.log (wV P) =
        Real.log P + Real.log (Real.sqrt P) - Real.log c := by
    rw [wV,
      Real.log_div (mul_ne_zero hPpos.ne' hsqrt.ne') hc.ne',
      Real.log_mul hPpos.ne' hsqrt.ne']
  have hlogArg :
      Real.log (Real.exp 1 * wV P * x) =
        1 + (3 / 2 : ℝ) * Real.log P - Real.log c + Real.log x := by
    rw [show Real.exp 1 * wV P * x =
        Real.exp 1 * (wV P * x) by ring,
      Real.log_mul (Real.exp_ne_zero 1)
        (mul_ne_zero (wcL hP).ne' hx.ne'),
      Real.log_exp,
      Real.log_mul (wcL hP).ne' hx.ne', hlogTime,
      Real.log_sqrt hPpos.le]
    ring
  have hnorm :
      Real.log (Real.exp 1 * wV P * x) +
          P * Real.sqrt P /
            (c * wV P) =
        (3 / 2 : ℝ) * x + A + Real.log x := by
    rw [hlogArg, hsecond]
    dsimp only [A]
    rw [hlogP]
    ring
  have hA : 1 ≤ A + Real.log l := by
    simpa only [A, l, c] using whG
  have hmain : (A + Real.log x) / x ≤ (A + Real.log l) / l :=
    wfS hl hlx hA
  unfold wn
  change 2 / Real.pi *
      (Real.log (Real.exp 1 * wV P * x) +
        P * Real.sqrt P / (c * wV P)) / x ≤ _
  rw [hnorm]
  calc
    2 / Real.pi * ((3 / 2 : ℝ) * x + A + Real.log x) / x =
        2 / Real.pi * ((3 / 2 : ℝ) + (A + Real.log x) / x) := by
      field_simp
      ring
    _ ≤ 2 / Real.pi * ((3 / 2 : ℝ) + (A + Real.log l) / l) := by
      gcongr
    _ = 2 / Real.pi *
        (2 + Real.log (Real.log 2 / Real.log (4 / 3 : ℝ))) /
          Real.log 2 := by
      dsimp only [A, l, c]
      rw [Real.log_div hl.ne' hc.ne']
      field_simp
      ring
theorem wkb
    (Q m0 M n0 N : ℕ) (hM : 0 < M) (hN : 0 < N)
    (sm sn : Finset ℕ)
    (hsm : sm ⊆ Finset.Ioc m0 (m0 + M))
    (hsn : sn ⊆ Finset.Ioc n0 (n0 + N))
    (a b : ℕ → ℂ) {T : ℝ} (hT : 0 < T)
    (hregime :
      1 ≤ T * Real.log
        (2 * (((m0 + M) * (n0 + N) : ℕ) : ℝ))) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ psi : wc q,
          wK
            ((m0 + M) * (n0 + N)) q psi.1 sm sn a b) ≤
      (Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
        Real.sqrt ((N : ℝ) + (Q : ℝ) ^ 2) *
        Real.sqrt (∑ m ∈ sm, ‖a m‖ ^ 2) *
        Real.sqrt (∑ n ∈ sn, ‖b n‖ ^ 2)) *
      (2 / Real.pi * Real.log
          (Real.exp 1 * T *
            Real.log
              (2 * (((m0 + M) * (n0 + N) : ℕ) : ℝ))) +
        2 * (((m0 + M) * (n0 + N) : ℕ) : ℝ) *
            Real.sqrt (((m0 + M) * (n0 + N) : ℕ) : ℝ) /
          (Real.pi * Real.log (4 / 3 : ℝ) * T)) := by
  let K : ℕ := (m0 + M) * (n0 + N)
  let P : ℝ := (K : ℝ)
  let B : ℝ := Real.log (2 * P)
  let D : ℝ := Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
    Real.sqrt ((N : ℝ) + (Q : ℝ) ^ 2)
  let EA : ℝ := Real.sqrt (∑ m ∈ sm, ‖a m‖ ^ 2)
  let EB : ℝ := Real.sqrt (∑ n ∈ sn, ‖b n‖ ^ 2)
  let G : ℝ := D * EA * EB
  let LA : ℝ := ∑ m ∈ sm, ‖a m‖
  let LB : ℝ := ∑ n ∈ sn, ‖b n‖
  let S : ℝ → ℝ := fun t ↦
    ∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ psi : wc q,
          ‖∑ m ∈ sm, ∑ n ∈ sn,
            (a m * wi m t) *
              (b n * wi n t) * psi.1 (m * n)‖
  let I : ℝ := ∫ t in -T..T, wh B t * S t
  let L : ℝ := ∑ q ∈ Finset.Ioc 0 Q,
    (q : ℝ) / (q.totient : ℝ) *
      ∑ psi : wc q,
        wK K q psi.1 sm sn a b
  have hK : 0 < K := by
    exact Nat.mul_pos (by omega) (by omega)
  have hP : 1 ≤ P := by
    dsimp only [P]
    exact_mod_cast hK
  have hB : 0 < B := by
    dsimp only [B]
    exact Real.log_pos (by nlinarith)
  have hS : Continuous S := by
    dsimp only [S, wi]
    fun_prop
  have hphase (t : ℝ) : S t ≤ G := by
    simpa only [S, G, D, EA, EB] using
      wkd
        Q m0 M n0 N sm sn hsm hsn a b t
  have hI : I ≤ 2 * Real.log (Real.exp 1 * T * B) * G := by
    have hf : IntervalIntegrable (fun t ↦ wh B t * S t)
        volume (-T) T :=
      ((wcm hB.le).mul hS).intervalIntegrable _ _
    have hg : IntervalIntegrable (fun t ↦ wh B t * G)
        volume (-T) T :=
      ((wcm hB.le).mul continuous_const).intervalIntegrable _ _
    calc
      I ≤ ∫ t in -T..T, wh B t * G := by
        dsimp only [I]
        exact intervalIntegral.integral_mono_on (by linarith) hf hg
          (fun t _ht ↦ mul_le_mul_of_nonneg_left (hphase t)
            (whM B t))
      _ = (∫ t in -T..T, wh B t) * G := by
        rw [intervalIntegral.integral_mul_const]
      _ = 2 * Real.log (Real.exp 1 * T * B) * G := by
        rw [wfL hB hT]
        simpa only [B, P, K] using hregime
  have hbase : L ≤
      1 / Real.pi * I +
        2 * P * (Q : ℝ) ^ 2 /
            (Real.pi * Real.log (4 / 3 : ℝ) * T) * LA * LB := by
    simpa only [L, I, S, B, P, K, LA, LB] using
      wka
        Q m0 M n0 N hM hN sm sn hsm hsn a b hT
  have hmain : 1 / Real.pi * I ≤
      G * (2 / Real.pi * Real.log (Real.exp 1 * T * B)) := by
    calc
      1 / Real.pi * I ≤
          1 / Real.pi *
            (2 * Real.log (Real.exp 1 * T * B) * G) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
      _ = G * (2 / Real.pi * Real.log (Real.exp 1 * T * B)) := by ring
  have hLA : LA ≤ Real.sqrt (M : ℝ) * EA := by
    simpa only [LA, EA] using
      wee sm hsm a
  have hLB : LB ≤ Real.sqrt (N : ℝ) * EB := by
    simpa only [LB, EB] using
      wee sn hsn b
  have hQL : (Q : ℝ) ^ 2 ≤ D := by
    simpa only [D] using wiv
      (M : ℝ) (N : ℝ) (Q : ℝ) (by positivity) (by positivity) (by positivity)
  have hspan : Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) ≤ Real.sqrt P := by
    simpa only [P, K] using wiz m0 M n0 N
  have hLALB : LA * LB ≤
      Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) * EA * EB := by
    calc
      LA * LB ≤ (Real.sqrt (M : ℝ) * EA) *
          (Real.sqrt (N : ℝ) * EB) :=
        mul_le_mul hLA hLB (by positivity) (by positivity)
      _ = Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) * EA * EB := by ring
  have hcore : (Q : ℝ) ^ 2 * LA * LB ≤ D * Real.sqrt P * EA * EB := by
    calc
      (Q : ℝ) ^ 2 * LA * LB ≤ D *
          (Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) * EA * EB) := by
        calc
          (Q : ℝ) ^ 2 * LA * LB = (Q : ℝ) ^ 2 * (LA * LB) := by ring
          _ ≤ D * (Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) * EA * EB) :=
            mul_le_mul hQL hLALB (by positivity) (by positivity)
      _ ≤ D * (Real.sqrt P * EA * EB) := by gcongr
      _ = D * Real.sqrt P * EA * EB := by ring
  have herror :
      2 * P * (Q : ℝ) ^ 2 /
            (Real.pi * Real.log (4 / 3 : ℝ) * T) * LA * LB ≤
        G * (2 * P * Real.sqrt P /
          (Real.pi * Real.log (4 / 3 : ℝ) * T)) := by
    have hc : 0 ≤ 2 * P /
        (Real.pi * Real.log (4 / 3 : ℝ) * T) := by positivity
    calc
      2 * P * (Q : ℝ) ^ 2 /
            (Real.pi * Real.log (4 / 3 : ℝ) * T) * LA * LB =
          (2 * P / (Real.pi * Real.log (4 / 3 : ℝ) * T)) *
            ((Q : ℝ) ^ 2 * LA * LB) := by ring
      _ ≤ (2 * P / (Real.pi * Real.log (4 / 3 : ℝ) * T)) *
          (D * Real.sqrt P * EA * EB) :=
        mul_le_mul_of_nonneg_left hcore hc
      _ = G * (2 * P * Real.sqrt P /
          (Real.pi * Real.log (4 / 3 : ℝ) * T)) := by
        dsimp only [G]
        ring
  change L ≤ G *
    (2 / Real.pi * Real.log (Real.exp 1 * T * B) +
      2 * P * Real.sqrt P /
        (Real.pi * Real.log (4 / 3 : ℝ) * T))
  calc
    L ≤ 1 / Real.pi * I +
        2 * P * (Q : ℝ) ^ 2 /
          (Real.pi * Real.log (4 / 3 : ℝ) * T) * LA * LB := hbase
    _ ≤ G * (2 / Real.pi * Real.log (Real.exp 1 * T * B)) +
        G * (2 * P * Real.sqrt P /
          (Real.pi * Real.log (4 / 3 : ℝ) * T)) := add_le_add hmain herror
    _ = G *
        (2 / Real.pi * Real.log (Real.exp 1 * T * B) +
          2 * P * Real.sqrt P /
            (Real.pi * Real.log (4 / 3 : ℝ) * T)) := by ring
end
end wa.wb
end

-- MaximalBilinearConclusion
section
open scoped BigOperators
namespace wa.wb
noncomputable section
theorem wbH : 0 < wn := by
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogFourThirds : 0 < Real.log (4 / 3 : ℝ) :=
    Real.log_pos (by norm_num)
  have hlogCompare : Real.log (4 / 3 : ℝ) < Real.log 2 :=
    Real.strictMonoOn_log (by norm_num) (by norm_num) (by norm_num)
  have hratio : 1 < Real.log 2 / Real.log (4 / 3 : ℝ) :=
    (one_lt_div hlogFourThirds).2 hlogCompare
  have hlogRatio : 0 <
      Real.log (Real.log 2 / Real.log (4 / 3 : ℝ)) :=
    Real.log_pos hratio
  unfold wn
  positivity
theorem wej
    (Q m0 M n0 N : ℕ) (hM : 0 < M) (hN : 0 < N)
    (sm sn : Finset ℕ)
    (hsm : sm ⊆ Finset.Ioc m0 (m0 + M))
    (hsn : sn ⊆ Finset.Ioc n0 (n0 + N))
    (a b : ℕ → ℂ) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ psi : wc q,
          wK
            ((m0 + M) * (n0 + N)) q psi.1 sm sn a b) ≤
      wn *
        Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
        Real.sqrt ((N : ℝ) + (Q : ℝ) ^ 2) *
        Real.sqrt (∑ m ∈ sm, ‖a m‖ ^ 2) *
        Real.sqrt (∑ n ∈ sn, ‖b n‖ ^ 2) *
        Real.log
          (2 * (((m0 + M) * (n0 + N) : ℕ) : ℝ)) := by
  let K : ℕ := (m0 + M) * (n0 + N)
  let P : ℝ := (K : ℝ)
  let B : ℝ := Real.log (2 * P)
  let T : ℝ := wV P
  let G : ℝ := Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
    Real.sqrt ((N : ℝ) + (Q : ℝ) ^ 2) *
    Real.sqrt (∑ m ∈ sm, ‖a m‖ ^ 2) *
    Real.sqrt (∑ n ∈ sn, ‖b n‖ ^ 2)
  let L : ℝ := ∑ q ∈ Finset.Ioc 0 Q,
    (q : ℝ) / (q.totient : ℝ) *
      ∑ psi : wc q,
        wK K q psi.1 sm sn a b
  have hK : 0 < K := Nat.mul_pos (by omega) (by omega)
  have hP : 1 ≤ P := by
    dsimp only [P]
    exact_mod_cast hK
  have hB : 0 < B := by
    dsimp only [B]
    exact Real.log_pos (by nlinarith)
  have hT : 0 < T := by
    exact wcL hP
  have hregime : 1 ≤ T * B := by
    exact whz hP
  have hpre :=
    wkb
      Q m0 M n0 N hM hN sm sn hsm hsn a b hT hregime
  change L ≤ G *
    (2 / Real.pi * Real.log (Real.exp 1 * T * B) +
      2 * P * Real.sqrt P /
        (Real.pi * Real.log (4 / 3 : ℝ) * T)) at hpre
  have heq := weG hP
  change 2 / Real.pi *
      (Real.log (Real.exp 1 * T * B) +
        P * Real.sqrt P / (Real.log (4 / 3 : ℝ) * T)) / B ≤
    wn at heq
  have hraw := (div_le_iff₀ hB).mp heq
  have hcoefficient :
      2 / Real.pi * Real.log (Real.exp 1 * T * B) +
          2 * P * Real.sqrt P /
            (Real.pi * Real.log (4 / 3 : ℝ) * T) ≤
        wn * B := by
    calc
      2 / Real.pi * Real.log (Real.exp 1 * T * B) +
          2 * P * Real.sqrt P /
            (Real.pi * Real.log (4 / 3 : ℝ) * T) =
          2 / Real.pi *
            (Real.log (Real.exp 1 * T * B) +
              P * Real.sqrt P /
                (Real.log (4 / 3 : ℝ) * T)) := by ring
      _ ≤ wn * B := hraw
  have hfinal : L ≤ wn * G * B := by
    calc
      L ≤ G *
          (2 / Real.pi * Real.log (Real.exp 1 * T * B) +
            2 * P * Real.sqrt P /
              (Real.pi * Real.log (4 / 3 : ℝ) * T)) := hpre
      _ ≤ G * (wn * B) :=
        mul_le_mul_of_nonneg_left hcoefficient (by positivity)
      _ = wn * G * B := by ring
  simpa only [L, G, B, P, K, mul_assoc] using hfinal
end
end wa.wb
end

-- Dyadic
section
namespace wa.wb
open scoped BigOperators
def wv (alpha : ℕ) : Finset ℕ :=
  Finset.Ioc (2 ^ alpha) (2 ^ (alpha + 1))
def wL (X : ℕ) : Finset ℕ :=
  Finset.range (Nat.log 2 X + 1)
theorem wcC
    {t alpha : ℕ} (ht : 2 ≤ t) :
    t ∈ wv alpha ↔ Nat.log 2 (t - 1) = alpha := by
  rw [wv, Finset.mem_Ioc]
  constructor
  · intro hblock
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · omega
    · omega
  · intro hlog
    have htPred : t - 1 ≠ 0 := by omega
    have hlower := Nat.pow_log_le_self 2 htPred
    have hupper := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (t - 1)
    rw [hlog] at hlower hupper
    constructor
    · omega
    · simpa only [Nat.succ_eq_add_one] using (show t ≤ 2 ^ alpha.succ by omega)
theorem wea
    {A : Type*} [AddCommMonoid A] {X : ℕ}
    (s : Finset ℕ) (hs : ∀ t ∈ s, 2 ≤ t ∧ t ≤ X)
    (f : ℕ → A) :
    (∑ t ∈ s, f t) =
      ∑ alpha ∈ wL X,
        ∑ t ∈ s.filter (fun t ↦ t ∈ wv alpha), f t := by
  let exponent : ℕ → ℕ := fun t ↦ Nat.log 2 (t - 1)
  have hmaps : ∀ t ∈ s, exponent t ∈ wL X := by
    intro t ht
    rw [wL, Finset.mem_range]
    have htX := (hs t ht).2
    have hlog : Nat.log 2 (t - 1) ≤ Nat.log 2 X :=
      Nat.log_mono_right (by omega)
    exact Nat.lt_succ_of_le hlog
  have hfiber (alpha : ℕ) :
      s.filter (fun t ↦ t ∈ wv alpha) =
        s.filter (fun t ↦ exponent t = alpha) := by
    ext t
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨ht, hblock⟩
      exact ⟨ht, (wcC (hs t ht).1).mp hblock⟩
    · rintro ⟨ht, hlog⟩
      exact ⟨ht, (wcC (hs t ht).1).mpr hlog⟩
  symm
  calc
    (∑ alpha ∈ wL X,
        ∑ t ∈ s.filter (fun t ↦ t ∈ wv alpha), f t) =
        ∑ alpha ∈ wL X,
          ∑ t ∈ s.filter (fun t ↦ exponent t = alpha), f t := by
      apply Finset.sum_congr rfl
      intro alpha _halpha
      rw [hfiber]
    _ = ∑ t ∈ s, f t :=
      Finset.sum_fiberwise_of_maps_to hmaps f
theorem wdl
    {X : ℕ} (hX : 0 < X) :
    ((wL X).card : ℝ) ≤
      Real.log (2 * (X : ℝ)) / Real.log 2 := by
  have hpowNat : 2 ^ (Nat.log 2 X + 1) ≤ 2 * X := by
    calc
      2 ^ (Nat.log 2 X + 1) = 2 ^ Nat.log 2 X * 2 := by rw [pow_succ]
      _ ≤ X * 2 := Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 hX.ne')
      _ = 2 * X := Nat.mul_comm X 2
  have hpowReal :
      (2 : ℝ) ^ (Nat.log 2 X + 1) ≤ 2 * (X : ℝ) := by
    exact_mod_cast hpowNat
  have hlog := Real.log_le_log
    (pow_pos (by norm_num : (0 : ℝ) < 2) (Nat.log 2 X + 1)) hpowReal
  rw [Real.log_pow] at hlog
  rw [wL, Finset.card_range]
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).2 hlog
end wa.wb
end

-- VaughanThirdTermLargeDyadic
section
namespace wa.wb
open scoped BigOperators
noncomputable section
def wT
  (U V : ℝ) (x : ℕ) : Finset ℕ :=
  (wL ⌊U * V⌋₊).filter (fun alpha ↦
    let M : ℕ := 2 ^ alpha
    U / 2 < (M : ℝ) ∧ (M : ℝ) ≤ U * V ∧ M < x)
def wZ
    (U V : ℝ) (x alpha : ℕ) : Finset ℕ :=
  wbe U V x ∩ wv alpha
def wbG
    (x alpha : ℕ) : Finset ℕ :=
  Finset.Icc 1 (x / 2 ^ alpha)
def wbU
    (U V : ℝ) (x y q alpha : ℕ)
    (chi : DirichletCharacter ℂ q) : ℂ :=
  wbV y q chi
    (wZ U V x alpha)
    (wbG x alpha)
    (fun t ↦ ((wl U V t : ℝ) : ℂ))
    (fun _ ↦ 1)
theorem weS
    {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V) (x : ℕ) :
    ((wT U V x).card : ℝ) ≤
      Real.log (2 * U * V) / Real.log 2 := by
  have hUnonneg : 0 ≤ U := zero_le_one.trans hU
  have hUV : 1 ≤ U * V := by
    calc
      1 ≤ U := hU
      _ = U * 1 := (mul_one U).symm
      _ ≤ U * V := mul_le_mul_of_nonneg_left hV hUnonneg
  have hfloorPos : 0 < ⌊U * V⌋₊ := Nat.floor_pos.mpr hUV
  have hfloorLe : (⌊U * V⌋₊ : ℝ) ≤ U * V :=
    Nat.floor_le (zero_le_one.trans hUV)
  calc
    ((wT U V x).card : ℝ) ≤
        ((wL ⌊U * V⌋₊).card : ℝ) := by
      rw [wT]
      exact_mod_cast Finset.card_filter_le
        (wL ⌊U * V⌋₊) _
    _ ≤ Real.log (2 * (⌊U * V⌋₊ : ℝ)) / Real.log 2 :=
      wdl hfloorPos
    _ ≤ Real.log (2 * U * V) / Real.log 2 := by
      apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
      apply Real.log_le_log (by positivity)
      calc
        2 * (⌊U * V⌋₊ : ℝ) ≤ 2 * (U * V) :=
          mul_le_mul_of_nonneg_left hfloorLe (by norm_num)
        _ = 2 * U * V := by ring
theorem wkZ
    {U V : ℝ} (hU : 1 ≤ U) (_hV : 1 ≤ V)
    {x y q : ℕ} (hy : y ≤ x)
    (chi : DirichletCharacter ℂ q) :
    wbu U V y q chi =
      ∑ alpha ∈ wT U V x,
        wbU U V x y q alpha chi := by
  let f : ℕ → ℂ := fun t ↦
    ((wl U V t : ℝ) : ℂ) * chi t *
      wm 1 (y / t) q chi
  have hsupport : ∀ t ∈ wbe U V y,
      2 ≤ t ∧ t ≤ ⌊U * V⌋₊ := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htIcc, htU, htUV⟩
    have htOneReal : (1 : ℝ) < t := hU.trans_lt htU
    have htOne : 1 < t := by exact_mod_cast htOneReal
    exact ⟨by omega, Nat.le_floor htUV⟩
  have hactive_of_mem {alpha t : ℕ}
      (ht : t ∈ wbe U V y)
      (htBlock : t ∈ wv alpha) :
      alpha ∈ wT U V x := by
    rcases Finset.mem_filter.mp ht with ⟨htIcc, htU, htUV⟩
    have htTwo := (hsupport t ht).1
    have htFloor := (hsupport t ht).2
    have hlog := (wcC htTwo).mp htBlock
    have hpredLe : t - 1 ≤ ⌊U * V⌋₊ := by omega
    have hlogLe : Nat.log 2 (t - 1) ≤ Nat.log 2 ⌊U * V⌋₊ :=
      Nat.log_mono_right hpredLe
    have halphaRange : alpha ∈ wL ⌊U * V⌋₊ := by
      rw [wL, Finset.mem_range]
      rw [hlog] at hlogLe
      exact Nat.lt_succ_of_le hlogLe
    have htBlockBounds := Finset.mem_Ioc.mp htBlock
    have htUpper : t ≤ 2 * 2 ^ alpha := by
      simpa only [pow_succ, Nat.succ_eq_add_one, Nat.mul_comm] using
        htBlockBounds.2
    have hMltTReal : ((2 ^ alpha : ℕ) : ℝ) < t := by
      exact_mod_cast htBlockBounds.1
    have htUpperReal : (t : ℝ) ≤ 2 * (2 ^ alpha : ℕ) := by
      exact_mod_cast htUpper
    rw [wT, Finset.mem_filter]
    refine ⟨halphaRange, ?_⟩
    dsimp only
    refine ⟨by linarith, hMltTReal.le.trans htUV, ?_⟩
    exact htBlockBounds.1.trans_le ((Finset.mem_Icc.mp htIcc).2.trans hy)
  have hactiveSubset :
      wT U V x ⊆
        wL ⌊U * V⌋₊ := by
    intro alpha halpha
    exact (Finset.mem_filter.mp
      (by simpa only [wT] using halpha)).1
  have hblock_eq (alpha : ℕ) :
      (∑ t ∈ (wbe U V y).filter
          (fun t ↦ t ∈ wv alpha), f t) =
        wbU U V x y q alpha chi := by
    let M := 2 ^ alpha
    let sm := wZ U V x alpha
    let sy := (wbe U V y).filter
      (fun t ↦ t ∈ wv alpha)
    let sn := wbG x alpha
    have hsySubset : sy ⊆ sm := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htLarge, htBlock⟩
      rcases Finset.mem_filter.mp htLarge with ⟨htIcc, htCutoffs⟩
      change t ∈ wbe U V x ∩ wv alpha
      rw [Finset.mem_inter]
      refine ⟨Finset.mem_filter.mpr ⟨?_, htCutoffs⟩, htBlock⟩
      exact Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp htIcc).1, (Finset.mem_Icc.mp htIcc).2.trans hy⟩
    have hinner (t : ℕ) (ht : t ∈ sm) :
        sn.filter (fun r ↦ t * r ≤ y) = Finset.Icc 1 (y / t) := by
      rcases Finset.mem_inter.mp
        (by simpa only [sm, wZ] using ht) with
        ⟨htLarge, htBlock⟩
      have htPos : 0 < t := (Finset.mem_Icc.mp
        (Finset.mem_filter.mp htLarge).1).1
      have hMPos : 0 < M := by
        dsimp only [M]
        positivity
      have hMltT : M < t := (Finset.mem_Ioc.mp
        (by simpa only [M, wv] using htBlock)).1
      ext r
      simp only [Finset.mem_filter, Finset.mem_Icc, sn,
        wbG]
      constructor
      · rintro ⟨⟨hrPos, _hrX⟩, htr⟩
        refine ⟨hrPos, ?_⟩
        exact (Nat.le_div_iff_mul_le htPos).mpr
          (by simpa only [Nat.mul_comm] using htr)
      · rintro ⟨hrPos, hry⟩
        have htr : t * r ≤ y := by
          simpa only [Nat.mul_comm] using
            (Nat.le_div_iff_mul_le htPos).mp hry
        have hMr : M * r ≤ x := by
          calc
            M * r ≤ t * r := Nat.mul_le_mul_right r hMltT.le
            _ ≤ y := htr
            _ ≤ x := hy
        refine ⟨⟨hrPos, ?_⟩, htr⟩
        exact (Nat.le_div_iff_mul_le hMPos).mpr
          (by simpa only [M, Nat.mul_comm] using hMr)
    have hsumInner (t : ℕ) (ht : t ∈ sm) :
        (∑ r ∈ sn.filter (fun r ↦ t * r ≤ y),
          ((wl U V t : ℝ) : ℂ) * 1 * chi (t * r)) =
          f t := by
      rw [hinner t ht]
      simp only [f, wm, mul_one, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _hr
      rw [map_mul]
      ring
    have hsumSubset :
        (∑ t ∈ sm, f t) = ∑ t ∈ sy, f t := by
      symm
      apply Finset.sum_subset hsySubset
      intro t htSm htNotSy
      rcases Finset.mem_inter.mp
        (by simpa only [sm, wZ] using htSm) with
        ⟨htLarge, htBlock⟩
      have htNotLarge : t ∉ wbe U V y := by
        intro htLargeY
        exact htNotSy (Finset.mem_filter.mpr ⟨htLargeY, htBlock⟩)
      have hyt : y < t := by
        by_contra hnot
        apply htNotLarge
        rcases Finset.mem_filter.mp htLarge with ⟨htIcc, htCutoffs⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp htIcc).1, Nat.le_of_not_gt hnot⟩, htCutoffs⟩
      simp only [f, wm, Nat.div_eq_of_lt hyt]
      simp
    symm
    calc
      wbU U V x y q alpha chi =
          ∑ t ∈ sm, ∑ r ∈ sn.filter (fun r ↦ t * r ≤ y),
            ((wl U V t : ℝ) : ℂ) * 1 * chi (t * r) := by
        rfl
      _ = ∑ t ∈ sm, f t := by
        apply Finset.sum_congr rfl
        intro t ht
        exact hsumInner t ht
      _ = ∑ t ∈ sy, f t := hsumSubset
      _ = ∑ t ∈ (wbe U V y).filter
          (fun t ↦ t ∈ wv alpha), f t := rfl
  change (∑ t ∈ wbe U V y, f t) = _
  calc
    (∑ t ∈ wbe U V y, f t) =
        ∑ alpha ∈ wL ⌊U * V⌋₊,
          ∑ t ∈ (wbe U V y).filter
            (fun t ↦ t ∈ wv alpha), f t :=
      wea (wbe U V y) hsupport f
    _ = ∑ alpha ∈ wT U V x,
        ∑ t ∈ (wbe U V y).filter
          (fun t ↦ t ∈ wv alpha), f t := by
      symm
      apply Finset.sum_subset hactiveSubset
      intro alpha halphaRange halphaNotActive
      apply Finset.sum_eq_zero
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htLarge, htBlock⟩
      exact False.elim (halphaNotActive (hactive_of_mem htLarge htBlock))
    _ = ∑ alpha ∈ wT U V x,
        wbU U V x y q alpha chi := by
      apply Finset.sum_congr rfl
      intro alpha _halpha
      exact hblock_eq alpha
end
end wa.wb
end

-- VaughanThirdTermLargeEnergy
section
namespace wa.wb
open scoped BigOperators
noncomputable section
def wbd
    (U V : ℝ) (x q alpha : ℕ)
    (chi : DirichletCharacter ℂ q) : ℝ :=
  let M := 2 ^ alpha
  let R := x / M
  wK ((M + M) * R) q chi
    (wZ U V x alpha)
    (wbG x alpha)
    (fun t ↦ ((wl U V t : ℝ) : ℂ))
    (fun _ ↦ 1)
def wbz
    (U V : ℝ) (x q : ℕ)
    (chi : DirichletCharacter ℂ q) : ℝ :=
  if hx : 1 ≤ x then
    (Finset.Icc 1 x).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hx⟩⟩
      (fun y ↦ ‖wbu U V y q chi‖)
  else 0
private theorem wfv
    {x alpha : ℕ} (hMlt : 2 ^ alpha < x) :
    x ≤ ((2 ^ alpha + 2 ^ alpha) * (x / 2 ^ alpha)) := by
  let M : ℕ := 2 ^ alpha
  have hMpos : 0 < M := by positivity
  have hRpos : 0 < x / M := Nat.div_pos hMlt.le hMpos
  have hMle : M ≤ M * (x / M) := by
    simpa using Nat.mul_le_mul_left M hRpos
  have hxlt : x < M + M * (x / M) := by
    calc
      x = x % M + M * (x / M) := (Nat.mod_add_div x M).symm
      _ < M + M * (x / M) :=
        Nat.add_lt_add_right (Nat.mod_lt x hMpos) _
  change x ≤ (M + M) * (x / M)
  calc
    x ≤ M + M * (x / M) := hxlt.le
    _ ≤ M * (x / M) + M * (x / M) :=
      Nat.add_le_add_right hMle _
    _ = (M + M) * (x / M) := (Nat.add_mul M M _).symm
private theorem whm
    {U V : ℝ} {x y q alpha : ℕ}
    (halpha : alpha ∈ wT U V x)
    (hy : y ∈ Finset.Icc 1 x)
    (chi : DirichletCharacter ℂ q) :
    ‖wbU U V x y q alpha chi‖ ≤
      wbd U V x q alpha chi := by
  have hMlt : 2 ^ alpha < x := by
    rcases Finset.mem_filter.mp halpha with ⟨_halphaRange, halphaBounds⟩
    dsimp only at halphaBounds
    exact halphaBounds.2.2
  have hyCap : y ∈
      Finset.Icc 1 ((2 ^ alpha + 2 ^ alpha) * (x / 2 ^ alpha)) :=
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hy).1,
      (Finset.mem_Icc.mp hy).2.trans
        (wfv hMlt)⟩
  simpa only [wbU,
      wbd] using
    wdD
      ((2 ^ alpha + 2 ^ alpha) * (x / 2 ^ alpha)) q chi
      (wZ U V x alpha)
      (wbG x alpha)
      (fun t ↦ ((wl U V t : ℝ) : ℂ))
      (fun _ ↦ (1 : ℂ)) hyCap
theorem wkY
    {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    {x q : ℕ} (hx : 1 ≤ x)
    (chi : DirichletCharacter ℂ q) :
    wbz U V x q chi ≤
      ∑ alpha ∈ wT U V x,
        wbd U V x q alpha chi := by
  rw [wbz, dif_pos hx]
  apply Finset.sup'_le
  intro y hy
  rw [wkZ
    hU hV (Finset.mem_Icc.mp hy).2 chi]
  calc
    ‖∑ alpha ∈ wT U V x,
        wbU U V x y q alpha chi‖ ≤
        ∑ alpha ∈ wT U V x,
          ‖wbU U V x y q alpha chi‖ :=
      norm_sum_le _ _
    _ ≤ ∑ alpha ∈ wT U V x,
        wbd U V x q alpha chi := by
      apply Finset.sum_le_sum
      intro alpha halpha
      exact whm
        halpha hy chi
theorem wjh
    (U V : ℝ) (x alpha : ℕ) :
    (∑ t ∈ wZ U V x alpha,
      ‖((wl U V t : ℝ) : ℂ)‖ ^ 2) ≤
      ((2 ^ alpha : ℕ) : ℝ) *
        (Real.log (2 * ((2 ^ alpha : ℕ) : ℝ))) ^ 2 := by
  classical
  let M : ℕ := 2 ^ alpha
  have hMpos : 0 < M := by positivity
  have hlogNonneg : 0 ≤ Real.log (2 * (M : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * M by omega))
  have hcard : (wZ U V x alpha).card ≤ M := by
    calc
      (wZ U V x alpha).card ≤
          (wv alpha).card :=
        Finset.card_le_card Finset.inter_subset_right
      _ = M := by
        rw [wv, Nat.card_Ioc, pow_succ]
        dsimp only [M]
        omega
  calc
    (∑ t ∈ wZ U V x alpha,
        ‖((wl U V t : ℝ) : ℂ)‖ ^ 2) ≤
        ∑ _t ∈ wZ U V x alpha,
          (Real.log (2 * (M : ℝ))) ^ 2 := by
      apply Finset.sum_le_sum
      intro t ht
      have htBlock := (Finset.mem_inter.mp ht).2
      have htBounds := Finset.mem_Ioc.mp (show t ∈ wv alpha from htBlock)
      have htpos : 0 < t := hMpos.trans htBounds.1
      have htUpperNat : t ≤ M + M := by
        calc
          t ≤ 2 ^ (alpha + 1) := htBounds.2
          _ = M + M := by
            rw [pow_succ]
            dsimp only [M]
            omega
      have htUpper : (t : ℝ) ≤ 2 * (M : ℝ) := by
        have htUpperNat' : t ≤ 2 * M := by omega
        exact_mod_cast htUpperNat'
      have hnorm : ‖((wl U V t : ℝ) : ℂ)‖ ≤
          Real.log (2 * (M : ℝ)) :=
        (wdJ U V t).trans
          (Real.log_le_log (by exact_mod_cast htpos) htUpper)
      exact (sq_le_sq₀ (norm_nonneg _) hlogNonneg).2 hnorm
    _ = ((wZ U V x alpha).card : ℝ) *
        (Real.log (2 * (M : ℝ))) ^ 2 := by simp
    _ ≤ (M : ℝ) * (Real.log (2 * (M : ℝ))) ^ 2 := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
    _ = ((2 ^ alpha : ℕ) : ℝ) *
        (Real.log (2 * ((2 ^ alpha : ℕ) : ℝ))) ^ 2 := by rfl
theorem wiB
    (U V : ℝ) (x alpha : ℕ) :
    Real.sqrt (∑ t ∈ wZ U V x alpha,
      ‖((wl U V t : ℝ) : ℂ)‖ ^ 2) ≤
      Real.sqrt ((2 ^ alpha : ℕ) : ℝ) *
        Real.log (2 * ((2 ^ alpha : ℕ) : ℝ)) := by
  have henergy := wjh U V x alpha
  have hlogNonneg :
      0 ≤ Real.log (2 * ((2 ^ alpha : ℕ) : ℝ)) :=
    Real.log_nonneg (by
      have hpow : (1 : ℝ) ≤ ((2 ^ alpha : ℕ) : ℝ) := by
        exact_mod_cast (by simpa using Nat.one_le_pow' alpha 1)
      nlinarith)
  calc
    Real.sqrt (∑ t ∈ wZ U V x alpha,
        ‖((wl U V t : ℝ) : ℂ)‖ ^ 2) ≤
        Real.sqrt (((2 ^ alpha : ℕ) : ℝ) *
          (Real.log (2 * ((2 ^ alpha : ℕ) : ℝ))) ^ 2) :=
      Real.sqrt_le_sqrt henergy
    _ = Real.sqrt ((2 ^ alpha : ℕ) : ℝ) *
        Real.log (2 * ((2 ^ alpha : ℕ) : ℝ)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs,
        abs_of_nonneg hlogNonneg]
end
end wa.wb
end

-- VaughanFourthCoefficient
section
namespace wa.wb
open scoped BigOperators
noncomputable def wo (V : ℝ) (k : ℕ) : ℝ :=
  ∑ d ∈ k.divisors.filter (fun d : ℕ => (d : ℝ) ≤ V),
    ((ArithmeticFunction.moebius d : ℤ) : ℝ)
end wa.wb
end

-- VaughanFourthTermReindex
section
namespace wa.wb
open scoped BigOperators
noncomputable section
def wcs (U V : ℝ) (y : ℕ) : Finset (ℕ × ℕ) :=
  (wbr y).filter (fun mk ↦
    U < (mk.1 : ℝ) ∧ V < (mk.2 : ℝ))
private theorem wgd
    {y : ℕ} (p : ℕ × ℕ) :
    p ∈ wbr y ↔
      p.1 ∈ Finset.Icc 1 y ∧ p.2 ∈ Finset.Icc 1 (y / p.1) := by
  constructor
  · intro hp
    rcases Finset.mem_filter.mp hp with ⟨hp, hprod⟩
    rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
    rw [Finset.mem_Ioc] at hp₁ hp₂
    exact ⟨Finset.mem_Icc.mpr ⟨hp₁.1, hp₁.2⟩,
      Finset.mem_Icc.mpr ⟨hp₂.1,
        (Nat.le_div_iff_mul_le hp₁.1).mpr (by
          simpa only [Nat.mul_comm] using hprod)⟩⟩
  · rintro ⟨hm, hk⟩
    rw [Finset.mem_Icc] at hm hk
    have hprod : p.1 * p.2 ≤ y := by
      simpa only [Nat.mul_comm] using
        (Nat.le_div_iff_mul_le hm.1).mp hk.2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Ioc.mpr hm,
          Finset.mem_Ioc.mpr
            ⟨hk.1, hk.2.trans (Nat.div_le_self y p.1)⟩⟩,
        hprod⟩
theorem wkV
    (U V : ℝ) (y q : ℕ) (chi : DirichletCharacter ℂ q) :
    wbi U V y q chi =
      -∑ mk ∈ wcs U V y,
        ((ArithmeticFunction.vonMangoldt mk.1 : ℝ) : ℂ) *
          ((wo V mk.2 : ℝ) : ℂ) *
          chi (mk.1 * mk.2) := by
  let f : ℕ → ℕ → ℂ := fun m k ↦
    if U < (m : ℝ) ∧ V < (k : ℝ) then
      ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
        ((wo V k : ℝ) : ℂ) * chi (m * k)
    else 0
  unfold wbi
  calc
    (∑ n ∈ Finset.Icc 1 y,
        chi n *
          ((-∑ mk ∈ n.divisorsAntidiagonal.filter
              (fun mk : ℕ × ℕ ↦
                U < (mk.1 : ℝ) ∧ V < (mk.2 : ℝ)),
              ArithmeticFunction.vonMangoldt mk.1 *
                ∑ d ∈ mk.2.divisors.filter
                  (fun d : ℕ ↦ (d : ℝ) ≤ V),
                  (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d : ℝ) : ℂ)) =
        -(∑ n ∈ Finset.Ioc 0 y,
          ∑ mk ∈ n.divisorsAntidiagonal, f mk.1 mk.2) := by
      rw [show Finset.Icc 1 y = Finset.Ioc 0 y by
        simpa using Finset.Icc_succ_left_eq_Ioc 0 y]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro n _hn
      rw [Complex.ofReal_neg, Complex.ofReal_sum, mul_neg, neg_inj,
        Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro mk hmk
      have hprod := (Nat.mem_divisorsAntidiagonal.mp hmk).1
      by_cases hcut : U < (mk.1 : ℝ) ∧ V < (mk.2 : ℝ)
      · simp only [if_pos hcut, f]
        rw [← hprod, Complex.ofReal_mul,
          show (∑ d ∈ mk.2.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ V),
              (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d) =
              wo V mk.2 by rfl]
        simp only [Nat.cast_mul, map_mul]
        ring
      · simp only [f, if_neg hcut]
        simp
    _ = -(∑ mk ∈ wbr y, f mk.1 mk.2) := by
      rw [wdZ f]
    _ = -∑ mk ∈ wcs U V y,
        ((ArithmeticFunction.vonMangoldt mk.1 : ℝ) : ℂ) *
          ((wo V mk.2 : ℝ) : ℂ) *
          chi (mk.1 * mk.2) := by
      unfold wcs
      rw [Finset.sum_filter]
theorem wkT
    (U V : ℝ) (y q : ℕ) (chi : DirichletCharacter ℂ q) :
    wbi U V y q chi =
      -∑ m ∈ (Finset.Icc 1 y).filter (fun m : ℕ ↦ U < (m : ℝ)),
        ∑ k ∈ (Finset.Icc 1 (y / m)).filter (fun k : ℕ ↦ V < (k : ℝ)),
          ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
            ((wo V k : ℝ) : ℂ) * chi (m * k) := by
  rw [wkV]
  apply congrArg Neg.neg
  let f : ℕ → ℕ → ℂ := fun m k ↦
    ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
      ((wo V k : ℝ) : ℂ) * chi (m * k)
  change (∑ mk ∈ wcs U V y, f mk.1 mk.2) = _
  rw [wcs, Finset.sum_filter]
  calc
    (∑ mk ∈ wbr y,
        if U < (mk.1 : ℝ) ∧ V < (mk.2 : ℝ) then f mk.1 mk.2 else 0) =
        ∑ m ∈ Finset.Icc 1 y,
          ∑ k ∈ Finset.Icc 1 (y / m),
            if U < (m : ℝ) ∧ V < (k : ℝ) then f m k else 0 := by
      exact Finset.sum_finset_product
        (wbr y) (Finset.Icc 1 y)
        (fun m ↦ Finset.Icc 1 (y / m)) wgd
    _ = ∑ m ∈ (Finset.Icc 1 y).filter (fun m : ℕ ↦ U < (m : ℝ)),
        ∑ k ∈ (Finset.Icc 1 (y / m)).filter (fun k : ℕ ↦ V < (k : ℝ)),
          f m k := by
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m _hm
      by_cases hmU : U < (m : ℝ)
      · simp only [ite_true, hmU, true_and]
      · simp only [ite_false, hmU, false_and, Finset.sum_const_zero]
end
end wa.wb
end

-- VaughanFourthTermDyadic
section
namespace wa.wb
open scoped BigOperators
noncomputable section
def wO
    (U V : ℝ) (x : ℕ) : Finset ℕ :=
  (wL ⌊(x : ℝ) / V⌋₊).filter (fun alpha ↦
    let M : ℕ := 2 ^ alpha
    U / 2 < (M : ℝ) ∧ (M : ℝ) < (x : ℝ) / V)
def wP
    (U V : ℝ) (x alpha : ℕ) : Finset ℕ :=
  (wv alpha).filter (fun m ↦
    U < (m : ℝ) ∧ (m : ℝ) ≤ (x : ℝ) / V)
def wbx
    (V : ℝ) (x alpha : ℕ) : Finset ℕ :=
  (Finset.Ioc 0 (x / 2 ^ alpha)).filter (fun k ↦ V < (k : ℝ))
def wbT
    (U V : ℝ) (x y q alpha : ℕ)
    (chi : DirichletCharacter ℂ q) : ℂ :=
  -wbV y q chi
    (wP U V x alpha)
    (wbx V x alpha)
    (fun m ↦ ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ))
    (fun k ↦ ((wo V k : ℝ) : ℂ))
theorem wkU
    {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    {x y q : ℕ} (hy : y ≤ x)
    (chi : DirichletCharacter ℂ q) :
    wbi U V y q chi =
      ∑ alpha ∈ wO U V x,
        wbT U V x y q alpha chi := by
  let source : Finset ℕ :=
    (Finset.Icc 1 y).filter (fun m : ℕ ↦ U < (m : ℝ))
  let s : Finset ℕ :=
    (Finset.Icc 1 y).filter (fun m : ℕ ↦
      U < (m : ℝ) ∧ (m : ℝ) ≤ (x : ℝ) / V)
  let f : ℕ → ℕ → ℂ := fun m k ↦
    ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
      ((wo V k : ℝ) : ℂ) * chi (m * k)
  let g : ℕ → ℂ := fun m ↦
    ∑ k ∈ (Finset.Icc 1 (y / m)).filter
      (fun k : ℕ ↦ V < (k : ℝ)), f m k
  have hVpos : 0 < V := zero_lt_one.trans_le hV
  have hs_eq :
      s = source.filter (fun m : ℕ ↦ (m : ℝ) ≤ (x : ℝ) / V) := by
    ext m
    simp only [s, source, Finset.mem_filter]
    tauto
  have hsource : (∑ m ∈ source, g m) = ∑ m ∈ s, g m := by
    rw [hs_eq]
    symm
    apply Finset.sum_filter_of_ne
    intro m hm hgm
    by_contra hmCap
    have hmPos : 0 < m := (Finset.mem_Icc.mp
      (Finset.mem_filter.mp (by simpa only [source] using hm)).1).1
    have hzero : g m = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkIcc, hkV⟩
      have hmk : m * k ≤ y := by
        simpa only [Nat.mul_comm] using
          (Nat.le_div_iff_mul_le hmPos).mp (Finset.mem_Icc.mp hkIcc).2
      have hmkReal : ((m * k : ℕ) : ℝ) ≤ (x : ℝ) := by
        exact_mod_cast hmk.trans hy
      have hmV : (m : ℝ) * V < ((m * k : ℕ) : ℝ) := by
        rw [Nat.cast_mul]
        exact mul_lt_mul_of_pos_left hkV (Nat.cast_pos.mpr hmPos)
      have hmLt : (m : ℝ) < (x : ℝ) / V :=
        (lt_div_iff₀ hVpos).2 (hmV.trans_le hmkReal)
      exact False.elim (hmCap hmLt.le)
    exact hgm hzero
  have hsupport : ∀ m ∈ s,
      2 ≤ m ∧ m ≤ ⌊(x : ℝ) / V⌋₊ := by
    intro m hm
    rcases Finset.mem_filter.mp (by simpa only [s] using hm) with
      ⟨hmIcc, hmU, hmCap⟩
    have hmOneReal : (1 : ℝ) < m := hU.trans_lt hmU
    have hmOne : 1 < m := by exact_mod_cast hmOneReal
    exact ⟨by omega, Nat.le_floor hmCap⟩
  have hactive_of_mem {alpha m : ℕ}
      (hm : m ∈ s) (hmBlock : m ∈ wv alpha) :
      alpha ∈ wO U V x := by
    rcases Finset.mem_filter.mp (by simpa only [s] using hm) with
      ⟨_hmIcc, hmU, hmCap⟩
    have hmTwo := (hsupport m hm).1
    have hmFloor := (hsupport m hm).2
    have hlog := (wcC hmTwo).mp hmBlock
    have hpredLe : m - 1 ≤ ⌊(x : ℝ) / V⌋₊ := by omega
    have hlogLe :
        Nat.log 2 (m - 1) ≤ Nat.log 2 ⌊(x : ℝ) / V⌋₊ :=
      Nat.log_mono_right hpredLe
    have halphaRange :
        alpha ∈ wL ⌊(x : ℝ) / V⌋₊ := by
      rw [wL, Finset.mem_range]
      rw [hlog] at hlogLe
      exact Nat.lt_succ_of_le hlogLe
    have hmBlockBounds := Finset.mem_Ioc.mp hmBlock
    have hmUpper : m ≤ 2 * 2 ^ alpha := by
      simpa only [wv, pow_succ, Nat.succ_eq_add_one,
        Nat.mul_comm] using hmBlockBounds.2
    have hMltMReal : ((2 ^ alpha : ℕ) : ℝ) < m := by
      exact_mod_cast hmBlockBounds.1
    have hmUpperReal : (m : ℝ) ≤ 2 * (2 ^ alpha : ℕ) := by
      exact_mod_cast hmUpper
    rw [wO, Finset.mem_filter]
    refine ⟨halphaRange, ?_⟩
    dsimp only
    exact ⟨by linarith, hMltMReal.trans_le hmCap⟩
  have hactiveSubset :
      wO U V x ⊆
        wL ⌊(x : ℝ) / V⌋₊ := by
    intro alpha halpha
    exact (Finset.mem_filter.mp
      (by simpa only [wO] using halpha)).1
  have hblock_eq (alpha : ℕ) :
      -(∑ m ∈ s.filter (fun m ↦ m ∈ wv alpha), g m) =
        wbT U V x y q alpha chi := by
    let M : ℕ := 2 ^ alpha
    let sm := wP U V x alpha
    let sy := s.filter (fun m ↦ m ∈ wv alpha)
    let sn := wbx V x alpha
    have hsySubset : sy ⊆ sm := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmS, hmBlock⟩
      rcases Finset.mem_filter.mp (by simpa only [s] using hmS) with
        ⟨_hmIcc, hmCuts⟩
      exact Finset.mem_filter.mpr ⟨hmBlock, hmCuts⟩
    have hinner (m : ℕ) (hm : m ∈ sm) :
        sn.filter (fun k ↦ m * k ≤ y) =
          (Finset.Icc 1 (y / m)).filter (fun k : ℕ ↦ V < (k : ℝ)) := by
      rcases Finset.mem_filter.mp
        (by simpa only [sm, wP] using hm) with
        ⟨hmBlock, _hmCuts⟩
      have hMltM : M < m := (Finset.mem_Ioc.mp
        (by simpa only [M, wv] using hmBlock)).1
      have hmPos : 0 < m := by
        have hMPos : 0 < M := by
          dsimp only [M]
          positivity
        exact hMPos.trans hMltM
      have hMPos : 0 < M := by
        dsimp only [M]
        positivity
      ext k
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc,
        sn, wbx]
      constructor
      · rintro ⟨⟨⟨hkPos, _hkX⟩, hkV⟩, hmk⟩
        refine ⟨⟨hkPos, ?_⟩, hkV⟩
        exact (Nat.le_div_iff_mul_le hmPos).mpr
          (by simpa only [Nat.mul_comm] using hmk)
      · rintro ⟨⟨hkPos, hky⟩, hkV⟩
        have hmk : m * k ≤ y := by
          simpa only [Nat.mul_comm] using
            (Nat.le_div_iff_mul_le hmPos).mp hky
        have hMk : M * k ≤ x := by
          calc
            M * k ≤ m * k := Nat.mul_le_mul_right k hMltM.le
            _ ≤ y := hmk
            _ ≤ x := hy
        refine ⟨⟨⟨hkPos, ?_⟩, hkV⟩, hmk⟩
        exact (Nat.le_div_iff_mul_le hMPos).mpr
          (by simpa only [M, Nat.mul_comm] using hMk)
    have hsumInner (m : ℕ) (hm : m ∈ sm) :
        (∑ k ∈ sn.filter (fun k ↦ m * k ≤ y), f m k) = g m := by
      rw [hinner m hm]
    have hsumSubset : (∑ m ∈ sm, g m) = ∑ m ∈ sy, g m := by
      symm
      apply Finset.sum_subset hsySubset
      intro m hmSm hmNotSy
      rcases Finset.mem_filter.mp
        (by simpa only [sm, wP] using hmSm) with
        ⟨hmBlock, hmCuts⟩
      have hmNotS : m ∉ s := by
        intro hmS
        exact hmNotSy (Finset.mem_filter.mpr ⟨hmS, hmBlock⟩)
      have hym : y < m := by
        by_contra hnot
        apply hmNotS
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr
            ⟨by
              have hMPos : 0 < (2 ^ alpha : ℕ) := by positivity
              exact hMPos.trans (Finset.mem_Ioc.mp
                (by simpa only [wv] using hmBlock)).1,
              Nat.le_of_not_gt hnot⟩,
            hmCuts⟩
      simp only [g, Nat.div_eq_of_lt hym]
      simp
    symm
    calc
      wbT U V x y q alpha chi =
          -(∑ m ∈ sm, ∑ k ∈ sn.filter (fun k ↦ m * k ≤ y), f m k) := by
        rfl
      _ = -(∑ m ∈ sm, g m) := by
        apply congrArg Neg.neg
        apply Finset.sum_congr rfl
        intro m hm
        exact hsumInner m hm
      _ = -(∑ m ∈ sy, g m) := congrArg Neg.neg hsumSubset
      _ = -(∑ m ∈ s.filter (fun m ↦ m ∈ wv alpha), g m) := rfl
  rw [wkT]
  change -(∑ m ∈ source, g m) = _
  rw [hsource]
  calc
    -(∑ m ∈ s, g m) =
        ∑ alpha ∈ wL ⌊(x : ℝ) / V⌋₊,
          -(∑ m ∈ s.filter (fun m ↦ m ∈ wv alpha), g m) := by
      rw [wea s hsupport g]
      rw [← Finset.sum_neg_distrib]
    _ = ∑ alpha ∈ wO U V x,
        -(∑ m ∈ s.filter (fun m ↦ m ∈ wv alpha), g m) := by
      symm
      apply Finset.sum_subset hactiveSubset
      intro alpha halphaRange halphaNotActive
      apply neg_eq_zero.mpr
      apply Finset.sum_eq_zero
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmS, hmBlock⟩
      exact False.elim (halphaNotActive (hactive_of_mem hmS hmBlock))
    _ = ∑ alpha ∈ wO U V x,
        wbT U V x y q alpha chi := by
      apply Finset.sum_congr rfl
      intro alpha _halpha
      exact hblock_eq alpha
end
end wa.wb
end

-- VaughanFourthTermEnergy
section
namespace wa.wb
open scoped BigOperators
noncomputable section
def wbc
    (U V : ℝ) (x q alpha : ℕ)
    (chi : DirichletCharacter ℂ q) : ℝ :=
  let M := 2 ^ alpha
  let R := x / M
  wK ((M + M) * R) q chi
    (wP U V x alpha)
    (wbx V x alpha)
    (fun m ↦ ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ))
    (fun k ↦ ((wo V k : ℝ) : ℂ))
def wby
    (U V : ℝ) (x q : ℕ)
    (chi : DirichletCharacter ℂ q) : ℝ :=
  if hx : 1 ≤ x then
    (Finset.Icc 1 x).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hx⟩⟩
      (fun y ↦ ‖wbi U V y q chi‖)
  else 0
private theorem wfu
    {x alpha : ℕ} (hMlt : 2 ^ alpha < x) :
    x ≤ ((2 ^ alpha + 2 ^ alpha) * (x / 2 ^ alpha)) := by
  let M : ℕ := 2 ^ alpha
  have hMpos : 0 < M := by positivity
  have hRpos : 0 < x / M := Nat.div_pos hMlt.le hMpos
  have hMle : M ≤ M * (x / M) := by
    simpa using Nat.mul_le_mul_left M hRpos
  have hxlt : x < M + M * (x / M) := by
    calc
      x = x % M + M * (x / M) := (Nat.mod_add_div x M).symm
      _ < M + M * (x / M) :=
        Nat.add_lt_add_right (Nat.mod_lt x hMpos) _
  change x ≤ (M + M) * (x / M)
  calc
    x ≤ M + M * (x / M) := hxlt.le
    _ ≤ M * (x / M) + M * (x / M) :=
      Nat.add_le_add_right hMle _
    _ = (M + M) * (x / M) := (Nat.add_mul M M _).symm
private theorem whj
    {U V : ℝ} {x y q alpha : ℕ}
    (hV : 1 ≤ V)
    (halpha : alpha ∈ wO U V x)
    (hy : y ∈ Finset.Icc 1 x)
    (chi : DirichletCharacter ℂ q) :
    ‖wbT U V x y q alpha chi‖ ≤
      wbc U V x q alpha chi := by
  have hMltReal : ((2 ^ alpha : ℕ) : ℝ) < (x : ℝ) := by
    rcases Finset.mem_filter.mp halpha with ⟨_halphaRange, halphaBounds⟩
    dsimp only at halphaBounds
    have hVpos : 0 < V := lt_of_lt_of_le zero_lt_one hV
    calc
      ((2 ^ alpha : ℕ) : ℝ) < (x : ℝ) / V := halphaBounds.2
      _ ≤ (x : ℝ) := by
        rw [div_le_iff₀ hVpos]
        nlinarith
  have hMlt : 2 ^ alpha < x := by exact_mod_cast hMltReal
  have hyCap : y ∈
      Finset.Icc 1 ((2 ^ alpha + 2 ^ alpha) * (x / 2 ^ alpha)) :=
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hy).1,
      (Finset.mem_Icc.mp hy).2.trans
        (wfu hMlt)⟩
  simpa only [wbT,
      wbc, norm_neg] using
    wdD
      ((2 ^ alpha + 2 ^ alpha) * (x / 2 ^ alpha)) q chi
      (wP U V x alpha)
      (wbx V x alpha)
      (fun m ↦ ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ))
      (fun k ↦ ((wo V k : ℝ) : ℂ)) hyCap
theorem wkS
    {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    {x q : ℕ} (hx : 1 ≤ x)
    (chi : DirichletCharacter ℂ q) :
    wby U V x q chi ≤
      ∑ alpha ∈ wO U V x,
        wbc U V x q alpha chi := by
  rw [wby, dif_pos hx]
  apply Finset.sup'_le
  intro y hy
  rw [wkU
    hU hV (Finset.mem_Icc.mp hy).2 chi]
  calc
    ‖∑ alpha ∈ wO U V x,
        wbT U V x y q alpha chi‖ ≤
        ∑ alpha ∈ wO U V x,
          ‖wbT U V x y q alpha chi‖ :=
      norm_sum_le _ _
    _ ≤ ∑ alpha ∈ wO U V x,
        wbc U V x q alpha chi := by
      apply Finset.sum_le_sum
      intro alpha halpha
      exact whj
        hV halpha hy chi
end
end wa.wb
end

-- VaughanFiveTermEndpoint
section
namespace wa.wb
open scoped BigOperators ArithmeticFunction.vonMangoldt
noncomputable section
theorem whg
    (y q : ℕ) (chi : DirichletCharacter ℂ q) :
    ‖wE y q chi‖ ≤ Chebyshev.psi y := by
  unfold wE
  calc
    ‖∑ n ∈ Finset.Icc 1 y,
        chi n * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤
        ∑ n ∈ Finset.Icc 1 y,
          ‖chi n * (ArithmeticFunction.vonMangoldt n : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 y,
        ArithmeticFunction.vonMangoldt n := by
      apply Finset.sum_le_sum
      intro n _hn
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
        (chi.norm_le_one n)
    _ = Chebyshev.psi y := by
      rw [Chebyshev.psi]
      simp only [Nat.floor_natCast]
      rw [show Finset.Icc 1 y = Finset.Ioc 0 y by
        simpa using (Finset.Icc_succ_left_eq_Ioc (0 : ℕ) y)]
theorem wif
    (x q : ℕ) (chi : wc q) :
    wA x q chi ≤ Chebyshev.psi x := by
  unfold wA
  split_ifs with hx
  · apply Finset.sup'_le
    intro y hy
    exact (whg y q chi.1).trans
      (Chebyshev.psi_mono (by
        exact_mod_cast (Finset.mem_Icc.mp hy).2))
  · exact Chebyshev.psi_nonneg x
theorem wko
    {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    (y q : ℕ) (chi : DirichletCharacter ℂ q) :
    wE y q chi =
      wbl U y q chi +
      wC V y q chi -
      wU U V y q chi -
      wbu U V y q chi +
      wbi U V y q chi := by
  rw [wkp hU hV]
  have hthree :
      wca U V y q chi =
        -(wU U V y q chi +
          wbu U V y q chi) := by
    rw [← wgI hU hV]
    simp
  rw [hthree]
  ring
noncomputable def wcj
    (U V : ℝ) (x q : ℕ) (chi : DirichletCharacter ℂ q) : ℝ :=
  wbt U x q chi +
    wN V x q chi +
    wM U V x q chi +
    wbz U V x q chi +
    wby U V x q chi
theorem wig
    {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    {x q : ℕ} (hx : 2 ≤ x) (chi : wc q) :
    wA x q chi ≤
      wcj U V x q chi.1 := by
  classical
  have hxOne : 1 ≤ x := by omega
  unfold wA
  rw [dif_pos hx]
  apply Finset.sup'_le
  intro y hy
  have hyBounds := Finset.mem_Icc.mp hy
  have hyComponent : y ∈ Finset.Icc 1 x :=
    Finset.mem_Icc.mpr ⟨by omega, hyBounds.2⟩
  have hOne :
      ‖wbl U y q chi.1‖ ≤
        wbt U x q chi.1 := by
    unfold wbt
    rw [dif_pos hxOne]
    exact Finset.le_sup'
      (fun z ↦ ‖wbl U z q chi.1‖) hyComponent
  have hTwo :
      ‖wC V y q chi.1‖ ≤
        wN V x q chi.1 := by
    unfold wN
    rw [dif_pos hxOne]
    exact Finset.le_sup'
      (fun z ↦ ‖wC V z q chi.1‖) hyComponent
  have hThreeSmall :
      ‖wU U V y q chi.1‖ ≤
        wM U V x q chi.1 := by
    unfold wM
    rw [dif_pos hxOne]
    exact Finset.le_sup'
      (fun z ↦ ‖wU U V z q chi.1‖) hyComponent
  have hThreeLarge :
      ‖wbu U V y q chi.1‖ ≤
        wbz U V x q chi.1 := by
    unfold wbz
    rw [dif_pos hxOne]
    exact Finset.le_sup'
      (fun z ↦ ‖wbu U V z q chi.1‖) hyComponent
  have hFour :
      ‖wbi U V y q chi.1‖ ≤
        wby U V x q chi.1 := by
    unfold wby
    rw [dif_pos hxOne]
    exact Finset.le_sup'
      (fun z ↦ ‖wbi U V z q chi.1‖) hyComponent
  rw [wko hU hV]
  unfold wcj
  calc
    ‖wbl U y q chi.1 +
        wC V y q chi.1 -
        wU U V y q chi.1 -
        wbu U V y q chi.1 +
        wbi U V y q chi.1‖ ≤
      ‖wbl U y q chi.1 +
          wC V y q chi.1 -
          wU U V y q chi.1 -
          wbu U V y q chi.1‖ +
        ‖wbi U V y q chi.1‖ :=
      norm_add_le _ _
    _ ≤
      (‖wbl U y q chi.1 +
          wC V y q chi.1 -
          wU U V y q chi.1‖ +
        ‖wbu U V y q chi.1‖) +
        ‖wbi U V y q chi.1‖ := by
      gcongr
      exact norm_sub_le _ _
    _ ≤
      ((‖wbl U y q chi.1 +
          wC V y q chi.1‖ +
        ‖wU U V y q chi.1‖) +
        ‖wbu U V y q chi.1‖) +
        ‖wbi U V y q chi.1‖ := by
      gcongr
      exact norm_sub_le _ _
    _ ≤
      (((‖wbl U y q chi.1‖ +
          ‖wC V y q chi.1‖) +
        ‖wU U V y q chi.1‖) +
        ‖wbu U V y q chi.1‖) +
        ‖wbi U V y q chi.1‖ := by
      gcongr
      exact norm_add_le _ _
    _ ≤ _ := by
      gcongr
end
end wa.wb
end

-- GranvilleRamareCoprimeMoebius
section
namespace wa.wb
open scoped BigOperators
private theorem wiZ
    {m P : ℕ} :
    (∑ d ∈ (m.gcd P).divisors,
      ((ArithmeticFunction.moebius d : ℤ) : ℝ)) =
      if Nat.Coprime m P then 1 else 0 := by
  have hInteger :
      (∑ d ∈ (m.gcd P).divisors, ArithmeticFunction.moebius d) =
        if Nat.Coprime m P then (1 : ℤ) else 0 := by
    calc
      (∑ d ∈ (m.gcd P).divisors, ArithmeticFunction.moebius d) =
          (ArithmeticFunction.moebius * ArithmeticFunction.zeta) (m.gcd P) := by
        rw [ArithmeticFunction.coe_mul_zeta_apply]
      _ = (1 : ArithmeticFunction ℤ) (m.gcd P) := by
        rw [ArithmeticFunction.moebius_mul_coe_zeta]
      _ = if Nat.Coprime m P then 1 else 0 := by
        by_cases hCoprime : Nat.Coprime m P <;> simp [hCoprime]
  exact_mod_cast hInteger
theorem weC (D N : ℕ) :
    |∑ n ∈ (Finset.Ioc 0 N).filter (fun n => Nat.Coprime n D),
      ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| ≤ 1 := by
  classical
  by_cases hN : N = 0
  · subst N
    simp
  have hNPos : 0 < N := Nat.pos_of_ne_zero hN
  let S : Finset ℕ :=
    (Finset.Ioc 0 N).filter (fun n => Nat.Coprime n D)
  let P : ℕ := ∏ n ∈ S, n
  let A : Finset ℕ :=
    (Finset.Ioc 0 N).filter (fun m => Nat.Coprime m P)
  have hPCoprime : Nat.Coprime P D := by
    dsimp [P]
    apply Nat.Coprime.prod_left
    intro n hn
    exact (Finset.mem_filter.mp hn).2
  have hRestrictedDivisors (m : ℕ) (hm : m ∈ Finset.Ioc 0 N) :
      (m.gcd P).divisors =
        m.divisors.filter (fun n => Nat.Coprime n D) := by
    have hmPos : 0 < m := (Finset.mem_Ioc.mp hm).1
    have hGcdPos : 0 < m.gcd P := Nat.gcd_pos_of_pos_left P hmPos
    ext n
    simp only [Nat.mem_divisors, Finset.mem_filter]
    constructor
    · rintro ⟨hnGcd, -⟩
      have hnm : n ∣ m := hnGcd.trans (Nat.gcd_dvd_left m P)
      have hnP : n ∣ P := hnGcd.trans (Nat.gcd_dvd_right m P)
      exact ⟨⟨hnm, hmPos.ne'⟩, Nat.Coprime.of_dvd_left hnP hPCoprime⟩
    · rintro ⟨⟨hnm, -⟩, hnCoprime⟩
      have hnPos : 0 < n := Nat.pos_of_dvd_of_pos hnm hmPos
      have hnLeN : n ≤ N :=
        (Nat.le_of_dvd hmPos hnm).trans (Finset.mem_Ioc.mp hm).2
      have hnS : n ∈ S := by
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨hnPos, hnLeN⟩, hnCoprime⟩
      have hnP : n ∣ P := by
        dsimp [P]
        exact Finset.dvd_prod_of_mem (fun k : ℕ => k) hnS
      exact ⟨Nat.dvd_gcd hnm hnP, hGcdPos.ne'⟩
  have hRangeDivisors (m : ℕ) (hm : m ∈ Finset.Ioc 0 N) :
      S.filter (fun n => n ∣ m) =
        m.divisors.filter (fun n => Nat.Coprime n D) := by
    have hmPos : 0 < m := (Finset.mem_Ioc.mp hm).1
    ext n
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨hnS, hnm⟩
      exact ⟨⟨hnm, hmPos.ne'⟩, (Finset.mem_filter.mp hnS).2⟩
    · rintro ⟨⟨hnm, -⟩, hnCoprime⟩
      have hnPos : 0 < n := Nat.pos_of_dvd_of_pos hnm hmPos
      have hnLeN : n ≤ N :=
        (Nat.le_of_dvd hmPos hnm).trans (Finset.mem_Ioc.mp hm).2
      exact ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨hnPos, hnLeN⟩, hnCoprime⟩, hnm⟩
  have hIndicator (m : ℕ) (hm : m ∈ Finset.Ioc 0 N) :
      (∑ n ∈ S, if n ∣ m then
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) else 0) =
        if Nat.Coprime m P then 1 else 0 := by
    calc
      (∑ n ∈ S, if n ∣ m then
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) else 0) =
          ∑ n ∈ S.filter (fun n => n ∣ m),
            ((ArithmeticFunction.moebius n : ℤ) : ℝ) := by
        symm
        rw [Finset.sum_filter]
      _ = ∑ n ∈ m.divisors.filter (fun n => Nat.Coprime n D),
            ((ArithmeticFunction.moebius n : ℤ) : ℝ) := by
        rw [hRangeDivisors m hm]
      _ = ∑ n ∈ (m.gcd P).divisors,
            ((ArithmeticFunction.moebius n : ℤ) : ℝ) := by
        rw [hRestrictedDivisors m hm]
      _ = if Nat.Coprime m P then 1 else 0 :=
        wiZ
  have hCardA :
      (A.card : ℝ) =
        ∑ n ∈ S, ((ArithmeticFunction.moebius n : ℤ) : ℝ) *
          ((N / n : ℕ) : ℝ) := by
    calc
      (A.card : ℝ) =
          ∑ m ∈ Finset.Ioc 0 N,
            if Nat.Coprime m P then (1 : ℝ) else 0 := by
        simp [A]
      _ = ∑ m ∈ Finset.Ioc 0 N, ∑ n ∈ S,
            if n ∣ m then
              ((ArithmeticFunction.moebius n : ℤ) : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro m hm
        exact (hIndicator m hm).symm
      _ = ∑ n ∈ S, ∑ m ∈ Finset.Ioc 0 N,
            if n ∣ m then
              ((ArithmeticFunction.moebius n : ℤ) : ℝ) else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ n ∈ S, ((ArithmeticFunction.moebius n : ℤ) : ℝ) *
            ((N / n : ℕ) : ℝ) := by
        apply Finset.sum_congr rfl
        intro n hn
        calc
          (∑ m ∈ Finset.Ioc 0 N, if n ∣ m then
              ((ArithmeticFunction.moebius n : ℤ) : ℝ) else 0) =
              ∑ _m ∈ (Finset.Ioc 0 N).filter (fun m => n ∣ m),
                ((ArithmeticFunction.moebius n : ℤ) : ℝ) := by
            rw [Finset.sum_filter]
          _ = ((N / n : ℕ) : ℝ) *
                ((ArithmeticFunction.moebius n : ℤ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul,
              Nat.Ioc_filter_dvd_card_eq_div]
          _ = ((ArithmeticFunction.moebius n : ℤ) : ℝ) *
                ((N / n : ℕ) : ℝ) := by ring
  have hDecomposition :
      (N : ℝ) * (∑ n ∈ S,
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)) =
        (A.card : ℝ) +
          ∑ n ∈ S, ((ArithmeticFunction.moebius n : ℤ) : ℝ) *
            (((N % n : ℕ) : ℝ) / (n : ℝ)) := by
    rw [Finset.mul_sum]
    calc
      (∑ n ∈ S, (N : ℝ) *
          (((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ))) =
          ∑ n ∈ S,
            (((ArithmeticFunction.moebius n : ℤ) : ℝ) *
                ((N / n : ℕ) : ℝ) +
              ((ArithmeticFunction.moebius n : ℤ) : ℝ) *
                (((N % n : ℕ) : ℝ) / (n : ℝ))) := by
        apply Finset.sum_congr rfl
        intro n hn
        have hnPos : 0 < n :=
          (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
        have hnReal : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnPos.ne'
        have hQuotient :
            (N : ℝ) / (n : ℝ) =
              ((N / n : ℕ) : ℝ) +
                ((N % n : ℕ) : ℝ) / (n : ℝ) := by
          apply (div_eq_iff hnReal).2
          rw [add_mul, div_mul_cancel₀ _ hnReal]
          have hNat : N = N / n * n + N % n := by
            simpa [Nat.mul_comm] using (Nat.div_add_mod N n).symm
          exact_mod_cast hNat
        rw [show (N : ℝ) *
            (((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)) =
              ((ArithmeticFunction.moebius n : ℤ) : ℝ) *
                ((N : ℝ) / (n : ℝ)) by ring, hQuotient]
        ring
      _ = (∑ n ∈ S, ((ArithmeticFunction.moebius n : ℤ) : ℝ) *
              ((N / n : ℕ) : ℝ)) +
            ∑ n ∈ S, ((ArithmeticFunction.moebius n : ℤ) : ℝ) *
              (((N % n : ℕ) : ℝ) / (n : ℝ)) := by
        rw [Finset.sum_add_distrib]
      _ = (A.card : ℝ) +
            ∑ n ∈ S, ((ArithmeticFunction.moebius n : ℤ) : ℝ) *
              (((N % n : ℕ) : ℝ) / (n : ℝ)) := by
        rw [hCardA]
  have hEraseSum :
      (∑ n ∈ S, ((ArithmeticFunction.moebius n : ℤ) : ℝ) *
          (((N % n : ℕ) : ℝ) / (n : ℝ))) =
        ∑ n ∈ S.erase 1, ((ArithmeticFunction.moebius n : ℤ) : ℝ) *
          (((N % n : ℕ) : ℝ) / (n : ℝ)) := by
    by_cases hOne : 1 ∈ S
    · rw [← Finset.sum_erase_add _ _ hOne]
      simp [Nat.mod_one]
    · rw [Finset.erase_eq_of_notMem hOne]
  have hRemainder :
      |∑ n ∈ S, ((ArithmeticFunction.moebius n : ℤ) : ℝ) *
          (((N % n : ℕ) : ℝ) / (n : ℝ))| ≤
        ((S.erase 1).card : ℝ) := by
    rw [hEraseSum]
    calc
      |∑ n ∈ S.erase 1, ((ArithmeticFunction.moebius n : ℤ) : ℝ) *
          (((N % n : ℕ) : ℝ) / (n : ℝ))| ≤
          ∑ n ∈ S.erase 1,
            |((ArithmeticFunction.moebius n : ℤ) : ℝ) *
              (((N % n : ℕ) : ℝ) / (n : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ S.erase 1, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        have hnS : n ∈ S := Finset.mem_of_mem_erase hn
        have hnPos : 0 < n :=
          (Finset.mem_Ioc.mp (Finset.mem_filter.mp hnS).1).1
        have hMu :
            |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
        have hRatioNonneg :
            0 ≤ ((N % n : ℕ) : ℝ) / (n : ℝ) := by positivity
        have hRatioLe :
            ((N % n : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
          apply (div_le_one (by positivity)).2
          exact_mod_cast (Nat.mod_lt N hnPos).le
        rw [abs_mul, abs_of_nonneg hRatioNonneg]
        exact (mul_le_mul hMu hRatioLe hRatioNonneg zero_le_one).trans_eq
          (mul_one 1)
      _ = ((S.erase 1).card : ℝ) := by simp
  have hDisjoint : Disjoint A (S.erase 1) := by
    rw [Finset.disjoint_left]
    intro n hnA hnErase
    have hnS : n ∈ S := Finset.mem_of_mem_erase hnErase
    have hnDivP : n ∣ P := by
      dsimp [P]
      exact Finset.dvd_prod_of_mem (fun k : ℕ => k) hnS
    have hnCoprime : Nat.Coprime n P := (Finset.mem_filter.mp hnA).2
    have hnOne : n = 1 :=
      Nat.eq_one_of_dvd_coprimes hnCoprime (dvd_refl n) hnDivP
    exact (Finset.ne_of_mem_erase hnErase) hnOne
  have hASubset : A ⊆ Finset.Ioc 0 N := by
    intro n hn
    exact (Finset.mem_filter.mp hn).1
  have hEraseSubset : S.erase 1 ⊆ Finset.Ioc 0 N := by
    intro n hn
    exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hn)).1
  have hCardNat : A.card + (S.erase 1).card ≤ N := by
    have hUnion := Finset.card_le_card
      (Finset.union_subset hASubset hEraseSubset)
    rw [Finset.card_union_of_disjoint hDisjoint, Nat.card_Ioc] at hUnion
    simpa using hUnion
  have hCard :
      (A.card : ℝ) + ((S.erase 1).card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hCardNat
  have hScaled :
      |(N : ℝ) * (∑ n ∈ S,
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ))| ≤ (N : ℝ) := by
    rw [hDecomposition]
    calc
      |(A.card : ℝ) +
          ∑ n ∈ S, ((ArithmeticFunction.moebius n : ℤ) : ℝ) *
            (((N % n : ℕ) : ℝ) / (n : ℝ))| ≤
          |(A.card : ℝ)| +
            |∑ n ∈ S, ((ArithmeticFunction.moebius n : ℤ) : ℝ) *
              (((N % n : ℕ) : ℝ) / (n : ℝ))| := abs_add_le _ _
      _ = (A.card : ℝ) +
            |∑ n ∈ S, ((ArithmeticFunction.moebius n : ℤ) : ℝ) *
              (((N % n : ℕ) : ℝ) / (n : ℝ))| := by
        rw [abs_of_nonneg (Nat.cast_nonneg A.card)]
      _ ≤ (A.card : ℝ) + ((S.erase 1).card : ℝ) := by
        exact add_le_add le_rfl hRemainder
      _ ≤ (N : ℝ) := hCard
  have hNReal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNPos
  have hCancel :
      (N : ℝ) * |∑ n ∈ S,
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| ≤
        (N : ℝ) * 1 := by
    simpa [abs_mul, abs_of_nonneg hNReal.le] using hScaled
  have hFinal := (mul_le_mul_iff_right₀ hNReal).mp hCancel
  simpa [S] using hFinal
end wa.wb
end

-- GranvilleRamareMoments
section
namespace wa.wb
open scoped BigOperators
def wbK (N : ℕ) : Finset ℕ :=
  (Finset.Ioc 0 N).filter (fun n ↦ ¬4 ∣ n ∧ ¬9 ∣ n)
private theorem weO (N : ℕ) :
    (wbK N).card =
      N - N / 4 - N / 9 + N / 36 := by
  let s := Finset.Ioc 0 N
  let a := s.filter (fun n ↦ 4 ∣ n)
  let na := s.filter (fun n ↦ ¬4 ∣ n)
  let b := s.filter (fun n ↦ 9 ∣ n)
  let ab := b.filter (fun n ↦ 4 ∣ n)
  let nab := na.filter (fun n ↦ 9 ∣ n)
  have hs : s.card = N := by
    simp [s, Nat.card_Ioc]
  have ha : a.card = N / 4 := by
    simpa only [a, s] using Nat.Ioc_filter_dvd_card_eq_div N 4
  have hb : b.card = N / 9 := by
    simpa only [b, s] using Nat.Ioc_filter_dvd_card_eq_div N 9
  have habFinset : ab = s.filter (fun n ↦ 36 ∣ n) := by
    ext n
    simp only [ab, b, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hn, h9⟩, h4⟩
      refine ⟨hn, ?_⟩
      simpa only [show 36 = 4 * 9 by norm_num] using
        (by norm_num : Nat.Coprime 4 9).mul_dvd_of_dvd_of_dvd h4 h9
    · rintro ⟨hn, h36⟩
      exact ⟨⟨hn, (by omega : 9 ∣ 36).trans h36⟩,
        (by omega : 4 ∣ 36).trans h36⟩
  have hab : ab.card = N / 36 := by
    rw [habFinset]
    exact Nat.Ioc_filter_dvd_card_eq_div N 36
  have hsplitA : a.card + na.card = s.card := by
    simpa only [a, na] using
      (Finset.card_filter_add_card_filter_not (s := s) (fun n ↦ 4 ∣ n))
  have hsplitB : ab.card + nab.card = b.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := b) (fun n ↦ 4 ∣ n)
    have hnotEq : b.filter (fun n ↦ ¬4 ∣ n) = nab := by
      ext n
      simp only [b, nab, na, Finset.mem_filter]
      tauto
    simpa only [ab, hnotEq] using h
  have hsplitNine : nab.card + (wbK N).card =
      na.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := na) (fun n ↦ 9 ∣ n)
    have hcandEq : na.filter (fun n ↦ ¬9 ∣ n) =
        wbK N := by
      ext n
      simp only [na, wbK, Finset.mem_filter]
      tauto
    simpa only [nab, hcandEq] using h
  omega
private theorem wjE (N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N,
      (((ArithmeticFunction.moebius n : ℤ) : ℝ)) ^ 2) =
      (((Finset.Ioc 0 N).filter Squarefree).card : ℝ) := by
  calc
    _ = ∑ n ∈ Finset.Ioc 0 N, if Squarefree n then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro n _hn
      rw [← Int.cast_pow, ArithmeticFunction.moebius_sq]
      split_ifs <;> norm_num
    _ = _ := by simp
private theorem wiE (N : ℕ) :
    (Finset.Ioc 0 N).filter Squarefree ⊆ wbK N := by
  intro n hn
  rcases Finset.mem_filter.mp hn with ⟨hnIoc, hsq⟩
  rw [wbK, Finset.mem_filter]
  refine ⟨hnIoc, ?_, ?_⟩
  · intro h4
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq 2 Nat.prime_two)
      (by simpa using h4)
  · intro h9
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq 3 Nat.prime_three)
      (by simpa using h9)
theorem wei (N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N,
      (((ArithmeticFunction.moebius n : ℤ) : ℝ)) ^ 2) ≤
      (2 / 3 : ℝ) * ((N : ℝ) + 2) := by
  rw [wjE]
  have hcard := Finset.card_le_card (wiE N)
  have hcandidates :
      3 * (wbK N).card ≤ 2 * (N + 2) := by
    rw [weO]
    omega
  have hcandidatesReal :
      (3 : ℝ) * ((wbK N).card : ℝ) ≤
        2 * ((N : ℝ) + 2) := by
    exact_mod_cast hcandidates
  have hcardReal :
      (((Finset.Ioc 0 N).filter Squarefree).card : ℝ) ≤
        ((wbK N).card : ℝ) := by
    exact_mod_cast hcard
  nlinarith
def wH (n : ℕ) : ℝ :=
  (((ArithmeticFunction.moebius n : ℤ) : ℝ)) ^ 2
def wbq (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 N, wH n
private theorem wjz (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), wH n) =
      wbq N := by
  rw [← Nat.Ico_zero_eq_range, Finset.Ico_add_one_right_eq_Icc,
    Finset.Icc_eq_cons_Ioc (Nat.zero_le N), Finset.sum_cons]
  simp [wH, wbq]
private theorem wgg (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Ioc 0 N, wH n / (n : ℝ)) =
      wbq N / (N : ℝ) +
        ∑ n ∈ Finset.Ioc 0 (N - 1), wbq n *
          ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by
  have h := Finset.sum_Ioc_by_parts (fun n : ℕ ↦ ((n : ℝ))⁻¹)
    wH (show 0 < N by omega)
  simp_rw [wjz] at h
  have hprefixZero : wbq 0 = 0 := by
    simp [wbq]
  rw [hprefixZero] at h
  calc
    _ = ∑ n ∈ Finset.Ioc 0 N, (n : ℝ)⁻¹ * wH n := by
      apply Finset.sum_congr rfl
      intro n _hn
      ring
    _ = (N : ℝ)⁻¹ * wbq N -
        ∑ n ∈ Finset.Ioc 0 (N - 1),
          (((n + 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) *
            wbq n := by
      simpa only [smul_eq_mul, mul_zero, sub_zero] using h
    _ = _ := by
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro n _hn
        ring
private theorem wgh (N : ℕ) (hN : 1 ≤ N) :
    ((N : ℝ) + 2) / (N : ℝ) +
        ∑ n ∈ Finset.Ioc 0 (N - 1), ((n : ℝ) + 2) *
          ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) =
      (harmonic N : ℝ) + 2 := by
  rcases Nat.exists_eq_add_of_le hN with ⟨k, rfl⟩
  induction k with
  | zero => norm_num [harmonic]
  | succ k ih =>
      have ih' := ih (by omega : 1 ≤ 1 + k)
      simp only [show 1 + k - 1 = k by omega] at ih'
      rw [show 1 + (k + 1) - 1 = k + 1 by omega,
        Finset.sum_Ioc_succ_top (Nat.zero_le k),
        show 1 + (k + 1) = (1 + k) + 1 by omega, harmonic_succ]
      simp only [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      calc
        _ = (((1 + k : ℕ) : ℝ) + 2) / ((1 + k : ℕ) : ℝ) +
              ∑ n ∈ Finset.Ioc 0 k, ((n : ℝ) + 2) *
                ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) +
              (((1 + k + 1 : ℕ) : ℝ))⁻¹ := by
            norm_num only [Nat.cast_add, Nat.cast_one]
            field_simp
            ring
        _ = ((harmonic (1 + k) : ℝ) + 2) +
              (((1 + k + 1 : ℕ) : ℝ))⁻¹ := by rw [ih']
        _ = _ := by ring
theorem weh
    {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Ioc 0 N,
      (((ArithmeticFunction.moebius n : ℤ) : ℝ)) ^ 2 / (n : ℝ)) ≤
      (2 / 3 : ℝ) * (Real.log (N : ℝ) + 3) := by
  change (∑ n ∈ Finset.Ioc 0 N, wH n / (n : ℝ)) ≤ _
  rw [wgg N hN]
  calc
    wbq N / (N : ℝ) +
          ∑ n ∈ Finset.Ioc 0 (N - 1), wbq n *
            ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) ≤
        (2 / 3 : ℝ) * ((N : ℝ) + 2) / (N : ℝ) +
          ∑ n ∈ Finset.Ioc 0 (N - 1),
            (2 / 3 : ℝ) * ((n : ℝ) + 2) *
              ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by
      apply add_le_add
      · exact div_le_div_of_nonneg_right
          (by simpa [wbq, wH] using
            wei N)
          (by positivity)
      · apply Finset.sum_le_sum
        intro n hn
        have hnpos : 0 < n := (Finset.mem_Ioc.mp hn).1
        have hweight :
            0 ≤ (n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ := by
          apply sub_nonneg.mpr
          exact inv_anti₀ (by exact_mod_cast hnpos) (by norm_num)
        exact mul_le_mul_of_nonneg_right
          (by simpa [wbq, wH] using
            wei n)
          hweight
    _ = (2 / 3 : ℝ) *
        (((N : ℝ) + 2) / (N : ℝ) +
          ∑ n ∈ Finset.Ioc 0 (N - 1), ((n : ℝ) + 2) *
            ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)) := by
      have hsum :
          (∑ n ∈ Finset.Ioc 0 (N - 1),
            (2 / 3 : ℝ) * ((n : ℝ) + 2) *
              ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)) =
          (2 / 3 : ℝ) *
            ∑ n ∈ Finset.Ioc 0 (N - 1), ((n : ℝ) + 2) *
              ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _hn
        ring
      rw [hsum]
      ring
    _ = (2 / 3 : ℝ) * ((harmonic N : ℝ) + 2) := by
      rw [wgh N hN]
    _ ≤ (2 / 3 : ℝ) * (Real.log (N : ℝ) + 3) := by
      have hH := harmonic_le_one_add_log N
      norm_num at hH ⊢
      linarith
noncomputable def wp : ArithmeticFunction ℝ :=
  ⟨fun n ↦ wH n / (n : ℝ), by simp [wH]⟩
private theorem wcp (n : ℕ) :
    0 ≤ wp n :=
  div_nonneg (sq_nonneg _) (Nat.cast_nonneg n)
private theorem wgi (n : ℕ) :
    wH n * (n.divisors.card : ℝ) / (n : ℝ) ≤
      (wp * wp) n := by
  rw [ArithmeticFunction.mul_apply]
  rw [show
      (∑ x ∈ n.divisorsAntidiagonal,
        wp x.1 * wp x.2) =
        ∑ d ∈ n.divisors, wp d * wp (n / d) from
      Nat.sum_divisorsAntidiagonal
        (fun a b ↦ wp a * wp b)]
  by_cases hsq : Squarefree n
  · have hgn : wH n = 1 := by
      rw [wH, ← Int.cast_pow, ArithmeticFunction.moebius_sq,
        if_pos hsq]
      norm_num
    rw [hgn, one_mul]
    have hterm (d : ℕ) (hd : d ∈ n.divisors) :
        wp d * wp (n / d) =
          1 / (n : ℝ) := by
      have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hprodNat : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      have hprod : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast hprodNat
      have hgd : wH d = 1 := by
        rw [wH, ← Int.cast_pow, ArithmeticFunction.moebius_sq,
          if_pos (hsq.squarefree_of_dvd hdvd)]
        norm_num
      have hgnd : wH (n / d) = 1 := by
        rw [wH, ← Int.cast_pow, ArithmeticFunction.moebius_sq,
          if_pos (hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hdvd))]
        norm_num
      rw [wp, ArithmeticFunction.coe_mk, hgd, hgnd]
      norm_num only [one_div]
      rw [← mul_inv, hprod]
    calc
      (n.divisors.card : ℝ) / (n : ℝ) =
          ∑ _d ∈ n.divisors, 1 / (n : ℝ) := by
        simp [div_eq_mul_inv]
      _ = ∑ d ∈ n.divisors,
          wp d * wp (n / d) := by
        apply Finset.sum_congr rfl
        intro d hd
        exact (hterm d hd).symm
      _ ≤ _ := le_rfl
  · have hgn : wH n = 0 := by
      rw [wH, ← Int.cast_pow, ArithmeticFunction.moebius_sq,
        if_neg hsq]
      norm_num
    rw [hgn, zero_mul, zero_div]
    exact Finset.sum_nonneg fun d _hd ↦
      mul_nonneg (wcp d)
        (wcp (n / d))
theorem wjF
    {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Ioc 0 N,
      (((ArithmeticFunction.moebius n : ℤ) : ℝ)) ^ 2 *
        (n.divisors.card : ℝ) / (n : ℝ)) ≤
      (4 / 9 : ℝ) * (Real.log (N : ℝ) + 3) ^ 2 := by
  let s := Finset.Ioc 0 N
  let box := s ×ˢ s
  let pairs := box.filter (fun x : ℕ × ℕ ↦ x.1 * x.2 ≤ N)
  have hpairsSubset : pairs ⊆ box := Finset.filter_subset _ _
  have hdrop :
      (∑ x ∈ pairs, wp x.1 * wp x.2) ≤
        ∑ x ∈ box, wp x.1 * wp x.2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hpairsSubset
    intro x _hx _hnot
    exact mul_nonneg (wcp x.1)
      (wcp x.2)
  have hfirst := weh hN
  have hsumNonneg : 0 ≤ ∑ n ∈ s, wp n := by
    exact Finset.sum_nonneg fun n _hn ↦ wcp n
  have hrightNonneg :
      0 ≤ (2 / 3 : ℝ) * (Real.log (N : ℝ) + 3) := by
    have hlog : 0 ≤ Real.log (N : ℝ) := by
      exact Real.log_nonneg (by exact_mod_cast hN)
    positivity
  calc
    (∑ n ∈ Finset.Ioc 0 N,
        (((ArithmeticFunction.moebius n : ℤ) : ℝ)) ^ 2 *
          (n.divisors.card : ℝ) / (n : ℝ)) ≤
        ∑ n ∈ Finset.Ioc 0 N,
          (wp * wp) n := by
      apply Finset.sum_le_sum
      intro n _hn
      simpa only [wH] using
        wgi n
    _ = ∑ x ∈ pairs,
        wp x.1 * wp x.2 := by
      simpa only [s, box, pairs] using
        ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter
          wp wp N
    _ ≤ ∑ x ∈ box,
        wp x.1 * wp x.2 := hdrop
    _ = ∑ a ∈ s, ∑ b ∈ s, wp a * wp b :=
      Finset.sum_product' s s
        (fun a b ↦ wp a * wp b)
    _ = (∑ n ∈ s, wp n) ^ 2 := by
      rw [← Finset.sum_mul_sum]
      ring
    _ ≤ ((2 / 3 : ℝ) * (Real.log (N : ℝ) + 3)) ^ 2 := by
      apply (sq_le_sq₀ hsumNonneg hrightNonneg).2
      simpa only [s, wp, ArithmeticFunction.coe_mk,
        wH] using hfirst
    _ = (4 / 9 : ℝ) * (Real.log (N : ℝ) + 3) ^ 2 := by ring
end wa.wb
end

-- GranvilleRamareLcmMain
section
namespace wa.wb
open scoped BigOperators
noncomputable section
abbrev wg (n : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius n : ℤ) : ℝ)
def wbj (N : ℕ) : Finset ℕ :=
  Finset.Ioc 0 N
private theorem wdh (n : ℕ) :
    |wg n| = (wg n) ^ 2 := by
  rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;>
    simp [wg, h]
private theorem wcQ
    {d g b : ℕ} (hg : g ∣ d) (hb : Nat.Coprime b d) :
    Nat.gcd d (g * b) = g ∧ Nat.lcm d (g * b) = d * b := by
  have hdEq : d = g * (d / g) := (Nat.mul_div_cancel' hg).symm
  have hcop : Nat.Coprime (d / g) b :=
    Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd hg) hb.symm
  constructor
  · rw [hdEq, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  · rw [hdEq, Nat.lcm_mul_left, hcop.lcm_eq_mul]
    ac_rfl
private theorem wdA
    {d g b : ℕ} (hd : 0 < d) (hbPos : 0 < b)
    (hg : g ∣ d) (hb : Nat.Coprime b d) :
    wg d * wg (g * b) / (Nat.lcm d (g * b) : ℝ) =
      (wg d * wg g / (d : ℝ)) * (wg b / (b : ℝ)) := by
  have hcop : Nat.Coprime g b := (hb.coprime_dvd_right hg).symm
  have hmu :=
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
  have hmuR : wg (g * b) = wg g * wg b := by exact_mod_cast hmu
  rw [hmuR, (wcQ hg hb).2]
  push_cast
  field_simp
def wdz (d Z B : ℕ) : Finset (Σ _g : ℕ, ℕ) :=
  d.divisors.sigma (fun g =>
    (wbj (min (Z / g) (B / d))).filter
      (fun b => Nat.Coprime b d))
private theorem wex
    {d Z B : ℕ} (hdZ : d ∈ wbj Z) :
    |∑ e ∈ (wbj Z).filter (fun e => Nat.lcm d e ≤ B),
      wg d * wg e / (Nat.lcm d e : ℝ)| ≤
      (wg d) ^ 2 * (d.divisors.card : ℝ) / (d : ℝ) := by
  have hdPos : 0 < d := (Finset.mem_Ioc.mp hdZ).1
  by_cases hdSq : Squarefree d
  · have hreindex :
        (∑ e ∈ (wbj Z).filter (fun e => Nat.lcm d e ≤ B),
          wg d * wg e / (Nat.lcm d e : ℝ)) =
        ∑ x ∈ wdz d Z B,
          (wg d * wg x.1 / (d : ℝ)) *
            (wg x.2 / (x.2 : ℝ)) := by
      apply Finset.sum_bij_ne_zero
          (fun e _he _hne => ⟨Nat.gcd d e, e / Nat.gcd d e⟩)
      · intro e he hne
        rcases Finset.mem_filter.mp he with ⟨heZ, hlcm⟩
        have hePos : 0 < e := (Finset.mem_Ioc.mp heZ).1
        have hmuE : ArithmeticFunction.moebius e ≠ 0 := by
          intro hzero
          apply hne
          simp [wg, hzero]
        have heSq := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hmuE
        have hgPos : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left e hdPos
        have hgDvd : Nat.gcd d e ∣ d := Nat.gcd_dvd_left d e
        have hbCop : Nat.Coprime (e / Nat.gcd d e) d := by
          simpa only [Nat.gcd_comm] using
            Nat.coprime_div_gcd_of_squarefree heSq hdPos.ne'
        have hbPos : 0 < e / Nat.gcd d e :=
          Nat.div_pos (Nat.le_of_dvd hePos (Nat.gcd_dvd_right d e)) hgPos
        have heEq : e = Nat.gcd d e * (e / Nat.gcd d e) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)).symm
        have hlcmEq : Nat.lcm d e = d * (e / Nat.gcd d e) := by
          calc
            Nat.lcm d e =
                Nat.lcm d (Nat.gcd d e * (e / Nat.gcd d e)) := by rw [← heEq]
            _ = d * (e / Nat.gcd d e) :=
              (wcQ hgDvd hbCop).2
        apply Finset.mem_sigma.mpr
        refine ⟨Nat.mem_divisors.mpr ⟨hgDvd, hdPos.ne'⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hbPos, ?_⟩, hbCop⟩⟩
        exact le_min (Nat.div_le_div_right (Finset.mem_Ioc.mp heZ).2)
          ((Nat.le_div_iff_mul_le hdPos).2
            (by simpa only [Nat.mul_comm, ← hlcmEq] using hlcm))
      · intro e₁ he₁ hn₁ e₂ he₂ hn₂ h
        have hprod := congrArg
          (fun x : Σ _g : ℕ, ℕ => x.1 * x.2) h
        calc
          e₁ = Nat.gcd d e₁ * (e₁ / Nat.gcd d e₁) :=
            (Nat.mul_div_cancel' (Nat.gcd_dvd_right d e₁)).symm
          _ = Nat.gcd d e₂ * (e₂ / Nat.gcd d e₂) := by
            simpa only using hprod
          _ = e₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right d e₂)
      · rintro ⟨g, b⟩ hx hne
        rcases Finset.mem_sigma.mp hx with ⟨hgMem, hbMem⟩
        rcases Finset.mem_filter.mp hbMem with ⟨hbRange, hbCop⟩
        have hgDvd := Nat.dvd_of_mem_divisors hgMem
        have hgPos := Nat.pos_of_mem_divisors hgMem
        have hbData := Finset.mem_Ioc.mp hbRange
        have hdata := wcQ hgDvd hbCop
        refine ⟨g * b, ?_, ?_, ?_⟩
        · apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_Ioc.mpr ⟨Nat.mul_pos hgPos hbData.1, ?_⟩, ?_⟩
          · simpa only [Nat.mul_comm] using
              (Nat.le_div_iff_mul_le hgPos).mp (le_min_iff.mp hbData.2).1
          · rw [hdata.2]
            simpa only [Nat.mul_comm] using
              (Nat.le_div_iff_mul_le hdPos).mp (le_min_iff.mp hbData.2).2
        · rw [wdA hdPos hbData.1 hgDvd hbCop]
          exact hne
        · apply Sigma.ext hdata.1
          simp only [hdata.1, Nat.mul_div_cancel_left b hgPos]
          exact HEq.rfl
      · intro e he hne
        rcases Finset.mem_filter.mp he with ⟨heZ, hlcm⟩
        have hePos : 0 < e := (Finset.mem_Ioc.mp heZ).1
        have hmuE : ArithmeticFunction.moebius e ≠ 0 := by
          intro hzero
          apply hne
          simp [wg, hzero]
        have heSq := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hmuE
        have hgPos : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left e hdPos
        have hbPos : 0 < e / Nat.gcd d e :=
          Nat.div_pos (Nat.le_of_dvd hePos (Nat.gcd_dvd_right d e)) hgPos
        have hbCop : Nat.Coprime (e / Nat.gcd d e) d := by
          simpa only [Nat.gcd_comm] using
            Nat.coprime_div_gcd_of_squarefree heSq hdPos.ne'
        have heEq : e = Nat.gcd d e * (e / Nat.gcd d e) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)).symm
        calc
          wg d * wg e / (Nat.lcm d e : ℝ) =
              wg d * wg (Nat.gcd d e * (e / Nat.gcd d e)) /
                (Nat.lcm d (Nat.gcd d e * (e / Nat.gcd d e)) : ℝ) := by
                  rw [← heEq]
          _ = _ := wdA hdPos hbPos
            (Nat.gcd_dvd_left d e) hbCop
    rw [hreindex]
    unfold wdz
    change |∑ x ∈ d.divisors.sigma (fun g =>
      (wbj (min (Z / g) (B / d))).filter
        (fun b => Nat.Coprime b d)),
      (fun g b => (wg d * wg g / (d : ℝ)) *
        (wg b / (b : ℝ))) x.1 x.2| ≤ _
    rw [← Finset.sum_sigma' d.divisors
      (fun g => (wbj (min (Z / g) (B / d))).filter
        (fun b => Nat.Coprime b d))
      (fun g b => (wg d * wg g / (d : ℝ)) *
        (wg b / (b : ℝ)))]
    simp_rw [← Finset.mul_sum]
    calc
      |∑ g ∈ d.divisors, (wg d * wg g / (d : ℝ)) *
          ∑ b ∈ (wbj (min (Z / g) (B / d))).filter
            (fun b => Nat.Coprime b d), wg b / (b : ℝ)| ≤
          ∑ g ∈ d.divisors, (wg d) ^ 2 / (d : ℝ) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            apply Finset.sum_le_sum
            intro g hgMem
            have hgSq := hdSq.squarefree_of_dvd
              (Nat.dvd_of_mem_divisors hgMem)
            have hdMu : (wg d) ^ 2 = 1 := by
              exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hdSq
            have hgMu : (wg g) ^ 2 = 1 := by
              exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hgSq
            have habs : |wg d * wg g / (d : ℝ)| =
                (wg d) ^ 2 / (d : ℝ) := by
              rw [abs_div, abs_mul, wdh, wdh,
                abs_of_pos (by exact_mod_cast hdPos), hdMu, hgMu]
              ring
            rw [abs_mul, habs]
            exact mul_le_of_le_one_right (by positivity)
              (weC d
                (min (Z / g) (B / d)))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  · simp [wg, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hdSq]
theorem weD
    {Z B : ℕ} (hZ : 1 ≤ Z) :
    |∑ d ∈ Finset.Ioc 0 Z,
      ∑ e ∈ (Finset.Ioc 0 Z).filter
        (fun e => Nat.lcm d e ≤ B),
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
          ((ArithmeticFunction.moebius e : ℤ) : ℝ) /
            (Nat.lcm d e : ℝ)| ≤
      (4 / 9 : ℝ) * (Real.log (Z : ℝ) + 3) ^ 2 := by
  change |∑ d ∈ wbj Z,
    ∑ e ∈ (wbj Z).filter (fun e => Nat.lcm d e ≤ B),
      wg d * wg e / (Nat.lcm d e : ℝ)| ≤ _
  calc
    |∑ d ∈ wbj Z,
        ∑ e ∈ (wbj Z).filter (fun e => Nat.lcm d e ≤ B),
          wg d * wg e / (Nat.lcm d e : ℝ)| ≤
        ∑ d ∈ wbj Z,
          |∑ e ∈ (wbj Z).filter (fun e => Nat.lcm d e ≤ B),
            wg d * wg e / (Nat.lcm d e : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ wbj Z,
        (wg d) ^ 2 * (d.divisors.card : ℝ) / (d : ℝ) := by
          apply Finset.sum_le_sum
          intro d hd
          exact wex hd
    _ ≤ _ := wjF hZ
end
end wa.wb
end

-- GranvilleRamarePairMass
section
namespace wa.wb
open scoped BigOperators
def wcr (Z B : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ioc 0 Z ×ˢ Finset.Ioc 0 Z).filter
    (fun p => Nat.lcm p.1 p.2 ≤ B ∧ Squarefree p.1 ∧ Squarefree p.2)
abbrev wcv := Σ _a : ℕ, Σ _b : ℕ, ℕ
def wco (Z B : ℕ) :
    Finset wcv :=
  ((Finset.Ioc 0 Z).filter Squarefree).sigma (fun a =>
    ((Finset.Ioc 0 Z).filter Squarefree).sigma (fun b =>
      Finset.Ioc 0 (B / (a * b))))
def wcP (p : ℕ × ℕ) : wcv :=
  ⟨p.1 / Nat.gcd p.1 p.2,
    ⟨p.2 / Nat.gcd p.1 p.2, Nat.gcd p.1 p.2⟩⟩
private theorem whK (Z B : ℕ) :
    (∑ d ∈ Finset.Ioc 0 Z,
      ∑ e ∈ (Finset.Ioc 0 Z).filter (fun e => Nat.lcm d e ≤ B),
        (((ArithmeticFunction.moebius d : ℤ) : ℝ)) ^ 2 *
          (((ArithmeticFunction.moebius e : ℤ) : ℝ)) ^ 2) =
      ((wcr Z B).card : ℝ) := by
  unfold wcr
  rw [Finset.natCast_card_filter, Finset.sum_product]
  simp_rw [← Int.cast_pow, ArithmeticFunction.moebius_sq]
  apply Finset.sum_congr rfl
  intro d _hd
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _he
  by_cases hlcm : Nat.lcm d e ≤ B <;>
    by_cases hdSq : Squarefree d <;>
      by_cases heSq : Squarefree e <;> simp [hlcm, hdSq, heSq]
private theorem wfQ
    {d e : ℕ} (hd : 0 < d) :
    Nat.lcm d e = Nat.gcd d e *
      ((d / Nat.gcd d e) * (e / Nat.gcd d e)) := by
  have hgPos : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left e hd
  have hcop : Nat.Coprime (d / Nat.gcd d e) (e / Nat.gcd d e) :=
    Nat.coprime_div_gcd_div_gcd hgPos
  calc
    Nat.lcm d e = Nat.lcm
        (Nat.gcd d e * (d / Nat.gcd d e))
        (Nat.gcd d e * (e / Nat.gcd d e)) := by
          rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d e),
            Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)]
    _ = Nat.gcd d e *
        Nat.lcm (d / Nat.gcd d e) (e / Nat.gcd d e) := by
          rw [Nat.lcm_mul_left]
    _ = _ := by rw [hcop.lcm_eq_mul]
private theorem weP
    (Z B : ℕ) :
    (wcr Z B).card ≤
      (wco Z B).card := by
  apply Finset.card_le_card_of_injOn wcP
  · intro p hp
    rcases Finset.mem_filter.mp hp with
      ⟨hpProd, hlcm, hdSq, heSq⟩
    rcases Finset.mem_product.mp hpProd with ⟨hdZ, heZ⟩
    have hdPos : 0 < p.1 := (Finset.mem_Ioc.mp hdZ).1
    have hePos : 0 < p.2 := (Finset.mem_Ioc.mp heZ).1
    have hgPos : 0 < Nat.gcd p.1 p.2 :=
      Nat.gcd_pos_of_pos_left p.2 hdPos
    have haPos : 0 < p.1 / Nat.gcd p.1 p.2 :=
      Nat.div_pos
        (Nat.le_of_dvd hdPos (Nat.gcd_dvd_left p.1 p.2)) hgPos
    have hbPos : 0 < p.2 / Nat.gcd p.1 p.2 :=
      Nat.div_pos
        (Nat.le_of_dvd hePos (Nat.gcd_dvd_right p.1 p.2)) hgPos
    have haSq : Squarefree (p.1 / Nat.gcd p.1 p.2) :=
      hdSq.squarefree_of_dvd
        (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left p.1 p.2))
    have hbSq : Squarefree (p.2 / Nat.gcd p.1 p.2) :=
      heSq.squarefree_of_dvd
        (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right p.1 p.2))
    have hlcmEq := wfQ (e := p.2) hdPos
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨haPos, ?_⟩, haSq⟩, ?_⟩
    · exact (Nat.div_le_self p.1 _).trans (Finset.mem_Ioc.mp hdZ).2
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hbPos, ?_⟩, hbSq⟩, ?_⟩
    · exact (Nat.div_le_self p.2 _).trans (Finset.mem_Ioc.mp heZ).2
    change Nat.gcd p.1 p.2 ∈ Finset.Ioc 0
      (B / ((p.1 / Nat.gcd p.1 p.2) *
        (p.2 / Nat.gcd p.1 p.2)))
    apply Finset.mem_Ioc.mpr
    refine ⟨hgPos, (Nat.le_div_iff_mul_le (Nat.mul_pos haPos hbPos)).2 ?_⟩
    simpa only [← hlcmEq] using hlcm
  · intro p _hp q _hq hpq
    apply Prod.ext
    · have hfirst := congrArg
        (fun x : wcv => x.1 * x.2.2) hpq
      calc
        p.1 = (p.1 / Nat.gcd p.1 p.2) * Nat.gcd p.1 p.2 :=
          (Nat.div_mul_cancel (Nat.gcd_dvd_left p.1 p.2)).symm
        _ = (q.1 / Nat.gcd q.1 q.2) * Nat.gcd q.1 q.2 := by
          simpa only [wcP] using hfirst
        _ = q.1 := Nat.div_mul_cancel (Nat.gcd_dvd_left q.1 q.2)
    · have hsecond := congrArg
        (fun x : wcv => x.2.1 * x.2.2) hpq
      calc
        p.2 = (p.2 / Nat.gcd p.1 p.2) * Nat.gcd p.1 p.2 :=
          (Nat.div_mul_cancel (Nat.gcd_dvd_right p.1 p.2)).symm
        _ = (q.2 / Nat.gcd q.1 q.2) * Nat.gcd q.1 q.2 := by
          simpa only [wcP] using hsecond
        _ = q.2 := Nat.div_mul_cancel (Nat.gcd_dvd_right q.1 q.2)
private theorem weL (Z B : ℕ) :
    ((wco Z B).card : ℝ) =
      ∑ a ∈ (Finset.Ioc 0 Z).filter Squarefree,
        ∑ b ∈ (Finset.Ioc 0 Z).filter Squarefree,
          ((B / (a * b) : ℕ) : ℝ) := by
  simp [wco, Finset.card_sigma, Nat.card_Ioc]
private theorem wiY (Z : ℕ) :
    (∑ a ∈ (Finset.Ioc 0 Z).filter Squarefree, (a : ℝ)⁻¹) =
      ∑ a ∈ Finset.Ioc 0 Z,
        (((ArithmeticFunction.moebius a : ℤ) : ℝ)) ^ 2 / (a : ℝ) := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _ha
  rw [← Int.cast_pow, ArithmeticFunction.moebius_sq]
  by_cases haSq : Squarefree a <;> simp [haSq]
private theorem wiN (Z B : ℕ) :
    (∑ a ∈ (Finset.Ioc 0 Z).filter Squarefree,
      ∑ b ∈ (Finset.Ioc 0 Z).filter Squarefree,
        ((B / (a * b) : ℕ) : ℝ)) ≤
      (B : ℝ) *
        (∑ a ∈ (Finset.Ioc 0 Z).filter Squarefree, (a : ℝ)⁻¹) ^ 2 := by
  calc
    _ ≤ ∑ a ∈ (Finset.Ioc 0 Z).filter Squarefree,
        ∑ b ∈ (Finset.Ioc 0 Z).filter Squarefree,
          (B : ℝ) / ((a * b : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro a _ha
      apply Finset.sum_le_sum
      intro b _hb
      exact Nat.cast_div_le
    _ = _ := by
      rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      have ha0 : (a : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1).1.ne'
      have hb0 : (b : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1).1.ne'
      push_cast
      field_simp
theorem wjG
    {Z B : ℕ} (hZ : 1 ≤ Z) :
    (∑ d ∈ Finset.Ioc 0 Z,
      ∑ e ∈ (Finset.Ioc 0 Z).filter
        (fun e => Nat.lcm d e ≤ B),
        (((ArithmeticFunction.moebius d : ℤ) : ℝ)) ^ 2 *
          (((ArithmeticFunction.moebius e : ℤ) : ℝ)) ^ 2) ≤
      (B : ℝ) *
        ((2 / 3 : ℝ) * (Real.log (Z : ℝ) + 3)) ^ 2 := by
  rw [whK]
  have hcardNat := weP Z B
  have hcardReal :
      ((wcr Z B).card : ℝ) ≤
        ((wco Z B).card : ℝ) := by
    exact_mod_cast hcardNat
  have hmoment := weh hZ
  have hmoment' :
      (∑ a ∈ (Finset.Ioc 0 Z).filter Squarefree, (a : ℝ)⁻¹) ≤
        (2 / 3 : ℝ) * (Real.log (Z : ℝ) + 3) := by
    rw [wiY]
    exact hmoment
  have hsumNonneg :
      0 ≤ ∑ a ∈ (Finset.Ioc 0 Z).filter Squarefree, (a : ℝ)⁻¹ := by
    exact Finset.sum_nonneg fun a _ha => inv_nonneg.mpr (Nat.cast_nonneg a)
  have hrightNonneg :
      0 ≤ (2 / 3 : ℝ) * (Real.log (Z : ℝ) + 3) := by
    have hlog : 0 ≤ Real.log (Z : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hZ)
    positivity
  calc
    ((wcr Z B).card : ℝ) ≤
        ((wco Z B).card : ℝ) := hcardReal
    _ = ∑ a ∈ (Finset.Ioc 0 Z).filter Squarefree,
        ∑ b ∈ (Finset.Ioc 0 Z).filter Squarefree,
          ((B / (a * b) : ℕ) : ℝ) := weL Z B
    _ ≤ (B : ℝ) *
        (∑ a ∈ (Finset.Ioc 0 Z).filter Squarefree, (a : ℝ)⁻¹) ^ 2 :=
      wiN Z B
    _ ≤ (B : ℝ) *
        ((2 / 3 : ℝ) * (Real.log (Z : ℝ) + 3)) ^ 2 := by
      apply mul_le_mul_of_nonneg_left
      · exact (sq_le_sq₀ hsumNonneg hrightNonneg).2 hmoment'
      · positivity
end wa.wb
end

-- GranvilleRamareProposition
section
namespace wa.wb
open scoped BigOperators
noncomputable section
abbrev muR (n : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius n : ℤ) : ℝ)
def wu (N : ℕ) : Finset ℕ :=
  Finset.Ioc 0 N
private theorem wdi (n : ℕ) :
    |muR n| = (muR n) ^ 2 := by
  rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;>
    simp [muR, h]
private theorem weM
    {a b p : ℕ} (hab : a ≤ b) :
    ((Finset.Ioc a b).filter (fun n => p ∣ n)).card = b / p - a / p := by
  let lower := (Finset.Ioc 0 a).filter (fun n => p ∣ n)
  let upper := (Finset.Ioc 0 b).filter (fun n => p ∣ n)
  have hsubset : lower ⊆ upper := by
    intro n hn
    simp only [lower, upper, Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
    omega
  have heq :
      (Finset.Ioc a b).filter (fun n => p ∣ n) = upper \ lower := by
    ext n
    simp only [lower, upper, Finset.mem_filter, Finset.mem_Ioc,
      Finset.mem_sdiff]
    omega
  rw [heq, Finset.card_sdiff_of_subset hsubset]
  simp only [lower, upper, Nat.Ioc_filter_dvd_card_eq_div]
private theorem wer
    {N : ℝ} (hN : 0 ≤ N) {p : ℕ} (hp : 0 < p) :
    |((((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
      (fun n => p ∣ n)).card : ℕ) : ℝ) - N / (p : ℝ)| ≤ 1 := by
  have hTwoN : N ≤ 2 * N := by linarith
  have hfloor : ⌊N⌋₊ ≤ ⌊2 * N⌋₊ := Nat.floor_mono hTwoN
  rw [weM hfloor]
  have hpReal : (0 : ℝ) < p := by exact_mod_cast hp
  have hdiv : N / (p : ℝ) ≤ 2 * N / (p : ℝ) :=
    (div_le_div_iff_of_pos_right hpReal).2 hTwoN
  have hfloorDiv : ⌊N / (p : ℝ)⌋₊ ≤ ⌊2 * N / (p : ℝ)⌋₊ :=
    Nat.floor_mono hdiv
  rw [← Nat.floor_div_natCast, ← Nat.floor_div_natCast,
    Nat.cast_sub hfloorDiv]
  have hNdiv : 0 ≤ N / (p : ℝ) := div_nonneg hN hpReal.le
  have hTwoNdiv : 0 ≤ 2 * N / (p : ℝ) := by positivity
  have hfloorN := Nat.floor_le hNdiv
  have hfloorTwoN := Nat.floor_le hTwoNdiv
  have hceilN := Nat.lt_floor_add_one (N / (p : ℝ))
  have hceilTwoN := Nat.lt_floor_add_one (2 * N / (p : ℝ))
  have hdouble : 2 * N / (p : ℝ) = 2 * (N / (p : ℝ)) := by ring
  rw [abs_le]
  constructor <;> nlinarith
private theorem wkz
    {V : ℝ} (hV : 0 ≤ V) {n : ℕ} (hn : 0 < n) :
    wo V n =
      ∑ d ∈ (wu ⌊V⌋₊).filter (fun d => d ∣ n), muR d := by
  unfold wo wu
  apply Finset.sum_congr
  · ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hdn, -⟩, hdV⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdn hn, Nat.le_floor hdV⟩, hdn⟩
    · rintro ⟨⟨hdPos, hdV⟩, hdn⟩
      exact ⟨⟨hdn, hn.ne'⟩,
        (Nat.cast_le.mpr hdV).trans (Nat.floor_le hV)⟩
  · intro d hd
    rfl
private theorem wjD (D I : Finset ℕ) :
    (∑ n ∈ I, (∑ d ∈ D.filter (fun d => d ∣ n), muR d) ^ 2) =
      ∑ d ∈ D, ∑ e ∈ D, muR d * muR e *
        (((I.filter (fun n => Nat.lcm d e ∣ n)).card : ℕ) : ℝ) := by
  have hexpand (n : ℕ) :
      (∑ d ∈ D.filter (fun d => d ∣ n), muR d) ^ 2 =
        ∑ d ∈ D, ∑ e ∈ D,
          if d ∣ n ∧ e ∣ n then muR d * muR e else 0 := by
    rw [pow_two, Finset.sum_mul_sum]
    calc
      (∑ d ∈ D.filter (fun d => d ∣ n),
        ∑ e ∈ D.filter (fun e => e ∣ n), muR d * muR e) =
          ∑ d ∈ D, if d ∣ n then
            ∑ e ∈ D.filter (fun e => e ∣ n), muR d * muR e else 0 := by
              rw [← Finset.sum_filter]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro d hd
        by_cases hdn : d ∣ n
        · rw [if_pos hdn, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro e he
          by_cases hen : e ∣ n <;> simp [hdn, hen]
        · simp [hdn]
  simp_rw [hexpand]
  calc
    (∑ n ∈ I, ∑ d ∈ D, ∑ e ∈ D,
      if d ∣ n ∧ e ∣ n then muR d * muR e else 0) =
      ∑ d ∈ D, ∑ e ∈ D, ∑ n ∈ I,
        if d ∣ n ∧ e ∣ n then muR d * muR e else 0 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro d hd
          rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      calc
        (∑ n ∈ I, if d ∣ n ∧ e ∣ n then muR d * muR e else 0) =
            ∑ n ∈ I.filter (fun n => Nat.lcm d e ∣ n),
              muR d * muR e := by
                rw [Finset.sum_filter]
                apply Finset.sum_congr rfl
                intro n hn
                simp only [Nat.lcm_dvd_iff]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
private theorem wjk (Z A B : ℕ) :
    (∑ d ∈ wu Z, ∑ e ∈ wu Z,
      muR d * muR e *
        ((((Finset.Ioc A B).filter
          (fun n => Nat.lcm d e ∣ n)).card : ℕ) : ℝ)) =
      ∑ d ∈ wu Z,
        ∑ e ∈ (wu Z).filter (fun e => Nat.lcm d e ≤ B),
          muR d * muR e *
            ((((Finset.Ioc A B).filter
              (fun n => Nat.lcm d e ∣ n)).card : ℕ) : ℝ) := by
  apply Finset.sum_congr rfl
  intro d hd
  symm
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e he
  by_cases hle : Nat.lcm d e ≤ B
  · simp [hle]
  · rw [if_neg hle]
    have hempty :
        (Finset.Ioc A B).filter (fun n => Nat.lcm d e ∣ n) = ∅ := by
      apply Finset.filter_false_of_mem
      intro n hnI hdiv
      have hnPos : 0 < n :=
        (Nat.zero_le A).trans_lt (Finset.mem_Ioc.mp hnI).1
      exact hle ((Nat.le_of_dvd hnPos hdiv).trans
        (Finset.mem_Ioc.mp hnI).2)
    simp [hempty]
private theorem whL
    {N : ℝ} (hN : 0 ≤ N) (Z : ℕ) :
    (∑ d ∈ wu Z,
      ∑ e ∈ (wu Z).filter
        (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
        muR d * muR e *
          ((((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
            (fun n => Nat.lcm d e ∣ n)).card : ℕ) : ℝ)) ≤
      N * |∑ d ∈ wu Z,
        ∑ e ∈ (wu Z).filter
          (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
          muR d * muR e / (Nat.lcm d e : ℝ)| +
        ∑ d ∈ wu Z,
          ∑ e ∈ (wu Z).filter
            (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
            (muR d) ^ 2 * (muR e) ^ 2 := by
  let count : ℕ → ℕ → ℝ := fun d e =>
    ((((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
      (fun n => Nat.lcm d e ∣ n)).card : ℕ) : ℝ)
  let main : ℝ := ∑ d ∈ wu Z,
    ∑ e ∈ (wu Z).filter
      (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
      muR d * muR e / (Nat.lcm d e : ℝ)
  let error : ℝ := ∑ d ∈ wu Z,
    ∑ e ∈ (wu Z).filter
      (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
      muR d * muR e * (count d e - N / (Nat.lcm d e : ℝ))
  have hdecomp :
      (∑ d ∈ wu Z,
        ∑ e ∈ (wu Z).filter
          (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
          muR d * muR e * count d e) = N * main + error := by
    dsimp only [main, error]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e he
    ring
  have herror :
      |error| ≤ ∑ d ∈ wu Z,
        ∑ e ∈ (wu Z).filter
          (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
          (muR d) ^ 2 * (muR e) ^ 2 := by
    dsimp only [error]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro d hd
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro e he
    have hdPos : 0 < d := (Finset.mem_Ioc.mp hd).1
    have hePos : 0 < e :=
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).1
    have hlcmPos : 0 < Nat.lcm d e := Nat.lcm_pos hdPos hePos
    have hcount := wer hN hlcmPos
    change |muR d * muR e *
      (count d e - N / (Nat.lcm d e : ℝ))| ≤ _
    rw [abs_mul, abs_mul, wdi, wdi]
    exact mul_le_of_le_one_right
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hcount
  change (∑ d ∈ wu Z,
    ∑ e ∈ (wu Z).filter
      (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
      muR d * muR e * count d e) ≤ _
  rw [hdecomp]
  calc
    N * main + error ≤ |N * main + error| := le_abs_self _
    _ ≤ |N * main| + |error| := abs_add_le _ _
    _ = N * |main| + |error| := by rw [abs_mul, abs_of_nonneg hN]
    _ ≤ N * |main| +
        ∑ d ∈ wu Z,
          ∑ e ∈ (wu Z).filter
            (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
            (muR d) ^ 2 * (muR e) ^ 2 :=
      add_le_add le_rfl herror
theorem wjH
    {N V : ℝ} (hN : 1 ≤ N) (hV : 1 ≤ V) :
    (∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
      (wo V n) ^ 2) ≤
      (4 / 3 : ℝ) * N * (Real.log V + 3) ^ 2 := by
  have hNNonneg : 0 ≤ N := zero_le_one.trans hN
  have hVNonneg : 0 ≤ V := zero_le_one.trans hV
  have hFloorV : 1 ≤ ⌊V⌋₊ := (Nat.one_le_floor_iff V).2 hV
  have hExpanded :
      (∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        (wo V n) ^ 2) =
        ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
          (∑ d ∈ (wu ⌊V⌋₊).filter (fun d => d ∣ n),
            muR d) ^ 2 := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [wkz hVNonneg
      ((Nat.zero_le ⌊N⌋₊).trans_lt (Finset.mem_Ioc.mp hn).1)]
  have hMain := weD
    (Z := ⌊V⌋₊) (B := ⌊2 * N⌋₊) hFloorV
  have hMass := wjG
    (Z := ⌊V⌋₊) (B := ⌊2 * N⌋₊) hFloorV
  have hFloorTwoN : ((⌊2 * N⌋₊ : ℕ) : ℝ) ≤ 2 * N :=
    Nat.floor_le (mul_nonneg (by norm_num) hNNonneg)
  have hFloorVCast : ((⌊V⌋₊ : ℕ) : ℝ) ≤ V := Nat.floor_le hVNonneg
  have hFloorVPositive : (0 : ℝ) < (⌊V⌋₊ : ℕ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hFloorV)
  have hVPositive : 0 < V := zero_lt_one.trans_le hV
  have hLogLe : Real.log (⌊V⌋₊ : ℕ) ≤ Real.log V :=
    Real.strictMonoOn_log.monotoneOn
      hFloorVPositive hVPositive hFloorVCast
  have hLogFloorNonneg : 0 ≤ Real.log (⌊V⌋₊ : ℕ) :=
    Real.log_nonneg (by exact_mod_cast hFloorV)
  have hLogVNonneg : 0 ≤ Real.log V := Real.log_nonneg hV
  have hSquareLog :
      (Real.log (⌊V⌋₊ : ℕ) + 3) ^ 2 ≤ (Real.log V + 3) ^ 2 := by
    have hDiff : 0 ≤ (Real.log V + 3) -
        (Real.log (⌊V⌋₊ : ℕ) + 3) := sub_nonneg.mpr (by linarith)
    have hSum : 0 ≤ (Real.log V + 3) +
        (Real.log (⌊V⌋₊ : ℕ) + 3) := by linarith
    nlinarith [mul_nonneg hDiff hSum]
  calc
    (∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        (wo V n) ^ 2) =
        ∑ d ∈ wu ⌊V⌋₊,
          ∑ e ∈ (wu ⌊V⌋₊).filter
            (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
            muR d * muR e *
              ((((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
                (fun n => Nat.lcm d e ∣ n)).card : ℕ) : ℝ) := by
      rw [hExpanded,
        wjD,
        wjk]
    _ ≤ N * |∑ d ∈ wu ⌊V⌋₊,
          ∑ e ∈ (wu ⌊V⌋₊).filter
            (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
            muR d * muR e / (Nat.lcm d e : ℝ)| +
        ∑ d ∈ wu ⌊V⌋₊,
          ∑ e ∈ (wu ⌊V⌋₊).filter
            (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
            (muR d) ^ 2 * (muR e) ^ 2 :=
      whL hNNonneg ⌊V⌋₊
    _ ≤ N * ((4 / 9 : ℝ) *
          (Real.log (⌊V⌋₊ : ℕ) + 3) ^ 2) +
        (⌊2 * N⌋₊ : ℕ) *
          ((2 / 3 : ℝ) * (Real.log (⌊V⌋₊ : ℕ) + 3)) ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hMain hNNonneg) hMass
    _ ≤ N * ((4 / 9 : ℝ) *
          (Real.log (⌊V⌋₊ : ℕ) + 3) ^ 2) +
        (2 * N) *
          ((2 / 3 : ℝ) * (Real.log (⌊V⌋₊ : ℕ) + 3)) ^ 2 :=
      add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hFloorTwoN (sq_nonneg _))
    _ = (4 / 3 : ℝ) * N *
        (Real.log (⌊V⌋₊ : ℕ) + 3) ^ 2 := by ring
    _ ≤ (4 / 3 : ℝ) * N * (Real.log V + 3) ^ 2 :=
      mul_le_mul_of_nonneg_left hSquareLog
        (mul_nonneg (by norm_num) hNNonneg)
end
end wa.wb
end

-- GranvilleRamarePrefix
section
namespace wa.wb
open scoped BigOperators
noncomputable section
theorem wjI
    {V : ℝ} (hV : 1 ≤ V) (X : ℕ) :
    (∑ n ∈ Finset.Ioc 0 X,
      (wo V n) ^ 2) ≤
      (4 / 3 : ℝ) * (X : ℝ) * (Real.log V + 3) ^ 2 := by
  induction X using Nat.strong_induction_on with
  | h X ih =>
      by_cases hXZero : X = 0
      · subst X
        simp
      by_cases hXOne : X = 1
      · subst X
        have hLog : 0 ≤ Real.log V := Real.log_nonneg hV
        have hCoefficient : wo V 1 = 1 := by
          unfold wo
          rw [Nat.divisors_one]
          have hFilter :
              ({1} : Finset ℕ).filter (fun d : ℕ => (d : ℝ) ≤ V) = {1} := by
            apply Finset.filter_eq_self.mpr
            intro d hd
            simp only [Finset.mem_singleton] at hd
            subst d
            simpa only [Nat.cast_one] using hV
          rw [hFilter]
          simp
        norm_num [hCoefficient]
        nlinarith [sq_nonneg (Real.log V)]
      have hXTwo : 2 ≤ X := by omega
      have hHalfLt : X / 2 < X :=
        Nat.div_lt_self (Nat.zero_lt_of_lt hXTwo) (Nat.le_refl 2)
      have hLower := ih (X / 2) hHalfLt
      have hHalfReal : (1 : ℝ) ≤ (X : ℝ) / 2 := by
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
        exact_mod_cast hXTwo
      have hUpper := wjH
        (N := (X : ℝ) / 2) (V := V) hHalfReal hV
      have hFloorHalf : ⌊(X : ℝ) / 2⌋₊ = X / 2 := by
        simpa using (Nat.floor_div_natCast (K := ℝ) (X : ℝ) 2)
      have hTwiceHalf : (2 : ℝ) * ((X : ℝ) / 2) = X := by ring
      rw [hFloorHalf, hTwiceHalf, Nat.floor_natCast] at hUpper
      have hHalfLe : X / 2 ≤ X := Nat.div_le_self X 2
      have hDisjoint :
          Disjoint (Finset.Ioc 0 (X / 2)) (Finset.Ioc (X / 2) X) :=
        Finset.Ioc_disjoint_Ioc_of_le le_rfl
      have hSplit :
          (∑ n ∈ Finset.Ioc 0 X,
            (wo V n) ^ 2) =
            (∑ n ∈ Finset.Ioc 0 (X / 2),
              (wo V n) ^ 2) +
            ∑ n ∈ Finset.Ioc (X / 2) X,
              (wo V n) ^ 2 := by
        rw [← Finset.sum_union hDisjoint,
          Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hHalfLe]
      have hLength :
          ((X / 2 : ℕ) : ℝ) + (X : ℝ) / 2 ≤ (X : ℝ) := by
        have hFloorLe : ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) / 2 :=
          Nat.cast_div_le
        linarith
      have hFactorNonneg :
          0 ≤ (4 / 3 : ℝ) * (Real.log V + 3) ^ 2 :=
        mul_nonneg (by norm_num) (sq_nonneg _)
      rw [hSplit]
      calc
        (∑ n ∈ Finset.Ioc 0 (X / 2),
            (wo V n) ^ 2) +
            ∑ n ∈ Finset.Ioc (X / 2) X,
              (wo V n) ^ 2 ≤
            (4 / 3 : ℝ) * ((X / 2 : ℕ) : ℝ) *
                (Real.log V + 3) ^ 2 +
              (4 / 3 : ℝ) * ((X : ℝ) / 2) *
                (Real.log V + 3) ^ 2 := add_le_add hLower hUpper
        _ = ((4 / 3 : ℝ) * (Real.log V + 3) ^ 2) *
              (((X / 2 : ℕ) : ℝ) + (X : ℝ) / 2) := by ring
        _ ≤ ((4 / 3 : ℝ) * (Real.log V + 3) ^ 2) * (X : ℝ) :=
          mul_le_mul_of_nonneg_left hLength hFactorNonneg
        _ = (4 / 3 : ℝ) * (X : ℝ) * (Real.log V + 3) ^ 2 := by ring
theorem wjg
    {V : ℝ} {x M : ℕ} (hV : 1 ≤ V) (hM : 0 < M) :
    (∑ k ∈ (Finset.Ioc 0 (x / M)).filter
      (fun k : ℕ => V < (k : ℝ)),
      ‖(wo V k : ℂ)‖ ^ 2) ≤
      4 * (x : ℝ) / (3 * (M : ℝ)) *
        (Real.log (Real.exp 3 * V)) ^ 2 := by
  have hSubset :
      (Finset.Ioc 0 (x / M)).filter (fun k : ℕ => V < (k : ℝ)) ⊆
        Finset.Ioc 0 (x / M) := Finset.filter_subset _ _
  have hPrefix := wjI hV (x / M)
  have hRestricted :
      (∑ k ∈ (Finset.Ioc 0 (x / M)).filter
          (fun k : ℕ => V < (k : ℝ)),
          ‖(wo V k : ℂ)‖ ^ 2) ≤
        ∑ k ∈ Finset.Ioc 0 (x / M),
          (wo V k) ^ 2 := by
    calc
      (∑ k ∈ (Finset.Ioc 0 (x / M)).filter
          (fun k : ℕ => V < (k : ℝ)),
          ‖(wo V k : ℂ)‖ ^ 2) =
          ∑ k ∈ (Finset.Ioc 0 (x / M)).filter
            (fun k : ℕ => V < (k : ℝ)),
            (wo V k) ^ 2 := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ k ∈ Finset.Ioc 0 (x / M),
            (wo V k) ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hSubset
        intro k hk hNot
        exact sq_nonneg _
  have hQuotient :
      (((x / M : ℕ) : ℝ)) ≤ (x : ℝ) / (M : ℝ) :=
    Nat.cast_div_le
  have hFactorNonneg :
      0 ≤ (4 / 3 : ℝ) * (Real.log V + 3) ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  have hLog : Real.log (Real.exp 3 * V) = Real.log V + 3 := by
    rw [Real.log_mul (Real.exp_ne_zero 3) (ne_of_gt (zero_lt_one.trans_le hV)),
      Real.log_exp]
    ring
  calc
    (∑ k ∈ (Finset.Ioc 0 (x / M)).filter
        (fun k : ℕ => V < (k : ℝ)),
        ‖(wo V k : ℂ)‖ ^ 2) ≤
        ∑ k ∈ Finset.Ioc 0 (x / M),
          (wo V k) ^ 2 := hRestricted
    _ ≤ (4 / 3 : ℝ) * (((x / M : ℕ) : ℝ)) *
          (Real.log V + 3) ^ 2 := hPrefix
    _ = ((4 / 3 : ℝ) * (Real.log V + 3) ^ 2) *
          (((x / M : ℕ) : ℝ)) := by ring
    _ ≤ ((4 / 3 : ℝ) * (Real.log V + 3) ^ 2) *
          ((x : ℝ) / (M : ℝ)) :=
      mul_le_mul_of_nonneg_left hQuotient hFactorNonneg
    _ = 4 * (x : ℝ) / (3 * (M : ℝ)) *
          (Real.log (Real.exp 3 * V)) ^ 2 := by
      rw [hLog]
      have hMReal : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
      field_simp [hMReal]
end
end wa.wb
end

-- VaughanFourthTermMangoldtEnergy
section
namespace wa.wb
open scoped BigOperators ArithmeticFunction.vonMangoldt
noncomputable section
theorem wji
    {A U V : ℝ} (_hA : 0 ≤ A)
    (hpsi : ∀ z : ℝ, 0 ≤ z → Chebyshev.psi z ≤ A * z)
    (x alpha : ℕ) :
    (∑ m ∈ wP U V x alpha,
      ‖((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)‖ ^ 2) ≤
      2 * A * (2 ^ alpha : ℕ) *
        Real.log (2 * ((2 ^ alpha : ℕ) : ℝ)) := by
  let M : ℕ := 2 ^ alpha
  have hMpos : 0 < M := by
    dsimp only [M]
    positivity
  have hMnonneg : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  have hlogNonneg : 0 ≤ Real.log (2 * (M : ℝ)) := by
    apply Real.log_nonneg
    have hMoneNat : 1 ≤ M := by omega
    have hMone : (1 : ℝ) ≤ M := by exact_mod_cast hMoneNat
    nlinarith
  have hsupport (m : ℕ)
      (hm : m ∈ wP U V x alpha) :
      0 < m ∧ m ≤ 2 * M := by
    rcases Finset.mem_filter.mp hm with ⟨hmBlock, _hmCutoffs⟩
    rcases Finset.mem_Ioc.mp hmBlock with ⟨hMlt, hmUpper⟩
    refine ⟨hMpos.trans hMlt, ?_⟩
    simpa only [M, wv, pow_succ, Nat.succ_eq_add_one,
      Nat.mul_comm] using hmUpper
  have hpoint (m : ℕ)
      (hm : m ∈ wP U V x alpha) :
      ‖((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)‖ ^ 2 ≤
        ArithmeticFunction.vonMangoldt m * Real.log (2 * (M : ℝ)) := by
    have hmBounds := hsupport m hm
    have hmPosReal : 0 < (m : ℝ) := by exact_mod_cast hmBounds.1
    have hmUpperReal : (m : ℝ) ≤ 2 * (M : ℝ) := by
      exact_mod_cast hmBounds.2
    simp only [Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, pow_two]
    apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log hmPosReal hmUpperReal)
  have hprefix :
      (∑ m ∈ wP U V x alpha,
        ArithmeticFunction.vonMangoldt m) ≤
        Chebyshev.psi ((2 * M : ℕ) : ℝ) := by
    rw [Chebyshev.psi, Nat.floor_natCast]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      exact Finset.mem_Ioc.mpr (hsupport m hm)
    · intro m _hm _hmNot
      exact ArithmeticFunction.vonMangoldt_nonneg
  calc
    (∑ m ∈ wP U V x alpha,
        ‖((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)‖ ^ 2) ≤
        ∑ m ∈ wP U V x alpha,
          ArithmeticFunction.vonMangoldt m * Real.log (2 * (M : ℝ)) := by
      apply Finset.sum_le_sum
      intro m hm
      exact hpoint m hm
    _ = (∑ m ∈ wP U V x alpha,
          ArithmeticFunction.vonMangoldt m) * Real.log (2 * (M : ℝ)) := by
      rw [Finset.sum_mul]
    _ ≤ Chebyshev.psi ((2 * M : ℕ) : ℝ) *
        Real.log (2 * (M : ℝ)) :=
      mul_le_mul_of_nonneg_right hprefix hlogNonneg
    _ ≤ (A * ((2 * M : ℕ) : ℝ)) * Real.log (2 * (M : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ hlogNonneg
      exact hpsi _ (by positivity)
    _ = 2 * A * (M : ℝ) * Real.log (2 * (M : ℝ)) := by
      push_cast
      ring
    _ = 2 * A * (2 ^ alpha : ℕ) *
        Real.log (2 * ((2 ^ alpha : ℕ) : ℝ)) := by
      rfl
theorem wiC
    {A U V : ℝ} (hA : 0 ≤ A)
    (hpsi : ∀ z : ℝ, 0 ≤ z → Chebyshev.psi z ≤ A * z)
    (x alpha : ℕ) :
    Real.sqrt (∑ m ∈ wP U V x alpha,
      ‖((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)‖ ^ 2) ≤
      Real.sqrt 2 * Real.sqrt A * Real.sqrt ((2 ^ alpha : ℕ) : ℝ) *
        Real.sqrt (Real.log (2 * ((2 ^ alpha : ℕ) : ℝ))) := by
  let M : ℕ := 2 ^ alpha
  have hMnonneg : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  have henergy :=
    wji
      (A := A) (U := U) (V := V) hA hpsi x alpha
  change Real.sqrt (∑ m ∈ wP U V x alpha,
      ‖((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)‖ ^ 2) ≤
    Real.sqrt 2 * Real.sqrt A * Real.sqrt (M : ℝ) *
      Real.sqrt (Real.log (2 * (M : ℝ)))
  change (∑ m ∈ wP U V x alpha,
      ‖((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)‖ ^ 2) ≤
    2 * A * (M : ℝ) * Real.log (2 * (M : ℝ)) at henergy
  calc
    Real.sqrt (∑ m ∈ wP U V x alpha,
        ‖((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)‖ ^ 2) ≤
        Real.sqrt (2 * A * (M : ℝ) * Real.log (2 * (M : ℝ))) :=
      Real.sqrt_le_sqrt henergy
    _ = Real.sqrt (2 * (A * ((M : ℝ) * Real.log (2 * (M : ℝ))))) := by
      congr 1
      ring
    _ = Real.sqrt 2 * Real.sqrt (A *
        ((M : ℝ) * Real.log (2 * (M : ℝ)))) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    _ = Real.sqrt 2 * (Real.sqrt A *
        Real.sqrt ((M : ℝ) * Real.log (2 * (M : ℝ)))) := by
      rw [Real.sqrt_mul hA]
    _ = Real.sqrt 2 * Real.sqrt A * Real.sqrt (M : ℝ) *
        Real.sqrt (Real.log (2 * (M : ℝ))) := by
      rw [Real.sqrt_mul hMnonneg]
      ring
end
end wa.wb
end

-- VaughanFourthTermConclusion
section
namespace wa.wb
open scoped BigOperators
noncomputable section
theorem wiA
    {V : ℝ} {x alpha : ℕ} (hV : 1 ≤ V) :
    Real.sqrt (∑ k ∈ wbx V x alpha,
      ‖(wo V k : ℂ)‖ ^ 2) ≤
      2 / Real.sqrt 3 *
        Real.sqrt ((x : ℝ) / ((2 ^ alpha : ℕ) : ℝ)) *
        Real.log (Real.exp 3 * V) := by
  let M : ℕ := 2 ^ alpha
  have hM : 0 < M := by positivity
  have henergy := wjg
    (V := V) (x := x) (M := M) hV hM
  have hLog : 0 ≤ Real.log (Real.exp 3 * V) := by
    apply Real.log_nonneg
    have hExp : 1 ≤ Real.exp (3 : ℝ) :=
      (Real.one_le_exp_iff).2 (by norm_num)
    nlinarith [mul_pos (Real.exp_pos 3) (zero_lt_one.trans_le hV)]
  have hBase : 0 ≤ 4 * (x : ℝ) / (3 * (M : ℝ)) := by positivity
  have hSqrt := Real.sqrt_le_sqrt henergy
  have hBaseEq :
      4 * (x : ℝ) / (3 * (M : ℝ)) =
        (4 / 3 : ℝ) * ((x : ℝ) / (M : ℝ)) := by ring
  have hSqrtFourThirds :
      Real.sqrt (4 / 3 : ℝ) = 2 / Real.sqrt 3 := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4)]
    have hSqrtFour : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hSqrtFour]
  rw [Real.sqrt_mul hBase, Real.sqrt_sq hLog, hBaseEq,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 / 3),
    hSqrtFourThirds] at hSqrt
  simpa only [wbx, M] using hSqrt
noncomputable def wX (A : ℝ) : ℝ :=
  2 * Real.sqrt 2 * Real.sqrt A * wn / Real.sqrt 3
theorem wkh
    {A U V : ℝ} {x Q alpha : ℕ}
    (hA : 0 ≤ A)
    (hpsi : ∀ z : ℝ, 0 ≤ z → Chebyshev.psi z ≤ A * z)
    (_hx : 1 ≤ x) (_hU : 1 ≤ U) (hV : 1 ≤ V)
    (halpha : alpha ∈ wO U V x) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : wc q,
          wbc U V x q alpha chi) ≤
      wX A *
        ((x : ℝ) +
          (Q : ℝ) * Real.sqrt ((x : ℝ) * (2 ^ alpha : ℕ)) +
          (Q : ℝ) * (x : ℝ) /
            Real.sqrt ((2 ^ alpha : ℕ) : ℝ) +
          (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)) *
        Real.sqrt (Real.log (2 * ((2 ^ alpha : ℕ) : ℝ))) *
        Real.log (Real.exp 3 * V) * Real.log (4 * (x : ℝ)) := by
  classical
  let M : ℕ := 2 ^ alpha
  let R : ℕ := x / M
  have hM : 0 < M := by positivity
  have hMReal : 0 < (M : ℝ) := by exact_mod_cast hM
  rcases Finset.mem_filter.mp halpha with
    ⟨_halphaRange, _hMlower, hMupper⟩
  change (M : ℝ) < (x : ℝ) / V at hMupper
  have hVpos : 0 < V := zero_lt_one.trans_le hV
  have hQuotientLeX : (x : ℝ) / V ≤ (x : ℝ) := by
    apply (div_le_iff₀ hVpos).2
    nlinarith [show (0 : ℝ) ≤ (x : ℝ) by positivity]
  have hMltReal : (M : ℝ) < (x : ℝ) := hMupper.trans_le hQuotientLeX
  have hMlt : M < x := by exact_mod_cast hMltReal
  have hR : 0 < R := Nat.div_pos hMlt.le hM
  have hsm : wP U V x alpha ⊆
      Finset.Ioc M (M + M) := by
    intro m hm
    have hmBlock := (Finset.mem_filter.mp hm).1
    rw [wv, Finset.mem_Ioc] at hmBlock
    rw [Finset.mem_Ioc]
    constructor
    · simpa only [M] using hmBlock.1
    · calc
        m ≤ 2 ^ (alpha + 1) := hmBlock.2
        _ = M + M := by
          rw [pow_succ]
          dsimp only [M]
          omega
  have hsn : wbx V x alpha ⊆
      Finset.Ioc 0 (0 + R) := by
    intro k hk
    have hkIoc := (Finset.mem_filter.mp hk).1
    rw [Finset.mem_Ioc]
    constructor
    · exact (Finset.mem_Ioc.mp hkIoc).1
    · simpa only [wbx, R, M, zero_add] using
        (Finset.mem_Ioc.mp hkIoc).2
  have hblock :=
    wej
      Q M M 0 R hM hR
      (wP U V x alpha)
      (wbx V x alpha)
      hsm hsn
      (fun m ↦ (ArithmeticFunction.vonMangoldt m : ℂ))
      (fun k ↦ (wo V k : ℂ))
  have hraw :
      (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : wc q,
            wbc U V x q alpha chi) ≤
        wn *
          Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
          Real.sqrt ((R : ℝ) + (Q : ℝ) ^ 2) *
          Real.sqrt (∑ m ∈ wP U V x alpha,
            ‖(ArithmeticFunction.vonMangoldt m : ℂ)‖ ^ 2) *
          Real.sqrt (∑ k ∈ wbx V x alpha,
            ‖(wo V k : ℂ)‖ ^ 2) *
          Real.log (2 * (((M + M) * R : ℕ) : ℝ)) := by
    simpa only [wbc, M, R, zero_add] using hblock
  have hmEnergy :=
    wiC
      (A := A) (U := U) (V := V) hA hpsi x alpha
  have hkEnergy :=
    wiA
      (V := V) (x := x) (alpha := alpha) hV
  have hMRNat : M * R ≤ x := by
    simpa only [R, Nat.mul_comm] using Nat.div_mul_le_self x M
  have hMR : (M : ℝ) * (R : ℝ) ≤ (x : ℝ) := by exact_mod_cast hMRNat
  have hcap :
      2 * ((((M + M) * R : ℕ) : ℝ)) ≤ 4 * (x : ℝ) := by
    norm_num only [Nat.cast_mul, Nat.cast_add]
    nlinarith
  have hlogCap :
      Real.log (2 * ((((M + M) * R : ℕ) : ℝ))) ≤
        Real.log (4 * (x : ℝ)) :=
    Real.log_le_log (by positivity) hcap
  have hRle : (R : ℝ) ≤ (x : ℝ) / (M : ℝ) := by
    simpa only [R] using
      (Nat.cast_div_le (α := ℝ) (m := x) (n := M))
  have hxm : 0 ≤ (x : ℝ) / (M : ℝ) := by positivity
  have hsqrtR : Real.sqrt (R : ℝ) ≤
      Real.sqrt ((x : ℝ) / (M : ℝ)) := Real.sqrt_le_sqrt hRle
  have hsqrtAddM :
      Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) ≤
        Real.sqrt (M : ℝ) + (Q : ℝ) := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · have hcross : 0 ≤ (Q : ℝ) * Real.sqrt (M : ℝ) := by positivity
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg M),
        Real.sqrt_nonneg (M : ℝ)]
  have hsqrtAddR :
      Real.sqrt ((R : ℝ) + (Q : ℝ) ^ 2) ≤
        Real.sqrt ((x : ℝ) / (M : ℝ)) + (Q : ℝ) := by
    calc
      Real.sqrt ((R : ℝ) + (Q : ℝ) ^ 2) ≤
          Real.sqrt (R : ℝ) + (Q : ℝ) := by
        rw [Real.sqrt_le_iff]
        constructor
        · positivity
        · have hcross : 0 ≤ (Q : ℝ) * Real.sqrt (R : ℝ) := by positivity
          nlinarith [Real.sq_sqrt (Nat.cast_nonneg R),
            Real.sqrt_nonneg (R : ℝ)]
      _ ≤ Real.sqrt ((x : ℝ) / (M : ℝ)) + (Q : ℝ) := by
        simpa only [add_comm] using add_le_add_right hsqrtR (Q : ℝ)
  have hLogM : 0 ≤ Real.log (2 * (M : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * M by omega))
  have hLogV : 0 ≤ Real.log (Real.exp 3 * V) := by
    apply Real.log_nonneg
    have hExp : 1 ≤ Real.exp (3 : ℝ) :=
      (Real.one_le_exp_iff).2 (by norm_num)
    nlinarith [mul_pos (Real.exp_pos 3) hVpos]
  have hLogX : 0 ≤ Real.log (4 * (x : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 4 * x by omega))
  have hLogK : 0 ≤
      Real.log (2 * ((((M + M) * R : ℕ) : ℝ))) :=
    Real.log_nonneg (by
      have hKpos : 0 < (M + M) * R := Nat.mul_pos (by omega) hR
      exact_mod_cast (show 1 ≤ 2 * ((M + M) * R) by omega))
  have hstage :
      (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : wc q,
            wbc U V x q alpha chi) ≤
        wn *
          (Real.sqrt (M : ℝ) + (Q : ℝ)) *
          (Real.sqrt ((x : ℝ) / (M : ℝ)) + (Q : ℝ)) *
          (Real.sqrt 2 * Real.sqrt A * Real.sqrt (M : ℝ) *
            Real.sqrt (Real.log (2 * (M : ℝ)))) *
          (2 / Real.sqrt 3 *
            Real.sqrt ((x : ℝ) / (M : ℝ)) *
            Real.log (Real.exp 3 * V)) *
          Real.log (4 * (x : ℝ)) := by
    calc
      _ ≤ wn *
          Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
          Real.sqrt ((R : ℝ) + (Q : ℝ) ^ 2) *
          (Real.sqrt 2 * Real.sqrt A * Real.sqrt (M : ℝ) *
            Real.sqrt (Real.log (2 * (M : ℝ)))) *
          (2 / Real.sqrt 3 *
            Real.sqrt ((x : ℝ) / (M : ℝ)) *
            Real.log (Real.exp 3 * V)) *
          Real.log (2 * ((((M + M) * R : ℕ) : ℝ))) := by
        exact hraw.trans (by
          gcongr
          all_goals positivity [wbH])
      _ ≤ _ := by
        gcongr <;> positivity [wbH]
  have hsM : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) :=
    Real.mul_self_sqrt hMReal.le
  have hmx : (M : ℝ) * ((x : ℝ) / (M : ℝ)) = (x : ℝ) := by
    field_simp
  have hprod : Real.sqrt (M : ℝ) *
      Real.sqrt ((x : ℝ) / (M : ℝ)) = Real.sqrt (x : ℝ) := by
    rw [← Real.sqrt_mul hMReal.le, hmx]
  have hsR : Real.sqrt ((x : ℝ) / (M : ℝ)) *
      Real.sqrt ((x : ℝ) / (M : ℝ)) = (x : ℝ) / (M : ℝ) :=
    Real.mul_self_sqrt hxm
  have hsX : Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) = (x : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hsqrtXM : Real.sqrt ((x : ℝ) * (M : ℝ)) =
      Real.sqrt (x : ℝ) * Real.sqrt (M : ℝ) :=
    Real.sqrt_mul (by positivity) _
  have hsqrtMne : Real.sqrt (M : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 hMReal
  have hdiv : (x : ℝ) / Real.sqrt (M : ℝ) =
      ((x : ℝ) / (M : ℝ)) * Real.sqrt (M : ℝ) := by
    symm
    calc
      ((x : ℝ) / (M : ℝ)) * Real.sqrt (M : ℝ) =
          (x : ℝ) * Real.sqrt (M : ℝ) / (M : ℝ) := by ring
      _ = (x : ℝ) * Real.sqrt (M : ℝ) /
          (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) := by rw [hsM]
      _ = (x : ℝ) / Real.sqrt (M : ℝ) := by field_simp
  have hmul : (M : ℝ) * Real.sqrt ((x : ℝ) / (M : ℝ)) =
      Real.sqrt (x : ℝ) * Real.sqrt (M : ℝ) := by
    calc
      (M : ℝ) * Real.sqrt ((x : ℝ) / (M : ℝ)) =
          (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) *
            Real.sqrt ((x : ℝ) / (M : ℝ)) := by rw [hsM]
      _ = Real.sqrt (M : ℝ) *
          (Real.sqrt (M : ℝ) * Real.sqrt ((x : ℝ) / (M : ℝ))) := by ring
      _ = Real.sqrt (M : ℝ) * Real.sqrt (x : ℝ) := by rw [hprod]
      _ = Real.sqrt (x : ℝ) * Real.sqrt (M : ℝ) := mul_comm _ _
  have hscalar :
      (Real.sqrt (M : ℝ) + (Q : ℝ)) *
          (Real.sqrt ((x : ℝ) / (M : ℝ)) + (Q : ℝ)) *
          Real.sqrt (M : ℝ) * Real.sqrt ((x : ℝ) / (M : ℝ)) =
        (x : ℝ) +
          (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) +
          (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) +
          (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ) := by
    calc
      _ = (Real.sqrt (M : ℝ) * Real.sqrt ((x : ℝ) / (M : ℝ))) *
            (Real.sqrt (M : ℝ) * Real.sqrt ((x : ℝ) / (M : ℝ))) +
          (Q : ℝ) * (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) *
            Real.sqrt ((x : ℝ) / (M : ℝ)) +
          (Q : ℝ) * (Real.sqrt ((x : ℝ) / (M : ℝ)) *
            Real.sqrt ((x : ℝ) / (M : ℝ))) * Real.sqrt (M : ℝ) +
          (Q : ℝ) ^ 2 *
            (Real.sqrt (M : ℝ) * Real.sqrt ((x : ℝ) / (M : ℝ))) := by ring
      _ = (x : ℝ) + (Q : ℝ) * (M : ℝ) *
            Real.sqrt ((x : ℝ) / (M : ℝ)) +
          (Q : ℝ) * ((x : ℝ) / (M : ℝ)) * Real.sqrt (M : ℝ) +
          (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ) := by
        rw [hprod, hsX, hsM, hsR]
      _ = (x : ℝ) + (Q : ℝ) *
            (Real.sqrt (x : ℝ) * Real.sqrt (M : ℝ)) +
          (Q : ℝ) * ((x : ℝ) / Real.sqrt (M : ℝ)) +
          (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ) := by
        rw [mul_assoc (Q : ℝ) (M : ℝ), hmul,
          mul_assoc (Q : ℝ) ((x : ℝ) / (M : ℝ)), ← hdiv]
      _ = _ := by rw [hsqrtXM]; ring
  calc
    _ ≤ wn *
        (Real.sqrt (M : ℝ) + (Q : ℝ)) *
        (Real.sqrt ((x : ℝ) / (M : ℝ)) + (Q : ℝ)) *
        (Real.sqrt 2 * Real.sqrt A * Real.sqrt (M : ℝ) *
          Real.sqrt (Real.log (2 * (M : ℝ)))) *
        (2 / Real.sqrt 3 *
          Real.sqrt ((x : ℝ) / (M : ℝ)) *
          Real.log (Real.exp 3 * V)) *
        Real.log (4 * (x : ℝ)) := hstage
    _ = wX A *
        ((x : ℝ) +
          (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) +
          (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) +
          (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)) *
        Real.sqrt (Real.log (2 * (M : ℝ))) *
        Real.log (Real.exp 3 * V) * Real.log (4 * (x : ℝ)) := by
      rw [← hscalar]
      unfold wX
      ring
    _ = _ := by rfl
end
end wa.wb
end

-- VaughanFourthTermScales
section
namespace wa.wb
noncomputable section
noncomputable def wF (V : ℝ) (x : ℕ) : ℝ :=
  max 0 (Real.log (2 * (x : ℝ) / V))
theorem weQ
    {U V : ℝ} (hV : 1 ≤ V) (x : ℕ) :
    ((wO U V x).card : ℝ) ≤
      wF V x / Real.log 2 := by
  have hVpos : 0 < V := zero_lt_one.trans_le hV
  have hquotNonneg : 0 ≤ (x : ℝ) / V :=
    div_nonneg (Nat.cast_nonneg x) hVpos.le
  by_cases hfloorZero : ⌊(x : ℝ) / V⌋₊ = 0
  · have hempty : wO U V x = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro alpha halpha
      rcases Finset.mem_filter.mp halpha with ⟨_halphaRange, halphaBounds⟩
      dsimp only at halphaBounds
      have hMfloor : 2 ^ alpha ≤ ⌊(x : ℝ) / V⌋₊ :=
        Nat.le_floor halphaBounds.2.le
      rw [hfloorZero] at hMfloor
      have hMpos : 0 < 2 ^ alpha := by positivity
      omega
    rw [hempty]
    simp only [Finset.card_empty, Nat.cast_zero]
    exact div_nonneg (by
      unfold wF
      exact le_max_left _ _)
      (Real.log_pos (by norm_num)).le
  · have hfloorPos : 0 < ⌊(x : ℝ) / V⌋₊ :=
      Nat.pos_of_ne_zero hfloorZero
    have hfloorLe : ((⌊(x : ℝ) / V⌋₊ : ℕ) : ℝ) ≤ (x : ℝ) / V :=
      Nat.floor_le hquotNonneg
    have htwiceFloorLe :
        2 * ((⌊(x : ℝ) / V⌋₊ : ℕ) : ℝ) ≤ 2 * (x : ℝ) / V := by
      calc
        2 * ((⌊(x : ℝ) / V⌋₊ : ℕ) : ℝ) ≤
            2 * ((x : ℝ) / V) :=
          mul_le_mul_of_nonneg_left hfloorLe (by norm_num)
        _ = 2 * (x : ℝ) / V := by ring
    calc
      ((wO U V x).card : ℝ) ≤
          ((wL ⌊(x : ℝ) / V⌋₊).card : ℝ) := by
        rw [wO]
        exact_mod_cast Finset.card_filter_le
          (wL ⌊(x : ℝ) / V⌋₊) _
      _ ≤ Real.log (2 * ((⌊(x : ℝ) / V⌋₊ : ℕ) : ℝ)) /
          Real.log 2 :=
        wdl hfloorPos
      _ ≤ Real.log (2 * (x : ℝ) / V) / Real.log 2 := by
        apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
        exact Real.log_le_log (by positivity) htwiceFloorLe
      _ ≤ wF V x / Real.log 2 := by
        apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
        exact le_max_right _ _
end
end wa.wb
end

-- VaughanFourthTermEquation
section
namespace wa.wb
open scoped BigOperators
noncomputable section
theorem wjR
    {U V : ℝ} {x Q : ℕ}
    (hx : 1 ≤ x) (hU : 1 ≤ U) (hV : 1 ≤ V) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : wc q,
          wby U V x q chi.1) ≤
      ∑ alpha ∈ wO U V x,
        ∑ q ∈ Finset.Ioc 0 Q,
          (q : ℝ) / (q.totient : ℝ) *
            ∑ chi : wc q,
              wbc U V x q alpha chi.1 := by
  classical
  let scales := wO U V x
  let weight : ℕ → ℝ := fun q ↦ (q : ℝ) / (q.totient : ℝ)
  have hendpoint :
      (∑ q ∈ Finset.Ioc 0 Q,
        weight q * ∑ chi : wc q,
          wby U V x q chi.1) ≤
        ∑ q ∈ Finset.Ioc 0 Q,
          weight q * ∑ chi : wc q,
            ∑ alpha ∈ scales,
              wbc U V x q alpha chi.1 := by
    apply Finset.sum_le_sum
    intro q _hq
    apply mul_le_mul_of_nonneg_left
    · apply Finset.sum_le_sum
      intro chi _hchi
      exact wkS
        hU hV hx chi.1
    · dsimp only [weight]
      positivity
  have hreorder :
      (∑ q ∈ Finset.Ioc 0 Q,
        weight q * ∑ chi : wc q,
          ∑ alpha ∈ scales,
            wbc U V x q alpha chi.1) =
        ∑ alpha ∈ scales,
          ∑ q ∈ Finset.Ioc 0 Q,
            weight q * ∑ chi : wc q,
              wbc U V x q alpha chi.1 := by
    have hperq (q : ℕ) :
        weight q * ∑ chi : wc q,
            ∑ alpha ∈ scales,
              wbc U V x q alpha chi.1 =
          ∑ alpha ∈ scales,
            weight q * ∑ chi : wc q,
              wbc U V x q alpha chi.1 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    calc
      _ = ∑ q ∈ Finset.Ioc 0 Q,
          ∑ alpha ∈ scales,
            weight q * ∑ chi : wc q,
              wbc U V x q alpha chi.1 := by
        apply Finset.sum_congr rfl
        intro q _hq
        exact hperq q
      _ = _ := Finset.sum_comm
  calc
    _ ≤ ∑ q ∈ Finset.Ioc 0 Q,
        weight q * ∑ chi : wc q,
          ∑ alpha ∈ scales,
            wbc U V x q alpha chi.1 := by
      simpa only [weight] using hendpoint
    _ = ∑ alpha ∈ scales,
        ∑ q ∈ Finset.Ioc 0 Q,
          weight q * ∑ chi : wc q,
            wbc U V x q alpha chi.1 := hreorder
    _ = _ := by rfl
theorem wjQ
    {A U V : ℝ} {x Q : ℕ}
    (hA : 0 ≤ A)
    (hpsi : ∀ z : ℝ, 0 ≤ z → Chebyshev.psi z ≤ A * z)
    (hx : 1 ≤ x) (hU : 1 ≤ U) (hV : 1 ≤ V) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : wc q,
          wby U V x q chi.1) ≤
      wX A / Real.log 2 *
        ((x : ℝ) + (Q : ℝ) * (x : ℝ) / Real.sqrt V +
          Real.sqrt 2 * (Q : ℝ) * (x : ℝ) / Real.sqrt U +
          (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)) *
        (wF V x * Real.sqrt (wF V x)) *
        Real.log (Real.exp 3 * V) * Real.log (4 * (x : ℝ)) := by
  classical
  let scales := wO U V x
  let B : ℝ := (x : ℝ) + (Q : ℝ) * (x : ℝ) / Real.sqrt V +
    Real.sqrt 2 * (Q : ℝ) * (x : ℝ) / Real.sqrt U +
    (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)
  let L : ℝ := wF V x
  let Vlog : ℝ := Real.log (Real.exp 3 * V)
  let Xlog : ℝ := Real.log (4 * (x : ℝ))
  let C : ℝ := wX A * B * Real.sqrt L * Vlog * Xlog
  have hxReal : 0 < (x : ℝ) := by exact_mod_cast hx
  have hxOneReal : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hUpos : 0 < U := zero_lt_one.trans_le hU
  have hVpos : 0 < V := zero_lt_one.trans_le hV
  have hLnonneg : 0 ≤ L := by
    dsimp only [L]
    unfold wF
    exact le_max_left _ _
  have hVlogPos : 0 < Vlog := by
    dsimp only [Vlog]
    apply Real.log_pos
    have hExp : 1 < Real.exp (3 : ℝ) := (Real.one_lt_exp_iff).2 (by norm_num)
    nlinarith [mul_pos (Real.exp_pos 3) hVpos]
  have hXlogPos : 0 < Xlog := by
    dsimp only [Xlog]
    exact Real.log_pos (by nlinarith [hxOneReal])
  have hBnonneg : 0 ≤ B := by
    dsimp only [B]
    positivity
  have hConstantNonneg : 0 ≤ wX A := by
    unfold wX
    positivity [wbH]
  have hCnonneg : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hbridge :=
    wjR
      (U := U) (V := V) (x := x) (Q := Q) hx hU hV
  have hsum :
      (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : wc q,
            wby U V x q chi.1) ≤
        ∑ _alpha ∈ scales, C := by
    apply hbridge.trans
    apply Finset.sum_le_sum
    intro alpha halpha
    let M : ℕ := 2 ^ alpha
    have hMpos : 0 < M := by positivity
    have hMreal : 0 < (M : ℝ) := by exact_mod_cast hMpos
    rcases Finset.mem_filter.mp halpha with
      ⟨_halphaRange, hMlower, hMupper⟩
    change U / 2 < (M : ℝ) at hMlower
    change (M : ℝ) < (x : ℝ) / V at hMupper
    have hRoot :
        Real.sqrt ((x : ℝ) * (M : ℝ)) ≤
          (x : ℝ) / Real.sqrt V := by
      have hroot' : Real.sqrt ((x : ℝ) * (M : ℝ)) ≤
          Real.sqrt ((x : ℝ) * ((x : ℝ) / V)) := by
        apply Real.sqrt_le_sqrt
        exact mul_le_mul_of_nonneg_left hMupper.le hxReal.le
      have heq : Real.sqrt ((x : ℝ) * ((x : ℝ) / V)) =
          (x : ℝ) / Real.sqrt V := by
        rw [Real.sqrt_mul hxReal.le, Real.sqrt_div hxReal.le]
        rw [← mul_div_assoc, Real.mul_self_sqrt hxReal.le]
      rwa [heq] at hroot'
    have hUtwoM : U ≤ 2 * (M : ℝ) := by linarith
    have hsqrtUle : Real.sqrt U ≤ Real.sqrt 2 * Real.sqrt (M : ℝ) := by
      calc
        Real.sqrt U ≤ Real.sqrt (2 * (M : ℝ)) :=
          Real.sqrt_le_sqrt hUtwoM
        _ = Real.sqrt 2 * Real.sqrt (M : ℝ) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hsqrtUpos : 0 < Real.sqrt U := Real.sqrt_pos.2 hUpos
    have hsqrtMpos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.2 hMreal
    have hInv : 1 / Real.sqrt (M : ℝ) ≤
        Real.sqrt 2 / Real.sqrt U := by
      apply (div_le_div_iff₀ hsqrtMpos hsqrtUpos).2
      simpa only [one_mul] using hsqrtUle
    have hRootTerm :
        (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) ≤
          (Q : ℝ) * (x : ℝ) / Real.sqrt V := by
      calc
        _ ≤ (Q : ℝ) * ((x : ℝ) / Real.sqrt V) :=
          mul_le_mul_of_nonneg_left hRoot (Nat.cast_nonneg Q)
        _ = _ := by ring
    have hInvTerm :
        (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) ≤
          Real.sqrt 2 * (Q : ℝ) * (x : ℝ) / Real.sqrt U := by
      calc
        _ = ((Q : ℝ) * (x : ℝ)) * (1 / Real.sqrt (M : ℝ)) := by ring
        _ ≤ ((Q : ℝ) * (x : ℝ)) *
            (Real.sqrt 2 / Real.sqrt U) :=
          mul_le_mul_of_nonneg_left hInv (by positivity)
        _ = _ := by ring
    have hBlockLe :
        (x : ℝ) +
            (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) +
            (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) +
            (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ) ≤ B := by
      dsimp only [B]
      linarith
    have hLog : Real.log (2 * (M : ℝ)) ≤ L := by
      have hArg : 2 * (M : ℝ) ≤ 2 * (x : ℝ) / V := by
        calc
          2 * (M : ℝ) ≤ 2 * ((x : ℝ) / V) :=
            mul_le_mul_of_nonneg_left hMupper.le (by norm_num)
          _ = 2 * (x : ℝ) / V := by ring
      have hRaw := Real.log_le_log (by positivity) hArg
      dsimp only [L, wF]
      exact hRaw.trans (le_max_right _ _)
    have hSqrtLog : Real.sqrt (Real.log (2 * (M : ℝ))) ≤
        Real.sqrt L := Real.sqrt_le_sqrt hLog
    have hBlockNonneg : 0 ≤
        (x : ℝ) +
          (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) +
          (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) +
          (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ) := by positivity
    have hBlock :=
      wkh
        (A := A) (U := U) (V := V) (x := x) (Q := Q) (alpha := alpha)
        hA hpsi hx hU hV halpha
    apply hBlock.trans
    dsimp only [C]
    calc
      wX A *
          ((x : ℝ) +
            (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) +
            (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) +
            (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)) *
          Real.sqrt (Real.log (2 * (M : ℝ))) * Vlog * Xlog ≤
          wX A * B *
            Real.sqrt (Real.log (2 * (M : ℝ))) * Vlog * Xlog := by
        gcongr
      _ ≤ wX A * B * Real.sqrt L * Vlog * Xlog := by
        gcongr
  have hcard := weQ
    (U := U) hV x
  change ((scales.card : ℕ) : ℝ) ≤ L / Real.log 2 at hcard
  calc
    _ ≤ ∑ _alpha ∈ scales, C := hsum
    _ = (scales.card : ℝ) * C := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (L / Real.log 2) * C :=
      mul_le_mul_of_nonneg_right hcard hCnonneg
    _ = wX A / Real.log 2 * B *
        (L * Real.sqrt L) * Vlog * Xlog := by ring
    _ = _ := by rfl
end
end wa.wb
end

-- VaughanThirdTermLargeConclusion
section
namespace wa.wb
open scoped BigOperators
noncomputable section
theorem wki
    {U V : ℝ} {x Q alpha : ℕ}
    (_hx : 1 ≤ x) (_hU : 1 ≤ U) (_hV : 1 ≤ V)
    (halpha : alpha ∈ wT U V x) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : wc q,
          wbd U V x q alpha chi) ≤
      wn *
        ((x : ℝ) +
          (Q : ℝ) * Real.sqrt ((x : ℝ) * (2 ^ alpha : ℕ)) +
          (Q : ℝ) * (x : ℝ) /
            Real.sqrt ((2 ^ alpha : ℕ) : ℝ) +
          (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)) *
        Real.log (2 * ((2 ^ alpha : ℕ) : ℝ)) *
        Real.log (4 * (x : ℝ)) := by
  classical
  let M : ℕ := 2 ^ alpha
  let R : ℕ := x / M
  have hM : 0 < M := by positivity
  have hMlt : M < x := by
    rcases Finset.mem_filter.mp halpha with ⟨_halphaRange, halphaBounds⟩
    dsimp only [M] at halphaBounds
    exact halphaBounds.2.2
  have hR : 0 < R := Nat.div_pos hMlt.le hM
  have hsm : wZ U V x alpha ⊆
      Finset.Ioc M (M + M) := by
    intro t ht
    have htBlock := (Finset.mem_inter.mp ht).2
    rw [wv, Finset.mem_Ioc] at htBlock
    rw [Finset.mem_Ioc]
    constructor
    · simpa only [M] using htBlock.1
    · calc
        t ≤ 2 ^ (alpha + 1) := htBlock.2
        _ = M + M := by
          rw [pow_succ]
          dsimp only [M]
          omega
  have hsn : wbG x alpha ⊆
      Finset.Ioc 0 (0 + R) := by
    intro r hr
    rw [wbG, Finset.mem_Icc] at hr
    rw [Finset.mem_Ioc]
    constructor
    · omega
    · simpa only [R, M, zero_add] using hr.2
  have hblock :=
    wej
      Q M M 0 R hM hR
      (wZ U V x alpha)
      (wbG x alpha)
      hsm hsn
      (fun t ↦ ((wl U V t : ℝ) : ℂ))
      (fun _ ↦ (1 : ℂ))
  have hcardR : (wbG x alpha).card = R := by
    rw [wbG, Nat.card_Icc]
    simp [R, M]
  have hraw :
      (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : wc q,
            wbd U V x q alpha chi) ≤
        wn *
          Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
          Real.sqrt ((R : ℝ) + (Q : ℝ) ^ 2) *
          Real.sqrt (∑ t ∈ wZ U V x alpha,
            ‖((wl U V t : ℝ) : ℂ)‖ ^ 2) *
          Real.sqrt (R : ℝ) *
          Real.log (2 * (((M + M) * R : ℕ) : ℝ)) := by
    simpa only [wbd, M, R, zero_add,
      norm_one, one_pow, Finset.sum_const, hcardR, Nat.cast_id,
      nsmul_eq_mul, mul_one] using hblock
  have henergy :=
    wiB U V x alpha
  have henergy' :
      Real.sqrt (∑ t ∈ wZ U V x alpha,
        ‖((wl U V t : ℝ) : ℂ)‖ ^ 2) ≤
        Real.sqrt (M : ℝ) * Real.log (2 * (M : ℝ)) := by
    simpa only [M] using henergy
  have hMRNat : M * R ≤ x := by
    simpa only [R, Nat.mul_comm] using Nat.div_mul_le_self x M
  have hMR : (M : ℝ) * (R : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast hMRNat
  have hcap :
      2 * ((((M + M) * R : ℕ) : ℝ)) ≤ 4 * (x : ℝ) := by
    norm_num only [Nat.cast_mul, Nat.cast_add]
    nlinarith
  have hlogCap :
      Real.log (2 * ((((M + M) * R : ℕ) : ℝ))) ≤
        Real.log (4 * (x : ℝ)) := by
    exact Real.log_le_log (by positivity) hcap
  have hRle : (R : ℝ) ≤ (x : ℝ) / (M : ℝ) := by
    simpa only [R] using
      (Nat.cast_div_le (α := ℝ) (m := x) (n := M))
  have hxm : 0 ≤ (x : ℝ) / (M : ℝ) := by positivity
  have hsqrtR : Real.sqrt (R : ℝ) ≤
      Real.sqrt ((x : ℝ) / (M : ℝ)) := Real.sqrt_le_sqrt hRle
  have hsqrtAddM :
      Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) ≤
        Real.sqrt (M : ℝ) + (Q : ℝ) := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · have hcross : 0 ≤ (Q : ℝ) * Real.sqrt (M : ℝ) := by positivity
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg M),
        Real.sqrt_nonneg (M : ℝ)]
  have hsqrtAddR :
      Real.sqrt ((R : ℝ) + (Q : ℝ) ^ 2) ≤
        Real.sqrt ((x : ℝ) / (M : ℝ)) + (Q : ℝ) := by
    calc
      Real.sqrt ((R : ℝ) + (Q : ℝ) ^ 2) ≤
          Real.sqrt (R : ℝ) + (Q : ℝ) := by
        rw [Real.sqrt_le_iff]
        constructor
        · positivity
        · have hcross : 0 ≤ (Q : ℝ) * Real.sqrt (R : ℝ) := by positivity
          nlinarith [Real.sq_sqrt (Nat.cast_nonneg R),
            Real.sqrt_nonneg (R : ℝ)]
      _ ≤ Real.sqrt ((x : ℝ) / (M : ℝ)) + (Q : ℝ) := by
        simpa only [add_comm] using add_le_add_right hsqrtR (Q : ℝ)
  have hlogM : 0 ≤ Real.log (2 * (M : ℝ)) :=
    Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ 2 * M by omega))
  have hlogX : 0 ≤ Real.log (4 * (x : ℝ)) :=
    Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ 4 * x by omega))
  have hlogK : 0 ≤
      Real.log (2 * ((((M + M) * R : ℕ) : ℝ))) :=
    Real.log_nonneg (by
      have hKpos : 0 < (M + M) * R := Nat.mul_pos (by omega) hR
      exact_mod_cast (show 1 ≤ 2 * ((M + M) * R) by omega))
  have hstage :
      (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : wc q,
            wbd U V x q alpha chi) ≤
        wn *
          (Real.sqrt (M : ℝ) + (Q : ℝ)) *
          (Real.sqrt ((x : ℝ) / (M : ℝ)) + (Q : ℝ)) *
          Real.sqrt (M : ℝ) *
          Real.sqrt ((x : ℝ) / (M : ℝ)) *
          Real.log (2 * (M : ℝ)) * Real.log (4 * (x : ℝ)) := by
    calc
      _ ≤ wn *
          Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
          Real.sqrt ((R : ℝ) + (Q : ℝ) ^ 2) *
          (Real.sqrt (M : ℝ) * Real.log (2 * (M : ℝ))) *
          Real.sqrt (R : ℝ) *
          Real.log (2 * ((((M + M) * R : ℕ) : ℝ))) := by
        exact hraw.trans (by
          gcongr
          positivity [wbH])
      _ ≤ wn *
          (Real.sqrt (M : ℝ) + (Q : ℝ)) *
          (Real.sqrt ((x : ℝ) / (M : ℝ)) + (Q : ℝ)) *
          (Real.sqrt (M : ℝ) * Real.log (2 * (M : ℝ))) *
          Real.sqrt ((x : ℝ) / (M : ℝ)) *
          Real.log (4 * (x : ℝ)) := by
        gcongr <;> positivity [wbH]
      _ = wn *
          (Real.sqrt (M : ℝ) + (Q : ℝ)) *
          (Real.sqrt ((x : ℝ) / (M : ℝ)) + (Q : ℝ)) *
          Real.sqrt (M : ℝ) *
          Real.sqrt ((x : ℝ) / (M : ℝ)) *
          Real.log (2 * (M : ℝ)) * Real.log (4 * (x : ℝ)) := by ring
  have hmReal : 0 < (M : ℝ) := by exact_mod_cast hM
  have hsM : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) :=
    Real.mul_self_sqrt hmReal.le
  have hmx : (M : ℝ) * ((x : ℝ) / (M : ℝ)) = (x : ℝ) := by
    field_simp
  have hprod : Real.sqrt (M : ℝ) *
      Real.sqrt ((x : ℝ) / (M : ℝ)) = Real.sqrt (x : ℝ) := by
    rw [← Real.sqrt_mul hmReal.le, hmx]
  have hsR : Real.sqrt ((x : ℝ) / (M : ℝ)) *
      Real.sqrt ((x : ℝ) / (M : ℝ)) = (x : ℝ) / (M : ℝ) :=
    Real.mul_self_sqrt hxm
  have hsX : Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) = (x : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hsqrtXM : Real.sqrt ((x : ℝ) * (M : ℝ)) =
      Real.sqrt (x : ℝ) * Real.sqrt (M : ℝ) :=
    Real.sqrt_mul (by positivity) _
  have hsqrtMne : Real.sqrt (M : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 hmReal
  have hdiv : (x : ℝ) / Real.sqrt (M : ℝ) =
      ((x : ℝ) / (M : ℝ)) * Real.sqrt (M : ℝ) := by
    field_simp
    nlinarith
  have hmul : (M : ℝ) * Real.sqrt ((x : ℝ) / (M : ℝ)) =
      Real.sqrt (x : ℝ) * Real.sqrt (M : ℝ) := by
    calc
      (M : ℝ) * Real.sqrt ((x : ℝ) / (M : ℝ)) =
          (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) *
            Real.sqrt ((x : ℝ) / (M : ℝ)) := by rw [hsM]
      _ = Real.sqrt (M : ℝ) *
          (Real.sqrt (M : ℝ) * Real.sqrt ((x : ℝ) / (M : ℝ))) := by ring
      _ = Real.sqrt (M : ℝ) * Real.sqrt (x : ℝ) := by rw [hprod]
      _ = Real.sqrt (x : ℝ) * Real.sqrt (M : ℝ) := mul_comm _ _
  have hscalar :
      (Real.sqrt (M : ℝ) + (Q : ℝ)) *
          (Real.sqrt ((x : ℝ) / (M : ℝ)) + (Q : ℝ)) *
          Real.sqrt (M : ℝ) * Real.sqrt ((x : ℝ) / (M : ℝ)) =
        (x : ℝ) +
          (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) +
          (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) +
          (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ) := by
    calc
      _ = (Real.sqrt (M : ℝ) * Real.sqrt ((x : ℝ) / (M : ℝ))) *
            (Real.sqrt (M : ℝ) * Real.sqrt ((x : ℝ) / (M : ℝ))) +
          (Q : ℝ) * (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) *
            Real.sqrt ((x : ℝ) / (M : ℝ)) +
          (Q : ℝ) * (Real.sqrt ((x : ℝ) / (M : ℝ)) *
            Real.sqrt ((x : ℝ) / (M : ℝ))) * Real.sqrt (M : ℝ) +
          (Q : ℝ) ^ 2 *
            (Real.sqrt (M : ℝ) * Real.sqrt ((x : ℝ) / (M : ℝ))) := by ring
      _ = (x : ℝ) + (Q : ℝ) * (M : ℝ) *
            Real.sqrt ((x : ℝ) / (M : ℝ)) +
          (Q : ℝ) * ((x : ℝ) / (M : ℝ)) * Real.sqrt (M : ℝ) +
          (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ) := by
        rw [hprod, hsX, hsM, hsR]
      _ = (x : ℝ) + (Q : ℝ) *
            (Real.sqrt (x : ℝ) * Real.sqrt (M : ℝ)) +
          (Q : ℝ) * ((x : ℝ) / Real.sqrt (M : ℝ)) +
          (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ) := by
        rw [mul_assoc (Q : ℝ) (M : ℝ), hmul,
          mul_assoc (Q : ℝ) ((x : ℝ) / (M : ℝ)), ← hdiv]
      _ = _ := by rw [hsqrtXM]; ring
  calc
    _ ≤ wn *
        ((x : ℝ) +
          (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) +
          (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) +
          (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)) *
        Real.log (2 * (M : ℝ)) * Real.log (4 * (x : ℝ)) := by
      rw [← hscalar]
      simpa only [mul_assoc] using hstage
    _ = _ := by rfl
end
end wa.wb
end

-- VaughanThirdTermLargeEquation
section
namespace wa.wb
open scoped BigOperators
noncomputable section
theorem wjU
    {U V : ℝ} {x Q : ℕ}
    (hx : 1 ≤ x) (hU : 1 ≤ U) (hV : 1 ≤ V) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : wc q,
          wbz U V x q chi.1) ≤
      ∑ alpha ∈ wT U V x,
        ∑ q ∈ Finset.Ioc 0 Q,
          (q : ℝ) / (q.totient : ℝ) *
            ∑ chi : wc q,
              wbd U V x q alpha chi.1 := by
  classical
  let scales := wT U V x
  let weight : ℕ → ℝ := fun q ↦ (q : ℝ) / (q.totient : ℝ)
  have hendpoint :
      (∑ q ∈ Finset.Ioc 0 Q,
        weight q * ∑ chi : wc q,
          wbz U V x q chi.1) ≤
        ∑ q ∈ Finset.Ioc 0 Q,
          weight q * ∑ chi : wc q,
            ∑ alpha ∈ scales,
              wbd U V x q alpha chi.1 := by
    apply Finset.sum_le_sum
    intro q _hq
    apply mul_le_mul_of_nonneg_left
    · apply Finset.sum_le_sum
      intro chi _hchi
      exact
        wkY
          hU hV hx chi.1
    · dsimp only [weight]
      positivity
  have hreorder :
      (∑ q ∈ Finset.Ioc 0 Q,
        weight q * ∑ chi : wc q,
          ∑ alpha ∈ scales,
            wbd U V x q alpha chi.1) =
        ∑ alpha ∈ scales,
          ∑ q ∈ Finset.Ioc 0 Q,
            weight q * ∑ chi : wc q,
              wbd U V x q alpha chi.1 := by
    have hperq (q : ℕ) :
        weight q * ∑ chi : wc q,
            ∑ alpha ∈ scales,
              wbd U V x q alpha chi.1 =
          ∑ alpha ∈ scales,
            weight q * ∑ chi : wc q,
              wbd U V x q alpha chi.1 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    calc
      _ = ∑ q ∈ Finset.Ioc 0 Q,
          ∑ alpha ∈ scales,
            weight q * ∑ chi : wc q,
              wbd U V x q alpha chi.1 := by
        apply Finset.sum_congr rfl
        intro q _hq
        exact hperq q
      _ = _ := Finset.sum_comm
  calc
    _ ≤ ∑ q ∈ Finset.Ioc 0 Q,
        weight q * ∑ chi : wc q,
          ∑ alpha ∈ scales,
            wbd U V x q alpha chi.1 := by
      simpa only [weight] using hendpoint
    _ = ∑ alpha ∈ scales,
        ∑ q ∈ Finset.Ioc 0 Q,
          weight q * ∑ chi : wc q,
            wbd U V x q alpha chi.1 := hreorder
    _ = _ := by rfl
theorem wjT
    {U V : ℝ} {x Q : ℕ}
    (hx : 1 ≤ x) (hU : 1 ≤ U) (hV : 1 ≤ V) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : wc q,
          wbz U V x q chi.1) ≤
      wn / Real.log 2 *
        ((x : ℝ) +
          (Q : ℝ) * Real.sqrt ((x : ℝ) * U * V) +
          Real.sqrt 2 * (Q : ℝ) * (x : ℝ) / Real.sqrt U +
          (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)) *
        (Real.log (2 * U * V)) ^ 2 * Real.log (4 * (x : ℝ)) := by
  classical
  let scales := wT U V x
  let A : ℝ := (x : ℝ) +
    (Q : ℝ) * Real.sqrt ((x : ℝ) * U * V) +
    Real.sqrt 2 * (Q : ℝ) * (x : ℝ) / Real.sqrt U +
    (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)
  let L : ℝ := Real.log (2 * U * V)
  let Xlog : ℝ := Real.log (4 * (x : ℝ))
  let C : ℝ := wn * A * L * Xlog
  have hxReal : 0 < (x : ℝ) := by exact_mod_cast hx
  have hxOne : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hUpos : 0 < U := zero_lt_one.trans_le hU
  have hVpos : 0 < V := zero_lt_one.trans_le hV
  have hLpos : 0 < L := by
    dsimp only [L]
    apply Real.log_pos
    nlinarith [mul_pos hUpos hVpos]
  have hXlogPos : 0 < Xlog := by
    dsimp only [Xlog]
    exact Real.log_pos (by nlinarith)
  have hAnonneg : 0 ≤ A := by
    dsimp only [A]
    positivity
  have hCnonneg : 0 ≤ C := by
    dsimp only [C]
    positivity [wbH]
  have hbridge :=
    wjU
      (U := U) (V := V) (x := x) (Q := Q) hx hU hV
  have hsum :
      (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : wc q,
            wbz U V x q chi.1) ≤
        ∑ _alpha ∈ scales, C := by
    apply hbridge.trans
    apply Finset.sum_le_sum
    intro alpha halpha
    let M : ℕ := 2 ^ alpha
    have hMpos : 0 < M := by positivity
    have hmReal : 0 < (M : ℝ) := by exact_mod_cast hMpos
    rcases Finset.mem_filter.mp halpha with
      ⟨_halphaRange, hMlower, hMupper, _hMx⟩
    change U / 2 < (M : ℝ) at hMlower
    change (M : ℝ) ≤ U * V at hMupper
    have hroot :
        Real.sqrt ((x : ℝ) * (M : ℝ)) ≤
          Real.sqrt ((x : ℝ) * U * V) := by
      apply Real.sqrt_le_sqrt
      calc
        (x : ℝ) * (M : ℝ) ≤ (x : ℝ) * (U * V) :=
          mul_le_mul_of_nonneg_left hMupper hxReal.le
        _ = (x : ℝ) * U * V := by ring
    have hUtwoM : U ≤ 2 * (M : ℝ) := by linarith
    have hsqrtUle : Real.sqrt U ≤ Real.sqrt 2 * Real.sqrt (M : ℝ) := by
      calc
        Real.sqrt U ≤ Real.sqrt (2 * (M : ℝ)) :=
          Real.sqrt_le_sqrt hUtwoM
        _ = Real.sqrt 2 * Real.sqrt (M : ℝ) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hsqrtUpos : 0 < Real.sqrt U := Real.sqrt_pos.2 hUpos
    have hsqrtMpos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.2 hmReal
    have hinv : 1 / Real.sqrt (M : ℝ) ≤
        Real.sqrt 2 / Real.sqrt U := by
      apply (div_le_div_iff₀ hsqrtMpos hsqrtUpos).2
      simpa only [one_mul] using hsqrtUle
    have hrootTerm :
        (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) ≤
          (Q : ℝ) * Real.sqrt ((x : ℝ) * U * V) :=
      mul_le_mul_of_nonneg_left hroot (Nat.cast_nonneg Q)
    have hinvTerm :
        (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) ≤
          Real.sqrt 2 * (Q : ℝ) * (x : ℝ) / Real.sqrt U := by
      calc
        (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) =
            ((Q : ℝ) * (x : ℝ)) *
              (1 / Real.sqrt (M : ℝ)) := by ring
        _ ≤ ((Q : ℝ) * (x : ℝ)) *
            (Real.sqrt 2 / Real.sqrt U) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = Real.sqrt 2 * (Q : ℝ) * (x : ℝ) / Real.sqrt U := by ring
    have hAblock :
        (x : ℝ) +
            (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) +
            (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) +
            (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ) ≤ A := by
      dsimp only [A]
      linarith
    have hlog : Real.log (2 * (M : ℝ)) ≤ L := by
      dsimp only [L]
      apply Real.log_le_log (by positivity)
      nlinarith
    have hAblockNonneg : 0 ≤
        (x : ℝ) +
          (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) +
          (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) +
          (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ) := by positivity
    have hlogMNonneg : 0 ≤ Real.log (2 * (M : ℝ)) :=
      Real.log_nonneg (by
        exact_mod_cast (show 1 ≤ 2 * M by omega))
    calc
      _ ≤ wn *
          ((x : ℝ) +
            (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) +
            (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) +
            (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)) *
          Real.log (2 * (M : ℝ)) * Xlog := by
        simpa only [scales, M, Xlog] using
          (wki
            (U := U) (V := V) (x := x) (Q := Q) (alpha := alpha)
            hx hU hV halpha)
      _ ≤ C := by
        dsimp only [C]
        calc
          _ ≤ wn * A * Real.log (2 * (M : ℝ)) * Xlog := by
            apply mul_le_mul_of_nonneg_right _ hXlogPos.le
            apply mul_le_mul_of_nonneg_right _ hlogMNonneg
            exact mul_le_mul_of_nonneg_left hAblock
              wbH.le
          _ ≤ wn * A * L * Xlog := by
            apply mul_le_mul_of_nonneg_right _ hXlogPos.le
            exact mul_le_mul_of_nonneg_left hlog
              (mul_nonneg wbH.le hAnonneg)
  have hcard := weS hU hV x
  change ((scales.card : ℕ) : ℝ) ≤ L / Real.log 2 at hcard
  calc
    _ ≤ ∑ _alpha ∈ scales, C := hsum
    _ = (scales.card : ℝ) * C := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (L / Real.log 2) * C :=
      mul_le_mul_of_nonneg_right hcard hCnonneg
    _ = wn / Real.log 2 * A * L ^ 2 * Xlog := by ring
    _ = _ := by rfl
end
end wa.wb
end

-- VaughanPrimitiveMeanAssembly
section
namespace wa.wb
open scoped BigOperators
noncomputable section
theorem wcZ
    (x Q : ℕ) :
    wbs x Q =
      ∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : wc q,
            wA x q chi := by
  simp only [wbs, Nat.floor_natCast]
  change (∑ q ∈ Finset.Icc 0 Q, wbY x q) =
    ∑ q ∈ Finset.Ioc 0 Q, wbY x q
  symm
  apply Finset.sum_subset
  · intro q hq
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le q, (Finset.mem_Ioc.mp hq).2⟩
  · intro q hqIcc hqNotIoc
    have hqZero : q = 0 := by
      rcases Finset.mem_Icc.mp hqIcc with ⟨_hqNonneg, hqQ⟩
      by_contra hqNe
      exact hqNotIoc (Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hqNe, hqQ⟩)
    subst q
    exact wim x
theorem wik
    (x Q : ℕ) :
    wbs x Q ≤
      Chebyshev.psi x * (Q : ℝ) ^ 2 := by
  rw [wcZ]
  have hpsi : 0 ≤ Chebyshev.psi x := Chebyshev.psi_nonneg x
  calc
    (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : wc q,
            wA x q chi) ≤
        ∑ q ∈ Finset.Ioc 0 Q, (q : ℝ) * Chebyshev.psi x := by
      apply Finset.sum_le_sum
      intro q hq
      have hqpos : 0 < q := (Finset.mem_Ioc.mp hq).1
      have hphi : 0 < (q.totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr hqpos
      have hmass :
          (∑ chi : wc q,
              wA x q chi) ≤
            (q.totient : ℝ) * Chebyshev.psi x := by
        calc
          (∑ chi : wc q,
              wA x q chi) ≤
              ∑ _chi : wc q, Chebyshev.psi x := by
            apply Finset.sum_le_sum
            intro chi _hchi
            exact wif x q chi
          _ = (Fintype.card (wc q) : ℝ) *
              Chebyshev.psi x := by simp
          _ ≤ (q.totient : ℝ) * Chebyshev.psi x := by
            apply mul_le_mul_of_nonneg_right _ hpsi
            exact_mod_cast wcc hqpos
      calc
        (q : ℝ) / (q.totient : ℝ) *
            (∑ chi : wc q,
              wA x q chi) ≤
            (q : ℝ) / (q.totient : ℝ) *
              ((q.totient : ℝ) * Chebyshev.psi x) := by
          exact mul_le_mul_of_nonneg_left hmass (by positivity)
        _ = (q : ℝ) * Chebyshev.psi x := by field_simp
    _ ≤ ∑ _q ∈ Finset.Ioc 0 Q,
        (Q : ℝ) * Chebyshev.psi x := by
      apply Finset.sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_right _ hpsi
      exact_mod_cast (Finset.mem_Ioc.mp hq).2
    _ = Chebyshev.psi x * (Q : ℝ) ^ 2 := by
      simp [Nat.card_Ioc]
      ring
theorem wjP
    (U V : ℝ) (x Q : ℕ) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : wc q,
          wcj U V x q chi.1) =
      (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : wc q,
            wbt U x q chi.1) +
      (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : wc q,
            wN V x q chi.1) +
      (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : wc q,
            wM U V x q chi.1) +
      (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : wc q,
            wbz U V x q chi.1) +
      (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : wc q,
            wby U V x q chi.1) := by
  simp_rw [wcj, Finset.sum_add_distrib, mul_add]
  repeat rw [Finset.sum_add_distrib]
theorem wil
    {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    {x Q : ℕ} (hx : 2 ≤ x) :
    wbs x Q ≤
      ∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : wc q,
            wcj U V x q chi.1 := by
  rw [wcZ]
  apply Finset.sum_le_sum
  intro q _hq
  apply mul_le_mul_of_nonneg_left
  · apply Finset.sum_le_sum
    intro chi _hchi
    exact wig
      hU hV hx chi
  · positivity
noncomputable def wbF
    (A U V : ℝ) (x Q : ℕ) : ℝ :=
  A * U * (Q : ℝ) ^ 2 +
    ((x : ℝ) + (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * V) *
      (Real.log ((x : ℝ) * V)) ^ 2 +
    ((x : ℝ) + (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * U) *
      (Real.log ((x : ℝ) * U)) ^ 2 +
    wn / Real.log 2 *
      ((x : ℝ) + (Q : ℝ) * Real.sqrt ((x : ℝ) * U * V) +
        Real.sqrt 2 * (Q : ℝ) * (x : ℝ) / Real.sqrt U +
        (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)) *
      (Real.log (2 * U * V)) ^ 2 * Real.log (4 * (x : ℝ)) +
    wX A / Real.log 2 *
      ((x : ℝ) + (Q : ℝ) * (x : ℝ) / Real.sqrt V +
        Real.sqrt 2 * (Q : ℝ) * (x : ℝ) / Real.sqrt U +
        (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)) *
      (wF V x * Real.sqrt (wF V x)) *
      Real.log (Real.exp 3 * V) * Real.log (4 * (x : ℝ))
theorem wdT
    {A U V : ℝ}
    (hA : 0 ≤ A)
    (hpsi : ∀ z : ℝ, 0 ≤ z → Chebyshev.psi z ≤ A * z)
    {x Q : ℕ} (hx : 4 ≤ x) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hQ : 2 ≤ Q) (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    wbs x Q ≤
      wbF A U V x Q := by
  have hpsiU : Chebyshev.psi U ≤ A * U :=
    hpsi U (zero_le_one.trans hU)
  have hOne :=
    wjS
      hpsiU x Q
  have hTwo :=
    (wjX
      (V := V) (x := x) (Q := Q) hx hV hQ hQsqrt).le
  have hThreeSmall :=
    (wjV
      (U := U) (V := V) (x := x) (Q := Q) hx hU hQ hQsqrt).le
  have hThreeLarge :=
    wjT
      (U := U) (V := V) (x := x) (Q := Q) (by omega) hU hV
  have hFour :=
    wjQ
      (A := A) (U := U) (V := V) (x := x) (Q := Q)
      hA hpsi (by omega) hU hV
  calc
    wbs x Q ≤
        ∑ q ∈ Finset.Ioc 0 Q,
          (q : ℝ) / (q.totient : ℝ) *
            ∑ chi : wc q,
              wcj U V x q chi.1 :=
      wil
        hU hV (by omega)
    _ =
        (∑ q ∈ Finset.Ioc 0 Q,
          (q : ℝ) / (q.totient : ℝ) *
            ∑ chi : wc q,
              wbt U x q chi.1) +
        (∑ q ∈ Finset.Ioc 0 Q,
          (q : ℝ) / (q.totient : ℝ) *
            ∑ chi : wc q,
              wN V x q chi.1) +
        (∑ q ∈ Finset.Ioc 0 Q,
          (q : ℝ) / (q.totient : ℝ) *
            ∑ chi : wc q,
              wM U V x q chi.1) +
        (∑ q ∈ Finset.Ioc 0 Q,
          (q : ℝ) / (q.totient : ℝ) *
            ∑ chi : wc q,
              wbz U V x q chi.1) +
        (∑ q ∈ Finset.Ioc 0 Q,
          (q : ℝ) / (q.totient : ℝ) *
            ∑ chi : wc q,
              wby U V x q chi.1) :=
      wjP U V x Q
    _ ≤ wbF A U V x Q := by
      unfold wbF
      linarith
end
end wa.wb
end

-- VaughanPrimitiveMeanFactorization
section
namespace wa.wb
noncomputable section
noncomputable def wB (A : ℝ) : ℝ :=
  max A (max (wn / Real.log 2)
    (wX A / Real.log 2))
noncomputable def wbM : ℝ :=
  2 * (7 / 6 : ℝ) * Real.sqrt (7 / 6 : ℝ) *
    (1 / 3 + 3 / (2 * Real.log 2))
noncomputable def wbf : ℝ :=
  2 * (4 / 3 : ℝ) * Real.sqrt (4 / 3 : ℝ) *
    (1 / 3 + 3 / (2 * Real.log 2))
noncomputable def wI (A : ℝ) : ℝ :=
  wB A *
    wbf
noncomputable def wbn
    (U V : ℝ) (x : ℕ) (q : ℝ) : ℝ :=
  U * q ^ 2 +
    ((x : ℝ) + q ^ 2 * Real.sqrt q * V) +
    ((x : ℝ) + q ^ 2 * Real.sqrt q * U) +
    ((x : ℝ) + q * Real.sqrt ((x : ℝ) * U * V) +
      Real.sqrt 2 * q * (x : ℝ) / Real.sqrt U +
      q ^ 2 * Real.sqrt (x : ℝ)) +
    ((x : ℝ) + q * (x : ℝ) / Real.sqrt V +
      Real.sqrt 2 * q * (x : ℝ) / Real.sqrt U +
      q ^ 2 * Real.sqrt (x : ℝ))
noncomputable def wY
    (U V : ℝ) (x : ℕ) : ℝ :=
  max ((Real.log ((x : ℝ) * V)) ^ 2)
    (max ((Real.log ((x : ℝ) * U)) ^ 2)
      (max ((Real.log (2 * U * V)) ^ 2 * Real.log (4 * (x : ℝ)))
        (wF V x *
          Real.sqrt (wF V x) *
          Real.log (Real.exp 3 * V) * Real.log (4 * (x : ℝ)))))
theorem wct (A : ℝ) :
    0 ≤ wB A := by
  have hc3 : 0 ≤ wn / Real.log 2 := by
    positivity [wbH]
  exact hc3.trans ((le_max_left _ _).trans (le_max_right _ _))
theorem weF
    (A : ℝ) :
    wn / Real.log 2 ≤
      wB A :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem wky
    (A : ℝ) :
    wX A / Real.log 2 ≤
      wB A :=
  (le_max_right _ _).trans (le_max_right _ _)
theorem whB
    {A : ℝ} (hA : 1 ≤ A) :
    1 ≤ wB A :=
  hA.trans (by
    unfold wB
    exact le_max_left _ _)
theorem wkH :
    0 < wbf := by
  unfold wbf
  positivity
theorem wem (A : ℝ) :
    0 ≤ wI A := by
  unfold wI
  exact mul_nonneg (wct A)
    wkH.le
theorem wdb (U V : ℝ) (x : ℕ) :
    0 ≤ wY U V x := by
  exact (sq_nonneg _).trans (le_max_left _ _)
theorem wkL (U V : ℝ) (x : ℕ) :
    Real.log ((x : ℝ) * U) ^ 2 ≤ wY U V x :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem wkM (U V : ℝ) (x : ℕ) :
    Real.log (2 * U * V) ^ 2 * Real.log (4 * (x : ℝ)) ≤
      wY U V x :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
theorem wkI (U V : ℝ) (x : ℕ) :
    wF V x * Real.sqrt (wF V x) *
        Real.log (Real.exp 3 * V) * Real.log (4 * (x : ℝ)) ≤
      wY U V x :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
theorem whE
    {U V : ℝ} {x : ℕ} (hx : 4 ≤ x) (hV : 1 ≤ V) :
    1 ≤ wY U V x := by
  have hx0 : 0 ≤ (x : ℝ) := by positivity
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hxV : (x : ℝ) ≤ (x : ℝ) * V := by
    calc
      (x : ℝ) = (x : ℝ) * 1 := by ring
      _ ≤ (x : ℝ) * V := mul_le_mul_of_nonneg_left hV hx0
  have hlog : 1 ≤ Real.log ((x : ℝ) * V) :=
    (wcD hx).trans (Real.log_le_log hxpos hxV)
  have hsq : 1 ≤ Real.log ((x : ℝ) * V) ^ 2 := by nlinarith
  exact hsq.trans (le_max_left _ _)
theorem weo
    {A U V : ℝ} {x Q : ℕ}
    (hA : 1 ≤ A) (hx : 4 ≤ x) (hU : 1 ≤ U) (hV : 1 ≤ V) :
    wbF A U V x Q ≤
      wB A *
        wbn U V x (Q : ℝ) *
          wY U V x := by
  let q : ℝ := Q
  let B1 : ℝ := U * q ^ 2
  let B2 : ℝ := (x : ℝ) + q ^ 2 * Real.sqrt q * V
  let B3 : ℝ := (x : ℝ) + q ^ 2 * Real.sqrt q * U
  let B4 : ℝ :=
    (x : ℝ) + q * Real.sqrt ((x : ℝ) * U * V) +
      Real.sqrt 2 * q * (x : ℝ) / Real.sqrt U +
      q ^ 2 * Real.sqrt (x : ℝ)
  let B5 : ℝ :=
    (x : ℝ) + q * (x : ℝ) / Real.sqrt V +
      Real.sqrt 2 * q * (x : ℝ) / Real.sqrt U +
      q ^ 2 * Real.sqrt (x : ℝ)
  let L1 : ℝ := Real.log ((x : ℝ) * V) ^ 2
  let L2 : ℝ := Real.log ((x : ℝ) * U) ^ 2
  let L3 : ℝ := Real.log (2 * U * V) ^ 2 * Real.log (4 * (x : ℝ))
  let L4 : ℝ :=
    wF V x * Real.sqrt (wF V x) *
      Real.log (Real.exp 3 * V) * Real.log (4 * (x : ℝ))
  let C : ℝ := wB A
  let L : ℝ := wY U V x
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hV0 : 0 ≤ V := zero_le_one.trans hV
  have hC0 : 0 ≤ C := wct A
  have hCone : 1 ≤ C := whB hA
  have hL0 : 0 ≤ L := wdb U V x
  have hLone : 1 ≤ L := whE hx hV
  have hlogFourX : 0 ≤ Real.log (4 * (x : ℝ)) := by
    apply Real.log_nonneg
    have hxReal : (4 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    nlinarith
  have hlogExpV : 0 ≤ Real.log (Real.exp 3 * V) := by
    apply Real.log_nonneg
    have hexp : 1 ≤ Real.exp (3 : ℝ) := (Real.one_le_exp_iff).2 (by norm_num)
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ Real.exp 3 * V :=
        mul_le_mul hexp hV (by norm_num) (Real.exp_pos 3).le
  have hB1 : 0 ≤ B1 := by dsimp only [B1]; positivity
  have hB2 : 0 ≤ B2 := by dsimp only [B2]; positivity
  have hB3 : 0 ≤ B3 := by dsimp only [B3]; positivity
  have hB4 : 0 ≤ B4 := by dsimp only [B4]; positivity
  have hB5 : 0 ≤ B5 := by dsimp only [B5]; positivity
  have hL1 : 0 ≤ L1 := by dsimp only [L1]; positivity
  have hL2 : 0 ≤ L2 := by dsimp only [L2]; positivity
  have hL3 : 0 ≤ L3 := by dsimp only [L3]; positivity
  have hL4 : 0 ≤ L4 := by
    dsimp only [L4]
    exact mul_nonneg
      (mul_nonneg
          (mul_nonneg (by
            unfold wF
            exact le_max_left _ _)
          (Real.sqrt_nonneg _)) hlogExpV) hlogFourX
  have hL1L : L1 ≤ L := by
    exact le_max_left _ _
  have hL2L : L2 ≤ L := by
    exact wkL U V x
  have hL3L : L3 ≤ L := by
    exact wkM U V x
  have hL4L : L4 ≤ L := by
    exact wkI U V x
  have hterm1 : A * B1 ≤ C * B1 * L := by
    calc
      A * B1 ≤ C * B1 :=
        mul_le_mul_of_nonneg_right
          (by
            dsimp only [C]
            unfold wB
            exact le_max_left _ _) hB1
      _ = C * B1 * 1 := by ring
      _ ≤ C * B1 * L :=
        mul_le_mul_of_nonneg_left hLone (mul_nonneg hC0 hB1)
  have hterm2 : B2 * L1 ≤ C * B2 * L := by
    calc
      B2 * L1 ≤ B2 * L := mul_le_mul_of_nonneg_left hL1L hB2
      _ = 1 * (B2 * L) := by ring
      _ ≤ C * (B2 * L) :=
        mul_le_mul_of_nonneg_right hCone (mul_nonneg hB2 hL0)
      _ = C * B2 * L := by ring
  have hterm3 : B3 * L2 ≤ C * B3 * L := by
    calc
      B3 * L2 ≤ B3 * L := mul_le_mul_of_nonneg_left hL2L hB3
      _ = 1 * (B3 * L) := by ring
      _ ≤ C * (B3 * L) :=
        mul_le_mul_of_nonneg_right hCone (mul_nonneg hB3 hL0)
      _ = C * B3 * L := by ring
  have hterm4 :
      wn / Real.log 2 * B4 * L3 ≤ C * B4 * L := by
    calc
      wn / Real.log 2 * B4 * L3 =
          (wn / Real.log 2) * (B4 * L3) := by ring
      _ ≤ C * (B4 * L3) := mul_le_mul_of_nonneg_right
        (weF A)
        (mul_nonneg hB4 hL3)
      _ = C * B4 * L3 := by ring
      _ ≤ C * B4 * L :=
        mul_le_mul_of_nonneg_left hL3L (mul_nonneg hC0 hB4)
  have hterm5 :
      wX A / Real.log 2 * B5 * L4 ≤
        C * B5 * L := by
    calc
      wX A / Real.log 2 * B5 * L4 =
          (wX A / Real.log 2) * (B5 * L4) := by ring
      _ ≤ C * (B5 * L4) := mul_le_mul_of_nonneg_right
        (wky A)
        (mul_nonneg hB5 hL4)
      _ = C * B5 * L4 := by ring
      _ ≤ C * B5 * L :=
        mul_le_mul_of_nonneg_left hL4L (mul_nonneg hC0 hB5)
  have hmajorant :
      wbF A U V x Q =
        A * B1 + B2 * L1 + B3 * L2 +
          wn / Real.log 2 * B4 * L3 +
          wX A / Real.log 2 * B5 * L4 := by
    unfold wbF
    dsimp only [q, B1, B2, B3, B4, B5, L1, L2, L3, L4]
    ring
  have hscale :
      wbn U V x (Q : ℝ) =
        B1 + B2 + B3 + B4 + B5 := by
    unfold wbn
    dsimp only [q, B1, B2, B3, B4, B5]
  rw [hmajorant, hscale]
  change _ ≤ C * (B1 + B2 + B3 + B4 + B5) * L
  calc
    _ ≤ C * B1 * L + C * B2 * L + C * B3 * L +
        C * B4 * L + C * B5 * L := by linarith
    _ = C * (B1 + B2 + B3 + B4 + B5) * L := by ring
end
end wa.wb
end

-- VaughanPrimitiveMeanAlgebra
section
namespace wa.wb
noncomputable section
private theorem wiD (x : ℕ) :
    Real.sqrt (wd x) = we x := by
  rw [← wcu x]
  exact Real.sqrt_sq (wdd x)
private theorem wiy (x : ℕ) :
    Real.sqrt ((x : ℝ) * wd x * wd x) =
      Real.sqrt (x : ℝ) * wd x := by
  calc
    Real.sqrt ((x : ℝ) * wd x * wd x) =
        Real.sqrt ((we x ^ 5) ^ 2) := by
      congr 1
      rw [← wck x, ← wcu x]
      ring
    _ = we x ^ 5 :=
      Real.sqrt_sq (by positivity [wdd x])
    _ = Real.sqrt (x : ℝ) * wd x :=
      wde x
private theorem wgD {x : ℕ} (hx : 1 ≤ x) :
    (x : ℝ) / we x =
      Real.sqrt (x : ℝ) * wd x := by
  have hs : 0 < we x := wkQ hx
  calc
    (x : ℝ) / we x =
        we x ^ 6 / we x := by
      rw [wck]
    _ = we x ^ 5 := by
      field_simp [ne_of_gt hs]
    _ = Real.sqrt (x : ℝ) * wd x :=
      wde x
private theorem wiw
    {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) :
    Real.sqrt (a * u * u) = Real.sqrt a * u := by
  calc
    Real.sqrt (a * u * u) = Real.sqrt ((Real.sqrt a * u) ^ 2) := by
      congr 1
      rw [mul_pow, Real.sq_sqrt ha]
      ring
    _ = Real.sqrt a * u := Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg a) hu)
theorem wkF
    {x : ℕ} {q : ℝ} (hx : 4 ≤ x)
    (hq0 : 0 ≤ q) (hq : q ≤ wd x) :
    wbn
        (wd x) (wd x) x q ≤
      4 * (x : ℝ) + 2 * Real.sqrt (x : ℝ) * q ^ 2 +
        3 * (q * Real.sqrt q) * wd x ^ 2 +
        (2 + 2 * Real.sqrt 2) * q *
          (Real.sqrt (x : ℝ) * wd x) := by
  have hx1 : 1 ≤ x := by omega
  have hc0 : 0 ≤ wd x := wbZ x
  have hc1 : 1 ≤ wd x := wbI hx1
  have hsqrtq0 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hsqrtq_le_c : Real.sqrt q ≤ wd x := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · exact hc0
    · have hc_le_sq : wd x ≤ wd x ^ 2 := by
        nlinarith
      exact hq.trans hc_le_sq
  have hq_le_sqrtq_mul_c :
      q ≤ Real.sqrt q * wd x := by
    calc
      q = Real.sqrt q * Real.sqrt q := by
        nlinarith [Real.sq_sqrt hq0]
      _ ≤ Real.sqrt q * wd x :=
        mul_le_mul_of_nonneg_left hsqrtq_le_c hsqrtq0
  have hfirst :
      wd x * q ^ 2 ≤
        (q * Real.sqrt q) * wd x ^ 2 := by
    calc
      wd x * q ^ 2 =
          (q * wd x) * q := by ring
      _ ≤ (q * wd x) *
          (Real.sqrt q * wd x) :=
        mul_le_mul_of_nonneg_left hq_le_sqrtq_mul_c
          (mul_nonneg hq0 hc0)
      _ = (q * Real.sqrt q) * wd x ^ 2 := by ring
  have hsecond :
      q ^ 2 * Real.sqrt q * wd x ≤
        (q * Real.sqrt q) * wd x ^ 2 := by
    calc
      q ^ 2 * Real.sqrt q * wd x =
          (q * Real.sqrt q * wd x) * q := by ring
      _ ≤ (q * Real.sqrt q * wd x) *
          wd x :=
        mul_le_mul_of_nonneg_left hq
          (mul_nonneg (mul_nonneg hq0 hsqrtq0) hc0)
      _ = (q * Real.sqrt q) * wd x ^ 2 := by ring
  have hcollect :
      wbn
          (wd x) (wd x) x q =
        4 * (x : ℝ) + 2 * Real.sqrt (x : ℝ) * q ^ 2 +
          wd x * q ^ 2 +
          2 * (q ^ 2 * Real.sqrt q * wd x) +
          (2 + 2 * Real.sqrt 2) * q *
            (Real.sqrt (x : ℝ) * wd x) := by
    unfold wbn
    rw [wiy x, wiD x]
    simp only [mul_div_assoc]
    rw [wgD hx1]
    ring
  rw [hcollect]
  nlinarith
theorem wkD
    {x : ℕ} {q : ℝ} (hx : 4 ≤ x)
    (hq : wd x ≤ q)
    (hqsqrt : q ≤ Real.sqrt (x : ℝ)) :
    wbn
        (wd x ^ 2 / q)
        (wd x ^ 2 / q) x q ≤
      4 * (x : ℝ) + 2 * Real.sqrt (x : ℝ) * q ^ 2 +
        (3 + 2 * Real.sqrt 2) * (q * Real.sqrt q) *
          wd x ^ 2 +
        2 * q * (Real.sqrt (x : ℝ) * wd x) := by
  have hx1 : 1 ≤ x := by omega
  have hc0 : 0 ≤ wd x := wbZ x
  have hcpos : 0 < wd x := wbw hx1
  have hqpos : 0 < q := hcpos.trans_le hq
  have hq0 : 0 ≤ q := hqpos.le
  have hsqrtqpos : 0 < Real.sqrt q := Real.sqrt_pos.2 hqpos
  have hU0 : 0 ≤ wd x ^ 2 / q := by positivity
  have hsqrtU :
      Real.sqrt (wd x ^ 2 / q) =
        wd x / Real.sqrt q := by
    rw [Real.sqrt_div (sq_nonneg (wd x)) q,
      Real.sqrt_sq hc0]
  have hUqSq :
      (wd x ^ 2 / q) * q ^ 2 =
        wd x ^ 2 * q := by
    field_simp [ne_of_gt hqpos]
  have hqSqSqrtU :
      q ^ 2 * Real.sqrt q * (wd x ^ 2 / q) =
        (q * Real.sqrt q) * wd x ^ 2 := by
    field_simp [ne_of_gt hqpos]
  have hmixed :
      q * Real.sqrt ((x : ℝ) *
          (wd x ^ 2 / q) *
          (wd x ^ 2 / q)) =
        Real.sqrt (x : ℝ) * wd x ^ 2 := by
    rw [wiw (Nat.cast_nonneg x) hU0]
    field_simp [ne_of_gt hqpos]
  have hplainDiv :
      q * (x : ℝ) /
          Real.sqrt (wd x ^ 2 / q) =
        (q * Real.sqrt q) * wd x ^ 2 := by
    rw [hsqrtU, ← wcH x]
    field_simp [ne_of_gt hcpos, ne_of_gt hsqrtqpos]
  have hsqrtTwoDiv :
      Real.sqrt 2 * q * (x : ℝ) /
          Real.sqrt (wd x ^ 2 / q) =
        Real.sqrt 2 * (q * Real.sqrt q) * wd x ^ 2 := by
    rw [hsqrtU, ← wcH x]
    field_simp [ne_of_gt hcpos, ne_of_gt hsqrtqpos]
  have hcollect :
      wbn
          (wd x ^ 2 / q)
          (wd x ^ 2 / q) x q =
        4 * (x : ℝ) + 2 * Real.sqrt (x : ℝ) * q ^ 2 +
          (3 + 2 * Real.sqrt 2) * (q * Real.sqrt q) *
            wd x ^ 2 +
          q * wd x ^ 2 +
          Real.sqrt (x : ℝ) * wd x ^ 2 := by
    unfold wbn
    rw [hUqSq, hqSqSqrtU, hmixed, hsqrtTwoDiv, hplainDiv]
    ring
  have hc_le_sqrt :
      wd x ≤ Real.sqrt (x : ℝ) :=
    hq.trans hqsqrt
  have hcSq_le :
      wd x ^ 2 ≤
        Real.sqrt (x : ℝ) * wd x := by
    simpa [pow_two] using mul_le_mul_of_nonneg_right hc_le_sqrt hc0
  have hlinearOne :
      q * wd x ^ 2 ≤
        q * (Real.sqrt (x : ℝ) * wd x) :=
    mul_le_mul_of_nonneg_left hcSq_le hq0
  have hlinearTwo :
      Real.sqrt (x : ℝ) * wd x ^ 2 ≤
        q * (Real.sqrt (x : ℝ) * wd x) := by
    calc
      Real.sqrt (x : ℝ) * wd x ^ 2 =
          (Real.sqrt (x : ℝ) * wd x) *
            wd x := by ring
      _ ≤ (Real.sqrt (x : ℝ) * wd x) * q :=
        mul_le_mul_of_nonneg_left hq
          (mul_nonneg (Real.sqrt_nonneg _) hc0)
      _ = q * (Real.sqrt (x : ℝ) * wd x) := by ring
  rw [hcollect]
  nlinarith
private theorem wkr :
    (2 : ℝ) + 2 * Real.sqrt 2 ≤ 5 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_nonneg (2 : ℝ)]
private theorem wkm :
    (3 : ℝ) + 2 * Real.sqrt 2 ≤ 6 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_nonneg (2 : ℝ)]
theorem wkG
    {x : ℕ} {q : ℝ} (hx : 4 ≤ x)
    (hq0 : 0 ≤ q) (hq : q ≤ wd x) :
    wbn
        (wd x) (wd x) x q ≤
      wy x q := by
  have hbase := wkF hx hq0 hq
  have hthree : 0 ≤ (q * Real.sqrt q) * wd x ^ 2 := by
    positivity
  have hlinear :
      0 ≤ q * (Real.sqrt (x : ℝ) * wd x) := by
    exact mul_nonneg hq0
      (mul_nonneg (Real.sqrt_nonneg _) (wbZ x))
  have hthreeCoeff :
      3 * ((q * Real.sqrt q) * wd x ^ 2) ≤
        6 * ((q * Real.sqrt q) * wd x ^ 2) := by
    nlinarith
  have hlinearCoeff :
      (2 + 2 * Real.sqrt 2) *
          (q * (Real.sqrt (x : ℝ) * wd x)) ≤
        5 * (q * (Real.sqrt (x : ℝ) * wd x)) :=
    mul_le_mul_of_nonneg_right wkr hlinear
  unfold wy
  nlinarith
theorem wkE
    {x : ℕ} {q : ℝ} (hx : 4 ≤ x)
    (hq : wd x ≤ q)
    (hqsqrt : q ≤ Real.sqrt (x : ℝ)) :
    wbn
        (wd x ^ 2 / q)
        (wd x ^ 2 / q) x q ≤
      wy x q := by
  have hbase := wkD hx hq hqsqrt
  have hq0 : 0 ≤ q :=
    (wbZ x).trans hq
  have hthree : 0 ≤ (q * Real.sqrt q) * wd x ^ 2 := by
    positivity
  have hlinear :
      0 ≤ q * (Real.sqrt (x : ℝ) * wd x) := by
    exact mul_nonneg hq0
      (mul_nonneg (Real.sqrt_nonneg _) (wbZ x))
  have hthreeCoeff :
      (3 + 2 * Real.sqrt 2) *
          ((q * Real.sqrt q) * wd x ^ 2) ≤
        6 * ((q * Real.sqrt q) * wd x ^ 2) :=
    mul_le_mul_of_nonneg_right wkm hthree
  have hlinearCoeff :
      2 * (q * (Real.sqrt (x : ℝ) * wd x)) ≤
        5 * (q * (Real.sqrt (x : ℝ) * wd x)) := by
    nlinarith
  unfold wy
  nlinarith
end
end wa.wb
end

-- VaughanPrimitiveMeanLogOptimization
section
namespace wa.wb
noncomputable section
private theorem wfX
    {x : ℕ} (hx : 4 ≤ x) :
    Real.log 2 ≤ (1 / 2 : ℝ) * Real.log (x : ℝ) := by
  have hlogFour : Real.log 4 ≤ Real.log (x : ℝ) := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast hx
  rw [Real.log_four_eq] at hlogFour
  linarith
private theorem wcR
    {x : ℕ} (hx : 1 ≤ x) :
    Real.log ((x : ℝ) * wd x) =
      (4 / 3 : ℝ) * Real.log (x : ℝ) := by
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hx)
  have hcpos := wbw hx
  have hlogCube : Real.log (wd x) =
      (1 / 3 : ℝ) * Real.log (x : ℝ) := by
    unfold wd
    exact Real.log_rpow hxpos _
  rw [Real.log_mul hxpos.ne' hcpos.ne', hlogCube]
  ring
private theorem wfY
    {x : ℕ} (hx : 1 ≤ x) :
    Real.log (2 * wd x * wd x) =
      Real.log 2 + (2 / 3 : ℝ) * Real.log (x : ℝ) := by
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hx)
  have hcpos := wbw hx
  have hlogCube : Real.log (wd x) =
      (1 / 3 : ℝ) * Real.log (x : ℝ) := by
    unfold wd
    exact Real.log_rpow hxpos _
  rw [Real.log_mul (mul_ne_zero (by norm_num) hcpos.ne') hcpos.ne',
    Real.log_mul (by norm_num) hcpos.ne', hlogCube]
  ring
private theorem wcS
    {x : ℕ} (hx : 4 ≤ x) :
    Real.log (2 * wd x * wd x) ≤
      (7 / 6 : ℝ) * Real.log (x : ℝ) := by
  rw [wfY (by omega : 1 ≤ x)]
  linarith [wfX hx]
private theorem wfT
    {x : ℕ} (hx : 1 ≤ x) :
    Real.log (Real.exp 3 * wd x) =
      3 + (1 / 3 : ℝ) * Real.log (x : ℝ) := by
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hx)
  have hcpos := wbw hx
  have hlogCube : Real.log (wd x) =
      (1 / 3 : ℝ) * Real.log (x : ℝ) := by
    unfold wd
    exact Real.log_rpow hxpos _
  rw [Real.log_mul (Real.exp_ne_zero 3) hcpos.ne', Real.log_exp,
    hlogCube]
private theorem wdx
    {x : ℕ} (hx : 4 ≤ x) :
    Real.log (Real.exp 3 * wd x) ≤
      (1 / 3 + 3 / (2 * Real.log 2)) * Real.log (x : ℝ) := by
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hratio :
      1 ≤ Real.log (x : ℝ) / (2 * Real.log 2) := by
    rw [le_div_iff₀ (by positivity)]
    have hlogFour : Real.log 4 ≤ Real.log (x : ℝ) := by
      apply Real.log_le_log (by norm_num)
      exact_mod_cast hx
    rw [Real.log_four_eq] at hlogFour
    simpa only [one_mul] using hlogFour
  rw [wfT (by omega : 1 ≤ x)]
  have hthree : (3 : ℝ) ≤
      3 * (Real.log (x : ℝ) / (2 * Real.log 2)) := by
    nlinarith
  calc
    3 + (1 / 3 : ℝ) * Real.log (x : ℝ) ≤
        3 * (Real.log (x : ℝ) / (2 * Real.log 2)) +
          (1 / 3 : ℝ) * Real.log (x : ℝ) := by
      nlinarith [hthree]
    _ = (1 / 3 + 3 / (2 * Real.log 2)) * Real.log (x : ℝ) := by
      field_simp; ring
private theorem wdy
    {x : ℕ} (hx : 4 ≤ x) :
    Real.log (4 * (x : ℝ)) ≤ 2 * Real.log (x : ℝ) := by
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  rw [Real.log_mul (by norm_num) hxpos.ne']
  have hlogFour : Real.log 4 ≤ Real.log (x : ℝ) := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast hx
  linarith
private theorem wfy :
    (11 / 6 : ℝ) ≤ 1 / 3 + 3 / (2 * Real.log 2) := by
  have hlogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogTwoLe : Real.log 2 ≤ 1 :=
    (le_of_lt Real.log_two_lt_d9).trans (by norm_num)
  have hfrac : (3 / 2 : ℝ) ≤ 3 / (2 * Real.log 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith
private theorem wcz :
    (11 / 3 : ℝ) ≤ wbM := by
  unfold wbM
  calc
    (11 / 3 : ℝ) = 2 * 1 * 1 * (11 / 6 : ℝ) := by ring
    _ ≤ 2 * (7 / 6 : ℝ) * Real.sqrt (7 / 6 : ℝ) *
        (1 / 3 + 3 / (2 * Real.log 2)) := by
      gcongr
      · norm_num
      · exact Real.one_le_sqrt.mpr (by norm_num)
      · exact wfy
private theorem wcG
    {ell z b C : ℝ} (hell : 1 ≤ ell) (hz0 : 0 ≤ z) (hb0 : 0 ≤ b)
    (hz : z ≤ b * ell) (hcoef : b ^ 2 ≤ C) :
    z ^ 2 ≤ C * (ell ^ 3 * Real.sqrt ell) := by
  have hsqrt : 1 ≤ Real.sqrt ell := Real.one_le_sqrt.mpr hell
  have htail : ell ^ 2 ≤ ell ^ 3 * Real.sqrt ell := by
    calc
      ell ^ 2 = ell ^ 2 * 1 := by ring
      _ ≤ ell ^ 2 * (ell * Real.sqrt ell) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg ell)
        nlinarith
      _ = ell ^ 3 * Real.sqrt ell := by ring
  calc
    z ^ 2 ≤ (b * ell) ^ 2 :=
      (sq_le_sq₀ hz0 (mul_nonneg hb0 (zero_le_one.trans hell))).2 hz
    _ = b ^ 2 * ell ^ 2 := by ring
    _ ≤ C * ell ^ 2 :=
      mul_le_mul_of_nonneg_right hcoef (sq_nonneg ell)
    _ ≤ C * (ell ^ 3 * Real.sqrt ell) :=
      mul_le_mul_of_nonneg_left htail ((sq_nonneg b).trans hcoef)
private theorem wdY
    {ell z b f C : ℝ} (hell : 1 ≤ ell) (hz0 : 0 ≤ z) (hb0 : 0 ≤ b)
    (hz : z ≤ b * ell) (hf0 : 0 ≤ f) (hf : f ≤ 2 * ell)
    (hcoef : 2 * b ^ 2 ≤ C) :
    z ^ 2 * f ≤ C * (ell ^ 3 * Real.sqrt ell) := by
  have hsqrt : 1 ≤ Real.sqrt ell := Real.one_le_sqrt.mpr hell
  have hzsq : z ^ 2 ≤ (b * ell) ^ 2 :=
    (sq_le_sq₀ hz0 (mul_nonneg hb0 (zero_le_one.trans hell))).2 hz
  calc
    z ^ 2 * f ≤ (b * ell) ^ 2 * (2 * ell) :=
      mul_le_mul hzsq hf hf0 (sq_nonneg _)
    _ = (2 * b ^ 2) * ell ^ 3 := by ring
    _ ≤ C * ell ^ 3 := by
      apply mul_le_mul_of_nonneg_right hcoef
      positivity
    _ ≤ C * (ell ^ 3 * Real.sqrt ell) := by
      apply mul_le_mul_of_nonneg_left _ ((mul_nonneg (by norm_num) (sq_nonneg b)).trans hcoef)
      calc
        ell ^ 3 = ell ^ 3 * 1 := by ring
        _ ≤ ell ^ 3 * Real.sqrt ell :=
          mul_le_mul_of_nonneg_left hsqrt (by positivity)
private theorem wds
    {ell scale b e D f : ℝ} (hell : 1 ≤ ell)
    (_hscale0 : 0 ≤ scale) (hscale : scale ≤ b * ell)
    (hb0 : 0 ≤ b) (he0 : 0 ≤ e) (he : e ≤ D * ell)
    (hD0 : 0 ≤ D) (hf0 : 0 ≤ f) (hf : f ≤ 2 * ell) :
    scale * Real.sqrt scale * e * f ≤
      (2 * b * Real.sqrt b * D) * (ell ^ 3 * Real.sqrt ell) := by
  have hell0 : 0 ≤ ell := zero_le_one.trans hell
  have hsqrt : Real.sqrt scale ≤ Real.sqrt (b * ell) :=
    Real.sqrt_le_sqrt hscale
  calc
    scale * Real.sqrt scale * e * f ≤
        (b * ell) * Real.sqrt (b * ell) * (D * ell) * (2 * ell) := by
      gcongr
    _ = (2 * b * Real.sqrt b * D) * (ell ^ 3 * Real.sqrt ell) := by
      rw [Real.sqrt_mul hb0]
      ring
private theorem wfB
    {x : ℕ} (hx : 4 ≤ x) :
    wF (wd x) x ≤
      (7 / 6 : ℝ) * Real.log (x : ℝ) := by
  have hcpos := wbw (by omega : 1 ≤ x)
  have harg :
      2 * (x : ℝ) / wd x =
        2 * wd x * wd x := by
    rw [← wcH x]
    field_simp [hcpos.ne']
  have hraw0 : 0 ≤ Real.log (2 * (x : ℝ) / wd x) := by
    rw [harg]
    apply Real.log_nonneg
    nlinarith [wbI (by omega : 1 ≤ x),
      sq_nonneg (wd x)]
  rw [wF, max_eq_right hraw0, harg]
  exact wcS hx
theorem wkK
    {x : ℕ} (hx : 4 ≤ x) :
    wY
        (wd x) (wd x) x ≤
      wbM *
        wJ x := by
  have hxone : 1 ≤ x := by omega
  have hell := wcD hx
  have hcpos := wbw hxone
  have hfirst0 : 0 ≤ Real.log ((x : ℝ) * wd x) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast hxone) (wbI hxone))
  have hfirst : Real.log ((x : ℝ) * wd x) ≤
      (4 / 3 : ℝ) * Real.log (x : ℝ) := by
    rw [wcR hxone]
  have hthird0 :
      0 ≤ Real.log (2 * wd x * wd x) := by
    apply Real.log_nonneg
    nlinarith [wbI hxone,
      sq_nonneg (wd x)]
  have hthird := wcS hx
  have hfourLog0 : 0 ≤ Real.log (4 * (x : ℝ)) := by
    apply Real.log_nonneg
    have hxReal : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxone
    nlinarith
  have hfourLog := wdy hx
  have hExp0 : 0 ≤ Real.log (Real.exp 3 * wd x) := by
    apply Real.log_nonneg
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num))
      (wbI hxone)
  have hExp := wdx hx
  have hbase0 : 0 ≤ 1 / 3 + 3 / (2 * Real.log 2) := by positivity
  have hlowFirst : (4 / 3 : ℝ) ^ 2 ≤
      wbM := by
    exact (by norm_num : (4 / 3 : ℝ) ^ 2 ≤ 11 / 3).trans
      wcz
  have hlowThird : 2 * (7 / 6 : ℝ) ^ 2 ≤
      wbM := by
    exact (by norm_num : 2 * (7 / 6 : ℝ) ^ 2 ≤ 11 / 3).trans
      wcz
  unfold wY
  apply max_le
  · exact wcG hell hfirst0 (by norm_num) hfirst hlowFirst
  · apply max_le
    · exact wcG hell hfirst0 (by norm_num) hfirst hlowFirst
    · apply max_le
      · exact wdY hell hthird0 (by norm_num) hthird hfourLog0
          hfourLog hlowThird
      · unfold wbM
        exact wds hell
          (by
            unfold wF
            exact le_max_left _ _)
          (wfB hx) (by norm_num) hExp0 hExp hbase0
          hfourLog0 hfourLog
theorem wdc :
    wbM ≤
      wbf := by
  unfold wbM
    wbf
  have hab : (7 / 6 : ℝ) ≤ 4 / 3 := by norm_num
  have hsqrt : Real.sqrt (7 / 6 : ℝ) ≤ Real.sqrt (4 / 3 : ℝ) :=
    Real.sqrt_le_sqrt hab
  have hD : 0 ≤ 1 / 3 + 3 / (2 * Real.log 2) := by positivity
  have hproduct :
      (7 / 6 : ℝ) * Real.sqrt (7 / 6 : ℝ) ≤
        (4 / 3 : ℝ) * Real.sqrt (4 / 3 : ℝ) :=
    mul_le_mul hab hsqrt (Real.sqrt_nonneg _) (by norm_num)
  apply mul_le_mul_of_nonneg_right _ hD
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left hproduct (by norm_num : (0 : ℝ) ≤ 2)
private theorem wdv
    {x : ℕ} {q : ℝ} (hx : 4 ≤ x)
    (hq : wd x ≤ q) :
    0 < wd x ^ 2 / q := by
  have hcpos := wbw (by omega : 1 ≤ x)
  have hqpos : 0 < q := hcpos.trans_le hq
  positivity
private theorem wfH
    {x : ℕ} {q : ℝ} (hx : 4 ≤ x)
    (hq : wd x ≤ q) :
    wd x ^ 2 / q ≤ wd x := by
  have hcpos := wbw (by omega : 1 ≤ x)
  have hqpos : 0 < q := hcpos.trans_le hq
  rw [div_le_iff₀ hqpos]
  nlinarith
private theorem wfA
    {x : ℕ} {q : ℝ} (hx : 4 ≤ x)
    (hq : wd x ≤ q)
    (hqsqrt : q ≤ Real.sqrt (x : ℝ)) :
    wF (wd x ^ 2 / q) x ≤
      (4 / 3 : ℝ) * Real.log (x : ℝ) := by
  have hxone : 1 ≤ x := by omega
  have hcpos := wbw hxone
  have hqpos : 0 < q := hcpos.trans_le hq
  have hcutpos := wdv hx hq
  have hsqrtTwo : 2 ≤ Real.sqrt (x : ℝ) := by
    calc
      (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ Real.sqrt (x : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hx)
  have htwoQ : 2 * q ≤ (x : ℝ) := by
    have hsqrtSq := Real.sq_sqrt (show 0 ≤ (x : ℝ) by positivity)
    nlinarith
  have hargEq :
      2 * (x : ℝ) / (wd x ^ 2 / q) =
        2 * wd x * q := by
    rw [← wcH x]
    field_simp [hcpos.ne', hqpos.ne']
  have hargLe :
      2 * (x : ℝ) / (wd x ^ 2 / q) ≤
        (x : ℝ) * wd x := by
    rw [hargEq]
    calc
      2 * wd x * q = wd x * (2 * q) := by ring
      _ ≤ wd x * (x : ℝ) :=
        mul_le_mul_of_nonneg_left htwoQ hcpos.le
      _ = (x : ℝ) * wd x := by ring
  have hraw0 :
      0 ≤ Real.log (2 * (x : ℝ) /
        (wd x ^ 2 / q)) := by
    rw [hargEq]
    apply Real.log_nonneg
    nlinarith [wbI hxone]
  rw [wF, max_eq_right hraw0]
  exact (Real.log_le_log (by positivity) hargLe).trans_eq
    (wcR hxone)
theorem wkJ
    {x : ℕ} {q : ℝ} (hx : 4 ≤ x)
    (hq : wd x ≤ q)
    (hqsqrt : q ≤ Real.sqrt (x : ℝ)) :
    wY
        (wd x ^ 2 / q)
        (wd x ^ 2 / q) x ≤
      wbf *
        wJ x := by
  have hxone : 1 ≤ x := by omega
  have hcpos := wbw hxone
  have hqpos : 0 < q := hcpos.trans_le hq
  let U := wd x ^ 2 / q
  have hUpos : 0 < U := wdv hx hq
  have hUone : 1 ≤ U :=
    wcV hx hq hqsqrt
  have hUle : U ≤ wd x := wfH hx hq
  have hell := wcD hx
  have hxpos : 0 < (x : ℝ) := by positivity
  have hfirstArg : (x : ℝ) * U ≤ (x : ℝ) * wd x :=
    mul_le_mul_of_nonneg_left hUle (by positivity)
  have hfirst0 : 0 ≤ Real.log ((x : ℝ) * U) := by
    apply Real.log_nonneg
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hxone)
      hUone
  have hfirst : Real.log ((x : ℝ) * U) ≤
      (4 / 3 : ℝ) * Real.log (x : ℝ) :=
    (Real.log_le_log (by positivity) hfirstArg).trans_eq
      (wcR hxone)
  have hthirdArg : 2 * U * U ≤
      2 * wd x * wd x := by
    nlinarith [hUpos.le, hcpos.le]
  have hthird0 : 0 ≤ Real.log (2 * U * U) := by
    apply Real.log_nonneg
    nlinarith [hUone]
  have hthird : Real.log (2 * U * U) ≤
      (7 / 6 : ℝ) * Real.log (x : ℝ) :=
    (Real.log_le_log (by positivity) hthirdArg).trans
      (wcS hx)
  have hfourLog0 : 0 ≤ Real.log (4 * (x : ℝ)) :=
    Real.log_nonneg (by
      have : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxone
      nlinarith)
  have hfourLog := wdy hx
  have hExpArg : Real.exp 3 * U ≤
      Real.exp 3 * wd x :=
    mul_le_mul_of_nonneg_left hUle (Real.exp_pos 3).le
  have hExp0 : 0 ≤ Real.log (Real.exp 3 * U) := by
    apply Real.log_nonneg
    exact one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp (by norm_num)) hUone
  have hExp : Real.log (Real.exp 3 * U) ≤
      (1 / 3 + 3 / (2 * Real.log 2)) * Real.log (x : ℝ) :=
    (Real.log_le_log (by positivity) hExpArg).trans
      (wdx hx)
  have hbase0 : 0 ≤ 1 / 3 + 3 / (2 * Real.log 2) := by positivity
  have hhighFirst : (4 / 3 : ℝ) ^ 2 ≤
      wbf :=
    (by norm_num : (4 / 3 : ℝ) ^ 2 ≤ 11 / 3).trans
      (wcz.trans
        wdc)
  have hhighThird : 2 * (7 / 6 : ℝ) ^ 2 ≤
      wbf :=
    (by norm_num : 2 * (7 / 6 : ℝ) ^ 2 ≤ 11 / 3).trans
      (wcz.trans
        wdc)
  change wY U U x ≤ _
  unfold wY
  apply max_le
  · exact wcG hell hfirst0 (by norm_num) hfirst hhighFirst
  · apply max_le
    · exact wcG hell hfirst0 (by norm_num) hfirst hhighFirst
    · apply max_le
      · exact wdY hell hthird0 (by norm_num) hthird hfourLog0
          hfourLog hhighThird
      · unfold wbf
        exact wds hell
          (by
            unfold wF
            exact le_max_left _ _)
          (wfA hx hq hqsqrt) (by norm_num)
          hExp0 hExp hbase0 hfourLog0 hfourLog
end
end wa.wb
end

-- VaughanPrimitiveMeanOptimization
section
namespace wa.wb
noncomputable section
theorem wkO
    {A : ℝ} (hA : 1 ≤ A) {x Q : ℕ} (hx : 4 ≤ x)
    (hQ : (Q : ℝ) ≤ wd x) :
    wbF
        A (wd x) (wd x) x Q ≤
      wI A *
        wy x Q *
          wJ x := by
  have hx1 : 1 ≤ x := by omega
  have hc1 : 1 ≤ wd x := wbI hx1
  have hcoefficient : 0 ≤ wB A :=
    wct A
  have hscale : 0 ≤ wY
      (wd x) (wd x) x :=
    wdb _ _ _
  have hpolynomial : 0 ≤
      wy x (Q : ℝ) :=
    wda x (by positivity)
  have hlogPower : 0 ≤ wJ x :=
    wen x
  have halgebraic :=
    wkG
      hx (by positivity : (0 : ℝ) ≤ Q) hQ
  have hlog := wkK hx
  have hlogCoefficient :=
    wdc
  calc
    wbF
        A (wd x) (wd x) x Q ≤
        wB A *
          wbn
            (wd x) (wd x) x (Q : ℝ) *
          wY
            (wd x) (wd x) x :=
      weo
        hA hx hc1 hc1
    _ ≤ wB A *
          wy x Q *
          wY
            (wd x) (wd x) x := by
      apply mul_le_mul_of_nonneg_right _ hscale
      exact mul_le_mul_of_nonneg_left halgebraic hcoefficient
    _ ≤ wB A *
          wy x Q *
          (wbM *
            wJ x) := by
      exact mul_le_mul_of_nonneg_left hlog
        (mul_nonneg hcoefficient hpolynomial)
    _ ≤ wB A *
          wy x Q *
          (wbf *
            wJ x) := by
      apply mul_le_mul_of_nonneg_left _
        (mul_nonneg hcoefficient hpolynomial)
      exact mul_le_mul_of_nonneg_right hlogCoefficient hlogPower
    _ = wI A *
          wy x Q *
          wJ x := by
      unfold wI
      ring
theorem wkN
    {A : ℝ} (hA : 1 ≤ A) {x Q : ℕ} (hx : 4 ≤ x)
    (hQ : wd x ≤ (Q : ℝ))
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    wbF
        A (wd x ^ 2 / (Q : ℝ))
          (wd x ^ 2 / (Q : ℝ)) x Q ≤
      wI A *
        wy x Q *
          wJ x := by
  let U : ℝ := wd x ^ 2 / (Q : ℝ)
  have hU : 1 ≤ U :=
    wcV hx hQ hQsqrt
  have hcoefficient : 0 ≤ wB A :=
    wct A
  have hscale : 0 ≤ wY U U x :=
    wdb _ _ _
  have hpolynomial : 0 ≤
      wy x (Q : ℝ) :=
    wda x (by positivity)
  have halgebraic :=
    wkE hx hQ hQsqrt
  have hlog := wkJ hx hQ hQsqrt
  calc
    wbF A U U x Q ≤
        wB A *
          wbn U U x (Q : ℝ) *
          wY U U x :=
      weo
        hA hx hU hU
    _ ≤ wB A *
          wy x Q *
          wY U U x := by
      apply mul_le_mul_of_nonneg_right _ hscale
      exact mul_le_mul_of_nonneg_left halgebraic hcoefficient
    _ ≤ wB A *
          wy x Q *
          (wbf *
            wJ x) := by
      exact mul_le_mul_of_nonneg_left hlog
        (mul_nonneg hcoefficient hpolynomial)
    _ = wI A *
          wy x Q *
          wJ x := by
      unfold wI
      ring
end
end wa.wb
end

-- VaughanPrimitiveMeanEquationOneOne
section
namespace wa.wb
noncomputable section
private theorem whD :
    1 ≤ wbf := by
  have hlogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogTwoLe : Real.log 2 ≤ 1 :=
    Real.log_two_lt_d9.le.trans (by norm_num)
  have hfrac : (1 : ℝ) ≤ 3 / (2 * Real.log 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hD : (1 : ℝ) ≤ 1 / 3 + 3 / (2 * Real.log 2) := by
    linarith
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (4 / 3 : ℝ) :=
    Real.one_le_sqrt.mpr (by norm_num)
  unfold wbf
  calc
    (1 : ℝ) ≤ 2 * 1 * 1 * 1 := by norm_num
    _ ≤ 2 * (4 / 3 : ℝ) * Real.sqrt (4 / 3 : ℝ) *
        (1 / 3 + 3 / (2 * Real.log 2)) := by
      gcongr
      norm_num
private theorem wit
    (A : ℝ) :
    A ≤ wI A := by
  unfold wI
  calc
    A ≤ wB A :=
      (by
        unfold wB
        exact le_max_left _ _)
    _ = wB A * 1 := by ring
    _ ≤ wB A *
        wbf :=
      mul_le_mul_of_nonneg_left
        whD
        (wct A)
private theorem wgE
    (x : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    (x : ℝ) ≤ wy x q := by
  have hc0 : 0 ≤ wd x := wbZ x
  have hsecond : 0 ≤ 2 * Real.sqrt (x : ℝ) * q ^ 2 := by positivity
  have hthird :
      0 ≤ 6 * wd x ^ 2 * (q * Real.sqrt q) := by
    positivity
  have hfourth :
      0 ≤ 5 * (Real.sqrt (x : ℝ) * wd x) * q := by
    positivity
  unfold wy
  have hx0 : 0 ≤ (x : ℝ) := by positivity
  linarith
theorem wij
    {A : ℝ} (hA : 1 ≤ A)
    (hpsi : ∀ z : ℝ, 0 ≤ z → Chebyshev.psi z ≤ A * z)
    {x Q : ℕ} (hx : 4 ≤ x)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    wbs x Q ≤
      wI A *
        wy x Q *
          wJ x := by
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  by_cases hQlarge : 2 ≤ Q
  · by_cases hQlow : (Q : ℝ) ≤ wd x
    · exact
        (wdT
          hA0 hpsi hx (wbI (by omega))
            (wbI (by omega)) hQlarge hQsqrt).trans
          (wkO hA hx hQlow)
    · have hQhigh : wd x ≤ (Q : ℝ) := le_of_not_ge hQlow
      have hcutoff : 1 ≤ wd x ^ 2 / (Q : ℝ) :=
        wcV hx hQhigh hQsqrt
      exact
        (wdT
          hA0 hpsi hx hcutoff hcutoff hQlarge hQsqrt).trans
          (wkN
            hA hx hQhigh hQsqrt)
  · have hQone : Q ≤ 1 := by omega
    have hQoneReal : (Q : ℝ) ≤ 1 := by exact_mod_cast hQone
    have hQsq : (Q : ℝ) ^ 2 ≤ 1 := by
      have hQ0 : (0 : ℝ) ≤ Q := by positivity
      nlinarith
    have hpsiX : Chebyshev.psi x ≤ A * (x : ℝ) :=
      hpsi (x : ℝ) (by positivity)
    have hsmall : wbs x Q ≤ A * (x : ℝ) := by
      calc
        wbs x Q ≤
            Chebyshev.psi x * (Q : ℝ) ^ 2 :=
          wik x Q
        _ ≤ (A * (x : ℝ)) * (Q : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hpsiX (sq_nonneg _)
        _ ≤ A * (x : ℝ) := by
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left hQsq
              (mul_nonneg hA0 (by positivity : (0 : ℝ) ≤ x))
    have hconstant : A ≤ wI A :=
      wit A
    have hconstant0 : 0 ≤ wI A :=
      wem A
    have hpolynomial : (x : ℝ) ≤
        wy x (Q : ℝ) :=
      wgE x (by positivity)
    have hpolynomial0 : 0 ≤
        wy x (Q : ℝ) :=
      wda x (by positivity)
    have hlogPower : 1 ≤ wJ x :=
      whC hx
    apply hsmall.trans
    calc
      A * (x : ℝ) ≤
          wI A *
            wy x Q :=
        mul_le_mul hconstant hpolynomial (by positivity) hconstant0
      _ = wI A *
          wy x Q * 1 := by ring
      _ ≤ wI A *
          wy x Q *
            wJ x :=
        mul_le_mul_of_nonneg_left hlogPower
          (mul_nonneg hconstant0 hpolynomial0)
theorem wii
    {x Q : ℕ} (hx : 4 ≤ x)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    wbs x Q ≤
      wI (Real.log 4 + 4) *
        wy x Q *
          wJ x := by
  apply wij
    (A := Real.log 4 + 4)
  · have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  · intro z hz
    exact Chebyshev.psi_le_const_mul_self hz
  · exact hx
  · exact hQsqrt
end
end wa.wb
end

-- VaughanMeanValue
section
open scoped BigOperators
open wa.wb
noncomputable section
namespace Erdos1059.Analytic
noncomputable def wbL (x : ℕ) (Q : ℕ) : ℝ :=
  ∑ q ∈ Finset.Ioc 0 Q, ∑ ψ : wc q, wA x q ψ
theorem whA {q : ℕ} (hq : 0 < q) :
    (1 : ℝ) ≤ (q : ℝ) / (q.totient : ℝ) := by
  have htot_pos : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have htot_le : (q.totient : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.totient_le q)
  rw [le_div_iff₀ htot_pos, one_mul]
  exact htot_le
theorem wjx (x : ℕ) {q : ℕ} (hq : 0 < q) :
    (∑ ψ : wc q, wA x q ψ) ≤
      wbY x q := by
  unfold wbY
  have hnonneg := wjy x q
  have htot := whA hq
  calc
    (∑ ψ : wc q, wA x q ψ) =
        1 * ∑ ψ : wc q, wA x q ψ := by ring
    _ ≤ ((q : ℝ) / (q.totient : ℝ)) * ∑ ψ : wc q, wA x q ψ :=
      mul_le_mul_of_nonneg_right htot hnonneg
theorem wkw (x Q : ℕ) :
    wbL x Q ≤ wbs x (Q : ℝ) := by
  rw [wcZ]
  unfold wbL
  apply Finset.sum_le_sum
  intro q hq
  have hq_pos : 0 < q := (Finset.mem_Ioc.mp hq).1
  exact wjx x hq_pos
theorem whU (x : ℕ) (hx : 1 ≤ x) {q : ℝ}
    (hq0 : 0 ≤ q) (hq : q ≤ we x) :
    wy x q ≤ 17 * (x : ℝ) := by
  have hv_ge_one : 1 ≤ we x := wcW hx
  have hv_nonneg : 0 ≤ we x := wdd x
  have hterm2_le : 2 * Real.sqrt (x : ℝ) * q ^ 2 ≤ 2 * (x : ℝ) := by
    calc
      2 * Real.sqrt (x : ℝ) * q ^ 2 = 2 * (we x ^ 3 * q ^ 2) := by
        rw [← wcI x]; ring
      _ ≤ 2 * (we x ^ 3 * we x ^ 2) := by
        gcongr
      _ = 2 * we x ^ 5 := by ring
      _ ≤ 2 * we x ^ 6 := by
        have : we x ^ 5 ≤ we x ^ 6 := by
          calc
            we x ^ 5 = we x ^ 5 * 1 := by ring
            _ ≤ we x ^ 5 * we x := by
              apply mul_le_mul_of_nonneg_left hv_ge_one (by positivity)
            _ = we x ^ 6 := by ring
        linarith
      _ = 2 * (x : ℝ) := by rw [wck x]
  have hsqrt_v_le_v : Real.sqrt (we x) ≤ we x := by
    have : Real.sqrt (we x) ^ 2 ≤ we x ^ 2 := by
      rw [Real.sq_sqrt hv_nonneg]
      calc
        we x = we x * 1 := by ring
        _ ≤ we x * we x := by
          apply mul_le_mul_of_nonneg_left hv_ge_one hv_nonneg
        _ = we x ^ 2 := by ring
    nlinarith [Real.sqrt_nonneg (we x)]
  have hq_sqrt_q_le : q * Real.sqrt q ≤ we x ^ 2 := by
    have hsqrt_q : Real.sqrt q ≤ we x :=
      (Real.sqrt_le_sqrt hq).trans hsqrt_v_le_v
    calc
      q * Real.sqrt q ≤ we x * we x :=
        mul_le_mul hq hsqrt_q (Real.sqrt_nonneg q) hv_nonneg
      _ = we x ^ 2 := by ring
  have hterm3_le : 6 * wd x ^ 2 * (q * Real.sqrt q) ≤ 6 * (x : ℝ) := by
    calc
      6 * wd x ^ 2 * (q * Real.sqrt q) =
          6 * (we x ^ 4 * (q * Real.sqrt q)) := by
        rw [← wep x]; ring
      _ ≤ 6 * (we x ^ 4 * we x ^ 2) := by
        gcongr
      _ = 6 * we x ^ 6 := by ring
      _ = 6 * (x : ℝ) := by rw [wck x]
  have hterm4_le : 5 * (Real.sqrt (x : ℝ) * wd x) * q ≤ 5 * (x : ℝ) := by
    calc
      5 * (Real.sqrt (x : ℝ) * wd x) * q =
          5 * (we x ^ 5 * q) := by
        rw [← wde x]; ring
      _ ≤ 5 * (we x ^ 5 * we x) := by
        gcongr
      _ = 5 * we x ^ 6 := by ring
      _ = 5 * (x : ℝ) := by rw [wck x]
  unfold wy
  linarith
theorem wfR (x : ℕ) (hx : 4 ≤ x) :
    wJ x ≤ Real.log (x : ℝ) ^ 4 := by
  have hlog4 : 1 ≤ Real.log 4 := by
    have : (4 : ℝ) = 2 * 2 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_gt_d9]
  have hx_ge_4 : (4 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hlogx : 1 ≤ Real.log (x : ℝ) :=
    hlog4.trans (Real.log_le_log (by norm_num) hx_ge_4)
  have hsqrt_le : Real.sqrt (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) := by
    have : Real.sqrt (Real.log (x : ℝ)) ^ 2 ≤ Real.log (x : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      calc
        Real.log (x : ℝ) = Real.log (x : ℝ) * 1 := by ring
        _ ≤ Real.log (x : ℝ) * Real.log (x : ℝ) := by
          apply mul_le_mul_of_nonneg_left hlogx (by positivity)
        _ = Real.log (x : ℝ) ^ 2 := by ring
    nlinarith [Real.sqrt_nonneg (Real.log (x : ℝ))]
  calc
    wJ x =
        Real.log (x : ℝ) ^ 3 * Real.sqrt (Real.log (x : ℝ)) := rfl
    _ ≤ Real.log (x : ℝ) ^ 3 * Real.log (x : ℝ) := by
      apply mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    _ = Real.log (x : ℝ) ^ 4 := by ring
noncomputable def wbm : ℝ :=
  17 * wI (Real.log 4 + 4)
theorem wel : 0 < wbm := by
  unfold wbm wI
  have h17 : (0 : ℝ) < 17 := by norm_num
  have hcoeff : 0 < wB (Real.log 4 + 4) := by
    unfold wB
    have : (0 : ℝ) < Real.log 4 + 4 := by
      have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      linarith
    exact this.trans_le (le_max_left _ _)
  have hlog_coeff : 0 < wbf := by
    unfold wbf
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsqrt : 0 < Real.sqrt (4 / 3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    positivity
  exact mul_pos h17 (mul_pos hcoeff hlog_coeff)
theorem wkP {x : ℕ} (hx : 1 ≤ x) :
    we x ≤ Real.sqrt (x : ℝ) := by
  rw [← wcI x]
  have hv := wcW hx
  have : 0 ≤ we x * (we x - 1) * (we x + 1) := by
    positivity
  linarith
theorem wkv {x Q : ℕ} (hx : 4 ≤ x)
    (hQ : (Q : ℝ) ≤ we x) :
    wbL x Q ≤
      wbm * (x : ℝ) * Real.log (x : ℝ) ^ 4 := by
  have hx1 : 1 ≤ x := by omega
  have hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ) := hQ.trans (wkP hx1)
  have h_cum := wii hx hQsqrt
  have h_poly := whU x hx1 (by positivity) hQ
  have h_log := wfR x hx
  have h_unweighted := wkw x Q
  have h_const_nonneg : 0 ≤ wI (Real.log 4 + 4) :=
    wem (Real.log 4 + 4)
  have h_log_nonneg : 0 ≤ wJ x :=
    wen x
  calc
    wbL x Q ≤ wbs x (Q : ℝ) := h_unweighted
    _ ≤ wI (Real.log 4 + 4) *
          wy x Q *
            wJ x := h_cum
    _ ≤ wI (Real.log 4 + 4) *
          (17 * (x : ℝ)) * Real.log (x : ℝ) ^ 4 := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left h_poly h_const_nonneg
      · exact h_log
      · exact h_log_nonneg
      · apply mul_nonneg h_const_nonneg; positivity
    _ = wbm * (x : ℝ) * Real.log (x : ℝ) ^ 4 := by
      unfold wbm
      ring
theorem wis {x : ℕ} (hx : 4 ≤ x) :
    Real.rpow (x : ℝ) (1 / 50 : ℝ) ≤ we x := by
  unfold we
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast (by omega : 1 ≤ x)
  · norm_num
theorem wdB {X : ℝ} (hX : 3 ≤ X) :
    4 ≤ ⌊3 * X⌋₊ := by
  have : (4 : ℝ) ≤ 3 * X := by linarith
  exact Nat.le_floor this
theorem weq {X : ℝ} (hX : 3 ≤ X) :
    X ≤ (⌊3 * X⌋₊ : ℝ) := by
  have h1 : 1 ≤ 3 * X - X := by linarith
  have h2 : 3 * X - 1 < (⌊3 * X⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one (3 * X)]
  linarith
theorem wfW {X : ℝ} (hX : 3 ≤ X) :
    Real.log (⌊3 * X⌋₊ : ℝ) ≤ 2 * Real.log X := by
  have hx_le : (⌊3 * X⌋₊ : ℝ) ≤ 3 * X := Nat.floor_le (by linarith)
  have hx_pos : 0 < (⌊3 * X⌋₊ : ℝ) := by
    have : 4 ≤ ⌊3 * X⌋₊ := wdB hX
    exact_mod_cast (by omega : 0 < ⌊3 * X⌋₊)
  have hX_pos : 0 < X := by linarith
  have hlog_le : Real.log (⌊3 * X⌋₊ : ℝ) ≤ Real.log (3 * X) :=
    Real.log_le_log hx_pos hx_le
  have hlog_mul : Real.log (3 * X) = Real.log 3 + Real.log X :=
    Real.log_mul (by norm_num) (by linarith)
  have hlog3_le : Real.log 3 ≤ Real.log X :=
    Real.log_le_log (by norm_num) hX
  linarith
theorem wle {X : ℝ} (hX : 3 ≤ X) {Q : ℕ}
    (hQ : (Q : ℝ) ≤ X ^ ((1 : ℝ) / 50)) :
    wbL ⌊3 * X⌋₊ Q ≤
      (48 * wbm) * X * Real.log X ^ 4 := by
  have hx4 : 4 ≤ ⌊3 * X⌋₊ := wdB hX
  have hX_pos : 0 ≤ X := by linarith
  have hX_le_x : X ≤ (⌊3 * X⌋₊ : ℝ) := weq hX
  have h_rpow : X ^ ((1 : ℝ) / 50) ≤ (⌊3 * X⌋₊ : ℝ) ^ ((1 : ℝ) / 50) :=
    Real.rpow_le_rpow hX_pos hX_le_x (by norm_num)
  have h_sixth : (⌊3 * X⌋₊ : ℝ) ^ ((1 : ℝ) / 50) ≤ we ⌊3 * X⌋₊ :=
    wis hx4
  have hQ_sixth : (Q : ℝ) ≤ we ⌊3 * X⌋₊ :=
    hQ.trans (h_rpow.trans h_sixth)
  have h_main := wkv hx4 hQ_sixth
  have hx_le_3X : (⌊3 * X⌋₊ : ℝ) ≤ 3 * X := Nat.floor_le (by linarith)
  have hlog_le : Real.log (⌊3 * X⌋₊ : ℝ) ≤ 2 * Real.log X := wfW hX
  have hlog_pos : 0 ≤ Real.log (⌊3 * X⌋₊ : ℝ) := by
    have : (1 : ℝ) ≤ (⌊3 * X⌋₊ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ⌊3 * X⌋₊)
    exact Real.log_nonneg this
  have hlog4_le : Real.log (⌊3 * X⌋₊ : ℝ) ^ 4 ≤ 16 * Real.log X ^ 4 := by
    calc
      Real.log (⌊3 * X⌋₊ : ℝ) ^ 4 = (Real.log (⌊3 * X⌋₊ : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ ((2 * Real.log X) ^ 2) ^ 2 := by
        gcongr
      _ = 16 * Real.log X ^ 4 := by ring
  have h_const_pos := wel
  have h_const_nonneg : 0 ≤ wbm := h_const_pos.le
  have hlog4_nonneg : 0 ≤ Real.log (⌊3 * X⌋₊ : ℝ) ^ 4 := by positivity
  calc
    wbL ⌊3 * X⌋₊ Q ≤
        wbm * (⌊3 * X⌋₊ : ℝ) * Real.log (⌊3 * X⌋₊ : ℝ) ^ 4 := h_main
    _ ≤ wbm * (3 * X) * (16 * Real.log X ^ 4) := by
      apply mul_le_mul
      · apply mul_le_mul_of_nonneg_left hx_le_3X h_const_nonneg
      · exact hlog4_le
      · exact hlog4_nonneg
      · apply mul_nonneg h_const_nonneg (by linarith)
    _ = (48 * wbm) * X * Real.log X ^ 4 := by ring
end Erdos1059.Analytic
end
end

-- PrimitiveFamilies
section
namespace Erdos1059
open scoped BigOperators
open scoped Classical
noncomputable def wbP (q : ℕ) : Finset (DirichletCharacter ℂ q) :=
  if hq : q = 0 then ∅
  else
    have : NeZero q := ⟨hq⟩
    (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive)
@[simp]
theorem wly : wbP 0 = ∅ := by
  dsimp [wbP]
theorem wjv {q : ℕ} (hq : 0 < q)
    {M : Type*} [AddCommMonoid M] (g : DirichletCharacter ℂ q → M) :
    (∑ ψ ∈ wbP q, g ψ) =
      ∑ ψ : {χ : DirichletCharacter ℂ q // χ.IsPrimitive}, g ψ.1 := by
  have : NeZero q := ⟨hq.ne'⟩
  have hd : wbP q = (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive) := by
    dsimp [wbP]
    simp [hq.ne']
  rw [hd]
  let e : {χ : DirichletCharacter ℂ q // χ.IsPrimitive} ≃
      ((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive)) :=
    Equiv.subtypeEquivRight (by simp)
  rw [← Finset.sum_attach]
  have h_eq : ∀ a : {χ : DirichletCharacter ℂ q // χ.IsPrimitive}, g a.1 = g (e a).1 := by
    intro ⟨a, ha⟩
    rfl
  exact (Fintype.sum_equiv e (fun a => g a.1) (fun b => g b.1) h_eq).symm
end Erdos1059
end

-- PrimeMeanValue
section
open scoped BigOperators Nat.Prime
open Finset
namespace Erdos1059.Analytic
theorem weN {q : ℕ} (hq : 0 < q) :
    Fintype.card (wa.wb.wc q) ≤ q :=
  (wa.wb.wcc hq).trans (Nat.totient_le q)
theorem wiM (Q : ℕ) :
    ∑ q ∈ Finset.Ioc 0 Q, (Fintype.card (wa.wb.wc q) : ℝ) ≤ (Q : ℝ) ^ 2 := by
  have h_term : ∀ q ∈ Finset.Ioc 0 Q,
      (Fintype.card (wa.wb.wc q) : ℝ) ≤ (Q : ℝ) := by
    intro q hq
    rw [mem_Ioc] at hq
    have h_card := weN hq.1
    have h_q_le : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq.2
    exact (Nat.cast_le.mpr h_card).trans h_q_le
  have h_sum := sum_le_sum h_term
  refine h_sum.trans ?_
  simp only [sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero]
  rw [sq]
theorem wjs
    (X : ℝ) (hX : 2 ≤ X) (Q : ℕ) :
    ∑ q ∈ Finset.Ioc 0 Q, ∑ ψ : wa.wb.wc q,
      ‖wbk X q ψ.1‖ ≤
        2 * wbL ⌊3 * X⌋₊ Q +
          4 * (Q : ℝ) ^ 2 * Real.sqrt (3 * X) * Real.log (3 * X) := by
  have h_sum1 :
      ∑ q ∈ Finset.Ioc 0 Q, ∑ ψ : wa.wb.wc q,
        ‖wbk X q ψ.1‖ ≤
      ∑ q ∈ Finset.Ioc 0 Q, ∑ ψ : wa.wb.wc q,
        (2 * wa.wb.wA ⌊3 * X⌋₊ q ψ +
          4 * Real.sqrt (3 * X) * Real.log (3 * X)) := by
    apply sum_le_sum
    intro q _hq
    apply sum_le_sum
    intro ψ _hψ
    exact wgY X hX ψ
  refine h_sum1.trans ?_
  simp_rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  simp_rw [← mul_sum]
  have h_cumul : (∑ q ∈ Finset.Ioc 0 Q, ∑ ψ : wa.wb.wc q,
      wa.wb.wA ⌊3 * X⌋₊ q ψ) =
      wbL ⌊3 * X⌋₊ Q := rfl
  rw [h_cumul]
  simp only [Finset.card_univ]
  rw [← sum_mul]
  have h_card_sum := wiM Q
  have h_coeff_nonneg : 0 ≤ 4 * Real.sqrt (3 * X) * Real.log (3 * X) := by
    have : 0 ≤ Real.sqrt (3 * X) := Real.sqrt_nonneg _
    have : 0 ≤ Real.log (3 * X) := Real.log_nonneg (by linarith)
    positivity
  have h_mul_le := mul_le_mul_of_nonneg_right h_card_sum h_coeff_nonneg
  linarith
theorem wia
    {X : ℝ} (hX : 3 ≤ X) {Q : ℕ} (hQ : (Q : ℝ) ≤ X ^ ((1 : ℝ) / 50)) :
    4 * (Q : ℝ) ^ 2 * Real.sqrt (3 * X) * Real.log (3 * X) ≤
      16 * X * Real.log X ^ 4 := by
  have hX1 : 1 ≤ X := by linarith
  have hX_pos : 0 < X := by linarith
  have h_one_lt_log3 : 1 < Real.log 3 := by
    have h_exp_lt_three : Real.exp 1 < 3 := Real.exp_one_lt_three
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) h_exp_lt_three
  have h_one_le_logX : 1 ≤ Real.log X :=
    h_one_lt_log3.le.trans (Real.log_le_log (by norm_num) hX)
  have h_log_nonneg : 0 ≤ Real.log X := by linarith
  have h_log_le_log4 : Real.log X ≤ Real.log X ^ 4 := by
    calc Real.log X = Real.log X * 1 * 1 * 1 := by ring
    _ ≤ Real.log X * Real.log X * Real.log X * Real.log X := by
      gcongr
    _ = Real.log X ^ 4 := by ring
  have h_log3X : Real.log (3 * X) ≤ 2 * Real.log X := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 3 ≤ Real.log X := Real.log_le_log (by norm_num) hX
    linarith
  have h_rpow_le : X ^ ((1 : ℝ) / 50) ≤ X ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hQ_fourth : (Q : ℝ) ≤ X ^ ((1 : ℝ) / 4) := hQ.trans h_rpow_le
  have hQ_nonneg : 0 ≤ (Q : ℝ) := Nat.cast_nonneg Q
  have hQ_sq : (Q : ℝ) ^ 2 ≤ (X ^ ((1 : ℝ) / 4)) ^ 2 := by
    nlinarith [hQ_fourth]
  have h_sq_rpow : (X ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt X := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    have : (1 : ℝ) / 4 * ((2 : ℕ) : ℝ) = (1 : ℝ) / 2 := by norm_num
    rw [this, ← Real.sqrt_eq_rpow]
  rw [h_sq_rpow] at hQ_sq
  have h_sqrt_3X : Real.sqrt (3 * X) = Real.sqrt 3 * Real.sqrt X :=
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) X
  have h_sqrt3_le_two : Real.sqrt 3 ≤ 2 := by
    rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · norm_num
  have h_sqrt_sq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt (by linarith)
  have h_prod1 : (Q : ℝ) ^ 2 * Real.sqrt (3 * X) ≤ 2 * X := by
    rw [h_sqrt_3X]
    calc (Q : ℝ) ^ 2 * (Real.sqrt 3 * Real.sqrt X) = Real.sqrt 3 * ((Q : ℝ) ^ 2 * Real.sqrt X) := by ring
    _ ≤ 2 * (Real.sqrt X * Real.sqrt X) := by
      have : (Q : ℝ) ^ 2 * Real.sqrt X ≤ Real.sqrt X * Real.sqrt X := by
        nlinarith [hQ_sq, Real.sqrt_nonneg X]
      nlinarith [this, h_sqrt3_le_two, Real.sqrt_nonneg 3, Real.sqrt_nonneg X]
    _ = 2 * X := by rw [h_sqrt_sq]
  calc
    4 * (Q : ℝ) ^ 2 * Real.sqrt (3 * X) * Real.log (3 * X) =
        4 * ((Q : ℝ) ^ 2 * Real.sqrt (3 * X)) * Real.log (3 * X) := by ring
    _ ≤ 4 * (2 * X) * (2 * Real.log X) := by
      have h_nonneg_term : 0 ≤ (Q : ℝ) ^ 2 * Real.sqrt (3 * X) := by positivity
      have h_nonneg_log : 0 ≤ Real.log (3 * X) := Real.log_nonneg (by linarith)
      nlinarith [h_prod1, h_log3X]
    _ = 16 * X * Real.log X := by ring
    _ ≤ 16 * X * Real.log X ^ 4 := by
      nlinarith [h_log_le_log4]
noncomputable def wbX : ℝ :=
  96 * wbm + 16
theorem whZ : 0 < wbX := by
  unfold wbX
  have : 0 < wbm := wel
  linarith
theorem wic
    {X : ℝ} (hX : 3 ≤ X) {Q : ℕ} (hQ : (Q : ℝ) ≤ X ^ ((1 : ℝ) / 50)) :
    ∑ q ∈ Finset.Ioc 0 Q, ∑ ψ : wa.wb.wc q,
      ‖wbk X q ψ.1‖ ≤
        wbX * X * Real.log X ^ 4 := by
  have hX2 : 2 ≤ X := by linarith
  have h_split := wjs X hX2 Q
  have h_vm := wle hX hQ
  have h_err := wia hX hQ
  calc
    ∑ q ∈ Finset.Ioc 0 Q, ∑ ψ : wa.wb.wc q,
      ‖wbk X q ψ.1‖ ≤
        2 * wbL ⌊3 * X⌋₊ Q +
          4 * (Q : ℝ) ^ 2 * Real.sqrt (3 * X) * Real.log (3 * X) := h_split
    _ ≤ 2 * ((48 * wbm) * X * Real.log X ^ 4) +
          16 * X * Real.log X ^ 4 := by linarith [h_vm, h_err]
    _ = wbX * X * Real.log X ^ 4 := by
      unfold wbX
      ring
theorem wjw (X : ℝ) {q : ℕ} (hq : 0 < q) :
    (∑ ψ ∈ Erdos1059.wbP q, ‖wbk X q ψ‖) =
      ∑ ψ : wa.wb.wc q, ‖wbk X q ψ.1‖ := by
  classical
  rw [Erdos1059.wjv hq]
theorem wjt (X : ℝ) (Q : ℕ) :
    (∑ q ∈ Finset.Ioc 0 Q, ∑ ψ ∈ Erdos1059.wbP q, ‖wbk X q ψ‖) =
      ∑ q ∈ Finset.Ioc 0 Q, ∑ ψ : wa.wb.wc q,
        ‖wbk X q ψ.1‖ := by
  apply Finset.sum_congr rfl
  intro q hq
  have hq_pos : 0 < q := (Finset.mem_Ioc.mp hq).1
  exact wjw X hq_pos
theorem wib
    {X : ℝ} (hX : 3 ≤ X) {Q : ℕ} (hQ : (Q : ℝ) ≤ X ^ ((1 : ℝ) / 50)) :
    ∑ q ∈ Finset.Ioc 0 Q, ∑ ψ ∈ Erdos1059.wbP q,
      ‖wbk X q ψ‖ ≤
        wbX * X * Real.log X ^ 4 := by
  rw [wjt]
  exact wic hX hQ
end Erdos1059.Analytic
end

open Erdos1059.Analytic in
theorem OMA.solution : OMA.R_Erdos1059_erdos_1059_R2.H1 :=
  ⟨wbX, whZ, fun _ hx _ hq =>
    wib hx hq⟩
