import OMAReductions.R_NLSCritical_NLS_apriori_R2_H4_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2ba958218c85945e8a19307aa663f5479b57b7b2/reductions/NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2ba958218c85945e8a19307aa663f5479b57b7b2/reductions/NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3.R1.H4.R1.H1.R1.lean

/-! 长时间 Strichartz 估计和能量守恒分别只用一个证明，由它们同时推出两类级联不可能。 -/
namespace OMA.R_NLSCritical_NLS_apriori_R2_H4_R1_H2_R1

open MeasureTheory Set FourierTransform NLSCritical

def H1 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3)
  let e : Fin 3 → R3 := fun j => EuclideanSpace.single j 1
  let φ : R3 → ℝ := fun ξ => Real.smoothTransition ((4 - ‖ξ‖ ^ 2) / 3)
  let Pdy : ℤ → (R3 → ℂ) → R3 → ℂ := fun k g => fourierInv (fun ξ =>
    ((φ (((2 : ℝ) ^ k)⁻¹ • ξ) - φ (((2 : ℝ) ^ (k - 1))⁻¹ • ξ) : ℝ) : ℂ) * fourier g ξ)
  ∀ E > (0 : ℝ), ∀ R : ℝ → ℝ, (∀ η > (0 : ℝ), 1 ≤ R η) →
    ∃ η_L > (0 : ℝ), ∃ C_L > (0 : ℝ),
      ∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l,
        ∀ a b : ℝ, -l ≤ a → a < b → b ≤ l →
        ∀ N : ℝ → ℝ, ContinuousOn N (Icc a b) → ∀ N₀ > (0 : ℝ), (∀ t ∈ Icc a b, N₀ ≤ N t) →
          (4 / 5) * E ≤ energy (s.u 0) → energy (s.u 0) ≤ (6 / 5) * E →
          (∀ t ∈ Icc (-l) l, energy (s.u t) = energy (s.u 0)) →
          (∀ η ≥ η_L, ∀ t ∈ Icc a b, ∃ x : R3,
            (∫ y in {y | R η / N t ≤ ‖y - x‖},
              ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (e j)‖ ^ 2) + (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
            (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖}, ‖ξ‖ ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2 ≤ η)) →
          ∀ n : ℤ,
            (∀ S : Finset ℤ, (∀ k ∈ S, k ≤ n) →
              ∑ k ∈ S, ∑ j : Fin 3, ∫ t in Icc a b,
                (∫ y : R3, ‖fderiv ℝ (Pdy k (s.u t)) y (e j)‖ ^ 6) ^ (1 / 3 : ℝ) ≤
                C_L * (1 + ((2 : ℝ) ^ n) ^ 3 * ∫ t in Icc a b, (N t)⁻¹)) ∧
            (∀ S : Finset ℤ, ∀ hS : S.Nonempty, (∀ k ∈ S, n ≤ k) →
              ((2 : ℝ) ^ n) ^ 3 * ∫ t in Icc a b,
                S.sup' hS (fun k => ((2 : ℝ) ^ k) ^ (-5 / 4 : ℝ) *
                  (∫ y : R3, ‖Pdy k (s.u t) y‖ ^ 8) ^ (1 / 4 : ℝ)) ≤
                C_L * (1 + ((2 : ℝ) ^ n) ^ 3 * ∫ t in Icc a b, (N t)⁻¹))

def H2 : Prop :=
  ∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l, ∀ t ∈ Icc (-l) l, energy (s.u t) = energy (s.u 0)

def H3 : Prop :=
  (let R3:=EuclideanSpace ℝ (Fin 3);
   let e:Fin 3→R3:=fun j=>EuclideanSpace.single j 1;
   let φ:R3→ℝ:=fun ξ=>Real.smoothTransition ((4-‖ξ‖^2)/3);
   let Pdy:ℤ→(R3→ℂ)→R3→ℂ:=fun k g=>fourierInv (fun ξ=>((φ (((2:ℝ)^k)⁻¹•ξ)-φ (((2:ℝ)^(k-1))⁻¹•ξ):ℝ):ℂ)*fourier g ξ);
   ∀ E>(0:ℝ),∀ R:ℝ→ℝ,(∀ η>(0:ℝ),1≤R η)→∃ η_L>(0:ℝ),∃ C_L>(0:ℝ),∀ l>(0:ℝ),∀ s:LocalSchwartzSolution l,∀ a b:ℝ, -l≤a→a < b→b≤l→
    ∀ N:ℝ→ℝ,ContinuousOn N (Icc a b)→∀ N₀>(0:ℝ),(∀ t∈Icc a b,N₀≤N t)→(4/5)*E≤energy (s.u 0)→energy (s.u 0)≤(6/5)*E→(∀ t∈Icc (-l) l,energy (s.u t)=energy (s.u 0))→
    (∀ η≥η_L,∀ t∈Icc a b,∃ x:R3,(∫ y in {y | R η/N t≤‖y-x‖},((1/2)*(∑ j:Fin 3,‖fderiv ℝ (s.u t) y (e j)‖^2)+(1/6)*‖s.u t y‖^6)≤η)∧
     (∫ ξ in {ξ | ‖ξ‖≤N t/R η∨R η*N t≤‖ξ‖},‖ξ‖^2*‖fourier (s.u t) ξ‖^2≤η))→
    ∀ n:ℤ,(∀ S:Finset ℤ,(∀ k∈S,k≤n)→∑ k∈S,∑ j:Fin 3,∫ t in Icc a b,(∫ y:R3,‖fderiv ℝ (Pdy k (s.u t)) y (e j)‖^6)^(1/3:ℝ)≤C_L*(1+((2:ℝ)^n)^3*∫ t in Icc a b,(N t)⁻¹))∧
    (∀ S:Finset ℤ,∀ hS:S.Nonempty,(∀ k∈S,n≤k)→((2:ℝ)^n)^3*∫ t in Icc a b,S.sup' hS (fun k=>((2:ℝ)^k)^(-5/4:ℝ)*(∫ y:R3,‖Pdy k (s.u t) y‖^8)^(1/4:ℝ))≤C_L*(1+((2:ℝ)^n)^3*∫ t in Icc a b,(N t)⁻¹))) →
  (∀ l>(0:ℝ),∀ s:LocalSchwartzSolution l,∀ t∈Icc (-l) l,energy (s.u t)=energy (s.u 0)) →
  let R3 := EuclideanSpace ℝ (Fin 3)
  let e : Fin 3 → R3 := fun j => EuclideanSpace.single j 1
  ∀ E:ℝ,0 < E→∀ R:ℝ→ℝ,(∀ η>0,1≤R η)→¬ (∀ η₀>0,∀ K:ℝ,∃ l>0,∃ s:LocalSchwartzSolution l,∃ a b:ℝ, -l≤a∧a < b∧b≤l∧
    ∃ N:ℝ→ℝ,ContinuousOn N (Icc a b)∧∃ N₀>0,(∀ t∈Icc a b,N₀≤N t)∧(4/5)*E≤energy (s.u 0)∧energy (s.u 0)≤(6/5)*E∧K≤N₀^3*∫ t in Icc a b,(N t)⁻¹∧
    ∀ η≥η₀,∀ t∈Icc a b,∃ x:R3,(∫ y in {y | R η/N t≤‖y-x‖},((1/2)*(∑ j:Fin 3,‖fderiv ℝ (s.u t) y (e j)‖^2)+(1/6)*‖s.u t y‖^6)≤η)∧
     (∫ ξ in {ξ | ‖ξ‖≤N t/R η∨R η*N t≤‖ξ‖},‖ξ‖^2*‖fourier (s.u t) ξ‖^2≤η))

def H4 : Prop :=
  (let R3:=EuclideanSpace ℝ (Fin 3);
   let e:Fin 3→R3:=fun j=>EuclideanSpace.single j 1;
   let φ:R3→ℝ:=fun ξ=>Real.smoothTransition ((4-‖ξ‖^2)/3);
   let Pdy:ℤ→(R3→ℂ)→R3→ℂ:=fun k g=>fourierInv (fun ξ=>((φ (((2:ℝ)^k)⁻¹•ξ)-φ (((2:ℝ)^(k-1))⁻¹•ξ):ℝ):ℂ)*fourier g ξ);
   ∀ E>(0:ℝ),∀ R:ℝ→ℝ,(∀ η>(0:ℝ),1≤R η)→∃ η_L>(0:ℝ),∃ C_L>(0:ℝ),∀ l>(0:ℝ),∀ s:LocalSchwartzSolution l,∀ a b:ℝ, -l≤a→a < b→b≤l→
    ∀ N:ℝ→ℝ,ContinuousOn N (Icc a b)→∀ N₀>(0:ℝ),(∀ t∈Icc a b,N₀≤N t)→(4/5)*E≤energy (s.u 0)→energy (s.u 0)≤(6/5)*E→(∀ t∈Icc (-l) l,energy (s.u t)=energy (s.u 0))→
    (∀ η≥η_L,∀ t∈Icc a b,∃ x:R3,(∫ y in {y | R η/N t≤‖y-x‖},((1/2)*(∑ j:Fin 3,‖fderiv ℝ (s.u t) y (e j)‖^2)+(1/6)*‖s.u t y‖^6)≤η)∧
     (∫ ξ in {ξ | ‖ξ‖≤N t/R η∨R η*N t≤‖ξ‖},‖ξ‖^2*‖fourier (s.u t) ξ‖^2≤η))→
    ∀ n:ℤ,(∀ S:Finset ℤ,(∀ k∈S,k≤n)→∑ k∈S,∑ j:Fin 3,∫ t in Icc a b,(∫ y:R3,‖fderiv ℝ (Pdy k (s.u t)) y (e j)‖^6)^(1/3:ℝ)≤C_L*(1+((2:ℝ)^n)^3*∫ t in Icc a b,(N t)⁻¹))∧
    (∀ S:Finset ℤ,∀ hS:S.Nonempty,(∀ k∈S,n≤k)→((2:ℝ)^n)^3*∫ t in Icc a b,S.sup' hS (fun k=>((2:ℝ)^k)^(-5/4:ℝ)*(∫ y:R3,‖Pdy k (s.u t) y‖^8)^(1/4:ℝ))≤C_L*(1+((2:ℝ)^n)^3*∫ t in Icc a b,(N t)⁻¹))) →
  (∀ l>(0:ℝ),∀ s:LocalSchwartzSolution l,∀ t∈Icc (-l) l,energy (s.u t)=energy (s.u 0)) →
  let R3 := EuclideanSpace ℝ (Fin 3)
  let e : Fin 3 → R3 := fun j => EuclideanSpace.single j 1
  ∀ E:ℝ,0 < E→∀ R:ℝ→ℝ,(∀ η>0,1≤R η)→∀ K₁>0,¬ (∀ η₀>0,∀ L:ℝ,∃ l>0,∃ s:LocalSchwartzSolution l,∃ a t₀ b:ℝ, -l≤a∧a < t₀∧t₀ < b∧b≤l∧
    ∃ N:ℝ→ℝ,ContinuousOn N (Icc a b)∧∃ N₀>0,(∀ t∈Icc a b,N₀≤N t)∧(4/5)*E≤energy (s.u 0)∧energy (s.u 0)≤(6/5)*E∧N t₀≤Real.exp 1*N₀∧L≤∫ t in Icc a t₀,N t^2∧L≤∫ t in Icc t₀ b,N t^2∧N₀^3*∫ t in Icc a b,(N t)⁻¹≤K₁∧
    ∀ η≥η₀,∀ t∈Icc a b,∃ x:R3,(∫ y in {y | R η/N t≤‖y-x‖},((1/2)*(∑ j:Fin 3,‖fderiv ℝ (s.u t) y (e j)‖^2)+(1/6)*‖s.u t y‖^6)≤η)∧
     (∫ ξ in {ξ | ‖ξ‖≤N t/R η∨R η*N t≤‖ξ‖},‖ξ‖^2*‖fourier (s.u t) ξ‖^2≤η))

theorem main : H1 → H2 → H3 → H4 → OMA.R_NLSCritical_NLS_apriori_R2_H4_R1.H2 :=
  fun lt en slow rapid => ⟨slow lt en, rapid lt en⟩

end OMA.R_NLSCritical_NLS_apriori_R2_H4_R1_H2_R1
