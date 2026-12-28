import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @drdedge

-- Source: https://github.com/drdedge/open-math-agents/blob/1deb5052715f09f8c13cf6eaab430d3a527170fd/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.lean

/-!
# Residual representations over a prescribed finite quotient

For each finite set of primes choose a reduction preserving a prescribed
nonzero coefficient. Frobenius on the kernel has both eigenvalues equal
to one, so trace and determinant descend to the prescribed group after
semisimplification. The finite systems then give a single complex point
with all the required characteristic polynomials.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup NumberField
open scoped Classical ModularForm MatrixGroups

def H1 : Prop :=
  ∀ M T : ℕ, 0 < M → 3 ∣ M → 0 < T →
    ∀ f : CuspForm ((Gamma1 M).map (mapGL ℝ)) 1,
    (∀ γ ∈ Gamma0 M,
      (f : ℍ → ℂ) ∣[(1 : ℤ)] (mapGL ℝ γ) =
        (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) • (f : ℍ → ℂ)) →
    (qExpansion 1 f).coeff 1 = 1 →
    (∀ p : ℕ, p.Prime → ¬ p ∣ T → ∀ n : ℕ,
      (qExpansion 1 f).coeff (p*n) +
        (if p % 3 = 1 then (1 : ℂ) else -1) *
          (if p ∣ n then (qExpansion 1 f).coeff (n / p) else 0) =
        (qExpansion 1 f).coeff p * (qExpansion 1 f).coeff n) →
    ∃ (A : Subring ℂ) (a : ℕ → A) (U : ℕ),
    (∀ p : ℕ, p.Prime → U < p → (a p : ℂ) = (qExpansion 1 f).coeff p) ∧
    ∀ b : A, b ≠ 0 → ∀ X : ℕ,
    ∃ (k : Type) (_ : Field k) (φ : A →+* k), φ b ≠ 0 ∧
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E)
      (V : ℕ) (R : Gal(E/ℚ) →* Matrix (Fin 2) (Fin 2) k),
      ∀ p : ℕ, p.Prime → U < p → p ≤ X ∨ V < p → ∀ Q : Ideal (𝓞 E),
        Q.IsMaximal → Q.LiesOver (Ideal.span {(p : ℤ)}) →
        ∀ σ : Gal(E/ℚ), IsArithFrobAt ℤ σ Q →
          (R σ).trace = φ (a p) ∧
          (R σ).det = if p % 3 = 1 then (1 : k) else -1

def H2 : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (σ : Gal(E/ℚ)) (B : ℕ), ∃ p : ℕ, p.Prime ∧ B < p ∧
    ∃ Q : Ideal (𝓞 E), Q.IsMaximal ∧ Q.LiesOver (Ideal.span {(p : ℤ)}) ∧
      IsArithFrobAt ℤ σ Q

def H3 : Prop :=
  ∀ (D : Type) [Group D] [Finite D] (A : Subring ℂ)
    (a d : ℕ → A) (test : ℕ → D → Prop),
    (∀ b : A, b ≠ 0 → ∀ X : ℕ,
     ∃ (k : Type) (_ : Field k) (φ : A →+* k), φ b ≠ 0 ∧
     ∃ (G : Type) (_ : Group G) (_ : Finite G)
       (π : G →* D) (R : G →* Matrix (Fin 2) (Fin 2) k),
       Function.Surjective π ∧
       (∀ g, π g = 1 → (R g).trace = 2 ∧ (R g).det = 1) ∧
       ∀ p ≤ X, ∀ h, test p h → ∃ g, π g = h ∧
         (R g).trace = φ (a p) ∧ (R g).det = φ (d p)) →
    ∃ S : D →* Matrix (Fin 2) (Fin 2) ℂ,
    ∀ p h, test p h → (S h).trace = (a p : ℂ) ∧ (S h).det = (d p : ℂ)

def H4 : Prop :=
  ∀ (L : Subfield ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (δ : (L ≃ₐ[ℚ] L) → ℂ),
    (∃ hs3 : Complex.I * (Real.sqrt 3 : ℂ) ∈ L,
      ∀ σ : L ≃ₐ[ℚ] L,
        (σ ⟨Complex.I * (Real.sqrt 3 : ℂ), hs3⟩ : ℂ) =
          δ σ * (Complex.I * (Real.sqrt 3 : ℂ))) →
    ∃ B : ℕ, ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E],
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsGalois ℚ F)
      (π : Gal(F/ℚ) →* Gal(L/ℚ)) (ι : Gal(F/ℚ) →* Gal(E/ℚ)),
      Function.Surjective π ∧ ∀ p : ℕ, p.Prime → B < p →
      let low := fun σ : Gal(L/ℚ) =>
        ∃ P : Ideal (integralClosure ℤ L), P.IsMaximal ∧
          ((p : ℤ) : integralClosure ℤ L) ∈ P ∧
          (∀ τ : Gal(L/ℚ),
            (∀ x : integralClosure ℤ L,
              ∃ y : integralClosure ℤ L, (y : L) = τ (x : L) ∧ y - x ∈ P) → τ = 1) ∧
          (∀ x : integralClosure ℤ L,
            ∃ y : integralClosure ℤ L, (y : L) = σ (x : L) ∧ y - x ^ p ∈ P)
      let obs := fun σ : Gal(E/ℚ) =>
        ∃ Q : Ideal (𝓞 E), Q.IsMaximal ∧ Q.LiesOver (Ideal.span {(p : ℤ)}) ∧
          IsArithFrobAt ℤ σ Q
      (∀ (τ : Gal(F/ℚ)) (Q : Ideal (𝓞 F)), Q.IsMaximal →
        Q.LiesOver (Ideal.span {(p : ℤ)}) → IsArithFrobAt ℤ τ Q →
          low (π τ) ∧ obs (ι τ) ∧ δ (π τ) = if p % 3 = 1 then (1 : ℂ) else -1) ∧
      (∀ σ, low σ → ∃ τ, π τ = σ ∧ obs (ι τ))

set_option maxHeartbeats 1300000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro attach density descend common L _ _ δ H t M T hd ht hM h3 hT f hslash hnorm hrec
  dsimp only
  intro hhit
  letI : NumberField L := ⟨⟩
  obtain ⟨A,a,U,ha,hr⟩ := attach M T hM h3 hT f hslash hnorm hrec
  obtain ⟨B,hB⟩ := common L δ hd
  let C := B + U + T
  let d : ℕ → A := fun p => if p % 3 = 1 then 1 else -1
  let low := fun (p : ℕ) (σ : Gal(L/ℚ)) =>
    ∃ P : Ideal (integralClosure ℤ L), P.IsMaximal ∧
      ((p : ℤ) : integralClosure ℤ L) ∈ P ∧
      (∀ τ : Gal(L/ℚ),
        (∀ x : integralClosure ℤ L,
          ∃ y : integralClosure ℤ L, (y : L) = τ (x : L) ∧ y - x ∈ P) → τ = 1) ∧
      (∀ x : integralClosure ℤ L,
        ∃ y : integralClosure ℤ L, (y : L) = σ (x : L) ∧ y - x ^ p ∈ P)
  let test := fun (p : ℕ) (σ : Gal(L/ℚ)) => p.Prime ∧ C < p ∧ low p σ
  have hvalue (p : ℕ) (h : H) (ho : test p h.val) : (a p : ℂ) = t h := by
    obtain ⟨hp,hpC,P,hP,hpP,hi,hf⟩ := ho
    have hn : ¬ p ∣ T := fun e => by
      have := Nat.le_of_dvd hT e
      unfold C at hpC
      omega
    exact (ha p hp (by unfold C at hpC; omega)).trans (hhit p hp hn P hP hpP hi h hf)
  have hδ : δ 1 = 1 := by
    obtain ⟨hs,h⟩ := hd
    have hn : Complex.I * (Real.sqrt 3 : ℂ) ≠ 0 := by
      exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.2 (by norm_num)).ne')
    apply mul_right_cancel₀ hn
    rw [one_mul]
    exact (h 1).symm
  have occur (σ : Gal(L/ℚ)) :
      ∃ p, test p σ ∧ δ σ = (d p : ℂ) := by
    obtain ⟨F,_,_,_,π,ι,hπ,hj⟩ := hB L
    obtain ⟨g,rfl⟩ := hπ σ
    obtain ⟨p,hp,hc,Q,hQ,hqp,hf⟩ := density F g C
    obtain ⟨hl,_,he⟩ := (hj p hp (by unfold C at hc; omega)).1 g Q hQ hqp hf
    refine ⟨p,⟨hp,hc,hl⟩,he.trans ?_⟩
    unfold d
    split <;> simp
  have models : ∀ b : A, b ≠ 0 → ∀ X : ℕ,
     ∃ (k : Type) (_ : Field k) (φ : A →+* k), φ b ≠ 0 ∧
     ∃ (G : Type) (_ : Group G) (_ : Finite G)
       (π : G →* Gal(L/ℚ)) (R : G →* Matrix (Fin 2) (Fin 2) k),
       Function.Surjective π ∧
       (∀ g, π g = 1 → (R g).trace = 2 ∧ (R g).det = 1) ∧
       ∀ p ≤ X, ∀ h, test p h → ∃ g, π g = h ∧
         (R g).trace = φ (a p) ∧ (R g).det = φ (d p) := by
    intro b hb X
    obtain ⟨k,_,φ,hφ,E,_,_,_,V,R,hR⟩ := hr b hb X
    obtain ⟨F,_,_,_,π,ι,hπ,hj⟩ := hB E
    refine ⟨k,inferInstance,φ,hφ,Gal(F/ℚ),inferInstance,inferInstance,π,R.comp ι,hπ,?_,?_⟩
    · intro g hg
      obtain ⟨p,hp,hc,Q,hQ,hqp,hf⟩ := density F g (C + V)
      unfold C at hc
      obtain ⟨hl,⟨J,hJ,hpj,hj'⟩,he⟩ := (hj p hp (by omega)).1 g Q hQ hqp hf
      obtain ⟨htr,hdet⟩ := hR p hp (by omega) (Or.inr (by omega)) J hJ hpj (ι g) hj'
      change low p (π g) at hl
      rw [hg] at hl he
      have ha' : a p = 2 := by
        apply Subtype.ext
        change A.subtype (a p) = A.subtype 2
        rw [map_ofNat]
        exact (hvalue p 1 ⟨hp,by unfold C; omega,hl⟩).trans ht
      have hp3 : p % 3 = 1 := by
        by_contra hn
        rw [hδ,if_neg hn] at he
        norm_num at he
      rw [ha',map_ofNat] at htr
      rw [if_pos hp3] at hdet
      exact ⟨htr,hdet⟩
    · intro p hpX σ ho
      obtain ⟨hp,hc,hl⟩ := ho
      unfold C at hc
      obtain ⟨g,hg,J,hJ,hpj,hj'⟩ := (hj p hp (by omega)).2 σ hl
      obtain ⟨htr,hdet⟩ := hR p hp (by omega) (Or.inl hpX) J hJ hpj (ι g) hj'
      refine ⟨g,hg,htr,hdet.trans ?_⟩
      unfold d
      split <;> simp
  obtain ⟨S,hS⟩ := descend _ A a d test models
  refine ⟨C.factorial,Nat.factorial_pos _,S,?_,?_,?_⟩
  · intro σ
    obtain ⟨p,ho,he⟩ := occur σ
    exact he.trans (hS p σ ho).2.symm
  · intro h
    obtain ⟨p,ho,_⟩ := occur h.val
    exact (hS p h.val ho).1.trans (hvalue p h ho)
  · intro p hp hgood P hP hpp hunr σ hσ
    have hc : C < p := lt_of_not_ge fun h => hgood (Nat.dvd_factorial hp.pos h)
    exact (ha p hp (by unfold C at hc; omega)).symm.trans
      (hS p σ.val ⟨hp,hc,P,hP,hpp,hunr,hσ⟩).1.symm

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
