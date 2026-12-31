import OMAStatements.S_mo_250892_c2
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

namespace OMA.P_mo_250892_c2

open OMA.S_mo_250892_c2
open scoped ComplexOrder

private lemma eigDesc_congr {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) (k : Fin N) :
    eigDesc hA k = eigDesc hB k := by
  subst hAB
  rfl

private lemma eigDesc_diagonal_of_antitone {N : ℕ} (d : Fin N → ℝ) (hd : Antitone d)
    (hD : (Matrix.diagonal (fun i => (d i : ℂ))).IsHermitian) (k : Fin N) :
    eigDesc hD k = d k := by
  have hchar : (∏ i : Fin N, (Polynomial.X - Polynomial.C (hD.eigenvalues i : ℂ))) =
      ∏ i : Fin N, (Polynomial.X - Polynomial.C (d i : ℂ)) :=
    hD.charpoly_eq.symm.trans (Matrix.charpoly_diagonal (fun i => (d i : ℂ)))
  have hroots_eq :
      (Finset.univ.val.map fun i : Fin N => (hD.eigenvalues i : ℂ)) =
      (Finset.univ.val.map fun i : Fin N => (d i : ℂ)) := by
    have h1 := Polynomial.roots_multiset_prod_X_sub_C
      (Finset.univ.val.map fun i : Fin N => (hD.eigenvalues i : ℂ))
    have h2 := Polynomial.roots_multiset_prod_X_sub_C
      (Finset.univ.val.map fun i : Fin N => (d i : ℂ))
    rw [Multiset.map_map] at h1 h2
    change (∏ i : Fin N, (Polynomial.X - Polynomial.C (hD.eigenvalues i : ℂ))).roots = _ at h1
    change (∏ i : Fin N, (Polynomial.X - Polynomial.C (d i : ℂ))).roots = _ at h2
    rw [← h1, hchar, h2]
  have hre : (Finset.univ.val.map hD.eigenvalues) = (Finset.univ.val.map d) := by
    have h := congrArg (Multiset.map Complex.re) hroots_eq
    simpa [Multiset.map_map, Function.comp_def] using h
  let f : Fin N → ℝ := fun i => hD.eigenvalues (Tuple.sort hD.eigenvalues i)
  let g : Fin N → ℝ := fun i => d (Fin.rev i)
  have hf_mono : Monotone f := Tuple.monotone_sort hD.eigenvalues
  have hg_mono : Monotone g := fun i j hij => hd (Fin.rev_le_rev.mpr hij)
  have hperm : List.Perm (List.ofFn f) (List.ofFn g) := by
    rw [← Multiset.coe_eq_coe]
    have hof : ∀ (u : Fin N → ℝ), (List.ofFn u : Multiset ℝ) = Finset.univ.val.map u := by
      intro u
      rw [List.ofFn_eq_map]
      rfl
    have hperm_s : ∀ (σ : Equiv.Perm (Fin N)) (u : Fin N → ℝ),
        Finset.univ.val.map (u ∘ σ) = Finset.univ.val.map u := by
      intro σ u
      rw [← Multiset.map_map]
      congr 1
      have hmap : Finset.univ.map σ.toEmbedding = Finset.univ := by
        ext x; simp
      exact congrArg Finset.val hmap
    rw [hof f, hof g]
    change Finset.univ.val.map (hD.eigenvalues ∘ Tuple.sort hD.eigenvalues) =
      Finset.univ.val.map (d ∘ Fin.revPerm)
    rw [hperm_s (Tuple.sort hD.eigenvalues) hD.eigenvalues, hperm_s Fin.revPerm d, hre]
  have hf_pw : (List.ofFn f).Pairwise (· ≤ ·) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      simp only [List.getElem_ofFn]
      exact hf_mono (Fin.mk_le_mk.mpr (le_of_lt hij))
  have hg_pw : (List.ofFn g).Pairwise (· ≤ ·) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      simp only [List.getElem_ofFn]
      exact hg_mono (Fin.mk_le_mk.mpr (le_of_lt hij))
  have hlist : List.ofFn f = List.ofFn g :=
    hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hf_pw hg_pw
  have hfg : f (Fin.rev k) = g (Fin.rev k) :=
    congrFun (List.ofFn_inj.mp hlist) (Fin.rev k)
  simpa [eigDesc, f, g, Fin.rev_rev] using hfg

private def d4 : Fin 4 → ℝ := ![4, 3, 2, 1]
private def d8 : Fin 4 → ℝ := ![8, 6, 4, 2]

private lemma d4_antitone : Antitone d4 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [d4] <;> norm_num

private lemma d8_antitone : Antitone d8 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [d8] <;> norm_num

private def q2Mat : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![(1 : ℂ), 1, -1, -1]

private lemma q2Mat_mem_unitary : q2Mat ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [q2Mat, Matrix.mul_apply, Fin.sum_univ_four]

end OMA.P_mo_250892_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250892_c2.main) := by
  open OMA.P_mo_250892_c2 OMA.S_mo_250892_c2 in
  open scoped ComplexOrder in
  intro hmain
  let A : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal (fun i => (d4 i : ℂ))
  have hA : A.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> simp [d4]
  let Q₁ : Matrix.unitaryGroup (Fin 4) ℂ := 1
  let Q₂ : Matrix.unitaryGroup (Fin 4) ℂ := ⟨q2Mat, q2Mat_mem_unitary⟩
  have hQA : A = Q₁.1 * Matrix.diagonal (fun i => (d4 i : ℂ)) * Q₁.1.conjTranspose := by
    simp [A, Q₁]
  have hQB : A = Q₂.1 * Matrix.diagonal (fun i => (d4 i : ℂ)) * Q₂.1.conjTranspose := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Q₂, q2Mat, d4, Matrix.mul_apply, Fin.sum_univ_four]
  have htr : (Q₁.1 * Q₂.1.conjTranspose).trace = 0 := by
    simp [Q₁, Q₂, q2Mat, Matrix.trace, Matrix.diag, Fin.sum_univ_four]
  have heq := hmain 4 (by decide) A A hA hA Q₁ Q₂ d4 d4 d4_antitone d4_antitone hQA hQB htr
  have hsum : A + A = Matrix.diagonal (fun i => (d8 i : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, d4, d8] <;> norm_num
  have hD4 : (Matrix.diagonal (fun i => (d4 i : ℂ))).IsHermitian := hA.isHermitian
  have hD8 : (Matrix.diagonal (fun i => (d8 i : ℂ))).IsHermitian := hsum ▸ (hA.add hA).isHermitian
  have hA0 : eigDesc hA.isHermitian ⟨0, by omega⟩ = 4 := by
    rw [eigDesc_congr (rfl : A = Matrix.diagonal (fun i => (d4 i : ℂ))) hA.isHermitian hD4,
      eigDesc_diagonal_of_antitone d4 d4_antitone hD4]
    rfl
  have hA3 : eigDesc hA.isHermitian ⟨3, by omega⟩ = 1 := by
    rw [eigDesc_congr (rfl : A = Matrix.diagonal (fun i => (d4 i : ℂ))) hA.isHermitian hD4,
      eigDesc_diagonal_of_antitone d4 d4_antitone hD4]
    rfl
  have hAA0 : eigDesc (hA.add hA).isHermitian ⟨0, by omega⟩ = 8 := by
    rw [eigDesc_congr hsum (hA.add hA).isHermitian hD8,
      eigDesc_diagonal_of_antitone d8 d8_antitone hD8]
    rfl
  have hAA1 : eigDesc (hA.add hA).isHermitian ⟨1, by omega⟩ = 6 := by
    rw [eigDesc_congr hsum (hA.add hA).isHermitian hD8,
      eigDesc_diagonal_of_antitone d8 d8_antitone hD8]
    rfl
  simp only [show (4 - 1 : ℕ) = 3 from rfl] at heq
  rw [hAA0, hAA1, hA0, hA3] at heq
  norm_num at heq
