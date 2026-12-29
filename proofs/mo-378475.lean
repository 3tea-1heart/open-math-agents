import OMAStatements.S_mo_378475

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum TensorProduct

namespace OMA.S_mo_378475

variable {K : Type} [Field K] (E : E₂CohomologicalSpectralSequenceNat (ModuleCat.{0} K))

-- 第二页上的零项在以后各页仍为零。
private theorem zero_later (x : ℕ × ℕ) (hx : IsZero ((E.page 2).X x))
    (r : ℤ) (hr : 2 ≤ r) : IsZero ((E.page r hr).X x) := by
  induction r, hr using Int.leInduction with
  | base => exact hx
  | succ r hr ih =>
    have he : (E.page r hr).ExactAt x := HomologicalComplex.ExactAt.of_isZero ih
    exact he.isZero_homology.of_iso (E.iso r (r + 1) x rfl hr).symm

-- 若最高行上 (p,d) 右侧可能接收微分的列全为零，
-- 则该项在某页消失只能是因为它在第二页就为零。
private theorem top_row (p d : ℕ)
    (above : ∀ i j : ℕ, d < j → IsZero ((E.page 2).X (i, j)))
    (gap : ∀ i j : ℕ, p + 2 ≤ i → i ≤ p + d + 1 → IsZero ((E.page 2).X (i, j)))
    (r : ℤ) (hr : 2 ≤ r) :
    IsZero ((E.page r hr).X (p, d)) → IsZero ((E.page 2).X (p, d)) := by
  induction r, hr using Int.leInduction with
  | base => exact fun h => h
  | succ r hr ih =>
    intro h
    have incoming : ∀ x, (E.page r hr).d x (p, d) = 0 := by
      rintro ⟨i, j⟩
      by_cases rel : (ComplexShape.spectralSequenceNat (r, 1 - r)).Rel (i, j) (p, d)
      · simp only [ComplexShape.spectralSequenceNat_rel_iff] at rel
        exact (zero_later E _ (above i j (by omega)) r hr).eq_of_src _ _
      · exact (E.page r hr).shape _ _ rel
    have outgoing : ∀ x, (E.page r hr).d (p, d) x = 0 := by
      rintro ⟨i, j⟩
      by_cases rel : (ComplexShape.spectralSequenceNat (r, 1 - r)).Rel (p, d) (i, j)
      · simp only [ComplexShape.spectralSequenceNat_rel_iff] at rel
        exact (zero_later E _ (gap i j (by omega) (by omega)) r hr).eq_of_tgt _ _
      · exact (E.page r hr).shape _ _ rel
    have he := ((E.page r hr).exactAt_iff_isZero_homology (p, d)).mpr
      (h.of_iso (E.iso r (r + 1) (p, d) rfl hr))
    have hs := ((E.page r hr).exactAt_iff (p, d)).mp he
    exact ih (hs.isZero_X₂ (incoming _) (outgoing _))

-- 有限维直和的一组有限基只能用到有限多个次数。
private theorem no_embedding (H : ℕ → ModuleCat.{0} K)
    (unbounded : ∀ n : ℕ, ∃ p, n ≤ p ∧ Nontrivial (H p))
    (V : ModuleCat.{0} K) [FiniteDimensional K V]
    (f : (⨁ p : ℕ, (H p : Type)) →ₗ[K] V) : ¬ Function.Injective f := by
  classical
  intro inj
  have := FiniteDimensional.of_injective f inj
  let b := Module.finBasis K (⨁ p : ℕ, (H p : Type))
  let s : Finset ℕ := Finset.univ.biUnion fun i => (b i).support
  obtain ⟨p, hp, hne⟩ := unbounded (s.sup id + 1)
  have hps : p ∉ s := fun hm =>
    Nat.not_succ_le_self _ (hp.trans (Finset.le_sup (f := id) hm))
  have hz : DirectSum.component K ℕ (fun i => (H i : Type)) p = 0 := by
    apply b.ext
    intro i
    change (b i) p = 0
    by_contra h
    exact hps (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, DFinsupp.mem_support_iff.mpr h⟩)
  obtain ⟨x, hx⟩ := exists_ne (0 : H p)
  have he := LinearMap.congr_fun hz (DirectSum.lof K ℕ (fun i => (H i : Type)) p x)
  rw [DirectSum.component.lof_self, LinearMap.zero_apply] at he
  exact hx he

end OMA.S_mo_378475

open OMA.S_mo_378475

theorem OMA.solution : type_of% @OMA.S_mo_378475.main := by
  intro K _ H F d E hd hH hF htop page₂ vanishes
  have above (i j : ℕ) (hj : d < j) : IsZero ((E.page 2).X (i, j)) := by
    have := htop j hj
    have hz : IsZero (ModuleCat.of K (H i ⊗[K] F j)) :=
      ModuleCat.isZero_of_iff_subsingleton.mpr inferInstance
    exact hz.of_iso (page₂ i j).some
  have step (p : ℕ) (hp : Nontrivial (H p)) :
      ∃ i, p + 2 ≤ i ∧ i ≤ p + d + 1 ∧ Nontrivial (H i) := by
    by_contra hno
    have gap (i j : ℕ) (lo : p + 2 ≤ i) (hi : i ≤ p + d + 1) :
        IsZero ((E.page 2).X (i, j)) := by
      have : Subsingleton (H i) :=
        (subsingleton_or_nontrivial _).resolve_right fun h => hno ⟨i, lo, hi, h⟩
      have hz : IsZero (ModuleCat.of K (H i ⊗[K] F j)) :=
        ModuleCat.isZero_of_iff_subsingleton.mpr inferInstance
      exact hz.of_iso (page₂ i j).some
    obtain ⟨r, hr, hz⟩ := vanishes p d (by omega)
    have ht := (top_row E p d above gap r hr hz).of_iso (page₂ p d).some.symm
    exact (not_subsingleton_iff_nontrivial.mpr (inferInstance : Nontrivial (H p ⊗[K] F d)))
      (ModuleCat.isZero_of_iff_subsingleton.mp ht)
  have dense (n : ℕ) : ∃ p, n ≤ p ∧ p ≤ n + d ∧ Nontrivial (H p) := by
    induction n with
    | zero => exact ⟨0, le_rfl, Nat.zero_le _, hH⟩
    | succ n ih =>
      obtain ⟨p, lo, hi, hp⟩ := ih
      rcases lo.eq_or_lt with rfl | hlt
      · obtain ⟨i, hl, hu, h⟩ := step _ hp
        exact ⟨i, by omega, by omega, h⟩
      · exact ⟨p, hlt, by omega, hp⟩
  refine ⟨dense, no_embedding H ?_⟩
  intro n
  obtain ⟨p, lo, _, hp⟩ := dense n
  exact ⟨p, lo, hp⟩
