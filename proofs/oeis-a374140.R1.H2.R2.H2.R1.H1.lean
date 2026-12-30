import OMAReductions.R_oeis_a374140_R1_H2_R2_H2_R1

/-
Copyright 2026 ordinarybob.

Licensed under the Apache License, Version 2.0 (the 'License');
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an 'AS IS' BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# Proof of oeis-a374140.R1.H2.R2.H2.R1.H1

Credit: @ordinarybob

Proves symmetry, concentration, and Lipschitz stability of the permanent cofactors `G i j`
of a symmetric doubly stochastic matrix `X` of size `n ≥ 2^56` with entries in `[1/(4n^2), 64/n]`
and pairwise row overlap `∑ j, min (X i j) (X k j) ≥ 1/128`.

Using scaled `r`-cofactors `cof X I J = ∑_{σ : σ(I) ⊆ J} ∏_{t ∉ I} X t (σ t)`, the exact
Laplace expansion `(r + 1) * cof X I J = ∑_{l ∉ I} X l k * cof X (insert l I) (insert k J)`
yields a one-step ratio contraction `ε_r ≤ 128 r / n + (255 / 256) ε_{r + 1}` for single-index
variations. Starting from the elementary base ratio `1 + 256 n` at depth `T = 768 (log₂ n + 1) + 2`
and unwinding down to `r = 1, 2` gives `ε₁, ε₂ ≤ 2^24 / n`, from which all three conclusions
follow directly.
-/

-- Credit: @ordinarybob

open Finset Matrix

namespace PermanentCofactor

private def cof {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (I J : Finset (Fin n)) : ℝ :=
  ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => ∀ i ∈ I, σ i ∈ J),
    ∏ t ∈ Finset.univ \ I, X t (σ t)

private lemma perm_maps_iff_inv {n : ℕ} (I J : Finset (Fin n)) (hcard : I.card = J.card)
    (σ : Equiv.Perm (Fin n)) :
    (∀ i ∈ I, σ i ∈ J) ↔ (∀ j ∈ J, σ.symm j ∈ I) := by
  have hfwd : ∀ (A B : Finset (Fin n)), A.card = B.card →
      ∀ (e : Equiv.Perm (Fin n)), (∀ a ∈ A, e a ∈ B) → (∀ b ∈ B, e.symm b ∈ A) := by
    intro A B hAB e he
    have hsub : A.image e ⊆ B := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      exact he a ha
    have heq : A.image e = B :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ e.injective, hAB])
    intro b hb
    rw [← heq] at hb
    obtain ⟨a, ha, hba⟩ := Finset.mem_image.mp hb
    rw [← hba, Equiv.symm_apply_apply]
    exact ha
  exact ⟨hfwd I J hcard σ, hfwd J I hcard.symm σ.symm⟩

private lemma perm_maps_sdiff {n : ℕ} (I J : Finset (Fin n)) (hcard : I.card = J.card)
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ i ∈ I, σ i ∈ J) (t : Fin n) :
    t ∈ Finset.univ \ I ↔ σ t ∈ Finset.univ \ J := by
  have hinv := (perm_maps_iff_inv I J hcard σ).mp hσ
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · intro ht hJ
    have := hinv (σ t) hJ
    rw [Equiv.symm_apply_apply] at this
    exact ht this
  · intro hJ ht
    exact hJ (hσ t ht)

private lemma cof_empty {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (hsym : ∀ i j, X i j = X j i) :
    cof X ∅ ∅ = X.permanent := by
  unfold cof Matrix.permanent
  have hfilt : ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun σ => ∀ i ∈ (∅ : Finset (Fin n)), σ i ∈ (∅ : Finset (Fin n)))) = Finset.univ := by
    ext σ; simp
  rw [hfilt, Finset.sdiff_empty]
  refine Finset.sum_congr rfl fun σ _ => ?_
  refine Finset.prod_congr rfl fun t _ => ?_
  exact hsym t (σ t)

private lemma cof_singleton {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    cof X {i} {j} = ∑ σ : Equiv.Perm (Fin n) with σ i = j, ∏ k ∈ Finset.univ.erase i, X k (σ k) := by
  unfold cof
  rw [Finset.sdiff_singleton_eq_erase]
  congr 1
  ext σ
  simp

private lemma cof_pos {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (hpos : ∀ i j, 0 < X i j)
    (I J : Finset (Fin n)) (hcard : I.card = J.card) :
    0 < cof X I J := by
  classical
  have hc1 : Fintype.card {x : Fin n // x ∈ I} = Fintype.card {y : Fin n // y ∈ J} := by
    simpa only [Fintype.card_coe] using hcard
  have hc2 : Fintype.card {x : Fin n // x ∉ I} = Fintype.card {y : Fin n // y ∉ J} := by
    have hI : Fintype.card {x : Fin n // x ∉ I} = Iᶜ.card := by
      rw [Fintype.card_subtype]
      congr 1; ext x; simp
    have hJ : Fintype.card {y : Fin n // y ∉ J} = Jᶜ.card := by
      rw [Fintype.card_subtype]
      congr 1; ext y; simp
    rw [hI, hJ, Finset.card_compl, Finset.card_compl, hcard]
  let e₁ : {x : Fin n // x ∈ I} ≃ {y : Fin n // y ∈ J} := Fintype.equivOfCardEq hc1
  let e₂ : {x : Fin n // x ∉ I} ≃ {y : Fin n // y ∉ J} := Fintype.equivOfCardEq hc2
  let σ₀ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ I)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ J)))
  have hσ₀ : ∀ i ∈ I, σ₀ i ∈ J := by
    intro i hi
    have h1 : (Equiv.sumCompl (· ∈ I)).symm i = Sum.inl ⟨i, hi⟩ := by
      apply (Equiv.sumCompl (· ∈ I)).injective
      simp
    simp only [σ₀, Equiv.trans_apply, h1, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.sumCompl_apply_inl]
    exact (e₁ ⟨i, hi⟩).2
  unfold cof
  apply Finset.sum_pos
  · intro σ _
    exact Finset.prod_pos fun t _ => hpos t (σ t)
  · exact ⟨σ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ₀⟩⟩

private lemma cof_symm {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (hsym : ∀ i j, X i j = X j i)
    (I J : Finset (Fin n)) (hcard : I.card = J.card) :
    cof X I J = cof X J I := by
  unfold cof
  refine Finset.sum_bij (fun σ _ => σ.symm) ?_ ?_ ?_ ?_
  · intro σ hσ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (perm_maps_iff_inv I J hcard σ).mp (Finset.mem_filter.mp hσ).2⟩
  · intro σ₁ _ σ₂ _ h
    exact Equiv.symm_bijective.injective h
  · intro τ hτ
    refine ⟨τ.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Equiv.symm_symm τ⟩
    exact (perm_maps_iff_inv J I hcard.symm τ).mp (Finset.mem_filter.mp hτ).2
  · intro σ hσ
    have hm := (Finset.mem_filter.mp hσ).2
    refine Finset.prod_bij (fun t _ => σ t) ?_ ?_ ?_ ?_
    · intro t ht
      exact (perm_maps_sdiff I J hcard σ hm t).mp ht
    · intro t₁ _ t₂ _ h
      exact σ.injective h
    · intro u hu
      refine ⟨σ.symm u, ?_, Equiv.apply_symm_apply σ u⟩
      have := (perm_maps_sdiff I J hcard σ hm (σ.symm u)).mpr
      rw [Equiv.apply_symm_apply] at this
      exact this hu
    · intro t _
      rw [Equiv.symm_apply_apply, hsym]

private lemma cof_expand {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (I J : Finset (Fin n)) (hcard : I.card = J.card) (k : Fin n) (hk : k ∉ J) :
    ((I.card + 1 : ℕ) : ℝ) * cof X I J =
      ∑ l ∈ Finset.univ \ I, X l k * cof X (insert l I) (insert k J) := by
  classical
  let S := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => ∀ i ∈ I, σ i ∈ J)
  let T (l : Fin n) := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
    (fun τ => ∀ i ∈ insert l I, τ i ∈ insert k J)
  let LHS_set : Finset (Equiv.Perm (Fin n) × Fin n) :=
    S.biUnion fun σ => (insert (σ.symm k) I).image fun i₀ => (σ, i₀)
  let RHS_set : Finset (Fin n × Equiv.Perm (Fin n)) :=
    (Finset.univ \ I).biUnion fun l => (T l).image fun τ => (l, τ)
  have hσ_k : ∀ σ ∈ S, σ.symm k ∉ I := by
    intro σ hσ hmem
    have h1 := (Finset.mem_filter.mp hσ).2 (σ.symm k) hmem
    rw [Equiv.apply_symm_apply] at h1
    exact hk h1
  have hlhs : ((I.card + 1 : ℕ) : ℝ) * cof X I J =
      ∑ p ∈ LHS_set, ∏ t ∈ Finset.univ \ I, X t (p.1 t) := by
    unfold cof
    rw [Finset.mul_sum]
    have hdisj : Set.PairwiseDisjoint (S : Set (Equiv.Perm (Fin n)))
        (fun σ => (insert (σ.symm k) I).image fun i₀ => (σ, i₀)) := by
      intro σ₁ _ σ₂ _ hne
      exact Finset.disjoint_left.mpr fun p hp1 hp2 => by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2
        exact hne (Prod.mk.inj heq).1.symm
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
    dsimp only
    rw [Finset.sum_const, Finset.card_insert_of_notMem (hσ_k σ hσ), nsmul_eq_mul]
  have hrhs : ∑ l ∈ Finset.univ \ I, X l k * cof X (insert l I) (insert k J) =
      ∑ q ∈ RHS_set, X q.1 k * ∏ t ∈ Finset.univ \ insert q.1 I, X t (q.2 t) := by
    have hdisj : Set.PairwiseDisjoint ((Finset.univ \ I : Finset (Fin n)) : Set (Fin n))
        (fun l => (T l).image fun τ => (l, τ)) := by
      intro l₁ _ l₂ _ hne
      exact Finset.disjoint_left.mpr fun q hq1 hq2 => by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hq1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hq2
        exact hne (Prod.mk.inj heq).1.symm
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold cof
    rw [Finset.mul_sum]
    rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
  rw [hlhs, hrhs]
  refine Finset.sum_bij (fun p _ => (p.1.symm k, p.1 * Equiv.swap p.2 (p.1.symm k))) ?_ ?_ ?_ ?_
  · rintro ⟨σ, i₀⟩ hp
    obtain ⟨σ', hσ', hp'⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨i₀', hi₀', heq⟩ := Finset.mem_image.mp hp'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq.symm
    have hlI : σ.symm k ∉ I := hσ_k σ hσ'
    refine Finset.mem_biUnion.mpr ⟨σ.symm k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hlI⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨σ * Equiv.swap i₀ (σ.symm k), ?_, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro x hx
    have hsw : Equiv.swap i₀ (σ.symm k) x ∈ insert (σ.symm k) I := by
      rcases eq_or_ne x i₀ with rfl | hxi
      · rw [Equiv.swap_apply_left]; exact Finset.mem_insert_self _ _
      · rcases eq_or_ne x (σ.symm k) with rfl | hxk
        · rw [Equiv.swap_apply_right]; exact hi₀'
        · rw [Equiv.swap_apply_of_ne_of_ne hxi hxk]; exact hx
    change σ (Equiv.swap i₀ (σ.symm k) x) ∈ insert k J
    rcases Finset.mem_insert.mp hsw with he | he
    · rw [he, Equiv.apply_symm_apply]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem ((Finset.mem_filter.mp hσ').2 _ he)
  · rintro ⟨σ₁, i₁⟩ hp₁ ⟨σ₂, i₂⟩ hp₂ heq
    obtain ⟨_, hσ₁, hp₁'⟩ := Finset.mem_biUnion.mp hp₁
    obtain ⟨_, hi₁, heq₁⟩ := Finset.mem_image.mp hp₁'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq₁.symm
    obtain ⟨_, hσ₂, hp₂'⟩ := Finset.mem_biUnion.mp hp₂
    obtain ⟨_, hi₂, heq₂⟩ := Finset.mem_image.mp hp₂'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq₂.symm
    obtain ⟨hl_eq, hτ_eq⟩ := Prod.mk.inj heq
    have hi_eq : i₁ = i₂ := by
      have h1 : (σ₁ * Equiv.swap i₁ (σ₁.symm k)) i₁ = k := by
        change σ₁ (Equiv.swap i₁ (σ₁.symm k) i₁) = k
        rw [Equiv.swap_apply_left, Equiv.apply_symm_apply]
      have h2 : (σ₂ * Equiv.swap i₂ (σ₂.symm k)) i₂ = k := by
        change σ₂ (Equiv.swap i₂ (σ₂.symm k) i₂) = k
        rw [Equiv.swap_apply_left, Equiv.apply_symm_apply]
      rw [hτ_eq] at h1
      exact (σ₂ * Equiv.swap i₂ (σ₂.symm k)).injective (h1.trans h2.symm)
    subst hi_eq
    have hσ_eq : σ₁ = σ₂ := by
      have hsw : Equiv.swap i₁ (σ₁.symm k) = Equiv.swap i₁ (σ₂.symm k) := by rw [hl_eq]
      rw [hsw] at hτ_eq
      exact mul_right_cancel hτ_eq
    subst hσ_eq
    rfl
  · rintro ⟨l, τ⟩ hq
    obtain ⟨l', hl', hq'⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨τ', hτ', heq⟩ := Finset.mem_image.mp hq'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq.symm
    have hlI : l ∉ I := (Finset.mem_sdiff.mp hl').2
    have hcard' : (insert l I).card = (insert k J).card := by
      rw [Finset.card_insert_of_notMem hlI, Finset.card_insert_of_notMem hk, hcard]
    have hτ_map := (Finset.mem_filter.mp hτ').2
    have hi₀_mem : τ.symm k ∈ insert l I :=
      (perm_maps_iff_inv _ _ hcard' τ).mp hτ_map k (Finset.mem_insert_self _ _)
    let i₀ := τ.symm k
    let σ := τ * Equiv.swap i₀ l
    have hσ_l : σ l = k := by
      change τ (Equiv.swap i₀ l l) = k
      rw [Equiv.swap_apply_right]
      exact Equiv.apply_symm_apply τ k
    have hσ_symm_k : σ.symm k = l := by
      rw [← hσ_l, Equiv.symm_apply_apply]
    have hσ_S : σ ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro i hi
      have hsw : Equiv.swap i₀ l i ∈ insert l I := by
        rcases eq_or_ne i i₀ with rfl | h1
        · rw [Equiv.swap_apply_left]; exact Finset.mem_insert_self _ _
        · rcases eq_or_ne i l with rfl | h2
          · exact absurd hi hlI
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact Finset.mem_insert_of_mem hi
      have hmem : σ i ∈ insert k J := hτ_map _ hsw
      rcases Finset.mem_insert.mp hmem with hki | hji
      · exfalso
        have hli : i = l := σ.injective (hki.trans hσ_l.symm)
        exact hlI (hli ▸ hi)
      · exact hji
    refine ⟨(σ, i₀), ?_, ?_⟩
    · refine Finset.mem_biUnion.mpr ⟨σ, hσ_S, ?_⟩
      refine Finset.mem_image.mpr ⟨i₀, ?_, rfl⟩
      rwa [hσ_symm_k]
    · refine Prod.ext hσ_symm_k ?_
      dsimp only [σ]
      rw [hσ_symm_k, mul_assoc, Equiv.swap_mul_self, mul_one]
  · rintro ⟨σ, i₀⟩ hp
    obtain ⟨_, hσ, hp'⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨_, hi₀, heq⟩ := Finset.mem_image.mp hp'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq.symm
    have hlI : σ.symm k ∉ I := hσ_k σ hσ
    have hl_mem : σ.symm k ∈ Finset.univ \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hlI⟩
    have hprod_split :
        ∏ t ∈ Finset.univ \ I, X t (σ t) =
          X (σ.symm k) (σ (σ.symm k)) * ∏ t ∈ (Finset.univ \ I).erase (σ.symm k), X t (σ t) :=
      (Finset.mul_prod_erase (Finset.univ \ I) (fun t => X t (σ t)) hl_mem).symm
    rw [hprod_split, Equiv.apply_symm_apply]
    have hsdiff : (Finset.univ \ I).erase (σ.symm k) = Finset.univ \ insert (σ.symm k) I := by
      ext t; simp [and_comm]
    rw [hsdiff]
    congr 1
    refine Finset.prod_congr rfl fun t ht => ?_
    have ht_not : t ∉ insert (σ.symm k) I := (Finset.mem_sdiff.mp ht).2
    have ht1 : t ≠ i₀ := fun h => ht_not (h ▸ hi₀)
    have ht2 : t ≠ σ.symm k := fun h => ht_not (h ▸ Finset.mem_insert_self _ _)
    change X t (σ t) = X t (σ (Equiv.swap i₀ (σ.symm k) t))
    rw [Equiv.swap_apply_of_ne_of_ne ht1 ht2]

private lemma cof_base_ratio {n : ℕ} (hn : 1 ≤ n) (X : Matrix (Fin n) (Fin n) ℝ)
    (hlo : ∀ i j, 1 / (4 * (n : ℝ) ^ 2) ≤ X i j) (hhi : ∀ i j, X i j ≤ 64 / (n : ℝ))
    (I J₀ : Finset (Fin n)) (hcard : I.card = J₀.card + 1)
    (j k : Fin n) (hj : j ∉ J₀) (hk : k ∉ J₀) :
    cof X I (insert k J₀) ≤ (256 * (n : ℝ)) * cof X I (insert j J₀) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : ∀ a b, 0 < X a b := fun a b => lt_of_lt_of_le (by positivity) (hlo a b)
  by_cases hjk : j = k
  · subst hjk
    have hcpos : 0 < cof X I (insert j J₀) :=
      cof_pos X hpos I (insert j J₀) (by rw [Finset.card_insert_of_notMem hj, hcard])
    have h256 : (1 : ℝ) ≤ 256 * (n : ℝ) := by linarith
    nlinarith
  · unfold cof
    rw [Finset.mul_sum]
    have hbij :
        ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun σ => ∀ i ∈ I, σ i ∈ insert k J₀),
          ((256 * (n : ℝ)) * ∏ t ∈ Finset.univ \ I, X t ((Equiv.swap j k * σ) t)) =
        ∑ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun τ => ∀ i ∈ I, τ i ∈ insert j J₀),
          ((256 * (n : ℝ)) * ∏ t ∈ Finset.univ \ I, X t (τ t)) := by
      refine Finset.sum_bij (fun σ _ => Equiv.swap j k * σ) ?_ ?_ ?_ ?_
      · intro σ hσ
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro i hi
        have hmem := (Finset.mem_filter.mp hσ).2 i hi
        change Equiv.swap j k (σ i) ∈ insert j J₀
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · rw [h1, Equiv.swap_apply_right]; exact Finset.mem_insert_self _ _
        · have hne1 : σ i ≠ j := fun h => hj (h ▸ h2)
          have hne2 : σ i ≠ k := fun h => hk (h ▸ h2)
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          exact Finset.mem_insert_of_mem h2
      · intro σ₁ _ σ₂ _ h
        exact mul_left_cancel h
      · intro τ hτ
        refine ⟨Equiv.swap j k * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · intro i hi
          have hmem := (Finset.mem_filter.mp hτ).2 i hi
          change Equiv.swap j k (τ i) ∈ insert k J₀
          rcases Finset.mem_insert.mp hmem with h1 | h2
          · rw [h1, Equiv.swap_apply_left]; exact Finset.mem_insert_self _ _
          · have hne1 : τ i ≠ j := fun h => hj (h ▸ h2)
            have hne2 : τ i ≠ k := fun h => hk (h ▸ h2)
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
            exact Finset.mem_insert_of_mem h2
        · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
      · intro _ _; rfl
    rw [← hbij]
    refine Finset.sum_le_sum fun σ hσ => ?_
    have hσ_map := (Finset.mem_filter.mp hσ).2
    have hcard_k : I.card = (insert k J₀).card := by
      rw [Finset.card_insert_of_notMem hk, hcard]
    have hj_not : j ∉ insert k J₀ := by
      simp [hj, hjk]
    have hl_mem : σ.symm j ∈ Finset.univ \ I := by
      rw [perm_maps_sdiff I (insert k J₀) hcard_k σ hσ_map]
      rw [Equiv.apply_symm_apply]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj_not⟩
    have h1 := (Finset.mul_prod_erase (Finset.univ \ I) (fun t => X t (σ t)) hl_mem).symm
    have h2 := (Finset.mul_prod_erase (Finset.univ \ I)
      (fun t => X t ((Equiv.swap j k * σ) t)) hl_mem).symm
    rw [h1, h2]
    have hrest :
        ∏ t ∈ (Finset.univ \ I).erase (σ.symm j), X t (σ t) =
          ∏ t ∈ (Finset.univ \ I).erase (σ.symm j), X t ((Equiv.swap j k * σ) t) := by
      refine Finset.prod_congr rfl fun t ht => ?_
      have ht_ne : t ≠ σ.symm j := (Finset.mem_erase.mp ht).1
      have hst_ne_j : σ t ≠ j := fun h => ht_ne (by rw [← h, Equiv.symm_apply_apply])
      have hst_sdiff : σ t ∈ Finset.univ \ insert k J₀ :=
        (perm_maps_sdiff I (insert k J₀) hcard_k σ hσ_map t).mp (Finset.mem_erase.mp ht).2
      have hst_ne_k : σ t ≠ k := fun h =>
        (Finset.mem_sdiff.mp hst_sdiff).2 (h ▸ Finset.mem_insert_self _ _)
      change X t (σ t) = X t (Equiv.swap j k (σ t))
      rw [Equiv.swap_apply_of_ne_of_ne hst_ne_j hst_ne_k]
    rw [hrest, ← mul_assoc]
    have hprod_nn : 0 ≤ ∏ t ∈ (Finset.univ \ I).erase (σ.symm j), X t ((Equiv.swap j k * σ) t) :=
      Finset.prod_nonneg fun t _ => le_of_lt (hpos t _)
    refine mul_le_mul_of_nonneg_right ?_ hprod_nn
    have hA : X (σ.symm j) (σ (σ.symm j)) ≤ 64 / (n : ℝ) := hhi _ _
    have hB : 1 / (4 * (n : ℝ) ^ 2) ≤ X (σ.symm j) ((Equiv.swap j k * σ) (σ.symm j)) := hlo _ _
    have heq : 256 * (n : ℝ) * (1 / (4 * (n : ℝ) ^ 2)) = 64 / (n : ℝ) := by
      field_simp [ne_of_gt hn_pos]
      ring
    calc
      X (σ.symm j) (σ (σ.symm j)) ≤ 64 / (n : ℝ) := hA
      _ = 256 * (n : ℝ) * (1 / (4 * (n : ℝ) ^ 2)) := heq.symm
      _ ≤ 256 * (n : ℝ) * X (σ.symm j) ((Equiv.swap j k * σ) (σ.symm j)) :=
          mul_le_mul_of_nonneg_left hB (by positivity)

private lemma cof_step_ratio {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (hsym : ∀ i j, X i j = X j i) (hrow : ∀ i, ∑ j, X i j = 1)
    (hpos : ∀ i j, 0 < X i j) (hhi : ∀ i j, X i j ≤ 64 / (n : ℝ))
    (hov : ∀ i k, 1 / 128 ≤ ∑ j, min (X i j) (X k j))
    (r : ℕ) (hr1 : 1 ≤ r) (hrn : r < n) (hsmall : 64 * (r : ℝ) / (n : ℝ) ≤ 1 / 512)
    (ε : ℝ) (hε : 0 ≤ ε)
    (ih : ∀ (I' J₀' : Finset (Fin n)), I'.card = r + 1 → J₀'.card = r →
      ∀ a b : Fin n, a ∉ J₀' → b ∉ J₀' →
        cof X I' (insert a J₀') ≤ (1 + ε) * cof X I' (insert b J₀')) :
    ∀ (I J₀ : Finset (Fin n)), I.card = r → J₀.card = r - 1 →
      ∀ j k : Fin n, j ∉ J₀ → k ∉ J₀ →
        cof X I (insert k J₀) ≤
          (1 + (128 * (r : ℝ) / (n : ℝ) + (255 / 256 : ℝ) * ε)) * cof X I (insert j J₀) := by
  intro I J₀ hI hJ₀ j k hj hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcol : ∀ c, ∑ l, X l c = 1 := fun c => by
    simpa only [hsym] using hrow c
  have hcard_k : I.card = (insert k J₀).card := by
    rw [Finset.card_insert_of_notMem hk, hI, hJ₀]; omega
  have hcard_j : I.card = (insert j J₀).card := by
    rw [Finset.card_insert_of_notMem hj, hI, hJ₀]; omega
  by_cases hjk : j = k
  · subst hjk
    have hcpos : 0 < cof X I (insert j J₀) := cof_pos X hpos I (insert j J₀) hcard_j
    have hadd : 0 ≤ 128 * (r : ℝ) / (n : ℝ) + (255 / 256 : ℝ) * ε := by positivity
    nlinarith
  · have hj_not : j ∉ insert k J₀ := by simp [hj, hjk]
    have hk_not : k ∉ insert j J₀ := by simp [hk, Ne.symm hjk]
    have hexp_k := cof_expand X I (insert k J₀) hcard_k j hj_not
    have hexp_j := cof_expand X I (insert j J₀) hcard_j k hk_not
    let J' : Finset (Fin n) := insert j (insert k J₀)
    have hJ'_eq : insert k (insert j J₀) = J' := Finset.insert_comm k j J₀
    rw [hJ'_eq] at hexp_j
    have hJ'_card : J'.card = r + 1 := by
      dsimp only [J']
      rw [Finset.card_insert_of_notMem hj_not, Finset.card_insert_of_notMem hk, hJ₀]
      omega
    let P : Fin n → ℝ := fun l => cof X (insert l I) J'
    have hne : (Finset.univ \ I).Nonempty := by
      have hcard_sdiff : (Finset.univ \ I).card = n - r := by
        rw [← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin, hI]
      exact Finset.card_pos.mp (by omega)
    obtain ⟨l₀, hl₀_mem, hl₀_min⟩ := Finset.exists_min_image (Finset.univ \ I) P hne
    let m := P l₀
    have hl₀_notI : l₀ ∉ I := (Finset.mem_sdiff.mp hl₀_mem).2
    have hm_pos : 0 < m := by
      dsimp only [m, P]
      exact cof_pos X hpos (insert l₀ I) J' (by rw [Finset.card_insert_of_notMem hl₀_notI, hI, hJ'_card])
    have hP_bounds : ∀ l ∈ Finset.univ \ I, m ≤ P l ∧ P l ≤ (1 + ε) * m := by
      intro l hl
      refine ⟨hl₀_min l hl, ?_⟩
      have hl_notI : l ∉ I := (Finset.mem_sdiff.mp hl).2
      have hc_l : (insert l I).card = J'.card := by
        rw [Finset.card_insert_of_notMem hl_notI, hI, hJ'_card]
      have hc_l₀ : (insert l₀ I).card = J'.card := by
        rw [Finset.card_insert_of_notMem hl₀_notI, hI, hJ'_card]
      dsimp only [P, m]
      rw [cof_symm X hsym (insert l I) J' hc_l, cof_symm X hsym (insert l₀ I) J' hc_l₀]
      exact ih J' I hJ'_card hI l l₀ hl_notI hl₀_notI
    let w : Fin n → ℝ := fun l => min (X l j) (X l k)
    let a : Fin n → ℝ := fun l => X l j - w l
    let b : Fin n → ℝ := fun l => X l k - w l
    have ha_nn : ∀ l, 0 ≤ a l := fun l => sub_nonneg.mpr (min_le_left _ _)
    have hb_nn : ∀ l, 0 ≤ b l := fun l => sub_nonneg.mpr (min_le_right _ _)
    let A : ℝ := ∑ l ∈ Finset.univ \ I, a l
    let B : ℝ := ∑ l ∈ Finset.univ \ I, b l
    let α : ℝ := ∑ l ∈ Finset.univ \ I, w l
    let num : ℝ := ∑ l ∈ Finset.univ \ I, X l j * P l
    let den : ℝ := ∑ l ∈ Finset.univ \ I, X l k * P l
    have hnum_sub_den : num - den ≤ (A - B + A * ε) * m := by
      have hdiff : num - den = ∑ l ∈ Finset.univ \ I, a l * P l - ∑ l ∈ Finset.univ \ I, b l * P l := by
        dsimp only [num, den, a, b]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
      have hA_ub : ∑ l ∈ Finset.univ \ I, a l * P l ≤ A * ((1 + ε) * m) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (hP_bounds l hl).2 (ha_nn l)
      have hB_lb : B * m ≤ ∑ l ∈ Finset.univ \ I, b l * P l := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (hP_bounds l hl).1 (hb_nn l)
      linarith
    have hden_lb : (α + B) * m ≤ den := by
      have hsum_k : α + B = ∑ l ∈ Finset.univ \ I, X l k := by
        dsimp only [α, B, b]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hsum_k, Finset.sum_mul]
      exact Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (hP_bounds l hl).1 (le_of_lt (hpos l k))
    have hsum_I_bound : ∀ c : Fin n, ∑ l ∈ I, X l c ≤ 64 * (r : ℝ) / (n : ℝ) := by
      intro c
      calc
        ∑ l ∈ I, X l c ≤ ∑ _l ∈ I, (64 / (n : ℝ)) := Finset.sum_le_sum fun l _ => hhi l c
        _ = (r : ℝ) * (64 / (n : ℝ)) := by rw [Finset.sum_const, hI, nsmul_eq_mul]
        _ = 64 * (r : ℝ) / (n : ℝ) := by ring
    have hsum_sdiff : ∀ c : Fin n, ∑ l ∈ Finset.univ \ I, X l c = 1 - ∑ l ∈ I, X l c := by
      intro c
      have hsplit := Finset.sum_sdiff (Finset.subset_univ I) (f := fun l => X l c)
      rw [hcol c] at hsplit
      linarith
    have hαB : 1 - 64 * (r : ℝ) / (n : ℝ) ≤ α + B := by
      have hsum_k : α + B = ∑ l ∈ Finset.univ \ I, X l k := by
        dsimp only [α, B, b]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hsum_k, hsum_sdiff k]
      linarith [hsum_I_bound k]
    have hαA : α + A ≤ 1 := by
      have hsum_j : α + A = ∑ l ∈ Finset.univ \ I, X l j := by
        dsimp only [α, A, a]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hsum_j, hsum_sdiff j]
      have hnn : 0 ≤ ∑ l ∈ I, X l j := Finset.sum_nonneg fun l _ => le_of_lt (hpos l j)
      linarith
    have hAB_diff : A - B ≤ 64 * (r : ℝ) / (n : ℝ) := by
      have h1 : A - B = ∑ l ∈ Finset.univ \ I, X l j - ∑ l ∈ Finset.univ \ I, X l k := by
        dsimp only [A, B, a, b]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [h1, hsum_sdiff j, hsum_sdiff k]
      have hnn : 0 ≤ ∑ l ∈ I, X l j := Finset.sum_nonneg fun l _ => le_of_lt (hpos l j)
      linarith [hsum_I_bound k]
    have hα_lb : 1 / 128 - 64 * (r : ℝ) / (n : ℝ) ≤ α := by
      have htot : 1 / 128 ≤ ∑ l : Fin n, w l := by
        have h := hov j k
        have heq : ∑ l : Fin n, min (X j l) (X k l) = ∑ l : Fin n, w l :=
          Finset.sum_congr rfl fun l _ => by dsimp only [w]; rw [hsym j l, hsym k l]
        linarith
      have hsplit := Finset.sum_sdiff (Finset.subset_univ I) (f := w)
      have hI_w : ∑ l ∈ I, w l ≤ 64 * (r : ℝ) / (n : ℝ) := by
        calc
          ∑ l ∈ I, w l ≤ ∑ l ∈ I, X l j := Finset.sum_le_sum fun l _ => min_le_left _ _
          _ ≤ 64 * (r : ℝ) / (n : ℝ) := hsum_I_bound j
      linarith
    have hA_ub : A ≤ 1 - 1 / 128 + 64 * (r : ℝ) / (n : ℝ) := by linarith
    have hcoeff : A - B + A * ε ≤
        (128 * (r : ℝ) / (n : ℝ) + (255 / 256 : ℝ) * ε) * (α + B) := by
      have h1 : A - B ≤ (128 * (r : ℝ) / (n : ℝ)) * (α + B) := by
        have hhalf : (1 / 2 : ℝ) ≤ α + B := by linarith
        have h2 : 64 * (r : ℝ) / (n : ℝ) ≤ (128 * (r : ℝ) / (n : ℝ)) * (α + B) := by
          calc
            64 * (r : ℝ) / (n : ℝ) = (128 * (r : ℝ) / (n : ℝ)) * (1 / 2) := by ring
            _ ≤ (128 * (r : ℝ) / (n : ℝ)) * (α + B) :=
                mul_le_mul_of_nonneg_left hhalf (by positivity)
        linarith
      have h2 : A ≤ (255 / 256 : ℝ) * (α + B) := by linarith
      have h3 : A * ε ≤ ((255 / 256 : ℝ) * ε) * (α + B) := by
        have := mul_le_mul_of_nonneg_right h2 hε
        linarith
      linarith
    have hnum_le : num ≤ (1 + (128 * (r : ℝ) / (n : ℝ) + (255 / 256 : ℝ) * ε)) * den := by
      have h1 : num - den ≤ (128 * (r : ℝ) / (n : ℝ) + (255 / 256 : ℝ) * ε) * ((α + B) * m) := by
        have := mul_le_mul_of_nonneg_right hcoeff (le_of_lt hm_pos)
        linarith
      have h2 : (128 * (r : ℝ) / (n : ℝ) + (255 / 256 : ℝ) * ε) * ((α + B) * m) ≤
          (128 * (r : ℝ) / (n : ℝ) + (255 / 256 : ℝ) * ε) * den :=
        mul_le_mul_of_nonneg_left hden_lb (by positivity)
      linarith
    have hr1_pos : (0 : ℝ) < ((I.card + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hscaled : ((I.card + 1 : ℕ) : ℝ) * cof X I (insert k J₀) ≤
        ((I.card + 1 : ℕ) : ℝ) *
          ((1 + (128 * (r : ℝ) / (n : ℝ) + (255 / 256 : ℝ) * ε)) * cof X I (insert j J₀)) := by
      have hre : ((I.card + 1 : ℕ) : ℝ) *
          ((1 + (128 * (r : ℝ) / (n : ℝ) + (255 / 256 : ℝ) * ε)) * cof X I (insert j J₀)) =
          (1 + (128 * (r : ℝ) / (n : ℝ) + (255 / 256 : ℝ) * ε)) *
            (((I.card + 1 : ℕ) : ℝ) * cof X I (insert j J₀)) := by ring
      rw [hre, hexp_k, hexp_j]
      exact hnum_le
    exact le_of_mul_le_mul_left hscaled hr1_pos

private lemma pow_255_div_256_le_half : (255 / 256 : ℝ) ^ 256 ≤ 1 / 2 := by
  have hbern : (1 : ℝ) + (256 : ℕ) * (1 / 255 : ℝ) ≤ (1 + 1 / 255 : ℝ) ^ 256 :=
    one_add_mul_le_pow (by norm_num) 256
  have hgt : (2 : ℝ) ≤ (256 / 255 : ℝ) ^ 256 := by
    have heq : (1 + 1 / 255 : ℝ) = 256 / 255 := by norm_num
    rw [heq] at hbern
    norm_num at hbern
    linarith
  have hinv : ((256 / 255 : ℝ) ^ 256)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hgt
  have hpow : (255 / 256 : ℝ) ^ 256 = ((256 / 255 : ℝ) ^ 256)⁻¹ := by
    rw [← inv_pow]
    norm_num
  rw [hpow]
  linarith

private lemma log_linear_le_pow (m : ℕ) (hm : 56 ≤ m) :
    32768 * (768 * (m + 1) + 2) ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hbig : 32768 * 768 ≤ 2 ^ k :=
      le_trans (by norm_num : 32768 * 768 ≤ 2 ^ 56) (Nat.pow_le_pow_right (by norm_num) hk)
    calc
      32768 * (768 * (k + 1 + 1) + 2)
          = 32768 * (768 * (k + 1) + 2) + 32768 * 768 := by ring
      _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add ih hbig
      _ = 2 ^ (k + 1) := by rw [pow_succ]; ring

private lemma cof_ratio_small {n : ℕ} (hn : 2 ^ 56 ≤ n) (X : Matrix (Fin n) (Fin n) ℝ)
    (hsym : ∀ i j, X i j = X j i) (hrow : ∀ i, ∑ j, X i j = 1)
    (hlo : ∀ i j, 1 / (4 * (n : ℝ) ^ 2) ≤ X i j) (hhi : ∀ i j, X i j ≤ 64 / (n : ℝ))
    (hov : ∀ i k, 1 / 128 ≤ ∑ j, min (X i j) (X k j)) :
    (∀ (I J₀ : Finset (Fin n)), I.card = 1 → J₀.card = 0 →
      ∀ j k : Fin n, j ∉ J₀ → k ∉ J₀ →
        cof X I (insert k J₀) ≤ (1 + 2 ^ 24 / (n : ℝ)) * cof X I (insert j J₀)) ∧
    (∀ (I J₀ : Finset (Fin n)), I.card = 2 → J₀.card = 1 →
      ∀ j k : Fin n, j ∉ J₀ → k ∉ J₀ →
        cof X I (insert k J₀) ≤ (1 + 2 ^ 24 / (n : ℝ)) * cof X I (insert j J₀)) := by
  have hn_ge256 : 256 ≤ n := le_trans (by norm_num : 256 ≤ 2 ^ 56) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos : ∀ i j, 0 < X i j := fun i j => lt_of_lt_of_le (by positivity) (hlo i j)
  let m : ℕ := Nat.log 2 n
  have hm56 : 56 ≤ m := by
    have h1 : Nat.log 2 (2 ^ 56) ≤ Nat.log 2 n := Nat.log_mono_right hn
    rwa [Nat.log_pow (by norm_num)] at h1
  have hpow_le : 2 ^ m ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  let T : ℕ := 768 * (m + 1) + 2
  have hT_small : 32768 * T ≤ n := le_trans (log_linear_le_pow m hm56) hpow_le
  have hT_lt_n : T < n := by omega
  let B : ℕ → ℝ := fun r =>
    (2 ^ 15 : ℝ) * ((r : ℝ) + 256) / (n : ℝ) + (256 * (n : ℝ)) * (255 / 256 : ℝ) ^ (T - r)
  have hB_nn : ∀ r, 0 ≤ B r := fun r => by dsimp only [B]; positivity
  have hdesc : ∀ d : ℕ, d < T →
      ∀ (I J₀ : Finset (Fin n)), I.card = T - d → J₀.card = T - d - 1 →
        ∀ j k : Fin n, j ∉ J₀ → k ∉ J₀ →
          cof X I (insert k J₀) ≤ (1 + B (T - d)) * cof X I (insert j J₀) := by
    intro d
    induction d with
    | zero =>
      intro _ I J₀ hI hJ₀ j k hj hk
      have hbase := cof_base_ratio (by omega) X hlo hhi I J₀ (by omega) j k hj hk
      have hcard_j : I.card = (insert j J₀).card := by
        rw [Finset.card_insert_of_notMem hj]; omega
      have hcpos : 0 < cof X I (insert j J₀) := cof_pos X hpos I (insert j J₀) hcard_j
      have hB_ge : 256 * (n : ℝ) ≤ 1 + B (T - 0) := by
        dsimp only [B]
        simp only [Nat.sub_zero, Nat.sub_self, pow_zero, mul_one]
        have hnn : 0 ≤ (2 ^ 15 : ℝ) * ((T : ℝ) + 256) / (n : ℝ) := by positivity
        linarith
      exact le_trans hbase (mul_le_mul_of_nonneg_right hB_ge (le_of_lt hcpos))
    | succ d ih =>
      intro hd I J₀ hI hJ₀ j k hj hk
      let r := T - (d + 1)
      have hr1 : 1 ≤ r := by omega
      have hrn : r < n := by omega
      have hTd : T - d = r + 1 := by omega
      have hsmall : 64 * (r : ℝ) / (n : ℝ) ≤ 1 / 512 := by
        have hnat : 32768 * r ≤ n := by
          have : r ≤ T := by omega
          exact le_trans (Nat.mul_le_mul_left 32768 this) hT_small
        have hreal : (32768 : ℝ) * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
        rw [div_le_iff₀ hn_pos]
        linarith
      have hih' : ∀ (I' J₀' : Finset (Fin n)), I'.card = r + 1 → J₀'.card = r →
          ∀ a b : Fin n, a ∉ J₀' → b ∉ J₀' →
            cof X I' (insert a J₀') ≤ (1 + B (r + 1)) * cof X I' (insert b J₀') := by
        intro I' J₀' hI' hJ₀' a b ha hb
        rw [← hTd]
        exact ih (by omega) I' J₀' (by omega) (by omega) b a hb ha
      have hstep := cof_step_ratio X hsym hrow hpos hhi hov r hr1 hrn hsmall (B (r + 1))
        (hB_nn (r + 1)) hih' I J₀ hI hJ₀ j k hj hk
      have hB_step : 128 * (r : ℝ) / (n : ℝ) + (255 / 256 : ℝ) * B (r + 1) ≤ B r := by
        dsimp only [B]
        have hexp : T - r = (T - (r + 1)) + 1 := by omega
        have hpow : (255 / 256 : ℝ) ^ (T - r) =
            (255 / 256 : ℝ) ^ (T - (r + 1)) * (255 / 256 : ℝ) := by
          rw [hexp, pow_succ]
        rw [hpow]
        have hexp_eq :
            (255 / 256 : ℝ) * ((256 * (n : ℝ)) * (255 / 256 : ℝ) ^ (T - (r + 1))) =
              (256 * (n : ℝ)) * ((255 / 256 : ℝ) ^ (T - (r + 1)) * (255 / 256 : ℝ)) := by ring
        have hlin : 128 * (r : ℝ) / (n : ℝ) +
            (255 / 256 : ℝ) * ((2 ^ 15 : ℝ) * (((r + 1 : ℕ) : ℝ) + 256) / (n : ℝ)) ≤
            (2 ^ 15 : ℝ) * ((r : ℝ) + 256) / (n : ℝ) := by
          rw [Nat.cast_add, Nat.cast_one]
          have hdiff : (2 ^ 15 : ℝ) * ((r : ℝ) + 256) / (n : ℝ) -
              (128 * (r : ℝ) / (n : ℝ) +
                (255 / 256 : ℝ) * ((2 ^ 15 : ℝ) * ((r : ℝ) + 1 + 256) / (n : ℝ))) =
              128 / (n : ℝ) := by
            field_simp [ne_of_gt hn_pos]
            ring
          have hnn : (0 : ℝ) ≤ 128 / (n : ℝ) := by positivity
          linarith
        linarith
      have hcard_j : I.card = (insert j J₀).card := by
        rw [Finset.card_insert_of_notMem hj]; omega
      have hcpos : 0 < cof X I (insert j J₀) := cof_pos X hpos I (insert j J₀) hcard_j
      exact le_trans hstep (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hcpos))
  have htail : (256 * (n : ℝ)) * (255 / 256 : ℝ) ^ (T - 2) ≤ 1 / (n : ℝ) := by
    have hT2 : T - 2 = 256 * (3 * (m + 1)) := by dsimp only [T]; omega
    rw [hT2, pow_mul]
    have h1 : ((255 / 256 : ℝ) ^ 256) ^ (3 * (m + 1)) ≤ (1 / 2 : ℝ) ^ (3 * (m + 1)) :=
      pow_le_pow_left₀ (by positivity) pow_255_div_256_le_half _
    have h2 : (1 / 2 : ℝ) ^ (3 * (m + 1)) = 1 / (((2 : ℝ) ^ (m + 1)) ^ 3) := by
      rw [_root_.one_div_pow, mul_comm 3 (m + 1), pow_mul]
    have h3 : (n : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast le_of_lt hlt_pow
    have h4 : (n : ℝ) ^ 3 ≤ ((2 : ℝ) ^ (m + 1)) ^ 3 := pow_le_pow_left₀ (le_of_lt hn_pos) h3 3
    have h5 : 1 / (((2 : ℝ) ^ (m + 1)) ^ 3) ≤ 1 / ((n : ℝ) ^ 3) :=
      one_div_le_one_div_of_le (by positivity) h4
    have h6 : (256 * (n : ℝ)) * (1 / ((n : ℝ) ^ 3)) ≤ 1 / (n : ℝ) := by
      have hn256 : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge256
      have hre : (256 * (n : ℝ)) * (1 / ((n : ℝ) ^ 3)) = 256 / ((n : ℝ) ^ 2) := by
        field_simp [ne_of_gt hn_pos]
      rw [hre, div_le_div_iff₀ (by positivity) hn_pos]
      calc
        256 * (n : ℝ) ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hn256 (le_of_lt hn_pos)
        _ = 1 * (n : ℝ) ^ 2 := by ring
    calc
      (256 * (n : ℝ)) * ((255 / 256 : ℝ) ^ 256) ^ (3 * (m + 1))
          ≤ (256 * (n : ℝ)) * (1 / 2 : ℝ) ^ (3 * (m + 1)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (256 * (n : ℝ)) * (1 / (((2 : ℝ) ^ (m + 1)) ^ 3)) := by rw [h2]
      _ ≤ (256 * (n : ℝ)) * (1 / ((n : ℝ) ^ 3)) :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
      _ ≤ 1 / (n : ℝ) := h6
  have hB2 : B 2 ≤ 2 ^ 24 / (n : ℝ) := by
    dsimp only [B]
    have hlin : (2 ^ 15 : ℝ) * ((2 : ℕ) + 256) / (n : ℝ) + 1 / (n : ℝ) ≤ 2 ^ 24 / (n : ℝ) := by
      rw [← add_div, div_le_div_iff_of_pos_right hn_pos]
      norm_num
    linarith
  have hB1 : B 1 ≤ 2 ^ 24 / (n : ℝ) := by
    dsimp only [B]
    have hT1 : (255 / 256 : ℝ) ^ (T - 1) ≤ (255 / 256 : ℝ) ^ (T - 2) := by
      have h1 : T - 1 = (T - 2) + 1 := by omega
      rw [h1, pow_succ]
      have hnn : 0 ≤ (255 / 256 : ℝ) ^ (T - 2) := by positivity
      linarith
    have ht1 : (256 * (n : ℝ)) * (255 / 256 : ℝ) ^ (T - 1) ≤ 1 / (n : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hT1 (by positivity)) htail
    have hlin : (2 ^ 15 : ℝ) * ((1 : ℕ) + 256) / (n : ℝ) + 1 / (n : ℝ) ≤ 2 ^ 24 / (n : ℝ) := by
      rw [← add_div, div_le_div_iff_of_pos_right hn_pos]
      norm_num
    linarith
  constructor
  · intro I J₀ hI hJ₀ j k hj hk
    have h := hdesc (T - 1) (by omega) I J₀ (by omega) (by omega) j k hj hk
    rw [show T - (T - 1) = 1 by omega] at h
    have hcpos : 0 < cof X I (insert j J₀) :=
      cof_pos X hpos I (insert j J₀) (by rw [Finset.card_insert_of_notMem hj]; omega)
    exact le_trans h (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hcpos))
  · intro I J₀ hI hJ₀ j k hj hk
    have h := hdesc (T - 2) (by omega) I J₀ (by omega) (by omega) j k hj hk
    rw [show T - (T - 2) = 2 by omega] at h
    have hcpos : 0 < cof X I (insert j J₀) :=
      cof_pos X hpos I (insert j J₀) (by rw [Finset.card_insert_of_notMem hj]; omega)
    exact le_trans h (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hcpos))

private lemma cof2_close_aux (N P P2 : ℝ) (hN : (2 ^ 56 : ℝ) ≤ N)
    (hP : 0 < P) (hP2 : 0 < P2)
    (hlow : P ≤ (1 + 2 ^ 24 / N) ^ 2 * P2)
    (hhigh : (1 - 64 / N) * P2 ≤ (1 + 2 ^ 24 / N) ^ 2 * P) :
    |P2 - P| ≤ (2 ^ 30 / N) * P := by
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hsub_pos : 0 < 1 - 64 / N := by
    rw [sub_pos, div_lt_one hNpos]
    linarith
  have hε_sq : (1 + 2 ^ 24 / N) ^ 2 ≤ 1 + 2 ^ 26 / N := by
    have h1 : 2 ^ 24 / N ≤ 1 := by rw [div_le_one hNpos]; linarith
    have h2 : (2 ^ 24 / N) ^ 2 ≤ 2 ^ 24 / N := by
      calc
        (2 ^ 24 / N) ^ 2 = (2 ^ 24 / N) * (2 ^ 24 / N) := sq _
        _ ≤ (2 ^ 24 / N) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 ^ 24 / N := mul_one _
    have h3 : 3 * (2 ^ 24 / N) ≤ 2 ^ 26 / N := by
      rw [show 3 * (2 ^ 24 / N) = (3 * 2 ^ 24) / N by ring,
        div_le_div_iff_of_pos_right hNpos]
      norm_num
    have hexp : (1 + 2 ^ 24 / N) ^ 2 = 1 + 2 * (2 ^ 24 / N) + (2 ^ 24 / N) ^ 2 := by ring
    linarith
  have hupper : P2 - P ≤ (2 ^ 30 / N) * P := by
    have h1 : (1 - 64 / N) * P2 ≤ (1 + 2 ^ 26 / N) * P :=
      le_trans hhigh (mul_le_mul_of_nonneg_right hε_sq (le_of_lt hP))
    have hprod : (64 / N) * (2 ^ 30 / N) ≤ 1 / N := by
      have hre : (64 / N) * (2 ^ 30 / N) = (64 * 2 ^ 30) / N ^ 2 := by ring
      rw [hre, div_le_div_iff₀ (by positivity) hNpos]
      have h64 : (64 * 2 ^ 30 : ℝ) ≤ N := by linarith
      calc
        64 * 2 ^ 30 * N ≤ N * N := mul_le_mul_of_nonneg_right h64 (le_of_lt hNpos)
        _ = 1 * N ^ 2 := by ring
    have hgap : 2 ^ 26 / N + 64 / N + 1 / N ≤ 2 ^ 30 / N := by
      rw [← add_div, ← add_div, div_le_div_iff_of_pos_right hNpos]
      norm_num
    have h2 : 1 + 2 ^ 26 / N ≤ (1 - 64 / N) * (1 + 2 ^ 30 / N) := by
      have hexp : (1 - 64 / N) * (1 + 2 ^ 30 / N) =
          1 + 2 ^ 30 / N - 64 / N - (64 / N) * (2 ^ 30 / N) := by ring
      linarith
    have h3 : (1 - 64 / N) * P2 ≤ (1 - 64 / N) * ((1 + 2 ^ 30 / N) * P) := by
      calc
        (1 - 64 / N) * P2 ≤ (1 + 2 ^ 26 / N) * P := h1
        _ ≤ ((1 - 64 / N) * (1 + 2 ^ 30 / N)) * P :=
            mul_le_mul_of_nonneg_right h2 (le_of_lt hP)
        _ = (1 - 64 / N) * ((1 + 2 ^ 30 / N) * P) := by ring
    have h4 := le_of_mul_le_mul_left h3 hsub_pos
    linarith
  have hlower : -(2 ^ 30 / N) * P ≤ P2 - P := by
    have h1 : P ≤ (1 + 2 ^ 26 / N) * P2 :=
      le_trans hlow (mul_le_mul_of_nonneg_right hε_sq (le_of_lt hP2))
    have hP2_le2 : P2 ≤ 2 * P := by
      have hle1 : 2 ^ 30 / N ≤ 1 := by rw [div_le_one hNpos]; linarith
      have : (2 ^ 30 / N) * P ≤ 1 * P := mul_le_mul_of_nonneg_right hle1 (le_of_lt hP)
      linarith
    have h2 : (2 ^ 26 / N) * P2 ≤ (2 ^ 30 / N) * P := by
      have hc : 2 * (2 ^ 26 / N) ≤ 2 ^ 30 / N := by
        rw [show 2 * (2 ^ 26 / N) = (2 * 2 ^ 26) / N by ring,
          div_le_div_iff_of_pos_right hNpos]
        norm_num
      calc
        (2 ^ 26 / N) * P2 ≤ (2 ^ 26 / N) * (2 * P) :=
            mul_le_mul_of_nonneg_left hP2_le2 (by positivity)
        _ = (2 * (2 ^ 26 / N)) * P := by ring
        _ ≤ (2 ^ 30 / N) * P := mul_le_mul_of_nonneg_right hc (le_of_lt hP)
    linarith
  exact abs_le.mpr ⟨by linarith, hupper⟩

private lemma cof_lipschitz {n : ℕ} (h56 : (2 ^ 56 : ℝ) ≤ (n : ℝ))
    (X : Matrix (Fin n) (Fin n) ℝ)
    (hsym : ∀ i j, X i j = X j i) (hcol : ∀ c, ∑ l, X l c = 1)
    (hpos : ∀ i j, 0 < X i j) (hhi : ∀ i j, X i j ≤ 64 / (n : ℝ))
    (hP_pos : 0 < X.permanent)
    (hP1_bounds : ∀ i j : Fin n,
      cof X {i} {j} ≤ (1 + 2 ^ 24 / (n : ℝ)) * X.permanent ∧
      X.permanent ≤ (1 + 2 ^ 24 / (n : ℝ)) * cof X {i} {j})
    (hR2 : ∀ (I J₀ : Finset (Fin n)), I.card = 2 → J₀.card = 1 →
      ∀ j k : Fin n, j ∉ J₀ → k ∉ J₀ →
        cof X I (insert k J₀) ≤ (1 + 2 ^ 24 / (n : ℝ)) * cof X I (insert j J₀))
    (i j k : Fin n) :
    |(cof X {i} {k} - X.permanent) - (cof X {i} {j} - X.permanent)| ≤
      (4 * |X i k - X i j| + (2 ^ 30 / (n : ℝ)) * ∑ l : Fin n, |X l k - X l j|) * X.permanent := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) h56
  let ε : ℝ := 2 ^ 24 / (n : ℝ)
  have hε_nn : 0 ≤ ε := by dsimp only [ε]; positivity
  by_cases hjk : j = k
  · subst hjk
    simp only [sub_self, abs_zero, mul_zero, Finset.sum_const_zero, add_zero, zero_mul, le_refl]
  · have hk_not : k ∉ ({j} : Finset (Fin n)) := by simp [Ne.symm hjk]
    have hj_not : j ∉ ({k} : Finset (Fin n)) := by simp [hjk]
    have hexp_j := cof_expand X {i} {j} (by simp) k hk_not
    have hexp_k := cof_expand X {i} {k} (by simp) j hj_not
    have hpair : insert k ({j} : Finset (Fin n)) = insert j ({k} : Finset (Fin n)) :=
      Finset.pair_comm k j
    rw [hpair] at hexp_j
    simp only [Finset.card_singleton, Nat.reduceAdd, Nat.cast_ofNat,
      Finset.sdiff_singleton_eq_erase] at hexp_j hexp_k
    let P2 : Fin n → ℝ := fun l => cof X (insert l {i}) (insert j {k}) / 2
    have hP1j_eq : cof X {i} {j} = ∑ l ∈ Finset.univ.erase i, X l k * P2 l := by
      dsimp only [P2]
      have : ∑ l ∈ Finset.univ.erase i, X l k * (cof X (insert l {i}) (insert j {k}) / 2) =
          (∑ l ∈ Finset.univ.erase i, X l k * cof X (insert l {i}) (insert j {k})) / 2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [this, ← hexp_j]
      ring
    have hP1k_eq : cof X {i} {k} = ∑ l ∈ Finset.univ.erase i, X l j * P2 l := by
      dsimp only [P2]
      have : ∑ l ∈ Finset.univ.erase i, X l j * (cof X (insert l {i}) (insert j {k}) / 2) =
          (∑ l ∈ Finset.univ.erase i, X l j * cof X (insert l {i}) (insert j {k})) / 2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [this, ← hexp_k]
      ring
    have hP2_ratio : ∀ l₁ ∈ Finset.univ.erase i, ∀ l₂ ∈ Finset.univ.erase i,
        P2 l₁ ≤ (1 + ε) * P2 l₂ := by
      intro l₁ hl₁ l₂ hl₂
      have hl₁_ne : l₁ ∉ ({i} : Finset (Fin n)) := by simpa using (Finset.mem_erase.mp hl₁).1
      have hl₂_ne : l₂ ∉ ({i} : Finset (Fin n)) := by simpa using (Finset.mem_erase.mp hl₂).1
      have hJK_card : (insert j ({k} : Finset (Fin n))).card = 2 := Finset.card_pair hjk
      have hc1 : (insert l₁ ({i} : Finset (Fin n))).card = 2 := by
        rw [Finset.card_insert_of_notMem hl₁_ne, Finset.card_singleton]
      have hc2 : (insert l₂ ({i} : Finset (Fin n))).card = 2 := by
        rw [Finset.card_insert_of_notMem hl₂_ne, Finset.card_singleton]
      have hsym1 := cof_symm X hsym (insert l₁ {i}) (insert j {k}) (by omega)
      have hsym2 := cof_symm X hsym (insert l₂ {i}) (insert j {k}) (by omega)
      have h := hR2 (insert j {k}) {i} hJK_card (Finset.card_singleton i) l₂ l₁ hl₂_ne hl₁_ne
      dsimp only [P2, ε]
      rw [hsym1, hsym2]
      linarith
    have hP2_close : ∀ l ∈ Finset.univ.erase i, |P2 l - X.permanent| ≤ (2 ^ 30 / (n : ℝ)) * X.permanent := by
      intro l hl
      have hsum_er : ∑ l' ∈ Finset.univ.erase i, X l' k = 1 - X i k := by
        have := Finset.add_sum_erase Finset.univ (fun l' => X l' k) (Finset.mem_univ i)
        rw [hcol k] at this
        linarith
      have h1_sub : 1 - 64 / (n : ℝ) ≤ 1 - X i k := by linarith [hhi i k]
      have hP2_pos : 0 < P2 l := by
        dsimp only [P2]
        have hl_ne : l ∉ ({i} : Finset (Fin n)) := by simpa using (Finset.mem_erase.mp hl).1
        have hc : (insert l ({i} : Finset (Fin n))).card = (insert j ({k} : Finset (Fin n))).card := by
          rw [Finset.card_insert_of_notMem hl_ne, Finset.card_singleton, Finset.card_pair hjk]
        exact half_pos (cof_pos X hpos _ _ hc)
      have hlb_P1 : (1 - X i k) * P2 l ≤ (1 + ε) * cof X {i} {j} := by
        rw [← hsum_er, Finset.sum_mul, hP1j_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun l' hl' => ?_
        have := mul_le_mul_of_nonneg_left (hP2_ratio l hl l' hl') (le_of_lt (hpos l' k))
        linarith
      have hub_P1 : cof X {i} {j} ≤ (1 + ε) * P2 l := by
        rw [hP1j_eq]
        calc
          ∑ l' ∈ Finset.univ.erase i, X l' k * P2 l'
              ≤ ∑ l' ∈ Finset.univ.erase i, X l' k * ((1 + ε) * P2 l) :=
                Finset.sum_le_sum fun l' hl' =>
                  mul_le_mul_of_nonneg_left (hP2_ratio l' hl' l hl) (le_of_lt (hpos l' k))
          _ = (1 - X i k) * ((1 + ε) * P2 l) := by rw [← Finset.sum_mul, hsum_er]
          _ ≤ 1 * ((1 + ε) * P2 l) :=
                mul_le_mul_of_nonneg_right (by linarith [hpos i k]) (by positivity)
          _ = (1 + ε) * P2 l := one_mul _
      obtain ⟨hP1_ub, hP1_lb⟩ := hP1_bounds i j
      have hlow : X.permanent ≤ (1 + 2 ^ 24 / (n : ℝ)) ^ 2 * P2 l := by
        calc
          X.permanent ≤ (1 + ε) * cof X {i} {j} := hP1_lb
          _ ≤ (1 + ε) * ((1 + ε) * P2 l) := mul_le_mul_of_nonneg_left hub_P1 (by positivity)
          _ = (1 + 2 ^ 24 / (n : ℝ)) ^ 2 * P2 l := by dsimp only [ε]; ring
      have hhigh : (1 - 64 / (n : ℝ)) * P2 l ≤ (1 + 2 ^ 24 / (n : ℝ)) ^ 2 * X.permanent := by
        calc
          (1 - 64 / (n : ℝ)) * P2 l ≤ (1 - X i k) * P2 l :=
              mul_le_mul_of_nonneg_right h1_sub (le_of_lt hP2_pos)
          _ ≤ (1 + ε) * cof X {i} {j} := hlb_P1
          _ ≤ (1 + ε) * ((1 + ε) * X.permanent) := mul_le_mul_of_nonneg_left hP1_ub (by positivity)
          _ = (1 + 2 ^ 24 / (n : ℝ)) ^ 2 * X.permanent := by dsimp only [ε]; ring
      exact cof2_close_aux (n : ℝ) X.permanent (P2 l) h56 hP_pos hP2_pos hlow hhigh
    have hdecomp :
        (cof X {i} {k} - X.permanent) - (cof X {i} {j} - X.permanent) =
        (X i k - X i j) * X.permanent +
          ∑ l ∈ Finset.univ.erase i, (X l j - X l k) * (P2 l - X.permanent) := by
      have hdiff_P1 :
          (cof X {i} {k} - X.permanent) - (cof X {i} {j} - X.permanent) =
          ∑ l ∈ Finset.univ.erase i, (X l j - X l k) * P2 l := by
        rw [show (cof X {i} {k} - X.permanent) - (cof X {i} {j} - X.permanent) =
              cof X {i} {k} - cof X {i} {j} by ring,
          hP1k_eq, hP1j_eq, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      have hsum_er_diff : ∑ l ∈ Finset.univ.erase i, (X l j - X l k) = X i k - X i j := by
        have hj_s := Finset.add_sum_erase Finset.univ (fun l => X l j) (Finset.mem_univ i)
        have hk_s := Finset.add_sum_erase Finset.univ (fun l => X l k) (Finset.mem_univ i)
        rw [hcol j] at hj_s
        rw [hcol k] at hk_s
        rw [Finset.sum_sub_distrib]
        linarith
      rw [hdiff_P1, ← hsum_er_diff, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [hdecomp]
    have htri :
        |(X i k - X i j) * X.permanent +
          ∑ l ∈ Finset.univ.erase i, (X l j - X l k) * (P2 l - X.permanent)| ≤
        |X i k - X i j| * X.permanent +
          ∑ l ∈ Finset.univ.erase i, |X l k - X l j| * ((2 ^ 30 / (n : ℝ)) * X.permanent) := by
      calc
        |(X i k - X i j) * X.permanent +
            ∑ l ∈ Finset.univ.erase i, (X l j - X l k) * (P2 l - X.permanent)|
            ≤ |(X i k - X i j) * X.permanent| +
              |∑ l ∈ Finset.univ.erase i, (X l j - X l k) * (P2 l - X.permanent)| := abs_add_le _ _
        _ ≤ |X i k - X i j| * X.permanent +
              ∑ l ∈ Finset.univ.erase i, |(X l j - X l k) * (P2 l - X.permanent)| := by
              rw [abs_mul, abs_of_pos hP_pos]
              linarith [Finset.abs_sum_le_sum_abs
                (fun l => (X l j - X l k) * (P2 l - X.permanent)) (Finset.univ.erase i)]
        _ ≤ |X i k - X i j| * X.permanent +
              ∑ l ∈ Finset.univ.erase i, |X l k - X l j| * ((2 ^ 30 / (n : ℝ)) * X.permanent) := by
              have hsum_le : ∑ l ∈ Finset.univ.erase i, |(X l j - X l k) * (P2 l - X.permanent)| ≤
                  ∑ l ∈ Finset.univ.erase i, |X l k - X l j| * ((2 ^ 30 / (n : ℝ)) * X.permanent) := by
                refine Finset.sum_le_sum fun l hl => ?_
                rw [abs_mul, abs_sub_comm (X l j) (X l k)]
                exact mul_le_mul_of_nonneg_left (hP2_close l hl) (abs_nonneg _)
              linarith
    have hsum_sub : ∑ l ∈ Finset.univ.erase i, |X l k - X l j| ≤ ∑ l : Fin n, |X l k - X l j| :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
    have hfinal :
        |X i k - X i j| * X.permanent +
          ∑ l ∈ Finset.univ.erase i, |X l k - X l j| * ((2 ^ 30 / (n : ℝ)) * X.permanent) ≤
        (4 * |X i k - X i j| + (2 ^ 30 / (n : ℝ)) * ∑ l : Fin n, |X l k - X l j|) * X.permanent := by
      rw [← Finset.sum_mul]
      have h1 : (∑ l ∈ Finset.univ.erase i, |X l k - X l j|) * ((2 ^ 30 / (n : ℝ)) * X.permanent) ≤
          (∑ l : Fin n, |X l k - X l j|) * ((2 ^ 30 / (n : ℝ)) * X.permanent) :=
        mul_le_mul_of_nonneg_right hsum_sub (by positivity)
      have h2 : |X i k - X i j| * X.permanent ≤ 4 * |X i k - X i j| * X.permanent :=
        mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (X i k - X i j)]) (le_of_lt hP_pos)
      linarith
    exact le_trans htri hfinal

end PermanentCofactor

theorem OMA.solution : OMA.R_oeis_a374140_R1_H2_R2_H2_R1.H1 := by
  intro n hn X hsym hrow hlo hhi hov
  have h56 : (2 ^ 56 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) h56
  have hpos : ∀ i j, 0 < X i j := fun i j => lt_of_lt_of_le (by positivity) (hlo i j)
  have hcol : ∀ c, ∑ l, X l c = 1 := fun c => by simpa only [hsym] using hrow c
  have hP_pos : 0 < X.permanent := by
    rw [← PermanentCofactor.cof_empty X hsym]
    exact PermanentCofactor.cof_pos X hpos ∅ ∅ rfl
  obtain ⟨hR1, hR2⟩ := PermanentCofactor.cof_ratio_small hn X hsym hrow hlo hhi hov
  let ε : ℝ := 2 ^ 24 / (n : ℝ)
  have hε_small : ε ≤ 1 / 2 := by
    dsimp only [ε]
    rw [div_le_iff₀ hn_pos]
    linarith
  have hins_emp : ∀ a : Fin n, insert a (∅ : Finset (Fin n)) = {a} := fun a => by
    ext x; simp
  have h1_ratio : ∀ i j k : Fin n,
      PermanentCofactor.cof X {i} {k} ≤ (1 + ε) * PermanentCofactor.cof X {i} {j} := by
    intro i j k
    have := hR1 {i} ∅ (Finset.card_singleton i) Finset.card_empty j k
      (Finset.notMem_empty j) (Finset.notMem_empty k)
    simpa only [hins_emp, ε] using this
  have hP_expand : ∀ i : Fin n,
      X.permanent = ∑ k : Fin n, X i k * PermanentCofactor.cof X {i} {k} := by
    intro i
    have h := PermanentCofactor.cof_expand X ∅ ∅ rfl i (Finset.notMem_empty i)
    simp only [Finset.card_empty, Nat.zero_add, Nat.cast_one, one_mul, Finset.sdiff_empty] at h
    rw [← PermanentCofactor.cof_empty X hsym, h]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hins_emp]
    rw [hsym k i, PermanentCofactor.cof_symm X hsym {k} {i} (by simp)]
  have hP1_bounds : ∀ i j : Fin n,
      PermanentCofactor.cof X {i} {j} ≤ (1 + ε) * X.permanent ∧
      X.permanent ≤ (1 + ε) * PermanentCofactor.cof X {i} {j} := by
    intro i j
    constructor
    · calc
        PermanentCofactor.cof X {i} {j}
            = ∑ k : Fin n, X i k * PermanentCofactor.cof X {i} {j} := by
              rw [← Finset.sum_mul, hrow i, one_mul]
        _ ≤ ∑ k : Fin n, X i k * ((1 + ε) * PermanentCofactor.cof X {i} {k}) :=
              Finset.sum_le_sum fun k _ =>
                mul_le_mul_of_nonneg_left (h1_ratio i k j) (le_of_lt (hpos i k))
        _ = (1 + ε) * ∑ k : Fin n, X i k * PermanentCofactor.cof X {i} {k} := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => by ring
        _ = (1 + ε) * X.permanent := by rw [← hP_expand i]
    · calc
        X.permanent = ∑ k : Fin n, X i k * PermanentCofactor.cof X {i} {k} := hP_expand i
        _ ≤ ∑ k : Fin n, X i k * ((1 + ε) * PermanentCofactor.cof X {i} {j}) :=
              Finset.sum_le_sum fun k _ =>
                mul_le_mul_of_nonneg_left (h1_ratio i j k) (le_of_lt (hpos i k))
        _ = (1 + ε) * PermanentCofactor.cof X {i} {j} := by
              rw [← Finset.sum_mul, hrow i, one_mul]
  have hG_eq : ∀ i j : Fin n,
      (∑ σ : Equiv.Perm (Fin n) with σ i = j, ∏ k ∈ Finset.univ.erase i, X k (σ k)) -
        X.permanent = PermanentCofactor.cof X {i} {j} - X.permanent := by
    intro i j
    rw [PermanentCofactor.cof_singleton]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    dsimp only
    rw [hG_eq, hG_eq, PermanentCofactor.cof_symm X hsym {i} {j} (by simp)]
  · intro i j
    dsimp only
    rw [hG_eq]
    obtain ⟨hub, hlb⟩ := hP1_bounds i j
    have h2ε_le : 2 * ε ≤ 2 ^ 30 / (n : ℝ) := by
      dsimp only [ε]
      rw [show 2 * (2 ^ 24 / (n : ℝ)) = (2 * 2 ^ 24) / (n : ℝ) by ring,
        div_le_div_iff_of_pos_right hn_pos]
      norm_num
    have hε_nn : 0 ≤ ε := by dsimp only [ε]; positivity
    have h1 : PermanentCofactor.cof X {i} {j} - X.permanent ≤ (2 ^ 30 / (n : ℝ)) * X.permanent := by
      have : ε * X.permanent ≤ (2 ^ 30 / (n : ℝ)) * X.permanent :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hP_pos)
      linarith
    have h2 : -(2 ^ 30 / (n : ℝ)) * X.permanent ≤ PermanentCofactor.cof X {i} {j} - X.permanent := by
      have hprod : ε * PermanentCofactor.cof X {i} {j} ≤ (2 ^ 30 / (n : ℝ)) * X.permanent := by
        calc
          ε * PermanentCofactor.cof X {i} {j}
              ≤ ε * ((1 + ε) * X.permanent) := mul_le_mul_of_nonneg_left hub hε_nn
          _ = (ε * (1 + ε)) * X.permanent := by ring
          _ ≤ (2 * ε) * X.permanent :=
                mul_le_mul_of_nonneg_right (by nlinarith) (le_of_lt hP_pos)
          _ ≤ (2 ^ 30 / (n : ℝ)) * X.permanent :=
                mul_le_mul_of_nonneg_right h2ε_le (le_of_lt hP_pos)
      linarith
    exact abs_le.mpr ⟨by linarith, h1⟩
  · intro i j k
    dsimp only
    rw [hG_eq, hG_eq]
    exact PermanentCofactor.cof_lipschitz h56 X hsym hcol hpos hhi hP_pos hP1_bounds hR2 i j k
