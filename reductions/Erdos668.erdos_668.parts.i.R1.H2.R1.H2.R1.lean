import OMAReductions.R_Erdos668_erdos_668_parts_i_R1_H2_R1
import Mathlib

/-!
# Counting distance matrices in the finite spectrum case

A bounded number of congruence classes gives a finite alphabet of squared
distances. Moving any one optimal framework while keeping its unit edges
cannot lower its score, so each of its two-vertex projections is finite.
H1 concerns just such projections, with no extremality assumption.

H2 counts pairs of a labelled matrix and a permutation fixing it. This
weight compensates exactly for symmetric configurations. The proof injects
the pairs into a set of representatives times the permutation group, using
one chosen relabelling per matrix. No freeness assumption is needed.
-/

namespace OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1_H2_R1

open Finset
open scoped Classical

private lemma representatives {n : ℕ} (S : (Fin n → Fin n → ℝ) → Prop) (m : ℕ) :
    (∃ D : Fin m → Fin n → Fin n → ℝ, (∀ i, S (D i)) ∧
      ∀ i j, i ≠ j → ¬ ∃ σ : Equiv.Perm (Fin n), ∀ a b, D i a b = D j (σ a) (σ b)) ∨
    (∃ r < m, ∃ D : Fin r → Fin n → Fin n → ℝ, ∀ M, S M →
      ∃ i : Fin r, ∃ σ : Equiv.Perm (Fin n), ∀ a b, M a b = D i (σ a) (σ b)) := by
  induction m with
  | zero => exact .inl ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    rcases ih with ⟨D, hD, hsep⟩ | ⟨r, hr, D, hD⟩
    · by_cases h : ∀ M, S M → ∃ i : Fin m, ∃ σ : Equiv.Perm (Fin n),
          ∀ a b, M a b = D i (σ a) (σ b)
      · exact .inr ⟨m, Nat.lt_succ_self _, D, h⟩
      push Not at h
      obtain ⟨M, hM, hm⟩ := h
      left
      refine ⟨Fin.cons M D, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => simpa
        | succ i => simpa using hD i
      intro i j hij
      rintro ⟨σ, hσ⟩
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact hij rfl
      · rename_i j
        obtain ⟨a, b, hab⟩ := hm j σ
        exact hab (by simpa using hσ a b)
      · rename_i i
        obtain ⟨a, b, hab⟩ := hm i σ.symm
        exact hab (by simpa using (hσ (σ.symm a) (σ.symm b)).symm)
      · rename_i i j
        exact hsep i j (fun e => hij (congrArg Fin.succ e)) ⟨σ, by simpa using hσ⟩
    · exact .inr ⟨r, by omega, D, hD⟩

private lemma mass_bound {n r : ℕ} (S : (Fin n → Fin n → ℝ) → Prop)
    (D : Fin r → Fin n → Fin n → ℝ)
    (cover : ∀ M, S M → ∃ i : Fin r, ∃ σ : Equiv.Perm (Fin n),
      ∀ a b, M a b = D i (σ a) (σ b))
    (F : Finset ((Fin n → Fin n → ℝ) × Equiv.Perm (Fin n)))
    (hF : ∀ z ∈ F, S z.1 ∧ ∀ i j, z.1 (z.2 i) (z.2 j) = z.1 i j) :
    #F ≤ r * Fintype.card (Equiv.Perm (Fin n)) := by
  choose idx perm hp using cover
  let code (z : ↥F) : Fin r × Equiv.Perm (Fin n) :=
    (idx z.val.1 (hF z.val z.property).1, z.val.2.trans (perm z.val.1 (hF z.val z.property).1))
  have recover (z : ↥F) (a b : Fin n) :
      z.val.1 a b = D (code z).1 ((code z).2 a) ((code z).2 b) :=
    ((hF z.val z.property).2 a b).symm.trans (hp _ (hF z.val z.property).1 _ _)
  have hinj : Function.Injective code := by
    rintro ⟨⟨M, u⟩, hu⟩ ⟨⟨N, v⟩, hv⟩ he
    have em : M = N := by
      funext a b
      exact (recover ⟨(M, u), hu⟩ a b).trans (by rw [he]; exact (recover ⟨(N, v), hv⟩ a b).symm)
    subst N
    have ep := congrArg Prod.snd he
    have eu : u = v := by
      apply Equiv.Perm.ext
      intro a
      apply (perm M (hF (M, u) hu).1).injective
      exact DFunLike.congr_fun ep a
    subst v
    rfl
  simpa using Fintype.card_le_of_injective code hinj

/-- Finite projections of injective planar unit-edge realizations.
The constraints use only polynomial equations and inequations over the integers. -/
def H1 : Prop :=
  let d := fun p q : ℝ × ℝ => (p.1 - q.1)^2 + (p.2 - q.2)^2
  ∀ A : Finset (ℝ × ℝ), (0, 0) ∈ A →
    ∀ E : Finset ((ℝ × ℝ) × (ℝ × ℝ)), E ⊆ A ×ˢ A →
    ∀ p ∈ A, ∀ q ∈ A,
    let T := {r : ℝ | ∃ f : ℝ × ℝ → ℝ × ℝ, Set.InjOn f A ∧ f (0, 0) = (0, 0) ∧
      (∀ z ∈ E, d (f z.1) (f z.2) = 1) ∧ d (f p) (f q) = r}
    T.Finite → ∀ r ∈ T, IsAlgebraic ℚ r

/-- In the finite algebraic spectrum case, count labelled optimal matrices
with their fixing permutations, including the identity. -/
def H2 : Prop :=
  let d := fun p q : ℝ × ℝ => (p.1 - q.1)^2 + (p.2 - q.2)^2
  let score := fun A : Finset (ℝ × ℝ) => #((A ×ˢ A).filter fun z => d z.1 z.2 = 1)
  ∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let S := fun D : Fin n → Fin n → ℝ =>
      ∃ A : Finset (ℝ × ℝ), #A = n ∧ ((0 : ℝ), (0 : ℝ)) ∈ A ∧
        (∀ B : Finset (ℝ × ℝ), #B = n → score B ≤ score A) ∧
        ∃ e : Fin n ≃ ↥A, ∀ i j, D i j = d (e i) (e j)
    ∀ W : Finset ℝ, (∀ r ∈ W, IsAlgebraic ℚ r) →
      (∀ D, S D → ∀ i j, D i j ∈ W) →
      ∃ F : Finset ((Fin n → Fin n → ℝ) × Equiv.Perm (Fin n)),
        m * Fintype.card (Equiv.Perm (Fin n)) ≤ #F ∧
        ∀ z ∈ F, S z.1 ∧ ∀ i j, z.1 (z.2 i) (z.2 j) = z.1 i j

theorem main : H1 → H2 → OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1.H2 := by
  intro projection count m
  obtain ⟨N, hN⟩ := count m
  refine ⟨N, ?_⟩
  intro n hn
  let d := fun p q : ℝ × ℝ => (p.1 - q.1)^2 + (p.2 - q.2)^2
  let edges := fun A : Finset (ℝ × ℝ) => (A ×ˢ A).filter fun z => d z.1 z.2 = 1
  let best := fun A : Finset (ℝ × ℝ) =>
    ∀ B : Finset (ℝ × ℝ), #B = n → #(edges B) ≤ #(edges A)
  let S := fun D : Fin n → Fin n → ℝ =>
    ∃ A : Finset (ℝ × ℝ), #A = n ∧ ((0 : ℝ), (0 : ℝ)) ∈ A ∧ best A ∧
      ∃ e : Fin n ≃ ↥A, ∀ i j, D i j = d (e i) (e j)
  rcases representatives S m with ⟨D, hD, hsep⟩ | ⟨r, hr, D, cover⟩
  · unfold S at hD
    choose A hA h0 ha e he using hD
    refine ⟨A, fun i => ⟨hA i, h0 i, ha i⟩, ?_⟩
    intro i j hij
    rintro ⟨g, hg, hdist⟩
    let t : ↥(A i) ≃ ↥(A j) := hg.equiv g
    let σ := ((e i).trans t).trans (e j).symm
    have et (a : Fin n) : e j (σ a) = t (e i a) := (e j).apply_symm_apply _
    apply hsep i j hij
    refine ⟨σ, fun a b => ?_⟩
    rw [he i, he j, et, et]
    exact (hdist _ (e i a).property _ (e i b).property).symm
  · -- A finite cover bounds all entries, even after moving a framework.
    let V := univ.image fun z : Fin r × Fin n × Fin n => D z.1 z.2.1 z.2.2
    have bounded (M) (hM : S M) (i j : Fin n) : M i j ∈ V := by
      obtain ⟨k, σ, hk⟩ := cover M hM
      exact mem_image.mpr ⟨(k, σ i, σ j), mem_univ _, (hk i j).symm⟩
    have all_dist (A : Finset (ℝ × ℝ)) (ha : #A = n) (h0 : (0, 0) ∈ A)
        (hb : best A) (p q : ↥A) : d p q ∈ V := by
      let e := equivFinOfCardEq ha
      have h := bounded (fun i j => d (e.symm i) (e.symm j))
        ⟨A, ha, h0, hb, e.symm, fun _ _ => rfl⟩ (e p) (e q)
      simpa using h
    let W := V.filter (fun x => IsAlgebraic ℚ x)
    have alg (M) (hM : S M) (i j : Fin n) : M i j ∈ W := by
      refine mem_filter.mpr ⟨bounded M hM i j, ?_⟩
      obtain ⟨A, ha, h0, hb, e, he⟩ := hM
      apply projection A h0 (edges A) (filter_subset _ _) _ (e i).property _ (e j).property
      · apply V.finite_toSet.subset
        rintro x ⟨f, hf, hf0, hunit, rfl⟩
        have hn' : #(A.image f) = n := (card_image_of_injOn hf).trans ha
        have ho : (0, 0) ∈ A.image f := mem_image.mpr ⟨_, h0, hf0⟩
        have inc : #(edges A) ≤ #(edges (A.image f)) := by
          apply card_le_card_of_injOn (fun z => (f z.1, f z.2))
          · intro z hz
            obtain ⟨hp, hq⟩ := mem_product.mp (mem_filter.mp hz).1
            exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem f hp,
              mem_image_of_mem f hq⟩, hunit z hz⟩
          · intro z hz w hw heq
            obtain ⟨hp, hq⟩ := mem_product.mp (mem_filter.mp hz).1
            obtain ⟨hu, hv⟩ := mem_product.mp (mem_filter.mp hw).1
            exact Prod.ext (hf hp hu (congrArg Prod.fst heq)) (hf hq hv (congrArg Prod.snd heq))
        have hb' : best (A.image f) := fun B hB => (hb B hB).trans inc
        exact all_dist _ hn' ho hb' ⟨_, mem_image_of_mem f (e i).property⟩
          ⟨_, mem_image_of_mem f (e j).property⟩
      · exact ⟨id, Set.injOn_id _, rfl, fun z hz => (mem_filter.mp hz).2, (he i j).symm⟩
    obtain ⟨F, hsize, hF⟩ := hN n hn W (fun _ hx => (mem_filter.mp hx).2) alg
    have hlt := Nat.mul_lt_mul_of_pos_right hr (Fintype.card_pos (α := Equiv.Perm (Fin n)))
    exact False.elim (hlt.not_ge (hsize.trans (mass_bound S D cover F hF)))

end OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1_H2_R1
