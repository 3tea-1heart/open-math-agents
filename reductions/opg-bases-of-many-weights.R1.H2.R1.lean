import OMAReductions.R_opg_bases_of_many_weights_R1

/-!
# Spanning restrictions followed by independent contractions

Restrict to a spanning set R and contract I inside R. If adjoining I to
each retained weight fibre preserves independence, the minor still has
independent fibres. Its nullity falls by exactly the number of deletions.
Translation by the weight of I embeds its basis sums into the original sums.

Thus a smallest counterexample has a strict deficit in the number of lost
sums for every proper such minor with aperiodic sums. We test deletions
only up to half the nullity, keeping positive nullity whenever the original
nullity is positive. With no deletions every eligible nonempty
contraction has periodic sums. We
separate the case where every element is spanned by a different fibre
from the case where such periodic contractions occur.
-/

open Set Matroid Pointwise
open OMA.S_opg_bases_of_many_weights (baseWeights)

namespace OMA.R_opg_bases_of_many_weights_R1_H2_R1

variable {α G : Type} [AddCommGroup G]

/-- Every element is spanned by a fibre of a different weight. -/
def H1 : Prop :=
  ∀ (α G : Type) [Finite α] [AddCommGroup G] [Finite G] (M : Matroid α) (w : α → G),
    ¬ IsAddCyclic G → (∀ g : G, M.Indep (M.E ∩ {a | w a = g})) →
    AddAction.stabilizer G (baseWeights M w) = ⊥ →
    (∀ R I : Set α, M.Spanning R → I ⊆ R →
        (∀ g : G, M.Indep ((R ∩ {a | w a = g}) ∪ I)) →
        2 * (M.E \ R).ncard ≤ M.E.ncard - M.eRank.toNat →
        (R \ I).ncard < M.E.ncard →
        AddAction.stabilizer G (baseWeights ((M ↾ R) ／ I) w) = ⊥ →
        (baseWeights M w).ncard <
          (baseWeights ((M ↾ R) ／ I) w).ncard + (M.E \ R).ncard) →
    (∀ e ∈ M.E, (∃ g : G, w e ≠ g ∧ e ∈ M.closure (M.E ∩ {a | w a = g}))) →
    ((baseWeights M w).ncard : ℤ) ≥ 1 - (M.eRank.toNat : ℤ) + M.E.ncard

/-- Some element can be contracted while retaining independent fibres.
Every such single contraction has a nontrivial translation stabilizer. -/
def H2 : Prop :=
  ∀ (α G : Type) [Finite α] [AddCommGroup G] [Finite G] (M : Matroid α) (w : α → G),
    ¬ IsAddCyclic G → (∀ g : G, M.Indep (M.E ∩ {a | w a = g})) →
    AddAction.stabilizer G (baseWeights M w) = ⊥ →
    (∀ R I : Set α, M.Spanning R → I ⊆ R →
        (∀ g : G, M.Indep ((R ∩ {a | w a = g}) ∪ I)) →
        2 * (M.E \ R).ncard ≤ M.E.ncard - M.eRank.toNat →
        (R \ I).ncard < M.E.ncard →
        AddAction.stabilizer G (baseWeights ((M ↾ R) ／ I) w) = ⊥ →
        (baseWeights M w).ncard <
          (baseWeights ((M ↾ R) ／ I) w).ncard + (M.E \ R).ncard) →
    (∃ e ∈ M.E, ¬ (∃ g : G, w e ≠ g ∧ e ∈ M.closure (M.E ∩ {a | w a = g}))) →
    (∀ e ∈ M.E, ¬ (∃ g : G, w e ≠ g ∧ e ∈ M.closure (M.E ∩ {a | w a = g})) →
      AddAction.stabilizer G (baseWeights (M ／ {e}) w) ≠ ⊥) →
    ((baseWeights M w).ncard : ℤ) ≥ 1 - (M.eRank.toNat : ℤ) + M.E.ncard

variable [Finite α] [Finite G]

private theorem minor_data (M : Matroid α) (w : α → G) {R I : Set α}
    (hR : M.Spanning R) (hIR : I ⊆ R) (hfit : (∀ g : G, M.Indep ((R ∩ {a | w a = g}) ∪ I))) :
    let N := (M ↾ R) ／ I
    (∀ g : G, N.Indep (N.E ∩ {a | w a = g})) ∧
    N.eRank.toNat + I.ncard = M.eRank.toNat ∧
    (baseWeights N w).ncard ≤ (baseWeights M w).ncard := by
  intro N
  have hi : (M ↾ R).Indep I :=
    restrict_indep_iff.mpr ⟨(hfit 0).subset subset_union_right, hIR⟩
  have lift (B : Set α) (hb : N.IsBase B) : M.IsBase (B ∪ I) ∧ Disjoint B I := by
    obtain ⟨h, hd⟩ := hi.contract_isBase_iff.mp hb
    exact ⟨((isBase_restrict_iff hR.subset_ground).mp h).isBase_of_spanning hR, hd⟩
  refine ⟨?_, ?_, ?_⟩
  · intro g
    rw [show N.E = R \ I by simp [N]]
    apply hi.contract_indep_iff.mpr
    refine ⟨disjoint_sdiff_left.mono_left inter_subset_left, restrict_indep_iff.mpr ⟨?_, ?_⟩⟩
    · exact (hfit g).subset (union_subset_union (fun _ h => ⟨h.1.1, h.2⟩) Subset.rfl)
    · exact union_subset (inter_subset_left.trans sdiff_subset) hIR
  · obtain ⟨B, hb⟩ := N.exists_isBase
    obtain ⟨hB, hd⟩ := lift B hb
    rw [← hb.encard_eq_eRank, ← hB.encard_eq_eRank]
    exact (ncard_union_eq hd).symm
  · let shift : G → G := fun g => g + ∑ᶠ i ∈ I, w i
    have inj : Function.Injective shift := fun _ _ h => add_right_cancel h
    rw [← inj.injOn.ncard_image (s := baseWeights N w)]
    refine ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨_, ⟨B, hb, rfl⟩, rfl⟩
    obtain ⟨hB, hd⟩ := lift B hb
    exact ⟨B ∪ I, hB, (finsum_mem_union (f := w) hd (toFinite B) (toFinite I)).symm⟩

private theorem periodic (M : Matroid α) (w : α → G)
    (hf : ∀ g : G, M.Indep (M.E ∩ {a | w a = g}))
    (hd : (∀ R I : Set α, M.Spanning R → I ⊆ R →
        (∀ g : G, M.Indep ((R ∩ {a | w a = g}) ∪ I)) →
        2 * (M.E \ R).ncard ≤ M.E.ncard - M.eRank.toNat →
        (R \ I).ncard < M.E.ncard →
        AddAction.stabilizer G (baseWeights ((M ↾ R) ／ I) w) = ⊥ →
        (baseWeights M w).ncard <
          (baseWeights ((M ↾ R) ／ I) w).ncard + (M.E \ R).ncard))
    (e : α) (he : e ∈ M.E) (hu : ¬ (∃ g : G, w e ≠ g ∧ e ∈ M.closure (M.E ∩ {a | w a = g}))) :
    AddAction.stabilizer G (baseWeights (M ／ {e}) w) ≠ ⊥ := by
  intro hap
  have hfit : ∀ g : G, M.Indep ((M.E ∩ {a | w a = g}) ∪ {e}) := by
    intro g
    rw [union_singleton]
    apply (hf g).insert_indep_iff.mpr
    by_cases h : w e = g
    · exact Or.inr ⟨he, h⟩
    · exact Or.inl ⟨he, fun hc => hu ⟨g, h, hc⟩⟩
  have hs : ({e} : Set α) ⊆ M.E := singleton_subset_iff.mpr he
  have hlt : (M.E \ {e}).ncard < M.E.ncard := by
    rw [ncard_sdiff_singleton_of_mem he]
    have := (ncard_pos (Set.toFinite M.E)).mpr ⟨e, he⟩
    omega
  have hl := hd M.E {e} M.ground_spanning hs hfit (by simp) hlt
    (by rw [M.restrict_ground_eq_self]; exact hap)
  rw [sdiff_self, ncard_empty, Nat.add_zero] at hl
  exact (not_lt_of_ge (minor_data M w M.ground_spanning hs hfit).2.2) hl

theorem main : H1 → H2 → OMA.R_opg_bases_of_many_weights_R1.H2 := by
  intro h1 h2 α G _ _ _ M w hcy hf hap
  induction hn : M.E.ncard using Nat.strong_induction_on generalizing M with
  | h n ih =>
    rw [← hn]
    by_contra bad
    have hd : (∀ R I : Set α, M.Spanning R → I ⊆ R →
        (∀ g : G, M.Indep ((R ∩ {a | w a = g}) ∪ I)) →
        2 * (M.E \ R).ncard ≤ M.E.ncard - M.eRank.toNat →
        (R \ I).ncard < M.E.ncard →
        AddAction.stabilizer G (baseWeights ((M ↾ R) ／ I) w) = ⊥ →
        (baseWeights M w).ncard <
          (baseWeights ((M ↾ R) ／ I) w).ncard + (M.E \ R).ncard) := by
      intro R I hR hIR hfit _ hlt hstab
      let N := (M ↾ R) ／ I
      obtain ⟨hfN, hr, _⟩ := minor_data M w hR hIR hfit
      have he : N.E = R \ I := by simp [N]
      have hsmall : N.E.ncard < n := by rw [he, ← hn]; exact hlt
      have hb := ih _ hsmall N hfN hstab rfl
      change N.eRank.toNat + I.ncard = M.eRank.toNat at hr
      change (baseWeights M w).ncard < (baseWeights N w).ncard + (M.E \ R).ncard
      rw [he, ncard_sdiff hIR] at hb
      rw [ncard_sdiff hR.subset_ground]
      have := ncard_le_ncard hIR
      omega
    by_cases hall : ∀ e ∈ M.E, (∃ g : G, w e ≠ g ∧ e ∈ M.closure (M.E ∩ {a | w a = g}))
    · exact bad (h1 α G M w hcy hf hap hd hall)
    · obtain ⟨e, he⟩ := not_forall.mp hall
      obtain ⟨heE, hu⟩ := Classical.not_imp.mp he
      exact bad (h2 α G M w hcy hf hap hd ⟨e, heE, hu⟩ (periodic M w hf hd))

end OMA.R_opg_bases_of_many_weights_R1_H2_R1
