import OMAReductions.R_opg_the_large_sets_conjecture_R1_H2_R1_H2_R1

-- Credit: @yi908478-oss
-- Source: J. Kari, Symbolic Dynamics, Theorem 2.29 (minimality and uniform recurrence).
-- We use only right translates of one-sided words. A finite subcover
-- of the minimal subsystem gives a bound for each prefix separately.

namespace RecurrentPrefix

open Set

variable {r : ℕ}

private def slide (b : ℕ) (f : ℕ → Fin r) : ℕ → Fin r := fun i => f (b + i)

private def hull (f : ℕ → Fin r) := closure (range fun b => slide b f)

private def stable (S : Set (ℕ → Fin r)) : Prop :=
  S.Nonempty ∧ IsClosed S ∧ ∀ f ∈ S, ∀ b, slide b f ∈ S

private theorem cont (b : ℕ) : Continuous (slide (r := r) b) :=
  continuous_pi fun i => continuous_apply (b+i)

private theorem stable_hull (f : ℕ → Fin r) : stable (hull f) := by
  refine ⟨⟨slide 0 f, subset_closure (mem_range_self 0)⟩, isClosed_closure, ?_⟩
  intro y hy b
  have h : MapsTo (slide b) (range fun a => slide a f) (range fun a => slide a f) := by
    rintro _ ⟨a, rfl⟩
    exact ⟨a+b, by funext i; simp [slide, Nat.add_assoc]⟩
  exact h.closure (cont b) hy

private theorem meet_prefix (g : ℕ → Fin r) (n : ℕ) :
    IsOpen {h : ℕ → Fin r | ∀ i < n, g i = h i} := by
  let V (i : Fin n) := {h : ℕ → Fin r | h i = g i}
  have ee : {h : ℕ → Fin r | ∀ i < n, g i = h i} = ⋂ i, V i := by
    ext h
    rw [mem_iInter]
    exact ⟨fun a i => (a i i.isLt).symm, fun a i hi => (a ⟨i, hi⟩).symm⟩
  rw [ee]
  apply isOpen_iInter_of_finite
  intro i
  have hc : Continuous (fun h : ℕ → Fin r => h (i : ℕ)) := continuous_apply i.val
  exact (isOpen_discrete ({g i} : Set (Fin r))).preimage hc

private theorem occurrence {f g : ℕ → Fin r} (h : g ∈ hull f) (n : ℕ) :
    ∃ b : ℕ, ∀ i < n, g i = f (b + i) := by
  obtain ⟨_, he, b, rfl⟩ := mem_closure_iff.mp h _ (meet_prefix g n) (fun _ _ => rfl)
  exact ⟨b, he⟩

private theorem minimal_hull (f : ℕ → Fin r) :
    ∃ S : Set (ℕ → Fin r), S ⊆ hull f ∧ Minimal stable S := by
  refine zorn_superset_nonempty {S | stable S} ?_ (hull f) (stable_hull f)
  intro c hc hchain hne
  have : Nonempty c := hne.to_subtype
  have hd : DirectedOn (· ⊇ ·) c := (show IsChain (· ⊇ ·) c from hchain.symm).directedOn
  have hc' : ∀ S ∈ c, stable S := fun _ h => hc h
  refine ⟨⋂₀ c, ⟨?_, isClosed_sInter (fun S h => (hc' S h).2.1), ?_⟩,
    fun _ h => sInter_subset_of_mem h⟩
  · exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed hd
      (fun S h => (hc' S h).1) (fun S h => (hc' S h).2.1.isCompact)
      (fun S h => (hc' S h).2.1)
  · intro x hx b
    exact mem_sInter.mpr fun S h => (hc' S h).2.2 x (mem_sInter.mp hx S h) b

theorem obtainWord (f : ℕ → Fin r) : ∃ g : ℕ → Fin r,
    (∀ n : ℕ, ∃ b : ℕ, ∀ i < n, g i = f (b + i)) ∧
    ∀ n : ℕ, ∃ K : ℕ, ∀ x : ℕ, ∃ b < K, ∀ i < n, g (x + b + i) = g i := by
  obtain ⟨S, sub, hstab, hmin⟩ := minimal_hull f
  obtain ⟨g, hg⟩ := hstab.1
  refine ⟨g, occurrence (sub hg), fun n => ?_⟩
  let U (b : ℕ) := slide b ⁻¹' {h : ℕ → Fin r | ∀ i < n, g i = h i}
  have cover : S ⊆ ⋃ b, U b := by
    intro y hy
    have sh : hull y ⊆ S := by
      apply closure_minimal _ hstab.2.1
      rintro _ ⟨b, rfl⟩
      exact hstab.2.2 y hy b
    obtain ⟨b, hb⟩ := occurrence (hmin (stable_hull y) sh hg) n
    exact mem_iUnion.mpr ⟨b, hb⟩
  obtain ⟨t, ht⟩ := hstab.2.1.isCompact.elim_finite_subcover U
    (fun b => (meet_prefix g n).preimage (cont b)) cover
  refine ⟨t.sup id + 1, fun x => ?_⟩
  obtain ⟨b, hbt, hb⟩ := mem_iUnion₂.mp (ht (hstab.2.2 g hg x))
  refine ⟨b, Nat.lt_succ_of_le (Finset.le_sup (f := id) hbt), fun i hi => ?_⟩
  rw [Nat.add_assoc]
  exact (hb i hi).symm

end RecurrentPrefix

theorem OMA.solution : OMA.R_opg_the_large_sets_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro r f
  exact RecurrentPrefix.obtainWord f
