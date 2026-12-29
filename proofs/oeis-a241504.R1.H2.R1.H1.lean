import OMAReductions.R_oeis_a241504_R1_H2_R1

-- Step oeis-a241504.R1.H2.R1.H1
-- Credit: @qwe75983 with OpenAI Codex
-- For each of the finitely many primes, some partition number p(m), m < 9, is a primitive root.
-- The p(m) are evaluated by the kernel through an explicit enumeration of multisets.

/-- Multisets of positive integers with sum `n`, built by choosing one part at a time. -/
private def enum : ℕ → Finset (Multiset ℕ)
  | 0 => {0}
  | n+1 => (Finset.range (n+1)).biUnion fun i => (enum (n-i)).image ((i+1) ::ₘ ·)

private def partCount (n : ℕ) : ℕ :=
  ((enum n).filter fun s => (∀ a ∈ s, 0 < a) ∧ s.sum = n).card

private lemma mem_enum (s : Multiset ℕ) : (∀ a ∈ s, 0 < a) → s ∈ enum s.sum := by
  induction s using Multiset.induction with
  | empty => simp [enum]
  | cons a t ih =>
    rw [Multiset.forall_mem_cons]
    rintro ⟨ha, ht⟩
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one.2 ha
    rw [Multiset.sum_cons, Nat.add_right_comm, enum]
    exact Finset.mem_biUnion.2 ⟨b, by simp, Finset.mem_image_of_mem _ (by simpa using ih ht)⟩

private lemma card_partition (n : ℕ) : Fintype.card (Nat.Partition n) = partCount n :=
  Finset.card_bij (fun p _ => p.parts)
    (fun p _ => Finset.mem_filter.2
      ⟨by simpa only [p.parts_sum] using mem_enum _ fun _ => p.parts_pos,
        fun _ => p.parts_pos, p.parts_sum⟩)
    (fun _ _ _ _ => Nat.Partition.ext) fun s hs =>
      have ⟨_, h, h'⟩ := Finset.mem_filter.1 hs
      ⟨⟨s, h _, h'⟩, Finset.mem_univ _, rfl⟩

private theorem verified : ∀ p ≤ 300, p.Prime → ∃ m < 9, let g := partCount m
    0 < g ∧ g < p ∧ ((g ^ (p-1) : ℕ) : ZMod p) = 1 ∧
      ∀ e < p-1, 0 < e → ((g ^ e : ℕ) : ZMod p) ≠ 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a241504_R1_H2_R1.H1 := by
  intro p hp h _ _ _
  obtain ⟨m, -, h0, hlt, h1, h2⟩ := verified p h hp
  exact ⟨_, h0, hlt, IsPrimitiveRoot.mk_of_lt _ (by omega) (mod_cast h1)
    fun e he h => mod_cast h2 e h he, m, card_partition m⟩
