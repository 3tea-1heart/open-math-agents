import OMAReductions.R_mo_194281_R1_H2_R2
import Mathlib

-- Problem: mo-194281.R1.H2.R2.H1
-- Credit: @parton69
-- Uses: @TheBeems's tail formulation and diagonal idea in #387003,
-- from the split of @EN1AK. Statement by @DerDomme.
-- Source: https://mathoverflow.net/questions/194281

namespace LocalTail
open OMA.S_mo_194281

abbrev X := ℕ → WithTop ℕ

/-- At a finite coordinate freeze its value. At infinity keep a final segment. -/
private def nb (a : WithTop ℕ) (k : ℕ) : Set (WithTop ℕ) :=
  if a = ⊤ then {z | WithTop.some k ≤ z} else {a}

private lemma basic (a : WithTop ℕ) (k : ℕ) : IsBasic (nb a k) := by
  cases a with
  | top =>
    refine Or.inr ⟨k, ?_⟩
    simp [nb]
  | coe r =>
    refine Or.inl ⟨r, ?_⟩
    simp [nb]

private lemma self_mem (a : WithTop ℕ) (k : ℕ) : a ∈ nb a k := by
  by_cases h : a = ⊤ <;> simp [nb, h]

private lemma shrink (a : WithTop ℕ) {l k : ℕ} (h : k ≤ l) :
    nb a l ⊆ nb a k := by
  by_cases e : a = ⊤
  · rw [nb, nb, if_pos e, if_pos e]
    exact fun _ hy => le_trans (WithTop.coe_le_coe.mpr h) hy
  · simp [nb, e]

private lemma inscribe (a : WithTop ℕ) (U : Set (WithTop ℕ)) (b : IsBasic U)
    (ha : a ∈ U) : ∃ k : ℕ, nb a k ⊆ U := by
  by_cases h : a = ⊤
  · subst a
    rcases b with ⟨n, rfl⟩ | ⟨m, rfl⟩
    · simp at ha
    · exact ⟨m, by simp [nb]⟩
  · exact ⟨0, by simpa [nb, h] using ha⟩

/-- Free the first n coordinates one at a time. At each step the tube
    for the top value handles a whole final segment, leaving finitely
    many other tubes whose tail bounds need to be imposed. -/
private theorem freePrefix (C : Set (Set X))
    (hC : ∀ B ∈ C, IsBasicBox B) (cover : ⋃₀ C = Set.univ) (n : ℕ) (x : X) :
    ∃ (m : ℕ → ℕ) (F : Set (Set X)), F.Countable ∧ F ⊆ C ∧
      ∀ y : X, (∀ i, n ≤ i → y i ∈ nb (x i) (m i)) → y ∈ ⋃₀ F := by
  classical
  induction n generalizing x with
  | zero =>
    have hx : x ∈ ⋃₀ C := by rw [cover]; exact Set.mem_univ _
    obtain ⟨B, hB, h⟩ := Set.mem_sUnion.mp hx
    obtain ⟨U, hU, rfl⟩ := hC B hB
    choose m hm using fun i => inscribe (x i) (U i) (hU i) (h i (Set.mem_univ i))
    refine ⟨m, {Set.pi Set.univ U}, Set.countable_singleton _, Set.singleton_subset_iff.mpr hB, ?_⟩
    intro y hy
    exact Set.mem_sUnion.mpr ⟨_, Set.mem_singleton _, fun i _ => hm i (hy i (Nat.zero_le i))⟩
  | succ n ih =>
    let z (a : WithTop ℕ) : X := fun i => if i = n then a else x i
    choose m F hF sub inside using fun a => ih (z a)
    let k := m ⊤ n
    let M (i : ℕ) := max (m ⊤ i) ((Finset.range k).sup fun r => m (WithTop.some r) i)
    refine ⟨M, ⋃ a, F a, Set.countable_iUnion hF, Set.iUnion_subset sub, ?_⟩
    intro y hy
    have pivot : ∃ a : WithTop ℕ, y n ∈ nb a (m a n) ∧ ∀ i, m a i ≤ M i := by
      by_cases hk : WithTop.some k ≤ y n
      · refine ⟨⊤, ?_, fun _ => le_max_left _ _⟩
        simpa [nb, k] using hk
      · have ht : y n ≠ ⊤ := fun e => hk (by rw [e]; exact le_top)
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp ht
        have eq : WithTop.some r = y n := hr
        have rk : r < k := lt_of_not_ge (fun h => hk (by rw [← eq]; exact WithTop.coe_le_coe.mpr h))
        refine ⟨WithTop.some r, ?_, ?_⟩
        · rw [eq]
          exact self_mem _ _
        · intro i
          exact (Finset.le_sup (f := fun t => m (WithTop.some t) i)
            (Finset.mem_range.mpr rk)).trans (le_max_right _ _)
    obtain ⟨a, ha, ma⟩ := pivot
    have hmem : y ∈ ⋃₀ F a := by
      apply inside a
      intro i hi
      by_cases e : i = n
      · subst i
        simpa [z] using ha
      · simp only [z, if_neg e]
        exact shrink _ (ma i) (hy i (by omega))
    obtain ⟨B, hB, hyB⟩ := Set.mem_sUnion.mp hmem
    exact Set.mem_sUnion.mpr ⟨B, Set.mem_iUnion.mpr ⟨a, hB⟩, hyB⟩

end LocalTail

open LocalTail

theorem OMA.solution : OMA.R_mo_194281_R1_H2_R2.H1 := by
  intro C hC cover x
  choose m F hF sub inside using fun n => freePrefix C hC cover n x
  let U (i : ℕ) := nb (x i) ((Finset.range (i+1)).sup fun j => m j i)
  refine ⟨{y : X | ∃ N : ℕ, ∀ i, N ≤ i → y i ∈ U i},
    ⟨U, fun i => basic _ _, rfl⟩, ⟨0, fun i _ => self_mem _ _⟩,
    ⋃ n, F n, Set.countable_iUnion hF, Set.iUnion_subset sub, ?_⟩
  rintro y ⟨n, hn⟩
  have hmem : y ∈ ⋃₀ F n := by
    apply inside n
    intro i hi
    have hni := Finset.le_sup (f := fun j => m j i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    exact shrink _ hni (hn i hi)
  obtain ⟨B, hB, hyB⟩ := Set.mem_sUnion.mp hmem
  exact Set.mem_sUnion.mpr ⟨B, Set.mem_iUnion.mpr ⟨n, hB⟩, hyB⟩
