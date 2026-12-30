import OMAReductions.R_mo_32785_R1

-- Reduction mo-32785.R1.H2.R1 of step mo-32785.R1.H2
-- Credit: @qixingyiguan

open Filter Topology

namespace OMA.R_mo_32785_R1_H2_R1

/-- A rescaled point outside the closed canonical image can be tested at height one
by unit dual vectors annihilating any prescribed finite subset of the primal. -/
def H1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) →
    ∃ b : StrongDual ℝ (StrongDual ℝ E), ∀ T : Finset E,
      ∃ f : StrongDual ℝ E, ‖f‖ ≤ 1 ∧ b f = 1 ∧ ∀ y ∈ T, f y = 0

/-- Bounded finite interpolation of a bidual vector, allowing slack in the bound. -/
def H2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (b : StrongDual ℝ (StrongDual ℝ E)), ∃ C : ℝ, ∀ T : Finset (StrongDual ℝ E),
      ∃ y : E, ‖y‖ ≤ C ∧ ∀ f ∈ T, f y = b f

/-- Only eventual constants need to be read off at a weak-star cluster point. -/
def H3 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (x : ℕ → E) (C : ℝ), (∀ n, ‖x n‖ ≤ C) →
    ∃ ψ : StrongDual ℝ (StrongDual ℝ E), ∀ (f : StrongDual ℝ E) (a : ℝ),
      (∀ᶠ n in atTop, f (x n) = a) → ψ f = a

theorem main : H1 → H2 → H3 → OMA.R_mo_32785_R1.H2 := by
  classical
  intro sep interp cluster E _ _ _ weak
  by_contra no
  obtain ⟨b, hb⟩ := sep E no
  obtain ⟨C, hc⟩ := interp E b
  choose F hF eqF kill using hb
  choose X hX agree using hc
  -- Add a functional before adding the point at the same index.
  let step (s : Finset E × Finset (StrongDual ℝ E)) :=
    let U := insert (F s.1) s.2
    (insert (X U) s.1, U)
  let Z : ℕ → Finset E × Finset (StrongDual ℝ E) :=
    Nat.rec (motive := fun _ => Finset E × Finset (StrongDual ℝ E))
      (∅, ∅) (fun _ s => step s)
  let u (n : ℕ) := F (Z n).1
  let x (n : ℕ) := X (Z (n + 1)).2
  have mx : Monotone (fun n => (Z n).1) := monotone_nat_of_le_succ fun n =>
    show (Z n).1 ⊆ insert (x n) (Z n).1 from Finset.subset_insert _ _
  have mf : Monotone (fun n => (Z n).2) := monotone_nat_of_le_succ fun n =>
    show (Z n).2 ⊆ insert (u n) (Z n).2 from Finset.subset_insert _ _
  have past (i j : ℕ) (h : i < j) : u j (x i) = 0 := by
    have sub : (Z (i + 1)).1 ⊆ (Z j).1 := mx h
    exact kill (Z j).1 (x i) (sub (Finset.mem_insert_self (x i) (Z i).1))
  have future (i j : ℕ) (h : i ≤ j) : u i (x j) = 1 := by
    have sub : (Z (i + 1)).2 ⊆ (Z (j + 1)).2 := mf (Nat.succ_le_succ h)
    have mem : u i ∈ (Z (j + 1)).2 := sub (Finset.mem_insert_self (u i) (Z i).2)
    exact (agree _ _ mem).trans (eqF (Z i).1)
  obtain ⟨k, v, hk, _, hv⟩ := weak u (fun n => hF (Z n).1)
  -- Along each fixed column the limit is zero.
  have vanish (i : ℕ) : v (x i) = 0 := by
    have ev : Tendsto (fun n => u (k n) (x i)) atTop (𝓝 (v (x i))) :=
      hv (NormedSpace.inclusionInDoubleDual ℝ E (x i))
    apply tendsto_nhds_unique ev
    apply tendsto_const_nhds.congr'
    filter_upwards [hk.tendsto_atTop.eventually (eventually_gt_atTop i)] with n hn
    exact (past i _ hn).symm
  -- The cluster point sees one on every row, but zero on their weak limit.
  obtain ⟨ψ, hψ⟩ := cluster E x C (fun n => hX (Z (n + 1)).2)
  have h0 : ψ v = 0 := hψ v 0 (Eventually.of_forall vanish)
  have h1 : ψ v = 1 := by
    apply tendsto_nhds_unique (hv ψ)
    apply tendsto_const_nhds.congr
    intro n
    symm
    apply hψ
    filter_upwards [eventually_ge_atTop (k n)] with j hj
    exact future _ _ hj
  exact zero_ne_one (h0.symm.trans h1)

end OMA.R_mo_32785_R1_H2_R1
