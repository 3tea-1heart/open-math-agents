import OMAReductions.R_wp_rota_s_basis_conjecture_R3

/-!
# Proof of `wp-rota-s-basis-conjecture.R3.H1` (Rectangular Rota Seed for `40 * rk(F) ≤ n`)

We prove hypothesis `H1` of `OMA.R_wp_rota_s_basis_conjecture_R3`: given a rank-`n` matroid `M` on
`ℕ` (`n ≥ 10000`), `n` pairwise disjoint bases `B : Fin n → Set ℕ`, and a subset `F ⊆ ⋃ i, B i`
with `40 * (M.eRk F).toNat ≤ n`, there exists an `n × n` array `A : Fin n → Fin n → ℕ` whose `i`-th
row enumerates `B i` and whose every column `z` satisfies `M.Indep (F ∩ Set.range (fun i => A i z))`.

## Strategy and Attribution

1. **Rectangular Rainbow Bases (`36 * r ≤ m`)**: We include a Lean 4.33.1 / Mathlib 4.33.1
   compatibility port of the rectangular Rota basis theorem (`RotaRectangular.rectangular`,
   Theorem 1.1) of Sidhartha Mani and Pranjal Mittal, *"A linear bound for the rectangular Rota
   basis problem"* (2026), adapted from
   `https://github.com/cosecantai/rota-rectangular/tree/9deaba7a886a35b30d8f721fc9f2e9234f9e313a`
   (Copyright 2026 Coresource AI, Inc., licensed under the Apache License, Version 2.0).
   The development combines finite matroid partitioning (`RotaAllocation`), barycentric subdivision
   and Sperner's lemma (`RotaRectangular.Subdivision`, `Simplex`), flat profiles and Lovász
   integration (`Profiles`, `Greedy`, `Steps`, `Lovasz`, `Averages`, `Rows`, `Estimates`, `Peak`),
   compression (`Compression`), and continuous score budgets (`Parameters`, `Scores`, `Scales`,
   `Budget`, `Partition`).
2. **Bridge to `H1`**: Let `r = (M.eRk F).toNat`. When `r = 0`, every element of `F` lies in some
   basis `B i` (hence is non-loop), forcing `F = ∅`, and any row-wise enumeration of `B` works.
   When `0 < r`, we restrict `M` to `F` (obtaining `N = M ↾ F` of rank `r` with `36 * r ≤ n`),
   extend each independent intersection `F ∩ B i` to a basis `C i` of `N`, apply
   `RotaRectangular.rectangular` to obtain a rainbow basis partition `Q : Fin n → Finset (Occ n r)`,
   discard the padded occurrences outside `B i`, and place `B i \ F` bijectively into the remaining
   columns of row `i`. Every column's intersection with `F` is a subset of `π '' Q z`, hence
   independent in `M`.
-/


-- ============================================================
-- Module: RotaRectangular.Allocation
-- ============================================================
section Mod_Allocation

/- A finite matroid partition argument. Instead of contracting a tight family,
minimize the number of allowed pairs. Two different permissions at the same
element cannot both be essential, by submodularity applied to their witnesses. -/

open Finset
namespace RotaAllocation

variable {E J : Type*} [DecidableEq E] [Fintype J]

/-- The rank axioms used by the pruning argument. -/
structure RankLaw (ρ : Finset E → ℕ) : Prop where
  bound : ∀ S, ρ S ≤ S.card
  mono : Monotone ρ
  sub : ∀ S T, ρ (S ∩ T) + ρ (S ∪ T) ≤ ρ S + ρ T

/-- One permissible column per element, bijectively accounting for all elements. -/
def Partition (D : Finset E) (Q : J → Finset E) : Prop :=
  (∀ j, Q j ⊆ D) ∧ ∀ e ∈ D, ∃! j, e ∈ Q j

theorem Partition.sum_card {D : Finset E} {Q : J → Finset E} (h : Partition D Q) :
    ∑ j, (Q j).card = D.card := by
  classical
  have col (j : J) : (Q j).card = ∑ e ∈ D, if e ∈ Q j then 1 else 0 := by
    rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (h.1 j)]
  simp_rw [col]
  rw [sum_comm]
  calc
    _ = ∑ _e ∈ D, 1 := by
      apply sum_congr rfl
      intro e he
      obtain ⟨j, hj, unique⟩ := h.2 e he
      rw [sum_eq_single_of_mem j (mem_univ _), if_pos hj]
      exact fun k _ hkj => if_neg fun hk => hkj (unique _ hk)
    _ = _ := by simp

/-- Finite Rado selection with column-dependent ranks. -/
theorem select (D : Finset E) (P : J → Finset E) (ρ : J → Finset E → ℕ)
    (law : ∀ j, RankLaw (ρ j)) (allowed : ∀ j, P j ⊆ D)
    (hall : ∀ U ⊆ D, U.card ≤ ∑ j, ρ j (U ∩ P j)) :
    ∃ Q : J → Finset E, Partition D Q ∧ (∀ j, Q j ⊆ P j) ∧
      ∀ j, ρ j (Q j) = (Q j).card := by
  classical
  let feasible (Q : J → Finset E) := (∀ j, Q j ⊆ P j) ∧
    ∀ U ⊆ D, U.card ≤ ∑ j, ρ j (U ∩ Q j)
  let cost (Q : J → Finset E) := ∑ j, (Q j).card
  have ex : ∃ n : ℕ, ∃ Q, feasible Q ∧ cost Q = n :=
    ⟨_, P, ⟨fun _ => Subset.rfl, hall⟩, rfl⟩
  obtain ⟨Q, ⟨sub, good⟩, opt⟩ := Nat.find_spec ex
  let drop (j : J) (e : E) (k : J) := if k = j then (Q k).erase e else Q k
  have dm (j : J) (e : E) (k : J) : drop j e k ⊆ Q k := by
    unfold drop
    split
    · exact erase_subset _ _
    · exact Subset.rfl
  have witness (j : J) (e : E) (he : e ∈ Q j) :
      ∃ U ⊆ D, e ∈ U ∧ (∑ k, ρ k (U ∩ drop j e k)) < U.card := by
    by_contra! bad
    have less : cost (drop j e) < cost Q := by
      apply sum_lt_sum (fun k _ => card_le_card (dm j e k))
      exact ⟨j, mem_univ _, by simpa [drop] using card_erase_lt_of_mem he⟩
    rw [opt] at less
    refine (Nat.find_min ex less) ⟨drop j e, ⟨fun k => (dm j e k).trans (sub k), ?_⟩, rfl⟩
    intro U hU
    by_cases h : e ∈ U
    · exact bad U hU h
    refine (good U hU).trans (sum_le_sum fun k _ => (law k).mono ?_)
    intro z hz
    obtain ⟨hzU,hzQ⟩ := mem_inter.mp hz
    refine mem_inter.mpr ⟨hzU, ?_⟩
    unfold drop
    split
    · exact mem_erase.mpr ⟨fun eq => h (eq ▸ hzU), hzQ⟩
    · exact hzQ
  have part : Partition D Q := by
    refine ⟨fun j => (sub j).trans (allowed j), ?_⟩
    intro e he
    have one : ∃ j, e ∈ Q j := by
      by_contra! none
      have hh := good {e} (singleton_subset_iff.mpr he)
      have zero (k : J) : ρ k ({e} ∩ Q k) = 0 :=
        Nat.eq_zero_of_le_zero (by
          apply ((law k).bound _).trans
          simp [singleton_inter_of_notMem (none k)])
      simp [zero] at hh
    obtain ⟨j,hj⟩ := one
    refine ⟨j,hj,?_⟩
    intro i hi
    by_contra hij
    obtain ⟨U,hU,eu,bu⟩ := witness i e hi
    obtain ⟨V,hV,ev,bv⟩ := witness j e hj
    have both : ((U ∩ V).erase e).card + (U ∪ V).card ≤
        (∑ k, ρ k (U ∩ drop i e k)) + ∑ k, ρ k (V ∩ drop j e k) := by
      refine (Nat.add_le_add (good _ ((erase_subset _ _).trans (inter_subset_left.trans hU)))
        (good _ (union_subset hU hV))).trans ?_
      rw [← sum_add_distrib, ← sum_add_distrib]
      apply sum_le_sum
      intro k _
      refine le_trans (Nat.add_le_add ((law k).mono ?_) ((law k).mono ?_))
        ((law k).sub (U ∩ drop i e k) (V ∩ drop j e k))
      · intro z hz
        simp only [mem_inter, mem_erase] at hz
        simp only [mem_inter, drop]
        split <;> split <;> (try simp only [mem_erase]) <;> tauto
      · intro z hz
        simp only [mem_inter, mem_union] at hz
        simp only [mem_union, mem_inter, drop]
        by_cases eq : z = e
        · subst z
          by_cases hki : k = i
          · exact Or.inr ⟨ev, by rw [if_neg (hki ▸ hij : k ≠ j)]; exact hz.2⟩
          · exact Or.inl ⟨eu, by rw [if_neg hki]; exact hz.2⟩
        · split <;> split <;> (try simp only [mem_erase]) <;> tauto
    have := card_erase_add_one (mem_inter.mpr ⟨eu,ev⟩)
    have := card_union_add_card_inter U V
    omega
  refine ⟨Q,part,sub,?_⟩
  have total := good D Subset.rfl
  simp_rw [show ∀ j, D ∩ Q j = Q j from fun j => inter_eq_right.mpr (part.1 j)] at total
  have bound := fun (j : J) (_ : j ∈ (univ : Finset J)) => (law j).bound (Q j)
  exact fun j => (sum_eq_sum_iff_of_le bound).mp
    (le_antisymm (sum_le_sum bound) (part.sum_card.trans_le total)) j (mem_univ j)

/-- Rank after projecting a finite set of occurrences onto its original labels. -/
noncomputable def occRank {α : Type*} (M : Matroid α) (π : E → α) (U : Finset E) : ℕ :=
  (M.eRk (π '' (U : Set E))).toNat

variable {α : Type*}

omit [DecidableEq E] in
theorem occRank_cast (M : Matroid α) (π : E → α) (U : Finset E) :
    (occRank M π U : ℕ∞) = M.eRk (π '' (U : Set E)) :=
  ENat.natCast_toNat (M.isRkFinite_of_finite (U.finite_toSet.image π)).eRk_lt_top.ne

theorem occRank_law (M : Matroid α) (π : E → α) : RankLaw (occRank M π) := by
  constructor
  · intro U
    have h := (M.eRk_le_encard (π '' (U : Set E))).trans
      ((Set.encard_image_le _ _).trans_eq (Set.encard_coe_eq_coe_finsetCard U))
    rw [← occRank_cast] at h
    exact_mod_cast h
  · intro U V h
    have le := M.eRk_mono (Set.image_mono (show (U : Set E) ⊆ V from h) (f := π))
    rw [← occRank_cast, ← occRank_cast] at le
    exact_mod_cast le
  · intro U V
    have le : M.eRk (π '' (↑(U ∩ V) : Set E)) + M.eRk (π '' (↑(U ∪ V) : Set E)) ≤
        M.eRk (π '' (U : Set E)) + M.eRk (π '' (V : Set E)) := by
      rw [coe_inter, coe_union, Set.image_union]
      exact (add_le_add_left (M.eRk_mono (Set.image_inter_subset _ _ _)) _).trans
        (M.eRk_inter_add_eRk_union_le _ _)
    simp only [← occRank_cast] at le
    exact_mod_cast le

/-- Rank-saturating assignments produce bases, with no repeated projected labels. -/
theorem selectBases (D : Finset E) (P : J → Finset E) (M : Matroid α) (π : E → α)
    (r : ℕ) (rank : M.eRank = r) (size : D.card = Fintype.card J * r)
    (allowed : ∀ j, P j ⊆ D) (hall : ∀ U ⊆ D, U.card ≤ ∑ j, occRank M π (U ∩ P j)) :
    ∃ Q : J → Finset E, Partition D Q ∧ (∀ j, Q j ⊆ P j) ∧
      ∀ j, (Q j).card = r ∧ Set.InjOn π (Q j) ∧ M.IsBase (π '' (Q j : Set E)) := by
  obtain ⟨Q,part,sub,ind⟩ := select D P (fun _ => occRank M π)
    (fun _ => occRank_law M π) allowed hall
  have hr (j : J) : M.eRk (π '' (Q j : Set E)) = (Q j).card := by
    rw [← occRank_cast, ind]
  have le (j : J) (_ : j ∈ (univ : Finset J)) : (Q j).card ≤ r := by
    have h := M.eRk_le_eRank (π '' (Q j : Set E))
    rw [hr, rank] at h
    exact_mod_cast h
  have eq := (sum_eq_sum_iff_of_le le).mp (by rw [part.sum_card, size]; simp)
  refine ⟨Q,part,sub,fun j => ?_⟩
  have same : (π '' (Q j : Set E)).encard = (Q j : Set E).encard := by
    refine le_antisymm (Set.encard_image_le _ _) ?_
    rw [Set.encard_coe_eq_coe_finsetCard, ← hr]
    exact M.eRk_le_encard _
  have hfin := (Q j).finite_toSet.image π
  have hind : M.Indep (π '' (Q j : Set E)) :=
    (Matroid.indep_iff_eRk_eq_encard_of_finite hfin).mpr
      (by rw [hr,same,Set.encard_coe_eq_coe_finsetCard])
  exact ⟨eq j (mem_univ j), (Q j).finite_toSet.injOn_of_encard_image_eq same,
    hind.isBase_of_eRk_ge hfin (by rw [rank,hr,eq j (mem_univ j)])⟩

end RotaAllocation

end Mod_Allocation


-- ============================================================
-- Module: RotaRectangular.Main
-- ============================================================
section Mod_Main

open Finset

namespace RotaRectangular

/- Two finite parts of the proof. The superlevel count is supplied by the
algebraic-independence argument in the paper. Its consequence for sums is
proved here using Hall's theorem, without invoking integration. -/

/-- If every positive level has at least as many available parameters as
active cells, then each positive cell gets its own sufficiently large charge.
The index type I consists of just the positive cells. -/
theorem chargeInjection {I J : Type*} [Fintype I] [Fintype J]
    (s : I → ℝ) (c : J → ℝ) (hs : ∀ i, 0 < s i)
    (count : ∀ a : ℝ, 0 ≤ a →
      (univ.filter fun i => a < s i).card ≤ (univ.filter fun j => a < c j).card) :
    ∃ f : I → J, Function.Injective f ∧ ∀ i, s i ≤ c (f i) := by
  classical
  let A (i : I) := univ.filter fun j => s i ≤ c j
  have hall : ∀ t : Finset I, t.card ≤ (t.biUnion A).card := by
    intro t
    by_cases ne : t.Nonempty
    · obtain ⟨i, hi, hmin⟩ := exists_min_image t s ne
      let small := insert (0 : ℝ) ((univ.image c).filter fun z => z < s i)
      obtain ⟨a, ha, hmax⟩ := exists_max_image small id ⟨0, mem_insert_self ..⟩
      have ha0 : 0 ≤ a := hmax 0 (mem_insert_self ..)
      have hai : a < s i := by
        rcases mem_insert.mp ha with ha | ha
        · rw [ha]; exact hs i
        · exact (mem_filter.mp ha).2
      have l : t ⊆ univ.filter fun k => a < s k :=
        fun k hk => mem_filter.mpr ⟨mem_univ _, hai.trans_le (hmin k hk)⟩
      have r : (univ.filter fun j => a < c j) ⊆ t.biUnion A := by
        intro j hj
        refine mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        by_contra! h
        have hmem : c j ∈ small := mem_insert_of_mem
          (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ j), h⟩)
        exact (not_lt_of_ge (show c j ≤ a from hmax _ hmem)) (mem_filter.mp hj).2
      exact (card_le_card l).trans ((count a ha0).trans (card_le_card r))
    · simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨f, hinj, hA⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  exact ⟨f, hinj, fun i => (mem_filter.mp (hA i)).2⟩

/-- Summing the charged cells costs at most the parameter budget. -/
theorem totalCharge {I J : Type*} [Fintype I] [Fintype J]
    (s : I → ℝ) (c : J → ℝ) (hs : ∀ i, 0 < s i) (hc : ∀ j, 0 ≤ c j)
    (count : ∀ a : ℝ, 0 ≤ a →
      (univ.filter fun i => a < s i).card ≤ (univ.filter fun j => a < c j).card) :
    ∑ i, s i ≤ ∑ j, c j := by
  classical
  obtain ⟨f, hinj, hle⟩ := chargeInjection s c hs count
  calc
    _ ≤ ∑ i, c (f i) := sum_le_sum fun i _ => hle i
    _ = ∑ j ∈ univ.image f, c j := (sum_image hinj.injOn).symm
    _ ≤ _ := sum_le_univ_sum_of_nonneg hc

/-- Given the scale, center and maximum bounds from the manuscript,
simultaneous ties forcing the stated threshold counts are impossible.
The center budget is kept separate from the r global charges. -/
theorem noTotalTie {I J : Type*} [Fintype I] [Fintype J]
    (s : I → ℝ) (c : J → ℝ) (hs : ∀ i, 0 < s i) (hc : ∀ j, 0 ≤ c j)
    {r m L H S : ℝ} (hr : 0 < r) (width : 36*r ≤ m) (hL : 0 < L)
    (low : L ≤ 5 * ∑ i, s i) (budget : ∑ j, c j ≤ H + r*S)
    (center : m*H < 6*r*L) (scale : 35*m*S ≤ 37*L) :
    ¬ (∀ a : ℝ, 0 ≤ a →
      (univ.filter fun i => a < s i).card ≤ (univ.filter fun j => a < c j).card) := by
  intro tie
  have hm : 0 < m := by linarith
  have high := (totalCharge s c hs hc tie).trans budget
  have h₁ := mul_le_mul_of_nonneg_left (low.trans (mul_le_mul_of_nonneg_left high
    (by norm_num : (0:ℝ) ≤ 5))) hm.le
  have h₂ := mul_le_mul_of_nonneg_left scale hr.le
  have h₃ := mul_le_mul_of_nonneg_right width hL.le
  nlinarith only [h₁, h₂, h₃, center, mul_pos hr hL]

/-- The winner rule in one cell cannot select two
different positive winners for the same input row and output column. -/
theorem uniqueWinner {E : Type*} (score : E → ℝ) {e f : E}
    (he : ∀ g, g ≠ e → score g < score e)
    (hf : ∀ g, g ≠ f → score g < score f) : e = f := by
  by_contra h
  exact (he f (Ne.symm h)).asymm (hf e h)

/-- The test formulation implies the rank inequality for every subset
of occurrences by testing the closures of the allowed parts. -/
theorem permissionRank {E J : Type*} [DecidableEq E] [Fintype J]
    (P : J → Finset E) (rank : Finset E → ℕ) (cl : Finset E → Finset E)
    (contains : ∀ A, A ⊆ cl A) (sameRank : ∀ A, rank (cl A) = rank A)
    (closed : ∀ A, cl (cl A) = cl A)
    (hit : ∀ (U : Finset E) (F : J → Finset E), (∀ j, cl (F j) = F j) →
      ∑ j, rank (F j) < U.card → ∃ j, ∃ e ∈ P j, e ∈ U ∧ e ∉ F j)
    (U : Finset E) : U.card ≤ ∑ j, rank (U ∩ P j) := by
  by_contra! h
  obtain ⟨j,e,he,hu,out⟩ := hit U (fun j => cl (U ∩ P j)) (fun _ => closed _)
    (by simpa only [sameRank] using h)
  exact out (contains _ (mem_inter.mpr ⟨hu,he⟩))

/-- An empty-cell pattern of positive regular degree contains a perfect
matching. The two parts can be arbitrary finite types of equal size. -/
theorem regularMatching {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (A : X → Finset Y) (size : Fintype.card X = Fintype.card Y)
    {d : ℕ} (hd : 0 < d) (row : ∀ x, (A x).card = d)
    (col : ∀ y, (univ.filter fun x => y ∈ A x).card = d) :
    ∃ f : X ≃ Y, ∀ x, f x ∈ A x := by
  classical
  have hall : ∀ s : Finset X, s.card ≤ (s.biUnion A).card := by
    intro s
    let t := s.biUnion A
    have eq (x : X) (hx : x ∈ s) : ∑ y ∈ t, (if y ∈ A x then 1 else 0 : ℕ) = d := by
      rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr, row]
      exact fun y hy => mem_biUnion.mpr ⟨x,hx,hy⟩
    have le (y : Y) : ∑ x ∈ s, (if y ∈ A x then 1 else 0 : ℕ) ≤ d := by
      rw [← card_filter, ← col y]
      exact card_le_card (filter_subset_filter _ (subset_univ s))
    apply Nat.le_of_mul_le_mul_right _ hd
    calc
      s.card*d = ∑ _x ∈ s, d := by simp
      _ = ∑ x ∈ s, ∑ y ∈ t, (if y ∈ A x then 1 else 0 : ℕ) :=
        sum_congr rfl fun x hx => (eq x hx).symm
      _ = ∑ y ∈ t, ∑ x ∈ s, (if y ∈ A x then 1 else 0 : ℕ) := sum_comm
      _ ≤ ∑ _y ∈ t, d := sum_le_sum fun y _ => le y
      _ = _ := by simp [t]
  obtain ⟨f, hinj, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj,size⟩), hf⟩

/-- Fill a d-regular set of vacant cells by d common labels, each appearing
once in every row and every column. Each vacancy receives exactly one label. -/
theorem completeCommonCells {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (A : X → Finset Y) (size : Fintype.card X = Fintype.card Y)
    (d : ℕ) (row : ∀ x, (A x).card = d)
    (col : ∀ y, (univ.filter fun x => y ∈ A x).card = d) :
    ∃ F : Fin d → (X ≃ Y), (∀ i x, F i x ∈ A x) ∧
      ∀ x y, y ∈ A x → ∃! i, F i x = y := by
  classical
  induction d generalizing A with
  | zero =>
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    intro x y hy
    rw [card_eq_zero.mp (row x)] at hy
    simp at hy
  | succ d ih =>
    obtain ⟨f,hf⟩ := regularMatching A size (Nat.succ_pos d) row col
    let B (x : X) := (A x).erase (f x)
    have rb (x : X) : (B x).card = d := by
      simp [B, card_erase_of_mem (hf x), row x]
    have cb (y : Y) : (univ.filter fun x => y ∈ B x).card = d := by
      have eq : (univ.filter fun x => y ∈ B x) =
          (univ.filter fun x => y ∈ A x).erase (f.symm y) := by
        ext x
        simp only [B, mem_filter, mem_univ, true_and, mem_erase]
        rw [Ne, Ne, ← f.apply_eq_iff_eq, f.apply_symm_apply]
        simp only [eq_comm]
      have he : f.symm y ∈ (univ.filter fun x => y ∈ A x) :=
        mem_filter.mpr ⟨mem_univ _, by simpa using hf (f.symm y)⟩
      rw [eq, card_erase_of_mem he, col]
      rfl
    obtain ⟨F,hF,uniq⟩ := ih B rb cb
    refine ⟨Fin.cases f F, ?_, ?_⟩
    · intro i x
      cases i using Fin.cases with
      | zero => exact hf x
      | succ k => exact (mem_erase.mp (hF k x)).2
    · intro x y hy
      by_cases h : y = f x
      · subst y
        refine ⟨0, rfl, ?_⟩
        intro i hi
        cases i using Fin.cases with
        | zero => rfl
        | succ k => exact False.elim ((mem_erase.mp (hF k x)).1 hi)
      · obtain ⟨k, hk, only⟩ := uniq x y (mem_erase.mpr ⟨h,hy⟩)
        refine ⟨k.succ, hk, ?_⟩
        intro i hi
        cases i using Fin.cases with
        | zero => exact False.elim (h (Eq.symm hi))
        | succ j => exact congrArg Fin.succ (only j hi)

end RotaRectangular

end Mod_Main


-- ============================================================
-- Module: RotaRectangular.Subdivision
-- ============================================================
noncomputable section Mod_Subdivision

/-
# A Sperner parity argument, without a triangulation library

A cochain assigns a bit to each finite vertex set, including the empty face.
We evaluate cochains on a subdivided simplex by recursively coning over the
subdivided facets. This avoids constructing an ambient triangulation and
identifying its interior faces. Cancellation is encoded by `boundary_boundary`.
-/

open Finset
namespace RotaRectangular.Subdivision

abbrev Bit := ZMod 2
abbrev Cochain (V : Type*) := Finset V → Bit

variable {V : Type*} [DecidableEq V]
private theorem cancel (x : Bit) : x + x = 0 := by
  rw [← two_mul, show (2 : Bit) = 0 by decide, zero_mul]

def boundary (f : Cochain V) (s : Finset V) : Bit := ∑ v ∈ s, f (s.erase v)

def cone (a : V) (f : Cochain V) (s : Finset V) : Bit :=
  if a ∈ s then 0 else f (insert a s)

theorem boundary_boundary (f : Cochain V) (s : Finset V) :
    boundary (boundary f) s = 0 := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [boundary]
  | insert a s ha ih =>
    unfold boundary at *
    rw [sum_insert ha, erase_insert ha]
    have aux (x : V) (hx : x ∈ s) :
        (∑ v ∈ (insert a s).erase x, f (((insert a s).erase x).erase v)) =
        f (s.erase x) + ∑ v ∈ s.erase x, f (insert a ((s.erase x).erase v)) := by
      have hax : a ≠ x := by rintro rfl; contradiction
      have h : a ∉ s.erase x := fun h => ha (mem_erase.mp h).2
      rw [erase_insert_of_ne hax, sum_insert h, erase_insert h]
      congr 1
      exact sum_congr rfl fun v hv => by
        rw [erase_insert_of_ne (show a ≠ v by rintro rfl; contradiction)]
    rw [sum_congr rfl aux, sum_add_distrib, ih (fun t => f (insert a t)), add_zero, cancel]

theorem cone_boundary (a : V) (f : Cochain V) :
    cone a (boundary f) + boundary (cone a f) = f := by
  funext s
  simp only [Pi.add_apply, cone, boundary]
  by_cases ha : a ∈ s
  · rw [if_pos ha, zero_add, sum_eq_single_of_mem a ha]
    · simp [insert_erase ha]
    · intro y _ hy
      simp [mem_erase, ha, Ne.symm hy]
  · rw [if_neg ha, sum_insert ha, erase_insert ha, add_assoc]
    have aux (x : V) (hx : x ∈ s) :
        f ((insert a s).erase x) =
          if a ∈ s.erase x then 0 else f (insert a (s.erase x)) := by
      have hxa : x ≠ a := by rintro rfl; contradiction
      simp [erase_insert_of_ne hxa.symm, mem_erase, ha]
    rw [sum_congr rfl aux, cancel, add_zero]

variable (b : Finset V → V)

/-- One barycentric subdivision, with the vertex count as recursion parameter. -/
def subdivide : ℕ → Cochain V → Cochain V
  | 0, f, _ => f ∅
  | m+1, f, s => ∑ x ∈ s, subdivide m (cone (b s) f) (s.erase x)

theorem subdivide_add (m : ℕ) (f g : Cochain V) :
    subdivide b m (f + g) = subdivide b m f + subdivide b m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    funext s
    have e : cone (b s) (f + g) = cone (b s) f + cone (b s) g := by
      funext t
      simp [cone]
      split <;> simp
    simp only [subdivide, e, ih, Pi.add_apply, sum_add_distrib]

theorem subdivide_boundary (m : ℕ) (f : Cochain V) :
    subdivide b (m+1) (boundary f) = boundary (subdivide b m f) := by
  induction m generalizing f with
  | zero =>
    funext s
    simp [subdivide, cone, boundary]
  | succ m ih =>
    funext s
    rw [subdivide, boundary]
    have key := congrArg (subdivide b (m+1)) (cone_boundary (b s) f)
    rw [subdivide_add, ih] at key
    rw [← key]
    simp only [Pi.add_apply, sum_add_distrib]
    rw [show (∑ x ∈ s, boundary (subdivide b m (cone (b s) f)) (s.erase x)) = 0
        from boundary_boundary _ _, add_zero]

/-- Evaluate on the result of n successive subdivisions. -/
def repeatSub : ℕ → ℕ → Cochain V → Cochain V
  | 0, _, f => f
  | n+1, m, f => subdivide b m (repeatSub n m f)

theorem repeatSub_boundary (n m : ℕ) (f : Cochain V) :
    repeatSub b n (m+1) (boundary f) = boundary (repeatSub b n m f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repeatSub, repeatSub, ih, subdivide_boundary]


/-- Recursively cone over a subdivided facet, keeping nondegenerate faces. -/
inductive Child : Finset V → Finset V → Prop
  | empty : Child ∅ ∅
  | step {s t : Finset V} {x : V} (hx : x ∈ s) (prev : Child (s.erase x) t)
      (fresh : b s ∉ t) : Child s (insert (b s) t)

theorem Child.card {s t : Finset V} (h : Child b s t) : t.card = s.card := by
  induction h with
  | empty => rfl
  | @step s t x hx _ fresh ih =>
    rw [card_insert_of_notMem fresh, ih, card_erase_add_one hx]

theorem distinguish {f g : Cochain V} {m : ℕ} {s : Finset V}
    (hs : s.card = m) (h : subdivide b m f s ≠ subdivide b m g s) :
    ∃ t, Child b s t ∧ f t ≠ g t := by
  induction m generalizing s f g with
  | zero =>
    obtain rfl := card_eq_zero.mp hs
    exact ⟨∅, .empty, h⟩
  | succ m ih =>
    rw [subdivide, subdivide] at h
    have h' : ∃ x ∈ s, subdivide b m (cone (b s) f) (s.erase x) ≠
        subdivide b m (cone (b s) g) (s.erase x) := by
      by_contra! hh
      exact h (sum_congr rfl hh)
    obtain ⟨x,hx,hx'⟩ := h'
    obtain ⟨t,ht,ht'⟩ := ih (by rw [card_erase_of_mem hx, hs, Nat.add_sub_cancel]) hx'
    by_cases hb : b s ∈ t
    · simp [cone, hb] at ht'
    · exact ⟨_, .step hx ht hb, by simpa [cone,hb] using ht'⟩

theorem repeatSub_zero (n m : ℕ) : repeatSub b n m 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [repeatSub, ih]
    have h := subdivide_add b m 0 0
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem repeatSub_congr (n : ℕ) {m : ℕ} {s : Finset V} {P : Finset V → Prop}
    {f g : Cochain V} (hs : s.card = m) (hP : P s)
    (stable : ∀ s t, Child b s t → P s → P t)
    (hfg : ∀ t, t.card = m → P t → f t = g t) :
    repeatSub b n m f s = repeatSub b n m g s := by
  induction n generalizing s with
  | zero => exact hfg s hs hP
  | succ n ih =>
    rw [repeatSub, repeatSub]
    by_contra h
    obtain ⟨t,ht,ht'⟩ := distinguish b hs h
    exact ht' (ih (ht.card.trans hs) (stable _ _ ht hP))

variable {A : Type*} [DecidableEq A]

def rainbow (c : V → A) (T : Finset A) : Cochain V :=
  fun s => if s.image c = T then 1 else 0

/-- An injection onto T contributes one facet colored by T minus a fixed label.
A single repeated color gives two such facets, which cancel modulo two. -/
theorem rainbow_boundary {T : Finset A} {a : A} (ha : a ∈ T)
    {c : V → A} {s : Finset V} (hs : s.card = T.card) (hc : ∀ x ∈ s, c x ∈ T) :
    boundary (rainbow c (T.erase a)) s = rainbow c T s := by
  by_cases hh : ∃ v ∈ s, (s.erase v).image c = T.erase a
  · obtain ⟨v,hvs,hdel⟩ := hh
    let t := s.erase v
    have hv : v ∉ t := notMem_erase _ _
    have ht : t.image c = T.erase a := hdel
    have heq : s = insert v t := (insert_erase hvs).symm
    rw [heq] at hc hs ⊢
    rw [boundary, sum_insert hv, erase_insert hv]
    have hc' : c v ∈ T := hc _ (mem_insert_self ..)
    rw [card_insert_of_notMem hv] at hs
    have htcard : (t.image c).card = t.card := by
      rw [ht, card_erase_of_mem ha, ← hs, Nat.add_sub_cancel]
    have hi := card_image_iff.mp htcard
    have step (x : V) (hx : x ∈ t) :
        rainbow c (T.erase a) ((insert v t).erase x) = if c v = c x then 1 else 0 := by
      have hvx : v ≠ x := by rintro rfl; contradiction
      have hmiss : c x ∉ (t.erase x).image c := by
        intro h
        obtain ⟨y,hy,hyx⟩ := mem_image.mp h
        exact (mem_erase.mp hy).1 (hi (mem_erase.mp hy).2 hx hyx)
      rw [erase_insert_of_ne hvx, rainbow, image_insert, ← ht]
      by_cases hc : c v = c x
      · rw [hc, ← image_insert, insert_erase hx, if_pos rfl, if_pos rfl]
      · have hne : insert (c v) ((t.erase x).image c) ≠ t.image c :=
          fun he => by
            have hh := mem_image_of_mem c hx
            rw [← he] at hh
            exact (mem_insert.mp hh).elim (Ne.symm hc) hmiss
        rw [if_neg hne, if_neg hc]
    rw [sum_congr rfl step, rainbow, if_pos ht, rainbow, image_insert, ht]
    by_cases hca : c v = a
    · rw [hca, insert_erase ha, if_pos rfl]
      have aux (x : V) (hx : x ∈ t) : a ≠ c x := by
        have hh := mem_image_of_mem c hx
        rw [ht] at hh
        exact Ne.symm (mem_erase.mp hh).1
      rw [sum_eq_zero (fun x hx => if_neg (aux x hx)), add_zero]
    · have hmem : c v ∈ t.image c := by rw [ht]; exact mem_erase.mpr ⟨hca,hc'⟩
      obtain ⟨x,hx,hx'⟩ := mem_image.mp hmem
      rw [sum_eq_single_of_mem x hx, if_pos hx'.symm, cancel]
      · have hne : insert (c v) (T.erase a) ≠ T := by
          intro he; have : a ∈ insert (c v) (T.erase a) := he.symm ▸ ha
          simp [Ne.symm hca] at this
        rw [if_neg hne]
      · intro y hy hyx
        exact if_neg (fun he => hyx (hi hy hx (he.symm.trans hx'.symm)))
  · rw [boundary, sum_eq_zero, rainbow, if_neg]
    · intro heq
      have hi : Set.InjOn c ↑s := card_image_iff.mp (by rw [heq,hs])
      obtain ⟨v,hv,hva⟩ := mem_image.mp (show a ∈ s.image c by rw [heq]; exact ha)
      refine hh ⟨v,hv,?_⟩
      ext b
      simp only [mem_image, mem_erase]
      constructor
      · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
        refine ⟨fun hh => hx (hi hx' hv (hh.trans hva.symm)),?_⟩
        rw [← heq]
        exact mem_image_of_mem c hx'
      · rintro ⟨hne,hb⟩
        rw [← heq] at hb
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
        exact ⟨x,⟨fun he => hne (he ▸ hva),hx⟩,rfl⟩
    · intro x hx
      exact if_neg (fun he => hh ⟨x,hx,he⟩)

theorem Child.forall_mem {s t : Finset V} (h : Child b s t) {p : V → Prop}
    (closed : ∀ S : Finset V, S.Nonempty → (∀ x ∈ S, p x) → p (b S))
    (hs : ∀ x ∈ s, p x) : ∀ x ∈ t, p x := by
  induction h with
  | empty => simp
  | @step s t x hx _ _ ih =>
    refine (forall_mem_insert _ _ p).mpr ⟨closed s ⟨x,hx⟩ hs, ih ?_⟩
    exact fun y hy => hs y (mem_erase.mp hy).2

/-- Sperner's lemma with a general averaging operation and a face condition.
The parity is one in every original face, for any number of subdivisions. -/
theorem parity (v : A → V) (hv : Function.Injective v) (c : V → A)
    (face : Finset A → V → Prop)
    (vertex : ∀ T a, a ∈ T → face T (v a))
    (closed : ∀ T S, S.Nonempty → (∀ x ∈ S, face T x) → face T (b S))
    (color : ∀ T x, face T x → c x ∈ T)
    (n : ℕ) (T : Finset A) :
    repeatSub b n T.card (rainbow c T) (T.image v) = 1 := by
  have congrFace (U : Finset A) (m : ℕ) (hm : U.card = m) (f g : Cochain V)
      (hfg : ∀ s : Finset V, s.card = m → (∀ x ∈ s, face U x) → f s = g s) :
      repeatSub b n m f (U.image v) = repeatSub b n m g (U.image v) := by
    refine repeatSub_congr b n (P := fun s => ∀ x ∈ s, face U x)
      (by rw [card_image_of_injective _ hv,hm]) ?_ ?_ hfg
    · exact forall_mem_image.mpr (vertex U)
    · exact fun _ _ h => Child.forall_mem b h (p := face U) (closed U)
  induction T using Finset.induction_on with
  | empty =>
    simp only [card_empty, image_empty]
    clear congrFace
    induction n with
    | zero => simp [repeatSub, rainbow]
    | succ n ih => exact ih
  | insert a T ha ih =>
    have eq := congrFace (insert a T) (T.card+1) (card_insert_of_notMem ha)
      (rainbow c (insert a T)) (boundary (rainbow c T)) (by
        intro s hs hs'
        have h := rainbow_boundary (mem_insert_self a T)
          (hs.trans (card_insert_of_notMem ha).symm) (fun x hx => color _ x (hs' x hx))
        rw [erase_insert ha] at h
        exact h.symm)
    rw [card_insert_of_notMem ha, eq, repeatSub_boundary, boundary, image_insert]
    have hnot : v a ∉ T.image v := by simpa [hv.eq_iff] using ha
    rw [sum_insert hnot, erase_insert hnot, ih, add_eq_left]
    refine sum_eq_zero ?_
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    let U := (insert a T).erase i
    have hu : U.card = T.card := by
      have hi' : i ∈ insert a T := mem_insert_of_mem hi
      simp [U,card_erase_of_mem hi',card_insert_of_notMem ha]
    have hm : U.image v = (insert (v a) (T.image v)).erase (v i) := by
      rw [← image_insert]
      exact image_erase hv _ _
    rw [← hm, congrFace U T.card hu (rainbow c T) 0, repeatSub_zero]
    · rfl
    · intro s _ hs
      apply if_neg
      intro he
      obtain ⟨x,hx,hxi⟩ := mem_image.mp (show i ∈ s.image c by rw [he]; exact hi)
      exact (mem_erase.mp (color U x (hs x hx))).1 hxi

end RotaRectangular.Subdivision

end Mod_Subdivision


-- ============================================================
-- Module: RotaRectangular.Simplex
-- ============================================================
noncomputable section Mod_Simplex

/-
# The simplex lemma for simultaneous hits

Barycentric subdivision shrinks the mesh by at least a fixed factor. The
open-cover form of the simplex lemma follows from a Lebesgue number for
the support-restricted cover and the parity argument in `Subdivision.lean`.
-/

open Finset
namespace RotaRectangular

/-- A probability vector on the finite set of rank tests. -/
abbrev TestSimplex (A : Type*) [Fintype A] :=
  {p : A → ℝ // (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1}

namespace Subdivision

variable {A : Type*} [Fintype A]

theorem coord_le_one (p : TestSimplex A) (a : A) : p.val a ≤ 1 :=
  (single_le_sum (s := univ) (f := p.val) (fun y _ => p.property.1 y) (mem_univ a)).trans
    p.property.2.le

theorem compact_simplex (A : Type*) [Fintype A] : CompactSpace (TestSimplex A) := by
  refine (isCompact_iff_compactSpace (s := {p : A → ℝ | (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1})).mp ?_
  refine IsCompact.of_isClosed_subset (s := Set.Icc (0 : A → ℝ) 1) isCompact_Icc ?_ ?_
  · have hsum : Continuous (fun p : A → ℝ => ∑ i, p i) :=
      continuous_finsetSum _ (fun a _ => continuous_apply a)
    exact (isClosed_le continuous_const (continuous_id : Continuous (fun p : A → ℝ => p))).inter
      (isClosed_eq hsum continuous_const)
  · intro p hp
    exact ⟨hp.1, fun a => coord_le_one (A := A) ⟨p,hp⟩ a⟩

variable [DecidableEq A]

def vertex (a : A) : TestSimplex A :=
  ⟨fun i => if i = a then 1 else 0, fun i => by dsimp; split <;> simp, by simp⟩

theorem vertex_injective : Function.Injective (vertex (A := A)) := by
  intro a b hab
  have he := congrArg (fun p : TestSimplex A => p.val a) hab
  by_contra h
  simp [vertex,h] at he

variable [Nonempty A]

/-- The empty case is never used to cone a nonempty simplex. -/
def midpoint (s : Finset (TestSimplex A)) : TestSimplex A :=
  if h : s.Nonempty then
    ⟨fun i => (∑ x ∈ s, x.val i) / s.card,
      fun i => div_nonneg (sum_nonneg (fun x _ => x.property.1 i)) (Nat.cast_nonneg _),
      by
        dsimp only
        rw [← sum_div, sum_comm]
        simp only [fun (x : TestSimplex A) => x.property.2, sum_const, nsmul_eq_mul,
          mul_one, div_self (show (s.card : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (card_pos.mpr h).ne')]⟩
  else vertex (Classical.arbitrary A)

theorem midpoint_apply (s : Finset (TestSimplex A)) (hs : s.Nonempty) (i : A) :
    (midpoint s).val i = (∑ x ∈ s, x.val i) / s.card := by
  simp [midpoint, hs]

def face (T : Finset A) (x : TestSimplex A) : Prop := ∀ a, 0 < x.val a → a ∈ T

theorem midpoint_face (T : Finset A) (s : Finset (TestSimplex A)) (hs : s.Nonempty)
    (h : ∀ x ∈ s, face T x) : face T (midpoint s) := by
  intro i hi
  by_contra hnot
  have he : ∑ x ∈ s, x.val i = 0 := sum_eq_zero fun x hx =>
    le_antisymm (le_of_not_gt fun hp => hnot (h x hx i hp)) (x.property.1 i)
  simp [midpoint_apply s hs i, he] at hi


theorem dist_mean_le (s : Finset (TestSimplex A)) (hs : s.Nonempty) (x : TestSimplex A)
    (d : ℝ) (hd : 0 ≤ d) (h : ∑ y ∈ s, dist y x ≤ s.card * d) :
    dist (midpoint s) x ≤ d := by
  change dist (midpoint s).val x.val ≤ d
  refine (dist_pi_le_iff hd).mpr ?_
  intro a
  rw [Real.dist_eq,midpoint_apply s hs]
  have hpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  have eq : (∑ y ∈ s, y.val a) / s.card - x.val a =
      (∑ y ∈ s, (y.val a - x.val a)) / s.card := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sub_div,mul_div_cancel_left₀ _ hpos.ne']
  rw [eq,abs_div,abs_of_pos hpos, div_le_iff₀ hpos, mul_comm d]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum ?_).trans h)
  intro y _
  rw [← Real.dist_eq]
  exact dist_le_pi_dist y.val x.val a

theorem mean_ball (x : TestSimplex A) {d : ℝ} (hd : 0 ≤ d)
    (s : Finset (TestSimplex A)) (hs : s.Nonempty)
    (h : ∀ y ∈ s, dist y x ≤ d) : dist (midpoint s) x ≤ d := by
  apply dist_mean_le s hs x d hd
  simpa using sum_le_sum h

def ratio (A : Type*) [Fintype A] : ℝ := 1 - 1 / Fintype.card A

omit [DecidableEq A] in
theorem ratio_nonneg (A : Type*) [Fintype A] [Nonempty A] : 0 ≤ ratio A := by
  have h : (1 : ℝ) ≤ Fintype.card A := Nat.one_le_cast.mpr Fintype.card_pos
  exact sub_nonneg.mpr ((div_le_iff₀ (lt_of_lt_of_le zero_lt_one h)).mpr (by simpa using h))

omit [DecidableEq A] in
theorem ratio_lt_one (A : Type*) [Fintype A] [Nonempty A] : ratio A < 1 :=
  sub_lt_self _ (div_pos zero_lt_one (Nat.cast_pos.mpr Fintype.card_pos))

theorem shrink_vertex {s : Finset (TestSimplex A)} (hs : s.card ≤ Fintype.card A)
    {x : TestSimplex A} (hx : x ∈ s) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ y ∈ s, dist y x ≤ d) : dist (midpoint s) x ≤ ratio A * d := by
  classical
  refine dist_mean_le s ⟨x,hx⟩ x _ (mul_nonneg (ratio_nonneg A) hd) ?_
  have hpos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hq : (s.card : ℝ) / Fintype.card A ≤ 1 :=
    (div_le_iff₀ hpos).mpr (by rw [one_mul]; exact Nat.cast_le.mpr hs)
  have hc : ((s.erase x).card : ℝ) ≤ s.card * ratio A := by
    rw [card_erase_of_mem hx, Nat.cast_sub (card_pos.mpr ⟨x,hx⟩), Nat.cast_one,
      ratio, mul_sub, mul_one, ← mul_div_assoc, mul_one]
    exact sub_le_sub_left hq _
  calc
    _ = ∑ y ∈ s.erase x, dist y x := by rw [← add_sum_erase s (fun y => dist y x) hx, dist_self, zero_add]
    _ ≤ ∑ _ ∈ s.erase x, d := sum_le_sum fun y hy => h y (mem_erase.mp hy).2
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hc hd


open scoped Classical

/-- Nested faces have close barycenters because the largest face contains
each of its own vertices with weight at least 1 / |A|. -/
theorem shrink {s t : Finset (TestSimplex A)} (ht : Child midpoint s t)
    (hs : s.card ≤ Fintype.card A) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ d) :
    ∀ x ∈ t, ∀ y ∈ t, dist x y ≤ ratio A * d := by
  induction ht with
  | empty => simp
  | @step s t x hx prev _ ih =>
    have hd' := mul_nonneg (ratio_nonneg A) hd
    have hnear : ∀ y ∈ t, dist y (midpoint s) ≤ ratio A * d := by
      apply Child.forall_mem midpoint prev (p := fun y => dist y (midpoint s) ≤ ratio A * d)
        (mean_ball (midpoint s) hd')
      intro y hy
      have hy' := (mem_erase.mp hy).2
      rw [dist_comm]
      exact shrink_vertex hs hy' hd (fun z hz => h z hz y hy')
    have hsmall := ih ((card_le_card (erase_subset _ _)).trans hs)
      (fun y hy z hz => h y (mem_erase.mp hy).2 z (mem_erase.mp hz).2)
    intro y hy z hz
    rcases mem_insert.mp hy with rfl|hy
    · rcases mem_insert.mp hz with rfl|hz
      · simpa only [dist_self] using hd'
      · rw [dist_comm]; exact hnear z hz
    · rcases mem_insert.mp hz with rfl|hz
      · exact hnear y hy
      · exact hsmall y hy z hz

theorem witness {s : Finset (TestSimplex A)} {f : Cochain (TestSimplex A)}
    {n m : ℕ} (hs : s.card = m) (hm : m ≤ Fintype.card A)
    (h : repeatSub midpoint n m f s ≠ 0)
    {d : ℝ} (hd : 0 ≤ d) (mesh : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ d) :
    ∃ t, f t ≠ 0 ∧ ∀ x ∈ t, ∀ y ∈ t, dist x y ≤ ratio A ^ n * d := by
  induction n generalizing s d with
  | zero => exact ⟨s,h,by simpa only [pow_zero,one_mul] using mesh⟩
  | succ n ih =>
    have h' : repeatSub midpoint (n+1) m f s ≠ repeatSub midpoint (n+1) m 0 s := by
      rw [repeatSub_zero]; exact h
    rw [repeatSub, repeatSub] at h'
    obtain ⟨u,hu,hu'⟩ := distinguish midpoint hs h'
    rw [repeatSub_zero] at hu'
    rw [pow_succ,mul_assoc]
    exact ih ((Child.card midpoint hu).trans hs) hu'
      (mul_nonneg (ratio_nonneg A) hd) (shrink hu (hs.le.trans hm) hd mesh)

/-- Given any support-respecting coloring, find all colors in a set of
diameter at most the indicated power of the contraction factor. -/
theorem small_rainbow (c : TestSimplex A → A) (hc : ∀ x : TestSimplex A, 0 < x.val (c x)) (n : ℕ) :
    ∃ t : Finset (TestSimplex A), t.image c = univ ∧
      ∀ x ∈ t, ∀ y ∈ t, dist x y ≤ ratio A ^ n := by
  have hp := parity midpoint vertex vertex_injective c face
    (fun T a ha i hi => by
      by_cases h : i = a
      · exact h.symm ▸ ha
      · simp [vertex,h] at hi)
    midpoint_face (fun _ x hx => hx _ (hc x)) n univ
  have mesh : ∀ x ∈ univ.image (vertex (A := A)), ∀ y ∈ univ.image (vertex (A := A)),
      dist x y ≤ 1 := by
    intro x _ y _
    change dist x.val y.val ≤ 1
    refine (dist_pi_le_iff zero_le_one).mpr fun a => ?_
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [coord_le_one x a,coord_le_one y a,x.property.1 a,y.property.1 a]
  obtain ⟨t,ht,small⟩ := witness (card_image_of_injective univ vertex_injective)
    (card_univ.le) (hp.trans_ne one_ne_zero) zero_le_one mesh
  refine ⟨t,?_,by simpa using small⟩
  by_contra h
  simp [rainbow,h] at ht

end Subdivision

open Subdivision

/-- The open-cover form of the simplex lemma, also known as KKM. -/
theorem simplexOpen {A : Type*} [Fintype A] [Nonempty A]
    (U : A → Set (TestSimplex A)) (hU : ∀ a, IsOpen (U a))
    (cover : ∀ p : TestSimplex A, ∃ a, 0 < p.val a ∧ p ∈ U a) :
    ∃ p, ∀ a, p ∈ U a := by
  classical
  let W := fun a => {p : TestSimplex A | 0 < p.val a} ∩ U a
  have hopen : ∀ a, IsOpen (W a) := fun a =>
    (isOpen_lt continuous_const ((continuous_apply a).comp continuous_subtype_val)).inter (hU a)
  have hcover : Set.univ ⊆ ⋃ a, W a := fun p _ => Set.mem_iUnion.mpr (cover p)
  let := compact_simplex A
  obtain ⟨d,hd,hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen hcover
  choose c hc using fun p => hball p (Set.mem_univ p)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hd (ratio_lt_one A)
  obtain ⟨t,ht,small⟩ := small_rainbow c
    (fun p => (hc p (Metric.mem_ball_self hd)).1) n
  have hmem (i : A) : ∃ y ∈ t, c y = i := mem_image.mp (ht.symm ▸ mem_univ i)
  obtain ⟨x,hx,_⟩ := hmem (Classical.arbitrary A)
  refine ⟨x,fun a => ?_⟩
  obtain ⟨y,hy,rfl⟩ := hmem a
  exact (hc y (Metric.mem_ball.mpr ((small x hx y hy).trans_lt hn))).2

/-- Lemma 3.1. Admissibility and nonnegativity are unnecessary here.
They are used only in the application to the permissions. -/
theorem simultaneousHits {A P : Type*} [Fintype A] [Nonempty A]
    (hit : P → A → Prop) (w : TestSimplex A → P → ℝ)
    (hw : ∀ e, Continuous (fun p => w p e))
    (cover : ∀ p : TestSimplex A, ∃ a, 0 < p.val a ∧ ∃ e, hit e a ∧ 0 < w p e) :
    ∃ p, ∀ a, ∃ e, hit e a ∧ 0 < w p e := by
  refine simplexOpen (fun a => {p | ∃ e, hit e a ∧ 0 < w p e}) ?_ cover
  intro a
  rw [Set.ofPred_exists]
  refine isOpen_iUnion fun e => ?_
  by_cases h : hit e a
  · simp only [h,true_and]
    exact isOpen_lt continuous_const (hw e)
  · simp [h]

end RotaRectangular

end Mod_Simplex


-- ============================================================
-- Module: RotaRectangular.Parameters
-- ============================================================
section Mod_Parameters

/- Section 6. Disjoint pairs of algebraically independent multipliers require
at least one parameter per ratio. We count both members of each pair in the
algebraic matroid, adjoining the denominators to the parameters. -/


namespace RotaRectangular
open AlgebraicIndependent Cardinal

theorem independentReals (ι : Type*) [Finite ι] :
    ∃ x : ι → ℝ, AlgebraicIndependent ℚ x := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℝ
  have inf : Infinite s := by
    by_contra! fin
    let K := Algebra.adjoin ℚ (Set.range ((↑) : s → ℝ))
    have alg : Algebra.IsAlgebraic K ℝ := hs.isAlgebraic
    have small : #K ≤ ℵ₀ := by
      rw [← Cardinal.mk_congr hs.1.aevalEquiv.toEquiv]
      exact MvPolynomial.cardinalMk_le_max.trans
        (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl)
    exact aleph0_lt_mk (α := ℝ) |>.not_ge
      ((Algebra.IsAlgebraic.cardinalMk_le_max K ℝ).trans (max_le small le_rfl))
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let f : ι → s := fun i => Infinite.natEmbedding s (e i).val
  exact ⟨_, hs.1.comp f (fun _ _ h => e.injective
    (Fin.ext ((Infinite.natEmbedding s).injective h)))⟩

private theorem rationalInClosure {S : Set ℝ} {z : ℝ}
    (hz : z ∈ IntermediateField.adjoin ℚ S) :
    z ∈ (matroid ℚ ℝ).closure S := by
  rw [matroid_closure_eq]
  let K := Algebra.adjoin ℚ S
  let L := Subalgebra.algebraicClosure K ℝ
  change z ∈ L
  refine IntermediateField.adjoin_induction ℚ (p := fun x _ => x ∈ L)
    (fun x hx => ?_) (fun a => ?_) (fun _ _ _ _ => add_mem) (fun _ _ => ?_)
    (fun _ _ _ _ => mul_mem) hz
  · exact L.algebraMap_mem (⟨x,Algebra.subset_adjoin hx⟩ : K)
  · exact L.algebraMap_mem (algebraMap ℚ K a)
  · exact fun h => IsAlgebraic.inv (R := K) h

private theorem rng {T : Type*} [Fintype T] (f : T → ℝ) :
    (Set.range f).encard ≤ (Fintype.card T : ℕ∞) := by
  rw [← Set.image_univ]
  simpa [Set.encard_univ] using Set.encard_image_le f Set.univ

/-- The parameters may themselves depend on the multipliers.
Absolute values ensure that the actual perturbation factors are positive. -/
theorem parameterCount {I J P : Type*} [Fintype I] [Fintype J]
    (x : P → ℝ) (hx : AlgebraicIndependent ℚ x)
    (pair : Bool × I → P) (hd : Function.Injective pair)
    (v : J → ℝ) (h : ∀ i, |x (pair (true,i))| / |x (pair (false,i))| ∈
      IntermediateField.adjoin ℚ (Set.range v)) :
    Fintype.card I ≤ Fintype.card J := by
  let y := x ∘ pair
  let b (i : I) := y (false,i)
  let S := Set.range v ∪ Set.range b
  let M := matroid ℚ ℝ
  have hi := hx.comp pair hd
  have ind : M.Indep (Set.range y) := matroid_indep_iff.mpr hi.to_subtype_range
  have inside : Set.range y ⊆ M.closure S := by
    rintro _ ⟨⟨t,i⟩,rfl⟩
    apply rationalInClosure
    let K := IntermediateField.adjoin ℚ S
    have hb : b i ∈ K := IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨i,rfl⟩)
    cases t
    · exact hb
    have ha : |b i| ∈ K := by
      rcases le_total 0 (b i) with pos|neg
      · rwa [abs_of_nonneg pos]
      · rw [abs_of_nonpos neg]
        exact neg_mem hb
    have hr : |y (true,i)| / |b i| ∈ K :=
      IntermediateField.adjoin.mono ℚ _ _ Set.subset_union_left (h i)
    have hm := mul_mem hr ha
    rw [div_mul_cancel₀ _ (abs_ne_zero.mpr (hi.ne_zero (false,i)))] at hm
    rcases le_total 0 (y (true,i)) with pos|neg
    · rwa [abs_of_nonneg pos] at hm
    · rw [abs_of_nonpos neg] at hm
      simpa using neg_mem hm
  have le := ind.encard_le_eRk_of_subset inside
  rw [M.eRk_closure_eq] at le
  have le' : (Fintype.card (Bool × I) : ℕ∞) ≤ M.eRk S := by
    have hcard : ENat.card (Bool × I) ≤ (Set.range y).encard := hi.injective.encard_range
    rw [ENat.card_eq_coe_fintype_card] at hcard
    exact hcard.trans le
  have low := le'.trans ((M.eRk_le_encard _).trans
    ((Set.encard_union_le _ _).trans (add_le_add (rng v) (rng b))))
  have key : 2 * Fintype.card I ≤ Fintype.card J + Fintype.card I := by
    simp [Fintype.card_prod] at low
    exact_mod_cast low
  omega

end RotaRectangular

end Mod_Parameters


-- ============================================================
-- Module: RotaRectangular.Scores
-- ============================================================
noncomputable section Mod_Scores

/- From compressed score budgets to simultaneous strict winners.
The finite set of active parameters is allowed to vary with the point
of the simplex. Its superlevel inequalities are *conclusions*. -/
open Finset
namespace RotaRectangular

variable {C K A : Type*} [Fintype C] [Fintype K]

def Wins (T : K → ℝ) (e : K) : Prop := 0 < T e ∧ ∀ f, f ≠ e → T f < T e

/-- The inputs to the dimension count for one distribution on the tests. -/
def ScoreBudget (m r : ℕ) (b : C → K → ℝ) : Prop :=
  ∃ (n : ℕ) (s : C → ℝ) (v cost : Fin n → ℝ) (L H S : ℝ),
    (∀ i, 0 ≤ s i) ∧ (∀ j, 0 ≤ cost j) ∧
    (∀ i, 0 < s i → ∃ e, 0 < b i e) ∧
    0 < L ∧ L ≤ 5 * ∑ i, s i ∧ (∑ j, cost j) ≤ H + r*S ∧
    m*H < 6*r*L ∧ 35*m*S ≤ 37*L ∧
    ∀ a : ℝ, 0 ≤ a → ∀ i, a < s i → ∀ e,
      b i e ∈ IntermediateField.adjoin ℚ (Set.range fun j : {j // a < cost j} => v j.val)

private theorem twoTied (T : K → ℝ) (positive : ∃ e, 0 < T e)
    (no : ¬∃ e, Wins T e) :
    ∃ x y, x ≠ y ∧ 0 < T x ∧ T x = T y := by
  classical
  obtain ⟨z,hz⟩ := positive
  obtain ⟨x,_,hmax⟩ := exists_max_image univ T ⟨z,mem_univ z⟩
  have hx := hz.trans_le (hmax z (mem_univ z))
  by_contra! bad
  exact no ⟨x, hx, fun y hy => lt_of_le_of_ne (hmax y (mem_univ y))
    (Ne.symm (bad x y hy.symm hx))⟩

/-- If every positive cell tied, its pair of winners would cost at least one
parameter at every cutoff. This contradicts the scale and center bounds. -/
theorem strictWinner {m r : ℕ} (hr : 0 < r) (hw : 36*r ≤ m) (b : C → K → ℝ)
    (hb : ScoreBudget m r b)
    (x : C × K → ℝ) (hx : AlgebraicIndependent ℚ x) :
    ∃ i e, Wins (fun f => |x (i,f)| * b i f) e := by
  classical
  obtain ⟨n,s,v,cost,L,H,S,hs,hc,hpos,hL,low,budget,center,scale,hpar⟩ := hb
  let D := {i // 0 < s i}
  have eq : ∑ i : D, s i.val = ∑ i, s i := by
    change ∑ i : {i // 0 < s i}, s i.val = ∑ i, s i
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => 0 < s i) s]
    exact (add_zero _).symm.trans (congrArg (_ + ·)
      (sum_eq_zero (fun i _ => le_antisymm (not_lt.mp i.property) (hs _))).symm)
  rw [← eq] at low
  by_contra bad
  apply noTotalTie (fun i : D => s i.val) cost (fun i => i.property) hc
    (r := (r : ℝ)) (m := (m : ℝ)) (by exact_mod_cast hr) (by exact_mod_cast hw)
    hL low budget center scale
  intro a ha
  let U := {i : D // a < s i.val}
  let V := {j // a < cost j}
  have ties (i : U) : ∃ e f, e ≠ f ∧ 0 < |x (i.val.val,e)| * b i.val.val e ∧
      |x (i.val.val,e)| * b i.val.val e = |x (i.val.val,f)| * b i.val.val f := by
    obtain ⟨e,he⟩ := hpos i.val.val i.val.property
    exact twoTied (fun f => |x (i.val.val,f)| * b i.val.val f)
      ⟨e, mul_pos (abs_pos.mpr (hx.ne_zero _)) he⟩
      (fun h => bad ⟨_,h⟩)
  choose e f hne he heq using ties
  let pair (q : Bool × U) : C × K := (q.2.val.val, if q.1 then e q.2 else f q.2)
  have inj : Function.Injective pair := by
    rintro ⟨t,i⟩ ⟨u,j⟩ h
    have eqij : i = j := Subtype.ext (Subtype.ext (congrArg Prod.fst h))
    subst j
    cases t <;> cases u <;> simp [pair,hne i,(hne i).symm] at h ⊢
  have count : Fintype.card U ≤ Fintype.card V := by
    apply parameterCount x hx pair inj (fun j : V => v j.val)
    intro i
    have bp : b i.val.val (e i) ≠ 0 := right_ne_zero_of_mul (he i).ne'
    have ratio : |x (pair (true,i))| / |x (pair (false,i))| =
        b i.val.val (f i) / b i.val.val (e i) := by
      rw [div_eq_div_iff (abs_ne_zero.mpr (hx.ne_zero _)) bp, mul_comm (b _ _)]
      exact heq i
    rw [ratio]
    exact div_mem (hpar a ha _ i.property _) (hpar a ha _ i.property _)
  simpa only [U,V,Fintype.card_subtype] using count

/-- The simple open cover used for the simultaneous choice. Ties give no
permission. A finite intersection of strict inequalities is open. -/
theorem winningHits [Fintype A] [Nonempty A] {m r : ℕ}
    (hr : 0 < r) (hw : 36*r ≤ m)
    (hit : C → K → A → Prop) (b : TestSimplex A → C → K → ℝ)
    (continuous : ∀ i e, Continuous fun p => b p i e)
    (sound : ∀ p i e, 0 < b p i e → ∃ a, 0 < p.val a ∧ hit i e a)
    (budgets : ∀ p, ScoreBudget m r (b p)) :
    ∃ permit : C → K → Prop, (∀ i e f, permit i e → permit i f → e = f) ∧
      ∀ a, ∃ i e, permit i e ∧ hit i e a := by
  classical
  obtain ⟨x,hx⟩ := independentReals (C × K)
  let T (p : TestSimplex A) (i : C) (e : K) := |x (i,e)| * b p i e
  have ct (i : C) (e : K) : Continuous fun p => T p i e :=
    continuous_const.mul (continuous i e)
  have op (i : C) (e : K) : IsOpen {p | Wins (T p i) e} := by
    unfold Wins
    rw [Set.ofPred_and,Set.ofPred_forall]
    apply (isOpen_lt continuous_const (ct i e)).inter
    apply isOpen_iInter_of_finite
    intro f
    by_cases h : f ≠ e
    · simp [h]
      exact isOpen_lt (ct i f) (ct i e)
    · simp [h]
  let O (a : A) := {p | ∃ i e, Wins (T p i) e ∧ hit i e a}
  have opened (a : A) : IsOpen (O a) := by
    simp only [O, Set.ofPred_exists]
    apply isOpen_iUnion
    intro i
    apply isOpen_iUnion
    intro e
    by_cases h : hit i e a
    · simpa [h] using op i e
    · simp [h]
  have cover (p : TestSimplex A) : ∃ a, 0 < p.val a ∧ p ∈ O a := by
    obtain ⟨i,e,w⟩ := strictWinner hr hw (b p) (budgets p) x hx
    have h := pos_of_mul_pos_right w.1 (abs_nonneg _)
    obtain ⟨a,ha,hit'⟩ := sound p i e h
    exact ⟨a,ha,i,e,w,hit'⟩
  obtain ⟨p,hp⟩ := simplexOpen O opened cover
  exact ⟨fun i => Wins (T p i), fun i _ _ h k => uniqueWinner _ h.2 k.2,hp⟩

end RotaRectangular

end Mod_Scores


-- ============================================================
-- Module: RotaRectangular.Partition
-- ============================================================
noncomputable section Mod_Partition

/- The assembly in Sections 2, 3 and 7 for actual Mathlib matroids.
We allow arbitrary sets in deficient tests. Taking closures preserves
their ranks, so this does not strengthen the permission requirement. -/
namespace RotaRectangular

open Finset RotaAllocation

abbrev Occ (m r : ℕ) := Fin m × Fin r
abbrev Cell (m : ℕ) := Fin m × Fin m
abbrev Test (m r : ℕ) (ρ : Finset (Occ m r) → ℕ) :=
  {a : Finset (Occ m r) × (Fin m → Finset (Occ m r)) // ∑ j, ρ (a.2 j) < a.1.card}

variable {m r : ℕ}

def Hits {ρ : Finset (Occ m r) → ℕ} (c : Cell m) (k : Fin r) (a : Test m r ρ) : Prop :=
  (c.1,k) ∈ a.val.1 ∧ (c.1,k) ∉ a.val.2 c.2

/-- A finite ground set of occurrences partitioned into prescribed bases. -/
structure RowRank (m r : ℕ) (ρ : Finset (Occ m r) → ℕ) : Prop extends RankLaw ρ where
  full : ρ univ = r
  rows : ∀ i, ρ (univ.image (fun k : Fin r => (i,k))) = r
  loopless : ∀ z, ρ {z} = 1

/-- The remaining analytic construction for Sections 3–6. No occurrence
allocation, rank-test selection or perturbed tie hypothesis is assumed. -/
def HasScores (m r : ℕ) (ρ : Finset (Occ m r) → ℕ) : Prop :=
  ∃ b : TestSimplex (Test m r ρ) → Cell m → Fin r → ℝ,
    (∀ i e, Continuous fun p => b p i e) ∧
    (∀ p i e, 0 < b p i e → ∃ a, 0 < p.val a ∧ Hits i e a) ∧
    ∀ p, ScoreBudget m r (b p)

def AnalyticStep (m r : ℕ) : Prop :=
  ∀ ρ, RowRank m r ρ → HasScores m r ρ

variable {α : Type*}

/-- Every occurrence belongs to precisely one column. Both the row projection
and the label projection are injective there, and its labels form a basis. -/
def Rainbow (M : Matroid α) (π : Occ m r → α) (Q : Fin m → Finset (Occ m r)) : Prop :=
  Partition univ Q ∧ ∀ j, (Q j).card = r ∧ Set.InjOn (Prod.fst : Occ m r → Fin m) ↑(Q j) ∧
    Set.InjOn π ↑(Q j) ∧ M.IsBase (π '' (Q j : Set (Occ m r)))

theorem rankOfRows (M : Matroid α) (π : Occ m r → α)
    (hm : 0 < m) (rank : M.eRank = r)
    (rows : ∀ i, M.IsBase (Set.range fun k => π (i,k))) :
    RowRank m r (occRank M π) := by
  have row (i : Fin m) : occRank M π (univ.image (fun k : Fin r => (i,k))) = r := by
    have he : π '' (↑(univ.image (fun k : Fin r => (i,k))) : Set (Occ m r)) =
        Set.range (fun k => π (i,k)) := by
      rw [coe_image, coe_univ, Set.image_image, Set.image_univ]
    have hh := occRank_cast M π (univ.image (fun k : Fin r => (i,k)))
    rw [he, (rows i).eRk_eq_eRank, rank] at hh
    exact_mod_cast hh
  refine ⟨occRank_law M π, le_antisymm ?_ ?_, row, ?_⟩
  · have h := M.eRk_le_eRank (π '' ((univ : Finset (Occ m r)) : Set (Occ m r)))
    rw [← occRank_cast, rank] at h
    exact_mod_cast h
  · exact (row ⟨0,hm⟩).symm.trans_le ((occRank_law M π).mono (subset_univ _))
  · rintro ⟨i,k⟩
    have hh := occRank_cast M π {(i,k)}
    rw [coe_singleton, Set.image_singleton,
      ((rows i).indep.subset (Set.singleton_subset_iff.mpr ⟨k,rfl⟩)).eRk_eq_encard,
      Set.encard_singleton] at hh
    exact_mod_cast hh

/-- The rectangular theorem reduced to the score construction. The zero-rank
case is unconditional and does not require a simplex of deficient tests. -/
theorem rectangularOfScores (M : Matroid α) (π : Occ m r → α)
    (hm : 0 < m) (width : 36*r ≤ m) (rank : M.eRank = r)
    (rows : ∀ i, M.IsBase (Set.range fun k => π (i,k)))
    (scores : 0 < r → AnalyticStep m r) :
    ∃ Q, Rainbow M π Q := by
  classical
  let ρ := occRank M π
  have law : RowRank m r ρ := rankOfRows M π hm rank rows
  have perms : ∃ P : Fin m → Finset (Occ m r), (∀ j, Set.InjOn (Prod.fst : Occ m r → Fin m) ↑(P j)) ∧
      ∀ U : Finset (Occ m r), U.card ≤ ∑ j, ρ (U ∩ P j) := by
    by_cases h : 0 < r
    · have zero : ρ ∅ = 0 := Nat.eq_zero_of_le_zero (law.bound _)
      have : Nonempty (Test m r ρ) :=
        ⟨⟨({(⟨0,hm⟩,⟨0,h⟩)},fun _ => ∅), by simp [zero]⟩⟩
      obtain ⟨b,hb,sound,bd⟩ := scores h ρ law
      obtain ⟨permit,adm,all⟩ := winningHits h width (@Hits m r ρ) b hb sound bd
      let P (j : Fin m) := univ.filter fun e : Occ m r => permit (e.1,j) e.2
      refine ⟨P, ?_, ?_⟩
      · rintro j ⟨i,k⟩ hk ⟨i',l⟩ hl (eq : i = i')
        subst i'
        exact Prod.ext rfl (adm (i,j) k l (mem_filter.mp hk).2 (mem_filter.mp hl).2)
      · intro U
        by_contra! bad
        let a : Test m r ρ := ⟨(U,fun j => U ∩ P j),bad⟩
        obtain ⟨⟨i,j⟩,k,hh,hu,hn⟩ := all a
        exact hn (mem_inter.mpr ⟨hu, mem_filter.mpr ⟨mem_univ _,hh⟩⟩)
    · refine ⟨fun _ => ∅, by simp, fun U => ?_⟩
      have hu := card_le_univ U
      simp [Occ,show r = 0 by omega] at hu
      simp [hu]
  obtain ⟨P,adm,ineq⟩ := perms
  obtain ⟨Q,part,sub,cols⟩ := selectBases univ P M π r rank
    (by simp [Occ]) (fun _ => subset_univ _) (fun U _ => ineq U)
  exact ⟨Q,part,fun j => ⟨(cols j).1,(adm j).mono (sub j),(cols j).2⟩⟩

end RotaRectangular

end Mod_Partition


-- ============================================================
-- Module: RotaRectangular.Profiles
-- ============================================================
noncomputable section Mod_Profiles

/-
# Closed profiles of a loopless finite matroid

The same threshold lift handles closure and the largest minimizer defining
the center. Monotonicity of the set map gives continuity in the uniform norm.
-/

open Finset RotaAllocation
namespace RotaRectangular

variable {E : Type*} [DecidableEq E] [Fintype E]
variable {ρ : Finset E → ℕ} (hl : RankLaw ρ) (h0 : ∀ e, ρ {e} = 1)

def cl (ρ : Finset E → ℕ) (S : Finset E) := univ.filter (fun e => ρ (insert e S) = ρ S)

@[simp] theorem mem_cl {S : Finset E} {e : E} : e ∈ cl ρ S ↔ ρ (insert e S) = ρ S := by
  simp [cl]

theorem cl_contains (ρ : Finset E → ℕ) (S : Finset E) : S ⊆ cl ρ S :=
  fun e he => mem_cl.mpr (by rw [insert_eq_of_mem he])

include hl

theorem cl_mono : Monotone (cl ρ) := by
  intro S T h e he
  apply mem_cl.mpr
  have hsub := hl.sub (insert e S) T
  rw [mem_cl.mp he, insert_union, union_eq_right.mpr h] at hsub
  have h' : ρ S ≤ ρ (insert e S ∩ T) := hl.mono (subset_inter (subset_insert _ _) h)
  have := hl.mono (subset_insert e T)
  omega

theorem cl_rank (S : Finset E) : ρ (cl ρ S) = ρ S := by
  suffices ∀ T ⊆ cl ρ S, ρ (T ∪ S) = ρ S by
    simpa only [union_eq_left.mpr (cl_contains ρ S)] using this (cl ρ S) Subset.rfl
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T _ ih =>
    intro h
    obtain ⟨ha,hT⟩ := insert_subset_iff.mp h
    rw [insert_union, mem_cl.mp (cl_mono hl (subset_union_right (s₁ := T)) ha), ih hT]

theorem cl_idem (S : Finset E) : cl ρ (cl ρ S) = cl ρ S := by
  refine Subset.antisymm ?_ (cl_contains _ _)
  intro e he
  apply mem_cl.mpr
  exact le_antisymm ((hl.mono (insert_subset_insert e (cl_contains ρ S))).trans
    ((mem_cl.mp he).trans (cl_rank hl S)).le) (hl.mono (subset_insert _ _))

theorem cl_empty (h : ∀ e, ρ {e} = 1) : cl ρ ∅ = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  have h' := mem_cl.mp hx
  have := hl.bound ∅
  simp [h] at h' this
  omega

omit hl

def cut (x : E → ℝ) (t : ℝ) := univ.filter fun e => t ≤ x e
def above (x : E → ℝ) (t : ℝ) := univ.filter fun e => t < x e
def levels (x : E → ℝ) := (univ.image x).filter (0 < ·)
def FlatProfile (ρ : Finset E → ℕ) (x : E → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ ∀ t, 0 < t → cl ρ (cut x t) = cut x t

omit [DecidableEq E] in
@[simp] theorem mem_cut {x : E → ℝ} {t : ℝ} {e : E} : e ∈ cut x t ↔ t ≤ x e := by simp [cut]
omit [DecidableEq E] in
@[simp] theorem mem_above {x : E → ℝ} {t : ℝ} {e : E} : e ∈ above x t ↔ t < x e := by simp [above]
omit [DecidableEq E] in
@[simp] theorem mem_levels {x : E → ℝ} {t : ℝ} :
    t ∈ levels x ↔ 0 < t ∧ ∃ e, x e = t := by simp [levels,and_comm]

omit [DecidableEq E] in
theorem cut_anti (x : E → ℝ) : Antitone (cut x) :=
  fun _ _ h _ he => mem_cut.mpr (h.trans (mem_cut.mp he))

omit [DecidableEq E] in
theorem above_eq_cut {x : E → ℝ} {t : ℝ} (h : (above x t).Nonempty) :
    ∃ u > t, above x t = cut x u := by
  obtain ⟨e,he,hle⟩ := exists_min_image _ x h
  refine ⟨_,mem_above.mp he,?_⟩
  exact Subset.antisymm (fun i hi => mem_cut.mpr (hle i hi))
    (fun i hi => mem_above.mpr ((mem_above.mp he).trans_le (mem_cut.mp hi)))

theorem above_flat (hl : RankLaw ρ) (h0 : ∀ e, ρ {e} = 1)
    {x : E → ℝ} (hx : FlatProfile ρ x) {t : ℝ} (ht : 0 ≤ t) :
    cl ρ (above x t) = above x t := by
  by_cases h : (above x t).Nonempty
  · obtain ⟨u,hu,r⟩ := above_eq_cut h
    rw [r]; exact hx.2 _ (ht.trans_lt hu)
  simp [not_nonempty_iff_eq_empty.mp h, cl_empty hl h0]

theorem card_levels (hl : RankLaw ρ) (h0 : ∀ e, ρ {e} = 1) {x : E → ℝ} (hx : FlatProfile ρ x) :
    (levels x).card ≤ ρ univ := by
  let r := fun t => ρ (cut x t)
  have h (u v : ℝ) (hu : u ∈ levels x) (hv : v ∈ levels x) (hlt : u < v) :
      r v < r u := by
    obtain ⟨_,e,rfl⟩ := mem_levels.mp hu
    have hne : e ∉ cl ρ (cut x v) := by
      rw [hx.2 _ (mem_levels.mp hv).1, mem_cut]
      exact hlt.not_ge
    have hmem := (mem_cut (x := x) (e := e)).mpr le_rfl
    exact lt_of_lt_of_le ((hl.mono (subset_insert e (cut x v))).lt_of_ne
      (Ne.symm (mt mem_cl.mpr hne))) (hl.mono (insert_subset hmem (cut_anti x hlt.le)))
  have hi : Set.InjOn r (levels x) := by
    intro u hu v hv heq
    rcases lt_trichotomy u v with l|l|l
    · exact False.elim ((h u v hu hv l).ne heq.symm)
    · exact l
    · exact False.elim ((h v u hv hu l).ne heq)
  rw [← card_image_iff.mpr hi]
  have hsub : (levels x).image r ⊆ Icc 1 (ρ univ) := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨hu,e,rfl⟩ := mem_levels.mp hu
    have h' : 1 ≤ ρ (cut x (x e)) := by
      rw [← h0 e]
      exact hl.mono (singleton_subset_iff.mpr (mem_cut.mpr le_rfl))
    exact mem_Icc.mpr ⟨h',hl.mono (subset_univ _)⟩
  simpa using card_le_card hsub


def liftProfile (φ : Finset E → Finset E) (x : E → ℝ) (e : E) : ℝ :=
  (insert 0 ((levels x).filter fun t => e ∈ φ (cut x t))).max' ⟨0, mem_insert_self ..⟩

theorem lift_nonneg (φ : Finset E → Finset E) (x : E → ℝ) (e : E) :
    0 ≤ liftProfile φ x e := le_max' _ _ (mem_insert_self ..)

theorem lift_cut {φ : Finset E → Finset E} (hφ : Monotone φ) (hemp : φ ∅ = ∅)
    (x : E → ℝ) {t : ℝ} (ht : 0 < t) : cut (liftProfile φ x) t = φ (cut x t) := by
  ext e
  rw [mem_cut]
  constructor
  · intro h
    have hmem : liftProfile φ x e ∈ insert 0 ((levels x).filter fun u => e ∈ φ (cut x u)) :=
      max'_mem _ _
    rcases mem_insert.mp hmem with hzero|he
    · exact False.elim ((ht.trans_le h).ne' hzero)
    exact hφ (cut_anti x h) (mem_filter.mp he).2
  · intro h
    have hne : (cut x t).Nonempty := by
      by_contra! hempty
      simp [hempty,hemp] at h
    obtain ⟨i,hi,hmin⟩ := exists_min_image _ x hne
    have hle := mem_cut.mp hi
    have hsub : cut x t ⊆ cut x (x i) := fun j hj => mem_cut.mpr (hmin j hj)
    exact hle.trans (le_max' _ _ (mem_insert_of_mem (mem_filter.mpr
      ⟨mem_levels.mpr ⟨ht.trans_le hle,i,rfl⟩,hφ hsub h⟩)))

theorem lift_le {φ : Finset E → Finset E} (hφ : Monotone φ) (hemp : φ ∅ = ∅)
    {x y : E → ℝ} {d : ℝ} (hd : 0 ≤ d) (h : ∀ i, x i ≤ y i + d) (e : E) :
    liftProfile φ x e ≤ liftProfile φ y e + d := by
  by_contra! hn
  have hpos := lift_nonneg φ y e
  have ht : 0 < liftProfile φ x e := by linarith
  have hu : 0 < liftProfile φ x e - d := by linarith
  have hleft : e ∈ φ (cut x (liftProfile φ x e)) := by
    rw [← lift_cut hφ hemp _ ht,mem_cut]
  have hsub : cut x (liftProfile φ x e) ⊆ cut y (liftProfile φ x e - d) := by
    intro i hi; rw [mem_cut] at *
    linarith [h i]
  have hr := hφ hsub hleft
  rw [← lift_cut hφ hemp _ hu,mem_cut] at hr
  linarith

theorem lift_continuous {φ : Finset E → Finset E} (hφ : Monotone φ) (hemp : φ ∅ = ∅) :
    Continuous (liftProfile φ) := by
  refine Metric.continuous_iff.mpr ?_
  intro x ε hε
  refine ⟨ε,hε,fun y hy => ?_⟩
  apply lt_of_le_of_lt _ hy
  refine (dist_pi_le_iff dist_nonneg).mpr ?_
  intro e
  rw [Real.dist_eq,abs_le]
  have h (i : E) := dist_le_pi_dist y x i
  simp only [Real.dist_eq,abs_le] at h
  have h1 := lift_le hφ hemp (x := y) (y := x) (d := dist y x) dist_nonneg
    (fun i => by linarith [h i]) e
  have h2 := lift_le hφ hemp (x := x) (y := y) (d := dist y x) dist_nonneg
    (fun i => by linarith [h i]) e
  constructor <;> linarith

def closeProfile (ρ : Finset E → ℕ) := liftProfile (cl ρ)

include hl h0

theorem close_cut (x : E → ℝ) {t : ℝ} (ht : 0 < t) :
    cut (closeProfile ρ x) t = cl ρ (cut x t) :=
  lift_cut (cl_mono hl) (cl_empty hl h0) x ht

theorem close_flat (x : E → ℝ) : FlatProfile ρ (closeProfile ρ x) := by
  refine ⟨lift_nonneg _ x, fun t ht => ?_⟩
  rw [close_cut hl h0 x ht,cl_idem hl]

theorem close_continuous : Continuous (closeProfile ρ) :=
  lift_continuous (cl_mono hl) (cl_empty hl h0)

theorem close_ge (x : E → ℝ) (e : E) : x e ≤ closeProfile ρ x e := by
  by_cases h : 0 < x e
  · rw [← mem_cut,close_cut hl h0 x h]
    exact cl_contains _ _ (mem_cut.mpr le_rfl)
  exact (le_of_not_gt h).trans (lift_nonneg _ _ _)

theorem close_id {x : E → ℝ} (hx : FlatProfile ρ x) : closeProfile ρ x = x := by
  ext e
  apply le_antisymm _ (close_ge hl h0 x e)
  by_contra! h
  have hmem : e ∈ cut (closeProfile ρ x) (closeProfile ρ x e) := mem_cut.mpr le_rfl
  have hpos := lt_of_le_of_lt (hx.1 e) h
  rw [close_cut hl h0 x hpos,hx.2 _ hpos,mem_cut] at hmem
  exact h.not_ge hmem

def shift (x c : E → ℝ) (s : ℝ) (e : E) := max (x e - s) (min (c e) (x e + s))
def compress (ρ : Finset E → ℕ) (x c : E → ℝ) (s : ℝ) := closeProfile ρ (shift x c s)

theorem compress_lipschitz (x c : E → ℝ) (s t : ℝ) (e : E) :
    |compress ρ x c s e - compress ρ x c t e| ≤ |s - t| := by
  have step (u v : ℝ) (h : |u-v| ≤ |s-t|) :
      compress ρ x c u e ≤ compress ρ x c v e + |s-t| := by
    refine lift_le (cl_mono hl) (cl_empty hl h0) (abs_nonneg _) ?_ e
    intro i
    have hh := abs_le.mp h
    have := abs_nonneg (s-t)
    unfold shift
    simp only [max_def,min_def]
    split_ifs <;> linarith
  have h₁ := step s t le_rfl
  have h₂ := step t s (abs_sub_comm t s).le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem compress_close {x : E → ℝ} (hx : FlatProfile ρ x) (c : E → ℝ)
    {s : ℝ} (hs : 0 ≤ s) (e : E) : |compress ρ x c s e - x e| ≤ s := by
  have he : shift x c 0 = x := by ext i; simp [shift]
  simpa [compress,he,close_id hl h0 hx,abs_of_nonneg hs] using compress_lipschitz hl h0 x c s 0 e

theorem compress_continuous {P : Type*} [TopologicalSpace P]
    {x c : P → E → ℝ} {s : P → ℝ}
    (hx : Continuous x) (hc : Continuous c) (hs : Continuous s) :
    Continuous (fun p => compress ρ (x p) (c p) (s p)) := by
  apply (close_continuous hl h0).comp
  refine continuous_pi fun i => ?_
  have hx' := (continuous_apply i).comp hx
  exact (hx'.sub hs).max (((continuous_apply i).comp hc).min (hx'.add hs))


omit hl h0

/-- Objective at a threshold, with the additive constant removed. -/
def cost (ρ : Finset E → ℕ) (m : ℕ) (U S : Finset E) : ℝ :=
  (m : ℝ) * ρ S - 2 * ((S ∩ U).card : ℝ)

def largest (ρ : Finset E → ℕ) (m : ℕ) (U S : Finset E) : Prop :=
  (∀ T, cost ρ m U S ≤ cost ρ m U T) ∧
    (∀ T, cost ρ m U T ≤ cost ρ m U S → T.card ≤ S.card)

theorem largest_exists (ρ : Finset E → ℕ) (m : ℕ) (U : Finset E) :
    ∃ S, largest ρ m U S := by
  classical
  obtain ⟨S,_,hS⟩ := exists_min_image univ (cost ρ m U) univ_nonempty
  let D := univ.filter fun T => cost ρ m U T ≤ cost ρ m U S
  obtain ⟨T,hT,hmax⟩ := exists_max_image D Finset.card
    ⟨S,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
  have ht := (mem_filter.mp hT).2
  exact ⟨T,fun B => ht.trans (hS B (mem_univ _)),
    fun B hb => hmax B (mem_filter.mpr ⟨mem_univ _,hb.trans ht⟩)⟩

def chooseCenter (ρ : Finset E → ℕ) (m : ℕ) (U : Finset E) :=
  Classical.choose (largest_exists ρ m U)

theorem center_spec (ρ : Finset E → ℕ) (m : ℕ) (U : Finset E) :
    largest ρ m U (chooseCenter ρ m U) := Classical.choose_spec (largest_exists ρ m U)

include hl

theorem chooseCenter_mono (m : ℕ) : Monotone (chooseCenter ρ m) := by
  intro U V h
  let S := chooseCenter ρ m U
  let T := chooseCenter ρ m V
  have sub : cost ρ m U (S ∩ T) + cost ρ m V (S ∪ T) ≤
      cost ρ m U S + cost ρ m V T := by
    have hcard : (S ∩ U).card + (T ∩ V).card ≤
        (S ∩ T ∩ U).card + ((S ∪ T) ∩ V).card := by
      rw [← card_union_add_card_inter,add_comm]
      apply Nat.add_le_add <;> apply card_le_card
      · intro e he
        simp only [mem_inter] at *
        exact ⟨⟨he.1.1,he.2.1⟩,he.1.2⟩
      · intro e he
        simp only [mem_inter,mem_union] at *
        exact he.elim (fun he => ⟨Or.inl he.1,h he.2⟩) (fun he => ⟨Or.inr he.1,he.2⟩)
    have hr : (ρ (S ∩ T) : ℝ) + ρ (S ∪ T) ≤ (ρ S : ℝ) + ρ T := by
      exact_mod_cast hl.sub S T
    have hc := Nat.cast_le (α := ℝ) |>.mpr hcard
    simp only [Nat.cast_add] at hc
    unfold cost
    linarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) m)]
  have hmin : cost ρ m U S ≤ cost ρ m U (S ∩ T) := (center_spec ρ m U).1 _
  have hsize : (S ∪ T).card ≤ T.card := (center_spec ρ m V).2 _ (by
    change cost ρ m V (S ∪ T) ≤ cost ρ m V T
    linarith)
  change S ⊆ T
  exact union_eq_right.mp (eq_of_subset_of_card_le subset_union_right hsize).symm

theorem chooseCenter_closed (m : ℕ) (U : Finset E) :
    cl ρ (chooseCenter ρ m U) = chooseCenter ρ m U := by
  let S := chooseCenter ρ m U
  have h : (S ∩ U).card ≤ (cl ρ S ∩ U).card :=
    card_le_card (inter_subset_inter_right (cl_contains ρ S))
  apply Eq.symm
  apply eq_of_subset_of_card_le (cl_contains _ _)
  apply (center_spec ρ m U).2
  change cost ρ m U (cl ρ S) ≤ cost ρ m U S
  unfold cost
  rw [cl_rank hl]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num)) _

include h0

theorem chooseCenter_empty {m : ℕ} (hm : 0 < m) : chooseCenter ρ m ∅ = ∅ := by
  let S : Finset E := chooseCenter ρ m ∅
  have h : cost ρ m ∅ S ≤ cost ρ m ∅ ∅ := (center_spec ρ m ∅).1 _
  have hρ : ρ ∅ = 0 := Nat.eq_zero_of_le_zero (hl.bound _)
  simp [cost,hρ] at h
  apply eq_empty_of_forall_notMem
  intro e he
  have hpos : 0 < ρ S := lt_of_lt_of_le (show 0 < ρ {e} by rw [h0]; decide) (hl.mono (singleton_subset_iff.mpr he))
  exact (mul_pos (Nat.cast_pos.mpr hm : (0 : ℝ) < m) (Nat.cast_pos.mpr hpos)).not_ge h

def center (ρ : Finset E → ℕ) (m : ℕ) := liftProfile (chooseCenter ρ m)

theorem center_cut {m : ℕ} (hm : 0 < m) (u : E → ℝ) {t : ℝ} (ht : 0 < t) :
    cut (center ρ m u) t = chooseCenter ρ m (cut u t) :=
  lift_cut (chooseCenter_mono hl m) (chooseCenter_empty hl h0 hm) u ht

theorem center_flat {m : ℕ} (hm : 0 < m) (u : E → ℝ) : FlatProfile ρ (center ρ m u) := by
  refine ⟨lift_nonneg _ _, fun t ht => ?_⟩
  rw [center_cut hl h0 hm u ht,chooseCenter_closed hl]

theorem center_continuous {m : ℕ} (hm : 0 < m) : Continuous (center ρ m) :=
  lift_continuous (chooseCenter_mono hl m) (chooseCenter_empty hl h0 hm)

theorem centerOptimal {m : ℕ} (hm : 0 < m) (u : E → ℝ) {t : ℝ} (ht : 0 < t)
    (S : Finset E) :
    (m : ℝ) * ρ (cut (center ρ m u) t) - 2 * ((cut (center ρ m u) t ∩ cut u t).card : ℝ)
      ≤ (m : ℝ) * ρ S - 2 * ((S ∩ cut u t).card : ℝ) := by
  rw [center_cut hl h0 hm u ht]
  exact (center_spec ρ m (cut u t)).1 S

end RotaRectangular

end Mod_Profiles


-- ============================================================
-- Module: RotaRectangular.Greedy
-- ============================================================
noncomputable section Mod_Greedy

/- A descending greedy scan saturates all superlevel sets simultaneously.
The induction removes a lightest element and appends it exactly when needed. -/
open Finset RotaAllocation
namespace RotaRectangular

variable {E : Type*} [DecidableEq E] [Fintype E] {ρ : Finset E → ℕ}
variable (hl : RankLaw ρ)

include hl

omit [Fintype E] in
theorem indepSubset {A B : Finset E} (hi : ρ B = B.card) (h : A ⊆ B) : ρ A = A.card := by
  have le := hl.sub A (B \ A)
  rw [union_sdiff_of_subset h] at le
  have := card_sdiff_add_card_eq_card h
  have := hl.bound (B \ A)
  have := hl.bound A
  omega

theorem greedyCuts (x : E → ℝ) (S : Finset E) :
    ∃ I ⊆ S, ρ I = I.card ∧ ∀ t : ℝ, ρ (S ∩ cut x t) = (I ∩ cut x t).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hz : ρ ∅ = 0 := Nat.eq_zero_of_le_zero (hl.bound _)
    by_cases ne : S.Nonempty
    · obtain ⟨e,he,small⟩ := exists_min_image _ x ne
      let T := S.erase e
      obtain ⟨I,hI,ind,sat⟩ := ih T (erase_ssubset he)
      have sub : T ⊆ S := erase_subset _ _
      have is : I ⊆ S := hI.trans sub
      have full (A : Finset E) (h : A ⊆ S) (t : ℝ) (ht : t ≤ x e) :
          A ∩ cut x t = A :=
        inter_eq_left.mpr (fun i hi => mem_cut.mpr (ht.trans (small i (h hi))))
      have size := sat (x e)
      rw [full _ sub _ le_rfl, full _ is _ le_rfl] at size
      have same (t : ℝ) (ht : ¬t ≤ x e) : S ∩ cut x t = T ∩ cut x t := by
        ext z
        simp only [T,mem_inter,mem_erase,mem_cut]
        exact ⟨fun h => ⟨⟨fun eq => ht (eq ▸ h.2),h.1⟩,h.2⟩, fun h => ⟨h.1.2,h.2⟩⟩
      by_cases eq : ρ S = ρ T
      · refine ⟨I,is,ind,fun t => ?_⟩
        by_cases ht : t ≤ x e
        · rw [full _ Subset.rfl _ ht,full _ is _ ht,eq,size]
        rw [same t ht,sat]
      · have out : e ∉ I := fun h => notMem_erase e S (hI h)
        have sub' : insert e I ⊆ S := insert_subset he is
        have inc : ρ I < ρ (insert e I) := by
          apply lt_of_le_of_ne (hl.mono (subset_insert _ _))
          intro h
          have hc := mem_cl.mp (cl_mono hl hI (mem_cl.mpr h.symm))
          rw [show insert e T = S from insert_erase he] at hc
          exact eq hc
        have i' : ρ (insert e I) = (insert e I).card := by
          have h := hl.bound (insert e I)
          rw [card_insert_of_notMem out] at h ⊢
          omega
        have ht : ρ S ≤ ρ T + 1 := by
          have h := hl.sub {e} T
          rw [singleton_union,show insert e T = S from insert_erase he] at h
          have h' := hl.bound {e}
          rw [card_singleton] at h'
          omega
        refine ⟨insert e I,sub',i',fun t => ?_⟩
        by_cases h : t ≤ x e
        · rw [full _ Subset.rfl _ h,full _ sub' _ h,← i']
          exact le_antisymm (by omega) (hl.mono sub')
        rw [same t h,sat,insert_inter_of_notMem (mt mem_cut.mp h)]
    · rw [not_nonempty_iff_eq_empty.mp ne]
      exact ⟨∅,Subset.rfl,hz,by simp [hz]⟩

end RotaRectangular

end Mod_Greedy


-- ============================================================
-- Module: RotaRectangular.Steps
-- ============================================================
noncomputable section Mod_Steps

/- Integrability of finite threshold functions and their rank discrepancies. -/
open Finset RotaAllocation MeasureTheory Set
namespace RotaRectangular
variable {E : Type*} [DecidableEq E] [Fintype E]

theorem measurable_cut (x : E → ℝ) (S : Finset E) : MeasurableSet {t | cut x t = S} := by
  have eq : {t | cut x t = S} = ⋂ e, if e ∈ S then Iic (x e) else Ioi (x e) := by
    ext t
    simp only [mem_ofPred, Finset.ext_iff, mem_cut, mem_iInter]
    apply forall_congr'
    intro i
    by_cases h : i ∈ S <;> simp [h]
  rw [eq]
  apply MeasurableSet.iInter
  intro e
  split <;> simp

theorem integrable_cut (x : E → ℝ) (f : Finset E → ℝ) (hf : f ∅ = 0) :
    IntegrableOn (fun t => f (cut x t)) (Ioi 0) := by
  let g := fun (S : Finset E) => {t | cut x t = S}.indicator (fun _ => f S)
  have hg (t : ℝ) : f (cut x t) = ∑ S, g S t := by
    symm
    rw [sum_eq_single_of_mem (cut x t) (mem_univ _)]
    · simp [g]
    · intro S _ h
      exact indicator_of_notMem (Ne.symm h : cut x t ≠ S) _
  simp_rw [hg]
  apply integrable_finsetSum
  intro S _
  by_cases hs : S.Nonempty
  · obtain ⟨e,he⟩ := hs
    unfold g
    rw [← IntegrableOn, integrableOn_indicator_iff (measurable_cut x S)]
    refine integrableOn_const ?_
    refine ne_of_lt ((measure_mono (t := Ioc 0 (x e)) ?_).trans_lt measure_Ioc_lt_top)
    intro t ht
    exact ⟨ht.2,mem_cut.mp ((show cut x t = S from ht.1).symm ▸ he)⟩
  simp [Finset.not_nonempty_iff_eq_empty.mp hs,g,hf]

theorem integrable_inter (x y : E → ℝ) (f : Finset E → ℝ) (hf : f ∅ = 0) :
    IntegrableOn (fun t => f (cut x t ∩ cut y t)) (Ioi 0) := by
  have eq (t : ℝ) : cut x t ∩ cut y t = cut (fun e => min (x e) (y e)) t := by
    ext e; simp
  simp_rw [eq]
  exact integrable_cut _ f hf

def discrepancy (ρ : Finset E → ℕ) (x c : E → ℝ) :=
  ∫ t in Ioi (0 : ℝ), (ρ (cut x t) : ℝ) + ρ (cut c t) - 2 * ρ (cut x t ∩ cut c t)

theorem integrable_discrepancy {ρ : Finset E → ℕ} (hl : RankLaw ρ) (x c : E → ℝ) :
    IntegrableOn (fun t => (ρ (cut x t) : ℝ) + ρ (cut c t) - 2 * ρ (cut x t ∩ cut c t))
      (Ioi (0 : ℝ)) := by
  have hf : (ρ ∅ : ℝ) = 0 := by rw [Nat.eq_zero_of_le_zero (hl.bound ∅), Nat.cast_zero]
  let f := fun S => (ρ S : ℝ)
  exact ((integrable_cut x f hf).add (integrable_cut c f hf)).sub
    ((integrable_inter x c f hf).const_mul 2)


theorem integral_step {b : ℝ} (hb : 0 ≤ b) :
    (∫ t in Ioi (0 : ℝ), if t ≤ b then (1 : ℝ) else 0) = b := by
  have h : (fun t : ℝ => if t ≤ b then (1 : ℝ) else 0) = (Iic b).indicator (fun _ => 1) := by
    ext t; simp [indicator]
  rw [h,setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, setIntegral_const,
    Real.volume_real_Ioc_of_le hb,smul_eq_mul,mul_one,sub_zero]

theorem integrable_step (b : ℝ) :
    IntegrableOn (fun t => if t ≤ b then (1 : ℝ) else 0) (Ioi (0 : ℝ)) := by
  have h : (fun t : ℝ => if t ≤ b then (1 : ℝ) else 0) = (Iic b).indicator (fun _ => 1) := by
    ext t; simp [indicator]
  rw [h, integrableOn_indicator_iff measurableSet_Iic, Set.inter_comm,
    Ioi_inter_Iic]
  exact integrableOn_const measure_Ioc_lt_top.ne

end RotaRectangular

end Mod_Steps


-- ============================================================
-- Module: RotaRectangular.Lovasz
-- ============================================================
noncomputable section Mod_Lovasz

/- Threshold integrals and the rank functional in Sections 3–4. -/
open Finset RotaAllocation MeasureTheory
namespace RotaRectangular

variable {E : Type*} [DecidableEq E] [Fintype E] {ρ : Finset E → ℕ}
variable (hl : RankLaw ρ) (h0 : ∀ e, ρ {e} = 1)

def value (ρ : Finset E → ℕ) (x : E → ℝ) :=
  ∫ t in Set.Ioi (0 : ℝ), (ρ (cut x t) : ℝ)

def overlap (x y : E → ℝ) := ∑ e, min (x e) (y e)

theorem countIntegral {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) (I : Finset E) :
    (∫ t in Set.Ioi (0 : ℝ), ((I ∩ cut x t).card : ℝ)) = ∑ e ∈ I, x e := by
  have step (t : ℝ) : ((I ∩ cut x t).card : ℝ) = ∑ e ∈ I, if t ≤ x e then 1 else 0 := by
    rw [sum_boole]
    congr 2
    ext; simp
  simp_rw [step]
  rw [integral_finsetSum _ (fun i _ => integrable_step (x i))]
  exact sum_congr rfl fun i _ => integral_step (hx i)

theorem overlap_integral {x y : E → ℝ} (hx : ∀ e, 0 ≤ x e) (hy : ∀ e, 0 ≤ y e) :
    (∫ t in Set.Ioi (0 : ℝ), ((cut x t ∩ cut y t).card : ℝ)) = overlap x y := by
  have eq (t : ℝ) : cut x t ∩ cut y t = univ ∩ cut (fun e => min (x e) (y e)) t := by
    ext; simp
  simp_rw [eq]
  exact countIntegral (fun e => le_min (hx e) (hy e)) _

include hl

theorem value_attained {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) :
    ∃ I, ρ I = I.card ∧ value ρ x = ∑ e ∈ I, x e := by
  obtain ⟨I,_,hi,all⟩ := greedyCuts hl x univ
  simp only [univ_inter] at all
  refine ⟨I,hi,?_⟩
  unfold value
  simp_rw [all]
  exact countIntegral hx I

theorem value_integrable (x : E → ℝ) :
    IntegrableOn (fun t => (ρ (cut x t) : ℝ)) (Set.Ioi (0 : ℝ)) :=
  integrable_cut x (fun S => (ρ S : ℝ)) (by simp [Nat.eq_zero_of_le_zero (hl.bound ∅)])

theorem dist_eq (x y : E → ℝ) : discrepancy ρ x y =
    value ρ x + value ρ y - 2 *
      ∫ t in Set.Ioi (0 : ℝ), (ρ (cut x t ∩ cut y t) : ℝ) := by
  have hi := integrable_inter x y (fun S => (ρ S : ℝ))
    (by simp [Nat.eq_zero_of_le_zero (hl.bound ∅)])
  unfold discrepancy value
  rw [← integral_add (value_integrable hl x) (value_integrable hl y), ← integral_const_mul]
  exact integral_sub ((value_integrable hl x).add (value_integrable hl y)) (hi.const_mul 2)

theorem value_cap {u : E → ℝ} (hu : ∀ e, 0 ≤ u e)
    (ind : ∀ t, 0 < t → ρ (cut u t) = (cut u t).card) {y z : E → ℝ}
    (hy : ∀ e, 0 ≤ y e) (hz : ∀ e, 0 ≤ z e) :
    overlap y u + overlap z u ≤ (∑ e, u e) +
      ∫ t in Set.Ioi (0 : ℝ), (ρ (cut y t ∩ cut z t) : ℝ) := by
  have eq : (∫ t in Set.Ioi (0 : ℝ), ((cut u t).card : ℝ)) = ∑ e, u e := by
    simpa using countIntegral hu univ
  have hi (x : E → ℝ) := integrable_inter x u (fun S => (S.card : ℝ)) (by simp)
  have hj := integrable_inter y z (fun S => (ρ S : ℝ))
    (by simp [Nat.eq_zero_of_le_zero (hl.bound ∅)])
  have hk := integrable_cut u (fun S => (S.card : ℝ)) (by simp)
  rw [← overlap_integral hy hu, ← overlap_integral hz hu, ← eq,
    ← integral_add (hi y) (hi z), ← integral_add hk hj]
  apply setIntegral_mono_on ((hi y).add (hi z)) (hk.add hj) measurableSet_Ioi
  intro t ht
  let Y := cut y t ∩ cut u t
  let Z := cut z t ∩ cut u t
  have h₁ : (Y ∪ Z).card ≤ (cut u t).card :=
    card_le_card (union_subset inter_subset_right inter_subset_right)
  have h₂ : (Y ∩ Z).card ≤ ρ (cut y t ∩ cut z t) := by
    rw [← indepSubset hl (ind t ht) (show Y ∩ Z ⊆ cut u t from
      inter_subset_left.trans inter_subset_right)]
    exact hl.mono (inter_subset_inter inter_subset_left inter_subset_left)
  have h := (card_union_add_card_inter Y Z).symm.trans_le (Nat.add_le_add h₁ h₂)
  simp only [Pi.add_apply]
  exact_mod_cast h

omit hl in
theorem value_of_indep {u : E → ℝ} (hu : ∀ e, 0 ≤ u e)
    (ind : ∀ t, 0 < t → ρ (cut u t) = (cut u t).card) :
    value ρ u = ∑ e, u e := by
  rw [← countIntegral hu univ]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  simp [ind t ht]

include h0
theorem value_close (x : E → ℝ) : value ρ (closeProfile ρ x) = value ρ x := by
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht
  simp only [close_cut hl h0 _ ht,cl_rank hl]

theorem centerIntegrated {m : ℕ} (hm : 0 < m) {u y : E → ℝ}
    (hu : ∀ e, 0 ≤ u e) (hy : ∀ e, 0 ≤ y e) :
    m * value ρ (center ρ m u) - 2 * overlap (center ρ m u) u ≤
    m * value ρ y - 2 * overlap y u := by
  have calcCost (z : E → ℝ) (hz : ∀ e, 0 ≤ z e) :
      m * value ρ z - 2 * overlap z u =
      ∫ t in Set.Ioi (0 : ℝ), (m : ℝ) * ρ (cut z t) - 2 * ((cut z t ∩ cut u t).card : ℝ) := by
    rw [integral_sub ((value_integrable hl z).const_mul (m : ℝ))
      ((integrable_inter z u (fun S => (S.card : ℝ)) (by simp)).const_mul 2),
      integral_const_mul, integral_const_mul, overlap_integral hz hu]
    rfl
  have intg (z : E → ℝ) := ((value_integrable hl z).const_mul (m : ℝ)).sub
    ((integrable_inter z u (fun S => (S.card : ℝ)) (by simp)).const_mul 2)
  rw [calcCost _ (center_flat hl h0 hm u).1,calcCost _ hy]
  exact setIntegral_mono_on (intg _) (intg _) measurableSet_Ioi
    (fun t ht => centerOptimal hl h0 hm u ht (cut y t))

/-- Integrate one extra rank unit on the interval on which a witness
is spanned by the column but not by the row. -/
theorem reverseGap {u : E → ℝ} (hu : ∀ e, 0 ≤ u e)
    (ind : ∀ t, 0 < t → ρ (cut u t) = (cut u t).card)
    {y : E → ℝ} (hy : ∀ e, 0 ≤ y e) (e : E) :
    y e + overlap y u ≤ closeProfile ρ u e + value ρ y := by
  have hi := integrable_inter y u (fun S => (S.card : ℝ)) (by simp)
  have hx := (close_flat hl h0 u).1 e
  rw [← overlap_integral hy hu, ← integral_step (hy e), ← integral_step hx]
  unfold value
  rw [← integral_add (integrable_step _) hi,
    ← integral_add (integrable_step _) (value_integrable hl y)]
  apply setIntegral_mono_on ((integrable_step _).add hi)
    ((integrable_step _).add (value_integrable hl y)) measurableSet_Ioi
  intro t ht
  simp only [Pi.add_apply]
  let D := cut y t ∩ cut u t
  have eq : ρ D = D.card := indepSubset hl (ind t ht) inter_subset_right
  have weak : (D.card : ℝ) ≤ ρ (cut y t) := Nat.cast_le.mpr
    (eq.symm.trans_le (hl.mono inter_subset_left))
  by_cases h : t ≤ y e
  · rw [if_pos h]
    by_cases k : t ≤ closeProfile ρ u e
    · rw [if_pos k]; exact add_le_add le_rfl weak
    rw [if_neg k, zero_add, add_comm]
    have out : e ∉ cl ρ D := by
      intro hm
      apply k
      rw [← mem_cut,close_cut hl h0 _ ht]
      exact cl_mono hl inter_subset_right hm
    have lt : ρ D < ρ (insert e D) :=
      lt_of_le_of_ne (hl.mono (subset_insert _ _)) (fun eq => out (mem_cl.mpr eq.symm))
    have hle := hl.mono (insert_subset (mem_cut.mpr h) (show D ⊆ cut y t from inter_subset_left))
    exact_mod_cast (show D.card + 1 ≤ ρ (cut y t) from by omega)
  · rw [if_neg h]
    exact add_le_add (by split <;> norm_num) weak

end RotaRectangular

end Mod_Lovasz


-- ============================================================
-- Module: RotaRectangular.Averages
-- ============================================================
noncomputable section Mod_Averages

/- The strict deficit in Section 3, averaged over the rank tests. -/
open Finset RotaAllocation
namespace RotaRectangular
variable {A E : Type*} [Fintype A] [DecidableEq E] [Fintype E]

def avg (U : A → Finset E) (p : TestSimplex A) (e : E) :=
  ∑ a, if e ∈ U a then p.val a else 0

omit [Fintype E] in
theorem avg_nn (U : A → Finset E) (p : TestSimplex A) (e : E) : 0 ≤ avg U p e :=
  sum_nonneg fun a _ => by split; exact p.property.1 _; exact le_rfl

omit [Fintype E] in
theorem avg_ct (U : A → Finset E) : Continuous (avg U) := by
  apply continuous_pi
  intro e
  apply continuous_finsetSum
  intro a _
  by_cases h : e ∈ U a
  · simp only [h, ite_true]
    exact (continuous_apply a).comp continuous_subtype_val
  · simp [h,continuous_const]

omit [Fintype E] in
theorem avg_sum (U : A → Finset E) (p : TestSimplex A) (I : Finset E) :
    ∑ e ∈ I, avg U p e = ∑ a, p.val a * ((I ∩ U a).card : ℝ) := by
  unfold avg
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_comm]

theorem avg_value {ρ : Finset E → ℕ} (hl : RankLaw ρ) (h0 : ∀ e, ρ {e} = 1)
    (U : A → Finset E) (p : TestSimplex A) :
    value ρ (closeProfile ρ (avg U p)) ≤ ∑ a, p.val a * ρ (U a) := by
  obtain ⟨I,hi,hval⟩ := value_attained hl (avg_nn U p)
  rw [value_close hl h0,hval,avg_sum]
  apply sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (p.property.1 a)
  rw [← indepSubset hl hi (show I ∩ U a ⊆ I from inter_subset_left)]
  exact Nat.cast_le.mpr (hl.mono inter_subset_right)

omit [Fintype E] in
theorem support_hit (U V : A → Finset E) (p : TestSimplex A) (e : E)
    (gap : avg V p e < avg U p e) : ∃ a, 0 < p.val a ∧ e ∈ U a ∧ e ∉ V a := by
  by_contra! bad
  apply gap.not_ge
  apply sum_le_sum
  intro a _
  have nn := p.property.1 a
  split_ifs with hu hv
  · exact le_rfl
  · exact le_of_not_gt fun h => hv (bad a h hu)
  · exact nn
  · exact le_rfl

variable {m r : ℕ} {ρ : Finset (Occ m r) → ℕ}
def demand (p : TestSimplex (Test m r ρ)) := avg (fun a => a.val.1) p
def colProfile (p : TestSimplex (Test m r ρ)) (j : Fin m) :=
  closeProfile ρ (avg (fun a => a.val.2 j) p)

theorem strictDeficit (hl : RowRank m r ρ) (p : TestSimplex (Test m r ρ)) :
    (∑ j, value ρ (colProfile p j)) < ∑ e, demand p e := by
  have upper := sum_le_sum (s := univ) (fun j _ =>
    avg_value hl.toRankLaw hl.loopless (fun a : Test m r ρ => a.val.2 j) p)
  refine upper.trans_lt ?_
  unfold demand
  rw [avg_sum, sum_comm]
  simp only [univ_inter, ← mul_sum]
  have gap (a : Test m r ρ) (_ : a ∈ univ) :
      p.val a * (∑ j, (ρ (a.val.2 j) : ℝ)) + p.val a ≤ p.val a * a.val.1.card := by
    rw [← mul_add_one]
    apply mul_le_mul_of_nonneg_left _ (p.property.1 _)
    exact_mod_cast (show (∑ j, ρ (a.val.2 j)) + 1 ≤ a.val.1.card from a.property)
  have h := sum_le_sum gap
  rw [sum_add_distrib,p.property.2] at h
  exact lt_of_lt_of_le (lt_add_one _) h

end RotaRectangular

end Mod_Averages


-- ============================================================
-- Module: RotaRectangular.Rows
-- ============================================================
noncomputable section Mod_Rows

/- Row independence and the common objective used to bound discrepancies. -/

open Finset RotaAllocation
namespace RotaRectangular

variable {m r : ℕ} {ρ : Finset (Occ m r) → ℕ}
  (law : RowRank m r ρ) {u : Occ m r → ℝ} (hu : ∀ e, 0 ≤ u e)

def mask (u : Occ m r → ℝ) (i : Fin m) (e : Occ m r) :=
  if e.1 = i then u e else 0

def rowProfile (ρ : Finset (Occ m r) → ℕ) (u : Occ m r → ℝ) (i : Fin m) :=
  closeProfile ρ (mask u i)

def maxGap (u : Occ m r → ℝ) (y : Fin m → Occ m r → ℝ) (p : Cell m) :=
  (insert (0 : ℝ) (univ.image (fun k => u (p.1,k) - y p.2 (p.1,k)))).max'
    ⟨0,mem_insert_self ..⟩

theorem gapSpec (u : Occ m r → ℝ) (y : Fin m → Occ m r → ℝ) (p : Cell m) :
    0 ≤ maxGap u y p ∧ (∀ k, u (p.1,k) - y p.2 (p.1,k) ≤ maxGap u y p) ∧
    (0 < maxGap u y p → ∃ k, u (p.1,k) - y p.2 (p.1,k) = maxGap u y p) := by
  unfold maxGap
  refine ⟨le_max' _ _ (mem_insert_self ..),fun k =>
    le_max' _ _ (mem_insert_of_mem (mem_image_of_mem (fun k => u (p.1,k) - y p.2 (p.1,k)) (mem_univ k))),?_⟩
  intro h
  obtain ⟨k,_,eq⟩ := mem_image.mp ((mem_insert.mp (max'_mem _ _)).resolve_left h.ne')
  exact ⟨k,eq⟩

theorem mask_sum (u : Occ m r → ℝ) (i : Fin m) :
    ∑ e, mask u i e = ∑ k, u (i,k) := by
  rw [Fintype.sum_prod_type,sum_comm]
  simp [mask]

theorem mask_overlap (u : Occ m r → ℝ) {y : Occ m r → ℝ} (hy : ∀ e, 0 ≤ y e)
    (i : Fin m) : overlap y (mask u i) = ∑ k, min (y (i,k)) (u (i,k)) := by
  unfold overlap
  rw [Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl (fun k _ => ?_)
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp [mask]
  · intro j _ ne
    simp [mask,ne,min_eq_right (hy _)]

include hu in
theorem mask_nn (i : Fin m) (e : Occ m r) : 0 ≤ mask u i e := by
  unfold mask
  split
  · exact hu _
  · exact le_rfl

include law

theorem row_subset {i : Fin m} {S : Finset (Occ m r)} (h : ∀ z ∈ S, z.1 = i) :
    ρ S = S.card := by
  have eq : ρ (univ.image (fun k : Fin r => (i,k))) =
      (univ.image (fun k : Fin r => (i,k))).card := by
    rw [law.rows,card_image_of_injective _ (fun a b eq => congrArg Prod.snd eq)]
    simp
  apply indepSubset law.toRankLaw eq
  intro z hz
  exact mem_image.mpr ⟨z.2,mem_univ _,Prod.ext (h z hz).symm rfl⟩

theorem rowCuts (u : Occ m r → ℝ) (i : Fin m) (t : ℝ) (ht : 0 < t) :
    ρ (cut (mask u i) t) = (cut (mask u i) t).card := by
  apply row_subset law (i := i)
  intro z hz
  by_contra ne
  exact ht.not_ge (by simpa [mask,ne] using mem_cut.mp hz)

include hu

theorem row_eq (i : Fin m) (k : Fin r) : rowProfile ρ u i (i,k) = u (i,k) := by
  have lo := close_ge law.toRankLaw law.loopless (mask u i) (i,k)
  have eq : mask u i (i,k) = u (i,k) := by simp [mask]
  rw [eq] at lo
  refine le_antisymm (le_of_not_gt fun bad => ?_) lo
  let t := rowProfile ρ u i (i,k)
  have ht := (hu _).trans_lt bad
  have hc : (i,k) ∈ cut (closeProfile ρ (mask u i)) t := mem_cut.mpr le_rfl
  rw [close_cut law.toRankLaw law.loopless _ ht,mem_cl] at hc
  have hi : ∀ z ∈ insert (i,k) (cut (mask u i) t), z.1 = i := by
    intro z hz
    rcases mem_insert.mp hz with rfl|h
    · rfl
    by_contra hn
    exact ht.not_ge (by simpa [mask,hn] using mem_cut.mp h)
  have out : (i,k) ∉ cut (mask u i) t := fun h => bad.not_ge (eq ▸ mem_cut.mp h)
  rw [row_subset law hi, rowCuts law _ _ t ht, card_insert_of_notMem out] at hc
  omega

omit hu in
theorem directGap {y : Fin m → Occ m r → ℝ} (hy : ∀ j, FlatProfile ρ (y j))
    (i j : Fin m) (e : Occ m r) :
    rowProfile ρ u i e ≤ y j e + maxGap u y (i,j) := by
  have h := gapSpec u y (i,j)
  have eq := close_id law.toRankLaw law.loopless (hy j)
  rw [← congrFun eq e]
  apply lift_le (cl_mono law.toRankLaw) (cl_empty law.toRankLaw law.loopless) h.1
  rintro ⟨a,k⟩
  by_cases ha : a = i
  · subst a
    simpa [mask] using sub_le_iff_le_add'.mp (h.2.1 k)
  · simpa [mask,ha] using add_nonneg ((hy j).1 (a,k)) h.1

/-- Integrated objective at a row and an arbitrary comparison profile. -/
def rowCost (ρ : Finset (Occ m r) → ℕ) (u : Occ m r → ℝ) (i : Fin m)
    (y : Occ m r → ℝ) := (∑ e, mask u i e) + value ρ y - 2*overlap y (mask u i)

theorem rowDiscrepancy (i : Fin m) {y : Occ m r → ℝ} (hy : ∀ e, 0 ≤ y e) :
    discrepancy ρ (rowProfile ρ u i) y ≤ rowCost ρ u i y := by
  have hx := (close_flat law.toRankLaw law.loopless (mask u i)).1
  have eq : overlap (closeProfile ρ (mask u i)) (mask u i) = ∑ e, mask u i e :=
    sum_congr rfl fun e _ => min_eq_right (close_ge law.toRankLaw law.loopless _ e)
  have h := value_cap law.toRankLaw (mask_nn hu i) (rowCuts law u i) hx hy
  rw [eq] at h
  rw [dist_eq law.toRankLaw]
  unfold rowCost rowProfile
  rw [value_close law.toRankLaw law.loopless, value_of_indep (mask_nn hu i) (rowCuts law u i)]
  linarith

theorem colDiscrepancy (i : Fin m) {y z : Occ m r → ℝ} (hy : ∀ e, 0 ≤ y e)
    (hz : ∀ e, 0 ≤ z e) :
    discrepancy ρ y z ≤ rowCost ρ u i y + rowCost ρ u i z := by
  have h := value_cap law.toRankLaw (mask_nn hu i) (rowCuts law u i) hy hz
  rw [dist_eq law.toRankLaw]
  unfold rowCost
  linarith

end RotaRectangular

end Mod_Rows


-- ============================================================
-- Module: RotaRectangular.Estimates
-- ============================================================
noncomputable section Mod_Estimates

/- Quantitative estimates from Section 4. All sums run over the complete
square of cells, including those whose gap is zero. -/
open Finset RotaAllocation MeasureTheory
namespace RotaRectangular

variable {m r : ℕ} {ρ : Finset (Occ m r) → ℕ}
  {u : Occ m r → ℝ} {y : Fin m → Occ m r → ℝ}

def shortfall (ρ : Finset (Occ m r) → ℕ) (u : Occ m r → ℝ)
    (y : Fin m → Occ m r → ℝ) (p : Cell m) :=
  value ρ (y p.2) - overlap (y p.2) (mask u p.1)

theorem shortfall_nn (law : RowRank m r ρ) (hu : ∀ e, 0 ≤ u e)
    (hy : ∀ j, FlatProfile ρ (y j)) (p : Cell m) : 0 ≤ shortfall ρ u y p := by
  unfold shortfall
  rw [sub_nonneg,← overlap_integral (hy _).1 (mask_nn hu _)]
  apply setIntegral_mono_on (integrable_inter _ _ (fun S => (S.card : ℝ)) (by simp))
    (value_integrable law.toRankLaw _) measurableSet_Ioi
  intro t ht
  have eq := indepSubset law.toRankLaw (rowCuts law u p.1 t ht)
    (show cut (y p.2) t ∩ cut (mask u p.1) t ⊆ cut (mask u p.1) t from inter_subset_right)
  exact Nat.cast_le.mpr (eq.symm.trans_le (law.mono inter_subset_left))

theorem totals (law : RowRank m r ρ) (hm : 0 < m) (hu : ∀ e, 0 ≤ u e)
    (hy : ∀ j, FlatProfile ρ (y j))
    (deficit : (∑ j, value ρ (y j)) < ∑ e, u e) :
    0 < (∑ p, maxGap u y p) ∧
    (∑ p, shortfall ρ u y p) < (r : ℝ) * (∑ p, maxGap u y p) ∧
    (∑ j, ∑ i, rowCost ρ u i (y j)) < 2 * r * (∑ p, maxGap u y p) := by
  let A (p : Cell m) := (∑ e, mask u p.1 e) - overlap (y p.2) (mask u p.1)
  have single (p : Cell m) : A p ≤ (r : ℝ) * maxGap u y p := by
    unfold A
    rw [mask_sum,mask_overlap u (hy _).1,← sum_sub_distrib]
    have hg := gapSpec u y p
    have h (k : Fin r) (_ : k ∈ univ) :
        u (p.1,k) - min (y p.2 (p.1,k)) (u (p.1,k)) ≤ maxGap u y p := by
      rcases le_total (y p.2 (p.1,k)) (u (p.1,k)) with le|le
      · rw [min_eq_left le]; exact hg.2.1 k
      · rw [min_eq_right le,sub_self]; exact hg.1
    simpa using sum_le_sum h
  have sa := sum_le_sum (s := univ) (fun p _ => single p)
  rw [← mul_sum] at sa
  have sb : (∑ p, shortfall ρ u y p) < ∑ p, A p := by
    unfold shortfall A
    rw [sum_sub_distrib,sum_sub_distrib,sub_lt_sub_iff_right, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    simp only [mask_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
    rw [Fintype.sum_prod_type] at deficit
    exact mul_lt_mul_of_pos_left deficit (by exact_mod_cast hm)
  have bound := sb.trans_le sa
  have positive := lt_of_le_of_lt (sum_nonneg (s := univ) (fun p _ =>
    shortfall_nn law hu hy p)) bound
  refine ⟨pos_of_mul_pos_right positive (Nat.cast_nonneg _),bound,?_⟩
  have eq : (∑ j, ∑ i, rowCost ρ u i (y j)) =
      (∑ p, A p) + ∑ p, shortfall ρ u y p := by
    rw [← sum_add_distrib, Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [A, rowCost,shortfall]
    ring
  rw [eq]
  linarith only [sa,bound]

theorem totalCost (ρ : Finset (Occ m r) → ℕ) (u : Occ m r → ℝ)
    {z : Occ m r → ℝ} (hz : ∀ e, 0 ≤ z e) :
    (∑ i, rowCost ρ u i z) = (∑ e, u e) +
      ((m : ℝ)*value ρ z - 2*overlap z u) := by
  simp only [rowCost,mask_sum,mask_overlap u hz, sum_sub_distrib,sum_add_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  simp only [overlap,Fintype.sum_prod_type]
  ring

theorem centerBound (law : RowRank m r ρ) (hm : 0 < m) (hu : ∀ e, 0 ≤ u e)
    (hy : ∀ j, FlatProfile ρ (y j))
    (q : (∑ j, ∑ i, rowCost ρ u i (y j)) < 2 * r * (∑ p, maxGap u y p)) :
    (m : ℝ) * ((∑ i, discrepancy ρ (rowProfile ρ u i) (center ρ m u)) +
      ∑ j, discrepancy ρ (y j) (center ρ m u)) < 6 * r * (∑ p, maxGap u y p) := by
  let c := center ρ m u
  have hc : ∀ e, 0 ≤ c e := (center_flat law.toRankLaw law.loopless hm u).1
  have comp (j : Fin m) (_ : j ∈ univ) :
      (∑ i, rowCost ρ u i c) ≤ ∑ i, rowCost ρ u i (y j) := by
    rw [totalCost _ _ hc,totalCost _ _ (hy j).1]
    exact add_le_add le_rfl (centerIntegrated law.toRankLaw law.loopless hm hu (hy j).1)
  have d := sum_le_sum comp
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at d
  have row := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ)
    (fun i _ => rowDiscrepancy law hu i hc)) (Nat.cast_nonneg (α := ℝ) m)
  have col := sum_le_sum (s := univ) (fun j _ => sum_le_sum (s := univ)
    (fun i _ => colDiscrepancy law hu i (hy j).1 hc))
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at col
  change (m : ℝ) * ((∑ i, discrepancy ρ (rowProfile ρ u i) c) +
    ∑ j, discrepancy ρ (y j) c) < _
  linarith only [d,row,col,q]

end RotaRectangular

end Mod_Estimates


-- ============================================================
-- Module: RotaRectangular.Peak
-- ============================================================
noncomputable section Mod_Peak

/- The peak estimate. The cross through a cell counts it exactly twice. -/
open Finset
namespace RotaRectangular

variable {m r : ℕ}

private theorem cross (M : Cell m → ℝ) (h : ∀ p, 0 ≤ M p) (i j : Fin m) :
    (∑ l, M (i,l)) + (∑ k, M (k,j)) ≤ ∑ p, M p + M (i,j) := by
  have h₁ (k l : Fin m) :
      (if k = i then M (i,l) else 0) + (if l = j then M (k,j) else 0) ≤
      M (k,l) + (if k = i then if l = j then M (i,j) else 0 else 0) := by
    by_cases hk : k = i <;> by_cases hl : l = j <;> simp [hk,hl,h]
  have le := sum_le_sum (s := univ) fun k _ => sum_le_sum (s := univ) fun l _ => h₁ k l
  rw [Fintype.sum_prod_type]
  simpa only [sum_add_distrib,← ite_sum_zero, sum_ite_eq',mem_univ,ite_true] using le

private theorem peakArith {m r L B X : ℝ} (hr : 1 ≤ r) (hw : 36*r ≤ m) (hp : 0 < L)
    (b : B < r*L) (h : m*(m*X) ≤ m*(L+X)+B) : 35*m*X ≤ 37*L := by
  have key : (m-1)*(m*X) < (m+r)*L := by linarith
  have hm : 0 < m - 1 := by linarith
  apply le_of_mul_le_mul_left _ hm
  have le := mul_le_mul_of_nonneg_right (show 35*(m+r) ≤ 37*(m-1) by linarith) hp.le
  linarith

theorem peakBound {ρ : Finset (Occ m r) → ℕ}
    (law : RowRank m r ρ) (hr : 0 < r) (width : 36*r ≤ m)
    {u : Occ m r → ℝ} (hu : ∀ e, 0 ≤ u e)
    {y : Fin m → Occ m r → ℝ} (hy : ∀ j, FlatProfile ρ (y j))
    (pos : 0 < ∑ p, maxGap u y p)
    (b : (∑ p, shortfall ρ u y p) < (r : ℝ) * (∑ p, maxGap u y p))
    (p : Cell m) : 35*(m : ℝ)*maxGap u y p ≤ 37 * ∑ q, maxGap u y q := by
  rcases p with ⟨i,j⟩
  by_cases h : 0 < maxGap u y (i,j)
  · obtain ⟨k,hk⟩ := (gapSpec u y (i,j)).2.2 h
    let e := (i,k)
    let M := maxGap u y
    let B := shortfall ρ u y
    have interp (a l : Fin m) : M (i,j) ≤ M (i,l) + B (a,l) + M (a,j) := by
      have d := directGap law (u := u) hy i l e
      have d' := directGap law (u := u) hy a j e
      have rev := reverseGap law.toRankLaw law.loopless (mask_nn hu a)
        (rowCuts law u a) (hy l).1 e
      have eq : rowProfile ρ u i e - y j e = M (i,j) := by
        rw [show e = (i,k) from rfl,row_eq law hu]
        exact hk
      change y l e + overlap (y l) (mask u a) ≤ rowProfile ρ u a e + value ρ (y l) at rev
      change rowProfile ρ u i e ≤ y l e + M (i,l) at d
      change rowProfile ρ u a e ≤ y j e + M (a,j) at d'
      change _ ≤ M (i,l) + (value ρ (y l) - overlap (y l) (mask u a)) + M (a,j)
      linarith only [eq,d,d',rev]
    have total := sum_le_sum (s := univ) fun a _ =>
      sum_le_sum (s := univ) fun l _ => interp a l
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at total
    have cr := mul_le_mul_of_nonneg_left (cross M (fun p => (gapSpec u y p).1) i j)
      (Nat.cast_nonneg (α := ℝ) m)
    apply peakArith (by exact_mod_cast (show 1 ≤ r from hr)) (by exact_mod_cast width) pos b
    change (m : ℝ)*(m*M (i,j)) ≤ m*((∑ p, M p)+M (i,j)) + ∑ p, B p
    rw [Fintype.sum_prod_type B]
    linarith only [total,cr]
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)).trans (by positivity)

end RotaRectangular

end Mod_Peak


-- ============================================================
-- Module: RotaRectangular.Compression
-- ============================================================
noncomputable section Mod_Compression

/-
# Compression charges

For each value surviving closure, choose a coordinate in the threshold
set that was not already spanned strictly above the value. This one
choice handles simultaneous jumps of both terms in the compression
formula. Only one witness per original level, at its largest charged
scale, is used in the rank estimate.
-/
open Finset RotaAllocation MeasureTheory
namespace RotaRectangular
variable {E : Type*} [DecidableEq E] [Fintype E]
variable {ρ : Finset E → ℕ} {x c : E → ℝ}

namespace Charge

/-- A level strictly above zero of a closed profile comes from a coordinate
still independent of the strictly higher coordinates. -/
theorem jump (hl : RankLaw ρ) (h0 : ∀ e, ρ {e} = 1)
    (w : E → ℝ) (e : E) {b : ℝ} (hb : 0 < b) (he : closeProfile ρ w e = b) :
    ∃ i, w i = b ∧ i ∉ cl ρ (above w b) := by
  have hmem : e ∈ cl ρ (cut w b) := by
    rw [← close_cut hl h0 _ hb,mem_cut,he]
  have hnot : e ∉ cl ρ (above w b) := by
    by_cases h : (above w b).Nonempty
    · obtain ⟨u,hu,eq⟩ := above_eq_cut h
      rw [eq,← close_cut hl h0 _ (hb.trans hu), mem_cut,he]
      exact hu.not_ge
    simp [not_nonempty_iff_eq_empty.mp h,cl_empty hl h0]
  by_contra! no
  have hsub : cut w b ⊆ cl ρ (above w b) := by
    intro i hi
    rcases (mem_cut.mp hi).eq_or_lt with h|h
    · exact no i h.symm
    exact cl_contains _ _ (mem_above.mpr h)
  have hm := cl_mono hl hsub hmem
  rw [cl_idem hl] at hm
  exact hnot hm

def Plus (x c : E → ℝ) (s t : ℝ) : Prop :=
  ∃ e, x e = t ∧ t + s ≤ c e

def Minus (ρ : Finset E → ℕ) (x c : E → ℝ) (s t : ℝ) : Prop :=
  s < t ∧ ∃ e, x e = t ∧ e ∉ cl ρ (above (shift x c s) (t - s))

def Charged (ρ : Finset E → ℕ) (x c : E → ℝ) (s t : ℝ) : Prop :=
  Plus x c s t ∨ Minus ρ x c s t

theorem represent (hl : RankLaw ρ) (h0 : ∀ e, ρ {e} = 1)
    (hx : FlatProfile ρ x) (c : E → ℝ) {s : ℝ} (hs0 : 0 < s) (e : E) :
    let b := compress ρ x c s e;
    b = 0 ∨ b = s ∨ b ∈ levels c ∨
      ∃ t ∈ levels x, Charged ρ x c s t ∧ (b = t - s ∨ b = t + s) := by
  let b := compress ρ x c s e;
  change b = 0 ∨ _
  rcases ((close_flat hl h0 (shift x c s)).1 e).eq_or_lt with hb|hb
  · exact Or.inl hb.symm
  obtain ⟨i,hi,hout⟩ := jump hl h0 (shift x c s) e (b := b) hb rfl
  rw [shift,max_def] at hi
  split at hi
  · rename_i h
    rw [min_def] at hi
    split at hi
    · exact Or.inr (Or.inr (Or.inl (mem_levels.mpr ⟨hb,i,hi⟩)))
    · rename_i h'
      rcases (hx.1 i).eq_or_lt with hx0|hx0
      · exact Or.inr (Or.inl (by change b = s; rw [← hi,← hx0,zero_add]))
      · exact Or.inr (Or.inr (Or.inr ⟨_,mem_levels.mpr ⟨hx0,i,rfl⟩,
          Or.inl ⟨i,rfl,(lt_of_not_ge h').le⟩,Or.inr hi.symm⟩))
  · have hs : s < x i := by
      have hb' : 0 < b := hb
      linarith
    have hxpos := hs0.trans hs
    exact Or.inr (Or.inr (Or.inr ⟨_,mem_levels.mpr ⟨hxpos,i,rfl⟩,
      Or.inr ⟨hs,i,rfl,by rw [hi];exact hout⟩,Or.inl hi.symm⟩))

/-- Add the highest witness first, so it is in the higher set for
every remaining witness. -/
theorem count (hl : RankLaw ρ) (x : E → ℝ) (S T : Finset E)
    (B : Finset ℝ) (hsub : S ⊆ T)
    (h : ∀ t ∈ B, ∃ e ∈ T, x e = t ∧ e ∉ cl ρ (above x t ∪ S)) :
    ρ S + B.card ≤ ρ T := by
  induction B using Finset.induction_on_max generalizing S with
  | empty => simpa using hl.mono hsub
  | insert t B ht ih =>
    obtain ⟨e,he,hx,hout⟩ := h t (mem_insert_self ..)
    have hinc : ρ S < ρ (insert e S) := by
      refine (hl.mono (subset_insert _ _)).lt_of_ne ?_
      intro heq
      exact hout (cl_mono hl subset_union_right (mem_cl.mpr heq.symm))
    have h' : ρ (insert e S) + B.card ≤ ρ T := by
      apply ih (insert e S) (insert_subset he hsub)
      intro u hu
      obtain ⟨i,hi,heq,hno⟩ := h u (mem_insert_of_mem hu)
      refine ⟨i,hi,heq,fun hmem => hno (cl_mono hl ?_ hmem)⟩
      have he' : e ∈ above x u := mem_above.mpr (hx ▸ ht u hu)
      exact union_subset subset_union_left
        (insert_subset (mem_union_left _ he') subset_union_right)
    rw [card_insert_of_notMem (show t ∉ B from fun h => (ht t h).false)]
    omega


/-- Integrating the coverage count of half-open intervals recovers the
sum of their lengths, including intervals of length zero. -/
theorem sum_lengths (hl : RankLaw ρ) (x c : E → ℝ) (lo hi : ℝ → ℝ)
    (hlo : ∀ t ∈ levels x, 0 ≤ lo t) (hlen : ∀ t ∈ levels x, lo t ≤ hi t)
    (bound : ∀ u : ℝ, 0 < u →
      let Q := (levels x).filter fun t => u ∈ Set.Ioc (lo t) (hi t)
      Q.card + 2 * ρ (cut x u ∩ cut c u) ≤ ρ (cut x u) + ρ (cut c u)) :
    (∑ t ∈ levels x, (hi t - lo t)) ≤ discrepancy ρ x c := by
  let f (t : ℝ) := (Set.Ioc (lo t) (hi t)).indicator (fun _ => (1:ℝ))
  have hf (t : ℝ) (_ : t ∈ levels x) :
      Integrable (f t) (volume.restrict (Set.Ioi 0)) := by
    unfold f
    rw [← IntegrableOn, integrableOn_indicator_iff measurableSet_Ioc]
    exact integrableOn_const (ne_of_lt ((measure_mono Set.inter_subset_left).trans_lt
      measure_Ioc_lt_top))
  have hfi (t : ℝ) (ht : t ∈ levels x) :
      hi t - lo t = ∫ u in Set.Ioi (0:ℝ), f t u := by
    have hsub : Set.Ioc (lo t) (hi t) ⊆ Set.Ioi 0 :=
      fun _ hu => (hlo t ht).trans_lt hu.1
    unfold f
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub,
      setIntegral_const,Real.volume_real_Ioc_of_le (hlen t ht),smul_eq_mul,mul_one]
  rw [sum_congr rfl hfi,← integral_finsetSum _ hf]
  refine setIntegral_mono_on (integrable_finsetSum _ hf)
    (integrable_discrepancy hl x c) measurableSet_Ioi ?_
  intro u hu
  have h := bound u hu
  dsimp only at h
  rw [le_sub_iff_add_le]
  have count_eq : ∑ t ∈ levels x, f t u =
      (((levels x).filter fun t => u ∈ Set.Ioc (lo t) (hi t)).card : ℝ) := by
    simp [f,Set.indicator]
  rw [count_eq]
  exact_mod_cast h

open scoped Classical

/-- For each level retained at the maximum scale, give priority to
the plus sign when both kinds of witnesses are available. -/
theorem budget (hl : RankLaw ρ) (h0 : ∀ e, ρ {e} = 1)
    (hx : FlatProfile ρ x) (c : E → ℝ) (w : ℝ → ℝ)
    (hw : ∀ t, 0 ≤ w t) (hwit : ∀ t, 0 < w t → Charged ρ x c (w t) t) :
    ∑ t ∈ levels x, w t ≤ discrepancy ρ x c := by
  let lo (t : ℝ) := if Plus x c (w t) t then t else t - w t
  let hi (t : ℝ) := lo t + w t
  have hlo (t : ℝ) (ht : t ∈ levels x) : 0 ≤ lo t := by
    have hpos := (mem_levels.mp ht).1
    unfold lo
    split
    · exact hpos.le
    · rename_i hn
      rcases (hw t).eq_or_lt with h|h
      · linarith
      exact sub_nonneg.mpr ((hwit t h).resolve_left hn).1.le
  have hlen (t : ℝ) (_ : t ∈ levels x) : lo t ≤ hi t := le_add_of_nonneg_right (hw t)
  have heq (t : ℝ) : hi t - lo t = w t := by unfold hi; ring
  rw [← sum_congr (s₁ := levels x) rfl (fun t _ => heq t)]
  apply sum_lengths hl x c lo hi hlo hlen
  intro u _
  let Q := (levels x).filter fun t => u ∈ Set.Ioc (lo t) (hi t)
  let D := cut x u ∩ cut c u
  have hw' (t : ℝ) (ht : t ∈ Q) : 0 < w t := by
    have h := (mem_filter.mp ht).2
    exact pos_of_lt_add_right (h.1.trans_le h.2)
  have hp : ρ D + (Q.filter (fun t => t < u)).card ≤ ρ (cut c u) := by
    apply count hl x D _ _ inter_subset_right
    intro t ht
    obtain ⟨htQ,htu⟩ := mem_filter.mp ht
    obtain ⟨ht',hlo',hhi⟩ := mem_filter.mp htQ
    have hplus : Plus x c (w t) t := by
      by_contra hn
      simp [hi,lo,hn] at hhi
      exact htu.not_ge hhi
    simp only [hi,lo,if_pos hplus] at hhi
    obtain ⟨e,he,hce⟩ := hplus
    refine ⟨e,mem_cut.mpr (hhi.trans hce),he,?_⟩
    have hsub : D ⊆ above x t := fun i hm =>
      mem_above.mpr (htu.trans_le (mem_cut.mp (mem_inter.mp hm).1))
    rw [union_eq_left.mpr hsub,above_flat hl h0 hx (mem_levels.mp ht').1.le,mem_above,he]
    exact lt_irrefl _
  have hm : ρ D + (Q.filter (fun t => ¬ t < u)).card ≤ ρ (cut x u) := by
    apply count hl x D _ _ inter_subset_left
    intro t ht
    obtain ⟨htQ,htu⟩ := mem_filter.mp ht
    obtain ⟨_,hlo',_⟩ := mem_filter.mp htQ
    have hnot : ¬ Plus x c (w t) t := fun h => htu (by simpa [lo,h] using hlo')
    simp only [lo,if_neg hnot] at hlo'
    obtain ⟨_,e,he,hout⟩ := (hwit t (hw' t htQ)).resolve_left hnot
    refine ⟨e,mem_cut.mpr (by rw [he]; exact le_of_not_gt htu),he,?_⟩
    intro bad
    apply hout
    refine cl_mono hl ?_ bad
    intro i hi
    rw [mem_above,shift]
    rcases mem_union.mp hi with hi|hi
    · exact lt_of_lt_of_le (sub_lt_sub_right (mem_above.mp hi) _) (le_max_left ..)
    · obtain ⟨hix,hic⟩ := mem_inter.mp hi
      refine lt_of_lt_of_le (lt_min ?_ ?_) (le_max_right ..)
      · exact hlo'.trans_le (mem_cut.mp hic)
      · exact hlo'.trans_le ((mem_cut.mp hix).trans (le_add_of_nonneg_right (hw t)))
  have he := card_filter_add_card_filter_not (s := Q) (fun t => t < u)
  change Q.card + 2 * ρ D ≤ _
  omega

end Charge

/-- Lemma 5.1. The charges need only bound the cost of the levels used
in the expressions, so it is safe to include every eligible witness. -/
theorem compression (hl : RankLaw ρ) (h0 : ∀ e, ρ {e} = 1)
    {x c : E → ℝ} (hx : FlatProfile ρ x) (_hc : FlatProfile ρ c) (S : Finset ℝ) :
    ∃ w : ℝ → ℝ, (∀ t, 0 ≤ w t) ∧ (∑ t ∈ levels x, w t) ≤ discrepancy ρ x c ∧
      ∀ s ∈ S, 0 < s → ∀ e, let b := compress ρ x c s e;
                              b = 0 ∨ b = s ∨ b ∈ levels c ∨
                                ∃ t ∈ levels x, s ≤ w t ∧ (b = t - s ∨ b = t + s) := by
  classical
  let eligible (t : ℝ) := insert 0 (S.filter fun s => Charge.Charged ρ x c s t)
  have ne (t : ℝ) : (eligible t).Nonempty := ⟨0,mem_insert_self ..⟩
  let w (t : ℝ) := (eligible t).max' (ne t)
  have hw (t : ℝ) : 0 ≤ w t := le_max' _ _ (mem_insert_self ..)
  refine ⟨w,hw,Charge.budget hl h0 hx c w hw ?_,?_⟩
  · intro t ht
    have hm : w t ∈ eligible t := max'_mem _ _
    exact (mem_filter.mp ((mem_insert.mp hm).resolve_left ht.ne')).2
  · intro s hs hs' e
    rcases Charge.represent hl h0 hx c hs' e with h|h|h|⟨t,ht,hch,h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨t,ht,
        le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨hs,hch⟩)),h⟩))

end RotaRectangular

end Mod_Compression


-- ============================================================
-- Module: RotaRectangular.Scales
-- ============================================================
noncomputable section Mod_Scales

/- Section 6.1. The monotone root defining each cell scale is
continuous in the profiles. This uses a uniform lower bound on the
increment of the root equation, without any compactness assumption. -/

open Finset RotaAllocation
namespace RotaRectangular

variable {P : Type*} [TopologicalSpace P] {m r : ℕ} {ρ : Finset (Occ m r) → ℕ}

namespace Scales

theorem root (ψ : P → ℝ → ℝ) (M : P → ℝ)
    (zero : ∀ p, ψ p 0 = M p) (nonneg : ∀ p, 0 ≤ M p)
    (cont : ∀ p, Continuous (ψ p)) (cont' : ∀ s, Continuous fun p => ψ p s)
    (lip : ∀ p s t, ψ p s ≤ ψ p t + 2 * |s-t|) :
    ∃ s : P → ℝ, Continuous s ∧ ∀ p, 0 ≤ s p ∧ s p ≤ M p ∧ M p ≤ 5*s p ∧
      ψ p (s p) = 3*s p := by
  let F (p : P) (t : ℝ) := 3*t - ψ p t
  have aux (p : P) : ∃ s ∈ Set.Icc 0 (M p), F p s = 0 := by
    have hF : Continuous (F p) := (continuous_const.mul continuous_id).sub (cont p)
    apply intermediate_value_Icc (nonneg p) hF.continuousOn
    constructor
    · simp [F,zero,nonneg]
    have h := lip p (M p) 0
    rw [zero,sub_zero,abs_of_nonneg (nonneg p)] at h
    unfold F; linarith
  choose s hs he using aux
  refine ⟨s,?_,fun p => ⟨(hs p).1,(hs p).2,?_,?_⟩⟩
  · refine continuous_iff_continuousAt.mpr fun p => ?_
    have hF : Continuous (fun q => |F q (s p)|) :=
      (continuous_const.sub (cont' (s p))).abs
    have hbound (q : P) : dist (s q) (s p) ≤ |F q (s p)| := by
      have hq := he q
      rw [Real.dist_eq,abs_le]
      have h1 := lip q (s q) (s p)
      have h2 := lip q (s p) (s q)
      rw [abs_sub_comm (s p)] at h2
      have hx := le_abs_self (F q (s p))
      have hy := neg_le_abs (F q (s p))
      unfold F at *
      rcases le_total (s q) (s p) with h|h
      · rw [abs_of_nonpos (sub_nonpos.mpr h)] at h1 h2
        constructor <;> linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr h)] at h1 h2
        constructor <;> linarith
    have hv := hF.tendsto p
    simp only [he,abs_zero] at hv
    exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hbound hv)
  · have h := lip p 0 (s p)
    rw [zero,zero_sub,abs_neg,abs_of_nonneg (hs p).1] at h
    have h' := he p
    unfold F at h'
    linarith
  · exact (sub_eq_zero.mp (he p)).symm

def gap (ρ : Finset (Occ m r) → ℕ) (x y : Fin m → Occ m r → ℝ) (c : Occ m r → ℝ)
    (i : Cell m) (s : ℝ) (k : Fin r) :=
  compress ρ (x i.1) c s (i.1,k) - compress ρ (y i.2) c s (i.1,k)

def score (ρ : Finset (Occ m r) → ℕ) (x y : Fin m → Occ m r → ℝ) (c : Occ m r → ℝ)
    (s : Cell m → ℝ) (i : Cell m) (k : Fin r) :=
  max (gap ρ x y c i (s i) k - 2 * s i) 0

theorem gap_cont (law : RowRank m r ρ)
    {x y : P → Fin m → Occ m r → ℝ} {c : P → Occ m r → ℝ} {s : P → ℝ}
    (cx : ∀ i, Continuous fun p => x p i) (cy : ∀ j, Continuous fun p => y p j)
    (cc : Continuous c) (cs : Continuous s) (i : Cell m) (k : Fin r) :
    Continuous (fun p => gap ρ (x p) (y p) (c p) i (s p) k) := by
  have ce := continuous_apply (A := fun _ : Occ m r => ℝ) (i.1,k)
  exact (ce.comp (compress_continuous law.toRankLaw law.loopless (cx i.1) cc cs)).sub
    (ce.comp (compress_continuous law.toRankLaw law.loopless (cy i.2) cc cs))

theorem gap_lip (law : RowRank m r ρ)
    (x y : Fin m → Occ m r → ℝ) (c : Occ m r → ℝ)
    (i : Cell m) (s t : ℝ) (k : Fin r) :
    gap ρ x y c i s k ≤ gap ρ x y c i t k + 2 * |s - t| := by
  unfold gap
  linarith [(abs_le.mp (compress_lipschitz law.toRankLaw law.loopless (x i.1) c s t (i.1,k))).2,
    (abs_le.mp (compress_lipschitz law.toRankLaw law.loopless (y i.2) c s t (i.1,k))).1]

theorem gap_zero (law : RowRank m r ρ)
    {x y : Fin m → Occ m r → ℝ} (c : Occ m r → ℝ)
    (hx : ∀ i, FlatProfile ρ (x i)) (hy : ∀ j, FlatProfile ρ (y j))
    (i : Cell m) (k : Fin r) :
    gap ρ x y c i 0 k = x i.1 (i.1,k) - y i.2 (i.1,k) := by
  have eq (z : Occ m r → ℝ) (hz : FlatProfile ρ z) :
      compress ρ z c 0 (i.1,k) = z (i.1,k) :=
    sub_eq_zero.mp (abs_nonpos_iff.mp
      (compress_close law.toRankLaw law.loopless hz c le_rfl (i.1,k)))
  rw [gap,eq _ (hx _),eq _ (hy _)]


def Good (ρ : Finset (Occ m r) → ℕ) (x y : Fin m → Occ m r → ℝ)
    (c : Occ m r → ℝ) (M s : Cell m → ℝ) :=
  ∀ i, 0 ≤ s i ∧ s i ≤ M i ∧ M i ≤ 5 * s i ∧
    (0 < s i → ∃ k, gap ρ x y c i (s i) k = 3 * s i)

def IsMax (x y : Fin m → Occ m r → ℝ) (M : Cell m → ℝ) :=
  ∀ i, 0 ≤ M i ∧ (∀ k, x i.1 (i.1,k) - y i.2 (i.1,k) ≤ M i) ∧
    (0 < M i → ∃ k, x i.1 (i.1,k) - y i.2 (i.1,k) = M i)

/-- Solve one cell's equation after taking the maximum over its labels
and zero. The optional index supplies zero even for an empty family. -/
private theorem maxRoot {I : Type*} [Fintype I] (g : P → ℝ → I → ℝ) (M : P → ℝ)
    (bound : ∀ p, 0 ≤ M p ∧ (∀ k, g p 0 k ≤ M p) ∧
      (0 < M p → ∃ k, g p 0 k = M p))
    (ct : ∀ p k, Continuous fun t => g p t k)
    (cp : ∀ t k, Continuous fun p => g p t k)
    (glip : ∀ p s t k, g p s k ≤ g p t k + 2 * |s-t|) :
    ∃ u : P → ℝ, Continuous u ∧ ∀ p, 0 ≤ u p ∧ u p ≤ M p ∧ M p ≤ 5 * u p ∧
      (0 < u p → ∃ k, g p (u p) k = 3 * u p) := by
  let f (p : P) (t : ℝ) (k : Option I) := k.elim 0 (g p t)
  let ψ (p : P) (t : ℝ) := univ.sup' univ_nonempty (f p t)
  have le (p : P) (t : ℝ) (k : Option I) : f p t k ≤ ψ p t :=
    le_sup' _ (mem_univ k)
  have hz (p : P) : ψ p 0 = M p := by
    obtain ⟨hn,hm,he⟩ := bound p
    apply le_antisymm
    · refine (sup'_le_iff _ _).mpr ?_
      rintro (_|k) _
      · exact hn
      · exact hm k
    · rcases hn.eq_or_lt with h|h
      · rw [← h]; exact le p 0 none
      obtain ⟨k,hk⟩ := he h
      rw [← hk]; exact le p 0 (some k)
  have hcont (p : P) : Continuous (ψ p) := by
    apply Continuous.finset_sup'_apply (f := fun k t => f p t k)
    rintro (_|k) _
    · exact continuous_const
    exact ct p k
  have hcont' (t : ℝ) : Continuous fun p => ψ p t := by
    apply Continuous.finset_sup'_apply (f := fun k p => f p t k)
    rintro (_|k) _
    · exact continuous_const
    exact cp t k
  have lip (p : P) (s t : ℝ) : ψ p s ≤ ψ p t + 2 * |s - t| := by
    refine (sup'_le_iff _ _).mpr ?_
    rintro (_|k) _
    · exact le_add_of_le_of_nonneg (le p t none) (by positivity)
    exact (glip p s t k).trans (add_le_add_left (le p t (some k)) _)
  obtain ⟨u,cu,hu⟩ := root ψ M hz (fun p => (bound p).1) hcont hcont' lip
  refine ⟨u,cu,fun p => ?_⟩
  obtain ⟨h1,h2,h3,h4⟩ := hu p
  refine ⟨h1,h2,h3,fun hp => ?_⟩
  obtain ⟨k,_,hk⟩ := exists_mem_eq_sup' univ_nonempty (f p (u p))
  cases k with
  | none =>
    have hz : 3 * u p = 0 := h4.symm.trans hk
    exact (ne_of_gt (mul_pos (by norm_num : (0:ℝ) < 3) hp) hz).elim
  | some k => exact ⟨k,hk.symm.trans h4⟩

theorem scales (law : RowRank m r ρ)
    (x y : P → Fin m → Occ m r → ℝ) (c : P → Occ m r → ℝ) (M : P → Cell m → ℝ)
    (cx : ∀ i, Continuous fun p => x p i) (cy : ∀ j, Continuous fun p => y p j)
    (cc : Continuous c)
    (hx : ∀ p i, FlatProfile ρ (x p i)) (hy : ∀ p j, FlatProfile ρ (y p j))
    (hM : ∀ p, IsMax (x p) (y p) (M p)) :
    ∃ s : P → Cell m → ℝ, (∀ i, Continuous fun p => s p i) ∧
      ∀ p, Good ρ (x p) (y p) (c p) (M p) (s p) := by
  have pick (i : Cell m) : ∃ u : P → ℝ, Continuous u ∧
      ∀ p, 0 ≤ u p ∧ u p ≤ M p i ∧ M p i ≤ 5 * u p ∧
        (0 < u p → ∃ k, gap ρ (x p) (y p) (c p) i (u p) k = 3 * u p) := by
    refine maxRoot (fun p t => gap ρ (x p) (y p) (c p) i t) (fun p => M p i) ?_ ?_ ?_ ?_
    · intro p
      simp only [gap_zero law _ (hx p) (hy p)]
      exact hM p i
    · intro p k
      exact gap_cont law (x := fun _ => x p) (y := fun _ => y p) (c := fun _ => c p)
        (fun _ => continuous_const) (fun _ => continuous_const) continuous_const continuous_id i k
    · intro t k
      exact gap_cont law cx cy cc continuous_const i k
    · exact fun p s t k => gap_lip law _ _ _ i s t k
  obtain ⟨s,hs⟩ := Classical.axiomOfChoice pick
  exact ⟨fun p i => s i p, fun i => (hs i).1, fun p i => (hs i).2 p⟩

theorem score_cont (law : RowRank m r ρ)
    {x y : P → Fin m → Occ m r → ℝ} {c : P → Occ m r → ℝ} {s : P → Cell m → ℝ}
    (cx : ∀ i, Continuous fun p => x p i) (cy : ∀ j, Continuous fun p => y p j)
    (cc : Continuous c) (cs : ∀ i, Continuous fun p => s p i)
    (i : Cell m) (k : Fin r) :
    Continuous (fun p => score ρ (x p) (y p) (c p) (s p) i k) :=
  ((gap_cont law cx cy cc (cs i) i k).sub (continuous_const.mul (cs i))).max continuous_const

theorem score_sound (law : RowRank m r ρ)
    {x y : Fin m → Occ m r → ℝ} (c : Occ m r → ℝ) {s : Cell m → ℝ}
    (hx : ∀ i, FlatProfile ρ (x i)) (hy : ∀ j, FlatProfile ρ (y j))
    (i : Cell m) (k : Fin r) (hs : 0 ≤ s i) (h : 0 < score ρ x y c s i k) :
    y i.2 (i.1,k) < x i.1 (i.1,k) := by
  have hpos := (lt_max_iff.mp h).resolve_right (lt_irrefl _)
  have hle := gap_lip law x y c i (s i) 0 k
  rw [gap_zero law _ hx hy,sub_zero,abs_of_nonneg hs] at hle
  linarith

end Scales
end RotaRectangular

end Mod_Scales


-- ============================================================
-- Module: RotaRectangular.Budget
-- ============================================================
noncomputable section Mod_Budget

/-
# From profiles to a score budget

Keep the level parameters of the rows, columns and center in a disjoint
sum. At each cutoff, the unperturbed maximum eliminates the cell scale.
All scores in the cell belong to the field generated by the retained
parameters, including when their compressed values coincide.
-/
open Finset RotaAllocation
namespace RotaRectangular

variable {m r : ℕ} {ρ : Finset (Occ m r) → ℕ}

namespace Scales

/-- An affine coordinate in the scale, with slope bounded by one. -/
def Form (K : IntermediateField ℚ ℝ) (s z : ℝ) :=
  ∃ k ∈ K, -1 ≤ k ∧ k ≤ 1 ∧ z - k * s ∈ K

theorem form_of_level {E : Type*} [Fintype E] {x c : E → ℝ}
    {z s : ℝ} {K : IntermediateField ℚ ℝ} {w : ℝ → ℝ}
    (h : z = 0 ∨ z = s ∨ z ∈ levels c ∨ ∃ t ∈ levels x, s ≤ w t ∧ (z = t - s ∨ z = t + s))
    (center : ∀ t ∈ levels c, t ∈ K)
    (level : ∀ t ∈ levels x, s ≤ w t → t ∈ K) : Form K s z := by
  rcases h with h|h|h|⟨t,ht,hw,h|h⟩
  · exact ⟨0,zero_mem _,by norm_num,by norm_num,by simp [h]⟩
  · exact ⟨1,one_mem _,by norm_num,le_rfl,by simp [h]⟩
  · exact ⟨0,zero_mem _,by norm_num,by norm_num,by simpa using center z h⟩
  · refine ⟨-1,neg_mem (one_mem _),le_rfl,by norm_num,?_⟩
    rw [h,neg_one_mul,sub_neg_eq_add,sub_add_cancel]
    exact level t ht hw
  · refine ⟨1,one_mem _,by norm_num,le_rfl,?_⟩
    rw [h,one_mul,add_sub_cancel_right]
    exact level t ht hw

theorem eliminate_scale {K : IntermediateField ℚ ℝ} {s z z' : ℝ}
    (hz : Form K s z) (hz' : Form K s z') (h : z - z' = 3*s) : s ∈ K := by
  obtain ⟨k,hk,_,h1,hz⟩ := hz
  obtain ⟨l,hl,h2,_,hz'⟩ := hz'
  have hne : 3 - k + l ≠ 0 := by linarith
  have h3 : (3 : ℝ) ∈ K := by exact_mod_cast K.natCast_mem 3
  have eq : s = ((z - k*s) - (z' - l*s)) / (3 - k + l) := by
    apply (eq_div_iff hne).mpr
    linarith
  rw [eq]
  exact div_mem (sub_mem hz hz') (add_mem (sub_mem h3 hk) hl)

theorem Form.eval {K : IntermediateField ℚ ℝ} {s z : ℝ}
    (h : Form K s z) (hs : s ∈ K) : z ∈ K := by
  obtain ⟨k,hk,_,_,hz⟩ := h
  simpa using add_mem hz (mul_mem hk hs)

theorem score_mem {x y : Fin m → Occ m r → ℝ} {c : Occ m r → ℝ}
    {s M : Cell m → ℝ} {K : IntermediateField ℚ ℝ} (hs : Good ρ x y c M s)
    {i : Cell m} (hi : 0 < s i)
    (hr : ∀ e, Form K (s i) (compress ρ (x i.1) c (s i) e))
    (hc : ∀ e, Form K (s i) (compress ρ (y i.2) c (s i) e))
    (k : Fin r) : score ρ x y c s i k ∈ K := by
  obtain ⟨l,hmax⟩ := (hs i).2.2.2 hi
  have hsi := eliminate_scale (hr (i.1,l)) (hc (i.1,l)) hmax
  have h2 : (2 : ℝ) ∈ K := by exact_mod_cast K.natCast_mem 2
  rw [score,max_def]
  split
  · exact zero_mem _
  · exact sub_mem (sub_mem ((hr _).eval hsi) ((hc _).eval hsi)) (mul_mem h2 hsi)

abbrev Parameters (x y : Fin m → Occ m r → ℝ) (c : Occ m r → ℝ) :=
  (Σ i, ↥(levels (x i))) ⊕ (Σ j, ↥(levels (y j))) ⊕ ↥(levels c)

def value {x y : Fin m → Occ m r → ℝ} {c : Occ m r → ℝ} : Parameters x y c → ℝ
  | .inl ⟨_,t⟩ => t.val
  | .inr (.inl ⟨_,t⟩) => t.val
  | .inr (.inr t) => t.val

def charge {x y : Fin m → Occ m r → ℝ} {c : Occ m r → ℝ}
    (u v : Fin m → ℝ → ℝ) (S : ℝ) : Parameters x y c → ℝ
  | .inl ⟨i,t⟩ => u i t.val
  | .inr (.inl ⟨j,t⟩) => v j t.val
  | .inr (.inr _) => S

theorem charge_sum (x y : Fin m → Occ m r → ℝ) (c : Occ m r → ℝ)
    (u v : Fin m → ℝ → ℝ) (S : ℝ) :
    (∑ j : Parameters x y c, charge u v S j) =
      (∑ i, ∑ t ∈ levels (x i), u i t) + (∑ j, ∑ t ∈ levels (y j), v j t) +
        ((levels c).card : ℝ) * S := by
  simp only [Parameters,Fintype.sum_sum_type,Fintype.sum_sigma,charge, sum_const,
    card_univ,Fintype.card_coe,nsmul_eq_mul,add_assoc]
  congr 1
  · exact sum_congr rfl fun i _ => sum_attach _ _
  congr 1
  exact sum_congr rfl fun j _ => sum_attach _ _


theorem oneBudget (law : RowRank m r ρ) (x y : Fin m → Occ m r → ℝ) (c : Occ m r → ℝ)
    (M s : Cell m → ℝ) (hx : ∀ i, FlatProfile ρ (x i)) (hy : ∀ j, FlatProfile ρ (y j))
    (hc : FlatProfile ρ c) (hs : Good ρ x y c M s)
    (pos : 0 < ∑ i, M i)
    (budget : (m : ℝ)*((∑ i, discrepancy ρ (x i) c) + ∑ j, discrepancy ρ (y j) c)
      < 6*r*∑ i, M i)
    (bound : ∀ i, 35*(m : ℝ)*M i ≤ 37*∑ j, M j) :
    ScoreBudget m r (score ρ x y c s) := by
  classical
  have ne : (univ : Finset (Cell m)).Nonempty := by
    by_contra! hempty
    simp [hempty] at pos
  obtain ⟨q,_,hq⟩ := exists_max_image univ M ne
  have hS := (hs q).1.trans (hs q).2.1
  let D := univ.image s
  choose u hu hu' hr using fun i => compression law.toRankLaw law.loopless (hx i) hc D
  choose v hv hv' hcol using fun j => compression law.toRankLaw law.loopless (hy j) hc D
  let J := Parameters x y c
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin _).symm
  let w : J → ℝ := charge u v (M q)
  let H := (∑ i, discrepancy ρ (x i) c) + ∑ j, discrepancy ρ (y j) c
  refine ⟨_,s,fun l => value (e l),fun l => w (e l),∑ i, M i,H,M q,fun i => (hs i).1,
    ?_,?_,pos,?_,?_,budget,bound q,?_⟩
  · intro l
    change 0 ≤ charge u v (M q) (e l)
    rcases e l with ⟨i,t⟩|⟨j,t⟩|t
    · exact hu i t.val
    · exact hv j t.val
    · exact hS
  · intro i hi
    obtain ⟨k,hk⟩ := (hs i).2.2.2 hi
    exact ⟨k,lt_max_of_lt_left (by linarith)⟩
  · rw [mul_sum]
    exact sum_le_sum fun i _ => (hs i).2.2.1
  · rw [Equiv.sum_comp e w]
    change (∑ j : Parameters x y c, charge u v (M q) j) ≤ _
    rw [charge_sum]
    have hcard : ((levels c).card : ℝ) ≤ r := by
      exact_mod_cast (card_levels law.toRankLaw law.loopless hc).trans_eq law.full
    exact add_le_add (add_le_add (sum_le_sum fun i _ => hu' i) (sum_le_sum fun j _ => hv' j))
      (mul_le_mul_of_nonneg_right hcard hS)
  · intro a ha i hi k
    let K := IntermediateField.adjoin ℚ
      (Set.range fun l : {l // a < w (e l)} => value (e l.val))
    have mem (j : J) (hj : a < w j) : value j ∈ K := by
      apply IntermediateField.subset_adjoin
      exact ⟨⟨e.symm j,by simpa using hj⟩,by simp⟩
    have hcenter (t : ℝ) (ht : t ∈ levels c) : t ∈ K :=
      mem (.inr (.inr ⟨t,ht⟩)) (hi.trans_le ((hs i).2.1.trans (hq i (mem_univ _))))
    have hsi : 0 < s i := ha.trans_lt hi
    have hd : s i ∈ D := mem_image_of_mem _ (mem_univ i)
    refine score_mem (K := K) hs hsi ?_ ?_ k
    · intro z
      refine form_of_level (hr i.1 _ hd hsi z) hcenter ?_
      intro t ht h
      exact mem (.inl ⟨i.1,t,ht⟩) (hi.trans_le h)
    · intro z
      refine form_of_level (hcol i.2 _ hd hsi z) hcenter ?_
      intro t ht h
      exact mem (.inr (.inl ⟨i.2,t,ht⟩)) (hi.trans_le h)

end Scales

open Scales

/-- Sections 5–6, assuming the center and peak estimates of Section 4.
The output scores have exactly the continuity, soundness and parameter
budget required by the simplex and tie-breaking arguments. -/
theorem makeScores {m r : ℕ} {ρ : Finset (Occ m r) → ℕ} (law : RowRank m r ρ)
    {P : Type*} [TopologicalSpace P]
    (x y : P → Fin m → Occ m r → ℝ) (c : P → Occ m r → ℝ) (M : P → Cell m → ℝ)
    (cx : ∀ i, Continuous fun p => x p i) (cy : ∀ j, Continuous fun p => y p j)
    (cc : Continuous c)
    (hx : ∀ p i, FlatProfile ρ (x p i)) (hy : ∀ p j, FlatProfile ρ (y p j))
    (hc : ∀ p, FlatProfile ρ (c p))
    (gap : ∀ p i, 0 ≤ M p i ∧ (∀ k, x p i.1 (i.1,k) - y p i.2 (i.1,k) ≤ M p i) ∧
      (0 < M p i → ∃ k, x p i.1 (i.1,k) - y p i.2 (i.1,k) = M p i))
    (pos : ∀ p, 0 < ∑ i, M p i)
    (budget : ∀ p, (m : ℝ)*((∑ i, discrepancy ρ (x p i) (c p)) +
      ∑ j, discrepancy ρ (y p j) (c p)) < 6*r*∑ i, M p i)
    (bound : ∀ p i, 35*(m : ℝ)*M p i ≤ 37*∑ j, M p j) :
    ∃ b : P → Cell m → Fin r → ℝ, (∀ i e, Continuous fun p => b p i e) ∧
      (∀ p i e, 0 < b p i e → y p i.2 (i.1,e) < x p i.1 (i.1,e)) ∧
      ∀ p, ScoreBudget m r (b p) := by
  obtain ⟨s,cs,hs⟩ := scales law x y c M cx cy cc hx hy gap
  refine ⟨fun p => score ρ (x p) (y p) (c p) (s p), score_cont law cx cy cc cs, ?_,?_⟩
  · intro p i e
    exact score_sound law (c p) (hx p) (hy p) i e (hs p i).1
  · intro p
    exact oneBudget law _ _ _ _ _ (hx p) (hy p) (hc p) (hs p) (pos p) (budget p) (bound p)

end RotaRectangular

end Mod_Budget


-- ============================================================
-- Module: RotaRectangular.Theorem
-- ============================================================
noncomputable section Mod_Theorem

/- End-to-end statements for a rectangular array of input matroid bases. -/
open Finset
namespace RotaRectangular

variable {m n r : ℕ} {α : Type*}

theorem analytic (hr : 0 < r) (width : 36*r ≤ m) : AnalyticStep m r := by
  intro ρ law
  have hm : 0 < m := by omega
  let P := TestSimplex (Test m r ρ)
  let x (p : P) := rowProfile ρ (demand p)
  let y (p : P) := colProfile p
  let c (p : P) := center ρ m (demand p)
  let M (p : P) := maxGap (demand p) (y p)
  have hu (p : P) : ∀ e, 0 ≤ demand p e := avg_nn (fun a : Test m r ρ => a.val.1) p
  have cu : Continuous (fun p : P => demand p) := avg_ct _
  have clc := close_continuous law.toRankLaw law.loopless
  have cx (i : Fin m) : Continuous fun p : P => x p i := by
    apply clc.comp (f := fun p : P => mask (demand p) i)
    apply continuous_pi
    intro e
    by_cases h : e.1 = i
    · simp only [mask,h,ite_true]
      exact (continuous_apply e).comp cu
    · simp [mask,h,continuous_const]
  have cy (j : Fin m) : Continuous fun p : P => y p j :=
    clc.comp (avg_ct (fun a : Test m r ρ => a.val.2 j))
  have cc : Continuous c := (center_continuous law.toRankLaw law.loopless hm).comp cu
  have hx (p : P) (i : Fin m) : FlatProfile ρ (x p i) :=
    close_flat law.toRankLaw law.loopless _
  have hy (p : P) (j : Fin m) : FlatProfile ρ (y p j) :=
    close_flat law.toRankLaw law.loopless _
  have hc (p : P) : FlatProfile ρ (c p) :=
    center_flat law.toRankLaw law.loopless hm _
  have est (p : P) := totals law hm (hu p) (hy p) (strictDeficit law p)
  obtain ⟨b,cb,positive,bd⟩ := makeScores law x y c M cx cy cc hx hy hc
    (fun p i => by
      simp only [x,row_eq law (hu p)]
      exact gapSpec (demand p) (y p) i)
    (fun p => (est p).1)
    (fun p => centerBound law hm (hu p) (hy p) (est p).2.2)
    (fun p => peakBound law hr width (hu p) (hy p) (est p).1 (est p).2.1)
  refine ⟨b,cb,fun p i e h => ?_,bd⟩
  have gap := positive p i e h
  unfold x at gap
  rw [row_eq law (hu p)] at gap
  exact support_hit (fun a : Test m r ρ => a.val.1) (fun a => a.val.2 i.2) p (i.1,e)
    ((close_ge law.toRankLaw law.loopless _ _).trans_lt gap)

/-- Theorem 1.1, indexed version. Rank fixes the cardinality, so a row
whose range is a basis cannot repeat a label. The indices distinguish copies
in different rows even when the labels coincide. -/
theorem rectangular (M : Matroid α) (π : Occ m r → α)
    (hr : 0 < r) (width : 36*r ≤ m) (rank : M.eRank = r)
    (rows : ∀ i, M.IsBase (Set.range fun k => π (i,k))) :
    ∃ Q, Rainbow M π Q :=
  rectangularOfScores M π (by omega) width rank rows (fun pos => analytic pos width)

end RotaRectangular

end Mod_Theorem


section RotaR3H1Bridge

open Finset Set RotaRectangular RotaAllocation

private lemma eRk_F_eq_coe_toNat {M : Matroid ℕ} {n : ℕ} (hrank : M.eRank = n) (F : Set ℕ) :
    M.eRk F = ((M.eRk F).toNat : ℕ∞) := by
  have hle : M.eRk F ≤ (n : ℕ∞) := by
    rw [← hrank]
    exact M.eRk_le_eRank F
  have hne : M.eRk F ≠ ⊤ := by
    intro htop
    rw [htop] at hle
    exact ENat.natCast_ne_top n (top_le_iff.mp hle)
  exact (ENat.natCast_toNat hne).symm

private lemma base_finite_and_card {M : Matroid ℕ} {n : ℕ} (hrank : M.eRank = n)
    {B : Set ℕ} (hB : M.IsBase B) :
    B.Finite ∧ B.ncard = n := by
  have henc : B.encard = n := hB.encard_eq_eRank.trans hrank
  have hfin : B.Finite := Set.finite_of_encard_eq_coe henc
  refine ⟨hfin, ?_⟩
  rw [← ENat.natCast_inj, hfin.cast_ncard_eq, henc]

private lemma exists_enum_of_ncard_eq {S : Set ℕ} {k : ℕ} (hfin : S.Finite) (hcard : S.ncard = k) :
    ∃ f : Fin k → ℕ, Function.Injective f ∧ Set.range f = S := by
  classical
  let Sf : Finset ℕ := hfin.toFinset
  have hSf_card : Sf.card = k := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact hcard
  let e : Fin k ≃ Sf := (Fintype.equivFinOfCardEq (by simp [hSf_card])).symm
  refine ⟨fun j => (e j).val, fun a b hab => e.injective (Subtype.ext hab), ?_⟩
  ext x
  simp only [Set.mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    exact (Set.Finite.mem_toFinset hfin).mp (e j).property
  · intro hx
    refine ⟨e.symm ⟨x, (Set.Finite.mem_toFinset hfin).mpr hx⟩, ?_⟩
    simp

private lemma h1_zero_rank {M : Matroid ℕ} {n : ℕ} (hrank : M.eRank = n)
    (B : Fin n → Set ℕ) (hB : ∀ i, M.IsBase (B i))
    (F : Set ℕ) (hFsub : F ⊆ ⋃ i, B i) (hr0 : (M.eRk F).toNat = 0) :
    ∃ A : Fin n → Fin n → ℕ, (∀ i, Set.range (A i) = B i) ∧
      ∀ z, M.Indep (F ∩ Set.range fun i => A i z) := by
  have hF_empty : F = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hxF
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hFsub hxF)
    have hind : M.Indep ({x} : Set ℕ) := (hB i).indep.subset (Set.singleton_subset_iff.mpr hxi)
    have h1 : (1 : ℕ∞) ≤ M.eRk F := by
      calc (1 : ℕ∞) = ({x} : Set ℕ).encard := (Set.encard_singleton x).symm
        _ = M.eRk {x} := hind.eRk_eq_encard.symm
        _ ≤ M.eRk F := M.eRk_mono (Set.singleton_subset_iff.mpr hxF)
    rw [eRk_F_eq_coe_toNat hrank F, hr0] at h1
    simp at h1
  have hex : ∀ i : Fin n, ∃ f : Fin n → ℕ, Set.range f = B i := by
    intro i
    obtain ⟨hfin, hcard⟩ := base_finite_and_card hrank (hB i)
    obtain ⟨f, _, hf⟩ := exists_enum_of_ncard_eq hfin hcard
    exact ⟨f, hf⟩
  choose A hA using hex
  refine ⟨A, hA, fun z => ?_⟩
  rw [hF_empty, Set.empty_inter]
  exact M.empty_indep

private lemma h1_pos_rank {M : Matroid ℕ} {n : ℕ} (hrank : M.eRank = n)
    (B : Fin n → Set ℕ) (hB : ∀ i, M.IsBase (B i))
    (F : Set ℕ) (hFsub : F ⊆ ⋃ i, B i)
    (hrpos : 0 < (M.eRk F).toNat) (hwidth : 36 * (M.eRk F).toNat ≤ n) :
    ∃ A : Fin n → Fin n → ℕ, (∀ i, Set.range (A i) = B i) ∧
      ∀ z, M.Indep (F ∩ Set.range fun i => A i z) := by
  classical
  set r : ℕ := (M.eRk F).toNat
  have hUnionFin : (⋃ i, B i).Finite :=
    Set.finite_iUnion fun i => (base_finite_and_card hrank (hB i)).1
  have hFfin : F.Finite := hUnionFin.subset hFsub
  let N : Matroid ℕ := M.restrict F
  have hN_rank : N.eRank = (r : ℕ∞) := by
    rw [Matroid.eRank_restrict, eRk_F_eq_coe_toNat hrank F]
  have : N.Finite := ⟨hFfin⟩
  have hrow_ext : ∀ i : Fin n, ∃ f : Fin r → ℕ,
      Function.Injective f ∧ F ∩ B i ⊆ Set.range f ∧ N.IsBase (Set.range f) := by
    intro i
    have hSi_ind : N.Indep (F ∩ B i) :=
      Matroid.restrict_indep_iff.mpr ⟨(hB i).indep.subset Set.inter_subset_right, Set.inter_subset_left⟩
    obtain ⟨C, hCbase, hSiC⟩ := hSi_ind.exists_isBase_superset
    have hCsubF : C ⊆ F := hCbase.subset_ground
    have hCfin : C.Finite := hFfin.subset hCsubF
    have hCenc : C.encard = (r : ℕ∞) := hCbase.encard_eq_eRank.trans hN_rank
    have hCcard : C.ncard = r := by
      rw [← ENat.natCast_inj, hCfin.cast_ncard_eq, hCenc]
    obtain ⟨f, hfinj, hfrange⟩ := exists_enum_of_ncard_eq hCfin hCcard
    exact ⟨f, hfinj, hfrange.symm ▸ hSiC, hfrange.symm ▸ hCbase⟩
  choose rowEnum hrowInj hrowCov hrowBase using hrow_ext
  let π : Occ n r → ℕ := fun e => rowEnum e.1 e.2
  have hπ_rows : ∀ i : Fin n, N.IsBase (Set.range fun k => π (i, k)) := hrowBase
  obtain ⟨Q, hQpart, hQcols⟩ := RotaRectangular.rectangular N π hrpos hwidth hN_rank hπ_rows
  have huniq : ∀ e : Occ n r, ∃! z : Fin n, e ∈ Q z := fun e => hQpart.2 e (Finset.mem_univ e)
  let col : Occ n r → Fin n := fun e => (huniq e).choose
  have hmem_col : ∀ e : Occ n r, e ∈ Q (col e) := fun e => (huniq e).choose_spec.1
  have hcol_inj : ∀ i : Fin n, Function.Injective (fun k : Fin r => col (i, k)) := by
    intro i k₁ k₂ heq
    have h1 : (i, k₁) ∈ Q (col (i, k₁)) := hmem_col (i, k₁)
    have h2 : (i, k₂) ∈ Q (col (i, k₁)) := by
      dsimp only at heq
      rw [heq]
      exact hmem_col (i, k₂)
    have hinj := (hQcols (col (i, k₁))).2.1
    have hpair : ((i, k₁) : Occ n r) = (i, k₂) := hinj h1 h2 rfl
    exact (Prod.mk.inj hpair).2
  have hrow_build : ∀ i : Fin n, ∃ g : Fin n → ℕ, Set.range g = B i ∧
      ∀ z : Fin n, g z ∈ F → ∃ k : Fin r, col (i, k) = z ∧ g z = π (i, k) := by
    intro i
    obtain ⟨hBfin, hBcard⟩ := base_finite_and_card hrank (hB i)
    let K : Finset (Fin r) := Finset.univ.filter (fun k => π (i, k) ∈ B i)
    let usedCols : Finset (Fin n) := K.image (fun k => col (i, k))
    let freeCols : Finset (Fin n) := Finset.univ \ usedCols
    let remSet : Set ℕ := B i \ F
    have hremFin : remSet.Finite := hBfin.subset Set.sdiff_subset
    let remFinset : Finset ℕ := hremFin.toFinset
    have hK_image : (K.image (fun k => π (i, k)) : Set ℕ) = F ∩ B i := by
      ext x
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, K, Finset.mem_filter,
        Finset.mem_univ, true_and, Set.mem_inter_iff]
      constructor
      · rintro ⟨k, hkB, rfl⟩
        have hsub : Set.range (fun k => π (i, k)) ⊆ F := (hrowBase i).subset_ground
        exact ⟨hsub ⟨k, rfl⟩, hkB⟩
      · rintro ⟨hxF, hxB⟩
        obtain ⟨k, hk⟩ := hrowCov i ⟨hxF, hxB⟩
        exact ⟨k, by dsimp only [π]; rwa [hk], hk⟩
    have hK_card : K.card = (F ∩ B i).ncard := by
      have hinj_on : Set.InjOn (fun k => π (i, k)) (K : Set (Fin r)) :=
        fun a _ b _ h => hrowInj i h
      rw [← Set.ncard_coe_finset, ← hK_image, Finset.coe_image,
        hinj_on.ncard_image, Set.ncard_coe_finset]
    have hused_card : usedCols.card = K.card :=
      Finset.card_image_of_injective K (hcol_inj i)
    have hfree_card : freeCols.card = remFinset.card := by
      have hdisj : Disjoint (F ∩ B i) (B i \ F) := by
        rw [Set.disjoint_left]
        intro x hx1 hx2
        exact hx2.2 hx1.1
      have hunion : (F ∩ B i) ∪ (B i \ F) = B i := by
        ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
      have hsum : (F ∩ B i).ncard + (B i \ F).ncard = n := by
        rw [← Set.ncard_union_eq hdisj (hBfin.subset Set.inter_subset_right) hremFin,
          hunion, hBcard]
      have hrem_card : remFinset.card = (B i \ F).ncard := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      have hfc : freeCols.card + usedCols.card = n := by
        have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) usedCols
        simpa [freeCols] using h
      omega
    let fillEquiv : freeCols ≃ remFinset :=
      Fintype.equivOfCardEq (by simp [hfree_card])
    let g : Fin n → ℕ := fun z =>
      if hz : z ∈ usedCols then
        π (i, (Finset.mem_image.mp hz).choose)
      else
        (fillEquiv ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩⟩).val
    refine ⟨g, ?_, ?_⟩
    · ext x
      simp only [Set.mem_range]
      constructor
      · rintro ⟨z, rfl⟩
        dsimp only [g]
        split_ifs with hz
        · have hk := (Finset.mem_image.mp hz).choose_spec.1
          exact (Finset.mem_filter.mp hk).2
        · have hmem := (Set.Finite.mem_toFinset hremFin).mp
            (fillEquiv ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩⟩).property
          exact hmem.1
      · intro hxB
        by_cases hxF : x ∈ F
        · obtain ⟨k, hk⟩ := hrowCov i ⟨hxF, hxB⟩
          have hkK : k ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ k, by dsimp only [π]; rwa [hk]⟩
          have hz_used : col (i, k) ∈ usedCols := Finset.mem_image.mpr ⟨k, hkK, rfl⟩
          refine ⟨col (i, k), ?_⟩
          dsimp only [g]
          rw [dif_pos hz_used]
          have hspec := (Finset.mem_image.mp hz_used).choose_spec
          have hk_eq : (Finset.mem_image.mp hz_used).choose = k := hcol_inj i hspec.2
          rw [hk_eq]
          exact hk
        · have hxrem : x ∈ remFinset := (Set.Finite.mem_toFinset hremFin).mpr ⟨hxB, hxF⟩
          let zsub : freeCols := fillEquiv.symm ⟨x, hxrem⟩
          have hz_not : zsub.val ∉ usedCols := (Finset.mem_sdiff.mp zsub.property).2
          refine ⟨zsub.val, ?_⟩
          dsimp only [g]
          rw [dif_neg hz_not]
          have hsub_eq : (⟨zsub.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ zsub.val, hz_not⟩⟩ : freeCols) = zsub :=
            Subtype.ext rfl
          rw [hsub_eq]
          simp [zsub]
    · intro z hgzF
      dsimp only [g] at hgzF ⊢
      split_ifs at hgzF ⊢ with hz
      · have hspec := (Finset.mem_image.mp hz).choose_spec
        exact ⟨(Finset.mem_image.mp hz).choose, hspec.2, rfl⟩
      · have hmem := (Set.Finite.mem_toFinset hremFin).mp
          (fillEquiv ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩⟩).property
        exact (hmem.2 hgzF).elim
  choose A hArange hAcol using hrow_build
  refine ⟨A, hArange, fun z => ?_⟩
  have hQz_ind : M.Indep (π '' (Q z : Set (Occ n r))) :=
    (Matroid.restrict_indep_iff.mp (hQcols z).2.2.2.indep).1
  refine hQz_ind.subset ?_
  rintro x ⟨hxF, i, rfl⟩
  obtain ⟨k, hcol_eq, hval_eq⟩ := hAcol i z hxF
  have hmem : (i, k) ∈ Q z := by
    rw [← hcol_eq]
    exact hmem_col (i, k)
  exact ⟨(i, k), hmem, hval_eq.symm⟩

end RotaR3H1Bridge

theorem OMA.solution : OMA.R_wp_rota_s_basis_conjecture_R3.H1 := by
  intro M n _ hrank B hB _ F hFsub hFrk
  by_cases hr : (M.eRk F).toNat = 0
  · exact h1_zero_rank hrank B hB F hFsub hr
  · exact h1_pos_rank hrank B hB F hFsub (Nat.pos_of_ne_zero hr) (by omega)
