import OMAReductions.R_wp_gold_partition_conjecture_R1

/-!
# Proof of Kahn-Saks 3/11-8/11 Balance (Gold Partition Conjecture R1.H1)

We prove `OMA.R_wp_gold_partition_conjecture_R1.H1`: for any finite partial order `alpha`
and elements `x y : alpha` with at least two linear extensions satisfying `x < y`, there exist
distinct `u v : alpha` such that both `numExt alpha [(x, y), (u, v)]` and
`numExt alpha [(x, y), (v, u)]` are at most `8/11` of `numExt alpha [(x, y)]`.

The proof proceeds via a self-contained pure Brunn-Minkowski argument:
1. Order extension reduces the conditional count `numExt alpha [(x, y)]` to unconditional
   linear extensions of a finite poset `P` on `Fin n`, with `n = 2` handled directly and
   `n = m + 1 >= 3` reduced via height sorting to an incomparable pair `(x, y)` with
   `0 <= H(y) - H(x) < e(P)`.
2. Swap bijections on linear extensions yield `a_1 = b_1 >= 1` and `a_2 <= a_1 + a_3`,
   `b_2 <= b_1 + b_3` for the gap counts `a_k, b_k`.
3. Brunn-Minkowski for compact subsets of `Fin m -> Real` is established from scratch via
   Hadwiger-Ohmann box slicing and dyadic cube covers.
4. Slicing the order polytope of `P` along `w(y) - w(x) = s` gives slice volumes proportional
   to the Bernstein polynomials `bernV a m s` on `(0, 1)` and `bernV b m (-s)` on `(-1, 0)`,
   so Brunn-Minkowski yields concavity of the `1/m`-th root `W` on `[-1, 1]`.
5. Concavity of `W` implies `a_2 + b_2 <= 2`, `a_2 - 1 <= 1 / S_b`, the single-crossing
   moment bound `M_b <= S_b^2`, and a finite-`m` bathtub lower bound on `M_a`. A three-regime
   analysis (`S_b <= 2`, `2 < S_b <= 3.345`, `3.345 < S_b`) closes `3 * S_a <= 8 * S_b` and
   symmetrically `3 * S_b <= 8 * S_a`.
-/

namespace KSProof

open OMA.S_wp_gold_partition_conjecture Finset MeasureTheory Set
open scoped Pointwise

section Part1OrderReduction

private structure Poset (α : Type*) where
  po : PartialOrder α

private def extendOrder {α : Type*} [PartialOrder α] {x y : α} (hnyx : ¬ y ≤ x) :
    Poset α where
  po :=
    { le := fun a b => a ≤ b ∨ (a ≤ x ∧ y ≤ b)
      lt := fun a b => (a ≤ b ∨ (a ≤ x ∧ y ≤ b)) ∧ ¬ (b ≤ a ∨ (b ≤ x ∧ y ≤ a))
      le_refl := fun a => Or.inl (le_refl a)
      le_trans := fun a b c hab hbc => by
        rcases hab with hab | ⟨hax, hyb⟩
        · rcases hbc with hbc | ⟨hbx, hyc⟩
          · exact Or.inl (le_trans hab hbc)
          · exact Or.inr ⟨le_trans hab hbx, hyc⟩
        · rcases hbc with hbc | ⟨hbx, _⟩
          · exact Or.inr ⟨hax, le_trans hyb hbc⟩
          · exact absurd (le_trans hyb hbx) hnyx
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_antisymm := fun a b hab hba => by
        rcases hab with hab | ⟨hax, hyb⟩
        · rcases hba with hba | ⟨hbx, hya⟩
          · exact le_antisymm hab hba
          · exact absurd (le_trans hya (le_trans hab hbx)) hnyx
        · rcases hba with hba | ⟨hbx, _⟩
          · exact absurd (le_trans hyb (le_trans hba hax)) hnyx
          · exact absurd (le_trans hyb hbx) hnyx }

private lemma extendOrder_lt_iff {α : Type*} [PartialOrder α] {x y : α} (hnyx : ¬ y ≤ x)
    (a b : α) :
    (extendOrder hnyx).po.lt a b ↔ a < b ∨ (a ≤ x ∧ y ≤ b) := by
  change (a ≤ b ∨ (a ≤ x ∧ y ≤ b)) ∧ ¬ (b ≤ a ∨ (b ≤ x ∧ y ≤ a)) ↔ a < b ∨ (a ≤ x ∧ y ≤ b)
  constructor
  · rintro ⟨hab | ⟨hax, hyb⟩, hnot⟩
    · exact Or.inl (lt_of_le_not_ge hab (fun hba => hnot (Or.inl hba)))
    · exact Or.inr ⟨hax, hyb⟩
  · rintro (hab | ⟨hax, hyb⟩)
    · refine ⟨Or.inl hab.le, ?_⟩
      rintro (hba | ⟨hbx, hya⟩)
      · exact not_lt_of_ge hba hab
      · exact hnyx (le_trans hya (le_trans hab.le hbx))
    · refine ⟨Or.inr ⟨hax, hyb⟩, ?_⟩
      rintro (hba | ⟨hbx, _⟩)
      · exact hnyx (le_trans hyb (le_trans hba hax))
      · exact hnyx (le_trans hyb hbx)

private lemma numExt_extendOrder {α : Type*} [Fintype α] [PartialOrder α] {x y : α}
    (hnyx : ¬ y ≤ x) (extra : List (α × α)) :
    numExt α ((x, y) :: extra) = @numExt α _ (extendOrder hnyx).po extra := by
  unfold numExt
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro σ
  constructor
  · rintro ⟨hord, hex⟩
    refine ⟨?_, fun c hc => hex c (List.mem_cons_of_mem _ hc)⟩
    intro a b hab
    change (extendOrder hnyx).po.lt a b at hab
    rw [extendOrder_lt_iff] at hab
    rcases hab with hab | ⟨hax, hyb⟩
    · exact hord a b hab
    · have hxy : σ x < σ y := hex (x, y) List.mem_cons_self
      have h1 : σ a ≤ σ x := by
        rcases eq_or_lt_of_le hax with rfl | hlt
        · exact le_rfl
        · exact (hord a x hlt).le
      have h2 : σ y ≤ σ b := by
        rcases eq_or_lt_of_le hyb with rfl | hlt
        · exact le_rfl
        · exact (hord y b hlt).le
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le hxy h2)
  · rintro ⟨hord, hex⟩
    refine ⟨fun a b hab => hord a b ((extendOrder_lt_iff hnyx a b).mpr (Or.inl hab)), ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact hord x y ((extendOrder_lt_iff hnyx x y).mpr (Or.inr ⟨le_rfl, le_rfl⟩))
    · exact hex c hc'

private lemma not_le_of_pos_numExt_pair {α : Type*} [Fintype α] [PartialOrder α] {x y : α}
    (hpos : 0 < numExt α [(x, y)]) : ¬ y ≤ x := by
  intro hyx
  unfold numExt at hpos
  have hne : Nonempty {σ : α ≃ Fin (Fintype.card α) //
      (∀ a b : α, a < b → σ a < σ b) ∧ ∀ c ∈ [(x, y)], σ c.1 < σ c.2} :=
    (Nat.card_pos_iff.mp hpos).1
  obtain ⟨⟨σ, hord, hex⟩⟩ := hne
  have hxy : σ x < σ y := hex (x, y) (by simp)
  rcases eq_or_lt_of_le hyx with rfl | hlt
  · exact lt_irrefl _ hxy
  · exact lt_asymm hxy (hord y x hlt)

private lemma numExt_transfer_equiv {α : Type*} [Fintype α] [PartialOrder α] {n : ℕ}
    (e : α ≃ Fin n) (extra : List (α × α)) :
    numExt α extra =
      @numExt (Fin n) _ (PartialOrder.lift e.symm e.symm.injective)
        (extra.map (fun p => (e p.1, e p.2))) := by
  unfold numExt
  have hcard : Fintype.card α = Fintype.card (Fin n) := Fintype.card_congr e
  let castFin : Fin (Fintype.card α) ≃ Fin (Fintype.card (Fin n)) := finCongr hcard
  apply Nat.card_congr
  refine
    { toFun := fun ⟨σ, hord, hex⟩ =>
        ⟨e.symm.trans (σ.trans castFin), ?_, ?_⟩
      invFun := fun ⟨τ, hord, hex⟩ =>
        ⟨e.trans (τ.trans castFin.symm), ?_, ?_⟩
      left_inv := by
        rintro ⟨σ, _, _⟩
        ext a
        simp [castFin]
      right_inv := by
        rintro ⟨τ, _, _⟩
        ext b
        simp [castFin] }
  · intro a b hab
    have hlt : e.symm a < e.symm b := hab
    have h := hord _ _ hlt
    change ((castFin (σ (e.symm a))) : ℕ) < ((castFin (σ (e.symm b))) : ℕ)
    simpa [castFin] using h
  · intro c hc
    rcases List.mem_map.mp hc with ⟨⟨u, v⟩, huv, rfl⟩
    have h := hex (u, v) huv
    change ((castFin (σ (e.symm (e u)))) : ℕ) < ((castFin (σ (e.symm (e v)))) : ℕ)
    simpa [castFin] using h
  · intro a b hab
    have hlt : (PartialOrder.lift e.symm e.symm.injective).lt (e a) (e b) := by
      change e.symm (e a) < e.symm (e b)
      simpa using hab
    have h := hord _ _ hlt
    change ((castFin.symm (τ (e a))) : ℕ) < ((castFin.symm (τ (e b))) : ℕ)
    simpa [castFin] using h
  · intro c hc
    have h := hex (e c.1, e c.2) (List.mem_map.mpr ⟨c, hc, rfl⟩)
    change ((castFin.symm (τ (e c.1))) : ℕ) < ((castFin.symm (τ (e c.2))) : ℕ)
    simpa [castFin] using h

end Part1OrderReduction

section Part2Combinatorics

variable {n : ℕ}

private noncomputable def linExtFinset (P : Poset (Fin n)) :
    Finset (Equiv.Perm (Fin n)) :=
  by classical
  exact Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ a b : Fin n, P.po.lt a b → σ a < σ b)

private lemma mem_linExtFinset {P : Poset (Fin n)} {σ : Equiv.Perm (Fin n)} :
    σ ∈ linExtFinset P ↔ ∀ a b : Fin n, P.po.lt a b → σ a < σ b := by
  classical
  simp [linExtFinset]

private lemma card_linExtFinset_eq_numExt (P : Poset (Fin n)) :
    (linExtFinset P).card = @numExt (Fin n) _ P.po [] := by
  classical
  unfold numExt
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine
    { toFun := fun ⟨σ, hσ⟩ =>
        ⟨σ.trans (finCongr hcard.symm),
          fun a b hab => by
            have h := (mem_linExtFinset.mp hσ) a b hab
            change ((finCongr hcard.symm (σ a)) : ℕ) < ((finCongr hcard.symm (σ b)) : ℕ)
            simpa using h,
          by simp⟩
      invFun := fun ⟨τ, hord, _⟩ =>
        ⟨τ.trans (finCongr hcard),
          mem_linExtFinset.mpr (fun a b hab => by
            have h := hord a b hab
            change ((finCongr hcard (τ a)) : ℕ) < ((finCongr hcard (τ b)) : ℕ)
            simpa using h)⟩
      left_inv := by rintro ⟨σ, _⟩; ext x; simp
      right_inv := by rintro ⟨τ, _, _⟩; ext x; simp }

private lemma card_linExtFinset_lt_eq_numExt (P : Poset (Fin n)) (x y : Fin n) :
    ((linExtFinset P).filter (fun σ => σ x < σ y)).card = @numExt (Fin n) _ P.po [(x, y)] := by
  classical
  unfold numExt
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine
    { toFun := fun ⟨σ, hσ⟩ =>
        ⟨σ.trans (finCongr hcard.symm),
          fun a b hab => by
            have h := (mem_linExtFinset.mp (Finset.mem_filter.mp hσ).1) a b hab
            change ((finCongr hcard.symm (σ a)) : ℕ) < ((finCongr hcard.symm (σ b)) : ℕ)
            simpa using h,
          by
            intro c hc
            simp only [List.mem_singleton] at hc
            subst hc
            have h := (Finset.mem_filter.mp hσ).2
            change ((finCongr hcard.symm (σ x)) : ℕ) < ((finCongr hcard.symm (σ y)) : ℕ)
            simpa using h⟩
      invFun := fun ⟨τ, hord, hex⟩ =>
        ⟨τ.trans (finCongr hcard),
          Finset.mem_filter.mpr
            ⟨mem_linExtFinset.mpr (fun a b hab => by
              have h := hord a b hab
              change ((finCongr hcard (τ a)) : ℕ) < ((finCongr hcard (τ b)) : ℕ)
              simpa using h),
             by
              have h := hex (x, y) (by simp)
              change ((finCongr hcard (τ x)) : ℕ) < ((finCongr hcard (τ y)) : ℕ)
              simpa using h⟩⟩
      left_inv := by rintro ⟨σ, _⟩; ext z; simp
      right_inv := by rintro ⟨τ, _, _⟩; ext z; simp }

private noncomputable def diffSet (P : Poset (Fin n)) (x y : Fin n) (k : ℕ) :
    Finset (Equiv.Perm (Fin n)) :=
  by classical
  exact (linExtFinset P).filter (fun σ => (σ y : ℕ) = (σ x : ℕ) + k)

private noncomputable def countDiff (P : Poset (Fin n)) (x y : Fin n) (k : ℕ) : ℕ :=
  (diffSet P x y k).card

private lemma countDiff_eq_zero_of_gt (P : Poset (Fin n)) (x y : Fin n) {k : ℕ}
    (hk : n - 1 < k) : countDiff P x y k = 0 := by
  classical
  unfold countDiff
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro σ hσ
  simp only [diffSet, Finset.mem_filter] at hσ
  have hy := (σ y).isLt
  omega

private lemma card_lt_eq_sum_countDiff (P : Poset (Fin n)) (x y : Fin n) :
    ((linExtFinset P).filter (fun σ => σ x < σ y)).card =
      ∑ j ∈ Finset.range (n - 1), countDiff P x y (j + 1) := by
  classical
  have hbi : ((linExtFinset P).filter (fun σ => σ x < σ y)) =
      (Finset.range (n - 1)).biUnion (fun j => diffSet P x y (j + 1)) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, diffSet]
    constructor
    · rintro ⟨hσ, hlt⟩
      have hlt' : (σ x : ℕ) < (σ y : ℕ) := hlt
      have hy : (σ y : ℕ) < n := (σ y).isLt
      exact ⟨(σ y : ℕ) - (σ x : ℕ) - 1, by omega, hσ, by omega⟩
    · rintro ⟨j, _, hσ, heq⟩
      exact ⟨hσ, show (σ x : ℕ) < (σ y : ℕ) by omega⟩
  rw [hbi, Finset.card_biUnion]
  · rfl
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro σ hσi hσj
    simp only [diffSet, Finset.mem_filter] at hσi hσj
    exact hij (by omega)

private noncomputable def totalHeight (P : Poset (Fin n)) (v : Fin n) : ℕ :=
  ∑ σ ∈ linExtFinset P, (σ v : ℕ)

private lemma sum_diff_moments (P : Poset (Fin n)) (x y : Fin n) :
    totalHeight P y + ∑ j ∈ Finset.range (n - 1), (j + 1) * countDiff P y x (j + 1) =
      totalHeight P x + ∑ j ∈ Finset.range (n - 1), (j + 1) * countDiff P x y (j + 1) := by
  classical
  have hpart (a b : Fin n) :
      ∑ j ∈ Finset.range (n - 1), (j + 1) * countDiff P a b (j + 1) =
        ∑ σ ∈ (linExtFinset P).filter (fun σ => σ a < σ b), ((σ b : ℕ) - (σ a : ℕ)) := by
    have hbi : ((linExtFinset P).filter (fun σ => σ a < σ b)) =
        (Finset.range (n - 1)).biUnion (fun j => diffSet P a b (j + 1)) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, diffSet]
      constructor
      · rintro ⟨hσ, hlt⟩
        have hlt' : (σ a : ℕ) < (σ b : ℕ) := hlt
        have hb' : (σ b : ℕ) < n := (σ b).isLt
        exact ⟨(σ b : ℕ) - (σ a : ℕ) - 1, by omega, hσ, by omega⟩
      · rintro ⟨j, _, hσ, heq⟩
        exact ⟨hσ, show (σ a : ℕ) < (σ b : ℕ) by omega⟩
    rw [hbi, Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro j _
      have hconst : ∑ σ ∈ diffSet P a b (j + 1), ((σ b : ℕ) - (σ a : ℕ)) =
          ∑ _σ ∈ diffSet P a b (j + 1), (j + 1) := by
        apply Finset.sum_congr rfl
        intro σ hσ
        simp only [diffSet, Finset.mem_filter] at hσ
        omega
      rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm, countDiff]
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro σ hσi hσj
      simp only [diffSet, Finset.mem_filter] at hσi hσj
      exact hij (by omega)
  rw [hpart y x, hpart x y]
  have h1 : ∀ σ ∈ linExtFinset P,
      (σ y : ℕ) + (if σ y < σ x then (σ x : ℕ) - (σ y : ℕ) else 0) =
      (σ x : ℕ) + (if σ x < σ y then (σ y : ℕ) - (σ x : ℕ) else 0) := by
    intro σ _
    by_cases hlt : σ x < σ y
    · have hnot : ¬ σ y < σ x := lt_asymm hlt
      have hlt' : (σ x : ℕ) < (σ y : ℕ) := hlt
      simp only [hlt, hnot, ↓reduceIte]
      omega
    · by_cases hgt : σ y < σ x
      · have hgt' : (σ y : ℕ) < (σ x : ℕ) := hgt
        simp only [hlt, hgt, ↓reduceIte]
        omega
      · have heq : σ x = σ y := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        simp [heq]
  have hsum := Finset.sum_congr rfl h1
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter] at hsum
  exact hsum

private lemma exists_balanced_height_pair (P : Poset (Fin n))
    (h2 : 2 ≤ (linExtFinset P).card) :
    ∃ x y : Fin n, x ≠ y ∧ ¬ P.po.le x y ∧ ¬ P.po.le y x ∧
      totalHeight P x ≤ totalHeight P y ∧
      totalHeight P y < totalHeight P x + (linExtFinset P).card := by
  classical
  have hn_pos : 0 < n := by
    by_contra h0
    have h0' : n = 0 := by omega
    subst h0'
    have h1 : (linExtFinset P).card ≤ 1 := by
      have : Fintype.card (Equiv.Perm (Fin 0)) = 1 := by simp
      exact (Finset.card_le_univ _).trans (by simp)
    omega
  let π : Equiv.Perm (Fin n) := Tuple.sort (fun v : Fin n => totalHeight P v)
  have hmono : Monotone (fun i : Fin n => totalHeight P (π i)) :=
    Tuple.monotone_sort (fun v : Fin n => totalHeight P v)
  by_contra hno
  push Not at hno
  have hstep : ∀ (i : ℕ) (hi : i + 1 < n),
      totalHeight P (π ⟨i, by omega⟩) + (linExtFinset P).card ≤
        totalHeight P (π ⟨i + 1, hi⟩) := by
    intro i hi
    let x := π ⟨i, by omega⟩
    let y := π ⟨i + 1, hi⟩
    have hxy_ne : x ≠ y := by
      intro heq
      have := π.injective heq
      simp [Fin.ext_iff] at this
    have hle : totalHeight P x ≤ totalHeight P y :=
      hmono (show (⟨i, by omega⟩ : Fin n) ≤ ⟨i + 1, hi⟩ by simp [Fin.le_def])
    by_cases hcmp : P.po.le x y
    · have hlt : P.po.lt x y := by
        rw [P.po.lt_iff_le_not_ge]
        exact ⟨hcmp, fun hyx => hxy_ne (P.po.le_antisymm x y hcmp hyx)⟩
      have : ∀ σ ∈ linExtFinset P, (σ x : ℕ) + 1 ≤ (σ y : ℕ) := by
        intro σ hσ
        have := (mem_linExtFinset.mp hσ) x y hlt
        change (σ x : ℕ) < (σ y : ℕ) at this
        omega
      have hsum := Finset.sum_le_sum this
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum
      exact hsum
    · by_cases hcmp' : P.po.le y x
      · have hlt : P.po.lt y x := by
          rw [P.po.lt_iff_le_not_ge]
          exact ⟨hcmp', fun hxy => hxy_ne.symm (P.po.le_antisymm y x hcmp' hxy)⟩
        have : ∀ σ ∈ linExtFinset P, (σ y : ℕ) + 1 ≤ (σ x : ℕ) := by
          intro σ hσ
          have := (mem_linExtFinset.mp hσ) y x hlt
          change (σ y : ℕ) < (σ x : ℕ) at this
          omega
        have hsum := Finset.sum_le_sum this
        simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum
        change totalHeight P y + (linExtFinset P).card ≤ totalHeight P x at hsum
        omega
      · exact hno x y hxy_ne hcmp hcmp' hle
  have hlower : ∀ (i : ℕ) (hi : i < n),
      i * (linExtFinset P).card ≤ totalHeight P (π ⟨i, hi⟩) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2' := hstep k hk
      have : (k + 1) * (linExtFinset P).card =
          k * (linExtFinset P).card + (linExtFinset P).card := by ring
      omega
  have hlast_le : totalHeight P (π ⟨n - 1, by omega⟩) ≤ (n - 1) * (linExtFinset P).card := by
    have : ∀ σ ∈ linExtFinset P, (σ (π ⟨n - 1, by omega⟩) : ℕ) ≤ n - 1 := by
      intro σ _
      have := (σ (π ⟨n - 1, by omega⟩)).isLt
      omega
    calc totalHeight P (π ⟨n - 1, by omega⟩)
        ≤ ∑ _σ ∈ linExtFinset P, (n - 1) := Finset.sum_le_sum this
      _ = (n - 1) * (linExtFinset P).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hupper : ∀ (i : ℕ) (hi : i < n),
      totalHeight P (π ⟨i, hi⟩) + (n - 1 - i) * (linExtFinset P).card ≤
        totalHeight P (π ⟨n - 1, by omega⟩) := by
    intro i hi
    have hdiff : ∀ d : ℕ, ∀ (hd : i + d < n),
        totalHeight P (π ⟨i, hi⟩) + d * (linExtFinset P).card ≤
          totalHeight P (π ⟨i + d, hd⟩) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2' := hstep (i + k) (by omega)
        have hidx : (⟨i + k + 1, by omega⟩ : Fin n) = ⟨i + (k + 1), hk⟩ := by
          ext; simp; omega
        rw [hidx] at h2'
        have : (k + 1) * (linExtFinset P).card =
            k * (linExtFinset P).card + (linExtFinset P).card := by ring
        omega
    have := hdiff (n - 1 - i) (by omega)
    have hidx : (⟨i + (n - 1 - i), by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
      ext; simp; omega
    simpa [hidx] using this
  have hexact : ∀ (i : ℕ) (hi : i < n),
      totalHeight P (π ⟨i, hi⟩) = i * (linExtFinset P).card := by
    intro i hi
    have hlo := hlower i hi
    have hup := hupper i hi
    have hmul : i * (linExtFinset P).card + (n - 1 - i) * (linExtFinset P).card =
        (n - 1) * (linExtFinset P).card := by
      rw [← add_mul]; congr 1; omega
    omega
  have hall_eq : ∀ (i : ℕ) (hi : i < n) (σ : Equiv.Perm (Fin n)),
      σ ∈ linExtFinset P → (σ (π ⟨i, hi⟩) : ℕ) = i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi σ hσ
      have hge_all : ∀ τ ∈ linExtFinset P, i ≤ (τ (π ⟨i, hi⟩) : ℕ) := by
        intro τ hτ
        by_contra hlt
        push Not at hlt
        let j : ℕ := (τ (π ⟨i, hi⟩) : ℕ)
        have hj : j < i := hlt
        have hτj := ih j hj (by omega) τ hτ
        have heq_val : τ (π ⟨j, by omega⟩) = τ (π ⟨i, hi⟩) := by
          ext; exact hτj
        have heq_idx := π.injective (τ.injective heq_val)
        simp [Fin.ext_iff] at heq_idx
        omega
      have hsum_eq : ∑ τ ∈ linExtFinset P, (τ (π ⟨i, hi⟩) : ℕ) =
          ∑ _τ ∈ linExtFinset P, i := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
        exact hexact i hi
      by_contra hne
      have hgt : i < (σ (π ⟨i, hi⟩) : ℕ) := lt_of_le_of_ne (hge_all σ hσ) (Ne.symm hne)
      have hstrict : ∑ _τ ∈ linExtFinset P, i <
          ∑ τ ∈ linExtFinset P, (τ (π ⟨i, hi⟩) : ℕ) :=
        Finset.sum_lt_sum hge_all ⟨σ, hσ, hgt⟩
      omega
  have hcard_le_one : (linExtFinset P).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro σ₁ hσ₁ σ₂ hσ₂
    ext v
    have h1 := hall_eq (π.symm v).val (π.symm v).isLt σ₁ hσ₁
    have h2 := hall_eq (π.symm v).val (π.symm v).isLt σ₂ hσ₂
    have hv : π ⟨(π.symm v).val, (π.symm v).isLt⟩ = v := by simp
    rw [hv] at h1 h2
    exact h1.trans h2.symm
  omega

private lemma swap_adj_mem_linExt {P : Poset (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ linExtFinset P) {u v : Fin n} (hadj : (σ v : ℕ) = (σ u : ℕ) + 1)
    (hnuv : ¬ P.po.lt u v) :
    σ.trans (Equiv.swap (σ u) (σ v)) ∈ linExtFinset P := by
  rw [mem_linExtFinset] at hσ ⊢
  intro a b hab
  have habσ : (σ a : ℕ) < (σ b : ℕ) := hσ a b hab
  change ((Equiv.swap (σ u) (σ v) (σ a)) : ℕ) < ((Equiv.swap (σ u) (σ v) (σ b)) : ℕ)
  by_cases hau : σ a = σ u
  · have ha_eq : a = u := σ.injective hau
    rw [hau, Equiv.swap_apply_left]
    by_cases hbv : σ b = σ v
    · have hb_eq : b = v := σ.injective hbv
      exact absurd (ha_eq ▸ hb_eq ▸ hab) hnuv
    · have hbu : σ b ≠ σ u := fun h => by rw [hau, h] at habσ; exact lt_irrefl _ habσ
      rw [Equiv.swap_apply_of_ne_of_ne hbu hbv]
      have hbv' : (σ b : ℕ) ≠ (σ v : ℕ) := fun h => hbv (Fin.ext h)
      rw [hau] at habσ
      omega
  · by_cases hav : σ a = σ v
    · rw [hav, Equiv.swap_apply_right]
      have hbu : σ b ≠ σ u := fun h => by rw [hav, h] at habσ; omega
      have hbv : σ b ≠ σ v := fun h => by rw [hav, h] at habσ; exact lt_irrefl _ habσ
      rw [Equiv.swap_apply_of_ne_of_ne hbu hbv]
      rw [hav] at habσ
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne hau hav]
      by_cases hbu : σ b = σ u
      · rw [hbu, Equiv.swap_apply_left]
        rw [hbu] at habσ
        omega
      · by_cases hbv : σ b = σ v
        · rw [hbv, Equiv.swap_apply_right]
          have hau' : (σ a : ℕ) ≠ (σ u : ℕ) := fun h => hau (Fin.ext h)
          rw [hbv] at habσ
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne hbu hbv]
          exact habσ

private lemma countDiff_one_symm (P : Poset (Fin n)) {x y : Fin n}
    (hnxy : ¬ P.po.le x y) (hnyx : ¬ P.po.le y x) :
    countDiff P x y 1 = countDiff P y x 1 := by
  classical
  unfold countDiff
  apply Finset.card_bij (fun σ _ => σ.trans (Equiv.swap (σ x) (σ y)))
  · intro σ hσ
    simp only [diffSet, Finset.mem_filter] at hσ ⊢
    refine ⟨swap_adj_mem_linExt hσ.1 hσ.2 (fun h => hnxy ((P.po.lt_iff_le_not_ge x y).mp h).1), ?_⟩
    simp [hσ.2]
  · intro σ₁ _ σ₂ _ heq
    have h1 : σ₁ x = σ₂ x := by
      have := Equiv.congr_fun heq y
      simp only [Equiv.trans_apply, Equiv.swap_apply_right] at this
      exact this
    have h2 : σ₁ y = σ₂ y := by
      have := Equiv.congr_fun heq x
      simp only [Equiv.trans_apply, Equiv.swap_apply_left] at this
      exact this
    ext z
    have hz := Equiv.congr_fun heq z
    simp only [Equiv.trans_apply] at hz
    have hswap : Equiv.swap (σ₁ x) (σ₁ y) = Equiv.swap (σ₂ x) (σ₂ y) := by
      rw [h1, h2]
    rw [hswap] at hz
    exact congrArg Fin.val ((Equiv.swap (σ₂ x) (σ₂ y)).injective hz)
  · intro τ hτ
    simp only [diffSet, Finset.mem_filter] at hτ
    refine ⟨τ.trans (Equiv.swap (τ y) (τ x)), ?_, ?_⟩
    · simp only [diffSet, Finset.mem_filter]
      refine ⟨swap_adj_mem_linExt hτ.1 hτ.2 (fun h => hnyx ((P.po.lt_iff_le_not_ge y x).mp h).1), ?_⟩
      simp [hτ.2]
    · ext z
      simp only [Equiv.trans_apply, Equiv.swap_apply_right, Equiv.swap_apply_left,
        Equiv.swap_apply_self]

private lemma exists_minimal_poset {α : Type*} [PartialOrder α] (S : Finset α) (hne : S.Nonempty) :
    ∃ m ∈ S, ∀ ⦃b⦄, b ∈ S → b ≤ m → m ≤ b :=
  S.exists_minimal hne

private lemma exists_order_embedding_finset {α : Type*} (P : Poset α) (S : Finset α) :
    ∃ e : {a // a ∈ S} ≃ Fin S.card, ∀ a b : {a // a ∈ S}, P.po.lt a.val b.val → e a < e b := by
  classical
  induction hcard : S.card generalizing S with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    have : IsEmpty {a // a ∈ (∅ : Finset α)} := ⟨fun a => Finset.notMem_empty a.1 a.2⟩
    exact ⟨Equiv.equivOfIsEmpty _ _, fun a => absurd a.2 (Finset.notMem_empty a.1)⟩
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m, hmS, hmin⟩ := @exists_minimal_poset α P.po S hne
    let S' := S.erase m
    have hcard' : S'.card = k := by
      rw [Finset.card_erase_of_mem hmS]; omega
    obtain ⟨e', he'⟩ := ih S' hcard'
    let toF : {a // a ∈ S} → Fin (k + 1) := fun a =>
      if h : a.val = m then ⟨0, by omega⟩
      else (e' ⟨a.val, Finset.mem_erase.mpr ⟨h, a.2⟩⟩).succ
    let invF : Fin (k + 1) → {a // a ∈ S} := fun i =>
      if h : i.val = 0 then ⟨m, hmS⟩
      else
        let p := e'.symm ⟨i.val - 1, by omega⟩
        ⟨p.val, Finset.mem_of_mem_erase p.2⟩
    refine ⟨⟨toF, invF, ?_, ?_⟩, ?_⟩
    · intro a
      dsimp [toF, invF]
      by_cases h : a.val = m
      · simp [h, Subtype.ext_iff]
      · simp only [h, ↓reduceDIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          add_tsub_cancel_right, Fin.eta, Equiv.symm_apply_apply]
    · intro i
      dsimp [toF, invF]
      by_cases h : i.val = 0
      · simp [h, Fin.ext_iff]
      · simp only [h, ↓reduceDIte]
        have hne_m : (e'.symm ⟨i.val - 1, by omega⟩).val ≠ m :=
          (Finset.mem_erase.mp (e'.symm ⟨i.val - 1, by omega⟩).2).1
        simp only [hne_m, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
        ext; simp; omega
    · intro a b hab
      change toF a < toF b
      dsimp only [toF]
      by_cases ha : a.val = m
      · have hb : b.val ≠ m := by
          intro hb; rw [ha, hb] at hab; exact @lt_irrefl _ P.po.toPreorder m hab
        rw [dif_pos ha, dif_neg hb]
        exact Fin.succ_pos _
      · have hb : b.val ≠ m := by
          intro hb
          have hab' : P.po.lt a.val m := hb ▸ hab
          have hle : P.po.le a.val m := ((P.po.lt_iff_le_not_ge a.val m).mp hab').1
          have hge : P.po.le m a.val := hmin a.2 hle
          exact ((P.po.lt_iff_le_not_ge a.val m).mp hab').2 hge
        rw [dif_neg ha, dif_neg hb]
        exact Fin.succ_lt_succ_iff.mpr (he' _ _ hab)

private lemma one_le_countDiff_one (P : Poset (Fin n)) {x y : Fin n}
    (hnxy : ¬ P.po.le x y) (hnyx : ¬ P.po.le y x) :
    1 ≤ countDiff P x y 1 := by
  classical
  have hxy : x ≠ y := fun h => hnxy (h ▸ P.po.le_refl x)
  let I : Finset (Fin n) := Finset.univ.filter (fun z => P.po.lt z x ∨ P.po.lt z y)
  let J : Finset (Fin n) := Finset.univ.filter (fun z => z ∉ I ∧ z ≠ x ∧ z ≠ y)
  have hxI : x ∉ I := by
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
    exact ⟨@lt_irrefl _ P.po.toPreorder x, fun h => hnxy ((P.po.lt_iff_le_not_ge x y).mp h).1⟩
  have hyI : y ∉ I := by
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
    exact ⟨fun h => hnyx ((P.po.lt_iff_le_not_ge y x).mp h).1, @lt_irrefl _ P.po.toPreorder y⟩
  clear hnxy hnyx
  have hpart : I.card + 2 + J.card = n := by
    have hdisj1 : Disjoint I {x, y} := by
      rw [Finset.disjoint_right]
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hdisj2 : Disjoint (I ∪ {x, y}) J := by
      rw [Finset.disjoint_right]
      intro z hz
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      simp [hz.1, hz.2.1, hz.2.2]
    have hunion : (I ∪ {x, y}) ∪ J = Finset.univ := by
      ext z
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ,
        iff_true, J, Finset.mem_filter, true_and]
      tauto
    have h1 := Finset.card_union_of_disjoint hdisj2
    rw [hunion, Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hdisj1, Finset.card_pair hxy] at h1
    exact h1.symm
  obtain ⟨eI, heI⟩ := exists_order_embedding_finset P I
  obtain ⟨eJ, heJ⟩ := exists_order_embedding_finset P J
  let f : Fin n → Fin n := fun z =>
    if hI : z ∈ I then ⟨(eI ⟨z, hI⟩).val, by have := (eI ⟨z, hI⟩).isLt; omega⟩
    else if hx : z = x then ⟨I.card, by omega⟩
    else if hy : z = y then ⟨I.card + 1, by omega⟩
    else
      have hJ : z ∈ J := by simp [J, hI, hx, hy]
      ⟨I.card + 2 + (eJ ⟨z, hJ⟩).val, by have := (eJ ⟨z, hJ⟩).isLt; omega⟩
  have hord : ∀ a b : Fin n, P.po.lt a b → f a < f b := by
    intro a b hab
    change (f a : ℕ) < (f b : ℕ)
    dsimp only [f]
    by_cases haI : a ∈ I
    · by_cases hbI : b ∈ I
      · simp only [haI, hbI, ↓reduceDIte]
        exact heI ⟨a, haI⟩ ⟨b, hbI⟩ hab
      · have haLt : (eI ⟨a, haI⟩).val < I.card := (eI ⟨a, haI⟩).isLt
        simp only [haI, hbI, ↓reduceDIte]
        split_ifs <;> dsimp <;> omega
    · have hbI : b ∉ I := by
        intro hbI
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hbI haI
        rcases hbI with hbx | hby
        · exact haI (Or.inl (@lt_trans _ P.po.toPreorder _ _ _ hab hbx))
        · exact haI (Or.inr (@lt_trans _ P.po.toPreorder _ _ _ hab hby))
      have hbx : b ≠ x := by
        intro hbx
        rw [hbx] at hab
        exact haI (by simp [I, hab])
      have hby : b ≠ y := by
        intro hby
        rw [hby] at hab
        exact haI (by simp [I, hab])
      simp only [haI, hbI, hbx, hby, ↓reduceDIte]
      by_cases hax : a = x
      · simp only [hax, ↓reduceDIte, Fin.val_mk]; omega
      · by_cases hay : a = y
        · simp only [hay, hxy.symm, ↓reduceDIte, Fin.val_mk]; omega
        · simp only [hax, hay, ↓reduceDIte, Fin.val_mk]
          have haJ : a ∈ J := by simp [J, haI, hax, hay]
          have hbJ : b ∈ J := by simp [J, hbI, hbx, hby]
          have hlt := heJ ⟨a, haJ⟩ ⟨b, hbJ⟩ hab
          change (eJ ⟨a, haJ⟩ : ℕ) < (eJ ⟨b, hbJ⟩ : ℕ) at hlt
          omega
  have hinj : Function.Injective f := by
    intro a b hab
    have hval : (f a : ℕ) = (f b : ℕ) := congrArg Fin.val hab
    dsimp only [f] at hval
    by_cases haI : a ∈ I <;> by_cases hbI : b ∈ I
    · simp only [haI, hbI, ↓reduceDIte] at hval
      have := eI.injective (Fin.ext hval)
      exact congrArg Subtype.val this
    · have := (eI ⟨a, haI⟩).isLt
      simp only [haI, hbI, ↓reduceDIte] at hval
      split_ifs at hval <;> dsimp at hval <;> omega
    · have := (eI ⟨b, hbI⟩).isLt
      simp only [haI, hbI, ↓reduceDIte] at hval
      split_ifs at hval <;> dsimp at hval <;> omega
    · simp only [haI, hbI, ↓reduceDIte] at hval
      by_cases hax : a = x <;> by_cases hbx : b = x
      · exact hax.trans hbx.symm
      · simp only [hax, hbx, ↓reduceDIte] at hval
        split_ifs at hval <;> dsimp at hval <;> omega
      · simp only [hax, hbx, ↓reduceDIte] at hval
        split_ifs at hval <;> dsimp at hval <;> omega
      · simp only [hax, hbx, ↓reduceDIte] at hval
        by_cases hay : a = y <;> by_cases hby : b = y
        · exact hay.trans hby.symm
        · simp only [hay, hby, ↓reduceDIte, Fin.val_mk] at hval; omega
        · simp only [hay, hby, ↓reduceDIte, Fin.val_mk] at hval; omega
        · simp only [hay, hby, ↓reduceDIte, Fin.val_mk] at hval
          have haJ : a ∈ J := by simp [J, haI, hax, hay]
          have hbJ : b ∈ J := by simp [J, hbI, hbx, hby]
          have heq' : (eJ ⟨a, haJ⟩ : ℕ) = (eJ ⟨b, hbJ⟩ : ℕ) := by omega
          exact congrArg Subtype.val (eJ.injective (Fin.ext heq'))
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  have hσ_mem : σ ∈ diffSet P x y 1 := by
    simp only [diffSet, Finset.mem_filter, mem_linExtFinset]
    refine ⟨hord, ?_⟩
    change (f y : ℕ) = (f x : ℕ) + 1
    simp [f, hxI, hyI, hxy.symm]
  exact Finset.card_pos.mpr ⟨σ, hσ_mem⟩

private lemma countDiff_two_le_one_add_three (P : Poset (Fin n)) {x y : Fin n}
    (hnxy : ¬ P.po.le x y) :
    countDiff P x y 2 ≤ countDiff P x y 1 + countDiff P x y 3 := by
  classical
  let A1 := diffSet P x y 1
  let A2 := diffSet P x y 2
  let A3 := diffSet P x y 3
  let L : Finset (Equiv.Perm (Fin n)) := A1.filter (fun σ =>
    ∃ h : 0 < (σ x : ℕ), ¬ P.po.lt (σ.symm ⟨(σ x : ℕ) - 1, by have := (σ x).isLt; omega⟩) x)
  let R : Finset (Equiv.Perm (Fin n)) := A1.filter (fun σ =>
    ∃ h : (σ y : ℕ) + 1 < n, ¬ P.po.lt y (σ.symm ⟨(σ y : ℕ) + 1, h⟩))
  have hA2_le : A2.card ≤ L.card + R.card := by
    let phi : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n) := fun τ =>
      if h : (τ x : ℕ) + 1 < n then
        let z := τ.symm ⟨(τ x : ℕ) + 1, h⟩
        if ¬ P.po.lt x z then Sum.inl (τ.trans (Equiv.swap (τ x) (τ z)))
        else Sum.inr (τ.trans (Equiv.swap (τ z) (τ y)))
      else Sum.inl τ
    have hmap : ∀ τ ∈ A2, phi τ ∈ (L.disjSum R) := by
      intro τ hτ
      simp only [A2, diffSet, Finset.mem_filter] at hτ
      have hx1 : (τ x : ℕ) + 1 < n := by have := (τ y).isLt; omega
      set z := τ.symm ⟨(τ x : ℕ) + 1, hx1⟩
      have hτz : (τ z : ℕ) = (τ x : ℕ) + 1 := by simp [z]
      dsimp only [phi]
      simp only [hx1, ↓reduceDIte]
      by_cases hxz : ¬ P.po.lt x z
      · rw [if_pos hxz]
        simp only [Finset.inl_mem_disjSum, L, A1, diffSet, Finset.mem_filter]
        set σ := τ.trans (Equiv.swap (τ x) (τ z))
        have hσ_ext : σ ∈ linExtFinset P := swap_adj_mem_linExt hτ.1 hτz hxz
        have hτy_ne_x : τ y ≠ τ x := fun h => by have := congrArg Fin.val h; omega
        have hτy_ne_z : τ y ≠ τ z := fun h => by have := congrArg Fin.val h; omega
        have hσx : (σ x : ℕ) = (τ x : ℕ) + 1 := by simp [σ, hτz]
        have hσy : (σ y : ℕ) = (τ y : ℕ) := by
          simp [σ, Equiv.swap_apply_of_ne_of_ne hτy_ne_x hτy_ne_z]
        have hσz : (σ z : ℕ) = (τ x : ℕ) := by simp [σ]
        refine ⟨⟨hσ_ext, by omega⟩, ⟨by omega, ?_⟩⟩
        have hsymm : σ.symm ⟨(σ x : ℕ) - 1, by have := (σ x).isLt; omega⟩ = z := by
          apply σ.injective
          simp only [Equiv.apply_symm_apply]
          ext; simp [hσx, hσz]
        rw [hsymm]
        intro hzx
        have hlt := (mem_linExtFinset.mp hτ.1) z x hzx
        change (τ z : ℕ) < (τ x : ℕ) at hlt
        omega
      · rw [if_neg hxz]
        have hxz' : P.po.lt x z := not_not.mp hxz
        have hzy : ¬ P.po.lt z y := fun hzy =>
          hnxy ((P.po.lt_iff_le_not_ge x y).mp (@lt_trans _ P.po.toPreorder _ _ _ hxz' hzy)).1
        simp only [Finset.inr_mem_disjSum, R, A1, diffSet, Finset.mem_filter]
        set σ := τ.trans (Equiv.swap (τ z) (τ y))
        have hσ_ext : σ ∈ linExtFinset P := swap_adj_mem_linExt hτ.1 (by omega) hzy
        have hτx_ne_z : τ x ≠ τ z := fun h => by have := congrArg Fin.val h; omega
        have hτx_ne_y : τ x ≠ τ y := fun h => by have := congrArg Fin.val h; omega
        have hσx : (σ x : ℕ) = (τ x : ℕ) := by
          simp [σ, Equiv.swap_apply_of_ne_of_ne hτx_ne_z hτx_ne_y]
        have hσy : (σ y : ℕ) = (τ x : ℕ) + 1 := by simp [σ, hτz]
        have hσz : (σ z : ℕ) = (τ y : ℕ) := by simp [σ]
        refine ⟨⟨hσ_ext, by omega⟩, ⟨by have := (τ y).isLt; omega, ?_⟩⟩
        have hsymm : σ.symm ⟨(σ y : ℕ) + 1, by have := (τ y).isLt; omega⟩ = z := by
          apply σ.injective
          simp only [Equiv.apply_symm_apply]
          ext; simp [hσy, hσz, hτ.2]
        rw [hsymm]
        intro hyz
        have hlt := (mem_linExtFinset.mp hτ.1) y z hyz
        change (τ y : ℕ) < (τ z : ℕ) at hlt
        omega
    have hinj : Set.InjOn phi (A2 : Set (Equiv.Perm (Fin n))) := by
      intro τ₁ hτ₁ τ₂ hτ₂ heq
      simp only [Finset.mem_coe, A2, diffSet, Finset.mem_filter] at hτ₁ hτ₂
      have hx1 : (τ₁ x : ℕ) + 1 < n := by have := (τ₁ y).isLt; omega
      have hx2 : (τ₂ x : ℕ) + 1 < n := by have := (τ₂ y).isLt; omega
      set z₁ := τ₁.symm ⟨(τ₁ x : ℕ) + 1, hx1⟩
      set z₂ := τ₂.symm ⟨(τ₂ x : ℕ) + 1, hx2⟩
      have hτz1 : (τ₁ z₁ : ℕ) = (τ₁ x : ℕ) + 1 := by simp [z₁]
      have hτz2 : (τ₂ z₂ : ℕ) = (τ₂ x : ℕ) + 1 := by simp [z₂]
      have hphi1 : phi τ₁ = if ¬ P.po.lt x z₁ then Sum.inl (τ₁.trans (Equiv.swap (τ₁ x) (τ₁ z₁)))
          else Sum.inr (τ₁.trans (Equiv.swap (τ₁ z₁) (τ₁ y))) := by
        simp only [phi, hx1, ↓reduceDIte, z₁]
      have hphi2 : phi τ₂ = if ¬ P.po.lt x z₂ then Sum.inl (τ₂.trans (Equiv.swap (τ₂ x) (τ₂ z₂)))
          else Sum.inr (τ₂.trans (Equiv.swap (τ₂ z₂) (τ₂ y))) := by
        simp only [phi, hx2, ↓reduceDIte, z₂]
      rw [hphi1, hphi2] at heq
      by_cases h1 : ¬ P.po.lt x z₁ <;> by_cases h2 : ¬ P.po.lt x z₂
      · rw [if_pos h1, if_pos h2] at heq
        have hσ := Sum.inl.inj heq
        have hx_eq : (τ₁ x : ℕ) = (τ₂ x : ℕ) := by
          have := congrArg Fin.val (Equiv.congr_fun hσ x)
          simp only [Equiv.trans_apply, Equiv.swap_apply_left] at this
          omega
        have hswap_eq : Equiv.swap (τ₁ x) (τ₁ z₁) = Equiv.swap (τ₂ x) (τ₂ z₂) := by
          congr 1 <;> ext <;> omega
        ext w
        have hw := Equiv.congr_fun hσ w
        simp only [Equiv.trans_apply, hswap_eq] at hw
        exact congrArg Fin.val ((Equiv.swap (τ₂ x) (τ₂ z₂)).injective hw)
      · rw [if_pos h1, if_neg h2] at heq
        exact absurd heq (by simp)
      · rw [if_neg h1, if_pos h2] at heq
        exact absurd heq (by simp)
      · rw [if_neg h1, if_neg h2] at heq
        have hσ := Sum.inr.inj heq
        have hy_eq : (τ₁ y : ℕ) = (τ₂ y : ℕ) := by
          have := congrArg Fin.val (Equiv.congr_fun hσ y)
          simp only [Equiv.trans_apply, Equiv.swap_apply_right] at this
          omega
        have hswap_eq : Equiv.swap (τ₁ z₁) (τ₁ y) = Equiv.swap (τ₂ z₂) (τ₂ y) := by
          congr 1 <;> ext <;> omega
        ext w
        have hw := Equiv.congr_fun hσ w
        simp only [Equiv.trans_apply, hswap_eq] at hw
        exact congrArg Fin.val ((Equiv.swap (τ₂ z₂) (τ₂ y)).injective hw)
    have hcard_le := Finset.card_le_card_of_injOn phi (fun τ hτ => hmap τ hτ) hinj
    simpa [Finset.card_disjSum] using hcard_le
  have hLR_le : (L ∩ R).card ≤ A3.card := by
    let psi : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun σ =>
      if h : 0 < (σ x : ℕ) ∧ (σ y : ℕ) + 1 < n then
        let u := σ.symm ⟨(σ x : ℕ) - 1, by have := (σ x).isLt; omega⟩
        let v := σ.symm ⟨(σ y : ℕ) + 1, h.2⟩
        (σ.trans (Equiv.swap (σ u) (σ x))).trans (Equiv.swap (σ y) (σ v))
      else σ
    have hmap : ∀ σ ∈ L ∩ R, psi σ ∈ A3 := by
      intro σ hσ
      simp only [Finset.mem_inter, L, R, A1, diffSet, Finset.mem_filter] at hσ
      rcases hσ with ⟨⟨⟨hσ_ext, hσ_xy⟩, hx0, hnu⟩, ⟨_, hyn, hnv⟩⟩
      set u := σ.symm ⟨(σ x : ℕ) - 1, by have := (σ x).isLt; omega⟩
      set v := σ.symm ⟨(σ y : ℕ) + 1, hyn⟩
      have hσu : (σ u : ℕ) = (σ x : ℕ) - 1 := by simp [u]
      have hσv : (σ v : ℕ) = (σ y : ℕ) + 1 := by simp [v]
      set σ1 := σ.trans (Equiv.swap (σ u) (σ x))
      have hσ1_ext : σ1 ∈ linExtFinset P := swap_adj_mem_linExt hσ_ext (by omega) hnu
      have hσy_ne_u : σ y ≠ σ u := fun h => by have := congrArg Fin.val h; omega
      have hσy_ne_x : σ y ≠ σ x := fun h => by have := congrArg Fin.val h; omega
      have hσv_ne_u : σ v ≠ σ u := fun h => by have := congrArg Fin.val h; omega
      have hσv_ne_x : σ v ≠ σ x := fun h => by have := congrArg Fin.val h; omega
      have hσ1_y : σ1 y = σ y := Equiv.swap_apply_of_ne_of_ne hσy_ne_u hσy_ne_x
      have hσ1_v : σ1 v = σ v := Equiv.swap_apply_of_ne_of_ne hσv_ne_u hσv_ne_x
      have hσ2_ext : σ1.trans (Equiv.swap (σ1 y) (σ1 v)) ∈ linExtFinset P :=
        swap_adj_mem_linExt hσ1_ext (by rw [hσ1_y, hσ1_v]; omega) hnv
      have hpsi_eq : psi σ = σ1.trans (Equiv.swap (σ y) (σ v)) := by
        dsimp only [psi]
        rw [dif_pos ⟨hx0, hyn⟩]
      rw [hpsi_eq]
      simp only [A3, diffSet, Finset.mem_filter]
      refine ⟨by rwa [← hσ1_y, ← hσ1_v], ?_⟩
      have hσu_ne_y : σ u ≠ σ y := hσy_ne_u.symm
      have hσu_ne_v : σ u ≠ σ v := hσv_ne_u.symm
      have hx_val : ((σ1.trans (Equiv.swap (σ y) (σ v))) x : ℕ) = (σ x : ℕ) - 1 := by
        simp [σ1, Equiv.swap_apply_of_ne_of_ne hσu_ne_y hσu_ne_v, hσu]
      have hy_val : ((σ1.trans (Equiv.swap (σ y) (σ v))) y : ℕ) = (σ y : ℕ) + 1 := by
        simp [σ1, Equiv.swap_apply_of_ne_of_ne hσy_ne_u hσy_ne_x, hσv]
      omega
    have hinj : Set.InjOn psi ((L ∩ R : Finset _) : Set (Equiv.Perm (Fin n))) := by
      intro σ₁ hσ₁ σ₂ hσ₂ heq
      simp only [Finset.mem_coe, Finset.mem_inter, L, R, A1, diffSet, Finset.mem_filter] at hσ₁ hσ₂
      rcases hσ₁ with ⟨⟨⟨_, h1xy⟩, hx1, _⟩, ⟨_, hy1, _⟩⟩
      rcases hσ₂ with ⟨⟨⟨_, h2xy⟩, hx2, _⟩, ⟨_, hy2, _⟩⟩
      set u₁ := σ₁.symm ⟨(σ₁ x : ℕ) - 1, by have := (σ₁ x).isLt; omega⟩
      set v₁ := σ₁.symm ⟨(σ₁ y : ℕ) + 1, hy1⟩
      set u₂ := σ₂.symm ⟨(σ₂ x : ℕ) - 1, by have := (σ₂ x).isLt; omega⟩
      set v₂ := σ₂.symm ⟨(σ₂ y : ℕ) + 1, hy2⟩
      have hpsi1 : psi σ₁ = (σ₁.trans (Equiv.swap (σ₁ u₁) (σ₁ x))).trans (Equiv.swap (σ₁ y) (σ₁ v₁)) := by
        dsimp only [psi]; rw [dif_pos ⟨hx1, hy1⟩]
      have hpsi2 : psi σ₂ = (σ₂.trans (Equiv.swap (σ₂ u₂) (σ₂ x))).trans (Equiv.swap (σ₂ y) (σ₂ v₂)) := by
        dsimp only [psi]; rw [dif_pos ⟨hx2, hy2⟩]
      rw [hpsi1, hpsi2] at heq
      have h1u : (σ₁ u₁ : ℕ) = (σ₁ x : ℕ) - 1 := by simp [u₁]
      have h1v : (σ₁ v₁ : ℕ) = (σ₁ y : ℕ) + 1 := by simp [v₁]
      have h2u : (σ₂ u₂ : ℕ) = (σ₂ x : ℕ) - 1 := by simp [u₂]
      have h2v : (σ₂ v₂ : ℕ) = (σ₂ y : ℕ) + 1 := by simp [v₂]
      have h1_u_ne_y : σ₁ u₁ ≠ σ₁ y := fun h => by have := congrArg Fin.val h; omega
      have h1_u_ne_v : σ₁ u₁ ≠ σ₁ v₁ := fun h => by have := congrArg Fin.val h; omega
      have h2_u_ne_y : σ₂ u₂ ≠ σ₂ y := fun h => by have := congrArg Fin.val h; omega
      have h2_u_ne_v : σ₂ u₂ ≠ σ₂ v₂ := fun h => by have := congrArg Fin.val h; omega
      have hx_eq : (σ₁ x : ℕ) = (σ₂ x : ℕ) := by
        have hfx := congrArg Fin.val (Equiv.congr_fun heq x)
        simp only [Equiv.trans_apply, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne h1_u_ne_y h1_u_ne_v,
          Equiv.swap_apply_of_ne_of_ne h2_u_ne_y h2_u_ne_v] at hfx
        omega
      have hswap1 : Equiv.swap (σ₁ u₁) (σ₁ x) = Equiv.swap (σ₂ u₂) (σ₂ x) := by
        congr 1 <;> ext <;> omega
      have hswap2 : Equiv.swap (σ₁ y) (σ₁ v₁) = Equiv.swap (σ₂ y) (σ₂ v₂) := by
        congr 1 <;> ext <;> omega
      ext w
      have hw := Equiv.congr_fun heq w
      simp only [Equiv.trans_apply, hswap1, hswap2] at hw
      exact congrArg Fin.val ((Equiv.swap (σ₂ u₂) (σ₂ x)).injective
        ((Equiv.swap (σ₂ y) (σ₂ v₂)).injective hw))
    exact Finset.card_le_card_of_injOn psi (fun σ hσ => hmap σ hσ) hinj
  have hunion : (L ∪ R).card ≤ A1.card := by
    apply Finset.card_le_card
    intro σ hσ
    rcases Finset.mem_union.mp hσ with h | h
    · exact (Finset.mem_filter.mp h).1
    · exact (Finset.mem_filter.mp h).1
  have hinc := Finset.card_union_add_card_inter L R
  change A2.card ≤ A1.card + A3.card
  omega

end Part2Combinatorics

section Integrals

private lemma integral_pow_mul_one_sub_pow (p q : ℕ) :
    ∫ s in (0 : ℝ)..1, s ^ p * (1 - s) ^ q =
      (p.factorial : ℝ) * (q.factorial : ℝ) / ((p + q + 1).factorial : ℝ) := by
  induction q generalizing p with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero p), sub_zero]
    rw [Nat.factorial_succ, Nat.cast_mul]
    push_cast
    have hp : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    field_simp [hp]
  | succ q ih =>
    have hu : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => (1 - x) ^ (q + 1)) (-((q + 1 : ℕ) : ℝ) * (1 - s) ^ q) s := by
      intro s _
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := (hasDerivAt_id' s).const_sub 1
      exact (h1.pow (q + 1)).congr_deriv (by push_cast; ring)
    have hv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => x ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) (s ^ p) s := by
      intro s _
      have h1 := (hasDerivAt_pow (p + 1) s).div_const ((p + 1 : ℕ) : ℝ)
      have hp1 : ((p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      exact h1.congr_deriv (by simp only [Nat.add_sub_cancel]; field_simp [hp1])
    have hcu : Continuous (fun x : ℝ => -((q + 1 : ℕ) : ℝ) * (1 - x) ^ q) := by fun_prop
    have hcv : Continuous (fun x : ℝ => x ^ p) := by fun_prop
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      (hcu.intervalIntegrable 0 1) (hcv.intervalIntegrable 0 1)
    have hcomm : (∫ s in (0 : ℝ)..1, s ^ p * (1 - s) ^ (q + 1)) =
        ∫ s in (0 : ℝ)..1, (1 - s) ^ (q + 1) * s ^ p := by
      congr 1; ext s; ring
    rw [hcomm, hibp]
    have hbnd : (1 - (1 : ℝ)) ^ (q + 1) * ((1 : ℝ) ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) -
        (1 - (0 : ℝ)) ^ (q + 1) * ((0 : ℝ) ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) = 0 := by
      simp [zero_pow (Nat.succ_ne_zero q), zero_pow (Nat.succ_ne_zero p)]
    rw [hbnd, zero_sub]
    have hrew : (∫ x in (0 : ℝ)..1, (-((q + 1 : ℕ) : ℝ) * (1 - x) ^ q) *
        (x ^ (p + 1) / ((p + 1 : ℕ) : ℝ))) =
        (-((q + 1 : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)) *
          ∫ x in (0 : ℝ)..1, x ^ (p + 1) * (1 - x) ^ q := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext x; ring
    rw [hrew, ih (p + 1)]
    have hp1 : ((p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac_eq : p + 1 + q + 1 = p + (q + 1) + 1 := by omega
    rw [hfac_eq, Nat.factorial_succ p, Nat.factorial_succ q]
    push_cast
    field_simp [hp1]

private def bernV (c : ℕ → ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, (Nat.choose m j : ℝ) * c (j + 1) * s ^ j * (1 - s) ^ (m - j)

private def sumS (c : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, c (j + 1)

private def sumM (c : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℝ) * c (j + 1)

private lemma continuous_bernV (c : ℕ → ℝ) (m : ℕ) : Continuous (bernV c m) := by
  unfold bernV
  exact continuous_finsetSum _ (fun j _ => by fun_prop)

private lemma bernV_zero (c : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) (hc1 : c 1 = 1) :
    bernV c m 0 = 1 := by
  unfold bernV
  rw [Finset.sum_eq_single 0]
  · simp [hc1]
  · intro j _ hj0
    simp [zero_pow hj0]
  · intro h0
    exact absurd (Finset.mem_range.mpr (by omega)) h0

private lemma bernV_nonneg (c : ℕ → ℝ) (m : ℕ) (hc : ∀ k, 0 ≤ c k)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 0 ≤ bernV c m s := by
  unfold bernV
  apply Finset.sum_nonneg
  intro j _
  have h1 : (0 : ℝ) ≤ 1 - s := by linarith
  have h2 : 0 ≤ c (j + 1) := hc (j + 1)
  positivity

private lemma bernV_pos (c : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) (hc1 : c 1 = 1)
    (hc : ∀ k, 0 ≤ c k) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) : 0 < bernV c m s := by
  unfold bernV
  have h0_mem : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have hterm0 : (0 : ℝ) < (Nat.choose m 0 : ℝ) * c (0 + 1) * s ^ 0 * (1 - s) ^ (m - 0) := by
    simp only [Nat.choose_zero_right, Nat.cast_one, zero_add, hc1, mul_one, pow_zero, one_mul,
      Nat.sub_zero]
    have : 0 < 1 - s := by linarith
    positivity
  have hrest : ∀ j ∈ Finset.range m, j ≠ 0 →
      (0 : ℝ) ≤ (Nat.choose m j : ℝ) * c (j + 1) * s ^ j * (1 - s) ^ (m - j) := by
    intro j _ _
    have : 0 ≤ 1 - s := by linarith
    have := hc (j + 1)
    positivity
  have hle : (Nat.choose m 0 : ℝ) * c (0 + 1) * s ^ 0 * (1 - s) ^ (m - 0) ≤
      ∑ j ∈ Finset.range m, (Nat.choose m j : ℝ) * c (j + 1) * s ^ j * (1 - s) ^ (m - j) :=
    Finset.single_le_sum (f := fun j => (Nat.choose m j : ℝ) * c (j + 1) * s ^ j * (1 - s) ^ (m - j))
      (fun j _ => by
        have : 0 ≤ 1 - s := by linarith
        have := hc (j + 1)
        positivity) h0_mem
  linarith

private lemma integral_bernV (c : ℕ → ℝ) (m : ℕ) :
    ∫ s in (0 : ℝ)..1, bernV c m s = sumS c m / ((m + 1 : ℕ) : ℝ) := by
  unfold bernV sumS
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    have hpull : (∫ s in (0 : ℝ)..1, (Nat.choose m j : ℝ) * c (j + 1) * s ^ j * (1 - s) ^ (m - j)) =
        ((Nat.choose m j : ℝ) * c (j + 1)) * ∫ s in (0 : ℝ)..1, s ^ j * (1 - s) ^ (m - j) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext s; ring
    rw [hpull, integral_pow_mul_one_sub_pow]
    have hadd : j + (m - j) + 1 = m + 1 := by omega
    rw [hadd]
    have hchoose : (Nat.choose m j : ℝ) * (j.factorial : ℝ) * ((m - j).factorial : ℝ) =
        (m.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm.le
    rw [Nat.factorial_succ m, Nat.cast_mul]
    have hmfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    calc ((Nat.choose m j : ℝ) * c (j + 1)) *
            ((j.factorial : ℝ) * ((m - j).factorial : ℝ) / (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)))
        = (((Nat.choose m j : ℝ) * (j.factorial : ℝ) * ((m - j).factorial : ℝ)) * c (j + 1)) /
            (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) := by ring
      _ = ((m.factorial : ℝ) * c (j + 1)) / (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) := by
            rw [hchoose]
      _ = c (j + 1) / ((m + 1 : ℕ) : ℝ) := by field_simp [hmfac, hm1]
  · intro j _
    exact (by fun_prop : Continuous (fun s : ℝ =>
      (Nat.choose m j : ℝ) * c (j + 1) * s ^ j * (1 - s) ^ (m - j))).intervalIntegrable 0 1

private lemma integral_mul_bernV (c : ℕ → ℝ) (m : ℕ) :
    ∫ s in (0 : ℝ)..1, s * bernV c m s =
      sumM c m / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by
  unfold bernV sumM
  have hdist : (fun s : ℝ => s * ∑ j ∈ Finset.range m,
      (Nat.choose m j : ℝ) * c (j + 1) * s ^ j * (1 - s) ^ (m - j)) =
      fun s : ℝ => ∑ j ∈ Finset.range m,
        ((Nat.choose m j : ℝ) * c (j + 1)) * (s ^ (j + 1) * (1 - s) ^ (m - j)) := by
    ext s
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ]
    ring
  rw [hdist, intervalIntegral.integral_finsetSum]
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    rw [intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow]
    have hadd : j + 1 + (m - j) + 1 = m + 2 := by omega
    rw [hadd, Nat.factorial_succ j, Nat.factorial_succ (m + 1), Nat.factorial_succ m]
    have hchoose : (Nat.choose m j : ℝ) * (j.factorial : ℝ) * ((m - j).factorial : ℝ) =
        (m.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm.le
    push_cast
    have hmfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    calc ((Nat.choose m j : ℝ) * c (j + 1)) *
            ((((j : ℝ) + 1) * (j.factorial : ℝ)) * ((m - j).factorial : ℝ) /
              (((m : ℝ) + 1 + 1) * (((m : ℝ) + 1) * (m.factorial : ℝ))))
        = (((Nat.choose m j : ℝ) * (j.factorial : ℝ) * ((m - j).factorial : ℝ)) *
            (((j : ℝ) + 1) * c (j + 1))) /
            ((((m : ℝ) + 1) * ((m : ℝ) + 2)) * (m.factorial : ℝ)) := by ring
      _ = ((m.factorial : ℝ) * (((j : ℝ) + 1) * c (j + 1))) /
            ((((m : ℝ) + 1) * ((m : ℝ) + 2)) * (m.factorial : ℝ)) := by rw [hchoose]
      _ = ((j : ℝ) + 1) * c (j + 1) / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
            field_simp [hmfac, hm1, hm2]
  · intro j _
    exact (by fun_prop : Continuous (fun s : ℝ =>
      ((Nat.choose m j : ℝ) * c (j + 1)) * (s ^ (j + 1) * (1 - s) ^ (m - j)))).intervalIntegrable 0 1

private lemma hasDerivAt_bernV_zero (c : ℕ → ℝ) {m : ℕ} (hm : 2 ≤ m) (hc1 : c 1 = 1) :
    HasDerivAt (bernV c m) ((m : ℝ) * (c 2 - 1)) 0 := by
  unfold bernV
  have hterm : ∀ j ∈ Finset.range m,
      HasDerivAt (fun s : ℝ => (Nat.choose m j : ℝ) * c (j + 1) * s ^ j * (1 - s) ^ (m - j))
        (if j = 0 then -(m : ℝ) else if j = 1 then (m : ℝ) * c 2 else 0) 0 := by
    intro j hj
    have h1 : HasDerivAt (fun s : ℝ => s ^ j) (if j = 1 then 1 else 0) 0 := by
      cases j with
      | zero => simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
      | succ k =>
        cases k with
        | zero => simpa using hasDerivAt_id' (0 : ℝ)
        | succ k' =>
          have hd := hasDerivAt_pow (k' + 2) (0 : ℝ)
          simpa [zero_pow (Nat.succ_ne_zero k')] using hd
    have h2 : HasDerivAt (fun s : ℝ => (1 - s) ^ (m - j)) (-((m - j : ℕ) : ℝ)) 0 := by
      have ha : HasDerivAt (fun s : ℝ => 1 - s) (-1) 0 := (hasDerivAt_id' (0 : ℝ)).const_sub 1
      exact (ha.pow (m - j)).congr_deriv (by simp)
    refine (((h1.mul h2).const_mul ((Nat.choose m j : ℝ) * c (j + 1))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by
        simp only [Pi.mul_apply]; ring)).congr_deriv ?_
    cases j with
    | zero =>
      simp [hc1]
    | succ k =>
      cases k with
      | zero =>
        simp [Nat.choose_one_right]
      | succ k' =>
        simp [zero_pow (Nat.succ_ne_zero (k' + 1))]
  refine ((HasDerivAt.sum hterm).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => by simp [Finset.sum_apply])).congr_deriv ?_
  have h0m : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have h1m : 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have hsum1 : ∑ j ∈ (Finset.range m).erase 0, (if j = 1 then (m : ℝ) * c 2 else 0) =
      (m : ℝ) * c 2 := by
    rw [Finset.sum_ite_eq']
    have h1e : 1 ∈ (Finset.range m).erase 0 := Finset.mem_erase.mpr ⟨by omega, h1m⟩
    simp [h1e]
  have hsplit : (∑ j ∈ Finset.range m, (if j = 0 then -(m : ℝ) else if j = 1 then (m : ℝ) * c 2 else 0)) =
      -(m : ℝ) + ∑ j ∈ (Finset.range m).erase 0, (if j = 1 then (m : ℝ) * c 2 else 0) := by
    rw [← Finset.add_sum_erase _ _ h0m]
    simp only [↓reduceIte, add_right_inj]
    apply Finset.sum_congr rfl
    intro j hj
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
    simp [hj0]
  rw [hsplit, hsum1]
  ring

end Integrals

section ConcavityBounds

private lemma hasDerivAt_bernV_rpow_zero (c : ℕ → ℝ) {m : ℕ} (hm : 2 ≤ m) (hc1 : c 1 = 1) :
    HasDerivAt (fun s : ℝ => (bernV c m s) ^ ((m : ℝ)⁻¹)) (c 2 - 1) 0 := by
  have h0 : bernV c m 0 = 1 := bernV_zero c (by omega) hc1
  have h1 := (hasDerivAt_bernV_zero c hm hc1).rpow_const (p := (m : ℝ)⁻¹)
    (Or.inl (by rw [h0]; norm_num))
  refine h1.congr_deriv ?_
  rw [h0, Real.one_rpow, mul_one]
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  field_simp [hm0]

private lemma concave_le_tangent {f : ℝ → ℝ} {d : ℝ}
    (hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) f)
    (hd : HasDerivAt f d 0) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    f s ≤ f 0 + d * s := by
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · simp
  have hlim : Filter.Tendsto (fun t : ℝ => (f (t * s) - f 0) / (t * s))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds d) := by
    have hcomp : Filter.Tendsto (fun t : ℝ => t * s) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have : Filter.Tendsto (fun t : ℝ => t * s) (nhds 0) (nhds (0 * s)) :=
          continuous_mul_const s |>.continuousAt.tendsto
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos ht hs_pos
    have hd' := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono 0 (fun x (hx : 0 < x) => ne_of_gt hx))
    refine (hd'.comp hcomp).congr (fun t => ?_)
    simp [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul]
  have hge : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), (f s - f 0) / s ≤ (f (t * s) - f 0) / (t * s) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ⟨ht0, ht1⟩
    have hcomb := hconc.2 (Set.left_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
      ⟨hs0, hs1⟩ (show 0 ≤ 1 - t by linarith) ht0.le (by ring : (1 - t) + t = 1)
    simp only [smul_eq_mul, mul_zero, zero_add] at hcomb
    have hts_pos : 0 < t * s := mul_pos ht0 hs_pos
    rw [div_le_div_iff₀ hs_pos hts_pos]
    nlinarith
  have hle : (f s - f 0) / s ≤ d := ge_of_tendsto hlim hge
  rw [div_le_iff₀ hs_pos] at hle
  linarith

private lemma a2_add_b2_le_two {a b : ℕ → ℝ} {m : ℕ} (hm : 2 ≤ m)
    (ha1 : a 1 = 1) (hb1 : b 1 = 1)
    (hconc : ConcaveOn ℝ (Set.Icc (-1 : ℝ) 1)
      (fun s => if 0 ≤ s then (bernV a m s) ^ ((m : ℝ)⁻¹) else (bernV b m (-s)) ^ ((m : ℝ)⁻¹))) :
    a 2 + b 2 ≤ 2 := by
  have hm1 : 1 ≤ m := by omega
  let W : ℝ → ℝ := fun s =>
    if 0 ≤ s then (bernV a m s) ^ ((m : ℝ)⁻¹) else (bernV b m (-s)) ^ ((m : ℝ)⁻¹)
  have hW0 : W 0 = 1 := by
    simp [W, bernV_zero a hm1 ha1]
  have hlim_a : Filter.Tendsto (fun s : ℝ => (W s - 1) / s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (a 2 - 1)) := by
    have hd := (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_bernV_rpow_zero a hm ha1)).mono_left
      (nhdsWithin_mono 0 (fun x (hx : 0 < x) => ne_of_gt hx))
    refine hd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : 0 ≤ s := le_of_lt hs
    simp [W, hs0, slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul, sub_zero, bernV_zero a hm1 ha1]
  have hlim_b : Filter.Tendsto (fun s : ℝ => (W (-s) - 1) / s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (b 2 - 1)) := by
    have hd := (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_bernV_rpow_zero b hm hb1)).mono_left
      (nhdsWithin_mono 0 (fun x (hx : 0 < x) => ne_of_gt hx))
    refine hd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs_pos : 0 < s := hs
    have hns : ¬ (0 : ℝ) ≤ -s := by linarith
    simp [W, hns, slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul, sub_zero, bernV_zero b hm1 hb1]
  have hsum_lim := hlim_a.add hlim_b
  have hle0 : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), (W s - 1) / s + (W (-s) - 1) / s ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s ⟨hs0, hs1⟩
    have hmid : (1 / 2 : ℝ) • W s + (1 / 2 : ℝ) • W (-s) ≤ W ((1 / 2 : ℝ) • s + (1 / 2 : ℝ) • (-s)) :=
      hconc.2 (show s ∈ Set.Icc (-1 : ℝ) 1 by constructor <;> linarith)
        (show -s ∈ Set.Icc (-1 : ℝ) 1 by constructor <;> linarith)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hzero : (1 / 2 : ℝ) • s + (1 / 2 : ℝ) • (-s) = 0 := by simp [smul_eq_mul]
    rw [hzero, hW0] at hmid
    simp only [smul_eq_mul] at hmid
    rw [← add_div]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hs0.le
  have hres := le_of_tendsto hsum_lim hle0
  linarith

private lemma integral_one_add_mul_pow (m : ℕ) (d T : ℝ) (hd : d ≠ 0) :
    ∫ s in (0 : ℝ)..T, (1 + d * s) ^ m =
      ((1 + d * T) ^ (m + 1) - 1) / (d * ((m + 1 : ℕ) : ℝ)) := by
  have hF : ∀ s ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun x : ℝ => (1 + d * x) ^ (m + 1) / (d * ((m + 1 : ℕ) : ℝ)))
        ((1 + d * s) ^ m) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ => 1 + d * x) d s := by
      simpa using ((hasDerivAt_id' s).const_mul d).const_add 1
    have h2 := (h1.pow (m + 1)).div_const (d * ((m + 1 : ℕ) : ℝ))
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    exact h2.congr_deriv (by simp only [Nat.add_sub_cancel]; field_simp [hd, hm1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous (fun s : ℝ => (1 + d * s) ^ m)).intervalIntegrable 0 T)]
  simp [sub_div]

private lemma integral_mul_one_add_mul_pow (m : ℕ) (d T : ℝ) (hd : d ≠ 0) :
    d ^ 2 * ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) *
      (∫ s in (0 : ℝ)..T, s * (1 + d * s) ^ m) =
      ((m + 1 : ℕ) : ℝ) * (d * T) * (1 + d * T) ^ (m + 1) -
        ((1 + d * T) ^ (m + 1) - 1) := by
  have hrew : (fun s : ℝ => s * (1 + d * s) ^ m) =
      fun s : ℝ => (1 / d) * ((1 + d * s) ^ (m + 1) - (1 + d * s) ^ m) := by
    ext s
    rw [pow_succ]
    field_simp [hd]
    ring
  rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    ((by fun_prop : Continuous (fun s : ℝ => (1 + d * s) ^ (m + 1))).intervalIntegrable 0 T)
    ((by fun_prop : Continuous (fun s : ℝ => (1 + d * s) ^ m)).intervalIntegrable 0 T),
    integral_one_add_mul_pow (m + 1) d T hd, integral_one_add_mul_pow m d T hd]
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hpow : (1 + d * T) ^ (m + 1 + 1) = (1 + d * T) * (1 + d * T) ^ (m + 1) := by
    rw [pow_succ']
  rw [hpow]
  field_simp [hd, hm1, hm2]
  push_cast
  ring

private lemma concave_b_of_W {a b : ℕ → ℝ} {m : ℕ} (hm : 2 ≤ m)
    (ha1 : a 1 = 1) (hb1 : b 1 = 1)
    (hconc : ConcaveOn ℝ (Set.Icc (-1 : ℝ) 1)
      (fun s => if 0 ≤ s then (bernV a m s) ^ ((m : ℝ)⁻¹) else (bernV b m (-s)) ^ ((m : ℝ)⁻¹))) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun s => (bernV b m s) ^ ((m : ℝ)⁻¹)) := by
  have hm1 : 1 ≤ m := by omega
  have hW_eq_b : ∀ s : ℝ, 0 ≤ s →
      (if 0 ≤ -s then (bernV a m (-s)) ^ ((m : ℝ)⁻¹) else (bernV b m (- -s)) ^ ((m : ℝ)⁻¹)) =
        (bernV b m s) ^ ((m : ℝ)⁻¹) := by
    intro s hs
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simp [bernV_zero a hm1 ha1, bernV_zero b hm1 hb1]
    · have hns : ¬ (0 : ℝ) ≤ -s := by linarith
      simp [hns]
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy p q hp hq hpq
  have hmid := hconc.2 (show -x ∈ Set.Icc (-1 : ℝ) 1 by constructor <;> linarith [hx.1, hx.2])
    (show -y ∈ Set.Icc (-1 : ℝ) 1 by constructor <;> linarith [hy.1, hy.2]) hp hq hpq
  dsimp only at hmid
  have hcomb : p • (-x) + q • (-y) = -(p • x + q • y) := by simp [smul_eq_mul]; ring
  rw [hcomb] at hmid
  have hnn : 0 ≤ p • x + q • y := by simp only [smul_eq_mul]; nlinarith [hx.1, hy.1]
  rw [hW_eq_b x hx.1, hW_eq_b y hy.1, hW_eq_b (p • x + q • y) hnn] at hmid
  exact hmid

private lemma a2_sub_one_le_inv_Sb {a b : ℕ → ℝ} {m : ℕ} (hm : 2 ≤ m)
    (ha1 : a 1 = 1) (hb1 : b 1 = 1) (hb : ∀ k, 0 ≤ b k)
    (hconc : ConcaveOn ℝ (Set.Icc (-1 : ℝ) 1)
      (fun s => if 0 ≤ s then (bernV a m s) ^ ((m : ℝ)⁻¹) else (bernV b m (-s)) ^ ((m : ℝ)⁻¹))) :
    a 2 - 1 ≤ 1 / sumS b m := by
  have hSb_ge_one : 1 ≤ sumS b m := by
    unfold sumS
    have h0 : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    calc (1 : ℝ) = b (0 + 1) := by simp [hb1]
      _ ≤ ∑ j ∈ Finset.range m, b (j + 1) := Finset.single_le_sum (fun j _ => hb (j + 1)) h0
  have hSb_pos : 0 < sumS b m := by linarith
  by_cases ha2 : a 2 ≤ 1
  · have : 0 < 1 / sumS b m := by positivity
    linarith
  push Not at ha2
  have hab2 : a 2 + b 2 ≤ 2 := a2_add_b2_le_two hm ha1 hb1 hconc
  let d : ℝ := a 2 - 1
  have hd_pos : 0 < d := by linarith
  have hd_le1 : d ≤ 1 := by
    have hb2_nn : 0 ≤ b 2 := hb 2
    linarith
  have hconc_b : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun s => (bernV b m s) ^ ((m : ℝ)⁻¹)) :=
    concave_b_of_W hm ha1 hb1 hconc
  have hle_pt : ∀ s ∈ Set.Icc (0 : ℝ) 1, bernV b m s ≤ (1 + (-d) * s) ^ m := by
    intro s hs
    have ht := concave_le_tangent hconc_b (hasDerivAt_bernV_rpow_zero b hm hb1) hs.1 hs.2
    rw [bernV_zero b (by omega) hb1, Real.one_rpow] at ht
    have h1 : (bernV b m s) ^ ((m : ℝ)⁻¹) ≤ 1 + (-d) * s := by
      have : b 2 - 1 ≤ -d := by dsimp [d]; linarith
      nlinarith [hs.1]
    have hnn_V : 0 ≤ bernV b m s := bernV_nonneg b m hb hs.1 hs.2
    have hnn_rpow : 0 ≤ (bernV b m s) ^ ((m : ℝ)⁻¹) := Real.rpow_nonneg hnn_V _
    have hpow := pow_le_pow_left₀ hnn_rpow h1 m
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have hcancel : ((bernV b m s) ^ ((m : ℝ)⁻¹)) ^ m = bernV b m s := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnn_V, inv_mul_cancel₀ hm_ne, Real.rpow_one]
    rwa [hcancel] at hpow
  have hint : ∫ s in (0 : ℝ)..1, bernV b m s ≤ ∫ s in (0 : ℝ)..1, (1 + (-d) * s) ^ m :=
    intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      ((continuous_bernV b m).intervalIntegrable 0 1)
      ((by fun_prop : Continuous (fun s : ℝ => (1 + (-d) * s) ^ m)).intervalIntegrable 0 1) hle_pt
  rw [integral_bernV, integral_one_add_mul_pow m (-d) 1 (by linarith)] at hint
  have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hpow_nn : (0 : ℝ) ≤ (1 - d) ^ (m + 1) := pow_nonneg (by linarith) _
  have h2 : sumS b m / ((m + 1 : ℕ) : ℝ) ≤ 1 / (d * ((m + 1 : ℕ) : ℝ)) := by
    have hrhs : ((1 + -d * 1) ^ (m + 1) - 1) / (-d * ((m + 1 : ℕ) : ℝ)) =
        (1 - (1 - d) ^ (m + 1)) / (d * ((m + 1 : ℕ) : ℝ)) := by
      have hdm : d * ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hdm]
      ring
    rw [hrhs] at hint
    have hnum : 1 - (1 - d) ^ (m + 1) ≤ 1 := by linarith
    exact hint.trans (div_le_div_of_nonneg_right hnum (by positivity))
  have h3 : sumS b m * d ≤ 1 := by
    have hdm : 0 < d * ((m + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ hm1 hdm] at h2
    nlinarith
  rw [le_div_iff₀ hSb_pos]
  linarith

private lemma concave_a_of_W {a b : ℕ → ℝ} {m : ℕ}
    (hconc : ConcaveOn ℝ (Set.Icc (-1 : ℝ) 1)
      (fun s => if 0 ≤ s then (bernV a m s) ^ ((m : ℝ)⁻¹) else (bernV b m (-s)) ^ ((m : ℝ)⁻¹))) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun s => (bernV a m s) ^ ((m : ℝ)⁻¹)) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy p q hp hq hpq
  have hmid := hconc.2 (show x ∈ Set.Icc (-1 : ℝ) 1 by constructor <;> linarith [hx.1, hx.2])
    (show y ∈ Set.Icc (-1 : ℝ) 1 by constructor <;> linarith [hy.1, hy.2]) hp hq hpq
  dsimp only at hmid
  simp only [smul_eq_mul] at hmid ⊢
  have hxy : 0 ≤ p * x + q * y := by nlinarith [hx.1, hy.1]
  simpa [hx.1, hy.1, hxy] using hmid

private lemma sumM_le_sumS_sq {c : ℕ → ℝ} {m : ℕ} (hm : 2 ≤ m)
    (hc1 : c 1 = 1) (hc : ∀ k, 0 ≤ c k)
    (hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun s => (bernV c m s) ^ ((m : ℝ)⁻¹))) :
    sumM c m ≤ (sumS c m) ^ 2 := by
  let W : ℝ → ℝ := fun s => (bernV c m s) ^ ((m : ℝ)⁻¹)
  have hW_cont : Continuous W := (continuous_bernV c m).rpow_const (fun _ => Or.inr (by positivity))
  have hm1 : 1 ≤ m := by omega
  have hW0 : W 0 = 1 := by simp [W, bernV_zero c hm1 hc1]
  have hW_pow : ∀ s ∈ Set.Icc (0 : ℝ) 1, (W s) ^ m = bernV c m s := by
    intro s hs
    have hnn := bernV_nonneg c m hc hs.1 hs.2
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    dsimp [W]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnn, inv_mul_cancel₀ hm_ne, Real.rpow_one]
  have hS_ge1 : 1 ≤ sumS c m := by
    unfold sumS
    calc (1 : ℝ) = c (0 + 1) := by simp [hc1]
      _ ≤ ∑ j ∈ Finset.range m, c (j + 1) :=
        Finset.single_le_sum (fun j _ => hc (j + 1)) (Finset.mem_range.mpr (by omega))
  -- Define F(d) = (m+1) * int_0^1 (1 + d s)^m ds for d >= -1
  let F : ℝ → ℝ := fun d => ((m + 1 : ℕ) : ℝ) * ∫ s in (0 : ℝ)..1, (1 + d * s) ^ m
  have hF_cont : Continuous F := by
    have hcont2 : Continuous (fun d : ℝ => ∫ s in (0 : ℝ)..1, (1 + d * s) ^ m) := by
      -- Polynomial in d!
      have hpoly : (fun d : ℝ => ∫ s in (0 : ℝ)..1, (1 + d * s) ^ m) =
          fun d : ℝ => ∑ k ∈ Finset.range (m + 1),
            (Nat.choose m k : ℝ) * d ^ k * ∫ s in (0 : ℝ)..1, s ^ k := by
        ext d
        have hexp : (fun s : ℝ => (1 + d * s) ^ m) =
            fun s : ℝ => ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * d ^ k * s ^ k := by
          ext s
          rw [add_comm, add_pow]
          apply Finset.sum_congr rfl
          intro k _
          rw [one_pow, mul_one, mul_pow]
          ring
        rw [hexp, intervalIntegral.integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro k _
          rw [intervalIntegral.integral_const_mul]
        · intro k _
          exact (by fun_prop : Continuous (fun s : ℝ =>
            (Nat.choose m k : ℝ) * d ^ k * s ^ k)).intervalIntegrable 0 1
      rw [hpoly]
      exact continuous_finsetSum _ (fun k _ => by fun_prop)
    exact continuous_const.mul hcont2
  have hF_neg1 : F (-1) = 1 := by
    dsimp [F]
    rw [integral_one_add_mul_pow m (-1) 1 (by norm_num)]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [neg_mul, one_mul, add_neg_cancel, zero_pow (Nat.succ_ne_zero m), zero_sub]
    field_simp [hm1]
  have hF_hi : sumS c m ≤ F (sumS c m) := by
    dsimp [F]
    have hSpos : (0 : ℝ) < sumS c m := by linarith
    rw [integral_one_add_mul_pow m (sumS c m) 1 (ne_of_gt hSpos)]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hsimp : ((m + 1 : ℕ) : ℝ) * (((1 + sumS c m * 1) ^ (m + 1) - 1) /
        (sumS c m * ((m + 1 : ℕ) : ℝ))) = ((1 + sumS c m) ^ (m + 1) - 1) / sumS c m := by
      field_simp [hm1, ne_of_gt hSpos]
    rw [hsimp, le_div_iff₀ hSpos]
    have hpow3 : (1 + sumS c m) ^ 3 ≤ (1 + sumS c m) ^ (m + 1) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    nlinarith
  have hmem : sumS c m ∈ Set.Icc (F (-1)) (F (sumS c m)) := ⟨by linarith, hF_hi⟩
  obtain ⟨d, ⟨hd_ge, _⟩, hFd⟩ := intermediate_value_Icc (by linarith : (-1 : ℝ) ≤ sumS c m)
    hF_cont.continuousOn hmem
  let L : ℝ → ℝ := fun s => 1 + d * s
  have hL_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ L s := by
    intro s hs
    dsimp [L]
    nlinarith [hs.1, hs.2, hd_ge]
  have hW_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ W s := fun s hs =>
    Real.rpow_nonneg (bernV_nonneg c m hc hs.1 hs.2) _
  have hint_eq : ∫ s in (0 : ℝ)..1, (W s) ^ m = ∫ s in (0 : ℝ)..1, (L s) ^ m := by
    have h1 : ∫ s in (0 : ℝ)..1, (W s) ^ m = ∫ s in (0 : ℝ)..1, bernV c m s :=
      intervalIntegral.integral_congr (fun s hs => by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
        exact hW_pow s hs)
    rw [h1, integral_bernV]
    dsimp [F] at hFd
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [← hFd]
    dsimp only [L]
    field_simp [hm1]
  -- Single-crossing: exists sStar in [0, 1] with (s - sStar) * (W(s)^m - L(s)^m) <= 0 on [0, 1]
  let h : ℝ → ℝ := fun s => W s - L s
  have hh_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) h := by
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x hx y hy p q hp hq hpq
    have hw := hconc.2 hx hy hp hq hpq
    have hl : L (p • x + q • y) = p • L x + q • L y := by
      simp only [L, smul_eq_mul]
      calc 1 + d * (p * x + q * y) = (p + q) + d * (p * x + q * y) := by rw [hpq]
        _ = p * (1 + d * x) + q * (1 + d * y) := by ring
    dsimp [h]
    simp only [smul_eq_mul] at hw hl ⊢
    linarith
  have hh_cont : Continuous h := hW_cont.sub (by fun_prop)
  have hh0 : h 0 = 0 := by simp [h, hW0, L]
  have hcross : ∃ sStar ∈ Set.Icc (0 : ℝ) 1,
      ∀ s ∈ Set.Icc (0 : ℝ) 1, (s - sStar) * ((W s) ^ m - (L s) ^ m) ≤ 0 := by
    by_cases hall_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, h s ≤ 0
    · refine ⟨0, Set.left_mem_Icc.mpr (by norm_num), ?_⟩
      intro s hs
      have hWL : W s ≤ L s := by linarith [hall_le s hs]
      have hpow : (W s) ^ m ≤ (L s) ^ m := pow_le_pow_left₀ (hW_nn s hs) hWL m
      nlinarith [hs.1]
    · push Not at hall_le
      obtain ⟨s1, hs1, hhs1⟩ := hall_le
      let Tset : Set ℝ := {s ∈ Set.Icc (0 : ℝ) 1 | 0 ≤ h s}
      have hT_ne : Tset.Nonempty := ⟨s1, hs1, hhs1.le⟩
      have hT_bdd : BddAbove Tset := ⟨1, fun _ hx => hx.1.2⟩
      let sStar : ℝ := sSup Tset
      have hsStar_mem : sStar ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨le_csSup_of_le hT_bdd ⟨hs1, hhs1.le⟩ hs1.1, csSup_le hT_ne (fun _ hx => hx.1.2)⟩
      have hh_sStar : 0 ≤ h sStar := by
        have hT_closed : IsClosed Tset :=
          isClosed_Icc.inter (isClosed_le continuous_const hh_cont)
        exact (hT_closed.csSup_mem hT_ne hT_bdd).2
      refine ⟨sStar, hsStar_mem, ?_⟩
      intro s hs
      by_cases hle : s ≤ sStar
      · have hh_nn : 0 ≤ h s := by
          rcases eq_or_lt_of_le hsStar_mem.1 with h0' | hsStar_pos
          · have : s = 0 := le_antisymm (by linarith) hs.1
            rw [this, hh0]
          · let t : ℝ := s / sStar
            have ht0 : 0 ≤ t := div_nonneg hs.1 hsStar_pos.le
            have ht1 : t ≤ 1 := (div_le_one hsStar_pos).mpr hle
            have hc' := hh_conc.2 (Set.left_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
              hsStar_mem (by linarith : 0 ≤ 1 - t) ht0 (by ring : (1 - t) + t = 1)
            have hpt : (1 - t) • (0 : ℝ) + t • sStar = s := by
              simp only [smul_eq_mul, mul_zero, zero_add]
              exact div_mul_cancel₀ s (ne_of_gt hsStar_pos)
            rw [hpt, hh0] at hc'
            simp only [smul_eq_mul, mul_zero, zero_add] at hc'
            nlinarith
        have hpow : (L s) ^ m ≤ (W s) ^ m :=
          pow_le_pow_left₀ (hL_nn s hs) (by linarith : L s ≤ W s) m
        nlinarith
      · push Not at hle
        have hh_neg : h s < 0 := by
          by_contra hnn
          push Not at hnn
          have : s ≤ sStar := le_csSup hT_bdd ⟨hs, hnn⟩
          linarith
        have hpow : (W s) ^ m ≤ (L s) ^ m :=
          pow_le_pow_left₀ (hW_nn s hs) (by linarith : W s ≤ L s) m
        nlinarith
  obtain ⟨sStar, _, hcross_le⟩ := hcross
  have hint_le : ∫ s in (0 : ℝ)..1, (s - sStar) * ((W s) ^ m - (L s) ^ m) ≤ 0 := by
    have h0 : ∫ s in (0 : ℝ)..1, (s - sStar) * ((W s) ^ m - (L s) ^ m) ≤
        ∫ s in (0 : ℝ)..1, (0 : ℝ) :=
      intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        ((by fun_prop : Continuous (fun s : ℝ => (s - sStar) * ((W s) ^ m - (L s) ^ m))).intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable 0 1) hcross_le
    simpa using h0
  have hint_s_le : ∫ s in (0 : ℝ)..1, s * (W s) ^ m ≤ ∫ s in (0 : ℝ)..1, s * (L s) ^ m := by
    have hsplit : (fun s : ℝ => (s - sStar) * ((W s) ^ m - (L s) ^ m)) =
        fun s : ℝ => (s * (W s) ^ m - s * (L s) ^ m) - sStar * ((W s) ^ m - (L s) ^ m) := by
      ext s; ring
    rw [hsplit, intervalIntegral.integral_sub
      ((by fun_prop : Continuous (fun s : ℝ => s * (W s) ^ m - s * (L s) ^ m)).intervalIntegrable 0 1)
      ((by fun_prop : Continuous (fun s : ℝ => sStar * ((W s) ^ m - (L s) ^ m))).intervalIntegrable 0 1),
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous (fun s : ℝ => s * (W s) ^ m)).intervalIntegrable 0 1)
        ((by fun_prop : Continuous (fun s : ℝ => s * (L s) ^ m)).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous (fun s : ℝ => (W s) ^ m)).intervalIntegrable 0 1)
        ((by fun_prop : Continuous (fun s : ℝ => (L s) ^ m)).intervalIntegrable 0 1),
      hint_eq, sub_self, mul_zero, sub_zero] at hint_le
    linarith
  have hM_le_int : sumM c m ≤ ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) *
      ∫ s in (0 : ℝ)..1, s * (L s) ^ m := by
    have h1 : ∫ s in (0 : ℝ)..1, s * (W s) ^ m = ∫ s in (0 : ℝ)..1, s * bernV c m s :=
      intervalIntegral.integral_congr (fun s hs => by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
        rw [hW_pow s hs])
    rw [h1, integral_mul_bernV] at hint_s_le
    have hden : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) := by positivity
    rwa [div_le_iff₀ hden, mul_comm] at hint_s_le
  -- Now prove ((m+1)(m+2) * int_0^1 s (1 + d s)^m ds) <= (F d)^2 = (sumS c m)^2
  rw [← hFd]
  by_cases hd0 : d = 0
  · subst hd0
    have h1 : ∫ s in (0 : ℝ)..1, s * (L s) ^ m = 1 / 2 := by
      simp only [L, zero_mul, add_zero, one_pow, mul_one]
      rw [integral_id]; norm_num
    have h2 : F 0 = ((m + 1 : ℕ) : ℝ) := by
      simp [F]
    rw [h1] at hM_le_int
    rw [h2]
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    push_cast at hM_le_int ⊢
    nlinarith
  · have hM_eq := integral_mul_one_add_mul_pow m d 1 hd0
    have hF_eq : F d = ((1 + d) ^ (m + 1) - 1) / d := by
      dsimp [F]
      rw [integral_one_add_mul_pow m d 1 hd0]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hm1, hd0]
    have hbern : 1 + ((m + 1 : ℕ) : ℝ) * d ≤ (1 + d) ^ (m + 1) := by
      simpa using one_add_mul_le_pow (show (-2 : ℝ) ≤ d by linarith) (m + 1)
    have hY_nn : 0 ≤ (1 + d) ^ (m + 1) := pow_nonneg (by linarith) _
    have halg : ((m + 1 : ℕ) : ℝ) * d * (1 + d) ^ (m + 1) - ((1 + d) ^ (m + 1) - 1) ≤
        ((1 + d) ^ (m + 1) - 1) ^ 2 := by
      nlinarith
    have hd2_pos : 0 < d ^ 2 := sq_pos_of_ne_zero hd0
    have hfinal : ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) *
        (∫ s in (0 : ℝ)..1, s * (L s) ^ m) ≤ (F d) ^ 2 := by
      rw [hF_eq, div_pow, le_div_iff₀ hd2_pos]
      have hM_eq' : ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) *
          (∫ s in (0 : ℝ)..1, s * (L s) ^ m) * d ^ 2 =
          ((m + 1 : ℕ) : ℝ) * d * (1 + d) ^ (m + 1) - ((1 + d) ^ (m + 1) - 1) := by
        dsimp only [L]
        simp only [mul_one] at hM_eq
        rw [← hM_eq]
        ring
      linarith
    exact hM_le_int.trans hfinal

private lemma bathtub_lower_bound {a : ℕ → ℝ} {m : ℕ} (hm : 2 ≤ m)
    (ha : ∀ k, 0 ≤ a k) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hle : ∀ s ∈ Set.Icc (0 : ℝ) 1, bernV a m s ≤ (1 + c₀ * s) ^ m) :
    (1 + c₀ * sumS a m) * Real.log (1 + c₀ * sumS a m) - c₀ * sumS a m ≤
      c₀ ^ 2 * sumM a m := by
  have hS_nn : 0 ≤ sumS a m := Finset.sum_nonneg (fun j _ => ha (j + 1))
  let G : ℝ → ℝ := fun T => ((m + 1 : ℕ) : ℝ) * ∫ s in (0 : ℝ)..T, (1 + c₀ * s) ^ m
  have hG_formula : ∀ T : ℝ, G T = ((1 + c₀ * T) ^ (m + 1) - 1) / c₀ := by
    intro T
    dsimp [G]
    rw [integral_one_add_mul_pow m c₀ T (ne_of_gt hc₀)]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hm1, ne_of_gt hc₀]
  have hG_cont : Continuous G := by
    have : G = fun T => ((1 + c₀ * T) ^ (m + 1) - 1) / c₀ := funext hG_formula
    rw [this]; fun_prop
  have hG0 : G 0 = 0 := by rw [hG_formula]; simp
  have hG1 : sumS a m ≤ G 1 := by
    dsimp [G]
    have hint : ∫ s in (0 : ℝ)..1, bernV a m s ≤ ∫ s in (0 : ℝ)..1, (1 + c₀ * s) ^ m :=
      intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        ((continuous_bernV a m).intervalIntegrable 0 1)
        ((by fun_prop : Continuous (fun s : ℝ => (1 + c₀ * s) ^ m)).intervalIntegrable 0 1) hle
    rw [integral_bernV] at hint
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hm1] at hint
    linarith
  obtain ⟨T, ⟨hT0, hT1⟩, hGT⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    hG_cont.continuousOn ⟨by linarith, hG1⟩
  have hVc : Continuous (bernV a m) := continuous_bernV a m
  have hcont_sTV : Continuous (fun s : ℝ => (s - T) * bernV a m s) :=
    (continuous_id.sub continuous_const).mul hVc
  have hcont_diff : Continuous (fun s : ℝ => (s - T) * (bernV a m s - (1 + c₀ * s) ^ m)) :=
    (continuous_id.sub continuous_const).mul (hVc.sub (by fun_prop))
  have hcont_sV : Continuous (fun s : ℝ => s * bernV a m s) := continuous_id.mul hVc
  have hcont_TV : Continuous (fun s : ℝ => T * bernV a m s) := continuous_const.mul hVc
  -- Bathtub: int_0^1 s V(s) ds >= int_0^T s (1 + c0 s)^m ds
  have hint_V_eq : ∫ s in (0 : ℝ)..1, bernV a m s = ∫ s in (0 : ℝ)..T, (1 + c₀ * s) ^ m := by
    rw [integral_bernV]
    dsimp [G] at hGT
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [← hGT]
    field_simp [hm1]
  have h1 : ∫ s in (0 : ℝ)..T, (s - T) * (bernV a m s - (1 + c₀ * s) ^ m) ≥ 0 := by
    have h0 : ∫ s in (0 : ℝ)..T, (0 : ℝ) ≤
        ∫ s in (0 : ℝ)..T, (s - T) * (bernV a m s - (1 + c₀ * s) ^ m) :=
      intervalIntegral.integral_mono_on hT0
        (continuous_const.intervalIntegrable 0 T)
        (hcont_diff.intervalIntegrable 0 T)
        (fun s hs => by
          have hle' := hle s ⟨hs.1, hs.2.trans hT1⟩
          nlinarith [hs.2])
    simpa using h0
  have h2 : ∫ s in T..1, (s - T) * bernV a m s ≥ 0 := by
    have h0 : ∫ s in T..1, (0 : ℝ) ≤ ∫ s in T..1, (s - T) * bernV a m s :=
      intervalIntegral.integral_mono_on hT1
        (continuous_const.intervalIntegrable T 1)
        (hcont_sTV.intervalIntegrable T 1)
        (fun s hs => by
          have hnn := bernV_nonneg a m ha (hT0.trans hs.1) hs.2
          nlinarith [hs.1])
    simpa using h0
  have hsplit_V : (∫ s in (0 : ℝ)..1, (s - T) * bernV a m s) =
      (∫ s in (0 : ℝ)..T, (s - T) * bernV a m s) + ∫ s in T..1, (s - T) * bernV a m s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_sTV.intervalIntegrable 0 T)
      (hcont_sTV.intervalIntegrable T 1)).symm
  have h1' : ∫ s in (0 : ℝ)..T, (s - T) * (1 + c₀ * s) ^ m ≤
      ∫ s in (0 : ℝ)..T, (s - T) * bernV a m s := by
    have hsub : (fun s : ℝ => (s - T) * (bernV a m s - (1 + c₀ * s) ^ m)) =
        fun s : ℝ => (s - T) * bernV a m s - (s - T) * (1 + c₀ * s) ^ m := by ext s; ring
    rw [hsub, intervalIntegral.integral_sub
      (hcont_sTV.intervalIntegrable 0 T)
      ((by fun_prop : Continuous (fun s : ℝ => (s - T) * (1 + c₀ * s) ^ m)).intervalIntegrable 0 T)] at h1
    linarith
  have hcomb : ∫ s in (0 : ℝ)..T, (s - T) * (1 + c₀ * s) ^ m ≤
      ∫ s in (0 : ℝ)..1, (s - T) * bernV a m s := by linarith
  have hexp1 : ∫ s in (0 : ℝ)..1, (s - T) * bernV a m s =
      (∫ s in (0 : ℝ)..1, s * bernV a m s) - T * ∫ s in (0 : ℝ)..1, bernV a m s := by
    have hfun : (fun s : ℝ => (s - T) * bernV a m s) =
        fun s : ℝ => s * bernV a m s - T * bernV a m s := by ext s; ring
    rw [hfun, intervalIntegral.integral_sub
      (hcont_sV.intervalIntegrable 0 1)
      (hcont_TV.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul]
  have hexp2 : ∫ s in (0 : ℝ)..T, (s - T) * (1 + c₀ * s) ^ m =
      (∫ s in (0 : ℝ)..T, s * (1 + c₀ * s) ^ m) - T * ∫ s in (0 : ℝ)..T, (1 + c₀ * s) ^ m := by
    have hfun : (fun s : ℝ => (s - T) * (1 + c₀ * s) ^ m) =
        fun s : ℝ => s * (1 + c₀ * s) ^ m - T * (1 + c₀ * s) ^ m := by ext s; ring
    rw [hfun, intervalIntegral.integral_sub
      ((by fun_prop : Continuous (fun s : ℝ => s * (1 + c₀ * s) ^ m)).intervalIntegrable 0 T)
      ((by fun_prop : Continuous (fun s : ℝ => T * (1 + c₀ * s) ^ m)).intervalIntegrable 0 T),
      intervalIntegral.integral_const_mul]
  rw [hexp1, hexp2, hint_V_eq] at hcomb
  have hM_int : ∫ s in (0 : ℝ)..T, s * (1 + c₀ * s) ^ m ≤ ∫ s in (0 : ℝ)..1, s * bernV a m s := by
    linarith
  have hM_eval := integral_mul_one_add_mul_pow m c₀ T (ne_of_gt hc₀)
  have hpow_eq : (1 + c₀ * T) ^ (m + 1) = 1 + c₀ * sumS a m := by
    rw [hG_formula] at hGT
    have hc_ne : c₀ ≠ 0 := ne_of_gt hc₀
    have := (div_eq_iff hc_ne).mp hGT
    linarith
  have h1cT_pos : 0 < 1 + c₀ * T := by nlinarith
  have h1X_pos : 0 < 1 + c₀ * sumS a m := by nlinarith
  have hlog_le : Real.log (1 + c₀ * sumS a m) ≤ ((m + 1 : ℕ) : ℝ) * (c₀ * T) := by
    have hlog_pow : Real.log (1 + c₀ * sumS a m) = ((m + 1 : ℕ) : ℝ) * Real.log (1 + c₀ * T) := by
      rw [← hpow_eq, Real.log_pow]
    rw [hlog_pow]
    have hle_t : Real.log (1 + c₀ * T) ≤ c₀ * T := by
      simpa using Real.log_le_sub_one_of_pos h1cT_pos
    have hm1 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have hscale : c₀ ^ 2 * ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) *
      (∫ s in (0 : ℝ)..T, s * (1 + c₀ * s) ^ m) ≤ c₀ ^ 2 * sumM a m := by
    have hpos : (0 : ℝ) < c₀ ^ 2 * ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hM_int hpos.le
    rw [integral_mul_bernV] at hmul
    have hm12 : ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hrhs : c₀ ^ 2 * ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) *
        (sumM a m / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))) = c₀ ^ 2 * sumM a m := by
      field_simp [hm12]
    linarith
  rw [hM_eval, hpow_eq] at hscale
  nlinarith

end ConcavityBounds

section ThreeRegimeBound

private lemma log_eleven_thirds_gt : (1.2992 : ℝ) < Real.log (11 / 3 : ℝ) := by
  let P : ℝ → ℝ := fun t =>
    2 * ∑ k ∈ Finset.range 7, t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)
  let f : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - P t
  have hf_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (4 / 7),
      HasDerivAt f (2 / (1 - t ^ 2) - 2 * ∑ k ∈ Finset.range 7, t ^ (2 * k)) t := by
    intro t ht
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have ht2 : 0 < 1 - t := by linarith [ht.2]
    have ht12 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have hlog : HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x))) (2 / (1 - t ^ 2)) t := by
      have hq : HasDerivAt (fun x : ℝ => (1 + x) / (1 - x)) (2 / (1 - t) ^ 2) t :=
        (((hasDerivAt_id' t).const_add 1).div ((hasDerivAt_id' t).const_sub 1) (ne_of_gt ht2)).congr_deriv
          (by ring)
      exact (hq.log (ne_of_gt (div_pos ht1 ht2))).congr_deriv (by
        field_simp [ne_of_gt ht1, ne_of_gt ht2, ht12]
        ring)
    have hP : HasDerivAt P (2 * ∑ k ∈ Finset.range 7, t ^ (2 * k)) t := by
      dsimp [P]
      have hterm : ∀ k ∈ Finset.range 7,
          HasDerivAt (fun x : ℝ => x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) (t ^ (2 * k)) t := by
        intro k _
        have hd := (hasDerivAt_pow (2 * k + 1) t).div_const ((2 * k + 1 : ℕ) : ℝ)
        have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        exact hd.congr_deriv (by simp only [Nat.add_sub_cancel]; field_simp [hne])
      have hsum' : HasDerivAt (fun x : ℝ => ∑ k ∈ Finset.range 7,
          x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) (∑ k ∈ Finset.range 7, t ^ (2 * k)) t :=
        (HasDerivAt.sum hterm).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x => by simp [Finset.sum_apply])
      exact hsum'.const_mul 2
    exact (hlog.sub hP).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by rfl)
  have hf_mono : MonotoneOn f (Set.Icc (0 : ℝ) (4 / 7)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (4 / 7))
    · refine ContinuousOn.sub ?_ (by fun_prop)
      refine ContinuousOn.log ?_ (fun t ht => by
        have : 0 < 1 + t := by linarith [ht.1]
        have : 0 < 1 - t := by linarith [ht.2]
        positivity)
      exact (continuous_const.add continuous_id).continuousOn.div
        (continuous_const.sub continuous_id).continuousOn (fun t ht => by linarith [ht.2])
    · intro t ht
      rw [interior_Icc] at ht
      exact (hf_deriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hf_deriv t ht).deriv]
      have hgeom : (1 - t ^ 2) * (∑ k ∈ Finset.range 7, t ^ (2 * k)) = 1 - t ^ 14 := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        ring
      have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hpow14 : 0 ≤ t ^ 14 := by positivity
      have hdiff : 2 / (1 - t ^ 2) - 2 * ∑ k ∈ Finset.range 7, t ^ (2 * k) =
          2 * t ^ 14 / (1 - t ^ 2) := by
        field_simp [ne_of_gt hden]
        linarith [hgeom]
      rw [hdiff]
      positivity
  have hf0 : f 0 = 0 := by
    simp [f, P]
  have hge := hf_mono (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 4 / 7)
  rw [hf0] at hge
  have harg : (1 + (4 / 7 : ℝ)) / (1 - (4 / 7 : ℝ)) = 11 / 3 := by norm_num
  have hPval : (1.2992 : ℝ) < P (4 / 7) := by
    simp only [P, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
  dsimp [f] at hge
  rw [harg] at hge
  linarith

private theorem three_sumS_le_eight_sumS {a b : ℕ → ℝ} {m : ℕ} (hm : 2 ≤ m)
    (ha1 : a 1 = 1) (hb1 : b 1 = 1)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (ha_zero : ∀ k, m < k → a k = 0)
    (ha23 : a 2 ≤ 1 + a 3)
    (hE : sumM a m - sumS a m ≤ sumM b m + sumS b m)
    (hconc : ConcaveOn ℝ (Set.Icc (-1 : ℝ) 1)
      (fun s => if 0 ≤ s then (bernV a m s) ^ ((m : ℝ)⁻¹) else (bernV b m (-s)) ^ ((m : ℝ)⁻¹))) :
    3 * sumS a m ≤ 8 * sumS b m := by
  have hconc_a := concave_a_of_W hconc
  have hconc_b := concave_b_of_W hm ha1 hb1 hconc
  have hMb : sumM b m ≤ (sumS b m) ^ 2 := sumM_le_sumS_sq hm hb1 hb hconc_b
  have hSb_ge1 : 1 ≤ sumS b m := by
    unfold sumS
    calc (1 : ℝ) = b (0 + 1) := by simp [hb1]
      _ ≤ ∑ j ∈ Finset.range m, b (j + 1) :=
        Finset.single_le_sum (fun j _ => hb (j + 1)) (Finset.mem_range.mpr (by omega))
  have hSb_pos : 0 < sumS b m := by linarith
  -- Regime 1: sumS b m <= 2
  by_cases hR1 : sumS b m ≤ 2
  · have hlin : 3 * sumS a m ≤ 4 + 2 * (sumM a m - sumS a m) := by
      -- 3 a_1 + 3 a_2 + 3 a_3 + 3 sum_{k>=4} a_k <= 3 + 1 + 2 a_2 + 4 a_3 + sum_{k>=4} 2(k-1) a_k
      -- Wait: 2*(sumM a - sumS a) + (1 + a_3 - a_2) + 3*a_1 = 4 + sum_{j>=0} c_j a_{j+1}
      have hterm : ∀ j ∈ Finset.range m,
          3 * a (j + 1) ≤ (2 * (j : ℝ)) * a (j + 1) +
            (if j = 0 then 3 * a 1 else if j = 1 then a 2 else if j = 2 then -a 3 else 0) := by
        intro j _
        rcases j with _ | _ | _ | k
        · simp [ha1]
        · simp; linarith
        · simp; linarith
        · have : 0 ≤ a (k + 3 + 1) := ha _
          have hk : (3 : ℝ) ≤ (k + 3 : ℕ) := by exact_mod_cast (by omega : 3 ≤ k + 3)
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.reduceEqDiff, add_zero]
          nlinarith
      have hsum := Finset.sum_le_sum hterm
      rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
      have hM_sub_S : ∑ j ∈ Finset.range m, (2 * (j : ℝ)) * a (j + 1) =
          2 * (sumM a m - sumS a m) := by
        unfold sumM sumS
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        push_cast
        ring
      have hcorr : ∑ j ∈ Finset.range m,
          (if j = 0 then 3 * a 1 else if j = 1 then a 2 else if j = 2 then -a 3 else 0) ≤ 4 := by
        have h0m : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
        have h1m : 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
        by_cases hm3 : 3 ≤ m
        · have h2m : 2 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
          have hval : ∑ j ∈ Finset.range m,
              (if j = 0 then 3 * a 1 else if j = 1 then a 2 else if j = 2 then -a 3 else 0) =
              3 * a 1 + a 2 - a 3 := by
            rw [← Finset.add_sum_erase _ _ h0m]
            simp only [↓reduceIte]
            have h1e : 1 ∈ (Finset.range m).erase 0 := Finset.mem_erase.mpr ⟨by omega, h1m⟩
            rw [← Finset.add_sum_erase _ _ h1e]
            simp only [one_ne_zero, ↓reduceIte]
            have h2e : 2 ∈ ((Finset.range m).erase 0).erase 1 :=
              Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, h2m⟩⟩
            rw [← Finset.add_sum_erase _ _ h2e]
            simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
            have hrest : ∑ j ∈ (((Finset.range m).erase 0).erase 1).erase 2,
                (if j = 0 then 3 * a 1 else if j = 1 then a 2 else if j = 2 then -a 3 else 0) = 0 := by
              apply Finset.sum_eq_zero
              intro j hj
              have hne2 : j ≠ 2 := (Finset.mem_erase.mp hj).1
              have hne1 : j ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
              have hne0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1
              simp [hne0, hne1, hne2]
            rw [hrest, add_zero]
            ring
          rw [hval, ha1]
          linarith
        · have hm2 : m = 2 := by omega
          subst hm2
          have ha3 : a 3 = 0 := ha_zero 3 (by omega)
          have hval : ∑ j ∈ Finset.range 2,
              (if j = 0 then 3 * a 1 else if j = 1 then a 2 else if j = 2 then -a 3 else 0) =
              3 * a 1 + a 2 := by
            simp [Finset.sum_range_succ]
          rw [hval, ha1]
          linarith [ha23, ha3]
      change 3 * sumS a m ≤ _ at hsum
      linarith
    nlinarith
  -- Regime 2: 2 < sumS b m <= 3.345
  push Not at hR1
  have ha2_le : a 2 - 1 ≤ 1 / sumS b m := a2_sub_one_le_inv_Sb hm ha1 hb1 hb hconc
  by_cases hR2 : sumS b m ≤ 3.345
  · have hlin2 : 3 * sumS a m ≤ 3 + (3 / 2) * (sumM a m - sumS a m) + (3 / 2) * a 2 := by
      have hterm : ∀ j ∈ Finset.range m,
          3 * a (j + 1) ≤ ((3 / 2 : ℝ) * (j : ℝ)) * a (j + 1) +
            (if j = 0 then 3 * a 1 else if j = 1 then (3 / 2 : ℝ) * a 2 else 0) := by
        intro j _
        rcases j with _ | _ | k
        · simp [ha1]
        · simp; linarith
        · have : 0 ≤ a (k + 2 + 1) := ha _
          have hk : (2 : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.reduceEqDiff, add_zero]
          nlinarith
      have hsum := Finset.sum_le_sum hterm
      rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
      have hM_sub_S : ∑ j ∈ Finset.range m, ((3 / 2 : ℝ) * (j : ℝ)) * a (j + 1) =
          (3 / 2 : ℝ) * (sumM a m - sumS a m) := by
        unfold sumM sumS
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        push_cast
        ring
      have h0m : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      have h1m : 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      have hcorr : ∑ j ∈ Finset.range m,
          (if j = 0 then 3 * a 1 else if j = 1 then (3 / 2 : ℝ) * a 2 else 0) =
          3 * a 1 + (3 / 2 : ℝ) * a 2 := by
        rw [← Finset.add_sum_erase _ _ h0m]
        simp only [↓reduceIte]
        have h1e : 1 ∈ (Finset.range m).erase 0 := Finset.mem_erase.mpr ⟨by omega, h1m⟩
        rw [← Finset.add_sum_erase _ _ h1e]
        simp only [one_ne_zero, ↓reduceIte]
        have hrest : ∑ j ∈ ((Finset.range m).erase 0).erase 1,
            (if j = 0 then 3 * a 1 else if j = 1 then (3 / 2 : ℝ) * a 2 else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hne1 : j ≠ 1 := (Finset.mem_erase.mp hj).1
          have hne0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [hne0, hne1]
        rw [hrest, add_zero]
      rw [hM_sub_S, hcorr, ha1, mul_one] at hsum
      change 3 * sumS a m ≤ _ at hsum
      linarith
    have hpoly : 3 + (3 / 2 : ℝ) * ((sumS b m) ^ 2 + sumS b m) +
        (3 / 2 : ℝ) * (1 + 1 / sumS b m) ≤ 8 * sumS b m := by
      have hmul : (3 + (3 / 2 : ℝ) * ((sumS b m) ^ 2 + sumS b m) +
          (3 / 2 : ℝ) * (1 + 1 / sumS b m)) * sumS b m ≤ (8 * sumS b m) * sumS b m := by
        have h1 : (1 / sumS b m) * sumS b m = 1 := one_div_mul_cancel (ne_of_gt hSb_pos)
        have h2 : (3 + (3 / 2 : ℝ) * ((sumS b m) ^ 2 + sumS b m) +
            (3 / 2 : ℝ) * (1 + 1 / sumS b m)) * sumS b m =
            (9 / 2 : ℝ) * sumS b m + (3 / 2 : ℝ) * (sumS b m) ^ 3 +
              (3 / 2 : ℝ) * (sumS b m) ^ 2 + 3 / 2 := by
          calc _ = (9 / 2 : ℝ) * sumS b m + (3 / 2 : ℝ) * (sumS b m) ^ 3 +
                (3 / 2 : ℝ) * (sumS b m) ^ 2 + (3 / 2 : ℝ) * ((1 / sumS b m) * sumS b m) := by ring
            _ = _ := by rw [h1]; ring
        rw [h2]
        have hfac : 3 * (sumS b m) ^ 3 - 13 * (sumS b m) ^ 2 + 9 * sumS b m + 3 =
            (sumS b m - 3.345) * (3 * (sumS b m) ^ 2 - 2.965 * sumS b m - 0.917925) - 0.070459125 := by
          ring
        have hquad : 0 < 3 * (sumS b m) ^ 2 - 2.965 * sumS b m - 0.917925 := by nlinarith
        nlinarith
      exact le_of_mul_le_mul_right hmul hSb_pos
    nlinarith
  -- Regime 3: 3.345 < sumS b m
  push Not at hR2
  by_contra hlt
  push Not at hlt
  let c₀ : ℝ := 1 / sumS b m
  have hc₀_pos : 0 < c₀ := by positivity
  have hle_Va : ∀ s ∈ Set.Icc (0 : ℝ) 1, bernV a m s ≤ (1 + c₀ * s) ^ m := by
    intro s hs
    have ht := concave_le_tangent hconc_a (hasDerivAt_bernV_rpow_zero a hm ha1) hs.1 hs.2
    rw [bernV_zero a (by omega) ha1, Real.one_rpow] at ht
    have h1 : (bernV a m s) ^ ((m : ℝ)⁻¹) ≤ 1 + c₀ * s := by nlinarith [hs.1, ha2_le]
    have hnn_V := bernV_nonneg a m ha hs.1 hs.2
    have hnn_rpow : 0 ≤ (bernV a m s) ^ ((m : ℝ)⁻¹) := Real.rpow_nonneg hnn_V _
    have hpow := pow_le_pow_left₀ hnn_rpow h1 m
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have hcancel : ((bernV a m s) ^ ((m : ℝ)⁻¹)) ^ m = bernV a m s := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnn_V, inv_mul_cancel₀ hm_ne, Real.rpow_one]
    rwa [hcancel] at hpow
  have hbath := bathtub_lower_bound hm ha hc₀_pos hle_Va
  let r : ℝ := sumS a m / sumS b m
  have hr_gt : (8 / 3 : ℝ) < r := by
    dsimp [r]; rw [div_lt_div_iff₀ (by norm_num) hSb_pos]; linarith
  have hX_eq : c₀ * sumS a m = r := by
    dsimp [c₀, r]; ring
  rw [hX_eq] at hbath
  -- Show (1 + r) * log (1 + r) - r - r * c0 > (11/3) * log (11/3) - 8/3 - (8/3) * c0
  have hmono_phi : ∀ x : ℝ, (8 / 3 : ℝ) ≤ x →
      (1 + (8 / 3 : ℝ)) * Real.log (1 + (8 / 3 : ℝ)) - (8 / 3 : ℝ) - (8 / 3 : ℝ) * c₀ ≤
      (1 + x) * Real.log (1 + x) - x - x * c₀ := by
    intro x hx
    let phi : ℝ → ℝ := fun u => (1 + u) * Real.log (1 + u) - u - u * c₀
    have hphi_deriv : ∀ u ∈ Set.Ioi (8 / 3 : ℝ), HasDerivAt phi (Real.log (1 + u) - c₀) u := by
      intro u hu
      have hu1 : 0 < 1 + u := by linarith [Set.mem_Ioi.mp hu]
      have h1 : HasDerivAt (fun v : ℝ => 1 + v) 1 u := (hasDerivAt_id' u).const_add 1
      have h2 := h1.mul (h1.log (ne_of_gt hu1))
      have h3 := (h2.sub (hasDerivAt_id' u)).sub ((hasDerivAt_id' u).mul_const c₀)
      have hne : 1 + u ≠ 0 := ne_of_gt hu1
      exact (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => by
        simp [phi])).congr_deriv (by field_simp [hne]; ring)
    have hmono : MonotoneOn phi (Set.Ici (8 / 3 : ℝ)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici (8 / 3 : ℝ))
      · refine ContinuousOn.sub (ContinuousOn.sub ?_ continuousOn_id) (by fun_prop)
        exact (continuous_const.add continuous_id).continuousOn.mul
          (ContinuousOn.log (continuous_const.add continuous_id).continuousOn
            (fun u hu => by linarith [Set.mem_Ici.mp hu]))
      · intro u hu
        rw [interior_Ici] at hu
        exact (hphi_deriv u hu).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Ici] at hu
        rw [(hphi_deriv u hu).deriv]
        have hlog_ge : Real.log (11 / 3 : ℝ) ≤ Real.log (1 + u) :=
          Real.log_le_log (by norm_num) (by linarith [Set.mem_Ioi.mp hu])
        have hc0_lt : c₀ < 1 / 3.345 := by
          dsimp [c₀]; exact one_div_lt_one_div_of_lt (by norm_num) hR2
        linarith [log_eleven_thirds_gt]
    exact hmono (Set.mem_Ici.mpr le_rfl) hx hx
  have hphi_le := hmono_phi r hr_gt.le
  have hupper : c₀ ^ 2 * sumM a m - r * c₀ ≤ 1 + c₀ := by
    have h1 : c₀ ^ 2 * (sumM a m - sumS a m) ≤ c₀ ^ 2 * (sumM b m + sumS b m) :=
      mul_le_mul_of_nonneg_left hE (sq_nonneg c₀)
    have h2 : c₀ ^ 2 * (sumM b m + sumS b m) ≤ c₀ ^ 2 * ((sumS b m) ^ 2 + sumS b m) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg c₀)
    have h3 : c₀ ^ 2 * ((sumS b m) ^ 2 + sumS b m) = 1 + c₀ := by
      dsimp [c₀]; field_simp [ne_of_gt hSb_pos]
    have h4 : c₀ ^ 2 * (sumM a m - sumS a m) = c₀ ^ 2 * sumM a m - r * c₀ := by
      dsimp [c₀, r]; field_simp [ne_of_gt hSb_pos]
    linarith
  have h11 : (1 + (8 / 3 : ℝ)) = 11 / 3 := by norm_num
  rw [h11] at hphi_le
  have hc0_lt : c₀ < 1 / 3.345 := by
    dsimp [c₀]; exact one_div_lt_one_div_of_lt (by norm_num) hR2
  linarith [log_eleven_thirds_gt]

end ThreeRegimeBound

private lemma bernV_one (c : ℕ → ℝ) (m : ℕ) : bernV c m 1 = 0 := by
  unfold bernV
  apply Finset.sum_eq_zero
  intro j hj
  have hjm : j < m := Finset.mem_range.mp hj
  have hne : m - j ≠ 0 := by omega
  simp [zero_pow hne]

section Boxes

private structure Box (m : ℕ) where
  lo : Fin m → ℝ
  hi : Fin m → ℝ
  h : ∀ i, lo i < hi i

private def Box.set {m : ℕ} (Q : Box m) : Set (Fin m → ℝ) :=
  Set.univ.pi (fun i => Set.Icc (Q.lo i) (Q.hi i))

private def Box.openSet {m : ℕ} (Q : Box m) : Set (Fin m → ℝ) :=
  Set.univ.pi (fun i => Set.Ioo (Q.lo i) (Q.hi i))

private def Box.vol {m : ℕ} (Q : Box m) : ℝ :=
  ∏ i : Fin m, (Q.hi i - Q.lo i)

private lemma Box.vol_pos {m : ℕ} (Q : Box m) : 0 < Q.vol :=
  Finset.prod_pos (fun i _ => sub_pos.mpr (Q.h i))

private lemma Box.openSet_subset_set {m : ℕ} (Q : Box m) : Q.openSet ⊆ Q.set :=
  fun _ hx i hi => Set.Ioo_subset_Icc_self (hx i hi)

private lemma Box.isCompact_set {m : ℕ} (Q : Box m) : IsCompact Q.set :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

private lemma Box.isOpen_openSet {m : ℕ} (Q : Box m) : IsOpen Q.openSet :=
  isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)

private lemma Box.volume_set {m : ℕ} (Q : Box m) :
    volume Q.set = ENNReal.ofReal Q.vol := by
  unfold Box.set Box.vol
  rw [MeasureTheory.volume_pi_pi]
  simp_rw [Real.volume_Icc]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => sub_nonneg.mpr (Q.h i).le)]

private lemma Box.volume_openSet {m : ℕ} (Q : Box m) :
    volume Q.openSet = ENNReal.ofReal Q.vol := by
  unfold Box.openSet Box.vol
  rw [MeasureTheory.volume_pi_pi]
  simp_rw [Real.volume_Ioo]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => sub_nonneg.mpr (Q.h i).le)]

private lemma Box.volume_set_diff_openSet {m : ℕ} (Q : Box m) :
    volume (Q.set \ Q.openSet) = 0 := by
  have hsub : Q.openSet ⊆ Q.set := Q.openSet_subset_set
  have hfin : volume Q.openSet ≠ ⊤ := by
    rw [Q.volume_openSet]; exact ENNReal.ofReal_ne_top
  rw [measure_sdiff hsub Q.isOpen_openSet.measurableSet.nullMeasurableSet hfin,
    Q.volume_set, Q.volume_openSet, tsub_self]

private def Box.add {m : ℕ} (P Q : Box m) : Box m where
  lo i := P.lo i + Q.lo i
  hi i := P.hi i + Q.hi i
  h i := add_lt_add (P.h i) (Q.h i)

private lemma Box.add_set_subset {m : ℕ} (P Q : Box m) :
    (P.add Q).set ⊆ P.set + Q.set := by
  intro z hz
  have hlen : ∀ i, 0 < (P.hi i - P.lo i) + (Q.hi i - Q.lo i) :=
    fun i => add_pos (sub_pos.mpr (P.h i)) (sub_pos.mpr (Q.h i))
  let t : Fin m → ℝ := fun i =>
    (z i - (P.lo i + Q.lo i)) / ((P.hi i - P.lo i) + (Q.hi i - Q.lo i))
  have ht0 : ∀ i, 0 ≤ t i := fun i =>
    div_nonneg (sub_nonneg.mpr (hz i (Set.mem_univ i)).1) (hlen i).le
  have ht1 : ∀ i, t i ≤ 1 := fun i => by
    rw [div_le_one (hlen i)]
    have hzu := (hz i (Set.mem_univ i)).2
    dsimp [Box.add] at hzu
    linarith
  let x : Fin m → ℝ := fun i => P.lo i + t i * (P.hi i - P.lo i)
  let y : Fin m → ℝ := fun i => Q.lo i + t i * (Q.hi i - Q.lo i)
  refine ⟨x, ?_, y, ?_, ?_⟩
  · intro i _
    have hp : 0 < P.hi i - P.lo i := sub_pos.mpr (P.h i)
    exact ⟨by nlinarith [ht0 i], by nlinarith [ht1 i]⟩
  · intro i _
    have hq : 0 < Q.hi i - Q.lo i := sub_pos.mpr (Q.h i)
    exact ⟨by nlinarith [ht0 i], by nlinarith [ht1 i]⟩
  · ext i
    dsimp [x, y, t]
    have hne : (P.hi i - P.lo i) + (Q.hi i - Q.lo i) ≠ 0 := ne_of_gt (hlen i)
    field_simp [hne]
    ring

private lemma brunn_minkowski_two_boxes {m : ℕ} (hm : 1 ≤ m) (P Q : Box m) :
    (P.vol ^ ((m : ℝ)⁻¹) + Q.vol ^ ((m : ℝ)⁻¹)) ^ m ≤ (P.add Q).vol := by
  have hP : 0 < P.vol := P.vol_pos
  have hQ : 0 < Q.vol := Q.vol_pos
  have hPQ : 0 < (P.add Q).vol := (P.add Q).vol_pos
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  let a : Fin m → ℝ := fun i => P.hi i - P.lo i
  let b : Fin m → ℝ := fun i => Q.hi i - Q.lo i
  have ha : ∀ i, 0 < a i := fun i => sub_pos.mpr (P.h i)
  have hb : ∀ i, 0 < b i := fun i => sub_pos.mpr (Q.h i)
  have hPQ_eq : (P.add Q).vol = ∏ i : Fin m, (a i + b i) := by
    unfold Box.vol Box.add
    apply Finset.prod_congr rfl
    intro i _; dsimp [a, b]; ring
  have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin m)), (m : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hm_ne]
  have ham1 : ∏ i : Fin m, (a i / (a i + b i)) ^ ((m : ℝ)⁻¹) ≤
      ∑ i : Fin m, (m : ℝ)⁻¹ * (a i / (a i + b i)) :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (m : ℝ)⁻¹)
      (fun i => a i / (a i + b i)) (fun _ _ => by positivity) hw_sum
      (fun i _ => div_nonneg (ha i).le (add_pos (ha i) (hb i)).le)
  have ham2 : ∏ i : Fin m, (b i / (a i + b i)) ^ ((m : ℝ)⁻¹) ≤
      ∑ i : Fin m, (m : ℝ)⁻¹ * (b i / (a i + b i)) :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (m : ℝ)⁻¹)
      (fun i => b i / (a i + b i)) (fun _ _ => by positivity) hw_sum
      (fun i _ => div_nonneg (hb i).le (add_pos (ha i) (hb i)).le)
  have hprod1 : ∏ i : Fin m, (a i / (a i + b i)) ^ ((m : ℝ)⁻¹) =
      P.vol ^ ((m : ℝ)⁻¹) / (P.add Q).vol ^ ((m : ℝ)⁻¹) := by
    have h1 := Real.finsetProd_rpow Finset.univ (fun i : Fin m => a i / (a i + b i))
      (fun i _ => div_nonneg (ha i).le (add_pos (ha i) (hb i)).le) ((m : ℝ)⁻¹)
    rw [h1, Finset.prod_div_distrib, ← hPQ_eq]
    exact Real.div_rpow hP.le hPQ.le ((m : ℝ)⁻¹)
  have hprod2 : ∏ i : Fin m, (b i / (a i + b i)) ^ ((m : ℝ)⁻¹) =
      Q.vol ^ ((m : ℝ)⁻¹) / (P.add Q).vol ^ ((m : ℝ)⁻¹) := by
    have h1 := Real.finsetProd_rpow Finset.univ (fun i : Fin m => b i / (a i + b i))
      (fun i _ => div_nonneg (hb i).le (add_pos (ha i) (hb i)).le) ((m : ℝ)⁻¹)
    rw [h1, Finset.prod_div_distrib, ← hPQ_eq]
    exact Real.div_rpow hQ.le hPQ.le ((m : ℝ)⁻¹)
  have hsum_one : (∑ i : Fin m, (m : ℝ)⁻¹ * (a i / (a i + b i))) +
      (∑ i : Fin m, (m : ℝ)⁻¹ * (b i / (a i + b i))) = 1 := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ i : Fin m,
        (m : ℝ)⁻¹ * (a i / (a i + b i)) + (m : ℝ)⁻¹ * (b i / (a i + b i)) = (m : ℝ)⁻¹ := by
      intro i
      have hne : a i + b i ≠ 0 := ne_of_gt (add_pos (ha i) (hb i))
      rw [← mul_add, ← add_div, div_self hne, mul_one]
    simp_rw [hterm]
    exact hw_sum
  have hdiv_le : P.vol ^ ((m : ℝ)⁻¹) / (P.add Q).vol ^ ((m : ℝ)⁻¹) +
      Q.vol ^ ((m : ℝ)⁻¹) / (P.add Q).vol ^ ((m : ℝ)⁻¹) ≤ 1 := by
    linarith [ham1, ham2, hprod1, hprod2, hsum_one]
  have hrpow_pos : 0 < (P.add Q).vol ^ ((m : ℝ)⁻¹) := Real.rpow_pos_of_pos hPQ _
  have hsum_le : P.vol ^ ((m : ℝ)⁻¹) + Q.vol ^ ((m : ℝ)⁻¹) ≤ (P.add Q).vol ^ ((m : ℝ)⁻¹) := by
    rw [← add_div, div_le_one hrpow_pos] at hdiv_le
    exact hdiv_le
  have hnn : 0 ≤ P.vol ^ ((m : ℝ)⁻¹) + Q.vol ^ ((m : ℝ)⁻¹) := by positivity
  have hpow := pow_le_pow_left₀ hnn hsum_le m
  have hcancel : ((P.add Q).vol ^ ((m : ℝ)⁻¹)) ^ m = (P.add Q).vol := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hPQ.le, inv_mul_cancel₀ hm_ne, Real.rpow_one]
  rwa [hcancel] at hpow

private def unionSet {m : ℕ} (L : List (Box m)) : Set (Fin m → ℝ) :=
  ⋃ Q ∈ L, Q.set

private def unionOpen {m : ℕ} (L : List (Box m)) : Set (Fin m → ℝ) :=
  ⋃ Q ∈ L, Q.openSet

private def listVol {m : ℕ} (L : List (Box m)) : ℝ :=
  (L.map Box.vol).sum

private def DisjointInt {m : ℕ} (L : List (Box m)) : Prop :=
  L.Pairwise (fun P Q => Disjoint P.openSet Q.openSet)

private lemma listVol_nil {m : ℕ} : listVol ([] : List (Box m)) = 0 := rfl

private lemma listVol_cons {m : ℕ} (Q : Box m) (L : List (Box m)) :
    listVol (Q :: L) = Q.vol + listVol L := rfl

private lemma listVol_append {m : ℕ} (A B : List (Box m)) :
    listVol (A ++ B) = listVol A + listVol B := by
  simp [listVol, List.map_append, List.sum_append]

private lemma listVol_nonneg {m : ℕ} (L : List (Box m)) : 0 ≤ listVol L := by
  induction L with
  | nil => simp [listVol_nil]
  | cons Q L' ih =>
    rw [listVol_cons]
    linarith [Q.vol_pos]

private lemma listVol_pos_of_ne_nil {m : ℕ} {L : List (Box m)} (hL : L ≠ []) :
    0 < listVol L := by
  cases L with
  | nil => exact absurd rfl hL
  | cons Q L' =>
    rw [listVol_cons]
    linarith [Q.vol_pos, listVol_nonneg L']

private lemma isCompact_unionSet {m : ℕ} (L : List (Box m)) : IsCompact (unionSet L) := by
  induction L with
  | nil => simp [unionSet]
  | cons Q L' ih =>
    have heq : unionSet (Q :: L') = Q.set ∪ unionSet L' := by
      ext x; simp [unionSet]
    rw [heq]
    exact Q.isCompact_set.union ih

private lemma isOpen_unionOpen {m : ℕ} (L : List (Box m)) : IsOpen (unionOpen L) := by
  induction L with
  | nil => simp [unionOpen]
  | cons Q L' ih =>
    have heq : unionOpen (Q :: L') = Q.openSet ∪ unionOpen L' := by
      ext x; simp [unionOpen]
    rw [heq]
    exact Q.isOpen_openSet.union ih

private lemma unionOpen_subset_unionSet {m : ℕ} (L : List (Box m)) :
    unionOpen L ⊆ unionSet L := by
  intro x hx
  simp only [unionOpen, unionSet, Set.mem_iUnion] at hx ⊢
  rcases hx with ⟨Q, hQ, hxQ⟩
  exact ⟨Q, hQ, Q.openSet_subset_set hxQ⟩

private lemma volume_unionOpen {m : ℕ} {L : List (Box m)} (hD : DisjointInt L) :
    volume (unionOpen L) = ENNReal.ofReal (listVol L) := by
  induction L with
  | nil => simp [unionOpen, listVol]
  | cons Q L' ih =>
    rw [DisjointInt, List.pairwise_cons] at hD
    have heq : unionOpen (Q :: L') = Q.openSet ∪ unionOpen L' := by
      ext x; simp [unionOpen]
    have hdisj : Disjoint Q.openSet (unionOpen L') := by
      rw [Set.disjoint_left]
      intro x hxQ hxL
      simp only [unionOpen, Set.mem_iUnion] at hxL
      rcases hxL with ⟨R, hR, hxR⟩
      exact Set.disjoint_left.mp (hD.1 R hR) hxQ hxR
    rw [heq, measure_union hdisj (isOpen_unionOpen L').measurableSet, Q.volume_openSet, ih hD.2,
      listVol_cons, ENNReal.ofReal_add Q.vol_pos.le (listVol_nonneg L')]

private lemma volume_unionSet_diff_open_aux {m : ℕ} (L : List (Box m)) :
    volume (⋃ Q ∈ L, (Q.set \ Q.openSet)) = 0 := by
  induction L with
  | nil => simp
  | cons Q L' ih =>
    have heq : (⋃ R ∈ Q :: L', R.set \ R.openSet) =
        (Q.set \ Q.openSet) ∪ ⋃ R ∈ L', (R.set \ R.openSet) := by
      ext x; simp
    rw [heq]
    exact measure_union_null Q.volume_set_diff_openSet ih

private lemma volume_unionSet {m : ℕ} {L : List (Box m)} (hD : DisjointInt L) :
    volume (unionSet L) = ENNReal.ofReal (listVol L) := by
  have hdiff0 : volume (unionSet L \ unionOpen L) = 0 := by
    have hsub : unionSet L \ unionOpen L ⊆ ⋃ Q ∈ L, (Q.set \ Q.openSet) := by
      intro x ⟨hxS, hxO⟩
      simp only [unionSet, Set.mem_iUnion] at hxS
      rcases hxS with ⟨Q, hQ, hxQ⟩
      refine Set.mem_iUnion₂.mpr ⟨Q, hQ, hxQ, ?_⟩
      intro hxQo
      exact hxO (Set.mem_iUnion₂.mpr ⟨Q, hQ, hxQo⟩)
    exact measure_mono_null hsub (volume_unionSet_diff_open_aux L)
  have hsub := unionOpen_subset_unionSet L
  have h1 : volume (unionSet L) = volume (unionOpen L) + volume (unionSet L \ unionOpen L) := by
    have huni : unionOpen L ∪ (unionSet L \ unionOpen L) = unionSet L := Set.union_sdiff_cancel hsub
    conv_lhs => rw [← huni]
    exact measure_union disjoint_sdiff_self_right
      ((isCompact_unionSet L).measurableSet.diff (isOpen_unionOpen L).measurableSet)
  rw [h1, hdiff0, add_zero, volume_unionOpen hD]

private lemma exists_sep_coord {m : ℕ} {P Q : Box m} (hdisj : Disjoint P.openSet Q.openSet) :
    ∃ k : Fin m, P.hi k ≤ Q.lo k ∨ Q.hi k ≤ P.lo k := by
  by_contra h
  push Not at h
  let x : Fin m → ℝ := fun i => (max (P.lo i) (Q.lo i) + min (P.hi i) (Q.hi i)) / 2
  have hlt : ∀ i, max (P.lo i) (Q.lo i) < min (P.hi i) (Q.hi i) := by
    intro i
    have hi := h i
    exact lt_min (max_lt (P.h i) hi.1) (max_lt hi.2 (Q.h i))
  have hxP : x ∈ P.openSet := fun i _ => by
    have h1 := hlt i
    have h2 : P.lo i ≤ max (P.lo i) (Q.lo i) := le_max_left _ _
    have h3 : min (P.hi i) (Q.hi i) ≤ P.hi i := min_le_left _ _
    exact ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have hxQ : x ∈ Q.openSet := fun i _ => by
    have h1 := hlt i
    have h2 : Q.lo i ≤ max (P.lo i) (Q.lo i) := le_max_right _ _
    have h3 : min (P.hi i) (Q.hi i) ≤ Q.hi i := min_le_right _ _
    exact ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  exact Set.disjoint_left.mp hdisj hxP hxQ

private noncomputable def Box.leftSplit {m : ℕ} (R : Box m) (k : Fin m) (t : ℝ) : List (Box m) :=
  by classical
  exact
    if h1 : R.hi k ≤ t then [R]
    else if h2 : R.lo k < t then
      [{ lo := R.lo
         hi := Function.update R.hi k t
         h := fun i => by
           by_cases hik : i = k
           · subst hik; simp [h2]
           · simp [hik, R.h i] }]
    else []

private noncomputable def Box.rightSplit {m : ℕ} (R : Box m) (k : Fin m) (t : ℝ) : List (Box m) :=
  by classical
  exact
    if h1 : t ≤ R.lo k then [R]
    else if h2 : t < R.hi k then
      [{ lo := Function.update R.lo k t
         hi := R.hi
         h := fun i => by
           by_cases hik : i = k
           · subst hik; simp [h2]
           · simp [hik, R.h i] }]
    else []

private noncomputable def splitLeft {m : ℕ} (L : List (Box m)) (k : Fin m) (t : ℝ) : List (Box m) :=
  L.flatMap (fun R => R.leftSplit k t)

private noncomputable def splitRight {m : ℕ} (L : List (Box m)) (k : Fin m) (t : ℝ) : List (Box m) :=
  L.flatMap (fun R => R.rightSplit k t)

private lemma Box.leftSplit_length_le {m : ℕ} (R : Box m) (k : Fin m) (t : ℝ) :
    (R.leftSplit k t).length ≤ 1 := by
  classical
  unfold Box.leftSplit
  split_ifs <;> simp

private lemma Box.rightSplit_length_le {m : ℕ} (R : Box m) (k : Fin m) (t : ℝ) :
    (R.rightSplit k t).length ≤ 1 := by
  classical
  unfold Box.rightSplit
  split_ifs <;> simp

private lemma splitLeft_cons {m : ℕ} (R : Box m) (L : List (Box m)) (k : Fin m) (t : ℝ) :
    splitLeft (R :: L) k t = R.leftSplit k t ++ splitLeft L k t := rfl

private lemma splitRight_cons {m : ℕ} (R : Box m) (L : List (Box m)) (k : Fin m) (t : ℝ) :
    splitRight (R :: L) k t = R.rightSplit k t ++ splitRight L k t := rfl

private lemma splitLeft_length_le {m : ℕ} (L : List (Box m)) (k : Fin m) (t : ℝ) :
    (splitLeft L k t).length ≤ L.length := by
  induction L with
  | nil => simp [splitLeft]
  | cons R L' ih =>
    rw [splitLeft_cons, List.length_append, List.length_cons]
    have := R.leftSplit_length_le k t
    omega

private lemma splitRight_length_le {m : ℕ} (L : List (Box m)) (k : Fin m) (t : ℝ) :
    (splitRight L k t).length ≤ L.length := by
  induction L with
  | nil => simp [splitRight]
  | cons R L' ih =>
    rw [splitRight_cons, List.length_append, List.length_cons]
    have := R.rightSplit_length_le k t
    omega

private lemma splitLeft_length_lt {m : ℕ} {L : List (Box m)} {k : Fin m} {t : ℝ}
    {Q : Box m} (hQ : Q ∈ L) (hQt : t ≤ Q.lo k) :
    (splitLeft L k t).length < L.length := by
  induction L with
  | nil => simp at hQ
  | cons R L' ih =>
    rw [splitLeft_cons, List.length_append, List.length_cons]
    rcases List.mem_cons.mp hQ with rfl | hQ'
    · have h0 : (Q.leftSplit k t).length = 0 := by
        classical
        unfold Box.leftSplit
        have h1 : ¬ Q.hi k ≤ t := by linarith [Q.h k]
        have h2 : ¬ Q.lo k < t := not_lt.mpr hQt
        simp [h1, h2]
      have hle := splitLeft_length_le L' k t
      omega
    · have h1 := R.leftSplit_length_le k t
      have h2 := ih hQ'
      omega

private lemma splitRight_length_lt {m : ℕ} {L : List (Box m)} {k : Fin m} {t : ℝ}
    {P : Box m} (hP : P ∈ L) (hPt : P.hi k ≤ t) :
    (splitRight L k t).length < L.length := by
  induction L with
  | nil => simp at hP
  | cons R L' ih =>
    rw [splitRight_cons, List.length_append, List.length_cons]
    rcases List.mem_cons.mp hP with rfl | hP'
    · have h0 : (P.rightSplit k t).length = 0 := by
        classical
        unfold Box.rightSplit
        have h1 : ¬ t ≤ P.lo k := by linarith [P.h k]
        have h2 : ¬ t < P.hi k := not_lt.mpr hPt
        simp [h1, h2]
      have hle := splitRight_length_le L' k t
      omega
    · have h1 := R.rightSplit_length_le k t
      have h2 := ih hP'
      omega

private lemma Box.leftSplit_open_subset {m : ℕ} {R S : Box m} {k : Fin m} {t : ℝ}
    (hS : S ∈ R.leftSplit k t) : S.openSet ⊆ R.openSet ∧ S.set ⊆ R.set ∧ ∀ x ∈ S.set, x k ≤ t := by
  classical
  unfold Box.leftSplit at hS
  split_ifs at hS with h1 h2
  · simp only [List.mem_singleton] at hS; subst hS
    exact ⟨Set.Subset.rfl, Set.Subset.rfl, fun x hx => (hx k (Set.mem_univ k)).2.trans h1⟩
  · simp only [List.mem_singleton] at hS; subst hS
    refine ⟨?_, ?_, ?_⟩
    · intro x hx i _
      have hxi := hx i (Set.mem_univ i)
      by_cases hik : i = k
      · subst hik; simp only [Function.update_self] at hxi; exact ⟨hxi.1, hxi.2.trans (lt_of_not_ge h1)⟩
      · simp only [Function.update_of_ne hik] at hxi; exact hxi
    · intro x hx i _
      have hxi := hx i (Set.mem_univ i)
      by_cases hik : i = k
      · subst hik; simp only [Function.update_self] at hxi; exact ⟨hxi.1, hxi.2.trans (le_of_not_ge h1)⟩
      · simp only [Function.update_of_ne hik] at hxi; exact hxi
    · intro x hx
      have hxk := hx k (Set.mem_univ k)
      simp only [Function.update_self] at hxk
      exact hxk.2
  · simp at hS

private lemma Box.rightSplit_open_subset {m : ℕ} {R S : Box m} {k : Fin m} {t : ℝ}
    (hS : S ∈ R.rightSplit k t) : S.openSet ⊆ R.openSet ∧ S.set ⊆ R.set ∧ ∀ x ∈ S.set, t ≤ x k := by
  classical
  unfold Box.rightSplit at hS
  split_ifs at hS with h1 h2
  · simp only [List.mem_singleton] at hS; subst hS
    exact ⟨Set.Subset.rfl, Set.Subset.rfl, fun x hx => h1.trans (hx k (Set.mem_univ k)).1⟩
  · simp only [List.mem_singleton] at hS; subst hS
    refine ⟨?_, ?_, ?_⟩
    · intro x hx i _
      have hxi := hx i (Set.mem_univ i)
      by_cases hik : i = k
      · subst hik; simp only [Function.update_self] at hxi; exact ⟨(lt_of_not_ge h1).trans hxi.1, hxi.2⟩
      · simp only [Function.update_of_ne hik] at hxi; exact hxi
    · intro x hx i _
      have hxi := hx i (Set.mem_univ i)
      by_cases hik : i = k
      · subst hik; simp only [Function.update_self] at hxi; exact ⟨(le_of_not_ge h1).trans hxi.1, hxi.2⟩
      · simp only [Function.update_of_ne hik] at hxi; exact hxi
    · intro x hx
      have hxk := hx k (Set.mem_univ k)
      simp only [Function.update_self] at hxk
      exact hxk.1
  · simp at hS

private lemma disjointInt_splitLeft {m : ℕ} {L : List (Box m)} (hD : DisjointInt L)
    (k : Fin m) (t : ℝ) : DisjointInt (splitLeft L k t) := by
  induction L with
  | nil => simp [DisjointInt, splitLeft]
  | cons R L' ih =>
    rw [DisjointInt, List.pairwise_cons] at hD
    unfold DisjointInt splitLeft
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨?_, ih hD.2, ?_⟩
    · have hlen := R.leftSplit_length_le k t
      cases hR : R.leftSplit k t with
      | nil => simp
      | cons a l =>
        rw [hR] at hlen
        have hl : l = [] := by simpa using hlen
        subst hl; simp
    · intro S₁ hS₁ S₂ hS₂
      rw [List.mem_flatMap] at hS₂
      rcases hS₂ with ⟨R₂, hR₂, hS₂⟩
      exact (hD.1 R₂ hR₂).mono (Box.leftSplit_open_subset hS₁).1 (Box.leftSplit_open_subset hS₂).1

private lemma disjointInt_splitRight {m : ℕ} {L : List (Box m)} (hD : DisjointInt L)
    (k : Fin m) (t : ℝ) : DisjointInt (splitRight L k t) := by
  induction L with
  | nil => simp [DisjointInt, splitRight]
  | cons R L' ih =>
    rw [DisjointInt, List.pairwise_cons] at hD
    unfold DisjointInt splitRight
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨?_, ih hD.2, ?_⟩
    · have hlen := R.rightSplit_length_le k t
      cases hR : R.rightSplit k t with
      | nil => simp
      | cons a l =>
        rw [hR] at hlen
        have hl : l = [] := by simpa using hlen
        subst hl; simp
    · intro S₁ hS₁ S₂ hS₂
      rw [List.mem_flatMap] at hS₂
      rcases hS₂ with ⟨R₂, hR₂, hS₂⟩
      exact (hD.1 R₂ hR₂).mono (Box.rightSplit_open_subset hS₁).1 (Box.rightSplit_open_subset hS₂).1

private lemma Box.leftSplit_vol_formula {m : ℕ} (R : Box m) (k : Fin m) (t : ℝ) :
    listVol (R.leftSplit k t) =
      (min (R.hi k) (max (R.lo k) t) - R.lo k) * ∏ i ∈ Finset.univ.erase k, (R.hi i - R.lo i) := by
  classical
  have hprod : R.vol = (R.hi k - R.lo k) * ∏ i ∈ Finset.univ.erase k, (R.hi i - R.lo i) := by
    unfold Box.vol
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  unfold Box.leftSplit
  split_ifs with h1 h2
  · simp only [listVol, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [max_eq_right (le_trans (R.h k).le h1), min_eq_left h1, hprod]
  · simp only [listVol, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hlt : t < R.hi k := lt_of_not_ge h1
    rw [max_eq_right h2.le, min_eq_right hlt.le]
    unfold Box.vol
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  · simp only [listVol, List.map_nil, List.sum_nil]
    have hle : t ≤ R.lo k := le_of_not_gt h2
    rw [max_eq_left hle, min_eq_right (R.h k).le, sub_self, zero_mul]

private lemma Box.rightSplit_vol_formula {m : ℕ} (R : Box m) (k : Fin m) (t : ℝ) :
    listVol (R.rightSplit k t) =
      (R.hi k - min (R.hi k) (max (R.lo k) t)) * ∏ i ∈ Finset.univ.erase k, (R.hi i - R.lo i) := by
  classical
  have hprod : R.vol = (R.hi k - R.lo k) * ∏ i ∈ Finset.univ.erase k, (R.hi i - R.lo i) := by
    unfold Box.vol
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  unfold Box.rightSplit
  split_ifs with h1 h2
  · simp only [listVol, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [max_eq_left h1, min_eq_right (R.h k).le, hprod]
  · simp only [listVol, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hgt : R.lo k < t := lt_of_not_ge h1
    rw [max_eq_right hgt.le, min_eq_right h2.le]
    unfold Box.vol
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  · simp only [listVol, List.map_nil, List.sum_nil]
    have hle : R.hi k ≤ t := le_of_not_gt h2
    rw [max_eq_right (le_trans (R.h k).le hle), min_eq_left hle, sub_self, zero_mul]

private lemma listVol_splitLeft_add_splitRight {m : ℕ} (L : List (Box m)) (k : Fin m) (t : ℝ) :
    listVol (splitLeft L k t) + listVol (splitRight L k t) = listVol L := by
  induction L with
  | nil => simp [listVol, splitLeft, splitRight]
  | cons R L' ih =>
    rw [splitLeft_cons, splitRight_cons, listVol_append, listVol_append, listVol_cons]
    have hR : listVol (R.leftSplit k t) + listVol (R.rightSplit k t) = R.vol := by
      rw [R.leftSplit_vol_formula, R.rightSplit_vol_formula]
      have hprod : R.vol = (R.hi k - R.lo k) * ∏ i ∈ Finset.univ.erase k, (R.hi i - R.lo i) := by
        unfold Box.vol
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      rw [hprod]; ring
    linarith

private lemma continuous_listVol_splitLeft {m : ℕ} (L : List (Box m)) (k : Fin m) :
    Continuous (fun t : ℝ => listVol (splitLeft L k t)) := by
  induction L with
  | nil => simp [listVol, splitLeft]; exact continuous_const
  | cons R L' ih =>
    have hEq : (fun t : ℝ => listVol (splitLeft (R :: L') k t)) =
        fun t => listVol (R.leftSplit k t) + listVol (splitLeft L' k t) := by
      ext t; simp [listVol, splitLeft, List.map_append, List.sum_append]
    rw [hEq]
    refine Continuous.add ?_ ih
    have hR : (fun t : ℝ => listVol (R.leftSplit k t)) =
        fun t => (min (R.hi k) (max (R.lo k) t) - R.lo k) *
          ∏ i ∈ Finset.univ.erase k, (R.hi i - R.lo i) :=
      funext (fun t => R.leftSplit_vol_formula k t)
    rw [hR]
    exact (((continuous_const.min (continuous_const.max continuous_id)).sub continuous_const).mul
      continuous_const)

private lemma monotone_listVol_splitLeft {m : ℕ} (L : List (Box m)) (k : Fin m) :
    Monotone (fun t : ℝ => listVol (splitLeft L k t)) := by
  intro t₁ t₂ ht
  dsimp only
  induction L with
  | nil => simp [listVol, splitLeft]
  | cons S L' ih =>
    rw [splitLeft_cons, splitLeft_cons, listVol_append, listVol_append]
    have hS : listVol (S.leftSplit k t₁) ≤ listVol (S.leftSplit k t₂) := by
      rw [S.leftSplit_vol_formula, S.leftSplit_vol_formula]
      apply mul_le_mul_of_nonneg_right
      · have hmax : max (S.lo k) t₁ ≤ max (S.lo k) t₂ := max_le_max le_rfl ht
        linarith [min_le_min_left (S.hi k) hmax]
      · exact Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (S.h i).le)
    linarith

private lemma exists_vol_split_bounds {m : ℕ} (L : List (Box m)) (k : Fin m) :
    ∃ a b : ℝ, a ≤ b ∧ listVol (splitLeft L k a) = 0 ∧ listVol (splitLeft L k b) = listVol L := by
  induction L with
  | nil => exact ⟨0, 0, le_rfl, by simp [listVol, splitLeft], by simp [listVol, splitLeft]⟩
  | cons R L' ih =>
    obtain ⟨a', b', hab', ha', hb'⟩ := ih
    let a := min a' (R.lo k)
    let b := max b' (R.hi k)
    have hmon := monotone_listVol_splitLeft L' k
    have hle_tot : ∀ t, listVol (splitLeft L' k t) ≤ listVol L' := fun t => by
      have := listVol_splitLeft_add_splitRight L' k t
      linarith [listVol_nonneg (splitRight L' k t)]
    refine ⟨a, b, le_trans (min_le_left _ _) (le_trans hab' (le_max_left _ _)), ?_, ?_⟩
    · rw [splitLeft_cons, listVol_append]
      have hRa : listVol (R.leftSplit k a) = 0 := by
        rw [R.leftSplit_vol_formula, max_eq_left (min_le_right _ _), min_eq_right (R.h k).le]
        simp
      have hLa : listVol (splitLeft L' k a) = 0 :=
        le_antisymm ((hmon (min_le_left _ _)).trans ha'.le) (listVol_nonneg _)
      linarith
    · rw [splitLeft_cons, listVol_append, listVol_cons]
      have hRb : listVol (R.leftSplit k b) = R.vol := by
        rw [R.leftSplit_vol_formula, max_eq_right (le_trans (R.h k).le (le_max_right _ _)),
          min_eq_left (le_max_right _ _)]
        unfold Box.vol
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      have hLb : listVol (splitLeft L' k b) = listVol L' :=
        le_antisymm (hle_tot b) (hb'.symm.le.trans (hmon (le_max_left _ _)))
      linarith

private lemma volume_hyperplane_eq_zero {m : ℕ} (k : Fin m) (c : ℝ) :
    volume {z : Fin m → ℝ | z k = c} = 0 := by
  have heq : {z : Fin m → ℝ | z k = c} =
      Set.univ.pi (fun i : Fin m => if i = k then ({c} : Set ℝ) else Set.univ) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro hz i
      by_cases hik : i = k
      · subst hik; simp [hz]
      · simp [hik]
    · intro h
      have hk := h k
      simp at hk
      exact hk
  rw [heq, MeasureTheory.volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

private lemma brunn_minkowski_box_lists {m : ℕ} (hm : 1 ≤ m) :
    ∀ (N : ℕ) (L₁ L₂ : List (Box m)),
      L₁.length + L₂.length ≤ N →
      L₁ ≠ [] → L₂ ≠ [] → DisjointInt L₁ → DisjointInt L₂ →
      ((listVol L₁) ^ ((m : ℝ)⁻¹) + (listVol L₂) ^ ((m : ℝ)⁻¹)) ^ m ≤
        (volume (unionSet L₁ + unionSet L₂)).toReal := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro L₁ L₂ hlen hne₁ hne₂ hD₁ hD₂
    have hfin_tot : volume (unionSet L₁ + unionSet L₂) ≠ ⊤ :=
      ((isCompact_unionSet L₁).add (isCompact_unionSet L₂)).measure_lt_top.ne
    -- Base case: both length 1
    by_cases h1 : L₁.length ≤ 1 ∧ L₂.length ≤ 1
    · cases L₁ with
      | nil => exact absurd rfl hne₁
      | cons P t₁ =>
        cases L₂ with
        | nil => exact absurd rfl hne₂
        | cons Q t₂ =>
          have ht₁ : t₁ = [] := by simpa using h1.1
          have ht₂ : t₂ = [] := by simpa using h1.2
          subst ht₁; subst ht₂
          have hvol₁ : listVol [P] = P.vol := by simp [listVol]
          have hvol₂ : listVol [Q] = Q.vol := by simp [listVol]
          rw [hvol₁, hvol₂]
          have hsub : (P.add Q).set ⊆ unionSet [P] + unionSet [Q] := by
            have hu₁ : unionSet [P] = P.set := by ext x; simp [unionSet]
            have hu₂ : unionSet [Q] = Q.set := by ext x; simp [unionSet]
            rw [hu₁, hu₂]
            exact P.add_set_subset Q
          have hle_m : (P.add Q).vol ≤ (volume (unionSet [P] + unionSet [Q])).toReal := by
            have hmono : volume (P.add Q).set ≤ volume (unionSet [P] + unionSet [Q]) :=
              measure_mono hsub
            rw [(P.add Q).volume_set] at hmono
            have hto := ENNReal.toReal_mono hfin_tot hmono
            rwa [ENNReal.toReal_ofReal (P.add Q).vol_pos.le] at hto
          exact (brunn_minkowski_two_boxes hm P Q).trans hle_m
    · -- At least one list has length >= 2; handle L1.length >= 2 via a helper
      have hstep : ∀ (A B : List (Box m)),
          A.length + B.length ≤ N → 2 ≤ A.length → B ≠ [] →
          DisjointInt A → DisjointInt B →
          ((listVol A) ^ ((m : ℝ)⁻¹) + (listVol B) ^ ((m : ℝ)⁻¹)) ^ m ≤
            (volume (unionSet A + unionSet B)).toReal := by
        intro A B hAB hA2 hBne hDA hDB
        match A, hA2, hDA with
        | P :: Q :: rest, _, hDA =>
          have hPQ_disj : Disjoint P.openSet Q.openSet := by
            rw [DisjointInt, List.pairwise_cons] at hDA
            exact hDA.1 Q (List.mem_cons_self)
          obtain ⟨k, hsep⟩ := exists_sep_coord hPQ_disj
          -- Choose t separating P and Q
          obtain ⟨t, hP_side, hQ_side⟩ :
              ∃ t : ℝ, (∃ R ∈ P :: Q :: rest, R.hi k ≤ t) ∧ (∃ R ∈ P :: Q :: rest, t ≤ R.lo k) := by
            rcases hsep with hPQ | hQP
            · exact ⟨P.hi k, ⟨P, List.mem_cons_self, le_rfl⟩,
                ⟨Q, List.mem_cons_of_mem _ List.mem_cons_self, hPQ⟩⟩
            · exact ⟨Q.hi k, ⟨Q, List.mem_cons_of_mem _ List.mem_cons_self, le_rfl⟩,
                ⟨P, List.mem_cons_self, hQP⟩⟩
          let A' := P :: Q :: rest
          let A_L := splitLeft A' k t
          let A_R := splitRight A' k t
          have hAL_lt : A_L.length < A'.length := by
            rcases hQ_side with ⟨R, hR, hRt⟩
            exact splitLeft_length_lt hR hRt
          have hAR_lt : A_R.length < A'.length := by
            rcases hP_side with ⟨R, hR, hRt⟩
            exact splitRight_length_lt hR hRt
          have hAL_ne : A_L ≠ [] := by
            rcases hP_side with ⟨R, hR, hRt⟩
            intro hnil
            have hmem : R ∈ A_L := by
              rw [show A_L = A'.flatMap (fun S => S.leftSplit k t) from rfl, List.mem_flatMap]
              refine ⟨R, hR, ?_⟩
              classical
              simp [Box.leftSplit, hRt]
            rw [hnil] at hmem
            simp at hmem
          have hAR_ne : A_R ≠ [] := by
            rcases hQ_side with ⟨R, hR, hRt⟩
            intro hnil
            have hmem : R ∈ A_R := by
              rw [show A_R = A'.flatMap (fun S => S.rightSplit k t) from rfl, List.mem_flatMap]
              refine ⟨R, hR, ?_⟩
              classical
              simp [Box.rightSplit, hRt]
            rw [hnil] at hmem
            simp at hmem
          have hVA_pos : 0 < listVol A' := listVol_pos_of_ne_nil (by simp [A'])
          have hVAL_pos : 0 < listVol A_L := listVol_pos_of_ne_nil hAL_ne
          have hVAR_pos : 0 < listVol A_R := listVol_pos_of_ne_nil hAR_ne
          have hVA_sum : listVol A_L + listVol A_R = listVol A' :=
            listVol_splitLeft_add_splitRight A' k t
          let θ : ℝ := listVol A_L / listVol A'
          have hθ_pos : 0 < θ := div_pos hVAL_pos hVA_pos
          have hθ_lt1 : θ < 1 := by
            dsimp [θ]; rw [div_lt_one hVA_pos]; linarith
          have hVB_pos : 0 < listVol B := listVol_pos_of_ne_nil hBne
          obtain ⟨a, b, hab, ha0, hbB⟩ := exists_vol_split_bounds B k
          have htarget : θ * listVol B ∈ Set.Icc (listVol (splitLeft B k a)) (listVol (splitLeft B k b)) := by
            rw [ha0, hbB]
            exact ⟨by nlinarith, by nlinarith⟩
          obtain ⟨u, _, hu_eq⟩ := intermediate_value_Icc hab
            (continuous_listVol_splitLeft B k).continuousOn htarget
          let B_L := splitLeft B k u
          let B_R := splitRight B k u
          have hVBL_eq : listVol B_L = θ * listVol B := hu_eq
          have hVBR_eq : listVol B_R = (1 - θ) * listVol B := by
            have := listVol_splitLeft_add_splitRight B k u
            linarith
          have hVAL_eq : listVol A_L = θ * listVol A' := by
            dsimp [θ]; exact (div_mul_cancel₀ _ (ne_of_gt hVA_pos)).symm
          have hVAR_eq : listVol A_R = (1 - θ) * listVol A' := by
            linarith
          have hBL_ne : B_L ≠ [] := by
            intro hnil
            have : listVol B_L = 0 := by simp [hnil, listVol]
            have : 0 < θ * listVol B := mul_pos hθ_pos hVB_pos
            linarith
          have hBR_ne : B_R ≠ [] := by
            intro hnil
            have : listVol B_R = 0 := by simp [hnil, listVol]
            have : 0 < (1 - θ) * listVol B := mul_pos (by linarith) hVB_pos
            linarith
          have hA'_len : A'.length = (P :: Q :: rest).length := rfl
          have hBL_le : B_L.length ≤ B.length := splitLeft_length_le B k u
          have hBR_le : B_R.length ≤ B.length := splitRight_length_le B k u
          have hIH_L := ih (A_L.length + B_L.length) (by omega) A_L B_L le_rfl hAL_ne hBL_ne
            (disjointInt_splitLeft hDA k t) (disjointInt_splitLeft hDB k u)
          have hIH_R := ih (A_R.length + B_R.length) (by omega) A_R B_R le_rfl hAR_ne hBR_ne
            (disjointInt_splitRight hDA k t) (disjointInt_splitRight hDB k u)
          have hm_ne : (m : ℝ) ≠ 0 := by positivity
          have hscale : ∀ c : ℝ, 0 ≤ c →
              ((c * listVol A') ^ ((m : ℝ)⁻¹) + (c * listVol B) ^ ((m : ℝ)⁻¹)) ^ m =
                c * ((listVol A') ^ ((m : ℝ)⁻¹) + (listVol B) ^ ((m : ℝ)⁻¹)) ^ m := by
            intro c hc
            rw [Real.mul_rpow hc hVA_pos.le, Real.mul_rpow hc hVB_pos.le, ← mul_add, mul_pow]
            have hc_pow : (c ^ ((m : ℝ)⁻¹)) ^ m = c := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hc, inv_mul_cancel₀ hm_ne, Real.rpow_one]
            rw [hc_pow]
          rw [hVAL_eq, hVBL_eq, hscale θ hθ_pos.le] at hIH_L
          rw [hVAR_eq, hVBR_eq, hscale (1 - θ) (by linarith)] at hIH_R
          -- Compare measures of S_L and S_R
          let S_L := unionSet A_L + unionSet B_L
          let S_R := unionSet A_R + unionSet B_R
          have hSL_sub : S_L ⊆ unionSet A' + unionSet B := by
            rintro _ ⟨x, hx, y, hy, rfl⟩
            simp only [unionSet, Set.mem_iUnion] at hx hy
            rcases hx with ⟨S, hS, hxS⟩
            rcases hy with ⟨T, hT, hyT⟩
            rw [show A_L = A'.flatMap (fun R => R.leftSplit k t) from rfl, List.mem_flatMap] at hS
            rw [show B_L = B.flatMap (fun R => R.leftSplit k u) from rfl, List.mem_flatMap] at hT
            rcases hS with ⟨R₁, hR₁, hS₁⟩
            rcases hT with ⟨R₂, hR₂, hT₂⟩
            exact ⟨x, Set.mem_iUnion₂.mpr ⟨R₁, hR₁, (Box.leftSplit_open_subset hS₁).2.1 hxS⟩,
              y, Set.mem_iUnion₂.mpr ⟨R₂, hR₂, (Box.leftSplit_open_subset hT₂).2.1 hyT⟩, rfl⟩
          have hSR_sub : S_R ⊆ unionSet A' + unionSet B := by
            rintro _ ⟨x, hx, y, hy, rfl⟩
            simp only [unionSet, Set.mem_iUnion] at hx hy
            rcases hx with ⟨S, hS, hxS⟩
            rcases hy with ⟨T, hT, hyT⟩
            rw [show A_R = A'.flatMap (fun R => R.rightSplit k t) from rfl, List.mem_flatMap] at hS
            rw [show B_R = B.flatMap (fun R => R.rightSplit k u) from rfl, List.mem_flatMap] at hT
            rcases hS with ⟨R₁, hR₁, hS₁⟩
            rcases hT with ⟨R₂, hR₂, hT₂⟩
            exact ⟨x, Set.mem_iUnion₂.mpr ⟨R₁, hR₁, (Box.rightSplit_open_subset hS₁).2.1 hxS⟩,
              y, Set.mem_iUnion₂.mpr ⟨R₂, hR₂, (Box.rightSplit_open_subset hT₂).2.1 hyT⟩, rfl⟩
          have hSL_le : ∀ z ∈ S_L, z k ≤ t + u := by
            rintro _ ⟨x, hx, y, hy, rfl⟩
            simp only [unionSet, Set.mem_iUnion] at hx hy
            rcases hx with ⟨S, hS, hxS⟩
            rcases hy with ⟨T, hT, hyT⟩
            rw [show A_L = A'.flatMap (fun R => R.leftSplit k t) from rfl, List.mem_flatMap] at hS
            rw [show B_L = B.flatMap (fun R => R.leftSplit k u) from rfl, List.mem_flatMap] at hT
            rcases hS with ⟨_, _, hS₁⟩
            rcases hT with ⟨_, _, hT₂⟩
            exact add_le_add ((Box.leftSplit_open_subset hS₁).2.2 x hxS)
              ((Box.leftSplit_open_subset hT₂).2.2 y hyT)
          have hSR_ge : ∀ z ∈ S_R, t + u ≤ z k := by
            rintro _ ⟨x, hx, y, hy, rfl⟩
            simp only [unionSet, Set.mem_iUnion] at hx hy
            rcases hx with ⟨S, hS, hxS⟩
            rcases hy with ⟨T, hT, hyT⟩
            rw [show A_R = A'.flatMap (fun R => R.rightSplit k t) from rfl, List.mem_flatMap] at hS
            rw [show B_R = B.flatMap (fun R => R.rightSplit k u) from rfl, List.mem_flatMap] at hT
            rcases hS with ⟨_, _, hS₁⟩
            rcases hT with ⟨_, _, hT₂⟩
            exact add_le_add ((Box.rightSplit_open_subset hS₁).2.2 x hxS)
              ((Box.rightSplit_open_subset hT₂).2.2 y hyT)
          have hinter_zero : volume (S_L ∩ S_R) = 0 := by
            apply measure_mono_null (fun z hz => le_antisymm (hSL_le z hz.1) (hSR_ge z hz.2))
            exact volume_hyperplane_eq_zero k (t + u)
          have hSR_meas : MeasurableSet S_R :=
            ((isCompact_unionSet A_R).add (isCompact_unionSet B_R)).measurableSet
          have hSL_fin : volume S_L ≠ ⊤ :=
            ((isCompact_unionSet A_L).add (isCompact_unionSet B_L)).measure_lt_top.ne
          have hSR_fin : volume S_R ≠ ⊤ :=
            ((isCompact_unionSet A_R).add (isCompact_unionSet B_R)).measure_lt_top.ne
          have hAB_fin : volume (unionSet A' + unionSet B) ≠ ⊤ :=
            ((isCompact_unionSet A').add (isCompact_unionSet B)).measure_lt_top.ne
          have hvol_add : volume S_L + volume S_R ≤ volume (unionSet A' + unionSet B) := by
            have h1 := measure_union_add_inter (μ := volume) S_L hSR_meas
            rw [hinter_zero, add_zero] at h1
            rw [← h1]
            exact measure_mono (Set.union_subset hSL_sub hSR_sub)
          have htoReal : (volume S_L).toReal + (volume S_R).toReal ≤
              (volume (unionSet A' + unionSet B)).toReal := by
            rw [← ENNReal.toReal_add hSL_fin hSR_fin]
            exact ENNReal.toReal_mono hAB_fin hvol_add
          linarith
      by_cases hL1 : 2 ≤ L₁.length
      · exact hstep L₁ L₂ hlen hL1 hne₂ hD₁ hD₂
      · have hL2 : 2 ≤ L₂.length := by omega
        have hres := hstep L₂ L₁ (by omega) hL2 hne₁ hD₂ hD₁
        rw [add_comm (unionSet L₂) (unionSet L₁), add_comm ((listVol L₂) ^ ((m : ℝ)⁻¹))] at hres
        exact hres

end Boxes

section CompactApproximation

private noncomputable def dyadicBox {m : ℕ} (N : ℕ) (g : Fin m → ℤ) : Box m where
  lo i := (g i : ℝ) * (1 / 2 : ℝ) ^ N
  hi i := ((g i : ℝ) + 1) * (1 / 2 : ℝ) ^ N
  h i := by
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ N := by positivity
    nlinarith

private lemma dyadicBox_disjoint_open {m : ℕ} (N : ℕ) {g₁ g₂ : Fin m → ℤ} (hne : g₁ ≠ g₂) :
    Disjoint (dyadicBox N g₁).openSet (dyadicBox N g₂).openSet := by
  have hex : ∃ i : Fin m, g₁ i ≠ g₂ i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  rcases hex with ⟨i, hi⟩
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have h1 := hx₁ i (Set.mem_univ i)
  have h2 := hx₂ i (Set.mem_univ i)
  dsimp [dyadicBox] at h1 h2
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ N := by positivity
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hle : (g₁ i : ℝ) + 1 ≤ (g₂ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  · have hle : (g₂ i : ℝ) + 1 ≤ (g₁ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    nlinarith [h1.1, h1.2, h2.1, h2.2]

private lemma exists_dyadic_cover {m : ℕ} {A : Set (Fin m → ℝ)} (hA : IsCompact A)
    (hAne : A.Nonempty) (N : ℕ) :
    ∃ L : List (Box m), L ≠ [] ∧ DisjointInt L ∧ A ⊆ unionSet L ∧
      ∀ x ∈ unionSet L, ∃ a ∈ A, ∀ i : Fin m, |x i - a i| ≤ (1 / 2 : ℝ) ^ N := by
  classical
  obtain ⟨R, hR⟩ := hA.isBounded.subset_closedBall (0 : Fin m → ℝ)
  let M : ℕ := Nat.ceil (max R 0) + 1
  have hbound : ∀ a ∈ A, ∀ i : Fin m, |a i| ≤ (M : ℝ) := by
    intro a ha i
    have hball := hR ha
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have h1 : |a i| ≤ ‖a‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm a i
    have h2 : R ≤ max R 0 := le_max_left R 0
    have h3 : max R 0 ≤ (Nat.ceil (max R 0) : ℝ) := Nat.le_ceil _
    have h4 : (Nat.ceil (max R 0) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_succ _
    linarith
  let K : ℤ := (M : ℤ) * (2 : ℤ) ^ N + 2
  let grid : Finset (Fin m → ℤ) := Fintype.piFinset (fun _ : Fin m => Finset.Icc (-K) K)
  let F : Finset (Fin m → ℤ) := grid.filter (fun g => ((dyadicBox N g).set ∩ A).Nonempty)
  let L : List (Box m) := F.toList.map (dyadicBox N)
  have hcov : A ⊆ unionSet L := by
    intro a ha
    let δ : ℝ := (1 / 2 : ℝ) ^ N
    have hδ : 0 < δ := by positivity
    let g : Fin m → ℤ := fun i => Int.floor (a i / δ)
    have ha_in : a ∈ (dyadicBox N g).set := by
      intro i _
      dsimp [dyadicBox, g]
      have h1 : (Int.floor (a i / δ) : ℝ) ≤ a i / δ := Int.floor_le _
      have h2 : a i / δ < (Int.floor (a i / δ) : ℝ) + 1 := Int.lt_floor_add_one _
      constructor
      · exact (le_div_iff₀ hδ).mp h1
      · exact le_of_lt ((div_lt_iff₀ hδ).mp h2)
    have hg_mem : g ∈ grid := by
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have habs : |a i| ≤ (M : ℝ) := hbound a ha i
      have hinv : a i / δ = a i * ((2 : ℝ) ^ N) := by
        dsimp [δ]; rw [one_div, inv_pow, div_inv_eq_mul]
      have hprod : |a i / δ| ≤ (M : ℝ) * (2 : ℝ) ^ N := by
        rw [hinv, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ N)]
        exact mul_le_mul_of_nonneg_right habs (by positivity)
      have hlo : -((M : ℝ) * (2 : ℝ) ^ N) ≤ a i / δ := (abs_le.mp hprod).1
      have hhi : a i / δ ≤ (M : ℝ) * (2 : ℝ) ^ N := (abs_le.mp hprod).2
      have hcast : ((K : ℤ) : ℝ) = (M : ℝ) * (2 : ℝ) ^ N + 2 := by
        dsimp [K]; push_cast; ring
      constructor
      · have hlt : ((-K : ℤ) : ℝ) < (g i : ℝ) + 1 := by
          have := Int.lt_floor_add_one (a i / δ)
          push_cast [hcast] at this ⊢
          linarith
        have hlt' : (-K : ℤ) < g i + 1 := by exact_mod_cast hlt
        omega
      · have hle : (g i : ℝ) ≤ (K : ℝ) := by
          have := Int.floor_le (a i / δ)
          linarith
        exact_mod_cast hle
    have hgF : g ∈ F := Finset.mem_filter.mpr ⟨hg_mem, ⟨a, ha_in, ha⟩⟩
    have hboxL : dyadicBox N g ∈ L :=
      List.mem_map.mpr ⟨g, Finset.mem_toList.mpr hgF, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨dyadicBox N g, hboxL, ha_in⟩
  have hLne : L ≠ [] := by
    obtain ⟨a, ha⟩ := hAne
    have hx := hcov ha
    simp only [unionSet, Set.mem_iUnion] at hx
    rcases hx with ⟨Q, hQ, _⟩
    exact List.ne_nil_of_mem hQ
  have hLD : DisjointInt L := by
    unfold DisjointInt
    dsimp [L]
    rw [List.pairwise_map]
    exact (Finset.nodup_toList F).imp (fun {g₁ g₂} hne => dyadicBox_disjoint_open N hne)
  have hclose : ∀ x ∈ unionSet L, ∃ a ∈ A, ∀ i : Fin m, |x i - a i| ≤ (1 / 2 : ℝ) ^ N := by
    intro x hx
    simp only [unionSet, Set.mem_iUnion] at hx
    rcases hx with ⟨Q, hQ, hxQ⟩
    rw [List.mem_map] at hQ
    rcases hQ with ⟨g, hg, rfl⟩
    have hgF := (Finset.mem_filter.mp (Finset.mem_toList.mp hg)).2
    rcases hgF with ⟨a, haQ, haA⟩
    refine ⟨a, haA, fun i => ?_⟩
    have hxi := hxQ i (Set.mem_univ i)
    have hai := haQ i (Set.mem_univ i)
    dsimp [dyadicBox] at hxi hai
    rw [abs_le]
    constructor <;> linarith [hxi.1, hxi.2, hai.1, hai.2]
  exact ⟨L, hLne, hLD, hcov, hclose⟩

private theorem brunn_minkowski_compact {m : ℕ} (hm : 1 ≤ m) {A B : Set (Fin m → ℝ)}
    (hA : IsCompact A) (hB : IsCompact B) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    (volume A).toReal ^ ((m : ℝ)⁻¹) + (volume B).toReal ^ ((m : ℝ)⁻¹) ≤
      (volume (A + B)).toReal ^ ((m : ℝ)⁻¹) := by
  let K : ℕ → Set (Fin m → ℝ) := fun N =>
    (A + B) + Set.univ.pi (fun _ : Fin m => Set.Icc (-(2 * (1 / 2 : ℝ) ^ N)) (2 * (1 / 2 : ℝ) ^ N))
  have hK_comp : ∀ N, IsCompact (K N) := fun N =>
    (hA.add hB).add (isCompact_univ_pi (fun _ => isCompact_Icc))
  have hK_anti : Antitone K := by
    intro N₁ N₂ hN
    rintro _ ⟨w, hw, e, he, rfl⟩
    refine ⟨w, hw, e, fun i _ => ?_, rfl⟩
    have hei := he i (Set.mem_univ i)
    have hpow : (1 / 2 : ℝ) ^ N₂ ≤ (1 / 2 : ℝ) ^ N₁ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hN
    exact ⟨by linarith [hei.1], by linarith [hei.2]⟩
  have hK_inter : (⋂ N : ℕ, K N) = A + B := by
    ext z
    simp only [Set.mem_iInter]
    constructor
    · intro hz
      have hchoose : ∀ N : ℕ, ∃ w ∈ A + B, ∀ i : Fin m, |z i - w i| ≤ 2 * (1 / 2 : ℝ) ^ N := by
        intro N
        rcases hz N with ⟨w, hw, e, he, rfl⟩
        refine ⟨w, hw, fun i => ?_⟩
        have hei := he i (Set.mem_univ i)
        have : w i + e i - w i = e i := by ring
        change |w i + e i - w i| ≤ 2 * (1 / 2 : ℝ) ^ N
        rw [this, abs_le]
        exact hei
      choose w hwA hw_close using hchoose
      have htend : Filter.Tendsto w Filter.atTop (nhds z) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hgeom : Filter.Tendsto (fun N : ℕ => 2 * (1 / 2 : ℝ) ^ N) Filter.atTop (nhds 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
        rw [Metric.tendsto_atTop] at hgeom
        obtain ⟨N₀, hN₀⟩ := hgeom ε hε
        refine ⟨N₀, fun N hN => ?_⟩
        have hlt : 2 * (1 / 2 : ℝ) ^ N < ε := by
          have := hN₀ N hN
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
          exact this
        rw [dist_eq_norm]
        have hle_norm : ‖w N - z‖ ≤ 2 * (1 / 2 : ℝ) ^ N := by
          rw [pi_norm_le_iff_of_nonneg (by positivity)]
          intro i
          rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]
          exact hw_close N i
        exact lt_of_le_of_lt hle_norm hlt
      exact (hA.add hB).isClosed.mem_of_tendsto htend (Filter.Eventually.of_forall hwA)
    · intro hz N
      refine ⟨z, hz, 0, fun _ _ => ⟨neg_nonpos.mpr (by positivity), by positivity⟩, by simp⟩
  have hvol_le : ∀ N : ℕ,
      ((volume A).toReal ^ ((m : ℝ)⁻¹) + (volume B).toReal ^ ((m : ℝ)⁻¹)) ^ m ≤
        (volume (K N)).toReal := by
    intro N
    obtain ⟨L₁, hne₁, hD₁, hcov₁, hcl₁⟩ := exists_dyadic_cover hA hAne N
    obtain ⟨L₂, hne₂, hD₂, hcov₂, hcl₂⟩ := exists_dyadic_cover hB hBne N
    have hBM := brunn_minkowski_box_lists hm (L₁.length + L₂.length) L₁ L₂ le_rfl hne₁ hne₂ hD₁ hD₂
    have hA_le : (volume A).toReal ≤ listVol L₁ := by
      have h1 : volume A ≤ volume (unionSet L₁) := measure_mono hcov₁
      rw [volume_unionSet hD₁] at h1
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.toReal_ofReal (listVol_nonneg L₁)] at h2
    have hB_le : (volume B).toReal ≤ listVol L₂ := by
      have h1 : volume B ≤ volume (unionSet L₂) := measure_mono hcov₂
      rw [volume_unionSet hD₂] at h1
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.toReal_ofReal (listVol_nonneg L₂)] at h2
    have hsub_K : unionSet L₁ + unionSet L₂ ⊆ K N := by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      obtain ⟨a, ha, hxa⟩ := hcl₁ x hx
      obtain ⟨b, hb, hyb⟩ := hcl₂ y hy
      refine ⟨a + b, Set.add_mem_add ha hb, (x - a) + (y - b), fun i _ => ?_, by abel⟩
      have h1 := abs_le.mp (hxa i)
      have h2 := abs_le.mp (hyb i)
      change -(2 * (1 / 2 : ℝ) ^ N) ≤ (x i - a i) + (y i - b i) ∧
        (x i - a i) + (y i - b i) ≤ 2 * (1 / 2 : ℝ) ^ N
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hK_mono : (volume (unionSet L₁ + unionSet L₂)).toReal ≤ (volume (K N)).toReal :=
      ENNReal.toReal_mono (hK_comp N).measure_lt_top.ne (measure_mono hsub_K)
    have hrA : (volume A).toReal ^ ((m : ℝ)⁻¹) ≤ (listVol L₁) ^ ((m : ℝ)⁻¹) :=
      Real.rpow_le_rpow ENNReal.toReal_nonneg hA_le (by positivity)
    have hrB : (volume B).toReal ^ ((m : ℝ)⁻¹) ≤ (listVol L₂) ^ ((m : ℝ)⁻¹) :=
      Real.rpow_le_rpow ENNReal.toReal_nonneg hB_le (by positivity)
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (volume A).toReal ^ ((m : ℝ)⁻¹) +
      (volume B).toReal ^ ((m : ℝ)⁻¹)) (add_le_add hrA hrB) m
    exact hpow.trans (hBM.trans hK_mono)
  have htend_meas : Filter.Tendsto (fun N => volume (K N)) Filter.atTop (nhds (volume (A + B))) := by
    rw [← hK_inter]
    exact MeasureTheory.tendsto_measure_iInter_atTop (fun N => (hK_comp N).measurableSet.nullMeasurableSet)
      hK_anti ⟨0, (hK_comp 0).measure_lt_top.ne⟩
  have htend_real : Filter.Tendsto (fun N => (volume (K N)).toReal) Filter.atTop
      (nhds (volume (A + B)).toReal) :=
    (ENNReal.continuousAt_toReal (hA.add hB).measure_lt_top.ne).tendsto.comp htend_meas
  have hpow_le : ((volume A).toReal ^ ((m : ℝ)⁻¹) + (volume B).toReal ^ ((m : ℝ)⁻¹)) ^ m ≤
      (volume (A + B)).toReal :=
    ge_of_tendsto htend_real (Filter.Eventually.of_forall hvol_le)
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hnn : 0 ≤ (volume A).toReal ^ ((m : ℝ)⁻¹) + (volume B).toReal ^ ((m : ℝ)⁻¹) := by positivity
  have hrpow := Real.rpow_le_rpow (pow_nonneg hnn m) hpow_le (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹)
  have hcancel : (((volume A).toReal ^ ((m : ℝ)⁻¹) + (volume B).toReal ^ ((m : ℝ)⁻¹)) ^ m) ^ ((m : ℝ)⁻¹) =
      (volume A).toReal ^ ((m : ℝ)⁻¹) + (volume B).toReal ^ ((m : ℝ)⁻¹) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnn, mul_inv_cancel₀ hm_ne, Real.rpow_one]
  rwa [hcancel] at hrpow

end CompactApproximation

section SimplexVolume

private lemma volume_linear_eq_const {m : ℕ} (f : (Fin m → ℝ) →ₗ[ℝ] ℝ) (hf : f ≠ 0) (c : ℝ) :
    volume {w : Fin m → ℝ | f w = c} = 0 := by
  have hne : LinearMap.ker f ≠ ⊤ := by
    intro htop
    apply hf
    apply LinearMap.ext
    intro w
    have hw : w ∈ LinearMap.ker f := by rw [htop]; trivial
    exact LinearMap.mem_ker.mp hw
  have hex : ∃ v : Fin m → ℝ, f v ≠ 0 := by
    by_contra h
    push Not at h
    apply hf
    apply LinearMap.ext
    intro w
    exact h w
  obtain ⟨v, hv⟩ := hex
  let w₀ : Fin m → ℝ := (c / f v) • v
  have hw₀ : f w₀ = c := by
    dsimp [w₀]
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ c hv]
  have hpre : {w : Fin m → ℝ | f w = c} = (fun w => w - w₀) ⁻¹' (LinearMap.ker f : Set (Fin m → ℝ)) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, map_sub,
      hw₀, sub_eq_zero]
  rw [hpre, (measurePreserving_sub_right volume w₀).measure_preimage
    (Submodule.closed_of_finiteDimensional (LinearMap.ker f)).measurableSet.nullMeasurableSet]
  exact MeasureTheory.Measure.addHaar_submodule volume (LinearMap.ker f) hne

private lemma volume_coord_eq {m : ℕ} (i : Fin m) (c : ℝ) :
    volume {w : Fin m → ℝ | w i = c} = 0 := by
  let f : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w => w i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : f ≠ 0 := by
    intro h0
    have := LinearMap.congr_fun h0 (Pi.single i (1 : ℝ))
    simp [f] at this
  exact volume_linear_eq_const f hf c

private lemma volume_coord_sub_eq {m : ℕ} {i j : Fin m} (hij : i ≠ j) (c : ℝ) :
    volume {w : Fin m → ℝ | w i - w j = c} = 0 := by
  let f : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w => w i - w j
      map_add' := fun u v => by simp only [Pi.add_apply]; ring
      map_smul' := fun r u => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hf : f ≠ 0 := by
    intro h0
    have := LinearMap.congr_fun h0 (Pi.single i (1 : ℝ))
    simp [f, hij] at this
  exact volume_linear_eq_const f hf c

private lemma strictMono_perm_eq {r : ℕ} {f : Fin r → ℝ} {π₁ π₂ : Equiv.Perm (Fin r)}
    (h1 : StrictMono (f ∘ π₁)) (h2 : StrictMono (f ∘ π₂)) : π₁ = π₂ := by
  let τ : Equiv.Perm (Fin r) := π₂.trans π₁.symm
  have hmono : StrictMono (τ : Fin r → Fin r) := by
    intro i j hij
    have hlt : f (π₂ i) < f (π₂ j) := h2 hij
    have hlt' : f (π₁ (τ i)) < f (π₁ (τ j)) := by
      simpa [τ] using hlt
    exact h1.lt_iff_lt.mp hlt'
  have hge : ∀ i : Fin r, i ≤ τ i := by
    intro ⟨i, hi⟩
    induction i with
    | zero => change 0 ≤ (τ ⟨0, hi⟩ : ℕ); exact Nat.zero_le _
    | succ k ih =>
      have hprev := ih (by omega)
      have hlt : τ ⟨k, by omega⟩ < τ ⟨k + 1, hi⟩ :=
        hmono (show (⟨k, by omega⟩ : Fin r) < ⟨k + 1, hi⟩ by simp [Fin.lt_def])
      change k ≤ (τ ⟨k, by omega⟩ : ℕ) at hprev
      change (τ ⟨k, by omega⟩ : ℕ) < (τ ⟨k + 1, hi⟩ : ℕ) at hlt
      change k + 1 ≤ (τ ⟨k + 1, hi⟩ : ℕ)
      omega
  have hle : ∀ i : Fin r, τ i ≤ i := by
    have hsymm : StrictMono (τ.symm : Fin r → Fin r) := by
      intro i j hij
      have hlt : f (π₁ i) < f (π₁ j) := h1 hij
      have hlt' : f (π₂ (τ.symm i)) < f (π₂ (τ.symm j)) := by
        simpa [τ] using hlt
      exact h2.lt_iff_lt.mp hlt'
    have hge' : ∀ i : Fin r, i ≤ τ.symm i := by
      intro ⟨i, hi⟩
      induction i with
      | zero => change 0 ≤ (τ.symm ⟨0, hi⟩ : ℕ); exact Nat.zero_le _
      | succ k ih =>
        have hprev := ih (by omega)
        have hlt : τ.symm ⟨k, by omega⟩ < τ.symm ⟨k + 1, hi⟩ :=
          hsymm (show (⟨k, by omega⟩ : Fin r) < ⟨k + 1, hi⟩ by simp [Fin.lt_def])
        change k ≤ (τ.symm ⟨k, by omega⟩ : ℕ) at hprev
        change (τ.symm ⟨k, by omega⟩ : ℕ) < (τ.symm ⟨k + 1, hi⟩ : ℕ) at hlt
        change k + 1 ≤ (τ.symm ⟨k + 1, hi⟩ : ℕ)
        omega
    intro i
    have := hge' (τ i)
    simpa using this
  ext i
  have heq : τ i = i := le_antisymm (hle i) (hge i)
  have h2' := congrArg π₁ heq
  simpa [τ] using congrArg Fin.val h2'.symm

private def openSimplex (r : ℕ) (a b : ℝ) : Set (Fin r → ℝ) :=
  {z : Fin r → ℝ | (∀ i : Fin r, a < z i ∧ z i < b) ∧ StrictMono z}

private lemma isOpen_openSimplex (r : ℕ) (a b : ℝ) : IsOpen (openSimplex r a b) := by
  have heq : openSimplex r a b =
      (Set.univ.pi (fun _ : Fin r => Set.Ioo a b)) ∩
        ⋂ (i : Fin r), ⋂ (j : Fin r), ⋂ (_ : i < j), {z : Fin r → ℝ | z i < z j} := by
    ext z
    simp only [openSimplex, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
      forall_true_left, Set.mem_Ioo, Set.mem_iInter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun i j hij => h2 hij⟩,
      fun ⟨h1, h2⟩ => ⟨h1, fun i j hij => h2 i j hij⟩⟩
  rw [heq]
  refine (isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)).inter ?_
  refine isOpen_iInter_of_finite (fun i => isOpen_iInter_of_finite (fun j =>
    isOpen_iInter_of_finite (fun _ => isOpen_lt (continuous_apply i) (continuous_apply j))))

private lemma volume_openSimplex (r : ℕ) {a b : ℝ} (hab : a ≤ b) :
    volume (openSimplex r a b) = ENNReal.ofReal ((b - a) ^ r / (r.factorial : ℝ)) := by
  let C : Set (Fin r → ℝ) := Set.univ.pi (fun _ : Fin r => Set.Ioo a b)
  let U : Equiv.Perm (Fin r) → Set (Fin r → ℝ) := fun π =>
    (fun z : Fin r → ℝ => z ∘ π) ⁻¹' (openSimplex r a b)
  have hU_open : ∀ π, IsOpen (U π) := fun π =>
    (isOpen_openSimplex r a b).preimage (continuous_pi (fun i => continuous_apply (π i)))
  have hU_vol : ∀ π : Equiv.Perm (Fin r), volume (U π) = volume (openSimplex r a b) := by
    intro π
    have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin r => ℝ) π.symm)
        volume volume :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin r => (volume : Measure ℝ)) π.symm
    have hpre : U π = (MeasurableEquiv.piCongrLeft (fun _ : Fin r => ℝ) π.symm) ⁻¹' openSimplex r a b := by
      ext z
      simp only [U, Set.mem_preimage]
      have hfun : z ∘ π = MeasurableEquiv.piCongrLeft (fun _ : Fin r => ℝ) π.symm z := by
        ext i
        simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      rw [hfun]
    rw [hpre, hmp.measure_preimage (isOpen_openSimplex r a b).measurableSet.nullMeasurableSet]
  have hU_sub : ∀ π, U π ⊆ C := by
    intro π z hz i _
    have h := hz.1 (π.symm i)
    simpa [Function.comp_def] using h
  have hU_disj : Pairwise (fun π₁ π₂ : Equiv.Perm (Fin r) => Disjoint (U π₁) (U π₂)) := by
    intro π₁ π₂ hne
    rw [Set.disjoint_left]
    intro z h1 h2
    exact hne (strictMono_perm_eq h1.2 h2.2)
  have hdiff_null : volume (C \ ⋃ π : Equiv.Perm (Fin r), U π) = 0 := by
    have hsub : C \ ⋃ π : Equiv.Perm (Fin r), U π ⊆
        ⋃ (p : Fin r × Fin r), if p.1 ≠ p.2 then {z : Fin r → ℝ | z p.1 = z p.2} else ∅ := by
      intro z ⟨hzC, hzU⟩
      have hnotinj : ¬ Function.Injective z := by
        intro hinj
        let π := Tuple.sort z
        have hsm : StrictMono (z ∘ π) := (Tuple.monotone_sort z).strictMono_of_injective (hinj.comp π.injective)
        have hzπ : z ∈ U π := ⟨fun i => hzC (π i) (Set.mem_univ _), hsm⟩
        exact hzU (Set.mem_iUnion.mpr ⟨π, hzπ⟩)
      unfold Function.Injective at hnotinj
      push Not at hnotinj
      rcases hnotinj with ⟨i, j, hij, hne⟩
      exact Set.mem_iUnion.mpr ⟨(i, j), by simp [hne, hij]⟩
    refine measure_mono_null hsub (measure_iUnion_null (fun p => ?_))
    by_cases hne : p.1 ≠ p.2
    · rw [if_pos hne]
      let f : (Fin r → ℝ) →ₗ[ℝ] ℝ :=
        (LinearMap.proj p.1 : (Fin r → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj p.2
      have hf : f ≠ 0 := by
        intro h0
        have := LinearMap.congr_fun h0 (Pi.single p.1 (1 : ℝ))
        simp [f, hne] at this
      have heq : {z : Fin r → ℝ | z p.1 = z p.2} = {z : Fin r → ℝ | f z = 0} := by
        ext z; simp [f, sub_eq_zero]
      rw [heq]
      exact volume_linear_eq_const f hf 0
    · simp [hne]
  have hC_vol : volume C = ENNReal.ofReal ((b - a) ^ r) := by
    dsimp [C]
    rw [MeasureTheory.volume_pi_pi]
    simp only [Real.volume_Ioo, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (sub_nonneg.mpr hab)]
  have huni_vol : volume (⋃ π : Equiv.Perm (Fin r), U π) =
      (r.factorial : ENNReal) * volume (openSimplex r a b) := by
    rw [measure_iUnion hU_disj (fun π => (hU_open π).measurableSet)]
    simp_rw [hU_vol, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
  have hC_eq : volume C = volume (⋃ π : Equiv.Perm (Fin r), U π) := by
    have hsub : (⋃ π : Equiv.Perm (Fin r), U π) ⊆ C := Set.iUnion_subset hU_sub
    have huni : (⋃ π : Equiv.Perm (Fin r), U π) ∪ (C \ ⋃ π : Equiv.Perm (Fin r), U π) = C :=
      Set.union_sdiff_cancel hsub
    have hC_meas : MeasurableSet C :=
      (isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)).measurableSet
    have hU_meas : MeasurableSet (⋃ π : Equiv.Perm (Fin r), U π) :=
      MeasurableSet.iUnion (fun π => (hU_open π).measurableSet)
    conv_lhs => rw [← huni]
    rw [measure_union disjoint_sdiff_self_right (hC_meas.diff hU_meas), hdiff_null, add_zero]
  have hfac_ne : (r.factorial : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hfac_top : (r.factorial : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hprod_eq : (r.factorial : ENNReal) * volume (openSimplex r a b) = ENNReal.ofReal ((b - a) ^ r) := by
    rw [← huni_vol, ← hC_eq, hC_vol]
  have hfin : volume (openSimplex r a b) ≠ ⊤ := by
    have hle : volume (openSimplex r a b) ≤ volume C := measure_mono (hU_sub 1)
    rw [hC_vol] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  rw [← ENNReal.ofReal_toReal hfin]
  congr 1
  have hreal := congrArg ENNReal.toReal hprod_eq
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hab) r)] at hreal
  have hfac_r : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  exact eq_div_of_mul_eq hfac_r (by linarith)

end SimplexVolume

section SliceVolume

private def extPt {m : ℕ} (x₀ : Fin m) (s : ℝ) (w : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.snoc w (w x₀ + s)

private lemma extPt_castSucc {m : ℕ} (x₀ : Fin m) (s : ℝ) (w : Fin m → ℝ) (i : Fin m) :
    extPt x₀ s w i.castSucc = w i := by
  simp [extPt]

private lemma extPt_last {m : ℕ} (x₀ : Fin m) (s : ℝ) (w : Fin m → ℝ) :
    extPt x₀ s w (Fin.last m) = w x₀ + s := by
  simp [extPt]

private lemma continuous_extPt {m : ℕ} (x₀ : Fin m) (s : ℝ) (a : Fin (m + 1)) :
    Continuous (fun w : Fin m → ℝ => extPt x₀ s w a) := by
  refine Fin.lastCases ?_ ?_ a
  · simp only [extPt_last]; exact (continuous_apply x₀).add continuous_const
  · intro i; simp only [extPt_castSucc]; exact continuous_apply i

private def sliceSet {m : ℕ} (P : Poset (Fin (m + 1))) (x₀ : Fin m) (s : ℝ) : Set (Fin m → ℝ) :=
  {w : Fin m → ℝ |
    (∀ a : Fin (m + 1), 0 ≤ extPt x₀ s w a ∧ extPt x₀ s w a ≤ 1) ∧
    (∀ a b : Fin (m + 1), P.po.le a b → extPt x₀ s w a ≤ extPt x₀ s w b)}

private lemma sliceSet_subset_unitCube {m : ℕ} (P : Poset (Fin (m + 1))) (x₀ : Fin m) (s : ℝ) :
    sliceSet P x₀ s ⊆ Set.univ.pi (fun _ : Fin m => Set.Icc (0 : ℝ) 1) := by
  intro w hw i _
  simpa [extPt_castSucc] using hw.1 i.castSucc

private lemma isClosed_sliceSet {m : ℕ} (P : Poset (Fin (m + 1))) (x₀ : Fin m) (s : ℝ) :
    IsClosed (sliceSet P x₀ s) := by
  have heq : sliceSet P x₀ s =
      (⋂ a : Fin (m + 1), ({w | 0 ≤ extPt x₀ s w a} ∩ {w | extPt x₀ s w a ≤ 1})) ∩
      (⋂ a : Fin (m + 1), ⋂ b : Fin (m + 1), ⋂ (_ : P.po.le a b),
        {w | extPt x₀ s w a ≤ extPt x₀ s w b}) := by
    ext w
    simp [sliceSet]
  rw [heq]
  refine (isClosed_iInter (fun a =>
    (isClosed_le continuous_const (continuous_extPt x₀ s a)).inter
      (isClosed_le (continuous_extPt x₀ s a) continuous_const))).inter ?_
  exact isClosed_iInter (fun a => isClosed_iInter (fun b => isClosed_iInter (fun _ =>
    isClosed_le (continuous_extPt x₀ s a) (continuous_extPt x₀ s b))))

private lemma isCompact_sliceSet {m : ℕ} (P : Poset (Fin (m + 1))) (x₀ : Fin m) (s : ℝ) :
    IsCompact (sliceSet P x₀ s) :=
  (isCompact_univ_pi (fun _ : Fin m => isCompact_Icc)).of_isClosed_subset
    (isClosed_sliceSet P x₀ s) (sliceSet_subset_unitCube P x₀ s)

private lemma sliceSet_affine_subset {m : ℕ} (P : Poset (Fin (m + 1))) (x₀ : Fin m)
    {s₁ s₂ p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    p • sliceSet P x₀ s₁ + q • sliceSet P x₀ s₂ ⊆ sliceSet P x₀ (p * s₁ + q * s₂) := by
  rintro _ ⟨_, ⟨w₁, hw₁, rfl⟩, _, ⟨w₂, hw₂, rfl⟩, rfl⟩
  have hext : ∀ a : Fin (m + 1),
      extPt x₀ (p * s₁ + q * s₂) (p • w₁ + q • w₂) a =
        p * extPt x₀ s₁ w₁ a + q * extPt x₀ s₂ w₂ a := by
    intro a
    refine Fin.lastCases ?_ ?_ a
    · simp only [extPt_last, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · intro i; simp only [extPt_castSucc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun a => ?_, fun a b hab => ?_⟩
  · rw [hext a]
    have h1 := hw₁.1 a
    have h2 := hw₂.1 a
    exact ⟨by nlinarith, by nlinarith⟩
  · rw [hext a, hext b]
    have h1 := hw₁.2 a b hab
    have h2 := hw₂.2 a b hab
    nlinarith

private lemma sliceSet_nonempty {m : ℕ} (P : Poset (Fin (m + 1))) (x₀ : Fin m)
    (hnxy : ¬ P.po.le x₀.castSucc (Fin.last m)) (hnyx : ¬ P.po.le (Fin.last m) x₀.castSucc)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) : (sliceSet P x₀ s).Nonempty := by
  classical
  let w₁ : Fin m → ℝ := fun i => if P.po.le i.castSucc x₀.castSucc then 0 else 1
  have hw₁ : w₁ ∈ sliceSet P x₀ 1 := by
    have hext : ∀ a : Fin (m + 1), extPt x₀ 1 w₁ a = if P.po.le a x₀.castSucc then 0 else 1 := by
      intro a
      refine Fin.lastCases ?_ ?_ a
      · simp [extPt_last, w₁, P.po.le_refl, hnyx]
      · intro i; simp [extPt_castSucc, w₁]
    refine ⟨fun a => ?_, fun a b hab => ?_⟩
    · rw [hext a]; split_ifs <;> norm_num
    · rw [hext a, hext b]
      split_ifs with ha hb hb
      · exact le_rfl
      · norm_num
      · exact absurd (P.po.le_trans a b x₀.castSucc hab hb) ha
      · exact le_rfl
  let wNeg1 : Fin m → ℝ := fun i => if P.po.le i.castSucc (Fin.last m) then 0 else 1
  have hwNeg1 : wNeg1 ∈ sliceSet P x₀ (-1) := by
    have hext : ∀ a : Fin (m + 1), extPt x₀ (-1) wNeg1 a = if P.po.le a (Fin.last m) then 0 else 1 := by
      intro a
      refine Fin.lastCases ?_ ?_ a
      · simp [extPt_last, wNeg1, P.po.le_refl, hnxy]
      · intro i; simp [extPt_castSucc, wNeg1]
    refine ⟨fun a => ?_, fun a b hab => ?_⟩
    · rw [hext a]; split_ifs <;> norm_num
    · rw [hext a, hext b]
      split_ifs with ha hb hb
      · exact le_rfl
      · norm_num
      · exact absurd (P.po.le_trans a b (Fin.last m) hab hb) ha
      · exact le_rfl
  let p : ℝ := (1 + s) / 2
  let q : ℝ := (1 - s) / 2
  have hp : 0 ≤ p := by dsimp [p]; linarith [hs.1]
  have hq : 0 ≤ q := by dsimp [q]; linarith [hs.2]
  have hpq : p + q = 1 := by dsimp [p, q]; ring
  have hs_eq : p * 1 + q * (-1) = s := by dsimp [p, q]; ring
  have hmem := sliceSet_affine_subset P x₀ hp hq hpq
    (Set.add_mem_add (Set.smul_mem_smul_set hw₁) (Set.smul_mem_smul_set hwNeg1))
  rw [hs_eq] at hmem
  exact ⟨_, hmem⟩

private def openCell {m : ℕ} (x₀ : Fin m) (s : ℝ) (σ : Equiv.Perm (Fin (m + 1))) : Set (Fin m → ℝ) :=
  {w : Fin m → ℝ |
    (∀ a : Fin (m + 1), 0 < extPt x₀ s w a ∧ extPt x₀ s w a < 1) ∧
    (∀ a b : Fin (m + 1), σ a < σ b → extPt x₀ s w a < extPt x₀ s w b)}

private lemma isOpen_openCell {m : ℕ} (x₀ : Fin m) (s : ℝ) (σ : Equiv.Perm (Fin (m + 1))) :
    IsOpen (openCell x₀ s σ) := by
  have heq : openCell x₀ s σ =
      (⋂ a : Fin (m + 1), ({w | 0 < extPt x₀ s w a} ∩ {w | extPt x₀ s w a < 1})) ∩
      (⋂ a : Fin (m + 1), ⋂ b : Fin (m + 1), ⋂ (_ : σ a < σ b),
        {w | extPt x₀ s w a < extPt x₀ s w b}) := by
    ext w
    simp [openCell]
  rw [heq]
  refine (isOpen_iInter_of_finite (fun a =>
    (isOpen_lt continuous_const (continuous_extPt x₀ s a)).inter
      (isOpen_lt (continuous_extPt x₀ s a) continuous_const))).inter ?_
  exact isOpen_iInter_of_finite (fun a => isOpen_iInter_of_finite (fun b =>
    isOpen_iInter_of_finite (fun _ =>
      isOpen_lt (continuous_extPt x₀ s a) (continuous_extPt x₀ s b))))

private lemma volume_openCell {m : ℕ} (x₀ : Fin m) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {σ : Equiv.Perm (Fin (m + 1))} {j : ℕ} (hj : j < m)
    (hdiff : (σ (Fin.last m) : ℕ) = (σ x₀.castSucc : ℕ) + (j + 1)) :
    volume (openCell x₀ s σ) =
      ENNReal.ofReal ((Nat.choose m j : ℝ) * s ^ j * (1 - s) ^ (m - j) / (m.factorial : ℝ)) := by
  let p : ℕ := (σ x₀.castSucc : ℕ)
  have hpk : p + (j + 1) ≤ m := by
    have hlt := (σ (Fin.last m)).isLt
    dsimp [p] at *; omega
  let q : ℕ := m - p - (j + 1)
  have hsum_dim : p + j + q = m - 1 := by omega
  -- Construct bijection e : Unit ⊕ (Fin p ⊕ (Fin j ⊕ Fin q)) ≃ Fin m
  let idxType := Unit ⊕ (Fin p ⊕ (Fin j ⊕ Fin q))
  let toFinM1 : idxType → Fin (m + 1) := fun idx =>
    match idx with
    | Sum.inl () => x₀.castSucc
    | Sum.inr (Sum.inl a) => σ.symm ⟨a.val, by omega⟩
    | Sum.inr (Sum.inr (Sum.inl b)) => σ.symm ⟨p + 1 + b.val, by omega⟩
    | Sum.inr (Sum.inr (Sum.inr c)) => σ.symm ⟨p + (j + 1) + 1 + c.val, by omega⟩
  have hne_last : ∀ idx : idxType, toFinM1 idx ≠ Fin.last m := by
    intro idx heq
    have hσ := congrArg σ heq
    cases idx with
    | inl u =>
      have := congrArg Fin.val hσ
      dsimp [toFinM1] at this
      omega
    | inr r =>
      cases r with
      | inl a =>
        simp only [toFinM1, Equiv.apply_symm_apply] at hσ
        have := congrArg Fin.val hσ
        dsimp at this
        have := a.isLt
        omega
      | inr r2 =>
        cases r2 with
        | inl b =>
          simp only [toFinM1, Equiv.apply_symm_apply] at hσ
          have := congrArg Fin.val hσ
          dsimp at this
          have := b.isLt
          omega
        | inr c =>
          simp only [toFinM1, Equiv.apply_symm_apply] at hσ
          have := congrArg Fin.val hσ
          dsimp at this
          have := c.isLt
          omega
  let toFinM : idxType → Fin m := fun idx =>
    ⟨(toFinM1 idx).val, by
      have hlt := (toFinM1 idx).isLt
      have hne : (toFinM1 idx).val ≠ m := fun h => hne_last idx (Fin.ext h)
      omega⟩
  have hcast : ∀ idx : idxType, (toFinM idx).castSucc = toFinM1 idx := by
    intro idx; ext; rfl
  have hinj : Function.Injective toFinM := by
    intro idx₁ idx₂ heq
    have h1 : toFinM1 idx₁ = toFinM1 idx₂ := by
      rw [← hcast idx₁, ← hcast idx₂, heq]
    have hσ : (σ (toFinM1 idx₁) : ℕ) = (σ (toFinM1 idx₂) : ℕ) := congrArg (fun u => (σ u : ℕ)) h1
    rcases idx₁ with ⟨⟩ | a₁ | b₁ | c₁ <;> rcases idx₂ with ⟨⟩ | a₂ | b₂ | c₂ <;>
      simp only [toFinM1, Equiv.apply_symm_apply, Fin.val_mk] at hσ
    · rfl
    · have := a₂.isLt; dsimp [p] at hσ; omega
    · have := b₂.isLt; dsimp [p] at hσ; omega
    · have := c₂.isLt; dsimp [p] at hσ; omega
    · have := a₁.isLt; dsimp [p] at hσ; omega
    · congr 1; congr 1; exact Fin.ext hσ
    · have := a₁.isLt; omega
    · have := a₁.isLt; omega
    · have := b₁.isLt; dsimp [p] at hσ; omega
    · have := a₂.isLt; omega
    · congr 1; congr 1; congr 1; exact Fin.ext (by omega)
    · have := b₁.isLt; omega
    · have := c₁.isLt; dsimp [p] at hσ; omega
    · have := a₂.isLt; omega
    · have := b₂.isLt; omega
    · congr 1; congr 1; congr 1; exact Fin.ext (by omega)
  have hcard_eq : Fintype.card idxType = Fintype.card (Fin m) := by
    simp only [idxType, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    omega
  let e : idxType ≃ Fin m :=
    Equiv.ofBijective toFinM ((Fintype.bijective_iff_injective_and_card toFinM).mpr ⟨hinj, hcard_eq⟩)
  -- Compose measure-preserving equivalences:
  -- (Fin m → ℝ) ≃ᵐ (idxType → ℝ) ≃ᵐ (Unit → ℝ) × ((Fin p → ℝ) × ((Fin j → ℝ) × (Fin q → ℝ)))
  --             ≃ᵐ ℝ × ((Fin p → ℝ) × ((Fin j → ℝ) × (Fin q → ℝ)))
  let Φ₁ : (Fin m → ℝ) ≃ᵐ (idxType → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) e).symm
  let Φ₂ : (idxType → ℝ) ≃ᵐ (Unit → ℝ) × ((Fin p ⊕ (Fin j ⊕ Fin q)) → ℝ) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : idxType => ℝ)
  let Φ₃ : ((Fin p ⊕ (Fin j ⊕ Fin q)) → ℝ) ≃ᵐ (Fin p → ℝ) × ((Fin j ⊕ Fin q) → ℝ) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)
  let Φ₄ : ((Fin j ⊕ Fin q) → ℝ) ≃ᵐ (Fin j → ℝ) × (Fin q → ℝ) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)
  let Φ₅ : (Unit → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique Unit ℝ
  let Φ : (Fin m → ℝ) ≃ᵐ ℝ × ((Fin p → ℝ) × ((Fin j → ℝ) × (Fin q → ℝ))) :=
    Φ₁.trans (Φ₂.trans (MeasurableEquiv.prodCongr Φ₅
      (Φ₃.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) Φ₄))))
  have hmp₁ : MeasurePreserving Φ₁ volume volume :=
    (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin m => (volume : Measure ℝ)) e).symm
  have hmp₂ : MeasurePreserving Φ₂ volume (volume.prod volume) :=
    MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ : idxType => (volume : Measure ℝ))
  have hmp₃ : MeasurePreserving Φ₃ volume (volume.prod volume) :=
    MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ => (volume : Measure ℝ))
  have hmp₄ : MeasurePreserving Φ₄ volume (volume.prod volume) :=
    MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ => (volume : Measure ℝ))
  have hmp₅ : MeasurePreserving Φ₅ volume volume :=
    MeasureTheory.volume_preserving_funUnique Unit ℝ
  have hmpΦ : MeasurePreserving Φ volume
      (volume.prod (volume.prod (volume.prod volume))) :=
    (hmp₅.prod ((hmp₃.trans ((MeasurePreserving.id volume).prod hmp₄)))).comp (hmp₂.comp hmp₁)
  -- Characterize the target set T in the product space
  let T : Set (ℝ × ((Fin p → ℝ) × ((Fin j → ℝ) × (Fin q → ℝ)))) :=
    {u | u.1 ∈ Set.Ioo 0 (1 - s) ∧
      u.2.1 ∈ openSimplex p 0 u.1 ∧
      u.2.2.1 ∈ openSimplex j u.1 (u.1 + s) ∧
      u.2.2.2 ∈ openSimplex q (u.1 + s) 1}
  have hΦ_apply : ∀ (w : Fin m → ℝ),
      Φ w = (w x₀, (fun a : Fin p => w (e (Sum.inr (Sum.inl a))),
        (fun b : Fin j => w (e (Sum.inr (Sum.inr (Sum.inl b)))),
          fun c : Fin q => w (e (Sum.inr (Sum.inr (Sum.inr c))))))) := by
    intro w
    have hx0 : e (Sum.inl ()) = x₀ := by
      ext; rfl
    change (w (e (Sum.inl ())), (fun a : Fin p => w (e (Sum.inr (Sum.inl a))),
      (fun b : Fin j => w (e (Sum.inr (Sum.inr (Sum.inl b)))),
        fun c : Fin q => w (e (Sum.inr (Sum.inr (Sum.inr c))))))) = _
    rw [hx0]
  have hpre : openCell x₀ s σ = Φ ⁻¹' T := by
    ext w
    rw [Set.mem_preimage, hΦ_apply]
    dsimp only [T, openSimplex, Set.mem_ofPred_eq]
    -- Helper: map position r : Fin (m + 1) to extPt x₀ s w (σ.symm r)
    have hval_p : extPt x₀ s w (σ.symm ⟨p, (σ x₀.castSucc).isLt⟩) = w x₀ := by
      have : σ.symm ⟨p, (σ x₀.castSucc).isLt⟩ = x₀.castSucc := by
        apply σ.injective; simp [p]
      rw [this, extPt_castSucc]
    have hval_pk : extPt x₀ s w (σ.symm ⟨p + (j + 1), by omega⟩) = w x₀ + s := by
      have : σ.symm ⟨p + (j + 1), by omega⟩ = Fin.last m := by
        apply σ.injective; simp [Fin.ext_iff, hdiff, p]
      rw [this, extPt_last]
    have hval_a : ∀ a : Fin p,
        w (e (Sum.inr (Sum.inl a))) = extPt x₀ s w (σ.symm ⟨a.val, by omega⟩) := by
      intro a
      calc w (e (Sum.inr (Sum.inl a)))
          = extPt x₀ s w (toFinM (Sum.inr (Sum.inl a))).castSucc := (extPt_castSucc x₀ s w _).symm
        _ = extPt x₀ s w (σ.symm ⟨a.val, by omega⟩) :=
            congrArg (extPt x₀ s w) (hcast (Sum.inr (Sum.inl a)))
    have hval_b : ∀ b : Fin j,
        w (e (Sum.inr (Sum.inr (Sum.inl b)))) = extPt x₀ s w (σ.symm ⟨p + 1 + b.val, by omega⟩) := by
      intro b
      calc w (e (Sum.inr (Sum.inr (Sum.inl b))))
          = extPt x₀ s w (toFinM (Sum.inr (Sum.inr (Sum.inl b)))).castSucc := (extPt_castSucc x₀ s w _).symm
        _ = extPt x₀ s w (σ.symm ⟨p + 1 + b.val, by omega⟩) :=
            congrArg (extPt x₀ s w) (hcast (Sum.inr (Sum.inr (Sum.inl b))))
    have hval_c : ∀ c : Fin q,
        w (e (Sum.inr (Sum.inr (Sum.inr c)))) = extPt x₀ s w (σ.symm ⟨p + (j + 1) + 1 + c.val, by omega⟩) := by
      intro c
      calc w (e (Sum.inr (Sum.inr (Sum.inr c))))
          = extPt x₀ s w (toFinM (Sum.inr (Sum.inr (Sum.inr c)))).castSucc := (extPt_castSucc x₀ s w _).symm
        _ = extPt x₀ s w (σ.symm ⟨p + (j + 1) + 1 + c.val, by omega⟩) :=
            congrArg (extPt x₀ s w) (hcast (Sum.inr (Sum.inr (Sum.inr c))))
    constructor
    · intro hw
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simpa [extPt_castSucc] using (hw.1 x₀.castSucc).1
      · have := (hw.1 (Fin.last m)).2; rw [extPt_last] at this; linarith
      · intro a
        rw [hval_a]
        refine ⟨(hw.1 _).1, ?_⟩
        rw [← hval_p]
        exact hw.2 _ _ (by simp [Fin.lt_def, a.isLt])
      · intro a₁ a₂ hlt
        dsimp only
        rw [hval_a, hval_a]
        exact hw.2 _ _ (by simp only [Equiv.apply_symm_apply, Fin.lt_def]; exact hlt)
      · intro b
        rw [hval_b, ← hval_pk, ← hval_p]
        exact ⟨hw.2 _ _ (by simp only [Equiv.apply_symm_apply, Fin.lt_def]; omega),
          hw.2 _ _ (by simp only [Equiv.apply_symm_apply, Fin.lt_def]; have := b.isLt; omega)⟩
      · intro b₁ b₂ hlt
        dsimp only
        rw [hval_b, hval_b]
        exact hw.2 _ _ (by simp only [Equiv.apply_symm_apply, Fin.lt_def]; exact Nat.add_lt_add_left hlt (p + 1))
      · intro c
        rw [hval_c, ← hval_pk]
        exact ⟨hw.2 _ _ (by simp only [Equiv.apply_symm_apply, Fin.lt_def]; omega), (hw.1 _).2⟩
      · intro c₁ c₂ hlt
        dsimp only
        rw [hval_c, hval_c]
        exact hw.2 _ _ (by simp only [Equiv.apply_symm_apply, Fin.lt_def]; exact Nat.add_lt_add_left hlt (p + (j + 1) + 1))
    · rintro ⟨⟨ht0, ht1⟩, ⟨ha_bnd, ha_sm⟩, ⟨hb_bnd, hb_sm⟩, ⟨hc_bnd, hc_sm⟩⟩
      -- Prove StrictMono (fun r : Fin (m + 1) => extPt x₀ s w (σ.symm r)) and values in (0, 1)
      have hpos_val : ∀ r : Fin (m + 1),
          (0 < extPt x₀ s w (σ.symm r) ∧ extPt x₀ s w (σ.symm r) < 1) := by
        intro r
        by_cases h1 : r.val < p
        · have h := ha_bnd ⟨r.val, h1⟩
          rw [hval_a] at h
          exact ⟨h.1, by linarith⟩
        · by_cases h2 : r.val = p
          · have hr : r = ⟨p, (σ x₀.castSucc).isLt⟩ := Fin.ext h2
            rw [hr, hval_p]
            exact ⟨ht0, by linarith⟩
          · by_cases h3 : r.val < p + (j + 1)
            · have hb := hb_bnd ⟨r.val - (p + 1), by omega⟩
              rw [hval_b] at hb
              have hr : (⟨p + 1 + (r.val - (p + 1)), by omega⟩ : Fin (m + 1)) = r := by
                ext; dsimp; omega
              rw [hr] at hb
              exact ⟨by linarith, by linarith⟩
            · by_cases h4 : r.val = p + (j + 1)
              · have hr : r = ⟨p + (j + 1), by omega⟩ := Fin.ext h4
                rw [hr, hval_pk]
                exact ⟨by linarith, by linarith⟩
              · have hc := hc_bnd ⟨r.val - (p + (j + 1) + 1), by have := r.isLt; omega⟩
                rw [hval_c] at hc
                have hr : (⟨p + (j + 1) + 1 + (r.val - (p + (j + 1) + 1)), by omega⟩ : Fin (m + 1)) = r := by
                  ext; dsimp; omega
                rw [hr] at hc
                exact ⟨by linarith, hc.2⟩
      have hmono : ∀ r₁ r₂ : Fin (m + 1), r₁ < r₂ →
          extPt x₀ s w (σ.symm r₁) < extPt x₀ s w (σ.symm r₂) := by
        -- Compare via position relative to p and p + j + 1
        have hlt_p : ∀ r : Fin (m + 1), r.val < p → extPt x₀ s w (σ.symm r) < w x₀ := by
          intro r hr
          have := (ha_bnd ⟨r.val, hr⟩).2
          rwa [hval_a] at this
        have hgt_p : ∀ r : Fin (m + 1), p < r.val → r.val < p + (j + 1) →
            w x₀ < extPt x₀ s w (σ.symm r) ∧ extPt x₀ s w (σ.symm r) < w x₀ + s := by
          intro r hr1 hr2
          have hb := hb_bnd ⟨r.val - (p + 1), by omega⟩
          rw [hval_b] at hb
          have hr : (⟨p + 1 + (r.val - (p + 1)), by omega⟩ : Fin (m + 1)) = r := by
            ext; dsimp; omega
          rwa [hr] at hb
        have hgt_pk : ∀ r : Fin (m + 1), p + (j + 1) < r.val →
            w x₀ + s < extPt x₀ s w (σ.symm r) := by
          intro r hr
          have hc := (hc_bnd ⟨r.val - (p + (j + 1) + 1), by have := r.isLt; omega⟩).1
          rw [hval_c] at hc
          have hr' : (⟨p + (j + 1) + 1 + (r.val - (p + (j + 1) + 1)), by omega⟩ : Fin (m + 1)) = r := by
            ext; dsimp; omega
          rwa [hr'] at hc
        intro r₁ r₂ hlt
        change (r₁ : ℕ) < (r₂ : ℕ) at hlt
        by_cases h1 : (r₁ : ℕ) < p
        · by_cases h2 : (r₂ : ℕ) < p
          · have hsm := ha_sm (show (⟨r₁.val, h1⟩ : Fin p) < ⟨r₂.val, h2⟩ by simp [Fin.lt_def, hlt])
            dsimp only at hsm
            rwa [hval_a, hval_a] at hsm
          · have hl := hlt_p r₁ h1
            by_cases h2' : (r₂ : ℕ) = p
            · rw [show r₂ = ⟨p, (σ x₀.castSucc).isLt⟩ from Fin.ext h2', hval_p]; exact hl
            · by_cases h2'' : (r₂ : ℕ) < p + (j + 1)
              · exact hl.trans (hgt_p r₂ (by omega) h2'').1
              · by_cases h2''' : (r₂ : ℕ) = p + (j + 1)
                · rw [show r₂ = ⟨p + (j + 1), by omega⟩ from Fin.ext h2''', hval_pk]; linarith
                · have := hgt_pk r₂ (by omega); linarith
        · by_cases h1' : (r₁ : ℕ) = p
          · rw [show r₁ = ⟨p, (σ x₀.castSucc).isLt⟩ from Fin.ext h1', hval_p]
            by_cases h2'' : (r₂ : ℕ) < p + (j + 1)
            · exact (hgt_p r₂ (by omega) h2'').1
            · by_cases h2''' : (r₂ : ℕ) = p + (j + 1)
              · rw [show r₂ = ⟨p + (j + 1), by omega⟩ from Fin.ext h2''', hval_pk]; linarith
              · have := hgt_pk r₂ (by omega); linarith
          · by_cases h1'' : (r₁ : ℕ) < p + (j + 1)
            · by_cases h2'' : (r₂ : ℕ) < p + (j + 1)
              · have hsm := hb_sm (show (⟨r₁.val - (p + 1), by omega⟩ : Fin j) <
                    ⟨r₂.val - (p + 1), by omega⟩ by simp [Fin.lt_def]; omega)
                dsimp only at hsm
                rw [hval_b, hval_b] at hsm
                have hr1 : (⟨p + 1 + (r₁.val - (p + 1)), by omega⟩ : Fin (m + 1)) = r₁ := by
                  ext; dsimp; omega
                have hr2 : (⟨p + 1 + (r₂.val - (p + 1)), by omega⟩ : Fin (m + 1)) = r₂ := by
                  ext; dsimp; omega
                rwa [hr1, hr2] at hsm
              · have hl := (hgt_p r₁ (by omega) h1'').2
                by_cases h2''' : (r₂ : ℕ) = p + (j + 1)
                · rw [show r₂ = ⟨p + (j + 1), by omega⟩ from Fin.ext h2''', hval_pk]; exact hl
                · have := hgt_pk r₂ (by omega); linarith
            · by_cases h1''' : (r₁ : ℕ) = p + (j + 1)
              · rw [show r₁ = ⟨p + (j + 1), by omega⟩ from Fin.ext h1''', hval_pk]
                exact hgt_pk r₂ (by omega)
              · have hsm := hc_sm (show (⟨r₁.val - (p + (j + 1) + 1), by have := r₁.isLt; omega⟩ : Fin q) <
                    ⟨r₂.val - (p + (j + 1) + 1), by have := r₂.isLt; omega⟩ by simp [Fin.lt_def]; omega)
                dsimp only at hsm
                rw [hval_c, hval_c] at hsm
                have hr1 : (⟨p + (j + 1) + 1 + (r₁.val - (p + (j + 1) + 1)), by omega⟩ : Fin (m + 1)) = r₁ := by
                  ext; dsimp; omega
                have hr2 : (⟨p + (j + 1) + 1 + (r₂.val - (p + (j + 1) + 1)), by omega⟩ : Fin (m + 1)) = r₂ := by
                  ext; dsimp; omega
                rwa [hr1, hr2] at hsm
      refine ⟨fun a => ?_, fun a b hab => ?_⟩
      · simpa using hpos_val (σ a)
      · simpa using hmono (σ a) (σ b) hab
  -- Now evaluate volume (Φ ⁻¹' T) via Tonelli (Measure.prod_apply)
  have hT_meas : MeasurableSet T := by
    have h1 : T = Φ.symm ⁻¹' (openCell x₀ s σ) := by
      ext u
      rw [Set.mem_preimage, hpre, Set.mem_preimage, MeasurableEquiv.apply_symm_apply]
    rw [h1]
    exact Φ.symm.measurable (isOpen_openCell x₀ s σ).measurableSet
  rw [hpre, hmpΦ.measure_preimage hT_meas.nullMeasurableSet, MeasureTheory.Measure.prod_apply hT_meas]
  have hslice : ∀ t : ℝ,
      (volume.prod (volume.prod volume)) (Prod.mk t ⁻¹' T) =
        Set.indicator (Set.Ioo 0 (1 - s))
          (fun t : ℝ => ENNReal.ofReal
            ((t ^ p / (p.factorial : ℝ)) * (s ^ j / (j.factorial : ℝ)) *
              ((1 - s - t) ^ q / (q.factorial : ℝ)))) t := by
    intro t
    by_cases ht : t ∈ Set.Ioo 0 (1 - s)
    · rw [Set.indicator_of_mem ht]
      have hset : Prod.mk t ⁻¹' T =
          openSimplex p 0 t ×ˢ (openSimplex j t (t + s) ×ˢ openSimplex q (t + s) 1) := by
        ext ⟨z₁, z₂, z₃⟩
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq, T, ht, true_and]
      rw [hset, Measure.prod_prod, Measure.prod_prod,
        volume_openSimplex p ht.1.le,
        volume_openSimplex j (by linarith : t ≤ t + s),
        volume_openSimplex q (by linarith [ht.2] : t + s ≤ 1)]
      have hsub1 : t - 0 = t := sub_zero t
      have hsub2 : t + s - t = s := by ring
      have hsub3 : 1 - (t + s) = 1 - s - t := by ring
      have ht0 : 0 ≤ t := ht.1.le
      rw [hsub1, hsub2, hsub3,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ s ^ j / (j.factorial : ℝ)),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ t ^ p / (p.factorial : ℝ))]
      congr 1; ring
    · rw [Set.indicator_of_notMem ht]
      have hset : Prod.mk t ⁻¹' T = ∅ := by
        ext ⟨z₁, z₂, z₃⟩
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, T, ht, false_and]
      rw [hset, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Ioo]
  let g : ℝ → ℝ := fun t =>
    (t ^ p / (p.factorial : ℝ)) * (s ^ j / (j.factorial : ℝ)) * ((1 - s - t) ^ q / (q.factorial : ℝ))
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg_nn : ∀ t ∈ Set.Ioo 0 (1 - s), 0 ≤ g t := by
    intro t ht
    have h1 : 0 ≤ t := ht.1.le
    have h2 : 0 ≤ 1 - s - t := by linarith [ht.2]
    dsimp [g]
    positivity
  have hlint : ∫⁻ t in Set.Ioo 0 (1 - s), ENNReal.ofReal (g t) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..(1 - s), g t) := by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (hg_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioo hg_nn)]
    congr 1
    rw [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 1 - s),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hlint]
  congr 1
  -- Compute ∫ t in 0..(1 - s), g t via substitution t = (1 - s) * u
  have hpull : ∫ t in (0 : ℝ)..(1 - s), g t =
      (s ^ j / ((p.factorial : ℝ) * (j.factorial : ℝ) * (q.factorial : ℝ))) *
        ∫ t in (0 : ℝ)..(1 - s), t ^ p * (1 - s - t) ^ q := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext t; dsimp [g]; ring
  rw [hpull]
  have hsub : ∫ t in (0 : ℝ)..(1 - s), t ^ p * (1 - s - t) ^ q =
      (1 - s) ^ (p + q + 1) * ∫ u in (0 : ℝ)..1, u ^ p * (1 - u) ^ q := by
    have h1s_pos : 0 < 1 - s := by linarith
    have h1s_ne : 1 - s ≠ 0 := ne_of_gt h1s_pos
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun t : ℝ => t ^ p * (1 - s - t) ^ q) h1s_ne (a := (0 : ℝ)) (b := 1)
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    have hrew : (∫ u in (0 : ℝ)..1, ((1 - s) * u) ^ p * (1 - s - (1 - s) * u) ^ q) =
        (1 - s) ^ (p + q) * ∫ u in (0 : ℝ)..1, u ^ p * (1 - u) ^ q := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext u
      have hfac : 1 - s - (1 - s) * u = (1 - s) * (1 - u) := by ring
      rw [hfac, mul_pow, mul_pow, pow_add]
      ring
    rw [hrew] at hcomp
    have hmul := congrArg (fun x => (1 - s) * x) hcomp
    have hlhs : (1 - s) * ((1 - s)⁻¹ * ∫ x in (0 : ℝ)..(1 - s), x ^ p * (1 - s - x) ^ q) =
        ∫ x in (0 : ℝ)..(1 - s), x ^ p * (1 - s - x) ^ q := by
      rw [← mul_assoc, mul_inv_cancel₀ h1s_ne, one_mul]
    rw [hlhs] at hmul
    rw [← hmul, pow_succ]
    ring
  rw [hsub, integral_pow_mul_one_sub_pow]
  have hpq1 : p + q + 1 = m - j := by omega
  rw [hpq1]
  have hchoose : (Nat.choose m j : ℝ) * (j.factorial : ℝ) * ((m - j).factorial : ℝ) =
      (m.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj.le
  have hpf : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hqf : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  have hmj : ((m - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - j))
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  calc (s ^ j / ((p.factorial : ℝ) * (j.factorial : ℝ) * (q.factorial : ℝ))) *
          ((1 - s) ^ (m - j) * ((p.factorial : ℝ) * (q.factorial : ℝ) / ((m - j).factorial : ℝ)))
      = s ^ j * (1 - s) ^ (m - j) / ((j.factorial : ℝ) * ((m - j).factorial : ℝ)) := by
        field_simp [hpf, hjf, hqf, hmj]
    _ = ((Nat.choose m j : ℝ) * (j.factorial : ℝ) * ((m - j).factorial : ℝ)) *
          (s ^ j * (1 - s) ^ (m - j)) /
          ((j.factorial : ℝ) * ((m - j).factorial : ℝ) * (m.factorial : ℝ)) := by
        rw [hchoose]; field_simp [hjf, hmj, hmf]
    _ = (Nat.choose m j : ℝ) * s ^ j * (1 - s) ^ (m - j) / (m.factorial : ℝ) := by
        field_simp [hjf, hmj, hmf]

private lemma volume_sliceSet_pos {m : ℕ} (P : Poset (Fin (m + 1))) (x₀ : Fin m)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (m.factorial : ℝ) * (volume (sliceSet P x₀ s)).toReal =
      bernV (fun k => (countDiff P x₀.castSucc (Fin.last m) k : ℝ)) m s := by
  classical
  let L_lt : Finset (Equiv.Perm (Fin (m + 1))) :=
    (linExtFinset P).filter (fun σ => σ x₀.castSucc < σ (Fin.last m))
  have hsub : ∀ σ ∈ L_lt, openCell x₀ s σ ⊆ sliceSet P x₀ s := by
    intro σ hσ w hw
    have hσ_ext : σ ∈ linExtFinset P := (Finset.mem_filter.mp hσ).1
    refine ⟨fun a => ⟨(hw.1 a).1.le, (hw.1 a).2.le⟩, fun a b hab => ?_⟩
    by_cases heq : a = b
    · rw [heq]
    · have hlt : P.po.lt a b := (P.po.lt_iff_le_not_ge a b).mpr
        ⟨hab, fun hba => heq (P.po.le_antisymm a b hab hba)⟩
      exact (hw.2 a b ((mem_linExtFinset.mp hσ_ext) a b hlt)).le
  have hdisj : Set.PairwiseDisjoint (L_lt : Set (Equiv.Perm (Fin (m + 1)))) (openCell x₀ s) := by
    intro σ₁ _ σ₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro w h1 h2
    have hsm1 : StrictMono (extPt x₀ s w ∘ σ₁.symm) := fun i j hij => by
      simpa using h1.2 (σ₁.symm i) (σ₁.symm j) (by simpa using hij)
    have hsm2 : StrictMono (extPt x₀ s w ∘ σ₂.symm) := fun i j hij => by
      simpa using h2.2 (σ₂.symm i) (σ₂.symm j) (by simpa using hij)
    have heq := strictMono_perm_eq hsm1 hsm2
    exact hne (by simpa using congrArg Equiv.symm heq)
  have hdiff_null : volume (sliceSet P x₀ s \ ⋃ σ ∈ L_lt, openCell x₀ s σ) = 0 := by
    let badBnd : Set (Fin m → ℝ) :=
      ⋃ a : Fin (m + 1), ({w | extPt x₀ s w a = 0} ∪ {w | extPt x₀ s w a = 1})
    let badDiag : Set (Fin m → ℝ) :=
      ⋃ p : Fin (m + 1) × Fin (m + 1), if p.1 ≠ p.2 then {w | extPt x₀ s w p.1 = extPt x₀ s w p.2} else ∅
    have hsub_bad : sliceSet P x₀ s \ ⋃ σ ∈ L_lt, openCell x₀ s σ ⊆ badBnd ∪ badDiag := by
      intro w ⟨hwS, hwU⟩
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      have hstrict01 : ∀ a : Fin (m + 1), 0 < extPt x₀ s w a ∧ extPt x₀ s w a < 1 := by
        intro a
        have h0 : extPt x₀ s w a ≠ 0 := fun h => hnot.1 (Set.mem_iUnion.mpr ⟨a, Or.inl h⟩)
        have h1 : extPt x₀ s w a ≠ 1 := fun h => hnot.1 (Set.mem_iUnion.mpr ⟨a, Or.inr h⟩)
        exact ⟨lt_of_le_of_ne (hwS.1 a).1 h0.symm, lt_of_le_of_ne (hwS.1 a).2 h1⟩
      have hinj : Function.Injective (extPt x₀ s w) := by
        intro a b hab
        by_contra hne
        exact hnot.2 (Set.mem_iUnion.mpr ⟨(a, b), by simp [hne, hab]⟩)
      let π := Tuple.sort (extPt x₀ s w)
      let σ : Equiv.Perm (Fin (m + 1)) := π.symm
      have hsm : StrictMono (extPt x₀ s w ∘ π) :=
        (Tuple.monotone_sort (extPt x₀ s w)).strictMono_of_injective (hinj.comp π.injective)
      have hord_iff : ∀ a b : Fin (m + 1), σ a < σ b ↔ extPt x₀ s w a < extPt x₀ s w b := by
        intro a b
        have := (hsm.lt_iff_lt (a := σ a) (b := σ b)).symm
        simpa [σ, Function.comp_def] using this
      have hσ_mem : σ ∈ L_lt := by
        rw [Finset.mem_filter, mem_linExtFinset]
        refine ⟨fun a b hab => ?_, ?_⟩
        · have hle := hwS.2 a b ((P.po.lt_iff_le_not_ge a b).mp hab).1
          have hne : a ≠ b := fun h => by rw [h] at hab; exact @lt_irrefl _ P.po.toPreorder b hab
          have hne_val : extPt x₀ s w a ≠ extPt x₀ s w b := fun h => hne (hinj h)
          exact (hord_iff a b).mpr (lt_of_le_of_ne hle hne_val)
        · rw [hord_iff, extPt_castSucc, extPt_last]; linarith
      have hw_cell : w ∈ openCell x₀ s σ :=
        ⟨hstrict01, fun a b hab => (hord_iff a b).mp hab⟩
      exact hwU (Set.mem_iUnion₂.mpr ⟨σ, hσ_mem, hw_cell⟩)
    have hbadBnd_null : volume badBnd = 0 := by
      refine measure_iUnion_null (fun a => measure_union_null ?_ ?_)
      · refine Fin.lastCases ?_ ?_ a
        · have heq : {w : Fin m → ℝ | extPt x₀ s w (Fin.last m) = 0} =
              {w : Fin m → ℝ | w x₀ = -s} := by
            ext w; simp [extPt_last]; constructor <;> intro h <;> linarith
          rw [heq]; exact volume_coord_eq x₀ (-s)
        · intro i
          have heq : {w : Fin m → ℝ | extPt x₀ s w i.castSucc = 0} =
              {w : Fin m → ℝ | w i = 0} := by
            ext w; simp [extPt_castSucc]
          rw [heq]; exact volume_coord_eq i 0
      · refine Fin.lastCases ?_ ?_ a
        · have heq : {w : Fin m → ℝ | extPt x₀ s w (Fin.last m) = 1} =
              {w : Fin m → ℝ | w x₀ = 1 - s} := by
            ext w; simp [extPt_last]; constructor <;> intro h <;> linarith
          rw [heq]; exact volume_coord_eq x₀ (1 - s)
        · intro i
          have heq : {w : Fin m → ℝ | extPt x₀ s w i.castSucc = 1} =
              {w : Fin m → ℝ | w i = 1} := by
            ext w; simp [extPt_castSucc]
          rw [heq]; exact volume_coord_eq i 1
    have hbadDiag_null : volume badDiag = 0 := by
      have hdiag : ∀ a b : Fin (m + 1), a ≠ b →
          volume {w : Fin m → ℝ | extPt x₀ s w a = extPt x₀ s w b} = 0 := by
        intro a
        refine Fin.lastCases ?_ ?_ a
        · intro b
          refine Fin.lastCases ?_ ?_ b
          · intro hne; exact absurd rfl hne
          · intro j _
            by_cases hj : j = x₀
            · rw [hj]
              have : {w : Fin m → ℝ | extPt x₀ s w (Fin.last m) = extPt x₀ s w x₀.castSucc} = ∅ := by
                ext w; simp [extPt_last, extPt_castSucc]; linarith
              rw [this, measure_empty]
            · have heq : {w : Fin m → ℝ | extPt x₀ s w (Fin.last m) = extPt x₀ s w j.castSucc} =
                  {w : Fin m → ℝ | w j - w x₀ = s} := by
                ext w; simp [extPt_last, extPt_castSucc]; constructor <;> intro h <;> linarith
              rw [heq]; exact volume_coord_sub_eq hj s
        · intro i b
          refine Fin.lastCases ?_ ?_ b
          · intro _
            by_cases hi : i = x₀
            · rw [hi]
              have : {w : Fin m → ℝ | extPt x₀ s w x₀.castSucc = extPt x₀ s w (Fin.last m)} = ∅ := by
                ext w; simp [extPt_last, extPt_castSucc]; linarith
              rw [this, measure_empty]
            · have heq : {w : Fin m → ℝ | extPt x₀ s w i.castSucc = extPt x₀ s w (Fin.last m)} =
                  {w : Fin m → ℝ | w i - w x₀ = s} := by
                ext w; simp [extPt_last, extPt_castSucc]; constructor <;> intro h <;> linarith
              rw [heq]; exact volume_coord_sub_eq hi s
          · intro j hne
            have hij : i ≠ j := fun h => hne (by rw [h])
            have heq : {w : Fin m → ℝ | extPt x₀ s w i.castSucc = extPt x₀ s w j.castSucc} =
                {w : Fin m → ℝ | w i - w j = 0} := by
              ext w; simp [extPt_castSucc, sub_eq_zero]
            rw [heq]; exact volume_coord_sub_eq hij 0
      refine measure_iUnion_null (fun ⟨a, b⟩ => ?_)
      by_cases hne : a ≠ b
      · rw [if_pos hne]; exact hdiag a b hne
      · simp [hne]
    exact measure_mono_null hsub_bad (measure_union_null hbadBnd_null hbadDiag_null)
  have hvol_eq : volume (sliceSet P x₀ s) = ∑ σ ∈ L_lt, volume (openCell x₀ s σ) := by
    have huni_sub : (⋃ σ ∈ L_lt, openCell x₀ s σ) ⊆ sliceSet P x₀ s :=
      Set.iUnion₂_subset hsub
    have huni : (⋃ σ ∈ L_lt, openCell x₀ s σ) ∪ (sliceSet P x₀ s \ ⋃ σ ∈ L_lt, openCell x₀ s σ) =
        sliceSet P x₀ s := Set.union_sdiff_cancel huni_sub
    have hU_meas : MeasurableSet (⋃ σ ∈ L_lt, openCell x₀ s σ) :=
      Finset.measurableSet_biUnion L_lt (fun σ _ => (isOpen_openCell x₀ s σ).measurableSet)
    have h1 : volume (sliceSet P x₀ s) = volume (⋃ σ ∈ L_lt, openCell x₀ s σ) := by
      conv_lhs => rw [← huni]
      rw [measure_union disjoint_sdiff_self_right
        ((isClosed_sliceSet P x₀ s).measurableSet.diff hU_meas), hdiff_null, add_zero]
    rw [h1, measure_biUnion_finset hdisj (fun σ _ => (isOpen_openCell x₀ s σ).measurableSet)]
  -- Group sum over L_lt by j ∈ Finset.range m
  have hbi : L_lt = (Finset.range m).biUnion (fun j => diffSet P x₀.castSucc (Fin.last m) (j + 1)) := by
    ext σ
    simp only [L_lt, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, diffSet]
    constructor
    · rintro ⟨hσ, hlt⟩
      have hlt' : (σ x₀.castSucc : ℕ) < (σ (Fin.last m) : ℕ) := hlt
      have hy : (σ (Fin.last m) : ℕ) < m + 1 := (σ (Fin.last m)).isLt
      exact ⟨(σ (Fin.last m) : ℕ) - (σ x₀.castSucc : ℕ) - 1, by omega, hσ, by omega⟩
    · rintro ⟨j, _, hσ, heq⟩
      exact ⟨hσ, show (σ x₀.castSucc : ℕ) < (σ (Fin.last m) : ℕ) by omega⟩
  have hdisj_bi : Set.PairwiseDisjoint (Finset.range m : Set ℕ)
      (fun j => diffSet P x₀.castSucc (Fin.last m) (j + 1)) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro σ h1 h2
    simp only [diffSet, Finset.mem_filter] at h1 h2
    exact hij (by omega)
  rw [hvol_eq, hbi, Finset.sum_biUnion hdisj_bi]
  have hterm : ∀ j ∈ Finset.range m,
      ∑ σ ∈ diffSet P x₀.castSucc (Fin.last m) (j + 1), volume (openCell x₀ s σ) =
        ENNReal.ofReal ((Nat.choose m j : ℝ) * (countDiff P x₀.castSucc (Fin.last m) (j + 1) : ℝ) *
          s ^ j * (1 - s) ^ (m - j) / (m.factorial : ℝ)) := by
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    have hcongr : ∑ σ ∈ diffSet P x₀.castSucc (Fin.last m) (j + 1), volume (openCell x₀ s σ) =
        ∑ _σ ∈ diffSet P x₀.castSucc (Fin.last m) (j + 1),
          ENNReal.ofReal ((Nat.choose m j : ℝ) * s ^ j * (1 - s) ^ (m - j) / (m.factorial : ℝ)) := by
      apply Finset.sum_congr rfl
      intro σ hσ
      exact volume_openCell x₀ hs0 hs1 hjm (Finset.mem_filter.mp hσ).2
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← countDiff,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1; ring
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => by
    have : 0 ≤ 1 - s := by linarith
    positivity)]
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range m,
      (Nat.choose m j : ℝ) * (countDiff P x₀.castSucc (Fin.last m) (j + 1) : ℝ) *
        s ^ j * (1 - s) ^ (m - j) / (m.factorial : ℝ) :=
    Finset.sum_nonneg (fun j _ => by
      have : 0 ≤ 1 - s := by linarith
      have : 0 ≤ s := hs0.le
      positivity)
  rw [ENNReal.toReal_ofReal hsum_nn, ← Finset.sum_div]
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  exact mul_div_cancel₀ _ hmf

private lemma volume_sliceSet_neg {m : ℕ} (P : Poset (Fin (m + 1))) (x₀ : Fin m)
    {s : ℝ} (hs0 : -1 < s) (hs1 : s < 0) :
    (m.factorial : ℝ) * (volume (sliceSet P x₀ s)).toReal =
      bernV (fun k => (countDiff P (Fin.last m) x₀.castSucc k : ℝ)) m (-s) := by
  let sw : Equiv.Perm (Fin (m + 1)) := Equiv.swap x₀.castSucc (Fin.last m)
  let P' : Poset (Fin (m + 1)) := ⟨@PartialOrder.lift _ _ P.po sw sw.injective⟩
  let v : Fin m → ℝ := Pi.single x₀ s
  have hpre : sliceSet P x₀ s = (fun w => w + v) ⁻¹' (sliceSet P' x₀ (-s)) := by
    have hext : ∀ (w : Fin m → ℝ) (a : Fin (m + 1)),
        extPt x₀ (-s) (w + v) a = extPt x₀ s w (sw a) := by
      intro w a
      refine Fin.lastCases ?_ ?_ a
      · simp [extPt_last, extPt_castSucc, sw, v]
      · intro i
        by_cases hi : i = x₀
        · subst hi; simp [extPt_castSucc, extPt_last, sw, v]
        · have hne1 : i.castSucc ≠ x₀.castSucc := fun h => hi (Fin.castSucc_injective m h)
          have hne2 : i.castSucc ≠ Fin.last m := Fin.castSucc_ne_last i
          simp [extPt_castSucc, sw, v, Equiv.swap_apply_of_ne_of_ne hne1 hne2, hi]
    ext w
    simp only [Set.mem_preimage, sliceSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun a => ?_, fun a b hab => ?_⟩
      · rw [hext]; exact h1 (sw a)
      · rw [hext, hext]; exact h2 (sw a) (sw b) hab
    · rintro ⟨h1, h2⟩
      refine ⟨fun a => ?_, fun a b hab => ?_⟩
      · have := h1 (sw a); rw [hext, Equiv.swap_apply_self] at this; exact this
      · have hab' : P'.po.le (sw a) (sw b) := by
          change P.po.le (sw (sw a)) (sw (sw b))
          simpa [sw] using hab
        have := h2 (sw a) (sw b) hab'
        simpa [hext, sw] using this
  have hvol : volume (sliceSet P x₀ s) = volume (sliceSet P' x₀ (-s)) := by
    rw [hpre, (measurePreserving_add_right volume v).measure_preimage
      (isClosed_sliceSet P' x₀ (-s)).measurableSet.nullMeasurableSet]
  rw [hvol, volume_sliceSet_pos P' x₀ (by linarith) (by linarith)]
  have hcount : ∀ k : ℕ, countDiff P' x₀.castSucc (Fin.last m) k =
      countDiff P (Fin.last m) x₀.castSucc k := by
    intro k
    classical
    unfold countDiff
    apply Finset.card_bij (fun σ _ => sw.trans σ)
    · intro σ hσ
      simp only [diffSet, Finset.mem_filter, mem_linExtFinset] at hσ ⊢
      refine ⟨fun a b hab => ?_, ?_⟩
      · have hlt' : P'.po.lt (sw a) (sw b) := by
          rw [P'.po.lt_iff_le_not_ge]
          change P.po.le (sw (sw a)) (sw (sw b)) ∧ ¬ P.po.le (sw (sw b)) (sw (sw a))
          simpa [sw] using (P.po.lt_iff_le_not_ge a b).mp hab
        exact hσ.1 (sw a) (sw b) hlt'
      · simpa [sw] using hσ.2
    · intro σ₁ _ σ₂ _ heq
      ext a
      have := Equiv.congr_fun heq (sw a)
      simpa [sw] using congrArg Fin.val this
    · intro τ hτ
      simp only [diffSet, Finset.mem_filter, mem_linExtFinset] at hτ
      refine ⟨sw.trans τ, ?_, ?_⟩
      · simp only [diffSet, Finset.mem_filter, mem_linExtFinset]
        refine ⟨fun a b hab => ?_, ?_⟩
        · have hlt' : P.po.lt (sw a) (sw b) := by
            rw [P.po.lt_iff_le_not_ge]
            exact (P'.po.lt_iff_le_not_ge a b).mp hab
          exact hτ.1 (sw a) (sw b) hlt'
        · simpa [sw] using hτ.2
      · ext a; simp [sw]
  simp_rw [hcount]

private theorem concave_bernV_of_brunn_minkowski {m : ℕ} (hm : 2 ≤ m)
    (P : Poset (Fin (m + 1))) (x₀ : Fin m)
    (hnxy : ¬ P.po.le x₀.castSucc (Fin.last m)) (hnyx : ¬ P.po.le (Fin.last m) x₀.castSucc)
    (ha1_pos : 0 < (countDiff P x₀.castSucc (Fin.last m) 1 : ℝ))
    (h1_symm : countDiff P x₀.castSucc (Fin.last m) 1 = countDiff P (Fin.last m) x₀.castSucc 1)
    (hBM : ∀ {A B : Set (Fin m → ℝ)}, IsCompact A → IsCompact B → A.Nonempty → B.Nonempty →
      (volume A).toReal ^ ((m : ℝ)⁻¹) + (volume B).toReal ^ ((m : ℝ)⁻¹) ≤
        (volume (A + B)).toReal ^ ((m : ℝ)⁻¹)) :
    let a : ℕ → ℝ := fun k => (countDiff P x₀.castSucc (Fin.last m) k : ℝ) /
      (countDiff P x₀.castSucc (Fin.last m) 1 : ℝ)
    let b : ℕ → ℝ := fun k => (countDiff P (Fin.last m) x₀.castSucc k : ℝ) /
      (countDiff P x₀.castSucc (Fin.last m) 1 : ℝ)
    ConcaveOn ℝ (Set.Icc (-1 : ℝ) 1)
      (fun s => if 0 ≤ s then (bernV a m s) ^ ((m : ℝ)⁻¹) else (bernV b m (-s)) ^ ((m : ℝ)⁻¹)) := by
  intro a b
  let f : ℝ → ℝ := fun s => (volume (sliceSet P x₀ s)).toReal ^ ((m : ℝ)⁻¹)
  have hf_conc : ConcaveOn ℝ (Set.Icc (-1 : ℝ) 1) f := by
    refine ⟨convex_Icc (-1) 1, ?_⟩
    intro s₁ hs₁ s₂ hs₂ p q hp hq hpq
    simp only [smul_eq_mul]
    by_cases hp0 : p = 0
    · subst hp0; simp at hpq; subst hpq; simp
    by_cases hq0 : q = 0
    · subst hq0; simp at hpq; subst hpq; simp
    have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    have hq_pos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
    have hA_comp : IsCompact (p • sliceSet P x₀ s₁) := (isCompact_sliceSet P x₀ s₁).smul p
    have hB_comp : IsCompact (q • sliceSet P x₀ s₂) := (isCompact_sliceSet P x₀ s₂).smul q
    have hA_ne : (p • sliceSet P x₀ s₁).Nonempty :=
      (sliceSet_nonempty P x₀ hnxy hnyx hs₁).smul_set
    have hB_ne : (q • sliceSet P x₀ s₂).Nonempty :=
      (sliceSet_nonempty P x₀ hnxy hnyx hs₂).smul_set
    have hbm := hBM hA_comp hB_comp hA_ne hB_ne
    have hsmul_vol : ∀ (c : ℝ) (hc : 0 < c) (S : Set (Fin m → ℝ)),
        (volume (c • S)).toReal ^ ((m : ℝ)⁻¹) = c * (volume S).toReal ^ ((m : ℝ)⁻¹) := by
      intro c hc S
      rw [MeasureTheory.Measure.addHaar_smul volume c S, Module.finrank_fin_fun,
        abs_of_nonneg (pow_nonneg hc.le m), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hc.le m),
        Real.mul_rpow (pow_nonneg hc.le m) ENNReal.toReal_nonneg]
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      have hcpow : (c ^ m) ^ ((m : ℝ)⁻¹) = c := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le, mul_inv_cancel₀ hm_ne, Real.rpow_one]
      rw [hcpow]
    rw [hsmul_vol p hp_pos, hsmul_vol q hq_pos] at hbm
    have hsub := sliceSet_affine_subset P x₀ (s₁ := s₁) (s₂ := s₂) hp hq hpq
    have hmono : (volume (p • sliceSet P x₀ s₁ + q • sliceSet P x₀ s₂)).toReal ≤
        (volume (sliceSet P x₀ (p * s₁ + q * s₂))).toReal :=
      ENNReal.toReal_mono (isCompact_sliceSet P x₀ (p * s₁ + q * s₂)).measure_lt_top.ne
        (measure_mono hsub)
    have hrpow_mono := Real.rpow_le_rpow ENNReal.toReal_nonneg hmono (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹)
    exact hbm.trans hrpow_mono
  let C : ℝ := ((m.factorial : ℝ) / (countDiff P x₀.castSucc (Fin.last m) 1 : ℝ)) ^ ((m : ℝ)⁻¹)
  have hC_pos : 0 < C := by
    have hmf : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    exact Real.rpow_pos_of_pos (div_pos hmf ha1_pos) _
  let g : ℝ → ℝ := fun s => C * f s
  have hg_conc : ConcaveOn ℝ (Set.Icc (-1 : ℝ) 1) g := by
    refine ⟨convex_Icc (-1) 1, ?_⟩
    intro x hx y hy p q hp hq hpq
    have h := hf_conc.2 hx hy hp hq hpq
    simp only [smul_eq_mul, g] at h ⊢
    nlinarith
  let W : ℝ → ℝ := fun s =>
    if 0 ≤ s then (bernV a m s) ^ ((m : ℝ)⁻¹) else (bernV b m (-s)) ^ ((m : ℝ)⁻¹)
  have ha1 : a 1 = 1 := div_self (ne_of_gt ha1_pos)
  have hb1 : b 1 = 1 := by dsimp [b]; rw [← h1_symm]; exact div_self (ne_of_gt ha1_pos)
  have hbern_scale : ∀ (c : ℕ → ℝ) (t : ℝ),
      bernV (fun k => c k / (countDiff P x₀.castSucc (Fin.last m) 1 : ℝ)) m t =
        bernV c m t / (countDiff P x₀.castSucc (Fin.last m) 1 : ℝ) := by
    intro c t
    unfold bernV
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _; ring
  have hg_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, g s = W s := by
    intro s hs
    have hV := volume_sliceSet_pos P x₀ hs.1 hs.2
    have hmf : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hscale : ((m.factorial : ℝ) / (countDiff P x₀.castSucc (Fin.last m) 1 : ℝ)) *
        (volume (sliceSet P x₀ s)).toReal = bernV a m s := by
      have : ((m.factorial : ℝ) / (countDiff P x₀.castSucc (Fin.last m) 1 : ℝ)) *
          (volume (sliceSet P x₀ s)).toReal =
          ((m.factorial : ℝ) * (volume (sliceSet P x₀ s)).toReal) /
            (countDiff P x₀.castSucc (Fin.last m) 1 : ℝ) := by ring
      rw [this, hV, ← hbern_scale]
    dsimp [g, C, f, W]
    rw [if_pos hs.1.le, ← Real.mul_rpow (div_nonneg hmf.le ha1_pos.le) ENNReal.toReal_nonneg, hscale]
  have hg_neg : ∀ s ∈ Set.Ioo (-1 : ℝ) 0, g s = W s := by
    intro s hs
    have hV := volume_sliceSet_neg P x₀ hs.1 hs.2
    have hmf : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hscale : ((m.factorial : ℝ) / (countDiff P x₀.castSucc (Fin.last m) 1 : ℝ)) *
        (volume (sliceSet P x₀ s)).toReal = bernV b m (-s) := by
      have : ((m.factorial : ℝ) / (countDiff P x₀.castSucc (Fin.last m) 1 : ℝ)) *
          (volume (sliceSet P x₀ s)).toReal =
          ((m.factorial : ℝ) * (volume (sliceSet P x₀ s)).toReal) /
            (countDiff P x₀.castSucc (Fin.last m) 1 : ℝ) := by ring
      rw [this, hV, ← hbern_scale]
    have hns : ¬ (0 : ℝ) ≤ s := not_le.mpr hs.2
    dsimp [g, C, f, W]
    rw [if_neg hns, ← Real.mul_rpow (div_nonneg hmf.le ha1_pos.le) ENNReal.toReal_nonneg, hscale]
  have hg_one : g 1 = W 1 := by
    have hsub : sliceSet P x₀ 1 ⊆ {w : Fin m → ℝ | w x₀ = 0} := by
      intro w hw
      have h1 := (hw.1 x₀.castSucc).1
      have h2 := (hw.1 (Fin.last m)).2
      rw [extPt_castSucc] at h1
      rw [extPt_last] at h2
      change w x₀ = 0
      linarith
    have hvol0 : volume (sliceSet P x₀ 1) = 0 :=
      measure_mono_null hsub (volume_coord_eq x₀ 0)
    have hW1 : W 1 = 0 := by
      dsimp [W]
      rw [if_pos (by norm_num : (0 : ℝ) ≤ 1), bernV_one, Real.zero_rpow (by positivity)]
    dsimp [g, f]
    rw [hvol0, ENNReal.toReal_zero, Real.zero_rpow (by positivity), mul_zero, hW1]
  have hg_negone : g (-1) = W (-1) := by
    have hsub : sliceSet P x₀ (-1) ⊆ {w : Fin m → ℝ | w x₀ = 1} := by
      intro w hw
      have h1 := (hw.1 x₀.castSucc).2
      have h2 := (hw.1 (Fin.last m)).1
      rw [extPt_castSucc] at h1
      rw [extPt_last] at h2
      change w x₀ = 1
      linarith
    have hvol0 : volume (sliceSet P x₀ (-1)) = 0 :=
      measure_mono_null hsub (volume_coord_eq x₀ 1)
    have hWm1 : W (-1) = 0 := by
      dsimp [W]
      rw [if_neg (by norm_num : ¬ (0 : ℝ) ≤ -1), neg_neg, bernV_one, Real.zero_rpow (by positivity)]
    dsimp [g, f]
    rw [hvol0, ENNReal.toReal_zero, Real.zero_rpow (by positivity), mul_zero, hWm1]
  have hm1 : 1 ≤ m := Nat.le_of_succ_le hm
  have hg_zero : g 0 = W 0 := by
    have hW0 : W 0 = 1 := by
      dsimp [W]
      rw [if_pos le_rfl, bernV_zero a hm1 ha1, Real.one_rpow]
    have hcont_a : Continuous (fun s : ℝ => (bernV a m s) ^ ((m : ℝ)⁻¹)) :=
      (continuous_bernV a m).rpow_const (fun _ => Or.inr (by positivity))
    have hcont_b : Continuous (fun s : ℝ => (bernV b m s) ^ ((m : ℝ)⁻¹)) :=
      (continuous_bernV b m).rpow_const (fun _ => Or.inr (by positivity))
    have hlim_a : Filter.Tendsto (fun s : ℝ => W s) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h0 : (bernV a m 0) ^ ((m : ℝ)⁻¹) = 1 := by rw [bernV_zero a hm1 ha1, Real.one_rpow]
      have ht : Filter.Tendsto (fun s : ℝ => (bernV a m s) ^ ((m : ℝ)⁻¹))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have := (hcont_a.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        rwa [h0] at this
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp [W, le_of_lt (Set.mem_Ioi.mp hs)]
    have hlim_b : Filter.Tendsto (fun s : ℝ => W (-s)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h0 : (bernV b m 0) ^ ((m : ℝ)⁻¹) = 1 := by rw [bernV_zero b hm1 hb1, Real.one_rpow]
      have ht : Filter.Tendsto (fun s : ℝ => (bernV b m s) ^ ((m : ℝ)⁻¹))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have := (hcont_b.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        rwa [h0] at this
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hns : ¬ (0 : ℝ) ≤ -s := by linarith [Set.mem_Ioi.mp hs]
      simp [W, hns]
    have hge : 1 ≤ g 0 := by
      have hlim_avg : Filter.Tendsto (fun s : ℝ => (W s + W (-s)) / 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 + 1) / 2)) :=
        (hlim_a.add hlim_b).div_const 2
      have hle_ev : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), (W s + W (-s)) / 2 ≤ g 0 := by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s ⟨hs0, hs1⟩
        have hmid := hg_conc.2 (show s ∈ Set.Icc (-1 : ℝ) 1 by constructor <;> linarith)
          (show -s ∈ Set.Icc (-1 : ℝ) 1 by constructor <;> linarith)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at hmid
        have h0 : (1 / 2 : ℝ) * s + (1 / 2 : ℝ) * (-s) = 0 := by ring
        rw [h0, hg_pos s ⟨hs0, hs1⟩, hg_neg (-s) ⟨by linarith, by linarith⟩] at hmid
        linarith
      have hres := le_of_tendsto hlim_avg hle_ev
      linarith
    have hle : g 0 ≤ 1 := by
      have hlim_lhs : Filter.Tendsto (fun s : ℝ => (1 - s) * g 0)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 - 0) * g 0)) :=
        (((continuous_const.sub continuous_id).mul continuous_const).continuousAt.tendsto).mono_left
          nhdsWithin_le_nhds
      have hle_ev : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), (1 - s) * g 0 ≤ W s := by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s ⟨hs0, hs1⟩
        have hmid := hg_conc.2 (show (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by constructor <;> norm_num)
          (show (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by constructor <;> norm_num)
          (show 0 ≤ 1 - s by linarith) hs0.le (by ring : (1 - s) + s = 1)
        simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hmid
        have hg1_nn : 0 ≤ g 1 := by
          dsimp [g, f]
          exact mul_nonneg hC_pos.le (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        rw [hg_pos s ⟨hs0, hs1⟩] at hmid
        nlinarith
      have hres := le_of_tendsto_of_tendsto hlim_lhs hlim_a hle_ev
      linarith
    rw [hW0]
    linarith
  have hg_eq_W : ∀ s ∈ Set.Icc (-1 : ℝ) 1, g s = W s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · exact hg_negone
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact hg_one
    rcases lt_trichotomy s 0 with hneg | rfl | hpos
    · exact hg_neg s ⟨hgt, hneg⟩
    · exact hg_zero
    · exact hg_pos s ⟨hpos, hlt⟩
  refine ⟨convex_Icc (-1) 1, ?_⟩
  intro x hx y hy p q hp hq hpq
  have hmid := hg_conc.2 hx hy hp hq hpq
  have hcomb : p • x + q • y ∈ Set.Icc (-1 : ℝ) 1 := (convex_Icc (-1 : ℝ) 1) hx hy hp hq hpq
  rw [hg_eq_W x hx, hg_eq_W y hy, hg_eq_W (p • x + q • y) hcomb] at hmid
  exact hmid

end SliceVolume

section MainTheorem

private lemma countDiff_transfer {n : ℕ} (P : Poset (Fin n)) (sw : Equiv.Perm (Fin n))
    (hinv : ∀ a : Fin n, sw (sw a) = a) (x y : Fin n) (k : ℕ) :
    let P' : Poset (Fin n) := ⟨@PartialOrder.lift _ _ P.po sw sw.injective⟩
    countDiff P' (sw x) (sw y) k = countDiff P x y k := by
  classical
  intro P'
  unfold countDiff
  apply Finset.card_bij (fun σ _ => sw.trans σ)
  · intro σ hσ
    simp only [diffSet, Finset.mem_filter, mem_linExtFinset] at hσ ⊢
    refine ⟨fun a b hab => ?_, ?_⟩
    · have hlt' : P'.po.lt (sw a) (sw b) := by
        rw [P'.po.lt_iff_le_not_ge]
        change P.po.le (sw (sw a)) (sw (sw b)) ∧ ¬ P.po.le (sw (sw b)) (sw (sw a))
        rw [hinv a, hinv b]
        exact (P.po.lt_iff_le_not_ge a b).mp hab
      exact hσ.1 (sw a) (sw b) hlt'
    · simpa [hinv] using hσ.2
  · intro σ₁ _ σ₂ _ heq
    ext a
    have := Equiv.congr_fun heq (sw a)
    simpa [hinv] using congrArg Fin.val this
  · intro τ hτ
    simp only [diffSet, Finset.mem_filter, mem_linExtFinset] at hτ
    refine ⟨sw.trans τ, ?_, ?_⟩
    · simp only [diffSet, Finset.mem_filter, mem_linExtFinset]
      refine ⟨fun a b hab => ?_, ?_⟩
      · have hlt' : P.po.lt (sw a) (sw b) := by
          rw [P.po.lt_iff_le_not_ge]
          exact (P'.po.lt_iff_le_not_ge a b).mp hab
        exact hτ.1 (sw a) (sw b) hlt'
      · simpa [hinv] using hτ.2
    · ext a
      simp [hinv]

private lemma card_linExt_eq_add_lt {n : ℕ} (P : Poset (Fin n)) {x y : Fin n} (hxy : x ≠ y) :
    (linExtFinset P).card =
      ((linExtFinset P).filter (fun σ => σ x < σ y)).card +
      ((linExtFinset P).filter (fun σ => σ y < σ x)).card := by
  classical
  have hdisj : Disjoint ((linExtFinset P).filter (fun σ => σ x < σ y))
      ((linExtFinset P).filter (fun σ => σ y < σ x)) := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : ((linExtFinset P).filter (fun σ => σ x < σ y)) ∪
      ((linExtFinset P).filter (fun σ => σ y < σ x)) = linExtFinset P := by
    ext σ
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_trichotomy (σ x) (σ y) with hlt | heq | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact absurd (σ.injective heq) hxy
      · exact Or.inr ⟨h, hgt⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma concave_flip_W {a b : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (ha1 : a 1 = 1) (hb1 : b 1 = 1)
    (hconc : ConcaveOn ℝ (Set.Icc (-1 : ℝ) 1)
      (fun s => if 0 ≤ s then (bernV a m s) ^ ((m : ℝ)⁻¹) else (bernV b m (-s)) ^ ((m : ℝ)⁻¹))) :
    ConcaveOn ℝ (Set.Icc (-1 : ℝ) 1)
      (fun s => if 0 ≤ s then (bernV b m s) ^ ((m : ℝ)⁻¹) else (bernV a m (-s)) ^ ((m : ℝ)⁻¹)) := by
  let Wab : ℝ → ℝ := fun s =>
    if 0 ≤ s then (bernV a m s) ^ ((m : ℝ)⁻¹) else (bernV b m (-s)) ^ ((m : ℝ)⁻¹)
  let Wba : ℝ → ℝ := fun s =>
    if 0 ≤ s then (bernV b m s) ^ ((m : ℝ)⁻¹) else (bernV a m (-s)) ^ ((m : ℝ)⁻¹)
  have hflip : ∀ s : ℝ, Wba s = Wab (-s) := by
    intro s
    rcases lt_trichotomy s 0 with hneg | rfl | hpos
    · have hns : ¬ (0 : ℝ) ≤ s := not_le.mpr hneg
      have hpos' : (0 : ℝ) ≤ -s := by linarith
      simp [Wba, Wab, hns, hpos']
    · simp [Wba, Wab, bernV_zero a hm ha1, bernV_zero b hm hb1]
    · have hns : ¬ (0 : ℝ) ≤ -s := by linarith
      simp [Wba, Wab, hpos.le, hns]
  refine ⟨convex_Icc (-1) 1, ?_⟩
  intro x hx y hy p q hp hq hpq
  have hmid := hconc.2 (show -x ∈ Set.Icc (-1 : ℝ) 1 by constructor <;> linarith [hx.1, hx.2])
    (show -y ∈ Set.Icc (-1 : ℝ) 1 by constructor <;> linarith [hy.1, hy.2]) hp hq hpq
  have hcomb : p • (-x) + q • (-y) = -(p • x + q • y) := by simp [smul_eq_mul]; ring
  change p • Wba x + q • Wba y ≤ Wba (p • x + q • y)
  rw [hflip x, hflip y, hflip (p • x + q • y), ← hcomb]
  exact hmid

private lemma kahn_saks_fin {n : ℕ} (P : Poset (Fin n)) (h2 : 2 ≤ (linExtFinset P).card) :
    ∃ u v : Fin n, u ≠ v ∧
      11 * ((linExtFinset P).filter (fun σ => σ u < σ v)).card ≤ 8 * (linExtFinset P).card ∧
      11 * ((linExtFinset P).filter (fun σ => σ v < σ u)).card ≤ 8 * (linExtFinset P).card := by
  classical
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hle : (linExtFinset P).card ≤ Fintype.card (Equiv.Perm (Fin n)) := Finset.card_le_univ _
    rw [Fintype.card_perm, Fintype.card_fin] at hle
    have hfac : n.factorial ≤ 1 := by
      interval_cases n <;> simp
    omega
  by_cases hn_eq2 : n = 2
  · subst hn_eq2
    refine ⟨(0 : Fin 2), (1 : Fin 2), by decide, ?_, ?_⟩
    · have hle1 : ((linExtFinset P).filter (fun σ => σ 0 < σ 1)).card ≤
          ((Finset.univ : Finset (Equiv.Perm (Fin 2))).filter (fun σ => σ 0 < σ 1)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      have hcard1 : ((Finset.univ : Finset (Equiv.Perm (Fin 2))).filter (fun σ => σ 0 < σ 1)).card = 1 := by
        decide
      omega
    · have hle1 : ((linExtFinset P).filter (fun σ => σ 1 < σ 0)).card ≤
          ((Finset.univ : Finset (Equiv.Perm (Fin 2))).filter (fun σ => σ 1 < σ 0)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      have hcard1 : ((Finset.univ : Finset (Equiv.Perm (Fin 2))).filter (fun σ => σ 1 < σ 0)).card = 1 := by
        decide
      omega
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : 2 ≤ m := by omega
    obtain ⟨x, y, hxy_ne, hnxy, hnyx, hle_H, hlt_H⟩ := exists_balanced_height_pair P h2
    -- Relabel y to Fin.last m and x to x₀.castSucc
    let sw : Equiv.Perm (Fin (m + 1)) := Equiv.swap y (Fin.last m)
    have hsw_inv : ∀ a : Fin (m + 1), sw (sw a) = a := fun a => Equiv.swap_apply_self _ _ a
    let P' : Poset (Fin (m + 1)) := ⟨@PartialOrder.lift _ _ P.po sw sw.injective⟩
    have hsw_y : sw y = Fin.last m := Equiv.swap_apply_left y (Fin.last m)
    have hsw_x_ne : sw x ≠ Fin.last m := by
      intro heq
      exact hxy_ne (sw.injective (heq.trans hsw_y.symm))
    let x₀ : Fin m := ⟨(sw x).val,
      Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (sw x).isLt) (fun h => hsw_x_ne (Fin.ext h))⟩
    have hx0_cast : x₀.castSucc = sw x := by ext; rfl
    have hnxy' : ¬ P'.po.le x₀.castSucc (Fin.last m) := by
      rw [hx0_cast, ← hsw_y]
      change ¬ P.po.le (sw (sw x)) (sw (sw y))
      rwa [hsw_inv x, hsw_inv y]
    have hnyx' : ¬ P'.po.le (Fin.last m) x₀.castSucc := by
      rw [hx0_cast, ← hsw_y]
      change ¬ P.po.le (sw (sw y)) (sw (sw x))
      rwa [hsw_inv x, hsw_inv y]
    have hc_xy : ∀ k : ℕ, countDiff P' x₀.castSucc (Fin.last m) k = countDiff P x y k := by
      intro k
      rw [hx0_cast, ← hsw_y]
      exact countDiff_transfer P sw hsw_inv x y k
    have hc_yx : ∀ k : ℕ, countDiff P' (Fin.last m) x₀.castSucc k = countDiff P y x k := by
      intro k
      rw [hx0_cast, ← hsw_y]
      exact countDiff_transfer P sw hsw_inv y x k
    have h1_ge : 1 ≤ countDiff P x y 1 := one_le_countDiff_one P hnxy hnyx
    have h1_symm : countDiff P x y 1 = countDiff P y x 1 := countDiff_one_symm P hnxy hnyx
    let d₁ : ℝ := (countDiff P x y 1 : ℝ)
    have hd₁_pos : 0 < d₁ := by
      dsimp [d₁]; exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one h1_ge)
    let a : ℕ → ℝ := fun k => (countDiff P x y k : ℝ) / d₁
    let b : ℕ → ℝ := fun k => (countDiff P y x k : ℝ) / d₁
    have ha1 : a 1 = 1 := div_self (ne_of_gt hd₁_pos)
    have hb1 : b 1 = 1 := by dsimp [b, d₁]; rw [← h1_symm]; exact div_self (ne_of_gt hd₁_pos)
    have ha_nn : ∀ k, 0 ≤ a k := fun k => div_nonneg (Nat.cast_nonneg _) hd₁_pos.le
    have hb_nn : ∀ k, 0 ≤ b k := fun k => div_nonneg (Nat.cast_nonneg _) hd₁_pos.le
    have ha_zero : ∀ k, m < k → a k = 0 := by
      intro k hk
      dsimp [a]
      rw [countDiff_eq_zero_of_gt P x y (by rw [Nat.add_sub_cancel]; exact hk), Nat.cast_zero, zero_div]
    have hb_zero : ∀ k, m < k → b k = 0 := by
      intro k hk
      dsimp [b]
      rw [countDiff_eq_zero_of_gt P y x (by rw [Nat.add_sub_cancel]; exact hk), Nat.cast_zero, zero_div]
    have ha23 : a 2 ≤ 1 + a 3 := by
      have hnat := countDiff_two_le_one_add_three P hnxy
      have hreal : (countDiff P x y 2 : ℝ) ≤ d₁ + (countDiff P x y 3 : ℝ) := by
        dsimp [d₁]; exact_mod_cast hnat
      have hdiv := div_le_div_of_nonneg_right hreal hd₁_pos.le
      rw [add_div, div_self (ne_of_gt hd₁_pos)] at hdiv
      exact hdiv
    have hb23 : b 2 ≤ 1 + b 3 := by
      have hnat := countDiff_two_le_one_add_three P hnyx
      have hreal : (countDiff P y x 2 : ℝ) ≤ d₁ + (countDiff P y x 3 : ℝ) := by
        dsimp [d₁]; rw [h1_symm]; exact_mod_cast hnat
      have hdiv := div_le_div_of_nonneg_right hreal hd₁_pos.le
      rw [add_div, div_self (ne_of_gt hd₁_pos)] at hdiv
      exact hdiv
    -- Relate sumS and sumM to counts and totalHeight
    have hSa_eq : d₁ * sumS a m = (((linExtFinset P).filter (fun σ => σ x < σ y)).card : ℝ) := by
      rw [card_lt_eq_sum_countDiff P x y]
      have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      rw [hsub]
      unfold sumS
      rw [Finset.mul_sum, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [a]
      exact mul_div_cancel₀ _ (ne_of_gt hd₁_pos)
    have hSb_eq : d₁ * sumS b m = (((linExtFinset P).filter (fun σ => σ y < σ x)).card : ℝ) := by
      rw [card_lt_eq_sum_countDiff P y x]
      have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      rw [hsub]
      unfold sumS
      rw [Finset.mul_sum, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [b]
      exact mul_div_cancel₀ _ (ne_of_gt hd₁_pos)
    have hMa_eq : d₁ * sumM a m =
        ((∑ j ∈ Finset.range m, (j + 1) * countDiff P x y (j + 1) : ℕ) : ℝ) := by
      unfold sumM
      rw [Finset.mul_sum, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [a]
      rw [Nat.cast_mul, ← mul_assoc, mul_comm d₁, mul_assoc, mul_div_cancel₀ _ (ne_of_gt hd₁_pos)]
    have hMb_eq : d₁ * sumM b m =
        ((∑ j ∈ Finset.range m, (j + 1) * countDiff P y x (j + 1) : ℕ) : ℝ) := by
      unfold sumM
      rw [Finset.mul_sum, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [b]
      rw [Nat.cast_mul, ← mul_assoc, mul_comm d₁, mul_assoc, mul_div_cancel₀ _ (ne_of_gt hd₁_pos)]
    have htot_eq : ((linExtFinset P).card : ℝ) = d₁ * (sumS a m + sumS b m) := by
      rw [card_linExt_eq_add_lt P hxy_ne, Nat.cast_add, ← hSa_eq, ← hSb_eq]
      ring
    have hmom_eq : (totalHeight P y : ℝ) + d₁ * sumM b m = (totalHeight P x : ℝ) + d₁ * sumM a m := by
      have hnat := sum_diff_moments P x y
      have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      rw [hsub] at hnat
      have hreal : (totalHeight P y : ℝ) +
          ((∑ j ∈ Finset.range m, (j + 1) * countDiff P y x (j + 1) : ℕ) : ℝ) =
          (totalHeight P x : ℝ) +
          ((∑ j ∈ Finset.range m, (j + 1) * countDiff P x y (j + 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [← hMa_eq, ← hMb_eq] at hreal
      exact hreal
    have hEa : sumM a m - sumS a m ≤ sumM b m + sumS b m := by
      have hlt_r : (totalHeight P y : ℝ) ≤ (totalHeight P x : ℝ) + ((linExtFinset P).card : ℝ) := by
        exact_mod_cast hlt_H.le
      have hmul : d₁ * (sumM a m - sumS a m) ≤ d₁ * (sumM b m + sumS b m) := by linarith
      exact le_of_mul_le_mul_left hmul hd₁_pos
    have hEb : sumM b m - sumS b m ≤ sumM a m + sumS a m := by
      have hle_r : (totalHeight P x : ℝ) ≤ (totalHeight P y : ℝ) := by exact_mod_cast hle_H
      have hSa_nn : 0 ≤ sumS a m := Finset.sum_nonneg (fun j _ => ha_nn (j + 1))
      have hSb_nn : 0 ≤ sumS b m := Finset.sum_nonneg (fun j _ => hb_nn (j + 1))
      have hmul : d₁ * sumM b m ≤ d₁ * sumM a m := by linarith
      have hMle : sumM b m ≤ sumM a m := le_of_mul_le_mul_left hmul hd₁_pos
      linarith
    -- Concavity from Brunn-Minkowski + order polytope slice volume
    have hconc_ab : ConcaveOn ℝ (Set.Icc (-1 : ℝ) 1)
        (fun s => if 0 ≤ s then (bernV a m s) ^ ((m : ℝ)⁻¹) else (bernV b m (-s)) ^ ((m : ℝ)⁻¹)) := by
      have hbm_raw := concave_bernV_of_brunn_minkowski hm P' x₀ hnxy' hnyx'
        (by rw [hc_xy 1]; exact hd₁_pos)
        (by rw [hc_xy 1, hc_yx 1]; exact h1_symm)
        (fun hA hB hAne hBne => brunn_minkowski_compact (Nat.le_of_succ_le hm) hA hB hAne hBne)
      have ha_fun : (fun k => (countDiff P' x₀.castSucc (Fin.last m) k : ℝ) /
          (countDiff P' x₀.castSucc (Fin.last m) 1 : ℝ)) = a := by
        ext k; simp [a, d₁, hc_xy]
      have hb_fun : (fun k => (countDiff P' (Fin.last m) x₀.castSucc k : ℝ) /
          (countDiff P' x₀.castSucc (Fin.last m) 1 : ℝ)) = b := by
        ext k; simp [b, d₁, hc_xy, hc_yx]
      simpa [ha_fun, hb_fun] using hbm_raw
    have hconc_ba : ConcaveOn ℝ (Set.Icc (-1 : ℝ) 1)
        (fun s => if 0 ≤ s then (bernV b m s) ^ ((m : ℝ)⁻¹) else (bernV a m (-s)) ^ ((m : ℝ)⁻¹)) :=
      concave_flip_W (Nat.le_of_succ_le hm) ha1 hb1 hconc_ab
    have h3a : 3 * sumS a m ≤ 8 * sumS b m :=
      three_sumS_le_eight_sumS hm ha1 hb1 ha_nn hb_nn ha_zero ha23 hEa hconc_ab
    have h3b : 3 * sumS b m ≤ 8 * sumS a m :=
      three_sumS_le_eight_sumS hm hb1 ha1 hb_nn ha_nn hb_zero hb23 hEb hconc_ba
    refine ⟨x, y, hxy_ne, ?_, ?_⟩
    · have hreal : (11 : ℝ) * (((linExtFinset P).filter (fun σ => σ x < σ y)).card : ℝ) ≤
          (8 : ℝ) * ((linExtFinset P).card : ℝ) := by
        rw [← hSa_eq, htot_eq]
        nlinarith
      exact_mod_cast hreal
    · have hreal : (11 : ℝ) * (((linExtFinset P).filter (fun σ => σ y < σ x)).card : ℝ) ≤
          (8 : ℝ) * ((linExtFinset P).card : ℝ) := by
        rw [← hSb_eq, htot_eq]
        nlinarith
      exact_mod_cast hreal

end MainTheorem

end KSProof

theorem OMA.solution : OMA.R_wp_gold_partition_conjecture_R1.H1 := by
  intro α _ _ x y h2
  have hnyx : ¬ y ≤ x := KSProof.not_le_of_pos_numExt_pair (by omega)
  let P_ext : KSProof.Poset α := KSProof.extendOrder hnyx
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let P : KSProof.Poset (Fin (Fintype.card α)) :=
    ⟨@PartialOrder.lift (Fin (Fintype.card α)) α P_ext.po e.symm e.symm.injective⟩
  have hcard_tot : (KSProof.linExtFinset P).card = OMA.S_wp_gold_partition_conjecture.numExt α [(x, y)] := by
    rw [KSProof.card_linExtFinset_eq_numExt P]
    have h1 := KSProof.numExt_extendOrder hnyx []
    have h2' := @KSProof.numExt_transfer_equiv α _ P_ext.po (Fintype.card α) e []
    simpa [P, P_ext] using (h1.trans h2').symm
  have h2_fin : 2 ≤ (KSProof.linExtFinset P).card := by omega
  obtain ⟨u, v, huv_ne, h11_uv, h11_vu⟩ := KSProof.kahn_saks_fin P h2_fin
  refine ⟨e.symm u, e.symm v, fun h => huv_ne (e.symm.injective h), ?_, ?_⟩
  · have hcard_uv : ((KSProof.linExtFinset P).filter (fun σ => σ u < σ v)).card =
        OMA.S_wp_gold_partition_conjecture.numExt α [(x, y), (e.symm u, e.symm v)] := by
      rw [KSProof.card_linExtFinset_lt_eq_numExt P u v]
      have h1 := KSProof.numExt_extendOrder hnyx [(e.symm u, e.symm v)]
      have h2' := @KSProof.numExt_transfer_equiv α _ P_ext.po (Fintype.card α) e [(e.symm u, e.symm v)]
      simpa [P, P_ext] using (h1.trans h2').symm
    omega
  · have hcard_vu : ((KSProof.linExtFinset P).filter (fun σ => σ v < σ u)).card =
        OMA.S_wp_gold_partition_conjecture.numExt α [(x, y), (e.symm v, e.symm u)] := by
      rw [KSProof.card_linExtFinset_lt_eq_numExt P v u]
      have h1 := KSProof.numExt_extendOrder hnyx [(e.symm v, e.symm u)]
      have h2' := @KSProof.numExt_transfer_equiv α _ P_ext.po (Fintype.card α) e [(e.symm v, e.symm u)]
      simpa [P, P_ext] using (h1.trans h2').symm
    omega

