import OMAReductions.R_efx_existence_additive_R2_H2_R1_H2_R1

-- Reduction efx-existence-additive.R2.H2.R1.H2.R1.H1.R1 of step efx-existence-additive.R2.H2.R1.H2.R1.H1
-- Credit: @minimumnz

namespace OMA.R_efx_existence_additive_R2_H2_R1_H2_R1_H1_R1

-- We reduce the sparse interval of the preceding step to twice as many
-- goods as agents. Padding preserves the distinct-sums hypothesis and
-- avoids creating a common least good. Only finite subsets matter, so
-- we work over an arbitrary ambient type to allow repeated Option lifts.
--
-- Disjoint pairs above the single-good threshold suffice. On failure,
-- two incompatible agents must have a common pair-dominating good.
-- Building on the singleton observation in efx-existence-additive.R1.H2.R1
-- we also allow a distinguished triple in this case.
-- Otherwise a minimal incompatible coalition has at least three members
-- and fails a Hall test for every two-round draft order.

open Finset
variable {I G : Type} [DecidableEq I] [DecidableEq G]

/-- A sequence of best remaining picks. The comparison with later goods
also bounds each chosen item's rank in the original set. -/
lemma ordered_picks [Nonempty G] (T : Finset G) (N : ℕ) (h : T.card = N)
    (w : ℕ → G → ℕ) :
    ∃ p : ℕ → G, (∀ t < N, p t ∈ T) ∧
      (∀ i < N, ∀ j < N, p i = p j → i = j) ∧
      (∀ g ∈ T, ∃ j < N, p j = g) ∧
      ∀ i < N, ∀ j < N, i ≤ j → w i (p j) ≤ w i (p i) := by
  classical
  induction N generalizing T w with
  | zero =>
    have : T = ∅ := card_eq_zero.mp h
    exact ⟨fun _ => Classical.arbitrary G, by simp [this]⟩
  | succ N ih =>
    have hT : T.Nonempty := card_pos.mp (by omega)
    obtain ⟨a, ha, best⟩ := exists_max_image T (w 0) hT
    obtain ⟨p, hp, pin, onto, mono⟩ :=
      ih (T.erase a) (by rw [card_erase_of_mem ha]; omega) (fun i => w (i+1))
    let pick : ℕ → G := fun t => Nat.casesOn (motive := fun _ => G) t a p
    refine ⟨pick, ?_, ?_, ?_, ?_⟩
    · rintro (_|i) hi
      · exact ha
      · exact (mem_erase.mp (hp i (by omega))).2
    · rintro (_|i) hi (_|j) hj hEq
      · rfl
      · exact ((mem_erase.mp (hp j (by omega))).1 hEq.symm).elim
      · exact ((mem_erase.mp (hp i (by omega))).1 hEq).elim
      · exact congrArg Nat.succ (pin i (by omega) j (by omega) hEq)
    · intro g hg
      by_cases hg' : g = a
      · exact ⟨0, Nat.succ_pos _, hg'.symm⟩
      obtain ⟨j,hj,e⟩ := onto g (mem_erase.mpr ⟨hg',hg⟩)
      exact ⟨j+1,by omega,e⟩
    · rintro (_|i) hi (_|j) hj hij
      · exact le_rfl
      · exact best _ (mem_erase.mp (hp j (by omega))).2
      · omega
      · exact mono i (by omega) j (by omega) (by omega)

lemma ordered_rank (T : Finset G) (N : ℕ) (p : ℕ → G)
    (onto : ∀ g ∈ T, ∃ j < N, p j = g)
    (w : G → ℕ) (i : ℕ)
    (best : ∀ j < N, i ≤ j → w (p j) ≤ w (p i)) :
    (T.filter (fun g => w (p i) < w g)).card ≤ i := by
  have hsub : T.filter (fun g => w (p i) < w g) ⊆ (range i).image p := by
    intro g hg
    obtain ⟨hg,gt⟩ := mem_filter.mp hg
    obtain ⟨j,hj,rfl⟩ := onto g hg
    have lt : j < i := lt_of_not_ge fun h => (not_lt_of_ge (best j hj h)) gt
    exact mem_image.mpr ⟨j,mem_range.mpr lt,rfl⟩
  exact (card_le_card hsub).trans (card_image_le.trans (le_of_eq (card_range i)))

/-- A rectangular Hall obstruction, phrased directly in terms of bad pairs. -/
lemma hall_rectangle (A : Finset I) (q : ℕ) (hA : A.card = q)
    (bad : I → Fin q → Prop) :
    (∃ f : Fin q ≃ A, ∀ j, ¬ bad (f j) j) ∨
      ∃ P : Finset (Fin q), ∃ U ⊆ A, q < P.card + U.card ∧
        ∀ i ∈ U, ∀ j ∈ P, bad i j := by
  classical
  let avail (j : Fin q) := A.filter (fun i => ¬ bad i j)
  by_cases H : ∀ s : Finset (Fin q), s.card ≤ (s.biUnion avail).card
  · obtain ⟨f, hf, h⟩ := (all_card_le_biUnion_card_iff_existsInjective' avail).mp H
    let g (j : Fin q) : A := ⟨f j, (mem_filter.mp (h j)).1⟩
    have bij : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨fun _ _ e => hf (congrArg Subtype.val e), by simp [hA]⟩
    exact Or.inl ⟨Equiv.ofBijective g bij, fun j => (mem_filter.mp (h j)).2⟩
  · push Not at H
    obtain ⟨P,hP⟩ := H
    right
    refine ⟨P, A \ P.biUnion avail, sdiff_subset, ?_, ?_⟩
    · rw [card_sdiff_of_subset (show P.biUnion avail ⊆ A from by
        intro i hi
        obtain ⟨j,_,e⟩ := mem_biUnion.mp hi
        exact (mem_filter.mp e).1)]
      omega
    · intro i hi j hj
      exact Classical.byContradiction fun h => (mem_sdiff.mp hi).2
        (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩⟩)

lemma assemble_pairs (A : Finset I) (S : Finset G) (u : I → G → ℕ) (q : ℕ)
    (f : Fin q ≃ A) (x y : Fin q → G)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ j k, x j ≠ y k)
    (hs : ∀ j, x j ∈ S ∧ y j ∈ S)
    (value : ∀ j, ∀ z ∈ S, u (f j) z ≤ u (f j) (x j) + u (f j) (y j)) :
    ∃ B : I → Finset G,
      (∀ i ∈ A, B i ⊆ S ∧ (B i).card = 2 ∧ ∀ z ∈ S, u i z ≤ ∑ g ∈ B i, u i g) ∧
      ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (B i) (B j) := by
  let B (i : I) := if h : i ∈ A then
      ({x (f.symm ⟨i,h⟩), y (f.symm ⟨i,h⟩)} : Finset G) else ∅
  have hb (j : Fin q) : B (f j) = {x j, y j} := by simp [B, (f j).property]
  have all (i : I) (hi : i ∈ A) : ∃ j, i = (f j : I) :=
    ⟨f.symm ⟨i,hi⟩, by simp⟩
  refine ⟨B, ?_, ?_⟩
  · intro i hi
    obtain ⟨j,rfl⟩ := all i hi
    rw [hb, sum_pair (hxy j j)]
    refine ⟨?_, card_pair (hxy j j), value j⟩
    intro g hg
    simp only [mem_insert, mem_singleton] at hg
    rcases hg with rfl|rfl
    · exact (hs j).1
    · exact (hs j).2
  · intro i hi k hk hne
    apply disjoint_left.mpr
    intro g e e'
    apply hne
    obtain ⟨j,rfl⟩ := all i hi
    obtain ⟨l,rfl⟩ := all k hk
    simp only [hb, mem_insert, mem_singleton] at e e'
    have eq : j = l := by
      rcases e with a|b <;> rcases e' with c|d
      · exact hx (a.symm.trans c)
      · exact (hxy _ _ (a.symm.trans d)).elim
      · exact (hxy _ _ (c.symm.trans b)).elim
      · exact hy (b.symm.trans d)
    rw [eq]

/-- A disjoint acceptable pair for every agent covers the balanced instance
by counting. On erasing one good from a pair the rival retains one good. -/
lemma pair_cover_efx {n : ℕ} (S : Finset G) (u : Fin n → G → ℕ)
    (hs : S.card = 2 * n) (good : ∃ B : Fin n → Finset G,
      (∀ i ∈ (univ : Finset (Fin n)), B i ⊆ S ∧ (B i).card = 2 ∧ ∀ z ∈ S, u i z ≤ ∑ g ∈ B i, u i g) ∧
      ∀ i ∈ (univ : Finset (Fin n)), ∀ j ∈ (univ : Finset (Fin n)), i ≠ j → Disjoint (B i) (B j)) :
    ∃ B : Fin n → Finset G,
      (∀ g, g ∈ S ↔ ∃ j, g ∈ B j) ∧
      (∀ g i j, g ∈ B i → g ∈ B j → i = j) ∧
      ∀ i j g, g ∈ B j → (∑ x ∈ (B j).erase g, u i x) ≤ ∑ x ∈ B i, u i x := by
  obtain ⟨B,h,d⟩ := good
  have ok (i : Fin n) := h i (mem_univ _)
  have pair : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint B :=
    fun i hi j hj e => d i hi j hj e
  have sub : univ.biUnion B ⊆ S := by
    intro g hg
    obtain ⟨i,_,e⟩ := mem_biUnion.mp hg
    exact (ok i).1 e
  have cover : univ.biUnion B = S := by
    apply eq_of_subset_of_card_le sub
    rw [card_biUnion pair, hs,
      sum_congr rfl (fun i hi => (h i hi).2.1)]
    simp [Nat.mul_comm]
  refine ⟨B, ?_, ?_, ?_⟩
  · intro g
    simpa only [mem_biUnion, mem_univ, true_and] using
      (show g ∈ S ↔ g ∈ univ.biUnion B by rw [cover])
  · intro g i j hi hj
    exact Classical.byContradiction fun e =>
      disjoint_left.mp (d i (mem_univ _) j (mem_univ _) e) hi hj
  · intro i j x hx
    have c : ((B j).erase x).card = 1 := by rw [card_erase_of_mem hx, (ok j).2.1]
    obtain ⟨g,e⟩ := card_eq_one.mp c
    have hg : g ∈ B j := mem_of_mem_erase (by rw [e]; simp : g ∈ (B j).erase x)
    rw [e,sum_singleton]
    exact (ok i).2.2 _ ((ok j).1 hg)

/-- Any two-round draft order gives an obstruction in ranks. The entire
agent set U fails every position in P. At least two agents must fail,
since the first pick of the first round already attains the maximum. -/
lemma draft_obstruction (S : Finset G) (A : Finset I) (u : I → G → ℕ) (q : ℕ)
    (hq : 0 < q) (ha : A.card = q) (hs : 2*q ≤ S.card)
    (fail : ¬ (∃ B : I → Finset G,
      (∀ i ∈ A, B i ⊆ S ∧ (B i).card = 2 ∧ ∀ z ∈ S, u i z ≤ ∑ g ∈ B i, u i g) ∧
      ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (B i) (B j))) :
    ∀ τ : Equiv.Perm (Fin q),
      ∃ P : Finset (Fin q), ∃ U ⊆ A, q < P.card + U.card ∧ 2 ≤ U.card ∧
      ∀ i ∈ U, ∀ j ∈ P, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧
        (S.filter (fun g => u i x < u i g)).card ≤ j.val ∧
        (S.filter (fun g => u i y < u i g)).card ≤ q + (τ j).val ∧
        u i x + u i y < u i z := by
  classical
  intro τ
  let bad (i : I) (j : Fin q) := ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧
        (S.filter (fun g => u i x < u i g)).card ≤ j.val ∧
        (S.filter (fun g => u i y < u i g)).card ≤ q + (τ j).val ∧
        u i x + u i y < u i z
  rcases hall_rectangle A q ha bad with ⟨f, good⟩ | ⟨P,U,sub,more,h⟩
  · exfalso
    apply fail
    let w (t : ℕ) := if h : t < q then u (f ⟨t,h⟩) else
      if h' : t < 2*q then u (f (τ.symm ⟨t-q, by omega⟩)) else fun _ => 0
    have hw (j : Fin q) : w j.val = u (f j) := by simp [w, j.isLt]
    have hw' (j : Fin q) : w (q + (τ j).val) = u (f j) := by
      have ht := (τ j).isLt
      unfold w
      rw [dif_neg (by omega), dif_pos (by omega)]
      simp
    have ne := card_pos.mp (show 0 < S.card by omega)
    let : Nonempty G := ⟨ne.choose⟩
    obtain ⟨p,mem,pin,onto,best⟩ := ordered_picks S S.card rfl w
    let x (j : Fin q) := p j.val
    let y (j : Fin q) := p (q + (τ j).val)
    have lx (j : Fin q) : j.val < S.card := by omega
    have ly (j : Fin q) : q + (τ j).val < S.card := by have := (τ j).isLt; omega
    have ix : Function.Injective x := fun j k e =>
      Fin.ext (pin _ (lx j) _ (lx k) e)
    have iy : Function.Injective y := fun j k e =>
      τ.injective (Fin.ext (Nat.add_left_cancel (pin _ (ly j) _ (ly k) e)))
    have sep (j k : Fin q) : x j ≠ y k := by
      intro e
      have := pin _ (lx j) _ (ly k) e
      omega
    apply assemble_pairs A S u q f x y ix iy sep (fun j => ⟨mem _ (lx j), mem _ (ly j)⟩)
    intro j z hz
    by_contra! lt
    have rx := ordered_rank S _ p onto _ _ (best _ (lx j))
    have ry := ordered_rank S _ p onto _ _ (best _ (ly j))
    rw [hw] at rx
    rw [hw'] at ry
    exact good j ⟨_,mem _ (lx j), _,mem _ (ly j), z,hz,sep j j,rx,ry,lt⟩
  · refine ⟨P,U,sub,more,?_,h⟩
    have pu : P.card ≤ q := by simpa using card_le_card (subset_univ P)
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < U.card by omega)
    have no : (⟨0,hq⟩ : Fin q) ∉ P := by
      intro e
      obtain ⟨x,_,y,_,z,hz,_,rx,_,lt⟩ := h i hi _ e
      have nz : 0 < (S.filter (fun g => u i x < u i g)).card :=
        card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,by omega⟩⟩
      change _ ≤ 0 at rx
      omega
    have pp : P.card < q := by
      simpa using card_lt_card ((ssubset_iff_of_subset (subset_univ P)).mpr
        ⟨⟨0,hq⟩, mem_univ _, no⟩)
    omega

/-- Fourfold scaling with a least-good marker and one new good. Only
the two lowest binary digits depend on membership of the markers. -/
lemma pad_value (u : G → ℕ) (a : G) (X : Finset (Option G))
    (v : Option G → ℕ)
    (h : v = fun o => match o with
      | none => 2
      | some g => if g = a then 1 else 4 * u g) :
    ∑ x ∈ X, v x = 4 * (∑ g ∈ X.eraseNone.erase a, u g) +
      (if some a ∈ X then 1 else 0) + (if none ∈ X then 2 else 0) := by
  have split (w : Option G → ℕ) :
      ∑ x ∈ X, w x = (∑ g ∈ X.eraseNone, w (some g)) +
        (if none ∈ X then w none else 0) := by
    have hm : (∑ g ∈ X.eraseNone, w (some g)) = ∑ x ∈ X.erase none, w x := by
      rw [← map_some_eraseNone, sum_map]
      rfl
    rw [hm]
    by_cases e : none ∈ X
    · rw [if_pos e, sum_erase_add _ _ e]
    · rw [if_neg e, erase_eq_of_notMem e, add_zero]
  rw [split, mul_sum]
  have rest : (∑ g ∈ X.eraseNone.erase a, v (some g)) =
      ∑ g ∈ X.eraseNone.erase a, 4 * u g :=
    sum_congr rfl (fun g hg => by simp [h, (mem_erase.mp hg).1])
  rw [← rest]
  by_cases e : some a ∈ X
  · rw [← sum_erase_add _ (fun g => v (some g)) (mem_eraseNone.mpr e)]
    simp [h,e]
  · rw [erase_eq_of_notMem (mt mem_eraseNone.mp e)]
    simp [h,e]

lemma pad_injective (u : G → ℕ) (a : G)
    (hin : Function.Injective (fun A : Finset G => ∑ g ∈ A, u g))
    (v : Option G → ℕ)
    (h : v = fun o => match o with
      | none => 2
      | some g => if g = a then 1 else 4 * u g) :
    Function.Injective (fun A : Finset (Option G) => ∑ g ∈ A, v g) := by
  intro X Y e
  change (∑ x ∈ X, v x) = ∑ y ∈ Y, v y at e
  rw [pad_value u a X v h, pad_value u a Y v h] at e
  have he : X.eraseNone.erase a = Y.eraseNone.erase a := by
    apply hin
    change (∑ g ∈ X.eraseNone.erase a, u g) = ∑ g ∈ Y.eraseNone.erase a, u g
    split_ifs at e <;> omega
  ext o
  cases o with
  | none => split_ifs at e <;> first | omega | tauto
  | some g =>
    by_cases hg : g = a
    · subst g
      split_ifs at e <;> first | omega | tauto
    · have hmem : g ∈ X.eraseNone.erase a ↔ g ∈ Y.eraseNone.erase a := by rw [he]
      simpa [hg] using hmem

/-- Projection after one padding step. If the rival owns the old least
good, delete that good, the most demanding test under the original row. -/
lemma project_efx (u : G → ℕ) (a : G) (v : Option G → ℕ)
    (h : v = fun o => match o with
      | none => 2
      | some g => if g = a then 1 else 4 * u g)
    (X Y : Finset (Option G))
    (hmin : ∀ g ∈ X.eraseNone, u a ≤ u g)
    (efx : ∀ x ∈ X, (∑ g ∈ X.erase x, v g) ≤ ∑ g ∈ Y, v g)
    (z : G) (hz : z ∈ X.eraseNone) :
    (∑ g ∈ X.eraseNone.erase z, u g) ≤ ∑ g ∈ Y.eraseNone, u g := by
  let c := if a ∈ X.eraseNone then a else z
  have hc : c ∈ X.eraseNone := by unfold c; split <;> assumption
  have cost : u c ≤ u z := by unfold c; split <;> [exact hmin z hz; exact le_rfl]
  have ex : (X.erase (some c)).eraseNone = X.eraseNone.erase c := by
    ext; simp
  have ha : a ∉ X.eraseNone.erase c := by
    by_cases e : a ∈ X.eraseNone <;> simp [c,e]
  have small : (∑ g ∈ Y.eraseNone.erase a, u g) ≤ ∑ g ∈ Y.eraseNone, u g :=
    sum_le_sum_of_subset (erase_subset _ _)
  have test := efx _ (mem_eraseNone.mp hc)
  rw [pad_value u a _ v h, pad_value u a _ v h, ex, erase_eq_of_notMem ha] at test
  have bound : (∑ g ∈ X.eraseNone.erase c, u g) ≤ ∑ g ∈ Y.eraseNone, u g := by
    have lc : 4 * (∑ g ∈ X.eraseNone.erase c, u g) ≤ ∑ g ∈ Y, v g := by
      rw [pad_value u a _ v h]
      exact le_trans (Nat.le_add_right_of_le (Nat.le_add_right _ _)) test
    rw [pad_value u a _ v h] at lc
    split_ifs at lc <;> omega
  have cz := sum_erase_add _ u hc
  have zz := sum_erase_add _ u hz
  omega

/-- Padding by one good can preserve every agent's own last choice, even
when a common last choice is forbidden. The new good has value two, above
the old last choice and below every other good. -/
lemma balanced_implies_sparse (n : ℕ) (hn : 0 < n)
    (balanced : ∀ (G : Type) [DecidableEq G] (S : Finset G) (u : Fin n → G → ℕ) (a : Fin n → G),
    (∀ i g, 0 < u i g) →
    (∀ i, Function.Injective (fun A : Finset G => ∑ g ∈ A, u i g)) →
    (∀ i, a i ∈ S ∧ ∀ g ∈ S, u i (a i) ≤ u i g) →
    (∀ x ∈ S, ∀ y ∈ S, ∃ i, a i ≠ x ∧ a i ≠ y) →
    S.card = 2 * n → ∃ B : Fin n → Finset G,
      (∀ g, g ∈ S ↔ ∃ j, g ∈ B j) ∧
      (∀ g i j, g ∈ B i → g ∈ B j → i = j) ∧
      ∀ i j g, g ∈ B j → (∑ x ∈ (B j).erase g, u i x) ≤ ∑ x ∈ B i, u i x)
    (d : ℕ) : ∀ (G : Type) [DecidableEq G] (S : Finset G) (u : Fin n → G → ℕ) (a : Fin n → G),
    (∀ i g, 0 < u i g) →
    (∀ i, Function.Injective (fun A : Finset G => ∑ g ∈ A, u i g)) →
    (∀ i, a i ∈ S ∧ ∀ g ∈ S, u i (a i) ≤ u i g) →
    (∀ x ∈ S, ∀ y ∈ S, ∃ i, a i ≠ x ∧ a i ≠ y) →
    S.card + d = 2 * n → ∃ B : Fin n → Finset G,
      (∀ g, g ∈ S ↔ ∃ j, g ∈ B j) ∧
      (∀ g i j, g ∈ B i → g ∈ B j → i = j) ∧
      ∀ i j g, g ∈ B j → (∑ x ∈ (B j).erase g, u i x) ≤ ∑ x ∈ B i, u i x := by
  induction d with
  | zero => exact balanced
  | succ d ih =>
    intro G _ S u a pos hin low many card
    let v (i : Fin n) (o : Option G) : ℕ := match o with
      | none => 2
      | some g => if g = a i then 1 else 4 * u i g
    let b : Fin n → Option G := fun i => some (a i)
    have hpos (i : Fin n) (g : Option G) : 0 < v i g := by
      cases g with
      | none => exact (by decide : 0 < (2 : ℕ))
      | some g =>
        have := pos i g
        simp only [v]
        split <;> omega
    have hlow (i : Fin n) :
        b i ∈ S.insertNone ∧ ∀ g ∈ S.insertNone, v i (b i) ≤ v i g := by
      refine ⟨some_mem_insertNone.mpr (low i).1, ?_⟩
      intro g _
      rw [show v i (b i) = 1 from by simp [v,b]]
      exact hpos i g
    have hm (x : Option G) (hx : x ∈ S.insertNone)
        (y : Option G) (hy : y ∈ S.insertNone) : ∃ i, b i ≠ x ∧ b i ≠ y := by
      let t := a ⟨0, hn⟩
      have ht : t ∈ S := (low _).1
      have get (z : Option G) (hz : z ∈ S.insertNone) : z.getD t ∈ S := by
        cases z with
        | none => exact ht
        | some g => exact some_mem_insertNone.mp hz
      obtain ⟨i,e,e'⟩ := many _ (get x hx) _ (get y hy)
      exact ⟨i, fun h => e (congrArg (fun o : Option G => o.getD t) h),
        fun h => e' (congrArg (fun o : Option G => o.getD t) h)⟩
    obtain ⟨B,cover,disj,efx⟩ :=
      ih (Option G) S.insertNone v b hpos
        (fun i => pad_injective (u i) (a i) (hin i) (v i) rfl) hlow hm
        (by rw [card_insertNone]; omega)
    refine ⟨fun i => (B i).eraseNone, ?_, ?_, ?_⟩
    · intro g
      simpa only [mem_eraseNone, some_mem_insertNone] using cover (some g)
    · intro g i j h k
      exact disj _ i j (mem_eraseNone.mp h) (mem_eraseNone.mp k)
    · intro i j g hg
      exact project_efx (u i) (a i) (v i) rfl (B j) (B i)
        (fun x hx => (low i).2 x (some_mem_insertNone.mp
          ((cover _).mpr ⟨j, mem_eraseNone.mp hx⟩))) (efx i j) g hg

lemma fourth_good (S : Finset G) (hs : 4 ≤ S.card)
    (x y z : G) : ∃ w ∈ S, w ≠ x ∧ w ≠ y ∧ w ≠ z := by
  by_contra! h
  have sub : S ⊆ {x,y,z} := by
    intro w hw
    by_cases e : w = x
    · simp [e]
    by_cases e' : w = y
    · simp [e']
    simp [h w hw e e']
  have low := card_le_card sub
  have t := card_insert_le x ({y,z} : Finset G)
  have t' := card_insert_le y ({z} : Finset G)
  rw [card_singleton] at t'
  omega

/-- If two agents cannot simultaneously take acceptable pairs, then
every best good for the first agent dominates all other pairs for
the second agent, and is itself one of the latter's best goods. -/
lemma forced_best (S : Finset G) (u : I → G → ℕ)
    (hs : 4 ≤ S.card) (i j : I) (ne : i ≠ j)
    (g : G) (hg : g ∈ S) (best : ∀ z ∈ S, u i z ≤ u i g)
    (fail : ¬ (∃ B : I → Finset G,
      (∀ s ∈ ({i,j} : Finset I), B s ⊆ S ∧ (B s).card = 2 ∧ ∀ z ∈ S, u s z ≤ ∑ g ∈ B s, u s g) ∧
      ∀ s ∈ ({i,j} : Finset I), ∀ t ∈ ({i,j} : Finset I), s ≠ t → Disjoint (B s) (B t))) :
    (∀ z ∈ S, u j z ≤ u j g) ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x ≠ g → y ≠ g → u j x + u j y < u j g := by
  have blocked (x : G) (hx : x ∈ S) (y : G) (hy : y ∈ S)
      (d : x ≠ y) (dx : x ≠ g) (dy : y ≠ g) :
      ¬ ∀ z ∈ S, u j z ≤ u j x + u j y := by
    intro h
    obtain ⟨w,hw,wx,wy,wg⟩ := fourth_good S hs x y g
    let B (k : I) := if k = i then ({g,w} : Finset G) else {x,y}
    have bi : B i = {g,w} := by simp [B]
    have bj : B j = {x,y} := by simp [B,ne.symm]
    have dd : Disjoint (B i) (B j) := by
      rw [bi,bj]
      simp [dx,dy,wx.symm,wy.symm]
    apply fail
    refine ⟨B,?_,?_⟩
    · intro k hk
      simp only [mem_insert,mem_singleton] at hk
      rcases hk with rfl|rfl
      · rw [bi, sum_pair wg.symm]
        refine ⟨?_,card_pair wg.symm,fun z hz => (best z hz).trans (Nat.le_add_right _ _)⟩
        intro a ha
        simp only [mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl <;> assumption
      · rw [bj,sum_pair d]
        refine ⟨?_,card_pair d,h⟩
        intro a ha
        simp only [mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl <;> assumption
    · intro k hk l hl e
      simp only [mem_insert,mem_singleton] at hk hl
      rcases hk with rfl|rfl <;> rcases hl with rfl|rfl
      · exact (e rfl).elim
      · exact dd
      · exact dd.symm
      · exact (e rfl).elim
  have top : ∀ z ∈ S, u j z ≤ u j g := by
    obtain ⟨x,hx,h⟩ := exists_max_image S (u j) ⟨g,hg⟩
    by_cases e : x = g
    · exact e ▸ h
    obtain ⟨y,hy,yx,yg,_⟩ := fourth_good S hs x g g
    exact (blocked x hx y hy yx.symm e yg
      (fun z hz => (h z hz).trans (Nat.le_add_right _ _))).elim
  refine ⟨top,?_⟩
  intro x hx y hy d dx dy
  exact lt_of_not_ge fun e =>
    blocked x hx y hy d dx dy (fun z hz => (top z hz).trans e)

/-- Give a dominant good alone to i. One other agent may take a triple
if every remaining bundle clears both the single-good threshold and
the two-good threshold of this triple. -/
lemma singleton_triple {n : ℕ} (S : Finset G) (u : Fin n → G → ℕ)
    (hs : S.card = 2*n) (i : Fin n) (g : G) (hg : g ∈ S)
    (dom : (∀ z ∈ S, u i z ≤ u i g) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x ≠ g → y ≠ g → u i x + u i y < u i g)
    (pack : ∃ k : Fin n, k ≠ i ∧ ∃ B : Fin n → Finset G,
      (∀ t ≠ i, B t ⊆ S.erase g ∧ (B t).card = (if t = k then 3 else 2) ∧
         (∀ z ∈ S.erase g, u t z ≤ ∑ x ∈ B t, u t x) ∧
         ∀ z ∈ B k, (∑ x ∈ (B k).erase z, u t x) ≤ ∑ x ∈ B t, u t x) ∧
      ∀ s ≠ i, ∀ t ≠ i, s ≠ t → Disjoint (B s) (B t)) :
    ∃ B : Fin n → Finset G,
      (∀ g, g ∈ S ↔ ∃ j, g ∈ B j) ∧
      (∀ g i j, g ∈ B i → g ∈ B j → i = j) ∧
      ∀ i j g, g ∈ B j → (∑ x ∈ (B j).erase g, u i x) ≤ ∑ x ∈ B i, u i x := by
  obtain ⟨k,ne,B,h,dis⟩ := pack
  let C (t : Fin n) := if t = i then ({g} : Finset G) else B t
  have ci : C i = {g} := if_pos rfl
  have cb (t : Fin n) (ht : t ≠ i) : C t = B t := if_neg ht
  have rest (t : Fin n) (ht : t ≠ i) (x : G) (hx : x ∈ C t) : x ∈ S.erase g :=
    (h t ht).1 ((cb t ht) ▸ hx)
  have isolated (t : Fin n) (ht : t ≠ i) : Disjoint (C i) (C t) := by
    rw [ci,disjoint_singleton_left]
    intro e
    exact (mem_erase.mp (rest t ht _ e)).1 rfl
  have dd (s t : Fin n) (e : s ≠ t) : Disjoint (C s) (C t) := by
    by_cases es : s = i
    · subst s
      exact isolated t e.symm
    by_cases et : t = i
    · subst t
      exact (isolated s e).symm
    rw [cb s es,cb t et]
    exact dis s es t et e
  have sub : univ.biUnion C ⊆ S := by
    intro x hx
    obtain ⟨t,_,e⟩ := mem_biUnion.mp hx
    by_cases ht : t = i
    · subst t
      have : x = g := by simpa [ci] using e
      exact this ▸ hg
    exact (mem_erase.mp (rest t ht x e)).2
  have count (t : Fin n) : (C t).card + (if t = i then 1 else 0) =
      2 + (if t = k then 1 else 0) := by
    by_cases et : t = i
    · subst t
      simp [ci,ne.symm]
    rw [cb t et,(h t et).2.1,if_neg et]
    split <;> decide
  have cover : univ.biUnion C = S := by
    apply eq_of_subset_of_card_le sub
    rw [card_biUnion (show (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint C
      from fun s _ t _ e => dd s t e), hs]
    have eq := sum_congr (rfl : (univ : Finset (Fin n)) = univ) (fun t _ => count t)
    simp only [sum_add_distrib, sum_ite_eq',mem_univ, if_true,
      sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at eq
    omega
  refine ⟨C,?_,?_,?_⟩
  · intro z
    simpa only [mem_biUnion, mem_univ, true_and] using
      (show z ∈ S ↔ z ∈ univ.biUnion C by rw [cover])
  · intro z s t hs ht
    exact Classical.byContradiction fun e => disjoint_left.mp (dd s t e) hs ht
  · intro s t z hz
    by_cases ti : t = i
    · subst t
      have : z = g := by simpa [ci] using hz
      simp [this,ci]
    by_cases tk : t = k
    · subst t
      by_cases si : s = i
      · subst s
        have eq : ((C k).erase z).card = 2 := by
          rw [card_erase_of_mem hz,cb k ne,(h k ne).2.1,if_pos rfl]
        obtain ⟨x,y,d,hxy⟩ := card_eq_two.mp eq
        have hx := mem_erase.mp (rest k ne x (mem_of_mem_erase
          (show x ∈ (C k).erase z by rw [hxy]; simp)))
        have hy := mem_erase.mp (rest k ne y (mem_of_mem_erase
          (show y ∈ (C k).erase z by rw [hxy]; simp)))
        rw [hxy,sum_pair d,ci,sum_singleton]
        exact (dom.2 x hx.2 y hy.2 d hx.1 hy.1).le
      rw [cb k ne] at hz ⊢
      rw [cb s si]
      exact (h s si).2.2.2 z hz
    have eq : ((C t).erase z).card = 1 := by
      rw [card_erase_of_mem hz,cb t ti,(h t ti).2.1,if_neg tk]
    obtain ⟨x,hx⟩ := card_eq_one.mp eq
    have xs := rest t ti x (mem_of_mem_erase
      (show x ∈ (C t).erase z by rw [hx]; simp))
    rw [hx,sum_singleton]
    by_cases si : s = i
    · subst s
      rw [ci,sum_singleton]
      exact dom.1 x (mem_erase.mp xs).2
    rw [cb s si]
    exact (h s si).2.2.1 x xs

/-- Two agents competing for a good worth more than every pair
of other goods. Neither choice of the singleton recipient gives
a feasible one-triple completion. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (G : Type) [DecidableEq G] (S : Finset G) (u : Fin n → G → ℕ) (a : Fin n → G),
    (∀ i g, 0 < u i g) →
    (∀ i, Function.Injective (fun A : Finset G => ∑ g ∈ A, u i g)) →
    (∀ i, a i ∈ S ∧ ∀ g ∈ S, u i (a i) ≤ u i g) →
    (∀ x ∈ S, ∀ y ∈ S, ∃ i, a i ≠ x ∧ a i ≠ y) →
    S.card = 2 * n →
    ∀ i j : Fin n, i ≠ j → ∀ g ∈ S,
    ((∀ z ∈ S, u i z ≤ u i g) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x ≠ g → y ≠ g → u i x + u i y < u i g) →
    ((∀ z ∈ S, u j z ≤ u j g) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x ≠ g → y ≠ g → u j x + u j y < u j g) →
    (¬ (∃ k : Fin n, k ≠ i ∧ ∃ B : Fin n → Finset G,
      (∀ t ≠ i, B t ⊆ S.erase g ∧ (B t).card = (if t = k then 3 else 2) ∧
         (∀ z ∈ S.erase g, u t z ≤ ∑ x ∈ B t, u t x) ∧
         ∀ z ∈ B k, (∑ x ∈ (B k).erase z, u t x) ≤ ∑ x ∈ B t, u t x) ∧
      ∀ s ≠ i, ∀ t ≠ i, s ≠ t → Disjoint (B s) (B t))) →
    (¬ (∃ k : Fin n, k ≠ j ∧ ∃ B : Fin n → Finset G,
      (∀ t ≠ j, B t ⊆ S.erase g ∧ (B t).card = (if t = k then 3 else 2) ∧
         (∀ z ∈ S.erase g, u t z ≤ ∑ x ∈ B t, u t x) ∧
         ∀ z ∈ B k, (∑ x ∈ (B k).erase z, u t x) ≤ ∑ x ∈ B t, u t x) ∧
      ∀ s ≠ j, ∀ t ≠ j, s ≠ t → Disjoint (B s) (B t))) →
    ∃ B : Fin n → Finset G,
      (∀ g, g ∈ S ↔ ∃ j, g ∈ B j) ∧
      (∀ g i j, g ∈ B i → g ∈ B j → i = j) ∧
      ∀ i j g, g ∈ B j → (∑ x ∈ (B j).erase g, u i x) ≤ ∑ x ∈ B i, u i x

/-- Every two agents can have disjoint acceptable pairs. A minimal
coalition of at least three cannot. Every choice of relative draft order
has a rectangular obstruction witnessed by the agents' individual ranks. -/
def H2 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (G : Type) [DecidableEq G] (S : Finset G) (u : Fin n → G → ℕ) (a : Fin n → G),
    (∀ i g, 0 < u i g) →
    (∀ i, Function.Injective (fun A : Finset G => ∑ g ∈ A, u i g)) →
    (∀ i, a i ∈ S ∧ ∀ g ∈ S, u i (a i) ≤ u i g) →
    (∀ x ∈ S, ∀ y ∈ S, ∃ i, a i ≠ x ∧ a i ≠ y) →
    S.card = 2 * n →
    (∀ i j : Fin n, i ≠ j → ∃ B : Fin n → Finset G,
      (∀ s ∈ ({i,j} : Finset (Fin n)), B s ⊆ S ∧ (B s).card = 2 ∧ ∀ z ∈ S, u s z ≤ ∑ g ∈ B s, u s g) ∧
      ∀ s ∈ ({i,j} : Finset (Fin n)), ∀ t ∈ ({i,j} : Finset (Fin n)), s ≠ t → Disjoint (B s) (B t)) →
    ∀ A : Finset (Fin n), 3 ≤ A.card →
    (∀ D ⊂ A, ∃ B : Fin n → Finset G,
      (∀ i ∈ D, B i ⊆ S ∧ (B i).card = 2 ∧ ∀ z ∈ S, u i z ≤ ∑ g ∈ B i, u i g) ∧
      ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (B i) (B j)) →
    (¬ (∃ B : Fin n → Finset G,
      (∀ i ∈ A, B i ⊆ S ∧ (B i).card = 2 ∧ ∀ z ∈ S, u i z ≤ ∑ g ∈ B i, u i g) ∧
      ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (B i) (B j))) →
    (∀ τ : Equiv.Perm (Fin A.card),
      ∃ P : Finset (Fin A.card), ∃ U ⊆ A, A.card < P.card + U.card ∧ 2 ≤ U.card ∧
      ∀ i ∈ U, ∀ j ∈ P, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧
        (S.filter (fun g => u i x < u i g)).card ≤ j.val ∧
        (S.filter (fun g => u i y < u i g)).card ≤ A.card + (τ j).val ∧
        u i x + u i y < u i z) →
    ∃ B : Fin n → Finset G,
      (∀ g, g ∈ S ↔ ∃ j, g ∈ B j) ∧
      (∀ g i j, g ∈ B i → g ∈ B j → i = j) ∧
      ∀ i j g, g ∈ B j → (∑ x ∈ (B j).erase g, u i x) ≤ ∑ x ∈ B i, u i x

theorem main : H1 → H2 → OMA.R_efx_existence_additive_R2_H2_R1_H2_R1.H1 := by
  classical
  intro conflict coalition n m w hn hw inj T gt le many
  have balanced : ∀ (G : Type) [DecidableEq G] (S : Finset G) (u : Fin n → G → ℕ) (a : Fin n → G),
    (∀ i g, 0 < u i g) →
    (∀ i, Function.Injective (fun A : Finset G => ∑ g ∈ A, u i g)) →
    (∀ i, a i ∈ S ∧ ∀ g ∈ S, u i (a i) ≤ u i g) →
    (∀ x ∈ S, ∀ y ∈ S, ∃ i, a i ≠ x ∧ a i ≠ y) →
      S.card = 2 * n → ∃ B : Fin n → Finset G,
      (∀ g, g ∈ S ↔ ∃ j, g ∈ B j) ∧
      (∀ g i j, g ∈ B i → g ∈ B j → i = j) ∧
      ∀ i j g, g ∈ B j → (∑ x ∈ (B j).erase g, u i x) ≤ ∑ x ∈ B i, u i x := by
    intro G _ S u a pos hin low spread hs
    let pack (A : Finset (Fin n)) := ∃ B : Fin n → Finset G,
      (∀ i ∈ A, B i ⊆ S ∧ (B i).card = 2 ∧ ∀ z ∈ S, u i z ≤ ∑ g ∈ B i, u i g) ∧
      ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (B i) (B j)
    by_cases all : pack univ
    · exact pair_cover_efx S u hs all
    by_cases two : ∀ i j : Fin n, i ≠ j → pack {i,j}
    swap
    · push Not at two
      obtain ⟨i,j,ne,bad⟩ := two
      have hn' : 2 ≤ n := by
        have : i.val ≠ j.val := fun e => ne (Fin.ext e)
        omega
      have four : 4 ≤ S.card := by omega
      obtain ⟨g,hg,best⟩ := exists_max_image S (u i) (card_pos.mp (by omega))
      have dj := forced_best S u four i j ne g hg best bad
      have bad' : ¬ pack {j,i} := by rwa [pair_comm]
      have di := forced_best S u four j i ne.symm g hg dj.1 bad'
      by_contra no
      apply no
      exact conflict n hn G S u a pos hin low spread hs i j ne g hg di dj
        (fun e => no (singleton_triple S u hs i g hg di e))
        (fun e => no (singleton_triple S u hs j g hg dj e))
    let L := (univ : Finset (Fin n)).powerset.filter (fun A => ¬pack A)
    have ne : L.Nonempty := ⟨univ, mem_filter.mpr ⟨mem_powerset.mpr (subset_refl _),all⟩⟩
    obtain ⟨A,hA,small⟩ := exists_min_image L Finset.card ne
    have fail := (mem_filter.mp hA).2
    have proper (D : Finset (Fin n)) (hD : D ⊂ A) : pack D := by
      by_contra h
      exact (not_le_of_gt (card_lt_card hD)) (small D
        (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),h⟩))
    have hApos : 0 < A.card := by
      by_contra! z
      have e : A = ∅ := card_eq_zero.mp (by omega)
      exact fail ⟨fun _ => ∅,by simp [e]⟩
    have sz : A.card ≤ n := by simpa using card_le_card (subset_univ A)
    have rank := draft_obstruction S A u A.card hApos rfl (by omega) fail
    have big : 3 ≤ A.card := by
      obtain ⟨_,U,sub,_,hu,_⟩ := rank (Equiv.refl _)
      have := card_le_card sub
      by_contra! lt
      obtain ⟨i,j,ne,e⟩ := card_eq_two.mp (show A.card = 2 by omega)
      exact fail (e.symm ▸ two i j ne)
    exact coalition n hn G S u a pos hin low spread hs two A big proper fail rank
  have ne : T.Nonempty := card_pos.mp (by omega)
  choose a ha best using (fun i : Fin n => exists_min_image T (w i) ne)
  refine balanced_implies_sparse n hn balanced (2*n - T.card) (Fin m) T w a
    (fun i g => (hw i g).1) inj (fun i => ⟨ha i,best i⟩) ?_ (by omega)
  intro x hx y hy
  by_contra! h
  apply many
  refine ⟨x,hx,y,hy,?_⟩
  intro i
  by_cases e : a i = x
  · exact Or.inl (e ▸ best i)
  · exact Or.inr (h i e ▸ best i)

end OMA.R_efx_existence_additive_R2_H2_R1_H2_R1_H1_R1
