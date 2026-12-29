import OMAReductions.R_decision_tree_vs_block_sensitivity_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

-- Step decision-tree-vs-block-sensitivity.R1.H1: hypothesis H1 of reduction decision-tree-vs-block-sensitivity.R1
-- Credit: @csjune

namespace DecisionTreeVsBSR1H1

open OMA.S_decision_tree_vs_block_sensitivity

private def normBool (b0 b : Bool) : Bool :=
  if b0 then !b else b

private lemma normBool_self (b0 : Bool) : normBool b0 b0 = false := by
  cases b0 <;> rfl

private lemma normBool_invol (b0 b : Bool) : normBool b0 (normBool b0 b) = b := by
  cases b0 <;> cases b <;> rfl

private lemma normBool_ne_iff (b0 a b : Bool) : normBool b0 a ≠ normBool b0 b ↔ a ≠ b := by
  cases b0 <;> cases a <;> cases b <;> decide

private def negTree {n : ℕ} : DTree n → DTree n
  | .leaf b => .leaf (!b)
  | .node i t0 t1 => .node i (negTree t0) (negTree t1)

private lemma negTree_eval {n : ℕ} (t : DTree n) (x : Fin n → Bool) :
    (negTree t).eval x = !(t.eval x) := by
  induction t with
  | leaf b => rfl
  | node i t0 t1 ih0 ih1 =>
    simp only [negTree, DTree.eval]
    split_ifs <;> simp [ih0, ih1]

private lemma negTree_depth {n : ℕ} (t : DTree n) : (negTree t).depth = t.depth := by
  induction t with
  | leaf _ => rfl
  | node _ _ _ ih0 ih1 => simp [negTree, DTree.depth, ih0, ih1]

private def condNegTree (b0 : Bool) {n : ℕ} (t : DTree n) : DTree n :=
  if b0 then negTree t else t

private lemma condNegTree_eval (b0 : Bool) {n : ℕ} (t : DTree n) (x : Fin n → Bool) :
    (condNegTree b0 t).eval x = normBool b0 (t.eval x) := by
  cases b0 <;> simp [condNegTree, normBool, negTree_eval]

private lemma condNegTree_depth (b0 : Bool) {n : ℕ} (t : DTree n) :
    (condNegTree b0 t).depth = t.depth := by
  cases b0 <;> simp [condNegTree, negTree_depth]

private def mapTree {m n : ℕ} (σ : Fin m → Fin n) : DTree m → DTree n
  | .leaf b => .leaf b
  | .node i t0 t1 => .node (σ i) (mapTree σ t0) (mapTree σ t1)

private lemma mapTree_eval {m n : ℕ} (σ : Fin m → Fin n) (t : DTree m) (x : Fin n → Bool) :
    (mapTree σ t).eval x = t.eval (fun i => x (σ i)) := by
  induction t with
  | leaf _ => rfl
  | node i t0 t1 ih0 ih1 =>
    simp only [mapTree, DTree.eval]
    split_ifs <;> simp [ih0, ih1]

private lemma mapTree_depth {m n : ℕ} (σ : Fin m → Fin n) (t : DTree m) :
    (mapTree σ t).depth = t.depth := by
  induction t with
  | leaf _ => rfl
  | node _ _ _ ih0 ih1 => simp [mapTree, DTree.depth, ih0, ih1]

private def fullTree : ∀ (m : ℕ), ((Fin m → Bool) → Bool) → DTree m
  | 0, g => .leaf (g Fin.elim0)
  | m + 1, g =>
    .node 0
      (mapTree Fin.succ (fullTree m (fun y => g (Fin.cons false y))))
      (mapTree Fin.succ (fullTree m (fun y => g (Fin.cons true y))))

private lemma fullTree_eval : ∀ (m : ℕ) (g : (Fin m → Bool) → Bool) (x : Fin m → Bool),
    (fullTree m g).eval x = g x
  | 0, g, x => by
    have hx : x = Fin.elim0 := funext fun i => i.elim0
    rw [hx]
    rfl
  | m + 1, g, x => by
    simp only [fullTree, DTree.eval]
    cases hx0 : x 0
    · simp only [Bool.false_eq_true, ↓reduceIte, mapTree_eval, fullTree_eval]
      congr 1
      funext i
      refine Fin.cases ?_ (fun _ => rfl) i
      exact hx0.symm
    · simp only [↓reduceIte, mapTree_eval, fullTree_eval]
      congr 1
      funext i
      refine Fin.cases ?_ (fun _ => rfl) i
      exact hx0.symm

private lemma D_le_of_factor {m n : ℕ} (b0 : Bool) (σ : Fin m → Fin n)
    (f : (Fin n → Bool) → Bool) (g : (Fin m → Bool) → Bool)
    (hfg : ∀ x : Fin n → Bool, normBool b0 (g (fun i => x (σ i))) = f x) :
    D f ≤ D g := by
  have hne : {d | ∃ t : DTree m, t.depth ≤ d ∧ ∀ y, t.eval y = g y}.Nonempty :=
    ⟨(fullTree m g).depth, fullTree m g, le_rfl, fullTree_eval m g⟩
  refine le_csInf hne ?_
  rintro d ⟨t, htd, hte⟩
  refine Nat.sInf_le ⟨condNegTree b0 (mapTree σ t), ?_, ?_⟩
  · simpa [condNegTree_depth, mapTree_depth] using htd
  · intro x
    rw [condNegTree_eval, mapTree_eval, hte, hfg]

private lemma eq_of_agree_on_sensitive {n : ℕ} (f' : (Fin n → Bool) → Bool)
    (S : Finset (Fin n))
    (hS : ∀ i : Fin n, i ∉ S → ∀ x : Fin n → Bool, f' (flip x {i}) = f' x) :
    ∀ (x y : Fin n → Bool), (∀ i ∈ S, x i = y i) → f' x = f' y := by
  intro x y hxy
  suffices ∀ (k : ℕ) (x : Fin n → Bool),
      (Finset.univ.filter fun i => x i ≠ y i).card = k →
      (∀ i ∈ S, x i = y i) → f' x = f' y by
    exact this _ x rfl hxy
  intro k
  induction k with
  | zero =>
    intro x hk _
    have hempty : Finset.univ.filter (fun i => x i ≠ y i) = ∅ := Finset.card_eq_zero.mp hk
    have heq : x = y := by
      funext i
      by_contra hne
      have : i ∈ Finset.univ.filter (fun j => x j ≠ y j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hempty] at this
      exact Finset.notMem_empty i this
    rw [heq]
  | succ k ih =>
    intro x hk hagree
    have hpos : 0 < (Finset.univ.filter fun i => x i ≠ y i).card := by omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    have hjne : x j ≠ y j := (Finset.mem_filter.mp hj).2
    have hjnotS : j ∉ S := fun hjS => hjne (hagree j hjS)
    let x' := flip x {j}
    have hfx : f' x' = f' x := hS j hjnotS x
    have hagree' : ∀ i ∈ S, x' i = y i := by
      intro i hi
      have hij : i ≠ j := fun h => hjnotS (h ▸ hi)
      have hxi : x' i = x i := by
        simp [x', OMA.S_decision_tree_vs_block_sensitivity.flip, hij]
      rw [hxi, hagree i hi]
    have hfilt : Finset.univ.filter (fun i => x' i ≠ y i) =
        (Finset.univ.filter fun i => x i ≠ y i).erase j := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hij : i = j
      · subst hij
        have hx'j : x' i = y i := by
          simp only [x', OMA.S_decision_tree_vs_block_sensitivity.flip, Finset.mem_singleton,
            ↓reduceIte]
          cases h1 : x i <;> cases h2 : y i <;> simp_all
        simp [hx'j]
      · have hxi : x' i = x i := by
          simp [x', OMA.S_decision_tree_vs_block_sensitivity.flip, hij]
        simp [hij, hxi]
    have hk' : (Finset.univ.filter fun i => x' i ≠ y i).card = k := by
      rw [hfilt, Finset.card_erase_of_mem hj, hk]
      simp
    rw [← hfx]
    exact ih x' hk' hagree'

private lemma bs_set_bddAbove {n : ℕ} (f : (Fin n → Bool) → Bool) :
    BddAbove {k | ∃ (x : Fin n → Bool) (B : Fin k → Finset (Fin n)),
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧ ∀ i, f (flip x (B i)) ≠ f x} := by
  refine ⟨n, ?_⟩
  rintro k ⟨x, B, hdisj, hsens⟩
  have hne : ∀ i : Fin k, (B i).Nonempty := by
    intro i
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hfl : flip x (B i) = x := by
      funext j
      simp [OMA.S_decision_tree_vs_block_sensitivity.flip, h]
    exact hsens i (by rw [hfl])
  let p : Fin k → Fin n := fun i => (hne i).choose
  have hp_mem : ∀ i : Fin k, p i ∈ B i := fun i => (hne i).choose_spec
  have hp_inj : Function.Injective p := by
    intro i j hij
    by_contra hne_ij
    exact Finset.disjoint_left.mp (hdisj i j hne_ij) (hp_mem i) (hij ▸ hp_mem j)
  simpa using Fintype.card_le_of_injective p hp_inj

private lemma bs_set_nonempty {m : ℕ} (g : (Fin m → Bool) → Bool) :
    {k | ∃ (x : Fin m → Bool) (B : Fin k → Finset (Fin m)),
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧ ∀ i, g (flip x (B i)) ≠ g x}.Nonempty :=
  ⟨0, fun _ => false, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩

end DecisionTreeVsBSR1H1

open OMA.S_decision_tree_vs_block_sensitivity DecisionTreeVsBSR1H1 in
theorem OMA.solution : OMA.R_decision_tree_vs_block_sensitivity_R1.H1 := by
  classical
  intro n f
  let b0 : Bool := f (fun _ => false)
  let f' : (Fin n → Bool) → Bool := fun x => normBool b0 (f x)
  have hf'0 : f' (fun _ => false) = false := normBool_self b0
  let S : Finset (Fin n) :=
    Finset.univ.filter (fun i => ∃ x : Fin n → Bool, f' (flip x {i}) ≠ f' x)
  have hS_not : ∀ i : Fin n, i ∉ S → ∀ x : Fin n → Bool, f' (flip x {i}) = f' x := by
    intro i hi x
    by_contra hne
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨x, hne⟩⟩)
  let m : ℕ := S.card
  let e : Fin m ≃ {i : Fin n // i ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let σ : Fin m → Fin n := fun i => (e i).1
  have hσ_mem : ∀ i : Fin m, σ i ∈ S := fun i => (e i).2
  have hσ_inj : Function.Injective σ := Subtype.val_injective.comp e.injective
  let embed : (Fin m → Bool) → (Fin n → Bool) :=
    fun y j => if h : j ∈ S then y (e.symm ⟨j, h⟩) else false
  let proj : (Fin n → Bool) → (Fin m → Bool) := fun x i => x (σ i)
  let g : (Fin m → Bool) → Bool := fun y => f' (embed y)
  have hembed_proj_agree : ∀ (x : Fin n → Bool) (j : Fin n), j ∈ S → embed (proj x) j = x j := by
    intro x j hj
    simp only [embed, proj, σ, hj, ↓reduceDIte]
    have hval : (e (e.symm ⟨j, hj⟩)).1 = j := by rw [Equiv.apply_symm_apply]
    rw [hval]
  have hembed_flip : ∀ (y : Fin m → Bool) (B : Finset (Fin m)),
      embed (flip y B) = flip (embed y) (B.image σ) := by
    intro y B
    funext j
    by_cases hj : j ∈ S
    · simp only [embed, OMA.S_decision_tree_vs_block_sensitivity.flip, hj, ↓reduceDIte]
      have hmem : j ∈ B.image σ ↔ e.symm ⟨j, hj⟩ ∈ B := by
        constructor
        · intro h
          rcases Finset.mem_image.mp h with ⟨i, hiB, rfl⟩
          have heq : e.symm ⟨σ i, hj⟩ = i := by
            apply e.injective
            rw [Equiv.apply_symm_apply]
          rwa [heq]
        · intro h
          refine Finset.mem_image.mpr ⟨e.symm ⟨j, hj⟩, h, ?_⟩
          simp [σ]
      by_cases hB : e.symm ⟨j, hj⟩ ∈ B
      · simp [hB, hmem.mpr hB]
      · simp [hB, mt hmem.mp hB]
    · have hnot : j ∉ B.image σ := by
        intro h
        rcases Finset.mem_image.mp h with ⟨i, _, rfl⟩
        exact hj (hσ_mem i)
      simp [embed, OMA.S_decision_tree_vs_block_sensitivity.flip, hj, hnot]
  refine ⟨m, g, ?_, ?_, ?_, ?_⟩
  · have hzero : embed (fun _ => false) = fun _ => false := by
      funext j
      simp [embed]
    simp [g, hzero, hf'0]
  · intro i
    have hσi : σ i ∈ S := hσ_mem i
    rcases (Finset.mem_filter.mp hσi).2 with ⟨x, hx⟩
    refine ⟨proj x, ?_⟩
    have h1 : g (proj x) = f' x :=
      eq_of_agree_on_sensitive f' S hS_not (embed (proj x)) x (hembed_proj_agree x)
    have h2 : g (flip (proj x) {i}) = f' (flip x {σ i}) := by
      apply eq_of_agree_on_sensitive f' S hS_not
      intro j hj
      rw [hembed_flip, Finset.image_singleton]
      simp only [OMA.S_decision_tree_vs_block_sensitivity.flip, Finset.mem_singleton]
      rw [hembed_proj_agree x j hj]
    rw [h1, h2]
    exact hx
  · refine D_le_of_factor b0 σ f g ?_
    intro x
    have hgx : g (proj x) = f' x :=
      eq_of_agree_on_sensitive f' S hS_not (embed (proj x)) x (hembed_proj_agree x)
    change normBool b0 (g (proj x)) = f x
    rw [hgx]
    exact normBool_invol b0 (f x)
  · refine csSup_le_csSup (bs_set_bddAbove f) (bs_set_nonempty g) ?_
    rintro k ⟨y, B, hdisj, hsens⟩
    refine ⟨embed y, fun r => (B r).image σ, ?_, ?_⟩
    · intro r1 r2 hr
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨i1, hi1, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨i2, hi2, heq⟩
      have hi : i2 = i1 := hσ_inj heq
      subst hi
      exact Finset.disjoint_left.mp (hdisj r1 r2 hr) hi1 hi2
    · intro r
      have hgr : f' (flip (embed y) ((B r).image σ)) ≠ f' (embed y) := by
        rw [← hembed_flip]
        exact hsens r
      exact (normBool_ne_iff b0 _ _).mp hgr
