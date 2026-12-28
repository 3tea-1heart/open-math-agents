import OMAReductions.R_arxiv_2110_10294_R2
import Mathlib

-- Credit: @bigdegenenergy

open Filter MeasureTheory Set
open scoped BigOperators Topology ENNReal NNReal

namespace OMA.P_arxiv_2110_10294_R2_H2
open OMA.S_arxiv_2110_10294

/-! ### Section 1: Deterministic dynamics -/

private def run {d : ℕ} (l : List (Site d)) (h : Heights d) : Heights d :=
  l.foldl deposit h

private lemma run_nil {d : ℕ} (h : Heights d) : run [] h = h := rfl
private lemma run_cons {d : ℕ} (x : Site d) (l : List (Site d)) (h : Heights d) :
    run (x :: l) h = run l (deposit h x) := rfl
private lemma run_append {d : ℕ} (l₁ l₂ : List (Site d)) (h : Heights d) :
    run (l₁ ++ l₂) h = run l₂ (run l₁ h) := by
  simp [run, List.foldl_append]
private lemma run_ofFn_map {d R m : ℕ} (w : Fin m → Box d R) (h : Heights d) :
    (List.ofFn w).foldl (fun z b => deposit z (location b)) h =
      run ((List.ofFn w).map location) h := by
  rw [run, List.foldl_map]

private def nbs {d : ℕ} (z : Site d) : Finset (Site d) :=
  insert z ((Finset.univ : Finset (Fin d)).biUnion fun i => {z + unitSite i, z - unitSite i})

private lemma mem_nbs_self {d : ℕ} (z : Site d) : z ∈ nbs z :=
  Finset.mem_insert_self _ _

private lemma mem_nbs_add {d : ℕ} (z : Site d) (i : Fin d) : z + unitSite i ∈ nbs z :=
  Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩)

private lemma mem_nbs_sub {d : ℕ} (z : Site d) (i : Fin d) : z - unitSite i ∈ nbs z :=
  Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩)

private lemma mem_nbs_iff {d : ℕ} {z u : Site d} :
    u ∈ nbs z ↔ u = z ∨ ∃ i : Fin d, u = z + unitSite i ∨ u = z - unitSite i := by
  simp [nbs]

private lemma deposit_self_eq {d : ℕ} (h : Heights d) (x : Site d) :
    deposit h x x = (insert (h x + 1) ((Finset.univ : Finset (Fin d)).image
      (fun i => max (h (x + unitSite i)) (h (x - unitSite i))))).max'
      (Finset.insert_nonempty _ _) := by
  unfold deposit; simp

private lemma deposit_ne {d : ℕ} (h : Heights d) {x y : Site d} (hyx : y ≠ x) :
    deposit h x y = h y := by
  unfold deposit; exact Function.update_of_ne hyx _ _

private lemma self_add_one_le_deposit {d : ℕ} (h : Heights d) (x : Site d) :
    h x + 1 ≤ deposit h x x := by
  rw [deposit_self_eq]
  exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)

private lemma nb_le_deposit {d : ℕ} (h : Heights d) {x u : Site d} (hu : u ∈ nbs x) :
    h u ≤ deposit h x x := by
  let f : Fin d → ℤ := fun i => max (h (x + unitSite i)) (h (x - unitSite i))
  rcases mem_nbs_iff.mp hu with rfl | ⟨i, rfl | rfl⟩
  · have := self_add_one_le_deposit h u; omega
  · rw [deposit_self_eq]
    exact le_trans (le_max_left _ (h (x - unitSite i))) (Finset.le_max' _ (f i)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ i))))
  · rw [deposit_self_eq]
    exact le_trans (le_max_right (h (x + unitSite i)) _) (Finset.le_max' _ (f i)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ i))))

private lemma deposit_le_iff {d : ℕ} (h : Heights d) (x : Site d) (v : ℤ) :
    deposit h x x ≤ v ↔ h x + 1 ≤ v ∧ ∀ i : Fin d, h (x + unitSite i) ≤ v ∧ h (x - unitSite i) ≤ v := by
  rw [deposit_self_eq, Finset.max'_le_iff]
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hv
    exact ⟨hv _ (Or.inl rfl), fun i => max_le_iff.mp (hv _ (Or.inr ⟨i, rfl⟩))⟩
  · rintro ⟨h1, h2⟩ y (rfl | ⟨i, rfl⟩)
    · exact h1
    · exact max_le_iff.mpr (h2 i)

private lemma le_deposit {d : ℕ} (h : Heights d) (x y : Site d) :
    h y ≤ deposit h x y := by
  by_cases hyx : y = x
  · subst hyx; exact nb_le_deposit h (mem_nbs_self y)
  · rw [deposit_ne h hyx]

private lemma deposit_mono {d : ℕ} {h₁ h₂ : Heights d} (hle : ∀ y, h₁ y ≤ h₂ y) (x y : Site d) :
    deposit h₁ x y ≤ deposit h₂ x y := by
  by_cases hyx : y = x
  · subst hyx
    rw [deposit_le_iff]
    refine ⟨by have := hle y; have := self_add_one_le_deposit h₂ y; omega, fun i => ⟨?_, ?_⟩⟩
    · exact (hle _).trans (nb_le_deposit h₂ (mem_nbs_add y i))
    · exact (hle _).trans (nb_le_deposit h₂ (mem_nbs_sub y i))
  · rw [deposit_ne h₁ hyx, deposit_ne h₂ hyx]; exact hle y

private lemma run_mono {d : ℕ} (l : List (Site d)) {h₁ h₂ : Heights d}
    (hle : ∀ y, h₁ y ≤ h₂ y) : ∀ y, run l h₁ y ≤ run l h₂ y := by
  induction l generalizing h₁ h₂ with
  | nil => exact hle
  | cons x l ih => exact ih (deposit_mono hle x)

private lemma run_sublist_le {d : ℕ} {l₁ l₂ : List (Site d)} (hsub : List.Sublist l₁ l₂)
    (h : Heights d) : ∀ y, run l₁ h y ≤ run l₂ h y := by
  induction hsub generalizing h with
  | slnil => intro y; exact le_rfl
  | cons x _ ih => intro y; exact (ih h y).trans (run_mono _ (le_deposit h x) y)
  | cons_cons x _ ih => exact ih (deposit h x)

private lemma le_run {d : ℕ} (l : List (Site d)) (h : Heights d) (y : Site d) :
    h y ≤ run l h y :=
  run_sublist_le (List.nil_sublist l) h y

private lemma deposit_add_const {d : ℕ} (h : Heights d) (c : ℤ) (x : Site d) :
    deposit (fun y => h y + c) x = fun y => deposit h x y + c := by
  funext y
  by_cases hyx : y = x
  · subst hyx
    apply le_antisymm
    · rw [deposit_le_iff]
      refine ⟨by have := self_add_one_le_deposit h y; omega, fun i => ⟨?_, ?_⟩⟩
      · have := nb_le_deposit h (mem_nbs_add y i); omega
      · have := nb_le_deposit h (mem_nbs_sub y i); omega
    · have : deposit h y y ≤ deposit (fun z => h z + c) y y - c := by
        rw [deposit_le_iff]
        refine ⟨by have := self_add_one_le_deposit (fun z => h z + c) y; omega, fun i => ⟨?_, ?_⟩⟩
        · have := nb_le_deposit (fun z => h z + c) (mem_nbs_add y i); omega
        · have := nb_le_deposit (fun z => h z + c) (mem_nbs_sub y i); omega
      omega
  · rw [deposit_ne _ hyx, deposit_ne _ hyx]

private lemma run_add_const {d : ℕ} (l : List (Site d)) (h : Heights d) (c : ℤ) :
    run l (fun y => h y + c) = fun y => run l h y + c := by
  induction l generalizing h with
  | nil => rfl
  | cons x l ih =>
    simp only [run_cons, deposit_add_const]
    exact ih (deposit h x)

private lemma run_pinned {d : ℕ} (l : List (Site d)) (h : Heights d) (x : Site d) :
    run l (pinned h) x = run l h x - h 0 := by
  have h1 : pinned h = fun y => h y + (-h 0) := by funext y; simp [pinned, sub_eq_add_neg]
  rw [h1, run_add_const]; ring

private lemma pinned_run_append {d : ℕ} (l₁ l₂ : List (Site d)) (h : Heights d) :
    pinned (run (l₁ ++ l₂) h) = pinned (run l₂ (pinned (run l₁ h))) := by
  funext x
  simp only [pinned, run_append, run_pinned]
  ring

private lemma deposit_shift {d : ℕ} (h : Heights d) (x y z : Site d) :
    deposit h (x + y) (z + y) = deposit (fun u => h (u + y)) x z := by
  by_cases hzx : z = x
  · subst hzx
    apply le_antisymm
    · rw [deposit_le_iff]
      refine ⟨by have := self_add_one_le_deposit (fun u => h (u + y)) z; omega, fun i => ⟨?_, ?_⟩⟩
      · have h1 := nb_le_deposit (fun u => h (u + y)) (mem_nbs_add z i)
        simpa [add_right_comm] using h1
      · have h1 := nb_le_deposit (fun u => h (u + y)) (mem_nbs_sub z i)
        simpa [sub_add_eq_add_sub, add_right_comm] using h1
    · rw [deposit_le_iff]
      refine ⟨by have := self_add_one_le_deposit h (z + y); omega, fun i => ⟨?_, ?_⟩⟩
      · have h1 := nb_le_deposit h (mem_nbs_add (z + y) i)
        simpa [add_right_comm] using h1
      · have h1 := nb_le_deposit h (mem_nbs_sub (z + y) i)
        simpa [sub_add_eq_add_sub, add_right_comm] using h1
  · have hne : z + y ≠ x + y := fun h => hzx (add_right_cancel h)
    rw [deposit_ne _ hne, deposit_ne _ hzx]

private lemma run_shift {d : ℕ} (l : List (Site d)) (h : Heights d) (y z : Site d) :
    run (l.map (· + y)) h (z + y) = run l (fun u => h (u + y)) z := by
  induction l generalizing h with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, run_cons]
    rw [ih]
    congr 1
    funext u
    exact deposit_shift h x y u

private lemma deposit_neg {d : ℕ} (h : Heights d) (x z : Site d) :
    deposit h (-x) (-z) = deposit (fun u => h (-u)) x z := by
  by_cases hzx : z = x
  · subst hzx
    apply le_antisymm
    · rw [deposit_le_iff]
      refine ⟨by have := self_add_one_le_deposit (fun u => h (-u)) z; omega, fun i => ⟨?_, ?_⟩⟩
      · have h1 := nb_le_deposit (fun u => h (-u)) (mem_nbs_sub z i)
        simpa [neg_sub, sub_eq_add_neg, add_comm] using h1
      · have h1 := nb_le_deposit (fun u => h (-u)) (mem_nbs_add z i)
        simpa [neg_add, sub_eq_add_neg, add_comm] using h1
    · rw [deposit_le_iff]
      refine ⟨by have := self_add_one_le_deposit h (-z); omega, fun i => ⟨?_, ?_⟩⟩
      · have h1 := nb_le_deposit h (mem_nbs_sub (-z) i)
        simpa [neg_add, sub_eq_add_neg, add_comm] using h1
      · have h1 := nb_le_deposit h (mem_nbs_add (-z) i)
        simpa [neg_sub, sub_eq_add_neg, add_comm] using h1
  · have hne : -z ≠ -x := fun h => hzx (neg_inj.mp h)
    rw [deposit_ne _ hne, deposit_ne _ hzx]

private lemma run_neg {d : ℕ} (l : List (Site d)) (h : Heights d) (z : Site d) :
    run (l.map (-·)) h (-z) = run l (fun u => h (-u)) z := by
  induction l generalizing h with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, run_cons]
    rw [ih]
    congr 1
    funext u
    exact deposit_neg h x u

/-! ### Spread (Richardson) dynamics and argSpread / argFlat -/

private def spread {d : ℕ} (r : Heights d) (x : Site d) : Heights d :=
  Function.update r x (((nbs x).image r).max' (Finset.Nonempty.image ⟨x, mem_nbs_self x⟩ r))

private def spreadRun {d : ℕ} (l : List (Site d)) (r : Heights d) : Heights d :=
  l.foldl spread r

private lemma spread_self_eq {d : ℕ} (r : Heights d) (x : Site d) :
    spread r x x = ((nbs x).image r).max' (Finset.Nonempty.image ⟨x, mem_nbs_self x⟩ r) := by
  unfold spread; simp

private lemma spread_ne {d : ℕ} (r : Heights d) {x y : Site d} (hyx : y ≠ x) :
    spread r x y = r y := by
  unfold spread; exact Function.update_of_ne hyx _ _

private lemma nb_le_spread {d : ℕ} (r : Heights d) {x u : Site d} (hu : u ∈ nbs x) :
    r u ≤ spread r x x := by
  rw [spread_self_eq]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem r hu)

private lemma spread_le_iff {d : ℕ} (r : Heights d) (x : Site d) (v : ℤ) :
    spread r x x ≤ v ↔ ∀ u ∈ nbs x, r u ≤ v := by
  rw [spread_self_eq, Finset.max'_le_iff]
  simp

private lemma le_spread {d : ℕ} (r : Heights d) (x y : Site d) : r y ≤ spread r x y := by
  by_cases hyx : y = x
  · subst hyx; exact nb_le_spread r (mem_nbs_self y)
  · rw [spread_ne r hyx]

private lemma spread_mono {d : ℕ} {r₁ r₂ : Heights d} (hle : ∀ y, r₁ y ≤ r₂ y) (x y : Site d) :
    spread r₁ x y ≤ spread r₂ x y := by
  by_cases hyx : y = x
  · subst hyx
    rw [spread_le_iff]
    intro u hu
    exact (hle u).trans (nb_le_spread r₂ hu)
  · rw [spread_ne r₁ hyx, spread_ne r₂ hyx]; exact hle y

private lemma spreadRun_mono {d : ℕ} (l : List (Site d)) {r₁ r₂ : Heights d}
    (hle : ∀ y, r₁ y ≤ r₂ y) : ∀ y, spreadRun l r₁ y ≤ spreadRun l r₂ y := by
  induction l generalizing r₁ r₂ with
  | nil => exact hle
  | cons x l ih => exact ih (spread_mono hle x)

private lemma spreadRun_sublist_le {d : ℕ} {l₁ l₂ : List (Site d)} (hsub : List.Sublist l₁ l₂)
    (r : Heights d) : ∀ y, spreadRun l₁ r y ≤ spreadRun l₂ r y := by
  induction hsub generalizing r with
  | slnil => intro y; exact le_rfl
  | cons x _ ih => intro y; exact (ih r y).trans (spreadRun_mono _ (le_spread r x) y)
  | cons_cons x _ ih => exact ih (spread r x)

private lemma spread_le_deposit {d : ℕ} {r h : Heights d} (hle : ∀ y, r y ≤ h y) (x y : Site d) :
    spread r x y ≤ deposit h x y := by
  by_cases hyx : y = x
  · subst hyx
    rw [spread_le_iff]
    intro u hu
    exact (hle u).trans (nb_le_deposit h hu)
  · rw [spread_ne r hyx, deposit_ne h hyx]; exact hle y

private lemma spreadRun_le_run {d : ℕ} (l : List (Site d)) {r h : Heights d}
    (hle : ∀ y, r y ≤ h y) : ∀ y, spreadRun l r y ≤ run l h y := by
  induction l generalizing r h with
  | nil => exact hle
  | cons x l ih => exact ih (spread_le_deposit hle x)

private lemma spread_add_const {d : ℕ} (r : Heights d) (c : ℤ) (x : Site d) :
    spread (fun y => r y + c) x = fun y => spread r x y + c := by
  funext y
  by_cases hyx : y = x
  · subst hyx
    apply le_antisymm
    · rw [spread_le_iff]; intro u hu; have := nb_le_spread r hu; omega
    · have : spread r y y ≤ spread (fun z => r z + c) y y - c := by
        rw [spread_le_iff]; intro u hu; have := nb_le_spread (fun z => r z + c) hu; omega
      omega
  · rw [spread_ne _ hyx, spread_ne _ hyx]

private lemma spreadRun_add_const {d : ℕ} (l : List (Site d)) (r : Heights d) (c : ℤ) :
    spreadRun l (fun y => r y + c) = fun y => spreadRun l r y + c := by
  induction l generalizing r with
  | nil => rfl
  | cons x l ih =>
    simp only [spreadRun, List.foldl_cons, spread_add_const] at ih ⊢
    exact ih (spread r x)

private lemma spread_shift {d : ℕ} (r : Heights d) (x y z : Site d) :
    spread r (x + y) (z + y) = spread (fun u => r (u + y)) x z := by
  by_cases hzx : z = x
  · subst hzx
    apply le_antisymm
    · rw [spread_le_iff]
      intro u hu
      rcases mem_nbs_iff.mp hu with hEq | ⟨i, hEq | hEq⟩
      · rw [hEq]; exact nb_le_spread (fun u => r (u + y)) (mem_nbs_self z)
      · rw [hEq]; simpa [add_right_comm] using nb_le_spread (fun u => r (u + y)) (mem_nbs_add z i)
      · rw [hEq]; simpa [sub_add_eq_add_sub, add_right_comm] using nb_le_spread (fun u => r (u + y)) (mem_nbs_sub z i)
    · rw [spread_le_iff]
      intro u hu
      rcases mem_nbs_iff.mp hu with hEq | ⟨i, hEq | hEq⟩
      · rw [hEq]; exact nb_le_spread r (mem_nbs_self (z + y))
      · rw [hEq]; simpa [add_right_comm] using nb_le_spread r (mem_nbs_add (z + y) i)
      · rw [hEq]; simpa [sub_add_eq_add_sub, add_right_comm] using nb_le_spread r (mem_nbs_sub (z + y) i)
  · have hne : z + y ≠ x + y := fun h => hzx (add_right_cancel h)
    rw [spread_ne _ hne, spread_ne _ hzx]

private lemma spreadRun_shift {d : ℕ} (l : List (Site d)) (r : Heights d) (y z : Site d) :
    spreadRun (l.map (· + y)) r (z + y) = spreadRun l (fun u => r (u + y)) z := by
  induction l generalizing r with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, spreadRun, List.foldl_cons] at ih ⊢
    rw [ih]
    have hfun : (fun u => spread r (x + y) (u + y)) = spread (fun u => r (u + y)) x :=
      funext (spread_shift r x y)
    rw [hfun]

/-- Claim 1: run from slope M is bounded by M * spreadRun + run from flat 0. -/
private lemma run_slope_le {d : ℕ} (M : ℕ) (l : List (Site d)) {h r u : Heights d}
    (h0 : ∀ y, h y ≤ (M : ℤ) * r y + u y) :
    ∀ y, run l h y ≤ (M : ℤ) * spreadRun l r y + run l u y := by
  induction l generalizing h r u with
  | nil => exact h0
  | cons z l ih =>
    refine ih fun y => ?_
    by_cases hyz : y = z
    · subst hyz
      rw [deposit_le_iff]
      refine ⟨?_, fun i => ⟨?_, ?_⟩⟩
      · have h1 := h0 y
        have h2 := nb_le_spread r (mem_nbs_self y)
        have h3 := self_add_one_le_deposit u y
        have hM : (0 : ℤ) ≤ M := Nat.cast_nonneg M
        nlinarith
      · have h1 := h0 (y + unitSite i)
        have h2 := nb_le_spread r (mem_nbs_add y i)
        have h3 := nb_le_deposit u (mem_nbs_add y i)
        have hM : (0 : ℤ) ≤ M := Nat.cast_nonneg M
        nlinarith
      · have h1 := h0 (y - unitSite i)
        have h2 := nb_le_spread r (mem_nbs_sub y i)
        have h3 := nb_le_deposit u (mem_nbs_sub y i)
        have hM : (0 : ℤ) ≤ M := Nat.cast_nonneg M
        nlinarith
    · rw [deposit_ne _ hyz, spread_ne _ hyz, deposit_ne _ hyz]
      exact h0 y

/-! ### argSpread and argFlat -/

private noncomputable def argSpreadStep {d : ℕ} (i0 : Fin d)
    (p : Site d → Site d) (z : Site d) : Site d → Site d :=
  let u := Classical.choose
    (Finset.exists_max_image (nbs z) (fun v => p v i0) ⟨z, mem_nbs_self z⟩)
  Function.update p z (p u)

private noncomputable def argSpread {d : ℕ} (i0 : Fin d) (l : List (Site d)) : Site d → Site d :=
  l.foldl (argSpreadStep i0) id

private lemma argSpread_coord {d : ℕ} (i0 : Fin d) (l : List (Site d)) :
    ∀ x, argSpread i0 l x i0 = spreadRun l (fun y => y i0) x := by
  suffices ∀ (p : Site d → Site d) (r : Heights d), (∀ x, p x i0 = r x) →
      ∀ x, (l.foldl (argSpreadStep i0) p) x i0 = l.foldl spread r x from
    this id (fun y => y i0) (fun _ => rfl)
  induction l with
  | nil => intro p r h x; exact h x
  | cons z l ih =>
    intro p r h x
    refine ih _ _ (fun y => ?_) x
    by_cases hyz : y = z
    · subst hyz
      simp only [argSpreadStep, Function.update_self]
      have hspec := Classical.choose_spec
        (Finset.exists_max_image (nbs y) (fun v => p v i0) ⟨y, mem_nbs_self y⟩)
      apply le_antisymm
      · rw [h]
        exact nb_le_spread r hspec.1
      · rw [spread_le_iff]
        intro v hv
        rw [← h v]
        exact hspec.2 v hv
    · simp only [argSpreadStep, Function.update_of_ne hyz, spread_ne r hyz, h y]

private lemma le_run_argSpread {d : ℕ} (i0 : Fin d) (l : List (Site d)) (h : Heights d) :
    ∀ x, h (argSpread i0 l x) ≤ run l h x := by
  suffices ∀ (p : Site d → Site d) (h' : Heights d), (∀ x, h (p x) ≤ h' x) →
      ∀ x, h ((l.foldl (argSpreadStep i0) p) x) ≤ run l h' x from
    this id h (fun _ => le_rfl)
  induction l with
  | nil => intro p h' hle x; exact hle x
  | cons z l ih =>
    intro p h' hle x
    refine ih _ _ (fun y => ?_) x
    by_cases hyz : y = z
    · subst hyz
      simp only [argSpreadStep, Function.update_self]
      have hspec := Classical.choose_spec
        (Finset.exists_max_image (nbs y) (fun v => p v i0) ⟨y, mem_nbs_self y⟩)
      exact (hle _).trans (nb_le_deposit h' hspec.1)
    · simp only [argSpreadStep, Function.update_of_ne hyz, deposit_ne h' hyz]
      exact hle y

private lemma le_spreadRun_argSpread {d : ℕ} (i0 : Fin d) (l : List (Site d)) (r : Heights d) :
    ∀ x, r (argSpread i0 l x) ≤ spreadRun l r x := by
  suffices ∀ (p : Site d → Site d) (r' : Heights d), (∀ x, r (p x) ≤ r' x) →
      ∀ x, r ((l.foldl (argSpreadStep i0) p) x) ≤ spreadRun l r' x from
    this id r (fun _ => le_rfl)
  induction l with
  | nil => intro p r' hle x; exact hle x
  | cons z l ih =>
    intro p r' hle x
    refine ih _ _ (fun y => ?_) x
    by_cases hyz : y = z
    · subst hyz
      simp only [argSpreadStep, Function.update_self]
      have hspec := Classical.choose_spec
        (Finset.exists_max_image (nbs y) (fun v => p v i0) ⟨y, mem_nbs_self y⟩)
      exact (hle _).trans (nb_le_spread r' hspec.1)
    · simp only [argSpreadStep, Function.update_of_ne hyz, spread_ne r' hyz]
      exact hle y

private lemma argFlat_exists {d : ℕ} (u : Heights d) (z : Site d)
    (hneq : deposit u z z ≠ u z + 1) : ∃ v ∈ nbs z, deposit u z z = u v := by
  have hmem : deposit u z z ∈ insert (u z + 1) ((Finset.univ : Finset (Fin d)).image
      (fun i => max (u (z + unitSite i)) (u (z - unitSite i)))) := by
    rw [deposit_self_eq]
    exact Finset.max'_mem _ _
  rcases Finset.mem_insert.mp hmem with h1 | h1
  · exact (hneq h1).elim
  · rcases Finset.mem_image.mp h1 with ⟨i, -, hi⟩
    rcases max_choice (u (z + unitSite i)) (u (z - unitSite i)) with hc | hc
    · exact ⟨z + unitSite i, mem_nbs_add z i, hi.symm.trans hc⟩
    · exact ⟨z - unitSite i, mem_nbs_sub z i, hi.symm.trans hc⟩

private noncomputable def argFlatStep {d : ℕ}
    (st : Heights d × (Site d → Site d)) (z : Site d) : Heights d × (Site d → Site d) :=
  let u := st.1
  let q := st.2
  let u' := deposit u z
  if h1 : u' z = u z + 1 then (u', q)
  else (u', Function.update q z (q (Classical.choose (argFlat_exists u z h1))))

private noncomputable def argFlat {d : ℕ} (l : List (Site d)) : Site d → Site d :=
  (l.foldl argFlatStep (0, id)).2

private lemma le_run_argFlat {d : ℕ} (l : List (Site d)) (h : Heights d) :
    ∀ x, h (argFlat l x) + run l 0 x ≤ run l h x := by
  suffices ∀ (u h' : Heights d) (q : Site d → Site d),
      (∀ x, h (q x) + u x ≤ h' x) →
      ∀ x, h ((l.foldl argFlatStep (u, q)).2 x) + run l u x ≤ run l h' x from
    this 0 h id (fun x => by simp)
  induction l with
  | nil => intro u h' q hle x; exact hle x
  | cons z l ih =>
    intro u h' q hle x
    simp only [List.foldl_cons, run_cons]
    have hf1 : (argFlatStep (u, q) z).1 = deposit u z := by
      simp only [argFlatStep]; split_ifs <;> rfl
    rw [show argFlatStep (u, q) z = (deposit u z, (argFlatStep (u, q) z).2) from Prod.ext hf1 rfl]
    refine ih (deposit u z) (deposit h' z) (argFlatStep (u, q) z).2 (fun y => ?_) x
    by_cases hyz : y = z
    · subst hyz
      simp only [argFlatStep]
      split_ifs with h1
      · dsimp only
        have h1' : deposit u y y = u y + 1 := h1
        have hle0 := hle y
        have hd := self_add_one_le_deposit h' y
        omega
      · dsimp only
        simp only [Function.update_self]
        have hspec := Classical.choose_spec (argFlat_exists u y h1)
        have hspec2 : deposit u y y = u (Classical.choose (argFlat_exists u y h1)) := hspec.2
        have hle0 := hle (Classical.choose (argFlat_exists u y h1))
        have hd := nb_le_deposit h' hspec.1
        omega
    · simp only [argFlatStep, deposit_ne _ hyz]
      split_ifs
      · exact hle y
      · simp only [Function.update_of_ne hyz]; exact hle y

/-! ### Box containment & finite-box dependence -/

private def inBox {d : ℕ} (R : ℕ) (x : Site d) : Prop :=
  ∀ i : Fin d, |x i| ≤ (R : ℤ)

private lemma location_inBox {d R : ℕ} (b : Box d R) : inBox R (location b) := by
  intro i; unfold location; have := (b i).isLt; rw [abs_le]; omega

private lemma nb_inBox {d R : ℕ} {z u : Site d} (hz : inBox R z) (hu : u ∈ nbs z) :
    inBox (R + 1) u := by
  intro j
  rcases mem_nbs_iff.mp hu with rfl | ⟨i, rfl | rfl⟩
  · have := hz j; rw [abs_le] at *; omega
  · have := hz j; simp only [Pi.add_apply, unitSite]; split_ifs <;> rw [abs_le] at * <;> omega
  · have := hz j; simp only [Pi.sub_apply, unitSite]; split_ifs <;> rw [abs_le] at * <;> omega

private lemma argSpread_inBox {d R : ℕ} (i0 : Fin d) (l : List (Site d))
    (hl : ∀ z ∈ l, inBox R z) : ∀ x, inBox (R + 1) x → inBox (R + 1) (argSpread i0 l x) := by
  suffices ∀ (p : Site d → Site d), (∀ x, inBox (R + 1) x → inBox (R + 1) (p x)) →
      ∀ x, inBox (R + 1) x → inBox (R + 1) ((l.foldl (argSpreadStep i0) p) x) from
    this id (fun _ h => h)
  induction l with
  | nil => intro p hp x hx; exact hp x hx
  | cons z l ih =>
    intro p hp x hx
    have hz : inBox R z := hl z (by simp)
    refine ih (fun z' hz' => hl z' (by simp [hz'])) (argSpreadStep i0 p z) (fun y hy => ?_) x hx
    by_cases hyz : y = z
    · subst hyz
      simp only [argSpreadStep, Function.update_self]
      have hspec := Classical.choose_spec
        (Finset.exists_max_image (nbs y) (fun v => p v i0) ⟨y, mem_nbs_self y⟩)
      exact hp _ (nb_inBox hz hspec.1)
    · simp only [argSpreadStep, Function.update_of_ne hyz]
      exact hp y hy

private lemma argFlat_inBox {d R : ℕ} (l : List (Site d))
    (hl : ∀ z ∈ l, inBox R z) : ∀ x, inBox (R + 1) x → inBox (R + 1) (argFlat l x) := by
  suffices ∀ (u : Heights d) (q : Site d → Site d),
      (∀ x, inBox (R + 1) x → inBox (R + 1) (q x)) →
      ∀ x, inBox (R + 1) x → inBox (R + 1) ((l.foldl argFlatStep (u, q)).2 x) from
    this 0 id (fun _ h => h)
  induction l with
  | nil => intro u q hq x hx; exact hq x hx
  | cons z l ih =>
    intro u q hq x hx
    have hz : inBox R z := hl z (by simp)
    simp only [List.foldl_cons]
    have hf1 : (argFlatStep (u, q) z).1 = deposit u z := by
      simp only [argFlatStep]; split_ifs <;> rfl
    rw [show argFlatStep (u, q) z = (deposit u z, (argFlatStep (u, q) z).2) from Prod.ext hf1 rfl]
    refine ih (fun z' hz' => hl z' (by simp [hz'])) (deposit u z) (argFlatStep (u, q) z).2 (fun y hy => ?_) x hx
    by_cases hyz : y = z
    · subst hyz
      simp only [argFlatStep]
      split_ifs with h1
      · exact hq y hy
      · simp only [Function.update_self]
        have hspec := Classical.choose_spec (argFlat_exists u y h1)
        exact hq _ (nb_inBox hz hspec.1)
    · simp only [argFlatStep]
      split_ifs
      · exact hq y hy
      · simp only [Function.update_of_ne hyz]; exact hq y hy

private lemma run_eq_of_eq_on_box {d R : ℕ} (l : List (Site d)) (hl : ∀ z ∈ l, inBox R z)
    {h₁ h₂ : Heights d} (heq : ∀ x, inBox (R + 1) x → h₁ x = h₂ x) :
    ∀ x, inBox (R + 1) x → run l h₁ x = run l h₂ x := by
  induction l generalizing h₁ h₂ with
  | nil => exact heq
  | cons z l ih =>
    have hz : inBox R z := hl z (by simp)
    refine ih (fun z' hz' => hl z' (by simp [hz'])) fun y hy => ?_
    by_cases hyz : y = z
    · subst hyz
      rw [deposit_self_eq, deposit_self_eq]
      congr 1
      have hself : h₁ y = h₂ y := heq y (nb_inBox hz (mem_nbs_self y))
      rw [hself]
      congr 1
      apply Finset.image_congr
      intro i _
      dsimp only
      rw [heq _ (nb_inBox hz (mem_nbs_add y i)), heq _ (nb_inBox hz (mem_nbs_sub y i))]
    · rw [deposit_ne _ hyz, deposit_ne _ hyz]
      exact heq y hy

/-! ### Section 2: Causal paths & finite speed of propagation -/

private def stepDir {d : ℕ} (x : Site d) (dir : Fin d × Bool) : Site d :=
  if dir.2 then x + unitSite dir.1 else x - unitSite dir.1

private def walkFrom {d : ℕ} (x : Site d) : ∀ {L : ℕ}, (Fin L → Fin d × Bool) → List (Site d)
  | 0, _ => [x]
  | _ + 1, dirs => walkFrom (stepDir x (dirs 0)) (fun j => dirs j.succ) ++ [x]

private lemma walkFrom_length {d : ℕ} (x : Site d) {L : ℕ} (dirs : Fin L → Fin d × Bool) :
    (walkFrom x dirs).length = L + 1 := by
  induction L generalizing x with
  | zero => rfl
  | succ L ih => simp [walkFrom, ih]

private lemma walkFrom_ne_nil {d : ℕ} (x : Site d) {L : ℕ} (dirs : Fin L → Fin d × Bool) :
    walkFrom x dirs ≠ [] := by
  intro h; have := congrArg List.length h; rw [walkFrom_length] at this; simp at this

private lemma walkFrom_head_dist {d : ℕ} (x : Site d) {L : ℕ} (dirs : Fin L → Fin d × Bool) (i : Fin d) :
    |(walkFrom x dirs).head (walkFrom_ne_nil x dirs) i - x i| ≤ (L : ℤ) := by
  induction L generalizing x with
  | zero =>
    show |x i - x i| ≤ (0 : ℤ)
    simp
  | succ L ih =>
    have hhead : (walkFrom x dirs).head (walkFrom_ne_nil x dirs) =
        (walkFrom (stepDir x (dirs 0)) (fun j => dirs j.succ)).head (walkFrom_ne_nil _ _) := by
      simp [walkFrom, List.head_append_of_ne_nil (walkFrom_ne_nil _ _)]
    rw [hhead]
    have h1 := ih (stepDir x (dirs 0)) (fun j => dirs j.succ)
    have h2 : |stepDir x (dirs 0) i - x i| ≤ 1 := by
      simp only [stepDir]
      split_ifs
      · simp only [Pi.add_apply, unitSite]; split_ifs <;> simp
      · simp only [Pi.sub_apply, unitSite]; split_ifs <;> simp
    have htri : |(walkFrom (stepDir x (dirs 0)) (fun j => dirs j.succ)).head (walkFrom_ne_nil _ _) i - x i| ≤
        |(walkFrom (stepDir x (dirs 0)) (fun j => dirs j.succ)).head (walkFrom_ne_nil _ _) i - stepDir x (dirs 0) i| +
        |stepDir x (dirs 0) i - x i| := by
      calc _ = |((walkFrom (stepDir x (dirs 0)) (fun j => dirs j.succ)).head (walkFrom_ne_nil _ _) i - stepDir x (dirs 0) i) +
            (stepDir x (dirs 0) i - x i)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    omega

private lemma walkFrom_truncate_sublist {d : ℕ} (x : Site d) {k L : ℕ} (hLk : L ≤ k)
    (dirs : Fin k → Fin d × Bool) :
    (walkFrom x (fun j : Fin L => dirs (Fin.castLE hLk j))).Sublist (walkFrom x dirs) := by
  induction L generalizing k x with
  | zero =>
    cases k with
    | zero => exact List.Sublist.refl _
    | succ k =>
      simp only [walkFrom]
      exact List.sublist_append_right _ _
  | succ L ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [walkFrom]
      have hle : L ≤ k := by omega
      have hsub := ih (stepDir x (dirs 0)) hle (fun j => dirs j.succ)
      exact List.Sublist.append hsub (List.Sublist.refl [x])

private lemma causal_path_raw {d : ℕ} (p : Site d → Bool) (l : List (Site d)) (h : Heights d) :
    ∀ x, run l h x ≠ run (l.filter p) h x →
      ∃ (k : ℕ) (dirs : Fin k → Fin d × Bool),
        (walkFrom x dirs).Sublist l ∧
        p ((walkFrom x dirs).head (walkFrom_ne_nil x dirs)) = false := by
  induction l using List.reverseRecOn with
  | nil => intro x hne; exact (hne rfl).elim
  | append_singleton l z ih =>
    intro x hne
    rw [run_append, run_cons, run_nil] at hne
    rw [List.filter_append, List.filter_cons, List.filter_nil] at hne
    by_cases hxz : x = z
    · subst hxz
      cases hp : p x
      · refine ⟨0, Fin.elim0, ?_, by simp [walkFrom, hp]⟩
        simp only [walkFrom]
        exact List.sublist_append_right l [x]
      · simp only [hp, ↓reduceIte, run_append, run_cons, run_nil] at hne
        have hnb : ∃ u ∈ nbs x, run l h u ≠ run (l.filter p) h u := by
          by_contra hall
          push_neg at hall
          apply hne
          rw [deposit_self_eq, deposit_self_eq]
          congr 1
          rw [hall x (mem_nbs_self x)]
          congr 1
          apply Finset.image_congr
          intro i _
          dsimp only
          rw [hall _ (mem_nbs_add x i), hall _ (mem_nbs_sub x i)]
        rcases hnb with ⟨u, hu, hune⟩
        rcases mem_nbs_iff.mp hu with rfl | ⟨i, rfl | rfl⟩
        · obtain ⟨k, dirs, hsub, hpf⟩ := ih u hune
          exact ⟨k, dirs, hsub.trans (List.sublist_append_left l [u]), hpf⟩
        · obtain ⟨k, dirs, hsub, hpf⟩ := ih (x + unitSite i) hune
          let dirs' : Fin (k + 1) → Fin d × Bool := Fin.cons (i, true) dirs
          refine ⟨k + 1, dirs', ?_, ?_⟩
          · simp only [walkFrom, dirs', Fin.cons_zero, Fin.cons_succ, stepDir, ↓reduceIte]
            exact List.Sublist.append hsub (List.Sublist.refl [x])
          · have hhead : (walkFrom x dirs').head (walkFrom_ne_nil x dirs') =
                (walkFrom (x + unitSite i) dirs).head (walkFrom_ne_nil _ _) := by
              simp [walkFrom, dirs', stepDir, List.head_append_of_ne_nil (walkFrom_ne_nil _ _)]
            rw [hhead]; exact hpf
        · obtain ⟨k, dirs, hsub, hpf⟩ := ih (x - unitSite i) hune
          let dirs' : Fin (k + 1) → Fin d × Bool := Fin.cons (i, false) dirs
          refine ⟨k + 1, dirs', ?_, ?_⟩
          · simp only [walkFrom, dirs', Fin.cons_zero, Fin.cons_succ, stepDir, Bool.false_eq_true, ↓reduceIte]
            exact List.Sublist.append hsub (List.Sublist.refl [x])
          · have hhead : (walkFrom x dirs').head (walkFrom_ne_nil x dirs') =
                (walkFrom (x - unitSite i) dirs).head (walkFrom_ne_nil _ _) := by
              simp [walkFrom, dirs', stepDir, List.head_append_of_ne_nil (walkFrom_ne_nil _ _)]
            rw [hhead]; exact hpf
    · have h1 : deposit (run l h) z x = run l h x := deposit_ne _ hxz
      rw [h1] at hne
      have h2 : run (l.filter p ++ if p z = true then [z] else []) h x = run (l.filter p) h x := by
        split_ifs
        · rw [run_append, run_cons, run_nil, deposit_ne _ hxz]
        · simp
      rw [h2] at hne
      obtain ⟨k, dirs, hsub, hpf⟩ := ih x hne
      exact ⟨k, dirs, hsub.trans (List.sublist_append_left l [z]), hpf⟩

private lemma causal_path_of_filter_ne {d : ℕ} (p : Site d → Bool) (l : List (Site d))
    (h : Heights d) (x : Site d) (L : ℕ)
    (hp : ∀ y, (∀ i, |y i - x i| < (L : ℤ)) → p y = true)
    (hne : run l h x ≠ run (l.filter p) h x) :
    ∃ dirs : Fin L → Fin d × Bool, (walkFrom x dirs).Sublist l := by
  obtain ⟨k, dirs, hsub, hpf⟩ := causal_path_raw p l h x hne
  have hLk : L ≤ k := by
    by_contra hlt
    have hlt' : k < L := Nat.lt_of_not_ge hlt
    have htrue : p ((walkFrom x dirs).head (walkFrom_ne_nil x dirs)) = true := by
      apply hp
      intro i
      have := walkFrom_head_dist x dirs i
      omega
    rw [htrue] at hpf
    contradiction
  exact ⟨fun j => dirs (Fin.castLE hLk j), (walkFrom_truncate_sublist x hLk dirs).trans hsub⟩

/-! ### Section 3: Poisson word calculus on arbitrary finite sets of sites -/

private lemma location_injective {d R : ℕ} : Function.Injective (location : Box d R → Site d) := by
  intro a b hab
  funext i
  have := congrFun hab i
  simp only [location] at this
  exact Fin.ext (by omega)

private def boxFinset (d R : ℕ) : Finset (Site d) :=
  Finset.univ.image (location : Box d R → Site d)

private lemma mem_boxFinset_iff {d R : ℕ} {x : Site d} :
    x ∈ boxFinset d R ↔ inBox R x := by
  simp only [boxFinset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b, rfl⟩; exact location_inBox b
  · intro hx
    refine ⟨fun i => ⟨(x i + R).toNat, by have := abs_le.mp (hx i); omega⟩, ?_⟩
    funext i; unfold location; have := abs_le.mp (hx i)
    simp only [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ x i + R)]; omega

private lemma boxFinset_card (d R : ℕ) : (boxFinset d R).card = Fintype.card (Box d R) := by
  rw [boxFinset, Finset.card_image_of_injective _ location_injective, Finset.card_univ]

private lemma boxFinset_mono {d R₁ R₂ : ℕ} (h : R₁ ≤ R₂) : boxFinset d R₁ ⊆ boxFinset d R₂ := by
  intro x hx
  rw [mem_boxFinset_iff] at hx ⊢
  intro i; have := hx i; omega

private noncomputable def setMean {d : ℕ} (t : ℝ) (U : Finset (Site d))
    (f : List (Site d) → ℝ) : ℝ :=
  Real.exp (-(U.card : ℝ) * t) *
    ∑' m : ℕ, t ^ m / (m.factorial : ℝ) *
      ∑ w : Fin m → U, f ((List.ofFn w).map Subtype.val)

private def WordSummable {d : ℕ} (t : ℝ) (U : Finset (Site d))
    (f : List (Site d) → ℝ) : Prop :=
  Summable fun m : ℕ => |t| ^ m / (m.factorial : ℝ) *
    ∑ w : Fin m → U, |f ((List.ofFn w).map Subtype.val)|

private lemma hasSum_exp_series (y : ℝ) :
    HasSum (fun m : ℕ => y ^ m / (m.factorial : ℝ)) (Real.exp y) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp y

private lemma wordSummable_of_bound {d : ℕ} {t : ℝ} (U : Finset (Site d))
    {f : List (Site d) → ℝ} {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hb : ∀ m, ∑ w : Fin m → U, |f ((List.ofFn w).map Subtype.val)| ≤
      C * ((U.card : ℝ) + A) ^ m) :
    WordSummable t U f := by
  have hs : Summable fun m : ℕ => C * ((|t| * ((U.card : ℝ) + A)) ^ m / (m.factorial : ℝ)) :=
    ((hasSum_exp_series _).mul_left C).summable
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hs
  have h1 := mul_le_mul_of_nonneg_left (hb m) (show 0 ≤ |t| ^ m / (m.factorial : ℝ) by positivity)
  refine h1.trans (le_of_eq ?_)
  rw [mul_pow]; ring

private lemma wordSummable_of_bdd {d : ℕ} {t : ℝ} (U : Finset (Site d))
    {f : List (Site d) → ℝ} {C : ℝ} (hC : 0 ≤ C) (hb : ∀ l, |f l| ≤ C) :
    WordSummable t U f := by
  refine wordSummable_of_bound U hC le_rfl fun m => ?_
  calc ∑ w : Fin m → U, |f ((List.ofFn w).map Subtype.val)|
      ≤ ∑ _w : Fin m → U, C := Finset.sum_le_sum fun w _ => hb _
    _ = C * ((U.card : ℝ) + 0) ^ m := by
      simp [Finset.sum_const, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_comm]

private lemma WordSummable.summable {d : ℕ} {t : ℝ} {U : Finset (Site d)}
    {f : List (Site d) → ℝ} (hf : WordSummable t U f) :
    Summable fun m : ℕ => t ^ m / (m.factorial : ℝ) *
      ∑ w : Fin m → U, f ((List.ofFn w).map Subtype.val) := by
  refine Summable.of_norm_bounded hf fun m => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m.factorial)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

private lemma wordSummable_indicator {d : ℕ} (t : ℝ) (U : Finset (Site d))
    (P : List (Site d) → Prop) [DecidablePred P] :
    WordSummable t U (fun l => if P l then (1 : ℝ) else 0) :=
  wordSummable_of_bdd (t := t) U zero_le_one fun l => by
    by_cases h : P l
    · rw [if_pos h]; norm_num
    · rw [if_neg h]; norm_num

private lemma setMean_boxFinset {d R : ℕ} (t : ℝ) (f : List (Site d) → ℝ) :
    setMean t (boxFinset d R) f =
      Real.exp (-(Fintype.card (Box d R) : ℝ) * t) *
        ∑' m : ℕ, t ^ m / (m.factorial : ℝ) *
          ∑ w : Fin m → Box d R, f ((List.ofFn w).map location) := by
  unfold setMean
  rw [boxFinset_card]
  congr 1; apply tsum_congr; intro m; congr 1
  let e : Box d R ≃ boxFinset d R :=
    Equiv.ofBijective (fun b => ⟨location b, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩)
      ⟨fun a b h => location_injective (congrArg Subtype.val h),
       fun ⟨x, hx⟩ => by
         rcases Finset.mem_image.mp hx with ⟨b, -, rfl⟩
         exact ⟨b, rfl⟩⟩
  refine (Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin m)) e) _ _ fun w => ?_).symm
  congr 1
  rw [List.map_ofFn, List.map_ofFn]
  rfl

private lemma setMean_const {d : ℕ} (t : ℝ) (U : Finset (Site d)) (c : ℝ) :
    setMean t U (fun _ => c) = c := by
  unfold setMean
  have h1 : (fun m : ℕ => t ^ m / (m.factorial : ℝ) * ∑ _w : Fin m → U, c) =
      fun m : ℕ => c * (((U.card : ℝ) * t) ^ m / (m.factorial : ℝ)) := by
    ext m
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow]
    rw [mul_pow]; ring
  rw [h1, tsum_mul_left, (hasSum_exp_series _).tsum_eq]
  rw [← mul_assoc, mul_comm (Real.exp _) c, mul_assoc, ← Real.exp_add]
  have : -(U.card : ℝ) * t + (U.card : ℝ) * t = 0 := by ring
  rw [this, Real.exp_zero, mul_one]

private lemma setMean_nonneg {d : ℕ} {t : ℝ} (ht : 0 ≤ t) (U : Finset (Site d))
    {f : List (Site d) → ℝ} (hf : ∀ l, 0 ≤ f l) :
    0 ≤ setMean t U f := by
  unfold setMean
  exact mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun m =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => hf _))

private lemma setMean_add {d : ℕ} {t : ℝ} {U : Finset (Site d)} {f g : List (Site d) → ℝ}
    (hf : WordSummable t U f) (hg : WordSummable t U g) :
    setMean t U (fun l => f l + g l) = setMean t U f + setMean t U g := by
  unfold setMean
  simp_rw [Finset.sum_add_distrib, mul_add]
  rw [hf.summable.tsum_add hg.summable, mul_add]

private lemma setMean_sub {d : ℕ} {t : ℝ} {U : Finset (Site d)} {f g : List (Site d) → ℝ}
    (hf : WordSummable t U f) (hg : WordSummable t U g) :
    setMean t U (fun l => f l - g l) = setMean t U f - setMean t U g := by
  unfold setMean
  simp_rw [Finset.sum_sub_distrib, mul_sub]
  rw [hf.summable.tsum_sub hg.summable, mul_sub]

private lemma setMean_mul_const {d : ℕ} (t : ℝ) (U : Finset (Site d)) (c : ℝ)
    (f : List (Site d) → ℝ) :
    setMean t U (fun l => c * f l) = c * setMean t U f := by
  unfold setMean
  simp_rw [← Finset.mul_sum, mul_left_comm (t ^ _ / _), tsum_mul_left]
  ring

private lemma setMean_le {d : ℕ} {t : ℝ} (ht : 0 ≤ t) {U : Finset (Site d)}
    {f g : List (Site d) → ℝ} (hf : WordSummable t U f) (hg : WordSummable t U g)
    (hle : ∀ l, (∀ z ∈ l, z ∈ U) → f l ≤ g l) :
    setMean t U f ≤ setMean t U g := by
  unfold setMean
  refine mul_le_mul_of_nonneg_left (hf.summable.tsum_le_tsum (fun m => ?_) hg.summable)
    (Real.exp_pos _).le
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hle _ fun z hz => ?_) (by positivity)
  rcases List.mem_map.mp hz with ⟨u, -, rfl⟩
  exact u.2

private lemma setMean_congr {d : ℕ} (t : ℝ) (U : Finset (Site d)) {f g : List (Site d) → ℝ}
    (heq : ∀ l, (∀ z ∈ l, z ∈ U) → f l = g l) :
    setMean t U f = setMean t U g := by
  unfold setMean
  congr 1; apply tsum_congr; intro m; congr 1
  refine Finset.sum_congr rfl fun w _ => heq _ fun z hz => ?_
  rcases List.mem_map.mp hz with ⟨u, -, rfl⟩
  exact u.2

private lemma setMean_image_inj {d : ℕ} (t : ℝ) (U : Finset (Site d))
    (φ : Site d → Site d) (hφ : Function.Injective φ) (f : List (Site d) → ℝ) :
    setMean t (U.image φ) f = setMean t U (fun l => f (l.map φ)) := by
  unfold setMean
  rw [Finset.card_image_of_injective U hφ]
  congr 1; apply tsum_congr; intro m; congr 1
  let e : U ≃ U.image φ :=
    Equiv.ofBijective (fun u => ⟨φ u.1, Finset.mem_image_of_mem φ u.2⟩)
      ⟨fun a b h => Subtype.ext (hφ (congrArg Subtype.val h)),
       fun ⟨y, hy⟩ => by
         rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
         exact ⟨⟨x, hx⟩, rfl⟩⟩
  refine (Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin m)) e) _ _ fun w => ?_).symm
  congr 1
  simp only [List.map_ofFn, List.map_map]
  rfl

/-! ### Exact Thinning / Filter identity on finite sets -/

private lemma sum_filter_words {d : ℕ} {U V : Finset (Site d)} (hUV : U ⊆ V) :
    ∀ (m : ℕ) (f : List (Site d) → ℝ),
      ∑ w : Fin m → V, f (((List.ofFn w).map Subtype.val).filter (fun z => decide (z ∈ U))) =
        ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * ((V \ U).card : ℝ) ^ (m - k) *
          ∑ u : Fin k → U, f ((List.ofFn u).map Subtype.val) := by
  intro m
  induction m with
  | zero =>
    intro f
    simp
  | succ m ih =>
    intro f
    have hsplit : ∑ w : Fin (m + 1) → V,
        f (((List.ofFn w).map Subtype.val).filter (fun z => decide (z ∈ U))) =
      ∑ v : V, ∑ w : Fin m → V,
        f ((if v.1 ∈ U then [v.1] else []) ++
          ((List.ofFn w).map Subtype.val).filter (fun z => decide (z ∈ U))) := by
      rw [← (Fin.consEquiv fun _ : Fin (m + 1) => V).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
        List.map_cons, List.filter_cons]
      by_cases hv : v.1 ∈ U <;> simp [hv]
    rw [hsplit]
    have hvsplit : ∀ g : V → ℝ, ∑ v : V, g v =
        (∑ u : U, g ⟨u.1, hUV u.2⟩) + (∑ v : (V \ U : Finset (Site d)), g ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩) := by
      intro g
      have hdisj : Disjoint U (V \ U) := disjoint_sdiff_self_right
      have hunion : U ∪ (V \ U) = V := Finset.union_sdiff_of_subset hUV
      let g' : Site d → ℝ := fun x => if hx : x ∈ V then g ⟨x, hx⟩ else 0
      have hV : ∑ v : V, g v = ∑ x ∈ V, g' x := by
        rw [Finset.univ_eq_attach, ← Finset.sum_attach V g']
        refine Finset.sum_congr rfl fun x _ => by simp [g', x.2]
      have hU : ∑ u : U, g ⟨u.1, hUV u.2⟩ = ∑ x ∈ U, g' x := by
        rw [Finset.univ_eq_attach, ← Finset.sum_attach U g']
        refine Finset.sum_congr rfl fun x _ => by simp [g', hUV x.2]
      have hVU : ∑ v : (V \ U : Finset (Site d)), g ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩ = ∑ x ∈ V \ U, g' x := by
        rw [Finset.univ_eq_attach, ← Finset.sum_attach (V \ U) g']
        refine Finset.sum_congr rfl fun x _ => by simp [g', (Finset.mem_sdiff.mp x.2).1]
      rw [hV, hU, hVU, ← Finset.sum_union hdisj, hunion]
    rw [hvsplit]
    have h1 : ∑ u : U, ∑ w : Fin m → V,
        f ((if u.1 ∈ U then [u.1] else []) ++
          ((List.ofFn w).map Subtype.val).filter (fun z => decide (z ∈ U))) =
      ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * ((V \ U).card : ℝ) ^ (m - k) *
        ∑ u' : Fin (k + 1) → U, f ((List.ofFn u').map Subtype.val) := by
      have hu1 : ∀ u : U, ∑ w : Fin m → V,
          f ((if u.1 ∈ U then [u.1] else []) ++
            ((List.ofFn w).map Subtype.val).filter (fun z => decide (z ∈ U))) =
        ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * ((V \ U).card : ℝ) ^ (m - k) *
          ∑ w' : Fin k → U, f (u.1 :: (List.ofFn w').map Subtype.val) := by
        intro u
        simp only [u.2, ↓reduceIte, List.singleton_append]
        exact ih (fun l => f (u.1 :: l))
      simp_rw [hu1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [← (Fin.consEquiv fun _ : Fin (k + 1) => U).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w' _ => ?_
      simp [Fin.consEquiv_apply, List.ofFn_succ]
    have h2 : ∑ v : (V \ U : Finset (Site d)), ∑ w : Fin m → V,
        f ((if v.1 ∈ U then [v.1] else []) ++
          ((List.ofFn w).map Subtype.val).filter (fun z => decide (z ∈ U))) =
      ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * ((V \ U).card : ℝ) ^ (m + 1 - k) *
        ∑ u : Fin k → U, f ((List.ofFn u).map Subtype.val) := by
      have hv1 : ∀ v : (V \ U : Finset (Site d)), ∑ w : Fin m → V,
          f ((if v.1 ∈ U then [v.1] else []) ++
            ((List.ofFn w).map Subtype.val).filter (fun z => decide (z ∈ U))) =
        ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * ((V \ U).card : ℝ) ^ (m - k) *
          ∑ u : Fin k → U, f ((List.ofFn u).map Subtype.val) := by
        intro v
        have hvn : v.1 ∉ U := (Finset.mem_sdiff.mp v.2).2
        simp only [hvn, ↓reduceIte, List.nil_append]
        exact ih f
      simp_rw [hv1, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hexp : m + 1 - k = (m - k) + 1 := by omega
      rw [hexp, pow_succ]; ring
    rw [h1, h2]
    set a : ℕ → ℝ := fun k => ∑ u : Fin k → U, f ((List.ofFn u).map Subtype.val)
    set q : ℝ := ((V \ U).card : ℝ)
    -- Combine using Pascal's identity
    rw [Finset.sum_range_succ' (fun k => (Nat.choose (m + 1) k : ℝ) * q ^ (m + 1 - k) * a k)]
    rw [Finset.sum_range_succ' (fun k => (Nat.choose m k : ℝ) * q ^ (m + 1 - k) * a k)]
    rw [Finset.sum_range_succ (fun k => (Nat.choose m k : ℝ) * q ^ (m - k) * a (k + 1))]
    have hlast : (Nat.choose m m : ℝ) * q ^ (m - m) * a (m + 1) =
        (Nat.choose (m + 1) (m + 1) : ℝ) * q ^ (m + 1 - (m + 1)) * a (m + 1) := by simp
    have hzero : (Nat.choose m 0 : ℝ) * q ^ (m + 1 - 0) * a 0 =
        (Nat.choose (m + 1) 0 : ℝ) * q ^ (m + 1 - 0) * a 0 := by simp
    have hmid : ∑ k ∈ Finset.range m, (Nat.choose m k : ℝ) * q ^ (m - k) * a (k + 1) +
        ∑ k ∈ Finset.range m, (Nat.choose m (k + 1) : ℝ) * q ^ (m + 1 - (k + 1)) * a (k + 1) =
        ∑ k ∈ Finset.range m, (Nat.choose (m + 1) (k + 1) : ℝ) * q ^ (m + 1 - (k + 1)) * a (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, show m + 1 - (k + 1) = m - k by omega]
      ring
    rw [Finset.sum_range_succ (fun k => (Nat.choose (m + 1) (k + 1) : ℝ) * q ^ (m + 1 - (k + 1)) * a (k + 1))]
    linarith

private lemma choose_div_factorial {m k : ℕ} (hkm : k ≤ m) :
    (Nat.choose m k : ℝ) / (m.factorial : ℝ) =
      1 / ((k.factorial : ℝ) * ((m - k).factorial : ℝ)) := by
  have hch : (Nat.choose m k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) = (m.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
  have hmne : (m.factorial : ℝ) ≠ 0 := by positivity
  have hkne : (k.factorial : ℝ) ≠ 0 := by positivity
  have hmkne : ((m - k).factorial : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff hmne (mul_ne_zero hkne hmkne)]
  linarith

private lemma setMean_filter {d : ℕ} {t : ℝ} (ht : 0 ≤ t) {U V : Finset (Site d)} (hUV : U ⊆ V)
    {f : List (Site d) → ℝ} (hf : WordSummable t U f) :
    setMean t V (fun l => f (l.filter (fun z => decide (z ∈ U)))) = setMean t U f := by
  unfold setMean
  set q : ℝ := ((V \ U).card : ℝ)
  set A : ℕ → ℝ := fun k => t ^ k / (k.factorial : ℝ) * ∑ u : Fin k → U, f ((List.ofFn u).map Subtype.val)
  set B : ℕ → ℝ := fun r => (q * t) ^ r / (r.factorial : ℝ)
  have hA : Summable (fun k => ‖A k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hf
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k.factorial), abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  have hB : Summable (fun r => ‖B r‖) := by
    have hs := (hasSum_exp_series (q * t)).summable
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_) hs
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hterm : ∀ m : ℕ, t ^ m / (m.factorial : ℝ) *
      ∑ w : Fin m → V, f (((List.ofFn w).map Subtype.val).filter (fun z => decide (z ∈ U))) =
      ∑ k ∈ Finset.range (m + 1), A k * B (m - k) := by
    intro m
    rw [sum_filter_words hUV m f, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [A, B]
    have htpow : t ^ m = t ^ k * t ^ (m - k) := by rw [← pow_add, Nat.add_sub_of_le hkm]
    have hcf := choose_div_factorial hkm
    rw [htpow, mul_pow]
    calc t ^ k * t ^ (m - k) / (m.factorial : ℝ) *
          ((Nat.choose m k : ℝ) * q ^ (m - k) * ∑ u : Fin k → U, f ((List.ofFn u).map Subtype.val))
        = (t ^ k * t ^ (m - k) * q ^ (m - k) * ∑ u : Fin k → U, f ((List.ofFn u).map Subtype.val)) *
          ((Nat.choose m k : ℝ) / (m.factorial : ℝ)) := by ring
      _ = (t ^ k * t ^ (m - k) * q ^ (m - k) * ∑ u : Fin k → U, f ((List.ofFn u).map Subtype.val)) *
          (1 / ((k.factorial : ℝ) * ((m - k).factorial : ℝ))) := by rw [hcf]
      _ = t ^ k / (k.factorial : ℝ) * (∑ u : Fin k → U, f ((List.ofFn u).map Subtype.val)) *
          (q ^ (m - k) * t ^ (m - k) / ((m - k).factorial : ℝ)) := by ring
  simp_rw [hterm]
  rw [← tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hA hB, (hasSum_exp_series (q * t)).tsum_eq]
  have hcard : (V.card : ℝ) = (U.card : ℝ) + q := by
    have : U.card + (V \ U).card = V.card := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hUV]
    show (V.card : ℝ) = (U.card : ℝ) + ((V \ U).card : ℝ)
    exact_mod_cast this.symm
  rw [hcard]
  have hexp : Real.exp (-((U.card : ℝ) + q) * t) * Real.exp (q * t) = Real.exp (-(U.card : ℝ) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-((U.card : ℝ) + q) * t) * ((∑' k, A k) * Real.exp (q * t))
      = (Real.exp (-((U.card : ℝ) + q) * t) * Real.exp (q * t)) * (∑' k, A k) := by ring
    _ = Real.exp (-(U.card : ℝ) * t) * (∑' k, A k) := by rw [hexp]

private lemma wordSummable_filter {d : ℕ} {t : ℝ} (ht : 0 ≤ t) {U V : Finset (Site d)} (hUV : U ⊆ V)
    {f : List (Site d) → ℝ} (hf : WordSummable t U f) :
    WordSummable t V (fun l => f (l.filter (fun z => decide (z ∈ U)))) := by
  unfold WordSummable
  simp_rw [abs_of_nonneg ht]
  set q : ℝ := ((V \ U).card : ℝ)
  set A : ℕ → ℝ := fun k => t ^ k / (k.factorial : ℝ) * ∑ u : Fin k → U, |f ((List.ofFn u).map Subtype.val)|
  set B : ℕ → ℝ := fun r => (q * t) ^ r / (r.factorial : ℝ)
  have hA : Summable (fun k => ‖A k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hf
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg ht]
  have hB : Summable (fun r => ‖B r‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_)
      (hasSum_exp_series (q * t)).summable
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hterm : ∀ m : ℕ, t ^ m / (m.factorial : ℝ) *
      ∑ w : Fin m → V, |f (((List.ofFn w).map Subtype.val).filter (fun z => decide (z ∈ U)))| =
      ∑ k ∈ Finset.range (m + 1), A k * B (m - k) := by
    intro m
    rw [sum_filter_words hUV m (fun l => |f l|), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [A, B]
    have htpow : t ^ m = t ^ k * t ^ (m - k) := by rw [← pow_add, Nat.add_sub_of_le hkm]
    have hcf := choose_div_factorial hkm
    rw [htpow, mul_pow]
    calc t ^ k * t ^ (m - k) / (m.factorial : ℝ) *
          ((Nat.choose m k : ℝ) * q ^ (m - k) * ∑ u : Fin k → U, |f ((List.ofFn u).map Subtype.val)|)
        = (t ^ k * t ^ (m - k) * q ^ (m - k) * ∑ u : Fin k → U, |f ((List.ofFn u).map Subtype.val)|) *
          ((Nat.choose m k : ℝ) / (m.factorial : ℝ)) := by ring
      _ = (t ^ k * t ^ (m - k) * q ^ (m - k) * ∑ u : Fin k → U, |f ((List.ofFn u).map Subtype.val)|) *
          (1 / ((k.factorial : ℝ) * ((m - k).factorial : ℝ))) := by rw [hcf]
      _ = t ^ k / (k.factorial : ℝ) * (∑ u : Fin k → U, |f ((List.ofFn u).map Subtype.val)|) *
          (q ^ (m - k) * t ^ (m - k) / ((m - k).factorial : ℝ)) := by ring
  simp_rw [hterm]
  exact (hasSum_sum_range_mul_of_summable_norm hA hB).summable

/-! ### Exact Chapman-Kolmogorov (time additivity) -/

private lemma sum_append_words {d : ℕ} (U : Finset (Site d)) (j k : ℕ)
    (f : List (Site d) → ℝ) :
    ∑ w : Fin (j + k) → U, f ((List.ofFn w).map Subtype.val) =
      ∑ w₁ : Fin j → U, ∑ w₂ : Fin k → U,
        f (((List.ofFn w₁).map Subtype.val) ++ ((List.ofFn w₂).map Subtype.val)) := by
  let e : (Fin j → U) × (Fin k → U) ≃ (Fin (j + k) → U) :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun w => (fun i => w (Fin.castAdd k i), fun i => w (Fin.natAdd j i))
      left_inv := fun ⟨w₁, w₂⟩ => by ext i <;> simp [Fin.append_left, Fin.append_right]
      right_inv := fun w => by
        ext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simp [Fin.append_left]
        · simp [Fin.append_right] }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
  congr 1
  rw [← List.map_append]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_ofFn] at h1
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    dsimp only [e]
    split_ifs with hi
    · exact Fin.append_left w₁ w₂ ⟨i, hi⟩
    · have hlt : i - j < k := by omega
      have harg : (⟨i, h1⟩ : Fin (j + k)) = Fin.natAdd j ⟨i - j, hlt⟩ := by
        ext; simp; omega
      change Fin.append w₁ w₂ ⟨i, h1⟩ = w₂ ⟨i - j, hlt⟩
      rw [harg, Fin.append_right]

private lemma sum_append_words_le {d : ℕ} (U : Finset (Site d)) {m j : ℕ} (hjm : j ≤ m)
    (f : List (Site d) → ℝ) :
    ∑ w : Fin m → U, f ((List.ofFn w).map Subtype.val) =
      ∑ w₁ : Fin j → U, ∑ w₂ : Fin (m - j) → U,
        f (((List.ofFn w₁).map Subtype.val) ++ ((List.ofFn w₂).map Subtype.val)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjm
  rw [Nat.add_sub_cancel_left]
  exact sum_append_words U j k f

private lemma binom_div_factorial (s t : ℝ) (m : ℕ) :
    (s + t) ^ m / (m.factorial : ℝ) =
      ∑ j ∈ Finset.range (m + 1), (s ^ j / (j.factorial : ℝ)) * (t ^ (m - j) / ((m - j).factorial : ℝ)) := by
  rw [add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hcf := choose_div_factorial hjm
  calc s ^ j * t ^ (m - j) * (Nat.choose m j : ℝ) / (m.factorial : ℝ)
      = s ^ j * t ^ (m - j) * ((Nat.choose m j : ℝ) / (m.factorial : ℝ)) := by ring
    _ = s ^ j * t ^ (m - j) * (1 / ((j.factorial : ℝ) * ((m - j).factorial : ℝ))) := by rw [hcf]
    _ = s ^ j / (j.factorial : ℝ) * (t ^ (m - j) / ((m - j).factorial : ℝ)) := by ring

private lemma setMean_add_time {d : ℕ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (U : Finset (Site d)) {f : List (Site d) → ℝ} (hf : WordSummable (s + t) U f) :
    setMean (s + t) U f = setMean s U (fun l₁ => setMean t U (fun l₂ => f (l₁ ++ l₂))) := by
  have hst : 0 ≤ s + t := add_nonneg hs ht
  -- Summability of the double series over (j, k)
  let G : ℕ × ℕ → ℝ := fun p =>
    (s ^ p.1 / (p.1.factorial : ℝ)) * (t ^ p.2 / (p.2.factorial : ℝ)) *
      ∑ w₁ : Fin p.1 → U, ∑ w₂ : Fin p.2 → U,
        f (((List.ofFn w₁).map Subtype.val) ++ ((List.ofFn w₂).map Subtype.val))
  let Gabs : ℕ × ℕ → ℝ := fun p =>
    (s ^ p.1 / (p.1.factorial : ℝ)) * (t ^ p.2 / (p.2.factorial : ℝ)) *
      ∑ w₁ : Fin p.1 → U, ∑ w₂ : Fin p.2 → U,
        |f (((List.ofFn w₁).map Subtype.val) ++ ((List.ofFn w₂).map Subtype.val))|
  have hanti : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), Gabs (j, m - j) =
      (s + t) ^ m / (m.factorial : ℝ) * ∑ w : Fin m → U, |f ((List.ofFn w).map Subtype.val)| := by
    intro m
    rw [binom_div_factorial s t m, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Gabs, sum_append_words_le U hjm (fun l => |f l|)]
  have hGabs_sum : Summable Gabs := by
    have hdiag : Summable fun m : ℕ => ∑ j ∈ Finset.range (m + 1), Gabs (j, m - j) := by
      simp_rw [hanti]
      simpa [WordSummable, abs_of_nonneg hst] using hf
    refine summable_of_sum_le (fun _ => by positivity)
      (c := ∑' m, ∑ j ∈ Finset.range (m + 1), Gabs (j, m - j)) ?_
    intro F
    set M := F.sup (fun p => p.1 + p.2)
    let S : Finset (ℕ × ℕ) := (Finset.range (M + 1)).biUnion fun m =>
      (Finset.range (m + 1)).image fun j => (j, m - j)
    have hsub : F ⊆ S := by
      intro p hp
      refine Finset.mem_biUnion.mpr ⟨p.1 + p.2, Finset.mem_range.mpr ?_,
        Finset.mem_image.mpr ⟨p.1, Finset.mem_range.mpr (by omega), by simp⟩⟩
      exact Nat.lt_succ_of_le (Finset.le_sup (f := fun p : ℕ × ℕ => p.1 + p.2) hp)
    calc ∑ p ∈ F, Gabs p
        ≤ ∑ p ∈ S, Gabs p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∑ m ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (m + 1), Gabs (j, m - j) := by
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_image]
            intro a _ b _ hab
            exact (Prod.mk.inj hab).1
          · intro a _ b _ hab
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro p hpa hpb
            rcases Finset.mem_image.mp hpa with ⟨ja, hja, rfl⟩
            rcases Finset.mem_image.mp hpb with ⟨jb, hjb, heq⟩
            have hja' : ja ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hja)
            have hjb' : jb ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjb)
            have h1 := (Prod.mk.inj heq).1
            have h2 := (Prod.mk.inj heq).2
            omega
      _ ≤ ∑' m, ∑ j ∈ Finset.range (m + 1), Gabs (j, m - j) :=
          hdiag.sum_le_tsum _ fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hG_sum : Summable G := by
    refine Summable.of_norm_bounded hGabs_sum fun p => ?_
    simp only [G, Gabs, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
      abs_of_nonneg hs, abs_of_nonneg ht, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p.1.factorial),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p.2.factorial)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w₁ _ => Finset.abs_sum_le_sum_abs _ _)
  have hantiG : ∀ m : ℕ, (s + t) ^ m / (m.factorial : ℝ) *
      ∑ w : Fin m → U, f ((List.ofFn w).map Subtype.val) =
      ∑ j ∈ Finset.range (m + 1), G (j, m - j) := by
    intro m
    rw [binom_div_factorial s t m, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [G]
    rw [sum_append_words_le U hjm f]
  have hsum_eq1 : (∑' m : ℕ, ∑ j ∈ Finset.range (m + 1), G (j, m - j)) = ∑' p : ℕ × ℕ, G p := by
    have hfib := hG_sum.hasSum.tsum_fiberwise (fun p : ℕ × ℕ => p.1 + p.2)
    rw [← hfib.tsum_eq]
    refine tsum_congr fun m => ?_
    let e : Fin (m + 1) ≃ {p : ℕ × ℕ // p ∈ (fun p : ℕ × ℕ => p.1 + p.2) ⁻¹' {m}} :=
      { toFun := fun j => ⟨(j.1, m - j.1), by show j.1 + (m - j.1) = m; omega⟩
        invFun := fun p => ⟨p.1.1, by have hp : p.1.1 + p.1.2 = m := p.2; omega⟩
        left_inv := fun j => by ext; rfl
        right_inv := fun p => by
          have hp : p.1.1 + p.1.2 = m := p.2
          ext <;> dsimp <;> omega }
    have he : (∑' b : {p : ℕ × ℕ // p ∈ (fun p : ℕ × ℕ => p.1 + p.2) ⁻¹' {m}}, G b.1) =
        ∑ j : Fin (m + 1), G (j.1, m - j.1) := by
      rw [← e.tsum_eq, tsum_fintype]
      rfl
    rw [he, Fin.sum_univ_eq_sum_range (fun j => G (j, m - j))]
  have hsum_eq2 : (∑' p : ℕ × ℕ, G p) = ∑' j : ℕ, ∑' k : ℕ, G (j, k) :=
    hG_sum.tsum_prod
  simp only [setMean]
  simp_rw [hantiG]
  rw [hsum_eq1, hsum_eq2]
  have hexp : Real.exp (-(U.card : ℝ) * (s + t)) =
      Real.exp (-(U.card : ℝ) * s) * Real.exp (-(U.card : ℝ) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, mul_assoc]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun j => ?_
  by_cases hsj : s ^ j / (j.factorial : ℝ) = 0
  · simp only [G, hsj, zero_mul, tsum_zero, mul_zero]
  · have hpos : 0 < s ^ j / (j.factorial : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm hsj)
    have hinner : ∀ w₁ : Fin j → U, Summable fun k : ℕ =>
        t ^ k / (k.factorial : ℝ) *
          ∑ w₂ : Fin k → U, f (((List.ofFn w₁).map Subtype.val) ++ ((List.ofFn w₂).map Subtype.val)) := by
      intro w₁
      have hj : Summable fun k : ℕ => Gabs (j, k) :=
        hGabs_sum.comp_injective (fun (a b : ℕ) (h : (j, a) = (j, b)) => (Prod.mk.inj h).2)
      have hj' : Summable fun k => (s ^ j / (j.factorial : ℝ))⁻¹ * Gabs (j, k) := hj.mul_left _
      refine Summable.of_norm_bounded hj' fun k => ?_
      simp only [Gabs, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, Real.norm_eq_abs,
        abs_mul, abs_div, abs_pow, abs_of_nonneg ht, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k.factorial)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.single_le_sum
        (f := fun w : Fin j → U => ∑ w₂ : Fin k → U,
          |f (((List.ofFn w).map Subtype.val) ++ ((List.ofFn w₂).map Subtype.val))|)
        (fun w _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ w₁))
    simp only [G]
    have hmul : (fun k : ℕ => (s ^ j / (j.factorial : ℝ)) * (t ^ k / (k.factorial : ℝ)) *
        ∑ w₁ : Fin j → U, ∑ w₂ : Fin k → U, f (((List.ofFn w₁).map Subtype.val) ++ ((List.ofFn w₂).map Subtype.val))) =
        fun k => (s ^ j / (j.factorial : ℝ)) * ∑ w₁ : Fin j → U, (t ^ k / (k.factorial : ℝ) *
          ∑ w₂ : Fin k → U, f (((List.ofFn w₁).map Subtype.val) ++ ((List.ofFn w₂).map Subtype.val))) := by
      ext k
      rw [mul_assoc, Finset.mul_sum]
    rw [hmul, tsum_mul_left, Summable.tsum_finsetSum fun w₁ _ => hinner w₁]
    have hpull : (∑ w₁ : Fin j → U, Real.exp (-(U.card : ℝ) * t) *
        ∑' k : ℕ, t ^ k / (k.factorial : ℝ) * ∑ w₂ : Fin k → U,
          f (((List.ofFn w₁).map Subtype.val) ++ ((List.ofFn w₂).map Subtype.val))) =
        Real.exp (-(U.card : ℝ) * t) * ∑ w₁ : Fin j → U, ∑' k : ℕ, t ^ k / (k.factorial : ℝ) *
          ∑ w₂ : Fin k → U, f (((List.ofFn w₁).map Subtype.val) ++ ((List.ofFn w₂).map Subtype.val)) :=
      (Finset.mul_sum _ _ _).symm
    rw [hpull]; ring

/-! ### Causal path Poisson bound -/

private lemma card_sublist_words_le {d : ℕ} (U : Finset (Site d)) :
    ∀ (m : ℕ) (q : List (Site d)),
      ((Finset.univ.filter fun w : Fin m → U => q.Sublist ((List.ofFn w).map Subtype.val)).card : ℝ) ≤
        (Nat.choose m q.length : ℝ) * (U.card : ℝ) ^ (m - q.length) := by
  intro m
  induction m with
  | zero =>
    intro q
    cases q with
    | nil => simp
    | cons a q' =>
      have hempty : (Finset.univ.filter fun w : Fin 0 → U =>
          (a :: q').Sublist ((List.ofFn w).map Subtype.val)) = ∅ := by
        ext w; simp
      rw [hempty]; simp
  | succ m ih =>
    intro q
    cases q with
    | nil =>
      simp only [List.length_nil, Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_mul]
      calc ((Finset.univ.filter fun w : Fin (m + 1) → U =>
              [].Sublist ((List.ofFn w).map Subtype.val)).card : ℝ)
          ≤ (Finset.univ : Finset (Fin (m + 1) → U)).card := by
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        _ = (U.card : ℝ) ^ (m + 1) := by
            simp [Fintype.card_fun, Fintype.card_fin]
    | cons a q' =>
      -- Rewrite card as sum of indicators and split via Fin.consEquiv
      have hcard : ((Finset.univ.filter fun w : Fin (m + 1) → U =>
          (a :: q').Sublist ((List.ofFn w).map Subtype.val)).card : ℝ) =
        ∑ w : Fin (m + 1) → U, if (a :: q').Sublist ((List.ofFn w).map Subtype.val) then (1 : ℝ) else 0 := by
        simp [Finset.sum_boole]
      rw [hcard, ← (Fin.consEquiv fun _ : Fin (m + 1) => U).sum_comp, Fintype.sum_prod_type]
      have hbound : ∀ (v : U) (w : Fin m → U),
          (if (a :: q').Sublist (v.1 :: (List.ofFn w).map Subtype.val) then (1 : ℝ) else 0) ≤
          (if v.1 = a then (if q'.Sublist ((List.ofFn w).map Subtype.val) then (1 : ℝ) else 0) else 0) +
          (if (a :: q').Sublist ((List.ofFn w).map Subtype.val) then (1 : ℝ) else 0) := by
        intro v w
        by_cases hsub : (a :: q').Sublist (v.1 :: (List.ofFn w).map Subtype.val)
        · simp only [hsub, ↓reduceIte]
          cases hsub with
          | cons _ h2 =>
            simp only [h2, ↓reduceIte]
            have h0 : (0 : ℝ) ≤ if v.1 = a then (if q'.Sublist ((List.ofFn w).map Subtype.val) then 1 else 0) else 0 := by
              split_ifs <;> norm_num
            linarith
          | cons_cons _ h1 =>
            simp only [↓reduceIte, h1]
            have h0 : (0 : ℝ) ≤ if (v.1 :: q').Sublist ((List.ofFn w).map Subtype.val) then 1 else 0 := by
              split_ifs <;> norm_num
            linarith
        · simp only [hsub, ↓reduceIte]
          split_ifs <;> norm_num
      have hstep : ∑ v : U, ∑ w : Fin m → U,
          (if (a :: q').Sublist (((List.ofFn (Fin.consEquiv (fun _ => U) (v, w))).map Subtype.val)) then (1 : ℝ) else 0) ≤
        (∑ v : U, if v.1 = a then ∑ w : Fin m → U, (if q'.Sublist ((List.ofFn w).map Subtype.val) then (1 : ℝ) else 0) else 0) +
        (∑ _v : U, ∑ w : Fin m → U, (if (a :: q').Sublist ((List.ofFn w).map Subtype.val) then (1 : ℝ) else 0)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun v _ => ?_
        have hif : (if v.1 = a then ∑ w : Fin m → U, (if q'.Sublist ((List.ofFn w).map Subtype.val) then (1 : ℝ) else 0) else 0) =
            ∑ w : Fin m → U, (if v.1 = a then (if q'.Sublist ((List.ofFn w).map Subtype.val) then (1 : ℝ) else 0) else 0) := by
          split_ifs <;> simp
        rw [hif, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun w _ => ?_
        have hlist : (List.ofFn (Fin.consEquiv (fun _ : Fin (m + 1) => U) (v, w))).map Subtype.val =
            v.1 :: (List.ofFn w).map Subtype.val := by
          simp [Fin.consEquiv_apply, List.ofFn_succ]
        rw [hlist]
        exact hbound v w
      refine hstep.trans ?_
      have h1 : (∑ v : U, if v.1 = a then ∑ w : Fin m → U, (if q'.Sublist ((List.ofFn w).map Subtype.val) then (1 : ℝ) else 0) else 0) ≤
          (Nat.choose m q'.length : ℝ) * (U.card : ℝ) ^ (m - q'.length) := by
        have hle1 : (∑ v : U, if v.1 = a then (1 : ℝ) else 0) ≤ 1 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hc : (Finset.univ.filter fun v : U => v.1 = a).card ≤ 1 :=
            Finset.card_le_one.mpr fun x hx y hy =>
              Subtype.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
          exact_mod_cast hc
        have hfact : (∑ v : U, if v.1 = a then ∑ w : Fin m → U, (if q'.Sublist ((List.ofFn w).map Subtype.val) then (1 : ℝ) else 0) else 0) =
            (∑ v : U, if v.1 = a then (1 : ℝ) else 0) *
              (∑ w : Fin m → U, (if q'.Sublist ((List.ofFn w).map Subtype.val) then (1 : ℝ) else 0)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
        have hq'eq : (∑ w : Fin m → U, (if q'.Sublist ((List.ofFn w).map Subtype.val) then (1 : ℝ) else 0)) =
            ((Finset.univ.filter fun w : Fin m → U => q'.Sublist ((List.ofFn w).map Subtype.val)).card : ℝ) := by
          simp [Finset.sum_boole]
        rw [hfact, hq'eq]
        calc (∑ v : U, if v.1 = a then (1 : ℝ) else 0) *
              ((Finset.univ.filter fun w : Fin m → U => q'.Sublist ((List.ofFn w).map Subtype.val)).card : ℝ)
            ≤ 1 * ((Finset.univ.filter fun w : Fin m → U => q'.Sublist ((List.ofFn w).map Subtype.val)).card : ℝ) :=
              mul_le_mul_of_nonneg_right hle1 (Nat.cast_nonneg _)
          _ = _ := one_mul _
          _ ≤ _ := ih q'
      have h2 : (∑ _v : U, ∑ w : Fin m → U, (if (a :: q').Sublist ((List.ofFn w).map Subtype.val) then (1 : ℝ) else 0)) ≤
          (Nat.choose m (q'.length + 1) : ℝ) * (U.card : ℝ) ^ (m - q'.length) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        have hih := ih (a :: q')
        simp only [List.length_cons, Finset.sum_boole] at hih ⊢
        by_cases hqm : q'.length + 1 ≤ m
        · calc (U.card : ℝ) * ((Finset.univ.filter fun w : Fin m → U => (a :: q').Sublist ((List.ofFn w).map Subtype.val)).card : ℝ)
              ≤ (U.card : ℝ) * ((Nat.choose m (q'.length + 1) : ℝ) * (U.card : ℝ) ^ (m - (q'.length + 1))) :=
                mul_le_mul_of_nonneg_left hih (Nat.cast_nonneg _)
            _ = (Nat.choose m (q'.length + 1) : ℝ) * (U.card : ℝ) ^ (m - q'.length) := by
                have hexp : m - q'.length = (m - (q'.length + 1)) + 1 := by omega
                rw [hexp, pow_succ]; ring
        · have hch0 : Nat.choose m (q'.length + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          rw [hch0, Nat.cast_zero, zero_mul] at hih ⊢
          have hzero : ((Finset.univ.filter fun w : Fin m → U => (a :: q').Sublist ((List.ofFn w).map Subtype.val)).card : ℝ) = 0 :=
            le_antisymm hih (Nat.cast_nonneg _)
          rw [hzero, mul_zero]
      have hcomb := add_le_add h1 h2
      refine hcomb.trans (le_of_eq ?_)
      simp only [List.length_cons, Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ]
      ring

private lemma setMean_sublist_le {d : ℕ} {t : ℝ} (ht : 0 ≤ t) (U : Finset (Site d))
    (q : List (Site d)) :
    setMean t U (fun l => if q.Sublist l then 1 else 0) ≤ t ^ q.length / (q.length.factorial : ℝ) := by
  unfold setMean
  set n := q.length
  set N : ℝ := (U.card : ℝ)
  have hf_sum : Summable fun m : ℕ => t ^ m / (m.factorial : ℝ) *
      ∑ w : Fin m → U, (if q.Sublist ((List.ofFn w).map Subtype.val) then (1 : ℝ) else 0) :=
    (wordSummable_indicator t U (fun l => q.Sublist l)).summable
  let G : ℕ → ℝ := fun m => t ^ m / (m.factorial : ℝ) * ((Nat.choose m n : ℝ) * N ^ (m - n))
  have hG_hasSum : HasSum G (t ^ n / (n.factorial : ℝ) * Real.exp (N * t)) := by
    have h1 : HasSum (fun r : ℕ => (t ^ n / (n.factorial : ℝ)) * ((N * t) ^ r / (r.factorial : ℝ)))
        (t ^ n / (n.factorial : ℝ) * Real.exp (N * t)) :=
      (hasSum_exp_series (N * t)).mul_left _
    have hzero : ∑ i ∈ Finset.range n, G i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp [G, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
    rw [← hasSum_nat_add_iff' n, hzero, sub_zero]
    refine h1.congr_fun fun r => ?_
    simp only [G]
    have hcf := choose_div_factorial (Nat.le_add_left n r)
    rw [Nat.add_sub_cancel] at hcf ⊢
    rw [pow_add, mul_pow]
    symm
    calc t ^ n / (n.factorial : ℝ) * (N ^ r * t ^ r / (r.factorial : ℝ))
        = (t ^ r * t ^ n * N ^ r) * (1 / ((n.factorial : ℝ) * (r.factorial : ℝ))) := by ring
      _ = (t ^ r * t ^ n * N ^ r) * ((Nat.choose (r + n) n : ℝ) / ((r + n).factorial : ℝ)) := by rw [← hcf]
      _ = t ^ r * t ^ n / ((r + n).factorial : ℝ) * ((Nat.choose (r + n) n : ℝ) * N ^ r) := by ring
  have hle : ∀ m, t ^ m / (m.factorial : ℝ) *
      ∑ w : Fin m → U, (if q.Sublist ((List.ofFn w).map Subtype.val) then (1 : ℝ) else 0) ≤ G m := by
    intro m
    simp only [G, Finset.sum_boole]
    exact mul_le_mul_of_nonneg_left (card_sublist_words_le U m q) (by positivity)
  have htsum := hf_sum.tsum_le_tsum hle hG_hasSum.summable
  rw [hG_hasSum.tsum_eq] at htsum
  calc Real.exp (-N * t) * _
      ≤ Real.exp (-N * t) * (t ^ n / (n.factorial : ℝ) * Real.exp (N * t)) :=
        mul_le_mul_of_nonneg_left htsum (Real.exp_pos _).le
    _ = t ^ n / (n.factorial : ℝ) * (Real.exp (-N * t) * Real.exp (N * t)) := by ring
    _ = t ^ n / (n.factorial : ℝ) := by
        rw [← Real.exp_add, show -N * t + N * t = 0 by ring, Real.exp_zero, mul_one]

private lemma setMean_causal_bound {d : ℕ} {t : ℝ} (ht : 0 ≤ t) (U : Finset (Site d))
    (p : Site d → Bool) (h : Heights d) (x : Site d) (L : ℕ)
    (hp : ∀ y, (∀ i, |y i - x i| < (L : ℤ)) → p y = true) :
    setMean t U (fun l => if run l h x ≠ run (l.filter p) h x then 1 else 0) ≤
      (2 * d : ℝ) ^ L * (t ^ (L + 1) / ((L + 1).factorial : ℝ)) := by
  have hpoint : ∀ l : List (Site d),
      (if run l h x ≠ run (l.filter p) h x then (1 : ℝ) else 0) ≤
      ∑ dirs : Fin L → Fin d × Bool, if (walkFrom x dirs).Sublist l then (1 : ℝ) else 0 := by
    intro l
    by_cases hne : run l h x ≠ run (l.filter p) h x
    · rw [if_pos hne]
      obtain ⟨dirs, hsub⟩ := causal_path_of_filter_ne p l h x L hp hne
      calc (1 : ℝ) = if (walkFrom x dirs).Sublist l then 1 else 0 := (if_pos hsub).symm
        _ ≤ _ := Finset.single_le_sum
          (f := fun d' : Fin L → Fin d × Bool => if (walkFrom x d').Sublist l then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ dirs)
    · rw [if_neg hne]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hsum_bdd : WordSummable t U (fun l => ∑ dirs : Fin L → Fin d × Bool,
      if (walkFrom x dirs).Sublist l then (1 : ℝ) else 0) :=
    wordSummable_of_bdd (t := t) U (C := (Fintype.card (Fin L → Fin d × Bool) : ℝ)) (Nat.cast_nonneg _) fun l => by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)]
      calc ∑ dirs : Fin L → Fin d × Bool, (if (walkFrom x dirs).Sublist l then (1 : ℝ) else 0)
          ≤ ∑ _dirs : Fin L → Fin d × Bool, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = (Fintype.card (Fin L → Fin d × Bool) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have h1 := setMean_le ht (wordSummable_indicator t U (fun l => run l h x ≠ run (l.filter p) h x))
    hsum_bdd (fun l _ => hpoint l)
  have hswap : setMean t U (fun l => ∑ dirs : Fin L → Fin d × Bool,
      if (walkFrom x dirs).Sublist l then (1 : ℝ) else 0) =
      ∑ dirs : Fin L → Fin d × Bool, setMean t U (fun l => if (walkFrom x dirs).Sublist l then 1 else 0) := by
    unfold setMean
    rw [← Finset.mul_sum]
    congr 1
    have hws : ∀ dirs : Fin L → Fin d × Bool, Summable fun m : ℕ =>
        t ^ m / (m.factorial : ℝ) * ∑ w : Fin m → U,
          (if (walkFrom x dirs).Sublist ((List.ofFn w).map Subtype.val) then (1 : ℝ) else 0) :=
      fun dirs => (wordSummable_indicator t U (fun l => (walkFrom x dirs).Sublist l)).summable
    rw [← Summable.tsum_finsetSum fun dirs _ => hws dirs]
    refine tsum_congr fun m => ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
  refine h1.trans ?_
  rw [hswap]
  calc ∑ dirs : Fin L → Fin d × Bool, setMean t U (fun l => if (walkFrom x dirs).Sublist l then 1 else 0)
      ≤ ∑ _dirs : Fin L → Fin d × Bool, (t ^ (L + 1) / ((L + 1).factorial : ℝ)) := by
        refine Finset.sum_le_sum fun dirs _ => ?_
        have := setMean_sublist_le ht U (walkFrom x dirs)
        rwa [walkFrom_length] at this
    _ = (2 * d : ℝ) ^ L * (t ^ (L + 1) / ((L + 1).factorial : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul,
          Nat.cast_ofNat]
        ring

/-! ### Section 4: Exponential moment bounds, Richardson speed, and Cesaro calculus -/

private def slope {d : ℕ} (i0 : Fin d) (M : ℕ) : Heights d :=
  fun x => (M : ℤ) * x i0

private noncomputable def expRate (d M : ℕ) : ℝ :=
  Real.exp 1 + 2 * (d : ℝ) * Real.exp (M : ℝ)

private lemma exp_deposit_le {d : ℕ} (h : Heights d) (x : Site d) :
    Real.exp ((deposit h x x : ℤ) : ℝ) ≤ Real.exp 1 * Real.exp (h x : ℝ) +
      ∑ i : Fin d, (Real.exp (h (x + unitSite i) : ℝ) + Real.exp (h (x - unitSite i) : ℝ)) := by
  have hpos : ∀ i : Fin d, 0 ≤ Real.exp (h (x + unitSite i) : ℝ) + Real.exp (h (x - unitSite i) : ℝ) :=
    fun i => by positivity
  have hmem : deposit h x x ∈ insert (h x + 1) ((Finset.univ : Finset (Fin d)).image
      (fun i => max (h (x + unitSite i)) (h (x - unitSite i)))) := by
    rw [deposit_self_eq]; exact Finset.max'_mem _ _
  rcases Finset.mem_insert.mp hmem with h1 | h1
  · rw [h1]; push_cast; rw [Real.exp_add, mul_comm]
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hpos i
    linarith
  · rcases Finset.mem_image.mp h1 with ⟨i, -, hi⟩
    have hs := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hpos j) (Finset.mem_univ i)
    have h0 : 0 ≤ Real.exp 1 * Real.exp (h x : ℝ) := by positivity
    have hm : Real.exp ((deposit h x x : ℤ) : ℝ) ≤
        Real.exp (h (x + unitSite i) : ℝ) + Real.exp (h (x - unitSite i) : ℝ) := by
      rw [← hi]
      rcases max_choice (h (x + unitSite i)) (h (x - unitSite i)) with hc | hc <;> rw [hc]
      · linarith [Real.exp_pos (h (x - unitSite i) : ℝ)]
      · linarith [Real.exp_pos (h (x + unitSite i) : ℝ)]
    linarith

private lemma exp_words_set {d : ℕ} (i0 : Fin d) (M : ℕ) (U : Finset (Site d)) (m : ℕ) :
    ∀ x : Site d,
      ∑ w : Fin m → U, Real.exp ((run ((List.ofFn w).map Subtype.val) (slope i0 M) x : ℤ) : ℝ) ≤
        ((U.card : ℝ) + expRate d M) ^ m * Real.exp ((M : ℝ) * (x i0 : ℝ)) := by
  induction m with
  | zero => intro x; simp [slope, run_nil]
  | succ m ih =>
    intro x
    set A : ℝ := expRate d M with hA
    have hA0 : 0 ≤ A := by rw [hA]; unfold expRate; positivity
    set u : (Fin m → U) → Site d → ℝ := fun w y =>
      Real.exp ((run ((List.ofFn w).map Subtype.val) (slope i0 M) y : ℤ) : ℝ)
    have hnb : ∀ (y : Site d), |y i0 - x i0| ≤ 1 → ∑ w, u w y ≤
        ((U.card : ℝ) + A) ^ m * (Real.exp M * Real.exp (M * (x i0 : ℝ))) := by
      intro y hy
      refine (ih y).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : ((y i0 : ℤ) : ℝ) ≤ x i0 + 1 := by
        have := (abs_le.mp hy).2
        exact_mod_cast (by omega : y i0 ≤ x i0 + 1)
      have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      nlinarith
    have hunit : ∀ i : Fin d, |(unitSite i : Site d) i0| ≤ 1 := by
      intro i; unfold unitSite; split_ifs <;> simp
    have hstep : ∀ w : Fin m → U, ∑ b : U,
        Real.exp ((deposit (run ((List.ofFn w).map Subtype.val) (slope i0 M)) b.1 x : ℤ) : ℝ) ≤
        (U.card : ℝ) * u w x + (Real.exp 1 * u w x +
          ∑ i : Fin d, (u w (x + unitSite i) + u w (x - unitSite i))) := by
      intro w
      set z := run ((List.ofFn w).map Subtype.val) (slope i0 M)
      set E : ℝ := Real.exp 1 * u w x + ∑ i : Fin d, (u w (x + unitSite i) + u w (x - unitSite i))
      have hE : 0 ≤ E := by positivity
      have hb : ∀ b : U, Real.exp ((deposit z b.1 x : ℤ) : ℝ) ≤
          u w x + if b.1 = x then E else 0 := by
        intro b
        split_ifs with hbx
        · rw [hbx]
          have := exp_deposit_le z x
          have h0 : 0 ≤ u w x := by positivity
          linarith
        · rw [deposit_ne z (Ne.symm hbx), add_zero]
      refine (Finset.sum_le_sum fun b _ => hb b).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      refine add_le_add le_rfl ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc : (Finset.univ.filter fun b : U => b.1 = x).card ≤ 1 :=
        Finset.card_le_one.mpr fun a ha b hb =>
          Subtype.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
      have hc' : ((Finset.univ.filter fun b : U => b.1 = x).card : ℝ) ≤ 1 := by exact_mod_cast hc
      calc _ ≤ 1 * E := mul_le_mul_of_nonneg_right hc' hE
        _ = E := one_mul E
    have hsplit : ∑ w : Fin (m + 1) → U,
        Real.exp ((run ((List.ofFn w).map Subtype.val) (slope i0 M) x : ℤ) : ℝ) =
        ∑ w : Fin m → U, ∑ b : U,
          Real.exp ((deposit (run ((List.ofFn w).map Subtype.val) (slope i0 M)) b.1 x : ℤ) : ℝ) := by
      rw [← (Fin.snocEquiv fun _ : Fin (m + 1) => U).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun b _ => ?_
      simp [Fin.snocEquiv, -List.ofFn_succ, List.ofFn_succ_last, run_append, run_cons, run_nil]
    rw [hsplit]
    refine (Finset.sum_le_sum fun w _ => hstep w).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    simp only [Finset.sum_add_distrib]
    have hx := ih x
    have hn1 : ∀ i : Fin d, ∑ w, u w (x + unitSite i) ≤
        ((U.card : ℝ) + A) ^ m * (Real.exp M * Real.exp (M * (x i0 : ℝ))) :=
      fun i => hnb _ (by simpa using hunit i)
    have hn2 : ∀ i : Fin d, ∑ w, u w (x - unitSite i) ≤
        ((U.card : ℝ) + A) ^ m * (Real.exp M * Real.exp (M * (x i0 : ℝ))) :=
      fun i => hnb _ (by simpa using hunit i)
    have hs1 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) => hn1 i
    have hs2 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) => hn2 i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs1 hs2
    have ha := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) U.card)
    have hb := mul_le_mul_of_nonneg_left hx (Real.exp_pos 1).le
    refine (add_le_add ha (add_le_add hb (add_le_add hs1 hs2))).trans (le_of_eq ?_)
    rw [pow_succ, hA, expRate]
    ring

private lemma wordSummable_run_slope {d : ℕ} (i0 : Fin d) (M : ℕ) (U : Finset (Site d))
    (t : ℝ) (x : Site d) :
    WordSummable t U (fun l => (run l (slope i0 M) x : ℝ)) := by
  have hA0 : 0 ≤ expRate d M := by unfold expRate; positivity
  refine wordSummable_of_bound U (C := Real.exp ((M : ℝ) * (x i0 : ℝ)) + |(M : ℝ) * (x i0 : ℝ)| + 1)
    (by positivity) hA0 fun m => ?_
  have hpoint : ∀ l : List (Site d), |(run l (slope i0 M) x : ℝ)| ≤
      Real.exp ((run l (slope i0 M) x : ℤ) : ℝ) + |(M : ℝ) * (x i0 : ℝ)| := by
    intro l
    have hge : (slope i0 M x : ℝ) ≤ (run l (slope i0 M) x : ℝ) := by
      exact_mod_cast le_run l (slope i0 M) x
    have hexp : (run l (slope i0 M) x : ℝ) ≤ Real.exp ((run l (slope i0 M) x : ℤ) : ℝ) := by
      linarith [Real.add_one_le_exp ((run l (slope i0 M) x : ℤ) : ℝ)]
    have hpos : 0 < Real.exp ((run l (slope i0 M) x : ℤ) : ℝ) := Real.exp_pos _
    have habs : |(run l (slope i0 M) x : ℝ)| ≤ max (Real.exp ((run l (slope i0 M) x : ℤ) : ℝ)) |(M : ℝ) * (x i0 : ℝ)| := by
      rw [abs_le]
      constructor
      · have h1 : -|(M : ℝ) * (x i0 : ℝ)| ≤ (slope i0 M x : ℝ) := by
          simp only [slope, Int.cast_mul, Int.cast_natCast]; exact neg_abs_le _
        linarith [le_max_right (Real.exp ((run l (slope i0 M) x : ℤ) : ℝ)) |(M : ℝ) * (x i0 : ℝ)|]
      · exact hexp.trans (le_max_left _ _)
    exact habs.trans (max_le (by linarith [abs_nonneg ((M : ℝ) * (x i0 : ℝ))]) (by linarith))
  calc ∑ w : Fin m → U, |(run ((List.ofFn w).map Subtype.val) (slope i0 M) x : ℝ)|
      ≤ ∑ w : Fin m → U, (Real.exp ((run ((List.ofFn w).map Subtype.val) (slope i0 M) x : ℤ) : ℝ) +
          |(M : ℝ) * (x i0 : ℝ)|) := Finset.sum_le_sum fun w _ => hpoint _
    _ = (∑ w : Fin m → U, Real.exp ((run ((List.ofFn w).map Subtype.val) (slope i0 M) x : ℤ) : ℝ)) +
        |(M : ℝ) * (x i0 : ℝ)| * (U.card : ℝ) ^ m := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, mul_comm]
    _ ≤ ((U.card : ℝ) + expRate d M) ^ m * Real.exp ((M : ℝ) * (x i0 : ℝ)) +
        |(M : ℝ) * (x i0 : ℝ)| * ((U.card : ℝ) + expRate d M) ^ m := by
          refine add_le_add (exp_words_set i0 M U m x) ?_
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) m) (abs_nonneg _)
    _ ≤ (Real.exp ((M : ℝ) * (x i0 : ℝ)) + |(M : ℝ) * (x i0 : ℝ)| + 1) * ((U.card : ℝ) + expRate d M) ^ m := by
          have hpow : 0 ≤ ((U.card : ℝ) + expRate d M) ^ m := by positivity
          nlinarith

private lemma exp_mean_le {d : ℕ} (i0 : Fin d) (M : ℕ) (U : Finset (Site d)) {t : ℝ} (ht : 0 ≤ t) :
    setMean t U (fun l => Real.exp ((run l (slope i0 M) 0 : ℤ) : ℝ)) ≤
      Real.exp (expRate d M * t) := by
  unfold setMean
  set A := expRate d M with hA
  set N := (U.card : ℝ)
  have hA0 : 0 ≤ A := by rw [hA]; unfold expRate; positivity
  have hs : Summable fun m : ℕ => t ^ m / (m.factorial : ℝ) *
      ∑ w : Fin m → U, Real.exp ((run ((List.ofFn w).map Subtype.val) (slope i0 M) 0 : ℤ) : ℝ) := by
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
      (hasSum_exp_series (t * (N + A))).summable
    have hw := exp_words_set i0 M U m 0
    simp only [Pi.zero_apply, Int.cast_zero, mul_zero, Real.exp_zero, mul_one] at hw
    have h1 := mul_le_mul_of_nonneg_left hw (show 0 ≤ t ^ m / (m.factorial : ℝ) by positivity)
    exact h1.trans (le_of_eq (by rw [mul_pow]; ring))
  have hle := hs.tsum_le_tsum (fun m => ?_) (hasSum_exp_series (t * (N + A))).summable
  · rw [(hasSum_exp_series _).tsum_eq] at hle
    refine (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add]; congr 1; ring
  · have hw := exp_words_set i0 M U m 0
    simp only [Pi.zero_apply, Int.cast_zero, mul_zero, Real.exp_zero, mul_one] at hw
    have h1 := mul_le_mul_of_nonneg_left hw (show 0 ≤ t ^ m / (m.factorial : ℝ) by positivity)
    exact h1.trans (le_of_eq (by rw [mul_pow]; ring))

private lemma mean_le_real {d : ℕ} (i0 : Fin d) (M : ℕ) (U : Finset (Site d)) {t : ℝ} (ht : 0 ≤ t) :
    setMean t U (fun l => (run l (slope i0 M) 0 : ℝ)) ≤ expRate d M * t := by
  set a := expRate d M * t
  have hpoint : ∀ l : List (Site d), (run l (slope i0 M) 0 : ℝ) ≤
      Real.exp (-a) * Real.exp ((run l (slope i0 M) 0 : ℤ) : ℝ) + (a - 1) := by
    intro l
    rw [← Real.exp_add]
    linarith [Real.add_one_le_exp (-a + (run l (slope i0 M) 0 : ℝ))]
  have hws_exp : WordSummable t U (fun l => Real.exp ((run l (slope i0 M) 0 : ℤ) : ℝ)) := by
    have hA0 : 0 ≤ expRate d M := by unfold expRate; positivity
    refine wordSummable_of_bound U zero_le_one hA0 fun m => ?_
    have hw := exp_words_set i0 M U m 0
    simp only [Pi.zero_apply, Int.cast_zero, mul_zero, Real.exp_zero, mul_one] at hw
    simpa [abs_of_pos (Real.exp_pos _)] using hw
  have hws_rhs : WordSummable t U (fun l => Real.exp (-a) * Real.exp ((run l (slope i0 M) 0 : ℤ) : ℝ) + (a - 1)) := by
    unfold WordSummable
    have h1 : Summable fun m : ℕ => Real.exp (-a) * (|t| ^ m / (m.factorial : ℝ) *
        ∑ w : Fin m → U, |Real.exp ((run ((List.ofFn w).map Subtype.val) (slope i0 M) 0 : ℤ) : ℝ)|) :=
      hws_exp.mul_left _
    have h2 : Summable fun m : ℕ => |t| ^ m / (m.factorial : ℝ) * ∑ _w : Fin m → U, |a - 1| :=
      wordSummable_of_bdd (t := t) (f := fun _ => a - 1) U (abs_nonneg _) (fun _ => le_rfl)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) (h1.add h2)
    have hsum : ∑ w : Fin m → U, |Real.exp (-a) * Real.exp ((run ((List.ofFn w).map Subtype.val) (slope i0 M) 0 : ℤ) : ℝ) + (a - 1)| ≤
        Real.exp (-a) * ∑ w : Fin m → U, |Real.exp ((run ((List.ofFn w).map Subtype.val) (slope i0 M) 0 : ℤ) : ℝ)| +
        ∑ _w : Fin m → U, |a - 1| := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w _ => ?_
      calc |Real.exp (-a) * Real.exp _ + (a - 1)|
          ≤ |Real.exp (-a) * Real.exp _| + |a - 1| := abs_add_le _ _
        _ = Real.exp (-a) * |Real.exp _| + |a - 1| := by rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ |t| ^ m / (m.factorial : ℝ) by positivity)
    linarith
  have h1 := setMean_le ht (wordSummable_run_slope i0 M U t 0) hws_rhs (fun l _ => hpoint l)
  have hws_m : WordSummable t U (fun l => Real.exp (-a) * Real.exp ((run l (slope i0 M) 0 : ℤ) : ℝ)) := by
    unfold WordSummable
    have := hws_exp.mul_left (Real.exp (-a))
    refine this.congr fun m => ?_
    simp_rw [abs_mul, abs_of_pos (Real.exp_pos _), ← Finset.mul_sum]
    ring
  rw [setMean_add hws_m (wordSummable_of_bdd U (abs_nonneg _) (fun _ => le_rfl)),
    setMean_mul_const, setMean_const] at h1
  have h2 := mul_le_mul_of_nonneg_left (exp_mean_le i0 M U ht) (Real.exp_pos (-a)).le
  rw [← Real.exp_add, show -a + expRate d M * t = 0 by simp [a], Real.exp_zero] at h2
  linarith

private lemma tail_mean_le {d : ℕ} (i0 : Fin d) (M : ℕ) (U : Finset (Site d)) {t : ℝ} (ht : 0 ≤ t)
    (E : List (Site d) → Prop) [DecidablePred E] {a : ℝ} (ha : 0 ≤ a) :
    setMean t U (fun l => if E l then (run l (slope i0 M) 0 : ℝ) else 0) ≤
      a * setMean t U (fun l => if E l then 1 else 0) + Real.exp (-a + expRate d M * t) := by
  have hpoint : ∀ l : List (Site d), (if E l then (run l (slope i0 M) 0 : ℝ) else 0) ≤
      a * (if E l then 1 else 0) + Real.exp (-a) * Real.exp ((run l (slope i0 M) 0 : ℤ) : ℝ) := by
    intro l
    by_cases hE : E l
    · simp only [hE, ↓reduceIte, mul_one]
      rw [← Real.exp_add]
      linarith [Real.add_one_le_exp (-a + (run l (slope i0 M) 0 : ℝ))]
    · simp only [hE, ↓reduceIte, mul_zero, zero_add]
      positivity
  have hws_lhs : WordSummable t U (fun l => if E l then (run l (slope i0 M) 0 : ℝ) else 0) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
      (wordSummable_run_slope i0 M U t 0)
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) (by positivity)
    dsimp only; split_ifs <;> simp
  have hws_exp : WordSummable t U (fun l => Real.exp (-a) * Real.exp ((run l (slope i0 M) 0 : ℤ) : ℝ)) := by
    have hA0 : 0 ≤ expRate d M := by unfold expRate; positivity
    refine wordSummable_of_bound U (C := Real.exp (-a)) (Real.exp_pos _).le hA0 fun m => ?_
    have hw := exp_words_set i0 M U m 0
    simp only [Pi.zero_apply, Int.cast_zero, mul_zero, Real.exp_zero, mul_one] at hw
    simp_rw [abs_mul, abs_of_pos (Real.exp_pos _), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le
  have hws_ind : WordSummable t U (fun l => a * (if E l then 1 else 0)) :=
    wordSummable_of_bdd (t := t) U ha fun l => by
      split_ifs <;> simp [abs_of_nonneg ha, ha]
  have hws_rhs : WordSummable t U (fun l => a * (if E l then 1 else 0) +
      Real.exp (-a) * Real.exp ((run l (slope i0 M) 0 : ℤ) : ℝ)) := by
    unfold WordSummable
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) (hws_ind.add hws_exp)
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => abs_add_le _ _) (by positivity)
  have h1 := setMean_le ht hws_lhs hws_rhs (fun l _ => hpoint l)
  rw [setMean_add hws_ind hws_exp, setMean_mul_const, setMean_mul_const] at h1
  have h2 := mul_le_mul_of_nonneg_left (exp_mean_le i0 M U ht) (Real.exp_pos (-a)).le
  rw [← Real.exp_add] at h2
  linarith

/-! ### Cesaro weights and exact gradient identity -/

private noncomputable def cesaroWeight (N c : ℝ) (m : ℕ) : ℝ :=
  (1 / N) * ∫ s in (0 : ℝ)..N, Real.exp (-c * s) * (s ^ m / (m.factorial : ℝ))

private lemma cesaroWeight_nonneg {N c : ℝ} (hN : 0 < N) (m : ℕ) :
    0 ≤ cesaroWeight N c m := by
  unfold cesaroWeight
  refine mul_nonneg (by positivity) ?_
  exact intervalIntegral.integral_nonneg hN.le fun s hs => by
    have : 0 ≤ s := hs.1
    positivity

private lemma cesaroWeight_zero {N c : ℝ} (hN : 0 < N) :
    c * cesaroWeight N c 0 = (1 / N) * (1 - Real.exp (-c * N)) := by
  unfold cesaroWeight
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) N,
      HasDerivAt (fun x => -Real.exp (-c * x)) (c * Real.exp (-c * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun x => -c * x) (-c) s := by simpa using (hasDerivAt_id s).const_mul (-c)
    have h2 : HasDerivAt (fun x => Real.exp (-c * x)) (Real.exp (-c * s) * (-c)) s :=
      (Real.hasDerivAt_exp (-c * s)).comp s h1
    exact h2.neg.congr_deriv (by ring)
  have hint : IntervalIntegrable (fun s => c * Real.exp (-c * s)) volume 0 N :=
    Continuous.intervalIntegrable (by fun_prop) 0 N
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  calc c * ((1 / N) * ∫ s in (0 : ℝ)..N, Real.exp (-c * s))
      = (1 / N) * ∫ s in (0 : ℝ)..N, c * Real.exp (-c * s) := by
          rw [intervalIntegral.integral_const_mul]; ring
    _ = (1 / N) * (-Real.exp (-c * N) - (-Real.exp (-c * 0))) := by rw [hftc]
    _ = (1 / N) * (1 - Real.exp (-c * N)) := by rw [mul_zero, Real.exp_zero]; ring

private lemma cesaroWeight_succ {N c : ℝ} (hN : 0 < N) (m : ℕ) :
    c * cesaroWeight N c (m + 1) - cesaroWeight N c m =
      -(1 / N) * (Real.exp (-c * N) * (N ^ (m + 1) / ((m + 1).factorial : ℝ))) := by
  unfold cesaroWeight
  let F : ℝ → ℝ := fun s => -Real.exp (-c * s) * (s ^ (m + 1) / ((m + 1).factorial : ℝ))
  let f : ℝ → ℝ := fun s =>
    c * (Real.exp (-c * s) * (s ^ (m + 1) / ((m + 1).factorial : ℝ))) -
      Real.exp (-c * s) * (s ^ m / (m.factorial : ℝ))
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) N, HasDerivAt F (f s) s := by
    intro s _
    have h1 : HasDerivAt (fun x => -Real.exp (-c * x)) (c * Real.exp (-c * s)) s := by
      have ha : HasDerivAt (fun x => -c * x) (-c) s := by simpa using (hasDerivAt_id s).const_mul (-c)
      have hb : HasDerivAt (fun x => Real.exp (-c * x)) (Real.exp (-c * s) * (-c)) s :=
        (Real.hasDerivAt_exp (-c * s)).comp s ha
      exact hb.neg.congr_deriv (by ring)
    have h2 : HasDerivAt (fun x => x ^ (m + 1) / ((m + 1).factorial : ℝ)) (s ^ m / (m.factorial : ℝ)) s := by
      have hp := (hasDerivAt_pow (m + 1) s).div_const ((m + 1).factorial : ℝ)
      refine hp.congr_deriv ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
      have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : (m.factorial : ℝ) ≠ 0 := by positivity
      field_simp
    have hmul := h1.mul h2
    refine hmul.congr_deriv ?_
    simp only [f]; ring
  have hint : IntervalIntegrable f volume 0 N := Continuous.intervalIntegrable (by fun_prop) 0 N
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hint1 : IntervalIntegrable (fun s => Real.exp (-c * s) * (s ^ (m + 1) / ((m + 1).factorial : ℝ))) volume 0 N :=
    Continuous.intervalIntegrable (by fun_prop) 0 N
  have hint2 : IntervalIntegrable (fun s => Real.exp (-c * s) * (s ^ m / (m.factorial : ℝ))) volume 0 N :=
    Continuous.intervalIntegrable (by fun_prop) 0 N
  calc c * ((1 / N) * ∫ s in (0 : ℝ)..N, Real.exp (-c * s) * (s ^ (m + 1) / ((m + 1).factorial : ℝ))) -
        (1 / N) * ∫ s in (0 : ℝ)..N, Real.exp (-c * s) * (s ^ m / (m.factorial : ℝ))
      = (1 / N) * ∫ s in (0 : ℝ)..N, f s := by
          simp only [f]
          rw [intervalIntegral.integral_sub (hint1.const_mul c) hint2,
            intervalIntegral.integral_const_mul]
          ring
    _ = (1 / N) * (F N - F 0) := by rw [hftc]
    _ = -(1 / N) * (Real.exp (-c * N) * (N ^ (m + 1) / ((m + 1).factorial : ℝ))) := by
          simp [F]

private lemma cesaroWeight_le {N c : ℝ} (hN : 0 < N) (hc : 0 ≤ c) (m : ℕ) :
    cesaroWeight N c m ≤ N ^ m / (m.factorial : ℝ) := by
  unfold cesaroWeight
  have hint1 : IntervalIntegrable (fun s => Real.exp (-c * s) * (s ^ m / (m.factorial : ℝ))) volume 0 N :=
    Continuous.intervalIntegrable (by fun_prop) 0 N
  have hint2 : IntervalIntegrable (fun _ : ℝ => N ^ m / (m.factorial : ℝ)) volume 0 N :=
    intervalIntegrable_const
  have hle := intervalIntegral.integral_mono_on hN.le hint1 hint2 fun s hs => by
    have hexp : Real.exp (-c * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
    have hpow : s ^ m ≤ N ^ m := pow_le_pow_left₀ hs.1 hs.2 m
    have hdiv : s ^ m / (m.factorial : ℝ) ≤ N ^ m / (m.factorial : ℝ) :=
      div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)
    calc Real.exp (-c * s) * (s ^ m / (m.factorial : ℝ))
        ≤ 1 * (s ^ m / (m.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right hexp (by have := hs.1; positivity)
      _ = s ^ m / (m.factorial : ℝ) := one_mul _
      _ ≤ N ^ m / (m.factorial : ℝ) := hdiv
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
  calc (1 / N) * _ ≤ (1 / N) * (N * (N ^ m / (m.factorial : ℝ))) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = N ^ m / (m.factorial : ℝ) := by field_simp

private noncomputable def cesaroMean {d : ℕ} (N : ℝ) (U : Finset (Site d))
    (f : List (Site d) → ℝ) : ℝ :=
  ∑' m : ℕ, cesaroWeight N (U.card : ℝ) m * ∑ w : Fin m → U, f ((List.ofFn w).map Subtype.val)

private lemma cesaroMean_eq_integral {d : ℕ} {N : ℝ} (hN : 0 < N) (U : Finset (Site d))
    {f : List (Site d) → ℝ} (hf : WordSummable N U f) :
    cesaroMean N U f = (1 / N) * ∫ s in (0 : ℝ)..N, setMean s U f := by
  unfold cesaroMean cesaroWeight setMean
  simp_rw [mul_assoc, tsum_mul_left]
  congr 1
  set c : ℝ := (U.card : ℝ)
  set a : ℕ → ℝ := fun m => ∑ w : Fin m → U, f ((List.ofFn w).map Subtype.val)
  let F : ℕ → ℝ → ℝ := fun m s => Real.exp (-c * s) * (s ^ m / (m.factorial : ℝ)) * a m
  have hF_int : ∀ m, Integrable (F m) (volume.restrict (Set.Ioc 0 N)) := fun m =>
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
  have hF_norm_le : ∀ m, ∫ s in Set.Ioc (0 : ℝ) N, ‖F m s‖ ≤
      N * (N ^ m / (m.factorial : ℝ) * ∑ w : Fin m → U, |f ((List.ofFn w).map Subtype.val)|) := by
    intro m
    have hint_const : Integrable (fun _ : ℝ => N ^ m / (m.factorial : ℝ) *
        ∑ w : Fin m → U, |f ((List.ofFn w).map Subtype.val)|) (volume.restrict (Set.Ioc 0 N)) :=
      integrableOn_const (by simp [Real.volume_Ioc])
    calc ∫ s in Set.Ioc (0 : ℝ) N, ‖F m s‖
        ≤ ∫ _s in Set.Ioc (0 : ℝ) N, (N ^ m / (m.factorial : ℝ) *
            ∑ w : Fin m → U, |f ((List.ofFn w).map Subtype.val)|) := by
          refine setIntegral_mono_on (hF_int m).norm hint_const measurableSet_Ioc fun s hs => ?_
          have hs0 : 0 ≤ s := hs.1.le
          have hsN : s ≤ N := hs.2
          simp only [F, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_pow,
            abs_of_nonneg hs0, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m.factorial)]
          have hexp : Real.exp (-c * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) U.card])
          have hpow : s ^ m / (m.factorial : ℝ) ≤ N ^ m / (m.factorial : ℝ) :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ hs0 hsN m) (Nat.cast_nonneg _)
          calc Real.exp (-c * s) * (s ^ m / (m.factorial : ℝ)) * |a m|
              ≤ 1 * (N ^ m / (m.factorial : ℝ)) * (∑ w : Fin m → U, |f ((List.ofFn w).map Subtype.val)|) :=
                mul_le_mul (mul_le_mul hexp hpow (by positivity) zero_le_one)
                  (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) (by positivity)
            _ = _ := by ring
      _ = N * (N ^ m / (m.factorial : ℝ) * ∑ w : Fin m → U, |f ((List.ofFn w).map Subtype.val)|) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hN.le]
  have hsum_bound : Summable fun m : ℕ =>
      N * (N ^ m / (m.factorial : ℝ) * ∑ w : Fin m → U, |f ((List.ofFn w).map Subtype.val)|) := by
    have h1 : Summable fun m : ℕ => N ^ m / (m.factorial : ℝ) *
        ∑ w : Fin m → U, |f ((List.ofFn w).map Subtype.val)| := by
      simpa [WordSummable, abs_of_pos hN] using hf
    exact h1.mul_left N
  have hF_sum : Summable fun m => ∫ s in Set.Ioc (0 : ℝ) N, ‖F m s‖ :=
    Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _) hF_norm_le hsum_bound
  have hcomm := integral_tsum_of_summable_integral_norm hF_int hF_sum
  simp_rw [intervalIntegral.integral_of_le hN.le]
  calc ∑' m : ℕ, (∫ s in Set.Ioc (0 : ℝ) N, Real.exp (-c * s) * (s ^ m / (m.factorial : ℝ))) * a m
      = ∑' m : ℕ, ∫ s in Set.Ioc (0 : ℝ) N, F m s := by
          refine tsum_congr fun m => ?_
          simp only [F, integral_mul_const]
    _ = ∫ s in Set.Ioc (0 : ℝ) N, ∑' m : ℕ, F m s := hcomm
    _ = ∫ s in Set.Ioc (0 : ℝ) N, Real.exp (-c * s) * ∑' m : ℕ, s ^ m / (m.factorial : ℝ) * a m := by
          refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
          rw [← tsum_mul_left]
          refine tsum_congr fun m => ?_
          simp only [F]; ring

private lemma cesaroMean_const {d : ℕ} {N : ℝ} (hN : 0 < N) (U : Finset (Site d)) (r : ℝ) :
    cesaroMean N U (fun _ => r) = r := by
  rw [cesaroMean_eq_integral hN U (wordSummable_of_bdd (t := N) U (abs_nonneg r) (fun _ => le_rfl))]
  simp_rw [setMean_const]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

private lemma cesaro_grad_identity {d : ℕ} {N : ℝ} (hN : 0 < N) (U : Finset (Site d))
    (i0 : Fin d) (M : ℕ) {z : Site d} (hz : z ∈ U) :
    cesaroMean N U (fun l => ((deposit (run l (slope i0 M)) z z - run l (slope i0 M) z : ℤ) : ℝ)) =
      (1 / N) * (setMean N U (fun l => (run l (slope i0 M) z : ℝ)) - (slope i0 M z : ℝ)) := by
  set c : ℝ := (U.card : ℝ)
  set a : ℕ → ℝ := fun m =>
    ∑ w : Fin m → U, (run ((List.ofFn w).map Subtype.val) (slope i0 M) z : ℝ)
  -- Relate a (m + 1) - c * a m to the deposit increment at z
  have hdiff : ∀ m : ℕ,
      ∑ w : Fin m → U, ((deposit (run ((List.ofFn w).map Subtype.val) (slope i0 M)) z z -
        run ((List.ofFn w).map Subtype.val) (slope i0 M) z : ℤ) : ℝ) =
      a (m + 1) - c * a m := by
    intro m
    have hsplit : a (m + 1) = ∑ w : Fin m → U, ∑ b : U,
        (deposit (run ((List.ofFn w).map Subtype.val) (slope i0 M)) b.1 z : ℝ) := by
      simp only [a]
      rw [← (Fin.snocEquiv fun _ : Fin (m + 1) => U).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun b _ => ?_
      simp [Fin.snocEquiv, -List.ofFn_succ, List.ofFn_succ_last, run_append, run_cons, run_nil]
    have hc_mul : c * a m = ∑ w : Fin m → U, ∑ _b : U,
        (run ((List.ofFn w).map Subtype.val) (slope i0 M) z : ℝ) := by
      simp only [a, c, Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    rw [hsplit, hc_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (⟨z, hz⟩ : U)]
    · push_cast; rfl
    · intro b _ hbz
      have hne : z ≠ b.1 := fun h => hbz (Subtype.ext h.symm)
      rw [deposit_ne _ hne, sub_self]
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- Telescoping via cesaroWeight_succ and cesaroWeight_zero
  have hws_a : Summable fun m : ℕ => N ^ m / (m.factorial : ℝ) * |a m| := by
    have h1 := wordSummable_run_slope i0 M U N z
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) h1
    rw [abs_of_pos hN]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  have hsum_w : Summable fun m : ℕ => cesaroWeight N c m * a m := by
    refine Summable.of_norm_bounded hws_a fun m => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cesaroWeight_nonneg hN m)]
    exact mul_le_mul_of_nonneg_right (cesaroWeight_le hN (Nat.cast_nonneg _) m) (abs_nonneg _)
  have hsum_w1 : Summable fun m : ℕ => cesaroWeight N c m * a (m + 1) := by
    -- Bounded by (1 / N) * (N^{m+1}/(m+1)!) * |a(m+1)| + c * cesaroWeight(m+1) * |a(m+1)|
    have hshift : Summable fun m : ℕ => N ^ (m + 1) / ((m + 1).factorial : ℝ) * |a (m + 1)| :=
      (summable_nat_add_iff 1).mpr hws_a
    have hdom : Summable fun m : ℕ => (c + 1 / N) * (N ^ (m + 1) / ((m + 1).factorial : ℝ) * |a (m + 1)|) :=
      hshift.mul_left _
    refine Summable.of_norm_bounded hdom fun m => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cesaroWeight_nonneg hN m)]
    have hrec := cesaroWeight_succ (c := c) hN m
    have hexp1 : Real.exp (-c * N) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) U.card])
    have hw_le : cesaroWeight N c m ≤ (c + 1 / N) * (N ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
      have h1 : cesaroWeight N c m = c * cesaroWeight N c (m + 1) +
          (1 / N) * (Real.exp (-c * N) * (N ^ (m + 1) / ((m + 1).factorial : ℝ))) := by linarith
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_left
        (cesaroWeight_le (c := c) hN (Nat.cast_nonneg U.card) (m + 1))
        (Nat.cast_nonneg (α := ℝ) U.card)
      have h3 : Real.exp (-c * N) * (N ^ (m + 1) / ((m + 1).factorial : ℝ)) ≤
          N ^ (m + 1) / ((m + 1).factorial : ℝ) := by
        calc _ ≤ 1 * (N ^ (m + 1) / ((m + 1).factorial : ℝ)) :=
              mul_le_mul_of_nonneg_right hexp1 (by positivity)
          _ = _ := one_mul _
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 / N by positivity)
      linarith
    have := mul_le_mul_of_nonneg_right hw_le (abs_nonneg (a (m + 1)))
    linarith
  have hsum_cw : Summable fun m : ℕ => cesaroWeight N c m * (c * a m) :=
    (hsum_w.mul_left c).congr fun m => by ring
  unfold cesaroMean
  simp_rw [hdiff, mul_sub]
  rw [hsum_w1.tsum_sub hsum_cw]
  have hsplit_cw := hsum_cw.tsum_eq_zero_add
  rw [hsplit_cw]
  have hsum_cw_shift : Summable fun m : ℕ => cesaroWeight N c (m + 1) * (c * a (m + 1)) :=
    (summable_nat_add_iff 1).mpr hsum_cw
  rw [show (∑' m, cesaroWeight N c m * a (m + 1)) -
      (cesaroWeight N c 0 * (c * a 0) + ∑' m, cesaroWeight N c (m + 1) * (c * a (m + 1))) =
      (∑' m, (cesaroWeight N c m * a (m + 1) - cesaroWeight N c (m + 1) * (c * a (m + 1)))) -
      cesaroWeight N c 0 * (c * a 0) by
        rw [hsum_w1.tsum_sub hsum_cw_shift]; ring]
  have hterm_eq : ∀ m : ℕ, cesaroWeight N c m * a (m + 1) - cesaroWeight N c (m + 1) * (c * a (m + 1)) =
      (1 / N) * Real.exp (-c * N) * (N ^ (m + 1) / ((m + 1).factorial : ℝ) * a (m + 1)) := by
    intro m
    have hrec := cesaroWeight_succ (c := c) hN m
    have : cesaroWeight N c m - c * cesaroWeight N c (m + 1) =
        (1 / N) * (Real.exp (-c * N) * (N ^ (m + 1) / ((m + 1).factorial : ℝ))) := by linarith
    calc cesaroWeight N c m * a (m + 1) - cesaroWeight N c (m + 1) * (c * a (m + 1))
        = (cesaroWeight N c m - c * cesaroWeight N c (m + 1)) * a (m + 1) := by ring
      _ = _ := by rw [this]; ring
  simp_rw [hterm_eq, tsum_mul_left]
  have h0_eq : cesaroWeight N c 0 * (c * a 0) = (1 / N) * (1 - Real.exp (-c * N)) * a 0 := by
    have hz0 := cesaroWeight_zero hN (c := c)
    calc cesaroWeight N c 0 * (c * a 0) = (c * cesaroWeight N c 0) * a 0 := by ring
      _ = _ := by rw [hz0]
  rw [h0_eq]
  have ha0 : a 0 = (slope i0 M z : ℝ) := by simp [a, run_nil]
  have hsetN' : (∑' m : ℕ, N ^ m / (m.factorial : ℝ) * a m) =
      a 0 + ∑' m : ℕ, N ^ (m + 1) / ((m + 1).factorial : ℝ) * a (m + 1) := by
    have h1 := (wordSummable_run_slope i0 M U N z).summable.tsum_eq_zero_add
    change (∑' m : ℕ, N ^ m / (m.factorial : ℝ) * a m) =
      N ^ 0 / ((0 : ℕ).factorial : ℝ) * a 0 + ∑' m : ℕ, N ^ (m + 1) / ((m + 1).factorial : ℝ) * a (m + 1) at h1
    rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul] at h1
    exact h1
  unfold setMean
  have htsum_eq : (∑' m : ℕ, N ^ m / (m.factorial : ℝ) *
      ∑ w : Fin m → U, (run ((List.ofFn w).map Subtype.val) (slope i0 M) z : ℝ)) =
      a 0 + ∑' m : ℕ, N ^ (m + 1) / ((m + 1).factorial : ℝ) * a (m + 1) := hsetN'
  rw [htsum_eq, ha0]
  ring

/-! ### Section 5.1: Uniform L1 bounds on pinned heights under Cesaro means -/

private lemma cesaroMean_summable {d : ℕ} {N : ℝ} (hN : 0 < N) (U : Finset (Site d))
    {f : List (Site d) → ℝ} (hf : WordSummable N U f) :
    Summable fun m : ℕ => cesaroWeight N (U.card : ℝ) m *
      ∑ w : Fin m → U, f ((List.ofFn w).map Subtype.val) := by
  have hf' : Summable fun m : ℕ => N ^ m / (m.factorial : ℝ) *
      ∑ w : Fin m → U, |f ((List.ofFn w).map Subtype.val)| := by
    simpa [WordSummable, abs_of_pos hN] using hf
  refine Summable.of_norm_bounded hf' fun m => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cesaroWeight_nonneg hN m)]
  have h1 := cesaroWeight_le (c := (U.card : ℝ)) hN (Nat.cast_nonneg U.card) m
  have h2 : |∑ w : Fin m → U, f ((List.ofFn w).map Subtype.val)| ≤
      ∑ w : Fin m → U, |f ((List.ofFn w).map Subtype.val)| :=
    Finset.abs_sum_le_sum_abs _ _
  calc cesaroWeight N (U.card : ℝ) m * |∑ w : Fin m → U, f ((List.ofFn w).map Subtype.val)|
      ≤ (N ^ m / (m.factorial : ℝ)) * |∑ w : Fin m → U, f ((List.ofFn w).map Subtype.val)| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ ≤ (N ^ m / (m.factorial : ℝ)) * ∑ w : Fin m → U, |f ((List.ofFn w).map Subtype.val)| :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

private lemma cesaroMean_le {d : ℕ} {N : ℝ} (hN : 0 < N) (U : Finset (Site d))
    {f g : List (Site d) → ℝ} (hf : WordSummable N U f) (hg : WordSummable N U g)
    (hle : ∀ l, (∀ z ∈ l, z ∈ U) → f l ≤ g l) :
    cesaroMean N U f ≤ cesaroMean N U g := by
  unfold cesaroMean
  refine (cesaroMean_summable hN U hf).tsum_le_tsum (fun m => ?_) (cesaroMean_summable hN U hg)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hle _ fun z hz => ?_)
    (cesaroWeight_nonneg hN m)
  rcases List.mem_map.mp hz with ⟨u, -, rfl⟩
  exact u.2

private lemma cesaroMean_add {d : ℕ} {N : ℝ} (hN : 0 < N) (U : Finset (Site d))
    {f g : List (Site d) → ℝ} (hf : WordSummable N U f) (hg : WordSummable N U g) :
    cesaroMean N U (fun l => f l + g l) = cesaroMean N U f + cesaroMean N U g := by
  unfold cesaroMean
  simp_rw [Finset.sum_add_distrib, mul_add]
  exact (cesaroMean_summable hN U hf).tsum_add (cesaroMean_summable hN U hg)

private lemma wordSummable_add {d : ℕ} {t : ℝ} {U : Finset (Site d)} {f g : List (Site d) → ℝ}
    (hf : WordSummable t U f) (hg : WordSummable t U g) :
    WordSummable t U (fun l => f l + g l) := by
  unfold WordSummable
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) (hf.add hg)
  rw [← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => abs_add_le _ _) (by positivity)

private lemma wordSummable_sub {d : ℕ} {t : ℝ} {U : Finset (Site d)} {f g : List (Site d) → ℝ}
    (hf : WordSummable t U f) (hg : WordSummable t U g) :
    WordSummable t U (fun l => f l - g l) := by
  unfold WordSummable
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) (hf.add hg)
  rw [← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => abs_sub _ _) (by positivity)

private lemma wordSummable_abs {d : ℕ} {t : ℝ} {U : Finset (Site d)} {f : List (Site d) → ℝ}
    (hf : WordSummable t U f) :
    WordSummable t U (fun l => |f l|) := by
  unfold WordSummable; simp_rw [abs_abs]; exact hf

private lemma wordSummable_max_zero {d : ℕ} {t : ℝ} {U : Finset (Site d)} {f : List (Site d) → ℝ}
    (hf : WordSummable t U f) :
    WordSummable t U (fun l => max (f l) 0) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hf
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) (by positivity)
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self _) (abs_nonneg _)

private lemma wordSummable_deposit_diff {d : ℕ} (i0 : Fin d) (M : ℕ) (U : Finset (Site d))
    (t : ℝ) (z : Site d) :
    WordSummable t U (fun l => ((deposit (run l (slope i0 M)) z z - run l (slope i0 M) z : ℤ) : ℝ)) := by
  -- Bounded by 1 + ∑ u ∈ nbs z, |run l (slope i0 M) u - run l (slope i0 M) z|
  have hnb_sum : WordSummable t U (fun l => (1 : ℝ) + ∑ u ∈ nbs z,
      |(run l (slope i0 M) u : ℝ) - (run l (slope i0 M) z : ℝ)|) := by
    have h1 : WordSummable t U (fun _ => (1 : ℝ)) :=
      wordSummable_of_bdd (t := t) U zero_le_one (fun _ => by norm_num)
    suffices WordSummable t U (fun l => ∑ u ∈ nbs z,
        |(run l (slope i0 M) u : ℝ) - (run l (slope i0 M) z : ℝ)|) from
      wordSummable_add h1 this
    induction (nbs z) using Finset.induction_on with
    | empty => simpa using wordSummable_of_bdd (t := t) U le_rfl (fun _ => by simp)
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact wordSummable_add (wordSummable_abs (wordSummable_sub
        (wordSummable_run_slope i0 M U t a) (wordSummable_run_slope i0 M U t z))) ih
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hnb_sum
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) (by positivity)
  set h := run ((List.ofFn w).map Subtype.val) (slope i0 M)
  have hge : 0 ≤ ((deposit h z z - h z : ℤ) : ℝ) := by
    have := le_deposit h z z; exact_mod_cast (by omega : 0 ≤ deposit h z z - h z)
  rw [abs_of_nonneg hge, abs_of_nonneg (by positivity)]
  have hle_int : deposit h z z - h z ≤ 1 + ∑ u ∈ nbs z, |h u - h z| := by
    have hmem : deposit h z z ∈ insert (h z + 1) ((Finset.univ : Finset (Fin d)).image
        (fun i => max (h (z + unitSite i)) (h (z - unitSite i)))) := by
      rw [deposit_self_eq]; exact Finset.max'_mem _ _
    have hsum_nn : 0 ≤ ∑ u ∈ nbs z, |h u - h z| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    rcases Finset.mem_insert.mp hmem with h1 | h1
    · omega
    · rcases Finset.mem_image.mp h1 with ⟨i, -, hi⟩
      rcases max_choice (h (z + unitSite i)) (h (z - unitSite i)) with hc | hc
      · have hle := Finset.single_le_sum (f := fun u => |h u - h z|)
          (fun _ _ => abs_nonneg _) (mem_nbs_add z i)
        have habs : h (z + unitSite i) - h z ≤ |h (z + unitSite i) - h z| := le_abs_self _
        omega
      · have hle := Finset.single_le_sum (f := fun u => |h u - h z|)
          (fun _ _ => abs_nonneg _) (mem_nbs_sub z i)
        have habs : h (z - unitSite i) - h z ≤ |h (z - unitSite i) - h z| := le_abs_self _
        omega
  have hle_real : ((deposit h z z - h z : ℤ) : ℝ) ≤ ((1 + ∑ u ∈ nbs z, |h u - h z| : ℤ) : ℝ) := by
    exact_mod_cast hle_int
  push_cast at hle_real ⊢
  linarith

private lemma setMean_run_slope_shift {d : ℕ} (i0 : Fin d) (M : ℕ) (U : Finset (Site d))
    (t : ℝ) (z : Site d) :
    setMean t U (fun l => (run l (slope i0 M) z : ℝ)) =
      setMean t (U.image (· - z)) (fun l => (run l (slope i0 M) 0 : ℝ)) + (slope i0 M z : ℝ) := by
  have h1 : setMean t (U.image (· - z)) (fun l => (run l (slope i0 M) 0 : ℝ)) =
      setMean t U (fun l => (run l (slope i0 M) z : ℝ) - (slope i0 M z : ℝ)) := by
    rw [setMean_image_inj t U (· - z) (fun a b h => sub_left_inj.mp h)]
    refine setMean_congr t U fun l _ => ?_
    have hshift : run (l.map (· - z)) (slope i0 M) 0 = run l (slope i0 M) z - slope i0 M z := by
      have h2 := run_shift (l.map (· - z)) (slope i0 M) z 0
      have hmap : (l.map (· - z)).map (· + z) = l := by
        rw [List.map_map]
        simpa using List.map_id' (l := l) |> fun h => by
          conv_rhs => rw [← h]
          apply List.map_congr_left; intro x _; simp
      rw [hmap, zero_add] at h2
      have hfun : (fun u => slope i0 M (u + z)) = fun u => slope i0 M u + slope i0 M z := by
        funext u; simp [slope, mul_add]
      rw [hfun, run_add_const] at h2
      dsimp only at h2
      omega
    exact_mod_cast hshift
  rw [h1, setMean_sub (wordSummable_run_slope i0 M U t z)
    (wordSummable_of_bdd (t := t) U (abs_nonneg _) (fun _ => le_rfl)), setMean_const]
  ring

private lemma cesaro_edge_pos_bound {d : ℕ} {N : ℝ} (hN : 0 < N) (U : Finset (Site d))
    (i0 : Fin d) (M : ℕ) {z y : Site d} (hz : z ∈ U) (hy : y ∈ nbs z) :
    cesaroMean N U (fun l => max ((run l (slope i0 M) y : ℝ) - (run l (slope i0 M) z : ℝ)) 0) ≤
      expRate d M := by
  have hle := cesaroMean_le hN U
    (wordSummable_max_zero (wordSummable_sub (wordSummable_run_slope i0 M U N y)
      (wordSummable_run_slope i0 M U N z)))
    (wordSummable_deposit_diff i0 M U N z)
    (fun l _ => by
      have h1 := nb_le_deposit (run l (slope i0 M)) hy
      have h2 := le_deposit (run l (slope i0 M)) z z
      have h1r : (run l (slope i0 M) y : ℝ) - (run l (slope i0 M) z : ℝ) ≤
          ((deposit (run l (slope i0 M)) z z - run l (slope i0 M) z : ℤ) : ℝ) := by
        push_cast; exact_mod_cast (by omega : run l (slope i0 M) y - run l (slope i0 M) z ≤
          deposit (run l (slope i0 M)) z z - run l (slope i0 M) z)
      have h2r : (0 : ℝ) ≤ ((deposit (run l (slope i0 M)) z z - run l (slope i0 M) z : ℤ) : ℝ) := by
        exact_mod_cast (by omega : 0 ≤ deposit (run l (slope i0 M)) z z - run l (slope i0 M) z)
      exact max_le h1r h2r)
  rw [cesaro_grad_identity hN U i0 M hz, setMean_run_slope_shift i0 M U N z, add_sub_cancel_right] at hle
  have hmean := mean_le_real i0 M (U.image (· - z)) hN.le
  calc _ ≤ (1 / N) * (expRate d M * N) :=
        hle.trans (mul_le_mul_of_nonneg_left hmean (by positivity))
    _ = expRate d M := by field_simp

private lemma cesaro_edge_L1_bound {d : ℕ} {N : ℝ} (hN : 0 < N) (U : Finset (Site d))
    (i0 : Fin d) (M : ℕ) {x z : Site d} (hx : x ∈ U) (hz : z ∈ U)
    (hxz : x ∈ nbs z) (hzx : z ∈ nbs x) :
    cesaroMean N U (fun l => |(run l (slope i0 M) x : ℝ) - (run l (slope i0 M) z : ℝ)|) ≤
      2 * expRate d M := by
  have heq : (fun l => |(run l (slope i0 M) x : ℝ) - (run l (slope i0 M) z : ℝ)|) =
      fun l => max ((run l (slope i0 M) x : ℝ) - (run l (slope i0 M) z : ℝ)) 0 +
        max ((run l (slope i0 M) z : ℝ) - (run l (slope i0 M) x : ℝ)) 0 := by
    funext l
    rcases le_total (run l (slope i0 M) z : ℝ) (run l (slope i0 M) x : ℝ) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr h),
        max_eq_right (sub_nonpos.mpr h), add_zero]
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr h),
        max_eq_left (sub_nonneg.mpr h), zero_add, neg_sub]
  rw [heq, cesaroMean_add hN U
    (wordSummable_max_zero (wordSummable_sub (wordSummable_run_slope i0 M U N x) (wordSummable_run_slope i0 M U N z)))
    (wordSummable_max_zero (wordSummable_sub (wordSummable_run_slope i0 M U N z) (wordSummable_run_slope i0 M U N x)))]
  linarith [cesaro_edge_pos_bound hN U i0 M hz hxz, cesaro_edge_pos_bound hN U i0 M hx hzx]

private def l1Norm {d : ℕ} (x : Site d) : ℕ :=
  ∑ i : Fin d, (x i).natAbs

private lemma cesaro_site_L1_bound {d : ℕ} {N : ℝ} (hN : 0 < N) (i0 : Fin d) (M K : ℕ) :
    ∀ (k : ℕ) (x : Site d), l1Norm x = k → inBox K x →
      cesaroMean N (boxFinset d K) (fun l => |(pinned (run l (slope i0 M)) x : ℝ)|) ≤
        2 * expRate d M * (k : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro x hx _
    have hx0 : x = 0 := by
      funext i
      have h0 : (x i).natAbs = 0 := by
        have hle := Finset.single_le_sum (f := fun j : Fin d => (x j).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        unfold l1Norm at hx
        omega
      exact Int.natAbs_eq_zero.mp h0
    subst hx0
    have hzero : cesaroMean N (boxFinset d K) (fun l => |(pinned (run l (slope i0 M)) 0 : ℝ)|) = 0 := by
      unfold cesaroMean
      simp [pinned]
    rw [hzero]; simp
  | succ k ih =>
    intro x hx hbox
    have hne0 : ∃ i : Fin d, x i ≠ 0 := by
      by_contra hall
      push_neg at hall
      have : l1Norm x = 0 := Finset.sum_eq_zero fun i _ => by simp [hall i]
      omega
    rcases hne0 with ⟨i, hi⟩
    let x' : Site d := if 0 < x i then x - unitSite i else x + unitSite i
    have hx'_norm : l1Norm x' = k := by
      have hcoord : ∀ j : Fin d, (x' j).natAbs = if j = i then (x i).natAbs - 1 else (x j).natAbs := by
        intro j
        by_cases hji : j = i
        · subst hji
          simp only [x', ↓reduceIte]
          split_ifs with hpos
          · simp only [Pi.sub_apply, unitSite, ↓reduceIte]; omega
          · simp only [Pi.add_apply, unitSite, ↓reduceIte]; omega
        · simp only [x', hji, ↓reduceIte]
          split_ifs
          · simp only [Pi.sub_apply, unitSite, Ne.symm hji, ↓reduceIte, sub_zero]
          · simp only [Pi.add_apply, unitSite, Ne.symm hji, ↓reduceIte, add_zero]
      have hsum : l1Norm x' + 1 = l1Norm x := by
        unfold l1Norm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ (fun j => (x j).natAbs) (Finset.mem_univ i)]
        have hrest : ∑ j ∈ Finset.univ.erase i, (x' j).natAbs = ∑ j ∈ Finset.univ.erase i, (x j).natAbs :=
          Finset.sum_congr rfl fun j hj => by rw [hcoord j, if_neg (Finset.ne_of_mem_erase hj)]
        rw [hrest, hcoord i, if_pos rfl]
        have hpos : 1 ≤ (x i).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hi)
        omega
      omega
    have hx'_box : inBox K x' := by
      intro j
      have hxj := abs_le.mp (hbox j)
      by_cases hji : j = i
      · subst hji; simp only [x']
        split_ifs <;> simp only [Pi.sub_apply, Pi.add_apply, unitSite, ↓reduceIte] <;> rw [abs_le] <;> omega
      · simp only [x']
        split_ifs <;> simp only [Pi.sub_apply, Pi.add_apply, unitSite, Ne.symm hji, ↓reduceIte, sub_zero, add_zero] <;>
          exact hbox j
    have hx_nb : x ∈ nbs x' := by
      simp only [x']; split_ifs
      · simpa [sub_add_cancel] using mem_nbs_add (x - unitSite i) i
      · simpa [add_sub_cancel_right] using mem_nbs_sub (x + unitSite i) i
    have hx'_nb : x' ∈ nbs x := by
      simp only [x']; split_ifs
      · exact mem_nbs_sub x i
      · exact mem_nbs_add x i
    have htri : cesaroMean N (boxFinset d K) (fun l => |(pinned (run l (slope i0 M)) x : ℝ)|) ≤
        cesaroMean N (boxFinset d K) (fun l => |(run l (slope i0 M) x : ℝ) - (run l (slope i0 M) x' : ℝ)| +
          |(pinned (run l (slope i0 M)) x' : ℝ)|) := by
      refine cesaroMean_le hN (boxFinset d K) ?_ ?_ (fun l _ => ?_)
      · exact wordSummable_abs (by
          simpa [pinned, Int.cast_sub] using wordSummable_sub
            (wordSummable_run_slope i0 M (boxFinset d K) N x)
            (wordSummable_run_slope i0 M (boxFinset d K) N 0))
      · exact wordSummable_add
          (wordSummable_abs (wordSummable_sub (wordSummable_run_slope i0 M (boxFinset d K) N x)
            (wordSummable_run_slope i0 M (boxFinset d K) N x')))
          (wordSummable_abs (by
            simpa [pinned, Int.cast_sub] using wordSummable_sub
              (wordSummable_run_slope i0 M (boxFinset d K) N x')
              (wordSummable_run_slope i0 M (boxFinset d K) N 0)))
      · simp only [pinned, Int.cast_sub]
        calc |(run l (slope i0 M) x : ℝ) - (run l (slope i0 M) 0 : ℝ)|
            = |((run l (slope i0 M) x : ℝ) - (run l (slope i0 M) x' : ℝ)) +
                ((run l (slope i0 M) x' : ℝ) - (run l (slope i0 M) 0 : ℝ))| := by ring_nf
          _ ≤ _ := abs_add_le _ _
    rw [cesaroMean_add hN (boxFinset d K)
      (wordSummable_abs (wordSummable_sub (wordSummable_run_slope i0 M (boxFinset d K) N x)
        (wordSummable_run_slope i0 M (boxFinset d K) N x')))
      (wordSummable_abs (by
        simpa [pinned, Int.cast_sub] using wordSummable_sub
          (wordSummable_run_slope i0 M (boxFinset d K) N x')
          (wordSummable_run_slope i0 M (boxFinset d K) N 0)))] at htri
    have hedge := cesaro_edge_L1_bound hN (boxFinset d K) i0 M
      (mem_boxFinset_iff.mpr hbox) (mem_boxFinset_iff.mpr hx'_box) hx_nb hx'_nb
    have hih := ih x' hx'_norm hx'_box
    push_cast
    linarith

/-! ### Section 5.2: Richardson propagation speed c -/

private lemma wordSummable_spread {d : ℕ} (i0 : Fin d) (U : Finset (Site d)) (t : ℝ) (x : Site d) :
    WordSummable t U (fun l => (spreadRun l (slope i0 1) x : ℝ)) := by
  have h1 := wordSummable_run_slope i0 1 U t x
  have h2 := wordSummable_of_bdd (t := t) U (C := |(slope i0 1 x : ℝ)|) (abs_nonneg _) (fun _ => le_rfl)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) (h1.add h2)
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) (by positivity)
  set l := (List.ofFn w).map Subtype.val
  have hlo : (slope i0 1 x : ℝ) ≤ (spreadRun l (slope i0 1) x : ℝ) := by
    exact_mod_cast spreadRun_sublist_le (List.nil_sublist l) (slope i0 1) x
  have hhi : (spreadRun l (slope i0 1) x : ℝ) ≤ (run l (slope i0 1) x : ℝ) := by
    exact_mod_cast spreadRun_le_run l (fun _ => le_rfl) x
  have habs : |(spreadRun l (slope i0 1) x : ℝ)| ≤ |(run l (slope i0 1) x : ℝ)| + |(slope i0 1 x : ℝ)| := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (slope i0 1 x : ℝ), abs_nonneg (run l (slope i0 1) x : ℝ)]
    · linarith [le_abs_self (run l (slope i0 1) x : ℝ), abs_nonneg (slope i0 1 x : ℝ)]
  exact habs

private noncomputable def spreadBoxMean {d : ℕ} (i0 : Fin d) (n R : ℕ) : ℝ :=
  setMean (n : ℝ) (boxFinset d R) (fun l => (spreadRun l (slope i0 1) 0 : ℝ))

private lemma spreadBoxMean_zero {d : ℕ} (i0 : Fin d) (R : ℕ) :
    spreadBoxMean i0 0 R = 0 := by
  unfold spreadBoxMean setMean
  rw [tsum_eq_single 0]
  · simp [spreadRun, slope]
  · intro m hm; simp [hm]

private lemma spreadBoxMean_le {d : ℕ} (i0 : Fin d) (n R : ℕ) :
    spreadBoxMean i0 n R ≤ expRate d 1 * (n : ℝ) := by
  unfold spreadBoxMean
  have h1 := setMean_le (Nat.cast_nonneg n) (wordSummable_spread i0 (boxFinset d R) n 0)
    (wordSummable_run_slope i0 1 (boxFinset d R) n 0)
    (fun l _ => by exact_mod_cast spreadRun_le_run l (fun _ => le_rfl) 0)
  exact h1.trans (mean_le_real i0 1 (boxFinset d R) (Nat.cast_nonneg n))

private lemma setMean_mono_set {d : ℕ} {t : ℝ} (ht : 0 ≤ t) {U V : Finset (Site d)} (hUV : U ⊆ V)
    {f : List (Site d) → ℝ} (hsub : ∀ l₁ l₂, l₁.Sublist l₂ → f l₁ ≤ f l₂)
    (hfU : WordSummable t U f) (hfV : WordSummable t V f) :
    setMean t U f ≤ setMean t V f := by
  rw [← setMean_filter ht hUV hfU]
  exact setMean_le ht (wordSummable_filter ht hUV hfU) hfV fun l _ => hsub _ _ List.filter_sublist

private lemma summable_prod_of_antidiag {f : ℕ × ℕ → ℝ} (hnn : ∀ p, 0 ≤ f p)
    (hdiag : Summable fun k : ℕ => ∑ j ∈ Finset.range (k + 1), f (j, k - j)) :
    Summable f := by
  refine summable_of_sum_le hnn (c := ∑' k : ℕ, ∑ j ∈ Finset.range (k + 1), f (j, k - j)) fun F => ?_
  set M := F.sup (fun p => p.1 + p.2)
  let T : Finset (ℕ × ℕ) := (Finset.range (M + 1)).biUnion fun k =>
    (Finset.range (k + 1)).image fun j => (j, k - j)
  have hsub : F ⊆ T := fun p hp => Finset.mem_biUnion.mpr ⟨p.1 + p.2, Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.le_sup (f := fun p : ℕ × ℕ => p.1 + p.2) hp)),
    Finset.mem_image.mpr ⟨p.1, Finset.mem_range.mpr (by omega), by simp⟩⟩
  calc ∑ p ∈ F, f p
      ≤ ∑ p ∈ T, f p := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hnn _
    _ = ∑ k ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (k + 1), f (j, k - j) := by
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_image]; intro a _ b _ hab; exact (Prod.mk.inj hab).1
        · intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]
          intro p hpa hpb
          rcases Finset.mem_image.mp hpa with ⟨ja, hja, rfl⟩
          rcases Finset.mem_image.mp hpb with ⟨jb, hjb, heq⟩
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hja)
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjb)
          have := (Prod.mk.inj heq).1; have := (Prod.mk.inj heq).2; omega
    _ ≤ ∑' k : ℕ, ∑ j ∈ Finset.range (k + 1), f (j, k - j) :=
        hdiag.sum_le_tsum _ fun _ _ => Finset.sum_nonneg fun _ _ => hnn _

private lemma summable_tsum_fst {f : ℕ × ℕ → ℝ} (hnn : ∀ p, 0 ≤ f p) (hf : Summable f) :
    Summable fun j => ∑' k, f (j, k) := by
  refine summable_of_sum_le (fun _ => tsum_nonneg fun _ => hnn _) (c := ∑' p, f p) fun F => ?_
  have h1 : ∀ j, Summable fun k => f (j, k) := fun j => hf.prod_factor j
  rw [← Summable.tsum_finsetSum (fun j _ => h1 j)]
  have hsumF : Summable fun k => ∑ j ∈ F, f (j, k) :=
    summable_sum fun j _ => h1 j
  refine hsumF.tsum_le_of_sum_range_le ?_
  intro K
  calc ∑ k ∈ Finset.range K, ∑ j ∈ F, f (j, k)
      = ∑ p ∈ F ×ˢ Finset.range K, f p := by rw [Finset.sum_product_right]
    _ ≤ ∑' p, f p := hf.sum_le_tsum _ fun _ _ => hnn _

private lemma summable_tsum_snd {f : ℕ × ℕ → ℝ} (hnn : ∀ p, 0 ≤ f p) (hf : Summable f) :
    Summable fun k => ∑' j, f (j, k) :=
  summable_tsum_fst (fun p => hnn (p.2, p.1)) hf.prod_symm

private lemma setMean_comm_nonneg {d : ℕ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (U V : Finset (Site d)) {f : List (Site d) → List (Site d) → ℝ}
    (hnn : ∀ l₁ l₂, 0 ≤ f l₁ l₂)
    (hsum : Summable fun p : ℕ × ℕ => (s ^ p.1 / (p.1.factorial : ℝ)) * (t ^ p.2 / (p.2.factorial : ℝ)) *
      ∑ w₁ : Fin p.1 → U, ∑ w₂ : Fin p.2 → V,
        f ((List.ofFn w₁).map Subtype.val) ((List.ofFn w₂).map Subtype.val)) :
    setMean s U (fun l₁ => setMean t V (fun l₂ => f l₁ l₂)) =
      setMean t V (fun l₂ => setMean s U (fun l₁ => f l₁ l₂)) := by
  let G : ℕ × ℕ → ℝ := fun p => (s ^ p.1 / (p.1.factorial : ℝ)) * (t ^ p.2 / (p.2.factorial : ℝ)) *
    ∑ w₁ : Fin p.1 → U, ∑ w₂ : Fin p.2 → V,
      f ((List.ofFn w₁).map Subtype.val) ((List.ofFn w₂).map Subtype.val)
  have hLHS : setMean s U (fun l₁ => setMean t V (fun l₂ => f l₁ l₂)) =
      Real.exp (-(U.card : ℝ) * s) * Real.exp (-(V.card : ℝ) * t) * ∑' j : ℕ, ∑' k : ℕ, G (j, k) := by
    simp only [setMean]
    rw [mul_assoc]
    congr 1
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    by_cases hsj : s ^ j / (j.factorial : ℝ) = 0
    · simp only [G, hsj, zero_mul, tsum_zero, mul_zero]
    · have hpos : 0 < s ^ j / (j.factorial : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm hsj)
      have hinner : ∀ w₁ : Fin j → U, Summable fun k : ℕ =>
          t ^ k / (k.factorial : ℝ) * ∑ w₂ : Fin k → V,
            f ((List.ofFn w₁).map Subtype.val) ((List.ofFn w₂).map Subtype.val) := by
        intro w₁
        have hj := (hsum.comp_injective (fun (a b : ℕ) (h : (j, a) = (j, b)) => (Prod.mk.inj h).2)).mul_left
          (s ^ j / (j.factorial : ℝ))⁻¹
        refine Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hnn _ _))
          (fun k => ?_) hj
        have hrew : (s ^ j / (j.factorial : ℝ))⁻¹ *
            ((s ^ j / (j.factorial : ℝ)) * (t ^ k / (k.factorial : ℝ)) *
              ∑ w : Fin j → U, ∑ w₂ : Fin k → V, f ((List.ofFn w).map Subtype.val) ((List.ofFn w₂).map Subtype.val)) =
            (t ^ k / (k.factorial : ℝ)) *
              ∑ w : Fin j → U, ∑ w₂ : Fin k → V, f ((List.ofFn w).map Subtype.val) ((List.ofFn w₂).map Subtype.val) := by
          rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
        refine le_trans ?_ (le_of_eq hrew.symm)
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
          (f := fun w : Fin j → U => ∑ w₂ : Fin k → V,
            f ((List.ofFn w).map Subtype.val) ((List.ofFn w₂).map Subtype.val))
          (fun _ _ => Finset.sum_nonneg fun _ _ => hnn _ _) (Finset.mem_univ w₁)) (by positivity)
      simp only [G]
      have hmul : (fun k : ℕ => (s ^ j / (j.factorial : ℝ)) * (t ^ k / (k.factorial : ℝ)) *
          ∑ w₁ : Fin j → U, ∑ w₂ : Fin k → V,
            f ((List.ofFn w₁).map Subtype.val) ((List.ofFn w₂).map Subtype.val)) =
          fun k => (s ^ j / (j.factorial : ℝ)) * ∑ w₁ : Fin j → U, (t ^ k / (k.factorial : ℝ) * ∑ w₂ : Fin k → V,
            f ((List.ofFn w₁).map Subtype.val) ((List.ofFn w₂).map Subtype.val)) := by
        ext k
        rw [mul_assoc, Finset.mul_sum]
      rw [hmul, tsum_mul_left, Summable.tsum_finsetSum fun w₁ _ => hinner w₁]
      have hpull : (∑ w₁ : Fin j → U, Real.exp (-(V.card : ℝ) * t) *
          ∑' k : ℕ, t ^ k / (k.factorial : ℝ) * ∑ w₂ : Fin k → V,
            f ((List.ofFn w₁).map Subtype.val) ((List.ofFn w₂).map Subtype.val)) =
          Real.exp (-(V.card : ℝ) * t) * ∑ w₁ : Fin j → U, ∑' k : ℕ, t ^ k / (k.factorial : ℝ) *
            ∑ w₂ : Fin k → V, f ((List.ofFn w₁).map Subtype.val) ((List.ofFn w₂).map Subtype.val) :=
        (Finset.mul_sum _ _ _).symm
      rw [hpull]; ring
  have hRHS : setMean t V (fun l₂ => setMean s U (fun l₁ => f l₁ l₂)) =
      Real.exp (-(U.card : ℝ) * s) * Real.exp (-(V.card : ℝ) * t) * ∑' k : ℕ, ∑' j : ℕ, G (j, k) := by
    simp only [setMean]
    rw [mul_comm (Real.exp (-(U.card : ℝ) * s)) (Real.exp (-(V.card : ℝ) * t)), mul_assoc]
    congr 1
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    by_cases htk : t ^ k / (k.factorial : ℝ) = 0
    · simp only [G, htk, mul_zero, zero_mul, tsum_zero]
    · have hpos : 0 < t ^ k / (k.factorial : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm htk)
      have hinner : ∀ w₂ : Fin k → V, Summable fun j : ℕ =>
          s ^ j / (j.factorial : ℝ) * ∑ w₁ : Fin j → U,
            f ((List.ofFn w₁).map Subtype.val) ((List.ofFn w₂).map Subtype.val) := by
        intro w₂
        have hk := (hsum.comp_injective (fun (a b : ℕ) (h : (a, k) = (b, k)) => (Prod.mk.inj h).1)).mul_left
          (t ^ k / (k.factorial : ℝ))⁻¹
        refine Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hnn _ _))
          (fun j => ?_) hk
        have hrew : (t ^ k / (k.factorial : ℝ))⁻¹ *
            ((s ^ j / (j.factorial : ℝ)) * (t ^ k / (k.factorial : ℝ)) *
              ∑ w₁ : Fin j → U, ∑ w : Fin k → V, f ((List.ofFn w₁).map Subtype.val) ((List.ofFn w).map Subtype.val)) =
            (s ^ j / (j.factorial : ℝ)) *
              ∑ w : Fin k → V, ∑ w₁ : Fin j → U, f ((List.ofFn w₁).map Subtype.val) ((List.ofFn w).map Subtype.val) := by
          rw [Finset.sum_comm, mul_comm (s ^ j / (j.factorial : ℝ)) (t ^ k / (k.factorial : ℝ)),
            ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
        refine le_trans ?_ (le_of_eq hrew.symm)
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
          (f := fun w : Fin k → V => ∑ w₁ : Fin j → U,
            f ((List.ofFn w₁).map Subtype.val) ((List.ofFn w).map Subtype.val))
          (fun _ _ => Finset.sum_nonneg fun _ _ => hnn _ _) (Finset.mem_univ w₂)) (by positivity)
      simp only [G]
      have hmul2 : (fun j : ℕ => (s ^ j / (j.factorial : ℝ)) * (t ^ k / (k.factorial : ℝ)) *
          ∑ w₁ : Fin j → U, ∑ w₂ : Fin k → V,
            f ((List.ofFn w₁).map Subtype.val) ((List.ofFn w₂).map Subtype.val)) =
          fun j => (t ^ k / (k.factorial : ℝ)) * ∑ w₂ : Fin k → V, (s ^ j / (j.factorial : ℝ) *
            ∑ w₁ : Fin j → U, f ((List.ofFn w₁).map Subtype.val) ((List.ofFn w₂).map Subtype.val)) := by
        ext j
        rw [Finset.sum_comm, mul_comm (s ^ j / (j.factorial : ℝ)) (t ^ k / (k.factorial : ℝ)),
          mul_assoc, Finset.mul_sum]
      rw [hmul2, tsum_mul_left, Summable.tsum_finsetSum fun w₂ _ => hinner w₂]
      have hpull : (∑ w₂ : Fin k → V, Real.exp (-(U.card : ℝ) * s) *
          ∑' j : ℕ, s ^ j / (j.factorial : ℝ) * ∑ w₁ : Fin j → U,
            f ((List.ofFn w₁).map Subtype.val) ((List.ofFn w₂).map Subtype.val)) =
          Real.exp (-(U.card : ℝ) * s) * ∑ w₂ : Fin k → V, ∑' j : ℕ, s ^ j / (j.factorial : ℝ) *
            ∑ w₁ : Fin j → U, f ((List.ofFn w₁).map Subtype.val) ((List.ofFn w₂).map Subtype.val) :=
        (Finset.mul_sum _ _ _).symm
      rw [hpull]; ring
  have hcomm : (∑' j : ℕ, ∑' k : ℕ, G (j, k)) = ∑' k : ℕ, ∑' j : ℕ, G (j, k) :=
    (Summable.tsum_comm (f := fun j k => G (j, k)) hsum).symm
  rw [hLHS, hRHS, hcomm]

private lemma spreadRun_in_box_exists {d S : ℕ} (l : List (Site d))
    (hl : ∀ u ∈ l, inBox S u) (r : Heights d) (y : Site d) (hy : inBox (S + 1) y) :
    ∃ u ∈ boxFinset d (S + 1), spreadRun l r y ≤ r u := by
  induction l generalizing r with
  | nil => exact ⟨y, mem_boxFinset_iff.mpr hy, le_rfl⟩
  | cons w l ih =>
    obtain ⟨u, hu, hle⟩ := ih (fun a ha => hl a (by simp [ha])) (spread r w)
    by_cases huw : u = w
    · subst huw
      have hw : inBox S u := hl u (by simp)
      have hmem : spread r u u ∈ (nbs u).image r := by
        rw [spread_self_eq]; exact Finset.max'_mem _ _
      rcases Finset.mem_image.mp hmem with ⟨v', hv', heq⟩
      exact ⟨v', mem_boxFinset_iff.mpr (nb_inBox hw hv'), hle.trans (le_of_eq heq.symm)⟩
    · rw [spread_ne r huw] at hle
      exact ⟨u, hu, hle⟩

private lemma wordSummable_spread_append_right {d : ℕ} (i0 : Fin d) (U : Finset (Site d))
    (m S : ℕ) (l₂ : List (Site d)) (hl₂ : ∀ u ∈ l₂, u ∈ boxFinset d S) :
    WordSummable (m : ℝ) U (fun l₁ => (spreadRun (l₁ ++ l₂) (slope i0 1) 0 : ℝ)) := by
  have hsum_box : WordSummable (m : ℝ) U
      (fun l₁ => ∑ u ∈ boxFinset d (S + 1), |(spreadRun l₁ (slope i0 1) u : ℝ)|) := by
    induction (boxFinset d (S + 1)) using Finset.induction_on with
    | empty => simpa using wordSummable_of_bdd (t := (m : ℝ)) U le_rfl (fun _ => by simp)
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact wordSummable_add (wordSummable_abs (wordSummable_spread i0 U m a)) ih
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hsum_box
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) (by positivity)
  set l₁ := (List.ofFn w).map Subtype.val
  have hnn : (0 : ℝ) ≤ (spreadRun (l₁ ++ l₂) (slope i0 1) 0 : ℝ) := by
    have := spreadRun_sublist_le (List.nil_sublist (l₁ ++ l₂)) (slope i0 1) 0
    simp only [spreadRun, List.foldl_nil, slope, Pi.zero_apply, mul_zero] at this
    exact_mod_cast this
  rw [abs_of_nonneg hnn, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  have h1 : spreadRun (l₁ ++ l₂) (slope i0 1) 0 = spreadRun l₂ (spreadRun l₁ (slope i0 1)) 0 := by
    simp [spreadRun, List.foldl_append]
  rw [h1]
  obtain ⟨u, hu, hle⟩ := spreadRun_in_box_exists l₂ (fun a ha => mem_boxFinset_iff.mp (hl₂ a ha))
    (spreadRun l₁ (slope i0 1)) 0 (fun i => by simp only [Pi.zero_apply, abs_zero]; positivity)
  exact (by exact_mod_cast hle : (spreadRun l₂ (spreadRun l₁ (slope i0 1)) 0 : ℝ) ≤
      (spreadRun l₁ (slope i0 1) u : ℝ)).trans
    ((le_abs_self _).trans (Finset.single_le_sum (f := fun a => |(spreadRun l₁ (slope i0 1) a : ℝ)|)
      (fun _ _ => abs_nonneg _) hu))

private lemma spreadBoxMean_superadd_point {d : ℕ} (i0 : Fin d) (m R S : ℕ)
    (l₂ : List (Site d)) (hl₂ : ∀ u ∈ l₂, u ∈ boxFinset d S) :
    spreadBoxMean i0 m R + (spreadRun l₂ (slope i0 1) 0 : ℝ) ≤
      setMean (m : ℝ) (boxFinset d (R + S + 1))
        (fun l₁ => (spreadRun (l₁ ++ l₂) (slope i0 1) 0 : ℝ)) := by
  set U := boxFinset d (R + S + 1)
  set z := argSpread i0 l₂ 0
  have hzbox : inBox (S + 1) z :=
    argSpread_inBox i0 l₂ (fun u hu => mem_boxFinset_iff.mp (hl₂ u hu)) 0
      (fun i => by simp only [Pi.zero_apply, abs_zero]; positivity)
  have hshift_sub : (boxFinset d R).image (· + z) ⊆ U := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rw [mem_boxFinset_iff] at hx ⊢
    intro i
    have hxi := abs_le.mp (hx i)
    have hzi := abs_le.mp (hzbox i)
    rw [abs_le]; simp only [Pi.add_apply]; omega
  have hstep_a : spreadBoxMean i0 m R + (spreadRun l₂ (slope i0 1) 0 : ℝ) =
      setMean (m : ℝ) ((boxFinset d R).image (· + z)) (fun l₁ => (spreadRun l₁ (slope i0 1) z : ℝ)) := by
    rw [setMean_image_inj (m : ℝ) (boxFinset d R) (· + z) (fun a b h => add_right_cancel h)]
    have hcongr : setMean (m : ℝ) (boxFinset d R) (fun l₁ => (spreadRun (l₁.map (· + z)) (slope i0 1) z : ℝ)) =
        setMean (m : ℝ) (boxFinset d R) (fun l₁ => (spreadRun l₁ (slope i0 1) 0 : ℝ) + (z i0 : ℝ)) := by
      refine setMean_congr (m : ℝ) (boxFinset d R) fun l₁ _ => ?_
      have h1 := spreadRun_shift l₁ (slope i0 1) z 0
      rw [zero_add] at h1
      have hfun : (fun u => slope i0 1 (u + z)) = fun u => slope i0 1 u + z i0 := by
        funext u; simp [slope]
      rw [h1, hfun, spreadRun_add_const]; push_cast; rfl
    rw [hcongr, setMean_add (wordSummable_spread i0 (boxFinset d R) m 0)
      (wordSummable_of_bdd (t := (m : ℝ)) (boxFinset d R) (abs_nonneg _) (fun _ => le_rfl)),
      setMean_const]
    have hslope1 : slope i0 1 = fun y => y i0 := by funext y; simp [slope]
    have hcoord : z i0 = spreadRun l₂ (slope i0 1) 0 := by
      rw [hslope1]; exact argSpread_coord i0 l₂ 0
    rw [hcoord]; rfl
  rw [hstep_a]
  exact setMean_mono_set (Nat.cast_nonneg m) hshift_sub
    (fun a b hab => by exact_mod_cast spreadRun_sublist_le hab (slope i0 1) z)
    (wordSummable_spread i0 _ m z) (wordSummable_spread i0 U m z) |> fun h1 =>
    h1.trans (setMean_le (Nat.cast_nonneg m) (wordSummable_spread i0 U m z)
      (wordSummable_spread_append_right i0 U m S l₂ hl₂) fun l₁ _ => by
        have h2 : spreadRun l₁ (slope i0 1) z ≤ spreadRun l₂ (spreadRun l₁ (slope i0 1)) 0 :=
          le_spreadRun_argSpread i0 l₂ (spreadRun l₁ (slope i0 1)) 0
        have h3 : spreadRun l₂ (spreadRun l₁ (slope i0 1)) 0 = spreadRun (l₁ ++ l₂) (slope i0 1) 0 := by
          simp [spreadRun, List.foldl_append]
        exact_mod_cast (h2.trans h3.le))

private lemma spreadBoxMean_superadd {d : ℕ} (i0 : Fin d) (m n R S : ℕ) :
    spreadBoxMean i0 m R + spreadBoxMean i0 n S ≤ spreadBoxMean i0 (m + n) (R + S + 1) := by
  set U := boxFinset d (R + S + 1)
  have hSsub : boxFinset d S ⊆ U := boxFinset_mono (by omega)
  have hadd : spreadBoxMean i0 (m + n) (R + S + 1) =
      setMean (m : ℝ) U (fun l₁ => setMean (n : ℝ) U (fun l₂ => (spreadRun (l₁ ++ l₂) (slope i0 1) 0 : ℝ))) := by
    unfold spreadBoxMean
    rw [Nat.cast_add]
    exact setMean_add_time (Nat.cast_nonneg m) (Nat.cast_nonneg n) U
      (wordSummable_spread i0 U (m + n) 0)
  rw [hadd]
  have hnn : ∀ l₁ l₂ : List (Site d), (0 : ℝ) ≤ (spreadRun (l₁ ++ l₂) (slope i0 1) 0 : ℝ) := fun l₁ l₂ => by
    have := spreadRun_sublist_le (List.nil_sublist (l₁ ++ l₂)) (slope i0 1) 0
    simp only [spreadRun, List.foldl_nil, slope, Pi.zero_apply, mul_zero] at this
    exact_mod_cast this
  have hUU : Summable fun p : ℕ × ℕ =>
      ((m : ℝ) ^ p.1 / (p.1.factorial : ℝ)) * ((n : ℝ) ^ p.2 / (p.2.factorial : ℝ)) *
      ∑ w₁ : Fin p.1 → U, ∑ w₂ : Fin p.2 → U,
        (spreadRun (((List.ofFn w₁).map Subtype.val) ++ ((List.ofFn w₂).map Subtype.val)) (slope i0 1) 0 : ℝ) := by
    refine summable_prod_of_antidiag
      (fun _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hnn _ _)) ?_
    have hws := wordSummable_spread i0 U ((m : ℝ) + (n : ℝ)) 0
    refine hws.congr fun k => ?_
    rw [abs_of_nonneg (by positivity), binom_div_factorial (m : ℝ) (n : ℝ) k, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [sum_append_words_le U (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) (fun l => |(spreadRun l (slope i0 1) 0 : ℝ)|)]
    congr 1; refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ =>
      abs_of_nonneg (hnn _ _)
  have hdbl : Summable fun p : ℕ × ℕ =>
      ((m : ℝ) ^ p.1 / (p.1.factorial : ℝ)) * ((n : ℝ) ^ p.2 / (p.2.factorial : ℝ)) *
      ∑ w₁ : Fin p.1 → U, ∑ w₂ : Fin p.2 → boxFinset d S,
        (spreadRun (((List.ofFn w₁).map Subtype.val) ++ ((List.ofFn w₂).map Subtype.val)) (slope i0 1) 0 : ℝ) := by
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hnn _ _)) (fun p => ?_) hUU
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w₁ _ => ?_) (by positivity)
    let inj : (Fin p.2 → boxFinset d S) ↪ (Fin p.2 → U) :=
      ⟨fun w i => ⟨(w i).1, hSsub (w i).2⟩, fun a b h => funext fun i => Subtype.ext (by
        have hi : (⟨(a i).1, hSsub (a i).2⟩ : U) = ⟨(b i).1, hSsub (b i).2⟩ := congrFun h i
        exact Subtype.mk.inj hi)⟩
    have heq : ∀ w₂ : Fin p.2 → boxFinset d S,
        (List.ofFn (inj w₂)).map Subtype.val = (List.ofFn w₂).map Subtype.val := by
      intro w₂; simp [inj, List.map_ofFn]; rfl
    calc ∑ w₂ : Fin p.2 → boxFinset d S,
          (spreadRun (((List.ofFn w₁).map Subtype.val) ++ ((List.ofFn w₂).map Subtype.val)) (slope i0 1) 0 : ℝ)
        = ∑ w₂ ∈ Finset.univ.map inj,
          (spreadRun (((List.ofFn w₁).map Subtype.val) ++ ((List.ofFn w₂).map Subtype.val)) (slope i0 1) 0 : ℝ) := by
          rw [Finset.sum_map]; refine Finset.sum_congr rfl fun w₂ _ => by rw [heq w₂]
      _ ≤ ∑ w₂ : Fin p.2 → U,
          (spreadRun (((List.ofFn w₁).map Subtype.val) ++ ((List.ofFn w₂).map Subtype.val)) (slope i0 1) 0 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hnn _ _
  have hstep1 : setMean (m : ℝ) U (fun l₁ => setMean (n : ℝ) (boxFinset d S)
      (fun l₂ => (spreadRun (l₁ ++ l₂) (slope i0 1) 0 : ℝ))) ≤
      setMean (m : ℝ) U (fun l₁ => setMean (n : ℝ) U
        (fun l₂ => (spreadRun (l₁ ++ l₂) (slope i0 1) 0 : ℝ))) := by
    have hws_inner : ∀ l₁ : List (Site d), WordSummable (n : ℝ) U
        (fun l₂ => (spreadRun (l₁ ++ l₂) (slope i0 1) 0 : ℝ)) := by
      intro l₁
      have hmax : ∃ C : ℤ, ∀ x, spreadRun l₁ (slope i0 1) x ≤ slope i0 1 x + C := by
        refine ⟨(l₁.length : ℤ), ?_⟩
        have hstep : ∀ (l : List (Site d)) (r : Heights d) (C : ℤ),
            (∀ x, r x ≤ x i0 + C) → ∀ x, spreadRun l r x ≤ x i0 + (C + l.length) := by
          intro l; induction l with
          | nil => intro r C hr x; simpa [spreadRun] using hr x
          | cons z l ih =>
            intro r C hr x
            have h1 : ∀ y, spread r z y ≤ y i0 + (C + 1) := by
              intro y
              by_cases hyz : y = z
              · subst hyz; rw [spread_le_iff]; intro u hu
                rcases mem_nbs_iff.mp hu with hEq | ⟨i, hEq | hEq⟩
                · rw [hEq]; have := hr y; omega
                · rw [hEq]; have hru := hr (y + unitSite i); simp only [Pi.add_apply, unitSite] at hru; split_ifs at hru <;> omega
                · rw [hEq]; have hru := hr (y - unitSite i); simp only [Pi.sub_apply, unitSite] at hru; split_ifs at hru <;> omega
              · rw [spread_ne r hyz]; have := hr y; omega
            have := ih (spread r z) (C + 1) h1 x
            simp only [spreadRun, List.foldl_cons, List.length_cons] at this ⊢
            omega
        intro x; simpa [slope] using hstep l₁ (slope i0 1) 0 (fun y => by simp [slope]) x
      rcases hmax with ⟨C, hC⟩
      have hbd := (wordSummable_spread i0 U n 0).add
        (wordSummable_of_bdd (t := (n : ℝ)) U (C := |(C : ℝ)|) (abs_nonneg _) (fun _ => le_rfl))
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hbd
      dsimp only
      rw [← mul_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) (by positivity)
      set l₂ := (List.ofFn w).map Subtype.val
      have hle : spreadRun (l₁ ++ l₂) (slope i0 1) 0 ≤ spreadRun l₂ (slope i0 1) 0 + C := by
        have h1 : spreadRun (l₁ ++ l₂) (slope i0 1) 0 = spreadRun l₂ (spreadRun l₁ (slope i0 1)) 0 := by
          simp [spreadRun, List.foldl_append]
        rw [h1]
        have h2 := spreadRun_mono l₂ hC 0
        rwa [spreadRun_add_const] at h2
      have hler : (spreadRun (l₁ ++ l₂) (slope i0 1) 0 : ℝ) ≤ (spreadRun l₂ (slope i0 1) 0 : ℝ) + (C : ℝ) := by
        exact_mod_cast hle
      rw [abs_of_nonneg (hnn l₁ l₂)]
      linarith [le_abs_self (spreadRun l₂ (slope i0 1) 0 : ℝ), le_abs_self (C : ℝ)]
    have hws_innerS : ∀ l₁ : List (Site d), WordSummable (n : ℝ) (boxFinset d S)
        (fun l₂ => (spreadRun (l₁ ++ l₂) (slope i0 1) 0 : ℝ)) := by
      intro l₁
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) (hws_inner l₁)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      let inj : (Fin k → boxFinset d S) ↪ (Fin k → U) :=
        ⟨fun w i => ⟨(w i).1, hSsub (w i).2⟩, fun a b h => funext fun i => Subtype.ext (by
          have hi : (⟨(a i).1, hSsub (a i).2⟩ : U) = ⟨(b i).1, hSsub (b i).2⟩ := congrFun h i
          exact Subtype.mk.inj hi)⟩
      have heq : ∀ w : Fin k → boxFinset d S, (List.ofFn (inj w)).map Subtype.val = (List.ofFn w).map Subtype.val := by
        intro w; simp [inj, List.map_ofFn]; rfl
      calc ∑ w : Fin k → boxFinset d S, |(spreadRun (l₁ ++ (List.ofFn w).map Subtype.val) (slope i0 1) 0 : ℝ)|
          = ∑ w ∈ Finset.univ.map inj, |(spreadRun (l₁ ++ (List.ofFn w).map Subtype.val) (slope i0 1) 0 : ℝ)| := by
            rw [Finset.sum_map]; refine Finset.sum_congr rfl fun w _ => by rw [heq w]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
    have hpt : ∀ l₁ : List (Site d),
        setMean (n : ℝ) (boxFinset d S) (fun l₂ => (spreadRun (l₁ ++ l₂) (slope i0 1) 0 : ℝ)) ≤
        setMean (n : ℝ) U (fun l₂ => (spreadRun (l₁ ++ l₂) (slope i0 1) 0 : ℝ)) :=
      fun l₁ => setMean_mono_set (Nat.cast_nonneg n) hSsub
        (fun a b hab => by exact_mod_cast spreadRun_sublist_le (List.Sublist.append (List.Sublist.refl l₁) hab) (slope i0 1) 0)
        (hws_innerS l₁) (hws_inner l₁)
    set F1 : List (Site d) → ℝ := fun l₁ =>
      setMean (n : ℝ) (boxFinset d S) (fun l₂ => (spreadRun (l₁ ++ l₂) (slope i0 1) 0 : ℝ))
    set F2 : List (Site d) → ℝ := fun l₁ =>
      setMean (n : ℝ) U (fun l₂ => (spreadRun (l₁ ++ l₂) (slope i0 1) 0 : ℝ))
    have hwsF1 : WordSummable (m : ℝ) U F1 := by
      unfold WordSummable
      simp_rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
      have houter := (summable_tsum_fst (fun _ => mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hnn _ _)) hdbl).mul_left
        (Real.exp (-((boxFinset d S).card : ℝ) * (n : ℝ)))
      refine houter.congr fun j => ?_
      have habsF1 : ∀ w₁ : Fin j → U, |F1 ((List.ofFn w₁).map Subtype.val)| = F1 ((List.ofFn w₁).map Subtype.val) :=
        fun w₁ => abs_of_nonneg (setMean_nonneg (Nat.cast_nonneg n) _ fun _ => hnn _ _)
      simp_rw [habsF1]
      simp only [F1, setMean]
      by_cases hmj : (m : ℝ) ^ j / (j.factorial : ℝ) = 0
      · simp [hmj]
      · have hin : ∀ w₁ : Fin j → U, Summable fun k : ℕ =>
            (n : ℝ) ^ k / (k.factorial : ℝ) * ∑ w₂ : Fin k → boxFinset d S,
              (spreadRun (((List.ofFn w₁).map Subtype.val) ++ ((List.ofFn w₂).map Subtype.val)) (slope i0 1) 0 : ℝ) :=
          fun w₁ => (hws_innerS ((List.ofFn w₁).map Subtype.val)).summable
        have hmul : (fun k : ℕ => ((m : ℝ) ^ j / (j.factorial : ℝ)) * ((n : ℝ) ^ k / (k.factorial : ℝ)) *
            ∑ w₁ : Fin j → U, ∑ w₂ : Fin k → boxFinset d S,
              (spreadRun (((List.ofFn w₁).map Subtype.val) ++ ((List.ofFn w₂).map Subtype.val)) (slope i0 1) 0 : ℝ)) =
            fun k => ((m : ℝ) ^ j / (j.factorial : ℝ)) * ∑ w₁ : Fin j → U, ((n : ℝ) ^ k / (k.factorial : ℝ) * ∑ w₂ : Fin k → boxFinset d S,
              (spreadRun (((List.ofFn w₁).map Subtype.val) ++ ((List.ofFn w₂).map Subtype.val)) (slope i0 1) 0 : ℝ)) := by
          ext k
          rw [mul_assoc, Finset.mul_sum]
        rw [hmul, tsum_mul_left, Summable.tsum_finsetSum fun w₁ _ => hin w₁]
        have hpull : (∑ w₁ : Fin j → U, Real.exp (-((boxFinset d S).card : ℝ) * (n : ℝ)) *
            ∑' k : ℕ, (n : ℝ) ^ k / (k.factorial : ℝ) * ∑ w₂ : Fin k → boxFinset d S,
              (spreadRun (((List.ofFn w₁).map Subtype.val) ++ ((List.ofFn w₂).map Subtype.val)) (slope i0 1) 0 : ℝ)) =
            Real.exp (-((boxFinset d S).card : ℝ) * (n : ℝ)) * ∑ w₁ : Fin j → U,
              ∑' k : ℕ, (n : ℝ) ^ k / (k.factorial : ℝ) * ∑ w₂ : Fin k → boxFinset d S,
                (spreadRun (((List.ofFn w₁).map Subtype.val) ++ ((List.ofFn w₂).map Subtype.val)) (slope i0 1) 0 : ℝ) :=
          (Finset.mul_sum _ _ _).symm
        rw [hpull]; ring
    have hwsF2 : WordSummable (m : ℝ) U F2 := by
      unfold WordSummable
      simp_rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
      have houter := (summable_tsum_fst (fun _ => mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hnn _ _)) hUU).mul_left
        (Real.exp (-(U.card : ℝ) * (n : ℝ)))
      refine houter.congr fun j => ?_
      have habsF2 : ∀ w₁ : Fin j → U, |F2 ((List.ofFn w₁).map Subtype.val)| = F2 ((List.ofFn w₁).map Subtype.val) :=
        fun w₁ => abs_of_nonneg (setMean_nonneg (Nat.cast_nonneg n) _ fun _ => hnn _ _)
      simp_rw [habsF2]
      simp only [F2, setMean]
      by_cases hmj : (m : ℝ) ^ j / (j.factorial : ℝ) = 0
      · simp [hmj]
      · have hin : ∀ w₁ : Fin j → U, Summable fun k : ℕ =>
            (n : ℝ) ^ k / (k.factorial : ℝ) * ∑ w₂ : Fin k → U,
              (spreadRun (((List.ofFn w₁).map Subtype.val) ++ ((List.ofFn w₂).map Subtype.val)) (slope i0 1) 0 : ℝ) :=
          fun w₁ => (hws_inner ((List.ofFn w₁).map Subtype.val)).summable
        have hmul : (fun k : ℕ => ((m : ℝ) ^ j / (j.factorial : ℝ)) * ((n : ℝ) ^ k / (k.factorial : ℝ)) *
            ∑ w₁ : Fin j → U, ∑ w₂ : Fin k → U,
              (spreadRun (((List.ofFn w₁).map Subtype.val) ++ ((List.ofFn w₂).map Subtype.val)) (slope i0 1) 0 : ℝ)) =
            fun k => ((m : ℝ) ^ j / (j.factorial : ℝ)) * ∑ w₁ : Fin j → U, ((n : ℝ) ^ k / (k.factorial : ℝ) * ∑ w₂ : Fin k → U,
              (spreadRun (((List.ofFn w₁).map Subtype.val) ++ ((List.ofFn w₂).map Subtype.val)) (slope i0 1) 0 : ℝ)) := by
          ext k
          rw [mul_assoc, Finset.mul_sum]
        rw [hmul, tsum_mul_left, Summable.tsum_finsetSum fun w₁ _ => hin w₁]
        have hpull : (∑ w₁ : Fin j → U, Real.exp (-(U.card : ℝ) * (n : ℝ)) *
            ∑' k : ℕ, (n : ℝ) ^ k / (k.factorial : ℝ) * ∑ w₂ : Fin k → U,
              (spreadRun (((List.ofFn w₁).map Subtype.val) ++ ((List.ofFn w₂).map Subtype.val)) (slope i0 1) 0 : ℝ)) =
            Real.exp (-(U.card : ℝ) * (n : ℝ)) * ∑ w₁ : Fin j → U,
              ∑' k : ℕ, (n : ℝ) ^ k / (k.factorial : ℝ) * ∑ w₂ : Fin k → U,
                (spreadRun (((List.ofFn w₁).map Subtype.val) ++ ((List.ofFn w₂).map Subtype.val)) (slope i0 1) 0 : ℝ) :=
          (Finset.mul_sum _ _ _).symm
        rw [hpull]; ring
    exact setMean_le (Nat.cast_nonneg m) hwsF1 hwsF2 fun l₁ _ => hpt l₁
  refine le_trans ?_ hstep1
  rw [setMean_comm_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n) U (boxFinset d S) hnn hdbl]
  have hws_lhs : WordSummable (n : ℝ) (boxFinset d S)
      (fun l₂ => spreadBoxMean i0 m R + (spreadRun l₂ (slope i0 1) 0 : ℝ)) :=
    wordSummable_add (wordSummable_of_bdd (t := (n : ℝ)) (boxFinset d S) (abs_nonneg _) (fun _ => le_rfl))
      (wordSummable_spread i0 (boxFinset d S) n 0)
  have hws_rhs : WordSummable (n : ℝ) (boxFinset d S)
      (fun l₂ => setMean (m : ℝ) U (fun l₁ => (spreadRun (l₁ ++ l₂) (slope i0 1) 0 : ℝ))) := by
    unfold WordSummable
    simp_rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    have houter := (summable_tsum_snd (fun _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hnn _ _)) hdbl).mul_left
      (Real.exp (-(U.card : ℝ) * (m : ℝ)))
    refine houter.congr fun k => ?_
    simp only [setMean]
    have hnn_inner : ∀ w₂ : Fin k → boxFinset d S,
        |Real.exp (-(U.card : ℝ) * (m : ℝ)) * ∑' j : ℕ, (m : ℝ) ^ j / (j.factorial : ℝ) *
          ∑ w₁ : Fin j → U, (spreadRun (((List.ofFn w₁).map Subtype.val) ++ ((List.ofFn w₂).map Subtype.val)) (slope i0 1) 0 : ℝ)| =
        Real.exp (-(U.card : ℝ) * (m : ℝ)) * ∑' j : ℕ, (m : ℝ) ^ j / (j.factorial : ℝ) *
          ∑ w₁ : Fin j → U, (spreadRun (((List.ofFn w₁).map Subtype.val) ++ ((List.ofFn w₂).map Subtype.val)) (slope i0 1) 0 : ℝ) := by
      intro w₂
      exact abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun j =>
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hnn _ _)))
    simp_rw [hnn_inner]
    by_cases hnk : (n : ℝ) ^ k / (k.factorial : ℝ) = 0
    · simp only [hnk, zero_mul, mul_zero, tsum_zero]
    · have hpos : 0 < (n : ℝ) ^ k / (k.factorial : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm hnk)
      have hin : ∀ w₂ : Fin k → boxFinset d S, Summable fun j : ℕ =>
          (m : ℝ) ^ j / (j.factorial : ℝ) * ∑ w₁ : Fin j → U,
            (spreadRun (((List.ofFn w₁).map Subtype.val) ++ ((List.ofFn w₂).map Subtype.val)) (slope i0 1) 0 : ℝ) := by
        intro w₂
        have hk := (hdbl.comp_injective (fun (a b : ℕ) (h : (a, k) = (b, k)) => (Prod.mk.inj h).1)).mul_left
          ((n : ℝ) ^ k / (k.factorial : ℝ))⁻¹
        refine Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hnn _ _))
          (fun j => ?_) hk
        have hrew : ((n : ℝ) ^ k / (k.factorial : ℝ))⁻¹ *
            (((m : ℝ) ^ j / (j.factorial : ℝ)) * ((n : ℝ) ^ k / (k.factorial : ℝ)) *
              ∑ w₁ : Fin j → U, ∑ w : Fin k → boxFinset d S,
                (spreadRun (((List.ofFn w₁).map Subtype.val) ++ ((List.ofFn w).map Subtype.val)) (slope i0 1) 0 : ℝ)) =
            ((m : ℝ) ^ j / (j.factorial : ℝ)) *
              ∑ w : Fin k → boxFinset d S, ∑ w₁ : Fin j → U,
                (spreadRun (((List.ofFn w₁).map Subtype.val) ++ ((List.ofFn w).map Subtype.val)) (slope i0 1) 0 : ℝ) := by
          rw [Finset.sum_comm, mul_comm ((m : ℝ) ^ j / (j.factorial : ℝ)) ((n : ℝ) ^ k / (k.factorial : ℝ)),
            ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
        refine le_trans ?_ (le_of_eq hrew.symm)
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
          (f := fun w : Fin k → boxFinset d S => ∑ w₁ : Fin j → U,
            (spreadRun (((List.ofFn w₁).map Subtype.val) ++ ((List.ofFn w).map Subtype.val)) (slope i0 1) 0 : ℝ))
          (fun _ _ => Finset.sum_nonneg fun _ _ => hnn _ _) (Finset.mem_univ w₂)) (by positivity)
      have hmul : (fun j : ℕ => ((m : ℝ) ^ j / (j.factorial : ℝ)) * ((n : ℝ) ^ k / (k.factorial : ℝ)) *
          ∑ w₁ : Fin j → U, ∑ w₂ : Fin k → boxFinset d S,
            (spreadRun (((List.ofFn w₁).map Subtype.val) ++ ((List.ofFn w₂).map Subtype.val)) (slope i0 1) 0 : ℝ)) =
          fun j => ((n : ℝ) ^ k / (k.factorial : ℝ)) * ∑ w₂ : Fin k → boxFinset d S,
            ((m : ℝ) ^ j / (j.factorial : ℝ) * ∑ w₁ : Fin j → U,
              (spreadRun (((List.ofFn w₁).map Subtype.val) ++ ((List.ofFn w₂).map Subtype.val)) (slope i0 1) 0 : ℝ)) := by
        ext j
        rw [Finset.sum_comm, mul_comm ((m : ℝ) ^ j / (j.factorial : ℝ)) ((n : ℝ) ^ k / (k.factorial : ℝ)),
          mul_assoc, Finset.mul_sum]
      rw [hmul, tsum_mul_left, Summable.tsum_finsetSum fun w₂ _ => hin w₂]
      have hpull : (∑ w₂ : Fin k → boxFinset d S, Real.exp (-(U.card : ℝ) * (m : ℝ)) *
          ∑' j : ℕ, (m : ℝ) ^ j / (j.factorial : ℝ) * ∑ w₁ : Fin j → U,
            (spreadRun (((List.ofFn w₁).map Subtype.val) ++ ((List.ofFn w₂).map Subtype.val)) (slope i0 1) 0 : ℝ)) =
          Real.exp (-(U.card : ℝ) * (m : ℝ)) * ∑ w₂ : Fin k → boxFinset d S,
            ∑' j : ℕ, (m : ℝ) ^ j / (j.factorial : ℝ) * ∑ w₁ : Fin j → U,
              (spreadRun (((List.ofFn w₁).map Subtype.val) ++ ((List.ofFn w₂).map Subtype.val)) (slope i0 1) 0 : ℝ) :=
        (Finset.mul_sum _ _ _).symm
      rw [hpull]; ring
  have hfinal := setMean_le (Nat.cast_nonneg n) hws_lhs hws_rhs (spreadBoxMean_superadd_point i0 m R S)
  rw [setMean_add (wordSummable_of_bdd (t := (n : ℝ)) (boxFinset d S) (abs_nonneg _) (fun _ => le_rfl))
    (wordSummable_spread i0 (boxFinset d S) n 0), setMean_const] at hfinal
  exact hfinal


private theorem ofReal_weighted_sum {ι : Type*} {f : ι → ℝ}
    (hf : Summable f) (hn : ∀ i, 0 ≤ f i) :
    ENNReal.ofReal (∑' i, f i) = ∑' i, ENNReal.ofReal (f i) :=
  ENNReal.ofReal_tsum_of_nonneg hn hf

private noncomputable def occupation {d : ℕ} (N : ℝ) (U : Finset (Site d))
    (h : Heights d) : Measure (Heights d) :=
  Measure.sum fun j : Σ m : ℕ, Fin m → U =>
    ENNReal.ofReal (cesaroWeight N U.card j.1) •
      Measure.dirac (pinned (run ((List.ofFn j.2).map Subtype.val) h))

private lemma occupation_lintegral {d : ℕ} {N : ℝ} (hN : 0 < N)
    (U : Finset (Site d)) (h : Heights d) (f : Heights d → ℝ)
    (hm : Measurable f) (hn : ∀ h', 0 ≤ f h')
    (hs : WordSummable N U fun l => f (pinned (run l h))) :
    (∫⁻ a, ENNReal.ofReal (f a) ∂occupation N U h) =
      ENNReal.ofReal (cesaroMean N U fun l => f (pinned (run l h))) := by
  rw [occupation, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac' _ (hm.ennreal_ofReal), smul_eq_mul]
  rw [ENNReal.tsum_sigma']
  unfold cesaroMean
  rw [ofReal_weighted_sum (cesaroMean_summable hN U hs)]
  · congr 1
    funext m
    rw [tsum_fintype, ENNReal.ofReal_mul (cesaroWeight_nonneg hN m),
      ENNReal.ofReal_sum_of_nonneg (fun w _ => hn _), Finset.mul_sum]
  · exact fun m => mul_nonneg (cesaroWeight_nonneg hN m) (Finset.sum_nonneg fun _ _ => hn _)

private lemma occupation_probability {d : ℕ} {N : ℝ} (hN : 0 < N)
    (U : Finset (Site d)) (h : Heights d) :
    IsProbabilityMeasure (occupation N U h) := by
  constructor
  have he := occupation_lintegral hN U h (fun _ => 1) measurable_const
    (fun _ => zero_le_one) (wordSummable_of_bdd U zero_le_one (by simp))
  simpa [cesaroMean_const hN] using he

private lemma measurable_height {d : ℕ} (x : Site d) :
    Measurable (fun h : Heights d => |(h x : ℝ)|) :=
  (measurable_of_countable (fun z : ℤ => |(z : ℝ)|)).comp (measurable_pi_apply x)

private lemma occupation_L1 {d : ℕ} {N : ℝ} (hN : 0 < N)
    (i0 : Fin d) (M K : ℕ) (x : Site d) (hx : inBox K x) :
    (∫⁻ h, ENNReal.ofReal |(h x : ℝ)| ∂occupation N (boxFinset d K) (slope i0 M)) ≤
      ENNReal.ofReal (2 * expRate d M * l1Norm x) := by
  rw [occupation_lintegral hN _ _ _ (measurable_height x) (fun _ => abs_nonneg _)]
  · exact ENNReal.ofReal_le_ofReal (cesaro_site_L1_bound hN i0 M K _ x rfl hx)
  · simpa [pinned, Int.cast_sub] using
      wordSummable_abs (wordSummable_sub
        (wordSummable_run_slope i0 M (boxFinset d K) N x)
        (wordSummable_run_slope i0 M (boxFinset d K) N 0))

private lemma continuous_lintegral_bounded {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (f : X → ℝ) (hf : Continuous f)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x, f x ≤ B) :
    Continuous fun p : ProbabilityMeasure X => ∫⁻ x, ENNReal.ofReal (f x) ∂p := by
  let g : BoundedContinuousFunction X ℝ≥0 := BoundedContinuousFunction.mkOfBound
    ⟨fun x => (f x).toNNReal, continuous_real_toNNReal.comp hf⟩ B (by
      intro x y
      change dist ((f x).toNNReal : ℝ) ((f y).toNNReal : ℝ) ≤ B
      rw [Real.dist_eq, abs_le]
      have hx : max (f x) 0 ≤ B := max_le (hb x) hB
      have hy : max (f y) 0 ≤ B := max_le (hb y) hB
      change -B ≤ max (f x) 0 - max (f y) 0 ∧ max (f x) 0 - max (f y) 0 ≤ B
      constructor <;> linarith [le_max_right (f x) 0, le_max_right (f y) 0])
  exact ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction g

private lemma lintegral_le_of_weak {X ι : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {F : Filter ι} [F.NeBot]
    {p : ι → ProbabilityMeasure X} {q : ProbabilityMeasure X} (hp : Tendsto p F (𝓝 q))
    {f : X → ℝ} (hf : Continuous f) {b : ι → ℝ} {L : ℝ} (hb : Tendsto b F (𝓝 L))
    (he : ∀ᶠ i in F, (∫⁻ x, ENNReal.ofReal (f x) ∂p i) ≤ ENNReal.ofReal (b i)) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂q) ≤ ENNReal.ofReal L := by
  let g (n : ℕ) (x : X) := ENNReal.ofReal (min (f x) (n : ℝ))
  have hm (n : ℕ) : Continuous (fun x => min (f x) (n : ℝ)) := hf.min continuous_const
  have hg : Monotone g := fun n m hnm x =>
    ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hnm))
  have hsup : (fun x => ENNReal.ofReal (f x)) = fun x => ⨆ n, g n x := by
    funext x
    refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨n, hn⟩ := exists_nat_gt (f x)
    exact le_iSup_of_le n (by exact ENNReal.ofReal_le_ofReal (le_min le_rfl hn.le))
  rw [hsup, lintegral_iSup (fun n => (hm n).measurable.ennreal_ofReal) hg]
  refine iSup_le fun n => le_of_tendsto_of_tendsto
    ((continuous_lintegral_bounded _ (hm n) (Nat.cast_nonneg n) fun _ => min_le_right _ _).continuousAt.tendsto.comp hp)
    (ENNReal.tendsto_ofReal hb) ?_
  filter_upwards [he] with i hi
  exact (lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hi

private lemma compact_cluster {ι : Type*} [Countable ι]
    (p : ℕ → ProbabilityMeasure (ι → ℤ)) (C : ι → ℝ≥0∞)
    (hC : ∀ x, C x ≠ ∞)
    (hb : ∀ n x, (∫⁻ h, ENNReal.ofReal |(h x : ℝ)| ∂(p n : Measure (ι → ℤ))) ≤ C x) :
    ∃ q : ProbabilityMeasure (ι → ℤ), ∃ F : Filter ℕ,
      F.NeBot ∧ F ≤ atTop ∧ Tendsto p F (𝓝 q) := by
  classical
  letI : Encodable ι := Encodable.ofCountable ι
  have h_tight : IsTightMeasureSet {((μ : ProbabilityMeasure (ι → ℤ)) : Measure (ι → ℤ)) |
      μ ∈ range p} := by
    refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
    let δ := min ε 1 / 2
    let v (x : ι) := δ * (2⁻¹ : ℝ≥0∞) ^ Encodable.encode x
    have hδ0 : δ ≠ 0 := by
      rw [show δ = min ε 1 * 2⁻¹ by rfl]
      exact mul_ne_zero (lt_min hε zero_lt_one).ne' (by simp)
    have hδT : δ ≠ ∞ :=
      ENNReal.div_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)) (by norm_num)
    have hv0 (x : ι) : v x ≠ 0 :=
      mul_ne_zero hδ0 (pow_ne_zero _ (by simp))
    have hvT (x : ι) : v x ≠ ∞ :=
      ENNReal.mul_ne_top hδT (ENNReal.pow_ne_top (by simp))
    have hvsum : ∑' x, v x ≤ ε := by
      simp only [v, ENNReal.tsum_mul_left]
      calc
        _ ≤ δ * 2 := mul_le_mul' le_rfl ENNReal.tsum_geometric_two_encode_le_two
        _ = min ε 1 := ENNReal.div_mul_cancel (by norm_num) (by simp)
        _ ≤ ε := min_le_left _ _
    have hBx (x : ι) : ∃ k : ℕ, 0 < k ∧ C x ≤ v x * k := by
      let u := C x / v x
      have hu : u ≠ ∞ := ENNReal.div_ne_top (hC x) (hv0 x)
      obtain ⟨k, hk⟩ := exists_nat_gt u.toReal
      refine ⟨k + 1, by omega, ?_⟩
      rw [mul_comm, ← ENNReal.div_le_iff (hv0 x) (hvT x)]
      change u ≤ (↑(k + 1) : ℝ≥0∞)
      rw [← ENNReal.ofReal_toReal hu]
      apply (ENNReal.ofReal_le_iff_le_toReal (by simp)).2
      rw [ENNReal.toReal_natCast]
      exact hk.le.trans (by exact_mod_cast (Nat.le_succ k))
    choose B hB0 hB using hBx
    let K : Set (ι → ℤ) := univ.pi fun x => Icc (-(B x : ℤ)) (B x : ℤ)
    refine ⟨K, isCompact_univ_pi (fun _ => (Set.toFinite _).isCompact), ?_⟩
    rintro μ ⟨_, ⟨n, rfl⟩, rfl⟩
    let E (x : ι) := {h : ι → ℤ | (B x : ℝ≥0∞) ≤ ENNReal.ofReal |(h x : ℝ)|}
    have hsub : Kᶜ ⊆ ⋃ x, E x := by
      intro h hh
      simp only [K, mem_compl_iff, mem_univ_pi, mem_Icc, not_forall, not_and_or,
        not_le] at hh
      obtain ⟨x, hx⟩ := hh
      refine mem_iUnion.mpr ⟨x, ?_⟩
      change (B x : ℝ≥0∞) ≤ ENNReal.ofReal |(h x : ℝ)|
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [le_abs]
      rcases hx with hx | hx
      · right
        have h' : (h x : ℝ) ≤ -(B x : ℝ) := by exact_mod_cast hx.le
        linarith
      · left
        exact_mod_cast hx.le
    refine (measure_mono hsub).trans ((measure_iUnion_le E).trans ?_)
    refine (ENNReal.tsum_le_tsum fun x => ?_).trans hvsum
    have hm : Measurable (fun h : ι → ℤ => ENNReal.ofReal |(h x : ℝ)|) :=
      (measurable_of_countable (fun z : ℤ => ENNReal.ofReal |(z : ℝ)|)).comp (measurable_pi_apply x)
    have hle := meas_ge_le_lintegral_div (μ := (p n : Measure (ι → ℤ))) hm.aemeasurable
      (ε := (B x : ℝ≥0∞)) (by exact_mod_cast (hB0 x).ne') (by simp)
    refine hle.trans ?_
    rw [ENNReal.div_le_iff (by exact_mod_cast (hB0 x).ne') (by simp)]
    exact (hb n x).trans (hB x)
  have hc := isCompact_closure_of_isTightMeasureSet h_tight
  obtain ⟨q, _, hq⟩ := hc.exists_mapClusterPt
    (show map p atTop ≤ 𝓟 (closure (range p)) by
      rw [le_principal_iff]
      change ∀ᶠ n in atTop, p n ∈ closure (range p)
      exact Eventually.of_forall fun n => subset_closure (mem_range_self n))
  refine ⟨q, comap p (𝓝 q) ⊓ atTop, ?_, inf_le_right, tendsto_iff_comap.mpr inf_le_left⟩
  rw [neBot_inf_comap_iff_map']
  exact hq


private lemma setMean_intervalIntegrable {d : ℕ} {N : ℝ} {U : Finset (Site d)}
    {f : List (Site d) → ℝ} (hf : WordSummable N U f) (hN : 0 ≤ N)
    (a b : ℝ) (hs : Set.uIcc a b ⊆ Set.Icc 0 N) :
    IntervalIntegrable (fun s => setMean s U f) volume a b := by
  have hcont : ContinuousOn (fun s => setMean s U f) (Set.Icc 0 N) := by
    rw [continuousOn_iff_continuous_restrict]
    let G (m : ℕ) (s : Set.Icc (0 : ℝ) N) :=
      (s.val ^ m / (m.factorial : ℝ)) * ∑ w : Fin m → U, f ((List.ofFn w).map Subtype.val)
    have hg : Continuous fun s => ∑' m, G m s := by
      refine continuous_tsum (fun m => by dsimp [G]; fun_prop) hf fun m s => ?_
      simp only [G, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_nonneg s.property.1,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m.factorial), abs_of_nonneg hN]
      exact mul_le_mul
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ s.property.1 s.property.2 _) (by positivity))
        (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) (by positivity)
    exact (show Continuous fun s : Set.Icc (0 : ℝ) N => Real.exp (-(U.card : ℝ) * s.val) by
      fun_prop).mul hg
  exact (hcont.mono hs).intervalIntegrable

private noncomputable def Ebox {d : ℕ} (i0 : Fin d) (M : ℕ) (t : ℝ) (R : ℕ) : ℝ :=
  setMean t (boxFinset d R) (fun l => (run l (slope i0 M) 0 : ℝ))

private lemma slope_origin_nonneg {d : ℕ} (i0 : Fin d) (M : ℕ) (l : List (Site d)) :
    0 ≤ run l (slope i0 M) 0 := by
  have h := run_sublist_le (List.nil_sublist l) (slope i0 M) 0
  simpa [run_nil, slope] using h

private lemma run_off_word {d : ℕ} (h : Heights d) (l : List (Site d)) {x : Site d}
    (hx : x ∉ l) : run l h x = h x := by
  induction l generalizing h with
  | nil => rfl
  | cons y l ih =>
    rw [run_cons, ih _ (fun hm => hx (List.mem_cons_of_mem _ hm))]
    exact deposit_ne _ (fun he => hx (he ▸ List.mem_cons_self ..))

private lemma coord_natAbs_le {d : ℕ} (x : Site d) (j : Fin d) :
    (x j).natAbs ≤ l1Norm x :=
  Finset.single_le_sum (f := fun i => (x i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

private lemma occupation_global_L1 {d : ℕ} {N : ℝ} (hN : 0 < N)
    (i0 : Fin d) (M K : ℕ) (hK : N ≤ K) (x : Site d) :
    (∫⁻ h, ENNReal.ofReal |(h x : ℝ)| ∂occupation N (boxFinset d K) (slope i0 M)) ≤
      ENNReal.ofReal ((M + 2 * expRate d M) * l1Norm x) := by
  classical
  have hA : 0 ≤ expRate d M := by unfold expRate; positivity
  by_cases hx : inBox K x
  · refine (occupation_L1 hN i0 M K x hx).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact le_add_of_nonneg_left (Nat.cast_nonneg M)
  have hN' : N ≤ l1Norm x := by
    unfold inBox at hx
    push Not at hx
    obtain ⟨j, hj⟩ := hx
    refine hK.trans ?_
    rw [Int.abs_eq_natAbs] at hj
    exact_mod_cast (show K ≤ l1Norm x from (by exact_mod_cast hj.le : K ≤ (x j).natAbs).trans (coord_natAbs_le x j))
  rw [occupation_lintegral hN _ _ _ (measurable_height x) (fun _ => abs_nonneg _)]
  · apply ENNReal.ofReal_le_ofReal
    let U := boxFinset d K
    let f (l : List (Site d)) := (run l (slope i0 M) 0 : ℝ)
    let c : ℝ := M * l1Norm x
    have hsf := wordSummable_run_slope i0 M U N 0
    have hsc : WordSummable N U (fun _ => c) :=
      wordSummable_of_bdd U (abs_nonneg c) (fun _ => le_rfl)
    have hsx : WordSummable N U (fun l => |(pinned (run l (slope i0 M)) x : ℝ)|) := by
      simpa [pinned, Int.cast_sub] using wordSummable_abs (wordSummable_sub
        (wordSummable_run_slope i0 M U N x) hsf)
    refine (cesaroMean_le hN U hsx (wordSummable_add hsc hsf) (g := fun l => c + f l) ?_).trans ?_
    · intro l hl
      have hlo : x ∉ l := fun hm => hx (mem_boxFinset_iff.mp (hl x hm))
      simp only [pinned, Int.cast_sub, run_off_word _ _ hlo]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (show 0 ≤ f l by dsimp [f]; exact_mod_cast slope_origin_nonneg i0 M l)]
      apply add_le_add_left
      simp only [slope, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) M)]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
      rw [← Int.cast_abs]
      exact_mod_cast (show |x i0| ≤ (l1Norm x : ℤ) by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast coord_natAbs_le x i0)
    · rw [cesaroMean_add hN U hsc hsf, cesaroMean_const hN, cesaroMean_eq_integral hN U hsf]
      have hi : (∫ s in (0 : ℝ)..N, setMean s U f) ≤ ∫ _ in (0 : ℝ)..N, expRate d M * N := by
        apply intervalIntegral.integral_mono_on hN.le
        · exact setMean_intervalIntegrable hsf hN.le 0 N (by simp [hN.le])
        · exact intervalIntegrable_const
        · intro s hs
          exact (mean_le_real i0 M U hs.1).trans (mul_le_mul_of_nonneg_left hs.2 hA)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
      have hq := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 1 / N)
      have he : (1 / N) * (N * (expRate d M * N)) = expRate d M * N := by field_simp
      rw [he] at hq
      dsimp [c]
      nlinarith [mul_le_mul_of_nonneg_left hN' hA,
        mul_nonneg hA (Nat.cast_nonneg (l1Norm x))]
  · simpa [pinned, Int.cast_sub] using wordSummable_abs (wordSummable_sub
      (wordSummable_run_slope i0 M (boxFinset d K) N x)
      (wordSummable_run_slope i0 M (boxFinset d K) N 0))

private lemma continuous_deposit_at {d : ℕ} (y x : Site d) :
    Continuous fun h : Heights d => deposit h y x := by
  classical
  by_cases hxy : x = y
  · subst x
    rw [continuous_iff_continuousAt]
    intro h
    have he : ∀ᶠ u in 𝓝 h, ∀ z ∈ nbs y, u z = h z := by
      rw [eventually_all_finset]
      intro z _
      have hz : {v : ℤ | v = h z} ∈ 𝓝 (h z) :=
        (isOpen_discrete _).mem_nhds rfl
      exact (continuous_apply z).continuousAt.preimage_mem_nhds hz
    apply (continuousAt_congr (g := fun _ => deposit h y y) ?_).2 continuousAt_const
    filter_upwards [he] with u hu
    apply le_antisymm <;> rw [deposit_le_iff]
    · exact ⟨by rw [hu _ (mem_nbs_self y)]; exact self_add_one_le_deposit _ _,
        fun j => ⟨by rw [hu _ (mem_nbs_add y j)]; exact nb_le_deposit _ (mem_nbs_add y j),
          by rw [hu _ (mem_nbs_sub y j)]; exact nb_le_deposit _ (mem_nbs_sub y j)⟩⟩
    · exact ⟨by rw [← hu _ (mem_nbs_self y)]; exact self_add_one_le_deposit _ _,
        fun j => ⟨by rw [← hu _ (mem_nbs_add y j)]; exact nb_le_deposit _ (mem_nbs_add y j),
          by rw [← hu _ (mem_nbs_sub y j)]; exact nb_le_deposit _ (mem_nbs_sub y j)⟩⟩
  · simpa only [deposit_ne _ hxy] using (continuous_apply x : Continuous fun h : Heights d => h x)

private lemma continuous_run {d : ℕ} (l : List (Site d)) :
    Continuous fun h : Heights d => run l h := by
  induction l with
  | nil => exact continuous_id
  | cons y l ih =>
    exact ih.comp (continuous_pi fun x => continuous_deposit_at y x)

private lemma continuous_pinRun {d : ℕ} (l : List (Site d)) :
    Continuous fun h : Heights d => pinned (run l h) := by
  refine continuous_pi fun x => ?_
  exact ((continuous_apply x).comp (continuous_run l)).sub
    ((continuous_apply 0).comp (continuous_run l))

private lemma clopen_agrees {d : ℕ} (S : Finset (Site d)) (a : Heights d) :
    IsClopen {h | agrees S h a} := by
  have he : {h | agrees S h a} = ⋂ x ∈ S, (fun h : Heights d => h x) ⁻¹' {a x} := by
    ext h
    simp [agrees]
  rw [he]
  exact isClopen_biInter_finset fun x _ => (show IsClopen ({a x} : Set ℤ) from ⟨isClosed_singleton, isOpen_discrete _⟩).preimage (continuous_apply x)

private noncomputable def cylTest {d : ℕ} (S : Finset (Site d)) (a : Heights d)
    (h : Heights d) : ℝ :=
  ({h' | agrees S h' a} : Set (Heights d)).indicator (fun _ => 1) h

private lemma continuous_cylTest {d : ℕ} (S : Finset (Site d)) (a : Heights d) :
    Continuous (cylTest S a) :=
  (clopen_agrees S a).continuous_indicator continuous_const

private lemma cylTest_nonneg {d : ℕ} (S : Finset (Site d)) (a h : Heights d) :
    0 ≤ cylTest S a h := by
  classical
  unfold cylTest Set.indicator
  split_ifs <;> norm_num

private lemma cylTest_le_one {d : ℕ} (S : Finset (Site d)) (a h : Heights d) :
    cylTest S a h ≤ 1 := by
  classical
  unfold cylTest Set.indicator
  split_ifs <;> norm_num

private lemma lintegral_cylTest {d : ℕ} (μ : Measure (Heights d))
    (S : Finset (Site d)) (a : Heights d) (l : List (Site d)) :
    (∫⁻ h, ENNReal.ofReal (cylTest S a (pinned (run l h))) ∂μ) =
      μ {h | agrees S (pinned (run l h)) a} := by
  let C : Set (Heights d) := {h | agrees S (pinned (run l h)) a}
  have he : (fun h => ENNReal.ofReal (cylTest S a (pinned (run l h)))) =
      C.indicator (fun _ => 1) := by
    funext h
    by_cases hh : agrees S (pinned (run l h)) a <;> simp [C, cylTest, hh]
  rw [he]
  exact lintegral_indicator_one ((clopen_agrees S a).preimage (continuous_pinRun l)).isClosed.measurableSet

private noncomputable def kernel {d : ℕ} (t : ℝ) (U : Finset (Site d))
    (f : Heights d → ℝ) (h : Heights d) : ℝ :=
  setMean t U fun l => f (pinned (run l h))

private lemma kernel_bounded {d : ℕ} {t : ℝ} (ht : 0 ≤ t) (U : Finset (Site d))
    {f : Heights d → ℝ} (hn : ∀ h, 0 ≤ f h) (hb : ∀ h, f h ≤ 1) (h : Heights d) :
    0 ≤ kernel t U f h ∧ kernel t U f h ≤ 1 := by
  have hs : WordSummable t U (fun l => f (pinned (run l h))) :=
    wordSummable_of_bdd U zero_le_one fun l => (abs_of_nonneg (hn _)).symm ▸ hb _
  refine ⟨setMean_nonneg ht U fun _ => hn _, ?_⟩
  rw [← setMean_const t U 1]
  exact setMean_le ht hs (wordSummable_of_bdd U zero_le_one (by simp)) fun _ _ => hb _

private lemma continuous_kernel {d : ℕ} {t : ℝ} (ht : 0 ≤ t) (U : Finset (Site d))
    {f : Heights d → ℝ} (hf : Continuous f) (hn : ∀ h, 0 ≤ f h) (hb : ∀ h, f h ≤ 1) :
    Continuous (kernel t U f) := by
  let G (m : ℕ) (h : Heights d) :=
      (t ^ m / (m.factorial : ℝ)) * ∑ w : Fin m → U,
        f (pinned (run ((List.ofFn w).map Subtype.val) h))
  have hg : Continuous fun h => ∑' m, G m h := by
    refine continuous_tsum (u := fun m : ℕ => (t * U.card) ^ m / (m.factorial : ℝ)) (fun m => continuous_const.mul
      (continuous_finset_sum _ fun w _ => hf.comp (continuous_pinRun _))) ?_ ?_
    · exact (hasSum_exp_series (t * U.card)).summable
    · intro m h
      simp only [G, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ G m h from
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hn _)), mul_pow]
      calc
        _ ≤ (t ^ m / m.factorial) * ∑ _w : Fin m → U, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hb _) (by positivity)
        _ = _ := by simp [Fintype.card_fun, Fintype.card_fin]; ring
  exact continuous_const.mul hg

private lemma setMean_nonneg_series {d : ℕ} {t : ℝ} (ht : 0 ≤ t) (U : Finset (Site d))
    {f : List (Site d) → ℝ} (hn : ∀ l, 0 ≤ f l) (hs : WordSummable t U f) :
    ENNReal.ofReal (setMean t U f) =
      ENNReal.ofReal (Real.exp (-(U.card : ℝ) * t)) * ∑' m : ℕ,
        ENNReal.ofReal (t ^ m / (m.factorial : ℝ)) * ∑ w : Fin m → U,
          ENNReal.ofReal (f ((List.ofFn w).map Subtype.val)) := by
  unfold setMean
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ofReal_weighted_sum (hs.summable)]
  · congr 1
    apply tsum_congr
    intro m
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg (fun _ _ => hn _)]
  · exact fun m => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hn _)

private lemma lintegral_kernel {d : ℕ} {t : ℝ} (ht : 0 ≤ t) (U : Finset (Site d))
    (μ : Measure (Heights d)) {f : Heights d → ℝ} (hf : Continuous f)
    (hn : ∀ h, 0 ≤ f h) (hb : ∀ h, f h ≤ 1) :
    (∫⁻ h, ENNReal.ofReal (kernel t U f h) ∂μ) =
      ENNReal.ofReal (Real.exp (-(U.card : ℝ) * t)) * ∑' m : ℕ,
        ENNReal.ofReal (t ^ m / (m.factorial : ℝ)) * ∑ w : Fin m → U,
          ∫⁻ h, ENNReal.ofReal (f (pinned (run ((List.ofFn w).map Subtype.val) h))) ∂μ := by
  have hm (l : List (Site d)) : Measurable fun h => ENNReal.ofReal (f (pinned (run l h))) :=
    (hf.comp (continuous_pinRun l)).measurable.ennreal_ofReal
  have he (h : Heights d) : ENNReal.ofReal (kernel t U f h) =
      ENNReal.ofReal (Real.exp (-(U.card : ℝ) * t)) * ∑' m : ℕ,
        ENNReal.ofReal (t ^ m / (m.factorial : ℝ)) * ∑ w : Fin m → U,
          ENNReal.ofReal (f (pinned (run ((List.ofFn w).map Subtype.val) h))) :=
    setMean_nonneg_series ht U (fun _ => hn _)
      (wordSummable_of_bdd U zero_le_one fun l => by rw [abs_of_nonneg (hn _)]; exact hb _)
  simp_rw [he]
  rw [lintegral_const_mul' _ (fun h => ∑' m : ℕ,
    ENNReal.ofReal (t ^ m / (m.factorial : ℝ)) * ∑ w : Fin m → U,
      ENNReal.ofReal (f (pinned (run ((List.ofFn w).map Subtype.val) h)))) (by simp), lintegral_tsum]
  · congr 1
    apply tsum_congr
    intro m
    rw [lintegral_const_mul' _ (fun h => ∑ w : Fin m → U,
      ENNReal.ofReal (f (pinned (run ((List.ofFn w).map Subtype.val) h)))) (by simp), lintegral_finset_sum]
    exact fun _ _ => hm _
  · exact fun _ => (measurable_const.mul (Finset.measurable_sum _ fun _ _ => hm _)).aemeasurable


private lemma wordSummable_unit {d : ℕ} (t : ℝ) (U : Finset (Site d))
    {f : List (Site d) → ℝ} (hn : ∀ l, 0 ≤ f l) (hb : ∀ l, f l ≤ 1) :
    WordSummable t U f :=
  wordSummable_of_bdd U zero_le_one fun l => by simpa [abs_of_nonneg (hn l)] using hb l

private lemma wordSummable_finset_sum {ι : Type*} {d : ℕ} {t : ℝ} {U : Finset (Site d)}
    (S : Finset ι) (f : ι → List (Site d) → ℝ) (hf : ∀ x ∈ S, WordSummable t U (f x)) :
    WordSummable t U (fun l => ∑ x ∈ S, f x l) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using wordSummable_of_bdd (t := t) U (C := 0) le_rfl (f := fun _ => 0) (by simp)
  | insert x S hx ih =>
    simp only [Finset.sum_insert hx]
    exact wordSummable_add (hf _ (Finset.mem_insert_self _ _))
      (ih fun y hy => hf _ (Finset.mem_insert_of_mem hy))

private lemma setMean_finset_sum {ι : Type*} {d : ℕ} {t : ℝ} {U : Finset (Site d)}
    (S : Finset ι) (f : ι → List (Site d) → ℝ) (hf : ∀ x ∈ S, WordSummable t U (f x)) :
    setMean t U (fun l => ∑ x ∈ S, f x l) = ∑ x ∈ S, setMean t U (f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [setMean_const]
  | insert x S hx ih =>
    have hS : ∀ y ∈ S, WordSummable t U (f y) := fun y hy => hf y (Finset.mem_insert_of_mem hy)
    simp only [Finset.sum_insert hx]
    rw [setMean_add (hf x (Finset.mem_insert_self _ _)) (wordSummable_finset_sum S f hS), ih hS]

private noncomputable def causalError (d L : ℕ) (t : ℝ) : ℝ :=
  (2 * d : ℝ) ^ L * (t ^ (L + 1) / ((L + 1).factorial : ℝ))

private lemma causalError_nonneg {d L : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ causalError d L t := by unfold causalError; positivity

private lemma causalError_mono {d L : ℕ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    causalError d L s ≤ causalError d L t := by
  unfold causalError
  gcongr

private lemma causalError_tendsto (d : ℕ) (t : ℝ) :
    Tendsto (fun L : ℕ => causalError d L t) atTop (𝓝 0) := by
  have hraw := FloorSemiring.tendsto_pow_div_factorial_atTop ((2 * d : ℝ) * |t|)
  have hdom := hraw.const_mul |t|
  simp only [mul_zero] at hdom
  refine squeeze_zero_norm (fun L => ?_) hdom
  rw [Real.norm_eq_abs]
  simp only [causalError, abs_mul, abs_div, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d), abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (L + 1).factorial), mul_pow, pow_succ |t|]
  calc
    _ = (|t| * ((2 * d : ℝ) ^ L * |t| ^ L)) / ((L + 1).factorial : ℝ) := by ring
    _ ≤ (|t| * ((2 * d : ℝ) ^ L * |t| ^ L)) / (L.factorial : ℝ) := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by exact_mod_cast Nat.factorial_le (Nat.le_succ L))
    _ = _ := by ring

private lemma setMean_causal_test {d : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (U : Finset (Site d)) (p : Site d → Bool) (h : Heights d)
    (S : Finset (Site d)) (L : ℕ)
    (hp : ∀ x ∈ S, ∀ y, (∀ i, |y i - x i| < (L : ℤ)) → p y = true)
    {f g : List (Site d) → ℝ}
    (hf0 : ∀ l, 0 ≤ f l) (hf1 : ∀ l, f l ≤ 1)
    (hg0 : ∀ l, 0 ≤ g l) (hg1 : ∀ l, g l ≤ 1)
    (he : ∀ l, (∀ x ∈ S, run l h x = run (l.filter p) h x) → f l = g l) :
    |setMean t U f - setMean t U g| ≤ S.card * causalError d L t := by
  classical
  let I (x : Site d) (l : List (Site d)) : ℝ :=
    if run l h x ≠ run (l.filter p) h x then 1 else 0
  have hI (x : Site d) : WordSummable t U (I x) := wordSummable_indicator t U _
  have hs := wordSummable_finset_sum S I fun x _ => hI x
  have hf := wordSummable_unit t U hf0 hf1
  have hg := wordSummable_unit t U hg0 hg1
  have hpw (l : List (Site d)) : |f l - g l| ≤ ∑ x ∈ S, I x l := by
    by_cases hl : ∀ x ∈ S, run l h x = run (l.filter p) h x
    · rw [he l hl, sub_self, abs_zero]
      exact Finset.sum_nonneg fun x _ => by dsimp [I]; split_ifs <;> norm_num
    · push Not at hl
      obtain ⟨x, hx, hne⟩ := hl
      calc
        |f l - g l| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hf0 l, hf1 l, hg0 l, hg1 l]
        _ = I x l := by simp [I, hne]
        _ ≤ _ := Finset.single_le_sum (f := fun y => I y l) (fun y _ => by dsimp [I]; split_ifs <;> norm_num) hx
  have hmg := setMean_le ht (wordSummable_sub hf hg) hs (fun l _ => (le_abs_self _).trans (hpw l))
  have hmf := setMean_le ht (wordSummable_sub hg hf) hs (fun l _ => by
    exact (le_abs_self _).trans (by simpa only [abs_sub_comm (g l) (f l)] using hpw l))
  rw [setMean_sub hf hg, setMean_finset_sum S I (fun x _ => hI x)] at hmg
  rw [setMean_sub hg hf, setMean_finset_sum S I (fun x _ => hI x)] at hmf
  have hbound : (∑ x ∈ S, setMean t U (I x)) ≤ S.card * causalError d L t := by
    calc
      _ ≤ ∑ _x ∈ S, causalError d L t := Finset.sum_le_sum fun x hx =>
        setMean_causal_bound ht U p h x L (hp x hx)
      _ = _ := by simp
  rw [abs_le]
  constructor <;> linarith

private lemma wordSummable_mono_time {d : ℕ} {s t : ℝ} {U : Finset (Site d)}
    {f : List (Site d) → ℝ} (hst : |s| ≤ |t|) (hf : WordSummable t U f) :
    WordSummable s U f := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hf
  gcongr

private lemma setMean_le_const {d : ℕ} {t : ℝ} (ht : 0 ≤ t) (U : Finset (Site d))
    {f : List (Site d) → ℝ} (hf : WordSummable t U f) (C : ℝ)
    (h : ∀ l, (∀ x ∈ l, x ∈ U) → f l ≤ C) :
    setMean t U f ≤ C := by
  rw [← setMean_const t U C]
  exact setMean_le ht hf (wordSummable_of_bdd U (abs_nonneg C) fun _ => le_rfl) h

private lemma cesaroMean_le_const {d : ℕ} {N : ℝ} (hN : 0 < N) (U : Finset (Site d))
    {f : List (Site d) → ℝ} (hf : WordSummable N U f) (C : ℝ)
    (h : ∀ l, (∀ x ∈ l, x ∈ U) → f l ≤ C) :
    cesaroMean N U f ≤ C := by
  rw [← cesaroMean_const hN U C]
  exact cesaroMean_le hN U hf (wordSummable_of_bdd U (abs_nonneg C) fun _ => le_rfl) h

private lemma cesaroMean_sub {d : ℕ} {N : ℝ} (hN : 0 < N) (U : Finset (Site d))
    {f g : List (Site d) → ℝ} (hf : WordSummable N U f) (hg : WordSummable N U g) :
    cesaroMean N U (fun l => f l - g l) = cesaroMean N U f - cesaroMean N U g := by
  unfold cesaroMean
  simp_rw [Finset.sum_sub_distrib, mul_sub]
  exact (cesaroMean_summable hN U hf).tsum_sub (cesaroMean_summable hN U hg)

private lemma cesaroMean_congr {d : ℕ} (N : ℝ) (U : Finset (Site d))
    {f g : List (Site d) → ℝ}
    (heq : ∀ l, (∀ z ∈ l, z ∈ U) → f l = g l) :
    cesaroMean N U f = cesaroMean N U g := by
  unfold cesaroMean
  apply tsum_congr
  intro m
  congr 1
  refine Finset.sum_congr rfl fun w _ => heq _ fun z hz => ?_
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
  exact u.2

private lemma cesaro_window {d : ℕ} {N t : ℝ} (hN : 0 < N) (ht : 0 ≤ t)
    (U : Finset (Site d)) {f : List (Site d) → ℝ} (hf : WordSummable (N + t) U f)
    (hg : WordSummable N U (fun l => setMean t U fun k => f (l ++ k))) :
    cesaroMean N U (fun l => setMean t U fun k => f (l ++ k)) - cesaroMean N U f =
      (1 / N) * ((∫ s in N..(N + t), setMean s U f) - ∫ s in (0 : ℝ)..t, setMean s U f) := by
  have hfN : WordSummable N U f := wordSummable_mono_time
    (by rw [abs_of_pos hN, abs_of_nonneg (by positivity : 0 ≤ N + t)]; linarith) hf
  rw [cesaroMean_eq_integral hN U hg, cesaroMean_eq_integral hN U hfN]
  have hg' : (∫ s in (0 : ℝ)..N, setMean s U fun l => setMean t U fun k => f (l ++ k)) =
      ∫ s in (0 : ℝ)..N, setMean (s + t) U f := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hN.le] at hs
    refine (setMean_add_time hs.1 ht U (wordSummable_mono_time ?_ hf)).symm
    rw [abs_of_nonneg (add_nonneg hs.1 ht), abs_of_nonneg (by positivity : 0 ≤ N + t)]
    linarith [hs.2]
  rw [hg', intervalIntegral.integral_comp_add_right (fun s => setMean s U f) t, zero_add]
  have hi (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ N + t) :
      IntervalIntegrable (fun s => setMean s U f) volume a b :=
    setMean_intervalIntegrable hf (by positivity) a b (by
      rw [Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc ha hb)
  have e₁ := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 t le_rfl ht (by linarith)) (hi t (N + t) ht (by linarith) le_rfl)
  have e₂ := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 N le_rfl hN.le (by linarith)) (hi N (N + t) hN.le (by linarith) le_rfl)
  rw [← mul_sub]
  congr 1
  linarith

private lemma cesaro_window_bounded {d : ℕ} {N t : ℝ} (hN : 0 < N) (ht : 0 ≤ t)
    (U : Finset (Site d)) {f : List (Site d) → ℝ}
    (hf0 : ∀ l, 0 ≤ f l) (hf1 : ∀ l, f l ≤ 1) :
    |cesaroMean N U (fun l => setMean t U fun k => f (l ++ k)) - cesaroMean N U f| ≤ t / N := by
  have hB (s : ℝ) (hs : 0 ≤ s) : 0 ≤ setMean s U f ∧ setMean s U f ≤ 1 :=
    ⟨setMean_nonneg hs U hf0, setMean_le_const hs U (wordSummable_unit s U hf0 hf1) 1 fun l _ => hf1 l⟩
  have hg : WordSummable N U (fun l => setMean t U fun k => f (l ++ k)) :=
    wordSummable_unit N U
      (fun l => setMean_nonneg ht U fun k => hf0 (l ++ k))
      (fun l => setMean_le_const ht U
        (wordSummable_unit t U (fun k => hf0 (l ++ k)) (fun k => hf1 (l ++ k))) 1 fun k _ => hf1 _)
  have hf := wordSummable_unit (N + t) U hf0 hf1
  rw [cesaro_window hN ht U hf hg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / N)]
  have hI (a : ℝ) (ha : 0 ≤ a) (ha' : a + t ≤ N + t) :
      0 ≤ (∫ s in a..(a + t), setMean s U f) ∧ (∫ s in a..(a + t), setMean s U f) ≤ t := by
    have hle : a ≤ a + t := by linarith
    refine ⟨intervalIntegral.integral_nonneg hle fun s hs => (hB s (ha.trans hs.1)).1, ?_⟩
    calc
      _ ≤ ∫ _s in a..(a + t), (1 : ℝ) := intervalIntegral.integral_mono_on hle
        (setMean_intervalIntegrable hf (by positivity) a (a + t) (by
          rw [Set.uIcc_of_le hle]; exact Set.Icc_subset_Icc ha ha'))
        intervalIntegrable_const (fun s hs => (hB s (ha.trans hs.1)).2)
      _ = _ := by simp
  have h1 := hI N hN.le le_rfl
  have h0 := hI 0 le_rfl (by linarith)
  simp only [zero_add] at h0
  rw [show t / N = (1 / N) * t by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [abs_le]
  constructor <;> linarith


private noncomputable def occProb {d : ℕ} (i0 : Fin d) (M : ℕ) (K : ℕ → ℕ)
    (N : ℕ) : ProbabilityMeasure (Heights d) :=
  ⟨occupation ((N : ℝ) + 1) (boxFinset d (K N)) (slope i0 M),
    occupation_probability (by positivity) _ _⟩

private noncomputable def avgObs {X : Type*} [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (f : X → ℝ) : ℝ :=
  (∫⁻ a, ENNReal.ofReal (f a) ∂μ).toReal

private lemma continuous_avgObs {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {f : X → ℝ} (hf : Continuous f)
    (hb : ∀ x, f x ≤ 1) : Continuous (fun μ : ProbabilityMeasure X => avgObs μ f) := by
  rw [continuous_iff_continuousAt]
  intro μ
  have h : (∫⁻ a, ENNReal.ofReal (f a) ∂(μ : Measure X)) ≤ 1 := by
    calc
      _ ≤ ∫⁻ _a, (1 : ℝ≥0∞) ∂(μ : Measure X) := by
        apply lintegral_mono
        intro x
        exact (ENNReal.ofReal_le_ofReal (hb x)).trans_eq ENNReal.ofReal_one
      _ = 1 := by simp
  exact (ENNReal.continuousAt_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top h)).tendsto.comp
    ((continuous_lintegral_bounded f hf zero_le_one hb).continuousAt (x := μ)).tendsto

private lemma cesaroMean_nonneg {d : ℕ} {N : ℝ} (hN : 0 < N) (U : Finset (Site d))
    {f : List (Site d) → ℝ} (hf : ∀ l, 0 ≤ f l) :
    0 ≤ cesaroMean N U f := by
  unfold cesaroMean
  exact tsum_nonneg fun m => mul_nonneg (cesaroWeight_nonneg hN m) (Finset.sum_nonneg fun _ _ => hf _)

private lemma avgObs_occProb {d : ℕ} (i0 : Fin d) (M : ℕ) (K : ℕ → ℕ) (N : ℕ)
    {f : Heights d → ℝ} (hf : Continuous f) (hn : ∀ h, 0 ≤ f h)
    (hb : ∀ h, f h ≤ 1) :
    avgObs (occProb i0 M K N) f = cesaroMean ((N : ℝ) + 1) (boxFinset d (K N))
      (fun l => f (pinned (run l (slope i0 M)))) := by
  have hN : 0 < (N : ℝ) + 1 := by positivity
  unfold avgObs
  change (∫⁻ a, ENNReal.ofReal (f a) ∂occupation ((N : ℝ) + 1) _ _).toReal = _
  rw [occupation_lintegral hN _ _ _ hf.measurable hn
    (wordSummable_unit _ _ (fun _ => hn _) (fun _ => hb _)),
    ENNReal.toReal_ofReal (cesaroMean_nonneg hN _ fun _ => hn _)]

private lemma avgObs_cylTest {d : ℕ} (μ : ProbabilityMeasure (Heights d))
    (S : Finset (Site d)) (a : Heights d) :
    avgObs μ (cylTest S a) = ((μ : Measure (Heights d)) {h | agrees S h a}).toReal := by
  unfold avgObs
  have he : (fun h => ENNReal.ofReal (cylTest S a h)) =
      ({h | agrees S h a} : Set (Heights d)).indicator (1 : Heights d → ℝ≥0∞) := by
    funext h
    by_cases hh : agrees S h a <;> simp [cylTest, hh]
  rw [he, lintegral_indicator_one (clopen_agrees S a).isClosed.measurableSet]

private lemma finiteBoxProbability_eq {d : ℕ} (μ : ProbabilityMeasure (Heights d))
    {t : ℝ} (ht : 0 ≤ t) (S : Finset (Site d)) (a : Heights d) (R : ℕ) :
    finiteBoxProbability μ t S a R = avgObs μ (kernel t (boxFinset d R) (cylTest S a)) := by
  let f (l : List (Site d)) := ((μ : Measure (Heights d))
    {h | agrees S (pinned (run l h)) a}).toReal
  have hf0 (l : List (Site d)) : 0 ≤ f l := ENNReal.toReal_nonneg
  have hf1 (l : List (Site d)) : f l ≤ 1 := by
    dsimp [f]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top
      (prob_le_one (μ := (μ : Measure (Heights d))) (s := {h | agrees S (pinned (run l h)) a}))
  calc
    _ = setMean t (boxFinset d R) f := by
      rw [setMean_boxFinset]
      simp only [finiteBoxProbability, f, sampleWord, run_ofFn_map]
    _ = _ := by
      unfold avgObs
      rw [lintegral_kernel ht _ _ (continuous_cylTest S a) (cylTest_nonneg S a) (cylTest_le_one S a)]
      simp_rw [lintegral_cylTest]
      have he := setMean_nonneg_series ht (boxFinset d R) hf0 (wordSummable_unit t _ hf0 hf1)
      simp_rw [f, ENNReal.ofReal_toReal (measure_ne_top _ _)] at he
      exact ((congrArg ENNReal.toReal he).symm.trans
        (ENNReal.toReal_ofReal (setMean_nonneg ht _ hf0))).symm

private lemma kernel_causal {d R K L : ℕ} {t : ℝ} (ht : 0 ≤ t) (hRK : R ≤ K)
    (S : Finset (Site d)) (a h : Heights d) (hSL : ∀ x ∈ insert 0 S,
      ∀ y : Site d, (∀ i, |y i - x i| < (L : ℤ)) → inBox R y) :
    |kernel t (boxFinset d R) (cylTest S a) h - kernel t (boxFinset d K) (cylTest S a) h| ≤
      (insert 0 S).card * causalError d L t := by
  classical
  let f (l : List (Site d)) := cylTest S a (pinned (run l h))
  have hf0 (l : List (Site d)) : 0 ≤ f l := cylTest_nonneg _ _ _
  have hf1 (l : List (Site d)) : f l ≤ 1 := cylTest_le_one _ _ _
  change |setMean t (boxFinset d R) f - setMean t (boxFinset d K) f| ≤ _
  rw [← setMean_filter ht (boxFinset_mono hRK) (wordSummable_unit t _ hf0 hf1), abs_sub_comm]
  refine setMean_causal_test ht _ _ h (insert 0 S) L
    (fun x hx y hy => decide_eq_true (mem_boxFinset_iff.mpr (hSL x hx y hy)))
    hf0 hf1 (fun _ => hf0 _) (fun _ => hf1 _) ?_
  intro l hl
  have h0 := hl 0 (Finset.mem_insert_self _ _)
  have hEq : agrees S (pinned (run l h)) a ↔
      agrees S (pinned (run (l.filter fun z => decide (z ∈ boxFinset d R)) h)) a := by
    unfold agrees
    refine forall_congr' fun x => imp_congr_right fun hx => ?_
    rw [pinned, pinned, hl x (Finset.mem_insert_of_mem hx), h0]
  simp only [f, cylTest, Set.indicator, Set.mem_setOf_eq, hEq]

private lemma occProb_invariant {d : ℕ} (i0 : Fin d) (M : ℕ) (K : ℕ → ℕ)
    (hK : ∀ N, N + 1 ≤ K N) (q : ProbabilityMeasure (Heights d)) (F : Filter ℕ)
    [F.NeBot] (hF : F ≤ atTop) (hq : Tendsto (occProb i0 M K) F (𝓝 q)) :
    IsInvariant (q : Measure (Heights d)) := by
  classical
  have pin : (q : Measure (Heights d)) {h | h 0 = 0} = 1 := by
    let f := cylTest {0} (0 : Heights d)
    have hf := continuous_avgObs (continuous_cylTest {0} (0 : Heights d)) (cylTest_le_one _ _)
    have e (N : ℕ) : avgObs (occProb i0 M K N) f = 1 := by
      rw [avgObs_occProb i0 M K N (continuous_cylTest _ _) (cylTest_nonneg _ _) (cylTest_le_one _ _)]
      rw [cesaroMean_congr _ _ (g := fun _ => 1) (fun l _ => by simp [f, cylTest, agrees, pinned]),
        cesaroMean_const (by positivity)]
    have hh := (hf.continuousAt.tendsto.comp hq : Tendsto (fun n => avgObs (occProb i0 M K n) f) F
      (𝓝 (avgObs q f)))
    have hh' : Tendsto (fun _ : ℕ => (1 : ℝ)) F (𝓝 (avgObs q f)) := hh.congr e
    have hq' : avgObs q f = 1 := tendsto_nhds_unique hh' tendsto_const_nhds
    rw [avgObs_cylTest] at hq'
    simp only [f, agrees, Finset.mem_singleton, forall_eq, Pi.zero_apply] at hq'
    exact (ENNReal.toReal_eq_one_iff _).mp hq'
  refine ⟨q.prop, pin, fun t ht S a => ?_⟩
  let f := cylTest S a
  let B : ℕ := (insert 0 S).sup l1Norm
  have hxB (x : Site d) (hx : x ∈ insert 0 S) : inBox B x := by
    intro i
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (coord_natAbs_le x i).trans (Finset.le_sup hx)
  have happrox (L R : ℕ) (hR : B + L ≤ R) :
      |avgObs q (kernel t (boxFinset d R) f) - avgObs q f| ≤
        (insert 0 S).card * causalError d L t := by
    have hlocal (x : Site d) (hx : x ∈ insert 0 S) (y : Site d)
        (hy : ∀ i, |y i - x i| < (L : ℤ)) : inBox R y := by
      intro i
      calc
        |y i| = |(y i - x i) + x i| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ (R : ℤ) := by have h1 := hy i; have h2 := hxB x hx i; omega
    have ha (N : ℕ) (hRN : R ≤ K N) :
        |avgObs (occProb i0 M K N) (kernel t (boxFinset d R) f) -
          avgObs (occProb i0 M K N) f| ≤
          (insert 0 S).card * causalError d L t + t / ((N : ℝ) + 1) := by
      let T : ℝ := N + 1
      let U := boxFinset d (K N)
      let u := slope i0 M
      let g (l : List (Site d)) := f (pinned (run l u))
      let gR (l : List (Site d)) := kernel t (boxFinset d R) f (pinned (run l u))
      let gK (l : List (Site d)) := kernel t U f (pinned (run l u))
      have hT : 0 < T := by dsimp [T]; positivity
      have hg (l : List (Site d)) : 0 ≤ g l ∧ g l ≤ 1 := ⟨cylTest_nonneg _ _ _, cylTest_le_one _ _ _⟩
      have hgR (l : List (Site d)) : 0 ≤ gR l ∧ gR l ≤ 1 :=
        kernel_bounded ht _ (cylTest_nonneg _ _) (cylTest_le_one _ _) _
      have hgK (l : List (Site d)) : 0 ≤ gK l ∧ gK l ≤ 1 :=
        kernel_bounded ht _ (cylTest_nonneg _ _) (cylTest_le_one _ _) _
      have hwR := wordSummable_unit T U (fun l => (hgR l).1) (fun l => (hgR l).2)
      have hwK := wordSummable_unit T U (fun l => (hgK l).1) (fun l => (hgK l).2)
      have hpair : |cesaroMean T U gR - cesaroMean T U gK| ≤
          (insert 0 S).card * causalError d L t := by
        rw [abs_le]
        have hh (l : List (Site d)) := kernel_causal ht hRN S a (pinned (run l u)) hlocal
        have h1 := cesaroMean_le_const hT U (wordSummable_sub hwR hwK) _
          (fun l _ => (le_abs_self _).trans (hh l))
        have h2 := cesaroMean_le_const hT U (wordSummable_sub hwK hwR) _
          (fun l _ => (le_abs_self _).trans (by simpa only [abs_sub_comm (gK l) (gR l)] using hh l))
        rw [cesaroMean_sub hT U hwR hwK] at h1
        rw [cesaroMean_sub hT U hwK hwR] at h2
        constructor <;> linarith
      have hs : |cesaroMean T U gK - cesaroMean T U g| ≤ t / T := by
        have he : gK = fun l => setMean t U fun k => g (l ++ k) := by
          funext l
          unfold gK kernel
          simp only [g, pinned_run_append]
        rw [he]
        exact cesaro_window_bounded hT ht U (fun l => (hg l).1) (fun l => (hg l).2)
      rw [avgObs_occProb i0 M K N
        (continuous_kernel ht _ (continuous_cylTest S a) (cylTest_nonneg S a) (cylTest_le_one S a))
        (fun h => (kernel_bounded ht _ (cylTest_nonneg S a) (cylTest_le_one S a) h).1)
        (fun h => (kernel_bounded ht _ (cylTest_nonneg S a) (cylTest_le_one S a) h).2),
        avgObs_occProb i0 M K N (continuous_cylTest S a) (cylTest_nonneg S a) (cylTest_le_one S a)]
      change |cesaroMean T U gR - cesaroMean T U g| ≤ _
      calc
        _ = |(cesaroMean T U gR - cesaroMean T U gK) +
          (cesaroMean T U gK - cesaroMean T U g)| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add hpair hs)
    have h1 := (continuous_avgObs
      (continuous_kernel ht (boxFinset d R) (continuous_cylTest S a) (cylTest_nonneg S a) (cylTest_le_one S a))
      (fun h => (kernel_bounded ht _ (cylTest_nonneg S a) (cylTest_le_one S a) h).2)).continuousAt.tendsto.comp hq
    have h0 := (continuous_avgObs (continuous_cylTest S a) (cylTest_le_one S a)).continuousAt.tendsto.comp hq
    have hd : Tendsto (fun N : ℕ => t / ((N : ℝ) + 1)) F (𝓝 0) :=
      (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)).mono_left hF
    have hlim := (tendsto_const_nhds (x := (insert 0 S).card * causalError d L t)).add hd
    rw [add_zero] at hlim
    refine le_of_tendsto_of_tendsto ((h1.sub h0).abs) hlim ?_
    filter_upwards [hF (eventually_ge_atTop R)] with N hN
    exact ha N (hN.trans ((Nat.le_succ N).trans (hK N)))
  have he (R : ℕ) := finiteBoxProbability_eq q ht S a R
  refine (show Tendsto (fun R => avgObs q (kernel t (boxFinset d R) f)) atTop
    (𝓝 (avgObs q f)) from ?_).congr (fun R => (he R).symm) |>.mono_right (by rw [avgObs_cylTest])
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  have hh := (causalError_tendsto d t).const_mul ((insert 0 S).card : ℝ)
  simp only [mul_zero] at hh
  obtain ⟨L, hL⟩ := (eventually_atTop.mp (hh.eventually_lt_const hε))
  refine ⟨B + L, fun R hR => ?_⟩
  rw [Real.dist_eq]
  exact (happrox L R hR).trans_lt (hL L le_rfl)

private lemma inBox_l1Norm {d : ℕ} (x : Site d) : inBox (l1Norm x) x := by
  intro i
  rw [Int.abs_eq_natAbs]
  exact_mod_cast coord_natAbs_le x i

private lemma flat_reflect {d : ℕ} (l : List (Site d)) (x z : Site d) :
    run (l.map fun y => x - y) (0 : Heights d) (x - z) = run l 0 z := by
  have he : (l.map fun y => x - y) = (l.map (-·)).map (· + x) := by
    simp only [List.map_map]
    congr 1
    funext y
    simp only [Function.comp_apply]
    abel
  rw [he, sub_eq_neg_add, run_shift, run_neg]
  rfl

private lemma flat_symmetry_time {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (N L : ℕ)
    (x : Site d) (hx : inBox N x) (φ : ℤ → ℝ)
    (hφ0 : ∀ z, 0 ≤ φ z) (hφ1 : ∀ z, φ z ≤ 1) :
    |setMean s (boxFinset d (L + 2 * N)) (fun l => φ (pinned (run l (0 : Heights d)) x)) -
      setMean s (boxFinset d (L + 2 * N)) (fun l => φ (-pinned (run l (0 : Heights d)) x))| ≤
      4 * causalError d L s := by
  classical
  let U := boxFinset d (L + 2 * N)
  let ρ (y : Site d) := x - y
  let V := U.image ρ
  let W := U ∪ V
  let H : Finset (Site d) := {0, x}
  let f (l : List (Site d)) := φ (pinned (run l (0 : Heights d)) x)
  have hρ : Function.Injective ρ := fun a b he => by dsimp [ρ] at he; exact sub_right_injective he
  have hrefl (l : List (Site d)) : f (l.map ρ) = φ (-pinned (run l (0 : Heights d)) x) := by
    have h1 := flat_reflect l x (0 : Site d)
    have h2 := flat_reflect l x x
    dsimp [f, ρ, pinned]
    rw [sub_zero] at h1
    rw [sub_self] at h2
    rw [h1, h2]
    congr 1
    abel
  have hbase (a : Site d) (ha : a ∈ H) : inBox N a := by
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · intro j; simp
    · exact hx
  have hlocal (a : Site d) (ha : a ∈ H) (y : Site d)
      (hy : ∀ j, |y j - a j| < (L : ℤ)) : y ∈ U ∧ y ∈ V := by
    have hny (j : Fin d) : |y j| ≤ (L : ℤ) + N := by
      calc
        |y j| = |(y j - a j) + a j| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := by have := hy j; have := hbase a ha j; omega
    refine ⟨mem_boxFinset_iff.mpr (fun j => (hny j).trans (by push_cast; linarith)), ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨x - y, mem_boxFinset_iff.mpr (fun j => ?_), by dsimp [ρ]; abel⟩
    change |x j - y j| ≤ _
    exact (abs_sub _ _).trans (by have := hx j; have := hny j; push_cast; linarith)
  have hf0 (l : List (Site d)) : 0 ≤ f l := hφ0 _
  have hf1 (l : List (Site d)) : f l ≤ 1 := hφ1 _
  have hd (T : Finset (Site d)) (hTW : T ⊆ W)
      (hT : ∀ a ∈ H, ∀ y : Site d, (∀ j, |y j - a j| < (L : ℤ)) → y ∈ T) :
      |setMean s W f - setMean s T f| ≤ H.card * causalError d L s := by
    rw [← setMean_filter hs hTW (wordSummable_unit s T hf0 hf1)]
    refine setMean_causal_test hs W _ 0 H L
      (fun a ha y hy => decide_eq_true (hT a ha y hy)) hf0 hf1
      (fun _ => hf0 _) (fun _ => hf1 _) ?_
    intro l he
    dsimp [f, pinned]
    rw [he x (by simp [H]), he 0 (by simp [H])]
  rw [← setMean_congr s U (fun l _ => hrefl l), ← setMean_image_inj s U ρ hρ]
  change |setMean s U f - setMean s V f| ≤ _
  have h1 := hd U Finset.subset_union_left (fun a ha y hy => (hlocal a ha y hy).1)
  have h2 := hd V Finset.subset_union_right (fun a ha y hy => (hlocal a ha y hy).2)
  rw [abs_sub_comm] at h1
  have hc : (H.card : ℝ) ≤ 2 := by exact_mod_cast ((Finset.card_insert_le 0 {x}).trans (by simp))
  calc
    _ = |(setMean s U f - setMean s W f) + (setMean s W f - setMean s V f)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hc (causalError_nonneg (d := d) (L := L) hs)]

private lemma flat_symmetry_weak {d : ℕ} (i0 : Fin d) (L : ℕ → ℕ)
    (hL : ∀ N, causalError d (L N) ((N : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1))
    (q : ProbabilityMeasure (Heights d)) {F : Filter ℕ} [F.NeBot] (hF : F ≤ atTop)
    (hq : Tendsto (occProb i0 0 (fun N => L N + 2 * (N + 1))) F (𝓝 q))
    (x : Site d) (φ : ℤ → ℝ) (hφ0 : ∀ z, 0 ≤ φ z) (hφ1 : ∀ z, φ z ≤ 1) :
    avgObs q (fun h => φ (h x)) = avgObs q (fun h => φ (-h x)) := by
  let K (N : ℕ) := L N + 2 * (N + 1)
  let f (h : Heights d) := φ (h x)
  let g (h : Heights d) := φ (-h x)
  have hf : Continuous f := (continuous_of_discreteTopology (f := φ)).comp (continuous_apply x)
  have hg : Continuous g := (continuous_of_discreteTopology (f := fun z : ℤ => φ (-z))).comp (continuous_apply x)
  have ha (N : ℕ) (hN : l1Norm x ≤ N) :
      |avgObs (occProb i0 0 K N) f - avgObs (occProb i0 0 K N) g| ≤ 4 / ((N : ℝ) + 1) := by
    let T : ℝ := N + 1
    let U := boxFinset d (K N)
    let f₁ (l : List (Site d)) := f (pinned (run l 0))
    let g₁ (l : List (Site d)) := g (pinned (run l 0))
    have hT : 0 < T := by dsimp [T]; positivity
    have hwf := wordSummable_unit T U (fun l => hφ0 (pinned (run l 0) x))
      (fun l => hφ1 (pinned (run l 0) x))
    have hwg := wordSummable_unit T U (fun l => hφ0 (-pinned (run l 0) x))
      (fun l => hφ1 (-pinned (run l 0) x))
    have hs0 : slope i0 0 = 0 := by funext y; simp [slope]
    rw [avgObs_occProb i0 0 K N hf (fun _ => hφ0 _) (fun _ => hφ1 _),
      avgObs_occProb i0 0 K N hg (fun _ => hφ0 _) (fun _ => hφ1 _), hs0]
    change |cesaroMean T U f₁ - cesaroMean T U g₁| ≤ _
    rw [cesaroMean_eq_integral hT U hwf, cesaroMean_eq_integral hT U hwg, ← mul_sub,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / T)]
    have hbound (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
        |setMean s U f₁ - setMean s U g₁| ≤ 4 / T :=
      (flat_symmetry_time hs.1 (N + 1) (L N) x
        (fun j => (inBox_l1Norm x j).trans (by exact_mod_cast Nat.le_succ_of_le hN)) φ hφ0 hφ1).trans
        ((mul_le_mul_of_nonneg_left ((causalError_mono hs.1 hs.2).trans (hL N)) (by norm_num)).trans_eq (by ring))
    have hfi := setMean_intervalIntegrable hwf hT.le 0 T (by rw [Set.uIcc_of_le hT.le])
    have hgi := setMean_intervalIntegrable hwg hT.le 0 T (by rw [Set.uIcc_of_le hT.le])
    apply le_trans (mul_le_mul_of_nonneg_left (show
      |(∫ s in (0 : ℝ)..T, setMean s U f₁) - ∫ s in (0 : ℝ)..T, setMean s U g₁| ≤ 4 by
        rw [← intervalIntegral.integral_sub hfi hgi, abs_le]
        have hi := hfi.sub hgi
        have hup := intervalIntegral.integral_mono_on hT.le hi intervalIntegrable_const
          (fun s hs => (abs_le.mp (hbound s hs)).2)
        have hlo := intervalIntegral.integral_mono_on hT.le intervalIntegrable_const hi
          (fun s hs => (abs_le.mp (hbound s hs)).1)
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hup hlo
        have he : T * (4 / T) = 4 := by field_simp
        rw [he] at hup
        rw [show T * -(4 / T) = -4 by linarith [he, mul_neg T (4 / T)]] at hlo
        exact ⟨hlo, hup⟩) (by positivity))
    dsimp [T]
    ring_nf
    rfl
  have h1 := (continuous_avgObs hf (fun h => hφ1 _)).continuousAt.tendsto.comp hq
  have h2 := (continuous_avgObs hg (fun h => hφ1 _)).continuousAt.tendsto.comp hq
  have hd : Tendsto (fun N : ℕ => 4 / ((N : ℝ) + 1)) F (𝓝 0) :=
    (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)).mono_left hF
  have he := le_of_tendsto_of_tendsto ((h1.sub h2).abs) hd (show
    ∀ᶠ N in F, |avgObs (occProb i0 0 K N) f - avgObs (occProb i0 0 K N) g| ≤
      4 / ((N : ℝ) + 1) from (show ∀ᶠ N in F, l1Norm x ≤ N from hF (eventually_ge_atTop _)).mono ha)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm he (abs_nonneg _)))


private lemma weak_height_integrable {d : ℕ} (i0 : Fin d) (M : ℕ) (K : ℕ → ℕ)
    (hK : ∀ N, N + 1 ≤ K N) (q : ProbabilityMeasure (Heights d)) {F : Filter ℕ}
    [F.NeBot] (hq : Tendsto (occProb i0 M K) F (𝓝 q)) (x : Site d) :
    Integrable (fun h : Heights d => (h x : ℝ)) (q : Measure (Heights d)) := by
  let B : ℝ := (M + 2 * expRate d M) * l1Norm x
  have hcont : Continuous (fun h : Heights d => |(h x : ℝ)|) :=
    (continuous_of_discreteTopology (f := fun z : ℤ => |(z : ℝ)|)).comp (continuous_apply x)
  have hb := lintegral_le_of_weak hq hcont (b := fun _ => B) tendsto_const_nhds
    (Eventually.of_forall fun N => occupation_global_L1 (N := (N : ℝ) + 1)
      (by positivity) i0 M (K N) (by exact_mod_cast hK N) x)
  refine ⟨((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
    (measurable_pi_apply x)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simpa only [Real.norm_eq_abs] using hb.trans_lt ENNReal.ofReal_lt_top

private lemma flat_mean_zero {d : ℕ} (i0 : Fin d) (L : ℕ → ℕ)
    (hL : ∀ N, causalError d (L N) ((N : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1))
    (q : ProbabilityMeasure (Heights d)) {F : Filter ℕ} [F.NeBot] (hF : F ≤ atTop)
    (hq : Tendsto (occProb i0 0 (fun N => L N + 2 * (N + 1))) F (𝓝 q)) (x : Site d) :
    ∫ h : Heights d, (h x : ℝ) ∂(q : Measure (Heights d)) = 0 := by
  classical
  let e (h : Heights d) := h x
  let e' (h : Heights d) := -h x
  have he : Measurable e := measurable_pi_apply x
  have he' : Measurable e' := he.neg
  let μ := (q : Measure (Heights d))
  have hmap : Measure.map e μ = Measure.map e' μ := by
    apply Measure.ext_of_singleton
    intro z
    let φ (y : ℤ) : ℝ := if y = z then 1 else 0
    have h := flat_symmetry_weak i0 L hL q hF hq x φ
      (fun y => by dsimp [φ]; split_ifs <;> norm_num)
      (fun y => by dsimp [φ]; split_ifs <;> norm_num)
    have hf₁ : (fun h => ENNReal.ofReal (φ (e h))) = (e ⁻¹' {z}).indicator (1 : Heights d → ℝ≥0∞) := by
      funext h
      by_cases hh : e h = z <;> simp [φ, hh]
    have hf₂ : (fun h => ENNReal.ofReal (φ (e' h))) = (e' ⁻¹' {z}).indicator (1 : Heights d → ℝ≥0∞) := by
      funext h
      by_cases hh : e' h = z <;> simp [φ, hh]
    change (∫⁻ h, ENNReal.ofReal (φ (e h)) ∂μ).toReal =
      (∫⁻ h, ENNReal.ofReal (φ (e' h)) ∂μ).toReal at h
    rw [hf₁, hf₂, lintegral_indicator_one (he (measurableSet_singleton z)),
      lintegral_indicator_one (he' (measurableSet_singleton z))] at h
    rw [Measure.map_apply he (measurableSet_singleton z), Measure.map_apply he' (measurableSet_singleton z)]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h
  have h₁ := integral_map he.aemeasurable
    ((measurable_of_countable (fun z : ℤ => (z : ℝ))).aestronglyMeasurable (μ := Measure.map e μ))
  have h₂ := integral_map he'.aemeasurable
    ((measurable_of_countable (fun z : ℤ => (z : ℝ))).aestronglyMeasurable (μ := Measure.map e' μ))
  rw [hmap] at h₁
  have hsame := h₁.symm.trans h₂
  change (∫ h : Heights d, (h x : ℝ) ∂μ) = ∫ h : Heights d, ((-h x : ℤ) : ℝ) ∂μ at hsame
  simp only [Int.cast_neg, integral_neg] at hsame
  linarith

private lemma wordSummable_congr_words {d : ℕ} {t : ℝ} {U : Finset (Site d)}
    {f g : List (Site d) → ℝ} (hf : WordSummable t U f)
    (he : ∀ l, (∀ z ∈ l, z ∈ U) → f l = g l) : WordSummable t U g := by
  refine hf.congr fun m => ?_
  congr 1
  refine Finset.sum_congr rfl fun w _ => congrArg abs (he _ ?_)
  intro z hz
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
  exact u.2

private lemma wordSummable_run_any {d : ℕ} (i0 : Fin d) (R : ℕ) (t : ℝ) (h : Heights d) :
    WordSummable t (boxFinset d R) (fun l => (run l h 0 : ℝ)) := by
  classical
  let U := boxFinset d R
  let B := boxFinset d (R + 1)
  let C : ℤ := ∑ x ∈ B, |h x|
  let h' (x : Site d) := if x ∈ B then h x else 0
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hbound (x : Site d) : |h' x| ≤ C := by
    by_cases hx : x ∈ B
    · simpa [h', hx] using Finset.single_le_sum (f := fun z => |h z|)
        (fun _ _ => abs_nonneg _) hx
    · simp [h', hx, hC]
  have hw := wordSummable_run_slope i0 0 U t 0
  have he : slope i0 0 = 0 := by funext x; simp [slope]
  rw [he] at hw
  have hc : WordSummable t U (fun _ => (C : ℝ)) :=
    wordSummable_of_bdd U (abs_nonneg _) (fun _ => le_rfl)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) (wordSummable_add hw hc)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) (by positivity)
  let l := (List.ofFn w).map Subtype.val
  have hl : ∀ z ∈ l, inBox R z := by
    intro z hz
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
    exact mem_boxFinset_iff.mp u.2
  have hzero : inBox (R + 1) (0 : Site d) := by intro j; simp <;> positivity
  have hrun : run l h 0 = run l h' 0 :=
    run_eq_of_eq_on_box l hl (fun x hx => by have hb : x ∈ B := mem_boxFinset_iff.mpr hx; simp [h', hb]) _ hzero
  have h₁ := run_mono l (h₁ := h') (h₂ := fun _ => C) (fun x => (le_abs_self _).trans (hbound x)) 0
  have h₂ := run_mono l (h₁ := fun _ => -C) (h₂ := h') (fun x => (abs_le.mp (hbound x)).1) 0
  have hflat := slope_origin_nonneg i0 0 l
  rw [he] at hflat
  have hconst (c : ℤ) : run l (fun _ => c) 0 = run l 0 0 + c := by
    simpa using congrFun (run_add_const l 0 c) 0
  rw [hconst] at h₁ h₂
  change |(run l h 0 : ℝ)| ≤ |(run l 0 0 : ℝ) + (C : ℝ)|
  have hnn : 0 ≤ (run l 0 0 : ℝ) + (C : ℝ) := by exact_mod_cast add_nonneg hflat hC
  rw [hrun, abs_of_nonneg hnn, abs_le]
  constructor
  · exact_mod_cast (show -(run l 0 0 + C) ≤ run l h' 0 by omega)
  · exact_mod_cast h₁

private noncomputable def charArg {d : ℕ} (A : List (Site d) → Site d)
    (x : Site d) (l : List (Site d)) : ℝ := if A l = x then 1 else 0

private noncomputable def argCoeff {d : ℕ} (t : ℝ) (U : Finset (Site d))
    (A : List (Site d) → Site d) (x : Site d) : ℝ := setMean t U (charArg A x)

private lemma argCoeff_nonneg {d : ℕ} {t : ℝ} (ht : 0 ≤ t) (U : Finset (Site d))
    (A : List (Site d) → Site d) (x : Site d) : 0 ≤ argCoeff t U A x := by
  exact setMean_nonneg ht U fun l => by unfold charArg; split_ifs <;> norm_num

private lemma charArg_summable {d : ℕ} (t : ℝ) (U : Finset (Site d))
    (A : List (Site d) → Site d) (x : Site d) (c : ℝ) :
    WordSummable t U (fun l => charArg A x l * c) := by
  refine wordSummable_of_bdd U (abs_nonneg c) fun l => ?_
  unfold charArg
  split_ifs <;> simp

private lemma arg_finite_expectation {d : ℕ} (t : ℝ) (U B : Finset (Site d))
    (A : List (Site d) → Site d) (hA : ∀ l, (∀ x ∈ l, x ∈ U) → A l ∈ B)
    (v : Site d → ℝ) :
    WordSummable t U (fun l => v (A l)) ∧
      setMean t U (fun l => v (A l)) = ∑ x ∈ B, argCoeff t U A x * v x := by
  classical
  have h (l : List (Site d)) (hl : ∀ x ∈ l, x ∈ U) :
      (∑ x ∈ B, charArg A x l * v x) = v (A l) := by
    rw [Finset.sum_eq_single (A l)]
    · simp [charArg]
    · intro x _ hx; simp [charArg, Ne.symm hx]
    · exact fun h => (h (hA l hl)).elim
  have hs := wordSummable_finset_sum B (fun x l => charArg A x l * v x)
    (fun x _ => charArg_summable t U A x (v x))
  refine ⟨wordSummable_congr_words hs h, ?_⟩
  rw [← setMean_congr t U h, setMean_finset_sum B _ (fun x _ => charArg_summable t U A x (v x))]
  exact Finset.sum_congr rfl fun x _ => by
    simp_rw [mul_comm (charArg A x _) (v x)]
    rw [setMean_mul_const, mul_comm]
    rfl

private lemma argCoeff_total {d : ℕ} (t : ℝ) (U B : Finset (Site d))
    (A : List (Site d) → Site d) (hA : ∀ l, (∀ x ∈ l, x ∈ U) → A l ∈ B) :
    ∑ x ∈ B, argCoeff t U A x = 1 := by
  simpa [setMean_const] using (arg_finite_expectation t U B A hA (fun _ => 1)).2.symm

private lemma argSpread_support {d : ℕ} (i0 : Fin d) (R : ℕ) (l : List (Site d))
    (hl : ∀ x ∈ l, x ∈ boxFinset d R) :
    argSpread i0 l 0 ∈ boxFinset d (R + 1) :=
  mem_boxFinset_iff.mpr (argSpread_inBox i0 l
    (fun x hx => mem_boxFinset_iff.mp (hl x hx)) 0 (by intro j; simp <;> positivity))

private lemma argFlat_support {d : ℕ} (R : ℕ) (l : List (Site d))
    (hl : ∀ x ∈ l, x ∈ boxFinset d R) :
    argFlat l 0 ∈ boxFinset d (R + 1) :=
  mem_boxFinset_iff.mpr (argFlat_inBox l
    (fun x hx => mem_boxFinset_iff.mp (hl x hx)) 0 (by intro j; simp <;> positivity))

private noncomputable def excessMean {d : ℕ} (i0 : Fin d) (t : ℝ) (R : ℕ)
    (h : Heights d) : ℝ :=
  setMean t (boxFinset d R) (fun l => (run l h 0 : ℝ) - (h (argSpread i0 l 0) : ℝ))

private lemma excessMean_nonneg {d : ℕ} (i0 : Fin d) {t : ℝ} (ht : 0 ≤ t)
    (R : ℕ) (h : Heights d) : 0 ≤ excessMean i0 t R h :=
  setMean_nonneg ht _ fun l => sub_nonneg.mpr (by exact_mod_cast le_run_argSpread i0 l h 0)

private lemma continuous_excessMean {d : ℕ} (i0 : Fin d) (t : ℝ) (R : ℕ) :
    Continuous (excessMean i0 t R) := by
  classical
  rw [continuous_iff_continuousAt]
  intro h
  apply (continuousAt_congr (g := fun _ => excessMean i0 t R h) ?_).2 continuousAt_const
  have he : ∀ᶠ u in 𝓝 h, ∀ z ∈ boxFinset d (R + 1), u z = h z := by
    rw [eventually_all_finset]
    intro z _
    exact (continuous_apply z).continuousAt.preimage_mem_nhds
      ((isOpen_discrete {v : ℤ | v = h z}).mem_nhds rfl)
  filter_upwards [he] with u hu
  unfold excessMean
  apply setMean_congr
  intro l hl
  rw [hu _ (argSpread_support i0 R l hl)]
  rw [run_eq_of_eq_on_box l (fun z hz => mem_boxFinset_iff.mp (hl z hz))
    (fun x hx => hu x (mem_boxFinset_iff.mpr hx)) 0 (by intro j; simp <;> positivity)]

private noncomputable def advance {d : ℕ} (t : ℝ) (R : ℕ) (h : Heights d) : ℝ :=
  setMean t (boxFinset d R) fun l => (run l h 0 : ℝ)

private lemma advance_pin {d : ℕ} (i0 : Fin d) (t : ℝ) (R : ℕ) (h : Heights d) :
    advance t R (pinned h) = advance t R h - (h 0 : ℝ) := by
  unfold advance
  simp_rw [run_pinned, Int.cast_sub]
  rw [setMean_sub (wordSummable_run_any i0 R t h)
    (wordSummable_of_bdd _ (abs_nonneg _) (fun _ => le_rfl)), setMean_const]

private lemma advance_mono_radius {d : ℕ} (i0 : Fin d) {t : ℝ} (ht : 0 ≤ t) {R K : ℕ}
    (hRK : R ≤ K) (h : Heights d) : advance t R h ≤ advance t K h :=
  setMean_mono_set ht (boxFinset_mono hRK) (fun _ _ hsub => by exact_mod_cast run_sublist_le hsub h 0)
    (wordSummable_run_any i0 R t h) (wordSummable_run_any i0 K t h)

private lemma advance_upper {d : ℕ} (i0 : Fin d) {t : ℝ} (ht : 0 ≤ t)
    (R : ℕ) (h : Heights d) :
    advance t R h ≤ expRate d 0 * t + ∑ x ∈ boxFinset d (R + 1), |(h x : ℝ)| := by
  classical
  let B := boxFinset d (R + 1)
  let C : ℤ := ∑ x ∈ B, |h x|
  let h' (x : Site d) := if x ∈ B then h x else 0
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hbound (x : Site d) : h' x ≤ C := by
    by_cases hx : x ∈ B
    · exact (by simpa [h', hx] using le_abs_self (h x) : h' x ≤ |h x|).trans
        (Finset.single_le_sum (f := fun z => |h z|) (fun _ _ => abs_nonneg _) hx)
    · simp [h', hx, hC]
  have he : slope i0 0 = 0 := by funext x; simp [slope]
  have hh := wordSummable_run_slope i0 0 (boxFinset d R) t 0
  rw [he] at hh
  have hc : WordSummable t (boxFinset d R) (fun _ => (C : ℝ)) :=
    wordSummable_of_bdd _ (abs_nonneg _) (fun _ => le_rfl)
  have hb := setMean_le ht (wordSummable_run_any i0 R t h) (wordSummable_add hh hc) (fun l hl => by
    rw [run_eq_of_eq_on_box l (fun z hz => mem_boxFinset_iff.mp (hl z hz))
      (h₂ := h') (fun x hx => by have hb : x ∈ B := mem_boxFinset_iff.mpr hx; simp [h', hb]) 0 (by intro j; simp <;> positivity)]
    have hb' := run_mono l (h₁ := h') (h₂ := fun _ => C) hbound 0
    have hconst : run l (fun _ => C) 0 = run l 0 0 + C := by
      simpa using congrFun (run_add_const l 0 C) 0
    rw [hconst] at hb'
    exact_mod_cast hb')
  rw [setMean_add hh hc, setMean_const] at hb
  have hmean := mean_le_real i0 0 (boxFinset d R) ht
  rw [he] at hmean
  have hcast : (C : ℝ) = ∑ x ∈ B, |(h x : ℝ)| := by simp [C, Int.cast_abs]
  rw [hcast] at hb
  exact hb.trans (add_le_add hmean le_rfl)

private lemma advance_summable {d : ℕ} (i0 : Fin d) (M K R : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (T : ℝ) :
    WordSummable T (boxFinset d K) (fun l => advance t R (run l (slope i0 M))) := by
  let U := boxFinset d K
  let C : ℝ := expRate d 0 * t
  have hs := wordSummable_finset_sum (boxFinset d (R + 1))
    (fun x l => |(run l (slope i0 M) x : ℝ)|)
    (fun x _ => wordSummable_abs (wordSummable_run_slope i0 M U T x))
  have hc : WordSummable T U (fun _ => C) := wordSummable_of_bdd U (abs_nonneg _) (fun _ => le_rfl)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) (wordSummable_add hc hs)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) (by positivity)
  let l := (List.ofFn w).map Subtype.val
  have hp : 0 ≤ advance t R (run l (slope i0 M)) := by
    apply setMean_nonneg ht
    intro k
    rw [← run_append]
    exact_mod_cast slope_origin_nonneg i0 M (l ++ k)
  change |advance t R (run l (slope i0 M))| ≤
    |C + (∑ x ∈ boxFinset d (R + 1), |(run l (slope i0 M) x : ℝ)|)|
  exact (abs_of_nonneg hp).trans_le ((advance_upper i0 ht R _).trans (le_abs_self _))

private lemma Ebox_time_mono {d : ℕ} (i0 : Fin d) (M R : ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) : Ebox i0 M s R ≤ Ebox i0 M t R := by
  let U := boxFinset d R
  let f (l : List (Site d)) := (run l (slope i0 M) 0 : ℝ)
  have ht' : 0 ≤ t - s := sub_nonneg.mpr hst
  have hsplit : Ebox i0 M t R = setMean s U fun l => advance (t - s) R (run l (slope i0 M)) := by
    unfold Ebox
    rw [show t = s + (t - s) by ring]
    rw [setMean_add_time hs ht' U (wordSummable_run_slope i0 M U _ 0)]
    simp only [advance, run_append]
    rw [show s + (t - s) - s = t - s by ring]
  rw [hsplit]
  exact setMean_le hs (wordSummable_run_slope i0 M U s 0) (advance_summable i0 M R R ht' s)
    (fun l _ => by
      change f l ≤ setMean (t - s) U (fun k => (run k (run l (slope i0 M)) 0 : ℝ))
      rw [← setMean_const (t - s) U (f l)]
      exact setMean_le ht' (wordSummable_of_bdd U (abs_nonneg _) (fun _ => le_rfl))
        (wordSummable_run_any i0 R (t - s) _) fun k _ => by
          rw [← run_append]
          dsimp [f]
          exact_mod_cast run_sublist_le (List.sublist_append_left l k) (slope i0 M) 0)

private lemma Ebox_radius_mono {d : ℕ} (i0 : Fin d) (M : ℕ) {s : ℝ} (hs : 0 ≤ s)
    {R K : ℕ} (hRK : R ≤ K) : Ebox i0 M s R ≤ Ebox i0 M s K :=
  advance_mono_radius i0 hs hRK (slope i0 M)

private lemma advance_window_upper {d : ℕ} (i0 : Fin d) (M K : ℕ) {T t : ℝ}
    (hT : 0 < T) (ht : 0 ≤ t) :
    cesaroMean T (boxFinset d K) (fun l => advance t K (run l (slope i0 M))) -
      cesaroMean T (boxFinset d K) (fun l => (run l (slope i0 M) 0 : ℝ)) ≤
      (t / T) * Ebox i0 M (T + t) K := by
  let U := boxFinset d K
  let f (l : List (Site d)) := (run l (slope i0 M) 0 : ℝ)
  have hf := wordSummable_run_slope i0 M U (T + t) 0
  have he (l : List (Site d)) : advance t K (run l (slope i0 M)) =
      setMean t U (fun k => f (l ++ k)) := by simp [advance, U, f, run_append]
  simp_rw [he] at ⊢
  rw [cesaro_window hT ht U hf (by simpa only [he] using advance_summable i0 M K K ht T)]
  have hlow : 0 ≤ (∫ s in (0 : ℝ)..t, setMean s U f) :=
    intervalIntegral.integral_nonneg ht fun s hs =>
      setMean_nonneg hs.1 U fun l => by dsimp [f]; exact_mod_cast slope_origin_nonneg i0 M l
  have hup : (∫ s in T..(T + t), setMean s U f) ≤ t * Ebox i0 M (T + t) K := by
    calc
      _ ≤ ∫ _ in T..(T + t), Ebox i0 M (T + t) K := intervalIntegral.integral_mono_on (by linarith)
        (setMean_intervalIntegrable hf (by positivity) T (T + t) (by
          rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc hT.le le_rfl))
        intervalIntegrable_const (fun s hs => Ebox_time_mono i0 M K (hT.le.trans hs.1) hs.2)
      _ = _ := by simp
  calc
    _ ≤ (1 / T) * (t * Ebox i0 M (T + t) K) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    _ = _ := by ring

private lemma Ebox_boundary_error {d : ℕ} (i0 : Fin d) (M : ℕ) {s : ℝ} (hs : 0 ≤ s)
    {r K L : ℕ} (hr : r ≤ K) (hL : L ≤ r) {a : ℝ} (ha : 0 ≤ a) :
    Ebox i0 M s K - Ebox i0 M s r ≤
      a * causalError d L s + Real.exp (-a + expRate d M * s) := by
  classical
  let U := boxFinset d K
  let V := boxFinset d r
  let p (x : Site d) := decide (x ∈ V)
  let f (l : List (Site d)) := (run l (slope i0 M) 0 : ℝ)
  let J (l : List (Site d)) := run l (slope i0 M) 0 ≠ run (l.filter p) (slope i0 M) 0
  have hf := wordSummable_run_slope i0 M U s 0
  have hV := wordSummable_run_slope i0 M V s 0
  have h : WordSummable s U (fun l => if J l then f l else 0) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hf
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => by dsimp only; split_ifs <;> simp [f]) (by positivity)
  change setMean s U f - setMean s V f ≤ _
  rw [← setMean_filter hs (boxFinset_mono hr) hV,
    ← setMean_sub hf (wordSummable_filter hs (boxFinset_mono hr) hV)]
  have hb := setMean_le hs (wordSummable_sub hf (wordSummable_filter hs (boxFinset_mono hr) hV)) h
    (f := fun l => f l - f (l.filter p)) (fun l _ => by
      by_cases hJ : J l
      · rw [if_pos hJ]
        exact sub_le_self _ (by dsimp [f]; exact_mod_cast slope_origin_nonneg i0 M (l.filter p))
      · have he : f l = f (l.filter p) := congrArg Int.cast (not_not.mp hJ)
        rw [he, sub_self, if_neg hJ])
  have hc := setMean_causal_bound hs U p (slope i0 M) 0 L fun y hy =>
    decide_eq_true (mem_boxFinset_iff.mpr fun j => by
      have h := hy j
      simp only [Pi.zero_apply, sub_zero] at h
      exact h.le.trans (by exact_mod_cast hL))
  exact hb.trans ((tail_mean_le i0 M U hs J ha).trans
    (add_le_add (mul_le_mul_of_nonneg_left hc ha) le_rfl))

private lemma shift_lower_time {d : ℕ} (i0 : Fin d) (M K B : ℕ) (hBK : B ≤ K)
    (x : Site d) (hx : inBox B x) {s : ℝ} (hs : 0 ≤ s) :
    Ebox i0 M s (K - B) + (slope i0 M x : ℝ) ≤
      setMean s (boxFinset d K) (fun l => (run l (slope i0 M) x : ℝ)) := by
  rw [setMean_run_slope_shift i0 M _ s x]
  apply add_le_add_left
  apply setMean_mono_set hs
    (U := boxFinset d (K - B)) (V := (boxFinset d K).image (· - x))
  · intro y hy
    apply Finset.mem_image.mpr
    refine ⟨y + x, mem_boxFinset_iff.mpr (fun j => ?_), by abel⟩
    have hy' := mem_boxFinset_iff.mp hy j
    have hx' := hx j
    change |y j + x j| ≤ _
    exact (abs_add_le _ _).trans (by omega)
  · intro a b hsub
    exact_mod_cast run_sublist_le hsub (slope i0 M) 0
  · exact wordSummable_run_slope i0 M _ s 0
  · exact wordSummable_run_slope i0 M _ s 0

private lemma cesaro_shift_lower {d : ℕ} (i0 : Fin d) (M K B L : ℕ)
    (hBK : B ≤ K) (hL : L ≤ K - B) {T : ℝ} (hT : 0 < T)
    (x : Site d) (hx : inBox B x) :
    (slope i0 M x : ℝ) -
      ((expRate d M + 1) * T * causalError d L T + Real.exp (-T)) ≤
      cesaroMean T (boxFinset d K) (fun l => (pinned (run l (slope i0 M)) x : ℝ)) := by
  let U := boxFinset d K
  let A := expRate d M
  let D := (A + 1) * T * causalError d L T + Real.exp (-T)
  have hA : 0 ≤ A := by dsimp [A, expRate]; positivity
  have hC : 0 ≤ (A + 1) * T := by positivity
  let f (l : List (Site d)) := (pinned (run l (slope i0 M)) x : ℝ)
  have hf : WordSummable T U f := by
    simpa [f, pinned, Int.cast_sub] using wordSummable_sub
      (wordSummable_run_slope i0 M U T x) (wordSummable_run_slope i0 M U T 0)
  have hp (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
      (slope i0 M x : ℝ) - D ≤ setMean s U f := by
    have h1 := Ebox_boundary_error i0 M hs.1 (Nat.sub_le K B) hL hC
    have h2 := shift_lower_time i0 M K B hBK x hx hs.1
    have h3 : (A + 1) * T * causalError d L s + Real.exp (-((A + 1) * T) + A * s) ≤ D := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (causalError_mono hs.1 hs.2) hC
      · apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left hs.2 hA]
    have hb : Ebox i0 M s K - Ebox i0 M s (K - B) ≤ D := h1.trans h3
    simp only [f, pinned, Int.cast_sub]
    rw [setMean_sub (wordSummable_run_slope i0 M U s x) (wordSummable_run_slope i0 M U s 0)]
    change (slope i0 M x : ℝ) - D ≤ _ - Ebox i0 M s K
    linarith
  change (slope i0 M x : ℝ) - D ≤ cesaroMean T U f
  rw [cesaroMean_eq_integral hT U hf]
  have hi := intervalIntegral.integral_mono_on hT.le intervalIntegrable_const
    (setMean_intervalIntegrable hf hT.le 0 T (by rw [Set.uIcc_of_le hT.le])) hp
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
  have h := mul_le_mul_of_nonneg_left hi (show 0 ≤ 1 / T by positivity)
  rw [← mul_assoc, one_div_mul_cancel hT.ne', one_mul] at h
  exact h

private lemma excess_formula {d : ℕ} (i0 : Fin d) (t : ℝ) (R : ℕ) (h : Heights d) :
    excessMean i0 t R h = advance t R h -
      ∑ x ∈ boxFinset d (R + 1), argCoeff t (boxFinset d R) (fun l => argSpread i0 l 0) x * (h x : ℝ) := by
  have hA := arg_finite_expectation t (boxFinset d R) (boxFinset d (R + 1))
    (fun l => argSpread i0 l 0) (argSpread_support i0 R) (fun x => (h x : ℝ))
  unfold excessMean advance
  rw [setMean_sub (wordSummable_run_any i0 R t h) hA.1, hA.2]

-- The two ancestral sites depend only on the future word. A law with zero
-- coordinate means has zero mean for the difference of their initial heights.
private lemma excess_integral_ge_flat {d : ℕ} (i0 : Fin d) {t : ℝ} (ht : 0 ≤ t)
    (R : ℕ) (q : ProbabilityMeasure (Heights d))
    (hqI : ∀ x : Site d, Integrable (fun h : Heights d => (h x : ℝ)) (q : Measure (Heights d)))
    (hq0 : ∀ x : Site d, ∫ h : Heights d, (h x : ℝ) ∂(q : Measure (Heights d)) = 0) :
    ENNReal.ofReal (Ebox i0 0 t R) ≤ ∫⁻ h, ENNReal.ofReal (excessMean i0 t R h) ∂(q : Measure (Heights d)) := by
  classical
  let U := boxFinset d R
  let B := boxFinset d (R + 1)
  let b (x : Site d) := argCoeff t U (fun l => argFlat l 0) x -
    argCoeff t U (fun l => argSpread i0 l 0) x
  let f (h : Heights d) : ℝ := Ebox i0 0 t R + ∑ x ∈ B, b x * (h x : ℝ)
  have hf (h : Heights d) : f h ≤ excessMean i0 t R h := by
    have hA := arg_finite_expectation t U B (fun l => argFlat l 0) (argFlat_support R) (fun x => (h x : ℝ))
    have hs := wordSummable_run_slope i0 0 U t 0
    have hs0 : slope i0 0 = 0 := by funext x; simp [slope]
    rw [hs0] at hs
    have hl := setMean_le ht (wordSummable_add hs hA.1) (wordSummable_run_any i0 R t h)
      (fun l _ => by
        have e := le_run_argFlat l h 0
        exact_mod_cast (show run l 0 0 + h (argFlat l 0) ≤ run l h 0 by omega))
    rw [setMean_add hs hA.1, hA.2] at hl
    change setMean t U (fun l => (run l 0 0 : ℝ)) + _ ≤ advance t R h at hl
    rw [excess_formula]
    dsimp [f, b, B, U]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    unfold Ebox
    rw [hs0]
    linarith
  have hi : Integrable f (q : Measure (Heights d)) :=
    (integrable_const _).add (integrable_finset_sum _ fun x _ => (hqI x).const_mul (b x))
  have hI : (∫ h, f h ∂(q : Measure (Heights d))) = Ebox i0 0 t R := by
    unfold f
    rw [integral_add (integrable_const _) (integrable_finset_sum _ fun x _ => (hqI x).const_mul _)]
    rw [integral_finset_sum _ (fun x _ => (hqI x).const_mul _)]
    simp_rw [integral_const_mul, hq0, mul_zero]
    simp
  have hp : Integrable (fun h => max (f h) 0) (q : Measure (Heights d)) := hi.sup (integrable_const _)
  rw [← hI]
  refine (ENNReal.ofReal_le_ofReal (integral_mono hi hp (fun h => le_max_left _ _))).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hp (Eventually.of_forall fun _ => le_max_right _ _)]
  refine lintegral_mono fun h => ENNReal.ofReal_le_ofReal
    (max_le (hf h) (excessMean_nonneg i0 ht R h))

private lemma cesaroMean_mul_const {d : ℕ} (T : ℝ) (U : Finset (Site d)) (c : ℝ)
    (f : List (Site d) → ℝ) :
    cesaroMean T U (fun l => c * f l) = c * cesaroMean T U f := by
  unfold cesaroMean
  simp_rw [← Finset.mul_sum, mul_left_comm (cesaroWeight _ _ _), tsum_mul_left]

private lemma wordSummable_mul_const {d : ℕ} {T : ℝ} {U : Finset (Site d)} {f : List (Site d) → ℝ}
    (hf : WordSummable T U f) (c : ℝ) : WordSummable T U (fun l => c * f l) := by
  unfold WordSummable at *
  simpa only [abs_mul, ← Finset.mul_sum, mul_left_comm (|T| ^ _ / _)] using hf.mul_left |c|

private lemma cesaroMean_finset_sum {ι : Type*} {d : ℕ} {T : ℝ} {U : Finset (Site d)}
    (hT : 0 < T) (S : Finset ι) (f : ι → List (Site d) → ℝ)
    (hf : ∀ x ∈ S, WordSummable T U (f x)) :
    cesaroMean T U (fun l => ∑ x ∈ S, f x l) = ∑ x ∈ S, cesaroMean T U (f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [cesaroMean_const hT]
  | insert x S hx ih =>
    have hS : ∀ y ∈ S, WordSummable T U (f y) := fun y hy => hf y (Finset.mem_insert_of_mem hy)
    simp only [Finset.sum_insert hx]
    rw [cesaroMean_add hT U (hf x (Finset.mem_insert_self _ _)) (wordSummable_finset_sum S f hS), ih hS]

private lemma spread_arg_expectation {d : ℕ} (i0 : Fin d) (M n R : ℕ) :
    ∑ x ∈ boxFinset d (R + 1), argCoeff (n : ℝ) (boxFinset d R) (fun l => argSpread i0 l 0) x *
      (slope i0 M x : ℝ) = M * spreadBoxMean i0 n R := by
  rw [← (arg_finite_expectation (n : ℝ) _ _ (fun l => argSpread i0 l 0)
    (argSpread_support i0 R) (fun x => (slope i0 M x : ℝ))).2]
  unfold spreadBoxMean
  rw [← setMean_mul_const]
  apply setMean_congr
  intro l _
  have hs : slope i0 1 = fun y => y i0 := by funext y; simp [slope]
  rw [hs]
  simp only [slope, Int.cast_mul, Int.cast_natCast, argSpread_coord]

-- Compare the mixed-box advance to an advance in the large box. The
-- time-window difference bounds the advance, while the translated-box bound
-- retains the initial slope at the spread ancestor.
private lemma cesaro_excess_upper {d : ℕ} (i0 : Fin d) (M K R L n : ℕ)
    (hRK : R + 1 ≤ K) (hL : L ≤ K - (R + 1)) {T : ℝ} (hT : 0 < T) :
    let f := fun l => excessMean i0 (n : ℝ) R (pinned (run l (slope i0 M)))
    let U := boxFinset d K
    WordSummable T U f ∧ cesaroMean T U f ≤
      ((n : ℝ) / T) * Ebox i0 M (T + n) K - M * spreadBoxMean i0 n R +
        ((expRate d M + 1) * T * causalError d L T + Real.exp (-T)) := by
  let t : ℝ := n
  let U := boxFinset d K
  let B := boxFinset d (R + 1)
  let b (x : Site d) := argCoeff t (boxFinset d R) (fun l => argSpread i0 l 0) x
  let f (l : List (Site d)) := excessMean i0 t R (pinned (run l (slope i0 M)))
  let D := (expRate d M + 1) * T * causalError d L T + Real.exp (-T)
  let H (l : List (Site d)) := run l (slope i0 M)
  let G (l : List (Site d)) := advance t R (H l)
  let g (l : List (Site d)) := (H l 0 : ℝ)
  let P (x : Site d) (l : List (Site d)) := (pinned (H l) x : ℝ)
  let J (l : List (Site d)) := ∑ x ∈ B, b x * P x l
  have ht : 0 ≤ t := Nat.cast_nonneg n
  have e (l : List (Site d)) : f l = G l - g l - J l := by
    dsimp [f, G, g, J, P]
    rw [excess_formula, advance_pin i0]
  have hG := advance_summable i0 M K R ht T
  have hg := wordSummable_run_slope i0 M U T 0
  have hP (x : Site d) : WordSummable T U (P x) := by
    simpa [P, H, pinned, Int.cast_sub] using wordSummable_sub
      (wordSummable_run_slope i0 M U T x) hg
  have hJ : WordSummable T U J :=
    wordSummable_finset_sum B (fun x l => b x * P x l) (fun x _ => wordSummable_mul_const (hP x) (b x))
  have ef : f = fun l => G l - g l - J l := funext e
  have hf : WordSummable T U f := ef ▸ wordSummable_sub (wordSummable_sub hG hg) hJ
  change WordSummable T U f ∧ cesaroMean T U f ≤ _
  refine ⟨hf, ?_⟩
  rw [ef]
  rw [cesaroMean_sub hT U (wordSummable_sub hG hg) hJ, cesaroMean_sub hT U hG hg]
  have ha := cesaroMean_le hT U hG (advance_summable i0 M K K ht T) fun l _ =>
    advance_mono_radius i0 ht (Nat.le_of_succ_le hRK) (H l)
  have hb := advance_window_upper i0 M K hT ht
  have hc : (M : ℝ) * spreadBoxMean i0 n R - D ≤ cesaroMean T U J := by
    unfold J
    rw [cesaroMean_finset_sum hT B _ (fun x _ => wordSummable_mul_const (hP x) (b x))]
    simp_rw [cesaroMean_mul_const]
    have hsum := Finset.sum_le_sum (s := B) (fun x hx =>
      mul_le_mul_of_nonneg_left
        (cesaro_shift_lower i0 M K (R + 1) L hRK hL hT x (mem_boxFinset_iff.mp hx))
        (argCoeff_nonneg ht (boxFinset d R) (fun l => argSpread i0 l 0) x))
    change (∑ x ∈ B, b x * ((slope i0 M x : ℝ) - D)) ≤ ∑ x ∈ B, b x * cesaroMean T U (P x) at hsum
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
    have hb1 : ∑ x ∈ B, b x = 1 :=
      argCoeff_total t (boxFinset d R) B (fun l => argSpread i0 l 0) (argSpread_support i0 R)
    rw [hb1, one_mul, spread_arg_expectation i0 M n R] at hsum
    exact hsum
  linarith

private lemma Ebox_upper_spread {d : ℕ} (i0 : Fin d) (M n R : ℕ) :
    Ebox i0 M (n : ℝ) R ≤ Ebox i0 0 (n : ℝ) R + M * spreadBoxMean i0 n R := by
  let U := boxFinset d R
  have hs0 : slope i0 0 = 0 := by funext x; simp [slope]
  have hsp := wordSummable_mul_const (wordSummable_spread i0 U n 0) (M : ℝ)
  have hfl := wordSummable_run_slope i0 0 U n 0
  have h := setMean_le (Nat.cast_nonneg n) (wordSummable_run_slope i0 M U n 0)
    (wordSummable_add hfl hsp) (fun l _ => by
      have hu := run_slope_le M l (h := slope i0 M) (r := slope i0 1) (u := 0)
        (fun x => by simp [slope]) 0
      change (run l (slope i0 M) 0 : ℝ) ≤ (run l (slope i0 0) 0 : ℝ) +
        (M : ℝ) * (spreadRun l (slope i0 1) 0 : ℝ)
      rw [hs0]
      exact_mod_cast (show run l (slope i0 M) 0 ≤ run l 0 0 +
        (M : ℤ) * spreadRun l (slope i0 1) 0 by omega))
  rw [setMean_add hfl hsp, setMean_mul_const] at h
  exact h

private lemma decay_schedule (d : ℕ) :
    ∃ L : ℕ → ℕ, ∀ N, causalError d (L N) ((N : ℝ) + 1) ≤ 1 / (((N : ℝ) + 1) ^ 2) := by
  have h (N : ℕ) : ∃ L, causalError d L ((N : ℝ) + 1) ≤ 1 / (((N : ℝ) + 1) ^ 2) :=
    ((causalError_tendsto d _).eventually_le_const (by positivity)).exists
  exact ⟨fun N => (h N).choose, fun N => (h N).choose_spec⟩

set_option maxHeartbeats 800000 in
private lemma solution_aux :
    OMA.R_arxiv_2110_10294_R2.H2 := by
  classical
  intro d hd g V hg hV
  let i0 : Fin d := ⟨0, hd⟩
  have hg' (M n : ℕ) : Tendsto (fun R => Ebox i0 M (n : ℝ) R) atTop (𝓝 (g M n)) := by
    have he (R : ℕ) := setMean_boxFinset (d := d) (R := R) (n : ℝ)
      (fun l => (run l (slope i0 M) 0 : ℝ))
    simp_rw [← run_ofFn_map] at he
    exact (hg M n).congr (fun R => (he R).symm)
  have hEg (M n R : ℕ) : Ebox i0 M (n : ℝ) R ≤ g M n := by
    refine ge_of_tendsto (hg' M n) ?_
    filter_upwards [eventually_ge_atTop R] with K hK
    exact Ebox_radius_mono i0 M (Nat.cast_nonneg n) hK
  obtain ⟨γ, v, hγ, hv, _⟩ := OMA.R_arxiv_2110_10294_R2.rates
    (fun _ => spreadBoxMean i0) (fun _ => expRate d 1)
    (fun _ => spreadBoxMean_zero i0) (fun _ => spreadBoxMean_le i0)
    (fun _ => spreadBoxMean_superadd i0)
  let c := v 0
  have hub (M : ℕ) : V M ≤ V 0 + (M : ℝ) * c := by
    have hfinite (n : ℕ) : g M n ≤ g 0 n + (M : ℝ) * γ 0 n :=
      le_of_tendsto_of_tendsto (hg' M n) ((hg' 0 n).add ((hγ 0 n).const_mul (M : ℝ)))
        (Eventually.of_forall (Ebox_upper_spread i0 M n))
    refine le_of_tendsto_of_tendsto (hV M) ((hV 0).add ((hv 0).const_mul (M : ℝ))) ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have h := div_le_div_of_nonneg_right (hfinite n) (Nat.cast_nonneg (α := ℝ) n)
    simpa only [add_div, mul_div_assoc] using h
  obtain ⟨L, hL⟩ := decay_schedule d
  let K (N : ℕ) := L N + 2 * (N + 1)
  have hK (N : ℕ) : N + 1 ≤ K N := by dsimp [K]; omega
  have hL' (N : ℕ) : causalError d (L N) ((N : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
    refine (hL N).trans ?_
    have h : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
  have hcluster (M : ℕ) :
      ∃ q : ProbabilityMeasure (Heights d), ∃ F : Filter ℕ,
        F.NeBot ∧ F ≤ atTop ∧ Tendsto (occProb i0 M K) F (𝓝 q) :=
    compact_cluster (occProb i0 M K)
      (fun x => ENNReal.ofReal ((M + 2 * expRate d M) * l1Norm x))
      (fun _ => ENNReal.ofReal_ne_top)
      (fun N x => occupation_global_L1 (N := (N : ℝ) + 1) (by positivity)
        i0 M (K N) (by exact_mod_cast hK N) x)
  choose q F hne hFt hq using hcluster
  let μ (M : ℕ) : Measure (Heights d) := q M
  refine ⟨μ, c, ?_, ?_⟩
  · intro M
    letI : (F M).NeBot := hne M
    exact occProb_invariant i0 M K hK (q M) (F M) (hFt M) (hq M)
  intro M heq
  have hqI (x : Site d) : Integrable (fun h : Heights d => (h x : ℝ)) (q 0 : Measure (Heights d)) := by
    letI : (F 0).NeBot := hne 0
    exact weak_height_integrable i0 0 K hK (q 0) (hq 0) x
  have hq0 (x : Site d) : ∫ h : Heights d, (h x : ℝ) ∂(q 0 : Measure (Heights d)) = 0 := by
    letI : (F 0).NeBot := hne 0
    exact flat_mean_zero i0 L hL' (q 0) (hFt 0) (hq 0) x
  letI : (F M).NeBot := hne M
  let T (N : ℕ) : ℝ := (N : ℝ) + 1
  have hT (N : ℕ) : 0 < T N := by dsimp [T]; positivity
  have hTlim : Tendsto T atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun N => 1 / T N) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hTlim
  have hdecay : Tendsto (fun N => (expRate d M + 1) / T N + Real.exp (-(T N))) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add, mul_one_div, Function.comp_def] using
      ((tendsto_const_nhds (x := expRate d M + 1)).mul hinv).add
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hTlim))
  have hlow (n R : ℕ) : Ebox i0 0 (n : ℝ) R + M * spreadBoxMean i0 n R ≤ n * V M := by
    let f := excessMean i0 (n : ℝ) R
    let C := (M : ℝ) * spreadBoxMean i0 n R
    let b (N : ℕ) := ((n : ℝ) / T N) * g M (N + 1 + n) - C +
      ((expRate d M + 1) / T N + Real.exp (-(T N)))
    have hb : Tendsto b atTop (𝓝 ((n : ℝ) * V M - C)) := by
      have hn : Tendsto (fun N : ℕ => N + (1 + n)) atTop atTop :=
        tendsto_atTop_atTop.mpr fun k => ⟨k, fun a ha => ha.trans (Nat.le_add_right a (1 + n))⟩
      have hratio := (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (n : ℝ))).mul hinv)
      simp only [mul_zero, add_zero] at hratio
      have hv' := (hV M).comp hn
      have hprod := ((tendsto_const_nhds (x := (n : ℝ))).mul hratio).mul hv'
      simp only [mul_one] at hprod
      refine ((hprod.sub_const C).add hdecay).congr' ?_ |>.mono_right (by rw [add_zero])
      filter_upwards [] with N
      dsimp [b, T]
      push_cast
      rw [show N + (1 + n) = N + 1 + n by omega]
      push_cast
      field_simp
      <;> ring
    have he (N : ℕ) (hN : R + 1 ≤ N) :
        (∫⁻ h, ENNReal.ofReal (f h) ∂(occProb i0 M K N : Measure (Heights d))) ≤
          ENNReal.ofReal (b N) ∧ 0 ≤ b N := by
      have hRK : R + 1 ≤ K N := hN.trans ((Nat.le_succ N).trans (hK N))
      have hLK : L N ≤ K N - (R + 1) := by dsimp [K]; omega
      obtain ⟨hw, hu⟩ := cesaro_excess_upper i0 M (K N) R (L N) n hRK hLK (hT N)
      have hG : Ebox i0 M (T N + n) (K N) ≤ g M (N + 1 + n) := by
        simpa only [T, Nat.cast_add, Nat.cast_one] using hEg M (N + 1 + n) (K N)
      have hD : (expRate d M + 1) * T N * causalError d (L N) (T N) ≤ (expRate d M + 1) / T N := by
        have hA : 0 ≤ expRate d M + 1 := by unfold expRate; positivity
        refine (mul_le_mul_of_nonneg_left (hL N) (mul_nonneg hA (hT N).le)).trans_eq ?_
        field_simp [(hT N).ne'] <;> rfl
      have hc : cesaroMean (T N) (boxFinset d (K N)) (fun l => f (pinned (run l (slope i0 M)))) ≤ b N := by
        have hh := mul_le_mul_of_nonneg_left hG (show 0 ≤ (n : ℝ) / T N by positivity)
        dsimp [b, C, f] at *
        linarith
      refine ⟨?_, (cesaroMean_nonneg (hT N) _ (fun h => excessMean_nonneg i0 (Nat.cast_nonneg n) R _)).trans hc⟩
      change (∫⁻ h, ENNReal.ofReal (f h) ∂occupation (T N) (boxFinset d (K N)) (slope i0 M)) ≤ _
      rw [occupation_lintegral (hT N) _ _ _ (continuous_excessMean i0 (n : ℝ) R).measurable
        (excessMean_nonneg i0 (Nat.cast_nonneg n) R) hw]
      exact ENNReal.ofReal_le_ofReal hc
    have heb : ∀ᶠ N in F M, (∫⁻ h, ENNReal.ofReal (f h) ∂(occProb i0 M K N : Measure (Heights d))) ≤
        ENNReal.ofReal (b N) ∧ 0 ≤ b N := by
      filter_upwards [hFt M (eventually_ge_atTop (R + 1))] with N hN
      exact he N hN
    have hb' := hb.mono_left (hFt M)
    have hupper := lintegral_le_of_weak (hq M) (continuous_excessMean i0 (n : ℝ) R) hb'
      (heb.mono fun _ h => h.1)
    have hnn : 0 ≤ (n : ℝ) * V M - C := le_of_tendsto_of_tendsto tendsto_const_nhds hb'
      (heb.mono fun _ h => h.2)
    change (q M : Measure (Heights d)) = (q 0 : Measure (Heights d)) at heq
    rw [heq] at hupper
    have h := (excess_integral_ge_flat i0 (Nat.cast_nonneg n) R (q 0) hqI hq0).trans hupper
    have hh := (ENNReal.ofReal_le_ofReal_iff hnn).mp h
    dsimp [C] at hh
    linarith
  have hgl (n : ℕ) : g 0 n + (M : ℝ) * γ 0 n ≤ n * V M :=
    le_of_tendsto ((hg' 0 n).add ((hγ 0 n).const_mul (M : ℝ)))
      (Eventually.of_forall (hlow n))
  have hVl : V 0 + (M : ℝ) * c ≤ V M := by
    refine le_of_tendsto ((hV 0).add ((hv 0).const_mul (M : ℝ))) ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← mul_div_assoc, ← add_div, div_le_iff₀ hn']
    simpa only [mul_comm (V M)] using hgl n
  exact le_antisymm (hub M) hVl

end OMA.P_arxiv_2110_10294_R2_H2

theorem OMA.solution : OMA.R_arxiv_2110_10294_R2.H2 :=
  OMA.P_arxiv_2110_10294_R2_H2.solution_aux
