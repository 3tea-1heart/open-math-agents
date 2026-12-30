import OMAReductions.R_efx_existence_additive_R2

-- Reduction efx-existence-additive.R2.H2.R1 of step efx-existence-additive.R2.H2
-- Credit: @qixingyiguan

namespace OMA.R_efx_existence_additive_R2_H2_R1

open Finset OMA.S_efx_existence_additive

/-- If every bundle is envied, a permutation makes a strict Pareto improvement.
A minimal nonempty forward invariant set of the chosen enviers is a cycle. -/
private lemma rotate {n : ℕ} (hn : 0 < n) (u : Fin n → Fin n → ℝ)
    (h : ∀ j, ∃ i, u i i < u i j) :
    ∃ p : Equiv.Perm (Fin n), (∀ i, u i i ≤ u i (p i)) ∧ ∃ i, u i i < u i (p i) := by
  classical
  choose f hf using h
  let L := (univ : Finset (Finset (Fin n))).filter
    (fun S => S.Nonempty ∧ ∀ i ∈ S, f i ∈ S)
  have ne : L.Nonempty := ⟨univ, mem_filter.mpr
    ⟨mem_univ _, ⟨⟨0, hn⟩, mem_univ _⟩, fun _ _ => mem_univ _⟩⟩
  obtain ⟨S, hs, least⟩ := exists_min_image L Finset.card ne
  obtain ⟨_, ⟨x,hx⟩, closed⟩ := mem_filter.mp hs
  have sub : S.image f ⊆ S := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact closed z hz
  have eq : S.image f = S := eq_of_subset_of_card_le sub (least _ (mem_filter.mpr
    ⟨mem_univ _, ⟨f x, mem_image_of_mem _ hx⟩, fun y hy => mem_image_of_mem _ (sub hy)⟩))
  let q := fun j => if j ∈ S then f j else j
  have onto : Function.Surjective q := by
    intro y
    by_cases hy : y ∈ S
    · obtain ⟨z,hz,e⟩ := mem_image.mp (show y ∈ S.image f by rwa [eq])
      exact ⟨z, by simpa [q,hz] using e⟩
    · exact ⟨y, if_neg hy⟩
  let e := Equiv.ofBijective q ⟨Finite.injective_iff_surjective.mpr onto, onto⟩
  have better (j) (hj : j ∈ S) : u (e j) (e j) < u (e j) j := by
    have ee : e j = f j := if_pos hj
    rw [ee]
    exact hf j
  refine ⟨e.symm, ?_, e x, by simpa using better x hx⟩
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  rw [e.symm_apply_apply]
  by_cases hj : j ∈ S
  · exact (better j hj).le
  · rw [show e j = j from if_neg hj]

/-- Two goods cover all last choices, but neither alone does. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (w : Fin n → Fin m → ℝ), 0 < n → (∀ i g, 0 < w i g) →
    (∀ i, Function.Injective (fun A : Finset (Fin m) => ∑ g ∈ A, w i g)) →
    ∀ S : Finset (Fin m), S.Nonempty →
    (¬ ∃ g ∈ S, ∀ i, ∀ x ∈ S, w i g ≤ w i x) →
    (∃ a ∈ S, ∃ b ∈ S, ∀ i, (∀ x ∈ S, w i a ≤ w i x) ∨ (∀ x ∈ S, w i b ≤ w i x)) →
    ∃ B : Fin n → Finset (Fin m),
      (∀ g, g ∈ S ↔ ∃ j, g ∈ B j) ∧
      (∀ g i j, g ∈ B i → g ∈ B j → i = j) ∧
      ∀ i j g, g ∈ B j → (∑ x ∈ B j, w i x) ≤ (∑ x ∈ B i, w i x) + w i g

/-- Every pair misses some agent's last choice. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (w : Fin n → Fin m → ℝ), 0 < n → (∀ i g, 0 < w i g) →
    (∀ i, Function.Injective (fun A : Finset (Fin m) => ∑ g ∈ A, w i g)) →
    ∀ S : Finset (Fin m), S.Nonempty →
    (¬ ∃ g ∈ S, ∀ i, ∀ x ∈ S, w i g ≤ w i x) →
    (¬ ∃ a ∈ S, ∃ b ∈ S, ∀ i, (∀ x ∈ S, w i a ≤ w i x) ∨ (∀ x ∈ S, w i b ≤ w i x)) →
    ∃ B : Fin n → Finset (Fin m),
      (∀ g, g ∈ S ↔ ∃ j, g ∈ B j) ∧
      (∀ g i j, g ∈ B i → g ∈ B j → i = j) ∧
      ∀ i j g, g ∈ B j → (∑ x ∈ B j, w i x) ≤ (∑ x ∈ B i, w i x) + w i g

theorem main : H1 → H2 → OMA.R_efx_existence_additive_R2.H2 := by
  classical
  intro two many n m w hn pos inj _
  let val := fun (i : Fin n) (A : Finset (Fin m)) => ∑ x ∈ A, w i x
  let valid := fun (S : Finset (Fin m)) (B : Fin n → Finset (Fin m)) =>
    (∀ g, g ∈ S ↔ ∃ j, g ∈ B j) ∧
    (∀ g i j, g ∈ B i → g ∈ B j → i = j) ∧
    ∀ i j g, g ∈ B j → val i (B j) ≤ val i (B i) + w i g
  have solve (S : Finset (Fin m)) : ∃ B, valid S B := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases ne : S.Nonempty
      swap
      · rw [not_nonempty_iff_eq_empty.mp ne]
        exact ⟨fun _ => ∅, by simp [valid]⟩
      by_cases last : ∃ g ∈ S, ∀ i, ∀ x ∈ S, w i g ≤ w i x
      swap
      · by_cases pair : ∃ a ∈ S, ∃ b ∈ S, ∀ i, (∀ x ∈ S, w i a ≤ w i x) ∨
            (∀ x ∈ S, w i b ≤ w i x)
        · exact two n m w hn pos inj S ne last pair
        · exact many n m w hn pos inj S ne last pair
      obtain ⟨g,hg,least⟩ := last
      let L := univ.filter (valid (S.erase g))
      have ex : L.Nonempty := by
        obtain ⟨B,hB⟩ := ih _ (erase_ssubset hg)
        exact ⟨B, mem_filter.mpr ⟨mem_univ _,hB⟩⟩
      obtain ⟨B,hB,maximal⟩ := exists_max_image L (fun B => ∑ i, val i (B i)) ex
      obtain ⟨cover,uniq,fair⟩ := (mem_filter.mp hB).2
      have source : ∃ j, ∀ i, val i (B j) ≤ val i (B i) := by
        by_contra! bad
        obtain ⟨p,weak,k,strict⟩ := rotate hn (fun i j => val i (B j)) bad
        have ok : valid (S.erase g) (fun i => B (p i)) := by
          refine ⟨fun x => ?_, fun x i j hi hj => p.injective (uniq x _ _ hi hj),
            fun i j x hx => (fair i (p j) x hx).trans (add_le_add_left (weak i) _)⟩
          rw [cover]
          constructor
          · rintro ⟨j,hj⟩
            exact ⟨p.symm j, by simpa using hj⟩
          · rintro ⟨j,hj⟩
            exact ⟨p j,hj⟩
        exact (not_lt_of_ge (maximal _ (mem_filter.mpr ⟨mem_univ _,ok⟩)))
          (sum_lt_sum (fun i _ => weak i) ⟨k,mem_univ _,strict⟩)
      obtain ⟨r,hr⟩ := source
      let C := fun i => if i = r then insert g (B i) else B i
      have old (j x) (hx : x ∈ B j) : x ≠ g ∧ x ∈ S :=
        mem_erase.mp ((cover x).mpr ⟨j,hx⟩)
      have mem (i x) : x ∈ C i ↔ (i = r ∧ x = g) ∨ x ∈ B i := by
        by_cases h : i = r <;> simp [C,h]
      have fresh : g ∉ B r := fun h => (old r g h).1 rfl
      have grow (i) : val i (B i) ≤ val i (C i) := by
        by_cases h : i = r
        · simp only [C, if_pos h, val, sum_insert (show g ∉ B i by rwa [h])]
          exact le_add_of_nonneg_left (pos i g).le
        · simp [C,h]
      refine ⟨C, ?_, ?_, ?_⟩
      · intro x
        constructor
        · intro hx
          by_cases h : x = g
          · exact ⟨r,(mem r x).mpr (Or.inl ⟨rfl,h⟩)⟩
          obtain ⟨j,hj⟩ := (cover x).mp (mem_erase.mpr ⟨h,hx⟩)
          exact ⟨j,(mem j x).mpr (Or.inr hj)⟩
        · rintro ⟨j,hj⟩
          rcases (mem j x).mp hj with ⟨_,rfl⟩ | h
          · exact hg
          · exact (old j x h).2
      · intro x i j hi hj
        rcases (mem i x).mp hi with ⟨a,b⟩ | u <;> rcases (mem j x).mp hj with ⟨c,d⟩ | v
        · exact a.trans c.symm
        · exact ((old _ _ v).1 b).elim
        · exact ((old _ _ u).1 d).elim
        · exact uniq x i j u v
      · intro i j x hx
        by_cases hj : j = r
        · subst j
          have low : w i g ≤ w i x := by
            rcases (mem r x).mp hx with ⟨_,rfl⟩ | h
            · exact le_rfl
            · exact least i x (old r x h).2
          rw [show C r = insert g (B r) from if_pos rfl]
          change (∑ y ∈ insert g (B r), w i y) ≤ _
          rw [sum_insert fresh, add_comm]
          exact add_le_add ((hr i).trans (grow i)) low
        · rw [show C j = B j from if_neg hj] at hx ⊢
          exact (fair i j x hx).trans (add_le_add_left (grow i) _)
  obtain ⟨B,cover,uniq,fair⟩ := solve univ
  choose a ha using fun x => (cover x).mp (mem_univ _)
  have iffOwn (x j) : a x = j ↔ x ∈ B j :=
    ⟨fun e => e ▸ ha x, fun h => uniq x _ _ (ha x) h⟩
  refine ⟨a, ?_⟩
  intro i j _ g h _
  have hg := (iffOwn g j).mp h
  have left : univ.filter (fun x => a x = j ∧ some x ≠ some g) = (B j).erase g := by
    ext x
    simp [iffOwn, and_comm]
  have right : univ.filter (fun x => a x = i ∧ some x ≠ none) = B i := by
    ext x
    simp [iffOwn]
  unfold bundleVal
  rw [left, right]
  have bound := fair i j g hg
  unfold val at bound
  rw [← sum_erase_add _ _ hg] at bound
  exact le_of_add_le_add_right bound

end OMA.R_efx_existence_additive_R2_H2_R1
