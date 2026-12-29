import OMAReductions.R_atsp_subtour_factor_two_R1_H2_R1

/-!
# Proof of `atsp-subtour-factor-two.R1.H2.R1.H1`

Contracts a unit arc `a → b` (`x a b = 1`) in an extreme feasible subtour-LP flow
`x : Fin (n+1) → Fin (n+1) → ℝ` (`n ≥ 2`) with at least one non-half-integral entry:
1. From `x a b = 1` and unit degrees, all other arcs out of `a` and into `b` vanish (`only_unit`).
   Applying subtour elimination to `{a, b}` (proper since `n + 1 ≥ 3`) forces `x b a = 0`.
2. Build `E : Option (Fin n) ≃ Fin (n + 1)` with `E none = b` and `E (some r) = a` (for `r = 0`),
   and set `F := E.trans (Equiv.swap a b)`, which automatically satisfies `F none = a`,
   `F (some r) = b`, and `F (some i) = E (some i)` for all `i ≠ r`.
3. Define `y i j = x (F (some i)) (E (some j))`. We prove `feasibleFlow y` by lifting every
   proper nonempty cut `S ⊂ Fin n` to `T ⊂ Fin (n + 1)` containing `{a, b}` iff `r ∈ S`.
4. To prove `y ∈ extremePoints ℝ {z | feasibleFlow z}`, we lift any feasible flow `z` on `Fin n`
   to `lift E F z` on `Fin (n + 1)` placing flow `1` on `a → b` and `z` on `(F ∘ some, E ∘ some)`.
   Using Eulerian cut balance (`out-cut = in-cut` for unit-degree flows), `lift E F z` is feasible,
   preserves open-segment combinations, and satisfies `lift E F y = x`, so extremality of `x`
   transfers to `y`.
5. Finally, every entry of `x` outside `(F ∘ some) × (E ∘ some)` is `0` or `1`, so any
   non-half-integral entry of `x` survives in `y`.
-/

namespace OMA.P_atsp_subtour_factor_two_R1_H2_R1_H1

open OMA.S_atsp_subtour_factor_two OMA.R_atsp_subtour_factor_two_R1_H2_R1 Set

private lemma out_cut_eq_in_cut {m : ℕ} {w : Fin m → Fin m → ℝ}
    (hout : ∀ u, ∑ v, w u v = 1) (hin : ∀ v, ∑ u, w u v = 1)
    (T : Finset (Fin m)) :
    (∑ u ∈ T, ∑ v ∈ Finset.univ \ T, w u v) =
      ∑ u ∈ Finset.univ \ T, ∑ v ∈ T, w u v := by
  have h1 : (∑ u ∈ T, ∑ v ∈ Finset.univ \ T, w u v) + (∑ u ∈ T, ∑ v ∈ T, w u v) =
      (T.card : ℝ) := by
    rw [← Finset.sum_add_distrib]
    have hrow : ∀ u ∈ T, (∑ v ∈ Finset.univ \ T, w u v) + (∑ v ∈ T, w u v) = 1 := by
      intro u _
      rw [Finset.sum_sdiff (Finset.subset_univ T)]
      exact hout u
    rw [Finset.sum_congr rfl hrow]
    simp
  have h2 : (∑ u ∈ Finset.univ \ T, ∑ v ∈ T, w u v) + (∑ u ∈ T, ∑ v ∈ T, w u v) =
      (T.card : ℝ) := by
    rw [Finset.sum_comm (s := Finset.univ \ T) (t := T),
      Finset.sum_comm (s := T) (t := T), ← Finset.sum_add_distrib]
    have hcol : ∀ v ∈ T, (∑ u ∈ Finset.univ \ T, w u v) + (∑ u ∈ T, w u v) = 1 := by
      intro v _
      rw [Finset.sum_sdiff (Finset.subset_univ T)]
      exact hin v
    rw [Finset.sum_congr rfl hcol]
    simp
  linarith

private lemma zero_reverse_arc {n : ℕ} (hn : 2 ≤ n)
    {x : Fin (n + 1) → Fin (n + 1) → ℝ} (hx : feasibleFlow x)
    {a b : Fin (n + 1)} (hab : x a b = 1) :
    x b a = 0 := by
  have hab_ne : a ≠ b := by
    intro h
    subst h
    linarith [hx.2.1 a]
  have hout_a : ∀ v, v ≠ b → x a v = 0 :=
    only_unit (x a) (hx.1 a) (hx.2.2.1 a) b hab
  let S : Finset (Fin (n + 1)) := {a, b}
  have hS_ne : S.Nonempty := ⟨a, by simp [S]⟩
  have hS_proper : S ≠ Finset.univ := by
    intro h
    have hc : S.card = Fintype.card (Fin (n + 1)) := by rw [h, Finset.card_univ]
    have hle : S.card ≤ 2 := Finset.card_le_two
    simp only [Fintype.card_fin] at hc
    omega
  have hcut : 1 ≤ ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, x u v :=
    hx.2.2.2.2 S hS_ne hS_proper
  have hpair : (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, x u v) =
      (∑ v ∈ Finset.univ \ S, x a v) + (∑ v ∈ Finset.univ \ S, x b v) := by
    simp [S, Finset.sum_pair hab_ne]
  have ha_zero : (∑ v ∈ Finset.univ \ S, x a v) = 0 := by
    refine Finset.sum_eq_zero fun v hv => ?_
    have hv_ne : v ≠ b := by
      intro h
      subst h
      simp [S] at hv
    exact hout_a v hv_ne
  have hb_cut : 1 ≤ ∑ v ∈ Finset.univ \ S, x b v := by linarith
  have hb_tot : (∑ v ∈ Finset.univ \ S, x b v) + (∑ v ∈ S, x b v) = 1 := by
    rw [Finset.sum_sdiff (Finset.subset_univ S)]
    exact hx.2.2.1 b
  have hb_S : (∑ v ∈ S, x b v) = x b a := by
    simp [S, Finset.sum_pair hab_ne, hx.2.1 b]
  linarith [hx.1 b a]

private def baseEquiv (n : ℕ) : Option (Fin n) ≃ Fin (n + 1) where
  toFun
    | none => 0
    | some i => i.succ
  invFun := Fin.cases none some
  left_inv
    | none => rfl
    | some _ => rfl
  right_inv := Fin.cases rfl (fun _ => rfl)

private lemma exists_contraction_equivs {n : ℕ} (hn : 2 ≤ n)
    {a b : Fin (n + 1)} (hab : a ≠ b) :
    ∃ (E F : Option (Fin n) ≃ Fin (n + 1)) (r : Fin n),
      F none = a ∧ E none = b ∧ E (some r) = a ∧ F (some r) = b ∧
      (∀ i, i ≠ r → F (some i) = E (some i)) := by
  let r : Fin n := ⟨0, by omega⟩
  let E0 : Option (Fin n) ≃ Fin (n + 1) := baseEquiv n
  let u0 : Fin (n + 1) := ⟨0, by omega⟩
  let u1 : Fin (n + 1) := ⟨1, by omega⟩
  have h0 : E0 none = u0 := rfl
  have h1 : E0 (some r) = u1 := by
    apply Fin.ext
    simp [E0, baseEquiv, r, u1]
  have h01 : u0 ≠ u1 := by
    intro h
    have := congrArg Fin.val h
    simp [u0, u1] at this
  let τ1 : Equiv.Perm (Fin (n + 1)) := Equiv.swap u0 b
  let c : Fin (n + 1) := τ1 u1
  have hcb : c ≠ b := by
    intro h
    have : τ1 u1 = τ1 u0 := by simpa [c, τ1] using h
    exact h01 (τ1.injective this).symm
  let τ2 : Equiv.Perm (Fin (n + 1)) := Equiv.swap c a
  let E : Option (Fin n) ≃ Fin (n + 1) := E0.trans (τ1.trans τ2)
  let F : Option (Fin n) ≃ Fin (n + 1) := E.trans (Equiv.swap a b)
  have hEnone : E none = b := by
    simp only [E, Equiv.trans_apply, h0, τ1, Equiv.swap_apply_left, τ2]
    exact Equiv.swap_apply_of_ne_of_ne hcb.symm hab.symm
  have hEsome : E (some r) = a := by
    simp only [E, Equiv.trans_apply, h1]
    change τ2 c = a
    simp [τ2]
  have hFnone : F none = a := by
    simp [F, hEnone]
  have hFsome : F (some r) = b := by
    simp [F, hEsome]
  refine ⟨E, F, r, hFnone, hEnone, hEsome, hFsome, ?_⟩
  intro i hi
  have hne_b : E (some i) ≠ b := by
    intro h
    rw [← hEnone] at h
    exact Option.some_ne_none i (E.injective h)
  have hne_a : E (some i) ≠ a := by
    intro h
    rw [← hEsome] at h
    exact hi (Option.some_injective _ (E.injective h))
  simp only [F, Equiv.trans_apply]
  exact Equiv.swap_apply_of_ne_of_ne hne_a hne_b

private def liftFlow {n : ℕ} (E F : Option (Fin n) ≃ Fin (n + 1))
    (z : Fin n → Fin n → ℝ) (u v : Fin (n + 1)) : ℝ :=
  match F.symm u, E.symm v with
  | none, none => 1
  | some i, some j => z i j
  | _, _ => 0

private lemma liftFlow_apply_none_none {n : ℕ} (E F : Option (Fin n) ≃ Fin (n + 1))
    (z : Fin n → Fin n → ℝ) :
    liftFlow E F z (F none) (E none) = 1 := by
  simp [liftFlow]

private lemma liftFlow_apply_none_some {n : ℕ} (E F : Option (Fin n) ≃ Fin (n + 1))
    (z : Fin n → Fin n → ℝ) (j : Fin n) :
    liftFlow E F z (F none) (E (some j)) = 0 := by
  simp [liftFlow]

private lemma liftFlow_apply_some_none {n : ℕ} (E F : Option (Fin n) ≃ Fin (n + 1))
    (z : Fin n → Fin n → ℝ) (i : Fin n) :
    liftFlow E F z (F (some i)) (E none) = 0 := by
  simp [liftFlow]

private lemma liftFlow_apply_some_some {n : ℕ} (E F : Option (Fin n) ≃ Fin (n + 1))
    (z : Fin n → Fin n → ℝ) (i j : Fin n) :
    liftFlow E F z (F (some i)) (E (some j)) = z i j := by
  simp [liftFlow]

private lemma cut_eq_contracted {n : ℕ} (E F : Option (Fin n) ≃ Fin (n + 1))
    (w : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hw_out_none : ∀ j : Fin n, w (F none) (E (some j)) = 0)
    (hw_in_none : ∀ i : Fin n, w (F (some i)) (E none) = 0)
    (T : Finset (Fin (n + 1))) (S : Finset (Fin n))
    (hT_ab : F none ∈ T ↔ E none ∈ T)
    (hTF : ∀ i : Fin n, F (some i) ∈ T ↔ i ∈ S)
    (hTE : ∀ j : Fin n, E (some j) ∈ T ↔ j ∈ S) :
    (∑ u ∈ T, ∑ v ∈ Finset.univ \ T, w u v) =
      ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, w (F (some i)) (E (some j)) := by
  have hlhs : (∑ u ∈ T, ∑ v ∈ Finset.univ \ T, w u v) =
      ∑ u : Fin (n + 1), ∑ v : Fin (n + 1), if u ∈ T ∧ v ∉ T then w u v else 0 := by
    have h1 : (∑ u ∈ Finset.univ.filter (· ∈ T), ∑ v ∈ Finset.univ \ T, w u v) =
        ∑ u ∈ Finset.univ, if u ∈ T then ∑ v ∈ Finset.univ \ T, w u v else 0 := by
      rw [Finset.sum_filter]
    have hflt : Finset.univ.filter (· ∈ T) = T := by
      ext u
      simp
    rw [hflt] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u ∈ T
    · simp only [hu, ↓reduceIte, true_and]
      rw [← Finset.sum_filter]
      congr 1
      ext v
      simp
    · simp [hu]
  have hrhs : (∑ i ∈ S, ∑ j ∈ Finset.univ \ S, w (F (some i)) (E (some j))) =
      ∑ i : Fin n, ∑ j : Fin n,
        if i ∈ S ∧ j ∉ S then w (F (some i)) (E (some j)) else 0 := by
    have h1 : (∑ i ∈ S, ∑ j ∈ Finset.univ \ S, w (F (some i)) (E (some j))) =
        ∑ i : Fin n, if i ∈ S then ∑ j ∈ Finset.univ \ S, w (F (some i)) (E (some j)) else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, true_and]
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp
    · simp [hi]
  rw [hlhs, hrhs, split_sum F]
  have hnone_row : (∑ v : Fin (n + 1), if F none ∈ T ∧ v ∉ T then w (F none) v else 0) = 0 := by
    rw [split_sum E]
    have h1 : (if F none ∈ T ∧ E none ∉ T then w (F none) (E none) else 0) = 0 := by
      by_cases h : F none ∈ T
      · have h' : E none ∈ T := hT_ab.mp h
        simp [h, h']
      · simp [h]
    have h2 : (∑ j : Fin n, if F none ∈ T ∧ E (some j) ∉ T then w (F none) (E (some j)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hw_out_none j]
    linarith
  rw [hnone_row, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [split_sum E]
  have hnone_col : (if F (some i) ∈ T ∧ E none ∉ T then w (F (some i)) (E none) else 0) = 0 := by
    simp [hw_in_none i]
  rw [hnone_col, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hTF i, hTE j]

private lemma feasibleFlow_contracted {n : ℕ} (hn : 2 ≤ n)
    (E F : Option (Fin n) ≃ Fin (n + 1)) (r : Fin n)
    (hEa : E (some r) = F none) (hFb : F (some r) = E none)
    (hoff : ∀ i, i ≠ r → F (some i) = E (some i))
    {x : Fin (n + 1) → Fin (n + 1) → ℝ} (hx : feasibleFlow x)
    (hab : x (F none) (E none) = 1) :
    feasibleFlow (fun i j => x (F (some i)) (E (some j))) := by
  have hout_none : ∀ j : Fin n, x (F none) (E (some j)) = 0 := fun j =>
    only_unit (x (F none)) (hx.1 (F none)) (hx.2.2.1 (F none)) (E none) hab (E (some j))
      (fun h => Option.some_ne_none j (E.injective h))
  have hin_none : ∀ i : Fin n, x (F (some i)) (E none) = 0 := fun i =>
    only_unit (fun u => x u (E none)) (fun u => hx.1 u (E none)) (hx.2.2.2.1 (E none))
      (F none) hab (F (some i)) (fun h => Option.some_ne_none i (F.injective h))
  have hba : x (E none) (F none) = 0 := zero_reverse_arc hn hx hab
  refine ⟨fun i j => hx.1 _ _, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    by_cases hi : i = r
    · subst i
      rw [hFb, hEa]
      exact hba
    · rw [hoff i hi]
      exact hx.2.1 _
  · intro i
    have htot := hx.2.2.1 (F (some i))
    rw [split_sum E] at htot
    linarith [hin_none i]
  · intro j
    have htot := hx.2.2.2.1 (E (some j))
    rw [split_sum F] at htot
    linarith [hout_none j]
  · intro S hSne hSuniv
    let T : Finset (Fin (n + 1)) :=
      if r ∈ S then insert (F none) (S.image (fun i => F (some i)))
      else S.image (fun i => F (some i))
    have hTF : ∀ i : Fin n, F (some i) ∈ T ↔ i ∈ S := by
      intro i
      by_cases hr : r ∈ S
      · simp only [T, hr, ↓reduceIte, Finset.mem_insert, Finset.mem_image]
        constructor
        · rintro (h | ⟨k, hk, hkeq⟩)
          · exact False.elim (Option.some_ne_none i (F.injective h))
          · exact (Option.some_injective _ (F.injective hkeq)) ▸ hk
        · intro hi
          exact Or.inr ⟨i, hi, rfl⟩
      · simp only [T, hr, ↓reduceIte, Finset.mem_image]
        constructor
        · rintro ⟨k, hk, hkeq⟩
          exact (Option.some_injective _ (F.injective hkeq)) ▸ hk
        · intro hi
          exact ⟨i, hi, rfl⟩
    have hFnone_T : F none ∈ T ↔ r ∈ S := by
      by_cases hr : r ∈ S
      · simp [T, hr]
      · simp only [T, hr, ↓reduceIte, Finset.mem_image, iff_false, not_exists, not_and]
        intro k _ hk
        exact Option.some_ne_none k (F.injective hk)
    have hEnone_T : E none ∈ T ↔ r ∈ S := by
      rw [← hFb]
      exact hTF r
    have hTE : ∀ j : Fin n, E (some j) ∈ T ↔ j ∈ S := by
      intro j
      by_cases hj : j = r
      · subst hj
        rw [hEa]
        exact hFnone_T
      · rw [← hoff j hj]
        exact hTF j
    have hTne : T.Nonempty := by
      obtain ⟨i, hi⟩ := hSne
      exact ⟨F (some i), (hTF i).mpr hi⟩
    have hTuniv : T ≠ Finset.univ := by
      have hex : ∃ j : Fin n, j ∉ S := by
        by_contra h
        push Not at h
        apply hSuniv
        ext j
        simp [h j]
      obtain ⟨j, hj⟩ := hex
      intro hT
      have : E (some j) ∈ T := by rw [hT]; exact Finset.mem_univ _
      exact hj ((hTE j).mp this)
    have hcut := hx.2.2.2.2 T hTne hTuniv
    rwa [cut_eq_contracted E F x hout_none hin_none T S
      (hFnone_T.trans hEnone_T.symm) hTF hTE] at hcut

private lemma feasibleFlow_lift {n : ℕ}
    (E F : Option (Fin n) ≃ Fin (n + 1)) (r : Fin n)
    (hEa : E (some r) = F none) (hFb : F (some r) = E none)
    (hoff : ∀ i, i ≠ r → F (some i) = E (some i))
    {z : Fin n → Fin n → ℝ} (hz : feasibleFlow z) :
    feasibleFlow (liftFlow E F z) := by
  have hnonneg : ∀ u v, 0 ≤ liftFlow E F z u v := by
    intro u v
    unfold liftFlow
    cases F.symm u <;> cases E.symm v
    · norm_num
    · norm_num
    · norm_num
    · exact hz.1 _ _
  have hdiag : ∀ u, liftFlow E F z u u = 0 := by
    intro u
    rcases F.surjective u with ⟨o, rfl⟩
    cases o with
    | none =>
      have h1 : E.symm (F none) = some r := by rw [← hEa]; simp
      unfold liftFlow
      rw [Equiv.symm_apply_apply, h1]
    | some i =>
      by_cases hi : i = r
      · subst i
        rw [hFb]
        have h1 : F.symm (E none) = some r := by rw [← hFb]; simp
        unfold liftFlow
        rw [h1, Equiv.symm_apply_apply]
      · rw [hoff i hi]
        have h1 : F.symm (E (some i)) = some i := by rw [← hoff i hi]; simp
        unfold liftFlow
        rw [h1, Equiv.symm_apply_apply]
        exact hz.2.1 i
  have hout : ∀ u, ∑ v, liftFlow E F z u v = 1 := by
    intro u
    rw [split_sum E]
    rcases F.surjective u with ⟨o, rfl⟩
    cases o with
    | none =>
      rw [liftFlow_apply_none_none]
      simp [liftFlow_apply_none_some]
    | some i =>
      rw [liftFlow_apply_some_none, zero_add]
      simpa [liftFlow_apply_some_some] using hz.2.2.1 i
  have hin : ∀ v, ∑ u, liftFlow E F z u v = 1 := by
    intro v
    rw [split_sum F]
    rcases E.surjective v with ⟨o, rfl⟩
    cases o with
    | none =>
      rw [liftFlow_apply_none_none]
      simp [liftFlow_apply_some_none]
    | some j =>
      rw [liftFlow_apply_none_some, zero_add]
      simpa [liftFlow_apply_some_some] using hz.2.2.2.1 j
  refine ⟨hnonneg, hdiag, hout, hin, ?_⟩
  intro T hTne hTuniv
  by_cases ha : F none ∈ T
  · by_cases hb : E none ∈ T
    · -- Both F none and E none are in T
      let S : Finset (Fin n) := Finset.univ.filter fun i => F (some i) ∈ T
      have hTF : ∀ i : Fin n, F (some i) ∈ T ↔ i ∈ S := by
        intro i; simp [S]
      have hTE : ∀ j : Fin n, E (some j) ∈ T ↔ j ∈ S := by
        intro j
        by_cases hj : j = r
        · subst j
          rw [hEa]
          have hrS : r ∈ S := by simp [S, hFb, hb]
          simp [ha, hrS]
        · rw [← hoff j hj]
          exact hTF j
      have hSne : S.Nonempty := ⟨r, by simp [S, hFb, hb]⟩
      have hSuniv : S ≠ Finset.univ := by
        have hex : ∃ v, v ∉ T := by
          by_contra h
          push Not at h
          apply hTuniv
          ext v
          simp [h v]
        obtain ⟨v, hv⟩ := hex
        rcases E.surjective v with ⟨o, rfl⟩
        cases o with
        | none => exact False.elim (hv hb)
        | some j =>
          intro hS
          have hjS : j ∈ S := by rw [hS]; exact Finset.mem_univ j
          exact hv ((hTE j).mpr hjS)
      rw [cut_eq_contracted E F (liftFlow E F z)
        (liftFlow_apply_none_some E F z) (liftFlow_apply_some_none E F z)
        T S (by simp [ha, hb]) hTF hTE]
      simpa [liftFlow_apply_some_some] using hz.2.2.2.2 S hSne hSuniv
    · -- F none ∈ T and E none ∉ T: single arc (F none, E none) has weight 1
      have h1 : liftFlow E F z (F none) (E none) ≤
          ∑ v ∈ Finset.univ \ T, liftFlow E F z (F none) v :=
        Finset.single_le_sum (fun v _ => hnonneg (F none) v)
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩)
      have h2 : (∑ v ∈ Finset.univ \ T, liftFlow E F z (F none) v) ≤
          ∑ u ∈ T, ∑ v ∈ Finset.univ \ T, liftFlow E F z u v :=
        Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun v _ => hnonneg u v) ha
      rw [liftFlow_apply_none_none] at h1
      linarith
  · by_cases hb : E none ∈ T
    · -- F none ∉ T and E none ∈ T: use Eulerian cut balance
      rw [out_cut_eq_in_cut hout hin T]
      have h1 : liftFlow E F z (F none) (E none) ≤
          ∑ v ∈ T, liftFlow E F z (F none) v :=
        Finset.single_le_sum (fun v _ => hnonneg (F none) v) hb
      have h2 : (∑ v ∈ T, liftFlow E F z (F none) v) ≤
          ∑ u ∈ Finset.univ \ T, ∑ v ∈ T, liftFlow E F z u v :=
        Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun v _ => hnonneg u v)
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩)
      rw [liftFlow_apply_none_none] at h1
      linarith
    · -- Neither F none nor E none is in T
      let S : Finset (Fin n) := Finset.univ.filter fun i => F (some i) ∈ T
      have hTF : ∀ i : Fin n, F (some i) ∈ T ↔ i ∈ S := by
        intro i; simp [S]
      have hTE : ∀ j : Fin n, E (some j) ∈ T ↔ j ∈ S := by
        intro j
        by_cases hj : j = r
        · subst j
          rw [hEa]
          have hrS : r ∉ S := by simp [S, hFb, hb]
          simp [ha, hrS]
        · rw [← hoff j hj]
          exact hTF j
      have hSne : S.Nonempty := by
        obtain ⟨u, hu⟩ := hTne
        rcases F.surjective u with ⟨o, rfl⟩
        cases o with
        | none => exact False.elim (ha hu)
        | some i => exact ⟨i, (hTF i).mp hu⟩
      have hSuniv : S ≠ Finset.univ := by
        intro hS
        have hrS : r ∈ S := by rw [hS]; exact Finset.mem_univ r
        have : F (some r) ∈ T := (hTF r).mpr hrS
        rw [hFb] at this
        exact hb this
      rw [cut_eq_contracted E F (liftFlow E F z)
        (liftFlow_apply_none_some E F z) (liftFlow_apply_some_none E F z)
        T S (by simp [ha, hb]) hTF hTE]
      simpa [liftFlow_apply_some_some] using hz.2.2.2.2 S hSne hSuniv

private lemma contract_unit_arc : OMA.R_atsp_subtour_factor_two_R1_H2_R1.H1 := by
  intro n hn x hx hfrac a b hab
  have hfeas : feasibleFlow x := hx.1
  have hab_ne : a ≠ b := by
    intro h
    subst h
    linarith [hfeas.2.1 a]
  obtain ⟨E, F, r, hFa, hEb, hEa, hFb, hoff⟩ := exists_contraction_equivs hn hab_ne
  have hEa' : E (some r) = F none := hEa.trans hFa.symm
  have hFb' : F (some r) = E none := hFb.trans hEb.symm
  have hab' : x (F none) (E none) = 1 := by rw [hFa, hEb]; exact hab
  have hout_none : ∀ j : Fin n, x (F none) (E (some j)) = 0 := fun j =>
    only_unit (x (F none)) (hfeas.1 (F none)) (hfeas.2.2.1 (F none)) (E none) hab' (E (some j))
      (fun h => Option.some_ne_none j (E.injective h))
  have hin_none : ∀ i : Fin n, x (F (some i)) (E none) = 0 := fun i =>
    only_unit (fun u => x u (E none)) (fun u => hfeas.1 u (E none)) (hfeas.2.2.2.1 (E none))
      (F none) hab' (F (some i)) (fun h => Option.some_ne_none i (F.injective h))
  let y : Fin n → Fin n → ℝ := fun i j => x (F (some i)) (E (some j))
  have hy_feas : feasibleFlow y :=
    feasibleFlow_contracted hn E F r hEa' hFb' hoff hfeas hab'
  have hlift_y : liftFlow E F y = x := by
    funext u v
    rcases F.surjective u with ⟨ou, rfl⟩
    rcases E.surjective v with ⟨ov, rfl⟩
    cases ou with
    | none =>
      cases ov with
      | none => rw [liftFlow_apply_none_none, hab']
      | some j => rw [liftFlow_apply_none_some, hout_none j]
    | some i =>
      cases ov with
      | none => rw [liftFlow_apply_some_none, hin_none i]
      | some j => rw [liftFlow_apply_some_some]
  have hy_ext : y ∈ extremePoints ℝ {z | feasibleFlow z} := by
    rw [mem_extremePoints_iff_left]
    refine ⟨hy_feas, fun z1 hz1 z2 hz2 hseg => ?_⟩
    rcases hseg with ⟨s, t, hs, ht, hst, hcomb⟩
    have hx1 : feasibleFlow (liftFlow E F z1) := feasibleFlow_lift E F r hEa' hFb' hoff hz1
    have hx2 : feasibleFlow (liftFlow E F z2) := feasibleFlow_lift E F r hEa' hFb' hoff hz2
    have hseg_x : x ∈ openSegment ℝ (liftFlow E F z1) (liftFlow E F z2) := by
      refine ⟨s, t, hs, ht, hst, ?_⟩
      rw [← hlift_y]
      funext u v
      rcases F.surjective u with ⟨ou, rfl⟩
      rcases E.surjective v with ⟨ov, rfl⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      cases ou with
      | none =>
        cases ov with
        | none =>
          rw [liftFlow_apply_none_none, liftFlow_apply_none_none, liftFlow_apply_none_none]
          linarith
        | some j =>
          rw [liftFlow_apply_none_some, liftFlow_apply_none_some, liftFlow_apply_none_some]
          ring
      | some i =>
        cases ov with
        | none =>
          rw [liftFlow_apply_some_none, liftFlow_apply_some_none, liftFlow_apply_some_none]
          ring
        | some j =>
          rw [liftFlow_apply_some_some, liftFlow_apply_some_some, liftFlow_apply_some_some]
          have hij := congrFun (congrFun hcomb i) j
          simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hij
    have heq_x : liftFlow E F z1 = x := hx.2 hx1 hx2 hseg_x
    funext i j
    have hij := congrFun (congrFun heq_x (F (some i))) (E (some j))
    simpa [liftFlow_apply_some_some, y] using hij
  have hy_frac : ∃ i j, ∀ k : ℕ, 2 * y i j ≠ k := by
    obtain ⟨u, v, huv⟩ := hfrac
    rcases F.surjective u with ⟨ou, rfl⟩
    rcases E.surjective v with ⟨ov, rfl⟩
    cases ou with
    | none =>
      cases ov with
      | none =>
        exact False.elim (huv 2 (by rw [hab']; norm_num))
      | some j =>
        exact False.elim (huv 0 (by rw [hout_none j]; norm_num))
    | some i =>
      cases ov with
      | none =>
        exact False.elim (huv 0 (by rw [hin_none i]; norm_num))
      | some j =>
        exact ⟨i, j, huv⟩
  exact ⟨E, F, r, hFa, hEb, hEa, hFb, hoff, hy_ext, hy_frac⟩

end OMA.P_atsp_subtour_factor_two_R1_H2_R1_H1

theorem OMA.solution : OMA.R_atsp_subtour_factor_two_R1_H2_R1.H1 :=
  OMA.P_atsp_subtour_factor_two_R1_H2_R1_H1.contract_unit_arc
