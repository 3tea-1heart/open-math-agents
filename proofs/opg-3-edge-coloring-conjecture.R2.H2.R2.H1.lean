import OMAReductions.R_opg_3_edge_coloring_conjecture_R2_H2_R2

-- Proof of opg-3-edge-coloring-conjecture.R2.H2.R2.H1
-- Adapted from the length-8 closed-walk obstruction in the sibling reduction R1.H2.R1.H2.R1:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-3-edge-coloring-conjecture.R1.H2.R1.H2.R1.lean#L477-L1195
-- Credit: @MonMothma1ABY (two_jumps, reject_move, classify8, orbits8, word_normal_form)

namespace OMA.P_opg_3_edge_coloring_conjecture_R2_H2_R2_H1

open Finset
open scoped Classical

private lemma two_jumps {n : ℕ} [NeZero n] (b : Fin n → Bool) (k : Fin n)
    (hk : b k ≠ b (k + 1)) :
    ∃ j, j ≠ k ∧ b j ≠ b (j + 1) := by
  by_contra! h
  let f (i : Fin n) : ℤ := (b i).toNat
  have heq : (∑ i, (f (i + 1) - f i)) = 0 := by
    rw [sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (1 : Fin n)) f)
  rw [sum_eq_single k] at heq
  · unfold f at heq
    cases ha : b k <;> cases hb : b (k + 1) <;> simp_all
  · intro i _ hi
    simp [f, h i hi]
  · simp

private lemma reject_move {A : Type} {n : ℕ} [NeZero n] {W : (Fin n → Fin 3) → Prop}
    (sym : ∀ w, W w → ∀ (k : Fin n) (r : Bool) (p : Fin 3 → Fin 3),
      (∀ i j, p i = p j → i = j) →
      W (fun i => p (w (if r then k - i else k + i))))
    (steps : ∀ w, W w → ∀ z : Fin 3, ∃ l : Fin n → A,
      (∀ i, l i = l (i + 1) ↔ w i ≠ z) ∧
      ∀ p : A → Bool, W (fun i => if p (l i) then -(z + w i) else w i))
    {v : Fin n → Fin 3} (bad : ¬ W v) (w : Fin n → Fin 3) (z : Fin 3)
    (a : Fin n → Fin n) (d : Fin n → ℕ) (bits : Fin n → Bool)
    (k : Fin n) (r : Bool) (p : Fin 3 → Fin 3)
    (check : (∀ i, (w i = z ∧ a i = i) ∨
        (w i ≠ z ∧ a i = a (i + 1) ∧ d (i + 1) < d i)) ∧
      (∀ i j, bits i ≠ bits j → a (a i + 1) = a j ∨ a (a j + 1) = a i) ∧
      (∀ i j, p i = p j → i = j) ∧
      (∀ i, let t := if r then k - i else k + i
            v i = p (if bits t then -(z + w t) else w t))) :
    ¬ W w := by
  intro hw
  obtain ⟨ha, hsep, hp, heq⟩ := check
  obtain ⟨l, hl, hs⟩ := steps w hw z
  have rep (i : Fin n) : w (a i) = z ∧ l i = l (a i) := by
    induction i using WellFounded.induction (measure d).wf with
    | h i ih =>
      rcases ha i with ⟨h₁, h₂⟩ | ⟨h₁, h₂, h₃⟩
      · rw [h₂]
        exact ⟨h₁, rfl⟩
      · rw [h₂, (hl i).mpr h₁]
        exact ih (i + 1) h₃
  have diff (i j : Fin n) (h : a (a i + 1) = a j) : l i ≠ l j := by
    intro he
    have hb : l (a i) = l (a i + 1) := by
      rw [(rep (a i + 1)).2, h, ← (rep i).2, ← (rep j).2, he]
    exact (hl (a i)).mp hb (rep i).1
  have same (i j : Fin n) (he : l i = l j) : bits i = bits j := by
    by_contra h
    exact (hsep i j h).elim (fun t => diff i j t he) (fun t => diff j i t he.symm)
  let q (x : A) := decide (∃ i, l i = x ∧ bits i = true)
  have hq (i : Fin n) : q (l i) = bits i := by
    apply Bool.eq_iff_iff.mpr
    simp only [q, decide_eq_true_eq]
    exact ⟨fun ⟨j, hj, hb⟩ => (same i j hj.symm).trans hb, fun h => ⟨i, rfl, h⟩⟩
  apply bad
  have h := sym _ (hs q) k r p hp
  simp only [hq] at h
  rw [funext heq]
  exact h

set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 1200 in
set_option maxHeartbeats 1500000 in
private lemma classify8 :
    ∀ x2 : Fin 3, 1 ≠ x2 →
    ∀ x3 : Fin 3, x2 ≠ x3 →
    ∀ x4 : Fin 3, x3 ≠ x4 →
    ∀ x5 : Fin 3, x4 ≠ x5 →
    ∀ x6 : Fin 3, x5 ≠ x6 →
    ∀ x7 : Fin 3, x6 ≠ x7 →
    x7 ≠ 0 →
    let w : Fin 8 → Fin 3 := ![0, 1, x2, x3, x4, x5, x6, x7]
    ∃ k : Fin 8, ∃ r : Bool,
      let y (i : Fin 8) := w (if r then k - i else k + i)
      let z (i : Fin 8) : Fin 3 := if y i = y 0 then 0 else if y i = y 1 then 1 else 2
      (∀ j, z j = (![0, 1, 0, 1, 0, 1, 0, 2] : Fin 8 → Fin 3) j) ∨
      (∀ j, z j = (![0, 1, 0, 1, 0, 2, 1, 2] : Fin 8 → Fin 3) j) ∨
      (∀ j, z j = (![0, 1, 0, 1, 2, 0, 1, 2] : Fin 8 → Fin 3) j) ∨
      (∀ j, z j = (![0, 1, 0, 1, 2, 1, 0, 2] : Fin 8 → Fin 3) j) ∨
      (∀ j, z j = (![0, 1, 0, 2, 1, 0, 1, 2] : Fin 8 → Fin 3) j) ∨
      (∀ j, z j = (![0, 1, 0, 1, 0, 2, 0, 2] : Fin 8 → Fin 3) j) ∨
      (∀ j, z j = (![0, 1, 0, 2, 0, 1, 0, 2] : Fin 8 → Fin 3) j) ∨
      (∀ j, z j = (![0, 1, 0, 1, 0, 1, 0, 1] : Fin 8 → Fin 3) j) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private lemma orbits8 {A : Type} (W : (Fin 8 → Fin 3) → Prop)
    (sym : ∀ w, W w → ∀ (k : Fin 8) (r : Bool) (p : Fin 3 → Fin 3),
      (∀ i j, p i = p j → i = j) →
      W (fun i => p (w (if r then k - i else k + i))))
    (steps : ∀ w, W w → ∀ z : Fin 3, ∃ l : Fin 8 → A,
      (∀ i, l i = l (i + 1) ↔ w i ≠ z) ∧
      ∀ p : A → Bool, W (fun i => if p (l i) then -(z + w i) else w i))
    (pairs : ∀ w, W w → ∀ i, ∃ j, j ≠ i ∧ w j = w i)
    (w : Fin 8 → Fin 3) (_hw : W w) (hw0 : w 0 = 0) (hw1 : w 1 = 1)
    (_hw2 : w 2 = 2) (hp : ∀ i, w i ≠ w (i + 1))
    (norm : ∀ k : Fin 8, ∀ r : Bool, let y (i : Fin 8) := w (if r then k - i else k + i)
      W (fun i => if y i = y 0 then 0 else if y i = y 1 then 1 else 2)) :
    False := by
  have h0 : ¬ W ![0, 1, 0, 1, 0, 1, 0, 2] := by
    intro h
    exact (by decide : ¬ ∃ j : Fin 8, j ≠ 7 ∧
      (![0, 1, 0, 1, 0, 1, 0, 2] : Fin 8 → Fin 3) j = 2) (pairs _ h 7)
  have h1 : ¬ W ![0, 1, 0, 1, 0, 2, 1, 2] :=
    reject_move sym steps h0 _ 0 ![0, 2, 2, 4, 4, 0, 0, 0] ![0, 1, 0, 1, 0, 3, 2, 1]
      ![false, true, true, true, true, false, false, false] 5 true ![1, 2, 0] (by decide +kernel)
  have h2 : ¬ W ![0, 1, 0, 1, 2, 0, 1, 2] :=
    reject_move sym steps h1 _ 0 ![0, 2, 2, 5, 5, 5, 0, 0] ![0, 1, 0, 2, 1, 0, 2, 1]
      ![false, true, true, true, true, true, false, false] 3 true ![1, 2, 0] (by decide +kernel)
  have h3 : ¬ W ![0, 1, 0, 1, 2, 1, 0, 2] :=
    reject_move sym steps h0 _ 0 ![0, 2, 2, 6, 6, 6, 6, 0] ![0, 1, 0, 3, 2, 1, 0, 1]
      ![false, true, true, true, true, true, true, false] 3 true ![1, 2, 0] (by decide +kernel)
  have h4 : ¬ W ![0, 1, 0, 2, 1, 0, 1, 2] :=
    reject_move sym steps h2 _ 0 ![0, 2, 2, 5, 5, 5, 0, 0] ![0, 1, 0, 2, 1, 0, 2, 1]
      ![false, false, false, true, true, true, false, false] 0 false ![0, 1, 2] (by decide +kernel)
  have h5 : ¬ W ![0, 1, 0, 1, 0, 2, 0, 2] :=
    reject_move sym steps h1 _ 1 ![1, 1, 3, 3, 1, 1, 1, 1] ![1, 0, 1, 0, 5, 4, 3, 2]
      ![false, false, true, true, false, false, false, false] 0 true ![0, 2, 1] (by decide +kernel)
  have h6 : ¬ W ![0, 1, 0, 2, 0, 1, 0, 2] :=
    reject_move sym steps h4 _ 1 ![1, 1, 5, 5, 5, 5, 1, 1] ![1, 0, 3, 2, 1, 0, 3, 2]
      ![false, false, true, true, true, true, false, false] 0 true ![0, 2, 1] (by decide +kernel)
  have h7 : ¬ W ![0, 1, 0, 1, 0, 1, 0, 1] :=
    reject_move sym steps h6 _ 0 ![0, 2, 2, 4, 4, 6, 6, 0] ![0, 1, 0, 1, 0, 1, 0, 1]
      ![false, true, true, false, false, true, true, false] 0 false ![0, 2, 1] (by decide +kernel)
  have hw' : ![0, 1, w 2, w 3, w 4, w 5, w 6, w 7] = w := by
    funext i
    fin_cases i
    · exact hw0.symm
    · exact hw1.symm
    all_goals rfl
  have h := classify8 (w 2) (by rw [← hw1]; exact hp 1) (w 3) (hp 2) (w 4) (hp 3)
    (w 5) (hp 4) (w 6) (hp 5) (w 7) (hp 6) (by rw [← hw0]; exact hp 7)
  dsimp only at h
  rw [hw'] at h
  obtain ⟨k, r, hr⟩ := h
  have hh := norm k r
  rcases hr with t0 | t1 | t2 | t3 | t4 | t5 | t6 | t7
  · exact h0 ((funext t0) ▸ hh)
  · exact h1 ((funext t1) ▸ hh)
  · exact h2 ((funext t2) ▸ hh)
  · exact h3 ((funext t3) ▸ hh)
  · exact h4 ((funext t4) ▸ hh)
  · exact h5 ((funext t5) ▸ hh)
  · exact h6 ((funext t6) ▸ hh)
  · exact h7 ((funext t7) ▸ hh)

private lemma word_normal_form {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {A : Type} (W : (Fin n → Fin 3) → Prop) (hex : ∃ w, W w)
    (sym : ∀ w, W w → ∀ (k : Fin n) (r : Bool) (p : Fin 3 → Fin 3),
      (∀ i j, p i = p j → i = j) →
      W (fun i => p (w (if r then k - i else k + i))))
    (steps : ∀ w, W w → ∀ z : Fin 3, ∃ l : Fin n → A,
      (∀ i, l i = l (i + 1) ↔ w i ≠ z) ∧
      ∀ p : A → Bool, W (fun i => if p (l i) then -(z + w i) else w i))
    (proper : ∀ w, W w → ∀ i, w i ≠ w (i + 1)) :
    ∃ w, W w ∧ w 0 = 0 ∧ w 1 = 1 ∧ w 2 = 2 ∧
      ∀ k : Fin n, ∀ r : Bool, let y (i : Fin n) := w (if r then k - i else k + i)
        W (fun i => if y i = y 0 then 0 else if y i = y 1 then 1 else 2) := by
  have norm (w) (hw : W w) (k : Fin n) (r : Bool) :
      let y (i : Fin n) := w (if r then k - i else k + i)
      W (fun i => if y i = y 0 then 0 else if y i = y 1 then 1 else 2) := by
    let y (i : Fin n) := w (if r then k - i else k + i)
    have hy : W y := sym w hw k r id (fun _ _ h => h)
    have hne : y 0 ≠ y 1 := by simpa only [zero_add] using proper y hy 0
    have inj : ∀ a b : Fin 3, a ≠ b → ∀ i j : Fin 3,
        (if i = a then (0 : Fin 3) else if i = b then 1 else 2) =
          (if j = a then 0 else if j = b then 1 else 2) → i = j := by decide
    exact sym w hw k r (fun i => if i = y 0 then 0 else if i = y 1 then 1 else 2)
      (inj _ _ hne)
  obtain ⟨u, hu⟩ := hex
  have h01 : u 0 ≠ u 1 := by simpa only [zero_add] using proper u hu 0
  have e : (1 : Fin n) + 1 = 2 := by
    apply Fin.ext
    change (1 % n + 1 % n) % n = 2 % n
    rw [Nat.mod_eq_of_lt (show 1 < n by omega)]
  have tri : ∃ t, W t ∧ t 0 ≠ t 2 := by
    by_cases h02 : u 0 = u 2
    · obtain ⟨l, hl, hs⟩ := steps u hu (u 1)
      have h0 : l 0 = l 1 := by simpa only [zero_add] using (hl 0).mpr h01
      have h1 : l 1 ≠ l 2 := by rw [← e]; exact mt (hl 1).mp (by simp)
      have h2 : l 2 ≠ l 1 := Ne.symm h1
      have move : ∀ a b : Fin 3, a ≠ b → -(b + a) ≠ a := by decide
      refine ⟨_, hs (fun x => decide (x = l 1)), ?_⟩
      simp only [h0, h2, decide_true, if_true, decide_eq_true_eq]
      rw [← h02]
      exact move _ _ h01
    · exact ⟨u, hu, h02⟩
  obtain ⟨t, ht, h02⟩ := tri
  let w (i : Fin n) : Fin 3 := if t i = t 0 then 0 else if t i = t 1 then 1 else 2
  have hw : W w := by simpa only [Bool.false_eq_true, if_false, zero_add] using norm t ht 0 false
  have ht1 : t 1 ≠ t 0 := Ne.symm (by simpa only [zero_add] using proper t ht 0)
  have ht2 : t 2 ≠ t 1 := Ne.symm (by simpa only [e] using proper t ht 1)
  exact ⟨w, hw, by simp [w], by simp [w, ht1], by simp [w, ht2, Ne.symm h02], norm w hw⟩

theorem main_aux : OMA.R_opg_3_edge_coloring_conjecture_R2_H2_R2.H1 := by
  intro V E _ _ _ s t _ _ _ _ hloopless _ _ hcol hnoreach _ h8
  exfalso
  let Proper (c : E → Fin 3) : Prop :=
    ∀ x y : E, x ≠ y → (s x = s y ∨ s x = t y ∨ t x = s y ∨ t x = t y) → c x ≠ c y
  let W (w : Fin 8 → Fin 3) : Prop :=
    ∃ c : E → Fin 3, Proper c ∧ ∃ y : Fin 8 → V, ∃ e : Fin 8 → E,
      (∀ i, (s (e i) = y i ∧ t (e i) = y (i + 1)) ∨
        (s (e i) = y (i + 1) ∧ t (e i) = y i)) ∧
      (∀ i, e i ≠ e (i + 1)) ∧
      w = fun i => c (e i)
  have hex : ∃ w, W w := by
    obtain ⟨c0, hc0⟩ := hcol
    obtain ⟨v0, e0, hv0, he0⟩ := h8
    exact ⟨fun i => c0 (e0 i), c0, hc0, v0, e0, hv0, he0, rfl⟩
  have sym : ∀ w, W w → ∀ (k : Fin 8) (r : Bool) (p : Fin 3 → Fin 3),
      (∀ i j, p i = p j → i = j) →
      W (fun i => p (w (if r then k - i else k + i))) := by
    rintro _ ⟨c, hc, y, e, he, hne, rfl⟩ k r p hp
    have hpc : Proper (fun d => p (c d)) := by
      intro x y' hxy hinc heq
      exact hc x y' hxy hinc (hp _ _ heq)
    cases r
    · refine ⟨fun d => p (c d), hpc, fun i => y (k + i), fun i => e (k + i), ?_, ?_, rfl⟩
      · intro i
        simpa only [add_assoc] using he (k + i)
      · intro i
        simpa only [add_assoc] using hne (k + i)
    · refine ⟨fun d => p (c d), hpc, fun i => y (k - i + 1), fun i => e (k - i), ?_, ?_, rfl⟩
      · intro i
        have hki : k - (i + 1) + 1 = k - i := by rw [← sub_sub, sub_add_cancel]
        dsimp only
        rw [hki]
        rcases he (k - i) with h | h
        · exact Or.inr ⟨h.1, h.2⟩
        · exact Or.inl ⟨h.1, h.2⟩
      · intro i
        have hki := hne (k - (i + 1))
        rw [← sub_sub, sub_add_cancel] at hki
        simpa only [← sub_sub] using Ne.symm hki
  have steps : ∀ w, W w → ∀ z : Fin 3, ∃ l : Fin 8 → Set V,
      (∀ i, l i = l (i + 1) ↔ w i ≠ z) ∧
      ∀ p : Set V → Bool, W (fun i => if p (l i) then -(z + w i) else w i) := by
    rintro _ ⟨c, hc, y, e, he, hne, rfl⟩ z
    let Gz : SimpleGraph V := SimpleGraph.fromRel (fun a b => ∃ d, c d ≠ z ∧ s d = a ∧ t d = b)
    let L (v : V) : Set V := {u : V | Gz.Reachable v u}
    have hL_edge : ∀ d : E, L (s d) = L (t d) ↔ c d ≠ z := by
      intro d
      constructor
      · intro heq hcz
        have hmem : t d ∈ L (s d) := by
          rw [heq]
          exact SimpleGraph.Reachable.refl (t d)
        have hreach : (SimpleGraph.fromRel fun a b => ∃ d', c d' ≠ c d ∧ s d' = a ∧ t d' = b).Reachable (s d) (t d) := by
          rw [hcz]
          exact hmem
        exact hnoreach c hc d hreach
      · intro hne_z
        have hadj : Gz.Adj (s d) (t d) := by
          rw [SimpleGraph.fromRel_adj]
          exact ⟨hloopless d, Or.inl ⟨d, hne_z, rfl, rfl⟩⟩
        have hr : Gz.Reachable (s d) (t d) := hadj.reachable
        ext u
        exact ⟨fun hu => hr.symm.trans hu, fun hu => hr.trans hu⟩
    refine ⟨fun i => L (y i), ?_, ?_⟩
    · intro i
      have hi := hL_edge (e i)
      rcases he i with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [h1, h2] at hi
      · rw [h1, h2] at hi
        exact eq_comm.trans hi
    · intro p
      let c' : E → Fin 3 := fun d => if p (L (s d)) then -(z + c d) else c d
      have hfix : ∀ d : E, ∀ u : V, (s d = u ∨ t d = u) →
          c' d = if p (L u) then -(z + c d) else c d := by
        intro d u hu
        dsimp only [c']
        by_cases hdz : c d = z
        · have hzz : -(z + z) = z := (by decide : ∀ x : Fin 3, -(x + x) = x) z
          rw [hdz, hzz]
          simp
        · have hst : L (s d) = L (t d) := (hL_edge d).mpr hdz
          rcases hu with rfl | rfl
          · rfl
          · rw [hst]
      have hc' : Proper c' := by
        intro x y' hxy hinc
        have hdiff : c x ≠ c y' := hc x y' hxy hinc
        have hinj : ∀ a b : Fin 3, -(z + a) = -(z + b) → a = b := by
          intro a b hab
          have := neg_inj.mp hab
          exact add_left_cancel this
        rcases hinc with h | h | h | h
        · rw [hfix x (s x) (Or.inl rfl), hfix y' (s x) (Or.inl h.symm)]
          split_ifs
          · exact fun heq => hdiff (hinj _ _ heq)
          · exact hdiff
        · rw [hfix x (s x) (Or.inl rfl), hfix y' (s x) (Or.inr h.symm)]
          split_ifs
          · exact fun heq => hdiff (hinj _ _ heq)
          · exact hdiff
        · rw [hfix x (t x) (Or.inr rfl), hfix y' (t x) (Or.inl h.symm)]
          split_ifs
          · exact fun heq => hdiff (hinj _ _ heq)
          · exact hdiff
        · rw [hfix x (t x) (Or.inr rfl), hfix y' (t x) (Or.inr h.symm)]
          split_ifs
          · exact fun heq => hdiff (hinj _ _ heq)
          · exact hdiff
      refine ⟨c', hc', y, e, he, hne, ?_⟩
      funext i
      exact (hfix (e i) (y i) ((he i).elim (fun h => Or.inl h.1) (fun h => Or.inr h.2))).symm
  have pairs : ∀ w, W w → ∀ i, ∃ j, j ≠ i ∧ w j = w i := by
    rintro _ ⟨c, hc, y, e, he, hne, rfl⟩ i
    let Gz : SimpleGraph V := SimpleGraph.fromRel (fun a b => ∃ d, c d ≠ c (e i) ∧ s d = a ∧ t d = b)
    let b (u : V) : Bool := decide (Gz.Reachable (s (e i)) u)
    have hbst : b (s (e i)) ≠ b (t (e i)) := by
      have h1 : b (s (e i)) = true := decide_eq_true (SimpleGraph.Reachable.refl _)
      have h2 : b (t (e i)) = false := decide_eq_false (hnoreach c hc (e i))
      rw [h1, h2]
      decide
    have hbi : b (y i) ≠ b (y (i + 1)) := by
      rcases he i with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [h1, h2] at hbst
      · rw [h1, h2] at hbst
        exact Ne.symm hbst
    obtain ⟨j, hj, hbj⟩ := two_jumps (fun k => b (y k)) i hbi
    refine ⟨j, hj, ?_⟩
    by_contra hne_c
    have hadj : Gz.Adj (s (e j)) (t (e j)) := by
      rw [SimpleGraph.fromRel_adj]
      exact ⟨hloopless (e j), Or.inl ⟨e j, hne_c, rfl, rfl⟩⟩
    have hreach : Gz.Reachable (s (e j)) (t (e j)) := hadj.reachable
    have hbeq : b (s (e j)) = b (t (e j)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [b, decide_eq_true_eq]
      exact ⟨fun hr => hr.trans hreach, fun hr => hr.trans hreach.symm⟩
    rcases he j with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hbeq
      exact hbj hbeq
    · rw [h1, h2] at hbeq
      exact hbj hbeq.symm
  have proper : ∀ w, W w → ∀ i, w i ≠ w (i + 1) := by
    rintro _ ⟨c, hc, y, e, he, hne, rfl⟩ i
    apply hc (e i) (e (i + 1)) (hne i)
    rcases he i with ⟨_, h1⟩ | ⟨h1, _⟩ <;> rcases he (i + 1) with ⟨h2, _⟩ | ⟨_, h2⟩
    · exact Or.inr (Or.inr (Or.inl (h1.trans h2.symm)))
    · exact Or.inr (Or.inr (Or.inr (h1.trans h2.symm)))
    · exact Or.inl (h1.trans h2.symm)
    · exact Or.inr (Or.inl (h1.trans h2.symm))
  obtain ⟨w, hw', h0, h1, h2, hN⟩ := word_normal_form (by decide) W hex sym steps proper
  exact orbits8 W sym steps pairs w hw' h0 h1 h2 (proper w hw') hN

end OMA.P_opg_3_edge_coloring_conjecture_R2_H2_R2_H1

theorem OMA.solution : OMA.R_opg_3_edge_coloring_conjecture_R2_H2_R2.H1 :=
  OMA.P_opg_3_edge_coloring_conjecture_R2_H2_R2_H1.main_aux
