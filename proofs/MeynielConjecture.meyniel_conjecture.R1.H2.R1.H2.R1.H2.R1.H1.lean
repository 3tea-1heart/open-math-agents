import OMAReductions.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1_H2_R1_H2_R1

open MeynielConjecture

private lemma step_refl {V : Type*} (G : SimpleGraph V) (x : V) : Step G x x := by
  unfold Step; tauto

private lemma step_symm {V : Type*} {G : SimpleGraph V} {x y : V} (h : Step G x y) :
    Step G y x := by
  unfold Step at h ⊢
  rcases h with rfl | hadj
  · exact Or.inl rfl
  · exact Or.inr hadj.symm

private lemma copsCatchWithin_mono {V : Type*} {G : SimpleGraph V} {k m m' : ℕ}
    {c : Fin k → V} {r : V} (hm : m ≤ m') (h : CopsCatchWithin G k m c r) :
    CopsCatchWithin G k m' c r := by
  induction m generalizing m' c r with
  | zero =>
    cases m' with
    | zero => exact h
    | succ m' => exact Or.inl h
  | succ m ih =>
    cases m' with
    | zero => omega
    | succ m' =>
      rcases h with hcap | ⟨c', hstep, hcap' | hnext⟩
      · exact Or.inl hcap
      · exact Or.inr ⟨c', hstep, Or.inl hcap'⟩
      · exact Or.inr ⟨c', hstep, Or.inr fun r' hr' => ih (by omega) (hnext r' hr')⟩

private lemma copsCatchWithin_uniform {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {c : Fin k → V} {r : V}
    (h : ∀ r' : V, Step G r r' → ∃ m, CopsCatchWithin G k m c r') :
    ∃ M, ∀ r' : V, Step G r r' → CopsCatchWithin G k M c r' := by
  classical
  let f : V → ℕ := fun r' => if hr' : Step G r r' then Classical.choose (h r' hr') else 0
  refine ⟨Finset.univ.sup f, fun r' hr' => ?_⟩
  have hle : f r' ≤ Finset.univ.sup f := Finset.le_sup (f := f) (Finset.mem_univ r')
  have hspec : CopsCatchWithin G k (f r') c r' := by
    have hf : f r' = Classical.choose (h r' hr') := by simp [f, hr']
    rw [hf]
    exact Classical.choose_spec (h r' hr')
  exact copsCatchWithin_mono hle hspec

private lemma walk_eq_of_length_le_zero {V : Type*} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) (h : w.length ≤ 0) : a = b := by
  cases w with
  | nil => rfl
  | cons _ _ => simp at h

private lemma walk_step_of_length_le_succ {V : Type*} {G : SimpleGraph V} {a b : V} {N : ℕ}
    (w : G.Walk a b) (h : w.length ≤ N + 1) :
    ∃ a', Step G a a' ∧ ∃ w' : G.Walk a' b, w'.length ≤ N := by
  cases w with
  | nil => exact ⟨a, step_refl G a, .nil, Nat.zero_le N⟩
  | @cons _ c _ hac w' =>
    simp only [SimpleGraph.Walk.length_cons] at h
    exact ⟨c, Or.inr hac, w', by omega⟩

private lemma walk_lift_comp {V : Type*} {G : SimpleGraph V} {U : Set V} {r0 : V} (hr0 : r0 ∈ U) :
    ∀ {a b : U} (q : (G.induce U).Walk a b) (ha : (G.induce U).Reachable ⟨r0, hr0⟩ a),
      (G.induce {w | ∃ hw : w ∈ U, (G.induce U).Reachable ⟨r0, hr0⟩ ⟨w, hw⟩}).Reachable
        ⟨a.1, a.2, ha⟩ ⟨b.1, b.2, ha.trans ⟨q⟩⟩ := by
  intro a b q ha
  induction q with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy q' ih =>
    have hy : (G.induce U).Reachable ⟨r0, hr0⟩ y :=
      ha.trans (SimpleGraph.Adj.reachable hxy)
    have hadj : (G.induce {w | ∃ hw : w ∈ U, (G.induce U).Reachable ⟨r0, hr0⟩ ⟨w, hw⟩}).Adj
        ⟨x.1, x.2, ha⟩ ⟨y.1, y.2, hy⟩ := hxy
    exact (SimpleGraph.Adj.reachable hadj).trans (ih hy)

private lemma step_path_close {V : Type*} {G : SimpleGraph V} {p : ℕ → V}
    (hp : ∀ j, Step G (p j) (p (j + 1))) {a b : ℕ} (h1 : a ≤ b + 1) (h2 : b ≤ a + 1) :
    Step G (p a) (p b) := by
  have hcases : a = b ∨ b = a + 1 ∨ a = b + 1 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact step_refl G _
  · exact hp a
  · exact step_symm (hp b)

private lemma fin_append_step {V : Type*} {G : SimpleGraph V} {d m : ℕ}
    {x x' : Fin d → V} {y y' : Fin m → V}
    (hx : ∀ i, Step G (x i) (x' i)) (hy : ∀ j, Step G (y j) (y' j)) :
    ∀ k : Fin (d + m), Step G (Fin.append x y k) (Fin.append x' y' k) := by
  intro k
  refine Fin.addCases ?_ ?_ k
  · intro i; simpa [Fin.append_left] using hx i
  · intro j; simpa [Fin.append_right] using hy j

theorem OMA.solution : OMA.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G hG d m hnotwin
  let R : (Fin d → V) → Set V := fun x =>
    {r | ∃ y : Fin m → V, ∀ n : ℕ, ¬ CopsCatchWithin G (d + m) n (Fin.append x y) r}
  refine ⟨R, ⟨?_, ?_⟩, ?_⟩
  · intro x r hr i hstep
    obtain ⟨y, hy⟩ := hr
    let x' : Fin d → V := Function.update x i r
    have hx' : ∀ j, Step G (x j) (x' j) := by
      intro j
      dsimp [x']
      by_cases hji : j = i
      · subst hji; simpa using hstep
      · simp [hji, step_refl G]
    have hcatch1 : CopsCatchWithin G (d + m) 1 (Fin.append x y) r := by
      refine Or.inr ⟨Fin.append x' y, fin_append_step hx' (fun j => step_refl G (y j)), Or.inl ?_⟩
      refine ⟨Fin.castAdd m i, ?_⟩
      simp [Fin.append_left, x']
    exact hy 1 hcatch1
  · intro x r hr x' hx'
    obtain ⟨y, hy⟩ := hr
    by_contra hno
    push Not at hno
    have hall : ∀ z : V, Step G r z → ∃ n, CopsCatchWithin G (d + m) n (Fin.append x' y) z := by
      intro z hz
      have hnotR : z ∉ R x' := hno z hz
      dsimp [R] at hnotR
      push Not at hnotR
      exact hnotR y
    obtain ⟨M, hM⟩ := copsCatchWithin_uniform hall
    have hcatch : CopsCatchWithin G (d + m) (M + 1) (Fin.append x y) r :=
      Or.inr ⟨Fin.append x' y, fin_append_step hx' (fun j => step_refl G (y j)), Or.inr hM⟩
    exact hy (M + 1) hcatch
  · intro f hf
    let U : Set V := {r | ∃ z, Step G z r ∧ r ∈ R (fun i => f i z)}
    by_contra hno
    push Not at hno
    apply hnotwin
    choose p h hp hlip hfeq using hf
    have hf_step : ∀ i x y, Step G x y → Step G (f i x) (f i y) := by
      intro i x y hxy
      rw [hfeq i x, hfeq i y]
      exact step_path_close (hp i) (hlip i x y hxy) (hlip i y x (step_symm hxy))
    -- Phase 3: once m cops are on s (connected component of r in U) and d cops are at f _ z with Step z r
    have hplay : ∀ (r0 : V) (hr0 : r0 ∈ U),
        let s : Set V := {w | ∃ hw : w ∈ U, (G.induce U).Reachable ⟨r0, hr0⟩ ⟨w, hw⟩}
        ∀ (n : ℕ) (cs : Fin m → s) (z r : V) (hrs : r ∈ s),
          Step G z r →
          CopsCatchWithin (G.induce s) m n cs ⟨r, hrs⟩ →
          ∃ N, CopsCatchWithin G (d + m) N (Fin.append (fun i => f i z) (fun j => (cs j).1)) r := by
      intro r0 hr0 s n
      induction n with
      | zero =>
        intro cs z r hrs _ hcap
        obtain ⟨j, hj⟩ := hcap
        refine ⟨0, ⟨Fin.natAdd d j, ?_⟩⟩
        simp only [Fin.append_right]
        exact congrArg Subtype.val hj
      | succ n ih =>
        intro cs z r hrs hzr hwin
        rcases hwin with hcap | ⟨cs', hcs_step, hcap' | hnext⟩
        · obtain ⟨j, hj⟩ := hcap
          refine ⟨0, ⟨Fin.natAdd d j, ?_⟩⟩
          simp only [Fin.append_right]
          exact congrArg Subtype.val hj
        · obtain ⟨j, hj⟩ := hcap'
          have hmy : ∀ j', Step G (cs j').1 (cs' j').1 := by
            intro j'
            rcases hcs_step j' with heq | hadj
            · exact Or.inl (congrArg Subtype.val heq)
            · exact Or.inr hadj
          refine ⟨1, Or.inr ⟨Fin.append (fun i => f i r) (fun j' => (cs' j').1),
            fin_append_step (fun i => hf_step i z r hzr) hmy, Or.inl ⟨Fin.natAdd d j, ?_⟩⟩⟩
          simp only [Fin.append_right]
          exact congrArg Subtype.val hj
        · have hmy : ∀ j', Step G (cs j').1 (cs' j').1 := by
            intro j'
            rcases hcs_step j' with heq | hadj
            · exact Or.inl (congrArg Subtype.val heq)
            · exact Or.inr hadj
          have hafter : ∀ r' : V, Step G r r' →
              ∃ N, CopsCatchWithin G (d + m) N (Fin.append (fun i => f i r) (fun j' => (cs' j').1)) r' := by
            intro r' hrr'
            by_cases hr'R : r' ∈ R (fun i => f i r)
            · have hr'U : r' ∈ U := ⟨r, hrr', hr'R⟩
              have hr's : r' ∈ s := by
                refine ⟨hr'U, hrs.2.trans ?_⟩
                rcases hrr' with rfl | hadj
                · exact SimpleGraph.Reachable.refl _
                · exact SimpleGraph.Adj.reachable hadj
              have hstep_s : Step (G.induce s) ⟨r, hrs⟩ ⟨r', hr's⟩ := by
                rcases hrr' with rfl | hadj
                · exact Or.inl rfl
                · exact Or.inr hadj
              exact ih cs' r r' hr's hrr' (hnext ⟨r', hr's⟩ hstep_s)
            · dsimp [R] at hr'R
              push Not at hr'R
              exact hr'R (fun j' => (cs' j').1)
          obtain ⟨M, hM⟩ := copsCatchWithin_uniform hafter
          exact ⟨M + 1, Or.inr ⟨Fin.append (fun i => f i r) (fun j' => (cs' j').1),
            fin_append_step (fun i => hf_step i z r hzr) hmy, Or.inr hM⟩⟩
    -- Phase 2: relocate m cops from y to cs while d cops shadow f _ r
    have hreloc : ∀ (r0 : V) (hr0 : r0 ∈ U),
        let s : Set V := {w | ∃ hw : w ∈ U, (G.induce U).Reachable ⟨r0, hr0⟩ ⟨w, hw⟩}
        ∀ (cs : Fin m → s),
          (∀ w : s, ∃ n, CopsCatchWithin (G.induce s) m n cs w) →
          ∀ (N : ℕ) (y : Fin m → V) (z r : V) (hrs : r ∈ s),
            (∀ j, ∃ w : G.Walk (y j) (cs j).1, w.length ≤ N) →
            Step G z r →
            ∃ M, CopsCatchWithin G (d + m) M (Fin.append (fun i => f i z) y) r := by
      intro r0 hr0 s cs hwin_s N
      induction N with
      | zero =>
        intro y z r hrs hwalks hzr
        have hy_eq : y = fun j => (cs j).1 := by
          ext j
          obtain ⟨w, hw⟩ := hwalks j
          exact walk_eq_of_length_le_zero w hw
        subst hy_eq
        obtain ⟨n, hn⟩ := hwin_s ⟨r, hrs⟩
        exact hplay r0 hr0 n cs z r hrs hzr hn
      | succ N ih =>
        intro y z r hrs hwalks hzr
        have hstep_ex : ∀ j, ∃ a', Step G (y j) a' ∧ ∃ w' : G.Walk a' (cs j).1, w'.length ≤ N := by
          intro j
          obtain ⟨w, hw⟩ := hwalks j
          exact walk_step_of_length_le_succ w hw
        choose y' hy'_step hy'_walks using hstep_ex
        have hafter : ∀ r' : V, Step G r r' →
            ∃ M, CopsCatchWithin G (d + m) M (Fin.append (fun i => f i r) y') r' := by
          intro r' hrr'
          by_cases hr'R : r' ∈ R (fun i => f i r)
          · have hr'U : r' ∈ U := ⟨r, hrr', hr'R⟩
            have hr's : r' ∈ s := by
              refine ⟨hr'U, hrs.2.trans ?_⟩
              rcases hrr' with rfl | hadj
              · exact SimpleGraph.Reachable.refl _
              · exact SimpleGraph.Adj.reachable hadj
            exact ih y' r r' hr's hy'_walks hrr'
          · dsimp [R] at hr'R
            push Not at hr'R
            exact hr'R y'
        obtain ⟨M, hM⟩ := copsCatchWithin_uniform hafter
        exact ⟨M + 1, Or.inr ⟨Fin.append (fun i => f i r) y',
          fin_append_step (fun i => hf_step i z r hzr) hy'_step, Or.inr hM⟩⟩
    -- Locked state: d cops at f _ z with Step z r
    have hlocked : ∀ (y : Fin m → V) (z r : V), Step G z r →
        ∃ M, CopsCatchWithin G (d + m) M (Fin.append (fun i => f i z) y) r := by
      intro y z r hzr
      by_cases hrR : r ∈ R (fun i => f i z)
      · have hrU : r ∈ U := ⟨z, hzr, hrR⟩
        let s : Set V := {w | ∃ hw : w ∈ U, (G.induce U).Reachable ⟨r, hrU⟩ ⟨w, hw⟩}
        have hs_sub : s ⊆ U := fun _ hw => hw.1
        have hr_s : r ∈ s := ⟨hrU, SimpleGraph.Reachable.refl _⟩
        have hs_conn : (G.induce s).Connected := by
          have : Nonempty s := ⟨⟨r, hr_s⟩⟩
          refine ⟨fun a b => ?_⟩
          have hab : (G.induce U).Reachable ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩ := a.2.2.symm.trans b.2.2
          obtain ⟨q⟩ := hab
          exact walk_lift_comp hrU q a.2.2
        obtain ⟨cs, hwin_s⟩ := hno s hs_sub hs_conn
        have hwalk : ∀ j : Fin m, Nonempty (G.Walk (y j) (cs j).1) := fun j => hG (y j) (cs j).1
        let lenFn : Fin m → ℕ := fun j => (Classical.choice (hwalk j)).length
        let N : ℕ := Finset.univ.sup lenFn
        have hwalks : ∀ j, ∃ w : G.Walk (y j) (cs j).1, w.length ≤ N :=
          fun j => ⟨Classical.choice (hwalk j), Finset.le_sup (f := lenFn) (Finset.mem_univ j)⟩
        exact hreloc r hrU cs hwin_s N y z r hr_s hwalks hzr
      · dsimp [R] at hrR
        push Not at hrR
        exact hrR y
    -- Phase 1: lock all d cops onto p _ (h _ r)
    let H : Fin d → ℕ := fun i => Finset.univ.sup (h i)
    have hH_le : ∀ i x, h i x ≤ H i := fun i x => Finset.le_sup (f := h i) (Finset.mem_univ x)
    have hreach : ∀ (pot : ℕ) (L : Finset (Fin d)) (k : Fin d → ℕ) (y : Fin m → V) (r : V),
        (∀ i ∈ L, k i ≤ h i r + 1 ∧ h i r ≤ k i + 1) →
        (∀ i ∉ L, k i ≤ h i r + 1 ∧ k i ≤ H i) →
        (∑ i ∈ Finset.univ \ L, (H i + 1 - k i)) ≤ pot →
        ∃ M, CopsCatchWithin G (d + m) M (Fin.append (fun i => p i (k i)) y) r := by
      intro pot
      induction pot with
      | zero =>
        intro L k y r hL hnL hpot
        have hall_close : ∀ i : Fin d, k i ≤ h i r + 1 ∧ h i r ≤ k i + 1 := by
          intro i
          by_cases hi : i ∈ L
          · exact hL i hi
          · exfalso
            have hi_mem : i ∈ Finset.univ \ L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
            have hle := Finset.single_le_sum (f := fun j => H j + 1 - k j)
              (fun _ _ => Nat.zero_le _) hi_mem
            have hkH := (hnL i hi).2
            omega
        have hx_step : ∀ i : Fin d, Step G (p i (k i)) (f i r) := by
          intro i
          rw [hfeq i r]
          exact step_path_close (hp i) (hall_close i).1 (hall_close i).2
        have hafter : ∀ r' : V, Step G r r' →
            ∃ M, CopsCatchWithin G (d + m) M (Fin.append (fun i => f i r) y) r' :=
          fun r' hrr' => hlocked y r r' hrr'
        obtain ⟨M, hM⟩ := copsCatchWithin_uniform hafter
        exact ⟨M + 1, Or.inr ⟨Fin.append (fun i => f i r) y,
          fin_append_step hx_step (fun j => step_refl G (y j)), Or.inr hM⟩⟩
      | succ pot ih =>
        intro L k y r hL hnL hpot
        by_cases hLall : L = Finset.univ
        · subst hLall
          have hx_step : ∀ i : Fin d, Step G (p i (k i)) (f i r) := by
            intro i
            rw [hfeq i r]
            have hc := hL i (Finset.mem_univ i)
            exact step_path_close (hp i) hc.1 hc.2
          have hafter : ∀ r' : V, Step G r r' →
              ∃ M, CopsCatchWithin G (d + m) M (Fin.append (fun i => f i r) y) r' :=
            fun r' hrr' => hlocked y r r' hrr'
          obtain ⟨M, hM⟩ := copsCatchWithin_uniform hafter
          exact ⟨M + 1, Or.inr ⟨Fin.append (fun i => f i r) y,
            fin_append_step hx_step (fun j => step_refl G (y j)), Or.inr hM⟩⟩
        · let L' : Finset (Fin d) := L ∪ (Finset.univ.filter fun i => h i r ≤ k i + 1)
          let k' : Fin d → ℕ := fun i => if i ∈ L' then h i r else k i + 1
          have hx_step : ∀ i : Fin d, Step G (p i (k i)) (p i (k' i)) := by
            intro i
            dsimp [k']
            split_ifs with hi'
            · have hclose : k i ≤ h i r + 1 ∧ h i r ≤ k i + 1 := by
                rcases Finset.mem_union.mp hi' with hiL | hiF
                · exact hL i hiL
                · have h2 : h i r ≤ k i + 1 := (Finset.mem_filter.mp hiF).2
                  by_cases hiL : i ∈ L
                  · exact hL i hiL
                  · exact ⟨(hnL i hiL).1, h2⟩
              exact step_path_close (hp i) hclose.1 hclose.2
            · exact hp i (k i)
          have hpot_lt : (∑ i ∈ Finset.univ \ L', (H i + 1 - k' i)) <
              (∑ i ∈ Finset.univ \ L, (H i + 1 - k i)) := by
            have hsub : Finset.univ \ L' ⊆ Finset.univ \ L := by
              intro i hi
              rw [Finset.mem_sdiff] at hi ⊢
              exact ⟨hi.1, fun hiL => hi.2 (Finset.mem_union_left _ hiL)⟩
            have hnonempty : (Finset.univ \ L).Nonempty := by
              by_contra hempty
              rw [Finset.not_nonempty_iff_eq_empty] at hempty
              apply hLall
              ext i
              simp only [Finset.mem_univ, iff_true]
              by_contra hiL
              have : i ∈ Finset.univ \ L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiL⟩
              rw [hempty] at this
              exact Finset.notMem_empty i this
            have hle_sum : ∑ i ∈ Finset.univ \ L', (H i + 1 - k' i) ≤
                ∑ i ∈ Finset.univ \ L, (if i ∈ Finset.univ \ L' then H i + 1 - k' i else 0) := by
              rw [← Finset.sum_filter]
              have hfilt : (Finset.univ \ L).filter (fun i => i ∈ Finset.univ \ L') = Finset.univ \ L' := by
                ext i; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hi => hsub hi
              rw [hfilt]
            refine lt_of_le_of_lt hle_sum ?_
            apply Finset.sum_lt_sum
            · intro i hi
              have hiL : i ∉ L := (Finset.mem_sdiff.mp hi).2
              split_ifs with hi'
              · have hnotL' : i ∉ L' := (Finset.mem_sdiff.mp hi').2
                have hk' : k' i = k i + 1 := by simp [k', hnotL']
                rw [hk']
                omega
              · exact Nat.zero_le _
            · obtain ⟨i0, hi0⟩ := hnonempty
              refine ⟨i0, hi0, ?_⟩
              have hi0L : i0 ∉ L := (Finset.mem_sdiff.mp hi0).2
              have hkH := (hnL i0 hi0L).2
              split_ifs with hi0'
              · have hnotL' : i0 ∉ L' := (Finset.mem_sdiff.mp hi0').2
                have hk' : k' i0 = k i0 + 1 := by simp [k', hnotL']
                rw [hk']
                omega
              · omega
          have hafter : ∀ r' : V, Step G r r' →
              ∃ M, CopsCatchWithin G (d + m) M (Fin.append (fun i => p i (k' i)) y) r' := by
            intro r' hrr'
            refine ih L' k' y r' ?_ ?_ (by omega)
            · intro i hi'
              have hk' : k' i = h i r := by simp [k', hi']
              rw [hk']
              exact ⟨hlip i r r' hrr', hlip i r' r (step_symm hrr')⟩
            · intro i hi'
              have hk' : k' i = k i + 1 := by simp [k', hi']
              have hgt : k i + 1 < h i r := by
                by_contra hle
                apply hi'
                exact Finset.mem_union_right L (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩)
              have hstep_h : h i r ≤ h i r' + 1 := hlip i r r' hrr'
              have hH := hH_le i r
              rw [hk']
              exact ⟨by omega, by omega⟩
          obtain ⟨M, hM⟩ := copsCatchWithin_uniform hafter
          exact ⟨M + 1, Or.inr ⟨Fin.append (fun i => p i (k' i)) y,
            fin_append_step hx_step (fun j => step_refl G (y j)), Or.inr hM⟩⟩
    obtain ⟨u0⟩ := hG.nonempty
    refine ⟨Fin.append (fun i => p i 0) (fun _ => u0), fun r => ?_⟩
    exact hreach (∑ i ∈ Finset.univ \ (∅ : Finset (Fin d)), (H i + 1 - 0)) ∅ (fun _ => 0)
      (fun _ => u0) r (fun _ hi => absurd hi (Finset.notMem_empty _))
      (fun i _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) le_rfl
