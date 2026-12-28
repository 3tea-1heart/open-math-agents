import OMAReductions.R_mo_162776_R1_H1_R1_H1_R1_H1_R1

-- Credit: @brownjasonlee
/-! Repeat a finite trajectory by restarting at its return point.
    The vector field need not have unique trajectories. -/

open Set Function Filter Topology OMA.S_mo_162776

namespace TrapSweep

variable {d : ℕ} {w : Space d → Space d} {U : Set (Space d)}
  {T : ℝ} {ψ : Space d → ℝ → Space d}

noncomputable def path (T : ℝ) (ψ : Space d → ℝ → Space d) (x : Space d) (s : ℝ) :=
  let k := ⌊s / T⌋₊
  ψ ((fun z => ψ z T)^[k] x) (s - k * T)

lemma slot (hT : 0 < T) {s : ℝ} (hs : 0 ≤ s) :
    ∃ n : ℕ, n * T ≤ s ∧ s < n * T + T := by
  have ha : 0 ≤ s / T := div_nonneg hs hT.le
  refine ⟨⌊s / T⌋₊, (le_div_iff₀ hT).mp (Nat.floor_le ha), ?_⟩
  simpa [add_mul] using (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (s / T))

lemma half (hT : 0 < T) (ψ : Space d → ℝ → Space d) (x : Space d) (n : ℕ) {s : ℝ}
    (hl : n * T ≤ s) (hr : s < n * T + T) :
    path T ψ x s = ψ ((fun z => ψ z T)^[n] x) (s - n * T) := by
  have hs : 0 ≤ s := (mul_nonneg (Nat.cast_nonneg n) hT.le).trans hl
  have hn : ⌊s / T⌋₊ = n := by
    rw [Nat.floor_eq_iff (div_nonneg hs hT.le), le_div_iff₀ hT, div_lt_iff₀ hT, add_mul, one_mul]
    exact ⟨hl, hr⟩
  simp only [path, hn]

lemma segment (hT : 0 < T) (hz : ∀ x ∈ closure U, ψ x 0 = x)
    (hr : MapsTo (fun x => ψ x T) (closure U) U)
    {x : Space d} (hx : x ∈ closure U) (n : ℕ) {s : ℝ}
    (hs : s ∈ Icc ((n : ℝ) * T) (n * T + T)) :
    path T ψ x s = ψ ((fun z => ψ z T)^[n] x) (s - n * T) := by
  rcases hs.2.lt_or_eq with hl | he
  · exact half hT ψ x n hs.1 hl
  have he' : s = (↑(n+1 : ℕ) : ℝ) * T := by simpa [add_mul] using he
  rw [half hT ψ x (n+1) he'.ge (by linarith), he', sub_self, iterate_succ_apply']
  have hi : MapsTo (fun x => ψ x T) (closure U) (closure U) :=
    fun _ h => subset_closure (hr h)
  rw [hz _ (hi (hi.iterate n hx)), Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_sub_cancel_left]


lemma perSegment (hT : 0 < T) (hz : ∀ x ∈ closure U, ψ x 0 = x)
    (hr : MapsTo (fun x => ψ x T) (closure U) U)
    (hd : ∀ x ∈ closure U, ∀ t ∈ Icc 0 T, HasDerivWithinAt (ψ x) (w (ψ x t)) (Icc 0 T) t)
    {x : Space d} (hx : x ∈ closure U) (n : ℕ) {s : ℝ}
    (hs : s ∈ Icc ((n : ℝ) * T) (n * T + T)) :
    HasDerivWithinAt (path T ψ x) (w (path T ψ x s)) (Icc ((n : ℝ) * T) (n * T + T)) s := by
  have hi : MapsTo (fun x => ψ x T) (closure U) (closure U) :=
    fun _ h => subset_closure (hr h)
  have hsub : MapsTo (fun y : ℝ => y - n * T) (Icc ((n : ℝ) * T) (n * T + T)) (Icc 0 T) := by
    rintro y ⟨h₁,h₂⟩
    exact ⟨sub_nonneg.mpr h₁, by dsimp; linarith⟩
  have ht := hd _ (hi.iterate n hx) _ (hsub hs)
  have hc := ht.scomp s (((hasDerivAt_id' s).sub_const ((n : ℝ) * T)).hasDerivWithinAt) hsub
  rw [one_smul] at hc
  rw [segment hT hz hr hx n hs]
  exact hc.congr (fun _ ht' => segment hT hz hr hx n ht') (segment hT hz hr hx n hs)

lemma globalDeriv (hT : 0 < T) (hz : ∀ x ∈ closure U, ψ x 0 = x)
    (hr : MapsTo (fun x => ψ x T) (closure U) U)
    (hd : ∀ x ∈ closure U, ∀ t ∈ Icc 0 T, HasDerivWithinAt (ψ x) (w (ψ x t)) (Icc 0 T) t)
    {x : Space d} (hx : x ∈ closure U) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (path T ψ x) (w (path T ψ x s)) (Ici 0) s := by
  obtain ⟨n,hl,hu⟩ := slot hT hs
  have ha := perSegment hT hz hr hd hx n (s := s) ⟨hl,hu.le⟩
  rcases hl.lt_or_eq with h | h
  · exact ha.mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (mem_of_superset (Ioo_mem_nhds h hu) Ioo_subset_Icc_self))
  cases n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_add] at h ha
    subst s
    exact ha.mono_of_mem_nhdsWithin (mem_of_superset (Ico_mem_nhdsGE hT) Ico_subset_Icc_self)
  | succ k =>
    have e : (k : ℝ) * T + T = s := by simpa [add_mul] using h
    have hl' : (k : ℝ) * T < s := by linarith
    have hb := perSegment hT hz hr hd hx k (s := s) ⟨hl'.le,e.ge⟩
    apply (hb.union ha).mono_of_mem_nhdsWithin
    apply mem_nhdsWithin_of_mem_nhds
    refine mem_of_superset (Ioo_mem_nhds hl' hu) ?_
    rintro y ⟨h₁, h₂⟩
    rcases le_total y s with hy | hy
    · exact Or.inl ⟨h₁.le, hy.trans e.ge⟩
    · exact Or.inr ⟨h.le.trans hy, h₂.le⟩



def sweep (T : ℝ) (ψ : Space d → ℝ → Space d) (U : Set (Space d)) :=
  uncurry ψ '' (U ×ˢ Icc 0 T)

lemma inSweep (hT : 0 < T) (hr : MapsTo (fun x => ψ x T) (closure U) U)
    {x : Space d} (hx : x ∈ closure U) (V : Set (Space d)) (hV : U ⊆ V) (hv : x ∈ V)
    {s : ℝ} (hs : 0 ≤ s) : path T ψ x s ∈ sweep T ψ V := by
  obtain ⟨n,hl,hu⟩ := slot hT hs
  let g := fun x => ψ x T
  have hi : MapsTo g (closure U) (closure U) := fun _ h => subset_closure (hr h)
  have h : g^[n] x ∈ V := by
    cases n with
    | zero => exact hv
    | succ n =>
      rw [iterate_succ_apply']
      exact hV (hr (hi.iterate n hx))
  exact ⟨(g^[n] x, s - n*T), ⟨h,sub_nonneg.mpr hl,by dsimp; linarith⟩,
    (half hT ψ x n hl hu).symm⟩

lemma shifted (hT : 0 < T) (hz : ∀ x ∈ closure U, ψ x 0 = x)
    (hr : MapsTo (fun x => ψ x T) (closure U) U)
    (hd : ∀ x ∈ closure U, ∀ t ∈ Icc 0 T, HasDerivWithinAt (ψ x) (w (ψ x t)) (Icc 0 T) t)
    {x : Space d} (hx : x ∈ closure U) {s : ℝ} (hs : 0 ≤ s) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r => path T ψ x (s + r)) (w (path T ψ x (s + t))) (Ici 0) t := by
  have hm : MapsTo (fun r => s + r) (Ici 0) (Ici 0) := fun _ h => add_nonneg hs h
  have h := globalDeriv hT hz hr hd hx (add_nonneg hs ht)
  have hh := h.scomp t (((hasDerivAt_id' t).const_add s).hasDerivWithinAt) hm
  rw [one_smul] at hh
  exact hh


end TrapSweep

open TrapSweep

theorem OMA.solution : OMA.R_mo_162776_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro d w U T ψ hT hU hz hr hc ho hd
  let W := sweep T ψ U
  let g := fun x => ψ x T
  let K := sweep T ψ (g '' closure U)
  have incl : ∀ {A B : Set (Space d)}, A ⊆ B → sweep T ψ A ⊆ sweep T ψ B := by
    rintro A B h _ ⟨z,⟨hu,ht⟩,rfl⟩
    exact ⟨z,⟨h hu,ht⟩,rfl⟩
  have slice : ∀ t ∈ Icc 0 T, ContinuousOn (fun x => ψ x t) (closure U) := by
    intro t ht
    exact hc.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hx => ⟨hx, ht⟩)
  have hW : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩
    refine mem_of_superset ((ho t ht).mem_nhds (show ψ x t ∈ (fun z => ψ z t) '' U from
      ⟨x,hx,rfl⟩)) ?_
    rintro y ⟨z,hu,rfl⟩
    exact ⟨(z,t),⟨hu,ht⟩,rfl⟩
  have hUW : U ⊆ W := fun x hx => ⟨(x,0),⟨hx,le_rfl,hT.le⟩,hz x (subset_closure hx)⟩
  have compact : IsCompact (sweep T ψ (closure U)) :=
    (hU.prod isCompact_Icc).image_of_continuousOn hc
  have hCW : closure W ⊆ sweep T ψ (closure U) :=
    closure_minimal (incl subset_closure) compact.isClosed
  have hWC : sweep T ψ (closure U) ⊆ closure W := by
    rintro _ ⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩
    have h : MapsTo (fun y => ψ y t) U W := fun y hy => ⟨(y,t),⟨hy,ht⟩,rfl⟩
    exact h.closure_of_continuousOn (slice t ht) hx
  have hret : g '' closure U ⊆ U := hr.image_subset
  have hK : IsCompact K := by
    have hg : IsCompact (g '' closure U) :=
      hU.image_of_continuousOn (slice T ⟨hT.le,le_rfl⟩)
    apply (hg.prod isCompact_Icc).image_of_continuousOn
    exact hc.mono (fun _ hh => ⟨subset_closure (hret hh.1),hh.2⟩)
  have hKW : K ⊆ W := incl hret

  have lift : ∀ y ∈ closure W, ∃ x ∈ closure U, ∃ s ∈ Icc 0 T,
      ψ x s = y ∧ (y ∈ W → x ∈ U) := by
    intro y hy
    by_cases h : y ∈ W
    · obtain ⟨⟨x,t⟩,⟨hx,ht⟩,he⟩ := h
      exact ⟨x,subset_closure hx,t,ht,he,fun _ => hx⟩
    · obtain ⟨⟨x,t⟩,⟨hx,ht⟩,he⟩ := hCW hy
      exact ⟨x,hx,t,ht,he,fun h' => (h h').elim⟩
  have paths : ∀ y : Space d, ∃ f : ℝ → Space d, y ∈ closure W →
      f 0 = y ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f (w (f t)) (Ici 0) t ∧ f t ∈ closure W) ∧
      (y ∈ W → ∀ t ∈ Ici (0 : ℝ), f t ∈ W) ∧ f T ∈ K := by
    intro y
    by_cases hy : y ∈ closure W
    · obtain ⟨x,hx,s,hs,rfl,hinside⟩ := lift y hy
      refine ⟨fun r => path T ψ x (s+r), fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
      · simpa using segment hT hz hr hx 0 (s := s) (by simpa using hs)
      · intro t ht
        exact ⟨shifted hT hz hr hd hx hs.1 ht, hWC (inSweep hT hr hx (closure U)
          subset_closure hx (add_nonneg hs.1 ht))⟩
      · intro h t ht
        exact inSweep hT hr hx U (Subset.refl U) (hinside h) (add_nonneg hs.1 ht)
      · have h : s+T ∈ Icc ((1 : ℕ) * T) ((1 : ℕ) * T + T) := by
          simp only [Nat.cast_one, one_mul]
          exact ⟨le_add_of_nonneg_left hs.1, add_le_add_left hs.2 T⟩
        have e : path T ψ x (s + T) = ψ (g x) s := by
          simpa [g] using segment hT hz hr hx 1 h
        exact ⟨(g x,s),⟨⟨x,hx,rfl⟩,hs⟩,e.symm⟩
    · exact ⟨fun _ => y,fun h => (hy h).elim⟩
  choose Φ hΦ using paths
  refine ⟨W,Φ,hW,hUW,compact.of_isClosed_subset isClosed_closure hCW,?_,?_,?_⟩
  · exact fun x hx => ⟨(hΦ x hx).1,(hΦ x hx).2.1⟩
  · exact fun x hx => (hΦ x (subset_closure hx)).2.2.1 hx
  · refine Subset.trans (closure_minimal ?_ hK.isClosed) hKW
    rintro _ ⟨x,hx,rfl⟩
    exact (hΦ x hx).2.2.2

