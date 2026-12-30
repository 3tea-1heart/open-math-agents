import OMAStatements.S_mo_391509_c2
open Topology Set Metric RelCWComplex
namespace OMA.P_mo_391509_c2
universe u

section
variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

lemma cell_eq {n m : ℕ} {i : cell (univ : Set X) n} {j : cell (univ : Set X) m} {x : X}
    (h1 : x ∈ openCell n i) (h2 : x ∈ openCell m j) :
    (⟨n, i⟩ : Σ n, cell (univ : Set X) n) = ⟨m, j⟩ :=
  RelCWComplex.eq_of_not_disjoint_openCell (Set.not_disjoint_iff.2 ⟨x, h1, h2⟩)

lemma exists_openCell (x : X) : ∃ c : Σ n, cell (univ : Set X) n, x ∈ openCell c.1 c.2 := by
  have : x ∈ ⋃ (n : ℕ) (j : cell (univ : Set X) n), openCell n j := by
    rw [CWComplex.iUnion_openCell_eq_complex]; trivial
  simp only [mem_iUnion] at this
  obtain ⟨n, j, h⟩ := this
  exact ⟨⟨n, j⟩, h⟩

lemma closedCell_sub {n : ℕ} {i : cell (univ : Set X) n} {x : X} (h : x ∈ closedCell n i) :
    x ∈ openCell n i ∨ ∃ m, m < n ∧ ∃ j : cell (univ : Set X) m, x ∈ openCell m j := by
  rw [← cellFrontier_union_openCell_eq_closedCell] at h
  rcases h with h | h
  · right
    obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell n i
    have := hI h
    simp only [mem_iUnion, exists_prop] at this
    obtain ⟨m, hm, j, -, hj⟩ := this
    exact ⟨m, hm, j, hj⟩
  · exact .inl h

lemma frontier_not_open {n : ℕ} {i e : cell (univ : Set X) n} {x : X} (h : x ∈ cellFrontier n i) :
    x ∉ openCell n e := by
  intro h'
  obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell n i
  have := hI h
  simp only [mem_iUnion, exists_prop] at this
  obtain ⟨m, hm, j, -, hj⟩ := this
  have := congrArg Sigma.fst (cell_eq hj h')
  simp only at this
  omega

lemma continuousOn_frontier {n : ℕ} (g : X → ℝ)
    (hg : ∀ m < n, ∀ e : cell (univ : Set X) m, ContinuousOn g (closedCell m e))
    (e : cell (univ : Set X) n) : ContinuousOn g (cellFrontier n e) := by
  obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_closedCell n e
  have hI' : cellFrontier n e ⊆ ⋃ c : (Σ m : Fin n, I m), closedCell (c.1 : ℕ) (c.2 : cell (univ : Set X) c.1) := by
    intro x hx
    have := hI hx
    simp only [mem_iUnion, exists_prop] at this ⊢
    obtain ⟨m, hm, j, hj, hx⟩ := this
    exact ⟨⟨⟨m, hm⟩, ⟨j, hj⟩⟩, hx⟩
  refine ContinuousOn.mono ?_ hI'
  apply LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _)
  · intro c; exact isClosed_closedCell
  · intro c; exact hg _ c.1.2 _

lemma ext_step (A : Set X) (hAc : IsClosed A) (n : ℕ) (g : X → ℝ) (hA : ContinuousOn g A)
    (hg : ∀ m < n, ∀ e : cell (univ : Set X) m, ContinuousOn g (closedCell m e)) :
    ∃ g' : X → ℝ, EqOn g' g A ∧
      (∀ m < n + 1, ∀ e : cell (univ : Set X) m, ContinuousOn g' (closedCell m e)) ∧
      (∀ x, (∀ e : cell (univ : Set X) n, x ∉ openCell n e) → g' x = g x) := by
  classical
  have key : ∀ e : cell (univ : Set X) n, ∃ T : C(Fin n → ℝ, ℝ),
      ∀ y ∈ sphere (0 : Fin n → ℝ) 1 ∪ (closedBall 0 1 ∩ map n e ⁻¹' A), T y = g (map n e y) := by
    intro e
    have hc := RelCWComplex.continuousOn n e
    have hcl : IsClosed (closedBall (0 : Fin n → ℝ) 1 ∩ map n e ⁻¹' A) :=
      hc.preimage_isClosed_of_isClosed isClosed_closedBall hAc
    have h1 : ContinuousOn (g ∘ map n e) (sphere (0 : Fin n → ℝ) 1) :=
      (continuousOn_frontier g hg e).comp (hc.mono sphere_subset_closedBall)
        (fun y hy => mem_image_of_mem _ hy)
    have h2 : ContinuousOn (g ∘ map n e) (closedBall (0 : Fin n → ℝ) 1 ∩ map n e ⁻¹' A) :=
      hA.comp (hc.mono inter_subset_left) (fun y hy => hy.2)
    have h3 := h1.union_of_isClosed h2 isClosed_sphere hcl
    obtain ⟨T, hT⟩ := ContinuousMap.exists_restrict_eq (isClosed_sphere.union hcl)
      ⟨_, h3.domRestrict⟩
    refine ⟨T, fun y hy => ?_⟩
    exact congrArg (fun f => f ⟨y, hy⟩) hT
  choose T hT using key
  let g' : X → ℝ := fun x => if h : ∃ e : cell (univ : Set X) n, x ∈ openCell n e then
    T h.choose ((map n h.choose).symm x) else g x
  have hout : ∀ x, (∀ e : cell (univ : Set X) n, x ∉ openCell n e) → g' x = g x := by
    intro x hx
    simp only [g']
    rw [dif_neg]
    push Not
    exact hx
  have hin : ∀ e : cell (univ : Set X) n, ∀ y ∈ closedBall (0 : Fin n → ℝ) 1,
      g' (map n e y) = T e y := by
    intro e y hy
    by_cases hb : y ∈ ball (0 : Fin n → ℝ) 1
    · have ho : map n e y ∈ openCell n e := mem_image_of_mem _ hb
      have hex : ∃ e' : cell (univ : Set X) n, map n e y ∈ openCell n e' := ⟨e, ho⟩
      have he : hex.choose = e := by
        have := cell_eq hex.choose_spec ho
        simpa using this
      simp only [g']
      rw [dif_pos hex, he, (map n e).left_inv (by rw [RelCWComplex.source_eq]; exact hb)]
    · have hs : y ∈ sphere (0 : Fin n → ℝ) 1 := by
        rw [mem_closedBall] at hy
        rw [mem_ball] at hb
        rw [mem_sphere]
        linarith
      rw [hout, hT e y (.inl hs)]
      intro e'
      exact frontier_not_open (i := e) (mem_image_of_mem _ hs)
  refine ⟨g', ?_, ?_, hout⟩
  · intro x hx
    by_cases h : ∃ e : cell (univ : Set X) n, x ∈ openCell n e
    · obtain ⟨e, y, hy, rfl⟩ := h
      have hy' := ball_subset_closedBall hy
      rw [hin e y hy', hT e y (.inr ⟨hy', hx⟩)]
    · push Not at h
      exact hout x h
  · intro m hm e
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · refine (hg m hm e).congr fun x hx => hout x fun e' he' => ?_
      rcases closedCell_sub hx with h | ⟨k, hk, j, h⟩
      · have := congrArg Sigma.fst (cell_eq h he'); simp only at this; omega
      · have := congrArg Sigma.fst (cell_eq h he'); simp only at this; omega
    · rw [continuousOn_iff_isClosed]
      intro t ht
      refine ⟨map m e '' (closedBall 0 1 ∩ T e ⁻¹' t), ?_, ?_⟩
      · apply IsCompact.isClosed
        apply IsCompact.image_of_continuousOn
        · exact (isCompact_closedBall _ _).inter_right (ht.preimage (T e).continuous)
        · exact (RelCWComplex.continuousOn m e).mono inter_subset_left
      · ext x
        constructor
        · rintro ⟨hx, y, hy, rfl⟩
          refine ⟨⟨y, ⟨hy, ?_⟩, rfl⟩, mem_image_of_mem _ hy⟩
          rw [mem_preimage, hin e y hy] at hx
          exact hx
        · rintro ⟨⟨y, ⟨hy, hyt⟩, rfl⟩, hx⟩
          refine ⟨?_, hx⟩
          rw [mem_preimage, hin e y hy]
          exact hyt

lemma extend (A : Set X) (hAc : IsClosed A) (f : X → ℝ) (hA : ContinuousOn f A) :
    ∃ h : X → ℝ, Continuous h ∧ EqOn h f A := by
  classical
  let P : ℕ → (X → ℝ) → Prop := fun n g => EqOn g f A ∧
    ∀ m < n, ∀ e : cell (univ : Set X) m, ContinuousOn g (closedCell m e)
  have step : ∀ (n : ℕ) (g : X → ℝ), ∃ g' : X → ℝ, P n g → P (n + 1) g' ∧
      (∀ x, (∀ e : cell (univ : Set X) n, x ∉ openCell n e) → g' x = g x) := by
    intro n g
    by_cases h : P n g
    · obtain ⟨g', h1, h2, h3⟩ := ext_step A hAc n g (hA.congr h.1) h.2
      exact ⟨g', fun _ => ⟨⟨fun x hx => (h1 hx).trans (h.1 hx), h2⟩, h3⟩⟩
    · exact ⟨g, fun h' => absurd h' h⟩
  choose st hst using step
  let gs : ℕ → X → ℝ := fun n => Nat.rec f (fun n g => st n g) n
  have hP : ∀ n, P n (gs n) := by
    intro n
    induction n with
    | zero => exact ⟨fun x _ => rfl, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
    | succ n ih => exact (hst n (gs n) ih).1
  have hS : ∀ n x, (∀ e : cell (univ : Set X) n, x ∉ openCell n e) → gs (n + 1) x = gs n x :=
    fun n => (hst n (gs n) (hP n)).2
  choose d hd using exists_openCell (X := X)
  have stab : ∀ x k, (d x).1 + 1 ≤ k → gs k x = gs ((d x).1 + 1) x := by
    intro x k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [hS k x, ih]
      intro e he
      have := congrArg Sigma.fst (cell_eq (hd x) he)
      simp only at this
      omega
  let h : X → ℝ := fun x => gs ((d x).1 + 1) x
  refine ⟨h, ?_, fun x hx => (hP ((d x).1 + 1)).1 hx⟩
  have hon : ∀ m (e : cell (univ : Set X) m), ContinuousOn h (closedCell m e) := by
    intro m e
    refine ((hP (m + 1)).2 m (Nat.lt_succ_self m) e).congr fun x hx => ?_
    refine (stab x (m + 1) ?_).symm
    rcases closedCell_sub hx with h | ⟨k, hk, j, h⟩
    · have := congrArg Sigma.fst (cell_eq h (hd x)); simp only at this; omega
    · have := congrArg Sigma.fst (cell_eq h (hd x)); simp only at this; omega
  rw [continuous_iff_isClosed]
  intro t ht
  rw [CWComplex.closed univ _ (subset_univ _)]
  intro n j
  rw [inter_comm]
  exact (hon n j).preimage_isClosed_of_isClosed isClosed_closedCell ht

lemma completelyRegular : CompletelyRegularSpace X := by
  classical
  constructor
  intro x K hK hx
  let f : X → ℝ := fun y => if y = x then 0 else 1
  have hc : ContinuousOn f (K ∪ {x}) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ hK isClosed_singleton
    · refine (continuousOn_const (c := (1 : ℝ))).congr fun y hy => ?_
      simp only [f]
      rw [if_neg]
      rintro rfl
      exact hx hy
    · exact continuousOn_singleton _ _
  obtain ⟨h, h1, h2⟩ := extend _ (hK.union isClosed_singleton) f hc
  refine ⟨fun y => projIcc 0 1 zero_le_one (h y), continuous_projIcc.comp h1, ?_, ?_⟩
  · simp only
    rw [h2 (.inr rfl)]
    simp [f]
  · intro y hy
    simp only
    rw [h2 (.inl hy)]
    have : y ≠ x := by rintro rfl; exact hx hy
    simp [f, this]

lemma embeds : IsEmbedding (fun (x : X) (f : C(X, ℝ)) => f x) := by
  have := completelyRegular (X := X)
  constructor
  · rw [isInducing_iff_nhds]
    intro x
    apply le_antisymm
    · apply Filter.Tendsto.le_comap
      exact (continuous_pi fun f => f.continuous).tendsto x
    · intro U hU
      obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
      obtain ⟨f, hf, hf0, hf1⟩ := CompletelyRegularSpace.completely_regular x Vᶜ
        hV.isClosed_compl (by simpa using hxV)
      let F : C(X, ℝ) := ⟨fun y => (f y : ℝ), continuous_subtype_val.comp hf⟩
      refine ⟨{p | p F < 1}, ?_, ?_⟩
      · apply (isOpen_lt (continuous_apply F) continuous_const).mem_nhds
        simp [F, hf0]
      · intro y hy
        apply hVU
        by_contra hyV
        have := hf1 hyV
        simp [F, this] at hy
  · intro x y hxy
    by_contra hne
    obtain ⟨f, hf, hf0, hf1⟩ := CompletelyRegularSpace.completely_regular x {y}
        isClosed_singleton (by simpa using hne)
    have := congrFun hxy ⟨fun y => (f y : ℝ), continuous_subtype_val.comp hf⟩
    have h1 := hf1 (mem_singleton y)
    simp [hf0, h1] at this

lemma closed_of_sub (S : Set X)
    (h : ∀ c : Σ n, cell (univ : Set X) n, (S ∩ openCell c.1 c.2).Subsingleton) : IsClosed S := by
  rw [CWComplex.closed univ _ (subset_univ _)]
  intro n j
  apply Set.Finite.isClosed
  obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell n j
  rw [← cellFrontier_union_openCell_eq_closedCell, inter_union_distrib_left]
  refine Set.Finite.union ?_ (h ⟨n, j⟩).finite
  have hfin : (⋃ m ∈ Finset.range n, ⋃ i ∈ I m, S ∩ openCell m i).Finite :=
    (Finset.range n).finite_toSet.biUnion fun m _ =>
      (I m).finite_toSet.biUnion fun i _ => (h ⟨m, i⟩).finite
  refine hfin.subset ?_
  rintro x ⟨hxS, hx⟩
  have := hI hx
  simp only [mem_iUnion, exists_prop, Finset.mem_range] at this ⊢
  obtain ⟨m, hm, i, hi, hx⟩ := this
  exact ⟨m, hm, i, hi, hxS, hx⟩

lemma countable_cells [SecondCountableTopology X] : Countable (Σ n, cell (univ : Set X) n) := by
  let p : (Σ n, cell (univ : Set X) n) → X := fun c => map c.1 c.2 0
  have hp : ∀ c, p c ∈ openCell c.1 c.2 := fun c => map_zero_mem_openCell c.1 c.2
  have hinj : Function.Injective p := by
    intro c c' h
    have h' := hp c'
    rw [← h] at h'
    exact cell_eq (hp c) h'
  have hcl : ∀ S ⊆ range p, IsClosed S := by
    intro S hS
    apply closed_of_sub
    rintro c x ⟨hx, hxc⟩ y ⟨hy, hyc⟩
    obtain ⟨a, rfl⟩ := hS hx
    obtain ⟨b, rfl⟩ := hS hy
    have h1 := cell_eq (hp a) hxc
    have h2 := cell_eq (hp b) hyc
    exact congrArg p (h1.trans h2.symm)
  have hdisc : DiscreteTopology (range p) := by
    rw [discreteTopology_iff_forall_isClosed]
    intro S
    rw [isClosed_induced_iff]
    exact ⟨Subtype.val '' S, hcl _ (by simp), preimage_image_eq _ Subtype.val_injective⟩
  have : Countable (range p) := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  exact (Equiv.ofInjective p hinj).countable_iff.2 this

lemma locFin [FirstCountableTopology X] :
    LocallyFinite (fun c : Σ n, cell (univ : Set X) n => closedCell c.1 c.2) := by
  classical
  intro x
  by_contra hcon
  push Not at hcon
  obtain ⟨U, hU⟩ := (𝓝 x).exists_antitone_basis
  obtain ⟨c₀, hc₀⟩ := exists_openCell x
  have hinf : ∀ k, {c : Σ n, cell (univ : Set X) n | (openCell c.1 c.2 ∩ U k).Nonempty}.Infinite := by
    intro k
    have h1 := hcon (interior (U k)) (interior_mem_nhds.2 (hU.1.mem_of_mem trivial))
    refine Set.Infinite.mono ?_ h1
    rintro c ⟨y, hy, hyU⟩
    rw [← closure_openCell_eq_closedCell] at hy
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hy _ isOpen_interior hyU
    exact ⟨z, hz2, interior_subset hz1⟩
  obtain ⟨f, hf, hr⟩ := exists_seq_of_forall_finset_exists
    (α := ℕ × (Σ n, cell (univ : Set X) n))
    (fun a => a.2 ≠ c₀ ∧ (openCell a.2.1 a.2.2 ∩ U a.1).Nonempty)
    (fun a b => a.1 < b.1 ∧ a.2 ≠ b.2) (by
      intro s _
      obtain ⟨c, hc, hcs⟩ := (hinf (s.sup Prod.fst + 1)).exists_notMem_finset (insert c₀ (s.image Prod.snd))
      simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and] at hcs
      refine ⟨(s.sup Prod.fst + 1, c), ⟨hcs.1, hc⟩, fun a ha => ⟨?_, hcs.2 a ha⟩⟩
      exact Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) ha))
  choose hf1 y hy using hf
  have hmono : StrictMono (fun n => (f n).1) := fun a b h => (hr a b h).1
  have hlim : Filter.Tendsto y Filter.atTop (𝓝 x) := by
    rw [hU.1.tendsto_right_iff]
    intro k _
    filter_upwards [Filter.eventually_ge_atTop k] with n hn
    exact hU.2 (hn.trans (hmono.id_le n)) (hy n).2
  have hcl : IsClosed (range y) := by
    apply closed_of_sub
    rintro c _ ⟨⟨a, rfl⟩, ha⟩ _ ⟨⟨b, rfl⟩, hb⟩
    have h1 := (cell_eq (hy a).1 ha).trans (cell_eq (hy b).1 hb).symm
    rcases lt_trichotomy a b with h | h | h
    · exact absurd h1 (hr a b h).2
    · rw [h]
    · exact absurd h1.symm (hr b a h).2
  obtain ⟨n, hn⟩ := hcl.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n => mem_range_self n)
  refine hf1 n (cell_eq (hy n).1 ?_)
  rw [hn]
  exact hc₀
end

/-- Arm coordinates: the point at distance `t` on arm `i` of the star. -/
noncomputable def arm (p : ℕ × unitInterval) : ℕ → ℝ := fun j => if p.1 = j then (p.2 : ℝ) else 0

/-- The star with countably many arms, with the quotient topology. -/
abbrev Star : Type := Quotient (Setoid.ker arm)

noncomputable def pt (p : ℕ × unitInterval) : Star := Quotient.mk _ p

noncomputable def co (j : ℕ) : Star → ℝ := Quotient.lift (fun p => arm p j) (fun _ _ h => congrFun h j)

lemma co_pt (j : ℕ) (p : ℕ × unitInterval) : co j (pt p) = if p.1 = j then (p.2 : ℝ) else 0 := rfl

lemma pt_cont : Continuous pt := continuous_quotient_mk'

lemma co_cont (j : ℕ) : Continuous (co j) := by
  apply Continuous.quotient_lift
  rw [continuous_prod_of_discrete_left]
  intro i
  unfold arm
  by_cases h : i = j
  · simp only [h, if_true]; exact continuous_subtype_val
  · simp only [h, if_false]; exact continuous_const

lemma star_ext {x y : Star} (h : ∀ j, co j x = co j y) : x = y := by
  induction x using Quotient.inductionOn with | _ p
  induction y using Quotient.inductionOn with | _ q
  exact Quotient.sound (funext h)

lemma pt_surj (x : Star) : ∃ i t, pt (i, t) = x := by
  induction x using Quotient.inductionOn with | _ p
  exact ⟨p.1, p.2, rfl⟩

instance : T2Space Star :=
  T2Space.of_injective_continuous (f := fun x j => co j x)
    (fun _ _ h => star_ext (congrFun h)) (continuous_pi co_cont)

lemma pt_zero (i j : ℕ) : pt (i, 0) = pt (j, 0) := by
  apply star_ext
  intro k
  simp [co_pt]

/-- Cells of the star: the centre and the tips, the open arms, nothing in higher dimension. -/
def SC : ℕ → Type
  | 0 => Option ℕ
  | 1 => ℕ
  | _ + 2 => Empty

noncomputable def vert : Option ℕ → Star
  | none => pt (0, 0)
  | some i => pt (i, 1)

noncomputable def par (y : Fin 1 → ℝ) : unitInterval := projIcc 0 1 zero_le_one ((y 0 + 1) / 2)

lemma par_cont : Continuous par := by
  unfold par
  exact continuous_projIcc.comp (by fun_prop)

lemma par_val {y : Fin 1 → ℝ} (h : y ∈ closedBall (0 : Fin 1 → ℝ) 1) :
    (par y : ℝ) = (y 0 + 1) / 2 := by
  have : |y 0| ≤ 1 := by simpa [pi_norm_le_iff_of_nonneg] using h
  have := abs_le.1 this
  unfold par
  rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]

lemma ball_abs {y : Fin 1 → ℝ} (h : y ∈ ball (0 : Fin 1 → ℝ) 1) : -1 < y 0 ∧ y 0 < 1 := by
  have : |y 0| < 1 := by simpa [pi_norm_lt_iff] using h
  exact abs_lt.1 this

noncomputable def edge (i : ℕ) : PartialEquiv (Fin 1 → ℝ) Star where
  toFun y := pt (i, par y)
  invFun s := fun _ => 2 * co i s - 1
  source := ball 0 1
  target := (fun y => pt (i, par y)) '' ball 0 1
  map_source' y hy := mem_image_of_mem _ hy
  map_target' := by
    rintro _ ⟨y, hy, rfl⟩
    convert hy using 1
    ext k
    rw [Subsingleton.elim k 0]
    simp only [co_pt, if_true, par_val (ball_subset_closedBall hy)]
    ring
  left_inv' := by
    intro y hy
    ext k
    rw [Subsingleton.elim k 0]
    simp only [co_pt, if_true, par_val (ball_subset_closedBall hy)]
    ring
  right_inv' := by
    rintro _ ⟨y, hy, rfl⟩
    have : (fun _ => 2 * co i (pt (i, par y)) - 1) = y := by
      ext k
      rw [Subsingleton.elim k 0]
      simp only [co_pt, if_true, par_val (ball_subset_closedBall hy)]
      ring
    simp only [this]

noncomputable def SM : (n : ℕ) → SC n → PartialEquiv (Fin n → ℝ) Star
  | 0, i => PartialEquiv.single ![] (vert i)
  | 1, i => edge i
  | _ + 2, i => i.elim

lemma vert_inj : Function.Injective vert := by
  intro a b h
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · have := congrArg (co b) h; simp [vert, co_pt] at this
  · have := congrArg (co a) h; simp [vert, co_pt] at this
  · have := congrArg (co a) h
    simp only [vert, co_pt, if_true] at this
    split_ifs at this with h'
    · rw [h']
    · simp at this

lemma vert_co (v : Option ℕ) (j : ℕ) : co j (vert v) = 0 ∨ co j (vert v) = 1 := by
  rcases v with _ | v
  · left; simp [vert, co_pt]
  · simp only [vert, co_pt]; split_ifs <;> simp

lemma im0 (i : Option ℕ) (s : Set (Fin 0 → ℝ)) (hs : s.Nonempty) :
    SM 0 i '' s = {vert i} := by
  ext x
  constructor
  · rintro ⟨y, _, rfl⟩; rfl
  · rintro rfl; obtain ⟨y, hy⟩ := hs; exact ⟨y, hy, rfl⟩

lemma im1 (i : ℕ) : SM 1 i '' closedBall 0 1 = range (fun t => pt (i, t)) := by
  ext x
  constructor
  · rintro ⟨y, _, rfl⟩; exact ⟨par y, rfl⟩
  · rintro ⟨t, rfl⟩
    have hy : (fun _ => 2 * (t : ℝ) - 1 : Fin 1 → ℝ) ∈ closedBall (0 : Fin 1 → ℝ) 1 := by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro _
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [t.2.1, t.2.2]
    refine ⟨_, hy, ?_⟩
    change pt (i, par _) = pt (i, t)
    congr 2
    apply Subtype.ext
    rw [par_val hy]
    ring

lemma open_co {i j : ℕ} {x : Star} (h : x ∈ SM 1 i '' ball 0 1) :
    (i = j → 0 < co j x ∧ co j x < 1) ∧ (i ≠ j → co j x = 0) := by
  obtain ⟨y, hy, rfl⟩ := h
  change (i = j → 0 < co j (pt (i, par y)) ∧ co j (pt (i, par y)) < 1) ∧ (i ≠ j → co j (pt (i, par y)) = 0)
  have := ball_abs hy
  constructor
  · intro h
    simp only [co_pt, h, if_true, par_val (ball_subset_closedBall hy)]
    constructor <;> linarith
  · intro h; simp [co_pt, h]

noncomputable instance starCW : CWComplex (univ : Set Star) where
  cell := SC
  map := SM
  source_eq n i := match n, i with
    | 0, i => by simp [SM, ball, Matrix.empty_eq, eq_univ_iff_forall]
    | 1, i => rfl
    | _ + 2, i => i.elim
  continuousOn n i := match n, i with
    | 0, i => continuousOn_const
    | 1, i => (pt_cont.comp (continuous_const.prodMk par_cont)).continuousOn
    | _ + 2, i => i.elim
  continuousOn_symm n i := match n, i with
    | 0, i => continuousOn_const
    | 1, i => by
        apply Continuous.continuousOn
        change Continuous (fun s => fun _ => 2 * co i s - 1)
        have := co_cont i
        fun_prop
    | _ + 2, i => i.elim
  pairwiseDisjoint' := by
    have h01 : ∀ (i : SC 0) (j : SC 1), Disjoint (SM 0 i '' ball 0 1) (SM 1 j '' ball 0 1) := by
      intro i j
      rw [im0 i _ ⟨0, by simp⟩, disjoint_singleton_left]
      intro h
      have h1 := (open_co (j := j) h).1 rfl
      rcases vert_co i j with h2 | h2 <;> rw [h2] at h1 <;> simp at h1
    rintro ⟨_ | _ | n, i⟩ _ ⟨_ | _ | m, j⟩ _ ne
    · change Disjoint (SM 0 i '' ball 0 1) (SM 0 j '' ball 0 1)
      rw [im0 i _ ⟨0, by simp⟩, im0 j _ ⟨0, by simp⟩, disjoint_singleton]
      intro h
      exact ne (by rw [vert_inj h])
    · exact h01 i j
    · exact j.elim
    · exact (h01 j i).symm
    · change Disjoint (SM 1 i '' ball 0 1) (SM 1 j '' ball 0 1)
      rw [Set.disjoint_left]
      intro x hx hx'
      have h1 := (open_co (j := j) hx').1 rfl
      have h2 := (open_co (j := j) hx).2 (by rintro rfl; exact ne rfl)
      rw [h2] at h1
      simp at h1
    · exact j.elim
    · exact i.elim
    · exact i.elim
    · exact i.elim
  mapsTo' n i := match n, i with
    | 0, i => ⟨fun _ => ∅, by simp [Matrix.zero_empty, sphere_eq_empty_of_subsingleton]⟩
    | 1, i => by
        refine ⟨fun m => match m with
          | 0 => ({none, some i} : Finset (Option ℕ))
          | _ + 1 => ∅, ?_⟩
        intro y hy
        have hy' : |y 0| = 1 := by
          have h1 : ‖y‖ = 1 := by simpa using hy
          rw [← h1, ← Real.norm_eq_abs, Pi.norm_def]
          simp
        have hv := par_val (sphere_subset_closedBall hy)
        simp only [mem_iUnion, exists_prop]
        refine ⟨0, by norm_num, ?_⟩
        rcases (abs_eq zero_le_one).1 hy' with h | h
        · refine ⟨some i, (Finset.mem_insert_of_mem (Finset.mem_singleton_self (@some ℕ i)) : @some ℕ i ∈ ({none, @some ℕ i} : Finset (Option ℕ))), ?_⟩
          rw [im0 _ _ ⟨0, by simp⟩]
          change pt (i, par y) = pt (i, 1)
          congr 2
          apply Subtype.ext
          rw [hv, h]; norm_num
        · refine ⟨none, (Finset.mem_insert_self none _ : none ∈ ({none, @some ℕ i} : Finset (Option ℕ))), ?_⟩
          rw [im0 _ _ ⟨0, by simp⟩]
          change pt (i, par y) = pt (0, 0)
          rw [← pt_zero i 0]
          congr 2
          apply Subtype.ext
          rw [hv, h]; norm_num
    | _ + 2, i => i.elim
  closed' A _ h := by
    apply isClosed_coinduced.2
    change IsClosed (pt ⁻¹' A)
    have h1 := fun i => h 1 i
    have h2 : ∀ i : ℕ, IsClosed ((fun t : unitInterval => pt (i, t)) ⁻¹' A) := by
      intro i
      have h3 := (h1 i).preimage (pt_cont.comp (continuous_const.prodMk continuous_id) :
        Continuous (fun t : unitInterval => pt (i, t)))
      rw [im1] at h3
      convert h3 using 1
      ext t
      exact ⟨fun ht => ⟨ht, t, rfl⟩, fun ht => ht.1⟩
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    rintro ⟨i, t⟩ hp
    refine ⟨{i} ×ˢ ((fun t : unitInterval => pt (i, t)) ⁻¹' A)ᶜ, ?_,
      (isOpen_discrete _).prod (h2 i).isOpen_compl, ⟨rfl, hp⟩⟩
    rintro ⟨j, s⟩ ⟨hj, hs⟩
    obtain rfl : j = i := hj
    exact hs
  union' := by
    rw [eq_univ_iff_forall]
    intro x
    obtain ⟨i, t, rfl⟩ := pt_surj x
    simp only [mem_iUnion]
    refine ⟨1, i, ?_⟩
    rw [im1]
    exact ⟨t, rfl⟩

instance : ConnectedSpace Star := by
  have h : IsPreconnected (⋃ i : ℕ, range (fun t => pt (i, t))) := by
    refine isPreconnected_iUnion ⟨pt (0, 0), ?_⟩ ?_
    · rw [mem_iInter]
      intro i
      exact ⟨0, pt_zero i 0⟩
    · intro i
      exact isPreconnected_range (pt_cont.comp (continuous_const.prodMk continuous_id))
  have hu : (⋃ i : ℕ, range (fun t => pt (i, t))) = univ := by
    rw [eq_univ_iff_forall]
    intro x
    obtain ⟨i, t, rfl⟩ := pt_surj x
    exact mem_iUnion.2 ⟨i, t, rfl⟩
  rw [hu] at h
  exact { isPreconnected_univ := h, toNonempty := ⟨pt (0, 0)⟩ }

lemma star_not_locFin :
    ¬ LocallyFinite (fun c : Σ n, cell (univ : Set Star) n => closedCell c.1 c.2) := by
  intro h
  have h1 := h.point_finite (pt (0, 0))
  have h2 : (range (fun i : ℕ => (⟨1, i⟩ : Σ n, cell (univ : Set Star) n))) ⊆
      {c | pt (0, 0) ∈ closedCell c.1 c.2} := by
    rintro _ ⟨i, rfl⟩
    change pt (0, 0) ∈ SM 1 i '' closedBall 0 1
    rw [im1]
    exact ⟨0, pt_zero i 0⟩
  refine (Set.infinite_range_of_injective ?_) (h1.subset h2)
  intro i j hij
  exact eq_of_heq (Sigma.mk.inj hij).2

lemma star_countable : Countable (Σ n, cell (univ : Set Star) n) := by
  have : ∀ n, Countable (cell (univ : Set Star) n) := by
    intro n
    change Countable (SC n)
    match n with
    | 0 => exact inferInstanceAs (Countable (Option ℕ))
    | 1 => exact inferInstanceAs (Countable ℕ)
    | _ + 2 => exact inferInstanceAs (Countable Empty)
  infer_instance

lemma star_dim (n : ℕ) (hn : 2 ≤ n) : IsEmpty (cell (univ : Set Star) n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact inferInstanceAs (IsEmpty Empty)

open OMA.S_mo_391509_c2

lemma tvs {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] :
    EmbedsInTVS X :=
  ⟨C(X, ℝ) → ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, _, embeds⟩

lemma euc {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
    (h : EmbedsInEuclidean X) : Countable (Cells X) ∧
      LocallyFinite (fun c : Cells X => RelCWComplex.closedCell c.1 c.2) := by
  obtain ⟨n, f, hf⟩ := h
  have := hf.secondCountableTopology
  exact ⟨countable_cells, locFin⟩

end OMA.P_mo_391509_c2

theorem OMA.solution : type_of% @OMA.S_mo_391509_c2.main := by
  refine ⟨fun X _ _ _ => OMA.P_mo_391509_c2.tvs, fun X _ _ _ => OMA.P_mo_391509_c2.euc, ?_⟩
  exact ⟨OMA.P_mo_391509_c2.Star, inferInstance, inferInstance, OMA.P_mo_391509_c2.starCW,
    inferInstance, OMA.P_mo_391509_c2.star_countable, OMA.P_mo_391509_c2.star_dim,
    OMA.P_mo_391509_c2.tvs,
    fun h => OMA.P_mo_391509_c2.star_not_locFin (OMA.P_mo_391509_c2.euc h).2⟩
