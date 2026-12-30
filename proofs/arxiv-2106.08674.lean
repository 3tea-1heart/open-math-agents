import OMAStatements.S_arxiv_2106_08674
open OMA.S_arxiv_2106_08674

section
namespace OMA.R_arxiv_2106_08674_R1
open OMA.S_arxiv_2106_08674 SimpleGraph MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/reductions/arxiv-2106.08674.R1.lean#L8-L13 (via LTS Wiki)
/-- The lower half of the complete-fibre theorem of Falgas-Ravry and
Pfenninger, specialized to fibre orders 2^n. -/
def H1 : Prop :=
  let line := SimpleGraph.fromRel (fun i j : ℤ => j = i + 1)
  ∀ a : ℝ, a < 4 - 2 * Real.sqrt 3 → ∀ᶠ n : ℕ in atTop,
    a < criticalProbability ((line □ line) □ (⊤ : SimpleGraph (Fin n → Bool)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/reductions/arxiv-2106.08674.R1.lean#L14-L22 (via LTS Wiki)
/-- A single high-density one-independent percolation bound on the square lattice. -/
def H2 : Prop :=
  let line := SimpleGraph.fromRel (fun i j : ℤ => j = i + 1)
  let L := line □ line
  ∃ q : ℝ, q < 1 ∧ ∀ μ : Measure (Configuration L), IsProbabilityMeasure μ →
    oneIndependent L μ → (∀ e : L.edgeSet, q ≤ (μ {ω | ω e = true}).toReal) →
    ∀ᵐ ω ∂μ, ∃ v, {w | (openGraph L ω).Reachable v w}.Infinite

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/reductions/arxiv-2106.08674.R1.lean#L23-L35 (via LTS Wiki)
/-- Finite two-fibre test. On Q_(n+1), one component should cover a strict
majority of both halves with probability tending uniformly to one. -/
def H3 : Prop :=
  ∀ p : ℝ, 4 - 2 * Real.sqrt 3 < p → p < 1 → ∀ q : ℝ, q < 1 →
    ∀ᶠ n : ℕ in atTop,
      let Q := SimpleGraph.fromRel (fun x y : Fin n → Bool => hammingDist x y = 1)
      let D := (⊤ : SimpleGraph Bool) □ Q
      ∀ μ : Measure (Configuration D), IsProbabilityMeasure μ →
        oneIndependent D μ → (∀ e : D.edgeSet, p ≤ (μ {ω | ω e = true}).toReal) →
        q ≤ (μ {ω | ∃ v, ∀ b : Bool, Nat.card (Fin n → Bool) <
          2 * {w | (openGraph D ω).Reachable v (b,w)}.ncard}).toReal

section
variable {U V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/reductions/arxiv-2106.08674.R1.lean#L36-L42 (via LTS Wiki)
theorem prob_map {μ : Measure (Configuration G)} [IsProbabilityMeasure μ]
    {F : Configuration G → Configuration H} (mf : Measurable F) :
    IsProbabilityMeasure (μ.map F) := by
  constructor
  rw [Measure.map_apply mf MeasurableSet.univ,preimage_univ,measure_univ]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/reductions/arxiv-2106.08674.R1.lean#L43-L72 (via LTS Wiki)
/-- Local observables using disjoint vertex supports preserve one-independence. -/
theorem local_map {μ : Measure (Configuration G)} (ind : oneIndependent G μ)
    {I : Type} (j : H.edgeSet → I → G.edgeSet)
    (sep : ∀ a b : H.edgeSet, (∀ w : W, w ∈ (a : Sym2 W) → w ∉ (b : Sym2 W)) →
      ∀ i l : I, ∀ v : V, v ∈ (j a i : Sym2 V) → v ∉ (j b l : Sym2 V))
    (P : (I → Bool) → Bool) (mp : Measurable P) :
    oneIndependent H (μ.map (fun ω a => P (fun i => ω (j a i)))) := by
  let F : Configuration G → Configuration H := fun ω a => P (fun i => ω (j a i))
  have mf : Measurable F := measurable_pi_lambda _ fun a =>
    mp.comp (measurable_pi_lambda _ fun i => measurable_pi_apply (j a i))
  let D := fun A : Set H.edgeSet => {e : G.edgeSet | ∃ a : A, ∃ i, j a.val i = e}
  let R := fun A : Set H.edgeSet => fun (ω : Configuration H) (a : A) => ω a.val
  have mr (A : Set H.edgeSet) : Measurable (R A) :=
    measurable_pi_lambda _ fun a => measurable_pi_apply a.val
  let T := fun A : Set H.edgeSet => fun (z : D A → Bool) (a : A) =>
    P (fun i => z ⟨j a.val i,a,i,rfl⟩)
  have mt (A : Set H.edgeSet) : Measurable (T A) :=
    measurable_pi_lambda _ fun a => mp.comp
      (measurable_pi_lambda _ fun i => measurable_pi_apply (⟨j a.val i,a,i,rfl⟩ : D A))
  intro A B disj
  have h := ind (D A) (D B) (by
    rintro _ ⟨a,i,rfl⟩ _ ⟨b,l,rfl⟩
    exact sep a b (disj a a.property b b.property) i l)
  have hi := h.comp (mt A) (mt B)
  change IndepFun (R A) (R B) (μ.map F)
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro C E mc me
  rw [Measure.map_apply mf (((mr A) mc).inter ((mr B) me)),
    Measure.map_apply mf ((mr A) mc),Measure.map_apply mf ((mr B) me)]
  exact hi.measure_inter_preimage_eq_mul C E mc me

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/reductions/arxiv-2106.08674.R1.lean#L73-L81 (via LTS Wiki)
theorem restrict_ind {μ : Measure (Configuration G)} (ind : oneIndependent G μ)
    (f : H →g G) (inj : Function.Injective f) :
    oneIndependent H (μ.map (fun ω a => ω (f.mapEdgeSet a))) := by
  apply local_map (I := Unit) ind (fun a _ => f.mapEdgeSet a) _ (fun z => z ()) (measurable_pi_apply ())
  intro a b disj _ _ v h1 h2
  obtain ⟨x,hx,ex⟩ := Sym2.mem_map.mp h1
  obtain ⟨y,hy,ey⟩ := Sym2.mem_map.mp h2
  exact disj x hx ((inj (ex.trans ey.symm)).symm ▸ hy)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/reductions/arxiv-2106.08674.R1.lean#L82-L85 (via LTS Wiki)
theorem coords (f : H →g G) :
    Measurable (fun (ω : Configuration G) (a : H.edgeSet) => ω (f.mapEdgeSet a)) :=
  measurable_pi_lambda _ fun a => measurable_pi_apply (f.mapEdgeSet a)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/reductions/arxiv-2106.08674.R1.lean#L86-L95 (via LTS Wiki)
theorem marginals {μ : Measure (Configuration G)} {p : ℝ}
    (m : ∀ e : G.edgeSet, p ≤ (μ {ω | ω e = true}).toReal) (f : H →g G) :
    ∀ e : H.edgeSet,
      p ≤ ((μ.map (fun ω a => ω (f.mapEdgeSet a))) {ω | ω e = true}).toReal := by
  intro e
  have h : MeasurableSet {ω : Configuration H | ω e = true} :=
    (show Measurable (fun ω : Configuration H => ω e) from measurable_pi_apply e) (measurableSet_singleton true)
  rw [Measure.map_apply (coords f) h]
  exact m _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/reductions/arxiv-2106.08674.R1.lean#L96-L107 (via LTS Wiki)
theorem pullReach (f : H →g G) (ω : Configuration G) {x y : W}
    (h : (openGraph H (fun a => ω (f.mapEdgeSet a))).Reachable x y) :
    (openGraph G ω).Reachable (f x) (f y) := by
  let g : openGraph H (fun a => ω (f.mapEdgeSet a)) →g openGraph G ω :=
    ⟨f,by
      intro i j hij
      obtain ⟨⟨a,ha,eq⟩,_⟩ := (fromEdgeSet_adj _).mp hij
      have z : H.Adj i j := (H.mem_edgeSet).mp (eq ▸ a.property)
      exact (fromEdgeSet_adj _).mpr ⟨⟨f.mapEdgeSet a,ha,congrArg (Sym2.map f) eq⟩,
        (f.map_adj z).ne⟩⟩
  exact h.map g

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/reductions/arxiv-2106.08674.R1.lean#L108-L124 (via LTS Wiki)
theorem monotone_host (f : H →g G) (inj : Function.Injective f)
    {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1)
    (per : ∀ μ : Measure (Configuration H), IsProbabilityMeasure μ →
      oneIndependent H μ → (∀ e : H.edgeSet, p ≤ (μ {ω | ω e = true}).toReal) →
      ∀ᵐ ω ∂μ, ∃ v, {w | (openGraph H ω).Reachable v w}.Infinite) :
    criticalProbability G ≤ p := by
  apply csInf_le
  · exact ⟨0,fun _ h => h.1.1⟩
  refine ⟨hp,?_⟩
  intro μ hμ ind m
  have hh := per _ (prob_map (μ := μ) (coords f)) (restrict_ind ind f inj) (marginals m f)
  filter_upwards [ae_of_ae_map (coords f).aemeasurable hh] with ω h
  obtain ⟨x,hx⟩ := h
  refine ⟨f x,(hx.image inj.injOn).mono ?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact pullReach f ω hy

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/reductions/arxiv-2106.08674.R1.lean#L125-L137 (via LTS Wiki)
theorem endpoints (e : H.edgeSet) :
    ∃ a : Bool → W, Function.Injective a ∧
      (∀ w : W, w ∈ (e : Sym2 W) ↔ ∃ b, a b = w) ∧ H.Adj (a false) (a true) := by
  rcases e with ⟨e,he⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
    have h := H.mem_edgeSet.mp he
    refine ⟨fun b => if b then y else x,?_,?_,h⟩
    · intro i j a
      cases i <;> cases j <;> simp [h.ne,h.ne.symm] at *
    · intro w
      simp [Sym2.mem_iff,eq_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/reductions/arxiv-2106.08674.R1.lean#L138-L157 (via LTS Wiki)
theorem lift_edge (e : H.edgeSet) (K : SimpleGraph U) :
    ∃ f : ((⊤ : SimpleGraph Bool) □ K) →g (H □ K), Function.Injective f ∧
      (∀ z, (f z).1 ∈ (e : Sym2 W)) ∧
      ∀ w ∈ (e : Sym2 W), ∃ b : Bool, ∀ u, f (b,u) = (w,u) := by
  obtain ⟨a,inj,mem,h⟩ := endpoints e
  let f : ((⊤ : SimpleGraph Bool) □ K) →g (H □ K) :=
    ⟨fun z => (a z.1,z.2),by
      rintro ⟨i,u⟩ ⟨j,v⟩ (⟨hij,hu⟩|⟨hu,hij⟩)
      · refine Or.inl ⟨?_,hu⟩
        change H.Adj (a i) (a j)
        have ne : i ≠ j := hij
        cases i <;> cases j <;> first | exact h | exact h.symm | exact (ne rfl).elim
      · exact Or.inr ⟨hu,congrArg a hij⟩⟩
  refine ⟨f,?_,fun z => (mem _).mpr ⟨z.1,rfl⟩,?_⟩
  · intro x y he
    exact Prod.ext (inj (congrArg Prod.fst he)) (congrArg (@Prod.snd W U) he)
  · intro w hw
    obtain ⟨b,rfl⟩ := (mem w).mp hw
    exact ⟨b,fun _ => rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/reductions/arxiv-2106.08674.R1.lean#L158-L202 (via LTS Wiki)
theorem majority_lift [Finite U] (A : SimpleGraph W) (B : SimpleGraph (W × U))
    (good : ∀ x y, A.Adj x y → ∃ z,
      Nat.card U < 2 * {u | B.Reachable z (x,u)}.ncard ∧
      Nat.card U < 2 * {u | B.Reachable z (y,u)}.ncard)
    (inf : ∃ v, {w | A.Reachable v w}.Infinite) :
    ∃ z, {w | B.Reachable z w}.Infinite := by
  obtain ⟨v,hv⟩ := inf
  obtain ⟨w,hw,ne⟩ : ∃ w, A.Reachable v w ∧ v ≠ w := by
    by_contra! h
    exact hv ((finite_singleton v).subset (fun x hx => (h x hx).symm))
  obtain ⟨t,ht⟩ := hw.nonempty_neighborSet_left ne
  obtain ⟨z,hz,_⟩ := good v t ht
  let R := fun z : W × U => fun x : W => {u | B.Reachable z (x,u)}
  let P := fun x => Nat.card U < 2 * (R z x).ncard
  have step (x y : W) (h : A.Adj x y) (px : P x) : P y := by
    obtain ⟨z',hx,hy⟩ := good x y h
    have meet : ¬ Disjoint (R z x) (R z' x) := by
      intro dis
      have c := Set.ncard_le_card (R z x ∪ R z' x)
      rw [Set.ncard_union_eq dis] at c
      change Nat.card U < 2 * (R z' x).ncard at hx
      unfold P at px
      omega
    obtain ⟨u,hu,hu'⟩ := Set.not_disjoint_iff.mp meet
    have reach : B.Reachable z z' := Reachable.trans hu (Reachable.symm hu')
    have sub : R z' y ⊆ R z y := fun _ h => reach.trans h
    exact lt_of_lt_of_le hy (Nat.mul_le_mul_left _ (ncard_le_ncard sub))
  have travel (x y) (walk : A.Walk x y) : P x → P y := by
    induction walk with
    | nil => exact id
    | cons h _ ih => exact fun hx => ih (step _ _ h hx)
  refine ⟨z,?_⟩
  intro fin
  apply hv
  apply (fin.image Prod.fst).subset
  intro x hx
  have hx' : A.Reachable v x := hx
  have big : P x := hx'.elim (fun walk => travel _ _ walk hz)
  have ex : (R z x).Nonempty := by
    by_contra h
    have he := not_nonempty_iff_eq_empty.mp h
    simp [P,he] at big
  obtain ⟨u,hu⟩ := ex
  exact ⟨(x,u),hu,rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/reductions/arxiv-2106.08674.R1.lean#L203-L227 (via LTS Wiki)
theorem block_lift [Finite U] (K : SimpleGraph U)
    (F : H.edgeSet → ((⊤ : SimpleGraph Bool) □ K) →g (H □ K))
    (cover : ∀ e : H.edgeSet, ∀ w ∈ (e : Sym2 W), ∃ b : Bool, ∀ u, F e (b,u) = (w,u))
    (ω : Configuration (H □ K)) (η : Configuration H)
    (good : ∀ e : H.edgeSet, η e = true →
      ∃ v, ∀ b : Bool, Nat.card U < 2 *
        {u | (openGraph ((⊤ : SimpleGraph Bool) □ K)
          (fun i => ω ((F e).mapEdgeSet i))).Reachable v (b,u)}.ncard)
    (inf : ∃ x, {y | (openGraph H η).Reachable x y}.Infinite) :
    ∃ x, {y | (openGraph (H □ K) ω).Reachable x y}.Infinite := by
  refine majority_lift (openGraph H η) _ ?_ inf
  intro x y h
  obtain ⟨⟨e,he,eq⟩,_⟩ := (fromEdgeSet_adj _).mp h
  obtain ⟨v,hv⟩ := good e he
  have hmaj (w : W) (hw : w ∈ (e : Sym2 W)) :
      Nat.card U < 2 * {u | (openGraph (H □ K) ω).Reachable (F e v) (w,u)}.ncard := by
    obtain ⟨b,hb⟩ := cover e w hw
    refine lt_of_lt_of_le (hv b) (Nat.mul_le_mul_left _ (ncard_le_ncard ?_))
    intro u hu
    change (openGraph (H □ K) ω).Reachable (F e v) (w,u)
    rw [← hb u]
    exact pullReach (F e) ω hu
  exact ⟨F e v,hmaj x (by rw [eq];simp),hmaj y (by rw [eq];simp)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/reductions/arxiv-2106.08674.R1.lean#L228-L274 (via LTS Wiki)
set_option maxHeartbeats 800000 in
theorem transfer [Finite U] (K : SimpleGraph U) (p q : ℝ)
    (base : ∀ μ : Measure (Configuration H), IsProbabilityMeasure μ →
      oneIndependent H μ → (∀ e : H.edgeSet, q ≤ (μ {ω | ω e = true}).toReal) →
      ∀ᵐ ω ∂μ, ∃ v, {w | (openGraph H ω).Reachable v w}.Infinite)
    (test : let D := (⊤ : SimpleGraph Bool) □ K
            ∀ μ : Measure (Configuration D), IsProbabilityMeasure μ →
              oneIndependent D μ → (∀ e : D.edgeSet, p ≤ (μ {ω | ω e = true}).toReal) →
              q ≤ (μ {ω | ∃ v, ∀ b : Bool, Nat.card U <
                2 * {w | (openGraph D ω).Reachable v (b,w)}.ncard}).toReal) :
    ∀ μ : Measure (Configuration (H □ K)), IsProbabilityMeasure μ →
      oneIndependent (H □ K) μ →
      (∀ e : (H □ K).edgeSet, p ≤ (μ {ω | ω e = true}).toReal) →
      ∀ᵐ ω ∂μ, ∃ v, {w | (openGraph (H □ K) ω).Reachable v w}.Infinite := by
  intro μ inst ind m
  let D := (⊤ : SimpleGraph Bool) □ K
  choose F hinj supp cover using fun e : H.edgeSet => lift_edge e K
  let P := fun η : Configuration D => ∃ v, ∀ b : Bool,
    Nat.card U < 2 * {w | (openGraph D η).Reachable v (b,w)}.ncard
  let mark := fun η => decide (P η)
  have mm : Measurable mark := measurable_of_countable _
  let Y : Configuration (H □ K) → Configuration H :=
    fun ω e => mark (fun i => ω ((F e).mapEdgeSet i))
  have my : Measurable Y := measurable_pi_lambda _ fun e => mm.comp (coords (F e))
  have law : oneIndependent H (μ.map Y) := by
    refine local_map ind (fun e => (F e).mapEdgeSet) ?_ mark mm
    intro a b dis i l z hz hz'
    obtain ⟨x,_,ex⟩ := Sym2.mem_map.mp hz
    obtain ⟨y,_,ey⟩ := Sym2.mem_map.mp hz'
    exact dis z.1 (ex ▸ supp a x) (ey ▸ supp b y)
  have marg (e : H.edgeSet) : q ≤ ((μ.map Y) {η | η e = true}).toReal := by
    have h := test _ (prob_map (μ := μ) (coords (F e)))
      (restrict_ind ind (F e) (hinj e)) (marginals m (F e))
    have me : MeasurableSet {η : Configuration H | η e = true} :=
      (show Measurable (fun η : Configuration H => η e) from measurable_pi_apply e)
        (measurableSet_singleton true)
    have mp : MeasurableSet {η | P η} := Set.Countable.measurableSet (to_countable _)
    change q ≤ ((μ.map (fun ω i => ω ((F e).mapEdgeSet i))) {η | P η}).toReal at h
    rw [Measure.map_apply (coords (F e)) mp] at h
    rw [Measure.map_apply my me]
    simp only [preimage_ofPred_eq,Y,mark,decide_eq_true_eq]
    exact h
  have ae := base _ (prob_map (μ := μ) my) law marg
  filter_upwards [ae_of_ae_map my.aemeasurable ae] with ω h
  exact block_lift K F cover ω (Y ω) (fun _ he => of_decide_eq_true he) h
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/reductions/arxiv-2106.08674.R1.lean#L275-L320 (via LTS Wiki)
set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2106_08674.main := by
  intro lower high finiteTest
  let L := SimpleGraph.fromRel (fun i j : ℤ => j = i + 1)
  let A := L □ L
  let Q := fun n : ℕ => SimpleGraph.fromRel (fun x y : Fin n → Bool => hammingDist x y = 1)
  let c : ℝ := 4 - 2 * Real.sqrt 3
  have hc : 0 < c := by
    have h : Real.sqrt 3 < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
    unfold c
    linarith
  have hc' : c < 1 := by
    have h : (3:ℝ)/2 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    unfold c
    linarith
  obtain ⟨q,hq,base⟩ := high
  have bounds (p : ℝ) (hp : c < p) (hp' : p < 1) :
      ∀ᶠ n : ℕ in atTop,
        criticalProbability (A □ (⊤ : SimpleGraph (Fin n → Bool))) ≤
          criticalProbability (slab n) ∧ criticalProbability (slab n) ≤ p := by
    filter_upwards [finiteTest p hp hp' q hq] with n test
    have prop := transfer (H := A) (Q n) p q base test
    have mem : p ∈ Icc (0:ℝ) 1 := ⟨(hc.trans hp).le,hp'.le⟩
    have inc : slab n ≤ A □ (⊤ : SimpleGraph (Fin n → Bool)) := by
      intro x y h
      change (A □ Q n).Adj x y at h
      rcases h with h|⟨a,b⟩
      · exact Or.inl h
      · exact Or.inr ⟨a.ne,b⟩
    constructor
    · unfold criticalProbability
      apply le_csInf
      · exact ⟨p,mem,prop⟩
      · intro t ht
        exact monotone_host (Hom.ofLE inc) (fun _ _ h => h) ht.1 ht.2
    · exact csInf_le ⟨0,fun _ h => h.1.1⟩ ⟨mem,prop⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨p,hp,hp'⟩ := exists_between hc'
    filter_upwards [lower a ha,bounds p hp hp'] with n lo hi
    exact lo.trans_le hi.1
  · intro b hb
    obtain ⟨p,hp,hp'⟩ := exists_between (lt_min (show c < b from hb) hc')
    filter_upwards [bounds p hp (lt_of_lt_of_le hp' (min_le_right _ _))] with n hi
    exact lt_of_le_of_lt hi.2 (lt_of_lt_of_le hp' (min_le_left _ _))
end OMA.R_arxiv_2106_08674_R1
end

section
/- The shell construction of Falgas-Ravry and Pfenninger, arXiv:2106.08674,
section 3. Use integer component labels in place of alternating binary labels.
A special vertex inherits the label of its unique inward neighbour, if any. -/
namespace Shells
open OMA.S_arxiv_2106_08674 SimpleGraph MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H1.lean#L13-L13 (via LTS Wiki)
abbrev line := SimpleGraph.fromRel (fun i j : ℤ => j = i + 1)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H1.lean#L14-L14 (via LTS Wiki)
abbrev V (n : ℕ) := (ℤ × ℤ) × (Fin n → Bool)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H1.lean#L15-L17 (via LTS Wiki)
abbrev G (n : ℕ) : SimpleGraph (V n) := (line □ line) □ ⊤
variable {n : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H1.lean#L18-L18 (via LTS Wiki)
def r (x : V n) : ℕ := max x.1.1.natAbs x.1.2.natAbs
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H1.lean#L19-L24 (via LTS Wiki)
theorem near {x y : V n} (h : (G n).Adj x y) : r x ≤ r y + 1 := by
  simp only [G,boxProd_adj,line,fromRel_adj] at h
  unfold r
  rcases h with ⟨(⟨⟨_,a|a⟩,b⟩|⟨⟨_,a|a⟩,b⟩),_⟩|⟨_,b⟩
  all_goals rw [b];omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H1.lean#L25-L60 (via LTS Wiki)
theorem unique {x y z : V n} (h : (G n).Adj x y) (k : (G n).Adj x z)
    (a : r y < r x) (b : r z < r x) : y = z := by
  have axis {u : V n} (hu : (G n).Adj x u) (l : r u < r x) :
      u.2 = x.2 ∧ ((u.1.1 = x.1.1 + 1 ∨ x.1.1 = u.1.1 + 1) ∧ u.1.2 = x.1.2 ∨
        (u.1.2 = x.1.2 + 1 ∨ x.1.2 = u.1.2 + 1) ∧ u.1.1 = x.1.1) := by
    rcases hu with ⟨h,g⟩|⟨_,eq⟩
    · refine ⟨g.symm,?_⟩
      rcases h with ⟨h,j⟩|⟨h,j⟩
      · exact Or.inl ⟨h.2,j.symm⟩
      · exact Or.inr ⟨h.2,j.symm⟩
    · unfold r at l
      rw [eq] at l
      omega
  obtain ⟨e,hy⟩ := axis h a
  obtain ⟨f,hz⟩ := axis k b
  have small {i j k : ℤ} (hj : i = j+1 ∨ j = i+1) (hk : i = k+1 ∨ k = i+1)
      (sj : j.natAbs < i.natAbs) (sk : k.natAbs < i.natAbs) : j = k := by omega
  unfold r at a b
  rw [max_lt_iff] at a b
  refine Prod.ext ?_ (e.trans f.symm)
  rcases hy with ⟨d,g⟩|⟨d,g⟩ <;> rcases hz with ⟨l,m⟩|⟨l,m⟩
  · rw [g] at a
    have e1 : max x.1.1.natAbs x.1.2.natAbs = x.1.1.natAbs := max_eq_left (le_of_not_ge (fun h => by rw [max_eq_right h] at a; exact lt_irrefl _ a.2))
    rw [e1] at a b
    exact Prod.ext (small d.symm l.symm a.1 b.1) (g.trans m.symm)
  · rw [g] at a
    rw [m] at b
    exact ((max_lt_iff.mpr ⟨b.1,a.2⟩).false).elim
  · rw [g] at a
    rw [m] at b
    exact ((max_lt_iff.mpr ⟨a.1,b.2⟩).false).elim
  · rw [g] at a
    have e1 : max x.1.1.natAbs x.1.2.natAbs = x.1.2.natAbs := max_eq_right (le_of_not_ge (fun h => by rw [max_eq_left h] at a; exact lt_irrefl _ a.1))
    rw [e1] at a b
    exact Prod.ext (g.trans m.symm) (small d.symm l.symm a.2 b.2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H1.lean#L61-L65 (via LTS Wiki)
def gate (i j : ℕ) (u v : Bool) : Prop :=
  if i = j then
    if i%3 = 0 then True else if i%3 = 1 then u = v else u = true ∧ v = true
  else if i%3 = 0 then v = true else if i%3 = 1 then u = false ∨ v = false else u = true

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H1.lean#L66-L68 (via LTS Wiki)
def plain (i : ℕ) (u : Bool) : ℕ :=
  if i%3 = 0 ∨ (i%3 = 1 ∧ u = true) then i/3 else i/3+1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H1.lean#L69-L72 (via LTS Wiki)
noncomputable def tag (ω : V n → Bool) (x : V n) : ℕ :=
  if h : r x % 3 = 2 ∧ ω x = false ∧ ∃ y, (G n).Adj x y ∧ r y < r x then
    plain (r h.2.2.choose) (ω h.2.2.choose) else plain (r x) (ω x)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H1.lean#L73-L79 (via LTS Wiki)
theorem basic (ω : V n → Bool) (x : V n) (h : r x % 3 ≠ 2 ∨ ω x = true) :
    tag ω x = plain (r x) (ω x) := by
  unfold tag
  split
  · grind
  · rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H1.lean#L80-L97 (via LTS Wiki)
theorem edge_tag {x y : V n} (ω : V n → Bool) (h : (G n).Adj x y) (l : r x ≤ r y)
    (k : gate (r x) (r y) (ω x) (ω y)) : tag ω x = tag ω y := by
  have u := near h.symm
  have a : r x % 3 ≠ 2 ∨ ω x = true := by unfold gate at k;split_ifs at k <;> grind
  rw [basic ω x a]
  by_cases b : r y % 3 ≠ 2 ∨ ω y = true
  · rw [basic ω y b]
    unfold gate at k
    unfold plain
    split_ifs at * <;> grind
  push Not at b
  have lt : r x < r y := by unfold gate at k;split_ifs at k <;> grind
  have g : r y % 3 = 2 ∧ ω y = false ∧ ∃ z, (G n).Adj y z ∧ r z < r y :=
    ⟨b.1,by simpa using b.2,x,h.symm,lt⟩
  rw [tag,dif_pos g]
  have e := unique h.symm g.2.2.choose_spec.1 lt g.2.2.choose_spec.2
  rw [← e]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H1.lean#L98-L105 (via LTS Wiki)
theorem sorted (e : (G n).edgeSet) : ∃ x y : V n, e.val = s(x,y) ∧ r x ≤ r y ∧ (G n).Adj x y := by
  rcases e with ⟨e,he⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
    rcases le_total (r x) (r y) with l|l
    · exact ⟨x,y,rfl,l,he⟩
    · exact ⟨y,x,Sym2.eq_swap,l,((G n).mem_edgeSet.mp he).symm⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H1.lean#L106-L147 (via LTS Wiki)
theorem law_indep {T : Type} {A : SimpleGraph T} (P : T → Measure Bool)
    [∀ x, IsProbabilityMeasure (P x)]
    (a b : A.edgeSet → T) (ends : ∀ e, e.val = s(a e,b e))
    (rule : A.edgeSet → Bool × Bool → Bool) :
    let F := fun (ω : T → Bool) e => rule e (ω (a e),ω (b e))
    Measurable F ∧ oneIndependent A ((Measure.infinitePi P).map F) := by
  intro F
  have mf : Measurable F := measurable_pi_lambda _ fun e =>
    (measurable_of_countable (rule e)).comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  refine ⟨mf,?_⟩
  let M := fun (x : T) => MeasurableSpace.comap (fun ω : T → Bool => ω x) inferInstance
  let U := fun S : Set A.edgeSet => {x | ∃ e ∈ S, x ∈ (e : Sym2 T)}
  let R := fun (S : Set A.edgeSet) (ω : Configuration A) (e : S) => ω e.val
  have mr (S) : Measurable (R S) := measurable_pi_lambda _ fun e => measurable_pi_apply e.val
  have restr (S : Set A.edgeSet) :
      Measurable[⨆ i ∈ U S, M i] (R S ∘ F) := by
    have ev (i) (hi : i ∈ U S) : Measurable[⨆ j ∈ U S, M j] (fun ω : T → Bool => ω i) :=
      Measurable.of_comap_le (le_iSup₂_of_le i hi le_rfl)
    let : MeasurableSpace (T → Bool) := ⨆ j ∈ U S, M j
    apply measurable_pi_lambda
    intro e
    exact (measurable_of_countable (rule e)).comp
      ((ev (a e) ⟨e,e.property,by rw [ends];simp⟩).prodMk
       (ev (b e) ⟨e,e.property,by rw [ends];simp⟩))
  have hi : iIndep M (Measure.infinitePi P) :=
    iIndepFun_infinitePi (X := fun _ x => x) (P := P) (fun _ => measurable_id)
  intro S T' sep
  have dj : Disjoint (U S) (U T') := by
    apply Set.disjoint_left.mpr
    rintro x ⟨e,h,hx⟩ ⟨f,g,hy⟩
    exact sep e h f g x hx hy
  have hi' := indep_iSup_of_disjoint
    (fun i => (measurable_pi_apply i).comap_le) hi dj
  have h : IndepFun (R S ∘ F) (R T' ∘ F) (Measure.infinitePi P) :=
    indep_of_indep_of_le hi' (restr S).comap_le (restr T').comap_le
  change IndepFun (R S) (R T') ((Measure.infinitePi P).map F)
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro C E mc me
  rw [Measure.map_apply mf (((mr S) mc).inter ((mr T') me)),
    Measure.map_apply mf ((mr S) mc),Measure.map_apply mf ((mr T') me)]
  exact h.measure_inter_preimage_eq_mul C E mc me

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H1.lean#L148-L153 (via LTS Wiki)
noncomputable def prob (i : ℕ) : unitInterval :=
  ⟨if i%3=1 then (3 - Real.sqrt 3)/2 else Real.sqrt 3-1,by
    have a : 1 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have b : Real.sqrt 3 < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
    split <;> constructor <;> linarith⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H1.lean#L154-L156 (via LTS Wiki)
noncomputable def weight (i : ℕ) (u : Bool) : ℝ :=
  if u then prob i else 1 - (prob i : ℝ)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H1.lean#L157-L159 (via LTS Wiki)
noncomputable def law (x : V n) := bernoulliMeasure true false (prob (r x))
instance lawProb (x : V n) : IsProbabilityMeasure (law x) := by unfold law;infer_instance

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H1.lean#L160-L169 (via LTS Wiki)
theorem point (x : V n) (u : Bool) :
    (Measure.infinitePi law).real {ω | ω x = u} = weight (r x) u := by
  have h : (Measure.infinitePi law).real {ω | ω x = u} = (law x).real {u} := by
    conv => rhs; rw [← Measure.infinitePi_map_eval law x]
    rw [measureReal_def,measureReal_def,Measure.map_apply (measurable_pi_apply x)
      (measurableSet_singleton u)]
    rfl
  rw [h,law,bernoulliMeasure_real_apply _ (measurableSet_singleton u)]
  cases u <;> simp [weight,unitInterval.toNNReal] <;> rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H1.lean#L170-L178 (via LTS Wiki)
theorem pair (x y : V n) (ne : x ≠ y) (u v : Bool) :
    (Measure.infinitePi law).real {ω | ω x = u ∧ ω y = v} =
      weight (r x) u * weight (r y) v := by
  have h := (iIndepFun_infinitePi (X := fun _ x => x) (P := @law n)
    (fun _ => measurable_id)).indepFun ne
  have e := h.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton u) (measurableSet_singleton v)
  rw [← point x u,← point y v]
  exact (congrArg ENNReal.toReal e).trans ENNReal.toReal_mul

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H1.lean#L179-L238 (via LTS Wiki)
theorem gatecalc (x y : V n) (h : (G n).Adj x y) (l : r x ≤ r y) :
    4 - 2*Real.sqrt 3 ≤ (Measure.infinitePi law).real
      {ω | gate (r x) (r y) (ω x) (ω y)} := by
  let F := fun d : Bool × Bool =>
    if gate (r x) (r y) d.1 d.2 then {ω : V n → Bool | ω x = d.1 ∧ ω y = d.2} else ∅
  have eq : {ω : V n → Bool | gate (r x) (r y) (ω x) (ω y)} = ⋃ d, F d := by
    ext ω
    rw [mem_iUnion]
    constructor
    · intro hw
      exact ⟨(ω x,ω y),by simp [F,show gate (r x) (r y) (ω x) (ω y) from hw]⟩
    · rintro ⟨d,hd⟩
      unfold F at hd
      split at hd
      next a =>
        change ω x = d.1 ∧ ω y = d.2 at hd
        simp [hd.1,hd.2,a]
      · exact hd.elim
  have dj : Pairwise (Function.onFun Disjoint F) := by
    intro a b ne
    apply Set.disjoint_left.mpr
    intro ω ha hb
    unfold F at ha hb
    split at ha <;> split at hb <;> simp only [mem_ofPred_eq,notMem_empty] at ha hb
    exact ne (Prod.ext (ha.1.symm.trans hb.1) (ha.2.symm.trans hb.2))
  have ms (d) : MeasurableSet (F d) := by
    unfold F
    split
    · exact ((show Measurable (fun ω : V n → Bool => ω x) from measurable_pi_apply _)
        (measurableSet_singleton d.1)).inter
        ((show Measurable (fun ω : V n → Bool => ω y) from measurable_pi_apply _)
        (measurableSet_singleton d.2))
    · exact MeasurableSet.empty
  have val (d) : (Measure.infinitePi law).real (F d) =
      if gate (r x) (r y) d.1 d.2 then weight (r x) d.1 * weight (r y) d.2 else 0 := by
    unfold F
    split
    · exact pair _ _ h.ne _ _
    · simp
  rw [eq,measureReal_iUnion_fintype dj ms]
  simp_rw [val]
  have z := near h.symm
  have a : Real.sqrt 3 < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have b : 1.7 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have mod : r x % 3 = 0 ∨ r x % 3 = 1 ∨ r x % 3 = 2 := by omega
  by_cases e : r x = r y
  · rcases mod with m|m|m <;>
      simp [Fintype.sum_prod_type,gate,weight,prob,← e,m] <;> nlinarith
  · rcases mod with m|m|m
    · have h' : r y % 3 = 1 := by omega
      simp [Fintype.sum_prod_type,gate,weight,prob,e,m,h']
      nlinarith
    · have h' : r y % 3 = 2 := by omega
      simp [Fintype.sum_prod_type,gate,weight,prob,e,m,h']
      nlinarith
    · have h' : r y % 3 = 0 := by omega
      simp [Fintype.sum_prod_type,gate,weight,prob,e,m,h']
      nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H1.lean#L239-L267 (via LTS Wiki)
theorem confined (ω : V n → Bool) (η : Configuration (G n))
    (ok : ∀ i j, (openGraph (G n) η).Adj i j → tag ω i = tag ω j) (v : V n) :
    {w | (openGraph (G n) η).Reachable v w}.Finite := by
  let B : ℤ := 3 * tag ω v + 3
  have within (w : V n) (hw : (openGraph (G n) η).Reachable v w) : tag ω v = tag ω w := by
    refine hw.elim ?_
    intro walk
    clear hw B
    induction walk with
    | nil => rfl
    | cons h _ ih => exact (ok _ _ h).trans ih
  apply (((finite_Icc (-B) B).prod (finite_Icc (-B) B)).prod
    (finite_univ : (Set.univ : Set (Fin n → Bool)).Finite)).subset
  intro w hw
  have h := within w hw
  have le : r w ≤ 3 * tag ω w + 3 := by
    unfold tag
    split
    next ht =>
      have l := near ht.2.2.choose_spec.1
      unfold plain
      split <;> omega
    · unfold plain
      split <;> omega
  rw [← h] at le
  unfold r at le
  simp only [Set.mem_prod,mem_Icc,Set.mem_univ,and_true,B]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H1.lean#L268-L293 (via LTS Wiki)
theorem full (n : ℕ) (μ : Measure (Configuration (G n))) [IsProbabilityMeasure μ]
    (m : ∀ e : (G n).edgeSet, 1 ≤ (μ {ω | ω e = true}).toReal) :
    ∀ᵐ ω ∂μ, ∃ v, {w | (openGraph (G n) ω).Reachable v w}.Infinite := by
  have ae : ∀ᵐ ω ∂μ, ∀ e, ω e = true := by
    rw [ae_all_iff]
    intro e
    have ms : MeasurableSet {ω : Configuration (G n) | ω e = true} :=
      (show Measurable (fun ω : Configuration (G n) => ω e) from measurable_pi_apply _)
        (measurableSet_singleton true)
    rw [ae_iff_measure_eq ms.nullMeasurableSet,measure_univ]
    apply le_antisymm prob_le_one
    exact (ENNReal.ofReal_one.symm.le.trans (ENNReal.ofReal_le_ofReal (m e))).trans
      (ENNReal.ofReal_toReal_le)
  filter_upwards [ae] with ω ho
  let z : ℕ → V n := fun i : ℕ => (((i:ℤ),0),fun _ : Fin n => false)
  have path (i : ℕ) : (openGraph (G n) ω).Reachable (z 0) (z i) := by
    induction i with
    | zero => exact Reachable.rfl
    | succ i ih =>
      have h : (G n).Adj (z i) (z (i+1)) := by simp [z,G,line]
      have a : (openGraph (G n) ω).Adj (z i) (z (i+1)) :=
        (fromEdgeSet_adj _).mpr ⟨⟨⟨_,h⟩,ho _,rfl⟩,h.ne⟩
      exact ih.trans a.reachable
  have inj : Function.Injective z := by intro i j h;simpa [z] using h
  exact ⟨z 0,(Set.infinite_range_of_injective inj).mono (by rintro _ ⟨i,rfl⟩;exact path i)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H1.lean#L294-L332 (via LTS Wiki)
theorem lower (n : ℕ) : 4 - 2*Real.sqrt 3 ≤ criticalProbability (G n) := by
  unfold criticalProbability
  refine le_csInf ⟨1,⟨by norm_num,le_rfl⟩,fun μ h _ => full n μ⟩ ?_
  intro p hp
  by_contra! h
  choose a b ends le adj using fun e : (G n).edgeSet => sorted e
  let rule := fun e (d : Bool × Bool) => decide (gate (r (a e)) (r (b e)) d.1 d.2)
  let F : (V n → Bool) → Configuration (G n) := fun ω e => rule e (ω (a e),ω (b e))
  obtain ⟨mf,ind⟩ := law_indep (@law n) a b ends rule
  let μ := Measure.infinitePi (@law n)
  have mp : IsProbabilityMeasure (μ.map F) := by
    constructor
    rw [Measure.map_apply mf MeasurableSet.univ,preimage_univ,measure_univ]
  have marg (e : (G n).edgeSet) : p ≤ ((μ.map F) {ω | ω e = true}).toReal := by
    have ms : MeasurableSet {ω : Configuration (G n) | ω e = true} :=
      (show Measurable (fun ω : Configuration (G n) => ω e) from measurable_pi_apply _)
        (measurableSet_singleton true)
    rw [Measure.map_apply mf ms]
    simp only [preimage_ofPred_eq,rule,decide_eq_true_eq]
    exact h.le.trans (gatecalc _ _ (adj e) (le e))
  have ae := hp.2 (μ.map F) mp ind marg
  obtain ⟨ω,v,inf⟩ := (ae_of_ae_map mf.aemeasurable ae).exists
  apply inf
  apply confined ω
  intro i j hij
  obtain ⟨⟨e,he,eq⟩,_⟩ := (fromEdgeSet_adj _).mp hij
  have good := edge_tag ω (adj e) (le e) (of_decide_eq_true he)
  have same : s(a e,b e) = s(i,j) := (ends e).symm.trans eq
  rcases (Sym2.mk_eq_mk_iff (p := (a e,b e)) (q := (i,j))).mp same with g|g
  · have g1 : a e = i := congrArg Prod.fst g
    have g2 : b e = j := congrArg Prod.snd g
    rw [← g1,← g2]
    exact good
  · have g1 : a e = j := congrArg Prod.fst g
    have g2 : b e = i := congrArg Prod.snd g
    rw [← g1,← g2]
    exact good.symm
end Shells

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H1.lean#L333-L335 (via LTS Wiki)
theorem OMA.provedH1 : OMA.R_arxiv_2106_08674_R1.H1 := by
  intro a ha
  exact Filter.Eventually.of_forall (fun n => ha.trans_le (Shells.lower n))
end

section
-- Credit: @zy32tang
/- An elementary Peierls argument for one-independent percolation.

   If all open components were finite, the union of those meeting a
   horizontal segment would be finite. A signed crossing count, constant
   from row to row, forces a closed dual route from the right ray to the
   negative half of the axis. A shortest such route supplies a simple path.

   Of m crossed edges on this path at least m/9 can be selected with
   disjoint endpoints, by coloring the source faces modulo three. This
   leaves a summable union bound over direction words at q = 1 - 8⁻⁹.
   The argument needs no invariance or ergodicity of the probability law. -/

open OMA.S_arxiv_2106_08674 SimpleGraph MeasureTheory ProbabilityTheory Filter
open scoped Classical

namespace SquareDual

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H2.lean#L21-L22 (via LTS Wiki)
abbrev Pt := ℤ × ℤ

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H2.lean#L23-L23 (via LTS Wiki)
def gridLine : SimpleGraph ℤ := SimpleGraph.fromRel fun i j => j = i + 1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H2.lean#L24-L25 (via LTS Wiki)
def grid := gridLine □ gridLine

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H2.lean#L26-L30 (via LTS Wiki)
def horiz (x y : ℤ) : grid.edgeSet :=
  ⟨s((x,y), (x+1,y)), by
    rw [SimpleGraph.mem_edgeSet, grid, boxProd_adj_left, gridLine, fromRel_adj]
    exact ⟨by omega, Or.inl rfl⟩⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H2.lean#L31-L36 (via LTS Wiki)
def vert (x y : ℤ) : grid.edgeSet :=
  ⟨s((x,y), (x,y+1)), by
    rw [SimpleGraph.mem_edgeSet, grid, boxProd_adj_right, gridLine, fromRel_adj]
    exact ⟨by omega, Or.inl rfl⟩⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H2.lean#L37-L40 (via LTS Wiki)
/-- Number the moves east, west, north and south. -/
def move (z : Pt) (d : Fin 4) : Pt :=
  if d = 0 then (z.1+1,z.2) else if d = 1 then (z.1-1,z.2)
  else if d = 2 then (z.1,z.2+1) else (z.1,z.2-1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H2.lean#L41-L44 (via LTS Wiki)
def crossed (z : Pt) (d : Fin 4) : grid.edgeSet :=
  if d = 0 then vert (z.1+1) z.2 else if d = 1 then vert z.1 z.2
  else if d = 2 then horiz z.1 (z.2+1) else horiz z.1 z.2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H2.lean#L45-L46 (via LTS Wiki)
def shut (ω : Configuration grid) (z : Pt) (d : Fin 4) := ω (crossed z d) = false

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H2.lean#L47-L49 (via LTS Wiki)
def route (ω : Configuration grid) : Pt → Pt → Prop :=
  Relation.ReflTransGen (fun x y => ∃ d, shut ω x d ∧ move x d = y)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H2.lean#L50-L53 (via LTS Wiki)
theorem slow_move (z : Pt) (d : Fin 4) : z.1 ≤ (move z d).1 + 1 := by
  unfold move
  split_ifs <;> dsimp <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H2.lean#L54-L59 (via LTS Wiki)
private theorem corner (z : Pt) (d : Fin 4) (v : Pt) (h : v ∈ (crossed z d : Sym2 Pt)) :
    z.1 ≤ v.1 ∧ v.1 ≤ z.1+1 ∧ z.2 ≤ v.2 ∧ v.2 ≤ z.2+1 := by
  unfold crossed at h
  split_ifs at h <;> simp only [horiz,vert,Sym2.mem_iff] at h <;>
    rcases h with rfl | rfl <;> dsimp <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H2.lean#L60-L62 (via LTS Wiki)
private def shade (z : Pt) : Fin 3 × Fin 3 :=
  (⟨(z.1 % 3).toNat,by omega⟩, ⟨(z.2 % 3).toNat,by omega⟩)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H2.lean#L63-L73 (via LTS Wiki)
private theorem disjoint_crossings {z w : Pt} (ne : z ≠ w) (same : shade z = shade w)
    (d e : Fin 4) (v : Pt) (h : v ∈ (crossed z d : Sym2 Pt)) :
    v ∉ (crossed w e : Sym2 Pt) := by
  intro g
  have hz := corner z d v h
  have hw := corner w e v g
  have ex := congrArg (fun b : Fin 3 × Fin 3 => b.1.val) same
  have ey := congrArg (fun b : Fin 3 × Fin 3 => b.2.val) same
  dsimp [shade] at ex ey
  exact ne (Prod.ext (by omega) (by omega))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H2.lean#L74-L96 (via LTS Wiki)
private theorem pack_crossings {m : ℕ} (v : Fin m → Pt) (d : Fin m → Fin 4)
    (inj : Function.Injective v) :
    ∃ S : Finset (Fin m), m ≤ 9 * S.card ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ p : Pt,
        p ∈ (crossed (v i) (d i) : Sym2 Pt) → p ∉ (crossed (v j) (d j) : Sym2 Pt) := by
  let F (c : Fin 3 × Fin 3) := Finset.univ.filter (fun i => shade (v i) = c)
  have sizes : m = ∑ c, (F c).card := by
    simpa [F] using (Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin m))) (t := Finset.univ)
      (f := fun i => shade (v i)) (fun _ _ => Finset.mem_univ _))
  obtain ⟨c,_,best⟩ := Finset.univ.exists_max_image (fun c => (F c).card) Finset.univ_nonempty
  refine ⟨F c, ?_, ?_⟩
  · calc
      m = ∑ a, (F a).card := sizes
      _ ≤ ∑ _ : Fin 3 × Fin 3, (F c).card := Finset.sum_le_sum best
      _ = _ := by simp
  · intro i hi j hj ne
    exact disjoint_crossings (inj.ne ne)
      ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) _ _

open Finset
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H2.lean#L97-L187 (via LTS Wiki)
theorem flux_cross (N : ℕ) (U : Finset (ℤ × ℤ)) (C : ℤ × ℤ → Prop)
    (base : ∀ i : ℤ, 0 ≤ i → i ≤ (N : ℤ) → (i, 0) ∈ U)
    (right : ∀ i : ℤ, (N : ℤ) ≤ i → C (i, 0))
    (hor : ∀ x y : ℤ, (¬ ((x, y) ∈ U ↔ (x+1, y) ∈ U)) → (C (x, y) ↔ C (x, y-1)))
    (ver : ∀ x y : ℤ, (¬ ((x, y) ∈ U ↔ (x, y+1) ∈ U)) → (C (x, y) ↔ C (x-1, y))) :
    ∃ x : ℤ, x < 0 ∧ C (x, 0) := by
  let u (x y : ℤ) : ℤ := if (x, y) ∈ U then 1 else 0
  let c (x y : ℤ) : ℤ := if C (x, y) then 1 else 0
  let H (x y : ℤ) := (u (x+1) y - u x y) * c x y
  let V (x y : ℤ) := (u x (y+1) - u x y) * c x y
  -- A nonzero difference allows us to use either of the two adjacent faces.
  have balance (x y : ℤ) : H x (y+1) - H x y = V (x+1) y - V x y := by
    have top : H x (y+1) = (u (x+1) (y+1) - u x (y+1)) * c x y := by
      by_cases same : (x, y+1) ∈ U ↔ (x+1, y+1) ∈ U
      · simp only [H, u, same, sub_self, zero_mul]
      · have cross : C (x, y+1) ↔ C (x, y) := by simpa using hor x (y+1) same
        simp only [H, c, cross]
    have side : V (x+1) y = (u (x+1) (y+1) - u (x+1) y) * c x y := by
      by_cases same : (x+1, y) ∈ U ↔ (x+1, y+1) ∈ U
      · simp only [V, u, same, sub_self, zero_mul]
      · have cross : C (x+1, y) ↔ C (x, y) := by simpa using ver (x+1) y same
        simp only [V, c, cross]
    rw [top, side]
    unfold H V
    ring
  let B := U.sup (fun p => p.1.natAbs + p.2.natAbs) + 1
  have bp : 0 < B := Nat.succ_pos _
  have outside (x y : ℤ) (h : x ≤ -(B : ℤ) ∨ (B : ℤ) ≤ x ∨ (B : ℤ) ≤ y) :
      u x y = 0 := by
    apply if_neg
    intro mem
    have lt : x.natAbs + y.natAbs < B :=
      Nat.lt_succ_of_le (le_sup (f := fun p : ℤ × ℤ => p.1.natAbs + p.2.natAbs) mem)
    omega
  let X (i : ℕ) : ℤ := (i : ℤ) - B
  have next (i : ℕ) : X (i+1) = X i + 1 := by unfold X; omega
  have lo : X 0 = -(B : ℤ) := by simp [X]
  have hi : X (2*B) = (B : ℤ) := by unfold X; omega
  let row (y : ℤ) := ∑ i ∈ range (2*B), H (X i) y
  have step (y : ℤ) : row (y+1) = row y := by
    apply sub_eq_zero.mp
    calc
      _ = ∑ i ∈ range (2*B), (V (X (i+1)) y - V (X i) y) := by
        unfold row
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [next, balance]
      _ = V (X (2*B)) y - V (X 0) y := sum_range_sub (fun i => V (X i) y) (2*B)
      _ = 0 := by
        rw [lo, hi]
        unfold V
        rw [outside B (y+1) (by omega), outside B y (by omega),
          outside (-(B : ℤ)) (y+1) (by omega), outside (-(B : ℤ)) y (by omega)]
        ring
  have constant (n : ℕ) : row n = row 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, step, ih]
  have clear : row 0 = 0 := by
    rw [← constant B]
    refine sum_eq_zero fun i _ => ?_
    unfold H
    rw [outside (X i + 1) B (by omega), outside (X i) B (by omega), sub_self, zero_mul]
  -- If no negative face is marked, the row at zero telescopes from one to zero.
  by_contra! no
  let g (x : ℤ) := if x < 0 then (1 : ℤ) else u x 0
  have first (x : ℤ) (hx : x ≤ N) : g x = 1 := by
    unfold g
    split
    · rfl
    · exact if_pos (base x (by omega) hx)
  have diff (x : ℤ) : H x 0 = g (x+1) - g x := by
    by_cases h : (N : ℤ) ≤ x
    · simp [H, c, g, right x h, show ¬ x < 0 by omega, show ¬ x + 1 < 0 by omega]
    rw [first (x+1) (by omega), first x (by omega), sub_self]
    by_cases neg : x < 0
    · simp [H, c, no x neg]
    · simp [H, u, base x (by omega) (by omega), base (x+1) (by omega) (by omega)]
  have nonzero : row 0 = -1 := by
    calc
      _ = ∑ i ∈ range (2*B), (g (X (i+1)) - g (X i)) := by
        refine sum_congr rfl fun i _ => ?_
        rw [diff, next]
      _ = g (X (2*B)) - g (X 0) := sum_range_sub (fun i => g (X i)) (2*B)
      _ = -1 := by
        rw [hi, lo, first (-(B : ℤ)) (by omega)]
        simp [g, outside B 0 (by omega)]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H2.lean#L188-L235 (via LTS Wiki)
/-- A finite union of open components covers the chosen segment.
    Every dual step crossing its boundary uses a closed edge. -/
private theorem long_route (ω : Configuration grid)
    (fin : ∀ v : Pt, {w | (openGraph grid ω).Reachable v w}.Finite) (N : ℕ) :
    ∃ m : ℕ, N ≤ m ∧ ∃ z : Pt, z.1 < 0 ∧ route ω (m,0) z := by
  let R (i : ℕ) := {w | (openGraph grid ω).Reachable ((i:ℤ),0) w}
  have finite : (⋃ i ∈ Finset.range (N+1), R i).Finite :=
    (Finset.range (N+1)).finite_toSet.biUnion (fun i _ => fin _)
  let U := finite.toFinset
  have mem (z : Pt) : z ∈ U ↔ ∃ i : ℕ, i ≤ N ∧
      (openGraph grid ω).Reachable ((i:ℤ),0) z := by
    simp [U, R]
  have base (i : ℤ) (hi : 0 ≤ i) (h : i ≤ N) : (i,0) ∈ U := by
    apply (mem _).mpr
    refine ⟨i.toNat,by omega,?_⟩
    rw [Int.toNat_of_nonneg hi]
  have boundary (v w : Pt) (e : grid.edgeSet) (eq : e.val = s(v,w))
      (cut : ¬ (v ∈ U ↔ w ∈ U)) : ω e = false := by
    by_contra bad
    have on : ω e = true := Bool.eq_true_of_not_eq_false bad
    have adj : (openGraph grid ω).Adj v w :=
      (fromEdgeSet_adj _).mpr ⟨⟨e,on,eq⟩, ((grid.mem_edgeSet).mp (eq ▸ e.property)).ne⟩
    apply cut
    rw [mem,mem]
    exact ⟨fun ⟨i,hi,h⟩ => ⟨i,hi,h.trans adj.reachable⟩,
      fun ⟨i,hi,h⟩ => ⟨i,hi,h.trans adj.symm.reachable⟩⟩
  let C (z : Pt) := ∃ m : ℕ, N ≤ m ∧ route ω (m,0) z
  have right (i : ℤ) (h : (N:ℤ) ≤ i) : C (i,0) := by
    refine ⟨i.toNat,by omega,?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    exact Relation.ReflTransGen.refl
  have next {a b : Pt} (d : Fin 4) (h : shut ω a d) (k : move a d = b) :
      C a → C b := by
    rintro ⟨m,hm,hreach⟩
    exact ⟨m,hm,Relation.ReflTransGen.tail hreach ⟨d,h,k⟩⟩
  have hor (x y : ℤ) (cut : ¬ ((x,y) ∈ U ↔ (x+1,y) ∈ U)) :
      C (x,y) ↔ C (x,y-1) := by
    have closed := boundary _ _ (horiz x y) rfl cut
    refine ⟨next 3 closed rfl, next 2 ?_ ?_⟩
    · simpa [shut,crossed] using closed
    · simp [move]
  have ver (x y : ℤ) (cut : ¬ ((x,y) ∈ U ↔ (x,y+1) ∈ U)) :
      C (x,y) ↔ C (x-1,y) := by
    have closed := boundary _ _ (vert x y) rfl cut
    refine ⟨next 1 closed rfl, next 0 ?_ ?_⟩
    · simpa [shut,crossed] using closed
    · simp [move]
  obtain ⟨x,hx,m,hm,r⟩ := flux_cross N U C base right hor ver
  exact ⟨m,hm,(x,0),hx,r⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H2.lean#L236-L240 (via LTS Wiki)
def cursor (step : (ℤ × ℤ) → Fin 4 → (ℤ × ℤ)) (x : ℤ × ℤ) {m : ℕ}
    (w : Fin m → Fin 4) : ℕ → ℤ × ℤ
  | 0 => x
  | n + 1 => if h : n < m then step (cursor step x w n) (w ⟨n, h⟩) else x

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H2.lean#L241-L311 (via LTS Wiki)
theorem walk_extract (step : (ℤ × ℤ) → Fin 4 → (ℤ × ℤ))
    (ok : (ℤ × ℤ) → Fin 4 → Prop) (slow : ∀ x d, x.1 ≤ (step x d).1 + 1)
    (m : ℕ) (z : ℤ × ℤ) (negative : z.1 < 0)
    (reach : Relation.ReflTransGen (fun x y => ∃ d, ok x d ∧ step x d = y) ((m : ℤ), 0) z) :
    ∃ w : Fin m → Fin 4,
      Function.Injective (fun i : Fin m => cursor step ((m : ℤ), 0) w i.val) ∧
      ∀ i : Fin m, ok (cursor step ((m : ℤ), 0) w i.val) (w i) := by
  classical
  -- A walk of length k from x to the fixed target z.
  let walk : ℕ → ℤ × ℤ → Prop := Nat.rec (motive := fun _ => ℤ × ℤ → Prop)
    (fun x => x = z) (fun _ prev x => ∃ d, ok x d ∧ prev (step x d))
  let lengths (x : ℤ × ℤ) : Set ℕ := {k | walk k x}
  let dist (x : ℤ × ℤ) := sInf (lengths x)
  have existsWalk (x : ℤ × ℤ)
      (h : Relation.ReflTransGen (fun a b => ∃ d, ok a d ∧ step a d = b) x z) :
      (lengths x).Nonempty := by
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, rfl⟩
    | head edge _ ih =>
      obtain ⟨d, hd, rfl⟩ := edge
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, d, hd, hk⟩
  have move (x : ℤ × ℤ) (hx : (lengths x).Nonempty) (hpos : 0 ≤ x.1) :
      ∃ d, ok x d ∧ (lengths (step x d)).Nonempty ∧ dist (step x d) < dist x := by
    have shortest : walk (dist x) x := Nat.sInf_mem hx
    cases h : dist x with
    | zero =>
      rw [h] at shortest
      change x = z at shortest
      subst x
      omega
    | succ k =>
      rw [h] at shortest
      change ∃ d, ok x d ∧ walk k (step x d) at shortest
      obtain ⟨d, hd, hk⟩ := shortest
      exact ⟨d, hd, ⟨k, hk⟩, Nat.lt_succ_of_le (Nat.sInf_le (s := lengths (step x d)) hk)⟩
  choose! dir hdir using move
  let path : ℕ → ℤ × ℤ := Nat.rec (motive := fun _ => ℤ × ℤ)
    ((m : ℤ), 0) (fun _ x => step x (dir x))
  have next (i : ℕ) : path (i + 1) = step (path i) (dir (path i)) := rfl
  have inv (i : ℕ) (hi : i ≤ m) :
      (lengths (path i)).Nonempty ∧ (m : ℤ) ≤ (path i).1 + i := by
    induction i with
    | zero => exact ⟨existsWalk _ reach, by simp [path]⟩
    | succ i ih =>
      obtain ⟨hr, hx⟩ := ih (by omega)
      have good := hdir (path i) hr (by omega)
      rw [next]
      have := slow (path i) (dir (path i))
      exact ⟨good.2.1, by omega⟩
  have valid (i : ℕ) (hi : i < m) :
      ok (path i) (dir (path i)) ∧ dist (path (i + 1)) < dist (path i) := by
    obtain ⟨hr, hx⟩ := inv i hi.le
    have good := hdir (path i) hr (by omega)
    exact ⟨good.1, good.2.2⟩
  have dec : StrictAntiOn (fun i => dist (path i)) (Set.Iic m) :=
    strictAntiOn_Iic_of_succ_lt fun i hi => (valid i hi).2
  let w (i : Fin m) := dir (path i.val)
  have read (i : ℕ) (hi : i ≤ m) : cursor step ((m : ℤ), 0) w i = path i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [cursor, dif_pos (show i < m from hi), ih (by omega)]
  refine ⟨w, ?_, ?_⟩
  · intro i j hij
    change cursor step ((m : ℤ), 0) w i.val = cursor step ((m : ℤ), 0) w j.val at hij
    rw [read _ i.isLt.le, read _ j.isLt.le] at hij
    exact Fin.ext (dec.injOn i.isLt.le j.isLt.le (congrArg dist hij))
  · intro i
    rw [read _ i.isLt.le]
    exact (valid _ i.isLt).1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H2.lean#L312-L367 (via LTS Wiki)
theorem closed_bound {V : Type} {G : SimpleGraph V} (μ : Measure (Configuration G))
    [IsProbabilityMeasure μ] (ind : oneIndependent G μ) (r : ℝ) (hr : 0 ≤ r)
    (bound : ∀ e : G.edgeSet, 1 - r ≤ (μ {ω | ω e = true}).toReal)
    {ι : Type} (S : Finset ι) (f : ι → G.edgeSet)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ v : V, v ∈ (f i : Sym2 V) → v ∉ (f j : Sym2 V)) :
    (μ {ω | ∀ i ∈ S, ω (f i) = false}).toReal ≤ r ^ S.card := by
  have single (e : G.edgeSet) : (μ {ω | ω e = false}).toReal ≤ r := by
    have meas : MeasurableSet {ω : Configuration G | ω e = true} :=
      (show Measurable (fun ω : Configuration G => ω e) from measurable_pi_apply e)
        (measurableSet_singleton true)
    have compl : {ω : Configuration G | ω e = false} = {ω | ω e = true}ᶜ := by
      ext ω
      simp
    rw [compl]
    change μ.real _ ≤ r
    rw [probReal_compl_eq_one_sub meas]
    exact sub_le_comm.mp (bound e)
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have tail := ih (fun j hj k hk => sep j (Finset.mem_insert_of_mem hj)
      k (Finset.mem_insert_of_mem hk))
    let A : Set G.edgeSet := {f i}
    let B : Set G.edgeSet := f '' (↑S : Set ι)
    have disj : ∀ e ∈ A, ∀ g ∈ B, ∀ v : V, v ∈ (e : Sym2 V) → v ∉ (g : Sym2 V) := by
      rintro e he _ ⟨j, hj, rfl⟩
      have eq : e = f i := he
      subst e
      exact sep i (Finset.mem_insert_self ..) j (Finset.mem_insert_of_mem hj)
        (fun eq => hi (eq.symm ▸ hj))
    -- Project onto one coordinate and the remaining finite tuple.
    have indep : IndepFun (fun ω : Configuration G => ω (f i))
        (fun ω : Configuration G => fun j : S => ω (f j)) μ :=
      (ind A B disj).comp (measurable_pi_apply (⟨f i, rfl⟩ : A))
        (measurable_pi_lambda _ fun j : S =>
          measurable_pi_apply (⟨f j, j, j.property, rfl⟩ : B))
    let E := {x : (↥S → Bool) | ∀ j, x j = false}
    have mE : MeasurableSet E := by
      unfold E
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter (fun j =>
        (show Measurable (fun x : (↥S → Bool) => x j) from measurable_pi_apply j)
          (measurableSet_singleton false))
    have mul := indep.measure_inter_preimage_eq_mul {false} E (measurableSet_singleton false) mE
    have pull : (fun ω : Configuration G => fun j : S => ω (f j)) ⁻¹' E =
        {ω | ∀ j ∈ S, ω (f j) = false} := by
      ext ω
      exact ⟨fun h j hj => h ⟨j,hj⟩, fun h j => h j j.property⟩
    rw [pull] at mul
    have split : {ω : Configuration G | ∀ j ∈ insert i S, ω (f j) = false} =
        ((fun ω : Configuration G => ω (f i)) ⁻¹' {false}) ∩ {ω | ∀ j ∈ S, ω (f j) = false} := by
      ext ω
      simp
    rw [split, mul, ENNReal.toReal_mul, Finset.card_insert_of_notMem hi, pow_succ']
    exact mul_le_mul (single _) tail ENNReal.toReal_nonneg hr

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H2.lean#L368-L371 (via LTS Wiki)
private def pathEvent (m : ℕ) (w : Fin m → Fin 4) : Set (Configuration grid) :=
  let v := fun i : Fin m => cursor move ((m:ℤ),0) w i.val
  {ω | Function.Injective v ∧ ∀ i, shut ω (v i) (w i)}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H2.lean#L372-L373 (via LTS Wiki)
private def badAt (m : ℕ) : Set (Configuration grid) := ⋃ w, pathEvent m w

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H2.lean#L374-L393 (via LTS Wiki)
private theorem path_estimate (μ : Measure (Configuration grid)) [IsProbabilityMeasure μ]
    (ind : oneIndependent grid μ)
    (bound : ∀ e : grid.edgeSet, 1 - (1/8 : ℝ)^9 ≤ (μ {ω | ω e = true}).toReal)
    (m : ℕ) (w : Fin m → Fin 4) :
    μ.real (pathEvent m w) ≤ (1/8 : ℝ)^m := by
  let v := fun i : Fin m => cursor move ((m:ℤ),0) w i.val
  by_cases inj : Function.Injective v
  · obtain ⟨S,size,sep⟩ := pack_crossings v w inj
    let f := fun i : Fin m => crossed (v i) (w i)
    have sub : pathEvent m w ⊆ {ω | ∀ i ∈ S, ω (f i) = false} :=
      fun _ h i _ => h.2 i
    apply (measureReal_mono sub).trans
    apply (closed_bound μ ind _ (by positivity : 0 ≤ (1/8 : ℝ)^9) bound S f sep).trans
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) size
  · have empty : pathEvent m w = ∅ :=
      Set.eq_empty_of_forall_notMem (fun _ h => inj h.1)
    rw [empty, measureReal_empty]
    positivity

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H2.lean#L394-L417 (via LTS Wiki)
private theorem summable_paths (μ : Measure (Configuration grid)) [IsProbabilityMeasure μ]
    (ind : oneIndependent grid μ)
    (bound : ∀ e : grid.edgeSet, 1 - (1/8 : ℝ)^9 ≤ (μ {ω | ω e = true}).toReal) :
    (∑' m : ℕ, μ (badAt m)) ≠ ⊤ := by
  have tail (m : ℕ) : μ (badAt m) ≤ ENNReal.ofReal ((1/2 : ℝ)^m) := by
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr
    change μ.real (⋃ w, pathEvent m w) ≤ _
    calc
      _ ≤ ∑ w, μ.real (pathEvent m w) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : Fin m → Fin 4, (1/8 : ℝ)^m :=
        Finset.sum_le_sum (fun w _ => path_estimate μ ind bound m w)
      _ = (1/2 : ℝ)^m := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
          Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
        norm_num
  apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum tail)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num))]
  exact ENNReal.ofReal_ne_top

end SquareDual

open SquareDual

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H2.lean#L418-L430 (via LTS Wiki)
theorem OMA.provedH2 : OMA.R_arxiv_2106_08674_R1.H2 := by
  refine ⟨1 - (1/8 : ℝ)^9,by norm_num,?_⟩
  intro μ prob ind bound
  have stop := ae_eventually_notMem (@summable_paths μ prob ind bound)
  filter_upwards [stop] with ω h
  obtain ⟨N,hn⟩ := Filter.eventually_atTop.1 h
  by_contra none
  have fin (v : Pt) : {w | (openGraph grid ω).Reachable v w}.Finite := by
    by_contra inf
    exact none ⟨v,inf⟩
  obtain ⟨m,hm,z,hz,reach⟩ := long_route ω fin N
  obtain ⟨w,inj,closed⟩ := walk_extract move (shut ω) slow_move m z hz reach
  exact hn m hm (Set.mem_iUnion.mpr ⟨w,inj,closed⟩)
end

open OMA.R_arxiv_2106_08674_R1
open SimpleGraph MeasureTheory ProbabilityTheory Filter
open scoped Classical Topology

/-!
## The two-fibre estimate

The rest of the proof establishes H3. A component missing a strict majority
in at least one half is compatible with many different cuts. The first
step is to fix a small amount of information about such a cut, so that it
still has a predictable color on most vertices after further conditioning.

* `forecast_exists` fixes sampled component colors on a failure event.
  `minority` and `choose_bundle` produce a matching across the resulting
  predicted colors, plus many parallel translates of this matching.
* `encodes` records one bit per large component within each parity side.
  Both sides are observed independently under the original law.
* `pin_exists` optimizes over rectangles of these two observations.
  `Pinned.cross` and `Pinned.variance` control correlations after also
  conditioning on the failure information. `matching_bias` controls how
  much the original edge marginals change.
* `square` is the sharp numerical inequality. It forces a definite cost
  on each square made from a matched edge and its translate. `global_cost`
  sums this over the entire family. `no_bundle` contradicts the upper
  bound on that cost, and `exclude_failure` discharges the event bound.
* `paired_cube_test` applies the estimate to the preimage under the map
  splitting off the first coordinate, giving the required uniform result.
-/

namespace Fibre
open Finset

noncomputable def r : ℝ := Real.sqrt 3
noncomputable def c : ℝ := 4 - 2 * r

theorem rsq : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
theorem rb : 1.73 < r ∧ r < 1.74 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  · exact (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
theorem cb : 1/2 < c ∧ c < 1 := by unfold c; constructor <;> linarith [rb.1,rb.2]

/-- For a subprobability vector of squared norm above c, with its
    larger coordinate first, the linear support bound is sharp at
    both the single-color law and the two-color law. -/
theorem tangent {a b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ a) (h2 : a + b ≤ 1)
    (h3 : c < a*a + b*b) : r - 1 < a + (2-r) * b := by
  unfold c at h3
  have lo := rb.1
  have hi := rb.2
  have sq := rsq
  have h : 2 * b < r - 1 := by
    have hh := mul_nonneg (show 0 ≤ 1 - b - a by linarith) (show 0 ≤ 1 - b + a by linarith)
    by_contra! k
    nlinarith [mul_nonneg (show 0 ≤ 2*b - (r - 1) by linarith)
      (show 0 ≤ 3 - r - 2*b by linarith)]
  by_contra! bad
  have hn : 0 ≤ r - 1 - (2-r)*b - a := by linarith
  have lim : (r-1-(2-r)*b)^2 + b^2 ≤ 4 - 2*r := by
    have eq : (r-1-(2-r)*b)^2 + b^2 - (4 - 2*r) =
        2*(2-r)*b*(2*b-(r-1)) + (r^2-3)*(1+b^2) := by ring
    rw [sq,sub_self,zero_mul,add_zero] at eq
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*(2-r)*b by
      have : 0 ≤ 2-r := by linarith
      positivity) (sub_nonpos.mpr h.le)]
  nlinarith [mul_nonneg hn (show 0 ≤ r - 1 - (2-r)*b + a by linarith)]

theorem overlap {a b u v : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (hab : a+b ≤ 1)
    (ha : c < a*a + b*b) (hv : 0 ≤ v) (hvu : v ≤ u) (huv : u+v ≤ 1)
    (hu : c < u*u + v*v) : 1 - c < a*u + b*v := by
  have e := tangent hb hba hab ha
  have f := tangent hv hvu huv hu
  have g := rb.1
  have h := rb.2
  have k := rsq
  have a0 : 0 < a := by
    by_contra! hh
    have : a = 0 := by linarith
    have : b = 0 := by linarith
    nlinarith [cb.1]
  have u0 : 0 < u := by
    by_contra! hh
    have : u = 0 := by linarith
    have : v = 0 := by linarith
    nlinarith [cb.1]
  have ga : 3-r < 2*a := by
    have t := mul_le_mul_of_nonneg_left (show b ≤ 1-a by linarith) (show 0 ≤ 2-r by linarith)
    by_contra! bad
    nlinarith [mul_nonneg (show 0 ≤ r-1 by linarith) (show 0 ≤ 3-r-2*a by linarith)]
  have gu : 3-r < 2*u := by
    have t := mul_le_mul_of_nonneg_left (show v ≤ 1-u by linarith) (show 0 ≤ 2-r by linarith)
    by_contra! bad
    nlinarith [mul_nonneg (show 0 ≤ r-1 by linarith) (show 0 ≤ 3-r-2*u by linarith)]
  unfold c
  by_cases q : (2-r)*a ≤ b
  · nlinarith [mul_le_mul_of_nonneg_right q hv, mul_lt_mul_of_pos_left f a0,
      mul_lt_mul_of_pos_right ga (show 0 < r-1 by linarith)]
  · have hy : 2*v ≤ r-1 := by linarith
    have t := mul_le_mul_of_nonneg_left hy (show 0 ≤ (2-r)*a-b by linarith)
    have z := mul_lt_mul_of_pos_right e (show 0 < 3-r by linarith)
    have tt : (3-r)*(2-r)*b ≤ (r-1)*b := by
      apply mul_le_mul_of_nonneg_right _ hb
      nlinarith
    nlinarith only [mul_lt_mul_of_pos_left f a0, t, z, tt, k,
      congrArg (fun z : ℝ => z*a) k]

/-- The two numerical coordinates record large components on one side
    and the missing probability records the remaining small components. -/
structure Mass where
  a : ℝ
  b : ℝ
  left : 0 ≤ a
  right : 0 ≤ b
  total : a+b ≤ 1

def Mass.dot (x y : Mass) : ℝ := x.a*y.a + x.b*y.b

theorem Mass.big (x y : Mass) (hx : x.b ≤ x.a) (e : c < x.dot y) :
    1/2 < x.a ∧ 1/2 < y.a := by
  unfold Mass.dot at e
  have l := x.left
  have k := y.left
  have t := x.total
  have s := y.total
  have d := x.right
  have f := y.right
  have h := cb.1
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hx f,mul_le_mul_of_nonneg_left s l]
  · by_contra! g
    nlinarith [mul_nonneg (show 0 ≤ x.a-x.b by linarith) (show 0 ≤ 1-2*y.a by linarith),
      mul_le_mul_of_nonneg_left s d]

theorem Mass.geom (x y : Mass) (hx : x.b ≤ x.a) (e : c < x.dot y) :
    Real.sqrt (x.b*y.b) ≤ Real.sqrt (x.a*y.a) ∧
    Real.sqrt (x.a*y.a)+Real.sqrt (x.b*y.b) ≤ 1 ∧
    c < Real.sqrt (x.a*y.a)*Real.sqrt (x.a*y.a) +
        Real.sqrt (x.b*y.b)*Real.sqrt (x.b*y.b) := by
  have h := x.big y hx e
  have ha := x.left
  have hb := x.right
  have hu := y.left
  have hv := y.right
  have g := Real.sq_sqrt (mul_nonneg ha hu)
  have f := Real.sq_sqrt (mul_nonneg hb hv)
  refine ⟨Real.sqrt_le_sqrt (mul_le_mul hx (by linarith [y.total]) hv ha),?_,?_⟩
  · have s (a b : ℝ) (p : 0 ≤ a) (q : 0 ≤ b) : 2*Real.sqrt (a*b) ≤ a+b := by
      rw [Real.sqrt_mul p]
      nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b),Real.sq_sqrt p,Real.sq_sqrt q]
    linarith [s _ _ ha hu,s _ _ hb hv,x.total,y.total]
  · unfold Mass.dot at e
    nlinarith

/-- If the lower two horizontal estimates hold, at least one vertical
    edge must have too much probability of incompatible large colors. -/
theorem square (x y u v : Mass) (hx : x.b ≤ x.a) (hu : u.b ≤ u.a)
    (ex : c < x.dot y) (eu : c < u.dot v) (a : x.dot u ≤ 1-c)
    (b : y.dot v ≤ 1-c) : False := by
  obtain ⟨i,j,k⟩ := x.geom y hx ex
  obtain ⟨l,m,n⟩ := u.geom v hu eu
  have h := overlap (Real.sqrt_nonneg _) i j k (Real.sqrt_nonneg _) l m n
  have am (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
      2 * (Real.sqrt (a*b) * Real.sqrt (c*d)) ≤ a*c+b*d := by
    rw [← Real.sqrt_mul (by positivity), show a*b*(c*d) = a*c*(b*d) by ring,
      Real.sqrt_mul (by positivity)]
    nlinarith [sq_nonneg (Real.sqrt (a*c) - Real.sqrt (b*d)),
      Real.sq_sqrt (mul_nonneg ha hc), Real.sq_sqrt (mul_nonneg hb hd)]
  unfold Mass.dot at a b
  linarith [am _ _ _ _ x.left y.left u.left v.left,
    am _ _ _ _ x.right y.right u.right v.right]

end Fibre

namespace Fibre
open Finset Real

theorem log_loss {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ok : 0 < p → 0 < q) :
    p - q + (p - q)^2 / 4 ≤ p * (Real.log p - Real.log q) := by
  rcases hp.eq_or_lt with z|h
  · rw [← z]
    nlinarith
  have k := ok h
  have a := Real.sqrt_nonneg p
  have b := Real.sqrt_nonneg q
  have d := Real.sq_sqrt hp
  have e := Real.sq_sqrt hq
  have g : Real.sqrt p + Real.sqrt q ≤ 2 := by
    have : Real.sqrt p ≤ 1 := by nlinarith
    have : Real.sqrt q ≤ 1 := by nlinarith
    linarith
  have f := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt q / Real.sqrt p by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_sqrt hq, Real.log_sqrt hp] at f
  have u : p * (Real.sqrt q / Real.sqrt p) = Real.sqrt p * Real.sqrt q := by
    have i : Real.sqrt p ≠ 0 := by positivity
    field_simp
    nlinarith
  have sq : (p-q)^2 ≤ 4*(Real.sqrt p-Real.sqrt q)^2 := by
    calc
      _ = (Real.sqrt p+Real.sqrt q)^2*(Real.sqrt p-Real.sqrt q)^2 := by
        rw [← mul_pow, ← sq_sub_sq,d,e]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  nlinarith only [sq,d,e,mul_le_mul_of_nonneg_left f hp,u]

/-- Energy gain when restricting a probability vector to a finite partition. -/
theorem pin_gain {I J : Type} [Fintype I] [Fintype J]
    (p q : I → ℝ) (x : J → ℝ) (y : I → J → ℝ) (α β : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1)
    (ok : ∀ i, 0 < p i → 0 < q i)
    (avg : ∀ j, ∑ i, p i * y i j = x j)
    (ha : 0 ≤ α) (hb : 0 < β)
    (maxim : ∀ i, 0 < p i →
      Real.log (p i) - Real.log (q i) + α * Real.log (p i) +
        β * ((∑ j, y i j ^ 2) - ∑ j, x j ^ 2) ≤ 0) (i : I) :
    (p i - q i)^2 / 4 + β * (p i * ∑ j, (y i j - x j)^2) ≤ α * Fintype.card I := by
  have lp (i) : p i ≤ 1 := by
    rw [← sp]
    exact single_le_sum (f := p) (fun j _ => hp j) (mem_univ i)
  have lq (i) : q i ≤ 1 := by
    rw [← sq]
    exact single_le_sum (f := q) (fun j _ => hq j) (mem_univ i)
  have step (t : I) :
      (p t - q t)^2 / 4 + β * (p t * ∑ j, (y t j - x j)^2) ≤
      α + (q t - p t) + ∑ j, (2 * β * x j) * (p t * x j - p t * y t j) := by
    have kl := log_loss (hp t) (lp t) (hq t) (lq t) (ok t)
    have lo : -1 ≤ p t * Real.log (p t) := by
      have z := log_loss (hp t) (lp t) (q := 1) zero_le_one le_rfl (fun _ => one_pos)
      rw [Real.log_one,sub_zero] at z
      nlinarith [hp t]
    have k : p t * (Real.log (p t) - Real.log (q t) + α * Real.log (p t) +
        β * ((∑ j, y t j ^ 2) - ∑ j, x j ^ 2)) ≤ 0 := by
      rcases (hp t).eq_or_lt with h|h
      · rw [← h,zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (hp t) (maxim t h)
    have eq : β * (p t * ∑ j, (y t j - x j)^2) =
        β * p t * ((∑ j, y t j ^ 2) - ∑ j, x j ^ 2) +
        ∑ j, (2 * β * x j) * (p t * x j - p t * y t j) := by
      rw [← mul_assoc, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [eq]
    linarith only [k,kl,mul_le_mul_of_nonneg_left lo ha]
  have pos (t : I) (_ : t ∈ (univ : Finset I)) :
      0 ≤ (p t - q t)^2 / 4 + β * (p t * ∑ j, (y t j - x j)^2) := by
    have := hp t
    positivity
  refine (single_le_sum pos (mem_univ i)).trans ((sum_le_sum (fun t _ => step t)).trans ?_)
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, sp,sq,sub_self,add_zero,
    sum_const,card_univ,nsmul_eq_mul, sum_comm (s := (univ : Finset I)) (t := (univ : Finset J))]
  simp_rw [← mul_sum,sum_sub_distrib,← sum_mul,avg,sp,one_mul,sub_self,mul_zero,sum_const_zero]
  exact le_of_eq (by ring)

end Fibre

namespace Fibre
open Finset
variable {Ω : Type} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem ms (D : Set Ω) : MeasurableSet D :=
  Set.Countable.measurableSet (Set.to_countable D)

noncomputable def freq (E A : Set Ω) := μ.real (E ∩ A) / μ.real E

omit [Finite Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ] in
theorem freq_pos (E A : Set Ω) : 0 ≤ freq μ E A :=
  div_nonneg measureReal_nonneg measureReal_nonneg

omit [Finite Ω] [MeasurableSingletonClass Ω] in
theorem freq_le (E A : Set Ω) : freq μ E A ≤ 1 :=
  div_le_one_of_le₀ (measureReal_mono Set.inter_subset_left) measureReal_nonneg

omit [Finite Ω] [MeasurableSingletonClass Ω] in
theorem freq_mono' {A D E : Set Ω} (h : ∀ ω ∈ E, ω ∈ A → ω ∈ D) :
    freq μ E A ≤ freq μ E D :=
  div_le_div_of_nonneg_right (measureReal_mono (fun ω hω => ⟨hω.1,h ω hω.1 hω.2⟩))
    measureReal_nonneg

omit [Finite Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ] in
theorem freq_top {E : Set Ω} (h : 0 < μ.real E) :
    freq μ E Set.univ = 1 := by
  rw [freq,Set.inter_univ,div_self h.ne']

theorem freq_add (E : Set Ω) {A D : Set Ω} (hd : Disjoint A D) :
    freq μ E (A ∪ D) = freq μ E A + freq μ E D := by
  rw [freq,freq,freq,Set.inter_union_distrib_left,
    measureReal_union (hd.mono Set.inter_subset_right Set.inter_subset_right) (ms _),add_div]

theorem freq_compl {E : Set Ω} (h : 0 < μ.real E) (A : Set Ω) :
    freq μ E Aᶜ = 1 - freq μ E A := by
  have f := freq_add μ E (disjoint_compl_right (a := A))
  rw [Set.union_compl_self,freq_top μ h] at f
  linarith

theorem freq_sum {I : Type} [Fintype I] (E A : Set Ω) (f : Ω → I) :
    ∑ i, freq μ E ({ω | f ω = i} ∩ A) = freq μ E A := by
  unfold freq
  rw [← sum_div]
  have dj : Pairwise (Function.onFun Disjoint (fun i => E ∩ ({ω | f ω = i} ∩ A))) := by
    intro i j h
    apply Set.disjoint_left.mpr
    exact fun _ h₁ h₂ => h (h₁.2.1.symm.trans h₂.2.1)
  rw [← measureReal_iUnion_fintype dj (fun _ => ms _)]
  congr 2
  ext ω
  simp

theorem freq_total {I : Type} [Fintype I] {E : Set Ω} (h : 0 < μ.real E) (f : Ω → I) :
    ∑ i, freq μ E {ω | f ω = i} = 1 := by
  simpa only [Set.inter_univ,freq_top μ h] using freq_sum μ E Set.univ f

omit [Finite Ω] [MeasurableSingletonClass Ω] in
theorem freq_split (E A D : Set Ω) :
    freq μ E D * freq μ (E ∩ D) A = freq μ E (D ∩ A) := by
  unfold freq
  rw [← Set.inter_assoc]
  by_cases h : μ.real (E ∩ D) = 0
  · have t : μ.real ((E ∩ D) ∩ A) = 0 :=
      le_antisymm ((measureReal_mono Set.inter_subset_left).trans h.le) measureReal_nonneg
    rw [h,t,zero_div,zero_mul]
  field_simp

theorem freq_avg {I : Type} [Fintype I] (E A : Set Ω) (f : Ω → I) :
    ∑ i, freq μ E {ω | f ω = i} * freq μ (E ∩ {ω | f ω = i}) A = freq μ E A := by
  simp_rw [freq_split]
  exact freq_sum μ E A f

omit [Finite Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ] in
theorem freq_inter_pos {E A : Set Ω} (h : 0 < freq μ E A) : 0 < μ.real (E ∩ A) := by
  by_contra! hh
  rw [freq, le_antisymm hh measureReal_nonneg,zero_div] at h
  exact lt_irrefl _ h

omit [Finite Ω] [MeasurableSingletonClass Ω] in
theorem freq_log {E A : Set Ω} (h : 0 < freq μ E A) :
    Real.log (freq μ E A) = Real.log (μ.real (E ∩ A)) - Real.log (μ.real E) :=
  Real.log_div (freq_inter_pos μ h).ne'
    ((freq_inter_pos μ h).trans_le (measureReal_mono Set.inter_subset_left)).ne'

/-- Restrict a conditioning event by a larger event. The second term measures
    how much information the latter provides about the former. -/
noncomputable def score {J : Type} [Fintype J] (A : Set Ω) (Z : J → Set Ω)
    (α β : ℝ) (R : Set Ω) :=
  Real.log (μ.real (A ∩ R)) - Real.log (μ.real R) + α * Real.log (μ.real (A ∩ R)) +
    β * ∑ j, (freq μ (A ∩ R) (Z j))^2

theorem score_gain {J I : Type} [Fintype J] [Fintype I] (A : Set Ω) (Z : J → Set Ω)
    (α β : ℝ) (ha : 0 ≤ α) (hb : 0 < β) (R : Set Ω) (h : 0 < μ.real (A ∩ R))
    (f : Ω → I) (mx : ∀ i, 0 < μ.real (A ∩ (R ∩ {ω | f ω = i})) →
      score μ A Z α β (R ∩ {ω | f ω = i}) ≤ score μ A Z α β R) (i : I) :
    let D := {ω | f ω = i}
    let E := A ∩ R
    (freq μ E D - freq μ R D)^2 / 4 + β * (freq μ E D *
      ∑ j, (freq μ (E ∩ D) (Z j) - freq μ E (Z j))^2) ≤ α * Fintype.card I := by
  have rpos := h.trans_le (measureReal_mono Set.inter_subset_right)
  have ok (i) (hi : 0 < freq μ (A ∩ R) {ω | f ω = i}) :
      0 < freq μ R {ω | f ω = i} := by
    have hh := freq_inter_pos μ hi
    rw [Set.inter_assoc] at hh
    exact div_pos (hh.trans_le (measureReal_mono Set.inter_subset_right)) rpos
  refine pin_gain (fun i => freq μ (A ∩ R) {ω | f ω = i}) (fun i => freq μ R {ω | f ω = i})
    (fun j => freq μ (A ∩ R) (Z j))
    (fun i j => freq μ ((A ∩ R) ∩ {ω | f ω = i}) (Z j)) α β
    (fun _ => freq_pos ..) (fun _ => freq_pos ..)
    (freq_total μ h f) (freq_total μ rpos f) ok
    (fun j => freq_avg μ _ _ f) ha hb ?_ i
  intro t ht
  have hn := freq_inter_pos μ ht
  rw [Set.inter_assoc] at hn
  have hh := mx t hn
  unfold score at hh
  rw [freq_log μ ht,freq_log μ (ok t ht),Set.inter_assoc]
  linarith

end Fibre

namespace Fibre
open Finset
variable {Ω : Type} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Jensen for the two child frequencies. -/
theorem split_sq (E A D : Set Ω) (pe : 0 < μ.real E) (a : ℝ) :
    (freq μ E D - a)^2 ≤
    freq μ E A * (freq μ (E ∩ A) D - a)^2 +
    freq μ E Aᶜ * (freq μ (E ∩ Aᶜ) D - a)^2 := by
  have k := freq_compl μ pe A
  have s : freq μ E A * freq μ (E ∩ A) D +
      freq μ E Aᶜ * freq μ (E ∩ Aᶜ) D = freq μ E D := by
    rw [freq_split,freq_split,← freq_add μ E
      ((disjoint_compl_right (a := A)).mono Set.inter_subset_left Set.inter_subset_left),
      ← Set.union_inter_distrib_right,Set.union_compl_self,Set.univ_inter]
  have l := mul_nonneg (freq_pos μ E A)
    (sq_nonneg (freq μ (E ∩ A) D - freq μ E D))
  have r := mul_nonneg (freq_pos μ E Aᶜ)
    (sq_nonneg (freq μ (E ∩ Aᶜ) D - freq μ E D))
  rw [k] at s r ⊢
  linarith only [l,r,congrArg (fun x => x * a) s,
    congrArg (fun x => x * freq μ E D) s]

theorem info_step {E C : Set Ω} (pe : 0 < μ.real E) (h : E ⊆ C) (A : Set Ω) :
    (freq μ E A - freq μ C A)^2 +
    freq μ E A * (4 * (Real.log (μ.real (C ∩ A)) - Real.log (μ.real (E ∩ A)))) +
    freq μ E Aᶜ * (4 * (Real.log (μ.real (C ∩ Aᶜ)) - Real.log (μ.real (E ∩ Aᶜ)))) ≤
      4 * (Real.log (μ.real C) - Real.log (μ.real E)) := by
  have pc := pe.trans_le (measureReal_mono h)
  have step (B : Set Ω) :
      freq μ E B - freq μ C B + (freq μ E B - freq μ C B)^2 / 4 ≤
      freq μ E B * ((Real.log (μ.real (E ∩ B)) - Real.log (μ.real E)) -
        (Real.log (μ.real (C ∩ B)) - Real.log (μ.real C))) := by
    have k (q : 0 < freq μ E B) : 0 < freq μ C B :=
      div_pos ((freq_inter_pos μ q).trans_le (measureReal_mono
        (Set.inter_subset_inter h Set.Subset.rfl))) pc
    have t := log_loss (freq_pos μ E B) (freq_le μ E B) (freq_pos μ C B) (freq_le μ C B) k
    rcases (freq_pos μ E B).eq_or_lt with q|q
    · rw [← q, zero_mul] at t ⊢
      exact t
    rw [freq_log μ q, freq_log μ (k q)] at t
    exact t
  have j := step Aᶜ
  rw [freq_compl μ pe A,freq_compl μ pc A] at j
  rw [freq_compl μ pe A]
  linarith only [j, step A, sq_nonneg (freq μ E A - freq μ C A)]

variable {I : Type}
def Depends (D : Set Ω) (X : I → Set Ω) (s : Finset I) :=
  ∀ ω η, (∀ i ∈ s, ω ∈ X i ↔ η ∈ X i) → ω ∈ D → η ∈ D

set_option maxHeartbeats 800000 in
theorem info_sum (X : I → Set Ω) (s : Finset I)
    (one : ∀ i ∈ s, ∀ J ⊆ s, i ∉ J → ∀ D, Depends D X J →
      μ.real (D ∩ X i) = μ.real D * μ.real (X i)) (E : Set Ω) (pe : 0 < μ.real E) :
    ∑ i ∈ s, (freq μ E (X i) - μ.real (X i))^2 ≤ -4 * Real.log (μ.real E) := by
  have aux (t : Finset I) (st : t ⊆ s) (C : Set Ω) (dc : Depends C X (s \ t))
      (F : Set Ω) (sub : F ⊆ C) (pf : 0 < μ.real F) :
      ∑ i ∈ t, (freq μ F (X i) - μ.real (X i))^2 ≤
        4 * (Real.log (μ.real C) - Real.log (μ.real F)) := by
    induction t using Finset.induction_on generalizing C F with
    | empty =>
      rw [sum_empty]
      exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.log_le_log pf (measureReal_mono sub)))
    | @insert i t hi ih =>
      have pc := pf.trans_le (measureReal_mono sub)
      have st' : t ⊆ s := subset_trans (subset_insert i t) st
      have part (B : Set Ω) (ht : B = X i ∨ B = (X i)ᶜ) :
          freq μ F B * (∑ j ∈ t, (freq μ (F ∩ B) (X j) - μ.real (X j))^2) ≤
          freq μ F B * (4 * (Real.log (μ.real (C ∩ B)) - Real.log (μ.real (F ∩ B)))) := by
        rcases (freq_pos μ F B).eq_or_lt with k|k
        · rw [← k,zero_mul,zero_mul]
        apply mul_le_mul_of_nonneg_left _ k.le
        refine ih st' _ ?_ _ (Set.inter_subset_inter sub Set.Subset.rfl) (freq_inter_pos μ k)
        intro ω η eq h
        refine ⟨dc ω η (fun j hj => eq j (mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,fun k => (mem_sdiff.mp hj).2 (mem_insert_of_mem k)⟩)) h.1,?_⟩
        have g := eq i (mem_sdiff.mpr ⟨st (mem_insert_self ..),hi⟩)
        rcases ht with rfl|rfl
        · exact g.mp h.2
        · exact fun a => h.2 (g.mpr a)
      have h := info_step μ pf sub (X i)
      have eq : freq μ C (X i) = μ.real (X i) := by
        rw [freq,one i (st (mem_insert_self ..)) _ sdiff_subset
          (fun k => (mem_sdiff.mp k).2 (mem_insert_self ..)) _ dc]
        exact mul_div_cancel_left₀ _ pc.ne'
      rw [eq] at h
      have l := sum_le_sum (s := t) (fun j _ => split_sq μ F (X i) (X j) pf (μ.real (X j)))
      rw [sum_add_distrib,← mul_sum,← mul_sum] at l
      rw [sum_insert hi]
      linarith only [l,h,part (X i) (Or.inl rfl),part (X i)ᶜ (Or.inr rfl)]
  have h := aux s (by rfl) Set.univ (fun _ _ _ _ => Set.mem_univ _) E (Set.subset_univ _) pe
  rw [probReal_univ,Real.log_one,zero_sub,mul_neg,← neg_mul] at h
  exact h

end Fibre

namespace Fibre
open Finset
variable {Ω : Type} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Events observable from the two disjoint parts of a configuration. -/
structure Sides (μ : Measure Ω) where
  L : Set (Set Ω)
  R : Set (Set Ω)
  lu : Set.univ ∈ L
  ru : Set.univ ∈ R
  lc : ∀ {A}, A ∈ L → Aᶜ ∈ L
  rc : ∀ {A}, A ∈ R → Aᶜ ∈ R
  li : ∀ {A B}, A ∈ L → B ∈ L → A ∩ B ∈ L
  ri : ∀ {A B}, A ∈ R → B ∈ R → A ∩ B ∈ R
  indep : ∀ A ∈ L, ∀ B ∈ R, μ.real (A ∩ B) = μ.real A * μ.real B

variable {μ} (S : Sides μ)
def Sides.Rect (D : Set Ω) : Prop :=
  ∃ U ∈ S.L, ∃ V ∈ S.R, D = U ∩ V

omit [Finite Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ] in
theorem Sides.both {D H : Set Ω} (d : S.Rect D) (h : S.Rect H) : S.Rect (D ∩ H) := by
  obtain ⟨U,u,V,v,rfl⟩ := d
  obtain ⟨X,x,Y,y,rfl⟩ := h
  exact ⟨_,S.li u x,_,S.ri v y,by ext; simp; tauto⟩

omit [Finite Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ] in
theorem Sides.mul {D U V : Set Ω} (d : S.Rect D) (u : U ∈ S.L) (v : V ∈ S.R) :
    freq μ D (U ∩ V) = freq μ D U * freq μ D V := by
  obtain ⟨X,x,Y,y,rfl⟩ := d
  unfold freq
  rw [show X ∩ Y ∩ (U ∩ V) = (X ∩ U) ∩ (Y ∩ V) by ext; simp; tauto,
    show X ∩ Y ∩ U = (X ∩ U) ∩ Y by ext; simp; tauto,
    show X ∩ Y ∩ V = X ∩ (Y ∩ V) from Set.inter_assoc ..,
    S.indep _ (S.li x u) _ (S.ri y v),S.indep _ x _ y,
    S.indep _ (S.li x u) _ y,S.indep _ x _ (S.ri y v)]
  by_cases h : μ.real X * μ.real Y = 0
  · simp [h]
  obtain ⟨p,q⟩ := mul_ne_zero_iff.mp h
  field_simp

def Sides.Obs (D : Set Ω) := D ∈ S.L ∨ D ∈ S.R

omit [Finite Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ] in
theorem Sides.obs_rect {D : Set Ω} (d : S.Obs D) : S.Rect D := by
  rcases d with d|d
  · exact ⟨_,d,_,S.ru,(Set.inter_univ _).symm⟩
  exact ⟨_,S.lu,_,d,(Set.univ_inter _).symm⟩

omit [Finite Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ] in
theorem Sides.dec {D : Set Ω} (d : S.Obs D) (b : Bool) :
    S.Rect {ω | decide (ω ∈ D) = b} := by
  cases b
  · rw [show {ω | decide (ω ∈ D) = false} = Dᶜ by ext; simp]
    exact S.obs_rect (d.imp (fun h => S.lc h) (fun h => S.rc h))
  simpa using S.obs_rect d

variable {J : Type} [Fintype J] {Z : J → Set Ω} {A D : Set Ω} {α β : ℝ}

structure Pinned (S : Sides μ) (A : Set Ω) (Z : J → Set Ω) (α β : ℝ) (D : Set Ω) : Prop where
  pos : 0 < μ.real (A ∩ D)
  rect : S.Rect D
  best : ∀ H, S.Rect H → 0 < μ.real (A ∩ H) →
    score μ A Z α β H ≤ score μ A Z α β D

omit [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ] in
theorem pin_exists (A : Set Ω) (pa : 0 < μ.real A) (Z : J → Set Ω) (α β : ℝ) :
    ∃ D, Pinned S A Z α β D := by
  let T := {D : Set Ω | S.Rect D ∧ 0 < μ.real (A ∩ D)}
  have top : Set.univ ∈ T := by
    exact ⟨⟨_,S.lu,_,S.ru,(Set.inter_univ _).symm⟩,by simpa⟩
  obtain ⟨D,hD,hh⟩ := (Set.toFinite T).toFinset.exists_max_image
    (score μ A Z α β) ⟨Set.univ,by simpa using top⟩
  have hd : D ∈ T := by simpa using hD
  exact ⟨D,hd.2,hd.1,fun H u v => hh H (by simpa using (show H ∈ T from ⟨u,v⟩))⟩

variable {S}
omit [Finite Ω] [MeasurableSingletonClass Ω] in
theorem Pinned.cost (P : Pinned S A Z α β D) (hb : 0 < β) :
    (1+α)*Real.log (μ.real A) ≤ α * Real.log (μ.real (A ∩ D)) + β * Fintype.card J := by
  have a := P.pos.trans_le (measureReal_mono Set.inter_subset_left)
  have b := P.pos.trans_le (measureReal_mono Set.inter_subset_right)
  have mx := P.best Set.univ ⟨_,S.lu,_,S.ru,(Set.inter_univ _).symm⟩ (by simpa)
  unfold score at mx
  rw [Set.inter_univ,probReal_univ,Real.log_one] at mx
  have sm : ∑ j, (freq μ (A ∩ D) (Z j))^2 ≤ (Fintype.card J : ℝ) := by
    calc
      _ ≤ ∑ _ : J, (1:ℝ) := sum_le_sum fun j _ => by
        nlinarith [freq_pos μ (A ∩ D) (Z j),freq_le μ (A ∩ D) (Z j)]
      _ = _ := by simp
  have lh := Real.log_le_log P.pos (measureReal_mono Set.inter_subset_right)
  linarith only [mx,lh,mul_le_mul_of_nonneg_left sm hb.le,
    mul_nonneg hb.le (show 0 ≤ ∑ j, (freq μ A (Z j))^2 by positivity)]

theorem Pinned.part (P : Pinned S A Z α β D) (ha : 0 < α) (hb : 0 < β)
    {I : Type} [Fintype I] (f : Ω → I) (hf : ∀ i, S.Rect {ω | f ω = i}) (i : I) :
    let H := {ω | f ω = i}
    let E := A ∩ D
    (freq μ E H - freq μ D H)^2 / 4 + β * (freq μ E H *
      ∑ j, (freq μ (E ∩ H) (Z j) - freq μ E (Z j))^2) ≤ α * Fintype.card I :=
  score_gain μ A Z α β ha.le hb D P.pos f
    (fun t h => P.best _ (S.both P.rect (hf t)) h) i

theorem Pinned.single (P : Pinned S A Z α β D) (ha : 0 < α) (hb : 0 < β)
    {H : Set Ω} (h : S.Obs H) :
    |freq μ (A ∩ D) H - freq μ D H| ≤ 4*Real.sqrt α ∧
    β * ∑ j, (freq μ (A ∩ D) (H ∩ Z j) - freq μ (A ∩ D) H * freq μ (A ∩ D) (Z j))^2 ≤
      α * 2 := by
  have g := P.part ha hb (fun ω => decide (ω ∈ H)) (S.dec h) true
  simp only [decide_eq_true_eq,Set.ofPred_mem_eq,Fintype.card_bool,Nat.cast_ofNat] at g
  have h0 := freq_pos μ (A ∩ D) H
  have h1 := freq_le μ (A ∩ D) H
  let T := ∑ j, (freq μ ((A ∩ D) ∩ H) (Z j) - freq μ (A ∩ D) (Z j))^2
  have t0 : 0 ≤ T := by unfold T; positivity
  constructor
  · nlinarith only [g,mul_nonneg hb.le (mul_nonneg h0 t0),sq_abs
      (freq μ (A ∩ D) H - freq μ D H),Real.sq_sqrt ha.le,Real.sqrt_nonneg α,ha,
      abs_nonneg (freq μ (A ∩ D) H - freq μ D H)]
  calc
    _ = β * ((freq μ (A ∩ D) H)^2 * T) := by
      unfold T
      rw [mul_sum (s := univ) (a := (freq μ (A ∩ D) H)^2)]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [← freq_split, ← mul_sub,mul_pow]
    _ ≤ β * (freq μ (A ∩ D) H * T) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by nlinarith) t0) hb.le
    _ ≤ _ := by
      unfold T
      exact (le_add_of_nonneg_left (by positivity)).trans g

theorem Pinned.cross (P : Pinned S A Z α β D) (ha : 0 < α) (hb : 0 < β)
    {U V : Set Ω} (u : U ∈ S.L) (v : V ∈ S.R) :
    |freq μ (A ∩ D) (U ∩ V) - freq μ (A ∩ D) U * freq μ (A ∩ D) V| ≤ 12*Real.sqrt α := by
  let f := fun ω => (decide (ω ∈ U),decide (ω ∈ V))
  have hf (i : Bool × Bool) : S.Rect {ω | f ω = i} := by
    rw [show {ω | f ω = i} = {ω | decide (ω ∈ U) = i.1} ∩ {ω | decide (ω ∈ V) = i.2} by
      ext; simp [f,Prod.ext_iff]]
    exact S.both (S.dec (Or.inl u) _) (S.dec (Or.inr v) _)
  have g := P.part ha hb f hf (true,true)
  rw [show {ω | f ω = (true,true)} = U ∩ V by ext; simp [f],
    Fintype.card_prod,Fintype.card_bool] at g
  push_cast at g
  have q : |freq μ (A ∩ D) (U ∩ V) - freq μ D (U ∩ V)| ≤ 4*Real.sqrt α := by
    have p := freq_pos μ (A ∩ D) (U ∩ V)
    have t : 0 ≤ β * (freq μ (A ∩ D) (U ∩ V) *
        ∑ j, (freq μ ((A ∩ D) ∩ (U ∩ V)) (Z j) - freq μ (A ∩ D) (Z j))^2) := by positivity
    nlinarith only [g,t,sq_abs (freq μ (A ∩ D) (U ∩ V) - freq μ D (U ∩ V)),
      Real.sq_sqrt ha.le, Real.sqrt_nonneg α,abs_nonneg
        (freq μ (A ∩ D) (U ∩ V) - freq μ D (U ∩ V))]
  rw [S.mul P.rect u v] at q
  have x := abs_le.mp (P.single ha hb (Or.inl u)).1
  have y := abs_le.mp (P.single ha hb (Or.inr v)).1
  obtain ⟨l,r⟩ := abs_le.mp q
  have d := freq_pos μ D V
  have e := freq_pos μ (A ∩ D) U
  have l1 := mul_le_mul_of_nonneg_left (freq_le μ D V) (show 0 ≤ 4*Real.sqrt α by positivity)
  have l2 := mul_le_mul_of_nonneg_left (freq_le μ (A ∩ D) U) (show 0 ≤ 4*Real.sqrt α by positivity)
  apply abs_le.mpr
  constructor
  · linarith only [l,l1,l2,mul_le_mul_of_nonneg_right x.2 d,mul_le_mul_of_nonneg_right y.2 e]
  · linarith only [r,l1,l2,mul_le_mul_of_nonneg_right x.1 d,mul_le_mul_of_nonneg_right y.1 e]

end Fibre

namespace Fibre
open Finset
variable {Ω : Type} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {J : Type} [Fintype J]
  {Z : J → Set Ω} {A D : Set Ω} {α β : ℝ} {S : Sides μ}

structure Colors (Ω : Type) where
  a : Set Ω
  b : Set Ω
  disj : Disjoint a b

noncomputable def Colors.mass (X : Colors Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Set Ω) : Mass :=
  ⟨freq μ E X.a, freq μ E X.b,freq_pos ..,freq_pos ..,by
    rw [← freq_add μ E X.disj]
    exact freq_le ..⟩

def Colors.same (X Y : Colors Ω) := (X.a ∩ Y.a) ∪ (X.b ∩ Y.b)

theorem Colors.sum (X Y : Colors Ω) (E : Set Ω) :
    freq μ E (X.same Y) = freq μ E (X.a ∩ Y.a) + freq μ E (X.b ∩ Y.b) :=
  freq_add μ E (X.disj.mono Set.inter_subset_left Set.inter_subset_left)

noncomputable def dev (μ : Measure Ω) [IsProbabilityMeasure μ] (E U V : Set Ω) :=
  freq μ E (U ∩ V) - freq μ E U * freq μ E V

/-- Only the small components and the two covariances can lower the inferred
    horizontal scalar product from the marginal. -/
theorem horizontal {E B F : Set Ω} {X Y : Colors Ω} {t : ℝ}
    (p : c + 3*t < freq μ E B)
    (imp : ∀ ω ∈ E, ω ∈ B → ω ∈ F ∨ ω ∈ X.same Y)
    (low : freq μ E F ≤ t) (s : dev μ E X.a Y.a ≤ t) (d : dev μ E X.b Y.b ≤ t) :
    c < (X.mass μ E).dot (Y.mass μ E) := by
  have g := freq_mono' μ (A := B) (D := F ∪ X.same Y) imp
  have k : freq μ E (F ∪ X.same Y) ≤ freq μ E F + freq μ E (X.same Y) := by
    unfold freq
    rw [Set.inter_union_distrib_left,← add_div]
    exact div_le_div_of_nonneg_right (measureReal_union_le _ _) measureReal_nonneg
  rw [Colors.sum] at k
  unfold dev at s d
  change c < freq μ E X.a * freq μ E Y.a + freq μ E X.b * freq μ E Y.b
  linarith

theorem vertical (P : Pinned S A Z α β D) (ha : 0 < α) (hb : 0 < β)
    {B : Set Ω} {X Y : Colors Ω} {t : ℝ} (small : 12 * Real.sqrt α ≤ t)
    (p : c + 3*t < freq μ (A ∩ D) B)
    (imp : ∀ ω ∈ A ∩ D, ω ∈ X.same Y → ω ∉ B)
    (u : X.a ∈ S.L) (v : Y.a ∈ S.R) (i : X.b ∈ S.L) (j : Y.b ∈ S.R) :
    (X.mass μ (A ∩ D)).dot (Y.mass μ (A ∩ D)) ≤ 1 - c := by
  have f := freq_mono' μ (A := X.same Y) (D := Bᶜ) imp
  rw [Colors.sum,freq_compl μ P.pos B] at f
  have h := (abs_le.mp (P.cross ha hb u v)).1
  have k := (abs_le.mp (P.cross ha hb i j)).1
  change freq μ (A ∩ D) X.a * freq μ (A ∩ D) Y.a +
    freq μ (A ∩ D) X.b * freq μ (A ∩ D) Y.b ≤ 1 - c
  linarith [Real.sqrt_nonneg α]

theorem Mass.orient {x y : Mass} (hb : x.b ≤ 1/2) (e : c < x.dot y) : x.b ≤ x.a := by
  by_contra! h
  unfold Mass.dot at e
  have u := mul_le_mul_of_nonneg_right h.le y.left
  have v := mul_le_mul_of_nonneg_left y.total x.right
  linarith [cb.1]

/-- A large positive covariance of a horizontal pair can occur for only
    a bounded number of queried endpoints per vertex. -/
theorem Pinned.variance (P : Pinned S A Z α β D) (ha : 0 < α) (hb : 0 < β)
    {U : Set Ω} (h : S.Obs U) :
    β * ∑ j, (dev μ (A ∩ D) (Z j) U)^2 ≤ α*2 := by
  have eq (j) : dev μ (A ∩ D) (Z j) U =
      freq μ (A ∩ D) (U ∩ Z j) - freq μ (A ∩ D) U * freq μ (A ∩ D) (Z j) := by
    rw [dev,Set.inter_comm (Z j) U,mul_comm]
  simp_rw [eq]
  exact (P.single ha hb h).2

end Fibre

namespace Fibre
open Finset

abbrev V (n : ℕ) := Fin n → Bool
variable {n : ℕ}

def flipAt (i : Fin n) (x : V n) : V n := fun j => if j = i then !(x j) else x j

theorem invol (i : Fin n) (x : V n) : flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i <;> simp [flipAt,h]

theorem move_inj (i : Fin n) : Function.Injective (flipAt i) :=
  (show Function.Involutive (flipAt i) from invol i).injective

theorem move_ne (i : Fin n) (x : V n) : x ≠ flipAt i x := by
  intro h
  have g := congrFun h i
  simp [flipAt] at g

theorem flip_inj (x : V n) : Function.Injective (fun i => flipAt i x) := by
  intro i j e
  by_contra h
  have k := congrFun e i
  simp [flipAt,h] at k

theorem moves (i j : Fin n) (x : V n) :
    flipAt i (flipAt j x) = flipAt j (flipAt i x) := by
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp only [flipAt,if_pos,hi,hj] <;> split_ifs <;> simp_all

def Q (n : ℕ) : SimpleGraph (V n) :=
  SimpleGraph.fromRel fun x y => ∃ i, flipAt i x = y

theorem step (i : Fin n) (x : V n) : (Q n).Adj x (flipAt i x) :=
  ⟨move_ne i x, Or.inl ⟨i,rfl⟩⟩

theorem adj_dir {x y : V n} (e : (Q n).Adj x y) : ∃ i, flipAt i x = y := by
  rcases e.2 with h|⟨i,rfl⟩
  · exact h
  exact ⟨i,invol i _⟩

def edge (x : V n) (i : Fin n) : (Q n).edgeSet :=
  ⟨s(x,flipAt i x),(Q n).mem_edgeSet.mpr (step i x)⟩

theorem edge_on (x : V n) (i : Fin n) {ω : Configuration (Q n)} (h : ω (edge x i) = true) :
    (openGraph (Q n) ω).Adj x (flipAt i x) :=
  (fromEdgeSet_adj _).mpr ⟨⟨edge x i,h,rfl⟩, move_ne i x⟩

theorem flip_hd (x : V n) (i : Fin n) : hammingDist x (flipAt i x) = 1 := by
  have he : (univ.filter fun j => x j ≠ flipAt i x j) = {i} := by
    ext j
    by_cases h : j = i <;> simp [flipAt,h]
  unfold hammingDist
  rw [he,card_singleton]

def prepend (b : Bool) (x : V n) : V (n+1) := Fin.cons b x

theorem flip_pre (b : Bool) (x : V n) :
    flipAt 0 (prepend b x) = prepend (!b) x := by
  funext j
  cases j using Fin.cases <;> simp [flipAt,prepend]

theorem flip_tail (b : Bool) (x : V n) (i : Fin n) :
    flipAt i.succ (prepend b x) = prepend b (flipAt i x) := by
  funext j
  cases j using Fin.cases <;> simp [flipAt,prepend,Ne.symm (Fin.succ_ne_zero i)]

def splitCube (n : ℕ) : V (n+1) ≃ (Bool × V n) := (Fin.consEquiv (fun _ => Bool)).symm

theorem split_pre (b : Bool) (x : V n) : splitCube n (prepend b x) = (b,x) :=
  (splitCube n).apply_symm_apply (b,x)

def pairQ (n : ℕ) := (⊤ : SimpleGraph Bool) □
  (SimpleGraph.fromRel (fun x y : V n => hammingDist x y = 1))

def cubeMap (n : ℕ) : Q (n+1) →g pairQ n :=
  ⟨splitCube n,by
    intro x y h
    obtain ⟨i,rfl⟩ := adj_dir h
    obtain ⟨⟨b,z⟩,rfl⟩ := (splitCube n).symm.surjective x
    change (pairQ n).Adj (splitCube n (prepend b z)) (splitCube n (flipAt i (prepend b z)))
    cases i using Fin.cases with
    | zero =>
      rw [flip_pre,split_pre,split_pre]
      exact Or.inl ⟨by cases b <;> simp,rfl⟩
    | succ j =>
      rw [flip_tail,split_pre,split_pre]
      exact Or.inr ⟨⟨move_ne j z, Or.inl (flip_hd z j)⟩,rfl⟩⟩

noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0

theorem ind_pos (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> norm_num
theorem ind_le (p : Prop) : ind p ≤ 1 := by unfold ind; split <;> norm_num
theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · simp [ind,hp,h hp]
  simpa [ind,hp] using ind_pos q

noncomputable def vol (A : V n → Prop) : ℝ := (∑ x, ind (A x)) / (2:ℝ)^n

theorem volume (A : V n → Prop) :
    vol A = ((univ.filter A).card : ℝ) / (2:ℝ)^n := by
  simp [vol,ind]

theorem vol_succ (A : V (n+1) → Prop) :
    vol A = (vol (fun x => A (prepend false x)) + vol (fun x => A (prepend true x))) / 2 := by
  unfold vol
  rw [← (splitCube n).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, pow_succ]
  change ((∑ x, ind (A (prepend true x))) + ∑ x, ind (A (prepend false x))) / _ = _
  ring

theorem vol_mono {A B : V n → Prop} (h : ∀ x, A x → B x) : vol A ≤ vol B :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => ind_mono (h i)) (by positivity)

theorem vol_ge (A : V n → Prop) : 0 ≤ vol A :=
  div_nonneg (sum_nonneg fun x _ => ind_pos _) (by positivity)

theorem vol_compl (A : V n → Prop) : vol (fun x => ¬ A x) = 1 - vol A := by
  have he (x) : ind (¬ A x) = 1 - ind (A x) := by by_cases k : A x <;> simp [ind,k]
  unfold vol
  simp_rw [he,sum_sub_distrib]
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,V,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,sub_div,div_self (by positivity : (2:ℝ)^n ≠ 0)]

theorem vol_cover {A B D : V n → Prop} (h : ∀ x, A x → B x ∨ D x) :
    vol A ≤ vol B + vol D := by
  unfold vol
  rw [← add_div,← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
  intro x _
  by_cases a : A x
  · rcases h x a with b|d
    · exact (ind_mono (fun _ => b)).trans (le_add_of_nonneg_right (ind_pos _))
    · exact (ind_mono (fun _ => d)).trans (le_add_of_nonneg_left (ind_pos _))
  simpa only [ind,if_neg a] using add_nonneg (ind_pos (B x)) (ind_pos (D x))

theorem iso_step {a b d e t u : ℝ} (dn : 0 ≤ d) (en : 0 ≤ e)
    (tn : 0 ≤ t) (un : 0 ≤ u) (tu : t ≤ u) (eq : u^2 = t^2+1)
    (l : a*(1-a) ≤ t*d) (r : b*(1-b) ≤ t*e)
    (ab : a ≤ b+e) (ba : b ≤ a+d) :
    ((a+b)/2)*(1-(a+b)/2) ≤ u*((d+e)/2) := by
  by_cases h : 1 ≤ 2*u*(d+e)
  · nlinarith [sq_nonneg (a+b-1)]
  have z : d+e ≤ 2*(u-t) := by
    by_contra! k
    nlinarith [mul_nonneg (show 0 ≤ u+t by linarith) (show 0 ≤ d+e-2*(u-t) by linarith),
      mul_nonneg (show 0 ≤ d+e by linarith) (show 0 ≤ u-t by linarith)]
  have v : (a-b)^2 ≤ (d+e)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ d+e-(a-b) by linarith) (show 0 ≤ d+e+(a-b) by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left z (show 0 ≤ d+e by linarith)]

/-- An elementary vertex separator estimate, proved by taking two slices. -/
theorem separator (A D : V n → Prop)
    (boundary : ∀ x i, A x → ¬ A (flipAt i x) → D (flipAt i x)) :
    vol A * (1 - vol A) ≤ Real.sqrt n * vol D := by
  induction n with
  | zero =>
    have h (S : V 0 → Prop) : vol S = ind (S (fun _ => false)) := by
      simp [vol]
      exact congrArg (fun z => ind (S z)) (Subsingleton.elim _ _)
    rw [h,Nat.cast_zero,Real.sqrt_zero,zero_mul]
    unfold ind
    split <;> norm_num
  | succ n ih =>
    have sub (b : Bool) :
        vol (fun x => A (prepend b x)) * (1 - vol (fun x => A (prepend b x))) ≤
        Real.sqrt n * vol (fun x => D (prepend b x)) := by
      apply ih
      intro x i hx h
      simpa [flip_tail] using boundary (prepend b x) i.succ hx (by simpa [flip_tail] using h)
    have along (b : Bool) :
        vol (fun x => A (prepend b x)) ≤
        vol (fun x => A (prepend (!b) x)) + vol (fun x => D (prepend (!b) x)) := by
      apply vol_cover
      intro x h
      by_cases k : A (prepend (!b) x)
      · exact Or.inl k
      exact Or.inr (by simpa [flip_pre] using boundary (prepend b x) 0 h (by simpa [flip_pre] using k))
    rw [vol_succ A,vol_succ D]
    exact iso_step (vol_ge _) (vol_ge _) (by positivity) (by positivity)
      (Real.sqrt_le_sqrt (by simp)) (by rw [Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity),Nat.cast_succ]) (sub false) (sub true) (along false) (along true)

end Fibre

namespace Fibre
open Finset
variable {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

noncomputable def mean (E : Set Ω) (f : Ω → ℝ) :=
  ∑ ω, freq μ E {ω} * f ω

theorem sum_pt {E : Set Ω} (pe : 0 < μ.real E) : ∑ ω, freq μ E {ω} = 1 :=
  freq_total μ pe id

theorem mean_const {E : Set Ω} (pe : 0 < μ.real E) (a : ℝ) :
    mean μ E (fun _ => a) = a := by rw [mean,← sum_mul,sum_pt μ pe,one_mul]

theorem mean_ind (E B : Set Ω) : mean μ E (fun ω => ind (ω ∈ B)) = freq μ E B := by
  rw [mean,← freq_sum μ E B id]
  refine sum_congr rfl fun x _ => ?_
  change freq μ E {x} * ind (x ∈ B) = freq μ E ({x} ∩ B)
  by_cases h : x ∈ B
  · rw [Set.inter_eq_self_of_subset_left (Set.singleton_subset_iff.mpr h)]
    simp [ind,h]
  rw [Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_left.mpr h)]
  simp [ind,h,freq]

theorem mean_pred (E : Set Ω) (B : Ω → Prop) :
    mean μ E (fun ω => ind (B ω)) = freq μ E {ω | B ω} :=
  mean_ind μ E {ω | B ω}

omit [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ] in
theorem mean_add (E : Set Ω) (f g : Ω → ℝ) :
    mean μ E (fun ω => f ω + g ω) = mean μ E f + mean μ E g := by
  simp only [mean,mul_add,sum_add_distrib]

omit [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ] in
theorem mean_smul (E : Set Ω) (a : ℝ) (f : Ω → ℝ) :
    mean μ E (fun ω => a * f ω) = a * mean μ E f := by
  unfold mean
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

omit [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ] in
theorem mean_sum (E : Set Ω) {I : Type} (s : Finset I) (f : Ω → I → ℝ) :
    mean μ E (fun ω => ∑ i ∈ s, f ω i) = ∑ i ∈ s, mean μ E (fun ω => f ω i) := by
  simp only [mean,mul_sum]
  rw [sum_comm]

omit [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ] in
theorem mean_mono {E : Set Ω} {f g : Ω → ℝ} (h : ∀ ω ∈ E, f ω ≤ g ω) :
    mean μ E f ≤ mean μ E g := by
  apply sum_le_sum
  intro ω _
  by_cases ho : ω ∈ E
  · exact mul_le_mul_of_nonneg_left (h ω ho) (freq_pos ..)
  have k : freq μ E {ω} = 0 := by
    rw [freq, Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_right.mpr ho)]
    simp
  rw [k,zero_mul,zero_mul]

theorem mean_le {E : Set Ω} {f : Ω → ℝ} {a : ℝ} (pe : 0 < μ.real E)
    (h : ∀ ω ∈ E, f ω ≤ a) : mean μ E f ≤ a :=
  (mean_mono μ (g := fun _ => a) h).trans_eq (mean_const μ pe a)

theorem large_cell {I : Type} [Fintype I] (E : Set Ω) (pe : 0 < μ.real E) (f : Ω → I) :
    ∃ i, 0 < μ.real (E ∩ {ω | f ω = i}) ∧
    Real.log (μ.real E) ≤ Real.log (μ.real (E ∩ {ω | f ω = i})) + Real.log (Fintype.card I) := by
  have hi : Nonempty I := by
    by_contra! h
    have k := freq_total μ pe f
    simp at k
  obtain ⟨i,_,h⟩ := univ.exists_max_image (fun i => freq μ E {ω | f ω = i}) univ_nonempty
  have u := sum_le_sum h
  rw [freq_total μ pe f,sum_const,card_univ,nsmul_eq_mul] at u
  have k := (le_div_iff₀ pe).mp (show 1 ≤ (Fintype.card I : ℝ) *
      μ.real (E ∩ {ω | f ω = i}) / μ.real E by rw [mul_div_assoc];exact u)
  rw [one_mul,mul_comm] at k
  have v := pe.trans_le k
  have l : 0 < μ.real (E ∩ {ω | f ω = i}) := pos_of_mul_pos_left v (by positivity)
  refine ⟨i,l,?_⟩
  rw [← Real.log_mul l.ne' (by positivity)]
  exact Real.log_le_log pe k

end Fibre

namespace Fibre
open Finset Real

variable {W : Type} [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q]

def takeZero (f : W → Fin q) := univ.filter (fun w => f w = 0)

theorem sample_exp (S : Finset W) (t : ℝ) :
    (∑ f : W → Fin q, Real.exp (t * ((S ∩ takeZero f).card : ℝ))) =
      ∏ w : W, ((q:ℝ) + if w ∈ S then Real.exp t - 1 else 0) := by
  let g := fun (w : W) (j : Fin q) => if w ∈ S ∧ j = 0 then Real.exp t else 1
  have k (f : W → Fin q) : Real.exp (t * ((S ∩ takeZero f).card : ℝ)) =
      ∏ w : W, g w (f w) := by
    have h : (univ.filter fun w => w ∈ S ∧ f w = 0) = S ∩ takeZero f := by
      ext; simp [takeZero]
    unfold g
    rw [← prod_filter,h,prod_const, ← Real.exp_nat_mul,mul_comm]
  have l (w : W) : ∑ j : Fin q, g w j = (q:ℝ) + if w ∈ S then Real.exp t - 1 else 0 := by
    have z (j : Fin q) : g w j = 1 + if j = 0 then
        (if w ∈ S then Real.exp t - 1 else 0) else 0 := by
      by_cases d : w ∈ S <;> by_cases e : j = 0 <;> simp [g,d,e]
    simp [z,sum_add_distrib]
  simp_rw [k,← l]
  exact (Fintype.prod_sum g).symm

theorem sample_mgf (S : Finset W) {t : ℝ} (h : |t| ≤ 1) :
    (∑ f : W → Fin q, Real.exp (t * ((S ∩ takeZero f).card : ℝ))) ≤
      (Fintype.card (W → Fin q) : ℝ) * Real.exp ((S.card : ℝ) * ((t + t^2) / q)) := by
  have hq : (1:ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq' : (0:ℝ) < q := by linarith
  rw [sample_exp,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  let g (w : W) := if w ∈ S then (t+t^2)/(q:ℝ) else 0
  have sum : ∑ w : W, g w = (S.card:ℝ)*((t+t^2)/q) := by simp [g]
  rw [← sum, Real.exp_sum, ← card_univ, ← prod_const, ← prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro i _
    split <;> linarith [Real.exp_pos t]
  intro w _
  by_cases k : w ∈ S
  · simp only [if_pos k,g]
    have f := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((t+t^2)/(q:ℝ))) hq'.le
    rw [mul_add,mul_div_cancel₀ _ hq'.ne'] at f
    linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le h)).2]
  simp [g,k]

theorem sample_tail (S : Finset W) (n : ℕ) (sn : S.card ≤ n)
    (scale : (q:ℝ) ≤ Real.exp ((n:ℝ)/(40000*q))) :
    (∑ f : W → Fin q, ind ((n:ℝ)/100 <
      |(q:ℝ) * ((S ∩ takeZero f).card : ℝ) - S.card|)) ≤
      (Fintype.card (W → Fin q) : ℝ) * 2 / q := by
  have hq : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have le : (S.card:ℝ) ≤ n := by exact_mod_cast sn
  let d := fun f : W → Fin q => (q:ℝ) * ((S ∩ takeZero f).card : ℝ) - S.card
  let z := fun (t : ℝ) (f : W → Fin q) => Real.exp ((t*d f - (n:ℝ)/20000)/q)
  have bound (t : ℝ) (ht : t^2 = 1/40000) :
      ∑ f : W → Fin q, z t f ≤ (Fintype.card (W → Fin q) : ℝ)/q := by
    have e (f : W → Fin q) :
        z t f = Real.exp (t * ((S ∩ takeZero f).card : ℝ)) *
          Real.exp ((-t*S.card - (n:ℝ)/20000)/q) := by
      rw [← Real.exp_add]
      unfold z d
      congr 1
      field_simp
      ring
    simp_rw [e]
    rw [← sum_mul]
    apply (mul_le_mul_of_nonneg_right (sample_mgf (q := q) S (t := t)
      (by nlinarith [sq_abs t])) (Real.exp_pos _).le).trans
    rw [mul_assoc,← Real.exp_add,div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (Real.exp_le_exp.mpr (show _ ≤ -((n:ℝ)/(40000*q)) by
      field_simp
      linarith [congrArg (fun z : ℝ => z * S.card) ht])).trans
    rw [Real.exp_neg]
    exact inv_anti₀ hq scale
  have pt (f : W → Fin q) :
      ind ((n:ℝ)/100 < |d f|) ≤ z (1/200) f + z (-1/200) f := by
    unfold ind z
    split
    next k =>
      rcases lt_abs.mp k with k|k
      · exact (Real.one_le_exp_iff.mpr (div_nonneg (by linarith) hq.le)).trans
          (le_add_of_nonneg_right (Real.exp_pos _).le)
      · exact (Real.one_le_exp_iff.mpr (div_nonneg (by linarith) hq.le)).trans
          (le_add_of_nonneg_left (Real.exp_pos _).le)
    positivity
  apply (sum_le_sum (s := univ) (fun i _ => pt i)).trans
  rw [sum_add_distrib]
  exact (add_le_add (bound _ (by norm_num)) (bound _ (by norm_num))).trans_eq (by ring)

end Fibre

namespace Fibre
open Finset Real

abbrev Label := Fin 8

theorem ind_sum {I : Type} (U : Finset I) (P : I → Prop) [DecidablePred P] :
    (∑ i ∈ U, ind (P i)) = ((U.filter P).card : ℝ) := by
  have e (i) : ind (P i) = if P i then (1:ℝ) else 0 := by
    by_cases k : P i <;> simp [ind,k]
  simp_rw [e]
  rw [← sum_filter]
  simp
variable {n q : ℕ} [NeZero q]

def hue (F : V n → Label) (x : V n) (a : Label) :=
  (univ.filter (fun i => F (flipAt i x) = a)).image (fun i => flipAt i x)

theorem hue_count (F : V n → Label) (x : V n) (a : Label) :
    (hue F x a).card = (univ.filter (fun i => F (flipAt i x) = a)).card :=
  card_image_of_injective _ (flip_inj x)

theorem hue_le (F : V n → Label) (x : V n) (a : Label) :
    (hue F x a).card ≤ n := by
  rw [hue_count]
  exact (card_filter_le ..).trans (by simp)

theorem hue_dist (F : V n → Label) (x : V n) {a b : Label} (h : a ≠ b) :
    ((hue F x a).card : ℝ) + (hue F x b).card ≤ n := by
  rw [hue_count,hue_count]
  have dis : Disjoint (univ.filter (fun i => F (flipAt i x) = a))
      (univ.filter (fun i => F (flipAt i x) = b)) :=
    disjoint_left.mpr fun i p q => h ((mem_filter.mp p).2.symm.trans (mem_filter.mp q).2)
  have k := card_le_univ ((univ.filter (fun i => F (flipAt i x) = a)) ∪
      (univ.filter (fun i => F (flipAt i x) = b)))
  rw [card_union_of_disjoint dis,Fintype.card_fin] at k
  exact_mod_cast k

noncomputable def estimate (f : V n → Fin q) (F : V n → Label) (x : V n) (a : Label) : ℝ :=
  (q:ℝ) * ((hue F x a ∩ takeZero f).card : ℝ)

noncomputable def loss (f : V n → Fin q) (F : V n → Label) (x : V n) : ℝ :=
  ∑ a, ind ((n:ℝ)/100 < |estimate f F x a - (hue F x a).card|)

theorem loss_pos (f : V n → Fin q) (F : V n → Label) (x : V n) : 0 ≤ loss f F x :=
  sum_nonneg fun _ _ => ind_pos _

theorem estimate_eq (f : V n → Fin q) (F G : V n → Label)
    (eq : ∀ x ∈ takeZero f, F x = G x) (x : V n) (a : Label) :
    estimate f F x a = estimate f G x a := by
  have h : hue F x a ∩ takeZero f = hue G x a ∩ takeZero f := by
    ext y
    by_cases hy : y ∈ takeZero f
    · simp only [mem_inter,hy,and_true,hue,mem_image,mem_filter,mem_univ,true_and]
      constructor <;> rintro ⟨i,u,rfl⟩
      · exact ⟨i,(eq _ hy).symm.trans u,rfl⟩
      · exact ⟨i,(eq _ hy).trans u,rfl⟩
    simp [hy]
  rw [estimate,estimate,h]

set_option maxHeartbeats 1200000 in
/-- Total cost of the recorded colors and the exceptional vertices. -/
theorem loss_bound (F : V n → Label) (scale : (q:ℝ) ≤ Real.exp ((n:ℝ)/(40000*q))) :
    (∑ f : V n → Fin q, (((takeZero f).card : ℝ) + ∑ x, loss f F x)) ≤
      (Fintype.card (V n → Fin q) : ℝ) * (17 * Fintype.card (V n) / q) := by
  have hq : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have count (x : V n) : (∑ f : V n → Fin q, ind (f x = 0)) =
      (Fintype.card (V n → Fin q) : ℝ)/q := by
    let g := fun (w : V n) (j : Fin q) => if w = x then ind (j = 0) else 1
    have pt (f : V n → Fin q) : ∏ w, g w (f w) = ind (f x = 0) := by
      simp [g]
    have st (w : V n) : (∑ j, g w j) = if w = x then 1 else (q:ℝ) := by
      by_cases k : w = x <;> simp [g,k,ind_sum]
      exact card_eq_one.mpr ⟨0,by ext;simp⟩
    simp_rw [← pt,← Fintype.prod_sum g,st]
    have z : ∏ w : V n, (if w = x then 1 else (q:ℝ)) =
        ∏ w : V n, ((q:ℝ) * if w = x then (q:ℝ)⁻¹ else 1) := by
      apply prod_congr rfl
      intro w _
      by_cases k : w = x <;> simp [k,hq.ne']
    rw [z,prod_mul_distrib]
    simp [div_eq_mul_inv]
  have sz (f : V n → Fin q) : ((takeZero f).card : ℝ) = ∑ w, ind (f w = 0) := by
    exact (ind_sum univ (fun w => f w = 0)).symm
  rw [sum_add_distrib]
  simp_rw [sz]
  rw [sum_comm,sum_comm (s := (univ : Finset (V n → Fin q))) (t := (univ : Finset (V n)))]
  simp_rw [count]
  have s (x : V n) :
      (∑ f : V n → Fin q, loss f F x) ≤
        8*((Fintype.card (V n → Fin q) : ℝ)*2/q) := by
    unfold loss
    rw [sum_comm]
    refine (sum_le_sum (s := (univ : Finset Label))
      (fun a _ => sample_tail (q := q) (hue F x a) n (hue_le F x a) scale)).trans_eq ?_
    simp [Label]
  refine (add_le_add le_rfl (sum_le_sum (fun x _ => s x))).trans_eq ?_
  simp only [sum_const,card_univ,nsmul_eq_mul]
  ring

variable {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem choose_sample (E : Set Ω) (pe : 0 < μ.real E) (F : Ω → V n → Label)
    (scale : (q:ℝ) ≤ Real.exp ((n:ℝ)/(40000*q))) :
    ∃ f : V n → Fin q, ((takeZero f).card : ℝ) ≤ 34 * Fintype.card (V n) / q ∧
      ∃ B : Set Ω, B ⊆ E ∧ μ.real E / 2 ≤ μ.real B ∧
        ∀ ω ∈ B, ∑ x, loss f (F ω) x ≤ 34 * Fintype.card (V n) / q := by
  let m : ℝ := 17 * Fintype.card (V n) / q
  have hq : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hm : 0 < m := by unfold m; positivity
  let L := fun (f : V n → Fin q) ω => ((takeZero f).card : ℝ) + ∑ x, loss f (F ω) x
  have h : ∑ f, mean μ E (L f) ≤ ∑ _ : V n → Fin q, m := by
    rw [← mean_sum μ E univ (fun ω f => L f ω),sum_const,card_univ,nsmul_eq_mul]
    exact mean_le μ pe fun ω _ => loss_bound (F ω) scale
  obtain ⟨f,_,hf⟩ := exists_le_of_sum_le univ_nonempty h
  have hle : ((takeZero f).card : ℝ) ≤ m :=
    calc
      _ = mean μ E (fun _ => ((takeZero f).card : ℝ)) := (mean_const μ pe _).symm
      _ ≤ mean μ E (L f) := mean_mono μ fun ω _ =>
        le_add_of_nonneg_right (sum_nonneg fun _ _ => loss_pos ..)
      _ ≤ _ := hf
  have z : 34 * (Fintype.card (V n):ℝ) / q = 2*m := by unfold m; ring
  rw [z]
  let D := {ω | 2*m < L f ω}
  have bad : mean μ E (fun ω => 2*m*ind (ω ∈ D)) ≤ m := by
    apply le_trans _ hf
    apply mean_mono
    intro ω _
    by_cases k : ω ∈ D
    · rw [ind, if_pos k,mul_one]
      exact le_of_lt k
    rw [ind, if_neg k,mul_zero]
    exact add_nonneg (by positivity) (sum_nonneg fun _ _ => loss_pos ..)
  rw [mean_smul,mean_ind] at bad
  have b : freq μ E D ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ hm
    linarith
  refine ⟨f,by linarith,E ∩ Dᶜ,Set.inter_subset_left,?_,?_⟩
  · have u : 1/2 ≤ freq μ E Dᶜ := by rw [freq_compl μ pe]; linarith
    linarith [(le_div_iff₀ pe).mp u]
  intro ω hω
  exact (le_add_of_nonneg_left (by positivity : (0:ℝ) ≤ (takeZero f).card)).trans
    (le_of_not_gt hω.2)

end Fibre

namespace Fibre
open Finset
variable {n : ℕ}

def goodMatching (S : V n → Prop) (M : Finset (V n × V n)) :=
  (∀ a ∈ M, S a.1 ∧ ¬S a.2 ∧ (Q n).Adj a.1 a.2) ∧
  Set.InjOn Prod.fst (M : Set (V n × V n)) ∧ Set.InjOn Prod.snd (M : Set (V n × V n))

theorem maximal (S : V n → Prop) :
    ∃ M : Finset (V n × V n), goodMatching S M ∧
    ∀ x y, S x → ¬S y → (Q n).Adj x y → x ∈ M.image Prod.fst ∨ y ∈ M.image Prod.snd := by
  let T := (univ : Finset (Finset (V n × V n))).filter (goodMatching S)
  have h : T.Nonempty := by
    refine ⟨∅,?_⟩
    simp [T,goodMatching,Set.InjOn]
  obtain ⟨M,hm,best⟩ := T.exists_max_image Finset.card h
  obtain ⟨ok,i,j⟩ := (mem_filter.mp hm).2
  refine ⟨M,⟨ok,i,j⟩,?_⟩
  intro x y hx hy e
  by_contra! bad
  have f (a : V n × V n) (ha : a ∈ M) : a.1 ≠ x := fun k => bad.1 (mem_image.mpr ⟨a,ha,k⟩)
  have g (a : V n × V n) (ha : a ∈ M) : a.2 ≠ y := fun k => bad.2 (mem_image.mpr ⟨a,ha,k⟩)
  have bigger : insert (x,y) M ∈ T := by
    refine mem_filter.mpr ⟨mem_univ _,?_,?_,?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact ⟨hx,hy,e⟩
      exact ok a ha
    · intro a ha b hb eq
      rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
      · rfl
      · exact (f b hb eq.symm).elim
      · exact (f a ha eq).elim
      exact i ha hb eq
    intro a ha b hb eq
    rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
    · rfl
    · exact (g b hb eq.symm).elim
    · exact (g a ha eq).elim
    exact j ha hb eq
  have b := best _ bigger
  rw [card_insert_of_notMem (fun k => f (x,y) k rfl)] at b
  omega

theorem big_matching (S : V n → Prop) (hn : 1 ≤ Real.sqrt n)
    (lo : (1:ℝ)/1000 ≤ vol S) (hi : vol S ≤ 1-1/1000) :
    ∃ M, goodMatching S M ∧
    (2:ℝ)^n ≤ 10000000 * Real.sqrt n * M.card := by
  obtain ⟨M,h,hb⟩ := maximal S
  let D := fun x => x ∈ M.image Prod.fst ∪ M.image Prod.snd
  let U := fun x => S x ∧ ¬D x
  have bnd (x : V n) (i : Fin n) (u : U x) (w : ¬U (flipAt i x)) :
      D (flipAt i x) := by
    by_contra z
    have f := hb x _ u.1 (fun a => w ⟨a,z⟩) (step i x)
    exact f.elim (fun a => u.2 (mem_union.mpr (Or.inl a))) (fun a => z (mem_union.mpr (Or.inr a)))
  have sep := separator U D bnd
  have h1 : vol S ≤ vol U + vol D :=
    vol_cover fun x a => by by_cases k : D x; exact Or.inr k; exact Or.inl ⟨a,k⟩
  have h2 := vol_mono (A := U) (B := S) fun _ a => a.1
  have d0 := vol_ge D
  have zz : (1:ℝ) ≤ 5000000 * (Real.sqrt n * vol D) := by
    by_cases z : vol D ≥ 1/2000
    · nlinarith
    nlinarith [mul_nonneg (show 0 ≤ vol U-1/2000 by linarith)
      (show 0 ≤ 1-vol U-1/1000 by linarith)]
  have k : vol D ≤ 2 * (M.card:ℝ) / 2^n := by
    rw [volume]
    rw [show @Finset.filter (V n) D (fun x => Classical.propDecidable (D x)) univ = M.image Prod.fst ∪ M.image Prod.snd by ext; simp [D]]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have l := (card_union_le (M.image Prod.fst) (M.image Prod.snd)).trans
      (Nat.add_le_add (card_image_le) (card_image_le))
    rw [two_mul]
    exact_mod_cast l
  refine ⟨M,h,?_⟩
  have v := zz.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k
    (Real.sqrt_nonneg _)) (by norm_num))
  rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)] at v
  linarith

def parity (I : Finset (Fin n)) (x : V n) : Bool :=
  decide ((∑ j ∈ I, (x j).toNat) % 2 = 1)

theorem parity_flip (I : Finset (Fin n)) (x : V n) (i : Fin n) :
    parity I (flipAt i x) = if i ∈ I then !(parity I x) else parity I x := by
  by_cases h : i ∈ I
  · have eq : (∑ j ∈ I.erase i, ((flipAt i x) j).toNat) = ∑ j ∈ I.erase i, (x j).toNat := by
      exact sum_congr rfl fun j hj => by rw [flipAt, if_neg (mem_erase.mp hj).1]
    unfold parity
    rw [if_pos h,← add_sum_erase _ _ h,← add_sum_erase I (fun j => (x j).toNat) h,
      eq,show flipAt i x i = !(x i) by simp [flipAt]]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
    cases x i <;> simp only [Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] <;> omega
  rw [if_neg h]
  have eq : (∑ j ∈ I, ((flipAt i x) j).toNat) = ∑ j ∈ I, (x j).toNat :=
    sum_congr rfl fun j hj => by rw [flipAt,if_neg (show j ≠ i by rintro rfl; contradiction)]
  unfold parity
  rw [eq]

theorem two_pick {W : Type} (P : W → Prop) [DecidablePred P] (U : Finset W) :
    ∃ b : Bool, (U.card:ℝ) ≤ 2 * (U.filter (fun a => decide (P a) = b)).card := by
  have h := card_filter_add_card_filter_not (s := U) P
  by_cases k : U.card ≤ 2 * (U.filter P).card
  · refine ⟨true,?_⟩
    simp only [decide_eq_true_eq]
    exact_mod_cast k
  refine ⟨false,?_⟩
  simp only [decide_eq_false_iff_not]
  exact_mod_cast (show U.card ≤ 2 * (U.filter fun x => ¬P x).card by omega)

/-- An oriented family of edges across a parity cut and parallel directions
    which preserve its two sides. -/
structure Bundle (n : ℕ) (S : V n → Prop) where
  M : Finset (V n × V n)
  J : Finset (Fin n)
  side : V n → Bool
  ok : goodMatching S M
  across : ∀ a ∈ M, side a.1 = true ∧ side a.2 = false
  along : ∀ i ∈ J, ∀ x, side (flipAt i x) = side x
  many : (2:ℝ)^n ≤ 40000000 * Real.sqrt n * M.card
  wide : (n:ℝ) ≤ 3 * J.card

theorem choose_bundle (S : V n → Prop) (hn : 3 ≤ n)
    (lo : (1:ℝ)/1000 ≤ vol S) (hi : vol S ≤ 1-1/1000) :
    Nonempty (Bundle n S) := by
  have r : 1 ≤ Real.sqrt n := by
    have : (3:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity), Real.sqrt_nonneg (n:ℝ)]
  obtain ⟨W,ok,size⟩ := big_matching S r lo hi
  obtain ⟨I,hi,hc⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin n))) (n := n/2) (by simp; omega)
  have cross (a : V n × V n) (ha : a ∈ W) :
      (parity I a.1 ≠ parity I a.2) ↔ parity Iᶜ a.1 = parity Iᶜ a.2 := by
    obtain ⟨i,h⟩ := adj_dir (ok.1 a ha).2.2
    rw [← h,parity_flip,parity_flip Iᶜ]
    by_cases k : i ∈ I <;> simp [k]
  obtain ⟨c,cp⟩ := two_pick (fun a : V n × V n => parity I a.1 ≠ parity I a.2) W
  let R := if c then I else Iᶜ
  let Z := W.filter (fun a => decide (parity I a.1 ≠ parity I a.2) = c)
  have l (a) (h : a ∈ Z) : parity R a.1 ≠ parity R a.2 := by
    obtain ⟨ha,hc'⟩ := mem_filter.mp h
    unfold R
    cases c with
    | false =>
      simp only [Bool.false_eq_true,if_false]
      exact mt (cross a ha).mpr (of_decide_eq_false hc')
    | true => exact of_decide_eq_true hc'
  obtain ⟨b,bp⟩ := two_pick (fun a : V n × V n => parity R a.1 = true) Z
  let M := Z.filter (fun a => decide (parity R a.1 = true) = b)
  have sub : M ⊆ W := subset_trans (filter_subset ..) (filter_subset ..)
  refine ⟨⟨M,Rᶜ,(fun x => decide (parity R x = b)),
    ⟨fun _ h => ok.1 _ (sub h), fun _ ha _ hb k => ok.2.1 (sub ha) (sub hb) k, fun _ ha _ hb k => ok.2.2 (sub ha) (sub hb) k⟩,?_,?_,?_,?_⟩⟩
  · intro a h
    have k := l a (mem_filter.mp h).1
    have u := (mem_filter.mp h).2
    have z : parity R a.1 = b := by simpa using u
    have w : parity R a.2 ≠ b := fun t => k (z.trans t.symm)
    simp [z,w]
  · intro i h x
    rw [parity_flip,if_neg (mem_compl.mp h)]
  · change (W.card:ℝ) ≤ 2 * Z.card at cp
    change (Z.card:ℝ) ≤ 2 * M.card at bp
    nlinarith [mul_le_mul_of_nonneg_left cp (Real.sqrt_nonneg n),
      mul_le_mul_of_nonneg_left bp (Real.sqrt_nonneg n)]
  · have e : n ≤ 3 * Rᶜ.card := by
      unfold R
      cases c <;> simp [card_compl,hc] <;> omega
    exact_mod_cast e

end Fibre

namespace Fibre
open Finset
variable {W : Type} [Finite W] {G : SimpleGraph W}
  {μ : Measure (Configuration G)} [IsProbabilityMeasure μ]

def exposed (B : Set G.edgeSet) (A : Set (Configuration G)) : Prop :=
  ∀ ω η, (∀ e ∈ B, ω e = η e) → ω ∈ A → η ∈ A

omit [IsProbabilityMeasure μ] in
theorem expose_ind (law : oneIndependent G μ) (B C : Set G.edgeSet)
    (sep : ∀ e ∈ B, ∀ f ∈ C, ∀ v, v ∈ (e : Sym2 W) → v ∉ (f : Sym2 W))
    (A D : Set (Configuration G)) (a : exposed B A) (d : exposed C D) :
    μ.real (A ∩ D) = μ.real A * μ.real D := by
  let get := fun (B : Set G.edgeSet) (ω : Configuration G) (e : B) => ω e.val
  have pull (B : Set G.edgeSet) (A : Set (Configuration G)) (a : exposed B A) :
      get B ⁻¹' (get B '' A) = A := by
    ext η
    refine ⟨?_,fun h => ⟨η,h,rfl⟩⟩
    rintro ⟨ω,h,k⟩
    exact a ω η (fun e he => congrFun k ⟨e,he⟩) h
  have h := (law B C sep).measure_inter_preimage_eq_mul
    (get B '' A) (get C '' D) (ms _) (ms _)
  change μ (get B ⁻¹' _ ∩ get C ⁻¹' _) = μ (get B ⁻¹' _) * μ (get C ⁻¹' _) at h
  rw [pull _ _ a, pull _ _ d] at h
  exact (congrArg ENNReal.toReal h).trans ENNReal.toReal_mul

def inside (f : W → Bool) (b : Bool) : Set G.edgeSet :=
  {e | ∀ v, v ∈ (e : Sym2 W) → f v = b}

def separated (law : oneIndependent G μ) (f : W → Bool) : Sides μ where
  L := {A | exposed (inside f true) A}
  R := {A | exposed (inside f false) A}
  lu := fun _ _ _ _ => Set.mem_univ _
  ru := fun _ _ _ _ => Set.mem_univ _
  lc := fun h ω η eq m g => m (h η ω (fun e a => (eq e a).symm) g)
  rc := fun h ω η eq m g => m (h η ω (fun e a => (eq e a).symm) g)
  li := fun h k ω η eq m => ⟨h ω η eq m.1,k ω η eq m.2⟩
  ri := fun h k ω η eq m => ⟨h ω η eq m.1,k ω η eq m.2⟩
  indep := fun A a D d => expose_ind law (inside f true) (inside f false)
    (fun _ u _ v x h k => (by have z := (u x h).symm.trans (v x k); contradiction)) A D a d

def onEdge (e : G.edgeSet) : Set (Configuration G) := {ω | ω e = true}

noncomputable def bias (μ : Measure (Configuration G)) (E : Set (Configuration G))
    (e : G.edgeSet) := (freq μ E (onEdge e) - μ.real (onEdge e))^2

theorem matching_bias (law : oneIndependent G μ)
    {I : Type} (T : Finset I) (f : I → G.edgeSet)
    (sep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ v : W,
      v ∈ (f i : Sym2 W) → v ∉ (f j : Sym2 W)) {E : Set (Configuration G)} (pe : 0 < μ.real E) :
    ∑ i ∈ T, bias μ E (f i) ≤ -4 * Real.log (μ.real E) := by
  refine info_sum μ (fun i => onEdge (f i)) T ?_ E pe
  intro i hi U sub out D depends
  apply expose_ind law (f '' (U : Set I)) {f i}
  · rintro _ ⟨j,hj,rfl⟩ _ rfl
    exact sep j (sub hj) i hi (fun k => out (k ▸ hj))
  · intro ω η eq a
    exact depends _ _ (fun j hj => by
      change ω (f j) = true ↔ η (f j) = true
      rw [eq _ ⟨j,hj,rfl⟩]) a
  intro ω η eq a
  exact (eq _ (Set.mem_singleton (f i))).symm.trans a

variable {n : ℕ} {μ' : Measure (Configuration (Q n))} [IsProbabilityMeasure μ']

theorem dir_bias (law : oneIndependent (Q n) μ') {E : Set (Configuration (Q n))}
    (pe : 0 < μ'.real E) (i : Fin n) :
    ∑ x, bias μ' E (edge x i) ≤ -8 * Real.log (μ'.real E) := by
  let part (b : Bool) := univ.filter (fun x : V n => x i = b)
  have sub (b : Bool) : ∑ x ∈ part b, bias μ' E (edge x i) ≤ -4 * Real.log (μ'.real E) := by
    apply matching_bias law _ _ _ pe
    intro x hx y hy h v h1 h2
    have a := (mem_filter.mp hx).2
    have u := (mem_filter.mp hy).2
    change v ∈ s(x,flipAt i x) at h1
    change v ∈ s(y,flipAt i y) at h2
    rcases Sym2.mem_iff.mp h1 with rfl|rfl <;> rcases Sym2.mem_iff.mp h2 with e|e
    · exact h e
    · have t := congrFun e i
      simp [flipAt,a,u] at t
    · have t := congrFun e i
      simp [flipAt,a,u] at t
    exact h (move_inj i e)
  have k := sum_fiberwise (s := (univ : Finset (V n))) (fun x => x i) (fun x => bias μ' E (edge x i))
  rw [Fintype.sum_bool] at k
  change (∑ x ∈ part true, bias μ' E (edge x i)) +
    (∑ x ∈ part false, bias μ' E (edge x i)) = _ at k
  linarith [sub true,sub false]

noncomputable def cost (μ : Measure (Configuration (Q n))) (E : Set (Configuration (Q n))) :=
  -Real.log (μ.real E)

theorem cost_pos {E : Set (Configuration (Q n))} : 0 ≤ cost μ' E :=
  neg_nonneg.mpr (Real.log_nonpos measureReal_nonneg ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ))

theorem move_bias (law : oneIndependent (Q n) μ') {E : Set (Configuration (Q n))}
    (pe : 0 < μ'.real E) {I : Type} (T : Finset I) (f : I → V n)
    (inj : Set.InjOn f (T : Set I)) (i : Fin n) :
    ∑ x ∈ T, bias μ' E (edge (f x) i) ≤ 8 * cost μ' E := by
  rw [← sum_image (f := fun x => bias μ' E (edge x i)) inj]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => sq_nonneg _)).trans ?_
  exact (dir_bias law pe i).trans_eq (by unfold cost; ring)

theorem pair_bias (law : oneIndependent (Q n) μ') {E : Set (Configuration (Q n))}
    (pe : 0 < μ'.real E) {I : Type} (T : Finset I) (f g : I → V n) (i : I → Fin n)
    (inj : Set.InjOn f (T : Set I)) (inj' : Set.InjOn g (T : Set I))
    (dis : ∀ a ∈ T, ∀ b ∈ T, f a ≠ g b)
    (link : ∀ a ∈ T, flipAt (i a) (f a) = g a) :
    ∑ a ∈ T, bias μ' E (edge (f a) (i a)) ≤ 4 * cost μ' E := by
  rw [cost, mul_neg,← neg_mul]
  apply matching_bias law _ _ _ pe
  intro a ha b hb ne v h k
  change v ∈ s(f a,flipAt (i a) (f a)) at h
  change v ∈ s(f b,flipAt (i b) (f b)) at k
  rw [link a ha,Sym2.mem_iff] at h
  rw [link b hb,Sym2.mem_iff] at k
  rcases h with rfl|rfl <;> rcases k with h|h
  · exact ne (inj ha hb h)
  · exact dis a ha b hb h
  · exact dis b hb a ha h.symm
  exact ne (inj' ha hb h)

end Fibre

namespace Fibre
open Finset
variable {n : ℕ}

noncomputable def part (G : SimpleGraph (V n)) (x : V n) :=
  univ.filter (fun y => G.Reachable x y)

theorem part_eq {G : SimpleGraph (V n)} {x y : V n} :
    part G x = part G y ↔ G.Reachable x y := by
  constructor
  · intro h
    have hy : y ∈ part G y := mem_filter.mpr ⟨mem_univ _,Reachable.rfl⟩
    rw [← h] at hy
    exact (mem_filter.mp hy).2
  intro h
  ext z
  simp only [part,mem_filter,mem_univ,true_and]
  exact ⟨fun k => h.symm.trans k,fun k => h.trans k⟩

def tiny {T : Type} [DecidableEq T] (F : V (n+1) → T) (a : T) :=
  ∃ b : Bool, 2 * (univ.filter fun x : V n => F (prepend b x) = a).card ≤ 2^n

def linked {T : Type} (G : SimpleGraph (V n)) (F : V n → T) :=
  ∀ x y, G.Reachable x y → F x = F y

def fail (G : SimpleGraph (V (n+1))) :=
  ∀ x, ∃ b : Bool, 2 * (univ.filter fun y : V n => G.Reachable x (prepend b y)).card ≤ 2^n

theorem group_colors (G : SimpleGraph (V (n+1))) (h : fail G) :
    ∃ F : V (n+1) → Label, linked G F ∧ ∀ a, tiny F a := by
  let T := Finset (V (n+1))
  let good := fun F : V (n+1) → T => linked G F ∧ ∀ a, tiny F a
  let U := univ.filter good
  have start : part G ∈ U := by
    refine mem_filter.mpr ⟨mem_univ _,fun _ _ r => part_eq.mpr r,?_⟩
    intro a
    by_cases k : ∃ x, part G x = a
    · obtain ⟨x,rfl⟩ := k
      obtain ⟨b,hb⟩ := h x
      refine ⟨b,?_⟩
      simp_rw [eq_comm (a := part G _) (b := part G x),part_eq]
      exact hb
    push Not at k
    exact ⟨false, by simp [k]⟩
  obtain ⟨F,mem,best⟩ := U.exists_min_image (fun F => (univ.image F).card) ⟨_,start⟩
  obtain ⟨lk,tn⟩ := (mem_filter.mp mem).2
  let P := univ.image F
  let size := fun a => (univ.filter fun x => F x = a).card
  have pair (a : T) (ma : a ∈ P) (b : T) (mb : b ∈ P) (ne : a ≠ b) :
      2^n < 2 * (size a + size b) := by
    by_contra! low
    let H := fun x => if F x = a then b else F x
    have hg : H ∈ U := by
      refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
      · intro x y r
        simp [H,lk x y r]
      intro c
      by_cases eb : c = b
      · subst c
        refine ⟨false,?_⟩
        let A := univ.filter fun x => H (prepend false x) = b
        have sub : A.image (prepend false) ⊆
            (univ.filter fun x => F x = a) ∪ (univ.filter fun x => F x = b) := by
          intro x hx
          obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
          have k := (mem_filter.mp hy).2
          simp only [H] at k
          split at k
          next g => exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,g⟩))
          exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,k⟩))
        have inj : Function.Injective (prepend (n := n) false) := by
          intro i j g
          have w := congrArg (splitCube n) g
          simpa only [split_pre,Prod.mk.injEq,true_and] using w
        have lt := (card_le_card sub).trans (card_union_le _ _)
        rw [card_image_of_injective _ inj] at lt
        exact (Nat.mul_le_mul_left 2 lt).trans low
      obtain ⟨u,hu⟩ := tn c
      refine ⟨u,le_trans (Nat.mul_le_mul_left 2 (card_le_card ?_)) hu⟩
      intro x hx
      have w := (mem_filter.mp hx).2
      unfold H at w
      split at w
      · exact (eb w.symm).elim
      exact mem_filter.mpr ⟨mem_univ _,w⟩
    have small : univ.image H ⊆ P.erase a := by
      rintro x hx
      obtain ⟨v,_,rfl⟩ := mem_image.mp hx
      unfold H
      split
      · exact mem_erase.mpr ⟨ne.symm,mb⟩
      next k => exact mem_erase.mpr ⟨k,mem_image_of_mem F (mem_univ _)⟩
    have z : P.card ≤ (P.erase a).card := (best _ hg).trans (card_le_card small)
    exact (card_erase_lt_of_mem ma).not_ge z
  have all : ∑ a ∈ P, size a = 2^(n+1) := by
    have k := sum_fiberwise_of_maps_to (s := univ) (t := P) (g := F)
      (fun x hx => mem_image_of_mem _ hx) (fun _ => (1:ℕ))
    simpa [P,size,V,Fintype.card_fun] using k
  obtain ⟨a,ma,small⟩ := P.exists_min_image size (by
    exact ⟨F (fun _ => false),mem_image_of_mem F (mem_univ _)⟩)
  have hn : P.card ≤ 8 := by
    by_contra! gt
    have w : (P.erase a).card * 2^n < 4 * 2^(n+1) := by
      calc
        _ = ∑ _ ∈ P.erase a, 2^n := by simp
        _ < ∑ b ∈ P.erase a, 4*size b := by
          apply sum_lt_sum_of_nonempty
          · rw [← card_pos,card_erase_of_mem ma];omega
          intro b hb
          obtain ⟨ne,mb⟩ := mem_erase.mp hb
          have v := pair a ma b mb ne.symm
          have u := small b mb
          omega
        _ ≤ ∑ b ∈ P, 4*size b := sum_le_sum_of_subset (erase_subset ..)
        _ = _ := by rw [← mul_sum,all]
    have e : 8 ≤ (P.erase a).card := by rw [card_erase_of_mem ma];omega
    rw [pow_succ] at w
    have := Nat.mul_le_mul_right (2^n) e
    omega
  obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card P ≤ Fintype.card Label by simpa [Label] using hn)
  let C (x) : P := ⟨F x,mem_image_of_mem F (mem_univ _)⟩
  refine ⟨fun x => code (C x), fun x y r => congrArg code (Subtype.ext (lk _ _ r)),?_⟩
  intro a
  by_cases hit : ∃ x, code (C x) = a
  · obtain ⟨x,rfl⟩ := hit
    obtain ⟨b,hb⟩ := tn (F x)
    refine ⟨b,le_trans (Nat.mul_le_mul_left 2 (card_le_card ?_)) hb⟩
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _,congrArg Subtype.val (code.injective (mem_filter.mp hy).2)⟩
  push Not at hit
  exact ⟨false, by simp [hit]⟩

end Fibre

namespace Fibre
open Finset
variable {n q : ℕ} [NeZero q]

abbrev Config (n : ℕ) := Configuration (Q n)

noncomputable def density (ω : Config n) (x : V n) : ℝ :=
  ∑ i, ind (ω (edge x i) = true)

theorem density_le {F : V n → Label} {ω : Config n} (lk : linked (openGraph (Q n) ω) F)
    (x : V n) : density ω x ≤ (hue F x (F x)).card := by
  rw [density,hue_count]
  have h : ((univ.filter (fun i => F (flipAt i x) = F x)).card:ℝ) =
      ∑ i, ind (F (flipAt i x) = F x) := (ind_sum univ _).symm
  rw [h]
  exact sum_le_sum fun i _ => ind_mono (fun p => (lk x _ (edge_on x i p).reachable).symm)

structure Prediction (f : V n → Fin q) (H : V n → Label) where
  s : V n → Label
  best : ∀ x a, estimate f H x a ≤ estimate f H x (s x)

variable {f : V n → Fin q} {H : V n → Label}
noncomputable def Prediction.weight (P : Prediction f H) (x : V n) :=
  min ((n:ℝ)/2) (max 0 (estimate f H x (P.s x) - (n:ℝ)/2))

set_option maxHeartbeats 800000 in
theorem Prediction.bound (P : Prediction f H) (F : V n → Label)
    (eq : ∀ y ∈ takeZero f, F y = H y)
    {ω : Config n} (lk : linked (openGraph (Q n) ω) F) (x : V n) :
    density ω x ≤ ((n:ℝ)*51/100 - P.weight x) +
      (2*P.weight x) * ind (F x = P.s x) + (n:ℝ)*loss f F x := by
  have d := density_le lk x
  have all (a) : ((hue F x a).card:ℝ) ≤ n := by exact_mod_cast hue_le F x a
  have pos := loss_pos f F x
  have pw : 0 ≤ P.weight x := le_min (by positivity) (le_max_left ..)
  have lw : P.weight x ≤ (n:ℝ)/2 := min_le_left .. 
  by_cases bad : (1:ℝ) ≤ loss f F x
  · linarith [all (F x),mul_le_mul_of_nonneg_left bad (Nat.cast_nonneg (α := ℝ) n),
      mul_nonneg pw (ind_pos (F x = P.s x))]
  have acc (a) :
      -(n:ℝ)/100 ≤ estimate f H x a - (hue F x a).card ∧
      estimate f H x a - (hue F x a).card ≤ (n:ℝ)/100 := by
    rw [← estimate_eq f F H eq]
    have v := single_le_sum (s := univ) (f := fun a =>
      ind ((n:ℝ)/100 < |estimate f F x a - (hue F x a).card|))
      (fun i _ => ind_pos _) (mem_univ a)
    have k : |estimate f F x a - (hue F x a).card| ≤ (n:ℝ)/100 := by
      by_contra! h
      apply bad
      exact le_trans (by simp [ind,h] : (1:ℝ) ≤ ind ((n:ℝ)/100 <
        |estimate f F x a - (hue F x a).card|)) v
    simpa only [neg_div] using abs_le.mp k
  have u := acc (P.s x)
  have v := acc (F x)
  have w := P.best x (F x)
  have l := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) pos
  unfold Prediction.weight ind
  by_cases h : F x = P.s x
  · rw [if_pos h]
    rw [h] at d
    rcases le_total ((n:ℝ)/2) (max 0 (estimate f H x (P.s x) - (n:ℝ)/2)) with e|e
    · rw [min_eq_left e];linarith [all (P.s x)]
    rw [min_eq_right e]
    linarith [le_max_right (0:ℝ) (estimate f H x (P.s x) - (n:ℝ)/2)]
  rw [if_neg h]
  have t := hue_dist F x h
  rcases le_total (estimate f H x (P.s x) - (n:ℝ)/2) 0 with g|g
  · rw [max_eq_left g,min_eq_right (by positivity : (0:ℝ) ≤ (n:ℝ)/2)]
    linarith
  rw [max_eq_right g]
  linarith [min_le_right ((n:ℝ)/2) (estimate f H x (P.s x) - (n:ℝ)/2)]

variable {μ : Measure (Config n)} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem marginal_lb {p : ℝ} (m : ∀ e, p ≤ μ.real (onEdge e)) {E : Set (Config n)}
    (e : (Q n).edgeSet) :
    p - 1/200 ≤ freq μ E (onEdge e) + 100 * bias μ E e := by
  unfold bias
  nlinarith [m e, sq_nonneg (10 * (freq μ E (onEdge e)-μ.real (onEdge e)) + 1/20)]

noncomputable def errorAt (μ : Measure (Config n)) [IsProbabilityMeasure μ]
    (E : Set (Config n)) (f : V n → Fin q) (F : Config n → V n → Label) (x : V n) :=
  ((∑ i, bias μ E (edge x i)) / n + mean μ E (fun ω => loss f (F ω) x))

theorem error_pos {E : Set (Config n)} {F : Config n → V n → Label} (x : V n) :
    0 ≤ errorAt μ E f F x :=
  add_nonneg (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    (sum_nonneg fun _ _ => mul_nonneg (freq_pos ..) (loss_pos ..))

structure Forecast (μ : Measure (Config n)) [IsProbabilityMeasure μ]
    (B : Set (Config n)) (F : Config n → V n → Label) (f : V n → Fin q)
    (H : V n → Label) extends Prediction f H where
  dim : 3 ≤ n
  good : ∀ ω ∈ B, linked (openGraph (Q n) ω) (F ω)
  close : ∀ ω ∈ B, ∀ x ∈ takeZero f, F ω x = H x
  err : ∀ ω ∈ B, ∑ x, loss f (F ω) x ≤ 34 * Fintype.card (V n) / q
  marg : ∀ e, c ≤ μ.real (onEdge e)
  law : oneIndependent (Q n) μ

variable {B : Set (Config n)} {F : Config n → V n → Label}

set_option maxHeartbeats 800000 in
theorem Forecast.correct (P : Forecast μ B F f H)
    {E : Set (Config n)} (sub : E ⊆ B) (pe : 0 < μ.real E) (x : V n) :
    51/100 ≤ freq μ E {ω | F ω x = P.s x} + 100000 * errorAt μ E f F x := by
  have nn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := P.dim;omega)
  let g := P.toPrediction.weight x
  let U := {ω | F ω x = P.s x}
  have b := mean_mono μ (E := E) (fun ω h => P.toPrediction.bound (F ω)
    (P.close ω (sub h)) (P.good ω (sub h)) x)
  rw [mean_add,mean_add,mean_const μ pe,mean_smul,mean_pred,mean_smul] at b
  unfold density at b
  rw [mean_sum] at b
  simp_rw [mean_pred] at b
  have d := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ =>
    marginal_lb (E := E) P.marg (edge x i))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,← mul_sum] at d
  change (n:ℝ) * (c-1/200) ≤ (∑ i, freq μ E {ω | ω (edge x i) = true}) +
    100*(∑ i, bias μ E (edge x i)) at d
  change (∑ i, freq μ E {ω | ω (edge x i) = true}) ≤
    (n:ℝ)*51/100-g+2*g*freq μ E U+(n:ℝ)*mean μ E (fun ω => loss f (F ω) x) at b
  have gp : 0 ≤ g := le_min (by positivity) (le_max_left ..)
  have gu : g ≤ (n:ℝ)/2 := min_le_left ..
  have ep : 0 ≤ mean μ E (fun ω => loss f (F ω) x) :=
    sum_nonneg fun _ _ => mul_nonneg (freq_pos ..) (loss_pos ..)
  have cl : (535:ℝ)/1000 < c := by
    unfold c
    nlinarith [rb.1,rsq]
  by_cases z : 51/100 ≤ freq μ E U
  · exact z.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (error_pos _)))
  have u := mul_nonneg gp (show 0 ≤ 51/100 - freq μ E U by linarith)
  change 51/100 ≤ freq μ E U + 100000 * errorAt μ E f F x
  unfold errorAt
  apply le_of_mul_le_mul_left _ nn
  rw [mul_add,mul_left_comm (n:ℝ) 100000,mul_add,mul_div_cancel₀ _ nn.ne']
  linarith only [mul_le_mul_of_nonneg_left (freq_pos μ E U) nn.le, b, d, u, gu,
    mul_lt_mul_of_pos_left cl nn, nn, mul_nonneg nn.le ep]

theorem Forecast.error (P : Forecast μ B F f H) {E : Set (Config n)}
    (sub : E ⊆ B) (pe : 0 < μ.real E) :
    ∑ x, errorAt μ E f F x ≤ 8 * cost μ E + 34 * Fintype.card (V n) / q := by
  have nn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := P.dim;omega)
  unfold errorAt
  rw [sum_add_distrib,← sum_div,sum_comm,← mean_sum μ E univ (fun ω x => loss f (F ω) x)]
  apply add_le_add _ (mean_le μ pe fun ω h => P.err ω (sub h))
  apply (div_le_iff₀ nn).mpr
  have z := sum_le_sum (s := univ) (fun i _ => dir_bias P.law pe i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at z
  exact z.trans_eq (by unfold cost;ring)

end Fibre

namespace Fibre
open Finset
variable {n : ℕ}

noncomputable def restrictTo (side : V n → Bool) (b : Bool) (ω : Config n) : Config n :=
  fun e => if e ∈ inside side b then ω e else false

theorem restricted_le (side : V n → Bool) (b : Bool) (ω : Config n) :
    openGraph (Q n) (restrictTo side b ω) ≤ openGraph (Q n) ω := by
  intro x y h
  obtain ⟨⟨e,on,equ⟩,ne⟩ := (fromEdgeSet_adj _).mp h
  change restrictTo side b ω e = true at on
  unfold restrictTo at on
  split at on
  · exact (fromEdgeSet_adj _).mpr ⟨⟨e,on,equ⟩,ne⟩
  contradiction

theorem horizontal_reach (side : V n → Bool) (ω : Config n) (x : V n)
    (i : Fin n) (h : ω (edge x i) = true) (c : side (flipAt i x) = side x) :
    (openGraph (Q n) (restrictTo side (side x) ω)).Reachable x (flipAt i x) := by
  apply Adj.reachable
  apply edge_on
  rw [restrictTo,if_pos _,h]
  intro v hv
  rcases Sym2.mem_iff.mp (show v ∈ s(x,flipAt i x) from hv) with rfl|rfl
  · rfl
  exact c

noncomputable def bigs (s : ℝ) (G : SimpleGraph (V n)) :=
  (univ.image (part G)).filter (fun p => s ≤ (p.card:ℝ))

theorem bigs_size (s : ℝ) (G : SimpleGraph (V n)) :
    (bigs s G).card * s ≤ (2:ℝ)^n := by
  let P := bigs s G
  have k : ∑ C ∈ P, C.card ≤ 2^n := by
    have e (C : Finset (V n)) (h : C ∈ P) : C = univ.filter (fun x => part G x = C) := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp h).1
      ext z
      simp only [mem_filter,mem_univ,true_and]
      rw [eq_comm (a := part G z),part_eq]
      simp [part]
    have sub : P ⊆ univ.image (part G) := filter_subset ..
    calc
      _ = ∑ C ∈ P, ∑ _ ∈ univ.filter (fun x => part G x = C), (1:ℕ) := by
        exact sum_congr rfl fun C h => by simpa using congrArg Finset.card (e C h)
      _ ≤ ∑ C ∈ univ.image (part G), ∑ _ ∈ univ.filter (fun x => part G x = C), (1:ℕ) :=
        sum_le_sum_of_subset sub
      _ = _ := by
        rw [sum_fiberwise_of_maps_to (fun x h => mem_image_of_mem _ h)]
        simp [V]
  calc
    _ = ∑ _ ∈ P, s := by simp [P]
    _ ≤ ∑ C ∈ P, (C.card:ℝ) := sum_le_sum (fun _ h => (mem_filter.mp h).2)
    _ ≤ _ := by exact_mod_cast k

noncomputable def number (s : ℝ) (hs : 0 < s) (G : SimpleGraph (V n)) :
    (bigs s G) ↪ Fin ⌈(2:ℝ)^n / s⌉₊ :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact_mod_cast ((le_div_iff₀ hs).mpr (bigs_size s G)).trans (Nat.le_ceil _)))

noncomputable def ticket (s : ℝ) (hs : 0 < s) (G : SimpleGraph (V n)) (x : V n) :
    Option (Fin ⌈(2:ℝ)^n / s⌉₊) :=
  if h : part G x ∈ bigs s G then some (number s hs G ⟨_,h⟩) else none

theorem ticket_none {s : ℝ} (hs : 0 < s) (G : SimpleGraph (V n)) (x : V n)
    (h : ticket s hs G x = none) : ((part G x).card:ℝ) < s := by
  by_contra! k
  have g : part G x ∈ bigs s G := mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),k⟩
  rw [ticket,dif_pos g] at h
  contradiction

theorem ticket_same {s : ℝ} (hs : 0 < s) (G : SimpleGraph (V n)) {x y : V n}
    {i : Fin ⌈(2:ℝ)^n / s⌉₊} (h : ticket s hs G x = some i) (k : ticket s hs G y = some i) :
    G.Reachable x y := by
  apply part_eq.mp
  unfold ticket at h k
  split at h <;> split at k <;> try contradiction
  exact congrArg Subtype.val ((number s hs G).injective
    ((Option.some.inj h).trans (Option.some.inj k).symm))

variable {s : ℝ} {side : V n → Bool}
abbrev Codes (n : ℕ) (s : ℝ) := Bool → Fin ⌈(2:ℝ)^n / s⌉₊ → Bool

noncomputable def T (hs : 0 < s) (side : V n → Bool) (ω : Config n) (x : V n) :=
  ticket s hs (openGraph (Q n) (restrictTo side (side x) ω)) x

theorem encodes (hs : 0 < s) (side : V n → Bool) (ω : Config n) (F : V n → Label) (l : Label)
    (h : linked (openGraph (Q n) ω) F) :
    ∃ C : Codes n s, ∀ x i, T hs side ω x = some i → (C (side x) i = true ↔ F x = l) := by
  refine ⟨fun b i => decide (∃ y, side y = b ∧ T hs side ω y = some i ∧ F y = l),?_⟩
  intro x i hx
  rw [decide_eq_true_eq]
  refine ⟨?_,fun k => ⟨x,rfl,hx,k⟩⟩
  rintro ⟨y,hy,ty,ey⟩
  unfold T at ty hx
  rw [hy] at ty
  have a := ticket_same hs _ hx ty
  exact (h x y (a.map (Hom.ofLE (restricted_le side (side x) ω)))).trans ey

noncomputable def mark (hs : 0 < s) (side : V n → Bool) (C : Codes n s) (x : V n)
    (ω : Config n) := (T hs side ω x).map (C (side x))

noncomputable def colors (hs : 0 < s) (side : V n → Bool) (C : Codes n s) (x : V n) :
    Colors (Config n) where
  a := {ω | mark hs side C x ω = some (side x)}
  b := {ω | mark hs side C x ω = some (!side x)}
  disj := Set.disjoint_left.mpr (by
    intro ω h k
    change mark hs side C x ω = some (side x) at h
    have u : side x = !(side x) := Option.some.inj (h.symm.trans k)
    simp at u)

theorem obs (hs : 0 < s) (side : V n → Bool) (C : Codes n s) (x : V n) (v : Bool) :
    exposed (inside side (side x)) {ω | mark hs side C x ω = some v} := by
  intro ω η eq h
  have k : restrictTo side (side x) η = restrictTo side (side x) ω := by
    funext i
    unfold restrictTo
    split
    next e => exact (eq _ e).symm
    rfl
  change mark hs side C x η = some v
  unfold mark T
  rw [k]
  exact h

structure Marked (hs : 0 < s) (side : V n → Bool) (A : Set (Config n))
    (F : Config n → V n → Label) (l : Label) (C : Codes n s) : Prop where
  mono : ∀ ω ∈ A, linked (openGraph (Q n) ω) (F ω)
  right : ∀ ω ∈ A, ∀ x i, T hs side ω x = some i → (C (side x) i = true ↔ F ω x = l)

variable {hs : 0 < s} {C : Codes n s} {A : Set (Config n)} {F : Config n → V n → Label}
  {l : Label}

theorem Marked.sign (P : Marked hs side A F l C) {ω : Config n} (h : ω ∈ A)
    (x : V n) {v} (e : mark hs side C x ω = some v) : v = true ↔ F ω x = l := by
  unfold mark at e
  cases g : T hs side ω x with
  | none => rw [g] at e; contradiction
  | some i =>
    rw [g,Option.map_some] at e
    rw [← Option.some.inj e]
    exact P.right _ h _ _ g

theorem Marked.across (P : Marked hs side A F l C) {ω : Config n} (h : ω ∈ A)
    (x : V n) (i : Fin n) (y : V n) (k : flipAt i x = y) (diff : side x ≠ side y)
    (m : ω ∈ (colors hs side C x).same (colors hs side C y)) : ω ∉ onEdge (edge x i) := by
  intro hx
  have a := P.mono _ h x _ (edge_on x i hx).reachable
  rw [k] at a
  have eq (u v : Bool) (hu : mark hs side C x ω = some u) (hv : mark hs side C y ω = some v) :
      u = v := by
    have g := P.sign h x hu
    have b := P.sign h y hv
    rw [a] at g
    exact Bool.eq_iff_iff.mpr (g.trans b.symm)
  rcases m with p|p
  · exact diff (eq _ _ p.1 p.2)
  have g := eq (!(side x)) (!(side y)) p.1 p.2
  exact diff (by simpa using g)

theorem along_marks (hs : 0 < s) (side : V n → Bool) (C : Codes n s) (x : V n)
    (i : Fin n) (e : side (flipAt i x) = side x) (ω : Config n) (h : ω ∈ onEdge (edge x i)) :
    T hs side ω x = none ∨ ω ∈ (colors hs side C x).same (colors hs side C (flipAt i x)) := by
  have u := part_eq.mpr (horizontal_reach side ω x i h e)
  have eq : T hs side ω (flipAt i x) = T hs side ω x := by
    unfold T
    rw [e]
    unfold ticket
    simp only [u]
  have eqm : mark hs side C (flipAt i x) ω = mark hs side C x ω := by rw [mark,mark,eq,e]
  by_cases hh : T hs side ω x = none
  · exact Or.inl hh
  right
  have k : ∃ b, mark hs side C x ω = some b := by
    unfold mark
    cases g : T hs side ω x with
    | none => contradiction
    | some i => exact ⟨_,rfl⟩
  obtain ⟨b,k⟩ := k
  by_cases g : b = side x
  · subst b
    exact Or.inl ⟨k,eqm.trans (by rw [e,k])⟩
  have bb : b = !(side x) := by cases b <;> cases t : side x <;> simp_all
  subst b
  exact Or.inr ⟨k,eqm.trans (by rw [e,k])⟩

def dust (hs : 0 < s) (side : V n → Bool) (x : V n) (i : Fin n) :=
  {ω | T hs side ω x = none ∧ ω ∈ onEdge (edge x i)}

theorem dust_total (hs : 0 < s) (side : V n → Bool) (J : Finset (Fin n))
    (stay : ∀ i ∈ J, ∀ x, side (flipAt i x) = side x)
    (μ : Measure (Config n)) [IsProbabilityMeasure μ] (E : Set (Config n))
    (pe : 0 < μ.real E) (x : V n) : ∑ i ∈ J, freq μ E (dust hs side x i) ≤ s := by
  simp_rw [← mean_ind μ E]
  rw [← mean_sum μ E J (fun ω i => ind (ω ∈ dust hs side x i))]
  apply mean_le μ pe
  intro ω _
  let I := J.filter (fun i => ω ∈ dust hs side x i)
  have k : ∑ i ∈ J, ind (ω ∈ dust hs side x i) = (I.card:ℝ) := by simp [ind,I]
  rw [k]
  by_cases h : I.Nonempty
  · obtain ⟨i,hi⟩ := h
    let G := openGraph (Q n) (restrictTo side (side x) ω)
    have sm := ticket_none hs G x (mem_filter.mp hi).2.1
    have sub : I.image (fun i => flipAt i x) ⊆ part G x := by
      intro y hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨mem_univ _,horizontal_reach side ω x j (mem_filter.mp hj).2.2
        (stay j (mem_filter.mp hj).1 x)⟩
    have le := card_le_card sub
    rw [card_image_of_injective _ (flip_inj x)] at le
    exact le_trans (by exact_mod_cast le : (I.card:ℝ) ≤ (part G x).card) sm.le
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
  exact hs.le

end Fibre

namespace Fibre
open Finset

theorem inject_sum {I W : Type} [Fintype W] (T : Finset I) (f : I → W)
    (inj : Set.InjOn f (T : Set I)) (g : W → ℝ) (p : ∀ x, 0 ≤ g x) :
    ∑ i ∈ T, g (f i) ≤ ∑ x, g x := by
  rw [← sum_image (f := g) inj]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => p x

variable {n q : ℕ} [NeZero q] {S : V n → Prop} {μ : Measure (Config n)} [IsProbabilityMeasure μ]
  {hs : 0 < (q:ℝ)} {C : Codes n q} {A D B : Set (Config n)} {F : Config n → V n → Label}
  {f : V n → Fin q} {H : V n → Label} {α β : ℝ}

def select (a : V n × V n) (b : Bool) := if b then a.1 else a.2

def event (Z : V n → Colors (Config n)) (b : Bool) (x : V n) :=
  if b then (Z x).a else (Z x).b

abbrev Ids (W : Bundle n S) := (↥W.M × Bool × Bool)

def probes (W : Bundle n S) (Z : V n → Colors (Config n)) (i : Ids W) :=
  event Z i.2.2 (select i.1.val i.2.1)

theorem ids_card (W : Bundle n S) :
    (Fintype.card (Ids W):ℝ) = 4 * W.M.card := by
  simp [Ids,Fintype.card_prod]
  ring

omit [NeZero q] [IsProbabilityMeasure μ] in
theorem color_obs (law : oneIndependent (Q n) μ) (hs : 0 < (q:ℝ))
    (C : Codes n q) (side : V n → Bool) (v : Bool) (x : V n) :
    (separated law side).Obs (event (colors hs side C) v x) := by
  have e : event (colors hs side C) v x =
      {ω | mark hs side C x ω = some (if v then side x else !(side x))} := by cases v <;> rfl
  rw [e]
  have h := obs hs side C x (if v then side x else !(side x))
  cases k : side x with
  | false =>
    right
    change exposed (inside side false) _
    simpa only [k] using h
  | true =>
    left
    change exposed (inside side true) _
    simpa only [k] using h

noncomputable def varterm (μ : Measure (Config n)) [IsProbabilityMeasure μ] (E : Set (Config n))
    (Z : V n → Colors (Config n)) (v : Bool) (x : V n) (j : Fin n) :=
  (dev μ E (event Z v x) (event Z v (flipAt j x)))^2

theorem var_total (W : Bundle n S) {Z : V n → Colors (Config n)}
    {sides : Sides μ} (P : Pinned sides A (probes W Z) α β D)
    (ha : 0 < α) (hb : 0 < β) (b v : Bool) (obs : ∀ x, sides.Obs (event Z v x)) :
    ∑ a ∈ W.M, ∑ j ∈ W.J, varterm μ (A ∩ D) Z v (select a b) j ≤
      (Fintype.card (V n):ℝ) * (α*2/β) := by
  let U (i : Ids W) (x : V n) := (dev μ (A ∩ D) (probes W Z i) (event Z v x))^2
  let emb : W.M → Ids W := fun a => (a,b,v)
  have ei : Function.Injective emb := fun _ _ h => congrArg Prod.fst h
  have per (a : W.M) :
      ∑ j ∈ W.J, varterm μ (A ∩ D) Z v (select a.val b) j ≤ ∑ x, U (emb a) x :=
    inject_sum W.J (fun j => flipAt j (select a.val b)) (flip_inj _).injOn
      (U (emb a)) (fun _ => sq_nonneg _)
  have k := sum_le_sum (s := (univ : Finset W.M)) (fun a _ => per a)
  rw [← sum_attach W.M]
  apply k.trans
  apply (inject_sum univ emb ei.injOn (fun i => ∑ x, U i x)
    (fun i => sum_nonneg (fun x _ => sq_nonneg _))).trans
  rw [sum_comm]
  have h (x : V n) : ∑ i, U i x ≤ α*2/β := by
    rw [le_div_iff₀ hb,mul_comm]
    exact P.variance ha hb (obs x)
  exact (sum_le_sum (s := univ) (fun x _ => h x)).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul])

theorem select_inj (W : Bundle n S) (b : Bool) :
    Set.InjOn (fun a => select a b) (W.M : Set (V n × V n)) := by
  cases b
  · exact W.ok.2.2
  exact W.ok.2.1

theorem across_bias (W : Bundle n S) (law : oneIndependent (Q n) μ)
    {E : Set (Config n)} (pe : 0 < μ.real E) (d : V n × V n → Fin n)
    (link : ∀ a ∈ W.M, flipAt (d a) a.1 = a.2) (g : V n → V n)
    (inj : Function.Injective g) (comm : ∀ i x, flipAt i (g x) = g (flipAt i x)) :
    ∑ a ∈ W.M, bias μ E (edge (g a.1) (d a)) ≤ 4*cost μ E := by
  apply pair_bias law pe W.M (fun a => g a.1) (fun a => g a.2) d
  · exact fun _ x _ y e => W.ok.2.1 x y (inj e)
  · exact fun _ x _ y e => W.ok.2.2 x y (inj e)
  · intro a ha b hb h
    exact (W.ok.1 b hb).2.1 ((inj h) ▸ (W.ok.1 a ha).1)
  intro a ha
  rw [comm,link _ ha]

noncomputable def row (μ : Measure (Config n)) [IsProbabilityMeasure μ] (E : Set (Config n))
    (f : V n → Fin q) (F : Config n → V n → Label) (hs : 0 < (q:ℝ)) (C : Codes n q)
    (side : V n → Bool) (x : V n) (j : Fin n) :=
  errorAt μ E f F x + bias μ E (edge x j) + freq μ E (dust hs side x j) +
    varterm μ E (colors hs side C) true x j + varterm μ E (colors hs side C) false x j

theorem row_total (P : Forecast μ B F f H) (W : Bundle n S) (b : Bool)
    (sub : A ⊆ B)
    (pin : Pinned (separated P.law W.side) A (probes W (colors hs W.side C)) α β D)
    (ha : 0 < α) (hb : 0 < β) :
    ∑ a ∈ W.M, ∑ j ∈ W.J, row μ (A ∩ D) f F hs C W.side (select a b) j ≤
      (W.J.card:ℝ) * (16 * cost μ (A ∩ D) + 34 * Fintype.card (V n) / q) +
      W.M.card * (q:ℝ) + 2 * Fintype.card (V n) * (α*2/β) := by
  let E := A ∩ D
  have z := P.error (Set.Subset.trans Set.inter_subset_left sub) pin.pos
  have u := inject_sum W.M (fun a => select a b) (select_inj W b)
    (errorAt μ E f F) (fun _ => error_pos _)
  have k : (∑ a ∈ W.M, ∑ _j ∈ W.J, errorAt μ E f F (select a b)) ≤
      (W.J.card:ℝ) * (8*cost μ E + 34 * Fintype.card (V n) / q) := by
    simp only [sum_const,nsmul_eq_mul,← mul_sum]
    exact mul_le_mul_of_nonneg_left (u.trans z) (by positivity)
  have l : (∑ a ∈ W.M, ∑ j ∈ W.J, bias μ E (edge (select a b) j)) ≤
      (W.J.card:ℝ) * (8*cost μ E) := by
    rw [sum_comm]
    exact (sum_le_sum (s := W.J) fun j _ => move_bias P.law pin.pos W.M
      (fun a => select a b) (select_inj W b) j).trans_eq (by rw [sum_const,nsmul_eq_mul])
  have m : (∑ a ∈ W.M, ∑ j ∈ W.J, freq μ E (dust hs W.side (select a b) j)) ≤
      W.M.card * (q:ℝ) :=
    (sum_le_sum (s := W.M) fun a _ =>
      dust_total hs W.side W.J W.along μ E pin.pos (select a b)).trans_eq
        (by rw [sum_const,nsmul_eq_mul])
  have r := var_total W pin ha hb b true (color_obs P.law hs C W.side true)
  have s := var_total W pin ha hb b false (color_obs P.law hs C W.side false)
  unfold row
  simp only [sum_add_distrib]
  dsimp [E] at k l m
  linarith only [k,l,m,r,s]

end Fibre

namespace Fibre
open Finset
variable {n q : ℕ} [NeZero q] {μ : Measure (Config n)} [IsProbabilityMeasure μ]
  {hs : 0 < (q:ℝ)} {C : Codes n q} {A D B : Set (Config n)} {F : Config n → V n → Label}
  {f : V n → Fin q} {H : V n → Label} {α β t : ℝ} {l : Label}
  {side : V n → Bool}

theorem row_nonneg (E : Set (Config n)) (x : V n) (j : Fin n) :
    0 ≤ row μ E f F hs C side x j := by
  unfold row
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (error_pos _) (sq_nonneg _))
    (freq_pos ..)) (sq_nonneg _)) (sq_nonneg _)

omit [IsProbabilityMeasure μ] in
theorem bias_lb {E : Set (Config n)} {e : (Q n).edgeSet}
    (gap : c + 4*t < μ.real (onEdge e)) (ht : 0 < t) (b : bias μ E e ≤ t^2) :
    c + 3*t < freq μ E (onEdge e) := by
  unfold bias at b
  by_contra! h
  nlinarith

set_option maxHeartbeats 1000000 in
theorem row_ok (P : Forecast μ B F f H) (marks : Marked hs side A F l C)
    (sub : A ⊆ B) (pe : 0 < μ.real (A ∩ D))
    (gap : ∀ e, c + 4*t < μ.real (onEdge e)) (ht : 0 < t) (st : t ≤ 1/100000)
    (x : V n) (j : Fin n) (stay : side (flipAt j x) = side x)
    (sign : side x = true ↔ P.s x = l)
    (low : row μ (A ∩ D) f F hs C side x j ≤ t^2) :
    let Z := colors hs side C
    let u := (Z x).mass μ (A ∩ D)
    let v := (Z (flipAt j x)).mass μ (A ∩ D)
    u.b ≤ u.a ∧ c < u.dot v := by
  let E := A ∩ D
  let Z := colors hs side C
  let bv := bias μ E (edge x j)
  let av := errorAt μ E f F x
  let dv := freq μ E (dust hs side x j)
  let u := dev μ E (Z x).a (Z (flipAt j x)).a
  let v := dev μ E (Z x).b (Z (flipAt j x)).b
  have a : 0 ≤ av := error_pos _
  have b : 0 ≤ bv := sq_nonneg _
  have d : 0 ≤ dv := freq_pos ..
  change av+bv+dv+u^2+v^2 ≤ t^2 at low
  have on := bias_lb (E := E) (gap (edge x j)) ht (by
    change bv ≤ t^2
    nlinarith)
  have sm : dv ≤ t := by nlinarith
  have eu : u ≤ t := by nlinarith
  have ev : v ≤ t := by nlinarith
  have big : c < ((Z x).mass μ E).dot ((Z (flipAt j x)).mass μ E) := by
    refine horizontal on ?_ sm eu ev
    intro ω _ hw
    exact (along_marks hs side C x j stay ω hw).imp_left fun h => ⟨h,hw⟩
  refine ⟨Mass.orient ?_ big,big⟩
  let U := {ω | F ω x = P.s x}
  have pred : 51/100 ≤ freq μ E U + 100000*av :=
    P.correct (Set.Subset.trans Set.inter_subset_left sub) pe x
  have g : freq μ E (Z x).b ≤ freq μ E Uᶜ := by
    apply freq_mono' μ
    intro ω h he k
    have m := marks.sign h.1 x (v := !(side x)) he
    change F ω x = P.s x at k
    rw [k,← sign] at m
    cases e : side x <;> simp [e] at m
  rw [freq_compl μ pe] at g
  change freq μ E (Z x).b ≤ 1/2
  nlinarith [sq_nonneg u,sq_nonneg v]

theorem across_ok (P : Forecast μ B F f H) (marks : Marked hs side A F l C)
    {Idx : Type} [Fintype Idx] {Z : Idx → Set (Config n)}
    (pin : Pinned (separated P.law side) A Z α β D) (ha : 0 < α) (hb : 0 < β)
    (gap : ∀ e, c + 4*t < μ.real (onEdge e)) (ht : 0 < t) (sat : 12*Real.sqrt α ≤ t)
    (x y : V n) (i : Fin n) (link : flipAt i x = y)
    (lx : side x = true) (ry : side y = false)
    (low : bias μ (A ∩ D) (edge x i) ≤ t^2) :
    ((colors hs side C x).mass μ (A ∩ D)).dot ((colors hs side C y).mass μ (A ∩ D)) ≤
      1-c := by
  refine vertical pin ha hb sat (bias_lb (gap _) ht low)
    (fun ω h u => marks.across h.1 x i y link (by simp [lx,ry]) u) ?_ ?_ ?_ ?_
  · change exposed (inside side true) _
    have h := obs hs side C x (side x)
    rw [lx] at h
    simpa [colors,lx] using h
  · change exposed (inside side false) _
    have h := obs hs side C y (side y)
    rw [ry] at h
    simpa [colors,ry] using h
  · change exposed (inside side true) _
    have h := obs hs side C x (!(side x))
    rw [lx] at h
    simpa [colors,lx] using h
  · change exposed (inside side false) _
    have h := obs hs side C y (!(side y))
    rw [ry] at h
    simpa [colors,ry] using h

set_option maxHeartbeats 1000000 in
theorem square_cost (P : Forecast μ B F f H) (W : Bundle n (fun x => P.s x = l))
    (marks : Marked hs W.side A F l C) (sub : A ⊆ B)
    (pin : Pinned (separated P.law W.side) A (probes W (colors hs W.side C)) α β D)
    (ha : 0 < α) (hb : 0 < β) (gap : ∀ e, c + 4*t < μ.real (onEdge e))
    (ht : 0 < t) (st : t ≤ 1/100000) (sat : 12*Real.sqrt α ≤ t)
    (a : V n × V n) (ma : a ∈ W.M) (j : Fin n) (mj : j ∈ W.J)
    (i : Fin n) (link : flipAt i a.1 = a.2) :
    t^2 ≤ row μ (A ∩ D) f F hs C W.side a.1 j +
      row μ (A ∩ D) f F hs C W.side a.2 j +
      bias μ (A ∩ D) (edge a.1 i) + bias μ (A ∩ D) (edge (flipAt j a.1) i) := by
  by_contra! k
  have nn (z : V n) : 0 ≤ row μ (A ∩ D) f F hs C W.side z j := row_nonneg _ _ _
  have np (z : V n) : 0 ≤ bias μ (A ∩ D) (edge z i) := sq_nonneg _
  have lx := (W.across a ma).1
  have ry := (W.across a ma).2
  have sx : P.s a.1 = l := (W.ok.1 a ma).1
  have sy : P.s a.2 ≠ l := (W.ok.1 a ma).2.1
  obtain ⟨l1,l2⟩ := row_ok P marks sub pin.pos gap ht st a.1 j (W.along j mj _)
    (by simp [lx,sx]) (by linarith only [k,nn a.2,np a.1,np (flipAt j a.1)])
  obtain ⟨r1,r2⟩ := row_ok P marks sub pin.pos gap ht st a.2 j (W.along j mj _)
    (by simp [ry,sy]) (by linarith only [k,nn a.1,np a.1,np (flipAt j a.1)])
  refine square _ _ _ _ l1 r1 l2 r2 ?_ ?_
  · exact across_ok P marks pin ha hb gap ht sat a.1 a.2 i link lx ry (by
      linarith only [k,nn a.1,nn a.2,np (flipAt j a.1)])
  exact across_ok P marks pin ha hb gap ht sat (flipAt j a.1) (flipAt j a.2) i
    (by rw [moves i j,link]) ((W.along j mj _).trans lx) ((W.along j mj _).trans ry)
    (by linarith only [k,nn a.1,nn a.2,np a.1])

end Fibre

namespace Fibre
open Finset

variable {n q : ℕ} [NeZero q] {μ : Measure (Config n)} [IsProbabilityMeasure μ]
  {hs : 0 < (q:ℝ)} {C : Codes n q} {A D B : Set (Config n)} {F : Config n → V n → Label}
  {f : V n → Fin q} {H : V n → Label} {α β t : ℝ} {l : Label}

set_option maxHeartbeats 1200000 in
/-- Summing the lower cost of every square over the selected matching. -/
theorem global_cost (P : Forecast μ B F f H) (W : Bundle n (fun x => P.s x = l))
    (marks : Marked hs W.side A F l C) (sub : A ⊆ B)
    (pin : Pinned (separated P.law W.side) A (probes W (colors hs W.side C)) α β D)
    (ha : 0 < α) (hb : 0 < β) (gap : ∀ e, c + 4*t < μ.real (onEdge e))
    (ht : 0 < t) (st : t ≤ 1/100000) (sat : 12*Real.sqrt α ≤ t) :
    (W.M.card:ℝ)*W.J.card*t^2 ≤
      W.J.card * (40 * cost μ (A ∩ D) + 68 * Fintype.card (V n) / q) +
      2 * W.M.card * (q:ℝ) + 4 * Fintype.card (V n) * (α*2/β) := by
  have : Nonempty (Fin n) := ⟨⟨0,by have := P.dim;omega⟩⟩
  choose! d hd using fun a (h : a ∈ W.M) => adj_dir (W.ok.1 a h).2.2
  have z := sum_le_sum (s := W.M) (fun a ma => sum_le_sum (s := W.J) (fun j mj =>
    square_cost P W marks sub pin ha hb gap ht st sat a ma j mj (d a) (hd a ma)))
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at z
  have ll := row_total P W true sub pin ha hb
  have rr := row_total P W false sub pin ha hb
  simp only [select,if_true, Bool.false_eq_true,if_false] at ll rr
  have bot : (∑ a ∈ W.M, bias μ (A ∩ D) (edge a.1 (d a))) ≤ 4*cost μ (A ∩ D) :=
    across_bias W P.law pin.pos d hd id Function.injective_id (fun _ _ => rfl)
  have top : (∑ a ∈ W.M, ∑ j ∈ W.J, bias μ (A ∩ D) (edge (flipAt j a.1) (d a))) ≤
      (W.J.card:ℝ) * (4*cost μ (A ∩ D)) := by
    rw [sum_comm]
    refine (sum_le_sum (s := W.J) fun j _ => across_bias W P.law pin.pos d hd
      (flipAt j) (move_inj j) (fun i x => moves i j x)).trans_eq ?_
    rw [sum_const,nsmul_eq_mul]
  rw [show 68 * (Fintype.card (V n):ℝ) / q = 2 * (34 * (Fintype.card (V n):ℝ) / q) by ring]
  linarith only [z,ll,rr,top,mul_le_mul_of_nonneg_left bot (Nat.cast_nonneg (α := ℝ) W.J.card)]

theorem dim_card (n : ℕ) : (Fintype.card (V n):ℝ) = 2^n := by
  simp [V]

theorem bundle_pos {S : V n → Prop} (W : Bundle n S) (hn : 3 ≤ n) :
    (0:ℝ) < W.M.card ∧ (0:ℝ) < W.J.card := by
  constructor
  · by_contra! k
    have eq : (W.M.card:ℝ) = 0 := le_antisymm k (by positivity)
    have h := W.many
    rw [eq,mul_zero] at h
    exact (by positivity : (0:ℝ) < 2^n).not_ge h
  · have k : (3:ℝ) ≤ n := by exact_mod_cast hn
    linarith [W.wide]

/-- Fixed numerical requirements. The free integer q increases as a
    sufficiently large constant times the square root of the dimension. -/
structure Scale (n q : ℕ) (t α β δ : ℝ) : Prop where
  dim : 3 ≤ n
  alpha : 0 < α
  beta : 0 < β
  eps : 0 < t
  eps_hi : t ≤ 1/100000
  sat : 12 * Real.sqrt α ≤ t
  del : 0 < δ
  small : δ ≤ 1/1000000000000000
  cut : 40000000 * Real.sqrt n ≤ δ * q
  base : 1 ≤ (2:ℝ)^n / q
  big : (q:ℝ) ≤ δ * n
  enough : (q:ℝ) ≤ Real.exp ((n:ℝ)/(40000*q))
  numerical : 40 * (((1 + α) * 400 * δ + 4 * β) / α) +
    68 * δ + 6 * δ + 12 * δ * (α*2/β) < t^2

variable {δ : ℝ}

theorem Scale.sparse (h : Scale n q t α β δ) {S : V n → Prop} (W : Bundle n S) :
    (Fintype.card (V n):ℝ)/q ≤ δ * W.M.card := by
  have qp : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [dim_card,div_le_iff₀ qp]
  exact W.many.trans ((mul_le_mul_of_nonneg_right h.cut (by positivity :
    (0:ℝ) ≤ W.M.card)).trans_eq (by ring))

set_option maxHeartbeats 1200000 in
theorem no_bundle (h : Scale n q t α β δ)
    (P : Forecast μ B F f H) (W : Bundle n (fun x => P.s x = l))
    (marks : Marked hs W.side A F l C) (sub : A ⊆ B) (ap : 0 < μ.real A)
    (gap : ∀ e, c + 4*t < μ.real (onEdge e))
    (cheap : cost μ A ≤ 400 * ((Fintype.card (V n):ℝ)/q)) : False := by
  have ha := h.alpha
  have hb := h.beta
  have hd := h.del
  obtain ⟨D,pin⟩ := pin_exists (separated P.law W.side) A ap
    (probes W (colors hs W.side C)) α β
  have m := global_cost P W marks sub pin ha hb gap h.eps h.eps_hi h.sat
  have r := pin.cost hb
  rw [ids_card W] at r
  have s := h.sparse W
  obtain ⟨pm,pj⟩ := bundle_pos W P.dim
  let w := ((1+α)*400*δ+4*β)/α
  have k : cost μ (A ∩ D) ≤ w * W.M.card := by
    unfold w
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    have b := cheap.trans (mul_le_mul_of_nonneg_left s (by norm_num))
    unfold cost at b ⊢
    linarith only [r,mul_le_mul_of_nonneg_left b (show 0 ≤ 1+α by positivity)]
  have qj : (q:ℝ) ≤ 3*δ*W.J.card := by
    linarith only [h.big,mul_le_mul_of_nonneg_left W.wide hd.le]
  have dp : δ ≤ 1 := by linarith [h.small]
  have qn : (q:ℝ) ≤ 3*W.J.card := by
    linarith only [qj,mul_le_mul_of_nonneg_right dp pj.le]
  have sv : (Fintype.card (V n):ℝ) ≤ δ * W.M.card * (3*W.J.card) := by
    apply le_trans ((div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q) :
      (0:ℝ) < q)).mp s)
    exact mul_le_mul_of_nonneg_left qn (by positivity)
  have v : (40 * cost μ (A ∩ D) + 68 * Fintype.card (V n) / q) ≤
      (40*w+68*δ)*W.M.card := by
    rw [mul_div_assoc]
    linarith only [k,s]
  have z : 40*w + 68*δ + 6*δ + 12*δ*(α*2/β) < t^2 := h.numerical
  linarith only [m, mul_lt_mul_of_pos_right z (mul_pos pm pj),
    mul_le_mul_of_nonneg_left v pj.le,mul_le_mul_of_nonneg_left qj pm.le,
    mul_le_mul_of_nonneg_right sv (show 0 ≤ α*2/β by positivity)]

end Fibre

namespace Fibre
open Finset
variable {n q : ℕ} [NeZero q] {t α β δ : ℝ}

set_option maxHeartbeats 1600000 in
/-- Record the colors on the fixed sparse sample, and for each color a
    half-cube in which that color does not have a strict majority. -/
theorem forecast_exists (h : Scale (n+1) q t α β δ)
    (μ : Measure (Config (n+1))) [IsProbabilityMeasure μ] (law : oneIndependent (Q (n+1)) μ)
    (marg : ∀ e, c ≤ μ.real (onEdge e))
    (E : Set (Config (n+1))) (pe : 0 < μ.real E)
    (low : cost μ E ≤ (2:ℝ)^(n+1)/q)
    (bad : ∀ ω ∈ E, fail (openGraph (Q (n+1)) ω)) :
    ∃ (B : Set (Config (n+1))) (F : Config (n+1) → V (n+1) → Label)
      (f : V (n+1) → Fin q) (H : V (n+1) → Label),
      Nonempty (Forecast μ B F f H) ∧ 0 < μ.real B ∧
      cost μ B ≤ 300 * ((Fintype.card (V (n+1)):ℝ)/q) ∧
      ∀ a, ∃ b, ∀ ω ∈ B, 2 * (univ.filter fun x : V n => F ω (prepend b x) = a).card ≤ 2^n := by
  choose! F link small using fun ω (hω : ω ∈ E) => group_colors _ (bad ω hω)
  obtain ⟨f,size,U,sub,pu,loss⟩ := choose_sample μ E pe F h.enough
  have pp : 0 < μ.real U := lt_of_lt_of_le (by positivity) pu
  have pick (ω : Config (n+1)) (hw : ω ∈ E) (a : Label) := small ω hw a
  unfold tiny at pick
  choose! g hg using pick
  let I := (↥(takeZero f) → Label) × (Label → Bool)
  let info (ω : Config (n+1)) : I := (fun x => F ω x.val,g ω)
  obtain ⟨i,pi,bound⟩ := large_cell μ U pp info
  let B := U ∩ {ω | info ω = i}
  have hit (ω) (hw : ω ∈ B) : info ω = i := hw.2
  let H := fun x => if hh : x ∈ takeZero f then i.1 ⟨x,hh⟩ else (0 : Label)
  have mx (x : V (n+1)) : ∃ a, ∀ b, estimate f H x b ≤ estimate f H x a := by
    obtain ⟨a,_,ha⟩ := univ.exists_max_image (estimate f H x) univ_nonempty
    exact ⟨a, fun b => ha b (mem_univ _)⟩
  choose s hs using mx
  refine ⟨B,F,f,H,⟨⟨⟨s,hs⟩,h.dim,fun ω hw => link ω (sub hw.1),?_,
    fun ω hw => loss ω hw.1,marg,law⟩⟩,pi,?_,?_⟩
  · intro ω hw y hy
    rw [show H y = i.1 ⟨y,hy⟩ by simp [H,hy]]
    exact congrArg (fun z : I => z.1 ⟨y,hy⟩) (hit ω hw)
  · have ei : (Fintype.card I:ℝ) = 8^(takeZero f).card * 2^8 := by
      norm_num [I,Label]
    rw [ei,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at bound
    have ru := Real.log_le_log (by positivity : 0 < μ.real E / 2) pu
    rw [Real.log_div pe.ne' (by norm_num)] at ru
    have g8 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)
    have g2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    have hh := mul_le_mul_of_nonneg_left g8 (Nat.cast_nonneg (α := ℝ) (takeZero f).card)
    rw [dim_card,mul_div_assoc] at size
    rw [dim_card]
    unfold cost B
    unfold cost at low
    push_cast at bound
    linarith only [low,h.base,hh,g2,size,ru,bound]
  intro a
  refine ⟨i.2 a,?_⟩
  intro ω hw
  have eq : g ω a = i.2 a := congrArg (fun z : I => z.2 a) (hit ω hw)
  rw [← eq]
  exact hg ω (sub hw.1) a

theorem label_max (s : V n → Label) : ∃ a, 1/1000 ≤ vol (fun x => s x = a) := by
  have all : ∑ a, vol (fun x => s x = a) = 1 := by
    unfold vol
    rw [← sum_div,sum_comm]
    have one (x) : (∑ a, ind (s x = a)) = 1 := by
      rw [ind_sum,show (univ.filter fun a => s x = a) = {s x} by ext; simp [eq_comm]]
      simp
    simp_rw [one]
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one,dim_card,div_self (by positivity)]
  by_contra! k
  have u := sum_le_sum (s := univ) fun a _ => (k a).le
  rw [all,sum_const,card_univ,nsmul_eq_mul] at u
  norm_num [Label] at u

variable {μ : Measure (Config (n+1))} [IsProbabilityMeasure μ]
  {B : Set (Config (n+1))} {F : Config (n+1) → V (n+1) → Label}
  {f : V (n+1) → Fin q} {H : V (n+1) → Label}

set_option maxHeartbeats 1200000 in
theorem minority (h : Scale (n+1) q t α β δ) (P : Forecast μ B F f H)
    (pb : 0 < μ.real B)
    (costB : cost μ B ≤ 300 * ((Fintype.card (V (n+1)):ℝ)/q))
    (a : Label) (b : Bool) (minor : ∀ ω ∈ B,
      2 * (univ.filter fun x : V n => F ω (prepend b x) = a).card ≤ 2^n) :
    vol (fun x => P.s x = a) ≤ 1-1/1000 := by
  let z := fun x : V n => prepend b x
  let miss := fun x : V (n+1) => ind (¬P.s x = a)
  have u (x : V n) : 51/100 ≤ freq μ B {ω | F ω (z x) = a} +
      miss (z x) + 100000*errorAt μ B f F (z x) := by
    by_cases h : P.s (z x) = a
    · have g := P.correct (E := B) (Set.Subset.rfl) pb (z x)
      simpa [miss,ind,h] using g
    have hm : miss (z x) = 1 := by simp [miss,ind,h]
    linarith [freq_pos μ B {ω | F ω (z x) = a},
      error_pos (μ := μ) (f := f) (F := F) (E := B) (z x)]
  have v := sum_le_sum (s := univ) fun x _ => u x
  rw [sum_const,card_univ,nsmul_eq_mul,dim_card,sum_add_distrib,sum_add_distrib,← mul_sum] at v
  have bnd : (∑ x : V n, freq μ B {ω | F ω (z x) = a}) ≤ (2:ℝ)^n/2 := by
    simp_rw [← mean_pred μ B (fun ω => F ω (z _) = a)]
    rw [← mean_sum μ B univ (fun ω x => ind (F ω (z x) = a))]
    apply mean_le μ pb
    intro ω hw
    rw [ind_sum]
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
    exact_mod_cast minor ω hw
  have inj : Function.Injective z := by
    intro x y e
    have eq := congrArg (splitCube n) e
    simpa [z,split_pre] using eq
  have err := (inject_sum univ z inj.injOn (errorAt μ B f F)
    (fun _ => error_pos _)).trans (P.error Set.Subset.rfl pb)
  have ql : (1000000000000000:ℝ) ≤ q := by
    have k := h.cut
    have r : 1 ≤ Real.sqrt (↑(n+1):ℝ) := by
      rw [Real.one_le_sqrt];simp
    nlinarith [mul_le_mul_of_nonneg_right h.small (Nat.cast_nonneg (α := ℝ) q)]
  have qp : (0:ℝ) < q := by linarith
  have zsm : (Fintype.card (V (n+1)):ℝ)/q ≤ 2^(n+1)/1000000000000000 := by
    rw [dim_card]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) ql
  have loss := inject_sum univ z inj.injOn miss (fun _ => ind_pos _)
  have vc := vol_compl (fun x => P.s x = a)
  change (∑ x,miss x) / (2:ℝ)^(n+1) = 1-vol (fun x => P.s x = a) at vc
  rw [div_eq_iff (by positivity)] at vc
  rw [mul_div_assoc] at err
  by_contra! large
  rw [pow_succ] at zsm vc
  have low := mul_lt_mul_of_pos_right large (show 0 < (2:ℝ)^n by positivity)
  linarith only [low,zsm,vc,loss,bnd,err,costB,v,pow_pos (by norm_num : (0:ℝ) < 2) n]

end Fibre

namespace Fibre
open Finset

theorem pick_constants {p : ℝ} (hp : c < p) :
    ∃ t α β δ : ℝ, c + 4*t < p ∧ 0 < α ∧ 0 < β ∧ 0 < t ∧ t ≤ 1/100000 ∧
      12 * Real.sqrt α ≤ t ∧ 0 < δ ∧ δ ≤ 1/1000000000000000 ∧
      40 * (((1 + α) * 400 * δ + 4 * β) / α) +
        68 * δ + 6 * δ + 12 * δ * (α*2/β) < t^2 := by
  obtain ⟨t,ht,up⟩ := exists_between (lt_min (by norm_num : (0:ℝ) < 1/100000)
    (by linarith : (0:ℝ) < (p-c)/4))
  have s := lt_min_iff.mp up
  let α := (t/12)^2
  let β := α*t^2/1000
  have ha : 0 < α := by unfold α; positivity
  have hb : 0 < β := by unfold β; positivity
  let L := 40 * ((1+α)*400/α) + 68 + 6 + 12*(α*2/β)
  have hl : 0 < L := by unfold L; positivity
  obtain ⟨δ,hd,hδ⟩ := exists_between (lt_min (by norm_num : (0:ℝ) < 1/1000000000000000)
    (by positivity : (0:ℝ) < (t^2/2)/L))
  obtain ⟨r,k⟩ := lt_min_iff.mp hδ
  refine ⟨t,α,β,δ,by linarith [s.2],ha,hb,ht,s.1.le,?_,hd,r.le,?_⟩
  · unfold α
    rw [Real.sqrt_sq (by positivity)]
    linarith
  have e : 40 * (4 * β / α) = 160*t^2/1000 := by
    unfold β
    field_simp
    ring
  have l := (lt_div_iff₀ hl).mp k
  unfold L at l
  rw [add_div,← div_mul_eq_mul_div]
  linarith only [l,e,sq_nonneg t]

theorem large_rate {n q K : ℝ} (hn : 0 < n) (hq : 0 < q)
    (u : q ≤ K*Real.sqrt n) (v : 6400000000*K^3 ≤ Real.sqrt n) :
    q ≤ Real.exp (n/(40000*q)) := by
  let x := n/(80000*q)
  have xp : 0 ≤ x := by unfold x; positivity
  have k : q ≤ x^2 := by
    unfold x
    rw [div_pow,le_div_iff₀ (by positivity)]
    have f := pow_le_pow_left₀ hq.le u 3
    have z : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn.le
    calc
      q * (80000 * q) ^ 2 = 6400000000*q^3 := by ring
      _ ≤ 6400000000*(K*Real.sqrt n)^3 := by gcongr
      _ = (6400000000*K^3) * Real.sqrt n ^ 3 := by ring
      _ ≤ Real.sqrt n * Real.sqrt n ^ 3 := mul_le_mul_of_nonneg_right v (by positivity)
      _ = n^2 := by rw [show Real.sqrt n * Real.sqrt n ^ 3 = (Real.sqrt n ^ 2)^2 by ring,z]
  have l : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  refine k.trans ((pow_le_pow_left₀ xp l 2).trans_eq ?_)
  rw [sq,← Real.exp_add,show x+x = n/(40000*q) by unfold x;field_simp; ring]

set_option maxHeartbeats 1000000 in
theorem scales {p : ℝ} (hp : c < p) (L : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ q : ℕ, 0 < q ∧ ∃ t α β δ : ℝ, c + 4*t < p ∧
      Scale n q t α β δ ∧ L ≤ (2:ℝ)^n / q := by
  obtain ⟨t,α,β,δ,gap,ha,hb,ht,st,sat,hd,hi,num⟩ := pick_constants hp
  let K := 40000000/δ + 1
  have hk : 0 < K := by unfold K; positivity
  have atinf : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3,atinf.eventually (eventually_ge_atTop 1),
    atinf.eventually (eventually_ge_atTop (K/δ)),atinf.eventually (eventually_ge_atTop (L*K)),
    atinf.eventually (eventually_ge_atTop (6400000000*K^3))] with n hn h1 hu hl he
  have npos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let q := ⌈40000000/δ * Real.sqrt n⌉₊
  have lo : 40000000/δ * Real.sqrt n ≤ (q:ℝ) := Nat.le_ceil _
  have qp : (0:ℝ) < q := lt_of_lt_of_le (by positivity) lo
  have qu : (q:ℝ) ≤ K * Real.sqrt n := by
    have f : (q:ℝ) < 40000000/δ * Real.sqrt n + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    unfold K
    linarith
  have sq := Real.sq_sqrt npos.le
  have ub : (q:ℝ) ≤ δ*n := by
    have k := (div_le_iff₀ hd).mp hu
    calc
      _ ≤ _ := qu
      _ ≤ Real.sqrt n * δ * Real.sqrt n := mul_le_mul_of_nonneg_right k (by positivity)
      _ = _ := by rw [mul_right_comm,← pow_two,sq,mul_comm]
  have a : (n:ℝ) ≤ 2^n := by exact_mod_cast n.lt_two_pow_self.le
  have b : (1:ℝ) ≤ 2^n / q := by
    apply (le_div_iff₀ qp).mpr
    linarith [mul_le_mul_of_nonneg_right hi npos.le]
  refine ⟨q,by exact_mod_cast qp,t,α,β,δ,gap,⟨hn,ha,hb,ht,st,sat,hd,hi,?_,b,ub,
    large_rate npos qp qu he,num⟩,?_⟩
  · have f : (40000000*Real.sqrt (n:ℝ))/δ ≤ q := by rw [div_mul_eq_mul_div] at lo;exact lo
    linarith [(div_le_iff₀ hd).mp f]
  rcases le_total L 0 with k|k
  · linarith
  rw [le_div_iff₀ qp]
  apply le_trans _ a
  have g := mul_le_mul_of_nonneg_left qu k
  have u := mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg (n:ℝ))
  nlinarith only [g,u,sq]

end Fibre

namespace Fibre
open Finset

variable {n q : ℕ} [NeZero q] {t α β δ : ℝ}

set_option maxHeartbeats 1800000 in
/-- Failure cannot have probability at least exp (−2^(n+1) / q). The cost
    of fixing the two lists of large-component bits fits the remaining
    budget for applying the square estimate. -/
theorem exclude_failure (h : Scale (n+1) q t α β δ)
    (μ : Measure (Config (n+1))) [IsProbabilityMeasure μ] (law : oneIndependent (Q (n+1)) μ)
    (gap : ∀ e, c + 4*t < μ.real (onEdge e))
    (E : Set (Config (n+1))) (pe : 0 < μ.real E)
    (low : cost μ E ≤ (2:ℝ)^(n+1)/q)
    (bad : ∀ ω ∈ E, fail (openGraph (Q (n+1)) ω)) : False := by
  have qp : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨B,F,f,H,⟨P⟩,pb,costB,minors⟩ :=
    forecast_exists h μ law (fun e => by linarith [gap e,h.eps]) E pe low bad
  obtain ⟨l,lo⟩ := label_max P.s
  obtain ⟨b,mn⟩ := minors l
  have hi := minority h P pb costB l b mn
  obtain ⟨W⟩ := choose_bundle (fun x => P.s x = l) h.dim lo hi
  choose! C hc using fun ω (hw : ω ∈ B) => encodes qp W.side ω (F ω) l (P.good ω hw)
  obtain ⟨u,pa,logb⟩ := large_cell μ B pb C
  let A := B ∩ {ω | C ω = u}
  have mk : Marked qp W.side A F l u := by
    refine ⟨fun ω hω => P.good ω hω.1,?_⟩
    intro ω hω x i v
    have eq : C ω = u := hω.2
    rw [← eq]
    exact hc ω hω.1 x i v
  refine no_bundle h P W mk Set.inter_subset_left pa gap ?_
  have e : (Fintype.card (Codes (n+1) (q:ℝ)) : ℝ) =
      (2^⌈(2:ℝ)^(n+1) / (q:ℝ)⌉₊:ℝ)^2 := by simp [Codes]
  rw [e,Real.log_pow,Real.log_pow] at logb
  push_cast at logb
  have ceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ (2:ℝ)^(n+1)/(q:ℝ))
  have lg := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have k := mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg (α := ℝ) ⌈(2:ℝ)^(n+1)/(q:ℝ)⌉₊)
  rw [dim_card] at costB ⊢
  unfold cost at costB ⊢
  unfold A
  linarith only [costB,logb,k,ceil,h.base]

def win (n : ℕ) := {ω : Configuration (pairQ n) | ∃ v, ∀ b : Bool,
  Nat.card (V n) < 2 * {w | (openGraph (pairQ n) ω).Reachable v (b,w)}.ncard}

theorem bridge (n : ℕ) (ω : Configuration (pairQ n))
    (h : ¬fail (openGraph (Q (n+1)) (fun e => ω ((cubeMap n).mapEdgeSet e)))) : ω ∈ win n := by
  unfold fail at h
  push Not at h
  obtain ⟨x,hx⟩ := h
  refine ⟨cubeMap n x,fun b => ?_⟩
  have card : Nat.card (V n) = 2^n := by rw [Nat.card_eq_fintype_card]; simp [V]
  rw [card]
  apply (hx b).trans_le
  apply Nat.mul_le_mul_left
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_
  intro y hy
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/reductions/arxiv-2106.08674.R1.lean#L96-L107 (via LTS Wiki)
  have hR := pullReach (cubeMap n) ω (x := x) (y := prepend b y) (mem_filter.mp hy).2
  have eq : cubeMap n (prepend b y) = (b,y) := split_pre b y
  rw [eq] at hR
  exact hR

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/reductions/arxiv-2106.08674.R1.lean#L23-L35 (via LTS Wiki)
set_option maxHeartbeats 1200000 in
/-- Uniform two-fibre estimate. -/
theorem paired_cube_test : H3 := by
  intro p hp _ u hu
  have η : 0 < 1-u := by linarith
  have ev := (tendsto_add_atTop_nat 1).eventually (scales (p := p) hp (-Real.log (1-u)))
  filter_upwards [ev] with n hn
  obtain ⟨q,hq,t,α,β,δ,gt,h,large⟩ := hn
  let _ : NeZero q := ⟨hq.ne'⟩
  change ∀ μ : Measure (Configuration (pairQ n)), IsProbabilityMeasure μ →
    oneIndependent (pairQ n) μ → (∀ e, p ≤ μ.real (onEdge e)) → u ≤ μ.real (win n)
  intro μ inst law marg
  let f := cubeMap n
  let R : Configuration (pairQ n) → Config (n+1) := fun ω e => ω (f.mapEdgeSet e)
  let ν := μ.map R
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/reductions/arxiv-2106.08674.R1.lean#L82-L85 (via LTS Wiki)
  have mr : Measurable R := coords f
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/reductions/arxiv-2106.08674.R1.lean#L36-L42 (via LTS Wiki)
  have pi : IsProbabilityMeasure ν := prob_map (μ := μ) mr
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/reductions/arxiv-2106.08674.R1.lean#L73-L81 (via LTS Wiki)
  have ind : oneIndependent (Q (n+1)) ν := restrict_ind law f (splitCube n).injective
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/reductions/arxiv-2106.08674.R1.lean#L86-L95 (via LTS Wiki)
  have m : ∀ e, p ≤ ν.real (onEdge e) := marginals (μ := μ) (p := p) marg f
  let E := {ω : Config (n+1) | fail (openGraph (Q (n+1)) ω)}
  have small : ν.real E ≤ 1-u := by
    by_contra! g
    have pos := η.trans g
    have lo : cost ν E ≤ (2:ℝ)^(n+1)/q :=
      (neg_le_neg (Real.log_le_log η g.le)).trans large
    exact exclude_failure h ν ind (fun e => gt.trans_le (m e)) E pos lo (fun _ hw => hw)
  have prob : u ≤ ν.real Eᶜ := by rw [probReal_compl_eq_one_sub (ms E)]; linarith
  change u ≤ ((μ.map R) Eᶜ).toReal at prob
  rw [Measure.map_apply mr (ms _)] at prob
  have inc : R ⁻¹' Eᶜ ⊆ win n := fun ω hw => bridge n ω hw
  exact prob.trans (measureReal_mono (μ := μ) inc)

end Fibre

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_08674.main := by
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H1.lean#L333-L335 (via LTS Wiki)
  have lower : H1 := OMA.provedH1
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/proofs/arxiv-2106.08674.R1.H2.lean#L418-L430 (via LTS Wiki)
  have planar : H2 := OMA.provedH2
  have paired : H3 := Fibre.paired_cube_test
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c0b0982e482dfaa5a0fcc1e0fc2a126a69798d/reductions/arxiv-2106.08674.R1.lean#L275-L320 (via LTS Wiki)
  exact OMA.R_arxiv_2106_08674_R1.main lower planar paired
