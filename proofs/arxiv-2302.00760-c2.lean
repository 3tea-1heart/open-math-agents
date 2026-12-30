import OMAStatements.S_arxiv_2302_00760_c2

open MeasureTheory Filter

namespace OMA.P_arxiv_2302_00760_c2

/-- step of the depth: letter `0` goes to the parent, letter `1` stays, the others go to children -/
def st {b : ℕ} (a : Fin (b+2)) : ℤ := if a.val = 0 then -1 else if a.val = 1 then 0 else 1

lemma st_mem {b : ℕ} (a : Fin (b+2)) : -1 ≤ st a ∧ st a ≤ 1 := by unfold st; split_ifs <;> simp

section Tree
variable {V : Type} {G : SimpleGraph V}

lemma parent_unique (hG : G.IsTree) (o : V) {v u u' : V} (h : G.Adj u v) (h' : G.Adj u' v)
    (hd : G.dist o v = G.dist o u + 1) (hd' : G.dist o v = G.dist o u' + 1) : u = u' := by
  obtain ⟨p, hp, hpl⟩ := hG.1.exists_path_of_dist o u
  obtain ⟨p', hp', hpl'⟩ := hG.1.exists_path_of_dist o u'
  have key : ∀ {x : V} (q : G.Walk o x), q.length = G.dist o x → G.dist o v = G.dist o x + 1 →
      v ∉ q.support := by
    intro x q hq hx hv
    classical
    have := SimpleGraph.dist_le (q.takeUntil v hv)
    have := q.length_takeUntil_le_length hv
    omega
  have h1 := hp.concat (key p hpl hd) h
  have h2 := hp'.concat (key p' hpl' hd') h'
  have := (hG.existsUnique_path o v).unique h1 h2
  exact (SimpleGraph.Walk.concat_inj this).1

lemma exists_parent (hG : G.IsTree) (o : V) {v : V} (hv : v ≠ o) :
    ∃ u, G.Adj u v ∧ G.dist o v = G.dist o u + 1 := by
  obtain ⟨p, hp, hpl⟩ := hG.1.exists_path_of_dist v o
  cases p with
  | nil => exact absurd rfl hv
  | cons h q =>
    rename_i u
    refine ⟨u, h.symm, ?_⟩
    rcases hG.dist_eq_dist_add_one_of_adj o h with h1 | h1
    · exact h1
    · have := SimpleGraph.dist_le q
      simp only [SimpleGraph.Walk.length_cons] at hpl
      rw [G.dist_comm (u := v)] at hpl
      rw [G.dist_comm (u := u)] at this
      omega

/-- everything we need to know about the tree -/
structure Lab (G : SimpleGraph V) (o : V) (b : ℕ) (par : V → V) (lab : V → Fin (b+2) → V) : Prop where
  inj : ∀ v, Function.Injective (lab v)
  mem : ∀ v u, (∃ a, lab v a = u) ↔ (v = u ∨ G.Adj v u)
  dep : ∀ v, v ≠ o → ∀ a, (G.dist o (lab v a) : ℤ) = G.dist o v + st a
  dep0 : ∀ a, st a ≤ G.dist o (lab o a)
  par1 : ∀ v, v ≠ o → G.Adj v (par v) ∧ G.dist o v = G.dist o (par v) + 1
  par2 : ∀ u v, G.Adj u v → G.dist o v = G.dist o u + 1 → par v = u ∧ v ≠ o
  adj : ∀ u v, G.Adj u v → G.dist o v = G.dist o u + 1 ∨ G.dist o u = G.dist o v + 1

lemma exists_lab [G.LocallyFinite] (hG : G.IsTree) (o : V) (b : ℕ)
    (hr : G.IsRegularOfDegree (b+1)) : ∃ par lab, Lab G o b par lab := by
  classical
  have hpar : ∀ v, ∃ u, v ≠ o → G.Adj u v ∧ G.dist o v = G.dist o u + 1 := by
    intro v
    by_cases h : v = o
    · exact ⟨v, fun h' => absurd h h'⟩
    · obtain ⟨u, hu⟩ := exists_parent hG o h
      exact ⟨u, fun _ => hu⟩
  choose par hpar using hpar
  have hcard : ∀ v, (insert v (G.neighborFinset v)).card = b + 2 := by
    intro v
    rw [Finset.card_insert_of_notMem (by simp), G.card_neighborFinset_eq_degree, hr v]
  have hne : ∀ u v, G.Adj u v → G.dist o v = G.dist o u + 1 → v ≠ o := by
    rintro u v h h1 rfl
    simp at h1
  -- the labelling
  have hlab : ∀ v, ∃ l : Fin (b+2) → V, Function.Injective l ∧
      (∀ u, (∃ a, l a = u) ↔ (v = u ∨ G.Adj v u)) ∧
      (v ≠ o → l 0 = par v) ∧ l 1 = v := by
    intro v
    by_cases hv : v = o
    · have e := (insert v (G.neighborFinset v)).equivFinOfCardEq (hcard v)
      have hv' : v ∈ insert v (G.neighborFinset v) := by simp
      let e' := (Equiv.swap (e ⟨v, hv'⟩) 1).trans e.symm
      refine ⟨fun a => (e' a : V), fun a a' h => e'.injective (Subtype.ext h), ?_,
        fun h => absurd hv h, by simp [e']⟩
      intro u
      constructor
      · rintro ⟨a, rfl⟩
        have := (e' a).2
        simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at this
        exact this.imp Eq.symm id
      · intro h
        refine ⟨e'.symm ⟨u, ?_⟩, by simp⟩
        simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset]
        exact h.imp Eq.symm id
    · have hpv := (hpar v hv).1
      set T := insert v (G.neighborFinset v) with hT
      have hmemv : v ∈ T := by simp [hT]
      have hmemp : par v ∈ T := by simp [hT, hpv.symm]
      have hpvne : par v ≠ v := hpv.ne
      obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (s := ({0,1} : Finset (Fin (b+2))))
        (t := T) (f := fun a => if a = 0 then par v else v) (by simp [hT, hr v])
        (by
          intro x hx
          simp only [Finset.mem_image] at hx
          obtain ⟨a, _, rfl⟩ := hx
          split_ifs <;> assumption)
        (by
          intro x hx y hy hxy
          have h01 : (1 : Fin (b+2)) ≠ 0 := by simp
          dsimp only at hxy
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · rfl
          · rw [if_pos rfl, if_neg h01] at hxy; exact absurd hxy hpvne
          · rw [if_pos rfl, if_neg h01] at hxy; exact absurd hxy.symm hpvne
          · rfl)
      refine ⟨fun a => (g a : V), fun a a' h => g.injective (Subtype.ext h), ?_, ?_⟩
      · intro u
        constructor
        · rintro ⟨a, rfl⟩
          have := (g a).2
          simp only [hT, Finset.mem_insert, SimpleGraph.mem_neighborFinset] at this
          exact this.imp Eq.symm id
        · intro h
          refine ⟨g.symm ⟨u, ?_⟩, by simp⟩
          simp only [hT, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
          exact h.imp Eq.symm id
      · have h0 := hg 0 (by simp)
        have h1 := hg 1 (by simp)
        simp only [if_true] at h0
        rw [if_neg (by simp)] at h1
        exact ⟨fun _ => h0, h1⟩
  choose lab h1 h2 h3 using hlab
  refine ⟨par, lab, h1, h2, ?_, ?_, fun v hv => ⟨(hpar v hv).1.symm, (hpar v hv).2⟩, ?_, ?_⟩
  · intro v hv a
    have h0 := (h3 v).1 hv
    have h1' := (h3 v).2
    unfold st
    split_ifs with ha ha
    · have : a = 0 := Fin.ext ha
      rw [this, h0]
      have := (hpar v hv).2
      omega
    · have : a = 1 := Fin.ext (by simpa using ha)
      rw [this, h1']; simp
    · have hav : lab v a ≠ v := by
        intro h
        have := h1 v (h.trans h1'.symm)
        rw [this] at ha; simp at ha
      have hap : lab v a ≠ par v := by
        intro h
        have := h1 v (h.trans h0.symm)
        rw [this] at ha; simp_all
      have hadj : G.Adj v (lab v a) := ((h2 v _).1 ⟨a, rfl⟩).resolve_left (Ne.symm hav)
      rcases hG.dist_eq_dist_add_one_of_adj o hadj with h | h
      · exact absurd (parent_unique hG o hadj.symm (hpar v hv).1 h (hpar v hv).2) hap
      · omega
  · intro a
    by_cases ha : a = 1
    · subst ha; simp [st]
    · have hne' : lab o a ≠ o := fun h => ha (h1 o (h.trans (h3 o).2.symm))
      have := hG.1.pos_dist_of_ne hne'.symm
      have := (st_mem a).2
      omega
  · intro u v h hd
    have hv := hne u v h hd
    exact ⟨parent_unique hG o (hpar v hv).1 h (hpar v hv).2 hd, hv⟩
  · intro u v h
    exact (hG.dist_eq_dist_add_one_of_adj o h).symm

end Tree

abbrev Sq (b : ℕ) := ℕ → Fin (b+2)

section Base
variable {b : ℕ}

noncomputable def unif (b : ℕ) : Measure (Fin (b+2)) := (PMF.uniformOfFintype (Fin (b+2))).toMeasure

instance : IsProbabilityMeasure (unif b) := by unfold unif; infer_instance

lemma unif_singleton (a : Fin (b+2)) : unif b {a} = ((b+2 : ℕ) : ENNReal)⁻¹ := by
  rw [unif, PMF.toMeasure_apply_singleton _ _ (by measurability)]
  simp

noncomputable def Pm (b : ℕ) : Measure (Sq b) := Measure.infinitePi (fun _ => unif b)

instance : IsProbabilityMeasure (Pm b) := by unfold Pm; infer_instance

def pre (n : ℕ) (ω : Sq b) : Fin n → Fin (b+2) := fun i => ω i
def ext (n : ℕ) (w : Fin n → Fin (b+2)) : Sq b := fun i => if h : i < n then w ⟨i, h⟩ else 0
def blk (m n : ℕ) (ω : Sq b) : Fin n → Fin (b+2) := fun i => ω (m + i)

/-- `E` depends only on the first `n` letters -/
def Det (n : ℕ) (E : Set (Sq b)) : Prop := ∀ ω ω' : Sq b, (∀ i < n, ω i = ω' i) → (ω ∈ E ↔ ω' ∈ E)

/-- cylinders of length `n` have the right measure -/
def Cyl (ν : Measure (Sq b)) (n : ℕ) : Prop :=
  ∀ x : Sq b, ν.real {ω | ∀ i < n, ω i = x i} = (((b:ℝ)+2)^n)⁻¹

lemma measurable_pre (n : ℕ) : Measurable (pre n : Sq b → _) := by unfold pre; fun_prop
lemma measurable_blk (m n : ℕ) : Measurable (blk m n : Sq b → _) := by unfold blk; fun_prop

lemma pre_ext (n : ℕ) (w : Fin n → Fin (b+2)) : pre n (ext n w) = w := by
  funext i; simp [pre, ext]

lemma Det.eq_pre {n : ℕ} {E : Set (Sq b)} (h : Det n E) : E = pre n ⁻¹' {w | ext n w ∈ E} := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  exact h _ _ (fun i hi => by simp [ext, pre, hi])

lemma Det.meas {n : ℕ} {E : Set (Sq b)} (h : Det n E) : MeasurableSet E := by
  rw [h.eq_pre]; exact measurable_pre n (Set.toFinite _).measurableSet

lemma Det.mono {m n : ℕ} {E : Set (Sq b)} (h : Det m E) (hmn : m ≤ n) : Det n E :=
  fun ω ω' h' => h ω ω' (fun i hi => h' i (hi.trans_le hmn))

lemma Det.inter {n : ℕ} {E F : Set (Sq b)} (h : Det n E) (h' : Det n F) : Det n (E ∩ F) :=
  fun ω ω' h'' => and_congr (h ω ω' h'') (h' ω ω' h'')

lemma Det.of_fun {n : ℕ} {β : Type*} {f : Sq b → β} (hf : ∀ ω ω' : Sq b, (∀ i < n, ω i = ω' i) → f ω = f ω')
    (B : Set β) : Det n (f ⁻¹' B) := fun ω ω' h => by
  simp only [Set.mem_preimage, hf ω ω' h]

lemma cyl_Pm (n : ℕ) : Cyl (Pm b) n := by
  intro x
  have : {ω : Sq b | ∀ i < n, ω i = x i} = Set.pi (Finset.range n) (fun i => {x i}) := by
    ext ω; simp
  rw [this, Measure.real, Pm, Measure.infinitePi_pi _ (fun i _ => by measurability)]
  simp [unif_singleton, ENNReal.toReal_inv]
  norm_cast

open Classical in
lemma Det.count {ν : Measure (Sq b)} [IsFiniteMeasure ν] {n : ℕ} (hν : Cyl ν n) {E : Set (Sq b)}
    (h : Det n E) :
    ν.real E = (Finset.univ.filter (fun w : Fin n → Fin (b+2) => ext n w ∈ E)).card * (((b:ℝ)+2)^n)⁻¹ := by
  have h1 : E = ⋃ w ∈ Finset.univ.filter (fun w : Fin n → Fin (b+2) => ext n w ∈ E),
      {ω : Sq b | ∀ i < n, ω i = ext n w i} := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iUnion, Set.mem_ofPred_eq,
      exists_prop]
    constructor
    · intro hω
      refine ⟨pre n ω, (h _ _ (fun i hi => by simp [ext, pre, hi])).1 hω, fun i hi => by simp [ext, pre, hi]⟩
    · rintro ⟨w, hw, hw'⟩
      exact (h _ _ hw').2 hw
  conv_lhs => rw [h1]
  rw [measureReal_biUnion_finset]
  · rw [Finset.sum_congr rfl (fun w _ => hν (ext n w))]
    simp
  · intro w _ w' _ hne
    refine Set.disjoint_left.2 fun ω h1 h2 => hne ?_
    funext i
    have a1 := h1 i i.2
    have a2 := h2 i i.2
    simp only [ext, i.2, dif_pos] at a1 a2
    exact a1.symm.trans a2
  · intro w _
    exact Det.meas (n := n) (fun ω ω' h => by
      simp only [Set.mem_ofPred_eq]
      exact forall₂_congr fun i hi => by rw [h i hi])

lemma eq_Pm {ν : Measure (Sq b)} [IsProbabilityMeasure ν] (h : ∀ K, ∃ n, K ≤ n ∧ Cyl ν n) : ν = Pm b := by
  refine ext_of_generate_finite {E | ∃ n, Det n E} ?_ ?_ ?_ (by simp)
  · apply le_antisymm
    · refine iSup_le fun i => ?_
      rintro _ ⟨T, _, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨i+1, fun ω ω' h => by simp [h i (by omega)]⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro E ⟨n, hn⟩
      exact hn.meas
  · rintro E ⟨n, hn⟩ F ⟨m, hm⟩ _
    exact ⟨max n m, (hn.mono (le_max_left _ _)).inter (hm.mono (le_max_right _ _))⟩
  · rintro E ⟨n, hn⟩
    obtain ⟨m, hnm, hm⟩ := h n
    have h1 := (hn.mono hnm).count hm
    have h2 := (hn.mono hnm).count (cyl_Pm m)
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
    exact h1.trans h2.symm

open Classical in
/-- independence of the first `m` letters and the next `n` ones -/
lemma indep_blk {m n : ℕ} {C : Set (Sq b)} (hC : Det m C) (B : Set (Fin n → Fin (b+2))) :
    (Pm b).real (C ∩ blk m n ⁻¹' B) =
      (Pm b).real C * ((Finset.univ.filter (· ∈ B)).card * (((b:ℝ)+2)^n)⁻¹) := by
  have hB : Det (m+n) (blk m n ⁻¹' B : Set (Sq b)) := Det.of_fun (fun ω ω' h => by
    funext i; exact h _ (by omega)) B
  rw [((hC.mono (Nat.le_add_right m n)).inter hB).count (cyl_Pm _), hC.count (cyl_Pm _)]
  have : (Finset.univ.filter (fun w : Fin (m+n) → Fin (b+2) => ext (m+n) w ∈ C ∩ blk m n ⁻¹' B)).card
      = (Finset.univ.filter (fun w : Fin m → Fin (b+2) => ext m w ∈ C)).card *
        (Finset.univ.filter (fun w : Fin n → Fin (b+2) => w ∈ B)).card := by
    rw [← Finset.card_product]
    symm
    refine Finset.card_bij' (fun p _ => Fin.append p.1 p.2)
      (fun w _ => (fun i => w (Fin.castAdd n i), fun i => w (Fin.natAdd m i))) ?_ ?_ ?_ ?_
    · rintro ⟨u, v⟩ h
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff, Set.mem_preimage]
      refine ⟨(hC _ _ fun i hi => ?_).1 h.1, ?_⟩
      · have : (⟨i, by omega⟩ : Fin (m+n)) = Fin.castAdd n ⟨i, hi⟩ := rfl
        simp only [ext, hi, dif_pos, show i < m + n by omega]
        rw [this, Fin.append_left]
      · convert h.2
        funext i
        have : (⟨m+i, by omega⟩ : Fin (m+n)) = Fin.natAdd m i := rfl
        simp only [blk, ext, show m + (i:ℕ) < m + n by omega, dif_pos]
        rw [this, Fin.append_right]
    · intro w h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff, Set.mem_preimage] at h
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨(hC _ _ fun i hi => ?_).1 h.1, ?_⟩
      · simp only [ext, hi, dif_pos, show i < m + n by omega]; rfl
      · convert h.2 with i
        simp only [blk, ext, show m + (i:ℕ) < m + n by omega, dif_pos]; rfl
    · rintro ⟨u, v⟩ _
      simp
    · intro w _
      exact Fin.append_castAdd_natAdd
  refine (congrArg (fun k : ℕ => (k:ℝ) * _) (Eq.trans (by congr!) this)).trans ?_
  rw [pow_add]
  push_cast
  field_simp

open Classical in
lemma prob_blk (m n : ℕ) (B : Set (Fin n → Fin (b+2))) :
    (Pm b).real (blk m n ⁻¹' B) = (Finset.univ.filter (· ∈ B)).card * (((b:ℝ)+2)^n)⁻¹ := by
  have := indep_blk (C := Set.univ) (m := m) (fun _ _ _ => by simp) B
  simpa using this

lemma indep_blk' {m n : ℕ} {C : Set (Sq b)} (hC : Det m C) (B : Set (Fin n → Fin (b+2))) :
    (Pm b).real (C ∩ blk m n ⁻¹' B) = (Pm b).real C * (Pm b).real (blk m n ⁻¹' B) := by
  rw [indep_blk hC, prob_blk]

end Base

section Maj
variable {b : ℕ} {V : Type} {G : SimpleGraph V} {o : V} {par : V → V} {lab : V → Fin (b+2) → V}

def wS {n : ℕ} (w : Fin n → Fin (b+2)) : ℤ := ∑ i, st (w i)

lemma sum_letters (F : ℤ → ℝ) : ∑ a : Fin (b+2), F (st a) = F (-1) + F 0 + b * F 1 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have : ∀ i : Fin b, st (i.succ.succ : Fin (b+2)) = 1 := by intro i; simp [st]
  simp [st]
  ring

lemma num_step (hb : 1 ≤ b) (c j : ℝ) (hc : 0 ≤ c) (k : ℕ → ℝ)
    (hs : ∑ i ∈ Finset.range (b+2), k i = (b+2) * j)
    (h0 : b * j ≤ k 0) (h1 : (b+1) * j ≤ k 0 + k 1) :
    ∑ i ∈ Finset.range (b+2), min 1 (c * k i) ≤ ∑ a : Fin (b+2), min 1 (c * (b:ℝ)^(-st a) * j) := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  rw [sum_letters (fun z => min 1 (c * (b:ℝ)^(-z) * j))]
  rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hs ⊢
  have e1 : c * (b:ℝ)^(-(-1:ℤ)) * j = b * (c * j) := by simp; ring
  have e2 : c * (b:ℝ)^(-(0:ℤ)) * j = c * j := by simp
  have e3 : c * (b:ℝ)^(-(1:ℤ)) * j = c * j / b := by rw [zpow_neg_one]; field_simp
  rw [e1, e2, e3]
  simp only [zero_add] at hs ⊢
  have A : ∑ i ∈ Finset.range b, min 1 (c * k (i+1+1)) ≤ b := by
    calc _ ≤ ∑ i ∈ Finset.range b, (1:ℝ) := Finset.sum_le_sum fun i _ => min_le_left _ _
      _ = b := by simp
  have B : ∑ i ∈ Finset.range b, min 1 (c * k (i+1+1)) ≤ c * ∑ i ∈ Finset.range b, k (i+1+1) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => min_le_right _ _
  set X := ∑ i ∈ Finset.range b, k (i+1+1)
  set Y := ∑ i ∈ Finset.range b, min 1 (c * k (i+1+1))
  have m1 := min_le_left (1:ℝ) (c * k 0)
  have m2 := min_le_right (1:ℝ) (c * k 0)
  have m3 := min_le_left (1:ℝ) (c * k 1)
  have m4 := min_le_right (1:ℝ) (c * k 1)
  have g1 : c * (b * j) ≤ c * k 0 := mul_le_mul_of_nonneg_left h0 hc
  have g2 : c * ((b+1) * j) ≤ c * (k 0 + k 1) := mul_le_mul_of_nonneg_left h1 hc
  have g3 : c * (X + k 1 + k 0) = c * ((b+2) * j) := by rw [hs]
  have hbp : (0:ℝ) < b := by linarith
  have hbig : 1 ≤ c * j → (1:ℝ) ≤ b * (c * j) := fun h => one_le_mul_of_one_le_of_one_le hb' h
  rcases le_total (b:ℝ) (c * j) with h | h
  · rw [min_eq_left (hbig (hb'.trans h)), min_eq_left (show (1:ℝ) ≤ c*j by linarith),
      min_eq_left (show (1:ℝ) ≤ c * j / b by rw [le_div_iff₀ hbp]; linarith)]
    linarith
  · have r3 : min 1 (c * j / b) = c * j / b := min_eq_right (by rw [div_le_iff₀ hbp]; linarith)
    have r3' : (b:ℝ) * (c * j / b) = c * j := by field_simp
    rw [r3, r3']
    rcases le_total 1 (c * j) with h' | h'
    · rw [min_eq_left (hbig h'), min_eq_left h']
      linarith
    · rw [min_eq_right h']
      rcases le_total 1 (b * (c * j)) with h'' | h''
      · rw [min_eq_left h'']; linarith
      · rw [min_eq_right h'']; linarith

open Classical in
lemma iso_step (hL : Lab G o b par lab) (hb : 1 ≤ b) {T : Type} [Fintype T] (q : V → ℝ) (Q : ℝ) (hQ : 0 ≤ Q)
    (c : T → ℝ) (hc : ∀ w, 0 ≤ c w)
    (hq : ∀ J : Finset V, ∑ v ∈ J, q v ≤ Q * ∑ w, min 1 (c w * J.card)) (J : Finset V) :
    ∑ v ∈ J, ∑ a, q (lab v a) ≤ Q * ∑ w, ∑ a : Fin (b+2), min 1 (c w * (b:ℝ)^(-st a) * J.card) := by
  let N : V → Finset V := fun v => Finset.univ.image (lab v)
  have hN : ∀ v u, u ∈ N v ↔ (v = u ∨ G.Adj v u) := by
    intro v u; rw [← hL.mem]; simp [N]
  have hNs : ∀ v u, u ∈ N v ↔ v ∈ N u := by
    intro v u; rw [hN, hN, G.adj_comm, eq_comm]
  have hNc : ∀ v, (N v).card = b + 2 := by
    intro v; simp only [N]; rw [Finset.card_image_of_injective _ (hL.inj v)]; simp
  let U : Finset V := J.biUnion N
  let n : V → ℕ := fun u => (J.filter (fun v => u ∈ N v)).card
  have hn : ∀ u, n u ≤ b + 2 := by
    intro u
    rw [← hNc u]
    exact Finset.card_le_card fun v hv => (hNs v u).1 (Finset.mem_filter.1 hv).2
  let K : ℕ → Finset V := fun i => U.filter (fun u => i < n u)
  have layer : ∀ f : V → ℝ, ∑ v ∈ J, ∑ a, f (lab v a) = ∑ i ∈ Finset.range (b+2), ∑ u ∈ K i, f u := by
    intro f
    have e1 : ∀ v ∈ J, ∑ a, f (lab v a) = ∑ u ∈ U, if u ∈ N v then f u else 0 := by
      intro v hv
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.2 (Finset.subset_biUnion_of_mem N hv)]
      simp only [N]
      rw [Finset.sum_image (fun a _ a' _ h => hL.inj v h)]
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    have e2 : ∀ i ∈ Finset.range (b+2), ∑ u ∈ K i, f u = ∑ u ∈ U, if i < n u then f u else 0 := by
      intro i _; simp only [K]; rw [Finset.sum_filter]
    rw [Finset.sum_congr rfl e2, Finset.sum_comm (s := Finset.range (b+2)) (t := U)]
    refine Finset.sum_congr rfl fun (u : V) _ => ?_
    rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const]
    congr 1
    have : (Finset.range (b+2)).filter (fun i => i < n u) = Finset.range (n u) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]
      have := hn u; omega
    rw [this, Finset.card_range]
  let Ch : V → Finset V := fun v => (N v).filter (fun u => G.dist o u = G.dist o v + 1)
  have hCh : ∀ v, b ≤ (Ch v).card := by
    intro v
    have h1 : N v ⊆ Ch v ∪ {v, par v} := by
      intro u hu
      rcases (hN v u).1 hu with h | h
      · simp [h]
      · rcases hL.adj v u h with h' | h'
        · simp only [Finset.mem_union]; left
          exact Finset.mem_filter.2 ⟨hu, h'⟩
        · simp [(hL.par2 u v h.symm h').1]
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h3 : ({v, par v} : Finset V).card ≤ 2 := Finset.card_le_two
    rw [hNc] at h2; omega
  have hChp : ∀ v u, u ∈ Ch v → par u = v ∧ u ≠ v := by
    intro v u hu
    have h1 := (Finset.mem_filter.1 hu).1
    have h2 := (Finset.mem_filter.1 hu).2
    have hne : u ≠ v := by rintro rfl; omega
    exact ⟨(hL.par2 v u (((hN v u).1 h1).resolve_left (Ne.symm hne)) h2).1, hne⟩
  let D : Finset V := J.biUnion Ch
  have hD : b * J.card ≤ D.card := by
    rw [Finset.card_biUnion]
    · calc b * J.card = ∑ v ∈ J, b := by simp [mul_comm]
        _ ≤ ∑ v ∈ J, (Ch v).card := Finset.sum_le_sum fun v _ => hCh v
    · intro v _ v' _ hne
      refine Finset.disjoint_left.2 fun u h1 h2 => hne ?_
      rw [← (hChp v u h1).1, ← (hChp v' u h2).1]
  have hJU : ∀ v ∈ J, v ∈ U := fun v hv => Finset.mem_biUnion.2 ⟨v, hv, (hN v v).2 (Or.inl rfl)⟩
  have hD0 : D ∪ J ⊆ K 0 := by
    intro u hu
    have : ∃ v ∈ J, u ∈ N v := by
      rcases Finset.mem_union.1 hu with h | h
      · obtain ⟨v, hv, hu⟩ := Finset.mem_biUnion.1 h
        exact ⟨v, hv, (Finset.mem_filter.1 hu).1⟩
      · exact ⟨u, h, (hN u u).2 (Or.inl rfl)⟩
    obtain ⟨v, hv, huv⟩ := this
    refine Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨v, hv, huv⟩, ?_⟩
    exact Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨hv, huv⟩⟩
  have hD1 : D ∩ J ⊆ K 1 := by
    intro u hu
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hu
    obtain ⟨v, hv, huv⟩ := Finset.mem_biUnion.1 h1
    refine Finset.mem_filter.2 ⟨hJU u h2, ?_⟩
    refine Finset.one_lt_card.2 ⟨u, Finset.mem_filter.2 ⟨h2, (hN u u).2 (Or.inl rfl)⟩, v,
      Finset.mem_filter.2 ⟨hv, (Finset.mem_filter.1 huv).1⟩, (hChp v u huv).2⟩
  have k0 : b * J.card ≤ (K 0).card :=
    hD.trans (Finset.card_le_card (Finset.subset_union_left.trans hD0))
  have k1 : (b + 1) * J.card ≤ (K 0).card + (K 1).card := by
    have := Finset.card_union_add_card_inter D J
    have := Finset.card_le_card hD0
    have := Finset.card_le_card hD1
    nlinarith
  have ks : ∑ i ∈ Finset.range (b+2), ((K i).card : ℝ) = (b+2) * J.card := by
    have := layer (fun _ => 1)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    rw [← this]; simp; ring
  rw [layer q]
  calc ∑ i ∈ Finset.range (b+2), ∑ u ∈ K i, q u
      ≤ ∑ i ∈ Finset.range (b+2), Q * ∑ w, min 1 (c w * (K i).card) :=
        Finset.sum_le_sum fun i _ => hq _
    _ = Q * ∑ w, ∑ i ∈ Finset.range (b+2), min 1 (c w * (K i).card) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) hQ
        exact num_step hb (c w) J.card (hc w) (fun i => ((K i).card : ℝ)) ks
          (by exact_mod_cast k0) (by exact_mod_cast k1)

/-- the walk driven by letters -/
def walk (lab : V → Fin (b+2) → V) (o : V) (π : ℕ → Equiv.Perm V) : ℕ → Sq b → V
  | 0, _ => o
  | t+1, ω => π (t+1) (lab (walk lab o π t ω) (ω t))

lemma walk_det (π : ℕ → Equiv.Perm V) (t : ℕ) (ω ω' : Sq b) (h : ∀ i < t, ω i = ω' i) :
    walk lab o π t ω = walk lab o π t ω' := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [walk]; rw [ih (fun i hi => h i (by omega)), h t (by omega)]

lemma walk_step (hL : Lab G o b par lab) (π : ℕ → Equiv.Perm V) {t : ℕ} {C : Set (Sq b)} (hC : Det t C) (v : V) :
    (Pm b).real (C ∩ {ω | walk lab o π (t+1) ω = v}) =
      ((b:ℝ)+2)⁻¹ * ∑ a, (Pm b).real (C ∩ {ω | walk lab o π t ω = lab ((π (t+1)).symm v) a}) := by
  set u := (π (t+1)).symm v with hu
  have hc : ∀ a, ∃ a', lab (lab u a) a' = u := by
    intro a
    rw [hL.mem]
    exact ((hL.mem u _).1 ⟨a, rfl⟩).imp Eq.symm (fun h => h.symm)
  choose code hcode using hc
  have hdet : ∀ x, Det t (C ∩ {ω | walk lab o π t ω = x}) := fun x =>
    hC.inter (Det.of_fun (f := walk lab o π t) (walk_det π t) {x})
  have e : C ∩ {ω | walk lab o π (t+1) ω = v} =
      ⋃ a ∈ (Finset.univ : Finset (Fin (b+2))), ((C ∩ {ω | walk lab o π t ω = lab u a}) ∩
        blk t 1 ⁻¹' {w | w 0 = code a}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, walk, Set.mem_iUnion, Set.mem_preimage, blk,
      Finset.mem_univ, exists_prop, true_and]
    rw [show ∀ x, (π (t+1) x = v ↔ x = u) from fun x => by rw [hu, Equiv.eq_symm_apply]]
    constructor
    · rintro ⟨h1, h2⟩
      have : ∃ a, lab u a = walk lab o π t ω := by
        rw [hL.mem]
        exact ((hL.mem _ _).1 ⟨_, h2⟩).imp Eq.symm (fun h => h.symm)
      obtain ⟨a, ha⟩ := this
      refine ⟨a, ⟨h1, ha.symm⟩, ?_⟩
      apply hL.inj (lab u a)
      rw [hcode a]
      simpa [ha] using h2
    · rintro ⟨a, ⟨h1, h2⟩, h3⟩
      refine ⟨h1, ?_⟩
      rw [h2]
      have := hcode a
      simp only [Fin.val_zero, add_zero] at h3
      rw [h3]; exact this
  rw [e, measureReal_biUnion_finset, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [indep_blk (hdet _)]
    have : (Finset.univ.filter (fun w : Fin 1 → Fin (b+2) => w ∈ {w : Fin 1 → Fin (b+2) | w 0 = code a})).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨fun _ => code a, ?_⟩
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.mem_singleton]
      constructor
      · intro h; funext i; rw [Subsingleton.elim i 0, h]
      · rintro rfl; rfl
    rw [show ∀ (k : ℕ) , k = 1 → ((k:ℝ) * (((b:ℝ)+2)^1)⁻¹) = ((b:ℝ)+2)⁻¹ from fun k hk => by rw [hk]; simp]
    · ring
    · exact Eq.trans (by congr!) this
  · intro a _ a' _ hne
    refine Set.disjoint_left.2 fun ω h1 h2 => hne (hL.inj u ?_)
    exact h1.1.2.symm.trans h2.1.2
  · intro a _
    exact (hdet _).meas.inter (measurable_blk _ _ (Set.toFinite _).measurableSet)

/-- the comparison with the biased walk on the integers -/
lemma maj (hL : Lab G o b par lab) (hb : 1 ≤ b) (π : ℕ → Equiv.Perm V) {m : ℕ} {C : Set (Sq b)} (hC : Det m C)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v, (Pm b).real (C ∩ {ω | walk lab o π m ω = v}) ≤ (Pm b).real C * c) (s : ℕ) (J : Finset V) :
    ∑ v ∈ J, (Pm b).real (C ∩ {ω | walk lab o π (m+s) ω = v}) ≤
      (Pm b).real C * (((b:ℝ)+2)^s)⁻¹ * ∑ w : Fin s → Fin (b+2), min 1 (c * (b:ℝ)^(-wS w) * J.card) := by
  classical
  have hdet : ∀ x t, m ≤ t → Det t (C ∩ {ω | walk lab o π t ω = x}) := fun x t ht =>
    (hC.mono ht).inter (Det.of_fun (f := walk lab o π t) (walk_det π t) {x})
  induction s generalizing J with
  | zero =>
    simp only [add_zero, pow_zero, inv_one, mul_one, Finset.univ_unique, Finset.sum_singleton, wS,
      Finset.univ_eq_empty, Finset.sum_empty, neg_zero, zpow_zero]
    rw [mul_min_of_nonneg _ _ measureReal_nonneg]
    refine le_min ?_ ?_
    · rw [mul_one, ← measureReal_biUnion_finset]
      · exact measureReal_mono (Set.iUnion₂_subset fun v _ => Set.inter_subset_left)
      · intro v _ v' _ hne
        exact Set.disjoint_left.2 fun ω h1 h2 => hne (h1.2.symm.trans h2.2)
      · intro v _; exact (hdet v m le_rfl).meas
    · calc _ ≤ ∑ v ∈ J, (Pm b).real C * c := Finset.sum_le_sum fun v _ => h v
        _ = _ := by simp; ring
  | succ s ih =>
    have h1 := iso_step hL hb (fun v => (Pm b).real (C ∩ {ω | walk lab o π (m+s) ω = v}))
      ((Pm b).real C * (((b:ℝ)+2)^s)⁻¹) (by positivity) (fun w : Fin s → Fin (b+2) => c * (b:ℝ)^(-wS w))
      (fun w => by positivity) ih (J.map (π (m+s+1)).symm.toEmbedding)
    rw [Finset.sum_map, Finset.card_map] at h1
    have h3 : ∑ v ∈ J, (Pm b).real (C ∩ {ω | walk lab o π (m + (s+1)) ω = v}) =
      ((b:ℝ)+2)⁻¹ * ∑ v ∈ J, ∑ a, (Pm b).real (C ∩ {ω | walk lab o π (m+s) ω = lab ((π (m+s+1)).symm v) a}) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun v _ => walk_step hL π (hC.mono (Nat.le_add_right m s)) v)
    rw [h3]
    have h2 : ∑ w : Fin (s+1) → Fin (b+2), min 1 (c * (b:ℝ)^(-wS w) * J.card) =
        ∑ w : Fin s → Fin (b+2), ∑ a : Fin (b+2), min 1 (c * (b:ℝ)^(-wS w) * (b:ℝ)^(-st a) * J.card) := by
      rw [← Fintype.sum_prod_type', ← (Fin.snocEquiv (fun _ => Fin (b+2))).sum_comp,
        ← (Equiv.prodComm _ _).sum_comp]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hb0 : (b:ℝ) ≠ 0 := by positivity
      have : wS (Fin.snoc p.1 p.2 : Fin (s+1) → Fin (b+2)) = wS p.1 + st p.2 := by
        simp [wS, Fin.sum_univ_castSucc]
      simp only [Equiv.prodComm_apply, Fin.snocEquiv, Equiv.coe_fn_mk, Prod.fst_swap, Prod.snd_swap]
      rw [this, neg_add, zpow_add₀ hb0, ← mul_assoc c]
    rw [h2]
    calc _ ≤ ((b:ℝ)+2)⁻¹ * _ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by rw [pow_succ, mul_inv]; ring

end Maj

section Srt
variable {b : ℕ}

open Classical in
lemma sort_perm {Z : Type} [Fintype Z] (f g : Z → ℝ) (E : ℕ)
    (h : ∀ x, (Finset.univ.filter (fun z => f z ≤ x)).card ≤ (Finset.univ.filter (fun z => g z ≤ x)).card + E) :
    ∃ σ : Equiv.Perm Z, (Finset.univ.filter (fun z => f z < g (σ z))).card ≤ E := by
  by_cases hE : Fintype.card Z ≤ E
  · exact ⟨1, (Finset.card_le_univ _).trans hE⟩
  push Not at hE
  set N := Fintype.card Z with hN
  let e0 : Fin N ≃ Z := (Fintype.equivFin Z).symm
  let ef : Fin N ≃ Z := (Tuple.sort (f ∘ e0)).trans e0
  let eg : Fin N ≃ Z := (Tuple.sort (g ∘ e0)).trans e0
  have mf : Monotone (f ∘ ef) := Tuple.monotone_sort (f ∘ e0)
  have mg : Monotone (g ∘ eg) := Tuple.monotone_sort (g ∘ e0)
  have : NeZero N := ⟨by omega⟩
  let k : Fin N := ⟨E, hE⟩
  let σ : Equiv.Perm Z := (ef.symm.trans (Equiv.subRight k)).trans eg
  refine ⟨σ, ?_⟩
  have key : ∀ i : Fin N, E ≤ i.val → g (σ (ef i)) ≤ f (ef i) := by
    intro i hi
    have h1 : σ (ef i) = eg (i - k) := by simp [σ]
    have h2 : (i - k).val = i.val - E := Fin.sub_val_of_le (b := k) (Fin.le_def.2 hi)
    rw [h1]
    by_contra hcon
    push Not at hcon
    have c1 : i.val + 1 ≤ (Finset.univ.filter (fun z => f z ≤ f (ef i))).card := by
      have : (Finset.Iic i).map ef.toEmbedding ⊆ Finset.univ.filter (fun z => f z ≤ f (ef i)) := by
        intro z hz
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hz
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, mf (Finset.mem_Iic.1 hj)⟩
      have := Finset.card_le_card this
      rwa [Finset.card_map, Fin.card_Iic] at this
    have c2 : (Finset.univ.filter (fun z => g z ≤ f (ef i))).card ≤ i.val - E := by
      have : Finset.univ.filter (fun z => g z ≤ f (ef i)) ⊆ (Finset.Iio (i-k)).map eg.toEmbedding := by
        intro z hz
        have hz := (Finset.mem_filter.1 hz).2
        refine Finset.mem_map.2 ⟨eg.symm z, Finset.mem_Iio.2 ?_, by simp⟩
        by_contra hc
        push Not at hc
        have := mg hc
        simp only [Function.comp, Equiv.apply_symm_apply] at this
        linarith
      have := Finset.card_le_card this
      rwa [Finset.card_map, Fin.card_Iio, h2] at this
    have := h (f (ef i))
    omega
  have : Finset.univ.filter (fun z => f z < g (σ z)) ⊆ (Finset.Iio k).map ef.toEmbedding := by
    intro z hz
    have hz := (Finset.mem_filter.1 hz).2
    refine Finset.mem_map.2 ⟨ef.symm z, Finset.mem_Iio.2 ?_, by simp⟩
    by_contra hc
    push Not at hc
    have := key (ef.symm z) (Fin.le_def.1 hc)
    simp only [Equiv.apply_symm_apply] at this
    linarith
  have := Finset.card_le_card this
  rwa [Finset.card_map, Fin.card_Iio] at this

open Classical in
lemma sort_seq {N : ℕ} {C : Set (Sq b)} (hC : Det N C) (f g : Sq b → ℝ)
    (hf : ∀ ω ω' : Sq b, (∀ i < N, ω i = ω' i) → f ω = f ω')
    (hg : ∀ ω ω' : Sq b, (∀ i < N, ω i = ω' i) → g ω = g ω') (e : ℝ)
    (h : ∀ x, (Pm b).real (C ∩ {ω | f ω ≤ x}) ≤ (Pm b).real (C ∩ {ω | g ω ≤ x}) + e) :
    ∃ σ : Sq b → Sq b, Measurable σ ∧
      (∀ B, Det N B → (Pm b).real (C ∩ σ ⁻¹' B) = (Pm b).real (C ∩ B)) ∧
      (Pm b).real (C ∩ {ω | f ω < g (σ ω)}) ≤ e := by
  have he : 0 ≤ e := by
    have h0 : ∃ x : ℝ, ∀ w : Fin N → Fin (b+2), ¬ (g (ext N w) ≤ x) := by
      obtain ⟨x, hx⟩ := (Set.finite_range (fun w : Fin N → Fin (b+2) => g (ext N w))).bddBelow
      exact ⟨x - 1, fun w hw => by linarith [hx ⟨w, rfl⟩]⟩
    obtain ⟨x, hx⟩ := h0
    have := h x
    have e1 : C ∩ {ω | g ω ≤ x} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ h'
      apply hx (pre N ω)
      rwa [hg (ext N (pre N ω)) ω (fun i hi => by simp [ext, pre, hi])]
    rw [e1] at this
    simp only [measureReal_empty, zero_add] at this
    exact measureReal_nonneg.trans this
  set M : ℝ := ((b:ℝ)+2)^N with hM
  have hMpos : 0 < M := by positivity
  let p : (Fin N → Fin (b+2)) → Prop := fun w => ext N w ∈ C
  have cnt : ∀ F : Set (Sq b), Det N F → (Pm b).real (C ∩ F) =
      ((Finset.univ.filter (fun z : Subtype p => ext N z.1 ∈ F)).card : ℝ) * M⁻¹ := by
    intro F hF
    rw [(hC.inter hF).count (cyl_Pm N)]
    congr 2
    rw [← Finset.card_map (Function.Embedding.subtype p)]
    congr 1
    ext w
    simp [p, and_comm]
  have dle : ∀ (f : Sq b → ℝ), (∀ ω ω' : Sq b, (∀ i < N, ω i = ω' i) → f ω = f ω') → ∀ x,
      Det N {ω | f ω ≤ x} := fun f hf x => Det.of_fun (f := f) hf (Set.Iic x)
  obtain ⟨σ, hσ⟩ := sort_perm (fun z : Subtype p => f (ext N z.1)) (fun z => g (ext N z.1)) ⌊e * M⌋₊ (by
    intro x
    have h1 := h x
    rw [cnt _ (dle f hf x), cnt _ (dle g hg x)] at h1
    simp only [Set.mem_ofPred_eq] at h1
    have := mul_le_mul_of_nonneg_right h1 hMpos.le
    rw [add_mul, inv_mul_cancel_right₀ hMpos.ne', inv_mul_cancel_right₀ hMpos.ne'] at this
    by_contra hcon
    push Not at hcon
    have h2 := Nat.lt_floor_add_one (e * M)
    have h3 : ((_ : ℕ) : ℝ) ≤ ((_ : ℕ) : ℝ) := Nat.cast_le.2 (Nat.succ_le_of_lt hcon)
    push_cast at h3
    linarith)
  let τ : Equiv.Perm (Fin N → Fin (b+2)) := Equiv.Perm.ofSubtype σ
  have hτ : ∀ z : Subtype p, τ z.1 = (σ z).1 := fun z => Equiv.Perm.ofSubtype_apply_of_mem σ z.2
  let s : Sq b → Sq b := fun ω => ext N (τ (pre N ω))
  have sdet : ∀ ω ω' : Sq b, (∀ i < N, ω i = ω' i) → s ω = s ω' := by
    intro ω ω' h
    have : pre N ω = pre N ω' := by funext i; exact h i i.2
    simp only [s, this]
  have sext : ∀ z : Subtype p, s (ext N z.1) = ext N (σ z).1 := by
    intro z; simp only [s, pre_ext, hτ]
  refine ⟨s, ?_, ?_, ?_⟩
  · have : Measurable (fun w : Fin N → Fin (b+2) => ext N (τ w)) := measurable_of_finite _
    exact this.comp (measurable_pre N)
  · intro B hB
    rw [cnt _ (Det.of_fun sdet B), cnt B hB]
    congr 2
    simp only [Set.mem_preimage, sext]
    exact Finset.card_equiv σ (by simp)
  · have d : Det N {ω | f ω < g (s ω)} :=
      Det.of_fun (f := fun ω => f ω < g (s ω)) (fun ω ω' h => by rw [hf ω ω' h, sdet ω ω' h]) {q | q}
    rw [cnt _ d]
    simp only [Set.mem_ofPred_eq, sext]
    rw [← div_eq_mul_inv, div_le_iff₀ hMpos]
    exact (Nat.cast_le.2 hσ).trans (Nat.floor_le (by positivity))

end Srt

section Hoeff
variable {b : ℕ}

def SS (m n : ℕ) (ω : Sq b) : ℤ := ∑ i ∈ Finset.range n, st (ω (m+i))

lemma SS_blk (m n : ℕ) (ω : Sq b) : SS m n ω = wS (blk m n ω) := by
  rw [SS, wS, Finset.sum_range]; rfl

/-- the speed -/
noncomputable def spd (b : ℕ) : ℝ := ((b:ℝ) - 1) / (b + 2)

lemma hoeff (f : Fin (b+2) → ℝ) (hf : ∀ a, f a ∈ Set.Icc (-1:ℝ) 1) (m n : ℕ) {l : ℝ} (hl : 0 ≤ l) :
    (Pm b).real {ω | l ≤ ∑ i ∈ Finset.range n, (f (ω (m+i)) - (∑ a, f a) / (b+2))} ≤
      Real.exp (-l^2 / (2 * n)) := by
  have hmean : ∀ i, ∫ ω : Sq b, f (ω i) ∂(Pm b) = (∑ a, f a) / (b+2) := by
    intro i
    have mp := measurePreserving_eval_infinitePi (fun _ : ℕ => unif b) i
    have : ∫ ω : Sq b, f (ω i) ∂(Pm b) = ∫ a, f a ∂(unif b) := by
      rw [← mp.map_eq, integral_map mp.measurable.aemeasurable (measurable_of_finite f).aestronglyMeasurable]
      rfl
    rw [this, integral_fintype (Integrable.of_finite)]
    simp only [Measure.real, unif_singleton, smul_eq_mul]
    rw [← Finset.mul_sum, ENNReal.toReal_inv, div_eq_inv_mul, ENNReal.toReal_natCast]
    push_cast; rfl
  have hind : ProbabilityTheory.iIndepFun (fun (i : ℕ) (ω : Sq b) => f (ω (m+i)) - (∑ a, f a) / (b+2)) (Pm b) := by
    have := ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => unif b)
      (X := fun _ a => f a - (∑ a, f a) / (b+2)) (fun _ => measurable_of_finite _)
    exact this.precomp (g := fun i : ℕ => m + i) (fun i j h => by simpa using h)
  have := ProbabilityTheory.HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hind (c := 1) (n := n)
    (fun i _ => by
      have h1 := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := Pm b) (X := fun ω : Sq b => f (ω (m+i)))
        (a := -1) (b := 1) (Measurable.aemeasurable (by fun_prop (disch := exact measurable_of_finite _)))
        (Eventually.of_forall fun ω => hf _)
      rw [hmean] at h1
      convert h1 using 1
      rw [← NNReal.coe_inj]
      norm_num) hl
  simpa using this


lemma sum_st : (∑ a : Fin (b+2), (st a : ℝ)) / (b+2) = spd b := by
  rw [sum_letters (fun z => (z:ℝ)), spd]; push_cast; ring

lemma hoeff_up (m n : ℕ) {l : ℝ} (hl : 0 ≤ l) :
    (Pm b).real {ω | spd b * n + l ≤ SS m n ω} ≤ Real.exp (-l^2 / (2 * n)) := by
  have := hoeff (fun a : Fin (b+2) => (st a : ℝ)) (fun a => ⟨by exact_mod_cast (st_mem a).1, by exact_mod_cast (st_mem a).2⟩)
    m n hl
  convert this using 3
  ext ω
  rw [sum_st, SS]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  constructor <;> intro h <;> linarith

lemma hoeff_down (m n : ℕ) {l : ℝ} (hl : 0 ≤ l) :
    (Pm b).real {ω | (SS m n ω : ℝ) ≤ spd b * n - l} ≤ Real.exp (-l^2 / (2 * n)) := by
  have := hoeff (fun a : Fin (b+2) => -(st a : ℝ)) (fun a => ⟨by have := (st_mem a).2; rw [neg_le_neg_iff]; exact_mod_cast this,
      by have := (st_mem a).1; rw [neg_le]; exact_mod_cast this⟩)
    m n hl
  convert this using 3
  ext ω
  rw [Finset.sum_neg_distrib, neg_div, sum_st, SS]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_neg_distrib]
  push_cast
  constructor <;> intro h <;> linarith

end Hoeff

section Flip
variable {b : ℕ}

/-- maximum of the walk in which letter `0` is a down step and letter `2` an up step -/
def Mx : List (Fin (b+2)) → ℕ
  | [] => 0
  | a :: w => if a.val = 0 then Mx w - 1 else if a.val = 2 then Mx w + 1 else Mx w

/-- turn the up step that first reaches the maximum into a down step -/
def fl : List (Fin (b+2)) → List (Fin (b+2))
  | [] => []
  | a :: w => if Mx w = 0 then (if a.val = 2 then 0 :: w else a :: w) else a :: fl w

lemma fl_length (w : List (Fin (b+2))) : (fl w).length = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [fl]; split_ifs <;> simp [ih]

lemma Mx_fl (w : List (Fin (b+2))) (h : 1 ≤ Mx w) : Mx (fl w) + 1 = Mx w := by
  induction w with
  | nil => simp [Mx] at h
  | cons a w ih =>
    simp only [Mx] at h
    by_cases h0 : Mx w = 0
    · by_cases h2 : a.val = 2
      · simp [fl, h0, h2, Mx]
      · simp [h0, h2] at h
    · have := ih (by omega)
      simp only [fl, h0, if_false, Mx]
      split_ifs at h ⊢ <;> omega

lemma fl_inj (w w' : List (Fin (b+2))) (h : 1 ≤ Mx w) (h' : 1 ≤ Mx w') (e : fl w = fl w') : w = w' := by
  induction w generalizing w' with
  | nil => simp [Mx] at h
  | cons a w ih =>
    cases w' with
    | nil => simp [Mx] at h'
    | cons a' w' =>
      by_cases h0 : Mx w = 0
      · have h2 : a.val = 2 := by
          by_contra h2; simp [Mx, h0, h2] at h
        by_cases h0' : Mx w' = 0
        · have h2' : a'.val = 2 := by
            by_contra h2'; simp [Mx, h0', h2'] at h'
          simp only [fl, h0, h0', h2, h2', if_true, List.cons.injEq, true_and] at e
          rw [e, Fin.ext (h2.trans h2'.symm)]
        · simp only [fl, h0, h0', h2, if_true, if_false, List.cons.injEq] at e
          have h3 := Mx_fl w' (by omega)
          rw [← e.2, h0] at h3
          rw [← e.1] at h'
          simp only [Mx, Fin.val_zero, if_true] at h'
          omega
      · by_cases h0' : Mx w' = 0
        · have h2' : a'.val = 2 := by
            by_contra h2'; simp [Mx, h0', h2'] at h'
          simp only [fl, h0, h0', h2', if_true, if_false, List.cons.injEq] at e
          have h3 := Mx_fl w (by omega)
          rw [e.2, h0'] at h3
          rw [e.1] at h
          simp only [Mx, Fin.val_zero, if_true] at h
          omega
        · simp only [fl, h0, h0', if_false, List.cons.injEq] at e
          rw [e.1, ih w' (by omega) (by omega) e.2]

/-- partial sums of a word -/
def lS (k : ℕ) (w : List (Fin (b+2))) : ℤ := ((w.take k).map st).sum

lemma lS_fl (w : List (Fin (b+2))) (k : ℕ) : lS k (fl w) ≤ lS k w := by
  induction w generalizing k with
  | nil => simp [fl]
  | cons a w ih =>
    cases k with
    | zero => simp [lS]
    | succ k =>
      have h1 := ih k
      simp only [lS] at h1
      have h2 := (st_mem a).1
      simp only [fl, lS]
      split_ifs
      · simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
        have : st (0 : Fin (b+2)) = -1 := by simp [st]
        omega
      · rfl
      · simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; omega

lemma lS_fl_total (w : List (Fin (b+2))) (h : 1 ≤ Mx w) (k : ℕ) (hk : w.length ≤ k) :
    lS k (fl w) = lS k w - 2 := by
  induction w generalizing k with
  | nil => simp [Mx] at h
  | cons a w ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      simp only [List.length_cons] at hk
      by_cases h0 : Mx w = 0
      · have h2 : a.val = 2 := by
          by_contra h2; simp [Mx, h0, h2] at h
        simp only [fl, lS, h0, h2, if_true, List.take_succ_cons, List.map_cons, List.sum_cons]
        have h3 : st (0 : Fin (b+2)) = -1 := by simp [st]
        have h4 : st a = 1 := by simp [st, h2]
        omega
      · have := ih (by omega) k (by omega)
        simp only [lS] at this
        simp only [fl, lS, h0, if_false, List.take_succ_cons, List.map_cons, List.sum_cons]
        omega

lemma fl_iter (x : ℕ) : ∀ w : List (Fin (b+2)), (fl^[x] w).length = w.length ∧
    (∀ k, lS k (fl^[x] w) ≤ lS k w) ∧ (x ≤ Mx w → Mx (fl^[x] w) + x = Mx w ∧
      ∀ k, w.length ≤ k → lS k (fl^[x] w) = lS k w - 2 * x) := by
  induction x with
  | zero => intro w; simp
  | succ x ih =>
    intro w
    obtain ⟨h1, h2, h3⟩ := ih w
    rw [Function.iterate_succ_apply']
    refine ⟨(fl_length _).trans h1, fun k => (lS_fl _ k).trans (h2 k), fun h => ?_⟩
    obtain ⟨h4, h5⟩ := h3 (by omega)
    refine ⟨by have := Mx_fl (fl^[x] w) (by omega); omega, fun k hk => ?_⟩
    rw [lS_fl_total _ (by omega) k (by omega), h5 k hk]
    push_cast; ring

lemma fl_iter_inj (x : ℕ) : ∀ w w' : List (Fin (b+2)), x ≤ Mx w → x ≤ Mx w' → fl^[x] w = fl^[x] w' → w = w' := by
  induction x with
  | zero => intro w w' _ _ h; simpa using h
  | succ x ih =>
    intro w w' h h' e
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at e
    have h1 := ((fl_iter x w).2.2 (by omega)).1
    have h2 := ((fl_iter x w').2.2 (by omega)).1
    exact ih w w' (by omega) (by omega) (fl_inj _ _ (by omega) (by omega) e)

/-- number of words of length `n` whose maximum is below `x` -/
def Un (b n x : ℕ) : ℕ := (Finset.univ.filter (fun w : Fin n → Fin (b+2) => Mx (List.ofFn w) < x)).card

lemma Un_zero (n : ℕ) : Un b n 0 = 0 := by simp [Un]
lemma Un_init (x : ℕ) : Un b 0 (x+1) = 1 := by simp [Un, Mx]

lemma Un_le (n x : ℕ) : Un b n x ≤ (b+2)^n := by
  refine (Finset.card_le_univ _).trans ?_
  simp

lemma Un_succ (hb : 1 ≤ b) (n x : ℕ) : Un b (n+1) (x+1) = Un b n (x+2) + b * Un b n (x+1) + Un b n x := by
  have h1 : Un b (n+1) (x+1) = ∑ a : Fin (b+2), Un b n (if a.val = 0 then x+2 else if a.val = 2 then x else x+1) := by
    unfold Un
    rw [← Finset.card_sigma]
    refine Finset.card_bij' (fun w _ => ⟨w 0, fun i => w i.succ⟩) (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.ofFn_succ, Mx] at hw
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs at hw ⊢ <;> omega
    · rintro ⟨a, w⟩ hw
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.ofFn_succ, Mx, Fin.cons_zero, Fin.cons_succ]
      have e : Mx (List.ofFn fun i => w i) = Mx (List.ofFn w) := rfl
      split_ifs at hw ⊢ <;> omega
    · intro w _; exact Fin.cons_self_tail w
    · rintro ⟨a, w⟩ _; simp
  rw [h1]
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b-1, by omega⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have t0 : ∀ i : Fin c, ((i:ℕ)+1+1+1 = 0) = False := fun i => eq_false (by omega)
  have t2 : ∀ i : Fin c, ((i:ℕ)+1+1+1 = 2) = False := fun i => eq_false (by omega)
  simp only [Fin.val_zero, Fin.val_succ, t0, t2, if_false]
  norm_num
  ring

noncomputable def un (b n x : ℕ) : ℝ := (Un b n x : ℝ) / ((b:ℝ)+2)^n

lemma un_zero (n : ℕ) : un b n 0 = 0 := by simp [un, Un_zero]
lemma un_init (x : ℕ) : un b 0 (x+1) = 1 := by simp [un, Un_init]
lemma un_nonneg (n x : ℕ) : 0 ≤ un b n x := by unfold un; positivity
lemma un_le (n x : ℕ) : un b n x ≤ 1 := by
  unfold un
  rw [div_le_one (by positivity)]
  exact_mod_cast Un_le n x
lemma un_succ (hb : 1 ≤ b) (n x : ℕ) :
    un b (n+1) (x+1) = (un b n (x+2) + b * un b n (x+1) + un b n x) / (b+2) := by
  unfold un; rw [Un_succ hb]; push_cast; rw [pow_succ]; field_simp

lemma un_anti (hb : 1 ≤ b) (n : ℕ) : ∀ x, un b (n+1) x ≤ un b n x := by
  induction n with
  | zero =>
    intro x
    cases x with
    | zero => simp [un_zero]
    | succ x => rw [un_init]; exact un_le _ _
  | succ n ih =>
    intro x
    cases x with
    | zero => simp [un_zero]
    | succ x =>
      refine (un_succ hb (n+1) x).le.trans (le_trans ?_ (un_succ hb n x).ge)
      have := ih (x+2); have := ih (x+1); have := ih x
      gcongr

lemma un_sum (hb : 1 ≤ b) (A : ℕ) (hA : 1 ≤ A) (j : ℕ) : ∀ x, x ≤ A →
    ∑ i ∈ Finset.range j, un b i x ≤ (b+2) * (x * (A - x)) / 2 + j * (x / A) := by
  have hA' : (0:ℝ) < A := by exact_mod_cast hA
  induction j with
  | zero =>
    intro x hx
    have : (x:ℝ) ≤ A := by exact_mod_cast hx
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, add_zero]
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) x) (sub_nonneg.2 this)
    positivity
  | succ j ih =>
    intro x hx
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · simp [un_zero]
    rcases hx.lt_or_eq with hx' | rfl
    · obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x-1, by omega⟩
      rw [Finset.sum_range_succ', un_init, Finset.sum_congr rfl (fun i _ => un_succ hb i y),
        ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have i1 := ih (y+2) (by omega)
      have i2 := mul_le_mul_of_nonneg_left (ih (y+1) (by omega)) (Nat.cast_nonneg (α := ℝ) b)
      have i3 := ih y (by omega)
      have hq : (0:ℝ) < b + 2 := by positivity
      rw [← le_sub_iff_add_le, div_le_iff₀ hq]
      have e : ((b:ℝ) + 2) * ((y+2:ℕ) * (A - (y+2:ℕ))) / 2 + j * ((y+2:ℕ) / A) +
          b * ((b + 2) * ((y+1:ℕ) * (A - (y+1:ℕ))) / 2 + j * ((y+1:ℕ) / A)) +
          ((b + 2) * (y * (A - y)) / 2 + j * (y / A)) =
          ((b+2) * ((y+1:ℕ) * (A - (y+1:ℕ))) / 2 + j * ((y+1:ℕ) / A) - 1) * (b+2) := by
        push_cast
        field_simp
        ring
      refine (add_le_add (add_le_add i1 i2) i3).trans (e.le.trans ?_)
      have : (j:ℝ) * ((y+1:ℕ) / A) ≤ (j+1:ℕ) * ((y+1:ℕ) / A) := by
        gcongr; omega
      gcongr
    · calc _ ≤ ∑ i ∈ Finset.range (j+1), (1:ℝ) := Finset.sum_le_sum fun i _ => un_le _ _
        _ = _ := by rw [div_self hA'.ne']; simp

lemma un_bound (hb : 1 ≤ b) (A n x : ℕ) (hA : 1 ≤ A) (hx : x ≤ A) (hn : 1 ≤ n) :
    un b n x ≤ (b+2) * (x * A) / (2 * n) + x / A := by
  have h1 : ∑ i ∈ Finset.range n, un b n x ≤ ∑ i ∈ Finset.range n, un b i x := by
    refine Finset.sum_le_sum fun i hi => ?_
    exact antitone_nat_of_succ_le (f := fun n => un b n x) (fun n => un_anti hb n x) (Finset.mem_range.1 hi).le
  have h2 := h1.trans (un_sum hb A hA n x hx)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h3 : un b n x ≤ ((b+2) * (x * (A - x)) / 2 + n * (x / A)) / n := by
    rw [le_div_iff₀ hn']; linarith
  refine h3.trans ?_
  rw [add_div, mul_div_cancel_left₀ _ hn'.ne', div_div]
  gcongr
  linarith [Nat.cast_nonneg (α := ℝ) x]

open Classical in
lemma exists_flip (n x : ℕ) : ∃ σ : Equiv.Perm (Fin n → Fin (b+2)), ∀ w, x ≤ Mx (List.ofFn w) →
    (∀ k, lS k (List.ofFn (σ w)) ≤ lS k (List.ofFn w)) ∧
      lS n (List.ofFn (σ w)) = lS n (List.ofFn w) - 2 * x := by
  let φ : (Fin n → Fin (b+2)) → (Fin n → Fin (b+2)) := fun w i => (fl^[x] (List.ofFn w)).getD i 0
  have hφ : ∀ w, List.ofFn (φ w) = fl^[x] (List.ofFn w) := by
    intro w
    have hl := (fl_iter x (List.ofFn w)).1
    rw [List.length_ofFn] at hl
    refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
    simp [φ, h2]
  let s : Finset (Fin n → Fin (b+2)) := Finset.univ.filter (fun w => x ≤ Mx (List.ofFn w))
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (s := s) (t := Finset.univ) (f := φ)
    (by simp) (Finset.subset_univ _) (by
      intro w hw w' hw' h
      have hw := (Finset.mem_filter.1 (Finset.mem_coe.1 hw)).2
      have hw' := (Finset.mem_filter.1 (Finset.mem_coe.1 hw')).2
      have := congrArg List.ofFn h
      rw [hφ, hφ] at this
      exact List.ofFn_injective (fl_iter_inj x _ _ hw hw' this))
  refine ⟨g.trans (Equiv.subtypeUnivEquiv (fun w => Finset.mem_univ w)), fun w hw => ?_⟩
  have h1 : (g.trans (Equiv.subtypeUnivEquiv (fun w => Finset.mem_univ w))) w = φ w :=
    hg w (Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩)
  rw [h1, hφ]
  obtain ⟨_, h2, h3⟩ := fl_iter x (List.ofFn w)
  exact ⟨h2, (h3 hw).2 n (by simp)⟩

lemma lS_blk (m n k : ℕ) (hk : k ≤ n) (ω : Sq b) : lS k (List.ofFn (blk m n ω)) = SS m k ω := by
  rw [lS, List.map_take, List.map_ofFn, List.sum_take_ofFn, SS]
  rw [Finset.sum_filter, Finset.sum_fin_eq_sum_range]
  rw [← Finset.sum_subset (Finset.range_subset_range.2 hk)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    simp [hi, hi.trans_le hk, blk]
  · intro i _ hi
    simp only [Finset.mem_range] at hi
    simp [hi]

end Flip

section Tail
variable {b : ℕ} {V : Type} {G : SimpleGraph V} {o : V} {par : V → V} {lab : V → Fin (b+2) → V}

lemma det_real {n : ℕ} {f : Sq b → ℝ} (hf : ∀ ω ω' : Sq b, (∀ i < n, ω i = ω' i) → f ω = f ω') (x : ℝ) :
    Det n {ω | f ω ≤ x} := Det.of_fun (f := f) hf (Set.Iic x)

lemma maj_tail (hL : Lab G o b par lab) (hb : 2 ≤ b) (π : ℕ → Equiv.Perm V) {m : ℕ} {C : Set (Sq b)} (hC : Det m C)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v, (Pm b).real (C ∩ {ω | walk lab o π m ω = v}) ≤ (Pm b).real C * c) (s : ℕ) (J : Finset V)
    (y a : ℝ) (hJ : c * J.card ≤ (b:ℝ)^(y - a)) :
    ∑ v ∈ J, (Pm b).real (C ∩ {ω | walk lab o π (m+s) ω = v}) ≤
      (Pm b).real C * ((Pm b).real {ω | (SS m s ω : ℝ) ≤ y} + (b:ℝ)^(-a)) := by
  classical
  have hb1 : (1:ℝ) < b := by exact_mod_cast hb
  have hb0 : (0:ℝ) < b := by linarith
  refine (maj hL (by omega) π hC hc h s J).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  have e1 : {ω : Sq b | (SS m s ω : ℝ) ≤ y} = blk m s ⁻¹' {w | (wS w : ℝ) ≤ y} := by
    ext ω; simp [SS_blk]
  rw [e1, prob_blk]
  have key : ∑ w : Fin s → Fin (b+2), min 1 (c * (b:ℝ)^(-wS w) * J.card) ≤
      ∑ w : Fin s → Fin (b+2), ((if (wS w : ℝ) ≤ y then 1 else 0) + (b:ℝ)^(-a)) := by
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs with hw
    · exact (min_le_left _ _).trans (by linarith [Real.rpow_nonneg hb0.le (-a)])
    · refine (min_le_right _ _).trans ?_
      push Not at hw
      calc c * (b:ℝ)^(-wS w) * J.card = c * J.card * (b:ℝ)^(-(wS w : ℝ)) := by
            rw [← Real.rpow_intCast]; push_cast; ring
        _ ≤ (b:ℝ)^(y-a) * (b:ℝ)^(-(wS w : ℝ)) := by gcongr
        _ = (b:ℝ)^(y - a - wS w) := by rw [← Real.rpow_add hb0]; ring_nf
        _ ≤ (b:ℝ)^(-a) := Real.rpow_le_rpow_of_exponent_le hb1.le (by linarith)
        _ = _ := by simp
  refine (mul_le_mul_of_nonneg_left key (by positivity)).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_boole]
  push_cast
  have : ((b:ℝ)+2)^s ≠ 0 := by positivity
  simp only [Set.mem_ofPred_eq]
  field_simp

lemma ball_card (hL : Lab G o b par lab) (hG : G.Connected) (hb : 2 ≤ b) (n : ℕ) :
    ∃ B : Finset V, (∀ v, G.dist o v ≤ n → v ∈ B) ∧ B.card ≤ 2 * b^(n+1) := by
  classical
  have hs : ∀ n : ℕ, ∃ B : Finset V, (∀ v, v ∈ B ↔ G.dist o v = n) ∧ B.card ≤ 2 * b^n := by
    intro n
    induction n with
    | zero =>
      refine ⟨{o}, fun v => ?_, by simp⟩
      rw [Finset.mem_singleton, hG.dist_eq_zero_iff, eq_comm]
    | succ n ih =>
      obtain ⟨B, hB, hBc⟩ := ih
      let Ch : V → Finset V := fun v => (Finset.univ.image (lab v)).filter (fun u => G.dist o u = G.dist o v + 1)
      refine ⟨B.biUnion Ch, fun v => ?_, ?_⟩
      · constructor
        · intro h
          obtain ⟨u, hu, hv⟩ := Finset.mem_biUnion.1 h
          rw [(Finset.mem_filter.1 hv).2, (hB u).1 hu]
        · intro h
          have hv : v ≠ o := by rintro rfl; simp at h
          obtain ⟨h1, h2⟩ := hL.par1 v hv
          refine Finset.mem_biUnion.2 ⟨par v, (hB _).2 (by omega), Finset.mem_filter.2 ⟨?_, h2⟩⟩
          obtain ⟨a, ha⟩ := (hL.mem (par v) v).2 (Or.inr h1.symm)
          exact Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩
      · have hN : ∀ v, (Finset.univ.image (lab v)).card = b+2 := fun v => by
          rw [Finset.card_image_of_injective _ (hL.inj v)]; simp
        have hmem : ∀ v u, (v = u ∨ G.Adj v u) → u ∈ Finset.univ.image (lab v) := fun v u h => by
          obtain ⟨a, ha⟩ := (hL.mem v u).2 h
          exact Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · have hB1 : B.card ≤ 1 := by
            rw [Finset.card_le_one]
            intro x hx y hy
            rw [hB, hG.dist_eq_zero_iff] at hx hy
            rw [← hx, ← hy]
          have h1 : ∀ v ∈ B, (Ch v).card ≤ b + 1 := by
            intro v hv
            have : Ch v ⊆ (Finset.univ.image (lab v)).erase v := by
              intro u hu
              have h1 := Finset.mem_filter.1 hu
              refine Finset.mem_erase.2 ⟨?_, h1.1⟩
              rintro rfl; omega
            have := Finset.card_le_card this
            rw [Finset.card_erase_of_mem (hmem v v (Or.inl rfl)), hN] at this
            omega
          have h2 := Finset.card_biUnion_le_card_mul B Ch (b+1) h1
          have h3 := Nat.mul_le_mul_right (b+1) hB1
          rw [zero_add, pow_one]
          omega
        · have h1 : ∀ v ∈ B, (Ch v).card ≤ b := by
            intro v hv
            have hvo : v ≠ o := by
              rintro rfl
              have := (hB v).1 hv
              simp at this; omega
            obtain ⟨h1, h2⟩ := hL.par1 v hvo
            have : Ch v ⊆ ((Finset.univ.image (lab v)).erase v).erase (par v) := by
              intro u hu
              have h1 := Finset.mem_filter.1 hu
              refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, h1.1⟩⟩ <;> rintro rfl <;> omega
            have := Finset.card_le_card this
            rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h1.ne.symm, hmem v _ (Or.inr h1)⟩),
              Finset.card_erase_of_mem (hmem v v (Or.inl rfl)), hN] at this
            omega
          have := Finset.card_biUnion_le_card_mul B Ch b h1
          calc _ ≤ B.card * b := this
            _ ≤ 2 * b^n * b := Nat.mul_le_mul_right _ hBc
            _ = _ := by ring
  choose B hB hBc using hs
  refine ⟨(Finset.range (n+1)).biUnion B, fun v hv => Finset.mem_biUnion.2
    ⟨_, Finset.mem_range.2 (by omega), (hB _ v).2 rfl⟩, ?_⟩
  refine Finset.card_biUnion_le.trans ?_
  have : ∀ n : ℕ, ∑ i ∈ Finset.range (n+1), (B i).card ≤ 2 * b^(n+1) := by
    intro n
    induction n with
    | zero => have := hBc 0; simp at this ⊢; omega
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h1 := hBc (n+1)
      have h2 : 2 * b^(n+1) + 2 * b^(n+1) ≤ 2 * b^(n+1+1) := by
        rw [pow_succ b (n+1)]; nlinarith [pow_pos (show 0 < b by omega) (n+1)]
      omega
  exact this n

lemma ball_tail (hL : Lab G o b par lab) (hG : G.Connected) (hb : 2 ≤ b) (π : ℕ → Equiv.Perm V) {m : ℕ} {C : Set (Sq b)} (hC : Det m C)
    {R : ℝ}
    (h : ∀ v, (Pm b).real (C ∩ {ω | walk lab o π m ω = v}) ≤ (Pm b).real C * (b:ℝ)^(-R)) (s : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    (Pm b).real (C ∩ {ω | (G.dist o (walk lab o π (m+s) ω) : ℝ) ≤ R + spd b * s - β}) ≤
      (Pm b).real C * (Real.exp (-(β/2)^2 / (2 * s)) + (b:ℝ)^(2 - β/2)) := by
  classical
  have hb1 : (1:ℝ) < b := by exact_mod_cast hb
  have hb0 : (0:ℝ) < b := by linarith
  set r := R + spd b * s - β with hr
  rcases lt_or_ge r 0 with hr0 | hr0
  · have : C ∩ {ω | (G.dist o (walk lab o π (m+s) ω) : ℝ) ≤ r} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro _
      exact hr0.trans_le (Nat.cast_nonneg _)
    rw [this, measureReal_empty]
    positivity
  obtain ⟨J, hJ, hJc⟩ := ball_card hL hG hb ⌊r⌋₊
  have h1 := maj_tail hL hb π hC (c := (b:ℝ)^(-R)) (by positivity) h s J (spd b * s - β/2) (β/2 - 2) (by
    have e1 : (J.card : ℝ) ≤ (b:ℝ)^(r + 2) := by
      calc (J.card : ℝ) ≤ 2 * (b:ℝ)^(⌊r⌋₊+1) := by exact_mod_cast hJc
        _ ≤ b * (b:ℝ)^(r+1) := by
          refine mul_le_mul (by exact_mod_cast hb) ?_ (by positivity) hb0.le
          rw [← Real.rpow_natCast]
          refine Real.rpow_le_rpow_of_exponent_le hb1.le ?_
          push_cast
          linarith [Nat.floor_le hr0]
        _ = (b:ℝ)^(r+2) := by
          rw [show r + 2 = 1 + (r+1) by ring, Real.rpow_add hb0 1, Real.rpow_one]
    calc _ ≤ (b:ℝ)^(-R) * (b:ℝ)^(r+2) := by gcongr
      _ = _ := by rw [← Real.rpow_add hb0]; congr 1; rw [hr]; ring)
  have h2 := hoeff_down (b := b) m s (l := β/2) (by positivity)
  calc _ ≤ (Pm b).real (⋃ v ∈ J, C ∩ {ω | walk lab o π (m+s) ω = v}) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        rintro ω ⟨hω, hd⟩
        simp only [Set.mem_iUnion, exists_prop]
        exact ⟨_, hJ _ (Nat.le_floor hd), hω, rfl⟩
    _ ≤ ∑ v ∈ J, (Pm b).real (C ∩ {ω | walk lab o π (m+s) ω = v}) := measureReal_biUnion_finset_le _ _
    _ ≤ _ := h1
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (add_le_add h2 (le_of_eq ?_)) measureReal_nonneg
        congr 1; ring

end Tail

section Classes
variable {b : ℕ} {V : Type} {G : SimpleGraph V} {o : V} {par : V → V} {lab : V → Fin (b+2) → V}

noncomputable def lev (b : ℕ) (q : ℝ) : ℕ := ⌊-Real.logb b q⌋₊

lemma lev_spec (hb : 2 ≤ b) {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) :
    q ≤ (b:ℝ)^(-(lev b q : ℝ)) ∧ (b:ℝ)^(-(lev b q : ℝ) - 1) < q := by
  have hb1 : (1:ℝ) < b := by exact_mod_cast hb
  have hl : 0 ≤ -Real.logb b q := by
    have := Real.logb_nonpos hb1 h0.le h1
    linarith
  have h2 := Nat.floor_le hl
  have h3 := Nat.lt_floor_add_one (-Real.logb b q)
  constructor
  · rw [← Real.logb_le_iff_le_rpow hb1 h0]; unfold lev; linarith
  · rw [← Real.lt_logb_iff_rpow_lt hb1 h0]; unfold lev; linarith

/-- list of the levels revealed at the first `k` block ends -/
noncomputable def hist (Y : ℕ → Sq b → V) (T : ℕ → ℕ) : ℕ → Sq b → List ℕ
  | 0, _ => []
  | k+1, ω => lev b ((Pm b).real ({ω' | hist Y T k ω' = hist Y T k ω} ∩ {ω' | Y (T (k+1)) ω' = Y (T (k+1)) ω}) /
      (Pm b).real {ω' | hist Y T k ω' = hist Y T k ω}) :: hist Y T k ω

def Cs (Y : ℕ → Sq b → V) (T : ℕ → ℕ) (k : ℕ) (h : List ℕ) : Set (Sq b) := {ω | hist Y T k ω = h}

/-- conditional probability of the vertex reached at the end of block `k+1` -/
noncomputable def pa (Y : ℕ → Sq b → V) (T : ℕ → ℕ) (k : ℕ) (h : List ℕ) (v : V) : ℝ :=
  (Pm b).real (Cs Y T k h ∩ {ω | Y (T (k+1)) ω = v}) / (Pm b).real (Cs Y T k h)

lemma hist_succ (Y : ℕ → Sq b → V) (T : ℕ → ℕ) (k : ℕ) (ω : Sq b) :
    hist Y T (k+1) ω = lev b (pa Y T k (hist Y T k ω) (Y (T (k+1)) ω)) :: hist Y T k ω := rfl

/-- bound for the atoms of a class -/
noncomputable def cc (Y : ℕ → Sq b → V) (T : ℕ → ℕ) : ℕ → List ℕ → ℝ
  | k+1, l :: h => (b:ℝ)^(-(l:ℝ)) * (Pm b).real (Cs Y T k h) / (Pm b).real (Cs Y T (k+1) (l :: h))
  | _, _ => 1

variable {Y : ℕ → Sq b → V} {T : ℕ → ℕ}

lemma hist_det (hY : ∀ t (ω ω' : Sq b), (∀ i < t, ω i = ω' i) → Y t ω = Y t ω') (hT : Monotone T) (k : ℕ) :
    ∀ ω ω' : Sq b, (∀ i < T k, ω i = ω' i) → hist Y T k ω = hist Y T k ω' := by
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro ω ω' h
    rw [hist_succ, hist_succ, ih ω ω' (fun i hi => h i (hi.trans_le (hT (Nat.le_succ k)))), hY _ ω ω' h]

lemma Cs_det (hY : ∀ t (ω ω' : Sq b), (∀ i < t, ω i = ω' i) → Y t ω = Y t ω') (hT : Monotone T) (k : ℕ) (h : List ℕ) :
    Det (T k) (Cs Y T k h) := Det.of_fun (f := hist Y T k) (hist_det hY hT k) {h}

lemma det_pos {n : ℕ} {C : Set (Sq b)} (hC : Det n C) {ω : Sq b} (hω : ω ∈ C) :
    (((b:ℝ)+2)^n)⁻¹ ≤ (Pm b).real C := by
  rw [← cyl_Pm n ω]
  refine measureReal_mono (fun ω' h => ?_) (measure_ne_top _ _)
  exact (hC ω' ω h).2 hω

lemma pa_bounds (hY : ∀ t (ω ω' : Sq b), (∀ i < t, ω i = ω' i) → Y t ω = Y t ω') (hT : Monotone T) (k : ℕ) (ω : Sq b) :
    (((b:ℝ)+2)^(T (k+1)))⁻¹ ≤ pa Y T k (hist Y T k ω) (Y (T (k+1)) ω) ∧
      0 < (Pm b).real (Cs Y T k (hist Y T k ω)) ∧ pa Y T k (hist Y T k ω) (Y (T (k+1)) ω) ≤ 1 := by
  have h1 := det_pos (Cs_det hY hT k (hist Y T k ω)) (ω := ω) rfl
  have h0 : 0 < (Pm b).real (Cs Y T k (hist Y T k ω)) := lt_of_lt_of_le (by positivity) h1
  have hd : Det (T (k+1)) (Cs Y T k (hist Y T k ω) ∩ {ω' | Y (T (k+1)) ω' = Y (T (k+1)) ω}) :=
    ((Cs_det hY hT k _).mono (hT (Nat.le_succ k))).inter (Det.of_fun (f := Y (T (k+1))) (hY _) {Y (T (k+1)) ω})
  have h2 := det_pos hd (ω := ω) ⟨rfl, rfl⟩
  refine ⟨?_, h0, ?_⟩
  · unfold pa
    rw [le_div_iff₀ h0]
    refine le_trans ?_ h2
    exact mul_le_of_le_one_right (by positivity) measureReal_le_one
  · unfold pa
    rw [div_le_one h0]
    exact measureReal_mono Set.inter_subset_left (measure_ne_top _ _)

lemma cc_pos (hb : 2 ≤ b) (hY : ∀ t (ω ω' : Sq b), (∀ i < t, ω i = ω' i) → Y t ω = Y t ω') (hT : Monotone T) (k : ℕ) (ω : Sq b) :
    0 < cc Y T k (hist Y T k ω) := by
  have hb0 : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  cases k with
  | zero => simp [cc]
  | succ k =>
    have h1 := (pa_bounds hY hT k ω).2.1
    have h2 := (pa_bounds hY hT (k+1) ω).2.1
    rw [hist_succ] at h2 ⊢
    simp only [cc]
    positivity

lemma atoms (hb : 2 ≤ b) (hY : ∀ t (ω ω' : Sq b), (∀ i < t, ω i = ω' i) → Y t ω = Y t ω') (hT : Monotone T)
    (k : ℕ) (h : List ℕ) (v : V) :
    (Pm b).real (Cs Y T k h ∩ {ω | Y (T k) ω = v}) ≤ (Pm b).real (Cs Y T k h) * cc Y T k h := by
  have hb0 : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  rcases Set.eq_empty_or_nonempty (Cs Y T k h ∩ {ω | Y (T k) ω = v}) with he | ⟨ω, hω, hv⟩
  · rw [he, measureReal_empty]
    rcases Set.eq_empty_or_nonempty (Cs Y T k h) with he' | ⟨ω, hω⟩
    · rw [he']; simp
    · have : hist Y T k ω = h := hω
      rw [← this]
      exact mul_nonneg measureReal_nonneg (cc_pos hb hY hT k ω).le
  · have hω' : hist Y T k ω = h := hω
    have hv' : Y (T k) ω = v := hv
    subst hω' hv'
    cases k with
    | zero => simp only [cc, mul_one]; exact measureReal_mono Set.inter_subset_left (measure_ne_top _ _)
    | succ k =>
      have p1 := pa_bounds hY hT k ω
      have p2 := (pa_bounds hY hT (k+1) ω).2.1
      have p3 := (lev_spec hb (lt_of_lt_of_le (by positivity) p1.1) p1.2.2).1
      rw [hist_succ] at p2 ⊢
      simp only [cc]
      rw [mul_div_cancel₀ _ p2.ne', ← div_le_iff₀ p1.2.1]
      refine le_trans ?_ p3
      unfold pa
      gcongr
      · exact measure_ne_top _ _
      · intro ω' h'
        have h' : hist Y T (k+1) ω' = _ := h'
        rw [hist_succ] at h'
        exact (List.cons.inj h').2

/-- radius of a class -/
noncomputable def Rr (Y : ℕ → Sq b → V) (T : ℕ → ℕ) (k : ℕ) (h : List ℕ) : ℝ := -Real.logb b (cc Y T k h)

lemma cc_eq (hb : 2 ≤ b) (hY : ∀ t (ω ω' : Sq b), (∀ i < t, ω i = ω' i) → Y t ω = Y t ω') (hT : Monotone T) (k : ℕ) (ω : Sq b) :
    cc Y T k (hist Y T k ω) = (b:ℝ)^(-(Rr Y T k (hist Y T k ω))) := by
  have hb1 : (1:ℝ) < b := by exact_mod_cast hb
  rw [Rr, neg_neg, Real.rpow_logb (by linarith) hb1.ne' (cc_pos hb hY hT k ω)]

/-- the coupling map for one class -/
lemma exists_sigma (hL : Lab G o b par lab) (hb : 2 ≤ b) (π : ℕ → Equiv.Perm V) (hT : Monotone T) (a : ℝ) (k : ℕ)
    (h : List ℕ) (hY : Y = walk lab o π) :
    ∃ σ : Sq b → Sq b, Measurable σ ∧
      (∀ B, Det (T (k+1)) B → (Pm b).real (Cs Y T k h ∩ σ ⁻¹' B) = (Pm b).real (Cs Y T k h ∩ B)) ∧
      (Pm b).real (Cs Y T k h ∩ {ω | ((hist Y T (k+1) ω).headD 0 : ℝ) + 1 - Rr Y T k h + a <
        SS (T k) (T (k+1) - T k) (σ ω)}) ≤ (Pm b).real (Cs Y T k h) * (b:ℝ)^(-a) := by
  classical
  have hYd : ∀ t (ω ω' : Sq b), (∀ i < t, ω i = ω' i) → Y t ω = Y t ω' := by
    subst hY; exact fun t ω ω' h => walk_det π t ω ω' h
  have hb1 : (1:ℝ) < b := by exact_mod_cast hb
  have hb0 : (0:ℝ) < b := by linarith
  have hTk : T k ≤ T (k+1) := hT (Nat.le_succ k)
  have hC := Cs_det hYd hT k h
  have hgd : ∀ ω ω' : Sq b, (∀ i < T (k+1), ω i = ω' i) →
      ((SS (T k) (T (k+1) - T k) ω : ℤ) : ℝ) = SS (T k) (T (k+1) - T k) ω' := by
    intro ω ω' h
    unfold SS
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [h _ (by have := Finset.mem_range.1 hi; omega)]
  refine sort_seq (hC.mono hTk)
    (fun ω => ((hist Y T (k+1) ω).headD 0 : ℝ) + 1 - Rr Y T k h + a)
    (fun ω => ((SS (T k) (T (k+1) - T k) ω : ℤ) : ℝ))
    (fun ω ω' h => by simp only [hist_det hYd hT (k+1) ω ω' h]) hgd _ ?_
  intro x
  rcases Set.eq_empty_or_nonempty (Cs Y T k h) with he | ⟨ω0, hω0⟩
  · simp [he]
  have hh : hist Y T k ω0 = h := hω0
  have hp0 := (pa_bounds hYd hT k ω0).2.1
  have hcc := cc_eq hb hYd hT k ω0
  have hccp := cc_pos hb hYd hT k ω0
  rw [hh] at hp0 hcc hccp
  set R := Rr Y T k h with hR
  -- the set of heavy vertices
  let J : Finset V := (Finset.univ.image (fun w : Fin (T (k+1)) → Fin (b+2) => Y (T (k+1)) (ext _ w))).filter
    (fun v => (b:ℝ)^(-(x + R - a)) < pa Y T k h v)
  have hJ : ∀ ω ∈ Cs Y T k h, ((hist Y T (k+1) ω).headD 0 : ℝ) + 1 - R + a ≤ x → Y (T (k+1)) ω ∈ J := by
    intro ω hω hx
    have hω : hist Y T k ω = h := hω
    have p1 := pa_bounds hYd hT k ω
    have p3 := (lev_spec hb (lt_of_lt_of_le (by positivity) p1.1) p1.2.2).2
    rw [hist_succ, List.headD_cons] at hx
    rw [hω] at p3 hx
    refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨pre _ ω, Finset.mem_univ _, ?_⟩, lt_of_le_of_lt ?_ p3⟩
    · exact hYd _ _ _ (fun i hi => by simp [ext, pre, hi])
    · exact Real.rpow_le_rpow_of_exponent_le hb1.le (by linarith)
  have hdis : ∑ v ∈ J, (Pm b).real (Cs Y T k h ∩ {ω | Y (T (k+1)) ω = v}) ≤ (Pm b).real (Cs Y T k h) := by
    rw [← measureReal_biUnion_finset]
    · exact measureReal_mono (Set.iUnion₂_subset fun v _ => Set.inter_subset_left) (measure_ne_top _ _)
    · intro v _ v' _ hne
      exact Set.disjoint_left.2 fun ω h1 h2 => hne (h1.2.symm.trans h2.2)
    · intro v _
      exact ((hC.mono hTk).inter (Det.of_fun (f := Y (T (k+1))) (hYd _) {v})).meas
  have hJc : cc Y T k h * J.card ≤ (b:ℝ)^(x - a) := by
    have h1 : (J.card : ℝ) * (b:ℝ)^(-(x + R - a)) ≤ 1 := by
      calc (J.card : ℝ) * (b:ℝ)^(-(x + R - a)) = ∑ v ∈ J, (b:ℝ)^(-(x + R - a)) := by simp
        _ ≤ ∑ v ∈ J, pa Y T k h v := Finset.sum_le_sum fun v hv => (Finset.mem_filter.1 hv).2.le
        _ ≤ 1 := by
          unfold pa
          rw [← Finset.sum_div, div_le_one hp0]; exact hdis
    have h2 : (J.card : ℝ) ≤ (b:ℝ)^(x + R - a) := by
      rw [Real.rpow_neg hb0.le, ← div_eq_mul_inv, div_le_one (by positivity)] at h1; exact h1
    calc _ ≤ (b:ℝ)^(-R) * (b:ℝ)^(x + R - a) := by rw [hcc]; gcongr
      _ = _ := by rw [← Real.rpow_add hb0]; ring_nf
  have key := maj_tail hL hb π hC hccp.le (by subst hY; exact atoms hb hYd hT k h) (T (k+1) - T k) J x a hJc
  rw [Nat.add_sub_cancel' hTk, ← hY] at key
  have hind : (Pm b).real (Cs Y T k h ∩ {ω | ((SS (T k) (T (k+1) - T k) ω : ℤ) : ℝ) ≤ x}) =
      (Pm b).real (Cs Y T k h) * (Pm b).real {ω : Sq b | ((SS (T k) (T (k+1) - T k) ω : ℤ) : ℝ) ≤ x} := by
    have e1 : {ω : Sq b | ((SS (T k) (T (k+1) - T k) ω : ℤ) : ℝ) ≤ x} = blk (T k) (T (k+1) - T k) ⁻¹' {w | (wS w : ℝ) ≤ x} := by
      ext ω; simp [SS_blk]
    rw [e1, indep_blk' hC]
  rw [hind, ← mul_add]
  refine le_trans ?_ key
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (measureReal_biUnion_finset_le _ _)
  rintro ω ⟨h1, h2⟩
  simp only [Set.mem_iUnion, exists_prop]
  exact ⟨_, hJ ω h1 h2, h1, rfl⟩

end Classes

section Joint
variable {b : ℕ} {V : Type} {Y : ℕ → Sq b → V} {T : ℕ → ℕ}

/-- what we need to know about the class structure and the coupling maps -/
structure Cpl (Y : ℕ → Sq b → V) (T : ℕ → ℕ) (σ : ℕ → List ℕ → Sq b → Sq b) : Prop where
  mono : Monotone T
  zero : T 0 = 0
  det : ∀ k h, Det (T k) (Cs Y T k h)
  meas : ∀ k h, Measurable (σ k h)
  pres : ∀ k h B, Det (T (k+1)) B → (Pm b).real (Cs Y T k h ∩ σ k h ⁻¹' B) = (Pm b).real (Cs Y T k h ∩ B)

variable {σ : ℕ → List ℕ → Sq b → Sq b}

abbrev Ix := ℕ × List ℕ

open Classical in
noncomputable def kap (Y : ℕ → Sq b → V) (T : ℕ → ℕ) (σ : ℕ → List ℕ → Sq b → Sq b) (i : Ix) : Measure (Sq b) :=
  if (Pm b) (Cs Y T (i.1+1) i.2) = 0 then Pm b else
    (ProbabilityTheory.cond (Pm b) (Cs Y T (i.1+1) i.2)).map (σ i.1 i.2.tail)

lemma kap_prob (H : Cpl Y T σ) (i : Ix) : IsProbabilityMeasure (kap Y T σ i) := by
  unfold kap
  split_ifs with h
  · infer_instance
  · have := ProbabilityTheory.cond_isProbabilityMeasure h
    exact Measure.isProbabilityMeasure_map (H.meas _ _).aemeasurable

lemma kap_mul (H : Cpl Y T σ) (k : ℕ) (h : List ℕ) {B : Set (Sq b)} (hB : MeasurableSet B) :
    kap Y T σ (k, h) B * (Pm b) (Cs Y T (k+1) h) = (Pm b) (Cs Y T (k+1) h ∩ σ k h.tail ⁻¹' B) := by
  unfold kap
  split_ifs with h0
  · dsimp only at h0
    rw [h0, mul_zero]
    exact (measure_mono_null Set.inter_subset_left h0).symm
  · dsimp only at h0 ⊢
    rw [Measure.map_apply (H.meas _ _) hB, ProbabilityTheory.cond_apply (H.det _ _).meas, mul_comm, ← mul_assoc,
      ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul]

lemma tsum_list (F : List ℕ → ENNReal) (h0 : F [] = 0) : ∑' h, F h = ∑' h, ∑' l, F (l :: h) := by
  have inj : Function.Injective (fun p : List ℕ × ℕ => p.2 :: p.1) := by
    rintro ⟨h, l⟩ ⟨h', l'⟩ e
    simp only [List.cons.injEq] at e
    rw [Prod.mk.injEq]; exact ⟨e.2, e.1⟩
  rw [← ENNReal.tsum_prod (f := fun h l => F (l :: h))]
  symm
  exact inj.tsum_eq (f := F) (fun h hh => by
    cases h with
    | nil => exact absurd h0 hh
    | cons l h => exact ⟨(h, l), rfl⟩)

lemma Cs_nil (k : ℕ) : Cs Y T (k+1) [] = ∅ := by
  ext ω; simp [Cs, hist_succ]

lemma lint_hist (H : Cpl Y T σ) (k : ℕ) (F : List ℕ → ENNReal) :
    ∫⁻ ω, F (hist Y T k ω) ∂(Pm b) = ∑' h, F h * (Pm b) (Cs Y T k h) := by
  let _ : MeasurableSpace (List ℕ) := ⊤
  have hm : Measurable (hist Y T k) := measurable_to_countable' (fun h => (H.det k h).meas)
  rw [← lintegral_map (f := F) (g := hist Y T k) (fun _ _ => trivial) hm, lintegral_countable']
  refine tsum_congr fun h => ?_
  rw [Measure.map_apply hm (measurableSet_singleton h)]; rfl

lemma sum_children (H : Cpl Y T σ) (k : ℕ) (h : List ℕ) {A : Set (Sq b)} (hA : MeasurableSet A) :
    ∑' l, (Pm b) (Cs Y T (k+1) (l :: h) ∩ A) = (Pm b) (Cs Y T k h ∩ A) := by
  rw [← measure_iUnion]
  · congr 1
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_and_right, Cs, Set.mem_ofPred_eq, hist_succ,
      List.cons.injEq]
    simp
  · intro l l' hne
    refine Set.disjoint_left.2 fun ω h1 h2 => hne ?_
    exact (List.cons.inj ((show hist Y T (k+1) ω = l :: h from h1.1).symm.trans h2.1)).1
  · intro l; exact (H.det _ _).meas.inter hA

noncomputable def MM (Y : ℕ → Sq b → V) (T : ℕ → ℕ) (σ : ℕ → List ℕ → Sq b → Sq b) : Measure (Sq b × (Ix → Sq b)) :=
  (Pm b).prod (Measure.infinitePi (kap Y T σ))

lemma meas_hist (H : Cpl Y T σ) (k : ℕ) (A : List ℕ → Set (Sq b × (Ix → Sq b))) (hA : ∀ h, MeasurableSet (A h)) :
    MeasurableSet {p : Sq b × (Ix → Sq b) | p ∈ A (hist Y T k p.1)} := by
  have : {p : Sq b × (Ix → Sq b) | p ∈ A (hist Y T k p.1)} = ⋃ h, (Prod.fst ⁻¹' Cs Y T k h ∩ A h) := by
    ext p; simp [Cs]
  rw [this]
  exact MeasurableSet.iUnion fun h => (measurable_fst (H.det k h).meas).inter (hA h)

lemma MM_prob (H : Cpl Y T σ) : IsProbabilityMeasure (MM Y T σ) := by
  have := kap_prob H
  unfold MM; infer_instance

lemma MM_event (H : Cpl Y T σ) (k : ℕ) (A : List ℕ → Set (Sq b)) (hA : ∀ h, MeasurableSet (A h)) :
    MM Y T σ {p | p.2 (k, hist Y T (k+1) p.1) ∈ A (hist Y T (k+1) p.1)} =
      ∑' h, ∑' l, (Pm b) (Cs Y T (k+1) (l :: h) ∩ σ k h ⁻¹' A (l :: h)) := by
  have := kap_prob H
  have hm : MeasurableSet {p : Sq b × (Ix → Sq b) | p.2 (k, hist Y T (k+1) p.1) ∈ A (hist Y T (k+1) p.1)} :=
    meas_hist H (k+1) (fun h => {p : Sq b × (Ix → Sq b) | p.2 (k, h) ∈ A h})
    (fun h => ((measurable_pi_apply _).comp measurable_snd) (hA h))
  rw [MM, Measure.prod_apply hm]
  have e : ∀ ω : Sq b, Measure.infinitePi (kap Y T σ) (Prod.mk ω ⁻¹' {p : Sq b × (Ix → Sq b) |
      p.2 (k, hist Y T (k+1) p.1) ∈ A (hist Y T (k+1) p.1)}) =
      (fun h => kap Y T σ (k, h) (A h)) (hist Y T (k+1) ω) := by
    intro ω
    exact (measurePreserving_eval_infinitePi (kap Y T σ) (k, hist Y T (k+1) ω)).measure_preimage
      (hA (hist Y T (k+1) ω)).nullMeasurableSet
  rw [lintegral_congr e, lint_hist H (k+1) (fun h => kap Y T σ (k, h) (A h)),
    tsum_list _ (by rw [Cs_nil]; simp)]
  exact tsum_congr fun h => tsum_congr fun l => kap_mul H k (l :: h) (hA _)

def BB (T : ℕ → ℕ) (x : Sq b) (k : ℕ) : Set (Sq b) := {u | ∀ t, T k ≤ t → t < T (k+1) → u t = x t}

lemma BB_blk (x : Sq b) (k : ℕ) : BB T x k = blk (T k) (T (k+1) - T k) ⁻¹' {blk (T k) (T (k+1) - T k) x} := by
  ext u
  simp only [BB, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · intro h; funext i; exact h _ (by omega) (by have := i.2; omega)
  · intro h t h1 h2
    have := congrFun h ⟨t - T k, by omega⟩
    simpa [blk, Nat.add_sub_cancel' h1] using this

lemma BB_det (x : Sq b) (k : ℕ) : Det (T (k+1)) (BB T x k) := fun u u' h => by
  simp only [BB, Set.mem_ofPred_eq]
  exact forall₃_congr fun t _ ht => by rw [h t ht]

noncomputable def gg (Y : ℕ → Sq b → V) (T : ℕ → ℕ) (σ : ℕ → List ℕ → Sq b → Sq b) (x : Sq b) : ℕ → List ℕ → ENNReal
  | 0, _ => 1
  | K+1, h => kap Y T σ (K, h) (BB T x K) * gg Y T σ x K h.tail

lemma toE {A : Set (Sq b)} {B : Set (Sq b)} {c : ℝ} (h : (Pm b).real A = (Pm b).real B * c) :
    (Pm b) A = (Pm b) B * ENNReal.ofReal c := by
  rw [← ofReal_measureReal (measure_ne_top _ _), ← ofReal_measureReal (s := B) (measure_ne_top _ _), h,
    ENNReal.ofReal_mul measureReal_nonneg]

lemma gg_sum (H : Cpl Y T σ) (x : Sq b) (K : ℕ) :
    ∑' h, gg Y T σ x K h * (Pm b) (Cs Y T K h) = ENNReal.ofReal ((((b:ℝ)+2)^(T K))⁻¹) := by
  classical
  induction K with
  | zero =>
    rw [← lint_hist H, H.zero]
    simp [gg]
  | succ K ih =>
    rw [tsum_list _ (by rw [Cs_nil]; simp)]
    have hTk := H.mono (Nat.le_succ K)
    have hBm := (BB_det (T := T) x K).meas
    have e : ∀ h, ∑' l, gg Y T σ x (K+1) (l :: h) * (Pm b) (Cs Y T (K+1) (l :: h)) =
        gg Y T σ x K h * (Pm b) (Cs Y T K h) * ENNReal.ofReal ((((b:ℝ)+2)^(T (K+1) - T K))⁻¹) := by
      intro h
      have e1 : ∀ l, gg Y T σ x (K+1) (l :: h) * (Pm b) (Cs Y T (K+1) (l :: h)) =
          gg Y T σ x K h * (Pm b) (Cs Y T (K+1) (l :: h) ∩ σ K h ⁻¹' BB T x K) := by
        intro l
        have km := kap_mul H K (l :: h) hBm
        rw [List.tail_cons] at km
        rw [← km]
        simp only [gg, List.tail_cons]
        ring
      rw [tsum_congr e1, ENNReal.tsum_mul_left, sum_children H K h (H.meas _ _ hBm), mul_assoc]
      congr 1
      refine toE ?_
      rw [H.pres K h _ (BB_det x K), BB_blk, indep_blk (H.det K h)]
      congr 1
      have : (Finset.univ.filter (fun w : Fin (T (K+1) - T K) → Fin (b+2) => w ∈
          ({blk (T K) (T (K+1) - T K) x} : Set _))).card = 1 := by
        rw [Finset.card_eq_one]
        exact ⟨blk (T K) (T (K+1) - T K) x, by ext w; simp⟩
      refine (congrArg (fun k : ℕ => (k:ℝ) * _) (Eq.trans (by congr!) this)).trans ?_
      simp
    rw [tsum_congr e, ENNReal.tsum_mul_right, ih, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← mul_inv, ← pow_add, Nat.add_sub_cancel' hTk]

/-- the coupled sequence of letters -/
noncomputable def xi (Y : ℕ → Sq b → V) (T : ℕ → ℕ) (bk : ℕ → ℕ) (p : Sq b × (Ix → Sq b)) : Sq b :=
  fun t => p.2 (bk t, hist Y T (bk t + 1) p.1) t

lemma xi_meas (H : Cpl Y T σ) (bk : ℕ → ℕ) : Measurable (xi Y T bk) := by
  refine measurable_pi_lambda _ fun t => ?_
  intro S hS
  exact meas_hist H (bk t + 1) (fun h => {p | p.2 (bk t, h) t ∈ S}) (fun h =>
    ((measurable_pi_apply t).comp ((measurable_pi_apply _).comp measurable_snd)) hS)

lemma xi_law (H : Cpl Y T σ) (hTu : ∀ K, K ≤ T K) (bk : ℕ → ℕ) (hbk : ∀ k t, T k ≤ t → t < T (k+1) → bk t = k)
    (hbk' : ∀ K t, t < T K → bk t < K ∧ T (bk t) ≤ t ∧ t < T (bk t + 1)) :
    (MM Y T σ).map (xi Y T bk) = Pm b := by
  have := kap_prob H
  have := MM_prob H
  have hxm := xi_meas H bk
  have := Measure.isProbabilityMeasure_map (μ := MM Y T σ) hxm.aemeasurable
  refine eq_Pm fun K => ⟨T K, hTu K, fun x => ?_⟩
  have hdet : Det (T K) {ω : Sq b | ∀ i < T K, ω i = x i} := fun ω ω' h => by
    simp only [Set.mem_ofPred_eq]
    exact forall₂_congr fun i hi => by rw [h i hi]
  rw [Measure.real, Measure.map_apply hxm hdet.meas]
  have e1 : xi Y T bk ⁻¹' {ω : Sq b | ∀ i < T K, ω i = x i} =
      {p | ∀ k < K, p.2 (k, hist Y T (k+1) p.1) ∈ BB T x k} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, BB, xi]
    constructor
    · intro h k hk t h1 h2
      have := h t (h2.trans_le (H.mono hk))
      rwa [hbk k t h1 h2] at this
    · intro h t ht
      obtain ⟨h1, h2, h3⟩ := hbk' K t ht
      exact h _ h1 t h2 h3
  have hm : MeasurableSet {p : Sq b × (Ix → Sq b) | ∀ k < K, p.2 (k, hist Y T (k+1) p.1) ∈ BB T x k} := by
    rw [← e1]; exact hxm hdet.meas
  rw [e1, MM, Measure.prod_apply hm]
  have e2 : ∀ ω : Sq b, Measure.infinitePi (kap Y T σ) (Prod.mk ω ⁻¹' {p : Sq b × (Ix → Sq b) |
      ∀ k < K, p.2 (k, hist Y T (k+1) p.1) ∈ BB T x k}) = gg Y T σ x K (hist Y T K ω) := by
    intro ω
    classical
    have e3 : Prod.mk ω ⁻¹' {p : Sq b × (Ix → Sq b) | ∀ k < K, p.2 (k, hist Y T (k+1) p.1) ∈ BB T x k} =
        Set.pi ((Finset.range K).image (fun k => ((k, hist Y T (k+1) ω) : Ix))) (fun i => BB T x i.1) := by
      ext U; simp
    rw [e3, Measure.infinitePi_pi _ (fun i _ => (BB_det x i.1).meas), Finset.prod_image (by
      intro k _ k' _ h; exact (Prod.mk.inj h).1)]
    clear hm e1 hdet e3
    induction K with
    | zero => simp [gg]
    | succ K ih => rw [Finset.prod_range_succ, ih, gg, hist_succ, List.tail_cons, mul_comm]
  rw [lintegral_congr e2, lint_hist H, gg_sum H, ENNReal.toReal_ofReal (by positivity)]

end Joint

section Est
variable {b : ℕ} {V : Type} {G : SimpleGraph V} {o : V} {par : V → V} {lab : V → Fin (b+2) → V}
variable {Y : ℕ → Sq b → V} {T : ℕ → ℕ} {σ : ℕ → List ℕ → Sq b → Sq b}

lemma bc {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (E : ℕ → Set Ω) (f : ℕ → ℝ)
    (h : ∀ k, μ.real (E k) ≤ f k) (hf : Summable f) : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ω ∉ E k := by
  refine ae_eventually_notMem ?_
  have h1 : ∀ k, μ (E k) ≤ ENNReal.ofReal (f k) := fun k => by
    rw [← ofReal_measureReal (measure_ne_top _ _)]; exact ENNReal.ofReal_le_ofReal (h k)
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h1)
  exact hf.tsum_ofReal_ne_top

lemma tot_one (H : Cpl Y T σ) (k : ℕ) : ∑' h, (Pm b) (Cs Y T k h) = 1 := by
  have := lint_hist H k (fun _ => 1)
  simpa using this.symm

lemma tot (H : Cpl Y T σ) (k : ℕ) (E : Set (Sq b)) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ h, (Pm b).real (Cs Y T k h ∩ E) ≤ (Pm b).real (Cs Y T k h) * c) : (Pm b).real E ≤ c := by
  have h1 : (Pm b) E ≤ ENNReal.ofReal c := by
    calc (Pm b) E ≤ (Pm b) (⋃ h, Cs Y T k h ∩ E) := measure_mono fun ω hω => Set.mem_iUnion.2 ⟨hist Y T k ω, rfl, hω⟩
      _ ≤ ∑' h, (Pm b) (Cs Y T k h ∩ E) := measure_iUnion_le _
      _ ≤ ∑' h, (Pm b) (Cs Y T k h) * ENNReal.ofReal c := by
        refine ENNReal.tsum_le_tsum fun l => ?_
        rw [← ofReal_measureReal (measure_ne_top _ _), ← ofReal_measureReal (s := Cs Y T k l) (measure_ne_top _ _),
          ← ENNReal.ofReal_mul measureReal_nonneg]
        exact ENNReal.ofReal_le_ofReal (h l)
      _ = _ := by rw [ENNReal.tsum_mul_right, tot_one H, one_mul]
  exact ENNReal.toReal_le_of_le_ofReal hc h1

/-- first bad event: the coupled block moves too far -/
lemma ev1 (H : Cpl Y T σ) (k : ℕ) (a c : ℝ) (hc : 0 ≤ c)
    (h : ∀ h, (Pm b).real (Cs Y T k h ∩ {ω | ((hist Y T (k+1) ω).headD 0 : ℝ) + 1 - Rr Y T k h + a <
        SS (T k) (T (k+1) - T k) (σ k h ω)}) ≤ (Pm b).real (Cs Y T k h) * c) :
    (MM Y T σ).real {p | ((hist Y T (k+1) p.1).headD 0 : ℝ) + 1 - Rr Y T k (hist Y T k p.1) + a <
      SS (T k) (T (k+1) - T k) (p.2 (k, hist Y T (k+1) p.1))} ≤ c := by
  have hSm : Measurable (fun u : Sq b => ((SS (T k) (T (k+1) - T k) u : ℤ) : ℝ)) := by
    have : (fun u : Sq b => ((SS (T k) (T (k+1) - T k) u : ℤ) : ℝ)) = (fun w => ((wS w : ℤ) : ℝ)) ∘ blk (T k) (T (k+1) - T k) := by
      funext u; simp [SS_blk]
    rw [this]; exact (measurable_of_finite _).comp (measurable_blk _ _)
  let A : List ℕ → Set (Sq b) := fun h' => {u | ((h'.headD 0 : ℕ) : ℝ) + 1 - Rr Y T k h'.tail + a <
      SS (T k) (T (k+1) - T k) u}
  have hA : ∀ h, MeasurableSet (A h) := fun h => measurableSet_lt measurable_const hSm
  have h1 := MM_event H k A hA
  have h2 : (MM Y T σ) {p | p.2 (k, hist Y T (k+1) p.1) ∈ A (hist Y T (k+1) p.1)} ≤ ENNReal.ofReal c := by
    rw [h1]
    calc _ = ∑' h, (Pm b) (Cs Y T k h ∩ {ω | ((hist Y T (k+1) ω).headD 0 : ℝ) + 1 - Rr Y T k h + a <
        SS (T k) (T (k+1) - T k) (σ k h ω)}) := by
          refine tsum_congr fun h => ?_
          rw [← sum_children H k h]
          · refine tsum_congr fun l => ?_
            congr 1
            ext ω
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, A]
            refine and_congr_right fun hω => ?_
            have hω : hist Y T (k+1) ω = l :: h := hω
            rw [hω]; rfl
          · have e : {ω | ((hist Y T (k+1) ω).headD 0 : ℝ) + 1 - Rr Y T k h + a <
              SS (T k) (T (k+1) - T k) (σ k h ω)} =
              ⋃ h', (Cs Y T (k+1) h' ∩ {ω | ((h'.headD 0 : ℕ) : ℝ) + 1 - Rr Y T k h + a <
                SS (T k) (T (k+1) - T k) (σ k h ω)}) := by
              ext ω; simp [Cs]
            rw [e]
            exact MeasurableSet.iUnion fun h' => (H.det _ _).meas.inter
              (measurableSet_lt measurable_const (hSm.comp (H.meas k h)))
      _ ≤ ∑' h, (Pm b) (Cs Y T k h) * ENNReal.ofReal c := by
        refine ENNReal.tsum_le_tsum fun l => ?_
        rw [← ofReal_measureReal (measure_ne_top _ _), ← ofReal_measureReal (s := Cs Y T k l) (measure_ne_top _ _),
          ← ENNReal.ofReal_mul measureReal_nonneg]
        exact ENNReal.ofReal_le_ofReal (h l)
      _ = _ := by rw [ENNReal.tsum_mul_right, tot_one H, one_mul]
  exact ENNReal.toReal_le_of_le_ofReal hc h2

/-- second bad event: a class of small conditional probability is revealed -/
lemma ev2 (H : Cpl Y T σ) (hb : 2 ≤ b) (hY : ∀ t (ω ω' : Sq b), (∀ i < t, ω i = ω' i) → Y t ω = Y t ω') (k : ℕ) (a : ℝ) :
    (Pm b).real {ω | Rr Y T (k+1) (hist Y T (k+1) ω) < ((hist Y T (k+1) ω).headD 0 : ℝ) - a} ≤
      (2 * T (k+1) + 1) * (b:ℝ)^(-a) := by
  have hb1 : (1:ℝ) < b := by exact_mod_cast hb
  have hb0 : (0:ℝ) < b := by linarith
  refine tot H k _ (by positivity) fun h => ?_
  calc _ ≤ (Pm b).real (⋃ l ∈ Finset.range (2 * T (k+1) + 1), Cs Y T (k+1) (l :: h) ∩
        {ω | Rr Y T (k+1) (hist Y T (k+1) ω) < ((hist Y T (k+1) ω).headD 0 : ℝ) - a}) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        rintro ω ⟨h1, h2⟩
        have h1 : hist Y T k ω = h := h1
        simp only [Set.mem_iUnion, exists_prop, Finset.mem_range]
        refine ⟨lev b (pa Y T k (hist Y T k ω) (Y (T (k+1)) ω)), ?_, ?_, h2⟩
        · have p1 := pa_bounds hY H.mono k ω
          rw [Nat.lt_succ_iff]
          unfold lev
          refine Nat.floor_le_of_le ?_
          have h3 : Real.logb b (((b:ℝ)+2)^(T (k+1)))⁻¹ ≤ Real.logb b (pa Y T k (hist Y T k ω) (Y (T (k+1)) ω)) :=
            Real.logb_le_logb_of_le hb1 (by positivity) p1.1
          rw [Real.logb_inv, Real.logb_pow] at h3
          have h4 : Real.logb b ((b:ℝ)+2) ≤ 2 := by
            rw [Real.logb_le_iff_le_rpow hb1 (by positivity)]
            have : (2:ℝ) ≤ b := by exact_mod_cast hb
            rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
            push_cast; nlinarith
          have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) (T (k+1)))
          push_cast; linarith
        · rw [← h1]; rfl
    _ ≤ ∑ l ∈ Finset.range (2 * T (k+1) + 1), (Pm b).real (Cs Y T (k+1) (l :: h) ∩
        {ω | Rr Y T (k+1) (hist Y T (k+1) ω) < ((hist Y T (k+1) ω).headD 0 : ℝ) - a}) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ l ∈ Finset.range (2 * T (k+1) + 1), (Pm b).real (Cs Y T k h) * (b:ℝ)^(-a) := by
        refine Finset.sum_le_sum fun l _ => ?_
        rcases Set.eq_empty_or_nonempty (Cs Y T (k+1) (l :: h) ∩
          {ω | Rr Y T (k+1) (hist Y T (k+1) ω) < ((hist Y T (k+1) ω).headD 0 : ℝ) - a}) with he | ⟨ω, h1, h2⟩
        · rw [he, measureReal_empty]; positivity
        · have h1 : hist Y T (k+1) ω = l :: h := h1
          have p2 := (pa_bounds hY H.mono (k+1) ω).2.1
          have h2 : Rr Y T (k+1) (hist Y T (k+1) ω) < ((hist Y T (k+1) ω).headD 0 : ℝ) - a := h2
          have hc := cc_pos hb hY H.mono (k+1) ω
          have p1 := (pa_bounds hY H.mono k ω).2.1
          have hh : hist Y T k ω = h := by rw [hist_succ] at h1; exact (List.cons.inj h1).2
          rw [hh] at p1
          rw [h1] at h2 p2 hc
          rw [Rr, List.headD_cons, neg_lt, neg_sub, Real.lt_logb_iff_rpow_lt hb1 hc] at h2
          simp only [cc] at h2
          rw [lt_div_iff₀ p2] at h2
          refine (measureReal_mono Set.inter_subset_left (measure_ne_top _ _)).trans ?_
          have h3 : (b:ℝ)^(a - l) = (b:ℝ)^a * (b:ℝ)^(-(l:ℝ)) := by rw [← Real.rpow_add hb0]; ring_nf
          rw [h3] at h2
          have h4 : 0 < (b:ℝ)^(-(l:ℝ)) := by positivity
          have h5 : (b:ℝ)^a * (Pm b).real (Cs Y T (k+1) (l :: h)) ≤ (Pm b).real (Cs Y T k h) := by
            by_contra hcon
            push Not at hcon
            nlinarith
          rw [Real.rpow_neg hb0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          linarith
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- third bad event: the walk is much closer to the root than its class predicts -/
lemma ev3 (hL : Lab G o b par lab) (hG : G.Connected) (hb : 2 ≤ b) (π : ℕ → Equiv.Perm V) (hY : Y = walk lab o π)
    (H : Cpl Y T σ) (k s : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    (Pm b).real {ω | (G.dist o (Y (T k + s) ω) : ℝ) ≤ Rr Y T k (hist Y T k ω) + spd b * s - β} ≤
      Real.exp (-(β/2)^2 / (2 * s)) + (b:ℝ)^(2 - β/2) := by
  have hYd : ∀ t (ω ω' : Sq b), (∀ i < t, ω i = ω' i) → Y t ω = Y t ω' := by
    subst hY; exact fun t ω ω' h => walk_det π t ω ω' h
  refine tot H k _ (by positivity) fun h => ?_
  rcases Set.eq_empty_or_nonempty (Cs Y T k h) with he | ⟨ω0, hω0⟩
  · rw [he]; simp
  have hh : hist Y T k ω0 = h := hω0
  have hcc := cc_eq hb hYd H.mono k ω0
  rw [hh] at hcc
  have := ball_tail hL hG hb π (H.det k h) (R := Rr Y T k h) (by
    intro v
    rw [← hcc, ← hY]; exact atoms hb hYd H.mono k h v) s hβ
  rw [← hY] at this
  refine le_trans (le_of_eq ?_) this
  congr 1
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun hω => ?_
  rw [show hist Y T k ω = h from hω]

end Est

section Num

lemma logk (k : ℕ) : (0.69 : ℝ) ≤ Real.log ((k:ℝ)+2) := by
  have h1 := Real.log_two_gt_d9
  have h2 : Real.log 2 ≤ Real.log ((k:ℝ)+2) := Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  linarith

lemma exp6 (k : ℕ) {x : ℝ} (hx : x ≤ -(6 * Real.log ((k:ℝ)+2))) : Real.exp x ≤ (((k:ℝ)+2)^6)⁻¹ := by
  refine (Real.exp_le_exp.2 hx).trans (le_of_eq ?_)
  rw [Real.exp_neg, ← Real.exp_log (show (0:ℝ) < ((k:ℝ)+2)^6 by positivity), Real.log_pow]
  norm_num

noncomputable def ak (k : ℕ) : ℝ := 10 * Real.logb 2 ((k:ℝ)+2)
noncomputable def βk (k : ℕ) : ℝ := 20 * ((k:ℝ)+2) * Real.log ((k:ℝ)+2)

lemma rpow_base {b : ℕ} (hb : 2 ≤ b) {x : ℝ} (hx : x ≤ 0) : (b:ℝ)^x ≤ (2:ℝ)^x := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have h := Real.rpow_le_rpow (z := -x) (show (0:ℝ) ≤ 2 by norm_num) hb' (by linarith)
  have e1 : (b:ℝ)^x = ((b:ℝ)^(-x))⁻¹ := by rw [Real.rpow_neg (by linarith), inv_inv]
  have e2 : (2:ℝ)^x = ((2:ℝ)^(-x))⁻¹ := by rw [Real.rpow_neg (by norm_num), inv_inv]
  rw [e1, e2]
  exact inv_anti₀ (by positivity) h

lemma ak_bound {b : ℕ} (hb : 2 ≤ b) (k : ℕ) : (b:ℝ)^(-ak k) ≤ (((k:ℝ)+2)^10)⁻¹ := by
  have h0 : 0 ≤ ak k := by
    unfold ak
    have := Real.logb_nonneg (b := 2) (by norm_num) (show (1:ℝ) ≤ (k:ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) k])
    positivity
  refine (rpow_base hb (by linarith)).trans (le_of_eq ?_)
  rw [Real.rpow_neg (by norm_num), ak, mul_comm, Real.rpow_mul (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  norm_cast

lemma βk_bound {b : ℕ} (hb : 2 ≤ b) (k : ℕ) : (b:ℝ)^(2 - βk k / 2) ≤ (((k:ℝ)+2)^6)⁻¹ := by
  have hl := logk k
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : 2 - βk k / 2 ≤ 2 - 20 * Real.log ((k:ℝ)+2) := by unfold βk; nlinarith
  refine (rpow_base hb (by linarith)).trans ?_
  rw [Real.rpow_def_of_pos (by norm_num)]
  refine exp6 k ?_
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_two_lt_d9
  nlinarith

lemma exp_bound (k s : ℕ) (hs : 1 ≤ s) (hs' : (s:ℝ) ≤ 3 * ((k:ℝ)+2)^2) :
    Real.exp (-(βk k / 2)^2 / (2 * s)) ≤ (((k:ℝ)+2)^6)⁻¹ := by
  refine exp6 k ?_
  have hl := logk k
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hs0 : (0:ℝ) < s := by exact_mod_cast hs
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
  set L := Real.log ((k:ℝ)+2)
  have h1 : (βk k / 2)^2 = 100 * ((k:ℝ)+2)^2 * L^2 := by unfold βk; ring
  rw [h1]
  have h2 : 6 * L * (2 * s) ≤ 6 * L * (2 * (3 * ((k:ℝ)+2)^2)) := by gcongr
  have h3 : 36 * L ≤ 100 * L^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg ((k:ℝ)+2))]

lemma summ (c : ℝ) : Summable (fun k : ℕ => c * (((k:ℝ)+2)^2)⁻¹) := by
  refine Summable.mul_left c ?_
  have := (summable_nat_add_iff 2).2 (Real.summable_nat_pow_inv.2 (show 1 < 2 by norm_num))
  simpa using this

lemma block_len (k : ℕ) : (((k+1)^3 - k^3 : ℕ) : ℝ) ≤ 3 * ((k:ℝ)+2)^2 := by
  have h : (k+1)^3 - k^3 ≤ 3 * (k+2)^2 := by
    have : (k+1)^3 = k^3 + (3*k^2 + 3*k + 1) := by ring
    rw [this, Nat.add_sub_cancel_left]; nlinarith
  exact_mod_cast h

/-- index of the block which contains `t` -/
def bk (t : ℕ) : ℕ := Nat.findGreatest (fun k => k^3 ≤ t) t

lemma bk_spec (t : ℕ) : (bk t)^3 ≤ t ∧ t < (bk t + 1)^3 := by
  have h1 : (bk t)^3 ≤ t := Nat.findGreatest_spec (P := fun k => k^3 ≤ t) (m := 0) (Nat.zero_le _) (by simp)
  refine ⟨h1, ?_⟩
  by_contra h
  push Not at h
  have h2 : bk t + 1 ≤ t := (Nat.le_self_pow (by norm_num) _).trans h
  have := Nat.le_findGreatest (P := fun k => k^3 ≤ t) h2 h
  unfold bk at this
  omega

lemma cube_mono : Monotone (fun k : ℕ => k^3) := fun _ _ h => Nat.pow_le_pow_left h 3

lemma bk_eq (k t : ℕ) (h1 : k^3 ≤ t) (h2 : t < (k+1)^3) : bk t = k := by
  obtain ⟨h3, h4⟩ := bk_spec t
  have a1 : k < bk t + 1 := lt_of_pow_lt_pow_left₀ 3 (by omega) (h1.trans_lt h4)
  have a2 : bk t < k + 1 := lt_of_pow_lt_pow_left₀ 3 (by omega) (h3.trans_lt h2)
  omega

end Num

section Compare
variable {b : ℕ} {V : Type} {G : SimpleGraph V} {o : V} {par : V → V} {lab : V → Fin (b+2) → V}

lemma SS_add (m n k : ℕ) (ω : Sq b) : SS m (n+k) ω = SS m n ω + SS (m+n) k ω := by
  simp only [SS, Finset.sum_range_add, add_assoc]

lemma SS_congr (m n : ℕ) (ω ω' : Sq b) (h : ∀ t, m ≤ t → t < m + n → ω t = ω' t) : SS m n ω = SS m n ω' :=
  Finset.sum_congr rfl fun i hi => by rw [h _ (by omega) (by have := Finset.mem_range.1 hi; omega)]

/-- deterministic part of the comparison along the blocks -/
lemma chain (R S l : ℕ → ℝ) (X : ℕ → ℝ) (k0 : ℕ) (h1 : ∀ k ≥ k0, X k ≤ l k + 1 - R k + ak k)
    (h2 : ∀ k ≥ k0, l k - ak k ≤ R (k+1)) (hS : ∀ k, S (k+1) = S k + X k) :
    ∃ C, ∀ k ≥ k0, S k ≤ R k + C + k * (2 * ak k + 1) := by
  have ha : ∀ k, 0 ≤ ak k := fun k => by
    unfold ak
    have := Real.logb_nonneg (b := 2) (by norm_num) (show (1:ℝ) ≤ (k:ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) k])
    positivity
  have hm : ∀ k, ak k ≤ ak (k+1) := fun k => by
    unfold ak
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (show (0:ℝ) < (k:ℝ)+2 by positivity)
      (show (k:ℝ)+2 ≤ ((k+1:ℕ):ℝ)+2 by push_cast; linarith)
    linarith
  refine ⟨S k0 - R k0, fun k hk => ?_⟩
  induction k, hk using Nat.le_induction with
  | base => have := ha k0; have : 0 ≤ (k0:ℝ) * (2 * ak k0 + 1) := by positivity
            linarith
  | succ k hk ih =>
    have a1 := h1 k hk
    have a2 := h2 k hk
    rw [hS]
    have a3 : ((k:ℝ)+1) * (2 * ak k + 1) ≤ ((k:ℝ)+1) * (2 * ak (k+1) + 1) := by
      have := hm k; gcongr
    push_cast
    nlinarith

lemma ak_beta (k : ℕ) : k * (2 * ak k + 1) + 2 * βk k ≤ 200 * ((k:ℝ)+2) * Real.log ((k:ℝ)+2) := by
  have hl := logk k
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have h2 := Real.log_two_gt_d9
  have h3 : ak k ≤ 15 * Real.log ((k:ℝ)+2) := by
    unfold ak
    rw [Real.logb, mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  unfold βk
  set L := Real.log ((k:ℝ)+2)
  have h4 : (k:ℝ) * (2 * ak k + 1) ≤ k * (30 * L + 2 * L) :=
    mul_le_mul_of_nonneg_left (by linarith) hk
  nlinarith

lemma compare (hL : Lab G o b par lab) (hG : G.Connected) (hb : 2 ≤ b) (π : ℕ → Equiv.Perm V) :
    ∃ σ, Cpl (walk lab o π) (fun k => k^3) σ ∧ ∀ᵐ p ∂(MM (walk lab o π) (fun k => k^3) σ),
      ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, ∀ s, 1 ≤ s → s ≤ (k+1)^3 - k^3 →
        (SS 0 (k^3+s) (xi (walk lab o π) (fun k => k^3) bk p) : ℝ) ≤
          G.dist o (walk lab o π (k^3+s) p.1) + 200 * ((k:ℝ)+2) * Real.log ((k:ℝ)+2) + C := by
  set Y : ℕ → Sq b → V := walk lab o π with hY
  set T : ℕ → ℕ := fun k => k^3 with hT
  have hYd : ∀ t (ω ω' : Sq b), (∀ i < t, ω i = ω' i) → Y t ω = Y t ω' := walk_det π
  choose σ s1 s2 s3 using fun k h => exists_sigma hL hb π cube_mono (ak k) k h hY
  have H : Cpl Y T σ := ⟨cube_mono, by simp [hT], fun k h => Cs_det hYd cube_mono k h, s1, s2⟩
  refine ⟨σ, H, ?_⟩
  have := MM_prob H
  have := kap_prob H
  have law := xi_law H (fun K => Nat.le_self_pow (by norm_num) K) bk bk_eq (fun K t h => by
    obtain ⟨h1, h2⟩ := bk_spec t
    exact ⟨lt_of_pow_lt_pow_left₀ 3 (by omega) (h1.trans_lt h), h1, h2⟩)
  have hb0 : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hp : ∀ k : ℕ, (0:ℝ) < (k:ℝ) + 2 := fun k => by positivity
  have hp1 : ∀ k : ℕ, (1:ℝ) ≤ (k:ℝ) + 2 := fun k => by linarith [Nat.cast_nonneg (α := ℝ) k]
  have pw : ∀ (k : ℕ) {i j : ℕ}, i ≤ j → (((k:ℝ)+2)^j)⁻¹ ≤ (((k:ℝ)+2)^i)⁻¹ := fun k i j h =>
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (hp1 k) h)
  -- transfer of events of the first coordinate
  have fst : ∀ E : ℕ → Set (Sq b), (∀ᵐ ω ∂(Pm b), ∀ᶠ k in atTop, ω ∉ E k) →
      ∀ᵐ p ∂(MM Y T σ), ∀ᶠ k in atTop, p.1 ∉ E k := by
    intro E h
    have mp : MeasurePreserving Prod.fst (MM Y T σ) (Pm b) := measurePreserving_fst
    exact mp.quasiMeasurePreserving.ae h
  have b1 := bc (μ := MM Y T σ) (fun k => {p | ((hist Y T (k+1) p.1).headD 0 : ℝ) + 1 - Rr Y T k (hist Y T k p.1) + ak k <
      SS (T k) (T (k+1) - T k) (p.2 (k, hist Y T (k+1) p.1))}) (fun k => 1 * (((k:ℝ)+2)^2)⁻¹) (fun k => by
        refine (ev1 H k (ak k) ((b:ℝ)^(-ak k)) (by positivity) (s3 k)).trans ?_
        rw [one_mul]
        exact (ak_bound hb k).trans (pw k (by norm_num))) (summ 1)
  have b2 := fst _ (bc (μ := Pm b) (fun k => {ω | Rr Y T (k+1) (hist Y T (k+1) ω) < ((hist Y T (k+1) ω).headD 0 : ℝ) - ak k})
      (fun k => 2 * (((k:ℝ)+2)^2)⁻¹) (fun k => by
        refine (ev2 H hb hYd k (ak k)).trans ?_
        have h1 : (2 * (T (k+1) : ℝ) + 1) ≤ 2 * ((k:ℝ)+2)^3 := by
          have : 2 * (k+1)^3 + 1 ≤ 2 * (k+2)^3 := by
            have h : (k+2)^3 = (k+1)^3 + (3*k^2 + 9*k + 7) := by ring
            rw [h]; nlinarith [Nat.zero_le (k^2)]
          simp only [hT]; exact_mod_cast this
        calc _ ≤ 2 * ((k:ℝ)+2)^3 * (((k:ℝ)+2)^10)⁻¹ := by
              have := ak_bound hb k; gcongr
          _ = 2 * (((k:ℝ)+2)^7)⁻¹ := by have := hp k; field_simp
          _ ≤ _ := by have := pw k (show 2 ≤ 7 by norm_num); gcongr) (summ 2))
  have hlen : ∀ k s : ℕ, s ≤ (k+1)^3 - k^3 → (s:ℝ) ≤ 3 * ((k:ℝ)+2)^2 := fun k s h =>
    (Nat.cast_le.2 h).trans (block_len k)
  have hβ0 : ∀ k, 0 ≤ βk k := fun k => by
    unfold βk; have := logk k; have := hp k; positivity
  have b3 := fst _ (bc (μ := Pm b) (fun k => ⋃ s ∈ Finset.Icc 1 ((k+1)^3 - k^3),
      {ω | (G.dist o (Y (T k + s) ω) : ℝ) ≤ Rr Y T k (hist Y T k ω) + spd b * s - βk k})
      (fun k => 6 * (((k:ℝ)+2)^2)⁻¹) (fun k => by
        refine (measureReal_biUnion_finset_le _ _).trans ?_
        calc _ ≤ ∑ s ∈ Finset.Icc 1 ((k+1)^3 - k^3), 2 * (((k:ℝ)+2)^6)⁻¹ := by
              refine Finset.sum_le_sum fun s hs => ?_
              have hs := Finset.mem_Icc.1 hs
              refine (ev3 hL hG hb π hY H k s (hβ0 k)).trans ?_
              have := exp_bound k s hs.1 (hlen k s hs.2)
              have := βk_bound hb k
              linarith
          _ ≤ 3 * ((k:ℝ)+2)^2 * (2 * (((k:ℝ)+2)^6)⁻¹) := by
              rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
              have := block_len k; gcongr
          _ = 6 * (((k:ℝ)+2)^4)⁻¹ := by have := hp k; field_simp; norm_num
          _ ≤ _ := by have := pw k (show 2 ≤ 4 by norm_num); gcongr) (summ 6))
  have b4 : ∀ᵐ p ∂(MM Y T σ), ∀ᶠ k in atTop, xi Y T bk p ∉ ⋃ s ∈ Finset.Icc 1 ((k+1)^3 - k^3),
      {ω : Sq b | spd b * s + βk k ≤ SS (T k) s ω} := by
    have h := bc (μ := Pm b) (fun k => ⋃ s ∈ Finset.Icc 1 ((k+1)^3 - k^3),
      {ω : Sq b | spd b * s + βk k ≤ SS (T k) s ω})
      (fun k => 3 * (((k:ℝ)+2)^2)⁻¹) (fun k => by
        refine (measureReal_biUnion_finset_le _ _).trans ?_
        calc _ ≤ ∑ s ∈ Finset.Icc 1 ((k+1)^3 - k^3), (((k:ℝ)+2)^6)⁻¹ := by
              refine Finset.sum_le_sum fun s hs => ?_
              have hs := Finset.mem_Icc.1 hs
              refine (hoeff_up (T k) s (hβ0 k)).trans (le_trans ?_ (exp_bound k s hs.1 (hlen k s hs.2)))
              refine Real.exp_le_exp.2 ?_
              rw [neg_div, neg_div, neg_le_neg_iff]
              have := hβ0 k
              gcongr
              linarith
          _ ≤ 3 * ((k:ℝ)+2)^2 * (((k:ℝ)+2)^6)⁻¹ := by
              rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
              have := block_len k; gcongr
          _ = 3 * (((k:ℝ)+2)^4)⁻¹ := by have := hp k; field_simp
          _ ≤ _ := by have := pw k (show 2 ≤ 4 by norm_num); gcongr) (summ 3)
    rw [← law] at h
    exact ae_of_ae_map (xi_meas H bk).aemeasurable h
  filter_upwards [b1, b2, b3, b4] with p c1 c2 c3 c4
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 (c1.and (c2.and (c3.and c4)))
  have hxi : ∀ k, SS (T k) (T (k+1) - T k) (p.2 (k, hist Y T (k+1) p.1)) = SS (T k) (T (k+1) - T k) (xi Y T bk p) := by
    intro k
    refine SS_congr _ _ _ _ fun t h1 h2 => ?_
    have h3 : T k ≤ T (k+1) := cube_mono (Nat.le_succ k)
    have : bk t = k := bk_eq k t h1 (by simp only [hT] at h2 h3 ⊢; omega)
    simp only [xi, this]
  obtain ⟨C, hC⟩ := chain (fun k => Rr Y T k (hist Y T k p.1)) (fun k => (SS 0 (T k) (xi Y T bk p) : ℝ))
    (fun k => ((hist Y T (k+1) p.1).headD 0 : ℝ)) (fun k => (SS (T k) (T (k+1) - T k) (xi Y T bk p) : ℝ)) k0
    (fun k hk => by have := (hk0 k hk).1; simp only [not_lt] at this; rw [hxi] at this; exact this)
    (fun k hk => by have := (hk0 k hk).2.1; simp only [not_lt] at this; exact this)
    (fun k => by
      have h3 : T k ≤ T (k+1) := cube_mono (Nat.le_succ k)
      have := SS_add 0 (T k) (T (k+1) - T k) (xi Y T bk p)
      rw [Nat.add_sub_cancel' h3, zero_add] at this
      rw [this]; push_cast; rfl)
  refine ⟨C, eventually_atTop.2 ⟨k0, fun k hk s hs hs' => ?_⟩⟩
  have d1 := hC k hk
  obtain ⟨_, _, d3, d4⟩ := hk0 k hk
  simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_le, Finset.mem_Icc] at d3 d4
  have d3 := d3 s ⟨hs, hs'⟩
  have d4 := d4 s ⟨hs, hs'⟩
  have d5 := ak_beta k
  have d6 := SS_add 0 (T k) s (xi Y T bk p)
  rw [zero_add] at d6
  have d7 : (SS 0 (k^3+s) (xi Y T bk p) : ℝ) = SS 0 (T k) (xi Y T bk p) + SS (T k) s (xi Y T bk p) := by
    exact_mod_cast d6
  rw [d7]
  have d3 : Rr Y T k (hist Y T k p.1) + spd b * s - βk k < (G.dist o (Y (k^3+s) p.1) : ℝ) := d3
  linarith

end Compare

section Psi
variable {b : ℕ}

abbrev bn (j : ℕ) : ℕ := 4^(j+1) - 4^j

def Psi (τ : ∀ j, Equiv.Perm (Fin (bn j) → Fin (b+2))) (ω : Sq b) : Sq b := fun t =>
  if t = 0 then ω 0 else ext _ (τ (Nat.log 4 t) (blk (4^(Nat.log 4 t)) (bn (Nat.log 4 t)) ω)) (t - 4^(Nat.log 4 t))

lemma pow4 (j : ℕ) : 4^(j+1) = 4^j + bn j := by unfold bn; rw [pow_succ]; omega

lemma Psi_blk (τ : ∀ j, Equiv.Perm (Fin (bn j) → Fin (b+2))) (ω : Sq b) (j : ℕ) :
    blk (4^j) (bn j) (Psi τ ω) = τ j (blk (4^j) (bn j) ω) := by
  funext i
  have h4 : 0 < 4^j := by positivity
  have hi := i.2
  have hp := pow4 j
  have hl : Nat.log 4 (4^j + i) = j := Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
  simp only [blk, Psi]
  rw [if_neg (by omega), hl, Nat.add_sub_cancel_left]
  simp only [ext, i.2, dif_pos]

lemma agree_iff (x y : Sq b) (J : ℕ) :
    (∀ i < 4^J, x i = y i) ↔ (x 0 = y 0 ∧ ∀ j < J, blk (4^j) (bn j) x = blk (4^j) (bn j) y) := by
  constructor
  · intro h
    refine ⟨h 0 (by positivity), fun j hj => ?_⟩
    funext i
    refine h _ ?_
    have := pow4 j
    have := i.2
    have := Nat.pow_le_pow_right (show 0 < 4 by norm_num) (Nat.succ_le_of_lt hj)
    simp only [Nat.succ_eq_add_one] at this
    omega
  · rintro ⟨h0, h⟩ t ht
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · exact h0
    · have h1 := Nat.pow_log_le_self 4 ht0.ne'
      have h2 := Nat.lt_pow_succ_log_self (b := 4) (by norm_num) t
      have h3 := pow4 (Nat.log 4 t)
      have h4 : Nat.log 4 t < J := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (h1.trans_lt ht)
      have h5 := congrFun (h _ h4) ⟨t - 4^(Nat.log 4 t), by simp only [Nat.succ_eq_add_one] at h2; omega⟩
      simpa only [blk, Nat.add_sub_cancel' h1] using h5

lemma Psi_meas (τ : ∀ j, Equiv.Perm (Fin (bn j) → Fin (b+2))) : Measurable (Psi τ) := by
  refine measurable_pi_lambda _ fun t => ?_
  unfold Psi
  split_ifs
  · exact measurable_pi_apply 0
  · exact (measurable_of_finite (fun w : Fin (bn (Nat.log 4 t)) → Fin (b+2) =>
      ext _ (τ (Nat.log 4 t) w) (t - 4^(Nat.log 4 t)))).comp (measurable_blk _ _)

lemma Psi_law (τ : ∀ j, Equiv.Perm (Fin (bn j) → Fin (b+2))) : (Pm b).map (Psi τ) = Pm b := by
  have := Measure.isProbabilityMeasure_map (μ := Pm b) (Psi_meas τ).aemeasurable
  refine eq_Pm fun K => ⟨4^K, (Nat.lt_pow_self (by norm_num)).le, fun x => ?_⟩
  have hdet : ∀ x : Sq b, Det (4^K) {ω : Sq b | ∀ i < 4^K, ω i = x i} := fun x ω ω' h => by
    simp only [Set.mem_ofPred_eq]
    exact forall₂_congr fun i hi => by rw [h i hi]
  rw [Measure.real, Measure.map_apply (Psi_meas τ) (hdet x).meas, ← Measure.real,
    ← cyl_Pm (4^K) (Psi (fun j => (τ j).symm) x)]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [agree_iff, agree_iff]
  simp only [Psi_blk]
  refine and_congr (by simp [Psi]) (forall₂_congr fun j _ => ?_)
  rw [Equiv.eq_symm_apply]

noncomputable def dl (j : ℕ) : ℕ := ⌊((9:ℝ)/5)^j⌋₊

open Classical in
lemma flip_as (hb : 1 ≤ b) : ∃ Ψ : Sq b → Sq b, Measurable Ψ ∧ (Pm b).map Ψ = Pm b ∧
    ∀ᵐ ω ∂(Pm b), ∃ C : ℝ, ∀ᶠ j : ℕ in atTop, ∀ k ≤ bn (j+1),
      (SS 0 (4^(j+1) + k) (Ψ ω) : ℝ) ≤ SS 0 (4^(j+1)+k) ω - 2 * dl j + C := by
  choose τ hτ using fun j => exists_flip (b := b) (bn j) (dl j)
  refine ⟨Psi τ, Psi_meas τ, Psi_law τ, ?_⟩
  have h9 : ∀ j : ℕ, ((9:ℝ)/5)^j = (9/10)^j * 2^j := fun j => by rw [← mul_pow]; norm_num
  have key := bc (μ := Pm b) (fun j => blk (4^j) (bn j) ⁻¹' {w | Mx (List.ofFn w) < dl j})
    (fun j => (((b:ℝ)+2)/6 + 1) * (9/10)^j) (fun j => by
      have hn : ((bn j : ℕ) : ℝ) = 3 * 4^j := by
        have : bn j = 3 * 4^j := by unfold bn; rw [pow_succ]; omega
        rw [this]; push_cast; ring
      have hd : (dl j : ℝ) ≤ (9/5)^j := Nat.floor_le (by positivity)
      have hdA : dl j ≤ 2^j := by
        have : (dl j : ℝ) ≤ 2^j := hd.trans (by gcongr; norm_num)
        exact_mod_cast this
      have hn1 : 1 ≤ bn j := by
        have h1 : 0 < 4^j := by positivity
        unfold bn; rw [pow_succ]; omega
      have h1 := un_bound hb (2^j) (bn j) (dl j) Nat.one_le_two_pow hdA hn1
      rw [prob_blk]
      calc _ = un b (bn j) (dl j) := by
            unfold un Un
            rw [div_eq_mul_inv]
            refine congrArg (fun k : ℕ => (k:ℝ) * _) ?_
            congr!
        _ ≤ _ := h1
        _ ≤ (b+2) * ((9/5)^j * 2^j) / (2 * (3 * 4^j)) + (9/5)^j / 2^j := by
            rw [hn]; push_cast; gcongr
        _ = _ := by
            rw [h9, show (4:ℝ)^j = 2^j * 2^j by rw [← mul_pow]; norm_num]
            field_simp
            ring) ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
  filter_upwards [key] with ω hω
  obtain ⟨j0, hj0⟩ := eventually_atTop.1 hω
  have good : ∀ j ≥ j0, (∀ k ≤ bn j, SS (4^j) k (Psi τ ω) ≤ SS (4^j) k ω) ∧
      SS (4^j) (bn j) (Psi τ ω) = SS (4^j) (bn j) ω - 2 * dl j := by
    intro j hj
    have h1 := hj0 j hj
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_lt] at h1
    obtain ⟨h2, h3⟩ := hτ j _ h1
    rw [← Psi_blk] at h2 h3
    refine ⟨fun k hk => ?_, ?_⟩
    · have := h2 k
      rwa [lS_blk _ _ _ hk, lS_blk _ _ _ hk] at this
    · rwa [lS_blk _ _ _ le_rfl, lS_blk _ _ _ le_rfl] at h3
  have step : ∀ j ≥ j0, SS 0 (4^(j+1)) (Psi τ ω) - SS 0 (4^(j+1)) ω =
      SS 0 (4^j) (Psi τ ω) - SS 0 (4^j) ω - 2 * dl j := by
    intro j hj
    rw [pow4 j, SS_add, SS_add, zero_add, (good j hj).2]; ring
  have low : ∀ j ≥ j0, SS 0 (4^j) (Psi τ ω) - SS 0 (4^j) ω ≤ SS 0 (4^j0) (Psi τ ω) - SS 0 (4^j0) ω := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => rw [step j hj]; have : (0:ℤ) ≤ dl j := Nat.cast_nonneg _; omega
  refine ⟨((SS 0 (4^j0) (Psi τ ω) - SS 0 (4^j0) ω : ℤ) : ℝ), eventually_atTop.2 ⟨j0, fun j hj k hk => ?_⟩⟩
  have h1 := step j hj
  have h2 := low j hj
  have h3 := (good (j+1) (by omega)).1 k hk
  have h4 : SS 0 (4^(j+1)+k) (Psi τ ω) ≤ SS 0 (4^(j+1)+k) ω - 2 * dl j + (SS 0 (4^j0) (Psi τ ω) - SS 0 (4^j0) ω) := by
    rw [SS_add, SS_add, zero_add]; omega
  exact_mod_cast h4

lemma final_num (C : ℝ) : ∀ᶠ j : ℕ in atTop, ∀ k : ℕ, k^3 ≤ 4^(j+2) →
    200 * ((k:ℝ)+2) * Real.log ((k:ℝ)+2) + C ≤ 2 * dl j := by
  have t1 : Tendsto (fun j : ℕ => ((17:ℝ)/18)^j) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have t2 : Tendsto (fun j : ℕ => ((9:ℝ)/5)^j) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [t1.eventually_lt_const (show (0:ℝ) < 1/864000 by norm_num), t2.eventually_ge_atTop (C+2)] with j h1 h2 k hk
  have hd : ((9:ℝ)/5)^j < dl j + 1 := Nat.lt_floor_add_one _
  set x : ℝ := (k:ℝ)+2 with hx
  have hx0 : 0 < x := by positivity
  have hx3 : x^3 ≤ 432 * 4^j := by
    have hk' : (k:ℝ)^3 ≤ 16 * 4^j := by
      have : (k:ℝ)^3 ≤ 4^(j+2) := by exact_mod_cast hk
      rw [pow_add] at this; linarith
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have : (1:ℝ) ≤ 4^j := one_le_pow₀ (by norm_num)
      rw [hx]; norm_num; linarith
    · have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk0
      have : x ≤ 3 * k := by rw [hx]; linarith
      calc x^3 ≤ (3 * k)^3 := by gcongr
        _ = 27 * (k:ℝ)^3 := by ring
        _ ≤ _ := by linarith
  have hlog : x * Real.log x ≤ 10 * x^((11:ℝ)/10) := by
    have := Real.log_le_rpow_div hx0.le (show (0:ℝ) < 1/10 by norm_num)
    calc x * Real.log x ≤ x * (x^((1:ℝ)/10) / (1/10)) := by gcongr
      _ = 10 * (x^(1:ℝ) * x^((1:ℝ)/10)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hx0]; norm_num
  have h17 : (4:ℝ)^((11:ℝ)/30) ≤ 17/10 := by
    rw [show (11:ℝ)/30 = (11:ℕ) * (1/30) by norm_num, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [show (17:ℝ)/10 = ((17/10:ℝ)^(30:ℕ))^((1:ℝ)/30) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num]
    gcongr
    norm_num
  have hpow : x^((11:ℝ)/10) ≤ 432 * (17/10)^j := by
    calc x^((11:ℝ)/10) = (x^3)^((11:ℝ)/30) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
      _ ≤ (432 * 4^j)^((11:ℝ)/30) := by gcongr
      _ = 432^((11:ℝ)/30) * (4^((11:ℝ)/30))^j := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm (j:ℝ)]
      _ ≤ 432^(1:ℝ) * (17/10)^j := by
          gcongr <;> norm_num
      _ = _ := by rw [Real.rpow_one]
  have h3 : ((17:ℝ)/10)^j = (17/18)^j * (9/5)^j := by rw [← mul_pow]; norm_num
  have h4 : (864000:ℝ) * (17/10)^j ≤ (9/5)^j := by
    rw [h3]
    have : (0:ℝ) < (9/5)^j := by positivity
    nlinarith
  calc 200 * x * Real.log x + C = 200 * (x * Real.log x) + C := by ring
    _ ≤ 200 * (10 * (432 * (17/10)^j)) + C := by linarith
    _ ≤ _ := by linarith

end Psi

section Fin1
variable {b : ℕ} {V : Type} {G : SimpleGraph V} {o : V} {par : V → V} {lab : V → Fin (b+2) → V}

lemma walk_path (hL : Lab G o b par lab) (π : ℕ → Equiv.Perm V) (n : ℕ) (w : ℕ → V)
    (h : w 0 = o ∧ ∀ i < n, w i = (π (i + 1)).symm (w (i + 1)) ∨ G.Adj (w i) ((π (i + 1)).symm (w (i + 1)))) :
    (Pm b).real {ω | ∀ i ≤ n, walk lab o π i ω = w i} = (((b:ℝ)+2)^n)⁻¹ := by
  have : ∀ i, ∃ a, i < n → lab (w i) a = (π (i+1)).symm (w (i+1)) := by
    intro i
    by_cases hi : i < n
    · obtain ⟨a, ha⟩ := (hL.mem _ _).2 (h.2 i hi)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose x hx using this
  rw [← cyl_Pm n x]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro H i hi
    have h1 := H i (by omega)
    have h2 := H (i+1) (by omega)
    rw [walk, h1, ← Equiv.eq_symm_apply, ← hx i hi] at h2
    exact hL.inj _ h2
  · intro H i hi
    induction i with
    | zero => exact h.1.symm
    | succ i ih =>
      rw [walk, ih (by omega), H i (by omega), hx i (by omega), Equiv.apply_symm_apply]

lemma walk_path' (hL : Lab G o b par lab) (π : ℕ → Equiv.Perm V) (n : ℕ) (w : ℕ → V)
    (h : ¬ (w 0 = o ∧ ∀ i < n, w i = (π (i + 1)).symm (w (i + 1)) ∨ G.Adj (w i) ((π (i + 1)).symm (w (i + 1))))) :
    {ω : Sq b | ∀ i ≤ n, walk lab o π i ω = w i} = ∅ := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro H
  refine h ⟨(H 0 (by omega)).symm, fun i hi => ?_⟩
  have h1 := H i (by omega)
  have h2 := H (i+1) (by omega)
  rw [walk, h1, ← Equiv.eq_symm_apply] at h2
  exact (hL.mem _ _).1 ⟨_, h2⟩

lemma spd_pos (hb : 2 ≤ b) : 0 < spd b := by
  have : (2:ℝ) ≤ b := by exact_mod_cast hb
  unfold spd; apply div_pos <;> linarith

lemma SS_pos (hb : 2 ≤ b) : ∀ᵐ ω ∂(Pm b), ∀ᶠ t in atTop, 0 < SS 0 t ω := by
  have hs := spd_pos hb
  have h := bc (μ := Pm b) (fun t => {ω : Sq b | (SS 0 t ω : ℝ) ≤ spd b * t - spd b * t / 2})
    (fun t => (Real.exp (-(spd b)^2/8))^t) (fun t => by
      refine (hoeff_down 0 t (l := spd b * t / 2) (by positivity)).trans (le_of_eq ?_)
      rw [← Real.exp_nat_mul]
      congr 1
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp
      · have : (t:ℝ) ≠ 0 := by positivity
        field_simp; ring)
    (summable_geometric_of_lt_one (Real.exp_pos _).le (by
      rw [Real.exp_lt_one_iff]; have : 0 < (spd b)^2 := by positivity
      linarith))
  filter_upwards [h] with ω hω
  filter_upwards [hω] with t ht
  simp only [not_le] at ht
  have : (0:ℝ) < SS 0 t ω := by
    have : 0 ≤ spd b * t := by positivity
    linarith
  exact_mod_cast this

lemma walk_id (hL : Lab G o b par lab) (ω : Sq b) (h : ∀ᶠ t in atTop, 0 < SS 0 t ω) :
    ∃ C : ℝ, ∀ᶠ t in atTop, (G.dist o (walk lab o (fun _ => Equiv.refl V) t ω) : ℝ) ≤ SS 0 t ω + C := by
  set X := fun t => walk lab o (fun _ => Equiv.refl V) t ω with hX
  have hs : ∀ t, X (t+1) = lab (X t) (ω t) := fun t => rfl
  have hS : ∀ t, SS 0 (t+1) ω = SS 0 t ω + st (ω t) := fun t => by
    simp [SS, Finset.sum_range_succ]
  have low : ∀ t, SS 0 t ω ≤ G.dist o (X t) := by
    intro t
    induction t with
    | zero => simp [SS]
    | succ t ih =>
      rw [hS, hs]
      by_cases ho : X t = o
      · rw [ho] at ih ⊢
        have := hL.dep0 (ω t)
        simp only [SimpleGraph.dist_self, Nat.cast_zero] at ih
        omega
      · rw [hL.dep _ ho]; omega
  obtain ⟨t0, ht0⟩ := eventually_atTop.1 h
  have key : ∀ t ≥ t0, (G.dist o (X t) : ℤ) = SS 0 t ω + (G.dist o (X t0) - SS 0 t0 ω) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => ring
    | succ t ht ih =>
      have ho : X t ≠ o := by
        intro ho
        have h1 := low t
        have h2 := ht0 t ht
        rw [ho] at h1; simp at h1; omega
      rw [hS, hs, hL.dep _ ho, ih]; ring
  refine ⟨((G.dist o (X t0) - SS 0 t0 ω : ℤ) : ℝ), eventually_atTop.2 ⟨t0, fun t ht => le_of_eq ?_⟩⟩
  exact_mod_cast key t ht

lemma coupled (hL : Lab G o b par lab) (hG : G.Connected) (hb : 2 ≤ b) (π : ℕ → Equiv.Perm V) :
    ∃ (μ : Measure (Sq b × (Ix → Sq b))) (f g : Sq b × (Ix → Sq b) → Sq b), IsProbabilityMeasure μ ∧
      Measurable f ∧ Measurable g ∧ μ.map f = Pm b ∧ μ.map g = Pm b ∧
      ∀ᵐ p ∂μ, ∀ᶠ t in atTop, G.dist o (walk lab o (fun _ => Equiv.refl V) t (f p)) ≤ G.dist o (walk lab o π t (g p)) := by
  obtain ⟨σ, H, hc⟩ := compare hL hG hb π
  obtain ⟨Ψ, hΨm, hΨ, hf⟩ := flip_as (b := b) (by omega)
  set T : ℕ → ℕ := fun k => k^3
  set Y : ℕ → Sq b → V := walk lab o π
  have := MM_prob H
  have := kap_prob H
  have law := xi_law H (fun K => Nat.le_self_pow (by norm_num) K) bk bk_eq (fun K t h => by
    obtain ⟨h1, h2⟩ := bk_spec t
    exact ⟨lt_of_pow_lt_pow_left₀ 3 (by omega) (h1.trans_lt h), h1, h2⟩)
  have hxm := xi_meas H bk
  have mp : MeasurePreserving Prod.fst (MM Y T σ) (Pm b) := measurePreserving_fst
  have hfl : (MM Y T σ).map (Ψ ∘ xi Y T bk) = Pm b := by
    rw [← Measure.map_map hΨm hxm, law, hΨ]
  refine ⟨MM Y T σ, Ψ ∘ xi Y T bk, Prod.fst, MM_prob H, hΨm.comp hxm, measurable_fst, hfl, mp.map_eq, ?_⟩
  have e1 : ∀ᵐ p ∂(MM Y T σ), ∃ C : ℝ, ∀ᶠ j : ℕ in atTop, ∀ k ≤ bn (j+1),
      (SS 0 (4^(j+1) + k) (Ψ (xi Y T bk p)) : ℝ) ≤ SS 0 (4^(j+1)+k) (xi Y T bk p) - 2 * dl j + C := by
    rw [← law] at hf
    exact ae_of_ae_map hxm.aemeasurable hf
  have e2 : ∀ᵐ p ∂(MM Y T σ), ∀ᶠ t in atTop, 0 < SS 0 t (Ψ (xi Y T bk p)) := by
    have h := SS_pos hb
    rw [← hfl] at h
    exact ae_of_ae_map (hΨm.comp hxm).aemeasurable h
  filter_upwards [hc, e1, e2] with p h1 h2 h3
  obtain ⟨C1, h1⟩ := h1
  obtain ⟨C2, h2⟩ := h2
  obtain ⟨C3, h3⟩ := walk_id hL _ h3
  obtain ⟨k0, h1⟩ := eventually_atTop.1 h1
  obtain ⟨j0, h2⟩ := eventually_atTop.1 (h2.and (final_num (C1 + C2 + C3)))
  filter_upwards [h3, eventually_ge_atTop (k0^3 + 1), eventually_ge_atTop (4^(j0+1))] with t h3 ht1 ht2
  -- the small block
  obtain ⟨b1, b2⟩ := bk_spec (t-1)
  set k := bk (t-1) with hk
  have hkk : k0 ≤ k := by
    have : k0 < k + 1 := lt_of_pow_lt_pow_left₀ 3 (by omega) (show k0^3 < (k+1)^3 by omega)
    omega
  have a1 := h1 k hkk (t - k^3) (by omega) (by omega)
  rw [Nat.add_sub_cancel' (show k^3 ≤ t by omega)] at a1
  -- the large block
  have ht0 : t ≠ 0 := by have : 0 < 4^(j0+1) := by positivity
                         omega
  have c1 := Nat.pow_log_le_self 4 ht0
  have c2 := Nat.lt_pow_succ_log_self (b := 4) (by norm_num) t
  have c3 : j0 + 1 ≤ Nat.log 4 t := (Nat.le_log_iff_pow_le (by norm_num) ht0).2 ht2
  obtain ⟨j, hj⟩ : ∃ j, Nat.log 4 t = j + 1 := ⟨Nat.log 4 t - 1, by omega⟩
  rw [hj] at c1 c2 c3
  obtain ⟨a2, a3⟩ := h2 j (by omega)
  have c4 := pow4 (j+1)
  simp only [Nat.succ_eq_add_one] at c2
  have a2 := a2 (t - 4^(j+1)) (by omega)
  rw [Nat.add_sub_cancel' c1] at a2
  have a3 := a3 k (by rw [show j + 2 = j + 1 + 1 by ring]; omega)
  have : (G.dist o (walk lab o (fun _ => Equiv.refl V) t (Ψ (xi Y T bk p))) : ℝ) ≤ G.dist o (Y t p.1) := by
    linarith
  exact_mod_cast this

end Fin1

section Law
variable {b : ℕ} {V : Type} {G : SimpleGraph V} {o : V} {par : V → V} {lab : V → Fin (b+2) → V}

lemma law_walk (hL : Lab G o b par lab) (π : ℕ → Equiv.Perm V) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → Sq b) (hf : Measurable f) (h : μ.map f = Pm b) :
    OMA.S_arxiv_2302_00760_c2.IsPermutedLazyWalk G (b+1) o π μ (fun t p => walk lab o π t (f p)) := by
  refine ⟨fun t v => ?_, fun n w => ⟨fun hw => ?_, fun hw => ?_⟩⟩
  · exact hf (Det.of_fun (f := walk lab o π t) (walk_det π t) {v}).meas
  · have hdet : Det n {ω : Sq b | ∀ i ≤ n, walk lab o π i ω = w i} := fun ω ω' h => by
      simp only [Set.mem_ofPred_eq]
      exact forall₂_congr fun i hi => by rw [walk_det π i ω ω' (fun j hj => h j (by omega))]
    have h1 := walk_path hL π n w hw
    rw [← h, Measure.real, Measure.map_apply hf hdet.meas] at h1
    refine h1.trans ?_
    push_cast
    rw [← inv_pow]
    congr 2
    ring
  · have h1 := walk_path' (b := b) hL π n w hw
    have : {p : Ω | ∀ i ≤ n, walk lab o π i (f p) = w i} = f ⁻¹' {ω : Sq b | ∀ i ≤ n, walk lab o π i ω = w i} := rfl
    rw [this, h1]; simp

end Law

end OMA.P_arxiv_2302_00760_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_00760_c2.main := by
  intro V G _ d o π hd hG hr
  obtain ⟨b, rfl⟩ : ∃ b, d = b + 1 := ⟨d - 1, by omega⟩
  obtain ⟨par, lab, hL⟩ := OMA.P_arxiv_2302_00760_c2.exists_lab hG o b hr
  obtain ⟨μ, f, g, hμ, hf, hg, hf', hg', h⟩ := OMA.P_arxiv_2302_00760_c2.coupled hL hG.1 (by omega) π
  exact ⟨_, _, μ, fun t p => OMA.P_arxiv_2302_00760_c2.walk lab o (fun _ => Equiv.refl V) t (f p),
    fun t p => OMA.P_arxiv_2302_00760_c2.walk lab o π t (g p), hμ,
    OMA.P_arxiv_2302_00760_c2.law_walk hL _ μ f hf hf', OMA.P_arxiv_2302_00760_c2.law_walk hL π μ g hg hg', h⟩
